module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krame Kadurha, "Topological
   Foundations of Reinforcement Learning", arXiv:2410.03706 (v1),
   https://arxiv.org/abs/2410.03706. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.ActionValue
public import Papers.arxiv_2410_03706.ConsistentAndRobustOperators
public import Papers.arxiv_2410_03706.MonteCarloTD

import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Modified Robust Operator Continuity, Beta Schedules, and Monotone Policy Contractions

Formalization of Chapter 5, Subsection 5.1.3 (Proposition 5.1.8 through Example 5.1.9 and the
concluding Monotone Policy-Contraction Conjecture) of David Krame Kadurha, *Topological Foundations
of Reinforcement Learning*, `arXiv:2410.03706v1` (`chapter4.tex`, lines 145–203, compiled as
Chapter 5 in `main.tex`), under standard Lean axioms.

## Main declarations

- **Proposition 5.1.8 — $\mathcal{T}_{\mathrm{small}}$, Boundedness, and Continuity**:
  `smallBellmanQOp`, `smallBellmanQOp_linear_comb`, `norm_smallBellmanQOp_le`,
  `isNormContraction_smallBellmanQOp`, `modifiedRobustOp_eq_add_smallBellmanQOp`,
  `norm_modifiedRobustOp_le`, `isBounded_image_modifiedRobustOp`,
  `lipschitzWith_modifiedRobustOp`, `continuous_modifiedRobustOp`.
- **Beta Schedules, Time-Varying Convergence, and Example 5.1.9**:
  `summable_beta_mul_advantage`, `tsum_abs_beta_mul_le`,
  `tendsto_modifiedRobustOp_of_tendsto_zero`, `modifiedRobustScheduleIter`,
  `tendsto_modifiedRobustScheduleIter`, `tendsto_modifiedRobustScheduleIter_of_summable`,
  `tendsto_modifiedRobustScheduleIter_advantageOp`, `powerBetaSchedule`,
  `summable_powerBetaSchedule`, `tendsto_powerBetaSchedule_zero`,
  `not_tendsto_powerBetaSchedule_one`, `tendsto_modifiedRobustScheduleIter_powerBetaSchedule`.
- **Abstract Monotone Policy-Contraction Principle & Bellman Instantiation**:
  `monotonePolicyOp`, `monotoneOptOp`, `monotonePolicyOp_mono`, `monotoneOptOp_mono`,
  `monotonePolicyOp_le_monotoneOptOp`, `isNormContraction_monotonePolicyOp`,
  `isNormContraction_monotoneOptOp`, `monotonePolicyFixedPoint`, `monotoneOptFixedPoint`,
  `tendsto_iterate_monotonePolicyOp`, `tendsto_iterate_monotoneOptOp`,
  `le_monotonePolicyFixedPoint_of_le`, `monotonePolicyFixedPoint_le_of_le`,
  `monotonePolicyFixedPoint_le_monotoneOptFixedPoint`, `monotonePolicyFixedPoint_greedyAction_eq`,
  `bellmanActionFamily`, `monotonePolicyOp_bellmanActionFamily`,
  `monotoneOptOp_bellmanActionFamily`, `monotonePolicyFixedPoint_bellmanActionFamily`,
  `monotoneOptFixedPoint_bellmanActionFamily`.

## Source correspondence

- Proposition 5.1.8 (`chapter4.tex:145–174`): `smallBellmanQOp`, `smallBellmanQOp_linear_comb`,
  `norm_smallBellmanQOp_le`, `isNormContraction_smallBellmanQOp`,
  `modifiedRobustOp_eq_add_smallBellmanQOp`, `norm_modifiedRobustOp_le`,
  `isBounded_image_modifiedRobustOp`, `lipschitzWith_modifiedRobustOp`,
  `continuous_modifiedRobustOp`.
- Conditions on $\beta$ (`\label{eq:ConditionsBeta}`, `chapter4.tex:175–191`) & Example 5.1.9
  (`chapter4.tex:192–199`): `summable_beta_mul_advantage`, `tsum_abs_beta_mul_le`,
  `tendsto_modifiedRobustOp_of_tendsto_zero`, `modifiedRobustScheduleIter`,
  `tendsto_modifiedRobustScheduleIter`, `tendsto_modifiedRobustScheduleIter_of_summable`,
  `powerBetaSchedule`, `summable_powerBetaSchedule`, `tendsto_powerBetaSchedule_zero`,
  `not_tendsto_powerBetaSchedule_one`, `tendsto_modifiedRobustScheduleIter_powerBetaSchedule`.
- Concluding Conjecture (`chapter4.tex:200–203`): `monotonePolicyOp`, `monotoneOptOp`,
  `isNormContraction_monotonePolicyOp`, `isNormContraction_monotoneOptOp`,
  `monotonePolicyFixedPoint`, `monotoneOptFixedPoint`, `le_monotonePolicyFixedPoint_of_le`,
  `monotonePolicyFixedPoint_le_of_le`, `monotonePolicyFixedPoint_le_monotoneOptFixedPoint`,
  `monotonePolicyFixedPoint_greedyAction_eq`, `bellmanActionFamily`, and exact instantiation
  bridges back to `bellmanExpVOp`, `bellmanOptVOp`, `bellmanExpVFixedPoint`, and
  `bellmanOptVFixedPoint`.

## Formalization Notes

- **Example 5.1.9 (`chapter4.tex:178–199`)**: For $\beta_{k,j} = 1 / j^{k+1}$, fixed-iteration
  convergence $\beta_{k,j} \to 0$ as $k \to \infty$ holds for all $j \ge 2$
  (`tendsto_powerBetaSchedule_zero`), whereas at $j = 1$ one has $\beta_{k,1} = 1$ identically
  (`not_tendsto_powerBetaSchedule_one`). For fixed operator $k \ge 0$, the step schedule
  $m \mapsto \beta_{k, m+1}$ satisfies both $\beta_{k, m+1} \to 0$ (and $\sum_{m \ge 1}
  \beta_{k,m} < \infty$ for $k \ge 1$, `summable_powerBetaSchedule`) and time-varying convergence
  of `modifiedRobustScheduleIter` to $q_\pi$
  (`tendsto_modifiedRobustScheduleIter_powerBetaSchedule`). See `README.md#formalization-notes`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_03706

/-! ### Proposition 5.1.8: Linear Continuation Operator, Boundedness, and Continuity -/

section SmallBellmanQOpAndModifiedRobustCont
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Bounded continuous linear continuation operator $\mathcal{T}_{\mathrm{small}}$ on
$\mathcal{Q}$, wrapping `γ • ProbabilityTheory.saTransitionOp P π`. -/
def smallBellmanQOp (γ : ℝ) (π : S → PMF A) : (S × A → ℝ) →L[ℝ] (S × A → ℝ) :=
  (smallBellmanQLinear P γ π).mkContinuous |γ| (norm_smallBellmanQLinear_le_abs P γ π)

lemma smallBellmanQOp_def (γ : ℝ) (π : S → PMF A) :
    smallBellmanQOp P γ π =
      (smallBellmanQLinear P γ π).mkContinuous |γ| (norm_smallBellmanQLinear_le_abs P γ π) :=
  (rfl)

/-- `smallBellmanQOp` agrees with `γ • ProbabilityTheory.saTransitionOp P π`. -/
lemma smallBellmanQOp_eq_smul_saTransitionOp (γ : ℝ) (π : S → PMF A) (f : S × A → ℝ) :
    smallBellmanQOp P γ π f = γ • ProbabilityTheory.saTransitionOp P π f := by
  rw [smallBellmanQOp_def, LinearMap.mkContinuous_apply, smallBellmanQLinear_def]; rfl

@[simp, grind =] lemma smallBellmanQOp_apply (γ : ℝ) (π : S → PMF A) (f : S × A → ℝ)
    (sa : S × A) : smallBellmanQOp P γ π f sa =
      γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * (∑ a' : A, (π s' a').toReal * f (s', a')) := by
  rw [smallBellmanQOp_eq_smul_saTransitionOp, Pi.smul_apply, smul_eq_mul,
    ProbabilityTheory.saTransitionOp_apply]
  simp_rw [Finset.mul_sum, mul_assoc]

/-- Linearity of $\mathcal{T}_{\mathrm{small}}$ on linear combinations. -/
theorem smallBellmanQOp_linear_comb (γ : ℝ) (π : S → PMF A) (α δ : ℝ) (u v : S × A → ℝ) :
    smallBellmanQOp P γ π (α • u + δ • v) =
      α • smallBellmanQOp P γ π u + δ • smallBellmanQOp P γ π v := by
  rw [map_add, map_smul, map_smul]

/-- Norm bound $\|\mathcal{T}_{\mathrm{small}} f\|_\infty \le \gamma \|f\|_\infty$ for
$\gamma \ge 0$. -/
theorem norm_smallBellmanQOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) (f : S × A → ℝ) :
    ‖smallBellmanQOp P γ π f‖ ≤ γ * ‖f‖ := by
  rw [smallBellmanQOp_eq_smul_saTransitionOp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ₀]
  exact mul_le_mul_of_nonneg_left (ProbabilityTheory.norm_saTransitionOp_le P π f) hγ₀

/-- For $\gamma \in [0, 1)$, $\mathcal{T}_{\mathrm{small}}$ is a $\gamma$-contraction. -/
theorem isNormContraction_smallBellmanQOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    IsNormContraction γ (smallBellmanQOp P γ π) :=
  isNormContraction_iff.mpr ⟨hγ₀, hγ₁, fun u v ↦ by
    rw [← map_sub]; exact norm_smallBellmanQOp_le P hγ₀ π (u - v)⟩

/-- Three-part additive decomposition of $\mathcal{T}_a(\beta)$ as
$r + \mathcal{T}_{\mathrm{small}} f + \beta A_\pi f$. -/
theorem modifiedRobustOp_eq_add_smallBellmanQOp (γ : ℝ) (π : S → PMF A) (β : ℝ) (f : S × A → ℝ) :
    modifiedRobustOp P r γ π β f =
      Function.uncurry r + smallBellmanQOp P γ π f + β • advantageOp π f := by
  rw [modifiedRobustOp_def]
  have hbell : bellmanExpQOp P r γ π f = Function.uncurry r + smallBellmanQOp P γ π f := by
    rw [bellmanExpQOp_def, smallBellmanQOp_eq_smul_saTransitionOp]
    exact ProbabilityTheory.randPolicyQBellmanOp_eq_uncurry_add_smul_saTransitionOp P r γ π f
  ext sa; simp only [hbell, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma norm_modifiedRobustOp_le_abs (γ : ℝ) (π : S → PMF A) (β : ℝ) (f : S × A → ℝ) :
    ‖modifiedRobustOp P r γ π β f‖ ≤ ‖Function.uncurry r‖ + (|γ| + 2 * |β|) * ‖f‖ := by
  have h0 : modifiedRobustOp P r γ π β 0 = Function.uncurry r := by
    ext ⟨s, a⟩; simp [modifiedRobustOp_apply]
  have h := norm_add_le (modifiedRobustOp P r γ π β 0)
    (modifiedRobustOp P r γ π β f - modifiedRobustOp P r γ π β 0)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add (by rw [h0])
    (by simpa only [sub_zero] using norm_modifiedRobustOp_sub_le_abs P r γ π β f 0))

/-- Norm bound $\|\mathcal{T}_a(\beta) f\|_\infty \le \|r\|_\infty +
(\gamma + 2 |\beta|) \|f\|_\infty$ for $\gamma \ge 0$. -/
theorem norm_modifiedRobustOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) (β : ℝ) (f : S × A → ℝ) :
    ‖modifiedRobustOp P r γ π β f‖ ≤ ‖Function.uncurry r‖ + (γ + 2 * |β|) * ‖f‖ := by
  simpa only [abs_of_nonneg hγ₀] using norm_modifiedRobustOp_le_abs P r γ π β f

/-- Boundedness of $\mathcal{T}_a(\beta)$ on norm-bounded subsets of $\mathcal{Q}$. -/
theorem isBounded_image_modifiedRobustOp (γ : ℝ) (π : S → PMF A) (β : ℝ)
    {s : Set (S × A → ℝ)} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (modifiedRobustOp P r γ π β '' s) := by
  rw [isBounded_iff_forall_norm_le] at hs ⊢; obtain ⟨C, hC⟩ := hs
  refine ⟨‖Function.uncurry r‖ + (|γ| + 2 * |β|) * max C 0, ?_⟩; rintro _ ⟨f, hf, rfl⟩
  exact (norm_modifiedRobustOp_le_abs P r γ π β f).trans <| add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((hC f hf).trans (le_max_left C 0)) (by positivity))

private lemma lipschitzWith_modifiedRobustOp_abs (γ : ℝ) (π : S → PMF A) (β : ℝ) :
    LipschitzWith ⟨|γ| + 2 * |β|, by positivity⟩ (modifiedRobustOp P r γ π β) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    change dist _ _ ≤ (|γ| + 2 * |β|) * dist u v
    simpa only [dist_eq_norm] using norm_modifiedRobustOp_sub_le_abs P r γ π β u v

/-- Lipschitz continuity of $\mathcal{T}_a(\beta)$ with constant $\gamma + 2 |\beta|$ for
$\gamma \ge 0$. -/
theorem lipschitzWith_modifiedRobustOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : S → PMF A) (β : ℝ) :
    LipschitzWith ⟨γ + 2 * |β|, by linarith [abs_nonneg β]⟩ (modifiedRobustOp P r γ π β) := by
  simpa only [abs_of_nonneg hγ₀] using lipschitzWith_modifiedRobustOp_abs P r γ π β

/-- Continuity of $\mathcal{T}_a(\beta) : \mathcal{Q} \to \mathcal{Q}$ for all $\gamma, \beta$. -/
theorem continuous_modifiedRobustOp (γ : ℝ) (π : S → PMF A) (β : ℝ) :
    Continuous (modifiedRobustOp P r γ π β) :=
  (lipschitzWith_modifiedRobustOp_abs P r γ π β).continuous

end SmallBellmanQOpAndModifiedRobustCont

/-! ### Schedule Conditions, Time-Varying Convergence, and Example 5.1.9 -/

section BetaSchedules
variable {S A : Type*} [Fintype S] [Fintype A]

/-- Bounded-advantage series summability when $\sum_j |\beta_j| < \infty$ and $|A_j| \le M$. -/
theorem summable_beta_mul_advantage {βSeq advSeq : ℕ → ℝ} {M : ℝ}
    (hβ : Summable (fun j ↦ |βSeq j|)) (hadv : ∀ j, |advSeq j| ≤ M) :
    Summable (fun j ↦ βSeq j * advSeq j) := by
  refine Summable.of_norm_bounded (hβ.mul_right (max M 0)) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ((hadv j).trans (le_max_left M 0)) (abs_nonneg _)

/-- Explicit `tsum` bound $\sum_{j=0}^\infty |\beta_j A_j| \le M \sum_{j=0}^\infty |\beta_j|$. -/
theorem tsum_abs_beta_mul_le {βSeq advSeq : ℕ → ℝ} {M : ℝ}
    (hβ : Summable (fun j ↦ |βSeq j|)) (hadv : ∀ j, |advSeq j| ≤ M) :
    (∑' j, |βSeq j * advSeq j|) ≤ M * ∑' j, |βSeq j| := by
  refine ((summable_beta_mul_advantage hβ hadv).abs.tsum_le_tsum (fun j ↦ ?_)
    (hβ.mul_left M)).trans_eq tsum_mul_left
  rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hadv j) (abs_nonneg _)

/-- Pointwise operator convergence $\mathcal{T}_a(\beta_{i,j}) f \to \mathcal{T}^\pi_Q f$ as
$\beta_{i,j} \to 0$. -/
theorem tendsto_modifiedRobustOp_of_tendsto_zero (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (π : S → PMF A) {ι : Type*} [Preorder ι] {βFam : ι → ℕ → ℝ} {j : ℕ}
    (hβ : Filter.Tendsto (fun i ↦ βFam i j) Filter.atTop (𝓝 0)) (f : S × A → ℝ) :
    Filter.Tendsto (fun i ↦ modifiedRobustOp P r γ π (βFam i j) f) Filter.atTop
      (𝓝 (bellmanExpQOp P r γ π f)) :=
  tendsto_pi_nhds.mpr fun sa ↦ by
    simpa [modifiedRobustOp_apply] using tendsto_const_nhds.add (hβ.mul_const (advantageOp π f sa))

/-- Iterated Modified Robust Stochastic Operator sequence under a per-iteration coefficient
schedule $\beta_k$: $q_0 \in \mathcal{Q}$, $q_{k+1} = \mathcal{T}_a(\beta_k) q_k$. -/
def modifiedRobustScheduleIter (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (π : S → PMF A)
    (βSeq : ℕ → ℝ) (q₀ : S × A → ℝ) : ℕ → S × A → ℝ
  | 0 => q₀
  | k + 1 => modifiedRobustOp P r γ π (βSeq k) (modifiedRobustScheduleIter P r γ π βSeq q₀ k)

@[simp, grind =] lemma modifiedRobustScheduleIter_zero (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (π : S → PMF A) (βSeq : ℕ → ℝ) (q₀ : S × A → ℝ) :
    modifiedRobustScheduleIter P r γ π βSeq q₀ 0 = q₀ := (rfl)

@[simp, grind =] lemma modifiedRobustScheduleIter_succ (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (π : S → PMF A) (βSeq : ℕ → ℝ) (q₀ : S × A → ℝ) (k : ℕ) :
    modifiedRobustScheduleIter P r γ π βSeq q₀ (k + 1) =
      modifiedRobustOp P r γ π (βSeq k) (modifiedRobustScheduleIter P r γ π βSeq q₀ k) := (rfl)

/-- Schedule convergence (`chapter4.tex:176–191`): whenever $\gamma \in [0, 1)$ and
$\beta_k \to 0$, the non-stationary iterates $q_{k+1} = \mathcal{T}_a(\beta_k) q_k$ converge in
norm to the exact Bellman fixed point $q_\pi$ for every initial $q_0 \in \mathcal{Q}$. -/
theorem tendsto_modifiedRobustScheduleIter (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) {βSeq : ℕ → ℝ}
    (hβ : Filter.Tendsto βSeq Filter.atTop (𝓝 0)) (q₀ : S × A → ℝ) :
    Filter.Tendsto (modifiedRobustScheduleIter P r γ π βSeq q₀) Filter.atTop
      (𝓝 (bellmanExpQFixedPoint P r hγ₀ hγ₁ π)) := by
  let qStar := bellmanExpQFixedPoint P r hγ₀ hγ₁ π
  let α : ℝ := (1 + γ) / 2
  have hα₀ : 0 ≤ α := by dsimp [α]; linarith
  have hα₁ : α < 1 := by dsimp [α]; linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hβ ((1 - γ) / 4) (by linarith)
  let e : ℕ → ℝ := fun m ↦ ‖modifiedRobustScheduleIter P r γ π βSeq q₀ (m + N) - qStar‖
  let d : ℕ → ℝ := fun m ↦ |βSeq (m + N)| * ‖advantageOp π qStar‖
  have hstep : ∀ m : ℕ, e (m + 1) ≤ d m + α * e m := fun m ↦ by
    let qk := modifiedRobustScheduleIter P r γ π βSeq q₀ (m + N)
    have hqStar : modifiedRobustOp P r γ π (βSeq (m + N)) qStar - qStar =
        βSeq (m + N) • advantageOp π qStar := by
      ext sa
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, modifiedRobustOp_apply,
        congr_fun (bellmanExpQOp_bellmanExpQFixedPoint P r hγ₀ hγ₁ π) sa]
      ring
    have htri := norm_add_le
      (modifiedRobustOp P r γ π (βSeq (m + N)) qk - modifiedRobustOp P r γ π (βSeq (m + N)) qStar)
      (modifiedRobustOp P r γ π (βSeq (m + N)) qStar - qStar)
    rw [sub_add_sub_cancel] at htri
    have h1 : ‖modifiedRobustOp P r γ π (βSeq (m + N)) qk -
        modifiedRobustOp P r γ π (βSeq (m + N)) qStar‖ ≤ α * e m := by
      have hdist := hN (m + N) (Nat.le_add_left N m)
      rw [Real.dist_eq, sub_zero] at hdist
      have hbd : γ + 2 * |βSeq (m + N)| ≤ α := by dsimp [α]; linarith
      exact (norm_modifiedRobustOp_sub_le P r hγ₀ π (βSeq (m + N)) qk qStar).trans
        (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
    have h2 : ‖modifiedRobustOp P r γ π (βSeq (m + N)) qStar - qStar‖ = d m := by
      rw [hqStar, norm_smul, Real.norm_eq_abs]
    dsimp only [e]
    rw [Nat.add_right_comm m 1 N, modifiedRobustScheduleIter_succ]
    exact htri.trans (by linarith)
  have hd : Filter.Tendsto d Filter.atTop (𝓝 0) := by
    have h0 := ((hβ.comp (Filter.tendsto_add_atTop_nat N)).abs).mul_const ‖advantageOp π qStar‖
    simpa [d] using h0
  have he : Filter.Tendsto e Filter.atTop (𝓝 0) :=
    tendsto_zero_of_contracting_step hα₀ hα₁ (fun _ ↦ norm_nonneg _) hstep hd
  exact tendsto_iff_norm_sub_tendsto_zero.mpr ((Filter.tendsto_add_atTop_iff_nat N).mp he)

/-- Summable step schedules $\sum_k |\beta_k| < \infty$ (or $\sum_k \beta_k < \infty$ with
$\beta_k \ge 0$) imply convergence of `modifiedRobustScheduleIter` to $q_\pi$. -/
theorem tendsto_modifiedRobustScheduleIter_of_summable (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) {βSeq : ℕ → ℝ} (hβ : Summable βSeq)
    (q₀ : S × A → ℝ) :
    Filter.Tendsto (modifiedRobustScheduleIter P r γ π βSeq q₀) Filter.atTop
      (𝓝 (bellmanExpQFixedPoint P r hγ₀ hγ₁ π)) :=
  tendsto_modifiedRobustScheduleIter P r hγ₀ hγ₁ π hβ.tendsto_atTop_zero q₀

/-- Along a decaying schedule $\beta_k \to 0$, the advantages of
`modifiedRobustScheduleIter` converge to $q_\pi(s, a) - v_\pi(s)$. -/
theorem tendsto_modifiedRobustScheduleIter_advantageOp (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) {βSeq : ℕ → ℝ}
    (hβ : Filter.Tendsto βSeq Filter.atTop (𝓝 0)) (q₀ : S × A → ℝ) (sa : S × A) :
    Filter.Tendsto (fun k ↦ advantageOp π (modifiedRobustScheduleIter P r γ π βSeq q₀ k) sa)
      Filter.atTop (𝓝 (bellmanExpQFixedPoint P r hγ₀ hγ₁ π sa -
        bellmanExpVFixedPoint P r hγ₀ hγ₁ π sa.1)) := by
  have hq := tendsto_modifiedRobustScheduleIter P r hγ₀ hγ₁ π hβ q₀
  have hnorm : Filter.Tendsto (fun k ↦ ‖advantageOp π
      (modifiedRobustScheduleIter P r γ π βSeq q₀ k) -
        advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π)‖) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_advantageOp_sub_le π _ _)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hq).const_mul (2 : ℝ))
  have hlim : Filter.Tendsto
      (fun k ↦ advantageOp π (modifiedRobustScheduleIter P r γ π βSeq q₀ k) sa) Filter.atTop
      (𝓝 (advantageOp π (bellmanExpQFixedPoint P r hγ₀ hγ₁ π) sa)) :=
    (tendsto_pi_nhds.mp (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm)) sa
  rwa [advantageOp_bellmanExpQFixedPoint] at hlim

/-- Inverse-power $\beta$-schedule $\beta_{k, j} = 1 / j^{k + 1}$. -/
def powerBetaSchedule (k j : ℕ) : ℝ := 1 / (j : ℝ) ^ (k + 1)

lemma powerBetaSchedule_def (k j : ℕ) : powerBetaSchedule k j = 1 / (j : ℝ) ^ (k + 1) := (rfl)

/-- For $k \ge 1$, the shifted series $j \mapsto \beta_{k, j + 1}$ is summable. -/
theorem summable_powerBetaSchedule {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun j : ℕ ↦ powerBetaSchedule k (j + 1)) :=
  ((Real.summable_one_div_nat_pow.mpr (by omega : 1 < k + 1)).comp_injective
    (add_left_injective 1)).congr fun _ ↦ by simp [powerBetaSchedule]

/-- For $j \ge 2$, $\lim_{k \to \infty} \beta_{k, j} = 0$. -/
theorem tendsto_powerBetaSchedule_zero {j : ℕ} (hj : 2 ≤ j) :
    Filter.Tendsto (fun k : ℕ ↦ powerBetaSchedule k j) Filter.atTop (𝓝 0) := by
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hinv_lt : (j : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < j))
  refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hj_pos.le) hinv_lt).comp
    (Filter.tendsto_add_atTop_nat 1)).congr fun k ↦ by simp [powerBetaSchedule, one_div, inv_pow]

/-- Boundary evaluation $\beta_{k, 1} = 1$ for every $k \in \mathbb{N}$. -/
@[simp, grind =] theorem powerBetaSchedule_one (k : ℕ) : powerBetaSchedule k 1 = 1 := by
  simp [powerBetaSchedule]

/-- Boundary counterexample at $j = 1$: $\beta_{k, 1} = 1$ does not converge to $0$. -/
theorem not_tendsto_powerBetaSchedule_one :
    ¬ Filter.Tendsto (fun k : ℕ ↦ powerBetaSchedule k 1) Filter.atTop (𝓝 0) := by
  simp only [powerBetaSchedule_one]; intro h
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h; norm_num at h10

/-- For every fixed operator index $i \in \mathbb{N}$, iterating $\mathcal{T}_a$ with the
inverse-power schedule $\beta_{i, j+1} = (j + 1)^{-(i+1)}$ converges to $q_\pi$. -/
theorem tendsto_modifiedRobustScheduleIter_powerBetaSchedule (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (i : ℕ) (q₀ : S × A → ℝ) :
    Filter.Tendsto (modifiedRobustScheduleIter P r γ π (fun j ↦ powerBetaSchedule i (j + 1)) q₀)
      Filter.atTop (𝓝 (bellmanExpQFixedPoint P r hγ₀ hγ₁ π)) := by
  refine tendsto_modifiedRobustScheduleIter P r hγ₀ hγ₁ π ?_ q₀
  refine squeeze_zero (fun j ↦ by rw [powerBetaSchedule_def]; positivity) (fun j ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [powerBetaSchedule_def]
  have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ (i + 1) := by
    simpa using pow_le_pow_right₀ h1 (Nat.le_add_left 1 i)
  have hle : 1 / ((j : ℝ) + 1) ^ (i + 1) ≤ 1 / ((j : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hpow
  simpa [Nat.cast_add, Nat.cast_one] using hle

end BetaSchedules

/-! ### Abstract Monotone Policy-Contraction Principle (`chapter4.tex:200–203`) -/

section MonotonePolicyOperators
variable {S A : Type*} [Fintype A] (Φ : A → (S → ℝ) → (S → ℝ))

/-- Abstract policy-weighted operator $(T^\pi_\Phi v)(s) = \sum_{a \in A} \pi(a \mid s)
(\Phi_a v)(s)$. -/
def monotonePolicyOp (π : S → PMF A) (v : S → ℝ) : S → ℝ :=
  fun s ↦ ∑ a : A, (π s a).toReal * Φ a v s

@[simp, grind =] lemma monotonePolicyOp_apply (π : S → PMF A) (v : S → ℝ) (s : S) :
    monotonePolicyOp Φ π v s = ∑ a : A, (π s a).toReal * Φ a v s := (rfl)

/-- Abstract optimality operator $(T^*_\Phi v)(s) = \max_{a \in A} (\Phi_a v)(s)$. -/
def monotoneOptOp [Nonempty A] (v : S → ℝ) : S → ℝ :=
  fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦ Φ a v s)

@[simp, grind =] lemma monotoneOptOp_apply [Nonempty A] (v : S → ℝ) (s : S) :
    monotoneOptOp Φ v s = Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦ Φ a v s) := (rfl)

/-- Monotonicity of `monotonePolicyOp` when each $\Phi_a$ is monotonic. -/
theorem monotonePolicyOp_mono (hmono : ∀ a, Monotone (Φ a)) (π : S → PMF A) :
    Monotone (monotonePolicyOp Φ π) := fun _ _ huv s ↦
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hmono a huv s) ENNReal.toReal_nonneg

/-- Monotonicity of `monotoneOptOp` when each $\Phi_a$ is monotonic. -/
theorem monotoneOptOp_mono [Nonempty A] (hmono : ∀ a, Monotone (Φ a)) :
    Monotone (monotoneOptOp Φ) := fun _ v huv s ↦
  Finset.sup'_le Finset.univ_nonempty _ fun a ha ↦
    (hmono a huv s).trans (Finset.le_sup' (fun b : A ↦ Φ b v s) ha)

/-- Every policy-weighted operator is dominated pointwise by `monotoneOptOp`. -/
theorem monotonePolicyOp_le_monotoneOptOp [Nonempty A] (π : S → PMF A) (v : S → ℝ) :
    monotonePolicyOp Φ π v ≤ monotoneOptOp Φ v := fun s ↦
  (Finset.sum_le_sum (g := fun a ↦ (π s a).toReal * monotoneOptOp Φ v s) fun a _ ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' (fun b : A ↦ Φ b v s) (Finset.mem_univ a))
      ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])

variable [Fintype S]

/-- For $\gamma \in [0, 1)$, $\gamma$-Lipschitz $\Phi_a$ implies `monotonePolicyOp Φ π` is a
$\gamma$-contraction. -/
theorem isNormContraction_monotonePolicyOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) (π : S → PMF A) :
    IsNormContraction γ (monotonePolicyOp Φ π) := by
  refine isNormContraction_iff.mpr ⟨hγ₀, hγ₁, fun u v ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (u - v)))).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, monotonePolicyOp_apply, monotonePolicyOp_apply,
    ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (π s), one_mul]))
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hpt : |Φ a u s - Φ a v s| ≤ ‖Φ a u - Φ a v‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (Φ a u - Φ a v) s
  exact mul_le_mul_of_nonneg_left (hpt.trans (hlip a u v)) ENNReal.toReal_nonneg

/-- For $\gamma \in [0, 1)$, $\gamma$-Lipschitz $\Phi_a$ implies `monotoneOptOp Φ` is a
$\gamma$-contraction. -/
theorem isNormContraction_monotoneOptOp [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) : IsNormContraction γ (monotoneOptOp Φ) := by
  refine isNormContraction_iff.mpr ⟨hγ₀, hγ₁, fun u v ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (u - v)))).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, monotoneOptOp_apply, monotoneOptOp_apply]
  refine (abs_sup'_sub_sup'_le _ _).trans (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_)
  have hpt : |Φ a u s - Φ a v s| ≤ ‖Φ a u - Φ a v‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (Φ a u - Φ a v) s
  exact hpt.trans (hlip a u v)

/-- Unique policy value fixed point $v^\pi_\Phi$ of `monotonePolicyOp Φ π`. -/
def monotonePolicyFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) (π : S → PMF A) : S → ℝ :=
  (isNormContraction_monotonePolicyOp Φ hγ₀ hγ₁ hlip π).fixedPoint

lemma monotonePolicyFixedPoint_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) (π : S → PMF A) :
    monotonePolicyFixedPoint Φ hγ₀ hγ₁ hlip π =
      (isNormContraction_monotonePolicyOp Φ hγ₀ hγ₁ hlip π).fixedPoint := (rfl)

/-- Unique optimal value fixed point $v^*_\Phi$ of `monotoneOptOp Φ`. -/
def monotoneOptFixedPoint [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) : S → ℝ :=
  (isNormContraction_monotoneOptOp Φ hγ₀ hγ₁ hlip).fixedPoint

lemma monotoneOptFixedPoint_def [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) :
    monotoneOptFixedPoint Φ hγ₀ hγ₁ hlip =
      (isNormContraction_monotoneOptOp Φ hγ₀ hγ₁ hlip).fixedPoint := (rfl)

@[simp, grind =] theorem monotonePolicyOp_monotonePolicyFixedPoint {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) (π : S → PMF A) :
    monotonePolicyOp Φ π (monotonePolicyFixedPoint Φ hγ₀ hγ₁ hlip π) =
      monotonePolicyFixedPoint Φ hγ₀ hγ₁ hlip π :=
  (isNormContraction_monotonePolicyOp Φ hγ₀ hγ₁ hlip π).isFixedPt_fixedPoint

/-- Uniqueness of the fixed point $v^\pi_\Phi$ of `monotonePolicyOp Φ π`. -/
theorem monotonePolicyFixedPoint_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) (π : S → PMF A) {v : S → ℝ}
    (hv : monotonePolicyOp Φ π v = v) : v = monotonePolicyFixedPoint Φ hγ₀ hγ₁ hlip π :=
  (isNormContraction_monotonePolicyOp Φ hγ₀ hγ₁ hlip π).eq_fixedPoint_of_isFixedPt hv

@[simp, grind =] theorem monotoneOptOp_monotoneOptFixedPoint [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) :
    monotoneOptOp Φ (monotoneOptFixedPoint Φ hγ₀ hγ₁ hlip) =
      monotoneOptFixedPoint Φ hγ₀ hγ₁ hlip :=
  (isNormContraction_monotoneOptOp Φ hγ₀ hγ₁ hlip).isFixedPt_fixedPoint

/-- Uniqueness of the fixed point $v^*_\Phi$ of `monotoneOptOp Φ`. -/
theorem monotoneOptFixedPoint_unique [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) {v : S → ℝ}
    (hv : monotoneOptOp Φ v = v) : v = monotoneOptFixedPoint Φ hγ₀ hγ₁ hlip :=
  (isNormContraction_monotoneOptOp Φ hγ₀ hγ₁ hlip).eq_fixedPoint_of_isFixedPt hv

/-- Geometric iterate convergence $(T^\pi_\Phi)^{[n]} v_0 \to v^\pi_\Phi$. -/
theorem tendsto_iterate_monotonePolicyOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) (π : S → PMF A) (v₀ : S → ℝ) :
    Filter.Tendsto (fun n ↦ (monotonePolicyOp Φ π)^[n] v₀) Filter.atTop
      (𝓝 (monotonePolicyFixedPoint Φ hγ₀ hγ₁ hlip π)) :=
  (isNormContraction_monotonePolicyOp Φ hγ₀ hγ₁ hlip π).tendsto_iterate_fixedPoint v₀

/-- Geometric iterate convergence $(T^*_\Phi)^{[n]} v_0 \to v^*_\Phi$. -/
theorem tendsto_iterate_monotoneOptOp [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) (v₀ : S → ℝ) :
    Filter.Tendsto (fun n ↦ (monotoneOptOp Φ)^[n] v₀) Filter.atTop
      (𝓝 (monotoneOptFixedPoint Φ hγ₀ hγ₁ hlip)) :=
  (isNormContraction_monotoneOptOp Φ hγ₀ hγ₁ hlip).tendsto_iterate_fixedPoint v₀

/-- Monotone sub-solution verification: $v \le T^\pi_\Phi v \implies v \le v^\pi_\Phi$. -/
theorem le_monotonePolicyFixedPoint_of_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hmono : ∀ a, Monotone (Φ a)) (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖)
    (π : S → PMF A) {v : S → ℝ} (hv : v ≤ monotonePolicyOp Φ π v) :
    v ≤ monotonePolicyFixedPoint Φ hγ₀ hγ₁ hlip π :=
  have hit : ∀ n : ℕ, v ≤ (monotonePolicyOp Φ π)^[n] v :=
    Nat.rec le_rfl fun _ ih ↦ hv.trans ((monotonePolicyOp_mono Φ hmono π ih).trans_eq
      (Function.iterate_succ_apply' _ _ _).symm)
  fun s ↦ ge_of_tendsto'
    ((tendsto_pi_nhds.mp (tendsto_iterate_monotonePolicyOp Φ hγ₀ hγ₁ hlip π v)) s) (hit · s)

/-- Monotone super-solution verification: $T^\pi_\Phi w \le w \implies v^\pi_\Phi \le w$. -/
theorem monotonePolicyFixedPoint_le_of_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hmono : ∀ a, Monotone (Φ a)) (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖)
    (π : S → PMF A) {w : S → ℝ} (hw : monotonePolicyOp Φ π w ≤ w) :
    monotonePolicyFixedPoint Φ hγ₀ hγ₁ hlip π ≤ w :=
  have hit : ∀ n : ℕ, (monotonePolicyOp Φ π)^[n] w ≤ w :=
    Nat.rec le_rfl fun n ih ↦ (Function.iterate_succ_apply' _ n w).trans_le
      ((monotonePolicyOp_mono Φ hmono π ih).trans hw)
  fun s ↦ le_of_tendsto'
    ((tendsto_pi_nhds.mp (tendsto_iterate_monotonePolicyOp Φ hγ₀ hγ₁ hlip π w)) s) (hit · s)

/-- Optimality of $v^*_\Phi$: every policy fixed point satisfies $v^\pi_\Phi \le v^*_\Phi$. -/
theorem monotonePolicyFixedPoint_le_monotoneOptFixedPoint [Nonempty A] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hmono : ∀ a, Monotone (Φ a))
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) (π : S → PMF A) :
    monotonePolicyFixedPoint Φ hγ₀ hγ₁ hlip π ≤ monotoneOptFixedPoint Φ hγ₀ hγ₁ hlip :=
  monotonePolicyFixedPoint_le_of_le Φ hγ₀ hγ₁ hmono hlip π <|
    (monotonePolicyOp_le_monotoneOptOp Φ π _).trans_eq
      (monotoneOptOp_monotoneOptFixedPoint Φ hγ₀ hγ₁ hlip)

/-- Greedy policy attainment: the deterministic stationary greedy policy attains $v^*_\Phi$. -/
theorem monotonePolicyFixedPoint_greedyAction_eq [Nonempty A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hlip : ∀ a u v, ‖Φ a u - Φ a v‖ ≤ γ * ‖u - v‖) :
    monotonePolicyFixedPoint Φ hγ₀ hγ₁ hlip (fun s ↦
        PMF.pure (greedyAction (fun s a ↦ Φ a (monotoneOptFixedPoint Φ hγ₀ hγ₁ hlip) s) s)) =
      monotoneOptFixedPoint Φ hγ₀ hγ₁ hlip := by
  symm; apply monotonePolicyFixedPoint_unique Φ hγ₀ hγ₁ hlip; classical
  ext s; let vStar := monotoneOptFixedPoint Φ hγ₀ hγ₁ hlip; rw [monotonePolicyOp_apply]
  simp only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (apply_greedyAction (fun s₀ a ↦ Φ a vStar s₀) s).trans
    (congr_fun (monotoneOptOp_monotoneOptFixedPoint Φ hγ₀ hγ₁ hlip) s)

end MonotonePolicyOperators

section BellmanMonotoneInstantiation
variable {S A : Type*} [Fintype S] (P : S → A → PMF S) (r : S → A → ℝ)

/-- Action-indexed classical Bellman state-action evaluation family
$\Phi_a(v)(s) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) v(s')$. -/
def bellmanActionFamily (γ : ℝ) (a : A) (v : S → ℝ) : S → ℝ :=
  fun s ↦ ProbabilityTheory.bellmanActionVal P r γ v s a

lemma bellmanActionFamily_def (γ : ℝ) (a : A) (v : S → ℝ) :
    bellmanActionFamily P r γ a v = fun s ↦ ProbabilityTheory.bellmanActionVal P r γ v s a := (rfl)

/-- Each action slice of `bellmanActionFamily` is monotonic for $\gamma \ge 0$. -/
lemma bellmanActionFamily_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (a : A) :
    Monotone (bellmanActionFamily P r γ a) :=
  fun _ _ hvw s ↦ ProbabilityTheory.bellmanActionVal_mono P r hγ₀ hvw s a

/-- Each action slice of `bellmanActionFamily` is $\gamma$-Lipschitz in the supremum norm. -/
lemma norm_bellmanActionFamily_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (a : A) (u v : S → ℝ) :
    ‖bellmanActionFamily P r γ a u - bellmanActionFamily P r γ a v‖ ≤ γ * ‖u - v‖ := by
  have h := ProbabilityTheory.norm_policyBellmanOp_sub_le (fun s (_ : Unit) ↦ P s a)
    (fun s (_ : Unit) ↦ r s a) hγ₀ (fun _ ↦ ()) u v
  have heq : ∀ w : S → ℝ, ProbabilityTheory.policyBellmanOp (fun s (_ : Unit) ↦ P s a)
      (fun s (_ : Unit) ↦ r s a) γ (fun _ ↦ ()) w = bellmanActionFamily P r γ a w := by
    intro w; ext s
    rw [ProbabilityTheory.policyBellmanOp_def, bellmanActionFamily_def]
    dsimp only
    rw [ProbabilityTheory.bellmanActionVal_def, ProbabilityTheory.bellmanActionVal_def]
  rw [← heq u, ← heq v]
  exact h

variable [Fintype A]

/-- Instantiating `monotonePolicyOp` on `bellmanActionFamily` recovers `bellmanExpVOp`. -/
@[simp]
theorem monotonePolicyOp_bellmanActionFamily (γ : ℝ) (π : S → PMF A) :
    monotonePolicyOp (bellmanActionFamily P r γ) π = bellmanExpVOp P r γ π := by
  ext v s; rw [monotonePolicyOp_apply, bellmanExpVOp_apply_bellmanActionVal]
  simp only [bellmanActionFamily_def]

/-- Instantiating `monotoneOptOp` on `bellmanActionFamily` recovers `bellmanOptVOp`. -/
@[simp]
theorem monotoneOptOp_bellmanActionFamily [Nonempty A] (γ : ℝ) :
    monotoneOptOp (bellmanActionFamily P r γ) = bellmanOptVOp P r γ := by
  ext v s; rw [monotoneOptOp_apply, bellmanOptVOp_apply_bellmanActionVal]
  simp only [bellmanActionFamily_def]

/-- Instantiating `monotonePolicyFixedPoint` on `bellmanActionFamily` recovers
`bellmanExpVFixedPoint`. -/
theorem monotonePolicyFixedPoint_bellmanActionFamily {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) :
    monotonePolicyFixedPoint (bellmanActionFamily P r γ) hγ₀ hγ₁
      (norm_bellmanActionFamily_sub_le P r hγ₀) π =
      bellmanExpVFixedPoint P r hγ₀ hγ₁ π := by
  apply bellmanExpVFixedPoint_unique P r hγ₀ hγ₁ π
  rw [← monotonePolicyOp_bellmanActionFamily]
  exact monotonePolicyOp_monotonePolicyFixedPoint (bellmanActionFamily P r γ) hγ₀ hγ₁
    (norm_bellmanActionFamily_sub_le P r hγ₀) π

/-- Instantiating `monotoneOptFixedPoint` on `bellmanActionFamily` recovers
`bellmanOptVFixedPoint`. -/
theorem monotoneOptFixedPoint_bellmanActionFamily [Nonempty A] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    monotoneOptFixedPoint (bellmanActionFamily P r γ) hγ₀ hγ₁
      (norm_bellmanActionFamily_sub_le P r hγ₀) =
      bellmanOptVFixedPoint P r hγ₀ hγ₁ := by
  apply bellmanOptVFixedPoint_unique P r hγ₀ hγ₁
  rw [← monotoneOptOp_bellmanActionFamily]
  exact monotoneOptOp_monotoneOptFixedPoint (bellmanActionFamily P r γ) hγ₀ hγ₁
    (norm_bellmanActionFamily_sub_le P r hγ₀)

end BellmanMonotoneInstantiation

end Papers.arxiv_2410_03706
end
end
