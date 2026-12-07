module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Mitra,
   "A Simple Finite-Time Analysis of TD Learning with Linear Function Approximation",
   arXiv:2403.02476 (v2), https://arxiv.org/abs/2403.02476. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Papers.arxiv_2403_02476.TDAnalysis

/-!
# Inductive Iterate Boundedness and Finite-Time Mean-Square Convergence of TD(0)

This module formalizes the inductive boundedness and mean-square convergence analysis in
Section 3 (`\label{sec:analysis}`) of Aritra Mitra, *"A Simple Finite-Time Analysis of TD Learning
with Linear Function Approximation"* (`arXiv:2403.02476v2`):

1. **Base case on $[0, \tau]$ (Lemma `\ref{lemma:base}`)**:
   `norm_tdIterate_sub_le_of_le`, `norm_tdIterate_sub_sq_le_of_le`, and `tdSqErr_le_of_le` prove
   that for $\alpha \le \frac{1}{8\tau}$, the TD(0) iterates satisfy
   $\|\theta_k - \theta^*\|^2 \le B$ and $d_k \le B$ for all $k \le \tau$.
2. **$\tau$-step drift bound (Lemma `\ref{lemma:driftbnd}`)**:
   `tdDrift_sq_le` establishes $\mathbb{E}[\|\theta_t - \theta_{t-\tau}\|^2] \le
   40\alpha^2 \tau^2 B$ whenever $d_k \le B$ for all $k \le t$.
3. **Markov sampling disturbance bound (Lemma `\ref{lemma:mixing}`)**:
   `tdDisturbance_le` bounds $e_t \le 149\alpha \tau B$ for $t \ge \tau$.
4. **Uniform boundedness of iterates (Theorem `\ref{thm:ind_main}`, `\eqref{eqn:step-size}`)**:
   `tdSqErr_le_of_stepSize` and `exists_stepSize_factor_tdSqErr_le` establish $d_t \le B$ for all
   $t \ge 0$ with explicit universal constant $C = 338 \ge 8$.
5. **Linear mean-square convergence (Theorem `\ref{thm:mainbnd}`)**:
   `tdSqErr_succ_contract_le` and `tdSqErr_le_geometric_add` prove
   $d_{t+1} \le (1 - \alpha \omega(1 - \gamma)) d_t + 330 \alpha^2 \tau B$ and the unrolled
   geometric convergence rate for $t \ge \tau$.
6. **Non-vacuity on a concrete $2$-state irreducible aperiodic MDP**:
   `tdConvergence_hypotheses_inhabited` verifies that all hypotheses of Theorems
   `\ref{thm:ind_main}`, `\ref{thm:mainbnd}`, and `\ref{thm:avgiterate}` hold jointly on a
   non-degenerate $2$-state MDP.

## Main declarations

- `Papers.«arxiv-2403.02476».norm_tdIterate_sub_le_of_le`,
  `Papers.«arxiv-2403.02476».norm_tdIterate_sub_sq_le_of_le`,
  `Papers.«arxiv-2403.02476».tdSqErr_le_of_le`,
  `Papers.«arxiv-2403.02476».tdDrift_sq_le`,
  `Papers.«arxiv-2403.02476».tdDisturbance_le`,
  `Papers.«arxiv-2403.02476».tdSqErr_le_of_stepSize`,
  `Papers.«arxiv-2403.02476».exists_stepSize_factor_tdSqErr_le`,
  `Papers.«arxiv-2403.02476».tdSqErr_succ_contract_le`,
  `Papers.«arxiv-2403.02476».tdSqErr_le_geometric_add`,
  `Papers.«arxiv-2403.02476».tdConvergence_hypotheses_inhabited`.

## Source correspondence

- `main.tex` (Section 3, Lemma `\ref{lemma:base}`,
  Lemma `\ref{lemma:driftbnd}`, Lemma `\ref{lemma:mixing}`, Theorem `\ref{thm:ind_main}`,
  Theorem `\ref{thm:mainbnd}`, lines 189--335).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2403_02476

section InductiveConvergence

variable {S A : Type*} [Fintype S] [Fintype A]
  (M : FiniteMDP S A) (μ : S → A) {K : ℕ} (F : LinearFeatureMap S K)

private lemma integrable_finset_sum_td {α E ι : Type*} [NormedAddCommGroup E]
    {m₀ : MeasurableSpace α} {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_td {α E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m₀ : MeasurableSpace α} {μ : Measure α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [hfun, integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_td s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma sq_sum_le_card_mul_sum_sq_td {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa using hcs

private lemma two_mul_le_inv_mul_add_mul_td {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    2 * a * b ≤ (1 / c) * a ^ 2 + c * b ^ 2 := by
  have hsq : 0 ≤ (a - c * b) ^ 2 := sq_nonneg _
  have hle : (2 * a * b - c * b ^ 2) * c ≤ a ^ 2 := by nlinarith
  have hdiv : 2 * a * b - c * b ^ 2 ≤ a ^ 2 / c := (le_div_iff₀ hc).mpr hle
  linarith [show (1 / c) * a ^ 2 = a ^ 2 / c by ring]

private lemma one_add_two_mul_pow_lt_two {α : ℝ} (hα : 0 ≤ α) {τ : ℕ}
    (hstep : 8 * α * (τ : ℝ) ≤ 1) :
    (1 + 2 * α) ^ τ < 2 := by
  have hexp1 : 1 + 2 * α ≤ Real.exp (2 * α) := by
    linarith [Real.add_one_le_exp (2 * α)]
  have hpow_le : (1 + 2 * α) ^ τ ≤ Real.exp (2 * α * (τ : ℝ)) := by
    calc (1 + 2 * α) ^ τ ≤ (Real.exp (2 * α)) ^ τ :=
          pow_le_pow_left₀ (by linarith) hexp1 τ
      _ = Real.exp ((τ : ℝ) * (2 * α)) := (Real.exp_nat_mul (2 * α) τ).symm
      _ = Real.exp (2 * α * (τ : ℝ)) := by ring_nf
  have hquad : Real.exp (2 * α * (τ : ℝ)) ≤ Real.exp (1 / 4 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow4 : Real.exp (1 / 4 : ℝ) ^ 4 < (2 : ℝ) ^ 4 := by
    have heq : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    norm_num at hexp_lt ⊢
    linarith
  have hroot : Real.exp (1 / 4 : ℝ) < 2 := by
    by_contra! hle
    have hpow4' : (2 : ℝ) ^ 4 ≤ Real.exp (1 / 4 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hle 4
    linarith
  exact (hpow_le.trans hquad).trans_lt hroot

private lemma stepSize_338_props [DecidableEq S] {π : S → ℝ} (hπ : IsProbDist π) [NeZero K]
    {α : ℝ}
    (hstep : α ≤ F.minEig π * (1 - M.discount) / (338 * (mixingTimeTD M μ F π α : ℝ)))
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ α * (‖θ‖ + 1)}.Nonempty) :
    1 ≤ mixingTimeTD M μ F π α ∧
      338 * α * (mixingTimeTD M μ F π α : ℝ) ≤ F.minEig π * (1 - M.discount) ∧
      8 * α * (mixingTimeTD M μ F π α : ℝ) ≤ 1 ∧
      0 ≤ F.minEig π := by
  set τ : ℕ := mixingTimeTD M μ F π α
  have hτ_pos : 1 ≤ τ := one_le_mixingTimeTD M μ F hne
  have hτ_real_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ_pos
  have hstep338 : 338 * α * (τ : ℝ) ≤ F.minEig π * (1 - M.discount) := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 338 * (τ : ℝ))).mp hstep
    linarith
  have hω_le : F.minEig π ≤ 1 := F.minEig_le_one hπ
  have h1mγ_pos : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
  have h1mγ_le : 1 - M.discount ≤ 1 := by linarith [M.discount_pos]
  have hprod_le : F.minEig π * (1 - M.discount) ≤ 1 := by
    by_cases hω0 : 0 ≤ F.minEig π
    · exact (mul_le_mul hω_le h1mγ_le h1mγ_pos.le zero_le_one).trans_eq (mul_one 1)
    · push Not at hω0
      nlinarith
  have hω_nn : 0 ≤ F.minEig π := by
    obtain ⟨i₀, hi₀⟩ := F.exists_eigenvalue_eq_minEig π
    set hHerm := F.isHermitian_featureCov π
    set b := hHerm.eigenvectorBasis
    have hquad := F.dotProduct_featureCov_mulVec π (b i₀)
    have heig : (F.featureCov π) *ᵥ (fun k : Fin K ↦ b i₀ k) =
        hHerm.eigenvalues i₀ • (fun k : Fin K ↦ b i₀ k) := by
      simpa using hHerm.mulVec_eigenvectorBasis i₀
    rw [heig, dotProduct_smul, smul_eq_mul] at hquad
    have hdot : (fun k : Fin K ↦ b i₀ k) ⬝ᵥ (fun k : Fin K ↦ b i₀ k) = 1 := by
      change ⟪b i₀, b i₀⟫ = 1
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i₀, one_pow]
    rw [hdot, mul_one, hi₀] at hquad
    have h0 : 0 ≤ LinearFeatureMap.dNormSq π (F.approxValue (b i₀)) :=
      LinearFeatureMap.dNormSq_nonneg hπ.nonneg _
    linarith
  exact ⟨hτ_pos, hstep338, by linarith, hω_nn⟩

/-- **Lemma `\ref{lemma:base}` (Base case on $[0, \tau]$, norm form):**
if $0 \le \alpha$ and $8 \alpha \tau \le 1$ (with $\tau \ge 1$), then for all $k \le \tau$ and all
sample paths $\omega$, $\|\theta_k(\omega) - \theta^*\| \le 2 \|\theta_0 - \theta^*\| + \sigma$. -/
theorem norm_tdIterate_sub_le_of_le {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {α : ℝ} (hα : 0 ≤ α) {τ : ℕ} (hτ : 1 ≤ τ) (hstep : 8 * α * (τ : ℝ) ≤ 1)
    (θ₀ θStar : EuclideanSpace ℝ (Fin K)) {k : ℕ} (hk : k ≤ τ) (ω : ℕ → S) :
    ‖tdIterate M μ F α θ₀ k ω - θStar‖ ≤
      2 * ‖θ₀ - θStar‖ + tdSigma rBar θStar := by
  set σ : ℝ := tdSigma rBar θStar
  have hσ : 0 ≤ σ := by positivity [one_le_tdSigma rBar θStar]
  have hstep_each : ∀ m : ℕ,
      ‖tdIterate M μ F α θ₀ (m + 1) ω - θStar‖ ≤
        (1 + 2 * α) * ‖tdIterate M μ F α θ₀ m ω - θStar‖ + 4 * α * σ := by
    intro m
    have hsub : tdIterate M μ F α θ₀ (m + 1) ω - θStar =
        (tdIterate M μ F α θ₀ m ω - θStar) +
          α • tdDirection M μ F (tdIterate M μ F α θ₀ m ω) (ω m) (ω (m + 1)) := by
      simp [tdIterate_succ]; module
    have hnrm := norm_tdDirection_le_sub_sigma M μ F hR θStar
      (tdIterate M μ F α θ₀ m ω) (ω m) (ω (m + 1))
    calc ‖tdIterate M μ F α θ₀ (m + 1) ω - θStar‖
        ≤ ‖tdIterate M μ F α θ₀ m ω - θStar‖ +
            ‖α • tdDirection M μ F (tdIterate M μ F α θ₀ m ω) (ω m) (ω (m + 1))‖ := by
          rw [hsub]; exact norm_add_le _ _
      _ = ‖tdIterate M μ F α θ₀ m ω - θStar‖ +
            α * ‖tdDirection M μ F (tdIterate M μ F α θ₀ m ω) (ω m) (ω (m + 1))‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
      _ ≤ ‖tdIterate M μ F α θ₀ m ω - θStar‖ +
            α * (2 * ‖tdIterate M μ F α θ₀ m ω - θStar‖ + 4 * σ) := by
          gcongr
      _ = (1 + 2 * α) * ‖tdIterate M μ F α θ₀ m ω - θStar‖ + 4 * α * σ := by ring
  have hind : ∀ m : ℕ, ‖tdIterate M μ F α θ₀ m ω - θStar‖ ≤
      (1 + 2 * α) ^ m * ‖θ₀ - θStar‖ + 4 * α * σ * ∑ j ∈ Finset.range m, (1 + 2 * α) ^ j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc ‖tdIterate M μ F α θ₀ (m + 1) ω - θStar‖
          ≤ (1 + 2 * α) * ‖tdIterate M μ F α θ₀ m ω - θStar‖ + 4 * α * σ := hstep_each m
        _ ≤ (1 + 2 * α) * ((1 + 2 * α) ^ m * ‖θ₀ - θStar‖ +
              4 * α * σ * ∑ j ∈ Finset.range m, (1 + 2 * α) ^ j) + 4 * α * σ := by
            gcongr
        _ = (1 + 2 * α) ^ (m + 1) * ‖θ₀ - θStar‖ +
              4 * α * σ * ((∑ j ∈ Finset.range m, (1 + 2 * α) ^ (j + 1)) + 1) := by
            rw [pow_succ', Finset.mul_sum]
            have hsum : ∑ x ∈ Finset.range m, (1 + 2 * α) * (4 * α * σ * (1 + 2 * α) ^ x) =
                4 * α * σ * ∑ x ∈ Finset.range m, (1 + 2 * α) ^ (x + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [pow_succ']
              ring
            rw [mul_add, Finset.mul_sum, hsum]
            ring
        _ = (1 + 2 * α) ^ (m + 1) * ‖θ₀ - θStar‖ +
              4 * α * σ * ∑ j ∈ Finset.range (m + 1), (1 + 2 * α) ^ j := by
            rw [Finset.sum_range_succ', pow_zero]
  have h12_ge : (1 : ℝ) ≤ 1 + 2 * α := by linarith
  have hpow_le : (1 + 2 * α) ^ k ≤ (1 + 2 * α) ^ τ := pow_le_pow_right₀ h12_ge hk
  have hsum_le : ∑ j ∈ Finset.range k, (1 + 2 * α) ^ j ≤ (τ : ℝ) * (1 + 2 * α) ^ τ := by
    calc ∑ j ∈ Finset.range k, (1 + 2 * α) ^ j
        ≤ ∑ _j ∈ Finset.range k, (1 + 2 * α) ^ τ :=
          Finset.sum_le_sum fun j hj ↦
            pow_le_pow_right₀ h12_ge ((Finset.mem_range.mp hj).le.trans hk)
      _ = (k : ℝ) * (1 + 2 * α) ^ τ := by simp
      _ ≤ (τ : ℝ) * (1 + 2 * α) ^ τ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
  have hlt2 : (1 + 2 * α) ^ τ < 2 := one_add_two_mul_pow_lt_two hα hstep
  calc ‖tdIterate M μ F α θ₀ k ω - θStar‖
      ≤ (1 + 2 * α) ^ k * ‖θ₀ - θStar‖ + 4 * α * σ * ∑ j ∈ Finset.range k, (1 + 2 * α) ^ j :=
        hind k
    _ ≤ (1 + 2 * α) ^ τ * ‖θ₀ - θStar‖ + 4 * α * σ * ((τ : ℝ) * (1 + 2 * α) ^ τ) := by
        gcongr
    _ ≤ 2 * ‖θ₀ - θStar‖ + 4 * α * σ * ((τ : ℝ) * 2) := by
        gcongr
    _ = 2 * ‖θ₀ - θStar‖ + (8 * α * (τ : ℝ)) * σ := by ring
    _ ≤ 2 * ‖θ₀ - θStar‖ + 1 * σ := by gcongr
    _ = 2 * ‖θ₀ - θStar‖ + σ := by ring

/-- **Lemma `\ref{lemma:base}` (Squared pointwise bound on $[0, \tau]$):**
if $0 \le \alpha$ and $8 \alpha \tau \le 1$ (with $\tau \ge 1$), then for all $k \le \tau$ and all
sample paths $\omega$, $\|\theta_k(\omega) - \theta^*\|^2 \le B$. -/
theorem norm_tdIterate_sub_sq_le_of_le {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {α : ℝ} (hα : 0 ≤ α) {τ : ℕ} (hτ : 1 ≤ τ) (hstep : 8 * α * (τ : ℝ) ≤ 1)
    (θ₀ θStar : EuclideanSpace ℝ (Fin K)) {k : ℕ} (hk : k ≤ τ) (ω : ℕ → S) :
    ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2 ≤ tdBound θ₀ θStar rBar := by
  have hnrm := norm_tdIterate_sub_le_of_le M μ F hR hα hτ hstep θ₀ θStar hk ω
  have hsq : ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2 ≤
      (2 * ‖θ₀ - θStar‖ + tdSigma rBar θStar) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnrm 2
  have h1 : (2 * ‖θ₀ - θStar‖ + tdSigma rBar θStar) ^ 2 ≤
      8 * ‖θ₀ - θStar‖ ^ 2 + 2 * tdSigma rBar θStar ^ 2 := by
    nlinarith [sq_nonneg (2 * ‖θ₀ - θStar‖ - tdSigma rBar θStar)]
  have h2 : 8 * ‖θ₀ - θStar‖ ^ 2 + 2 * tdSigma rBar θStar ^ 2 ≤
      10 * max (‖θ₀ - θStar‖ ^ 2) (tdSigma rBar θStar ^ 2) := by
    have hm1 := le_max_left (‖θ₀ - θStar‖ ^ 2) (tdSigma rBar θStar ^ 2)
    have hm2 := le_max_right (‖θ₀ - θStar‖ ^ 2) (tdSigma rBar θStar ^ 2)
    linarith
  exact (hsq.trans h1).trans (h2.trans_eq (tdBound_def θ₀ θStar rBar).symm)

/-- **Lemma `\ref{lemma:base}` (Expectation form $d_k \le B$ for $k \le \tau$):**
if $0 \le \alpha$ and $8 \alpha \tau \le 1$, then $d_k \le B$ for all $k \le \tau$. -/
theorem tdSqErr_le_of_le [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν] {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {α : ℝ} (hα : 0 ≤ α) {τ : ℕ} (hstep : 8 * α * (τ : ℝ) ≤ 1)
    (θ₀ θStar : EuclideanSpace ℝ (Fin K)) {k : ℕ} (hk : k ≤ τ) :
    tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar k ≤
      tdBound θ₀ θStar rBar := by
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  have hP_prob : IsProbabilityMeasure P_path := inferInstance
  set B : ℝ := tdBound θ₀ θStar rBar
  have hprob : P_path.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp only [tdSqErr_def, tdIterate_zero, integral_const, smul_eq_mul, hprob, one_mul]
    exact norm_sub_sq_le_tdBound θ₀ θStar rBar
  · have hint : Integrable (fun ω ↦ ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2) P_path :=
      (factorsThroughPrefix_comp (factorsThroughPrefix_tdIterate M μ F α θ₀ k)
        fun θ ↦ ‖θ - θStar‖ ^ 2).integrable
    have hle : ∫ ω, ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2 ∂P_path ≤ ∫ _ : ℕ → S, B ∂P_path :=
      integral_mono hint (integrable_const B) fun ω ↦
        norm_tdIterate_sub_sq_le_of_le M μ F hR hα hτ hstep θ₀ θStar hk ω
    rw [integral_const, smul_eq_mul, hprob, one_mul] at hle
    exact hle

/-- **Lemma `\ref{lemma:driftbnd}` ($\tau$-step drift bound):**
for any $t \ge \tau$, if $d_k \le B$ for all $k \in \{t - \tau, \dots, t - 1\}$ (in particular if
$\forall k \le t, d_k \le B$), then
$$\mathbb{E}[\|\theta_t - \theta_{t-\tau}\|^2] \le 40 \alpha^2 \tau^2 B.$$ -/
theorem tdDrift_sq_le [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν] {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {α : ℝ} (hα : 0 ≤ α) (θ₀ θStar : EuclideanSpace ℝ (Fin K)) {t τ : ℕ} (ht : τ ≤ t)
    (hdk : ∀ k ≤ t, tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar k ≤
      tdBound θ₀ θStar rBar) :
    ∫ ω : ℕ → S,
        ‖tdIterate M μ F α θ₀ t ω - tdIterate M μ F α θ₀ (t - τ) ω‖ ^ 2
        ∂markovChainLaw ν (M.policyKernel μ) ≤
      40 * α ^ 2 * (τ : ℝ) ^ 2 * tdBound θ₀ θStar rBar := by
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  have hP_prob : IsProbabilityMeasure P_path := inferInstance
  set B : ℝ := tdBound θ₀ θStar rBar
  set σ : ℝ := tdSigma rBar θStar
  have hpt : ∀ ω : ℕ → S,
      ‖tdIterate M μ F α θ₀ t ω - tdIterate M μ F α θ₀ (t - τ) ω‖ ^ 2 ≤
        (τ : ℝ) * ∑ k ∈ Finset.Ico (t - τ) t,
          (8 * α ^ 2 * ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2 + 32 * α ^ 2 * σ ^ 2) := by
    intro ω
    have htelescope : tdIterate M μ F α θ₀ t ω - tdIterate M μ F α θ₀ (t - τ) ω =
        ∑ k ∈ Finset.Ico (t - τ) t,
          (tdIterate M μ F α θ₀ (k + 1) ω - tdIterate M μ F α θ₀ k ω) :=
      (Finset.sum_Ico_sub (fun k ↦ tdIterate M μ F α θ₀ k ω) (Nat.sub_le t τ)).symm
    have hnorm_sum :
        ‖tdIterate M μ F α θ₀ t ω - tdIterate M μ F α θ₀ (t - τ) ω‖ ≤
          ∑ k ∈ Finset.Ico (t - τ) t,
            (2 * α * ‖tdIterate M μ F α θ₀ k ω - θStar‖ + 4 * α * σ) := by
      rw [htelescope]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [tdIterate_succ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
      have hnrm := norm_tdDirection_le_sub_sigma M μ F hR θStar
        (tdIterate M μ F α θ₀ k ω) (ω k) (ω (k + 1))
      linarith [mul_le_mul_of_nonneg_left hnrm hα]
    have hsq_sum :
        ‖tdIterate M μ F α θ₀ t ω - tdIterate M μ F α θ₀ (t - τ) ω‖ ^ 2 ≤
          (∑ k ∈ Finset.Ico (t - τ) t,
            (2 * α * ‖tdIterate M μ F α θ₀ k ω - θStar‖ + 4 * α * σ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
    have hcs := sq_sum_le_card_mul_sum_sq_td
      (Finset.Ico (t - τ) t)
      (fun k ↦ 2 * α * ‖tdIterate M μ F α θ₀ k ω - θStar‖ + 4 * α * σ)
    have hcard : ((Finset.Ico (t - τ) t).card : ℝ) = (τ : ℝ) := by
      rw [Nat.card_Ico]; congr 1; omega
    rw [hcard] at hcs
    have hsum_le :
        ∑ k ∈ Finset.Ico (t - τ) t,
            (2 * α * ‖tdIterate M μ F α θ₀ k ω - θStar‖ + 4 * α * σ) ^ 2 ≤
          ∑ k ∈ Finset.Ico (t - τ) t,
            (8 * α ^ 2 * ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2 + 32 * α ^ 2 * σ ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ by
        nlinarith [sq_nonneg (2 * α * ‖tdIterate M μ F α θ₀ k ω - θStar‖ - 4 * α * σ)]
    exact (hsq_sum.trans hcs).trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg τ))
  have hlhs_int : Integrable
      (fun ω ↦ ‖tdIterate M μ F α θ₀ t ω - tdIterate M μ F α θ₀ (t - τ) ω‖ ^ 2) P_path :=
    (factorsThroughPrefix_comp2
      (factorsThroughPrefix_tdIterate M μ F α θ₀ t)
      (factorsThroughPrefix_mono (Nat.sub_le t τ)
        (factorsThroughPrefix_tdIterate M μ F α θ₀ (t - τ)))
      fun u v ↦ ‖u - v‖ ^ 2).integrable
  have hterm_int : ∀ k ∈ Finset.Ico (t - τ) t, Integrable
      (fun ω ↦ 8 * α ^ 2 * ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2 + 32 * α ^ 2 * σ ^ 2) P_path :=
    fun k _ ↦ ((factorsThroughPrefix_comp (factorsThroughPrefix_tdIterate M μ F α θ₀ k)
      fun θ ↦ ‖θ - θStar‖ ^ 2).integrable.const_mul (8 * α ^ 2)).add
      (integrable_const (32 * α ^ 2 * σ ^ 2))
  have hrhs_int : Integrable
      (fun ω ↦ (τ : ℝ) * ∑ k ∈ Finset.Ico (t - τ) t,
        (8 * α ^ 2 * ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2 + 32 * α ^ 2 * σ ^ 2)) P_path :=
    (integrable_finset_sum_td (Finset.Ico (t - τ) t) hterm_int).const_mul (τ : ℝ)
  have hint_mono := integral_mono hlhs_int hrhs_int hpt
  rw [integral_const_mul] at hint_mono
  have hsum_int := integral_finset_sum_td (Finset.Ico (t - τ) t) hterm_int
  have hprob : P_path.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hσ_le : σ ^ 2 ≤ B := tdSigma_sq_le_tdBound θ₀ θStar rBar
  have hterm_bd : ∀ k ∈ Finset.Ico (t - τ) t,
      ∫ ω, (8 * α ^ 2 * ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2 + 32 * α ^ 2 * σ ^ 2) ∂P_path ≤
        40 * α ^ 2 * B := by
    intro k hk
    have hk_le : k ≤ t := (Finset.mem_Ico.mp hk).2.le
    have hfk_int : Integrable (fun ω ↦ ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2) P_path :=
      (factorsThroughPrefix_comp (factorsThroughPrefix_tdIterate M μ F α θ₀ k)
        fun θ ↦ ‖θ - θStar‖ ^ 2).integrable
    rw [integral_add (hfk_int.const_mul (8 * α ^ 2)) (integrable_const (32 * α ^ 2 * σ ^ 2)),
      integral_const_mul, integral_const, smul_eq_mul, hprob, one_mul]
    have hdk_k : ∫ ω, ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2 ∂P_path ≤ B := hdk k hk_le
    nlinarith [sq_nonneg α]
  have hcard : ((Finset.Ico (t - τ) t).card : ℝ) = (τ : ℝ) := by
    rw [Nat.card_Ico]; congr 1; omega
  calc ∫ ω, ‖tdIterate M μ F α θ₀ t ω - tdIterate M μ F α θ₀ (t - τ) ω‖ ^ 2 ∂P_path
      ≤ (τ : ℝ) * ∑ k ∈ Finset.Ico (t - τ) t,
          ∫ ω,
            (8 * α ^ 2 * ‖tdIterate M μ F α θ₀ k ω - θStar‖ ^ 2 + 32 * α ^ 2 * σ ^ 2) ∂P_path := by
        rw [← hsum_int]; exact hint_mono
    _ ≤ (τ : ℝ) * ∑ _k ∈ Finset.Ico (t - τ) t, (40 * α ^ 2 * B) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_bd) (Nat.cast_nonneg τ)
    _ = 40 * α ^ 2 * (τ : ℝ) ^ 2 * B := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

/-- **Lemma `\ref{lemma:mixing}` (Markov sampling disturbance bound for $t \ge \tau_\alpha$):**
for any $t \ge \tau$, if $d_k \le B$ for all $k \le t$, then
$$e_t \le 149 \alpha \tau B.$$ -/
theorem tdDisturbance_le [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν] {π : S → ℝ} (hπ : IsProbDist π)
    {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    {α : ℝ} (hα : 0 < α) (θ₀ : EuclideanSpace ℝ (Fin K)) {t : ℕ}
    (ht : mixingTimeTD M μ F π α ≤ t)
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ α * (‖θ‖ + 1)}.Nonempty)
    (hdk : ∀ k ≤ t, tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar k ≤
      tdBound θ₀ θStar rBar) :
    tdDisturbance M μ F (markovChainLaw ν (M.policyKernel μ)) π α θ₀ θStar t ≤
      149 * α * (mixingTimeTD M μ F π α : ℝ) * tdBound θ₀ θStar rBar := by
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  have hP_prob : IsProbabilityMeasure P_path := inferInstance
  set τ : ℕ := mixingTimeTD M μ F π α
  set B : ℝ := tdBound θ₀ θStar rBar
  set σ : ℝ := tdSigma rBar θStar
  have hτ_pos : 1 ≤ τ := one_le_mixingTimeTD M μ F hne
  have hτ_real_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ_pos
  have hατ_pos : 0 < α * (τ : ℝ) := mul_pos hα hτ_real_pos
  have hB_nn : 0 ≤ B := (tdBound_pos θ₀ θStar rBar).le
  have hσ_le : σ ^ 2 ≤ B := tdSigma_sq_le_tdBound θ₀ θStar rBar
  have hprob : P_path.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  let θ_t : (ℕ → S) → EuclideanSpace ℝ (Fin K) := tdIterate M μ F α θ₀ t
  let θ_m : (ℕ → S) → EuclideanSpace ℝ (Fin K) := tdIterate M μ F α θ₀ (t - τ)
  let T₁ : (ℕ → S) → ℝ := fun ω ↦
    ⟪θ_t ω - θ_m ω,
      tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_t ω)⟫
  let T₂ : (ℕ → S) → ℝ := fun ω ↦
    ⟪θ_m ω - θStar,
      tdDirection M μ F (θ_m ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_m ω)⟫
  let T₃ : (ℕ → S) → ℝ := fun ω ↦
    ⟪θ_m ω - θStar,
      tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) -
        tdDirection M μ F (θ_m ω) (ω t) (ω (t + 1))⟫
  let T₄ : (ℕ → S) → ℝ := fun ω ↦
    ⟪θ_m ω - θStar, steadyTdDirection M μ F π (θ_m ω) - steadyTdDirection M μ F π (θ_t ω)⟫
  have hdecomp : ∀ ω : ℕ → S,
      ⟪θ_t ω - θStar,
        tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_t ω)⟫ =
        T₁ ω + T₂ ω + T₃ ω + T₄ ω := by
    intro ω
    have h1 : θ_t ω - θStar = (θ_t ω - θ_m ω) + (θ_m ω - θStar) := by module
    have h2 : tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_t ω) =
        (tdDirection M μ F (θ_m ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_m ω)) +
        ((tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) -
          tdDirection M μ F (θ_m ω) (ω t) (ω (t + 1))) +
         (steadyTdDirection M μ F π (θ_m ω) - steadyTdDirection M μ F π (θ_t ω))) := by module
    calc ⟪θ_t ω - θStar,
          tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_t ω)⟫
        = ⟪θ_t ω - θ_m ω,
            tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_t ω)⟫ +
          ⟪θ_m ω - θStar,
            tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) -
              steadyTdDirection M μ F π (θ_t ω)⟫ := by
          rw [h1, inner_add_left]
      _ = T₁ ω + (T₂ ω + (T₃ ω + T₄ ω)) := by
          congr 1; rw [h2, inner_add_right, inner_add_right]
      _ = T₁ ω + T₂ ω + T₃ ω + T₄ ω := by ring
  have hθt_fac : FactorsThroughPrefix (t + 1) θ_t :=
    factorsThroughPrefix_mono (Nat.le_succ t) (factorsThroughPrefix_tdIterate M μ F α θ₀ t)
  have hθm_fac : FactorsThroughPrefix (t - τ + 1) θ_m :=
    factorsThroughPrefix_mono (Nat.le_succ (t - τ))
      (factorsThroughPrefix_tdIterate M μ F α θ₀ (t - τ))
  have hθm_fac_t1 : FactorsThroughPrefix (t + 1) θ_m :=
    factorsThroughPrefix_mono (by omega : t - τ + 1 ≤ t + 1) hθm_fac
  have htr_fac : FactorsThroughPrefix (t + 1) (fun ω : ℕ → S ↦ (ω t, ω (t + 1))) :=
    factorsThroughPrefix_comp2 (factorsThroughPrefix_eval (Nat.le_succ t))
      (factorsThroughPrefix_eval le_rfl) Prod.mk
  have hT₁_int : Integrable T₁ P_path :=
    (factorsThroughPrefix_comp3 hθt_fac hθm_fac_t1 htr_fac
      fun u v ab ↦ ⟪u - v, tdDirection M μ F u ab.1 ab.2 - steadyTdDirection M μ F π u⟫).integrable
  have hT₂_int : Integrable T₂ P_path :=
    (factorsThroughPrefix_comp2 hθm_fac_t1 htr_fac
      fun v ab ↦
        ⟪v - θStar, tdDirection M μ F v ab.1 ab.2 - steadyTdDirection M μ F π v⟫).integrable
  have hT₃_int : Integrable T₃ P_path :=
    (factorsThroughPrefix_comp3 hθt_fac hθm_fac_t1 htr_fac
      fun u v ab ↦
        ⟪v - θStar, tdDirection M μ F u ab.1 ab.2 - tdDirection M μ F v ab.1 ab.2⟫).integrable
  have hT₄_int : Integrable T₄ P_path :=
    (factorsThroughPrefix_comp2 hθt_fac hθm_fac_t1
      fun u v ↦ ⟪v - θStar, steadyTdDirection M μ F π v - steadyTdDirection M μ F π u⟫).integrable
  have hdrift_int : Integrable (fun ω ↦ ‖θ_t ω - θ_m ω‖ ^ 2) P_path :=
    (factorsThroughPrefix_comp2 hθt_fac hθm_fac_t1 fun u v ↦ ‖u - v‖ ^ 2).integrable
  have hdm_int : Integrable (fun ω ↦ ‖θ_m ω - θStar‖ ^ 2) P_path :=
    (factorsThroughPrefix_comp hθm_fac_t1 fun v ↦ ‖v - θStar‖ ^ 2).integrable
  have hdrift_bd := tdDrift_sq_le M μ F ν hR hα.le θ₀ θStar ht hdk
  have hdm_bd : ∫ ω, ‖θ_m ω - θStar‖ ^ 2 ∂P_path ≤ B := hdk (t - τ) (Nat.sub_le t τ)
  have hlip_bd : ∀ T : (ℕ → S) → ℝ, Integrable T P_path →
      (∀ ω, T ω ≤ 2 * ‖θ_m ω - θStar‖ * ‖θ_t ω - θ_m ω‖) →
      ∫ ω, T ω ∂P_path ≤ 41 * α * (τ : ℝ) * B := by
    intro T hT_int hT_lip
    let R : (ℕ → S) → ℝ := fun ω ↦
      (1 / (α * (τ : ℝ))) * ‖θ_t ω - θ_m ω‖ ^ 2 + α * (τ : ℝ) * ‖θ_m ω - θStar‖ ^ 2
    have hR_int : Integrable R P_path :=
      (hdrift_int.const_mul (1 / (α * (τ : ℝ)))).add (hdm_int.const_mul (α * (τ : ℝ)))
    have hmono := integral_mono hT_int hR_int fun ω ↦
      (hT_lip ω).trans (by
        have hy := two_mul_le_inv_mul_add_mul_td hατ_pos ‖θ_t ω - θ_m ω‖ ‖θ_m ω - θStar‖
        dsimp only [R]; linarith)
    dsimp only [R] at hmono
    rw [integral_add (hdrift_int.const_mul _) (hdm_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have hterm1 : (1 / (α * (τ : ℝ))) * ∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path ≤
        40 * α * (τ : ℝ) * B := by
      have hmul := mul_le_mul_of_nonneg_left hdrift_bd (by positivity : 0 ≤ 1 / (α * (τ : ℝ)))
      have hne0 : α ≠ 0 := hα.ne'
      have hτ0 : (τ : ℝ) ≠ 0 := hτ_real_pos.ne'
      calc (1 / (α * (τ : ℝ))) * ∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path
          ≤ (1 / (α * (τ : ℝ))) * (40 * α ^ 2 * (τ : ℝ) ^ 2 * B) := hmul
        _ = 40 * α * (τ : ℝ) * B := by field_simp
    have hterm2 : α * (τ : ℝ) * ∫ ω, ‖θ_m ω - θStar‖ ^ 2 ∂P_path ≤ α * (τ : ℝ) * B :=
      mul_le_mul_of_nonneg_left hdm_bd hατ_pos.le
    linarith
  have hT₁_bd : ∫ ω, T₁ ω ∂P_path ≤ 64 * α * (τ : ℝ) * B := by
    let R₁ : (ℕ → S) → ℝ := fun ω ↦
      (1 / (2 * α * (τ : ℝ))) * ‖θ_t ω - θ_m ω‖ ^ 2 +
        α * (τ : ℝ) * (12 * ‖θ_t ω - θStar‖ ^ 2 + 32 * σ ^ 2)
    have hT₁_pt : ∀ ω : ℕ → S, T₁ ω ≤ R₁ ω := by
      intro ω
      have hcs : T₁ ω ≤ ‖θ_t ω - θ_m ω‖ *
          ‖tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_t ω)‖ :=
        real_inner_le_norm _ _
      have hyoung := two_mul_le_inv_mul_add_mul_td hατ_pos ‖θ_t ω - θ_m ω‖
        ‖tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_t ω)‖
      have hdiff_sq :
          ‖tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_t ω)‖ ^ 2 ≤
            2 * (‖tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1))‖ ^ 2 +
              ‖steadyTdDirection M μ F π (θ_t ω)‖ ^ 2) := by
        have htri := norm_sub_le (tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)))
          (steadyTdDirection M μ F π (θ_t ω))
        have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1))‖ -
          ‖steadyTdDirection M μ F π (θ_t ω)‖)]
      have hg1 : ‖tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1))‖ ^ 2 ≤
          8 * ‖θ_t ω - θStar‖ ^ 2 + 32 * σ ^ 2 := by
        have hn := norm_tdDirection_le_sub_sigma M μ F hR θStar (θ_t ω) (ω t) (ω (t + 1))
        have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
        nlinarith [sq_nonneg (2 * ‖θ_t ω - θStar‖ - 4 * σ)]
      have hg2 : ‖steadyTdDirection M μ F π (θ_t ω)‖ ^ 2 ≤ 4 * ‖θ_t ω - θStar‖ ^ 2 := by
        have hn := norm_steadyTdDirection_le M μ F hπ hStar (θ_t ω)
        have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
        linarith
      have hdiv_eq : (1 / (α * (τ : ℝ))) * ‖θ_t ω - θ_m ω‖ ^ 2 =
          2 * ((1 / (2 * α * (τ : ℝ))) * ‖θ_t ω - θ_m ω‖ ^ 2) := by ring
      dsimp only [R₁]
      nlinarith [hατ_pos]
    have hdt_int : Integrable (fun ω ↦ ‖θ_t ω - θStar‖ ^ 2) P_path :=
      (factorsThroughPrefix_comp hθt_fac fun u ↦ ‖u - θStar‖ ^ 2).integrable
    have hR₁_int : Integrable R₁ P_path :=
      (hdrift_int.const_mul (1 / (2 * α * (τ : ℝ)))).add
        (((hdt_int.const_mul 12).add (integrable_const (32 * σ ^ 2))).const_mul (α * (τ : ℝ)))
    have hmono := integral_mono hT₁_int hR₁_int hT₁_pt
    have h1 := integral_add (hdrift_int.const_mul (1 / (2 * α * (τ : ℝ))))
      (((hdt_int.const_mul 12).add (integrable_const (32 * σ ^ 2))).const_mul (α * (τ : ℝ)))
    have h2 := integral_add (hdt_int.const_mul 12) (integrable_const (32 * σ ^ 2))
    simp only [Pi.add_apply, integral_const_mul, integral_const, smul_eq_mul, hprob, one_mul]
      at h1 h2
    have hdt_bd : ∫ ω, ‖θ_t ω - θStar‖ ^ 2 ∂P_path ≤ B := hdk t le_rfl
    have hterm1 : (1 / (2 * α * (τ : ℝ))) * ∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path ≤
        20 * α * (τ : ℝ) * B := by
      have hmul := mul_le_mul_of_nonneg_left hdrift_bd (by positivity : 0 ≤ 1 / (2 * α * (τ : ℝ)))
      have hne0 : α ≠ 0 := hα.ne'
      have hτ0 : (τ : ℝ) ≠ 0 := hτ_real_pos.ne'
      calc (1 / (2 * α * (τ : ℝ))) * ∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path
          ≤ (1 / (2 * α * (τ : ℝ))) * (40 * α ^ 2 * (τ : ℝ) ^ 2 * B) := hmul
        _ = 20 * α * (τ : ℝ) * B := by rw [one_div]; field_simp; ring
    have hterm2 : α * (τ : ℝ) *
        (12 * (∫ ω, ‖θ_t ω - θStar‖ ^ 2 ∂P_path) + 32 * σ ^ 2) ≤ 44 * α * (τ : ℝ) * B := by
      nlinarith [hατ_pos]
    have hmono' : ∫ ω, T₁ ω ∂P_path ≤
        (1 / (2 * α * (τ : ℝ))) * (∫ ω, ‖θ_t ω - θ_m ω‖ ^ 2 ∂P_path) +
          α * (τ : ℝ) * (12 * (∫ ω, ‖θ_t ω - θStar‖ ^ 2 ∂P_path) + 32 * σ ^ 2) := by
      simpa only [R₁, h1, h2] using hmono
    linarith
  have hT₃_bd : ∫ ω, T₃ ω ∂P_path ≤ 41 * α * (τ : ℝ) * B :=
    hlip_bd T₃ hT₃_int fun ω ↦ by
      have hcs : T₃ ω ≤ ‖θ_m ω - θStar‖ *
          ‖tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) -
            tdDirection M μ F (θ_m ω) (ω t) (ω (t + 1))‖ := real_inner_le_norm _ _
      have hlip := norm_tdDirection_sub_le M μ F (θ_t ω) (θ_m ω) (ω t) (ω (t + 1))
      calc T₃ ω ≤ ‖θ_m ω - θStar‖ * (2 * ‖θ_t ω - θ_m ω‖) :=
            hcs.trans (mul_le_mul_of_nonneg_left hlip (norm_nonneg _))
        _ = 2 * ‖θ_m ω - θStar‖ * ‖θ_t ω - θ_m ω‖ := by ring
  have hT₄_bd : ∫ ω, T₄ ω ∂P_path ≤ 41 * α * (τ : ℝ) * B :=
    hlip_bd T₄ hT₄_int fun ω ↦ by
      have hcs : T₄ ω ≤ ‖θ_m ω - θStar‖ *
          ‖steadyTdDirection M μ F π (θ_m ω) - steadyTdDirection M μ F π (θ_t ω)‖ :=
        real_inner_le_norm _ _
      have hlip := norm_steadyTdDirection_sub_le M μ F hπ (θ_m ω) (θ_t ω)
      rw [norm_sub_rev (θ_m ω) (θ_t ω)] at hlip
      calc T₄ ω ≤ ‖θ_m ω - θStar‖ * (2 * ‖θ_t ω - θ_m ω‖) :=
            hcs.trans (mul_le_mul_of_nonneg_left hlip (norm_nonneg _))
        _ = 2 * ‖θ_m ω - θStar‖ * ‖θ_t ω - θ_m ω‖ := by ring
  have hT₂_bd : ∫ ω, T₂ ω ∂P_path ≤ 3 * α * (τ : ℝ) * B := by
    set m : ℕ := t - τ
    have hmk : m + τ = t := Nat.sub_add_cancel ht
    have hce_eq : ∫ ω, P_path[T₂ | Filtration.piLE (m + 1)] ω ∂P_path = ∫ ω, T₂ ω ∂P_path :=
      integral_condExp (Filtration.piLE.le (m + 1))
    have hu_fac : FactorsThroughPrefix (m + 1) (fun ω ↦ θ_m ω - θStar) :=
      factorsThroughPrefix_comp hθm_fac (· - θStar)
    have hce := condExp_piLE_tdDirection M μ F π ν m hτ_pos hu_fac hθm_fac
    have hT₂_eq_ce :
        ∫ ω, T₂ ω ∂P_path =
          ∫ ω, ⟪θ_m ω - θStar,
            (∑ s : S, (M.policyMatrix μ ^ (τ - 1)) (ω (m + 1)) s •
              stateTdDirection M μ F (θ_m ω) s) -
              steadyTdDirection M μ F π (θ_m ω)⟫ ∂P_path := by
      rw [← hce_eq]
      refine integral_congr_ae ?_
      filter_upwards [hce] with ω hω
      simpa [T₂, hmk] using hω
    let R₂ : (ℕ → S) → ℝ := fun ω ↦ α * (2 * ‖θ_m ω - θStar‖ ^ 2 + σ ^ 2)
    have hce_pt : ∀ ω : ℕ → S,
        ⟪θ_m ω - θStar,
          (∑ s : S, (M.policyMatrix μ ^ (τ - 1)) (ω (m + 1)) s •
            stateTdDirection M μ F (θ_m ω) s) -
            steadyTdDirection M μ F π (θ_m ω)⟫ ≤ R₂ ω := by
      intro ω
      have hcs :
          ⟪θ_m ω - θStar,
            (∑ s : S, (M.policyMatrix μ ^ (τ - 1)) (ω (m + 1)) s •
              stateTdDirection M μ F (θ_m ω) s) -
              steadyTdDirection M μ F π (θ_m ω)⟫ ≤
            ‖θ_m ω - θStar‖ *
              ‖(∑ s : S, (M.policyMatrix μ ^ (τ - 1)) (ω (m + 1)) s •
                stateTdDirection M μ F (θ_m ω) s) -
                steadyTdDirection M μ F π (θ_m ω)‖ :=
        real_inner_le_norm _ _
      have hmix := norm_condExp_tdDirection_sub_le M μ F hne le_rfl (θ_m ω) (ω (m + 1))
      have htri : ‖θ_m ω‖ + 1 ≤ ‖θ_m ω - θStar‖ + 2 * σ := by
        have h1 : ‖θ_m ω‖ ≤ ‖θ_m ω - θStar‖ + ‖θStar‖ := by
          calc ‖θ_m ω‖ = ‖(θ_m ω - θStar) + θStar‖ := by rw [sub_add_cancel]
            _ ≤ ‖θ_m ω - θStar‖ + ‖θStar‖ := norm_add_le _ _
        linarith [one_le_tdSigma rBar θStar, norm_le_tdSigma rBar θStar]
      have hprod1 :
          ‖θ_m ω - θStar‖ *
            ‖(∑ s : S, (M.policyMatrix μ ^ (τ - 1)) (ω (m + 1)) s •
              stateTdDirection M μ F (θ_m ω) s) -
              steadyTdDirection M μ F π (θ_m ω)‖ ≤
            α * (‖θ_m ω - θStar‖ * (‖θ_m ω - θStar‖ + 2 * σ)) := by
        calc ‖θ_m ω - θStar‖ *
              ‖(∑ s : S, (M.policyMatrix μ ^ (τ - 1)) (ω (m + 1)) s •
                stateTdDirection M μ F (θ_m ω) s) -
                steadyTdDirection M μ F π (θ_m ω)‖
            ≤ ‖θ_m ω - θStar‖ * (α * (‖θ_m ω‖ + 1)) :=
              mul_le_mul_of_nonneg_left hmix (norm_nonneg _)
          _ ≤ ‖θ_m ω - θStar‖ * (α * (‖θ_m ω - θStar‖ + 2 * σ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri hα.le) (norm_nonneg _)
          _ = α * (‖θ_m ω - θStar‖ * (‖θ_m ω - θStar‖ + 2 * σ)) := by ring
      have hquad : ‖θ_m ω - θStar‖ * (‖θ_m ω - θStar‖ + 2 * σ) ≤
          2 * ‖θ_m ω - θStar‖ ^ 2 + σ ^ 2 := by
        nlinarith [sq_nonneg (‖θ_m ω - θStar‖ - σ)]
      dsimp only [R₂]
      exact (hcs.trans hprod1).trans (mul_le_mul_of_nonneg_left hquad hα.le)
    have hce_int : Integrable
        (fun ω ↦ ⟪θ_m ω - θStar,
          (∑ s : S, (M.policyMatrix μ ^ (τ - 1)) (ω (m + 1)) s •
            stateTdDirection M μ F (θ_m ω) s) -
            steadyTdDirection M μ F π (θ_m ω)⟫) P_path :=
      (factorsThroughPrefix_comp2 hθm_fac (factorsThroughPrefix_eval le_rfl)
        fun v s₁ ↦ ⟪v - θStar,
          (∑ s : S, (M.policyMatrix μ ^ (τ - 1)) s₁ s •
            stateTdDirection M μ F v s) - steadyTdDirection M μ F π v⟫).integrable
    have hR₂_int : Integrable R₂ P_path :=
      ((hdm_int.const_mul 2).add (integrable_const (σ ^ 2))).const_mul α
    have hmono := integral_mono hce_int hR₂_int hce_pt
    dsimp only [R₂] at hmono
    rw [integral_const_mul, integral_add (hdm_int.const_mul 2) (integrable_const (σ ^ 2)),
      integral_const_mul, integral_const, smul_eq_mul, hprob, one_mul] at hmono
    have h3αB : ∫ ω, T₂ ω ∂P_path ≤ 3 * α * B := by
      rw [hT₂_eq_ce]; nlinarith [hα]
    have h1_le_τ : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ_pos
    calc ∫ ω, T₂ ω ∂P_path ≤ 3 * α * B := h3αB
      _ ≤ (3 * α * B) * (τ : ℝ) := le_mul_of_one_le_right (by positivity) h1_le_τ
      _ = 3 * α * (τ : ℝ) * B := by ring
  have hsum_int :
      tdDisturbance M μ F P_path π α θ₀ θStar t =
        (∫ ω, T₁ ω ∂P_path) + (∫ ω, T₂ ω ∂P_path) +
          (∫ ω, T₃ ω ∂P_path) + (∫ ω, T₄ ω ∂P_path) := by
    have hfun : (fun ω ↦ ⟪θ_t ω - θStar,
        tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_t ω)⟫) =
        fun ω ↦ ((T₁ ω + T₂ ω) + T₃ ω) + T₄ ω := by
      ext ω; exact hdecomp ω
    have h1 := integral_add ((hT₁_int.add hT₂_int).add hT₃_int) hT₄_int
    have h2 := integral_add (hT₁_int.add hT₂_int) hT₃_int
    have h3 := integral_add hT₁_int hT₂_int
    simp only [Pi.add_apply] at h1 h2 h3
    change ∫ ω, ⟪θ_t ω - θStar,
      tdDirection M μ F (θ_t ω) (ω t) (ω (t + 1)) - steadyTdDirection M μ F π (θ_t ω)⟫ ∂P_path = _
    rw [hfun]
    linarith
  linarith

/-- **Theorem `\ref{thm:ind_main}` (Uniform iterate boundedness with explicit universal constant
$C = 338 \ge 8$):**
for any step-size $0 < \alpha \le \frac{\omega (1 - \gamma)}{338 \, \tau_\alpha}$, the TD(0)
iterates satisfy $d_t \le B$ for all $t \ge 0$. -/
theorem tdSqErr_le_of_stepSize [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν] {π : S → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) [NeZero K]
    {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    {α : ℝ} (hα : 0 < α)
    (hstep : α ≤ F.minEig π * (1 - M.discount) / (338 * (mixingTimeTD M μ F π α : ℝ)))
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ α * (‖θ‖ + 1)}.Nonempty)
    (θ₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ) :
    tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar t ≤
      tdBound θ₀ θStar rBar := by
  obtain ⟨hτ_pos, hstep338, hstep8, hω_nn⟩ := stepSize_338_props M μ F hπ hstep hne
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  set τ : ℕ := mixingTimeTD M μ F π α
  set ω_min : ℝ := F.minEig π
  set γ : ℝ := M.discount
  set B : ℝ := tdBound θ₀ θStar rBar
  have h1mγ_pos : 0 < 1 - γ := sub_pos.mpr M.discount_lt_one
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t ≤ τ
    · exact tdSqErr_le_of_le M μ F ν hR hα.le (τ := τ) hstep8 θ₀ θStar ht
    · push Not at ht
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      have hm_ge : τ ≤ m := by omega
      have ih_le : ∀ k ≤ m, tdSqErr M μ F P_path α θ₀ θStar k ≤ B :=
        fun k hk ↦ ih k (Nat.lt_succ_of_le hk)
      have hrec := tdSqErr_succ_le M μ F ν hπ.nonneg hstat hR hStar hα.le θ₀ m
      have hdist := tdDisturbance_le M μ F ν hπ hR hStar hα θ₀ hm_ge hne ih_le
      have hσ_le : tdSigma rBar θStar ^ 2 ≤ B := tdSigma_sq_le_tdBound θ₀ θStar rBar
      have hB_nn : 0 ≤ B := (tdBound_pos θ₀ θStar rBar).le
      have h1_le_τ : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ_pos
      have hdm_le : tdSqErr M μ F P_path α θ₀ θStar m ≤ B := ih_le m le_rfl
      have hcoeff_nn : 0 ≤ 1 - 2 * α * ω_min * (1 - γ) + 8 * α ^ 2 := by
        have hω_le : ω_min ≤ 1 := F.minEig_le_one hπ
        have h1mγ_le : 1 - γ ≤ 1 := by linarith [M.discount_pos]
        have hprod_le : ω_min * (1 - γ) ≤ 1 :=
          (mul_le_mul hω_le h1mγ_le h1mγ_pos.le zero_le_one).trans_eq (mul_one 1)
        have h2a : 2 * α * ω_min * (1 - γ) ≤ 2 * α := by
          have hmul := mul_le_mul_of_nonneg_left hprod_le (by linarith : 0 ≤ 2 * α)
          linarith
        nlinarith [hstep8, sq_nonneg α]
      calc tdSqErr M μ F P_path α θ₀ θStar (m + 1)
          ≤ (1 - 2 * α * ω_min * (1 - γ) + 8 * α ^ 2) * tdSqErr M μ F P_path α θ₀ θStar m +
              32 * α ^ 2 * tdSigma rBar θStar ^ 2 +
              2 * α * tdDisturbance M μ F P_path π α θ₀ θStar m := hrec
        _ ≤ (1 - 2 * α * ω_min * (1 - γ) + 8 * α ^ 2) * B + 32 * α ^ 2 * B +
              2 * α * (149 * α * (τ : ℝ) * B) := by gcongr
        _ = (1 - 2 * α * ω_min * (1 - γ) + 40 * α ^ 2 + 298 * α ^ 2 * (τ : ℝ)) * B := by ring
        _ ≤ (1 - 2 * α * ω_min * (1 - γ) + 40 * α ^ 2 * (τ : ℝ) +
              298 * α ^ 2 * (τ : ℝ)) * B := by
            have h40 : 40 * α ^ 2 ≤ 40 * α ^ 2 * (τ : ℝ) :=
              le_mul_of_one_le_right (by positivity) h1_le_τ
            gcongr
        _ = (1 - 2 * α * ω_min * (1 - γ) + α * (338 * α * (τ : ℝ))) * B := by ring
        _ ≤ (1 - 2 * α * ω_min * (1 - γ) + α * (ω_min * (1 - γ))) * B := by gcongr
        _ = (1 - α * ω_min * (1 - γ)) * B := by ring
        _ ≤ 1 * B := by
            have hpos : 0 ≤ α * ω_min * (1 - γ) := by positivity
            gcongr
            linarith
        _ = B := one_mul B

/-- **Theorem `\ref{thm:ind_main}` (Existential universal-constant statement):**
there exists a universal constant $C \ge 8$ (namely $C = 338$) such that for any step-size
$0 < \alpha \le \frac{\omega (1 - \gamma)}{C \tau_\alpha}$, $d_t \le B$ for all $t \ge 0$. -/
theorem exists_stepSize_factor_tdSqErr_le :
    ∃ C : ℝ, 8 ≤ C ∧
      ∀ {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
        (M : FiniteMDP S A) (μ : S → A) {K : ℕ} (F : LinearFeatureMap S K) [NeZero K]
        [MeasurableSpace S] [MeasurableSingletonClass S]
        (ν : Measure S) [IsProbabilityMeasure ν] {π : S → ℝ},
        IsProbDist π →
        IsStationaryMeasure (M.policyMatrix μ) π →
        ∀ {rBar : ℝ}, (∀ u : S, |M.policyReward μ u| ≤ rBar) →
        ∀ {θStar : EuclideanSpace ℝ (Fin K)}, steadyTdDirection M μ F π θStar = 0 →
        ∀ {α : ℝ}, 0 < α →
        α ≤ F.minEig π * (1 - M.discount) / (C * (mixingTimeTD M μ F π α : ℝ)) →
        {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
          ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
            steadyTdDirection M μ F π θ‖ ≤ α * (‖θ‖ + 1)}.Nonempty →
        ∀ (θ₀ : EuclideanSpace ℝ (Fin K)) (t : ℕ),
          tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar t ≤
            tdBound θ₀ θStar rBar := by
  refine ⟨338, by norm_num, ?_⟩
  intro S A _ _ _ M μ K F _ _ _ ν _ π hπ hstat rBar hR θStar hStar α hα hstep hne θ₀ t
  exact tdSqErr_le_of_stepSize M μ F ν hπ hstat hR hStar hα hstep hne θ₀ t

/-- **Theorem `\ref{thm:mainbnd}` (One-step linear contraction for $t \ge \tau_\alpha$):**
under the step-size condition of Theorem `\ref{thm:ind_main}` ($C = 338$), for all
$t \ge \tau_\alpha$,
$$d_{t+1} \le (1 - \alpha \omega (1 - \gamma)) d_t + 330 \, \alpha^2 \tau_\alpha B.$$ -/
theorem tdSqErr_succ_contract_le [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν] {π : S → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) [NeZero K]
    {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    {α : ℝ} (hα : 0 < α)
    (hstep : α ≤ F.minEig π * (1 - M.discount) / (338 * (mixingTimeTD M μ F π α : ℝ)))
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ α * (‖θ‖ + 1)}.Nonempty)
    (θ₀ : EuclideanSpace ℝ (Fin K)) {t : ℕ} (ht : mixingTimeTD M μ F π α ≤ t) :
    tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar (t + 1) ≤
      (1 - α * F.minEig π * (1 - M.discount)) *
          tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar t +
        330 * α ^ 2 * (mixingTimeTD M μ F π α : ℝ) * tdBound θ₀ θStar rBar := by
  obtain ⟨hτ_pos, hstep338, _, _⟩ := stepSize_338_props M μ F hπ hstep hne
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  set τ : ℕ := mixingTimeTD M μ F π α
  set ω_min : ℝ := F.minEig π
  set γ : ℝ := M.discount
  set B : ℝ := tdBound θ₀ θStar rBar
  have h1_le_τ : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ_pos
  have hdk : ∀ k ≤ t, tdSqErr M μ F P_path α θ₀ θStar k ≤ B :=
    fun k _ ↦ tdSqErr_le_of_stepSize M μ F ν hπ hstat hR hStar hα hstep hne θ₀ k
  have hrec := tdSqErr_succ_le M μ F ν hπ.nonneg hstat hR hStar hα.le θ₀ t
  have hdist := tdDisturbance_le M μ F ν hπ hR hStar hα θ₀ ht hne hdk
  have hσ_le : tdSigma rBar θStar ^ 2 ≤ B := tdSigma_sq_le_tdBound θ₀ θStar rBar
  have hB_nn : 0 ≤ B := (tdBound_pos θ₀ θStar rBar).le
  have hdt_nn : 0 ≤ tdSqErr M μ F P_path α θ₀ θStar t := tdSqErr_nonneg M μ F P_path α θ₀ θStar t
  have hlin_le : (1 - 2 * α * ω_min * (1 - γ) + 8 * α ^ 2) * tdSqErr M μ F P_path α θ₀ θStar t ≤
      (1 - α * ω_min * (1 - γ)) * tdSqErr M μ F P_path α θ₀ θStar t := by
    have hcoeff : 1 - 2 * α * ω_min * (1 - γ) + 8 * α ^ 2 ≤ 1 - α * ω_min * (1 - γ) := by
      have h8 : 8 * α ≤ ω_min * (1 - γ) := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoeff hdt_nn
  have h32 : 32 * α ^ 2 * tdSigma rBar θStar ^ 2 ≤ 32 * α ^ 2 * (τ : ℝ) * B := by
    have h1 : 32 * α ^ 2 * tdSigma rBar θStar ^ 2 ≤ 32 * α ^ 2 * B := by gcongr
    have h2 : 32 * α ^ 2 * B ≤ 32 * α ^ 2 * B * (τ : ℝ) :=
      le_mul_of_one_le_right (by positivity) h1_le_τ
    linarith
  have h2dist : 2 * α * tdDisturbance M μ F P_path π α θ₀ θStar t ≤
      298 * α ^ 2 * (τ : ℝ) * B := by
    have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 2 * α)
    linarith
  linarith

/-- **Theorem `\ref{thm:mainbnd}` (Unrolled geometric + $O(\alpha \tau B)$ convergence rate for
$t \ge \tau_\alpha$):**
for all $t \ge \tau_\alpha$,
$$d_t \le (1 - \alpha \omega (1 - \gamma))^{t - \tau_\alpha} B +
\frac{330 \, \alpha \tau_\alpha B}{\omega (1 - \gamma)}.$$ -/
theorem tdSqErr_le_geometric_add [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsProbabilityMeasure ν] {π : S → ℝ} (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure (M.policyMatrix μ) π) [NeZero K]
    {rBar : ℝ} (hR : ∀ u : S, |M.policyReward μ u| ≤ rBar)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTdDirection M μ F π θStar = 0)
    {α : ℝ} (hα : 0 < α)
    (hstep : α ≤ F.minEig π * (1 - M.discount) / (338 * (mixingTimeTD M μ F π α : ℝ)))
    (hne : {m : ℕ | 1 ≤ m ∧ ∀ k ≥ m, ∀ θ : EuclideanSpace ℝ (Fin K), ∀ s₁ : S,
      ‖(∑ s : S, (M.policyMatrix μ ^ (k - 1)) s₁ s • stateTdDirection M μ F θ s) -
        steadyTdDirection M μ F π θ‖ ≤ α * (‖θ‖ + 1)}.Nonempty)
    (θ₀ : EuclideanSpace ℝ (Fin K)) {t : ℕ} (ht : mixingTimeTD M μ F π α ≤ t) :
    tdSqErr M μ F (markovChainLaw ν (M.policyKernel μ)) α θ₀ θStar t ≤
      (1 - α * F.minEig π * (1 - M.discount)) ^ (t - mixingTimeTD M μ F π α) *
          tdBound θ₀ θStar rBar +
        330 * α * (mixingTimeTD M μ F π α : ℝ) * tdBound θ₀ θStar rBar /
          (F.minEig π * (1 - M.discount)) := by
  obtain ⟨hτ_pos, hstep338, _, _⟩ := stepSize_338_props M μ F hπ hstep hne
  set P_path : Measure (ℕ → S) := markovChainLaw ν (M.policyKernel μ)
  set τ : ℕ := mixingTimeTD M μ F π α
  set ρ : ℝ := 1 - α * F.minEig π * (1 - M.discount)
  set η : ℝ := 330 * α ^ 2 * (τ : ℝ) * tdBound θ₀ θStar rBar
  have hτ_real_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ_pos
  have hω_le : F.minEig π ≤ 1 := F.minEig_le_one hπ
  have h1mγ_pos : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
  have h1mγ_le : 1 - M.discount ≤ 1 := by linarith [M.discount_pos]
  have hωγ_pos : 0 < F.minEig π * (1 - M.discount) := by nlinarith
  have hρ_nn : 0 ≤ ρ := by
    have hprod_le : F.minEig π * (1 - M.discount) ≤ 1 :=
      (mul_le_mul hω_le h1mγ_le h1mγ_pos.le zero_le_one).trans_eq (mul_one 1)
    have h1_le_τ : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ_pos
    nlinarith
  have hη_eq : η = (α * F.minEig π * (1 - M.discount)) *
      (330 * α * (τ : ℝ) * tdBound θ₀ θStar rBar / (F.minEig π * (1 - M.discount))) := by
    have hω0 : F.minEig π ≠ 0 := left_ne_zero_of_mul hωγ_pos.ne'
    have hγ0 : 1 - M.discount ≠ 0 := right_ne_zero_of_mul hωγ_pos.ne'
    dsimp only [η]
    field_simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero =>
    rw [Nat.add_zero, pow_zero, one_mul]
    have hdτ : tdSqErr M μ F P_path α θ₀ θStar τ ≤ tdBound θ₀ θStar rBar :=
      tdSqErr_le_of_stepSize M μ F ν hπ hstat hR hStar hα hstep hne θ₀ τ
    have hrem_nn : 0 ≤ 330 * α * (τ : ℝ) * tdBound θ₀ θStar rBar /
        (F.minEig π * (1 - M.discount)) :=
      div_nonneg (by positivity [tdBound_pos θ₀ θStar rBar]) hωγ_pos.le
    linarith
  | succ m ih =>
    have hstep_m : tdSqErr M μ F P_path α θ₀ θStar (τ + m + 1) ≤
        ρ * tdSqErr M μ F P_path α θ₀ θStar (τ + m) + η :=
      tdSqErr_succ_contract_le M μ F ν hπ hstat hR hStar hα hstep hne θ₀
        (Nat.le_add_right τ m)
    rw [← Nat.add_assoc, pow_succ']
    calc tdSqErr M μ F P_path α θ₀ θStar (τ + m + 1)
        ≤ ρ * tdSqErr M μ F P_path α θ₀ θStar (τ + m) + η := hstep_m
      _ ≤ ρ * (ρ ^ m * tdBound θ₀ θStar rBar +
            330 * α * (τ : ℝ) * tdBound θ₀ θStar rBar / (F.minEig π * (1 - M.discount))) + η := by
          gcongr
          exact ih (Nat.le_add_right τ m)
      _ = (ρ * ρ ^ m) * tdBound θ₀ θStar rBar +
            (ρ * (330 * α * (τ : ℝ) * tdBound θ₀ θStar rBar /
              (F.minEig π * (1 - M.discount))) + η) := by ring
      _ = (ρ * ρ ^ m) * tdBound θ₀ θStar rBar +
            330 * α * (τ : ℝ) * tdBound θ₀ θStar rBar / (F.minEig π * (1 - M.discount)) := by
          rw [hη_eq]; ring

end InductiveConvergence

/-! ### 4. Joint Non-Vacuity on a Concrete Two-State MDP -/

section NonVacuity

private noncomputable def nvPhi : Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 fun _ ↦ 1
  | 1 => WithLp.toLp 2 fun _ ↦ 1 / 2

private noncomputable def nvFeatureMap : LinearFeatureMap (Fin 2) 1 where
  phi := nvPhi
  norm_sq_le_one := fun s ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    fin_cases s <;> simp [nvPhi]
    norm_num
  linearIndependent := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have h0 := congrFun hc 0
    rw [Fin.sum_univ_one] at h0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, nvPhi] at h0
    simpa using h0

private noncomputable def nvUnifPMF : PMF (Fin 2) :=
  ⟨fun _ ↦ (1 / 2 : ℝ≥0∞), by
    convert hasSum_fintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) using 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, one_div]
    exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm⟩

private lemma nvUnifPMF_apply (s : Fin 2) : nvUnifPMF s = 1 / 2 := rfl

private lemma nvUnifPMF_apply_toReal (s : Fin 2) : (nvUnifPMF s).toReal = 1 / 2 := by
  rw [nvUnifPMF_apply]
  norm_num

private noncomputable def nvMDP : FiniteMDP (Fin 2) (Fin 1) where
  transition _ _ := nvUnifPMF
  reward
    | 0, _ => 1
    | 1, _ => 0
  discount := 1 / 2
  discount_pos := by norm_num
  discount_lt_one := by norm_num

/-- **Joint satisfiability of all main-theorem hypotheses:**
on a non-degenerate $2$-state, $1$-action, $1$-feature discounted MDP with nonzero rewards
($R_\mu(0) = 1, R_\mu(1) = 0$) and distinct state features ($\phi(0) = 1, \phi(1) = 1/2$),
irreducibility, aperiodicity, strict positivity of $\pi$, projected Bellman root $\theta^*$,
two-sided reward bound $\bar{r} = 1$, and a strictly positive step-size
$\alpha \le \frac{\omega(1-\gamma)}{338\tau_\alpha}$ all hold jointly. -/
theorem tdConvergence_hypotheses_inhabited :
    ∃ (M : FiniteMDP (Fin 2) (Fin 1)) (μ : Fin 2 → Fin 1) (F : LinearFeatureMap (Fin 2) 1)
      (π : Fin 2 → ℝ) (θStar : EuclideanSpace ℝ (Fin 1)) (rBar α : ℝ),
      (M.policyMatrix μ).IsIrreducible ∧
      (M.policyMatrix μ).IsAperiodic ∧
      IsProbDist π ∧
      (∀ s : Fin 2, 0 < π s) ∧
      IsStationaryMeasure (M.policyMatrix μ) π ∧
      steadyTdDirection M μ F π θStar = 0 ∧
      0 < rBar ∧
      (∀ s : Fin 2, |M.policyReward μ s| ≤ rBar) ∧
      0 < α ∧
      α ≤ F.minEig π * (1 - M.discount) / (338 * (mixingTimeTD M μ F π α : ℝ)) := by
  let μ : Fin 2 → Fin 1 := fun _ ↦ 0
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP_entry : ∀ s s' : Fin 2, nvMDP.policyMatrix μ s s' = 1 / 2 := fun s s' ↦ by
    rw [FiniteMDP.policyMatrix_apply]
    exact nvUnifPMF_apply_toReal s'
  have hPrim : (nvMDP.policyMatrix μ).IsPrimitive := by
    refine ⟨fun s s' ↦ by rw [hP_entry]; norm_num, ⟨1, Nat.zero_lt_one, fun s s' ↦ ?_⟩⟩
    rw [pow_one, hP_entry]; norm_num
  obtain ⟨hIrr, hAp⟩ :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (nvMDP.policyMatrix μ)).mp hPrim
  have hπ_prob : IsProbDist π := ⟨fun _ ↦ by norm_num, by simp [π]⟩
  have hπ_pos : ∀ s : Fin 2, 0 < π s := fun _ ↦ by norm_num
  have hπ_stat : IsStationaryMeasure (nvMDP.policyMatrix μ) π := by
    ext s
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, π, hP_entry]
    norm_num
  let θStar := projectedBellmanParam nvMDP μ nvFeatureMap hπ_pos hπ_stat
  have hStar : steadyTdDirection nvMDP μ nvFeatureMap π θStar = 0 :=
    steadyTdDirection_projectedBellmanParam nvMDP μ nvFeatureMap hπ_pos hπ_stat
  have hω_pos : 0 < nvFeatureMap.minEig π := nvFeatureMap.minEig_pos hπ_pos
  have hγ_pos : 0 < 1 - nvMDP.discount := sub_pos.mpr nvMDP.discount_lt_one
  have hc_pos : 0 < nvFeatureMap.minEig π * (1 - nvMDP.discount) / 338 := by positivity
  obtain ⟨α, hα_pos, _, hα_bd⟩ :=
    exists_stepSize_mul_mixingTimeTD_le nvMDP μ nvFeatureMap hIrr hAp hπ_stat hπ_prob hc_pos
  have hτ_pos : (0 : ℝ) < (mixingTimeTD nvMDP μ nvFeatureMap π α : ℝ) := by
    have hne := mixingTimeTD_nonempty nvMDP μ nvFeatureMap hIrr hAp hπ_stat hπ_prob hα_pos
    exact_mod_cast one_le_mixingTimeTD nvMDP μ nvFeatureMap hne
  have hstep : α ≤ nvFeatureMap.minEig π * (1 - nvMDP.discount) /
      (338 * (mixingTimeTD nvMDP μ nvFeatureMap π α : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : α * (mixingTimeTD nvMDP μ nvFeatureMap π α : ℝ) * 338 ≤
        (nvFeatureMap.minEig π * (1 - nvMDP.discount) / 338) * 338 :=
      mul_le_mul_of_nonneg_right hα_bd (by norm_num)
    linarith [show (nvFeatureMap.minEig π * (1 - nvMDP.discount) / 338) * 338 =
      nvFeatureMap.minEig π * (1 - nvMDP.discount) by ring]
  refine ⟨nvMDP, μ, nvFeatureMap, π, θStar, 1, α,
    hIrr, hAp, hπ_prob, hπ_pos, hπ_stat, hStar, by norm_num, ?_, hα_pos, hstep⟩
  intro s
  fin_cases s <;> simp [FiniteMDP.policyReward_apply, nvMDP]

end NonVacuity

end Papers.arxiv_2403_02476
