module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Mitra,
   "A Simple Finite-Time Analysis of TD Learning with Linear Function Approximation",
   arXiv:2403.02476 (v1), https://arxiv.org/abs/2403.02476. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02476.TDAnalysis

/-!
# Counterexample for the One-Sided Reward Assumption in `arXiv:2403.02476v1`

This module formalizes a compiling counterexample on a genuine $3$-state, $1$-action, $1$-feature
irreducible and aperiodic discounted MDP demonstrating why the one-sided reward assumption
$R_\mu(s) \le \bar{r}$ stated in `main.tex` (Section 2, line 115)
must be strengthened to the two-sided bound $|R_\mu(s)| \le \bar{r}$ (see
`README.md#formalization-notes`).

## Main declarations

- `Papers.«arxiv-2403.02476».erratum_oneSidedReward_counterexample`

## Source correspondence

- `main.tex` (Section 2, line 115; Section 3, `\eqref{eqn:nrm}`,
  `\eqref{eqn:nrmbnd}`, and Lemma `\ref{lemma:base}`, lines 149--196).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2403_02476

section OneSidedRewardCounterexample

private noncomputable def cePhi : Fin 3 → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 fun _ ↦ 1
  | 1 => WithLp.toLp 2 fun _ ↦ 1 / 2
  | 2 => WithLp.toLp 2 fun _ ↦ -1 / 2

private noncomputable def ceFeatureMap : LinearFeatureMap (Fin 3) 1 where
  phi := cePhi
  norm_sq_le_one := fun s ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    fin_cases s <;> simp [cePhi] <;> norm_num
  linearIndependent := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have h0 := congrFun hc 0
    rw [Fin.sum_univ_one] at h0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cePhi] at h0
    simpa using h0

private def ceReward : Fin 3 → Fin 1 → ℝ
  | 0, _ => -100
  | 1, _ => 1
  | 2, _ => -199

private noncomputable def ceUnifPMF : PMF (Fin 3) :=
  ⟨fun _ ↦ (1 / 3 : ℝ≥0∞), by
    convert hasSum_fintype (fun _ : Fin 3 ↦ (1 / 3 : ℝ≥0∞)) using 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, one_div]
    exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm⟩

private lemma ceUnifPMF_apply (s : Fin 3) : ceUnifPMF s = 1 / 3 := rfl

private lemma ceUnifPMF_apply_toReal (s : Fin 3) : (ceUnifPMF s).toReal = 1 / 3 := by
  rw [ceUnifPMF_apply]
  norm_num

private noncomputable def ceMDP : FiniteMDP (Fin 3) (Fin 1) where
  transition _ _ := ceUnifPMF
  reward := ceReward
  discount := 1 / 2
  discount_pos := by norm_num
  discount_lt_one := by norm_num

/-- **Counterexample to `\eqref{eqn:nrm}`, `\eqref{eqn:nrmbnd}`, and Lemma `\ref{lemma:base}`
under the one-sided reward hypothesis `R_\mu(s) \le \bar{r}`:**
on a $3$-state, $1$-action, $1$-feature irreducible aperiodic discounted MDP with normalized
linearly independent features, unique stationary distribution $\pi(s) = 1/3$, projected Bellman
root $\theta^* = 0$, and reward upper bound $\bar{r} = 1 > 0$ satisfying $R_\mu(s) \le \bar{r}$
for all $s$, equations `\eqref{eqn:nrm}` and `\eqref{eqn:nrmbnd}` fail at $\theta = 0$, and
for $\alpha = \frac{1}{8\tau_\alpha} = \frac{1}{16}$ and $\theta_0 = 0$,
$\|\theta_1 - \theta^*\|^2 = \frac{625}{16} > 10 = B$, refuting Lemma `\ref{lemma:base}`. -/
theorem erratum_oneSidedReward_counterexample :
    ∃ (M : FiniteMDP (Fin 3) (Fin 1)) (μ : Fin 3 → Fin 1) (F : LinearFeatureMap (Fin 3) 1)
      (π : Fin 3 → ℝ) (θStar : EuclideanSpace ℝ (Fin 1)) (rBar α : ℝ),
      (M.policyMatrix μ).IsIrreducible ∧
      (M.policyMatrix μ).IsAperiodic ∧
      IsProbDist π ∧
      (∀ s : Fin 3, 0 < π s) ∧
      IsStationaryMeasure (M.policyMatrix μ) π ∧
      steadyTdDirection M μ F π θStar = 0 ∧
      0 < rBar ∧
      (∀ s : Fin 3, M.policyReward μ s ≤ rBar) ∧
      ¬ (‖tdDirection M μ F θStar 0 0‖ ≤ 2 * ‖θStar‖ + 2 * rBar) ∧
      ¬ (‖tdDirection M μ F θStar 0 0‖ ≤ 2 * ‖θStar - θStar‖ + 4 * tdSigma rBar θStar) ∧
      0 < α ∧
      α ≤ 1 / (8 * (mixingTimeTD M μ F π α : ℝ)) ∧
      ¬ (tdSqErr M μ F (markovChainLaw (Measure.dirac (0 : Fin 3)) (M.policyKernel μ))
          α θStar θStar 1 ≤ tdBound θStar θStar rBar) := by
  let μ : Fin 3 → Fin 1 := fun _ ↦ 0
  let π : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let θStar : EuclideanSpace ℝ (Fin 1) := 0
  let rBar : ℝ := 1
  let α : ℝ := 1 / 16
  have hP_entry : ∀ s s' : Fin 3, ceMDP.policyMatrix μ s s' = 1 / 3 := fun s s' ↦ by
    rw [FiniteMDP.policyMatrix_apply]
    exact ceUnifPMF_apply_toReal s'
  have hPrim : (ceMDP.policyMatrix μ).IsPrimitive := by
    refine ⟨fun s s' ↦ by rw [hP_entry]; norm_num, ⟨1, Nat.zero_lt_one, fun s s' ↦ ?_⟩⟩
    rw [pow_one, hP_entry]
    norm_num
  obtain ⟨hIrr, hAp⟩ :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic (ceMDP.policyMatrix μ)).mp hPrim
  have hπ_prob : IsProbDist π :=
    ⟨fun _ ↦ by norm_num, by simp [π]⟩
  have hπ_pos : ∀ s : Fin 3, 0 < π s := fun _ ↦ by norm_num
  have hπ_stat : IsStationaryMeasure (ceMDP.policyMatrix μ) π := by
    ext s
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, π, hP_entry]
    norm_num
  have hStar : steadyTdDirection ceMDP μ ceFeatureMap π θStar = 0 := by
    ext k
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    simp only [steadyTdDirection_def, stateTdDirection_def, tdDirection_def,
      FiniteMDP.policyReward_apply, hP_entry]
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ceMDP, ceReward, ceFeatureMap, cePhi, π, θStar, PiLp.zero_apply, inner_zero_right]
    norm_num
  have htd0s : ∀ s : Fin 3,
      tdDirection ceMDP μ ceFeatureMap θStar 0 s = (-100 : ℝ) • cePhi 0 := by
    intro s
    ext k
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    simp [tdDirection_def, FiniteMDP.policyReward_apply, θStar, ceMDP, ceReward,
      ceFeatureMap, cePhi]
  have htd0 : tdDirection ceMDP μ ceFeatureMap θStar 0 0 = (-100 : ℝ) • cePhi 0 := htd0s 0
  have hphi0_norm : ‖cePhi 0‖ = 1 := by
    have hsq : ‖cePhi 0‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [cePhi]
    nlinarith [norm_nonneg (cePhi 0)]
  have hnorm0 : ‖tdDirection ceMDP μ ceFeatureMap θStar 0 0‖ = 100 := by
    rw [htd0, norm_smul, Real.norm_eq_abs, hphi0_norm]
    norm_num
  have hSigma : tdSigma rBar θStar = 1 := by
    simp [tdSigma_def, rBar, θStar]
  have hBound : tdBound θStar θStar rBar = 10 := by
    simp [tdBound_def, hSigma, θStar]
  have hP_pow : ∀ m : ℕ, ∀ s₁ s : Fin 3, (ceMDP.policyMatrix μ ^ (m + 1)) s₁ s = 1 / 3 := by
    intro m
    induction m with
    | zero => intro s₁ s; rw [pow_one, hP_entry]
    | succ m ih =>
      intro s₁ s
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
      simp_rw [ih, hP_entry]
      norm_num
  have hmix_mem : 2 ∈ {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ θ : EuclideanSpace ℝ (Fin 1), ∀ s₁ : Fin 3,
      ‖(∑ s : Fin 3, (ceMDP.policyMatrix μ ^ (k - 1)) s₁ s •
        stateTdDirection ceMDP μ ceFeatureMap θ s) -
        steadyTdDirection ceMDP μ ceFeatureMap π θ‖ ≤ α * (‖θ‖ + 1)} := by
    refine ⟨by omega, fun k hk θ s₁ ↦ ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 1 = m + 1 := ⟨k - 2, by omega⟩
    have hsum_eq : (∑ s : Fin 3, (ceMDP.policyMatrix μ ^ (k - 1)) s₁ s •
        stateTdDirection ceMDP μ ceFeatureMap θ s) =
        steadyTdDirection ceMDP μ ceFeatureMap π θ := by
      rw [hm, steadyTdDirection_def]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hP_pow m s₁ s]
    rw [hsum_eq, sub_self, norm_zero]
    positivity
  have htau : mixingTimeTD ceMDP μ ceFeatureMap π α = 2 := by
    refine le_antisymm (Nat.sInf_le hmix_mem) (le_csInf ⟨2, hmix_mem⟩ fun t ht ↦ ?_)
    rcases ht with ⟨ht1, ht_bound⟩
    by_contra! hlt
    have ht_eq1 : t = 1 := by omega
    subst ht_eq1
    have hspec := ht_bound 1 le_rfl θStar 0
    have hpow0 : (∑ s : Fin 3, (ceMDP.policyMatrix μ ^ (1 - 1)) 0 s •
        stateTdDirection ceMDP μ ceFeatureMap θStar s) =
        stateTdDirection ceMDP μ ceFeatureMap θStar 0 := by
      simp [Matrix.one_apply]
    have hstate0 : stateTdDirection ceMDP μ ceFeatureMap θStar 0 = (-100 : ℝ) • cePhi 0 := by
      rw [stateTdDirection_def]
      simp only [hP_entry, htd0s, Fin.sum_univ_three, smul_smul]
      rw [← add_smul, ← add_smul]
      norm_num
    rw [hpow0, hstate0, hStar, sub_zero, norm_smul, Real.norm_eq_abs, hphi0_norm] at hspec
    dsimp only [θStar, α] at hspec
    norm_num at hspec
  refine ⟨ceMDP, μ, ceFeatureMap, π, θStar, rBar, α,
    hIrr, hAp, hπ_prob, hπ_pos, hπ_stat, hStar, by norm_num, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · intro s
    fin_cases s <;> dsimp only [rBar] <;>
      simp [FiniteMDP.policyReward_apply, ceMDP, ceReward] <;> norm_num
  · rw [hnorm0]
    simp [θStar, rBar]
    norm_num
  · rw [hnorm0, hSigma]
    simp [θStar]
    norm_num
  · rw [htau]
    norm_num [α]
  · let f : Fin 3 → ℝ := fun s ↦
      ‖α • tdDirection ceMDP μ ceFeatureMap θStar s 0 - θStar‖ ^ 2
    have hf_eq : (fun ω : ℕ → Fin 3 ↦
        ‖tdIterate ceMDP μ ceFeatureMap α θStar 1 ω - θStar‖ ^ 2) = fun ω ↦ f (ω 0) := by
      ext ω
      simp [f, tdIterate_succ, tdIterate_zero, tdDirection_def, θStar]
    have hsqerr_eq :
        tdSqErr ceMDP μ ceFeatureMap
            (markovChainLaw (Measure.dirac (0 : Fin 3)) (ceMDP.policyKernel μ))
            α θStar θStar 1 = 625 / 16 := by
      have hf_meas : Measurable f := Measurable.of_discrete
      rw [tdSqErr_def, hf_eq,
        ← integral_map (measurable_pi_apply 0).aemeasurable hf_meas.aestronglyMeasurable,
        Measure.markovChainLaw_map_eval, pow_zero, Kernel.one_def,
        Measure.dirac_bind Kernel.id.measurable, Kernel.id_apply,
        integral_dirac' f 0 hf_meas.stronglyMeasurable]
      simp only [f, θStar, sub_zero, htd0, norm_smul, Real.norm_eq_abs, hphi0_norm]
      norm_num [α]
    rw [hsqerr_eq, hBound]
    norm_num

end OneSidedRewardCounterexample

end Papers.arxiv_2403_02476
