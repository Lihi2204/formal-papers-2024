module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05300.OnlineSetting

/-!
# Horizon-Free (Anytime) UCB Primitives, Concentration, and Lemma 2 (Section II)

Formalization of Section II (`main.tex:145-413`) of Mevan Wijewardena and Michael J. Neely,
*Multi-Player Resource-Sharing Games with Fair Reward Allocation* (`arXiv:2402.05300v4`), under
standard Lean axioms.

## Main definitions

- `Papers.arxiv_2402_05300.anytimeUcbBonus`, `Papers.arxiv_2402_05300.anytimeUcbEstimate`,
  `Papers.arxiv_2402_05300.anytimeUcbEstimateVec`: anytime UCB bonus
  $\sqrt{2 \log(n_k(t)(n_k(t)+1)/\delta_t) / n_k(t)}$ and reward estimates $\tilde{E}_k(t)$.
- `Papers.arxiv_2402_05300.anytimeGradBoundD`: per-slot UCB gradient bound
  $D_t = C + 2 \sqrt{2 \log(t(t+1)/\delta_t)}$.
- `Papers.arxiv_2402_05300.timeAvgWorstCaseReward`: time-average worst-case expected reward
  $R^{\mathrm{worst}}(T) = \frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}[f^{\mathrm{worst}}(p(t))]$.
- `Papers.arxiv_2402_05300.anytimeGoodEvent`: single-slot good event $G_t$.
- `IsAnytimeUCBTrajectory`: sample-path specification of Algorithm 1, with initial $n$-slot
  deterministic exploration and time-varying
  $(\beta_t, \delta_t)$.

## Main results

- `Papers.arxiv_2402_05300.measureReal_anytimeGoodEvent_compl_le`:
  single-slot good-event union bound $\mathbb{P}(G_t^c) \le 2 n \delta_t$ in the pull-table model.
- `Papers.arxiv_2402_05300.lemma2_partA_ucbUtility_ge_maximinUtility`,
  `Papers.arxiv_2402_05300.lemma2_partB_norm_expectedUtilityGrad_sq_le`:
  Lemma 2.

See `OnlineAnytimeTimeIndexed`, `OnlineAnytime`, and `OnlineAnytimeRates` for the direct
time-indexed concentration bound, Theorem 1(a)–(b), and the concrete anytime UCB witness.

## Source correspondence

- Section II (`main.tex:145-210`), eqs.–.
- Lemma 2 (`\label{lemma:prel_lemma}`, `main.tex:225-259`).
- Algorithm 1 (`\label{algo:2}`, `main.tex:271-297`).
-/

public section

namespace Papers.arxiv_2402_05300

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Horizon-Free UCB Definitions and Trajectory API -/

/-- Horizon-free UCB bonus $\sqrt{\frac{2 \log(N(N+1)/\delta)}{N}}$ (`\eqref{eqn:til_e}`). -/
@[expose] noncomputable def anytimeUcbBonus (δ : ℝ) (N : ℕ) : ℝ :=
  √(2 * Real.log ((N : ℝ) * ((N : ℝ) + 1) / δ) / (N : ℝ))

/-- Horizon-free UCB reward estimate $\tilde{E}_k(t) = \bar{E}_k(t) +
\sqrt{\frac{2 \log(N(N+1)/\delta)}{N}}$ (`\eqref{eqn:til_e}`). -/
@[expose] noncomputable def anytimeUcbEstimate (Ebar δ : ℝ) (N : ℕ) : ℝ :=
  Ebar + anytimeUcbBonus δ N

/-- Vector of anytime UCB reward estimates at 0-indexed slot `t` (using 1-indexed confidence
parameter `δ (t + 1)`). -/
@[expose] noncomputable def anytimeUcbEstimateVec {n : ℕ} (α : ℕ → Fin n → ℕ)
    (W : ℕ → Fin n → ℝ) (δ : ℕ → ℝ) (t : ℕ) : Fin n → ℝ :=
  fun k ↦ anytimeUcbEstimate (empiricalMean α W t k) (δ (t + 1)) (pullCount α t k)

/-- Per-slot UCB gradient bound $D_t = C + 2 \sqrt{2 \log(t(t+1)/\delta_t)}$ for 1-indexed slot
`t` (`\eqref{eqn:d_def}`). -/
@[expose] noncomputable def anytimeGradBoundD (C : ℝ) (δ : ℕ → ℝ) (t : ℕ) : ℝ :=
  C + 2 * √(2 * Real.log ((t : ℝ) * ((t : ℝ) + 1) / δ t))

/-- Time-average worst-case expected reward $R^{\mathrm{worst}}(T) = \frac{1}{T} \sum_{t=0}^{T-1}
\mathbb{E}[f^{\mathrm{worst}}(\vec{p}(t))]$ (`\eqref{eqn:r_worst}`). -/
@[expose] noncomputable def timeAvgWorstCaseReward {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (m r T : ℕ) (E : Fin n → ℝ)
    (p : ℕ → Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, worstCaseUtility m r E (p t ω) ∂μ

/-- Single-slot good event $G_t$ (`\eqref{eqn:good_ev_1}`, `\eqref{eqn:good_ev_2}`): for every
resource $k$, $E_k < \tilde{E}_k(t)$ and
$\tilde{E}_k(t) - 2 \sqrt{\frac{2 \log(n_k(t)(n_k(t)+1)/\delta_t)}{n_k(t)}} < E_k$. -/
@[expose] def anytimeGoodEvent {n : ℕ} {Ω : Type*} (δt : ℝ) (E : Fin n → ℝ)
    (Etilde : Fin n → Ω → ℝ) (N : Fin n → Ω → ℕ) : Set Ω :=
  {ω | ∀ k : Fin n, E k < Etilde k ω ∧ Etilde k ω - 2 * anytimeUcbBonus δt (N k ω) < E k}

/-- Sample-path specification of **Algorithm 1** (`\label{algo:2}`, `main.tex:271-297`):
deterministic exploration over slots $0, \dots, n - 1$ covering every resource at least once,
arbitrary initialization $p(n) \in \Delta_{n, r}$, and anytime projected subgradient UCB updates
with time-varying step sizes $\beta_{t+1}$ over slots $n, \dots, T - 1$. -/
@[expose] def IsAnytimeUCBTrajectory {n : ℕ} {Ω : Type*} (m r T : ℕ) (β : ℕ → ℝ)
    (Etilde : ℕ → Ω → Fin n → ℝ) (p : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (x α : ℕ → Ω → Fin n → ℕ) : Prop :=
  (∀ t (ht : t < n), ∀ ω,
    α t ω ∈ actionSet n 1 r ∧ α t ω ⟨t, ht⟩ = 1 ∧ ∀ k, p t ω k = (α t ω k : ℝ)) ∧
  (∀ ω, p n ω ∈ hypersimplex n (r : ℝ)) ∧
  (∀ t, n ≤ t → t < T → ∀ ω, α t ω ∈ actionSet n 1 r) ∧
  (∀ t, n ≤ t → t < T → ∀ ω, x t ω ∈ actionSet n (m - 1) r) ∧
  (∀ t, n ≤ t → t < T → ∀ ω, ∀ y ∈ actionSet n (m - 1) r,
    ucbUtility (Etilde t ω) (p t ω) (x t ω) ≤ ucbUtility (Etilde t ω) (p t ω) y) ∧
  (∀ t, n ≤ t → t < T → ∀ ω,
    p (t + 1) ω = oneSlotStep (r : ℝ) (Etilde t ω) (β (t + 1)) (p t ω) (x t ω))

theorem anytimeUcbBonus_nonneg (δ : ℝ) (N : ℕ) : 0 ≤ anytimeUcbBonus δ N :=
  Real.sqrt_nonneg _

theorem anytimeUcbBonus_le_ucbBonus {δ₁ δ₂ : ℝ} (hδ₂ : 0 < δ₂) (hδ : δ₂ ≤ δ₁)
    {N T : ℕ} (hN_pos : 1 ≤ N) (hNT : N ≤ T) :
    anytimeUcbBonus δ₁ N ≤ ucbBonus T δ₂ N := by
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hmax : max 1 N = N := Nat.max_eq_right hN_pos
  rw [anytimeUcbBonus, ucbBonus_def, hmax]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) zero_le_two) hN_real.le)
  · have hδ₁ : 0 < δ₁ := lt_of_lt_of_le hδ₂ hδ
    positivity
  · have hNT_real : (N : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hNT
    have hnum : (N : ℝ) * ((N : ℝ) + 1) ≤ (T : ℝ) * ((T : ℝ) + 1) := by nlinarith
    exact div_le_div₀ (by positivity) hnum hδ₂ hδ

theorem anytimeGradBoundD_mono (C : ℝ) {δ : ℕ → ℝ} {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂)
    (hδ₂ : 0 < δ s₂) (hδ : δ s₂ ≤ δ s₁) :
    anytimeGradBoundD C δ s₁ ≤ anytimeGradBoundD C δ s₂ := by
  unfold anytimeGradBoundD
  have hs₁_real : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hs₁
  have hs_real : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.mpr hs
  have hδ₁ : 0 < δ s₁ := lt_of_lt_of_le hδ₂ hδ
  have hnum : (s₁ : ℝ) * ((s₁ : ℝ) + 1) ≤ (s₂ : ℝ) * ((s₂ : ℝ) + 1) := by nlinarith
  have hdiv : (s₁ : ℝ) * ((s₁ : ℝ) + 1) / δ s₁ ≤ (s₂ : ℝ) * ((s₂ : ℝ) + 1) / δ s₂ :=
    div_le_div₀ (by positivity) hnum hδ₂ hδ
  have hlog : Real.log ((s₁ : ℝ) * ((s₁ : ℝ) + 1) / δ s₁) ≤
      Real.log ((s₂ : ℝ) * ((s₂ : ℝ) + 1) / δ s₂) :=
    Real.log_le_log (by positivity) hdiv
  have hsqrt : √(2 * Real.log ((s₁ : ℝ) * ((s₁ : ℝ) + 1) / δ s₁)) ≤
      √(2 * Real.log ((s₂ : ℝ) * ((s₂ : ℝ) + 1) / δ s₂)) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

theorem anytimeUcbBonus_eq (δ : ℝ) (N : ℕ) :
    anytimeUcbBonus δ N = √(2 * Real.log ((N : ℝ) * ((N : ℝ) + 1) / δ) / (N : ℝ)) := rfl

theorem anytimeUcbEstimate_eq (Ebar δ : ℝ) (N : ℕ) :
    anytimeUcbEstimate Ebar δ N = Ebar + anytimeUcbBonus δ N := rfl

theorem mem_anytimeGoodEvent_iff {n : ℕ} {Ω : Type*} {δt : ℝ} {E : Fin n → ℝ}
    {Etilde : Fin n → Ω → ℝ} {N : Fin n → Ω → ℕ} {ω : Ω} :
    ω ∈ anytimeGoodEvent δt E Etilde N ↔
      ∀ k : Fin n, E k < Etilde k ω ∧ Etilde k ω - 2 * anytimeUcbBonus δt (N k ω) < E k := Iff.rfl

theorem anytimeUcbEstimateVec_apply {n : ℕ} (α : ℕ → Fin n → ℕ)
    (W : ℕ → Fin n → ℝ) (δ : ℕ → ℝ) (t : ℕ) (k : Fin n) :
    anytimeUcbEstimateVec α W δ t k =
      anytimeUcbEstimate (empiricalMean α W t k) (δ (t + 1)) (pullCount α t k) := rfl

theorem anytimeGradBoundD_sq_le (C : ℝ) (δ : ℕ → ℝ) (t : ℕ)
    (hlog : 0 ≤ Real.log ((t : ℝ) * ((t : ℝ) + 1) / δ t)) :
    (anytimeGradBoundD C δ t) ^ 2 ≤
      2 * C ^ 2 + 16 * Real.log ((t : ℝ) * ((t : ℝ) + 1) / δ t) := by
  unfold anytimeGradBoundD
  have hsq_sum : (C + 2 * √(2 * Real.log ((t : ℝ) * ((t : ℝ) + 1) / δ t))) ^ 2 ≤
      2 * C ^ 2 + 2 * (2 * √(2 * Real.log ((t : ℝ) * ((t : ℝ) + 1) / δ t))) ^ 2 := by
    nlinarith [sq_nonneg (C - 2 * √(2 * Real.log ((t : ℝ) * ((t : ℝ) + 1) / δ t)))]
  rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq_sum
  linarith

theorem anytimeGradBoundD_nonneg {C : ℝ} (hC : 0 ≤ C) (δ : ℕ → ℝ) (t : ℕ) :
    0 ≤ anytimeGradBoundD C δ t := by
  unfold anytimeGradBoundD
  linarith [Real.sqrt_nonneg (2 * Real.log ((t : ℝ) * ((t : ℝ) + 1) / δ t))]

theorem anytimeEstimate_le_gradBoundD {n s : ℕ} {Ω : Type*} {C : ℝ} {δ : ℕ → ℝ}
    {E : Fin n → ℝ} {Etilde : Fin n → Ω → ℝ} {N : Fin n → Ω → ℕ} {ω : Ω}
    (hδs : δ s ∈ Set.Ioo (0 : ℝ) 1) (hE : ∀ k, E k ∈ Set.Icc 0 C)
    (hN_lo : ∀ k, 1 ≤ N k ω) (hN_hi : ∀ k, N k ω ≤ s)
    (hω : ω ∈ anytimeGoodEvent (δ s) E Etilde N) (k : Fin n) :
    Etilde k ω ≤ anytimeGradBoundD C δ s := by
  have h1 : (1 : ℝ) ≤ (N k ω : ℝ) := Nat.one_le_cast.mpr (hN_lo k)
  have h2 : (N k ω : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (hN_hi k)
  have hgt : (1 : ℝ) < (N k ω : ℝ) * ((N k ω : ℝ) + 1) / δ s := by
    rw [one_lt_div hδs.1]
    linarith [hδs.2, show (2 : ℝ) ≤ (N k ω : ℝ) * ((N k ω : ℝ) + 1) by nlinarith]
  have hbon_le : anytimeUcbBonus (δ s) (N k ω) ≤
      √(2 * Real.log ((s : ℝ) * ((s : ℝ) + 1) / δ s)) := by
    rw [anytimeUcbBonus]
    refine Real.sqrt_le_sqrt ((div_le_self (by linarith [Real.log_pos hgt]) h1).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (by nlinarith) hδs.1.le)) zero_le_two
  unfold anytimeGradBoundD
  linarith [(hω k).2, (hE k).2, hbon_le]

theorem maximinUtility_sub_timeAvgWorstCaseReward_eq {n m r T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (E : Fin n → ℝ)
    (p : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (hT : 0 < T) :
    maximinUtility m r E - timeAvgWorstCaseReward μ m r T E p =
      worstCaseRegret μ m r T E p / (T : ℝ) := by
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  rw [timeAvgWorstCaseReward, worstCaseRegret_eq_mul_sub_sum]
  field_simp

theorem IsAnytimeUCBTrajectory.action_mem {n m r T : ℕ} {Ω : Type*} {β : ℕ → ℝ}
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {x α : ℕ → Ω → Fin n → ℕ}
    (hTraj : IsAnytimeUCBTrajectory m r T β Etilde p x α) {t : ℕ} (ht : t < T) (ω : Ω) :
    α t ω ∈ actionSet n 1 r := by
  by_cases hlt : t < n
  · exact (hTraj.1 t hlt ω).1
  · exact hTraj.2.2.1 t (Nat.le_of_not_lt hlt) ht ω

theorem IsAnytimeUCBTrajectory.mem_hypersimplex {n m r T : ℕ} {Ω : Type*} {β : ℕ → ℝ}
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {x α : ℕ → Ω → Fin n → ℕ}
    (hTraj : IsAnytimeUCBTrajectory m r T β Etilde p x α) (hn : 0 < n) (hr : r ≤ n)
    {t : ℕ} (ht : t ≤ T) (ω : Ω) :
    p t ω ∈ hypersimplex n (r : ℝ) := by
  by_cases hlt : t < n
  · obtain ⟨hα, _, hp⟩ := hTraj.1 t hlt ω
    rw [mem_hypersimplex_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [hp k]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast hα.1 k⟩
    · simp_rw [hp]
      rw [← Nat.cast_sum, hα.2, one_mul]
  · by_cases heq : t = n
    · exact heq ▸ hTraj.2.1 ω
    · have hgt : n < t := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [hTraj.2.2.2.2.2 t' (by omega) (by omega) ω]
      exact oneSlotStep_mem_hypersimplex hn hr _ _ _ _

theorem IsAnytimeUCBTrajectory.one_le_pullCount {n m r T : ℕ} {Ω : Type*} {β : ℕ → ℝ}
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {x α : ℕ → Ω → Fin n → ℕ}
    (hTraj : IsAnytimeUCBTrajectory m r T β Etilde p x α) {t : ℕ} (ht : n ≤ t)
    (ω : Ω) (k : Fin n) :
    1 ≤ pullCount (fun τ ↦ α τ ω) t k := by
  have hk_mem : k.1 ∈ Finset.range t := Finset.mem_range.mpr (lt_of_lt_of_le k.isLt ht)
  have h1 : α k.1 ω k = 1 := (hTraj.1 k.1 k.isLt ω).2.1
  calc 1 = α k.1 ω k := h1.symm
    _ ≤ ∑ τ ∈ Finset.range t, α τ ω k :=
        Finset.single_le_sum (f := fun τ ↦ α τ ω k) (fun _ _ ↦ Nat.zero_le _) hk_mem
    _ = pullCount (fun τ ↦ α τ ω) t k := rfl

theorem IsAnytimeUCBTrajectory.pullCount_le {n m r T : ℕ} {Ω : Type*} {β : ℕ → ℝ}
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {x α : ℕ → Ω → Fin n → ℕ}
    (hTraj : IsAnytimeUCBTrajectory m r T β Etilde p x α) {t : ℕ} (ht : t ≤ T)
    (ω : Ω) (k : Fin n) :
    pullCount (fun τ ↦ α τ ω) t k ≤ t :=
  pullCount_le_of_mem_actionSet (fun _ hτ ↦ hTraj.action_mem (lt_of_lt_of_le hτ ht) ω) k

theorem IsAnytimeUCBTrajectory.sum_pullCount_eq {n m r T : ℕ} {Ω : Type*} {β : ℕ → ℝ}
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {x α : ℕ → Ω → Fin n → ℕ}
    (hTraj : IsAnytimeUCBTrajectory m r T β Etilde p x α) (ω : Ω) :
    ∑ k : Fin n, pullCount (fun τ ↦ α τ ω) T k = T * r :=
  sum_pullCount_eq_of_mem_actionSet fun _ hτ ↦ hTraj.action_mem hτ ω

/-! ### Single-Slot Good-Event Concentration Bounds (`\eqref{eqn:complment_ineq}`) -/

/-- **Single-slot good-event union bound (pull-table model, `\eqref{eqn:complment_ineq}`)**:
at any slot where every resource has been pulled at least once ($N_k(\omega) \ge 1$), the
complement of the single-slot good event $G_t$ has probability at most $2 n \delta_t$. -/
theorem measureReal_anytimeGoodEvent_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {δt : ℝ} (hδt : δt ∈ Set.Ioo (0 : ℝ) 1) {E : Fin n → ℝ}
    {η : Fin n → ℕ → Ω → ℝ} (h_indep : ∀ k : Fin n, iIndepFun (η k) μ)
    (h_subG : ∀ k : Fin n, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ)
    {N : Fin n → Ω → ℕ} (hN_pos : ∀ k ω, 0 < N k ω) :
    let Etilde : Fin n → Ω → ℝ := fun k ω ↦
      anytimeUcbEstimate (empiricalMeanFromTable (N k ω) (fun τ ↦ E k + η k τ ω)) δt (N k ω)
    μ.real (anytimeGoodEvent δt E Etilde N)ᶜ ≤ 2 * (n : ℝ) * δt := by
  intro Etilde
  have hlow : ∀ k : Fin n, μ.real {ω | Etilde k ω ≤ E k} ≤ δt := fun k ↦ by
    have hsub : {ω | Etilde k ω ≤ E k} ⊆
        {ω | (1 / (N k ω : ℝ)) * ∑ i ∈ Finset.range (N k ω), η k i ω ≤
          -√(2 * Real.log ((N k ω : ℝ) * ((N k ω : ℝ) + 1) / δt) / (N k ω : ℝ))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Etilde, anytimeUcbEstimate, anytimeUcbBonus] at hω ⊢
      rw [empiricalMeanFromTable_add_const (hN_pos k ω), Nat.max_eq_right (hN_pos k ω)] at hω
      linarith
    exact (measureReal_mono hsub).trans
      (measureReal_subgaussian_randomAvg_le_neg_sqrt_self_le (h_indep k) (h_subG k) hδt
        (hN_pos k))
  have hupp : ∀ k : Fin n,
      μ.real {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus δt (N k ω)} ≤ δt := fun k ↦ by
    have hsub : {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus δt (N k ω)} ⊆
        {ω | √(2 * Real.log ((N k ω : ℝ) * ((N k ω : ℝ) + 1) / δt) / (N k ω : ℝ)) ≤
          (1 / (N k ω : ℝ)) * ∑ i ∈ Finset.range (N k ω), η k i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Etilde, anytimeUcbEstimate, anytimeUcbBonus] at hω ⊢
      rw [empiricalMeanFromTable_add_const (hN_pos k ω), Nat.max_eq_right (hN_pos k ω)] at hω
      linarith
    exact (measureReal_mono hsub).trans
      (measureReal_subgaussian_randomAvg_ge_sqrt_self_le (h_indep k) (h_subG k) hδt (hN_pos k))
  have hsub : (anytimeGoodEvent δt E Etilde N)ᶜ ⊆
      ⋃ k : Fin n,
        ({ω | Etilde k ω ≤ E k} ∪
          {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus δt (N k ω)}) := by
    intro ω hω
    simp only [Set.mem_compl_iff, anytimeGoodEvent, Set.mem_ofPred_eq, not_forall, not_and_or,
      not_lt] at hω
    rcases hω with ⟨k, hk⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨k, hk⟩
  calc μ.real (anytimeGoodEvent δt E Etilde N)ᶜ
      ≤ μ.real (⋃ k : Fin n,
          ({ω | Etilde k ω ≤ E k} ∪
            {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus δt (N k ω)})) := measureReal_mono hsub
    _ ≤ ∑ k : Fin n, μ.real ({ω | Etilde k ω ≤ E k} ∪
          {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus δt (N k ω)}) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ k : Fin n, (μ.real {ω | Etilde k ω ≤ E k} +
          μ.real {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus δt (N k ω)}) :=
        Finset.sum_le_sum fun k _ ↦ measureReal_union_le _ _
    _ ≤ ∑ _k : Fin n, (δt + δt) :=
        Finset.sum_le_sum fun k _ ↦ add_le_add (hlow k) (hupp k)
    _ = 2 * (n : ℝ) * δt := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### Lemma 2 (`\label{lemma:prel_lemma}`, `main.tex:225-259`) -/

/-- **Lemma 2(a)** (`\label{lemma:prel_lemma}`, `main.tex:228`): on the good event $G_t$, for any
maximin strategy $\vec{p}^* \in \Delta_{n, r}$ and any opponent load $\vec{x} \in \mathcal{J}$,
$f_t(\vec{p}^*, \vec{x}) \ge f^{\mathrm{worst}, *}$. -/
theorem lemma2_partA_ucbUtility_ge_maximinUtility {n m r : ℕ} {Ω : Type*} {δt : ℝ}
    {E : Fin n → ℝ} {Etilde : Fin n → Ω → ℝ} {N : Fin n → Ω → ℕ} {ω : Ω}
    (hω : ω ∈ anytimeGoodEvent δt E Etilde N)
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ hypersimplex n (r : ℝ))
    (hpStar_opt : worstCaseUtility m r E pStar = maximinUtility m r E)
    {x : Fin n → ℕ} (hx : x ∈ actionSet n (m - 1) r) :
    maximinUtility m r E ≤ ucbUtility (fun k ↦ Etilde k ω) pStar x := by
  rw [ucbUtility_def, ← hpStar_opt]
  refine (worstCaseUtility_le_expectedUtility E pStar hx).trans ?_
  simp only [expectedUtility_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hω k).1.le (hpStar.1 k).1) (by positivity)

/-- **Lemma 2(b)** (`\label{lemma:prel_lemma}`, `main.tex:230-238`): on the good event $G_t$ at
1-indexed slot $s$ with $1 \le n_k \le s$, $E_k \in [0, C]$, and $\delta_s \in (0, 1)$,
$\|\nabla_{\vec{p}} f_t(\vec{p}, \vec{x})\|^2 \le n D_s^2$. -/
theorem lemma2_partB_norm_expectedUtilityGrad_sq_le {n s : ℕ} {Ω : Type*} {C : ℝ}
    {δ : ℕ → ℝ} {E : Fin n → ℝ} {Etilde : Fin n → Ω → ℝ} {N : Fin n → Ω → ℕ} {ω : Ω}
    (hE : ∀ k, E k ∈ Set.Icc 0 C) (hδs : δ s ∈ Set.Ioo (0 : ℝ) 1)
    (hN_lo : ∀ k, 1 ≤ N k ω) (hN_hi : ∀ k, N k ω ≤ s)
    (hω : ω ∈ anytimeGoodEvent (δ s) E Etilde N) (x : Fin n → ℕ) :
    ‖expectedUtilityGrad (fun k ↦ Etilde k ω) x‖ ^ 2 ≤
      (n : ℝ) * (anytimeGradBoundD C δ s) ^ 2 := by
  refine (norm_expectedUtilityGrad_sq_le (fun k ↦ Etilde k ω) x).trans
    ((Finset.sum_le_sum (g := fun _ ↦ (anytimeGradBoundD C δ s) ^ 2) fun k _ ↦ ?_).trans_eq
      (by simp))
  have hlo : 0 ≤ Etilde k ω := (hE k).1.trans (hω k).1.le
  have hN_pos : (0 : ℝ) < (N k ω : ℝ) := Nat.cast_pos.mpr (hN_lo k)
  have hN1 : (1 : ℝ) ≤ (N k ω : ℝ) := Nat.one_le_cast.mpr (hN_lo k)
  have hNs : (N k ω : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr (hN_hi k)
  have hprod_gt : (1 : ℝ) < (N k ω : ℝ) * ((N k ω : ℝ) + 1) / δ s := by
    rw [one_lt_div hδs.1]
    linarith [hδs.2, show (2 : ℝ) ≤ (N k ω : ℝ) * ((N k ω : ℝ) + 1) by nlinarith]
  have hlog_nn : 0 ≤ Real.log ((N k ω : ℝ) * ((N k ω : ℝ) + 1) / δ s) :=
    (Real.log_pos hprod_gt).le
  have hlog_le : Real.log ((N k ω : ℝ) * ((N k ω : ℝ) + 1) / δ s) ≤
      Real.log ((s : ℝ) * ((s : ℝ) + 1) / δ s) := by
    refine Real.log_le_log (by positivity) ?_
    exact div_le_div_of_nonneg_right (by nlinarith) hδs.1.le
  have hbon_le : anytimeUcbBonus (δ s) (N k ω) ≤
      √(2 * Real.log ((s : ℝ) * ((s : ℝ) + 1) / δ s)) := by
    rw [anytimeUcbBonus]
    refine Real.sqrt_le_sqrt ?_
    calc 2 * Real.log ((N k ω : ℝ) * ((N k ω : ℝ) + 1) / δ s) / (N k ω : ℝ)
        ≤ 2 * Real.log ((N k ω : ℝ) * ((N k ω : ℝ) + 1) / δ s) :=
          div_le_self (by linarith) hN1
      _ ≤ 2 * Real.log ((s : ℝ) * ((s : ℝ) + 1) / δ s) := by linarith
  have hhi : Etilde k ω ≤ anytimeGradBoundD C δ s := by
    unfold anytimeGradBoundD
    linarith [(hω k).2, (hE k).2, hbon_le]
  nlinarith

end Papers.arxiv_2402_05300

end
