module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingting Zhu, Xiongtao Zhang,
   "Exponential synchronization of the Kuramoto model with inertia and frustration under
   locally coupled network", arXiv:2404.18487 (v1), https://arxiv.org/abs/2404.18487.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18487.FreqSync
public import Papers.arxiv_2404_18487.PhaseBound
public import Papers.arxiv_2404_18487.WellPosedness

/-!
# Inertial Frustrated Kuramoto Model: Exponential Frequency Synchronization

Exponential dissipation of the frequency energy functional $\mathcal{E}_2(t)$ after the finite
quarter-circle entry time, exponential decay of the oscillator frequency diameter $D(\omega(t))$,
asymptotic complete-frequency synchronization, global existence of synchronizing trajectories, the
half-circle initial phase-diameter obstruction $D(\theta_0) \ge \pi / \sqrt{2}$, and a concrete
joint non-vacuity witness on the locally coupled $3$-node path network $P_3$, formalized from
Tingting Zhu and Xiongtao Zhang, *Exponential synchronization of the Kuramoto model with inertia
and frustration under locally coupled network* (`arXiv:2404.18487v1`).

## Main declarations

- **Instantaneous oscillator acceleration**: `Papers.arxiv_2404_18487.kuramotoAccel`,
  `Papers.arxiv_2404_18487.kuramotoAccel_def`, `Papers.arxiv_2404_18487.kuramotoAccel_apply`,
  `Papers.arxiv_2404_18487.isFreqDynamicsSol_kuramotoAccel`.
- **Exponential frequency-energy dissipation and frequency synchronization**:
  `Papers.arxiv_2404_18487.freqEnergy_exp_decay`, `Papers.arxiv_2404_18487.exponential_freq_sync`,
  `Papers.arxiv_2404_18487.isCompleteFreqSync_of_assumption`,
  `Papers.arxiv_2404_18487.exists_global_sol_and_exponential_freq_sync`.
- **Half-circle initial configuration obstruction**:
  `Papers.arxiv_2404_18487.not_phaseBoundAssumption_of_pi_div_sqrt_two_le_pairDiam`,
  `Papers.arxiv_2404_18487.not_kuramotoSyncAssumption_of_pi_div_sqrt_two_le_pairDiam`.
- **Locally coupled $3$-node path network synchronization witness**:
  `Papers.arxiv_2404_18487.pathMatrix3_sync_nonvacuous`.

## Source correspondence

- Section 1, Eq. (1.1) and Section 4, Eq. (4.1) (instantaneous acceleration and differentiated
  dynamics): `Papers.arxiv_2404_18487.kuramotoAccel`,
  `Papers.arxiv_2404_18487.isFreqDynamicsSol_kuramotoAccel`.
- Section 4.2, Lemma 4.4 (exponential decay of $\mathcal{E}_2(t)$ and $D(\omega(t))$ on
  $[t_*, \infty)$): `Papers.arxiv_2404_18487.freqEnergy_exp_decay`.
- Section 2.3, Theorem 2.1 (main exponential frequency synchronization result and complete
  synchronization consequences): `Papers.arxiv_2404_18487.exponential_freq_sync`,
  `Papers.arxiv_2404_18487.isCompleteFreqSync_of_assumption`,
  `Papers.arxiv_2404_18487.exists_global_sol_and_exponential_freq_sync`.
- Section 2.3, Eq. (2.3) and Remark 2.1(2) (half-circle initial phase-diameter restriction
  $D(\theta_0) \ge \pi / \sqrt{2}$):
  `Papers.arxiv_2404_18487.not_phaseBoundAssumption_of_pi_div_sqrt_two_le_pairDiam`,
  `Papers.arxiv_2404_18487.not_kuramotoSyncAssumption_of_pi_div_sqrt_two_le_pairDiam`.
- Concrete locally coupled non-complete network witness ($P_3$):
  `Papers.arxiv_2404_18487.pathMatrix3_sync_nonvacuous`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18487

/-! ### Instantaneous Oscillator Acceleration -/

/-- Instantaneous angular acceleration
$$\dot{\omega}_i(t) = \frac{1}{m}\left(\Omega_i + \frac{K}{N} \sum_{l=1}^N A_{il}
  \sin(\theta_l(t) - \theta_i(t) + \alpha) - \omega_i(t)\right)$$
of oscillator $i$ at time $t$ in the second-order inertial Kuramoto system with frustration
$\alpha$. -/
noncomputable def kuramotoAccel {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α : ℝ)
    (Ω : Fin N → ℝ) (θ ω : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) - ω t i) / m

/-- Definitional unfolding of `kuramotoAccel`. -/
lemma kuramotoAccel_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α : ℝ)
    (Ω : Fin N → ℝ) (θ ω : ℝ → Fin N → ℝ) :
    kuramotoAccel A m K α Ω θ ω = fun t i ↦
      (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) - ω t i) / m :=
  rfl

@[simp, grind =]
lemma kuramotoAccel_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α : ℝ)
    (Ω : Fin N → ℝ) (θ ω : ℝ → Fin N → ℝ) (t : ℝ) (i : Fin N) :
    kuramotoAccel A m K α Ω θ ω t i =
      (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (θ t l - θ t i + α) - ω t i) / m :=
  rfl

/-- Along any solution $(\theta, \omega)$ of `IsInertialKuramotoSol` on $[0, \infty)$, the triple
$(\theta, \omega, \text{`kuramotoAccel`})$ satisfies the differentiated frequency-acceleration
dynamics `IsFreqDynamicsSol` on $[t_*, \infty)$ for every $t_* \ge 0$. -/
theorem isFreqDynamicsSol_kuramotoAccel {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {m K α : ℝ} {Ω : Fin N → ℝ} {θ ω : ℝ → Fin N → ℝ}
    (hsol : IsInertialKuramotoSol A m K α Ω θ ω) {t_star : ℝ} (ht_star : 0 ≤ t_star) :
    IsFreqDynamicsSol A m K α t_star θ ω (kuramotoAccel A m K α Ω θ ω) := by
  rw [kuramotoAccel_def]
  exact isFreqDynamicsSol_of_isInertialKuramotoSol hsol ht_star

/-! ### Exponential Frequency Synchronization -/

/-- Under `KuramotoSyncAssumption` on a connected symmetric weighted network, any solution
$(\theta, \omega)$ starting at $(\theta_0, \omega_0)$ satisfies exponential decay of the frequency
energy functional $\mathcal{E}_2(t)$ at rate $\sqrt{K}$ and of the frequency diameter
$D(\omega(t))$ at rate $\sqrt{K} / 2$ for all times $t$ at or past `phaseEntryTime`. -/
theorem freqEnergy_exp_decay {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hAssump : KuramotoSyncAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol A m K α Ω θ ω)
    (hinit : IsInertialKuramotoInit θ ω θ₀ ω₀) :
    ∀ t ≥ phaseEntryTime m K D_inf θ₀ ω₀,
      freqEnergy m K (ω t) (kuramotoAccel A m K α Ω θ ω t) ≤
        freqEnergy m K (ω (phaseEntryTime m K D_inf θ₀ ω₀))
          (kuramotoAccel A m K α Ω θ ω (phaseEntryTime m K D_inf θ₀ ω₀)) *
          Real.exp (-Real.sqrt K * (t - phaseEntryTime m K D_inf θ₀ ω₀)) ∧
      pairDiam (ω t) ≤
        Real.sqrt (8 * freqEnergy m K (ω (phaseEntryTime m K D_inf θ₀ ω₀))
          (kuramotoAccel A m K α Ω θ ω (phaseEntryTime m K D_inf θ₀ ω₀))) *
          Real.exp (-(Real.sqrt K / 2) * (t - phaseEntryTime m K D_inf θ₀ ω₀)) := by
  have ht_star : 0 ≤ phaseEntryTime m K D_inf θ₀ ω₀ :=
    phaseEntryTime_nonneg m K D_inf θ₀ ω₀
  have hfsol := isFreqDynamicsSol_kuramotoAccel hsol ht_star
  have hD : ∀ t ≥ phaseEntryTime m K D_inf θ₀ ω₀, pairDiam (θ t) ≤ D_inf := fun t ht ↦
    (pairDiam_le_of_phaseEntryTime hA hconn hAssump.toPhaseBoundAssumption hsol hinit t ht).2
  exact freqEnergy_exp_decay_of_pairDiam_le hA hconn hAssump hfsol hD

/-- Under `KuramotoSyncAssumption` on a connected symmetric weighted network, for any solution
$(\theta, \omega)$ of the second-order inertial frustrated Kuramoto system with initial data
$(\theta_0, \omega_0)$, there exist a positive constant $C > 0$ and a finite time $t_* \ge 0$ such
that $D(\omega(t)) \le C e^{-(\sqrt{K}/2)(t - t_*)}$ for all $t \ge t_*$. -/
theorem exponential_freq_sync {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hAssump : KuramotoSyncAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol A m K α Ω θ ω)
    (hinit : IsInertialKuramotoInit θ ω θ₀ ω₀) :
    ∃ C > 0, ∃ t_star ≥ 0, ∀ t ≥ t_star,
      pairDiam (ω t) ≤ C * Real.exp (-(Real.sqrt K / 2) * (t - t_star)) := by
  let t_star := phaseEntryTime m K D_inf θ₀ ω₀
  let C := Real.sqrt (8 * freqEnergy m K (ω t_star) (kuramotoAccel A m K α Ω θ ω t_star)) + 1
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, t_star, phaseEntryTime_nonneg m K D_inf θ₀ ω₀, fun t ht ↦ ?_⟩
  have hdecay := (freqEnergy_exp_decay hA hconn hAssump hsol hinit t ht).2
  have hle_C : Real.sqrt (8 * freqEnergy m K (ω t_star) (kuramotoAccel A m K α Ω θ ω t_star)) ≤
      C := le_add_of_nonneg_right zero_le_one
  exact hdecay.trans (mul_le_mul_of_nonneg_right hle_C (Real.exp_nonneg _))

/-- Under `KuramotoSyncAssumption` on a connected symmetric weighted network, any solution
$(\theta, \omega)$ with initial data $(\theta_0, \omega_0)$ achieves asymptotic complete-frequency
synchronization $\lim_{t \to \infty} |\omega_i(t) - \omega_j(t)| = 0$ for all $i \ne j$. -/
theorem isCompleteFreqSync_of_assumption {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hAssump : KuramotoSyncAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀)
    {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol A m K α Ω θ ω)
    (hinit : IsInertialKuramotoInit θ ω θ₀ ω₀) :
    IsCompleteFreqSync ω := by
  obtain ⟨C, _, t_star, _, hbound⟩ := exponential_freq_sync hA hconn hAssump hsol hinit
  have hrate : 0 < Real.sqrt K / 2 := half_pos (Real.sqrt_pos.mpr hAssump.hK_pos)
  have hsub_atTop : Filter.Tendsto (fun t : ℝ ↦ t - t_star) Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      Filter.tendsto_atTop_add_const_right Filter.atTop (-t_star) Filter.tendsto_id
  have hlin_atBot :
      Filter.Tendsto (fun t : ℝ ↦ -(Real.sqrt K / 2) * (t - t_star)) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hrate) hsub_atTop
  have hupper_zero :
      Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-(Real.sqrt K / 2) * (t - t_star)))
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp hlin_atBot).const_mul C
  rw [isCompleteFreqSync_iff]
  intro i j _
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hupper_zero
  filter_upwards [Filter.eventually_ge_atTop t_star] with t ht
  exact (abs_sub_le_pairDiam (ω t) i j).trans (hbound t ht)

/-- Under `KuramotoSyncAssumption` on a connected symmetric weighted network, there exists a global
solution $(\theta, \omega)$ on $[0, \infty)$ with initial data $(\theta_0, \omega_0)$ that achieves
both exponential decay of the frequency diameter $D(\omega(t))$ at rate $\sqrt{K} / 2$ and
asymptotic complete-frequency synchronization. -/
theorem exists_global_sol_and_exponential_freq_sync {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected)
    {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hAssump : KuramotoSyncAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀) :
    ∃ θ ω : ℝ → Fin N → ℝ,
      IsInertialKuramotoSol A m K α Ω θ ω ∧
      IsInertialKuramotoInit θ ω θ₀ ω₀ ∧
      IsCompleteFreqSync ω ∧
      ∃ C > 0, ∃ t_star ≥ 0, ∀ t ≥ t_star,
        pairDiam (ω t) ≤ C * Real.exp (-(Real.sqrt K / 2) * (t - t_star)) := by
  obtain ⟨θ, ω, hsol, hinit⟩ :=
    exists_global_inertialKuramotoSol hA hAssump.hm_pos hAssump.hK_pos Ω θ₀ ω₀
  exact ⟨θ, ω, hsol, hinit,
    isCompleteFreqSync_of_assumption hA hconn hAssump hsol hinit,
    exponential_freq_sync hA hconn hAssump hsol hinit⟩

/-! ### Half-Circle Initial Configuration Obstruction -/

private lemma two_mul_pairDiam_sq_le_sum_sq {N : ℕ} (x : Fin N → ℝ) :
    2 * pairDiam x ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 := by
  rcases (pairDiam_nonneg x).eq_or_lt with hzero | hpos
  · rw [← hzero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty := by
      by_contra hnot
      have hz : pairDiam x = 0 := by simp only [pairDiam_def, hnot, ↓reduceDIte]
      linarith
    have hsup : Finset.univ.sup' hne (fun p : Fin N × Fin N ↦ |x p.1 - x p.2|) = pairDiam x := by
      simp only [pairDiam_def, hne, ↓reduceDIte]
    obtain ⟨⟨i, j⟩, _, hij_eq⟩ :=
      Finset.exists_mem_eq_sup' hne (fun p : Fin N × Fin N ↦ |x p.1 - x p.2|)
    have habs : |x i - x j| = pairDiam x := hij_eq.symm.trans hsup
    have hij_ne : i ≠ j := by
      rintro rfl
      simp only [sub_self, abs_zero] at habs
      linarith
    have hp_ne : ((i, j) : Fin N × Fin N) ≠ (j, i) := fun h ↦ hij_ne (Prod.mk.inj h).1
    calc 2 * pairDiam x ^ 2
        = (x i - x j) ^ 2 + (x j - x i) ^ 2 := by
          have hsq1 : (x i - x j) ^ 2 = pairDiam x ^ 2 := by rw [← sq_abs, habs]
          have hsq2 : (x j - x i) ^ 2 = (x i - x j) ^ 2 := by ring
          linarith
      _ = ∑ p ∈ ({(i, j), (j, i)} : Finset (Fin N × Fin N)), (x p.1 - x p.2) ^ 2 := by
          rw [Finset.sum_pair hp_ne]
      _ ≤ ∑ p : Fin N × Fin N, (x p.1 - x p.2) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun p ↦ sq_nonneg (x p.1 - x p.2)
      _ = ∑ a : Fin N, ∑ b : Fin N, (x a - x b) ^ 2 :=
          Fintype.sum_prod_type' fun a b ↦ (x a - x b) ^ 2

/-- If the initial phase configuration has pairwise diameter $D(\theta_0) \ge \pi / \sqrt{2}$ (for
instance when oscillators are initially spread across a half circle), then `PhaseBoundAssumption`
cannot hold for any choice of parameters $m, K, \alpha, D_0, D^\infty$ and frequencies
$\Omega, \omega_0$. -/
theorem not_phaseBoundAssumption_of_pi_div_sqrt_two_le_pairDiam {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {hA : WeightedGraph.IsSymmWeight A}
    {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hθ₀ : Real.pi / Real.sqrt 2 ≤ pairDiam θ₀) :
    ¬ PhaseBoundAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀ := by
  intro hP
  have hpi_div_nonneg : 0 ≤ Real.pi / Real.sqrt 2 :=
    div_nonneg Real.pi_pos.le (Real.sqrt_nonneg 2)
  have hsq_ge : Real.pi ^ 2 / 2 ≤ pairDiam θ₀ ^ 2 := by
    have hpow := pow_le_pow_left₀ hpi_div_nonneg hθ₀ 2
    rwa [div_pow, Real.sq_sqrt zero_le_two] at hpow
  have hsum_ge : Real.pi ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) ^ 2 := by
    linarith [two_mul_pairDiam_sq_le_sum_sq θ₀]
  have hω_nn : 0 ≤ (2 / 3 : ℝ) * m ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (ω₀ i - ω₀ j) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg m))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hE_ge : (1 / 8 : ℝ) * Real.pi ^ 2 ≤ phaseEnergy m K θ₀ ω₀ := by
    linarith [phaseEnergy_ge hP.hm_sqrtK θ₀ ω₀]
  have hD0_sq : D₀ ^ 2 < Real.pi ^ 2 := by nlinarith [hP.hD0_pos, hP.hD0_lt]
  linarith [hP.hE1_init]

/-- If the initial phase configuration satisfies $D(\theta_0) \ge \pi / \sqrt{2}$, then the full
synchronization parameter bundle `KuramotoSyncAssumption` cannot hold. -/
theorem not_kuramotoSyncAssumption_of_pi_div_sqrt_two_le_pairDiam {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {hA : WeightedGraph.IsSymmWeight A}
    {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hθ₀ : Real.pi / Real.sqrt 2 ≤ pairDiam θ₀) :
    ¬ KuramotoSyncAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀ :=
  fun h ↦ not_phaseBoundAssumption_of_pi_div_sqrt_two_le_pairDiam hθ₀ h.toPhaseBoundAssumption

/-! ### Concrete Non-Vacuity Witness on the Locally Coupled Path Network $P_3$ -/

/-- Joint intended-domain non-vacuity witness on the locally coupled (non-complete) $3$-node path
network `pathMatrix3` with heterogeneous natural frequencies $\Omega = (0, 1, 2)$, non-identical
initial phases $\theta_0 = (0, 1/10, 1/5)$, and non-identical initial frequencies
$\omega_0 = (0, 1, -1)$: all spread quantities are strictly positive, vertices $0$ and $2$ are not
adjacent, and there exist parameters $(m, K, \alpha, D_0, D^\infty)$ and a global classical
solution $(\theta, \omega)$ satisfying `KuramotoSyncAssumption`, `IsCompleteFreqSync`, and
exponential decay of $D(\omega(t))$. -/
theorem pathMatrix3_sync_nonvacuous :
    let Ω : Fin 3 → ℝ := ![0, 1, 2]
    let θ₀ : Fin 3 → ℝ := ![0, 1 / 10, 1 / 5]
    let ω₀ : Fin 3 → ℝ := ![0, 1, -1]
    0 < natFreqSpread Ω ∧
    0 < pairDiam θ₀ ∧
    0 < pairDiam ω₀ ∧
    ¬ (WeightedGraph.loopFreeSupportGraph pathMatrix3 isSymmWeight_pathMatrix3).Adj 0 2 ∧
    ∃ (m K α D₀ D_inf : ℝ) (θ ω : ℝ → Fin 3 → ℝ),
      KuramotoSyncAssumption pathMatrix3 isSymmWeight_pathMatrix3 m K α D₀ D_inf Ω θ₀ ω₀ ∧
      IsInertialKuramotoSol pathMatrix3 m K α Ω θ ω ∧
      IsInertialKuramotoInit θ ω θ₀ ω₀ ∧
      IsCompleteFreqSync ω ∧
      ∃ C > 0, ∃ t_star ≥ 0, ∀ t ≥ t_star,
        pairDiam (ω t) ≤ C * Real.exp (-(Real.sqrt K / 2) * (t - t_star)) := by
  let Ω : Fin 3 → ℝ := ![0, 1, 2]
  let θ₀ : Fin 3 → ℝ := ![0, 1 / 10, 1 / 5]
  let ω₀ : Fin 3 → ℝ := ![0, 1, -1]
  have hΩ_pos : 0 < natFreqSpread Ω := by
    rw [natFreqSpread_def]
    simp only [Ω, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hθ₀_pos : 0 < pairDiam θ₀ := by
    have hle := abs_sub_le_pairDiam θ₀ 0 2
    have h0 : θ₀ 0 = 0 := rfl
    have h2 : θ₀ 2 = 1 / 5 := rfl
    have hlt : (0 : ℝ) < |θ₀ 0 - θ₀ 2| := by
      rw [h0, h2]
      norm_num
    exact hlt.trans_le hle
  have hω₀_pos : 0 < pairDiam ω₀ := by
    have hle := abs_sub_le_pairDiam ω₀ 1 2
    have h1 : ω₀ 1 = 1 := rfl
    have h2 : ω₀ 2 = -1 := rfl
    have hlt : (0 : ℝ) < |ω₀ 1 - ω₀ 2| := by
      rw [h1, h2]
      norm_num
    exact hlt.trans_le hle
  have hθ₀_sum : ∑ i : Fin 3, ∑ j : Fin 3, (θ₀ i - θ₀ j) ^ 2 < (1 / 8) * (3 / 2 : ℝ) ^ 2 := by
    simp only [θ₀, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  obtain ⟨K₀, _, hK₀⟩ := exists_kuramotoSyncAssumption_of_scaling
    isSymmWeight_pathMatrix3 connected_pathMatrix3 (by decide : 2 ≤ 3)
    (D₀ := 3 / 2) (D_inf := 3 / 4) (by norm_num) (by linarith [Real.two_le_pi])
    (by norm_num) (by linarith [Real.two_le_pi]) (by norm_num) Ω θ₀ ω₀ hθ₀_sum
  have hAssump := hK₀ K₀ le_rfl
  obtain ⟨θ, ω, hsol, hinit, hsync, hexp⟩ :=
    exists_global_sol_and_exponential_freq_sync isSymmWeight_pathMatrix3 connected_pathMatrix3
      hAssump
  exact ⟨hΩ_pos, hθ₀_pos, hω₀_pos, not_adj_pathMatrix3_zero_two,
    K₀ ^ (-2 : ℤ), K₀, K₀ ^ (-2 : ℤ), 3 / 2, 3 / 4, θ, ω, hAssump, hsol, hinit, hsync, hexp⟩

end Papers.arxiv_2404_18487
