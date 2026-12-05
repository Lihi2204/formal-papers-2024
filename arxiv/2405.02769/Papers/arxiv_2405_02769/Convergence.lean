module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Tao Liu, P. R. Kumar, Shahin
   Shahrampour, "Linear Convergence of Independent Natural Policy Gradient in Games with Entropy
   Regularization", arXiv:2405.02769 (v1), https://arxiv.org/abs/2405.02769. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02769.PolicyGradient
import Mathlib.Tactic

/-!
# QRE-Gap, Auxiliary Sequence Recursion, and Linear Convergence (Theorem 3.3)

This module formalizes Section III.B of *Linear Convergence of Independent Natural Policy Gradient
in Games with Entropy Regularization* (`arXiv:2405.02769v1`): the single-agent and system QRE-gap
and NE-gap via `GameTheory.playerRegretOn`, the KL-divergence representation via
`InformationTheory.discreteKLDiv` (Equation (4)), the auxiliary sequence $\{\xi_i^k\}$ and its
exact log-ratio recurrence (Equations (5)–(6)), and the linear convergence of independent NPG
updates to a Quantal Response Equilibrium (Theorem 3.3), all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02769».StrategicGame.agentQreGap`,
  `Papers.«arxiv-2405.02769».StrategicGame.qreGap`,
  `Papers.«arxiv-2405.02769».StrategicGame.neGap`,
  `Papers.«arxiv-2405.02769».qreGap_zero_eq_neGap`,
  `Papers.«arxiv-2405.02769».qreGap_eq_tau_mul_max_kl`,
  `Papers.«arxiv-2405.02769».qreGap_eq_zero_iff_isQRE`,
  `Papers.«arxiv-2405.02769».neGap_eq_zero_iff_isNashEquilibrium`: QRE-gap and NE-gap, Equation (4)
  KL-divergence identity, and exact equilibrium characterizations.
* `Papers.«arxiv-2405.02769».StrategicGame.auxSeq`,
  `Papers.«arxiv-2405.02769».npgIter_eq_softmax_log_auxSeq`,
  `Papers.«arxiv-2405.02769».log_auxSeq_zero_sub_div_tau`,
  `Papers.«arxiv-2405.02769».log_auxSeq_succ_sub_div_tau`: Equations (5)–(6).
* `Papers.«arxiv-2405.02769».norm_marginalReward_npgIter_succ_sub_le`,
  `Papers.«arxiv-2405.02769».qreGap_npgIter_le_abs`,
  `Papers.«arxiv-2405.02769».qreGap_npgIter_le`,
  `Papers.«arxiv-2405.02769».npgContractionRate_pos`,
  `Papers.«arxiv-2405.02769».npgContractionRate_lt_one`,
  `Papers.«arxiv-2405.02769».tendsto_qreGap_npgIter_zero`: Theorem 3.3 linear convergence bounds
  and asymptotic convergence to $0$.

## Source correspondence

* Section III.B, Equation (4) (`eq:QRE-gap`, lines 278–306): `agentQreGap`, `qreGap`, `neGap`,
  `qreGap_zero_eq_neGap`, `agentQreGap_eq_regReward_qreBestResponse_sub`,
  `qreGap_eq_max_qreBestResponse_sub`, `qreGap_eq_max_dotProduct_add_entropy`,
  `qreGap_eq_tau_mul_max_kl`, `qreGap_eq_tau_mul_max_dotProduct_log_sub`, `qreGap_nonneg`,
  `qreGap_eq_zero_iff_isQRE`.
* Section III.B, Equations (5)–(6) (`eq:aux-def`, `eq:aux-iter`, lines 309–331): `auxSeq`,
  `auxSeq_pos`, `npgIter_eq_softmax_log_auxSeq`, `isProportionalExp_npgIter_log_auxSeq`,
  `log_auxSeq_zero_sub_div_tau`, `log_auxSeq_succ_sub_div_tau`.
* Section III.B, Theorem 3.3 (`thm:static`, lines 359–416):
  `norm_marginalReward_npgIter_succ_sub_le`, `sup_norm_log_auxSeq_sub_div_tau_le_abs`,
  `sup_norm_log_auxSeq_sub_div_tau_le`, `qreGap_npgIter_le_abs`, `qreGap_npgIter_le`,
  `eta_lt_inv_tau_sub_two_mul_sum_card`, `npgContractionRate_pos`, `npgContractionRate_lt_one`,
  `tendsto_qreGap_npgIter_zero`. See `README.md#formalization-notes` for details on the
  step-size range $0 < \eta \le 1 / \tau$ in `qreGap_npgIter_le` and the general bound
  `qreGap_npgIter_le_abs`.
-/

public section

namespace Papers.arxiv_2405_02769

open ProbabilityTheory GameTheory InformationTheory

/-! ### QRE-Gap, NE-Gap, and KL-Divergence Characterization (Equation (4)) -/

private theorem mul_sup'_of_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) : c * s.sup' hs f = s.sup' hs (fun i ↦ c * f i) := by
  apply le_antisymm
  · obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hsup]; exact Finset.le_sup' (fun j ↦ c * f j) hi
  · rw [Finset.sup'_le_iff]; intro i hi
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc

/-- Single-agent QRE optimality gap
$\sup_{\pi_i' \in \Delta(\mathcal{A}_i)} \{\hat{r}_i(\pi_i', \pi_{-i}) - \hat{r}_i(\pi)\}$,
stated directly via `GameTheory.playerRegretOn`. -/
noncomputable def StrategicGame.agentQreGap {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (π : ∀ j, A j → ℝ) (i : Fin n) : ℝ :=
  GameTheory.playerRegretOn
    (fun j ↦ {p : A j → ℝ | ProbabilityTheory.IsProbDist p}) (G.regReward τ) i π

theorem agentQreGap_def {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (π : ∀ j, A j → ℝ) (i : Fin n) :
    G.agentQreGap τ π i =
      sSup ((fun π_i' : A i → ℝ ↦
        G.regReward τ i (Function.update π i π_i') - G.regReward τ i π) ''
        {π_i' | ProbabilityTheory.IsProbDist π_i'}) := by
  rw [StrategicGame.agentQreGap, GameTheory.playerRegretOn_def]

/-- System QRE-gap $\mathrm{QRE\text{-}gap}(\pi) = \max_{i \in [n]}
\sup_{\pi_i' \in \Delta(\mathcal{A}_i)} \{\hat{r}_i(\pi_i', \pi_{-i}) - \hat{r}_i(\pi)\}$. -/
noncomputable def StrategicGame.qreGap {n : ℕ} [NeZero n] {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (π : ∀ j, A j → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G.agentQreGap τ π i)

theorem qreGap_def {n : ℕ} [NeZero n] {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ : ℝ) (π : ∀ j, A j → ℝ) :
    G.qreGap τ π = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G.agentQreGap τ π i) := by rfl

/-- System Nash equilibrium gap $\mathrm{NE\text{-}gap}(\pi) = \mathrm{QRE\text{-}gap}_0(\pi)$,
obtained by setting the entropy regularization factor $\tau = 0$. -/
noncomputable def StrategicGame.neGap {n : ℕ} [NeZero n] {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (π : ∀ j, A j → ℝ) : ℝ := G.qreGap 0 π

theorem neGap_def {n : ℕ} [NeZero n] {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (π : ∀ j, A j → ℝ) :
    G.neGap π = G.qreGap 0 π := by rfl

/-- For $\tau = 0$, the QRE-gap recovers the NE-gap. -/
@[simp] theorem qreGap_zero_eq_neGap {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) (π : ∀ j, A j → ℝ) :
    G.qreGap 0 π = G.neGap π := by rfl

/-- For $\tau = 0$, the single-agent optimality gap `G.agentQreGap 0 π i` equals the difference
between the maximum pure-strategy marginalized reward $\max_{a_i \in \mathcal{A}_i} \bar{r}_i(a_i)$
and the agent's current expected reward $r_i(\pi)$. -/
theorem agentQreGap_zero_eq {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    (π : ∀ j, A j → ℝ) (i : Fin n) :
    G.agentQreGap 0 π i =
      Finset.univ.sup' Finset.univ_nonempty (G.marginalReward i π) - G.expectedReward i π := by
  classical
  rw [agentQreGap_def]
  obtain ⟨a_max, _, ha_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (G.marginalReward i π)
  apply IsGreatest.csSup_eq
  refine ⟨⟨Pi.single a_max 1, ProbabilityTheory.isProbDist_pi_single a_max, ?_⟩, ?_⟩
  · dsimp only
    rw [regReward_zero_eq_expectedReward, regReward_zero_eq_expectedReward,
      ← marginalReward_eq_expectedReward_single, ha_max]
  · rintro _ ⟨π_i', hπ_i', rfl⟩
    dsimp only; rw [regReward_zero_eq_expectedReward, regReward_zero_eq_expectedReward]
    refine sub_le_sub_right ?_ _
    rw [expectedReward_update_eq_dotProduct_marginalReward, dotProduct]
    calc
      ∑ a_i : A i, π_i' a_i * G.marginalReward i π a_i ≤
          ∑ a_i : A i, π_i' a_i * Finset.univ.sup' Finset.univ_nonempty (G.marginalReward i π) :=
        Finset.sum_le_sum fun a_i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (G.marginalReward i π) (Finset.mem_univ a_i)) (hπ_i'.nonneg a_i)
      _ = Finset.univ.sup' Finset.univ_nonempty (G.marginalReward i π) := by
        rw [← Finset.sum_mul, hπ_i'.sum_eq_one, one_mul]

/-- For $\tau = 0$ and any joint policy $\pi$, the NE-gap (`G.qreGap 0 π`) is non-negative. -/
theorem qreGap_zero_nonneg {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {π : ∀ j, A j → ℝ} (hπ : IsJointPolicy π) : 0 ≤ G.qreGap 0 π := by
  have i₀ : Fin n := 0
  refine le_trans ?_ (Finset.le_sup' (fun i ↦ G.agentQreGap 0 π i) (Finset.mem_univ i₀))
  rw [agentQreGap_zero_eq, sub_nonneg, expectedReward_eq_dotProduct_marginalReward, dotProduct]
  calc
    ∑ a_i : A i₀, π i₀ a_i * G.marginalReward i₀ π a_i ≤
        ∑ a_i : A i₀,
          π i₀ a_i * Finset.univ.sup' Finset.univ_nonempty (G.marginalReward i₀ π) :=
      Finset.sum_le_sum fun a_i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (G.marginalReward i₀ π) (Finset.mem_univ a_i)) ((hπ.apply i₀).nonneg a_i)
    _ = Finset.univ.sup' Finset.univ_nonempty (G.marginalReward i₀ π) := by
      rw [← Finset.sum_mul, (hπ.apply i₀).sum_eq_one, one_mul]

theorem neGap_nonneg {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {π : ∀ j, A j → ℝ} (hπ : IsJointPolicy π) : 0 ≤ G.neGap π := qreGap_zero_nonneg G hπ

/-- A valid joint policy $\pi$ has $\mathrm{NE\text{-}gap}(\pi) = 0$ if and only if $\pi$ is a
Nash equilibrium. -/
theorem neGap_eq_zero_iff_isNashEquilibrium {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {π : ∀ j, A j → ℝ} (hπ : IsJointPolicy π) : G.neGap π = 0 ↔ G.IsNashEquilibrium π := by
  classical
  rw [isNashEquilibrium_iff]
  constructor
  · intro hgap
    refine ⟨hπ, fun i π_i' hπ_i' ↦ ?_⟩
    have hle : G.qreGap 0 π ≤ 0 := by rw [← neGap_def]; exact hgap.le
    rw [qreGap_def, Finset.sup'_le_iff] at hle
    have hi := hle i (Finset.mem_univ i)
    rw [agentQreGap_zero_eq, sub_nonpos] at hi
    rw [expectedReward_update_eq_dotProduct_marginalReward, dotProduct]
    calc
      ∑ a_i : A i, π_i' a_i * G.marginalReward i π a_i ≤
          ∑ a_i : A i, π_i' a_i * Finset.univ.sup' Finset.univ_nonempty (G.marginalReward i π) :=
        Finset.sum_le_sum fun a_i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (G.marginalReward i π) (Finset.mem_univ a_i)) (hπ_i'.nonneg a_i)
      _ = Finset.univ.sup' Finset.univ_nonempty (G.marginalReward i π) := by
        rw [← Finset.sum_mul, hπ_i'.sum_eq_one, one_mul]
      _ ≤ G.expectedReward i π := hi
  · rintro ⟨_, hNE⟩
    apply le_antisymm
    · rw [neGap_def, qreGap_def, Finset.sup'_le_iff]; intro i _
      rw [agentQreGap_zero_eq, sub_nonpos, Finset.sup'_le_iff]; intro a_i _
      rw [marginalReward_eq_expectedReward_single]
      exact hNE i (Pi.single a_i 1) (ProbabilityTheory.isProbDist_pi_single a_i)
    · exact neGap_nonneg G hπ

/-- For $\tau > 0$, the supremum in `G.agentQreGap τ π i` over $\pi_i' \in \Delta(\mathcal{A}_i)$
is achieved at the Boltzmann best-response policy `G.qreBestResponse τ π i`. -/
theorem agentQreGap_eq_regReward_qreBestResponse_sub {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ : ℝ} (hτ : 0 < τ) (π : ∀ j, A j → ℝ) (i : Fin n) :
    G.agentQreGap τ π i =
      G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) - G.regReward τ i π := by
  rw [agentQreGap_def]; apply IsGreatest.csSup_eq
  refine ⟨⟨G.qreBestResponse τ π i, isProbDist_qreBestResponse G τ π i, rfl⟩, ?_⟩
  rintro _ ⟨π_i', hπ_i', rfl⟩
  exact sub_le_sub_right (regReward_update_le_qreBestResponse G hτ π i hπ_i') _

/-- For $\tau > 0$, the system QRE-gap equals the maximum over agents $i \in [n]$ of the
regularized reward gain achieved by the Boltzmann best response $\pi_i^*$. -/
theorem qreGap_eq_max_qreBestResponse_sub {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ : ℝ} (hτ : 0 < τ) (π : ∀ j, A j → ℝ) :
    G.qreGap τ π = Finset.univ.sup' Finset.univ_nonempty (fun i ↦
      G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) - G.regReward τ i π) := by
  rw [qreGap_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦
    agentQreGap_eq_regReward_qreBestResponse_sub G hτ π i

/-- Equation (4) intermediate decomposition of the QRE-gap into expected marginalized reward
differences and Shannon entropy differences:
$\mathrm{QRE\text{-}gap}(\pi) = \max_{i \in [n]} \left[
\langle \pi_i^* - \pi_i, \bar{r}_i \rangle +
\tau (\mathcal{H}(\pi_i^*) - \mathcal{H}(\pi_i))\right]$. -/
theorem qreGap_eq_max_dotProduct_add_entropy {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ : ℝ} (hτ : 0 < τ) (π : ∀ j, A j → ℝ) :
    G.qreGap τ π = Finset.univ.sup' Finset.univ_nonempty (fun i ↦
      (G.qreBestResponse τ π i - π i) ⬝ᵥ G.marginalReward i π +
        τ * (shannonEntropy (G.qreBestResponse τ π i) - shannonEntropy (π i))) := by
  rw [qreGap_eq_max_qreBestResponse_sub G hτ π]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [regReward_update_eq, regReward_def, expectedReward_eq_dotProduct_marginalReward,
    sub_dotProduct]
  ring

/-- Equation (4) (`eq:QRE-gap`): KL-divergence representation of the QRE-gap via
`InformationTheory.discreteKLDiv`:
$\mathrm{QRE\text{-}gap}(\pi) = \tau \max_{i \in [n]} D_{\mathrm{KL}}(\pi_i \| \pi_i^*)$. -/
theorem qreGap_eq_tau_mul_max_kl {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ : ℝ} (hτ : 0 < τ) {π : ∀ j, A j → ℝ} (hπ : IsJointPolicy π) :
    G.qreGap τ π = τ * Finset.univ.sup' Finset.univ_nonempty (fun i ↦
      InformationTheory.discreteKLDiv (π i) (G.qreBestResponse τ π i)) := by
  rw [qreGap_eq_max_qreBestResponse_sub G hτ π,
    mul_sup'_of_nonneg Finset.univ Finset.univ_nonempty _ hτ.le]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  exact regReward_qreBestResponse_sub G hτ.ne' π i (hπ.apply i)

/-- Explicit inner-product form of Equation (4) (`eq:QRE-gap`):
$\mathrm{QRE\text{-}gap}(\pi) =
\tau \max_{i \in [n]} \langle \pi_i, \log \pi_i - \log \pi_i^* \rangle$. -/
theorem qreGap_eq_tau_mul_max_dotProduct_log_sub {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ : ℝ} (hτ : 0 < τ) {π : ∀ j, A j → ℝ} (hπ : IsJointPolicy π) :
    G.qreGap τ π = τ * Finset.univ.sup' Finset.univ_nonempty (fun i ↦
      π i ⬝ᵥ fun a_i ↦ Real.log (π i a_i) - Real.log (G.qreBestResponse τ π i a_i)) := by
  rw [qreGap_eq_tau_mul_max_kl G hτ hπ]
  congr 1
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦
    discreteKLDiv_eq_dotProduct_log_sub (isPosProbDist_qreBestResponse G τ π i).pos

/-- For $\tau > 0$ and any joint policy $\pi$, the QRE-gap is non-negative. -/
theorem qreGap_nonneg {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ : ℝ} (hτ : 0 < τ) {π : ∀ j, A j → ℝ} (hπ : IsJointPolicy π) : 0 ≤ G.qreGap τ π := by
  rw [qreGap_eq_max_qreBestResponse_sub G hτ π]
  have i₀ : Fin n := 0
  refine le_trans ?_ (Finset.le_sup'
    (fun i ↦ G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) - G.regReward τ i π)
    (Finset.mem_univ i₀))
  simpa [Function.update_eq_self] using
    sub_nonneg.mpr (regReward_update_le_qreBestResponse G hτ π i₀ (hπ.apply i₀))

/-- For $\tau > 0$, a valid joint policy $\pi$ has $\mathrm{QRE\text{-}gap}(\pi) = 0$ if and only
if $\pi$ is a Quantal Response Equilibrium. -/
theorem qreGap_eq_zero_iff_isQRE {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ : ℝ} (hτ : 0 < τ) {π : ∀ j, A j → ℝ} (hπ : IsJointPolicy π) :
    G.qreGap τ π = 0 ↔ G.IsQRE τ π := by
  rw [isQRE_iff_eq_qreBestResponse G hτ hπ]
  constructor
  · intro hgap i
    have hle : G.qreGap τ π ≤ 0 := hgap.le
    rw [qreGap_eq_max_qreBestResponse_sub G hτ π, Finset.sup'_le_iff] at hle
    have hi := hle i (Finset.mem_univ i)
    have hge : 0 ≤ G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) -
        G.regReward τ i π := by
      simpa [Function.update_eq_self] using
        sub_nonneg.mpr (regReward_update_le_qreBestResponse G hτ π i (hπ.apply i))
    have heq : G.regReward τ i (Function.update π i (π i)) =
        G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) := by
      rw [Function.update_eq_self]; linarith
    exact (regReward_update_eq_qreBestResponse_iff G hτ π i (hπ.apply i)).mp heq
  · intro hEq
    rw [qreGap_eq_max_qreBestResponse_sub G hτ π]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _; rw [← hEq i, Function.update_eq_self, sub_self]
    · have i₀ : Fin n := 0
      refine le_trans ?_ (Finset.le_sup'
        (fun i ↦ G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) -
          G.regReward τ i π) (Finset.mem_univ i₀))
      rw [← hEq i₀, Function.update_eq_self, sub_self]

/-! ### Auxiliary Sequence $\xi_i^k$ (Equations (5)–(6)) and Linear Convergence (Theorem 3.3) -/

/-- Equation (5) (`eq:aux-def`): the unnormalized auxiliary sequence
$\{\xi_i^k\}_{k \in \mathbb{N}}$ defined by
$\xi_i^0(a_i) = \|\exp(\bar{r}_i^0 / \tau)\|_1 \, \pi_i^0(a_i)$ and
$\xi_i^{k+1}(a_i) = \xi_i^k(a_i)^{1 - \eta \tau} \exp(\eta \bar{r}_i^k(a_i))$. -/
noncomputable def StrategicGame.auxSeq {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π₀ : ∀ j, A j → ℝ) : ℕ → ∀ i : Fin n, A i → ℝ
  | 0, i, a_i =>
      GameTheory.l1NormVec (fun b : A i ↦ Real.exp (G.marginalReward i π₀ b / τ)) * π₀ i a_i
  | k + 1, i, a_i =>
      (auxSeq G τ η π₀ k i a_i) ^ (1 - η * τ) *
        Real.exp (η * G.marginalReward i (G.npgIter τ η π₀ k) a_i)

@[simp] theorem auxSeq_zero {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π₀ : ∀ j, A j → ℝ) (i : Fin n) (a_i : A i) :
    G.auxSeq τ η π₀ 0 i a_i =
      GameTheory.l1NormVec (fun b : A i ↦ Real.exp (G.marginalReward i π₀ b / τ)) * π₀ i a_i := by
  rfl

@[simp] theorem auxSeq_succ {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    (π₀ : ∀ j, A j → ℝ) (k : ℕ) (i : Fin n) (a_i : A i) :
    G.auxSeq τ η π₀ (k + 1) i a_i =
      (G.auxSeq τ η π₀ k i a_i) ^ (1 - η * τ) *
        Real.exp (η * G.marginalReward i (G.npgIter τ η π₀ k) a_i) := by rfl

private theorem l1NormVec_exp_eq_sum_exp {α : Type*} [Fintype α] (θ : α → ℝ) :
    GameTheory.l1NormVec (fun b : α ↦ Real.exp (θ b)) = ∑ b : α, Real.exp (θ b) := by
  rw [GameTheory.l1NormVec_apply]
  exact Finset.sum_congr rfl fun b _ ↦ abs_of_pos (Real.exp_pos (θ b))

theorem auxSeq_pos {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) (i : Fin n) (a_i : A i) :
    0 < G.auxSeq τ η π₀ k i a_i := by
  induction k with
  | zero =>
    rw [auxSeq_zero, l1NormVec_exp_eq_sum_exp]
    exact mul_pos (Finset.sum_exp_pos Finset.univ_nonempty _) ((hπ₀.apply i).pos a_i)
  | succ k ih =>
    rw [auxSeq_succ]; exact mul_pos (Real.rpow_pos_of_pos ih _) (Real.exp_pos _)

/-- At every iteration $k$, the NPG policy $\pi_i^k$ is the softmax of $\log \xi_i^k$. -/
theorem npgIter_eq_softmax_log_auxSeq {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) (i : Fin n) :
    G.npgIter τ η π₀ k i =
      (Finset.univ : Finset (A i)).softmax (fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i)) := by
  induction k with
  | zero =>
    ext a_i; rw [npgIter_zero, Finset.softmax_apply]
    have hexp : ∀ b : A i, Real.exp (Real.log (G.auxSeq τ η π₀ 0 i b)) =
        GameTheory.l1NormVec (fun c : A i ↦ Real.exp (G.marginalReward i π₀ c / τ)) *
          π₀ i b := fun b ↦ by
      rw [Real.exp_log (auxSeq_pos G τ η hπ₀ 0 i b), auxSeq_zero]
    simp_rw [hexp, ← Finset.mul_sum, (hπ₀.apply i).sum_eq_one, mul_one]
    have hZ :
        GameTheory.l1NormVec (fun c : A i ↦ Real.exp (G.marginalReward i π₀ c / τ)) ≠ 0 := by
      rw [l1NormVec_exp_eq_sum_exp]; exact (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
    exact (mul_div_cancel_left₀ (π₀ i a_i) hZ).symm
  | succ k ih =>
    have hpos_k : ∀ a_i, 0 < G.npgIter τ η π₀ k i a_i :=
      ((isPosJointPolicy_npgIter G τ η hπ₀ k).apply i).pos
    rw [npgIter_succ, npgStep_def, npgAgentStep_eq_softmax G τ η hpos_k]
    have hlog_k : ∀ a_i : A i, Real.log (G.npgIter τ η π₀ k i a_i) =
        Real.log (G.auxSeq τ η π₀ k i a_i) -
          (Finset.univ : Finset (A i)).logSumExp
            (fun b ↦ Real.log (G.auxSeq τ η π₀ k i b)) := fun a_i ↦ by
      rw [congrFun ih a_i, Finset.log_softmax Finset.univ_nonempty]
    have hlog_succ : ∀ a_i : A i, Real.log (G.auxSeq τ η π₀ (k + 1) i a_i) =
        (1 - η * τ) * Real.log (G.auxSeq τ η π₀ k i a_i) +
          η * G.marginalReward i (G.npgIter τ η π₀ k) a_i := fun a_i ↦ by
      have hpos_aux := auxSeq_pos G τ η hπ₀ k i a_i
      rw [auxSeq_succ, Real.log_mul (Real.rpow_pos_of_pos hpos_aux _).ne' (Real.exp_pos _).ne',
        Real.log_rpow hpos_aux, Real.log_exp]
    have hshift : (fun a_i ↦ (1 - η * τ) * Real.log (G.npgIter τ η π₀ k i a_i) +
        η * G.marginalReward i (G.npgIter τ η π₀ k) a_i) =
        fun a_i ↦ Real.log (G.auxSeq τ η π₀ (k + 1) i a_i) +
          (-(1 - η * τ) * (Finset.univ : Finset (A i)).logSumExp
            (fun b ↦ Real.log (G.auxSeq τ η π₀ k i b))) := by
      ext a_i; rw [hlog_k a_i, hlog_succ a_i]; ring
    rw [hshift, Finset.softmax_add_const]

/-- At every iteration $k$, the NPG policy satisfies $\pi_i^k(a_i) \propto \exp(\log \xi_i^k(a_i))$.
-/
theorem isProportionalExp_npgIter_log_auxSeq {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) (i : Fin n) :
    IsProportionalExp (G.npgIter τ η π₀ k i)
      (fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i)) := by
  rw [npgIter_eq_softmax_log_auxSeq G τ η hπ₀ k i]; exact isProportionalExp_softmax _

/-- Base-case log-ratio identity at $k = 0$:
$\log \xi_i^0(a_i) - \bar{r}_i^0(a_i)/\tau = \log \pi_i^0(a_i) - \log \pi_i^{0*}(a_i)$. -/
theorem log_auxSeq_zero_sub_div_tau {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (i : Fin n) (a_i : A i) :
    Real.log (G.auxSeq τ η π₀ 0 i a_i) - G.marginalReward i π₀ a_i / τ =
      Real.log (π₀ i a_i) - Real.log (G.qreBestResponse τ π₀ i a_i) := by
  rw [auxSeq_zero, l1NormVec_exp_eq_sum_exp,
    Real.log_mul (Finset.sum_exp_pos Finset.univ_nonempty _).ne' ((hπ₀.apply i).pos a_i).ne',
    log_qreBestResponse, Finset.logSumExp_def]
  ring

/-- One-step logarithmic increment of the auxiliary sequence:
$\log \xi_i^{k+1}(a_i) = (1 - \eta \tau) \log \xi_i^k(a_i) + \eta \bar{r}_i^k(a_i)$. -/
theorem log_auxSeq_succ {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) (τ η : ℝ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) (i : Fin n) (a_i : A i) :
    Real.log (G.auxSeq τ η π₀ (k + 1) i a_i) =
      (1 - η * τ) * Real.log (G.auxSeq τ η π₀ k i a_i) +
        η * G.marginalReward i (G.npgIter τ η π₀ k) a_i := by
  have hpos := auxSeq_pos G τ η hπ₀ k i a_i
  rw [auxSeq_succ, Real.log_mul (Real.rpow_pos_of_pos hpos _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hpos, Real.log_exp]

/-- Step-to-step logarithmic difference of the auxiliary sequence for $\tau \ne 0$:
$\log \xi_i^{k+1}(a_i) - \log \xi_i^k(a_i) =
-\eta \tau (\log \xi_i^k(a_i) - \bar{r}_i^k(a_i)/\tau)$. -/
theorem log_auxSeq_succ_sub_log_auxSeq {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ : ℝ} (hτ : τ ≠ 0) (η : ℝ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) (i : Fin n) (a_i : A i) :
    Real.log (G.auxSeq τ η π₀ (k + 1) i a_i) - Real.log (G.auxSeq τ η π₀ k i a_i) =
      -η * τ * (Real.log (G.auxSeq τ η π₀ k i a_i) -
        G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ) := by
  rw [log_auxSeq_succ G τ η hπ₀ k i a_i]
  have hmul : τ * (G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ) =
      G.marginalReward i (G.npgIter τ η π₀ k) a_i := mul_div_cancel₀ _ hτ
  linear_combination -η * hmul

/-- Equation (6) (`eq:aux-iter`): exact two-step recurrence for the log-auxiliary sequence deviation
from the scaled marginalized reward:
$\log \xi_i^{k+1}(a_i) - \bar{r}_i^{k+1}(a_i)/\tau =
(1 - \eta \tau)\left(\log \xi_i^k(a_i) - \bar{r}_i^k(a_i)/\tau\right) +
\left(\bar{r}_i^k(a_i) - \bar{r}_i^{k+1}(a_i)\right)/\tau$. -/
theorem log_auxSeq_succ_sub_div_tau {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ : ℝ} (hτ : τ ≠ 0) (η : ℝ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) (i : Fin n) (a_i : A i) :
    Real.log (G.auxSeq τ η π₀ (k + 1) i a_i) -
        G.marginalReward i (G.npgIter τ η π₀ (k + 1)) a_i / τ =
      (1 - η * τ) * (Real.log (G.auxSeq τ η π₀ k i a_i) -
        G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ) +
      (G.marginalReward i (G.npgIter τ η π₀ k) a_i -
        G.marginalReward i (G.npgIter τ η π₀ (k + 1)) a_i) / τ := by
  rw [log_auxSeq_succ G τ η hπ₀ k i a_i]
  have hmul : τ * (G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ) =
      G.marginalReward i (G.npgIter τ η π₀ k) a_i := mul_div_cancel₀ _ hτ
  linear_combination -η * hmul

/-- Bound on the marginalized reward change between consecutive NPG iterations:
$\|\bar{r}_i^{k+1} - \bar{r}_i^k\|_\infty \le
\left(2 \eta \tau \sum_{j=1}^n |\mathcal{A}_j|\right)
\max_{j \in [n]} \|\log \xi_j^k - \bar{r}_j^k / \tau\|_\infty$. -/
theorem norm_marginalReward_npgIter_succ_sub_le {n : ℕ} [NeZero n]
    {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : StrategicGame n A) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) (i : Fin n) :
    ‖G.marginalReward i (G.npgIter τ η π₀ (k + 1)) -
        G.marginalReward i (G.npgIter τ η π₀ k)‖ ≤
      (2 * η * τ * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) *
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦
          ‖fun a_j ↦ Real.log (G.auxSeq τ η π₀ k j a_j) -
            G.marginalReward j (G.npgIter τ η π₀ k) a_j / τ‖) := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun j ↦
    ‖fun a_j ↦ Real.log (G.auxSeq τ η π₀ k j a_j) -
      G.marginalReward j (G.npgIter τ η π₀ k) a_j / τ‖)
  have hπ_k := isPosJointPolicy_npgIter G τ η hπ₀ k
  have hπ_succ := isPosJointPolicy_npgIter G τ η hπ₀ (k + 1)
  have hper_agent : ∀ j : Fin n,
      GameTheory.l1NormVec (G.npgIter τ η π₀ (k + 1) j - G.npgIter τ η π₀ k j) ≤
      (Fintype.card (A j) : ℝ) * (2 * η * τ * M) := fun j ↦ by
    have h1 := l1NormVec_le_card_mul_norm (G.npgIter τ η π₀ (k + 1) j - G.npgIter τ η π₀ k j)
    have h2 := norm_sub_le_norm_log_sub (hπ_succ.apply j) (hπ_k.apply j)
    have h3 := norm_log_sub_le_two_mul_of_isProportionalExp
      (hπ_succ.apply j).isProbDist (hπ_k.apply j).isProbDist
      (isProportionalExp_npgIter_log_auxSeq G τ η hπ₀ (k + 1) j)
      (isProportionalExp_npgIter_log_auxSeq G τ η hπ₀ k j)
    have h4 : ((fun a_j ↦ Real.log (G.auxSeq τ η π₀ (k + 1) j a_j)) -
        (fun a_j ↦ Real.log (G.auxSeq τ η π₀ k j a_j))) =
        (-η * τ) • (fun a_j ↦ Real.log (G.auxSeq τ η π₀ k j a_j) -
          G.marginalReward j (G.npgIter τ η π₀ k) a_j / τ) := by
      ext a_j; exact log_auxSeq_succ_sub_log_auxSeq G hτ.ne' η hπ₀ k j a_j
    have h5 : ‖(fun a_j ↦ Real.log (G.auxSeq τ η π₀ (k + 1) j a_j)) -
        (fun a_j ↦ Real.log (G.auxSeq τ η π₀ k j a_j))‖ ≤ η * τ * M := by
      rw [h4, norm_smul, Real.norm_eq_abs, show |-η * τ| = η * τ by
        rw [neg_mul, abs_neg, abs_of_pos (mul_pos hη hτ)]]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun l ↦ ‖fun a_l ↦ Real.log (G.auxSeq τ η π₀ k l a_l) -
          G.marginalReward l (G.npgIter τ η π₀ k) a_l / τ‖) (Finset.mem_univ j))
        (mul_nonneg hη.le hτ.le)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (h2.trans (h3.trans (by linarith))) (Nat.cast_nonneg _))
  calc
    ‖G.marginalReward i (G.npgIter τ η π₀ (k + 1)) -
        G.marginalReward i (G.npgIter τ η π₀ k)‖ ≤
        ∑ j : Fin n, GameTheory.l1NormVec (G.npgIter τ η π₀ (k + 1) j - G.npgIter τ η π₀ k j) :=
      G.norm_marginalReward_sub_le_sum hπ_succ.isJointPolicy hπ_k.isJointPolicy i
    _ ≤ ∑ j : Fin n, (Fintype.card (A j) : ℝ) * (2 * η * τ * M) :=
      Finset.sum_le_sum fun j _ ↦ hper_agent j
    _ = (2 * η * τ * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) * M := by
      rw [← Finset.sum_mul]; ring

/-- One-step contraction inequality for the auxiliary sequence deviation with general step size
$\eta > 0$ and $\tau > 0$. -/
theorem sup_norm_log_auxSeq_succ_sub_div_tau_le_abs {n : ℕ} [NeZero n]
    {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : StrategicGame n A) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦
        ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ (k + 1) i a_i) -
          G.marginalReward i (G.npgIter τ η π₀ (k + 1)) a_i / τ‖) ≤
      (|1 - η * τ| + 2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦
          ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i) -
            G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ‖) := by
  let M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦
    ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i) -
      G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ‖)
  rw [Finset.sup'_le_iff]; intro i _
  have hrec : (fun a_i ↦ Real.log (G.auxSeq τ η π₀ (k + 1) i a_i) -
      G.marginalReward i (G.npgIter τ η π₀ (k + 1)) a_i / τ) =
      (1 - η * τ) • (fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i) -
        G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ) +
      τ⁻¹ • (G.marginalReward i (G.npgIter τ η π₀ k) -
        G.marginalReward i (G.npgIter τ η π₀ (k + 1))) := by
    ext a_i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, inv_mul_eq_div]
    exact log_auxSeq_succ_sub_div_tau G hτ.ne' η hπ₀ k i a_i
  have h1 : ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ (k + 1) i a_i) -
      G.marginalReward i (G.npgIter τ η π₀ (k + 1)) a_i / τ‖ ≤
      |1 - η * τ| * ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i) -
        G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ‖ +
      τ⁻¹ * ‖G.marginalReward i (G.npgIter τ η π₀ (k + 1)) -
        G.marginalReward i (G.npgIter τ η π₀ k)‖ := by
    rw [hrec]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ),
      norm_sub_rev (G.marginalReward i (G.npgIter τ η π₀ k))]
  have h2 : ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i) -
      G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ‖ ≤ M :=
    Finset.le_sup' (fun j ↦ ‖fun a_j ↦ Real.log (G.auxSeq τ η π₀ k j a_j) -
      G.marginalReward j (G.npgIter τ η π₀ k) a_j / τ‖) (Finset.mem_univ i)
  have h3 := norm_marginalReward_npgIter_succ_sub_le G hτ hη hπ₀ k i
  have h4 : τ⁻¹ * ‖G.marginalReward i (G.npgIter τ η π₀ (k + 1)) -
      G.marginalReward i (G.npgIter τ η π₀ k)‖ ≤
      (2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) * M := by
    calc
      τ⁻¹ * ‖G.marginalReward i (G.npgIter τ η π₀ (k + 1)) -
          G.marginalReward i (G.npgIter τ η π₀ k)‖ ≤
          τ⁻¹ * ((2 * η * τ * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) * M) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hτ.le)
      _ = (2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) * M := by
        have hτ' : τ ≠ 0 := hτ.ne'; field_simp [hτ']
  calc
    ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ (k + 1) i a_i) -
        G.marginalReward i (G.npgIter τ η π₀ (k + 1)) a_i / τ‖ ≤
        |1 - η * τ| * M + (2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) * M :=
      h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) h4)
    _ = (|1 - η * τ| + 2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) * M := by ring

/-- Multi-step geometric bound for the auxiliary sequence deviation with general step size
$\eta > 0$ and $\tau > 0$. -/
theorem sup_norm_log_auxSeq_sub_div_tau_le_abs {n : ℕ} [NeZero n]
    {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : StrategicGame n A) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦
        ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i) -
          G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ‖) ≤
      (|1 - η * τ| + 2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) ^ k *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦
          ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ 0 i a_i) -
            G.marginalReward i π₀ a_i / τ‖) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrate : 0 ≤ |1 - η * τ| + 2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ) :=
      add_nonneg (abs_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_two hη.le) (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _))
    calc
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦
          ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ (k + 1) i a_i) -
            G.marginalReward i (G.npgIter τ η π₀ (k + 1)) a_i / τ‖) ≤
          (|1 - η * τ| + 2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) *
            Finset.univ.sup' Finset.univ_nonempty (fun i ↦
              ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i) -
                G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ‖) :=
        sup_norm_log_auxSeq_succ_sub_div_tau_le_abs G hτ hη hπ₀ k
      _ ≤ (|1 - η * τ| + 2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) *
            ((|1 - η * τ| + 2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) ^ k *
              Finset.univ.sup' Finset.univ_nonempty (fun i ↦
                ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ 0 i a_i) -
                  G.marginalReward i π₀ a_i / τ‖)) :=
        mul_le_mul_of_nonneg_left ih hrate
      _ = (|1 - η * τ| + 2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) ^ (k + 1) *
            Finset.univ.sup' Finset.univ_nonempty (fun i ↦
              ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ 0 i a_i) -
                G.marginalReward i π₀ a_i / τ‖) := by rw [pow_succ']; ring

/-- Multi-step geometric bound for the auxiliary sequence deviation under $0 < \eta \le 1 / \tau$.
-/
theorem sup_norm_log_auxSeq_sub_div_tau_le {n : ℕ} [NeZero n]
    {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : StrategicGame n A) {τ η : ℝ} (hτ : 0 < τ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / τ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦
        ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i) -
          G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ‖) ≤
      (1 - η * τ + 2 * η * ∑ j : Fin n, (Fintype.card (A j) : ℝ)) ^ k *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦
          ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ 0 i a_i) -
            G.marginalReward i π₀ a_i / τ‖) := by
  have h1 : 0 ≤ 1 - η * τ := by linarith [(le_div_iff₀ hτ).mp hη_le]
  simpa [abs_of_nonneg h1] using sup_norm_log_auxSeq_sub_div_tau_le_abs G hτ hη_pos hπ₀ k

/-- Upper bound on the QRE-gap at iteration $k$ in terms of the $k$-th auxiliary sequence
deviation. -/
theorem qreGap_npgIter_le_two_mul_tau_mul_sup_auxSeq {n : ℕ} [NeZero n]
    {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : StrategicGame n A) {τ η : ℝ} (hτ : 0 < τ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) :
    G.qreGap τ (G.npgIter τ η π₀ k) ≤
      2 * τ * Finset.univ.sup' Finset.univ_nonempty (fun i ↦
        ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i) -
          G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ‖) := by
  have hπ_k := isPosJointPolicy_npgIter G τ η hπ₀ k
  rw [qreGap_eq_tau_mul_max_dotProduct_log_sub G hτ hπ_k.isJointPolicy, mul_comm 2 τ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hτ.le
  rw [mul_sup'_of_nonneg Finset.univ Finset.univ_nonempty _ zero_le_two, Finset.sup'_le_iff]
  intro i _
  refine le_trans ?_ (Finset.le_sup' (fun j ↦
    2 * ‖fun a_j ↦ Real.log (G.auxSeq τ η π₀ k j a_j) -
      G.marginalReward j (G.npgIter τ η π₀ k) a_j / τ‖) (Finset.mem_univ i))
  calc
    G.npgIter τ η π₀ k i ⬝ᵥ (fun a_i ↦ Real.log (G.npgIter τ η π₀ k i a_i) -
        Real.log (G.qreBestResponse τ (G.npgIter τ η π₀ k) i a_i)) ≤
        ‖fun a_i ↦ Real.log (G.npgIter τ η π₀ k i a_i) -
          Real.log (G.qreBestResponse τ (G.npgIter τ η π₀ k) i a_i)‖ :=
      dotProduct_le_norm (hπ_k.apply i).isProbDist _
    _ ≤ 2 * ‖(fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i)) -
          (fun a_i ↦ G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ)‖ :=
      norm_log_sub_le_two_mul_of_isProportionalExp
        (hπ_k.apply i).isProbDist (isProbDist_qreBestResponse G τ (G.npgIter τ η π₀ k) i)
        (isProportionalExp_npgIter_log_auxSeq G τ η hπ₀ k i)
        (isProportionalExp_qreBestResponse G τ (G.npgIter τ η π₀ k) i)

/-- General-step-size bound on the QRE-gap of independent NPG updates for all $\tau > 0$ and
$\eta > 0$. -/
theorem qreGap_npgIter_le_abs {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ η : ℝ} (hτ : 0 < τ) (hη_pos : 0 < η)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) :
    G.qreGap τ (G.npgIter τ η π₀ k) ≤
      2 * τ * (|1 - η * τ| + 2 * η * ∑ i : Fin n, (Fintype.card (A i) : ℝ)) ^ k *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦
          ‖fun a_i ↦ Real.log (π₀ i a_i) - Real.log (G.qreBestResponse τ π₀ i a_i)‖) := by
  have hbase : Finset.univ.sup' Finset.univ_nonempty (fun i ↦
      ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ 0 i a_i) - G.marginalReward i π₀ a_i / τ‖) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦
        ‖fun a_i ↦ Real.log (π₀ i a_i) - Real.log (G.qreBestResponse τ π₀ i a_i)‖) := by
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    congr 1; ext a_i; exact log_auxSeq_zero_sub_div_tau G τ η hπ₀ i a_i
  calc
    G.qreGap τ (G.npgIter τ η π₀ k) ≤
        2 * τ * Finset.univ.sup' Finset.univ_nonempty (fun i ↦
          ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ k i a_i) -
            G.marginalReward i (G.npgIter τ η π₀ k) a_i / τ‖) :=
      qreGap_npgIter_le_two_mul_tau_mul_sup_auxSeq G hτ hπ₀ k
    _ ≤ 2 * τ * ((|1 - η * τ| + 2 * η * ∑ i : Fin n, (Fintype.card (A i) : ℝ)) ^ k *
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦
            ‖fun a_i ↦ Real.log (G.auxSeq τ η π₀ 0 i a_i) -
              G.marginalReward i π₀ a_i / τ‖)) :=
      mul_le_mul_of_nonneg_left
        (sup_norm_log_auxSeq_sub_div_tau_le_abs G hτ hη_pos hπ₀ k)
        (mul_nonneg zero_le_two hτ.le)
    _ = 2 * τ * (|1 - η * τ| + 2 * η * ∑ i : Fin n, (Fintype.card (A i) : ℝ)) ^ k *
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦
            ‖fun a_i ↦ Real.log (π₀ i a_i) - Real.log (G.qreBestResponse τ π₀ i a_i)‖) := by
      rw [hbase, ← mul_assoc]

/-- Theorem 3.3 (`thm:static`): linear convergence of independent NPG updates to Quantal Response
Equilibrium. For $\tau > 2 \sum_{i=1}^n |\mathcal{A}_i|$ and learning rate
$0 < \eta \le 1 / \tau$,
$\mathrm{QRE\text{-}gap}(\pi^k) \le
2 \tau \left(1 - \eta \tau + 2 \eta \sum_{i=1}^n |\mathcal{A}_i|\right)^k
\max_{i \in [n]} \|\log \pi_i^0 - \log \pi_i^{0*}\|_\infty$. -/
theorem qreGap_npgIter_le {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ η : ℝ} (hτ : 2 * (∑ i : Fin n, (Fintype.card (A i) : ℝ)) < τ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / τ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) (k : ℕ) :
    G.qreGap τ (G.npgIter τ η π₀ k) ≤
      2 * τ * (1 - η * τ + 2 * η * ∑ i : Fin n, (Fintype.card (A i) : ℝ)) ^ k *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦
          ‖fun a_i ↦ Real.log (π₀ i a_i) - Real.log (G.qreBestResponse τ π₀ i a_i)‖) := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (Fintype.card (A i) : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hτ_pos : 0 < τ := by linarith
  have h1 : 0 ≤ 1 - η * τ := by linarith [(le_div_iff₀ hτ_pos).mp hη_le]
  simpa [abs_of_nonneg h1] using qreGap_npgIter_le_abs G hτ_pos hη_pos hπ₀ k

/-- Whenever $\tau > 2 \sum_{i=1}^n |\mathcal{A}_i|$ and $\eta \le 1 / \tau$, the step size
automatically satisfies $\eta < \frac{1}{\tau - 2 \sum_{i=1}^n |\mathcal{A}_i|}$. -/
theorem eta_lt_inv_tau_sub_two_mul_sum_card {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {τ η : ℝ} (hτ : 2 * (∑ i : Fin n, (Fintype.card (A i) : ℝ)) < τ) (hη_le : η ≤ 1 / τ) :
    η < 1 / (τ - 2 * ∑ i : Fin n, (Fintype.card (A i) : ℝ)) := by
  have hcard_pos : 0 < ∑ i : Fin n, (Fintype.card (A i) : ℝ) :=
    Finset.sum_pos (fun i _ ↦ Nat.cast_pos.mpr Fintype.card_pos) Finset.univ_nonempty
  have hsub_pos : 0 < τ - 2 * ∑ i : Fin n, (Fintype.card (A i) : ℝ) := by linarith
  exact hη_le.trans_lt (one_div_lt_one_div_of_lt hsub_pos (by linarith))

/-- Under $\tau > 0$ and $0 < \eta \le 1 / \tau$, the one-step linear convergence factor
$1 - \eta \tau + 2 \eta \sum_{i=1}^n |\mathcal{A}_i|$ is strictly positive. -/
theorem npgContractionRate_pos {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {τ η : ℝ} (hτ : 0 < τ) (hη_pos : 0 < η) (hη_le : η ≤ 1 / τ) :
    0 < 1 - η * τ + 2 * η * ∑ i : Fin n, (Fintype.card (A i) : ℝ) := by
  have hcard_pos : 0 < ∑ i : Fin n, (Fintype.card (A i) : ℝ) :=
    Finset.sum_pos (fun i _ ↦ Nat.cast_pos.mpr Fintype.card_pos) Finset.univ_nonempty
  have h1 : 0 ≤ 1 - η * τ := by linarith [(le_div_iff₀ hτ).mp hη_le]
  have h2 : 0 < 2 * η * ∑ i : Fin n, (Fintype.card (A i) : ℝ) :=
    mul_pos (mul_pos two_pos hη_pos) hcard_pos
  linarith

/-- Under $\tau > 2 \sum_{i=1}^n |\mathcal{A}_i|$ and $\eta > 0$, the one-step linear convergence
factor $1 - \eta \tau + 2 \eta \sum_{i=1}^n |\mathcal{A}_i|$ is strictly less than $1$. -/
theorem npgContractionRate_lt_one {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {τ η : ℝ} (hτ : 2 * (∑ i : Fin n, (Fintype.card (A i) : ℝ)) < τ) (hη_pos : 0 < η) :
    1 - η * τ + 2 * η * ∑ i : Fin n, (Fintype.card (A i) : ℝ) < 1 := by
  have hdiff : 0 < η * (τ - 2 * ∑ i : Fin n, (Fintype.card (A i) : ℝ)) :=
    mul_pos hη_pos (by linarith)
  linarith

/-- Asymptotic convergence corollary of Theorem 3.3 (`thm:static`): under
$\tau > 2 \sum_{i=1}^n |\mathcal{A}_i|$ and $0 < \eta \le 1 / \tau$, the QRE-gap converges to
$0$ as $k \to \infty$. -/
theorem tendsto_qreGap_npgIter_zero {n : ℕ} [NeZero n] {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {τ η : ℝ} (hτ : 2 * (∑ i : Fin n, (Fintype.card (A i) : ℝ)) < τ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / τ)
    {π₀ : ∀ j, A j → ℝ} (hπ₀ : IsPosJointPolicy π₀) :
    Filter.Tendsto (fun k ↦ G.qreGap τ (G.npgIter τ η π₀ k)) Filter.atTop (nhds 0) := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (Fintype.card (A i) : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hτ_pos : 0 < τ := by linarith
  have hrate_pos := npgContractionRate_pos (A := A) hτ_pos hη_pos hη_le
  have hrate_lt := npgContractionRate_lt_one (A := A) hτ hη_pos
  have hpow : Filter.Tendsto
      (fun k : ℕ ↦ (1 - η * τ + 2 * η * ∑ i : Fin n, (Fintype.card (A i) : ℝ)) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hrate_pos.le hrate_lt
  have hupper : Filter.Tendsto (fun k : ℕ ↦
      2 * τ * (1 - η * τ + 2 * η * ∑ i : Fin n, (Fintype.card (A i) : ℝ)) ^ k *
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦
          ‖fun a_i ↦ Real.log (π₀ i a_i) - Real.log (G.qreBestResponse τ π₀ i a_i)‖))
      Filter.atTop (nhds 0) := by
    simpa using (hpow.const_mul (2 * τ)).mul_const
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦
        ‖fun a_i ↦ Real.log (π₀ i a_i) - Real.log (G.qreBestResponse τ π₀ i a_i)‖))
  exact squeeze_zero (fun k ↦ qreGap_nonneg G hτ_pos (isJointPolicy_npgIter G τ η hπ₀ k))
    (fun k ↦ qreGap_npgIter_le G hτ hη_pos hη_le hπ₀ k) hupper

end Papers.arxiv_2405_02769
