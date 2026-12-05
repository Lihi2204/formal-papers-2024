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

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2405_02769.Defs
import Mathlib.Tactic

/-!
# Variational QRE Characterization and Analytical Lemmas (Lemmas 3.1–3.2)

This module proves the Boltzmann fixed-point characterization of Quantal Response Equilibria,
the $2$-Lipschitz log-softmax bound (Lemma 3.1), and $L^1$ subadditivity of product policies
with the resulting $L^\infty$ marginalized-reward perturbation bound (Lemma 3.2 and Appendix B)
from *Linear Convergence of Independent Natural Policy Gradient in Games with Entropy
Regularization* (`arXiv:2405.02769v1`), stated on canonical `Mathlib` and `PaperLib` carriers
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.02769».l1NormVec_le_card_mul_norm`,
  `Papers.«arxiv-2405.02769».abs_dotProduct_le_norm`,
  `Papers.«arxiv-2405.02769».norm_sub_le_norm_log_sub`: norm comparison, Hölder pairing, and
  logarithmic expansiveness on $(0, 1]$.
* `Papers.«arxiv-2405.02769».norm_log_softmax_sub_le`,
  `Papers.«arxiv-2405.02769».norm_log_sub_le_two_mul_of_isProportionalExp`: Lemma 3.1,
  $\|\log \pi_1 - \log \pi_2\|_\infty \le 2 \|\theta_1 - \theta_2\|_\infty$.
* `Papers.«arxiv-2405.02769».regReward_qreBestResponse_sub_update`,
  `Papers.«arxiv-2405.02769».regReward_update_le_qreBestResponse`,
  `Papers.«arxiv-2405.02769».isQRE_iff_eq_qreBestResponse`: KL-divergence decomposition via
  `InformationTheory.discreteKLDiv`, Gibbs variational optimality, and the Boltzmann fixed-point
  characterization $\pi_i^* \propto \exp(\bar{r}_i(\cdot)/\tau)$ of QRE.
* `Papers.«arxiv-2405.02769».l1NormVec_jointDist_sub_le`,
  `Papers.«arxiv-2405.02769».sum_abs_prod_sub_le`,
  `Papers.«arxiv-2405.02769».norm_marginalReward_sub_le_sum_erase`,
  `Papers.«arxiv-2405.02769».norm_marginalReward_sub_le_sum`: Lemma 3.2 and Appendix B.

## Source correspondence

* Section II.B (lines 204–223): `regReward_update_qreBestResponse`,
  `regReward_qreBestResponse_sub_update`, `regReward_update_le_qreBestResponse`,
  `isQRE_iff_eq_qreBestResponse`.
* Section III.B, Lemma 3.1 (`lem:pi-xi`, lines 333–337): `norm_log_softmax_sub_le`,
  `norm_log_sub_le_two_mul_of_isProportionalExp`.
* Section III.B, Lemma 3.2 (`lem:diff-pi`, lines 341–355) and Appendix B (lines 586–648):
  `l1NormVec_jointDist_sub_le`, `sum_abs_prod_sub_le`,
  `norm_marginalReward_sub_le_sum_erase`, `norm_marginalReward_sub_le_sum`.
-/

public section

namespace Papers.arxiv_2405_02769

open ProbabilityTheory GameTheory InformationTheory

/-! ### Finite $L^1$–$L^\infty$ Norm Bounds and Logarithm Expansiveness -/

/-- Comparison between the $\ell^1$ norm `GameTheory.l1NormVec` and the canonical Pi
$\ell^\infty$ norm `‖v‖`: $\|v\|_1 \le |\alpha| \, \|v\|_\infty$. -/
theorem l1NormVec_le_card_mul_norm {α : Type*} [Fintype α] (v : α → ℝ) :
    GameTheory.l1NormVec v ≤ (Fintype.card α : ℝ) * ‖v‖ := by
  calc
    GameTheory.l1NormVec v = ∑ a : α, |v a| := GameTheory.l1NormVec_apply v
    _ ≤ ∑ _a : α, ‖v‖ :=
      Finset.sum_le_sum fun a _ ↦ Real.norm_eq_abs (v a) ▸ norm_le_pi_norm v a
    _ = (Fintype.card α : ℝ) * ‖v‖ := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- For any probability distribution $p \in \Delta(\alpha)$, $|\langle p, v \rangle| \le
\|v\|_\infty$. -/
theorem abs_dotProduct_le_norm {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (v : α → ℝ) :
    |p ⬝ᵥ v| ≤ ‖v‖ := by
  simpa [dotProduct, GameTheory.l1NormVec_of_isProbDist hp] using
    GameTheory.abs_sum_mul_le_l1NormVec_mul_norm p v

/-- For any probability distribution $p \in \Delta(\alpha)$, $\langle p, v \rangle \le
\|v\|_\infty$. -/
theorem dotProduct_le_norm {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (v : α → ℝ) :
    p ⬝ᵥ v ≤ ‖v‖ :=
  (le_abs_self _).trans (abs_dotProduct_le_norm hp v)

private theorem sub_le_log_sub_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    y - x ≤ Real.log y - Real.log x := by
  have hy : 0 < y := hx.trans_le hxy
  have hexp : Real.log x - Real.log y + 1 ≤ x / y := by
    calc
      Real.log x - Real.log y + 1 ≤ Real.exp (Real.log x - Real.log y) := Real.add_one_le_exp _
      _ = Real.exp (Real.log x) / Real.exp (Real.log y) := Real.exp_sub _ _
      _ = x / y := by rw [Real.exp_log hx, Real.exp_log hy]
  have hmul : (Real.log x - Real.log y + 1) * y ≤ x := (le_div_iff₀ hy).mp hexp
  have hlog : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr (Real.log_le_log hx hxy)
  nlinarith

/-- On $(0, 1]$, the logarithm is $1$-expansive: $|x - y| \le |\log x - \log y|$. -/
theorem abs_sub_le_abs_log_sub {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    |x - y| ≤ |Real.log x - Real.log y| := by
  rcases le_total x y with hxy | hyx
  · have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonpos (sub_nonpos.mpr hlog)]
    linarith [sub_le_log_sub_of_le hx hxy hy1]
  · have hlog : Real.log y ≤ Real.log x := Real.log_le_log hy hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (sub_nonneg.mpr hlog)]
    exact sub_le_log_sub_of_le hy hyx hx1

/-- For strictly positive probability distributions $p, q \in \Delta(\alpha)$,
$\|p - q\|_\infty \le \|\log p - \log q\|_\infty$. -/
theorem norm_sub_le_norm_log_sub {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsPosProbDist p) (hq : IsPosProbDist q) :
    ‖p - q‖ ≤ ‖fun a ↦ Real.log (p a) - Real.log (q a)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro a
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact (abs_sub_le_abs_log_sub (hp.pos a) (hp.le_one a) (hq.pos a) (hq.le_one a)).trans
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm (fun b ↦ Real.log (p b) - Real.log (q b)) a)

/-! ### Lemma 3.1: $2$-Lipschitz Bound for Log-Softmax Policies -/

private theorem logSumExp_sub_le {α : Type*} [Fintype α] [Nonempty α] (θ₁ θ₂ : α → ℝ) :
    (Finset.univ : Finset α).logSumExp θ₁ - (Finset.univ : Finset α).logSumExp θ₂ ≤ ‖θ₁ - θ₂‖ := by
  have hle : ∀ a ∈ (Finset.univ : Finset α), θ₁ a ≤ θ₂ a + ‖θ₁ - θ₂‖ := fun a _ ↦ by
    have h := (le_abs_self (θ₁ a - θ₂ a)).trans
      (Real.norm_eq_abs (θ₁ a - θ₂ a) ▸ norm_le_pi_norm (θ₁ - θ₂) a)
    linarith
  have hmono := Finset.logSumExp_mono Finset.univ_nonempty hle
  rw [Finset.logSumExp_add_const Finset.univ_nonempty θ₂ ‖θ₁ - θ₂‖] at hmono
  linarith

/-- The log-partition function $\theta \mapsto \log \sum_{a \in \alpha} \exp(\theta(a))$ is
$1$-Lipschitz with respect to the $\ell^\infty$ norm `‖·‖`. -/
theorem abs_logSumExp_sub_le {α : Type*} [Fintype α] [Nonempty α] (θ₁ θ₂ : α → ℝ) :
    |(Finset.univ : Finset α).logSumExp θ₁ - (Finset.univ : Finset α).logSumExp θ₂| ≤
      ‖θ₁ - θ₂‖ := by
  rw [abs_sub_le_iff]
  refine ⟨logSumExp_sub_le θ₁ θ₂, ?_⟩
  rw [norm_sub_rev]
  exact logSumExp_sub_le θ₂ θ₁

/-- The log-softmax map is $2$-Lipschitz in the $\ell^\infty$ norm:
$\|\log \mathrm{softmax}(\theta_1) - \log \mathrm{softmax}(\theta_2)\|_\infty \le
2 \|\theta_1 - \theta_2\|_\infty$. -/
theorem norm_log_softmax_sub_le {α : Type*} [Fintype α] [Nonempty α] (θ₁ θ₂ : α → ℝ) :
    ‖fun a ↦ Real.log ((Finset.univ : Finset α).softmax θ₁ a) -
        Real.log ((Finset.univ : Finset α).softmax θ₂ a)‖ ≤
      2 * ‖θ₁ - θ₂‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (norm_nonneg _))]
  intro a
  rw [Real.norm_eq_abs]
  have hdiff : Real.log ((Finset.univ : Finset α).softmax θ₁ a) -
      Real.log ((Finset.univ : Finset α).softmax θ₂ a) =
      (θ₁ a - θ₂ a) -
        ((Finset.univ : Finset α).logSumExp θ₁ - (Finset.univ : Finset α).logSumExp θ₂) := by
    rw [Finset.log_softmax Finset.univ_nonempty, Finset.log_softmax Finset.univ_nonempty]
    ring
  rw [hdiff]
  calc
    |(θ₁ a - θ₂ a) -
        ((Finset.univ : Finset α).logSumExp θ₁ - (Finset.univ : Finset α).logSumExp θ₂)| ≤
        |θ₁ a - θ₂ a| +
          |(Finset.univ : Finset α).logSumExp θ₁ - (Finset.univ : Finset α).logSumExp θ₂| :=
      abs_sub _ _
    _ ≤ ‖θ₁ - θ₂‖ + ‖θ₁ - θ₂‖ :=
      add_le_add (Real.norm_eq_abs (θ₁ a - θ₂ a) ▸ norm_le_pi_norm (θ₁ - θ₂) a)
        (abs_logSumExp_sub_le θ₁ θ₂)
    _ = 2 * ‖θ₁ - θ₂‖ := by ring

/-- Lemma 3.1 (`lem:pi-xi`): for any two probability distributions $\pi_1, \pi_2 \in \Delta(\alpha)$
satisfying $\pi_1(a) \propto \exp(\theta_1(a))$ and $\pi_2(a) \propto \exp(\theta_2(a))$,
$\|\log \pi_1 - \log \pi_2\|_\infty \le 2 \|\theta_1 - \theta_2\|_\infty$. -/
theorem norm_log_sub_le_two_mul_of_isProportionalExp {α : Type*} [Fintype α] [Nonempty α]
    {π₁ π₂ θ₁ θ₂ : α → ℝ}
    (hπ₁ : ProbabilityTheory.IsProbDist π₁) (hπ₂ : ProbabilityTheory.IsProbDist π₂)
    (h₁ : IsProportionalExp π₁ θ₁) (h₂ : IsProportionalExp π₂ θ₂) :
    ‖fun a ↦ Real.log (π₁ a) - Real.log (π₂ a)‖ ≤ 2 * ‖θ₁ - θ₂‖ := by
  rw [eq_softmax_of_isProbDist_of_isProportionalExp hπ₁ h₁,
    eq_softmax_of_isProbDist_of_isProportionalExp hπ₂ h₂]
  exact norm_log_softmax_sub_le θ₁ θ₂

/-! ### KL-Divergence Decomposition and Boltzmann Fixed-Point Characterization of QRE -/

/-- For a nonnegative distribution $p$ and strictly positive distribution $q$,
`InformationTheory.discreteKLDiv p q` equals the inner product
$\langle p, \log p - \log q \rangle$. -/
theorem discreteKLDiv_eq_dotProduct_log_sub {α : Type*} [Fintype α] {p q : α → ℝ}
    (hq : ∀ a, 0 < q a) :
    InformationTheory.discreteKLDiv p q = p ⬝ᵥ fun a ↦ Real.log (p a) - Real.log (q a) := by
  rw [InformationTheory.discreteKLDiv_eq_sum, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hp : p a = 0
  · simp [hp]
  · rw [Real.log_div hp (hq a).ne']

/-- Exact value of the regularized reward when agent $i$ plays its Boltzmann best response:
$\hat{r}_i(\pi_i^*, \pi_{-i}) = \tau \log \sum_{b \in A_i} \exp(\bar{r}_i(b)/\tau)$. -/
theorem regReward_update_qreBestResponse {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ : ℝ} (hτ : τ ≠ 0)
    (π : ∀ j, A j → ℝ) (i : Fin n) :
    G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) =
      τ * (Finset.univ : Finset (A i)).logSumExp (fun b ↦ G.marginalReward i π b / τ) := by
  rw [regReward_update_eq, dotProduct, shannonEntropy_eq_neg_sum, mul_neg, ← sub_eq_add_neg,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ a_i : A i,
      G.qreBestResponse τ π i a_i * G.marginalReward i π a_i -
        τ * (G.qreBestResponse τ π i a_i * Real.log (G.qreBestResponse τ π i a_i)) =
      G.qreBestResponse τ π i a_i *
        (τ * (Finset.univ : Finset (A i)).logSumExp (fun b ↦ G.marginalReward i π b / τ)) := by
    intro a_i; rw [log_qreBestResponse]
    have hmul : τ * (G.marginalReward i π a_i / τ) = G.marginalReward i π a_i :=
      mul_div_cancel₀ _ hτ
    linear_combination -G.qreBestResponse τ π i a_i * hmul
  rw [Finset.sum_congr rfl fun a_i _ ↦ hterm a_i, ← Finset.sum_mul,
    (isProbDist_qreBestResponse G τ π i).sum_eq_one, one_mul]

/-- KL-divergence decomposition of the regularized reward difference against the Boltzmann best
response, stated directly via `InformationTheory.discreteKLDiv`:
$\hat{r}_i(\pi_i^*, \pi_{-i}) - \hat{r}_i(\pi_i', \pi_{-i}) =
\tau \, D_{\mathrm{KL}}(\pi_i' \| \pi_i^*)$. -/
theorem regReward_qreBestResponse_sub_update {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ : ℝ} (hτ : τ ≠ 0)
    (π : ∀ j, A j → ℝ) (i : Fin n) {π_i' : A i → ℝ} (hπ_i' : ProbabilityTheory.IsProbDist π_i') :
    G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) -
        G.regReward τ i (Function.update π i π_i') =
      τ * InformationTheory.discreteKLDiv π_i' (G.qreBestResponse τ π i) := by
  rw [discreteKLDiv_eq_dotProduct_log_sub (isPosProbDist_qreBestResponse G τ π i).pos, dotProduct,
    regReward_update_qreBestResponse G hτ π i, regReward_update_eq, dotProduct,
    shannonEntropy_eq_neg_sum, mul_neg, ← sub_eq_add_neg]
  have hZ : τ * (Finset.univ : Finset (A i)).logSumExp (fun b ↦ G.marginalReward i π b / τ) =
      ∑ a_i : A i, π_i' a_i *
        (τ * (Finset.univ : Finset (A i)).logSumExp (fun b ↦ G.marginalReward i π b / τ)) := by
    rw [← Finset.sum_mul, hπ_i'.sum_eq_one, one_mul]
  rw [hZ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a_i _ ↦ ?_
  rw [log_qreBestResponse]
  have hmul : τ * (G.marginalReward i π a_i / τ) = G.marginalReward i π a_i :=
    mul_div_cancel₀ _ hτ
  linear_combination π_i' a_i * hmul

/-- KL-divergence decomposition of the single-agent QRE optimality gap:
$\hat{r}_i(\pi_i^*, \pi_{-i}) - \hat{r}_i(\pi) =
\tau \, D_{\mathrm{KL}}(\pi_i \| \pi_i^*)$. -/
theorem regReward_qreBestResponse_sub {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ : ℝ} (hτ : τ ≠ 0)
    (π : ∀ j, A j → ℝ) (i : Fin n) (hπi : ProbabilityTheory.IsProbDist (π i)) :
    G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) - G.regReward τ i π =
      τ * InformationTheory.discreteKLDiv (π i) (G.qreBestResponse τ π i) := by
  simpa [Function.update_eq_self] using regReward_qreBestResponse_sub_update G hτ π i hπi

private theorem regReward_update_eq_tau_mul_gibbs {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ : ℝ} (hτ : τ ≠ 0)
    (π : ∀ j, A j → ℝ) (i : Fin n) (π_i' : A i → ℝ) :
    G.regReward τ i (Function.update π i π_i') =
      τ * (∑ a_i : A i, π_i' a_i * (G.marginalReward i π a_i / τ) -
        ∑ a_i : A i, π_i' a_i * Real.log (π_i' a_i)) := by
  rw [regReward_update_eq, dotProduct, shannonEntropy_eq_neg_sum, mul_sub, Finset.mul_sum]
  have h1 : ∑ a_i : A i, τ * (π_i' a_i * (G.marginalReward i π a_i / τ)) =
      ∑ a_i : A i, π_i' a_i * G.marginalReward i π a_i := by
    refine Finset.sum_congr rfl fun a_i _ ↦ ?_
    rw [mul_left_comm, mul_div_cancel₀ _ hτ]
  rw [h1]; ring

/-- For $\tau > 0$, the Boltzmann policy `G.qreBestResponse τ π i` maximizes the
entropy-regularized reward $\hat{r}_i(\pi_i', \pi_{-i})$ over all $\pi_i' \in \Delta(A_i)$,
proved directly via Gibbs variational duality (`Finset.sum_mul_sub_sum_mul_log_le_logSumExp`). -/
theorem regReward_update_le_qreBestResponse {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ : ℝ} (hτ : 0 < τ)
    (π : ∀ j, A j → ℝ) (i : Fin n) {π_i' : A i → ℝ} (hπ_i' : ProbabilityTheory.IsProbDist π_i') :
    G.regReward τ i (Function.update π i π_i') ≤
      G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) := by
  rw [regReward_update_eq_tau_mul_gibbs G hτ.ne' π i π_i',
    regReward_update_qreBestResponse G hτ.ne' π i]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_mul_sub_sum_mul_log_le_logSumExp (isProbDist_iff_isSimplexWeightOn.mp hπ_i') _)
    hτ.le

/-- For $\tau > 0$ and $\pi_i' \in \Delta(A_i)$, the Boltzmann policy uniquely maximizes the
entropy-regularized reward $\hat{r}_i(\pi_i', \pi_{-i})$. -/
theorem regReward_update_eq_qreBestResponse_iff {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ : ℝ} (hτ : 0 < τ)
    (π : ∀ j, A j → ℝ) (i : Fin n) {π_i' : A i → ℝ} (hπ_i' : ProbabilityTheory.IsProbDist π_i') :
    G.regReward τ i (Function.update π i π_i') =
        G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) ↔
      π_i' = G.qreBestResponse τ π i := by
  rw [regReward_update_eq_tau_mul_gibbs G hτ.ne' π i π_i',
    regReward_update_qreBestResponse G hτ.ne' π i, mul_right_inj' hτ.ne',
    Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff (isProbDist_iff_isSimplexWeightOn.mp hπ_i'),
    qreBestResponse_def]
  exact ⟨fun h ↦ funext fun a_i ↦ h a_i (Finset.mem_univ a_i), fun h a_i _ ↦ congrFun h a_i⟩

/-- Boltzmann fixed-point characterization of Quantal Response Equilibria: for $\tau > 0$, a
valid joint policy $\pi$ is a QRE if and only if every agent $i$ plays the softmax policy
$\pi_i(a_i) \propto \exp(\bar{r}_i(a_i)/\tau)$. -/
theorem isQRE_iff_eq_qreBestResponse {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (G : StrategicGame n A) {τ : ℝ} (hτ : 0 < τ)
    {π : ∀ i, A i → ℝ} (hπ : IsJointPolicy π) :
    G.IsQRE τ π ↔ ∀ i, π i = G.qreBestResponse τ π i := by
  constructor
  · intro hQRE i
    have hle1 : G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) ≤
        G.regReward τ i (Function.update π i (π i)) := by
      simpa [Function.update_eq_self] using
        ((isQRE_iff G τ π).mp hQRE).2 i (G.qreBestResponse τ π i)
          (isProbDist_qreBestResponse G τ π i)
    have hle2 := regReward_update_le_qreBestResponse G hτ π i (hπ.apply i)
    exact (regReward_update_eq_qreBestResponse_iff G hτ π i (hπ.apply i)).mp (le_antisymm hle2 hle1)
  · intro hEq
    refine (isQRE_iff G τ π).mpr ⟨hπ, fun i π_i' hπ_i' ↦ ?_⟩
    calc
      G.regReward τ i (Function.update π i π_i') ≤
          G.regReward τ i (Function.update π i (G.qreBestResponse τ π i)) :=
        regReward_update_le_qreBestResponse G hτ π i hπ_i'
      _ = G.regReward τ i π := by rw [← hEq i, Function.update_eq_self]

/-! ### Lemma 3.2 and Appendix B: $L^1$ Subadditivity and Marginalized Reward Perturbation -/

private def hybridPolicy {n : ℕ} {A : Fin n → Type*} (s : Finset (Fin n))
    (π₁ π₂ : ∀ i, A i → ℝ) (i : Fin n) : A i → ℝ :=
  if i ∈ s then π₁ i else π₂ i

private theorem isJointPolicy_hybridPolicy {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (s : Finset (Fin n)) {π₁ π₂ : ∀ i, A i → ℝ}
    (hπ₁ : IsJointPolicy π₁) (hπ₂ : IsJointPolicy π₂) :
    IsJointPolicy (hybridPolicy s π₁ π₂) := by
  refine (isJointPolicy_iff _).mpr fun i ↦ ?_
  simp only [hybridPolicy]; split_ifs
  · exact hπ₁.apply i
  · exact hπ₂.apply i

private theorem l1NormVec_jointDist_update_sub {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {π : ∀ i, A i → ℝ} (hπ : IsJointPolicy π) (i₀ : Fin n) (p q : A i₀ → ℝ) :
    GameTheory.l1NormVec
        (jointDist (Function.update π i₀ p) - jointDist (Function.update π i₀ q)) =
      GameTheory.l1NormVec (p - q) := by
  have hpt : ∀ a : ∀ i, A i,
      |jointDist (Function.update π i₀ p) a - jointDist (Function.update π i₀ q) a| =
        jointDist (Function.update π i₀ (fun x ↦ |p x - q x|)) a := fun a ↦ by
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.univ.erase i₀, π j (a j) :=
      Finset.prod_nonneg fun j _ ↦ (hπ.apply j).nonneg (a j)
    rw [jointDist_update_eq_mul_prod_erase, jointDist_update_eq_mul_prod_erase,
      jointDist_update_eq_mul_prod_erase, ← sub_mul, abs_mul, abs_of_nonneg hprod_nonneg]
  calc
    GameTheory.l1NormVec
        (jointDist (Function.update π i₀ p) - jointDist (Function.update π i₀ q)) =
        ∑ a : ∀ i, A i, jointDist (Function.update π i₀ (fun x ↦ |p x - q x|)) a := by
      simp only [GameTheory.l1NormVec_apply, Pi.sub_apply, hpt]
    _ = ∏ j : Fin n, ∑ a_j : A j, Function.update π i₀ (fun x ↦ |p x - q x|) j a_j :=
      sum_jointDist_eq_prod_sum _
    _ = (∑ a_i₀ : A i₀, |p a_i₀ - q a_i₀|) *
          ∏ j ∈ Finset.univ.erase i₀, ∑ a_j : A j, π j a_j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    _ = GameTheory.l1NormVec (p - q) := by
      rw [Finset.prod_eq_one fun j _ ↦ (hπ.apply j).sum_eq_one, mul_one, GameTheory.l1NormVec_apply]
      rfl

private theorem l1NormVec_jointDist_hybridPolicy_sub_le {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] {π₁ π₂ : ∀ i, A i → ℝ}
    (hπ₁ : IsJointPolicy π₁) (hπ₂ : IsJointPolicy π₂) (s : Finset (Fin n)) :
    GameTheory.l1NormVec (jointDist (hybridPolicy s π₁ π₂) - jointDist π₂) ≤
      ∑ i ∈ s, GameTheory.l1NormVec (π₁ i - π₂ i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hempty : hybridPolicy ∅ π₁ π₂ = π₂ := by ext i a; simp [hybridPolicy]
    simp [hempty]
  | @insert i₀ s hi₀ ih =>
    have hins : hybridPolicy (insert i₀ s) π₁ π₂ =
        Function.update (hybridPolicy s π₁ π₂) i₀ (π₁ i₀) := by
      ext j a; by_cases hj : j = i₀
      · subst hj; simp [hybridPolicy]
      · simp [hybridPolicy, hj]
    have hbase : hybridPolicy s π₁ π₂ =
        Function.update (hybridPolicy s π₁ π₂) i₀ (π₂ i₀) := by
      ext j a; by_cases hj : j = i₀
      · subst hj; simp [hybridPolicy, hi₀]
      · simp [hj]
    have hstep : GameTheory.l1NormVec (jointDist (hybridPolicy (insert i₀ s) π₁ π₂) -
        jointDist (hybridPolicy s π₁ π₂)) = GameTheory.l1NormVec (π₁ i₀ - π₂ i₀) := by
      rw [congrArg jointDist hins, congrArg jointDist hbase]
      exact l1NormVec_jointDist_update_sub (isJointPolicy_hybridPolicy s hπ₁ hπ₂) i₀ (π₁ i₀) (π₂ i₀)
    have htri : GameTheory.l1NormVec (jointDist (hybridPolicy (insert i₀ s) π₁ π₂) -
        jointDist π₂) ≤
        GameTheory.l1NormVec (jointDist (hybridPolicy (insert i₀ s) π₁ π₂) -
          jointDist (hybridPolicy s π₁ π₂)) +
        GameTheory.l1NormVec (jointDist (hybridPolicy s π₁ π₂) - jointDist π₂) := by
      rw [← sub_add_sub_cancel (jointDist (hybridPolicy (insert i₀ s) π₁ π₂))
        (jointDist (hybridPolicy s π₁ π₂)) (jointDist π₂)]
      exact GameTheory.l1NormVec_add_le _ _
    calc
      GameTheory.l1NormVec (jointDist (hybridPolicy (insert i₀ s) π₁ π₂) - jointDist π₂) ≤
          GameTheory.l1NormVec (jointDist (hybridPolicy (insert i₀ s) π₁ π₂) -
              jointDist (hybridPolicy s π₁ π₂)) +
            GameTheory.l1NormVec (jointDist (hybridPolicy s π₁ π₂) - jointDist π₂) := htri
      _ ≤ GameTheory.l1NormVec (π₁ i₀ - π₂ i₀) +
            ∑ i ∈ s, GameTheory.l1NormVec (π₁ i - π₂ i) := by rw [hstep]; gcongr
      _ = ∑ i ∈ insert i₀ s, GameTheory.l1NormVec (π₁ i - π₂ i) := by rw [Finset.sum_insert hi₀]

/-- Lemma 3.2 (`lem:diff-pi`): for any two decentralized joint policies
$\boldsymbol{\pi}^1, \boldsymbol{\pi}^2 \in \prod_{i=1}^n \Delta(\mathcal{A}_i)$,
$\|\boldsymbol{\pi}^1 - \boldsymbol{\pi}^2\|_1 \le \sum_{i=1}^n \|\pi_i^1 - \pi_i^2\|_1$. -/
theorem l1NormVec_jointDist_sub_le {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {π₁ π₂ : ∀ i, A i → ℝ} (hπ₁ : IsJointPolicy π₁) (hπ₂ : IsJointPolicy π₂) :
    GameTheory.l1NormVec (jointDist π₁ - jointDist π₂) ≤
      ∑ i : Fin n, GameTheory.l1NormVec (π₁ i - π₂ i) := by
  have huniv : hybridPolicy Finset.univ π₁ π₂ = π₁ := by ext i a; simp [hybridPolicy]
  simpa [huniv] using l1NormVec_jointDist_hybridPolicy_sub_le hπ₁ hπ₂ Finset.univ

/-- Explicit coordinate-sum form of Lemma 3.2 (`lem:diff-pi`):
$\sum_{\boldsymbol{a}} \left|\prod_i \pi_i^1(a_i) - \prod_i \pi_i^2(a_i)\right| \le
\sum_{i=1}^n \sum_{a_i} |\pi_i^1(a_i) - \pi_i^2(a_i)|$. -/
theorem sum_abs_prod_sub_le {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    {π₁ π₂ : ∀ i, A i → ℝ} (hπ₁ : IsJointPolicy π₁) (hπ₂ : IsJointPolicy π₂) :
    ∑ a : ∀ i, A i, |∏ i : Fin n, π₁ i (a i) - ∏ i : Fin n, π₂ i (a i)| ≤
      ∑ i : Fin n, ∑ a_i : A i, |π₁ i a_i - π₂ i a_i| := by
  simpa [GameTheory.l1NormVec_apply, jointDist_def] using l1NormVec_jointDist_sub_le hπ₁ hπ₂

/-- The $\ell^\infty$ difference between the marginalized rewards of agent $i$ under two joint
policies $\pi_1, \pi_2$ is bounded by the sum of opponent policy $\ell^1$ differences:
$\|\bar{r}_i(\pi_1) - \bar{r}_i(\pi_2)\|_\infty \le
\sum_{j \ne i} \|\pi_{1,j} - \pi_{2,j}\|_1$. -/
theorem StrategicGame.norm_marginalReward_sub_le_sum_erase {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {π₁ π₂ : ∀ j, A j → ℝ} (hπ₁ : IsJointPolicy π₁) (hπ₂ : IsJointPolicy π₂)
    (i : Fin n) :
    ‖G.marginalReward i π₁ - G.marginalReward i π₂‖ ≤
      ∑ j ∈ Finset.univ.erase i, GameTheory.l1NormVec (π₁ j - π₂ j) := by
  classical
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ GameTheory.l1NormVec_nonneg _)]
  intro a_i
  rw [Pi.sub_apply, Real.norm_eq_abs, marginalReward_eq_expectedReward_single,
    marginalReward_eq_expectedReward_single]
  calc
    |G.expectedReward i (Function.update π₁ i (Pi.single a_i 1)) -
        G.expectedReward i (Function.update π₂ i (Pi.single a_i 1))| ≤
        GameTheory.l1NormVec (jointDist (Function.update π₁ i (Pi.single a_i 1)) -
          jointDist (Function.update π₂ i (Pi.single a_i 1))) :=
      abs_expectedReward_sub_le G i _ _
    _ ≤ ∑ j : Fin n,
          GameTheory.l1NormVec (Function.update π₁ i (Pi.single a_i 1) j -
            Function.update π₂ i (Pi.single a_i 1) j) :=
      l1NormVec_jointDist_sub_le (hπ₁.update i (ProbabilityTheory.isProbDist_pi_single a_i))
        (hπ₂.update i (ProbabilityTheory.isProbDist_pi_single a_i))
    _ = ∑ j ∈ Finset.univ.erase i, GameTheory.l1NormVec (π₁ j - π₂ j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        Function.update_self, sub_self, GameTheory.l1NormVec_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
        Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The $\ell^\infty$ difference between the marginalized rewards of agent $i$ under two joint
policies $\pi_1, \pi_2$ is bounded by the total sum of individual policy $\ell^1$ differences:
$\|\bar{r}_i(\pi_1) - \bar{r}_i(\pi_2)\|_\infty \le
\sum_{j=1}^n \|\pi_{1,j} - \pi_{2,j}\|_1$. -/
theorem StrategicGame.norm_marginalReward_sub_le_sum {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : StrategicGame n A)
    {π₁ π₂ : ∀ j, A j → ℝ} (hπ₁ : IsJointPolicy π₁) (hπ₂ : IsJointPolicy π₂)
    (i : Fin n) :
    ‖G.marginalReward i π₁ - G.marginalReward i π₂‖ ≤
      ∑ j : Fin n, GameTheory.l1NormVec (π₁ j - π₂ j) := by
  refine (G.norm_marginalReward_sub_le_sum_erase hπ₁ hπ₂ i).trans ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  exact le_add_of_nonneg_left (GameTheory.l1NormVec_nonneg _)

end Papers.arxiv_2405_02769
