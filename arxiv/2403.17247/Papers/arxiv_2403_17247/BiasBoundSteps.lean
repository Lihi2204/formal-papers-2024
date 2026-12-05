module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Arman Adibi, H. Vincent
   Poor, Sanjeev R. Kulkarni, Aritra Mitra, George J. Pappas, "DASA: Delay-Adaptive Multi-Agent
   Stochastic Approximation", arXiv:2403.17247 (v1), https://arxiv.org/abs/2403.17247. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17247.Defs
public import Papers.arxiv_2403_17247.MarkovProperties
public import Papers.arxiv_2403_17247.MomentBounds
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Sub-Bounds for Lemma 5 (`\label{lemma:psik}`) of `DASA`

Defines the bias inner product $\psi_k$, update-gated bias inner product $\mathcal{X}_k \psi_k$,
quorum-averaged drift $\bar{\mathbf{g}}_{N,k}$, maximum active delay $\hat{\tau}_k$, mixing
anchor $t_{\mathrm{mix}}^{(k)}$, and mixing-shifted discrepancy $\Delta G_{i,k}$, and establishes
the five component bounds of Lemma 5 (`\label{lemma:psik}`, eqs. 24–39) of Dal Fabbro et al.
(`arXiv:2403.17247v1`).

## Main declarations

* `Papers.«arxiv-2403.17247».dasaBiasInner`, `Papers.«arxiv-2403.17247».dasaActiveBiasInner`:
  stochastic-Markov bias inner product $\psi_k$ and update-gated $\mathcal{X}_k \psi_k$.
* `Papers.«arxiv-2403.17247».dasaAvgActiveDrift`, `Papers.«arxiv-2403.17247».dasaHatDelay`,
  `Papers.«arxiv-2403.17247».dasaMixAnchor`, `Papers.«arxiv-2403.17247».dasaDeltaG`,
  `Papers.«arxiv-2403.17247».dasaStepNoiseBound`: auxiliary decomposition definitions.
* `Papers.«arxiv-2403.17247».bound_K1_of_active`: eq. (24) bound on $K_1$.
* `Papers.«arxiv-2403.17247».bound_K21_K23_step`: eq. (26) single-agent bound for $K_{21}, K_{23}$.
* `Papers.«arxiv-2403.17247».condExp_deltaG_norm_le_of_tower`: eqs. (29)–(31) tower + conditional
  Jensen inequality.
* `Papers.«arxiv-2403.17247».bound_K22_barK1_step`: eqs. (32)–(34) bound on $\bar{K}_{1, i}$.
* `Papers.«arxiv-2403.17247».bound_K22_barK2_step`: eqs. (35)–(39) bound on $\bar{K}_2$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2403_17247

/-! ### Bias Inner Product and Auxiliary Decomposition Definitions -/

/-- Bias inner product
$\psi_k \triangleq \langle \mathbf{v}_k - \bar{\mathbf{g}}(\boldsymbol{\theta}_k),
\boldsymbol{\theta}_k - \boldsymbol{\theta}^* \rangle$ from `\label{eq:outRecursion}`. -/
noncomputable def dasaBiasInner {E 𝒪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (α : ℝ)
    (θ : ℤ → E) (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ)
    (θStar : E) (k : ℕ) : ℝ :=
  ⟪dasaDirection hN g α θ o τ k - gbar (θ k), θ k - θStar⟫_ℝ

lemma dasaBiasInner_def {E 𝒪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (α : ℝ)
    (θ : ℤ → E) (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ)
    (θStar : E) (k : ℕ) :
    dasaBiasInner hN g gbar α θ o τ θStar k =
      ⟪dasaDirection hN g α θ o τ k - gbar (θ k), θ k - θStar⟫_ℝ := by
  unfold dasaBiasInner; rfl

/-- Update-gated bias inner product $\mathcal{X}_k \psi_k$, equal to $\psi_k$ on active steps
($\mathcal{X}_k = 1$) and $0$ on skipped steps ($\mathcal{X}_k = 0$) (`\label{lemma:psik}`). -/
noncomputable def dasaActiveBiasInner {E 𝒪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (α : ℝ)
    (θ : ℤ → E) (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ)
    (θStar : E) (k : ℕ) : ℝ :=
  if dasaIndicator hN (dasaThreshold α N) (stalenessVec θ τ k) = 1 then
    dasaBiasInner hN g gbar α θ o τ θStar k
  else 0

lemma dasaActiveBiasInner_def {E 𝒪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (α : ℝ)
    (θ : ℤ → E) (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ)
    (θStar : E) (k : ℕ) :
    dasaActiveBiasInner hN g gbar α θ o τ θStar k =
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec θ τ k) = 1 then
        dasaBiasInner hN g gbar α θ o τ θStar k
      else 0 := by
  unfold dasaActiveBiasInner; rfl

/-- Quorum-averaged expected drift $\bar{\mathbf{g}}_{N,k} \triangleq \frac{1}{M}
\sum_{i \in \mathcal{I}_k} \bar{\mathbf{g}}(\boldsymbol{\theta}_{t_{i,k}})$ on the active agent
set $\mathcal{I}_k$ of cardinality $M = \lceil N / 2 \rceil$ (`\label{lemma:psik}`). -/
noncomputable def dasaAvgActiveDrift {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (gbar : E → E) (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (k : ℕ) : E :=
  ((dasaQuota N : ℝ)⁻¹) •
    ∑ i ∈ dasaActiveSet N (stalenessVec θ τ k), gbar (θ ((k : ℤ) - (τ i k : ℤ)))

lemma dasaAvgActiveDrift_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (gbar : E → E) (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (k : ℕ) :
    dasaAvgActiveDrift gbar θ τ k =
      ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ dasaActiveSet N (stalenessVec θ τ k), gbar (θ ((k : ℤ) - (τ i k : ℤ))) := by
  unfold dasaAvgActiveDrift; rfl

/-- Maximum active delay $\hat{\tau}_k \triangleq \max_{i \in \mathcal{I}_k} \tau_{i,k}$
(`\label{lemma:psik}`). -/
@[expose] noncomputable def dasaHatDelay {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (k : ℕ) : ℕ :=
  (dasaActiveSet N (stalenessVec θ τ k)).sup (fun i ↦ τ i k)

lemma dasaHatDelay_def {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (k : ℕ) :
    dasaHatDelay θ τ k = (dasaActiveSet N (stalenessVec θ τ k)).sup (fun i ↦ τ i k) := by
  unfold dasaHatDelay; rfl

lemma le_dasaHatDelay_of_mem {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (k : ℕ) {i : Fin N}
    (hi : i ∈ dasaActiveSet N (stalenessVec θ τ k)) :
    τ i k ≤ dasaHatDelay θ τ k := by
  rw [dasaHatDelay_def]
  exact Finset.le_sup (f := fun i ↦ τ i k) hi

lemma dasaHatDelay_le_of_forall {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (k τMax : ℕ)
    (hτ : ∀ i : Fin N, τ i k ≤ τMax) :
    dasaHatDelay θ τ k ≤ τMax := by
  rw [dasaHatDelay_def]
  exact Finset.sup_le fun i _ ↦ hτ i

/-- Common mixing-time anchor $t_{\mathrm{mix}}^{(k)} \triangleq k - \hat{\tau}_k -
\tau_{\mathrm{mix}}$ (`\label{lemma:psik}`). -/
@[expose] noncomputable def dasaMixAnchor {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (τMix k : ℕ) : ℤ :=
  (k : ℤ) - (dasaHatDelay θ τ k : ℤ) - (τMix : ℤ)

lemma dasaMixAnchor_def {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (τMix k : ℕ) :
    dasaMixAnchor θ τ τMix k = (k : ℤ) - (dasaHatDelay θ τ k : ℤ) - (τMix : ℤ) := by
  unfold dasaMixAnchor; rfl

/-- Mixing-shifted operator discrepancy
$\Delta G_{i,k} \triangleq \bar{\mathbf{g}}(\boldsymbol{\theta}_{t_{i,k} - \tau_{\mathrm{mix}}})
- \mathbf{g}(\boldsymbol{\theta}_{t_{i,k} - \tau_{\mathrm{mix}}}, o_{i, t_{i,k}})$
from equation (27). -/
def dasaDeltaG {E 𝒪 : Type*} [Sub E] (g : E → 𝒪 → E) (gbar : E → E)
    (θ : ℤ → E) {N : ℕ} (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ)
    (τMix k : ℕ) (i : Fin N) : E :=
  gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
    g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ)))

lemma dasaDeltaG_def {E 𝒪 : Type*} [Sub E] (g : E → 𝒪 → E) (gbar : E → E)
    (θ : ℤ → E) {N : ℕ} (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ)
    (τMix k : ℕ) (i : Fin N) :
    dasaDeltaG g gbar θ o τ τMix k i =
      gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) -
        g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ))) (o i ((k : ℤ) - (τ i k : ℤ))) := by
  unfold dasaDeltaG; rfl

/-- Single-step additive noise bound $\gamma_{\mathrm{step}} \triangleq 1151 \alpha^2
\tau_{\mathrm{mix}} D$ from `\label{eq:outOneStep}` (eq. 11). -/
noncomputable def dasaStepNoiseBound (L σ α : ℝ) (τMix N : ℕ) : ℝ :=
  1151 * α ^ 2 * (τMix : ℝ) * dasaNoiseConstant L σ α N

lemma dasaStepNoiseBound_def (L σ α : ℝ) (τMix N : ℕ) :
    dasaStepNoiseBound L σ α τMix N =
      1151 * α ^ 2 * (τMix : ℝ) * dasaNoiseConstant L σ α N := by
  unfold dasaStepNoiseBound; rfl

lemma dasaStepNoiseBound_nonneg (L σ α : ℝ) (τMix N : ℕ) :
    0 ≤ dasaStepNoiseBound L σ α τMix N := by
  rw [dasaStepNoiseBound_def]
  have := dasaNoiseConstant_nonneg L σ α N
  positivity

/-! ### Lemma 5 (`\label{lemma:psik}`): Sub-Bounds on $K_1, K_{21}, K_{23}, \bar{K}_1, \bar{K}_2$ -/

/-- Equation (24) in Lemma 5 (`\label{lemma:psik}`): on an active iteration ($\mathcal{X}_k = 1$),
$K_1 = \langle \bar{\mathbf{g}}(\boldsymbol{\theta}_k) - \bar{\mathbf{g}}_{N,k},
\boldsymbol{\theta}_k - \boldsymbol{\theta}^* \rangle \le \alpha\delta_k^2 +
\frac{L^2\alpha^2}{4} + \frac{L^2\alpha}{2N}$. -/
lemma bound_K1_of_active {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (gbar : E → E) {L α : ℝ} (hL : 0 ≤ L) (hα : 0 < α)
    (hlip : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (θ : ℤ → E) (τ : Fin N → ℕ → ℕ) (θStar : E) (k : ℕ)
    (hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec θ τ k) = 1) :
    ⟪gbar (θ k) - dasaAvgActiveDrift gbar θ τ k, θ k - θStar⟫_ℝ ≤
      α * iterError θ θStar k ^ 2 + L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ)) := by
  set I := dasaActiveSet N (stalenessVec θ τ k)
  have hcard : I.card = dasaQuota N := card_dasaActiveSet hN _
  have hM_pos : (0 : ℝ) < dasaQuota N :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := dasaQuota_pos hN; omega))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hdiff_eq : gbar (θ k) - dasaAvgActiveDrift gbar θ τ k =
      ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ I, (gbar (θ k) - gbar (θ ((k : ℤ) - (τ i k : ℤ)))) := by
    rw [dasaAvgActiveDrift_def]
    have hconst : gbar (θ k) = ((dasaQuota N : ℝ)⁻¹) • ∑ _i ∈ I, gbar (θ k) := by
      rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (ne_of_gt hM_pos), one_smul]
    conv_lhs => rw [hconst]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm_diff : ‖gbar (θ k) - dasaAvgActiveDrift gbar θ τ k‖ ≤ L * dasaThreshold α N := by
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    calc
      (dasaQuota N : ℝ)⁻¹ *
          ‖∑ i ∈ I, (gbar (θ k) - gbar (θ ((k : ℤ) - (τ i k : ℤ))))‖
          ≤ (dasaQuota N : ℝ)⁻¹ *
              ∑ i ∈ I, ‖gbar (θ k) - gbar (θ ((k : ℤ) - (τ i k : ℤ)))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le I _) (by positivity)
      _ ≤ (dasaQuota N : ℝ)⁻¹ * ∑ _i ∈ I, (L * dasaThreshold α N) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
            have h1 := hlip (θ k) (θ ((k : ℤ) - (τ i k : ℤ)))
            have h2 := staleness_le_threshold_of_mem_activeSet hN θ τ α k hact hi
            rw [stalenessVec_apply, norm_sub_rev] at h2
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hL)
      _ = L * dasaThreshold α N := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (ne_of_gt hM_pos), one_mul]
  have hy := young_inner_le (θ k - θStar) (gbar (θ k) - dasaAvgActiveDrift gbar θ τ k)
    (c := 2 * α) (by positivity)
  rw [real_inner_comm, iterError_def]
  have hε_nonneg : 0 ≤ dasaThreshold α N := dasaThreshold_nonneg (le_of_lt hα) N
  have hnorm_sq : ‖gbar (θ k) - dasaAvgActiveDrift gbar θ τ k‖ ^ 2 ≤
      L ^ 2 * dasaThreshold α N ^ 2 := by
    calc
      ‖gbar (θ k) - dasaAvgActiveDrift gbar θ τ k‖ ^ 2
          ≤ (L * dasaThreshold α N) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
              exact hnorm_diff)
      _ = L ^ 2 * dasaThreshold α N ^ 2 := by ring
  have hε_sq := dasaThreshold_sq_le (le_of_lt hα) hN
  have hdiv : L ^ 2 * dasaThreshold α N ^ 2 / (2 * α) ≤
      L ^ 2 * α ^ 2 / 2 + L ^ 2 * α / (N : ℝ) := by
    calc
      L ^ 2 * dasaThreshold α N ^ 2 / (2 * α)
          ≤ (L ^ 2 * (α ^ 3 + 2 * α ^ 2 / (N : ℝ))) / (2 * α) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hε_sq (sq_nonneg L)) (by positivity)
      _ = L ^ 2 * α ^ 2 / 2 + L ^ 2 * α / (N : ℝ) := by field_simp
  have hdiv2 : (1 / 2 : ℝ) * (2 * α * ‖θ k - θStar‖ ^ 2 +
      ‖gbar (θ k) - dasaAvgActiveDrift gbar θ τ k‖ ^ 2 / (2 * α)) ≤
      α * ‖θ k - θStar‖ ^ 2 + L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ)) := by
    have hstep : ‖gbar (θ k) - dasaAvgActiveDrift gbar θ τ k‖ ^ 2 / (2 * α) ≤
        L ^ 2 * dasaThreshold α N ^ 2 / (2 * α) :=
      div_le_div_of_nonneg_right hnorm_sq (by positivity)
    have hhalf : (1 / 2 : ℝ) * (L ^ 2 * α ^ 2 / 2 + L ^ 2 * α / (N : ℝ)) =
        L ^ 2 * α ^ 2 / 4 + L ^ 2 * α / (2 * (N : ℝ)) := by ring
    linarith
  exact le_trans hy hdiv2

/-- Equation (26) in Lemma 5 (`\label{lemma:psik}`): single-agent drift inner-product bound
$\mathbb{E}[\langle \boldsymbol{\theta}_k - \boldsymbol{\theta}^*,
\Delta_i \rangle] \le 49 \alpha\tau_{\mathrm{mix}} L^2 \mathbb{E}[\delta_k^2] +
54 \alpha\tau_{\mathrm{mix}} D$ whenever $\|\Delta_i(\omega)\| \le
L \delta_{t_{i,k}, \tau_{\mathrm{mix}}}(\omega)$ and Lemma 4(i) applies. -/
lemma bound_K21_K23_step {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Measure Ω)
    {N : ℕ} (θ : ℤ → Ω → E) (θStar : E) {L σ α : ℝ} {τMix : ℕ}
    (hL : 0 < L) (hα : 0 < α) (hτ : 1 ≤ τMix)
    (k : ℕ) (τTilde : Ω → ℕ)
    (Δ : Ω → E)
    (E_curr E_w : ℝ)
    (hE_curr : ∫ ω, iterError (fun j ↦ θ j ω) θStar k ^ 2 ∂P ≤ E_curr)
    (hlip_Δ : ∀ ω, ‖Δ ω‖ ≤ L * driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix)
    (hdrift_i : ∫ ω, driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 ∂P ≤
      192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * E_curr +
        9 * dasaDriftConstantGeneral L σ α N τMix * E_w)
    (hint_inner : Integrable (fun ω ↦ ⟪θ k ω - θStar, Δ ω⟫_ℝ) P)
    (hint_curr : Integrable (fun ω ↦ iterError (fun j ↦ θ j ω) θStar k ^ 2) P)
    (hint_sub_drift : Integrable
      (fun ω ↦ driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2) P) :
    ∫ ω, ⟪θ k ω - θStar, Δ ω⟫_ℝ ∂P ≤
      49 * α * (τMix : ℝ) * L ^ 2 * E_curr +
        54 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * E_w := by
  have hτ_pos : (0 : ℝ) < τMix := Nat.cast_pos.mpr hτ
  have hpt : ∀ ω, ⟪θ k ω - θStar, Δ ω⟫_ℝ ≤
      α * (τMix : ℝ) * L ^ 2 * iterError (fun j ↦ θ j ω) θStar k ^ 2 +
        (1 / (4 * α * (τMix : ℝ))) *
          driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 := by
    intro ω
    have hy := young_inner_le (θ k ω - θStar) (Δ ω)
      (c := 2 * α * (τMix : ℝ) * L ^ 2) (by positivity)
    rw [iterError_def]
    have hde_nonneg : 0 ≤ driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix :=
      driftError_nonneg _ _ _
    have hΔ_sq : ‖Δ ω‖ ^ 2 ≤
        L ^ 2 * driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 := by
      calc
        ‖Δ ω‖ ^ 2 ≤ (L * driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
            exact hlip_Δ ω)
        _ = L ^ 2 * driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 := by ring
    have hdiv : ‖Δ ω‖ ^ 2 / (2 * α * (τMix : ℝ) * L ^ 2) ≤
        (1 / (2 * α * (τMix : ℝ))) *
          driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 := by
      calc
        ‖Δ ω‖ ^ 2 / (2 * α * (τMix : ℝ) * L ^ 2)
            ≤ (L ^ 2 * driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2) /
                (2 * α * (τMix : ℝ) * L ^ 2) :=
              div_le_div_of_nonneg_right hΔ_sq (by positivity)
        _ = (1 / (2 * α * (τMix : ℝ))) *
              driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 := by
              field_simp
    have hhalf : (1 / 2 : ℝ) * (2 * α * (τMix : ℝ) * L ^ 2 * ‖θ k ω - θStar‖ ^ 2 +
        ‖Δ ω‖ ^ 2 / (2 * α * (τMix : ℝ) * L ^ 2)) ≤
        α * (τMix : ℝ) * L ^ 2 * ‖θ k ω - θStar‖ ^ 2 +
          (1 / (4 * α * (τMix : ℝ))) *
            driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 := by
      have : (1 / 2 : ℝ) * ((1 / (2 * α * (τMix : ℝ))) *
          driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2) =
          (1 / (4 * α * (τMix : ℝ))) *
            driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 := by ring
      linarith
    exact le_trans hy hhalf
  have hint_rhs : Integrable (fun ω ↦
      α * (τMix : ℝ) * L ^ 2 * iterError (fun j ↦ θ j ω) θStar k ^ 2 +
        (1 / (4 * α * (τMix : ℝ))) *
          driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2) P :=
    (hint_curr.const_mul _).add (hint_sub_drift.const_mul _)
  calc
    ∫ ω, ⟪θ k ω - θStar, Δ ω⟫_ℝ ∂P
        ≤ ∫ ω, (α * (τMix : ℝ) * L ^ 2 * iterError (fun j ↦ θ j ω) θStar k ^ 2 +
            (1 / (4 * α * (τMix : ℝ))) *
              driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2) ∂P :=
          integral_mono hint_inner hint_rhs hpt
    _ = α * (τMix : ℝ) * L ^ 2 * (∫ ω, iterError (fun j ↦ θ j ω) θStar k ^ 2 ∂P) +
          (1 / (4 * α * (τMix : ℝ))) *
            (∫ ω, driftError (fun j ↦ θ j ω) ((k : ℤ) - (τTilde ω : ℤ)) τMix ^ 2 ∂P) := by
          rw [integral_add (hint_curr.const_mul _) (hint_sub_drift.const_mul _),
            integral_const_mul, integral_const_mul]
    _ ≤ α * (τMix : ℝ) * L ^ 2 * E_curr +
          (1 / (4 * α * (τMix : ℝ))) *
            (192 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * E_curr +
              9 * dasaDriftConstantGeneral L σ α N τMix * E_w) := by
          gcongr
    _ = 49 * α * (τMix : ℝ) * L ^ 2 * E_curr +
          54 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * E_w := by
          rw [dasaDriftConstantGeneral_def]
          field_simp; ring

/-- Equations (29)–(31) in Lemma 5 (`\label{lemma:psik}`): tower-property + conditional
Jensen reduction of $\|P[\Delta G_{i,k} \mid \mathcal{F}_{\mathrm{anchor}}]\| \le
P[B \mid \mathcal{F}_{\mathrm{anchor}}]$ whenever $B$ bounds $\|P[\Delta G_{i,k} \mid
\mathcal{F}_{i,k}]\|$ on a finer $\sigma$-algebra $\mathcal{F}_{i,k} \ge
\mathcal{F}_{\mathrm{anchor}}$. -/
lemma condExp_deltaG_norm_le_of_tower {Ω E : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ)
    (ΔG : Ω → E) (B : Ω → ℝ) (hB_int : Integrable B P)
    (hcond₂ : ∀ᵐ ω ∂P, ‖P[ΔG | m₂] ω‖ ≤ B ω) :
    ∀ᵐ ω ∂P, ‖P[ΔG | m₁] ω‖ ≤ P[B | m₁] ω := by
  have htower : P[P[ΔG | m₂] | m₁] =ᵐ[P] P[ΔG | m₁] :=
    MeasureTheory.condExp_condExp_of_le hm₁₂ hm₂
  have hjensen : (fun ω ↦ ‖P[P[ΔG | m₂] | m₁] ω‖) ≤ᵐ[P] P[fun ω ↦ ‖P[ΔG | m₂] ω‖ | m₁] :=
    norm_condExp_le _
  have hmono : P[fun ω ↦ ‖P[ΔG | m₂] ω‖ | m₁] ≤ᵐ[P] P[B | m₁] :=
    MeasureTheory.condExp_mono (integrable_condExp.norm) hB_int hcond₂
  filter_upwards [htower, hjensen, hmono] with ω h1 h2 h3
  rw [← h1]
  exact le_trans h2 h3

/-- Equations (32)–(34) in Lemma 5 (`\label{lemma:psik}`): conditioning bound on
$\mathbb{E}[\bar{K}_{1, i}] \le 8 \alpha L^2 \mathbb{E}[w \delta_k^2] +
4 \alpha D_{\mathrm{gen}} \mathbb{E}[w]$. -/
lemma bound_K22_barK1_step {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Measure Ω)
    {N : ℕ} (Z : Ω → E) (θ_sub : Ω → E) (θStar : E) {L σ α : ℝ} {τMix : ℕ}
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hτ : 1 ≤ τMix)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (ΔG : Ω → E) (w : Ω → ℝ)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_meas : AEStronglyMeasurable w P) (hw_int : Integrable w P)
    (hinner_le : ∫ ω, ⟪Z ω, ΔG ω⟫_ℝ ∂P ≤
      ∫ ω, ‖Z ω‖ * (α ^ 2 * (‖θ_sub ω‖ + σ * Real.sqrt (w ω))) ∂P)
    (hZ_meas : AEStronglyMeasurable Z P)
    (hsub_meas : AEStronglyMeasurable θ_sub P)
    (hint_Z : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P)
    (hsub_int : Integrable (fun ω ↦ ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2) P)
    (E_curr : ℝ) (hE_curr_nonneg : 0 ≤ E_curr)
    (hZ_bound : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤
      3 * E_curr +
        (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P))
    (hsub_bound : ∫ ω, ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 ∂P ≤
      3 * E_curr +
        (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P)) :
    ∫ ω, ⟪Z ω, ΔG ω⟫_ℝ ∂P ≤
      8 * α * L ^ 2 * E_curr +
        4 * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
  have hL : 0 < L := by linarith
  have hD_nonneg : 0 ≤ dasaNoiseConstantGeneral L σ α N := dasaNoiseConstantGeneral_nonneg L σ α N
  have hτ_ge1 : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτ
  have hEw_nonneg : 0 ≤ ∫ ω, w ω ∂P := integral_nonneg hw_nonneg
  let B : Ω → ℝ := fun ω ↦ α ^ 2 * (‖θ_sub ω‖ + σ * Real.sqrt (w ω))
  have hB_nonneg : ∀ ω, 0 ≤ B ω := fun ω ↦ by
    dsimp [B]
    have : 0 ≤ ‖θ_sub ω‖ + σ * Real.sqrt (w ω) := by positivity
    positivity
  have hB_sq_pt : ∀ ω, B ω ^ 2 ≤
      α ^ 4 * (2 * ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 + 8 * σ ^ 2 * w ω) := by
    intro ω
    dsimp [B]
    have htri : ‖θ_sub ω‖ + σ * Real.sqrt (w ω) ≤
        ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ + 2 * σ * Real.sqrt (w ω) := by
      have h1 : ‖θ_sub ω‖ ≤
          ‖Real.sqrt (w ω) • θStar‖ + ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ :=
        norm_le_insert' (θ_sub ω) (Real.sqrt (w ω) • θStar)
      have h2 : ‖Real.sqrt (w ω) • θStar‖ ≤ σ * Real.sqrt (w ω) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [Real.sqrt_nonneg (w ω)]
      linarith
    have hsq_w : (2 * σ * Real.sqrt (w ω)) ^ 2 = 4 * σ ^ 2 * w ω := by
      calc
        (2 * σ * Real.sqrt (w ω)) ^ 2 = 4 * σ ^ 2 * Real.sqrt (w ω) ^ 2 := by ring
        _ = 4 * σ ^ 2 * w ω := by rw [Real.sq_sqrt (hw_nonneg ω)]
    calc
      (α ^ 2 * (‖θ_sub ω‖ + σ * Real.sqrt (w ω))) ^ 2
          = α ^ 4 * (‖θ_sub ω‖ + σ * Real.sqrt (w ω)) ^ 2 := by ring
      _ ≤ α ^ 4 * (‖θ_sub ω - Real.sqrt (w ω) • θStar‖ + 2 * σ * Real.sqrt (w ω)) ^ 2 := by
            gcongr
      _ ≤ α ^ 4 * (2 * (‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 +
            (2 * σ * Real.sqrt (w ω)) ^ 2)) := by
            have h2 := norm_add_two_sq_le
              ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ (2 * σ * Real.sqrt (w ω))
            simp only [Real.norm_eq_abs, sq_abs] at h2
            gcongr
      _ = α ^ 4 * (2 * ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 + 8 * σ ^ 2 * w ω) := by
            rw [hsq_w]; ring
  have hB_meas : AEStronglyMeasurable B P :=
    ((hsub_meas.norm.add
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hw_meas).const_mul σ)).const_mul (α ^ 2))
  have hB_sq_int : Integrable (fun ω ↦ B ω ^ 2) P := by
    refine Integrable.mono'
      ((hsub_int.const_mul (2 * α ^ 4)).add (hw_int.const_mul (8 * α ^ 4 * σ ^ 2)))
      (hB_meas.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have h := hB_sq_pt ω
    linarith [show 8 * α ^ 4 * σ ^ 2 * w ω = α ^ 4 * (8 * σ ^ 2 * w ω) by ring]
  have hpt_young : ∀ ω, ‖Z ω‖ * B ω ≤ α * ‖Z ω‖ ^ 2 + (1 / (4 * α)) * B ω ^ 2 := by
    intro ω
    have hy := young_inner_le ‖Z ω‖ (B ω) (c := 2 * α) (by positivity)
    have hinner_r : ⟪‖Z ω‖, B ω⟫_ℝ = ‖Z ω‖ * B ω := by simp [mul_comm]
    rw [hinner_r] at hy
    simp only [Real.norm_eq_abs, sq_abs] at hy
    have hring : (1 / 2 : ℝ) * (2 * α * ‖Z ω‖ ^ 2 + B ω ^ 2 / (2 * α)) =
        α * ‖Z ω‖ ^ 2 + (1 / (4 * α)) * B ω ^ 2 := by ring
    linarith
  have hint_prod : Integrable (fun ω ↦ ‖Z ω‖ * B ω) P := by
    refine Integrable.mono' ((hint_Z.const_mul α).add (hB_sq_int.const_mul (1 / (4 * α))))
      (hZ_meas.norm.mul hB_meas) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hB_nonneg ω))]
    exact hpt_young ω
  have hB_sq_int_le : ∫ ω, B ω ^ 2 ∂P ≤
      2 * α ^ 4 * (∫ ω, ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 ∂P) +
        8 * α ^ 4 * σ ^ 2 * (∫ ω, w ω ∂P) := by
    calc
      ∫ ω, B ω ^ 2 ∂P ≤
          ∫ ω, (2 * α ^ 4 * ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 +
            8 * α ^ 4 * σ ^ 2 * w ω) ∂P := by
        refine integral_mono hB_sq_int
          ((hsub_int.const_mul _).add (hw_int.const_mul _)) fun ω ↦ ?_
        have h := hB_sq_pt ω
        linarith
      _ = 2 * α ^ 4 * (∫ ω, ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 ∂P) +
            8 * α ^ 4 * σ ^ 2 * (∫ ω, w ω ∂P) := by
        rw [integral_add (hsub_int.const_mul _) (hw_int.const_mul _),
          integral_const_mul, integral_const_mul]
  have hint_le : ∫ ω, ⟪Z ω, ΔG ω⟫_ℝ ∂P ≤
      α * (∫ ω, ‖Z ω‖ ^ 2 ∂P) +
        (α ^ 3 / 2) * (∫ ω, ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 ∂P) +
        2 * α ^ 3 * σ ^ 2 * (∫ ω, w ω ∂P) := by
    calc
      ∫ ω, ⟪Z ω, ΔG ω⟫_ℝ ∂P ≤ ∫ ω, ‖Z ω‖ * B ω ∂P := hinner_le
      _ ≤ ∫ ω, (α * ‖Z ω‖ ^ 2 + (1 / (4 * α)) * B ω ^ 2) ∂P :=
            integral_mono hint_prod
              ((hint_Z.const_mul _).add (hB_sq_int.const_mul _)) hpt_young
      _ = α * (∫ ω, ‖Z ω‖ ^ 2 ∂P) + (1 / (4 * α)) * (∫ ω, B ω ^ 2 ∂P) := by
            rw [integral_add (hint_Z.const_mul _) (hB_sq_int.const_mul _),
              integral_const_mul, integral_const_mul]
      _ ≤ α * (∫ ω, ‖Z ω‖ ^ 2 ∂P) +
            (1 / (4 * α)) *
              (2 * α ^ 4 * (∫ ω, ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 ∂P) +
                8 * α ^ 4 * σ ^ 2 * (∫ ω, w ω ∂P)) := by gcongr
      _ = α * (∫ ω, ‖Z ω‖ ^ 2 ∂P) +
            (α ^ 3 / 2) * (∫ ω, ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 ∂P) +
            2 * α ^ 3 * σ ^ 2 * (∫ ω, w ω ∂P) := by
            field_simp; ring
  have hL_sq_ge1 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
  have hα_sq_small : 768 * α ^ 2 ≤ 1 := by
    have : 768 * α ^ 2 * 1 ^ 2 * 1 ≤ 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 := by gcongr
    linarith
  have h36B_le : 36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2 ≤
      (3 / 2 : ℝ) * dasaNoiseConstantGeneral L σ α N := by
    have hB_le : 36 * dasaDriftConstantGeneral L σ α N τMix ≤
        (7 / 6 : ℝ) * dasaNoiseConstantGeneral L σ α N := by
      rw [dasaDriftConstantGeneral_def]
      have h1 : 36 * (24 * α ^ 2 * (τMix : ℝ) ^ 2) * 1 ≤ 7 / 6 := by
        have h864 : 864 * α ^ 2 * (τMix : ℝ) ^ 2 ≤
            (7 / 6 : ℝ) * (768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2) := by
          have hpos : 0 ≤ α ^ 2 * (τMix : ℝ) ^ 2 := by positivity
          have hstep : 864 * (α ^ 2 * (τMix : ℝ) ^ 2) ≤ 896 * (α ^ 2 * (τMix : ℝ) ^ 2) * L ^ 2 := by
            nlinarith
          linarith
        linarith
      calc
        36 * (24 * α ^ 2 * (τMix : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N)
            = (36 * (24 * α ^ 2 * (τMix : ℝ) ^ 2) * 1) * dasaNoiseConstantGeneral L σ α N := by ring
        _ ≤ (7 / 6 : ℝ) * dasaNoiseConstantGeneral L σ α N :=
              mul_le_mul_of_nonneg_right h1 hD_nonneg
    have h4eps_le : 4 * dasaThreshold α N ^ 2 ≤ (1 / 3 : ℝ) * dasaNoiseConstantGeneral L σ α N := by
      rw [dasaNoiseConstantGeneral_def]
      have h1 : 12 * dasaThreshold α N ^ 2 ≤ 12 * L ^ 2 * dasaThreshold α N ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hL_sq_ge1
          (show 0 ≤ 12 * dasaThreshold α N ^ 2 by positivity)
        linarith
      have h2 : 0 ≤ 48 * L ^ 2 * σ ^ 2 := by positivity
      linarith
    linarith
  have h2α3σ_le : 2 * α ^ 3 * σ ^ 2 ≤ α * dasaNoiseConstantGeneral L σ α N := by
    rw [dasaNoiseConstantGeneral_def]
    have h1 : 2 * α ^ 2 * σ ^ 2 ≤ 48 * L ^ 2 * σ ^ 2 := by
      have ha2 : α ^ 2 ≤ 1 := by linarith [sq_nonneg α]
      nlinarith [sq_nonneg α, sq_nonneg σ]
    have h2 : 0 ≤ 12 * L ^ 2 * dasaThreshold α N ^ 2 := by positivity
    calc
      2 * α ^ 3 * σ ^ 2 = α * (2 * α ^ 2 * σ ^ 2) := by ring
      _ ≤ α * (48 * L ^ 2 * σ ^ 2 + 12 * L ^ 2 * dasaThreshold α N ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα₀)
  have hE_nonneg : 0 ≤ E_curr := hE_curr_nonneg
  have hZ_term : α * (∫ ω, ‖Z ω‖ ^ 2 ∂P) ≤
      4 * α * L ^ 2 * E_curr +
        (3 / 2 : ℝ) * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
    have hLmul : (4 * α * E_curr) * 1 ≤ (4 * α * E_curr) * L ^ 2 :=
      mul_le_mul_of_nonneg_left hL_sq_ge1 (by positivity)
    have hEw_mul := mul_le_mul_of_nonneg_right h36B_le hEw_nonneg
    calc
      α * (∫ ω, ‖Z ω‖ ^ 2 ∂P)
          ≤ α * (3 * E_curr +
              (36 * dasaDriftConstantGeneral L σ α N τMix +
                4 * dasaThreshold α N ^ 2) * (∫ ω, w ω ∂P)) :=
            mul_le_mul_of_nonneg_left hZ_bound (le_of_lt hα₀)
      _ ≤ α * (4 * E_curr + (3 / 2 : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα₀)
      _ = (4 * α * E_curr) * 1 +
            (3 / 2 : ℝ) * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by ring
      _ ≤ 4 * α * L ^ 2 * E_curr +
            (3 / 2 : ℝ) * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by linarith
  have hsub_term : (α ^ 3 / 2) * (∫ ω, ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 ∂P) ≤
      4 * α * L ^ 2 * E_curr +
        (3 / 2 : ℝ) * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
    have h2 : α ^ 3 / 2 ≤ α := by
      have ha2 : α ^ 2 / 2 ≤ 1 := by linarith [sq_nonneg α]
      calc
        α ^ 3 / 2 = α * (α ^ 2 / 2) := by ring
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left ha2 (le_of_lt hα₀)
        _ = α := mul_one α
    have hnonneg : 0 ≤ 3 * E_curr +
        (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P) := by
      have := dasaDriftConstantGeneral_nonneg L σ α N τMix
      positivity
    have hLmul : (4 * α * E_curr) * 1 ≤ (4 * α * E_curr) * L ^ 2 :=
      mul_le_mul_of_nonneg_left hL_sq_ge1 (by positivity)
    have hEw_mul := mul_le_mul_of_nonneg_right h36B_le hEw_nonneg
    calc
      (α ^ 3 / 2) * (∫ ω, ‖θ_sub ω - Real.sqrt (w ω) • θStar‖ ^ 2 ∂P)
          ≤ (α ^ 3 / 2) * (3 * E_curr +
              (36 * dasaDriftConstantGeneral L σ α N τMix +
                4 * dasaThreshold α N ^ 2) * (∫ ω, w ω ∂P)) :=
            mul_le_mul_of_nonneg_left hsub_bound (by positivity)
      _ ≤ α * (3 * E_curr +
            (36 * dasaDriftConstantGeneral L σ α N τMix +
              4 * dasaThreshold α N ^ 2) * (∫ ω, w ω ∂P)) :=
            mul_le_mul_of_nonneg_right h2 hnonneg
      _ ≤ α * (4 * E_curr + (3 / 2 : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα₀)
      _ = (4 * α * E_curr) * 1 +
            (3 / 2 : ℝ) * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by ring
      _ ≤ 4 * α * L ^ 2 * E_curr +
            (3 / 2 : ℝ) * α * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by linarith
  have h2α3_w := mul_le_mul_of_nonneg_right h2α3σ_le hEw_nonneg
  linarith

/-- Equations (35)–(39) in Lemma 5 (`\label{lemma:psik}`): weighted inner-product bound on
$\mathbb{E}[w \bar{K}_2] \le 256 \alpha \tau_{\mathrm{mix}} L^2 \mathbb{E}[w \delta_k^2] +
350 \alpha \tau_{\mathrm{mix}} D_{\mathrm{gen}} \mathbb{E}[w]$. -/
lemma bound_K22_barK2_step {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E)
    (θ : ℤ → Ω → E) (θ_anchor : Ω → E) (θStar : E) {L σ α : ℝ} {τMix : ℕ}
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hαN : α * (N : ℝ) ≤ 1) (hτ : 1 ≤ τMix)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hroot : gbar θStar = 0)
    (o : Fin N → ℤ → Ω → 𝒪) (τ : Fin N → ℕ → ℕ) (k : ℕ)
    (w : Ω → ℝ) (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1)
    (hw_meas : Measurable w)
    (E_curr : ℝ) (hE_curr_nonneg : 0 ≤ E_curr)
    (hanc_zero : ∀ ω,
      dasaIndicator hN (dasaThreshold α N) (stalenessVec (fun j ↦ θ j ω) τ k) ≠ 1 →
      θ k ω - θ_anchor ω = 0)
    (hact_set : MeasurableSet {ω | dasaIndicator hN (dasaThreshold α N)
      (stalenessVec (fun j ↦ θ j ω) τ k) = 1})
    (hdrift_anchor : ∫ ω, w ω * ‖θ k ω - θ_anchor ω‖ ^ 2 ∂P ≤
      384 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * E_curr +
        (18 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P))
    (hsub_all : ∀ i : Fin N,
      ∫ ω, w ω * (if dasaIndicator hN (dasaThreshold α N) (stalenessVec (fun j ↦ θ j ω) τ k) = 1 ∧
          i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k) then
        ‖θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω - θStar‖ ^ 2 else 0) ∂P ≤
      3 * E_curr +
        (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
          (∫ ω, w ω ∂P))
    (hG2 : ∫ ω, w ω *
      (if dasaIndicator hN (dasaThreshold α N) (stalenessVec (fun j ↦ θ j ω) τ k) = 1 then
        ‖∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
          g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω) (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2
      else 0) ∂P ≤
      12 * (N : ℝ) ^ 2 * L ^ 2 * E_curr +
        4 * (N : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P))
    (hint_Kbar2 : Integrable (fun ω ↦
      w ω * ⟪θ k ω - θ_anchor ω, ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
          dasaDeltaG g gbar (fun j ↦ θ j ω) (fun i j ↦ o i j ω) τ τMix k i⟫_ℝ) P)
    (hint_anchor : Integrable (fun ω ↦ ‖θ k ω - θ_anchor ω‖ ^ 2) P)
    (hint_G1 : Integrable (fun ω ↦
      ‖∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
        gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)‖ ^ 2) P)
    (hint_G2 : Integrable (fun ω ↦
      ‖∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
        g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω) (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2) P)
    (hint_sub_all : ∀ i : Fin N,
      Integrable (fun ω ↦
        if dasaIndicator hN (dasaThreshold α N) (stalenessVec (fun j ↦ θ j ω) τ k) = 1 ∧
          i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k) then
          ‖θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω - θStar‖ ^ 2 else 0) P) :
    ∫ ω, w ω * ⟪θ k ω - θ_anchor ω, ((dasaQuota N : ℝ)⁻¹) •
      ∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
        dasaDeltaG g gbar (fun j ↦ θ j ω) (fun i j ↦ o i j ω) τ τMix k i⟫_ℝ ∂P ≤
      256 * α * (τMix : ℝ) * L ^ 2 * E_curr +
        350 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
  have hL : 0 < L := by linarith
  have hτ_pos : (0 : ℝ) < τMix := Nat.cast_pos.mpr hτ
  have hτ_ge1 : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hM_pos : (0 : ℝ) < dasaQuota N :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := dasaQuota_pos hN; omega))
  have hEw_nonneg : 0 ≤ ∫ ω, w ω ∂P := integral_nonneg hw_nonneg
  have hw_aem : AEStronglyMeasurable w P := hw_meas.aestronglyMeasurable
  have hw_bdd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg ω)]; exact hw_le ω
  have hM_ge : (N : ℝ) / 2 ≤ dasaQuota N := by
    have : (N : ℝ) ≤ 2 * (dasaQuota N : ℝ) := by exact_mod_cast two_mul_dasaQuota_ge N
    linarith
  have hinv_le : ((dasaQuota N : ℝ) ^ 2)⁻¹ ≤ 4 / (N : ℝ) ^ 2 := by
    have h1 : 1 ≤ (4 / (N : ℝ) ^ 2) * (dasaQuota N : ℝ) ^ 2 := by
      have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      have hnum : (N : ℝ) ^ 2 ≤ 4 * (dasaQuota N : ℝ) ^ 2 := by nlinarith
      have hdiv : (N : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ (4 * (dasaQuota N : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hnum (le_of_lt hNsq)
      rw [div_self (ne_of_gt hNsq)] at hdiv
      calc
        1 ≤ (4 * (dasaQuota N : ℝ) ^ 2) / (N : ℝ) ^ 2 := hdiv
        _ = (4 / (N : ℝ) ^ 2) * (dasaQuota N : ℝ) ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((dasaQuota N : ℝ) ^ 2)⁻¹)
    have hMne : (dasaQuota N : ℝ) ^ 2 ≠ 0 := by positivity
    calc
      ((dasaQuota N : ℝ) ^ 2)⁻¹ = 1 * ((dasaQuota N : ℝ) ^ 2)⁻¹ := by ring
      _ ≤ (4 / (N : ℝ) ^ 2) * (dasaQuota N : ℝ) ^ 2 * ((dasaQuota N : ℝ) ^ 2)⁻¹ := hmul
      _ = 4 / (N : ℝ) ^ 2 := by field_simp
  let G1Act : Ω → ℝ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (fun j ↦ θ j ω) τ k) = 1 then
      ‖∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
        gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)‖ ^ 2 else 0
  let G2Act : Ω → ℝ := fun ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (fun j ↦ θ j ω) τ k) = 1 then
      ‖∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
        g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω) (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2
    else 0
  have hint_G1_act : Integrable G1Act P := by
    have heq : G1Act = {ω | dasaIndicator hN (dasaThreshold α N)
        (stalenessVec (fun j ↦ θ j ω) τ k) = 1}.indicator
        (fun ω ↦ ‖∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
          gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)‖ ^ 2) := by
      ext ω; simp [G1Act, Set.indicator_apply]
    rw [heq]
    exact hint_G1.indicator hact_set
  have hint_G2_act : Integrable G2Act P := by
    have heq : G2Act = {ω | dasaIndicator hN (dasaThreshold α N)
        (stalenessVec (fun j ↦ θ j ω) τ k) = 1}.indicator
        (fun ω ↦ ‖∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
          g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω) (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2) := by
      ext ω; simp [G2Act, Set.indicator_apply]
    rw [heq]
    exact hint_G2.indicator hact_set
  have hpt : ∀ ω,
      w ω * ⟪θ k ω - θ_anchor ω, ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
          dasaDeltaG g gbar (fun j ↦ θ j ω) (fun i j ↦ o i j ω) τ τMix k i⟫_ℝ ≤
      (1 / (2 * α * (τMix : ℝ))) * (w ω * ‖θ k ω - θ_anchor ω‖ ^ 2) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (w ω * G1Act ω) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (w ω * G2Act ω) := by
    intro ω
    by_cases hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (fun j ↦ θ j ω) τ k) = 1
    · have hG1_eq : G1Act ω = ‖∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
          gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)‖ ^ 2 := ite_eq_left hact
      have hG2_eq : G2Act ω = ‖∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
          g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω) (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 :=
        ite_eq_left hact
      rw [hG1_eq, hG2_eq]
      set I := dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k)
      have hy := young_inner_le (θ k ω - θ_anchor ω)
        (((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
          dasaDeltaG g gbar (fun j ↦ θ j ω) (fun i j ↦ o i j ω) τ τMix k i)
        (c := 1 / (α * (τMix : ℝ))) (by positivity)
      set S1 := ∑ i ∈ I, gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)
      set S2 := ∑ i ∈ I, g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)
        (o i ((k : ℤ) - (τ i k : ℤ)) ω)
      have hnorm_sum : ‖((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
          dasaDeltaG g gbar (fun j ↦ θ j ω) (fun i j ↦ o i j ω) τ τMix k i‖ ^ 2 ≤
          (8 / (N : ℝ) ^ 2) * (‖S1‖ ^ 2 + ‖S2‖ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_pow, inv_pow]
        have hsplit : ∑ i ∈ I, dasaDeltaG g gbar (fun j ↦ θ j ω) (fun i j ↦ o i j ω) τ τMix k i =
            S1 + (-S2) := by
          dsimp only [S1, S2]
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dasaDeltaG_def, sub_eq_add_neg]
        rw [hsplit]
        have h2 := norm_add_two_sq_le S1 (-S2)
        rw [norm_neg] at h2
        calc
          ((dasaQuota N : ℝ) ^ 2)⁻¹ * ‖S1 + -S2‖ ^ 2
              ≤ (4 / (N : ℝ) ^ 2) * (2 * (‖S1‖ ^ 2 + ‖S2‖ ^ 2)) :=
                mul_le_mul hinv_le h2 (sq_nonneg _) (by positivity)
          _ = (8 / (N : ℝ) ^ 2) * (‖S1‖ ^ 2 + ‖S2‖ ^ 2) := by ring
      have hcoeff1 : (1 / 2 : ℝ) * ((1 / (α * (τMix : ℝ))) * ‖θ k ω - θ_anchor ω‖ ^ 2) =
          (1 / (2 * α * (τMix : ℝ))) * ‖θ k ω - θ_anchor ω‖ ^ 2 := by ring
      have hcoeff2 : (1 / 2 : ℝ) * (((8 / (N : ℝ) ^ 2) * (‖S1‖ ^ 2 + ‖S2‖ ^ 2)) /
          (1 / (α * (τMix : ℝ)))) =
          (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * ‖S1‖ ^ 2 +
          (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * ‖S2‖ ^ 2 := by
        field_simp; ring
      have hdiv : ‖((dasaQuota N : ℝ)⁻¹) • ∑ i ∈ I,
          dasaDeltaG g gbar (fun j ↦ θ j ω) (fun i j ↦ o i j ω) τ τMix k i‖ ^ 2 /
            (1 / (α * (τMix : ℝ))) ≤
          ((8 / (N : ℝ) ^ 2) * (‖S1‖ ^ 2 + ‖S2‖ ^ 2)) / (1 / (α * (τMix : ℝ))) :=
        div_le_div_of_nonneg_right hnorm_sum (by positivity)
      dsimp only [S1, S2] at hdiv
      have hunw : ⟪θ k ω - θ_anchor ω, ((dasaQuota N : ℝ)⁻¹) •
          ∑ i ∈ I, dasaDeltaG g gbar (fun j ↦ θ j ω) (fun i j ↦ o i j ω) τ τMix k i⟫_ℝ ≤
          (1 / (2 * α * (τMix : ℝ))) * ‖θ k ω - θ_anchor ω‖ ^ 2 +
            (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
              ‖∑ i ∈ I, gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)‖ ^ 2 +
            (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
              ‖∑ i ∈ I, g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)
                (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hunw (hw_nonneg ω)
      linarith [show w ω * ((1 / (2 * α * (τMix : ℝ))) * ‖θ k ω - θ_anchor ω‖ ^ 2 +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
          ‖∑ i ∈ I, gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)‖ ^ 2 +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
          ‖∑ i ∈ I, g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)
            (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2) =
        (1 / (2 * α * (τMix : ℝ))) * (w ω * ‖θ k ω - θ_anchor ω‖ ^ 2) +
          (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
            (w ω * ‖∑ i ∈ I, gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)‖ ^ 2) +
          (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
            (w ω * ‖∑ i ∈ I, g (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)
              (o i ((k : ℤ) - (τ i k : ℤ)) ω)‖ ^ 2) by ring]
    · rw [hanc_zero ω hact, inner_zero_left, mul_zero]
      have hG1_nn : 0 ≤ G1Act ω := ite_nonneg (sq_nonneg _) le_rfl
      have hG2_nn : 0 ≤ G2Act ω := ite_nonneg (sq_nonneg _) le_rfl
      have hw_nn : 0 ≤ w ω := hw_nonneg ω
      positivity
  let actSq : Fin N → Ω → ℝ := fun i ω ↦
    if dasaIndicator hN (dasaThreshold α N) (stalenessVec (fun j ↦ θ j ω) τ k) = 1 ∧
      i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k) then
      ‖θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω - θStar‖ ^ 2 else 0
  have hG1_pt : ∀ ω, w ω * G1Act ω ≤ (N : ℝ) * L ^ 2 * ∑ i : Fin N, w ω * actSq i ω := by
    intro ω
    dsimp [G1Act]
    by_cases hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (fun j ↦ θ j ω) τ k) = 1
    · rw [ite_eq_left hact]
      set I := dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k)
      have hcard : I.card = dasaQuota N := card_dasaActiveSet hN _
      have hM_le : (dasaQuota N : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (dasaQuota_le hN)
      have hunw :
          ‖∑ i ∈ I, gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)‖ ^ 2 ≤
            (N : ℝ) * L ^ 2 * ∑ i : Fin N, actSq i ω := by
        calc
          ‖∑ i ∈ I, gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)‖ ^ 2
              ≤ (I.card : ℝ) * ∑ i ∈ I, ‖gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω)‖ ^ 2 :=
                sum_norm_sq_le I _
          _ ≤ (N : ℝ) * ∑ i ∈ I, (L * ‖θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω - θStar‖) ^ 2 := by
                refine mul_le_mul (by simpa [hcard] using hM_le)
                  (Finset.sum_le_sum fun i _ ↦ ?_)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
                have hl := hlip_gbar (θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω) θStar
                rw [hroot, sub_zero] at hl
                exact sq_le_sq.mpr (by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
                  exact hl)
          _ = (N : ℝ) * L ^ 2 * ∑ i : Fin N, actSq i ω := by
                have hsum_eq : ∑ i ∈ I,
                    (L * ‖θ ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)) ω - θStar‖) ^ 2 =
                    L ^ 2 * ∑ i : Fin N, actSq i ω := by
                  have hfilt : Finset.univ.filter (fun i : Fin N ↦ i ∈ I) = I := by
                    ext i; simp
                  rw [Finset.mul_sum, ← hfilt, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  dsimp [actSq]
                  simp only [hact, true_and]
                  split_ifs <;> ring
                rw [hsum_eq]; ring
      have hmul := mul_le_mul_of_nonneg_left hunw (hw_nonneg ω)
      have heq : w ω * ((N : ℝ) * L ^ 2 * ∑ i : Fin N, actSq i ω) =
          (N : ℝ) * L ^ 2 * ∑ i : Fin N, w ω * actSq i ω := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    · rw [ite_eq_right hact, mul_zero]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      dsimp [actSq]; have := hw_nonneg ω; split_ifs <;> positivity
  have hsum_int : ∀ s : Finset (Fin N), Integrable (fun ω ↦ ∑ i ∈ s, w ω * actSq i ω) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hint_sub_all a).bdd_mul hw_aem hw_bdd).add ih
  have hsum_eq : ∀ s : Finset (Fin N),
      ∫ ω, ∑ i ∈ s, w ω * actSq i ω ∂P = ∑ i ∈ s, ∫ ω, w ω * actSq i ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add ((hint_sub_all a).bdd_mul hw_aem hw_bdd) (hsum_int s), ih]
  have hG1_int_le : ∫ ω, w ω * G1Act ω ∂P ≤
      (N : ℝ) ^ 2 * L ^ 2 *
        (3 * E_curr +
          (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
            (∫ ω, w ω ∂P)) := by
    calc
      _ ≤ ∫ ω, ((N : ℝ) * L ^ 2 * ∑ i : Fin N, w ω * actSq i ω) ∂P :=
          integral_mono (hint_G1_act.bdd_mul hw_aem hw_bdd)
            ((hsum_int Finset.univ).const_mul _) hG1_pt
      _ = (N : ℝ) * L ^ 2 * ∑ i : Fin N, ∫ ω, w ω * actSq i ω ∂P := by
          rw [integral_const_mul, hsum_eq]
      _ ≤ (N : ℝ) * L ^ 2 * ∑ _i : Fin N,
            (3 * E_curr +
              (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
                (∫ ω, w ω ∂P)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsub_all i) (by positivity)
      _ = (N : ℝ) ^ 2 * L ^ 2 *
            (3 * E_curr +
              (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
                (∫ ω, w ω ∂P)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hmain_int : ∫ ω, w ω * ⟪θ k ω - θ_anchor ω, ((dasaQuota N : ℝ)⁻¹) •
      ∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
        dasaDeltaG g gbar (fun j ↦ θ j ω) (fun i j ↦ o i j ω) τ τMix k i⟫_ℝ ∂P ≤
      (1 / (2 * α * (τMix : ℝ))) * (∫ ω, w ω * ‖θ k ω - θ_anchor ω‖ ^ 2 ∂P) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (∫ ω, w ω * G1Act ω ∂P) +
        (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (∫ ω, w ω * G2Act ω ∂P) := by
    have hrhs_int : Integrable (fun ω ↦
        (1 / (2 * α * (τMix : ℝ))) * (w ω * ‖θ k ω - θ_anchor ω‖ ^ 2) +
          (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (w ω * G1Act ω) +
          (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (w ω * G2Act ω)) P :=
      (((hint_anchor.bdd_mul hw_aem hw_bdd).const_mul _).add
        ((hint_G1_act.bdd_mul hw_aem hw_bdd).const_mul _)).add
        ((hint_G2_act.bdd_mul hw_aem hw_bdd).const_mul _)
    calc
      _ ≤ ∫ ω, ((1 / (2 * α * (τMix : ℝ))) * (w ω * ‖θ k ω - θ_anchor ω‖ ^ 2) +
            (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (w ω * G1Act ω) +
            (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (w ω * G2Act ω)) ∂P :=
          integral_mono hint_Kbar2 hrhs_int hpt
      _ = _ := by
          have h12 : Integrable (fun ω ↦
              (1 / (2 * α * (τMix : ℝ))) * (w ω * ‖θ k ω - θ_anchor ω‖ ^ 2) +
                (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (w ω * G1Act ω)) P :=
            ((hint_anchor.bdd_mul hw_aem hw_bdd).const_mul _).add
              ((hint_G1_act.bdd_mul hw_aem hw_bdd).const_mul _)
          rw [integral_add h12 ((hint_G2_act.bdd_mul hw_aem hw_bdd).const_mul _),
            integral_add ((hint_anchor.bdd_mul hw_aem hw_bdd).const_mul _)
              ((hint_G1_act.bdd_mul hw_aem hw_bdd).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
  have hD_nonneg : 0 ≤ dasaNoiseConstantGeneral L σ α N := dasaNoiseConstantGeneral_nonneg L σ α N
  have hL_sq_ge1 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
  have hσ_sq_ge1 : 1 ≤ σ ^ 2 := one_le_pow₀ hσ_ge1
  have heps_div_le : (2 / (α * (τMix : ℝ))) * dasaThreshold α N ^ 2 ≤
      6 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by
    have heps := dasaThreshold_sq_le (le_of_lt hα₀) hN
    have h1 : (2 / (α * (τMix : ℝ))) * dasaThreshold α N ^ 2 ≤
        2 * α ^ 2 + 4 * α / (N : ℝ) := by
      calc
        (2 / (α * (τMix : ℝ))) * dasaThreshold α N ^ 2
            ≤ (2 / (α * (τMix : ℝ))) * (α ^ 3 + 2 * α ^ 2 / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left heps (by positivity)
        _ = (2 * α ^ 2 + 4 * α / (N : ℝ)) / (τMix : ℝ) := by field_simp; ring
        _ ≤ (2 * α ^ 2 + 4 * α / (N : ℝ)) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hτ_ge1
        _ = 2 * α ^ 2 + 4 * α / (N : ℝ) := by ring
    have hD_parts : 2 * α ^ 2 + 4 * α / (N : ℝ) ≤ 6 * α * dasaNoiseConstantGeneral L σ α N := by
      rw [dasaNoiseConstantGeneral_def]
      have ha : 2 * α ^ 2 ≤ 2 * α * L ^ 2 * σ ^ 2 := by
        have ha1 : α ≤ 1 := by
          have : α * 1 ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left
            (Nat.one_le_cast.mpr hN) (le_of_lt hα₀)
          linarith
        have hstep : α ≤ L ^ 2 * σ ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 * α by positivity)
        linarith
      have hb : 4 * α / (N : ℝ) ≤ 4 * α * L ^ 2 * σ ^ 2 := by
        rw [div_le_iff₀ hN_pos]
        have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
        have h1LS : (1 : ℝ) ≤ L ^ 2 * σ ^ 2 := one_le_mul_of_one_le_of_one_le hL_sq_ge1 hσ_sq_ge1
        calc
          4 * α ≤ 4 * α * ((N : ℝ) * (L ^ 2 * σ ^ 2)) := by
            have := mul_le_mul_of_nonneg_left
              (one_le_mul_of_one_le_of_one_le h1N h1LS) (show 0 ≤ 4 * α by positivity)
            linarith
          _ = 4 * α * L ^ 2 * σ ^ 2 * (N : ℝ) := by ring
      have hc : 0 ≤ 12 * L ^ 2 * dasaThreshold α N ^ 2 := by positivity
      calc
        2 * α ^ 2 + 4 * α / (N : ℝ)
            ≤ 2 * α * L ^ 2 * σ ^ 2 + 4 * α * L ^ 2 * σ ^ 2 := add_le_add ha hb
        _ = 6 * α * (L ^ 2 * σ ^ 2) := by ring
        _ ≤ 6 * α * (48 * L ^ 2 * σ ^ 2 + 12 * L ^ 2 * dasaThreshold α N ^ 2) := by
              have : 0 ≤ L ^ 2 * σ ^ 2 := by positivity
              nlinarith
    have h2 : 6 * α * dasaNoiseConstantGeneral L σ α N ≤
        6 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by
      calc
        6 * α * dasaNoiseConstantGeneral L σ α N
            = (6 * α * dasaNoiseConstantGeneral L σ α N) * 1 := by ring
        _ ≤ (6 * α * dasaNoiseConstantGeneral L σ α N) * (τMix : ℝ) :=
            mul_le_mul_of_nonneg_left hτ_ge1 (by positivity)
        _ = 6 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by ring
    linarith
  have h16eps_le_D :
      16 * L ^ 2 * dasaThreshold α N ^ 2 ≤ (4 / 3 : ℝ) * dasaNoiseConstantGeneral L σ α N := by
    rw [dasaNoiseConstantGeneral_def]
    have : 0 ≤ 48 * L ^ 2 * σ ^ 2 := by positivity
    linarith
  have htermA : (1 / (2 * α * (τMix : ℝ))) * (∫ ω, w ω * ‖θ k ω - θ_anchor ω‖ ^ 2 ∂P) ≤
      192 * α * (τMix : ℝ) * L ^ 2 * E_curr +
        222 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
    have heps_w := mul_le_mul_of_nonneg_right heps_div_le hEw_nonneg
    calc
      (1 / (2 * α * (τMix : ℝ))) * (∫ ω, w ω * ‖θ k ω - θ_anchor ω‖ ^ 2 ∂P)
          ≤ (1 / (2 * α * (τMix : ℝ))) *
              (384 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 * E_curr +
                (18 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
                  (∫ ω, w ω ∂P)) :=
            mul_le_mul_of_nonneg_left hdrift_anchor (by positivity)
      _ = 192 * α * (τMix : ℝ) * L ^ 2 * E_curr +
            216 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) +
            ((2 / (α * (τMix : ℝ))) * dasaThreshold α N ^ 2) * (∫ ω, w ω ∂P) := by
            rw [dasaDriftConstantGeneral_def]
            field_simp; ring
      _ ≤ 192 * α * (τMix : ℝ) * L ^ 2 * E_curr +
            222 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
            linarith
  have htermB : (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (∫ ω, w ω * G1Act ω ∂P) ≤
      12 * α * (τMix : ℝ) * L ^ 2 * E_curr +
        8 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
    have h4eps_w : (4 * L ^ 2 * dasaThreshold α N ^ 2) * (∫ ω, w ω ∂P) ≤
        ((1 / 3 : ℝ) * dasaNoiseConstantGeneral L σ α N) * (∫ ω, w ω ∂P) :=
      mul_le_mul_of_nonneg_right (by linarith) hEw_nonneg
    calc
      _ ≤ (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
            ((N : ℝ) ^ 2 * L ^ 2 *
              (3 * E_curr +
                (36 * dasaDriftConstantGeneral L σ α N τMix + 4 * dasaThreshold α N ^ 2) *
                  (∫ ω, w ω ∂P))) :=
          mul_le_mul_of_nonneg_left hG1_int_le (by positivity)
      _ = 12 * α * (τMix : ℝ) * L ^ 2 * E_curr +
            4 * α * (τMix : ℝ) *
              ((36 * L ^ 2 * dasaDriftConstantGeneral L σ α N τMix) * (∫ ω, w ω ∂P) +
                (4 * L ^ 2 * dasaThreshold α N ^ 2) * (∫ ω, w ω ∂P)) := by
          field_simp; ring
      _ ≤ 12 * α * (τMix : ℝ) * L ^ 2 * E_curr +
            4 * α * (τMix : ℝ) *
              ((36 * L ^ 2 * dasaDriftConstantGeneral L σ α N τMix) * (∫ ω, w ω ∂P) +
                ((1 / 3 : ℝ) * dasaNoiseConstantGeneral L σ α N) * (∫ ω, w ω ∂P)) := by
          gcongr
      _ = 12 * α * (τMix : ℝ) * L ^ 2 * E_curr +
            ((144 * 24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 + 4 / 3) * α * (τMix : ℝ) *
              dasaNoiseConstantGeneral L σ α N) * (∫ ω, w ω ∂P) := by
          rw [dasaDriftConstantGeneral_def]; ring
      _ ≤ 12 * α * (τMix : ℝ) * L ^ 2 * E_curr +
            8 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
          have h1 : 144 * 24 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 + 4 / 3 ≤ 8 := by
            have hnonneg : 0 ≤ α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 := by positivity
            linarith
          have h2 : 0 ≤ α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by positivity
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) hEw_nonneg
          linarith
  have htermC : (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (∫ ω, w ω * G2Act ω ∂P) ≤
      48 * α * (τMix : ℝ) * L ^ 2 * E_curr +
        16 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
    calc
      _ ≤ (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) *
            (12 * (N : ℝ) ^ 2 * L ^ 2 * E_curr +
              4 * (N : ℝ) ^ 2 * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)) :=
          mul_le_mul_of_nonneg_left hG2 (by positivity)
      _ = 48 * α * (τMix : ℝ) * L ^ 2 * E_curr +
            16 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
          field_simp; ring
  calc
    ∫ ω, w ω * ⟪θ k ω - θ_anchor ω, ((dasaQuota N : ℝ)⁻¹) •
        ∑ i ∈ dasaActiveSet N (stalenessVec (fun j ↦ θ j ω) τ k),
          dasaDeltaG g gbar (fun j ↦ θ j ω) (fun i j ↦ o i j ω) τ τMix k i⟫_ℝ ∂P
        ≤ (1 / (2 * α * (τMix : ℝ))) * (∫ ω, w ω * ‖θ k ω - θ_anchor ω‖ ^ 2 ∂P) +
            (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (∫ ω, w ω * G1Act ω ∂P) +
            (4 * α * (τMix : ℝ) / (N : ℝ) ^ 2) * (∫ ω, w ω * G2Act ω ∂P) := hmain_int
    _ ≤ (192 * α * (τMix : ℝ) * L ^ 2 * E_curr +
          222 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)) +
          (12 * α * (τMix : ℝ) * L ^ 2 * E_curr +
            8 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)) +
          (48 * α * (τMix : ℝ) * L ^ 2 * E_curr +
            16 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P)) :=
          add_le_add (add_le_add htermA htermB) htermC
    _ ≤ 256 * α * (τMix : ℝ) * L ^ 2 * E_curr +
          350 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
          have : 0 ≤ α * (τMix : ℝ) * L ^ 2 * E_curr := by positivity
          have : 0 ≤ α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, w ω ∂P) := by
            positivity
          linarith

/-! ### Joint-Filtration Measurability and Integrability of Active Sets and Bias -/

/-- Joint-filtration measurability of the staleness vector $\mathbf{d}_k$ at step $k$. -/
lemma stalenessVec_jointFiltration_measurable {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} (hg_meas : Measurable (Function.uncurry g))
    (α : ℝ) {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ}
    (ho_meas : ∀ (i : Fin N) (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀) (k : ℕ) (i : Fin N) :
    Measurable[jointFiltration ℱ k]
      (fun ω ↦ stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i) := by
  have h1 := dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
    ((k : ℤ) - (τ i k : ℤ))
  have h2 := dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas (k : ℤ)
  have hle1 : ((k : ℤ) - (τ i k : ℤ)).toNat ≤ k := by omega
  have hle2 : ((k : ℤ)).toNat ≤ k := by omega
  simpa [stalenessVec_apply] using
    ((h1.mono ((jointFiltration ℱ).mono hle1)).sub
      (h2.mono ((jointFiltration ℱ).mono hle2))).norm.measurable

/-- Joint-filtration measurability of the update indicator event $\{\mathcal{X}_k = 1\}$ and
agent membership events $\{i \in \mathcal{I}_k\}$ at step $k$. -/
lemma activeSet_jointFiltration_measurableSet {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} (hg_meas : Measurable (Function.uncurry g))
    (α : ℝ) {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ}
    (ho_meas : ∀ (i : Fin N) (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀) (k : ℕ) :
    MeasurableSet[jointFiltration ℱ k]
      {ω | dasaIndicator hN (dasaThreshold α N)
        (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1} ∧
    ∀ i : Fin N, MeasurableSet[jointFiltration ℱ k]
      {ω | i ∈ dasaActiveSet N
        (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k)} := by
  have hst := stalenessVec_jointFiltration_measurable hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  refine ⟨?_, fun i ↦ ?_⟩
  · have heq : {ω | dasaIndicator hN (dasaThreshold α N)
        (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1} =
        {ω | dasaQuota N ≤ (Finset.univ.filter (fun j : Fin N ↦
          stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j ≤
            dasaThreshold α N)).card} := by
      ext ω; exact dasaIndicator_eq_one_iff_card_le hN _ _
    rw [heq]
    have hcard_eq : ∀ ω, (Finset.univ.filter (fun j : Fin N ↦
          stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j ≤
            dasaThreshold α N)).card =
        ∑ j : Fin N,
          if stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j ≤
            dasaThreshold α N then (1 : ℕ) else 0 :=
      fun ω ↦ Finset.card_filter _ _
    simp_rw [hcard_eq]
    refine measurableSet_le measurable_const
      (Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_)
    exact Measurable.ite (measurableSet_le (hst j) measurable_const)
      measurable_const measurable_const
  · have heq : {ω | i ∈ dasaActiveSet N
        (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k)} =
        {ω | (Finset.univ.filter (fun j : Fin N ↦
          stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j <
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∨
          (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j =
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∧ j < i))).card <
          dasaQuota N} := by
      ext ω; exact mem_dasaActiveSet_iff_card_lt _ i
    rw [heq]
    have hcard_eq : ∀ ω, (Finset.univ.filter (fun j : Fin N ↦
          stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j <
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∨
          (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j =
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∧ j < i))).card =
        ∑ j : Fin N,
          if stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j <
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∨
          (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k j =
            stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k i ∧ j < i) then
            (1 : ℕ) else 0 :=
      fun ω ↦ Finset.card_filter _ _
    simp_rw [hcard_eq]
    refine measurableSet_lt
      (Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_) measurable_const
    have hlt_s := measurableSet_lt (hst j) (hst i)
    have heq_s := (measurableSet_eq_fun (hst j) (hst i)).inter (MeasurableSet.const (j < i))
    exact Measurable.ite (hlt_s.union heq_s) measurable_const measurable_const

/-- Integrability of the update-gated bias inner product $\mathcal{X}_k \psi_k$ at step $k$. -/
lemma integrable_dasaActiveBiasInner {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} {gbar : E → E} {θStar : E} {L σ α : ℝ}
    (hg : IsLipschitzNoisyOperator g L σ) (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hroot : gbar θStar = 0) (hroot_norm : ‖θStar‖ ≤ σ) (hα₀ : 0 < α)
    (o : Fin N → ℤ → Ω → 𝒪) (ℱ : Fin N → Filtration ℕ mΩ)
    (ho_meas : ∀ (i : Fin N) (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ) (k : ℕ) :
    Integrable (fun ω ↦ dasaActiveBiasInner hN g gbar α
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω))
      (fun i j ↦ o i j ω) τ θStar k) P := by
  let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
  have hL : 0 < L := hg.L_pos
  have hm_k : jointFiltration ℱ k ≤ mΩ := (jointFiltration ℱ).le k
  obtain ⟨hact_set, _⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  have hcont_gbar : Continuous gbar :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / L, div_pos hε hL, fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      exact lt_of_le_of_lt (hlip_gbar y x) ((lt_div_iff₀' hL).mp hy)⟩
  obtain ⟨B_k, hB_k0, hB_k⟩ :=
    dasaIterate_norm_sub_bound hN hg (le_of_lt hα₀) o τ θ₀ θStar hroot_norm hinit_norm k
  have hm_dir : AEStronglyMeasurable
      (fun ω ↦ dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k) P := by
    have hv_eq : (fun ω ↦ dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k) =
        fun ω ↦ α⁻¹ • (θ ω ((k + 1 : ℕ) : ℤ) - θ ω (k : ℤ)) := by
      ext ω; dsimp [θ]
      have hstep := dasaIterate_succ hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) k
      rw [Nat.cast_add_one] at hstep
      rw [hstep, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (ne_of_gt hα₀), one_smul]
    rw [hv_eq]
    have hm1 : AEStronglyMeasurable (fun ω ↦ θ ω ((k + 1 : ℕ) : ℤ)) P :=
      ((dasaIterate_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
        (k + 1)).mono ((jointFiltration ℱ).le (k + 1))).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω ↦ θ ω (k : ℤ)) P :=
      ((dasaIterate_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
        k).mono hm_k).aestronglyMeasurable
    exact (hm1.sub hm2).const_smul α⁻¹
  have hm_cur : AEStronglyMeasurable (fun ω ↦ θ ω k - θStar) P :=
    (((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas (k : ℤ)).sub
      (stronglyMeasurable_const (b := θStar))).mono hm_k).aestronglyMeasurable
  have hm_gb : AEStronglyMeasurable (fun ω ↦ gbar (θ ω k)) P :=
    (hcont_gbar.comp_stronglyMeasurable
      ((dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
        (k : ℤ)).mono hm_k)).aestronglyMeasurable
  have hbase :
      Integrable (fun ω ↦ dasaBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k) P := by
    have hm_in := (hm_dir.sub hm_gb).inner (𝕜 := ℝ) hm_cur
    refine (memLp_two_of_norm_le hm_in
      (C := (L * (B_k + 2 * σ) + L * B_k) * B_k) fun ω ↦ ?_).integrable one_le_two
    dsimp [dasaBiasInner]
    have hv := dasaDirection_norm_le hN hg α (θ ω) (fun i j ↦ o i j ω) τ θStar hroot_norm hB_k0
      (fun l hl ↦ hB_k l ω (le_trans hl (Nat.cast_nonneg k))) k (fun l hl ↦ hB_k l ω hl)
    have hgb : ‖gbar (θ ω k)‖ ≤ L * B_k := by
      have hl := hlip_gbar (θ ω k) θStar
      rw [hroot, sub_zero] at hl
      exact le_trans hl (mul_le_mul_of_nonneg_left (hB_k (k : ℤ) ω le_rfl) (le_of_lt hL))
    have hsub : ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k - gbar (θ ω k)‖ ≤
        L * (B_k + 2 * σ) + L * B_k :=
      le_trans (norm_sub_le _ _) (add_le_add hv hgb)
    have hσ0 : 0 ≤ σ := le_trans zero_le_one hg.sigma_ge_one
    exact le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul hsub (hB_k (k : ℤ) ω le_rfl) (norm_nonneg _) (by positivity))
  have hind_eq : (fun ω ↦ dasaActiveBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k) =
      {ω | dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1}.indicator
        (fun ω ↦ dasaBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k) := by
    ext ω; simp [dasaActiveBiasInner, Set.indicator]
  rw [hind_eq]
  exact hbase.indicator (hm_k _ hact_set)

/-- Repaired active-quorum conditioning hypothesis at step $k$ (Erratum 2,
`arXiv:2403.17247v1`, Lemma 5 `\label{lemma:psik}`, lines 666–688): for each agent
$i \in \mathrm{Fin}\,N$, the active-quorum indicator-weighted mixing anchor
$\mathbf{1}_{\{\mathcal{X}_k = 1 \wedge i \in \mathcal{I}_k\}}
(-(\boldsymbol{\theta}_{t_{\mathrm{mix}}^{(k)}} - \boldsymbol{\theta}^*))$
is strongly measurable with respect to $\mathcal{G}_{(k - \tau_{i,k} - \tau_{\mathrm{mix}})_+}$. -/
@[expose] def IsQuorumAdaptedAtMix {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ) (τMix : ℕ)
    (o : Fin N → ℤ → Ω → 𝒪) (ℱ : Fin N → Filtration ℕ mΩ)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E) (θStar : E) (k : ℕ) : Prop :=
  ∀ i : Fin N,
    StronglyMeasurable[jointFiltration ℱ (((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)).toNat)]
      (fun ω ↦
        if dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 ∧
          i ∈ dasaActiveSet N
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) then
          -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
            (dasaMixAnchor (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k) -
            θStar)
        else 0)

/-- Whenever the active quorum $\mathcal{I}_k(\omega) = S$ is deterministic with zero delay
$\tau_{i,k} = 0$ for all $i \in S$ (such as `tdZeroDelay` or `tdUnboundedStragglerDelay`),
`IsQuorumAdaptedAtMix` holds automatically. -/
lemma isQuorumAdaptedAtMix_of_zero_delay_quorum {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} (hg_meas : Measurable (Function.uncurry g))
    (α : ℝ) (τMix : ℕ)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ}
    (ho_meas : ∀ (i : Fin N) (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (θStar : E) (k : ℕ) (S : Finset (Fin N))
    (hact : ∀ ω, dasaIndicator hN (dasaThreshold α N)
      (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1)
    (hS : ∀ ω, dasaActiveSet N
      (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = S)
    (hτS : ∀ i ∈ S, τ i k = 0) :
    IsQuorumAdaptedAtMix hN g α τMix o ℱ τ θ₀ θStar k := by
  intro i
  by_cases hi : i ∈ S
  · have hanc : ∀ ω, dasaMixAnchor
        (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k =
        (k : ℤ) - (τMix : ℤ) := by
      intro ω
      rw [dasaMixAnchor_def, dasaHatDelay_def, hS ω]
      have hsup : S.sup (fun j ↦ τ j k) = 0 := by
        apply le_antisymm
        · exact Finset.sup_le fun j hj ↦ by rw [hτS j hj]
        · exact Nat.zero_le _
      rw [hsup]
      ring
    have heq : (fun ω ↦
        if dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 ∧
          i ∈ dasaActiveSet N
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) then
          -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
            (dasaMixAnchor (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k) -
            θStar)
        else 0) =
        fun ω ↦ -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
          ((k : ℤ) - (τMix : ℤ)) - θStar) := by
      ext ω
      rw [hact ω, hS ω, hanc ω]
      simp [hi]
    rw [heq]
    have hm := (dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
      ((k : ℤ) - (τMix : ℤ))).sub (stronglyMeasurable_const (b := θStar))
    have hτi : τ i k = 0 := hτS i hi
    have hidx : ((k : ℤ) - (τMix : ℤ)).toNat ≤
        ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)).toNat := by omega
    exact (hm.mono ((jointFiltration ℱ).mono hidx)).neg
  · have heq : (fun ω ↦
        if dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 ∧
          i ∈ dasaActiveSet N
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) then
          -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
            (dasaMixAnchor (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k) -
            θStar)
        else 0) = fun _ ↦ (0 : E) := by
      ext ω
      rw [hact ω, hS ω]
      simp [hi]
    rw [heq]
    exact stronglyMeasurable_const

/-- Weighted active-quorum conditioning hypothesis at step $k$ (Erratum 2,
`arXiv:2403.17247v1`, Lemma 5 `\label{lemma:psik}`, lines 666–688): for each agent
$i \in \mathrm{Fin}\,N$, the weight-scaled active-quorum mixing anchor
$w(\omega) \mathbf{1}_{\{\mathcal{X}_k = 1 \wedge i \in \mathcal{I}_k\}}
(-(\boldsymbol{\theta}_{t_{\mathrm{mix}}^{(k)}} - \boldsymbol{\theta}^*))$
is strongly measurable with respect to $\mathcal{G}_{(k - \tau_{i,k} - \tau_{\mathrm{mix}})_+}$. -/
@[expose] def IsQuorumAdaptedAtMixWeighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ) (τMix : ℕ)
    (o : Fin N → ℤ → Ω → 𝒪) (ℱ : Fin N → Filtration ℕ mΩ)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E) (θStar : E) (k : ℕ) (w : Ω → ℝ) : Prop :=
  ∀ i : Fin N,
    StronglyMeasurable[jointFiltration ℱ (((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)).toNat)]
      (fun ω ↦
        if dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 ∧
          i ∈ dasaActiveSet N
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) then
          w ω • -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
            (dasaMixAnchor (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k) -
            θStar)
        else 0)

/-- Whenever the active quorum $\mathcal{I}_k(\omega) = S$ is deterministic with zero delay
$\tau_{i,k} = 0$ for all $i \in S$ and the weight $w$ is measurable with respect to
$\mathcal{G}_{(k - \tau_{\mathrm{mix}})_+}$ (in particular when $w$ is constant, e.g. on
deterministic update schedules), `IsQuorumAdaptedAtMixWeighted` holds automatically. -/
lemma isQuorumAdaptedAtMixWeighted_of_zero_delay_quorum {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} (hg_meas : Measurable (Function.uncurry g))
    (α : ℝ) (τMix : ℕ)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ}
    (ho_meas : ∀ (i : Fin N) (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (θStar : E) (k : ℕ) (w : Ω → ℝ)
    (hw_meas : Measurable[jointFiltration ℱ (((k : ℤ) - (τMix : ℤ)).toNat)] w)
    (S : Finset (Fin N))
    (hact : ∀ ω, dasaIndicator hN (dasaThreshold α N)
      (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1)
    (hS : ∀ ω, dasaActiveSet N
      (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = S)
    (hτS : ∀ i ∈ S, τ i k = 0) :
    IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k w := by
  intro i
  by_cases hi : i ∈ S
  · have hanc : ∀ ω, dasaMixAnchor
        (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k =
        (k : ℤ) - (τMix : ℤ) := by
      intro ω
      rw [dasaMixAnchor_def, dasaHatDelay_def, hS ω]
      have hsup : S.sup (fun j ↦ τ j k) = 0 := by
        apply le_antisymm
        · exact Finset.sup_le fun j hj ↦ by rw [hτS j hj]
        · exact Nat.zero_le _
      rw [hsup]
      ring
    have heq : (fun ω ↦
        if dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 ∧
          i ∈ dasaActiveSet N
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) then
          w ω • -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
            (dasaMixAnchor (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k) -
            θStar)
        else 0) =
        fun ω ↦ w ω • -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
          ((k : ℤ) - (τMix : ℤ)) - θStar) := by
      ext ω
      rw [hact ω, hS ω, hanc ω]
      simp [hi]
    rw [heq]
    have hm := (dasaIterate_int_stronglyMeasurable hN hg_meas α o ℱ ho_meas τ θ₀ hθ0_meas
      ((k : ℤ) - (τMix : ℤ))).sub (stronglyMeasurable_const (b := θStar))
    have hτi : τ i k = 0 := hτS i hi
    have hidx : ((k : ℤ) - (τMix : ℤ)).toNat ≤
        ((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)).toNat := by omega
    have hsm : StronglyMeasurable[jointFiltration ℱ (((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)).toNat)]
        (fun ω ↦ -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
          ((k : ℤ) - (τMix : ℤ)) - θStar)) :=
      (hm.mono ((jointFiltration ℱ).mono hidx)).neg
    have hwm : StronglyMeasurable[jointFiltration ℱ (((k : ℤ) - (τ i k : ℤ) - (τMix : ℤ)).toNat)]
        w :=
      hw_meas.stronglyMeasurable.mono ((jointFiltration ℱ).mono hidx)
    exact hwm.smul hsm
  · have heq : (fun ω ↦
        if dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 ∧
          i ∈ dasaActiveSet N
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) then
          w ω • -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
            (dasaMixAnchor (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k) -
            θStar)
        else 0) = fun _ ↦ (0 : E) := by
      ext ω
      rw [hact ω, hS ω]
      simp [hi]
    rw [heq]
    exact stronglyMeasurable_const

end Papers.arxiv_2403_17247
