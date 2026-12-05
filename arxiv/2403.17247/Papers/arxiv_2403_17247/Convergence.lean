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
public import Papers.arxiv_2403_17247.UpdateCount
public import Papers.arxiv_2403_17247.MarkovProperties
public import Papers.arxiv_2403_17247.MomentBounds
public import Papers.arxiv_2403_17247.BiasBoundSteps
public import Papers.arxiv_2403_17247.BiasBound

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# One-Step Contraction, Finite-Time Convergence, and Linear Speedup for `DASA`

Formalizes the one-step mean-square contraction (`\label{eq:outRecursion}` and
`\label{eq:outOneStep}`), Theorem 1 (`\label{th:main}`), and the $N$-fold linear speedup
bound (eq. 359) of Dal Fabbro et al. (`arXiv:2403.17247v1`), chaining Lemmas 1–5
(`dasa_update_count_ge`, `bound_vk_sq_general_weighted`, `bounds_grouped_weighted`, and
`bound_psi_k_weighted`) via pathwise potential telescoping $V_k(\omega) = r^{T - u_k(\omega)}
\delta_k(\omega)^2$ directly under standard Lean axioms, without any maximum-delay $\tau_{\max}$
or deterministic-schedule assumptions.

## Main declarations

* `Papers.«arxiv-2403.17247».one_step_error_identity`,
  `Papers.«arxiv-2403.17247».one_step_error_mono_bound`,
  `Papers.«arxiv-2403.17247».one_step_error_inactive`: exact one-step error decomposition on
  update steps ($\mathcal{X}_k = 1$) and stagnation identity on skipped steps ($\mathcal{X}_k = 0$).
* `Papers.«arxiv-2403.17247».one_step_expected_contraction_weighted`,
  `Papers.«arxiv-2403.17247».one_step_expected_contraction`: weighted and unweighted one-step
  contraction (`\label{eq:outOneStep}`).
* `Papers.«arxiv-2403.17247».dasa_unroll_horizon`,
  `Papers.«arxiv-2403.17247».dasa_unroll_horizon_from`,
  `Papers.«arxiv-2403.17247».dasa_convergence`: Theorem 1 (`\label{th:main}`), finite-time
  mean-square exponential convergence rate $\exp(-\frac{\alpha\mu T}{8(\tau_{\mathrm{avg}} + 1)})$
  independent of $\tau_{\max}$ and valid for arbitrary random update schedules.
* `Papers.«arxiv-2403.17247».dasa_linear_speedup`: $N$-fold linear speedup corollary (eq. 359)
  under $\alpha = \frac{8(\tau_{\mathrm{avg}} + 1)\log(NT)}{\mu T}$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2403_17247

/-! ### One-Step Error Recursion (`\label{eq:outRecursion}`) -/

/-- Exact one-step squared tracking error identity (`\label{eq:outRecursion}`, eq. 10):
$\delta_{k+1}^2 = \delta_k^2 + 2\alpha\langle \bar{\mathbf{g}}(\boldsymbol{\theta}_k),
\boldsymbol{\theta}_k - \boldsymbol{\theta}^* \rangle + 2\alpha\psi_k +
\alpha^2\|\mathbf{v}_k\|^2$. -/
lemma one_step_error_identity {E 𝒪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ θStar : E) (k : ℕ) :
    iterError (dasaIterate hN g α o τ θ₀) θStar (k + 1 : ℕ) ^ 2 =
      iterError (dasaIterate hN g α o τ θ₀) θStar k ^ 2 +
        2 * α * ⟪gbar (dasaIterate hN g α o τ θ₀ k),
          dasaIterate hN g α o τ θ₀ k - θStar⟫_ℝ +
        2 * α * dasaBiasInner hN g gbar α (dasaIterate hN g α o τ θ₀) o τ θStar k +
        α ^ 2 * ‖dasaDirection hN g α (dasaIterate hN g α o τ θ₀) o τ k‖ ^ 2 := by
  set θ := dasaIterate hN g α o τ θ₀
  set v := dasaDirection hN g α θ o τ k
  rw [iterError_def, iterError_def, dasaBiasInner_def]
  dsimp only [θ]
  rw [dasaIterate_succ]
  have hdiff : dasaIterate hN g α o τ θ₀ k + α • v - θStar =
      (dasaIterate hN g α o τ θ₀ k - θStar) + α • v := by abel
  rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  have hsplit_inner :
      ⟪dasaIterate hN g α o τ θ₀ k - θStar, v⟫_ℝ =
        ⟪gbar (dasaIterate hN g α o τ θ₀ k), dasaIterate hN g α o τ θ₀ k - θStar⟫_ℝ +
          ⟪v - gbar (dasaIterate hN g α o τ θ₀ k), dasaIterate hN g α o τ θ₀ k - θStar⟫_ℝ := by
    rw [real_inner_comm, ← inner_add_left]
    congr 1
    abel
  rw [hsplit_inner]
  ring

/-- Strong-monotone one-step error bound (`\label{eq:outRecursion}`, eq. 10 inequality):
$\delta_{k+1}^2 \le (1 - 2\alpha\mu)\delta_k^2 + 2\alpha\psi_k + \alpha^2\|\mathbf{v}_k\|^2$. -/
lemma one_step_error_mono_bound {E 𝒪 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) {α μ : ℝ} (hα : 0 ≤ α)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ θStar : E)
    (hmono : IsStrongMonotoneDrift gbar θStar μ) (k : ℕ) :
    iterError (dasaIterate hN g α o τ θ₀) θStar (k + 1 : ℕ) ^ 2 ≤
      (1 - 2 * α * μ) * iterError (dasaIterate hN g α o τ θ₀) θStar k ^ 2 +
        2 * α * dasaBiasInner hN g gbar α (dasaIterate hN g α o τ θ₀) o τ θStar k +
        α ^ 2 * ‖dasaDirection hN g α (dasaIterate hN g α o τ θ₀) o τ k‖ ^ 2 := by
  rw [one_step_error_identity hN g gbar α o τ θ₀ θStar k, iterError_def]
  have h1 := hmono.mono (dasaIterate hN g α o τ θ₀ k)
  rw [hmono.root, sub_zero, real_inner_comm] at h1
  have h2 : 2 * α * ⟪gbar (dasaIterate hN g α o τ θ₀ k),
      dasaIterate hN g α o τ θ₀ k - θStar⟫_ℝ ≤
      2 * α * (-μ * ‖dasaIterate hN g α o τ θ₀ k - θStar‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- On skipped iterations ($\mathcal{X}_k = 0$), the iterate is unchanged:
$\delta_{k+1}^2 = \delta_k^2$. -/
lemma one_step_error_inactive {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ θStar : E) (k : ℕ)
    (hinact : dasaIndicator hN (dasaThreshold α N)
      (stalenessVec (dasaIterate hN g α o τ θ₀) τ k) = 0) :
    iterError (dasaIterate hN g α o τ θ₀) θStar (k + 1 : ℕ) ^ 2 =
      iterError (dasaIterate hN g α o τ θ₀) θStar k ^ 2 := by
  rw [iterError_def, iterError_def, dasaIterate_succ,
    dasaDirection_of_indicator_eq_zero hN g α _ o τ k hinact]
  simp

/-! ### Weighted & Unweighted One-Step Contraction (`\label{eq:outOneStep}`, eq. 11) -/

/-- Weighted active-step one-step mean-square contraction (`\label{eq:outOneStep}`, eq. 11):
for any step $k \in \mathbb{N}$ and any $\mathcal{G}_k$-measurable weight $w : \Omega \to [0, 1]$,
$\mathbb{E}[w \mathbf{1}_{\{\mathcal{X}_k = 1\}} (\delta_{k+1}^2 - \exp(-\alpha\mu)\delta_k^2)]
\le 1151 \alpha^2 \tau_{\mathrm{mix}} D_{\mathrm{gen}}
\mathbb{E}[w \mathbf{1}_{\{\mathcal{X}_k = 1\}}]$. -/
theorem one_step_expected_contraction_weighted {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (θStar : E)
    {L σ α μ : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hmono : IsStrongMonotoneDrift gbar θStar μ)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hαN : α * (N : ℝ) ≤ 1) (hτ : 1 ≤ τMix)
    (hα_step : 960 * α * (τMix : ℝ) * L ^ 2 ≤ μ)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (k : ℕ)
    (w : Ω → ℝ) (hw_meas : Measurable[jointFiltration ℱ k] w)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_le : ∀ ω, w ω ≤ 1)
    (hquorum_meas : IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k w) :
    let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
    let wAct : Ω → ℝ := fun ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then w ω else 0
    ∫ ω, wAct ω * (iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
      Real.exp (-α * μ) * iterError (θ ω) θStar k ^ 2) ∂P ≤
      1151 * α ^ 2 * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, wAct ω ∂P) := by
  intro θ wAct
  have hτ_ge1 : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτ
  have hD_nonneg : 0 ≤ dasaNoiseConstantGeneral L σ α N :=
    dasaNoiseConstantGeneral_nonneg L σ α N
  have ho_meas := ho_jointFiltration_measurable hobs
  obtain ⟨hact_set, _⟩ :=
    activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
  have hwAct_meas : Measurable[jointFiltration ℱ k] wAct :=
    Measurable.ite hact_set hw_meas measurable_const
  have hwAct_nonneg : ∀ ω, 0 ≤ wAct ω := fun ω ↦ by
    dsimp [wAct]; split_ifs
    · exact hw_nonneg ω
    · exact le_rfl
  have hwAct_le : ∀ ω, wAct ω ≤ 1 := fun ω ↦ by
    dsimp [wAct]; split_ifs
    · exact hw_le ω
    · exact zero_le_one
  have hwAct_meas_mΩ : Measurable wAct := hwAct_meas.mono ((jointFiltration ℱ).le k) le_rfl
  have hwAct_aem : AEStronglyMeasurable wAct P := hwAct_meas_mΩ.aestronglyMeasurable
  have hwAct_bdd : ∀ᵐ ω ∂P, ‖wAct ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hwAct_nonneg ω)]; exact hwAct_le ω
  have hwAct_int_nn : 0 ≤ ∫ ω, wAct ω ∂P := integral_nonneg hwAct_nonneg
  have hquorum_act : IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k wAct := by
    intro i
    have heq : (fun ω ↦
        if dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 ∧
          i ∈ dasaActiveSet N
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) then
          wAct ω • -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
            (dasaMixAnchor (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k) -
            θStar)
        else 0) =
        fun ω ↦
          if dasaIndicator hN (dasaThreshold α N)
              (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 ∧
            i ∈ dasaActiveSet N
              (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) then
            w ω • -(dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)
              (dasaMixAnchor (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ τMix k) -
              θStar)
          else 0 := by
      ext ω; dsimp [wAct, θ]; split_ifs with h1 h2
      · rfl
      · exact False.elim (h2 h1.1)
      · rfl
    rw [heq]
    exact hquorum_meas i
  have hvk_sq := bound_vk_sq_general_weighted P hN hg hg_meas hobs hroot_norm hα₀
    τ θ₀ hθ0_meas hinit_norm k wAct hwAct_meas hwAct_nonneg hwAct_le
  have hpsik_bound := bound_psi_k_weighted P hN g gbar θStar hg hg_meas hlip_gbar hmono.root
    hroot_norm hL_ge1 hσ_ge1 hα₀ hαN hτ hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
    wAct hwAct_meas hwAct_nonneg hwAct_le hquorum_act
  have hint_next : Integrable (fun ω ↦ iterError (θ ω) θStar (k + 1 : ℕ) ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k + 1 : ℕ) : ℤ)
  have hint_curr : Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  have hint_psi : Integrable (fun ω ↦ dasaActiveBiasInner hN g gbar α
      (θ ω) (fun i j ↦ o i j ω) τ θStar k) P :=
    integrable_dasaActiveBiasInner P hN hg hg_meas hlip_gbar hmono.root hroot_norm hα₀
      o ℱ ho_meas τ θ₀ hθ0_meas hinit_norm k
  have hint_v : Integrable (fun ω ↦ ‖dasaDirection hN g α
      (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2) P :=
    integrable_dasaDirection_sq (P := P) hN hg hg_meas hα₀ o ℱ ho_meas τ θ₀ θStar
      hθ0_meas hroot_norm hinit_norm k
  have hpt : ∀ ω,
      wAct ω * (iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
        Real.exp (-α * μ) * iterError (θ ω) θStar k ^ 2) ≤
      (1 - 2 * α * μ - Real.exp (-α * μ)) * (wAct ω * iterError (θ ω) θStar k ^ 2) +
        2 * α * (wAct ω * dasaActiveBiasInner hN g gbar α
          (θ ω) (fun i j ↦ o i j ω) τ θStar k) +
        α ^ 2 * (wAct ω * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2) := by
    intro ω
    by_cases hact : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1
    · have h1 := one_step_error_mono_bound hN g gbar (le_of_lt hα₀)
        (fun i j ↦ o i j ω) τ (θ₀ ω) θStar hmono k
      rw [dasaActiveBiasInner_def, ite_eq_left hact]
      have hmul := mul_le_mul_of_nonneg_left (show iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
        Real.exp (-α * μ) * iterError (θ ω) θStar k ^ 2 ≤
        (1 - 2 * α * μ - Real.exp (-α * μ)) * iterError (θ ω) θStar k ^ 2 +
          2 * α * dasaBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k +
          α ^ 2 * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2 by linarith)
        (hwAct_nonneg ω)
      linarith [show wAct ω * ((1 - 2 * α * μ - Real.exp (-α * μ)) * iterError (θ ω) θStar k ^ 2 +
          2 * α * dasaBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k +
          α ^ 2 * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2) =
        (1 - 2 * α * μ - Real.exp (-α * μ)) * (wAct ω * iterError (θ ω) θStar k ^ 2) +
          2 * α * (wAct ω * dasaBiasInner hN g gbar α (θ ω) (fun i j ↦ o i j ω) τ θStar k) +
          α ^ 2 * (wAct ω * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2) by ring]
    · have hw0 : wAct ω = 0 := ite_eq_right hact
      simp [hw0]
  have hrhs_int : Integrable (fun ω ↦
      (1 - 2 * α * μ - Real.exp (-α * μ)) * (wAct ω * iterError (θ ω) θStar k ^ 2) +
        2 * α * (wAct ω * dasaActiveBiasInner hN g gbar α
          (θ ω) (fun i j ↦ o i j ω) τ θStar k) +
        α ^ 2 * (wAct ω * ‖dasaDirection hN g α (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2)) P :=
    (((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add
      ((hint_psi.bdd_mul hwAct_aem hwAct_bdd).const_mul _)).add
      ((hint_v.bdd_mul hwAct_aem hwAct_bdd).const_mul _)
  have hint_step : ∫ ω, wAct ω * (iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
      Real.exp (-α * μ) * iterError (θ ω) θStar k ^ 2) ∂P ≤
      (1 - 2 * α * μ - Real.exp (-α * μ) +
        938 * α ^ 2 * (τMix : ℝ) * L ^ 2 + 12 * α ^ 2 * L ^ 2) *
        (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
        (1150 * α ^ 2 * (τMix : ℝ) + α ^ 2) *
          dasaNoiseConstantGeneral L σ α N * (∫ ω, wAct ω ∂P) := by
    calc
      _ ≤ ∫ ω, ((1 - 2 * α * μ - Real.exp (-α * μ)) * (wAct ω * iterError (θ ω) θStar k ^ 2) +
            2 * α * (wAct ω * dasaActiveBiasInner hN g gbar α
              (θ ω) (fun i j ↦ o i j ω) τ θStar k) +
            α ^ 2 * (wAct ω * ‖dasaDirection hN g α
              (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2)) ∂P :=
          integral_mono ((hint_next.sub (hint_curr.const_mul _)).bdd_mul hwAct_aem hwAct_bdd)
            hrhs_int hpt
      _ = (1 - 2 * α * μ - Real.exp (-α * μ)) *
            (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            2 * α * (∫ ω, wAct ω * dasaActiveBiasInner hN g gbar α
              (θ ω) (fun i j ↦ o i j ω) τ θStar k ∂P) +
            α ^ 2 * (∫ ω, wAct ω * ‖dasaDirection hN g α
              (θ ω) (fun i j ↦ o i j ω) τ k‖ ^ 2 ∂P) := by
          have h12 : Integrable (fun ω ↦
              (1 - 2 * α * μ - Real.exp (-α * μ)) * (wAct ω * iterError (θ ω) θStar k ^ 2) +
                2 * α * (wAct ω * dasaActiveBiasInner hN g gbar α
                  (θ ω) (fun i j ↦ o i j ω) τ θStar k)) P :=
            ((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _).add
              ((hint_psi.bdd_mul hwAct_aem hwAct_bdd).const_mul _)
          rw [integral_add h12 ((hint_v.bdd_mul hwAct_aem hwAct_bdd).const_mul _),
            integral_add ((hint_curr.bdd_mul hwAct_aem hwAct_bdd).const_mul _)
              ((hint_psi.bdd_mul hwAct_aem hwAct_bdd).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ (1 - 2 * α * μ - Real.exp (-α * μ)) *
            (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
            2 * α * (469 * α * (τMix : ℝ) * L ^ 2 *
              (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
              575 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, wAct ω ∂P)) +
            α ^ 2 * (12 * L ^ 2 * (∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P) +
              dasaNoiseConstantGeneral L σ α N * (∫ ω, wAct ω ∂P)) := by gcongr
      _ = _ := by ring
  have herr_nonneg : 0 ≤ ∫ ω, wAct ω * iterError (θ ω) θStar k ^ 2 ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (hwAct_nonneg ω) (sq_nonneg _)
  have hcoeff_le : 1 - 2 * α * μ - Real.exp (-α * μ) +
      938 * α ^ 2 * (τMix : ℝ) * L ^ 2 + 12 * α ^ 2 * L ^ 2 ≤ 0 := by
    have h1 : 12 * α ^ 2 * L ^ 2 ≤ 12 * α ^ 2 * (τMix : ℝ) * L ^ 2 := by
      calc
        12 * α ^ 2 * L ^ 2 = (12 * α ^ 2 * L ^ 2) * 1 := by ring
        _ ≤ (12 * α ^ 2 * L ^ 2) * (τMix : ℝ) :=
            mul_le_mul_of_nonneg_left hτ_ge1 (by positivity)
        _ = 12 * α ^ 2 * (τMix : ℝ) * L ^ 2 := by ring
    have h2 : 950 * α ^ 2 * (τMix : ℝ) * L ^ 2 ≤ α * μ := by
      have : 950 * α * (τMix : ℝ) * L ^ 2 ≤ μ := by nlinarith [sq_nonneg α, sq_nonneg L]
      nlinarith
    have hexp : 1 - α * μ ≤ Real.exp (-α * μ) := by
      have h := Real.add_one_le_exp (-α * μ)
      linarith
    linarith
  have hnoise_le : (1150 * α ^ 2 * (τMix : ℝ) + α ^ 2) *
      dasaNoiseConstantGeneral L σ α N * (∫ ω, wAct ω ∂P) ≤
      1151 * α ^ 2 * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N * (∫ ω, wAct ω ∂P) := by
    have ha2 : α ^ 2 ≤ α ^ 2 * (τMix : ℝ) := by
      calc
        α ^ 2 = α ^ 2 * 1 := by ring
        _ ≤ α ^ 2 * (τMix : ℝ) := mul_le_mul_of_nonneg_left hτ_ge1 (sq_nonneg α)
    have hsum : 1150 * α ^ 2 * (τMix : ℝ) + α ^ 2 ≤ 1151 * α ^ 2 * (τMix : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hD_nonneg) hwAct_int_nn
  have h1 := mul_nonpos_of_nonpos_of_nonneg hcoeff_le herr_nonneg
  linarith

/-- One-step mean-square contraction (`\label{eq:outOneStep}`, eq. 11): on any active update
step ($\mathcal{X}_k(\omega) = 1$ a.s., $k \in \mathbb{N}$) with $960 \alpha \tau_{\mathrm{mix}} L^2
\le \mu$, $\mathbb{E}[\delta_{k+1}^2] \le \exp(-\alpha\mu)\mathbb{E}[\delta_k^2] + 1151 \alpha^2
\tau_{\mathrm{mix}} D_{\mathrm{gen}}$. -/
theorem one_step_expected_contraction {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (θStar : E)
    {L σ α μ : ℝ} {τMix : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hmono : IsStrongMonotoneDrift gbar θStar μ)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hαN : α * (N : ℝ) ≤ 1) (hτ : 1 ≤ τMix)
    (hα_step : 960 * α * (τMix : ℝ) * L ^ 2 ≤ μ)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (k : ℕ)
    (hquorum_meas : IsQuorumAdaptedAtMix hN g α τMix o ℱ τ θ₀ θStar k)
    (hact_ae : ∀ᵐ ω ∂P, dasaIndicator hN (dasaThreshold α N)
      (stalenessVec (fun j ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) j) τ k) = 1) :
    ∫ ω, iterError
      (fun j ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) j) θStar (k + 1 : ℕ) ^ 2 ∂P ≤
      Real.exp (-α * μ) * (∫ ω, iterError
        (fun j ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) j) θStar k ^ 2 ∂P) +
        1151 * α ^ 2 * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by
  have hw := one_step_expected_contraction_weighted P hN g gbar θStar hg hg_meas hlip_gbar hmono
    hroot_norm hL_ge1 hσ_ge1 hα₀ hαN hτ hα_step hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm k
    (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    (fun j ↦ by have hj := hquorum_meas j; simpa only [one_smul] using hj)
  have ho_meas := ho_jointFiltration_measurable hobs
  have hint_next : Integrable (fun ω ↦ iterError
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar (k + 1 : ℕ) ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm ((k + 1 : ℕ) : ℤ)
  have hint_curr : Integrable (fun ω ↦ iterError
      (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2) P := by
    simp_rw [iterError_def]
    exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
      τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
  have heq_lhs : (fun ω ↦ (if dasaIndicator hN (dasaThreshold α N)
      (stalenessVec (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ k) = 1 then
      (1 : ℝ) else 0) *
      (iterError (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar (k + 1 : ℕ) ^ 2 -
        Real.exp (-α * μ) * iterError
          (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2)) =ᵐ[P]
      fun ω ↦ iterError
        (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar (k + 1 : ℕ) ^ 2 -
        Real.exp (-α * μ) * iterError
          (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) θStar k ^ 2 := by
    filter_upwards [hact_ae] with ω hω
    simp [hω]
  have heq_rhs : (fun ω ↦ if dasaIndicator hN (dasaThreshold α N)
      (stalenessVec (dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)) τ k) = 1 then
      (1 : ℝ) else 0) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hact_ae] with ω hω
    simp [hω]
  dsimp at hw
  push_cast at heq_lhs hint_next
  rw [integral_congr_ae heq_lhs, integral_congr_ae heq_rhs,
    integral_sub hint_next (hint_curr.const_mul _), integral_const_mul] at hw
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hw
  push_cast
  linarith

/-! ### Pathwise Potential Telescoping and Theorem 1 (`\label{th:main}`) -/

/-- Cumulative active-update count $u_k(\omega) = |\{j < k : \mathcal{X}_j(\omega) = 1\}|$ up to
iteration $k$. -/
@[expose] noncomputable def dasaCumUpdates {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (k : ℕ) : ℕ :=
  (dasaUpdateSteps hN g α o τ θ₀ k).card

lemma dasaCumUpdates_def {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (k : ℕ) :
    dasaCumUpdates hN g α o τ θ₀ k = (dasaUpdateSteps hN g α o τ θ₀ k).card := by
  unfold dasaCumUpdates; rfl

/-- Capped potential-unrolling weight
$\exp(-\alpha\mu(U_{\min} - 1 - \min(u_k(\omega), U_{\min} - 1)))$
for target count $U_{\min} \ge 1$ (and $1$ when $U_{\min} = 0$). -/
@[expose] noncomputable def dasaPotentialWeight {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α μ : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (Umin k : ℕ) : ℝ :=
  if dasaCumUpdates hN g α o τ θ₀ k < Umin then
    Real.exp (-α * μ) ^ (Umin - 1 - dasaCumUpdates hN g α o τ θ₀ k)
  else 1

lemma dasaPotentialWeight_def {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α μ : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (Umin k : ℕ) :
    dasaPotentialWeight hN g α μ o τ θ₀ Umin k =
      if dasaCumUpdates hN g α o τ θ₀ k < Umin then
        Real.exp (-α * μ) ^ (Umin - 1 - dasaCumUpdates hN g α o τ θ₀ k)
      else 1 := by
  unfold dasaPotentialWeight; rfl

private lemma dasaCumUpdates_zero {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) :
    dasaCumUpdates hN g α o τ θ₀ 0 = 0 := by
  dsimp [dasaCumUpdates]
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x)

private lemma dasaCumUpdates_succ {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (k : ℕ) :
    dasaCumUpdates hN g α o τ θ₀ (k + 1) =
      if dasaIndicator hN (dasaThreshold α N)
          (stalenessVec (dasaIterate hN g α o τ θ₀) τ k) = 1 then
        dasaCumUpdates hN g α o τ θ₀ k + 1
      else dasaCumUpdates hN g α o τ θ₀ k := by
  have hbij : ∀ m : ℕ, dasaCumUpdates hN g α o τ θ₀ m =
      ((Finset.range m).filter (fun j ↦ dasaIndicator hN (dasaThreshold α N)
        (stalenessVec (dasaIterate hN g α o τ θ₀) τ j) = 1)).card := by
    intro m
    dsimp [dasaCumUpdates]
    refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
    · intro a ha
      rw [mem_dasaUpdateSteps] at ha
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨a.2, ha⟩
    · intro a₁ _ a₂ _ h; exact Fin.ext h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
      rw [mem_dasaUpdateSteps]
      exact hj.2
  rw [hbij (k + 1), hbij k, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_of_notMem (by simp)
  · rfl

private lemma sum_dasaPotentialWeight_eq {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α μ : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (Umin m : ℕ) :
    ∑ k ∈ Finset.range m,
      (if dasaIndicator hN (dasaThreshold α N)
          (stalenessVec (dasaIterate hN g α o τ θ₀) τ k) = 1 then
        dasaPotentialWeight hN g α μ o τ θ₀ Umin k
      else 0) =
    (∑ j ∈ Finset.range (min (dasaCumUpdates hN g α o τ θ₀ m) Umin),
      Real.exp (-α * μ) ^ (Umin - 1 - j)) +
      ((dasaCumUpdates hN g α o τ θ₀ m - Umin : ℕ) : ℝ) := by
  induction m with
  | zero => simp [dasaCumUpdates_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, dasaCumUpdates_succ]
    set u := dasaCumUpdates hN g α o τ θ₀ m
    split_ifs with hact
    · by_cases hlt : u < Umin
      · have hmin1 : min u Umin = u := Nat.min_eq_left (le_of_lt hlt)
        have hmin2 : min (u + 1) Umin = u + 1 := Nat.min_eq_left (by omega)
        have hsub1 : u - Umin = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
        have hsub2 : u + 1 - Umin = 0 := Nat.sub_eq_zero_of_le (by omega)
        dsimp [dasaPotentialWeight]
        rw [ite_eq_left hlt, hmin1, hmin2, hsub1, hsub2, Finset.sum_range_succ]
        simp only [Nat.cast_zero, add_zero]
        ring
      · have hmin1 : min u Umin = Umin := Nat.min_eq_right (by omega)
        have hmin2 : min (u + 1) Umin = Umin := Nat.min_eq_right (by omega)
        have hsub : u + 1 - Umin = (u - Umin) + 1 := by omega
        dsimp [dasaPotentialWeight]
        rw [ite_eq_right hlt, hmin1, hmin2, hsub, Nat.cast_add, Nat.cast_one]
        ring
    · simp

private lemma measurable_dasaPotentialWeight {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 1 ≤ N) {g : E → 𝒪 → E} (hg_meas : Measurable (Function.uncurry g))
    (α μ : ℝ) {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ}
    (ho_meas : ∀ (i : Fin N) (t : ℤ), Measurable[jointFiltration ℱ t.toNat] (o i t))
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀) (Umin k : ℕ) :
    Measurable[jointFiltration ℱ k]
      (fun ω ↦ dasaPotentialWeight hN g α μ (fun i t ↦ o i t ω) τ (θ₀ ω) Umin k) := by
  have hu_meas : Measurable[jointFiltration ℱ k]
      (fun ω ↦ dasaCumUpdates hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) k) := by
    induction k with
    | zero =>
      simp only [dasaCumUpdates_zero]
      exact measurable_const
    | succ k ih =>
      obtain ⟨hact_k, _⟩ :=
        activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
      have ih_succ : Measurable[jointFiltration ℱ (k + 1)]
          (fun ω ↦ dasaCumUpdates hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) k) :=
        ih.mono ((jointFiltration ℱ).mono (Nat.le_succ k)) le_rfl
      have hact_succ : MeasurableSet[jointFiltration ℱ (k + 1)]
          {ω | dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1} :=
        (jointFiltration ℱ).mono (Nat.le_succ k) _ hact_k
      have heq : (fun ω ↦ dasaCumUpdates hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) (k + 1)) =
          fun ω ↦ if dasaIndicator hN (dasaThreshold α N)
              (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ k) = 1 then
            dasaCumUpdates hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) k + 1
          else dasaCumUpdates hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) k := by
        ext ω; exact dasaCumUpdates_succ hN g α (fun i t ↦ o i t ω) τ (θ₀ ω) k
      rw [heq]
      exact Measurable.ite hact_succ (ih_succ.add measurable_const) ih_succ
  have hfn : Measurable (fun n : ℕ ↦
      if n < Umin then Real.exp (-α * μ) ^ (Umin - 1 - n) else 1) :=
    measurable_of_countable _
  exact hfn.comp hu_meas

/-- Elementary exponential upper bound $\exp(-x) \le 1 - x / 2$ for $0 \le x \le 1$. -/
lemma exp_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have hpos : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hsq : (1 + x / 2) ^ 2 ≤ Real.exp x := by
    have he : Real.exp (x / 2) ^ 2 = Real.exp x := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    calc
      (1 + x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (by linarith), abs_of_pos hpos]; exact h1)
      _ = Real.exp x := he
  have hmul : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hprod : Real.exp (-x) * (1 + x / 2) ^ 2 ≤ 1 := by
    calc
      Real.exp (-x) * (1 + x / 2) ^ 2 ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left hsq (le_of_lt (Real.exp_pos _))
      _ = 1 := hmul
  have h2 : (1 - x / 2) * (1 + x / 2) ^ 2 = 1 + x / 2 - x ^ 2 / 4 - x ^ 3 / 8 := by ring
  have h3 : 1 ≤ (1 + x / 2) ^ 2 := by nlinarith
  nlinarith [sq_nonneg x, Real.exp_pos (-x)]

/-- Unrolling the two-regime step recursion across horizon $T$: if $E_{k+1} \le r E_k + \gamma$
at each active update step and $E_{k+1} \le E_k$ at all other steps ($0 < r < 1$), then
$E_T \le r^u E_0 + \frac{\gamma}{1 - r}$. -/
theorem dasa_unroll_horizon (E : ℕ → ℝ) (upd : ℕ → Prop) [DecidablePred upd]
    {r γ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hγ : 0 ≤ γ)
    (T : ℕ)
    (hstep : ∀ k < T, if upd k then E (k + 1) ≤ r * E k + γ else E (k + 1) ≤ E k) :
    E T ≤ r ^ ((Finset.range T).filter upd).card * E 0 + γ / (1 - r) := by
  induction T with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero, one_mul]
    have : 0 ≤ γ / (1 - r) := div_nonneg hγ (by linarith)
    linarith
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hk := hstep k (Nat.lt_succ_self k)
    have ih' := ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    by_cases hupd : upd k
    · rw [ite_eq_left hupd] at hk
      rw [ite_eq_left hupd, Finset.card_insert_of_notMem (by simp)]
      have hmul : r * E k + γ ≤
          r * (r ^ ((Finset.range k).filter upd).card * E 0 + γ / (1 - r)) + γ := by
        nlinarith
      have hgeom : r * (γ / (1 - r)) + γ = γ / (1 - r) := by
        have hne : 1 - r ≠ 0 := by linarith
        field_simp; ring
      calc
        E (k + 1) ≤ r * E k + γ := hk
        _ ≤ r * (r ^ ((Finset.range k).filter upd).card * E 0 + γ / (1 - r)) + γ := hmul
        _ = r ^ (((Finset.range k).filter upd).card + 1) * E 0 +
              (r * (γ / (1 - r)) + γ) := by rw [pow_succ']; ring
        _ = r ^ (((Finset.range k).filter upd).card + 1) * E 0 + γ / (1 - r) := by rw [hgeom]
    · rw [ite_eq_right hupd] at hk
      rw [ite_eq_right hupd]
      exact le_trans hk ih'

/-- Tail-window unrolling of the two-regime step recursion on $[k_0, T)$: if $E_{k+1} \le r E_k +
\gamma$ on active steps $k \in [k_0, T)$ and $E_{k+1} \le E_k$ on skipped steps, then
$E_T \le r^{|\{k \in [k_0, T) : \mathrm{upd}(k)\}|} E_{k_0} + \frac{\gamma}{1 - r}$. -/
theorem dasa_unroll_horizon_from (E : ℕ → ℝ) (upd : ℕ → Prop) [DecidablePred upd]
    {r γ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hγ : 0 ≤ γ)
    {k₀ T : ℕ} (hk₀ : k₀ ≤ T)
    (hstep : ∀ k, k₀ ≤ k → k < T →
      if upd k then E (k + 1) ≤ r * E k + γ else E (k + 1) ≤ E k) :
    E T ≤ r ^ ((Finset.Ico k₀ T).filter upd).card * E k₀ + γ / (1 - r) := by
  have hunroll := dasa_unroll_horizon (fun m ↦ E (k₀ + m)) (fun m ↦ upd (k₀ + m))
    hr0 hr1 hγ (T - k₀) fun m hm ↦ by
      have hs := hstep (k₀ + m) (by omega) (by omega)
      have hadd : k₀ + (m + 1) = k₀ + m + 1 := by omega
      rw [hadd]
      exact hs
  have hT_eq : k₀ + (T - k₀) = T := Nat.add_sub_of_le hk₀
  rw [hT_eq] at hunroll
  have hcard_eq : ((Finset.range (T - k₀)).filter (fun m ↦ upd (k₀ + m))).card =
      ((Finset.Ico k₀ T).filter upd).card := by
    refine Finset.card_bij (fun m _ ↦ k₀ + m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hm.2⟩
    · intro m₁ _ m₂ _ h
      exact Nat.add_left_cancel h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      refine ⟨k - k₀, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by simpa [Nat.add_sub_of_le hk.1.1] using hk.2⟩
  rwa [hcard_eq] at hunroll

/-- Finite-time mean-square convergence of `DASA` for arbitrary random active quorums
$\mathcal{I}_k(\omega)$ with exponential decay rate
$\exp\!\left(-\frac{\alpha \mu T}{8(\tau_{\mathrm{avg}} + 1)}\right)$, independent of
$\tau_{\max}$ and valid for arbitrary random update schedules. -/
theorem dasa_convergence_general {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (θStar : E)
    {L σ α μ : ℝ} {τMix T : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hmono : IsStrongMonotoneDrift gbar θStar μ)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hα₀ : 0 < α) (hμ₀ : 0 < μ) (hτ : 1 ≤ τMix)
    (hαN : α * (N : ℝ) ≤ 1)
    (hαμ : α * μ ≤ 1)
    (hα_step : 960 * α * (τMix : ℝ) * L ^ 2 ≤ μ)
    (hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1)
    (hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4)
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs : IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (τ : Fin N → ℕ → ℕ) (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (hinit_dist : ∀ ω, ‖θ₀ ω - θStar‖ ≤ σ)
    (hquorum_meas : ∀ k < T, IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k
      (fun ω ↦ dasaPotentialWeight hN g α μ (fun l t ↦ o l t ω) τ (θ₀ ω)
        (Nat.ceil ((T : ℝ) / (8 * (avgDelay τ T + 1)))) k)) :
    ∫ ω, iterError
      (fun j ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) j) θStar T ^ 2 ∂P ≤
      Real.exp (-(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1))) * σ ^ 2 +
        2302 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N / μ +
        1151 * α ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by
  let θ := fun ω ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω)
  let E_sq : ℕ → ℝ := fun k ↦ ∫ ω, iterError (θ ω) θStar k ^ 2 ∂P
  have hσ_nonneg : 0 ≤ σ := le_trans (norm_nonneg θStar) hroot_norm
  have hD_nonneg : 0 ≤ dasaNoiseConstantGeneral L σ α N :=
    dasaNoiseConstantGeneral_nonneg L σ α N
  have ho_meas := ho_jointFiltration_measurable hobs
  have hE0 : E_sq 0 ≤ σ ^ 2 := by
    have hint0 : Integrable (fun ω ↦ iterError (θ ω) θStar 0 ^ 2) P := by
      simp_rw [iterError_def]
      exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
        τ θ₀ θStar hθ0_meas hroot_norm hinit_norm 0
    calc
      E_sq 0 ≤ ∫ _ω : Ω, σ ^ 2 ∂P := by
        refine integral_mono hint0 (integrable_const _) fun ω ↦ ?_
        rw [iterError_def]
        have heq0 : θ ω (0 : ℕ) = θ₀ ω := dasaIterate_zero hN g α _ τ (θ₀ ω)
        rw [heq0]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hσ_nonneg]
          exact hinit_dist ω)
      _ = σ ^ 2 := by simp
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hnoise0 : 0 ≤ 2302 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N / μ := by
      positivity
    change E_sq 0 ≤ _
    simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, one_mul, zero_mul,
      add_zero]
    linarith
  · set r : ℝ := Real.exp (-α * μ)
    set γ : ℝ := 1151 * α ^ 2 * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N
    let Umin : ℕ := Nat.ceil ((T : ℝ) / (8 * (avgDelay τ T + 1)))
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hr_le1 : r ≤ 1 := le_of_lt hr1
    have hγ0 : 0 ≤ γ := by positivity
    let u : ℕ → Ω → ℕ := fun k ω ↦ dasaCumUpdates hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) k
    let V : ℕ → Ω → ℝ := fun k ω ↦ r ^ (Umin - min (u k ω) Umin) * iterError (θ ω) θStar k ^ 2
    let w : ℕ → Ω → ℝ := fun k ω ↦ dasaPotentialWeight hN g α μ (fun i j ↦ o i j ω) τ (θ₀ ω) Umin k
    let wAct : ℕ → Ω → ℝ := fun k ω ↦
      if dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 1 then w k ω else 0
    have hw_meas : ∀ k, Measurable[jointFiltration ℱ k] (w k) := fun k ↦
      measurable_dasaPotentialWeight hN hg_meas α μ ho_meas τ θ₀ hθ0_meas Umin k
    have hw_nonneg : ∀ k ω, 0 ≤ w k ω := by
      intro k ω; dsimp [w, dasaPotentialWeight]; split_ifs
      · exact pow_nonneg (le_of_lt hr0) _
      · exact zero_le_one
    have hw_le : ∀ k ω, w k ω ≤ 1 := by
      intro k ω; dsimp [w, dasaPotentialWeight]; split_ifs
      · exact pow_le_one₀ (le_of_lt hr0) hr_le1
      · exact le_rfl
    have hwAct_nonneg : ∀ k ω, 0 ≤ wAct k ω := fun k ω ↦ by
      dsimp [wAct]; split_ifs
      · exact hw_nonneg k ω
      · exact le_rfl
    have hwAct_le : ∀ k ω, wAct k ω ≤ 1 := fun k ω ↦ by
      dsimp [wAct]; split_ifs
      · exact hw_le k ω
      · exact zero_le_one
    have hwAct_meas_mΩ : ∀ k, Measurable (wAct k) := by
      intro k
      obtain ⟨hact_set, _⟩ :=
        activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas k
      exact (Measurable.ite hact_set (hw_meas k) measurable_const).mono
        ((jointFiltration ℱ).le k) le_rfl
    have hu_meas : ∀ k, Measurable[jointFiltration ℱ k] (u k) := by
      intro k
      induction k with
      | zero =>
        have hz : u 0 = fun _ ↦ 0 := by ext ω; exact dasaCumUpdates_zero hN g α _ τ (θ₀ ω)
        rw [hz]
        exact measurable_const
      | succ m ihm =>
        obtain ⟨hact_m, _⟩ :=
          activeSet_jointFiltration_measurableSet hN hg_meas α ho_meas τ θ₀ hθ0_meas m
        have ihm' : Measurable[jointFiltration ℱ (m + 1)] (u m) :=
          ihm.mono ((jointFiltration ℱ).mono (Nat.le_succ m)) le_rfl
        have hact_m' : MeasurableSet[jointFiltration ℱ (m + 1)]
            {ω | dasaIndicator hN (dasaThreshold α N)
              (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ m) = 1} :=
          (jointFiltration ℱ).mono (Nat.le_succ m) _ hact_m
        have heq : u (m + 1) = fun ω ↦ if dasaIndicator hN (dasaThreshold α N)
            (stalenessVec (dasaIterate hN g α (fun l t ↦ o l t ω) τ (θ₀ ω)) τ m) = 1 then
            u m ω + 1 else u m ω := by
          ext ω; exact dasaCumUpdates_succ hN g α (fun l t ↦ o l t ω) τ (θ₀ ω) m
        rw [heq]
        exact Measurable.ite hact_m' (ihm'.add measurable_const) ihm'
    have hint_err : ∀ k, Integrable (fun ω ↦ iterError (θ ω) θStar k ^ 2) P := by
      intro k; simp_rw [iterError_def]
      exact integrable_dasaIterate_sub_sq (P := P) hN hg hg_meas (le_of_lt hα₀) o ℱ ho_meas
        τ θ₀ θStar hθ0_meas hroot_norm hinit_norm (k : ℤ)
    have hint_V : ∀ k, Integrable (V k) P := by
      intro k
      have hr_pow_meas : Measurable (fun ω ↦ r ^ (Umin - min (u k ω) Umin)) :=
        (measurable_of_countable (fun n : ℕ ↦ r ^ (Umin - min n Umin))).comp
          ((hu_meas k).mono ((jointFiltration ℱ).le k) le_rfl)
      exact (hint_err k).bdd_mul hr_pow_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (le_of_lt hr0) _)]
          exact pow_le_one₀ (le_of_lt hr0) hr_le1)
    have hV_diff_le : ∀ k < T, ∀ ω,
        V (k + 1) ω - V k ω ≤
          wAct k ω * (iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
            r * iterError (θ ω) θStar k ^ 2) := by
      intro k hkT ω
      dsimp [V, wAct, w, u, dasaPotentialWeight]
      rw [dasaCumUpdates_succ]
      set uk := dasaCumUpdates hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) k
      split_ifs with hact hlt
      · have hmin1 : min uk Umin = uk := Nat.min_eq_left (le_of_lt hlt)
        have hmin2 : min (uk + 1) Umin = uk + 1 := Nat.min_eq_left (by omega)
        have hexp : Umin - uk = (Umin - 1 - uk) + 1 := by omega
        have hsub_uk : Umin - (uk + 1) = Umin - 1 - uk := by omega
        have hpow : r ^ (Umin - uk) = r ^ (Umin - 1 - uk) * r := by
          rw [hexp, pow_succ']; ring
        rw [hmin1, hmin2, hsub_uk, hpow]
        dsimp [r]
        ring_nf
        exact le_rfl
      · have hmin1 : min uk Umin = Umin := Nat.min_eq_right (by omega)
        have hmin2 : min (uk + 1) Umin = Umin := Nat.min_eq_right (by omega)
        rw [hmin1, hmin2, Nat.sub_self, pow_zero, one_mul, one_mul]
        have hdelta_le : r * iterError (θ ω) θStar k ^ 2 ≤ iterError (θ ω) θStar k ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) hr_le1
        linarith
      · have hzero : dasaIndicator hN (dasaThreshold α N) (stalenessVec (θ ω) τ k) = 0 := by
          rw [dasaIndicator_def] at hact ⊢
          split_ifs at hact ⊢ <;> simp_all
        have hinact : iterError (θ ω) θStar ((k + 1 : ℕ) : ℤ) ^ 2 = iterError (θ ω) θStar k ^ 2 :=
          one_step_error_inactive hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) θStar k hzero
        push_cast at hinact
        rw [hinact]
        ring_nf
        exact le_rfl
    have hV_step : ∀ k < T,
        ∫ ω, V (k + 1) ω ∂P - ∫ ω, V k ω ∂P ≤ γ * ∫ ω, wAct k ω ∂P := by
      intro k hkT
      have hdiff_le_int : ∫ ω, (V (k + 1) ω - V k ω) ∂P ≤
          ∫ ω, wAct k ω * (iterError (θ ω) θStar (k + 1 : ℕ) ^ 2 -
            r * iterError (θ ω) θStar k ^ 2) ∂P := by
        refine integral_mono ((hint_V (k + 1)).sub (hint_V k)) ?_ (hV_diff_le k hkT)
        exact ((hint_err (k + 1)).sub ((hint_err k).const_mul r)).bdd_mul
          (hwAct_meas_mΩ k).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hwAct_nonneg k ω)]; exact hwAct_le k ω)
      have hcontr := one_step_expected_contraction_weighted P hN g gbar θStar hg hg_meas
        hlip_gbar hmono hroot_norm hL_ge1 hσ_ge1 hα₀ hαN hτ hα_step hα_small hα_past hobs τ θ₀
        hθ0_meas hinit_norm k (w k) (hw_meas k) (hw_nonneg k) (hw_le k) (hquorum_meas k hkT)
      rw [← integral_sub (hint_V (k + 1)) (hint_V k)]
      exact le_trans hdiff_le_int hcontr
    have hsum_wAct_int : ∀ m, Integrable (fun ω ↦ ∑ k ∈ Finset.range m, wAct k ω) P := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hw_m : Integrable (wAct m) P :=
          Integrable.of_bound (hwAct_meas_mΩ m).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (hwAct_nonneg m ω)]; exact hwAct_le m ω)
        simp_rw [Finset.sum_range_succ]
        exact ih.add hw_m
    have hV_tele : ∫ ω, V T ω ∂P - ∫ ω, V 0 ω ∂P ≤
        γ * ∫ ω, (∑ k ∈ Finset.range T, wAct k ω) ∂P := by
      have hsum_int : ∀ m ≤ T,
          ∫ ω, V m ω ∂P - ∫ ω, V 0 ω ∂P ≤
            γ * ∫ ω, (∑ k ∈ Finset.range m, wAct k ω) ∂P := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 := ih (by omega)
          have h2 := hV_step m (by omega)
          have hw_m : Integrable (wAct m) P :=
            Integrable.of_bound (hwAct_meas_mΩ m).aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun ω ↦ by
                rw [Real.norm_of_nonneg (hwAct_nonneg m ω)]; exact hwAct_le m ω)
          simp_rw [Finset.sum_range_succ]
          rw [integral_add (hsum_wAct_int m) hw_m]
          linarith
      exact hsum_int T le_rfl
    have hUmin_le_uT : ∀ ω, Umin ≤ u T ω := fun ω ↦ by
      have hden : 8 * (avgDelay τ T + 1) = 8 * avgDelay τ T + 8 := by ring
      dsimp [Umin, u, dasaCumUpdates]
      rw [hden]
      exact dasa_update_count_ge hN g α (le_of_lt hα₀) (fun i j ↦ o i j ω) τ (θ₀ ω) hT
    have huT_le_T : ∀ ω, u T ω ≤ T := by
      intro ω
      dsimp [u, dasaCumUpdates]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hgeom_pt : ∀ ω, ∑ k ∈ Finset.range T, wAct k ω ≤ 1 / (1 - r) + (T : ℝ) := by
      intro ω
      have hsum_eq := sum_dasaPotentialWeight_eq hN g α μ (fun i j ↦ o i j ω) τ (θ₀ ω) Umin T
      change ∑ k ∈ Finset.range T, wAct k ω =
        (∑ j ∈ Finset.range (min (u T ω) Umin), r ^ (Umin - 1 - j)) +
          ((u T ω - Umin : ℕ) : ℝ) at hsum_eq
      rw [hsum_eq]
      have hmin_eq : min (u T ω) Umin = Umin := Nat.min_eq_right (hUmin_le_uT ω)
      rw [hmin_eq]
      have hrev : ∑ j ∈ Finset.range Umin, r ^ (Umin - 1 - j) =
          ∑ j ∈ Finset.range Umin, r ^ j := by
        rw [← Finset.sum_range_reflect (fun j ↦ r ^ j) Umin]
      have hgeom_sum : ∑ j ∈ Finset.range Umin, r ^ j ≤ 1 / (1 - r) := by
        rw [geom_sum_eq (ne_of_lt hr1)]
        have h1 : 1 - r ^ Umin ≤ 1 := by linarith [pow_nonneg (le_of_lt hr0) Umin]
        have h2 : (r ^ Umin - 1) / (r - 1) = (1 - r ^ Umin) / (1 - r) := by
          rw [← neg_div_neg_eq]
          congr 1 <;> ring
        rw [h2]
        exact div_le_div_of_nonneg_right h1 (by linarith)
      have htail_le : ((u T ω - Umin : ℕ) : ℝ) ≤ (T : ℝ) := by
        exact_mod_cast le_trans (Nat.sub_le _ _) (huT_le_T ω)
      linarith
    have hgeom_int : ∫ ω, (∑ k ∈ Finset.range T, wAct k ω) ∂P ≤ 1 / (1 - r) + (T : ℝ) := by
      calc
        _ ≤ ∫ _ω : Ω, (1 / (1 - r) + (T : ℝ)) ∂P :=
            integral_mono (hsum_wAct_int T) (integrable_const _) hgeom_pt
        _ = 1 / (1 - r) + (T : ℝ) := by rw [integral_const, probReal_univ, one_smul]
    have hV0_eq : ∫ ω, V 0 ω ∂P = r ^ Umin * E_sq 0 := by
      have heq : V 0 = fun ω ↦ r ^ Umin * iterError (θ ω) θStar 0 ^ 2 := by
        ext ω; dsimp [V, u]; rw [dasaCumUpdates_zero]; simp
      rw [heq, integral_const_mul]; rfl
    have hVT_eq : ∫ ω, V T ω ∂P = E_sq T := by
      have heq : V T = fun ω ↦ iterError (θ ω) θStar T ^ 2 := by
        ext ω; dsimp [V]
        rw [Nat.min_eq_right (hUmin_le_uT ω), Nat.sub_self, pow_zero, one_mul]
      rw [heq]
    have hexp_decay : r ^ Umin * E_sq 0 ≤
        Real.exp (-(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1))) * σ ^ 2 := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      have hU_ge : (T : ℝ) / (8 * (avgDelay τ T + 1)) ≤ (Umin : ℝ) := Nat.le_ceil _
      have hmul : (α * μ) * ((T : ℝ) / (8 * (avgDelay τ T + 1))) ≤
          (α * μ) * (Umin : ℝ) :=
        mul_le_mul_of_nonneg_left hU_ge (mul_nonneg (le_of_lt hα₀) (le_of_lt hμ₀))
      have hexp_le : Real.exp ((Umin : ℝ) * (-α * μ)) ≤
          Real.exp (-(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1))) := by
        refine Real.exp_le_exp.mpr ?_
        have hring1 : (Umin : ℝ) * (-α * μ) = -((α * μ) * (Umin : ℝ)) := by ring
        have hring2 : -(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1)) =
            -((α * μ) * ((T : ℝ) / (8 * (avgDelay τ T + 1)))) := by ring
        rw [hring1, hring2]
        linarith
      have hE0_nn : 0 ≤ E_sq 0 := integral_nonneg fun _ ↦ sq_nonneg _
      exact mul_le_mul hexp_le hE0 hE0_nn (Real.exp_nonneg _)
    have hnoise_div : γ * (1 / (1 - r) + (T : ℝ)) ≤
        2302 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N / μ +
          1151 * α ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by
      have h1r : α * μ / 2 ≤ 1 - r := by
        have h := exp_neg_le_one_sub_half (mul_nonneg (le_of_lt hα₀) (le_of_lt hμ₀)) hαμ
        rw [← neg_mul] at h
        dsimp [r]; linarith
      have hinv : γ / (1 - r) ≤ 2302 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N / μ := by
        calc
          γ / (1 - r) ≤ γ / (α * μ / 2) :=
            div_le_div_of_nonneg_left hγ0 (by positivity) h1r
          _ = 2302 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N / μ := by
            dsimp [γ]
            field_simp; ring
      have hT_term : γ * (T : ℝ) =
          1151 * α ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by
        dsimp [γ]; ring
      have hsplit : γ * (1 / (1 - r) + (T : ℝ)) = γ / (1 - r) + γ * (T : ℝ) := by ring
      linarith
    have hmul_γ := mul_le_mul_of_nonneg_left hgeom_int hγ0
    change E_sq T ≤ _
    linarith

/-- Arbitrary-quorum stepsize corollary: choosing
$\alpha = \frac{8(\tau_{\mathrm{avg}} + 1)\log(N T)}{\mu T}$ for sufficiently large $T$ cancels
the initial-condition term to $\frac{\sigma^2}{N T}$ and yields the rate
$O(\tau_{\mathrm{mix}}(\tau_{\mathrm{avg}} + 1)^2 L^2 \sigma^2 \log^2(N T) / (\mu^2 T))$
without assuming a fixed active quorum or bounded $\tau_{\max}$. For the $N$-fold linear speedup
$O(\dots / (N T))$ under a fixed active quorum, see `dasa_linear_speedup`. -/
theorem dasa_linear_speedup_general {Ω E 𝒪 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒪] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (gbar : E → E) (θStar : E)
    {L σ μ : ℝ} {τMix T : ℕ}
    (hg : IsLipschitzNoisyOperator g L σ)
    (hg_meas : Measurable (Function.uncurry g))
    (hlip_gbar : ∀ θ₁ θ₂ : E, ‖gbar θ₁ - gbar θ₂‖ ≤ L * ‖θ₁ - θ₂‖)
    (hmono : IsStrongMonotoneDrift gbar θStar μ)
    (hroot_norm : ‖θStar‖ ≤ σ)
    (hT : 1 ≤ T) (hNT : 2 ≤ N * T)
    (hL_ge1 : 1 ≤ L) (hσ_ge1 : 1 ≤ σ) (hμ₀ : 0 < μ) (hτ : 1 ≤ τMix)
    (τ : Fin N → ℕ → ℕ)
    (hT_large : 8 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) *
      max (N : ℝ) (max (960 * (τMix : ℝ) * L ^ 2 / μ)
        (max (100 * L ^ 2 * (τMix : ℝ)) μ)) ≤ μ * (T : ℝ))
    {o : Fin N → ℤ → Ω → 𝒪} {ℱ : Fin N → Filtration ℕ mΩ} {κ : Fin N → Kernel 𝒪 𝒪}
    [∀ i, IsMarkovKernel (κ i)]
    (hobs :
      let α := 8 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) / (μ * (T : ℝ))
      IsDasaMarkovObservations P g gbar o ℱ κ α σ τMix)
    (θ₀ : Ω → E)
    (hθ0_meas : StronglyMeasurable[jointFiltration ℱ 0] θ₀)
    (hinit_norm : ∀ ω, ‖θ₀ ω‖ ≤ σ)
    (hinit_dist : ∀ ω, ‖θ₀ ω - θStar‖ ≤ σ)
    (hquorum_meas :
      let α := 8 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) / (μ * (T : ℝ))
      ∀ k < T, IsQuorumAdaptedAtMixWeighted hN g α τMix o ℱ τ θ₀ θStar k
        (fun ω ↦ dasaPotentialWeight hN g α μ (fun l t ↦ o l t ω) τ (θ₀ ω)
          (Nat.ceil ((T : ℝ) / (8 * (avgDelay τ T + 1)))) k)) :
    let α := 8 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) / (μ * (T : ℝ))
    ∫ ω, iterError
      (fun j ↦ dasaIterate hN g α (fun i j ↦ o i j ω) τ (θ₀ ω) j) θStar T ^ 2 ∂P ≤
      σ ^ 2 / ((N : ℝ) * (T : ℝ)) +
        (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
          α * (τMix : ℝ) *
          (48 * L ^ 2 * σ ^ 2 + 12 * L ^ 2 * (α ^ 3 + 2 * α ^ 2 / (N : ℝ))) / μ := by
  intro α
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hNT_ge2 : (2 : ℝ) ≤ (N : ℝ) * (T : ℝ) := by exact_mod_cast hNT
  have hlog_pos : 0 < Real.log ((N : ℝ) * (T : ℝ)) := Real.log_pos (by linarith)
  have havg_nonneg : 0 ≤ avgDelay τ T := avgDelay_nonneg τ T
  have hα₀ : 0 < α := by
    dsimp [α]
    positivity
  have hα_prod_le : α * max (N : ℝ) (max (960 * (τMix : ℝ) * L ^ 2 / μ)
      (max (100 * L ^ 2 * (τMix : ℝ)) μ)) ≤ 1 := by
    dsimp [α]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    exact hT_large
  have hαN : α * (N : ℝ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hα₀)) hα_prod_le
  have hα_step : 960 * α * (τMix : ℝ) * L ^ 2 ≤ μ := by
    have h1 : α * (960 * (τMix : ℝ) * L ^ 2 / μ) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left
        (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hα₀)) hα_prod_le
    rw [mul_div_assoc', div_le_one hμ₀] at h1
    linarith
  have hα_past : 25 * α * L ^ 2 * (τMix : ℝ) ≤ 1 / 4 := by
    have h1 : α * (100 * L ^ 2 * (τMix : ℝ)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_of_lt hα₀)) hα_prod_le
    linarith
  have hα_small : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 ≤ 1 := by
    have hτ_ge1 : (1 : ℝ) ≤ τMix := Nat.one_le_cast.mpr hτ
    have h1 : 100 * α * L ^ 2 * (τMix : ℝ) ≤ 1 := by linarith
    have h2 : α * (τMix : ℝ) * L ≤ 1 / 100 := by
      have hL_le : L ≤ L ^ 2 := by nlinarith
      have hmul : α * (τMix : ℝ) * L ≤ α * (τMix : ℝ) * L ^ 2 :=
        mul_le_mul_of_nonneg_left hL_le (by positivity)
      linarith
    have hsq : (α * (τMix : ℝ) * L) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]
      exact h2
    have hring : 768 * α ^ 2 * (τMix : ℝ) ^ 2 * L ^ 2 =
        768 * (α * (τMix : ℝ) * L) ^ 2 := by ring
    linarith
  have hαμ : α * μ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_of_lt hα₀)) hα_prod_le
  have hconv := dasa_convergence_general P hN g gbar θStar hg hg_meas hlip_gbar hmono hroot_norm
    hL_ge1 hσ_ge1 hα₀ hμ₀ hτ hαN hαμ hα_step hα_small hα_past hobs τ θ₀ hθ0_meas hinit_norm
    hinit_dist hquorum_meas
  have hexp_eq : Real.exp (-(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1))) =
      1 / ((N : ℝ) * (T : ℝ)) := by
    have harg : -(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1)) =
        -Real.log ((N : ℝ) * (T : ℝ)) := by
      dsimp [α]
      field_simp
    rw [harg, Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hαT_eq : α * (T : ℝ) =
      8 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ)) / μ := by
    dsimp [α]
    field_simp
  have hD_le : dasaNoiseConstantGeneral L σ α N ≤
      48 * L ^ 2 * σ ^ 2 + 12 * L ^ 2 * (α ^ 3 + 2 * α ^ 2 / (N : ℝ)) := by
    rw [dasaNoiseConstantGeneral_def]
    have heps := dasaThreshold_sq_le (le_of_lt hα₀) hN
    gcongr
  have hnoise_comb :
      2302 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N / μ +
        1151 * α ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N =
      (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
        α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N / μ := by
    have h1 : 1151 * α ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N =
        1151 * (α * (T : ℝ)) * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := by ring
    rw [h1, hαT_eq]
    field_simp; ring
  calc
    _ ≤ Real.exp (-(α * μ * (T : ℝ)) / (8 * (avgDelay τ T + 1))) * σ ^ 2 +
          2302 * α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N / μ +
          1151 * α ^ 2 * (T : ℝ) * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N := hconv
    _ = σ ^ 2 / ((N : ℝ) * (T : ℝ)) +
          (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
            α * (τMix : ℝ) * dasaNoiseConstantGeneral L σ α N / μ := by
          rw [hexp_eq, add_assoc, hnoise_comb]; ring
    _ ≤ σ ^ 2 / ((N : ℝ) * (T : ℝ)) +
          (2302 + 9208 * (avgDelay τ T + 1) * Real.log ((N : ℝ) * (T : ℝ))) *
            α * (τMix : ℝ) *
            (48 * L ^ 2 * σ ^ 2 + 12 * L ^ 2 * (α ^ 3 + 2 * α ^ 2 / (N : ℝ))) / μ := by
          gcongr

end Papers.arxiv_2403_17247
