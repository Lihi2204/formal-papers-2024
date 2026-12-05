module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04990.FixedCentersClustering
public import Papers.arxiv_2411_04990.SequentialGradientTheorems

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Clustering to Frozen Tokens (`Theorem \ref{thm:fixed_centers}` and `Remark \ref{rem:interaction}`)

Formalizes `Theorem \ref{thm:fixed_centers}` (`main_arxiv.tex:721-746`; proved in Section
`\ref{sec:proof_thm_fixed_centers}`, `main_arxiv.tex:1681-1751`) and `Remark \ref{rem:interaction}`
(`main_arxiv.tex:781-794`) of Karagodin, Polyanskiy, and Rigollet (`arXiv:2411.04990v1`):

1. `Papers.«arxiv-2411.04990».thm_fixed_centers_ae_real`: Lebesgue almost-everywhere exponential
   convergence on $\mathbb{R}^n$ of the fixed-centers causal attention ODE to a strongly stable
   equilibrium clustered within $\varepsilon \beta^{-1/2}$ of $\{\theta_j\}$.
2. `Papers.«arxiv-2411.04990».thm_fixed_centers_ae_addCircle`: almost-everywhere exponential
   convergence and clustering on $(\mathrm{AddCircle}(2\pi))^n$ for any initial probability law
   $\mu_0 \ll \mathrm{addCircleTorusMeasure}\ n$.
3. `Papers.«arxiv-2411.04990».thm_fixed_centers`: main theorem on $(\mathbb{S}^1)^n$ for any
   initial probability law $\mu_0 \ll \mathrm{sphereCircleTorusMeasure}\ n$, establishing both
   exponential convergence of angular lifts and spherical convergence to an $\varepsilon
   \beta^{-1/2}$-clustered strongly stable equilibrium.
4. `Papers.«arxiv-2411.04990».remark_interaction_sufficient`: explicit sufficient regime bounds of
   `Remark \ref{rem:interaction}` (`main_arxiv.tex:783-791`), showing they imply all hypotheses
   and conclusions of `Theorem \ref{thm:fixed_centers}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff NNReal

section FixedCentersMainTheorem

private lemma seqGradField_fixedCenters_eq {m : ℕ} (n : ℕ) {β : ℝ} (hβ : β ≠ 0) (θ a : Fin m → ℝ) :
    seqGradField (fixedCentersE (n := n) β θ a) (fun i φ ↦ fixedCentersZ β θ a φ i) =
      fixedCentersField β θ a := by
  ext φ k
  rw [← seqGradPrefixField_self (fixedCentersE β θ a) (fun i φ ↦ fixedCentersZ β θ a φ i),
    seqGradPrefixField_fixedCenters_eq hβ θ a n le_rfl φ k]

private lemma isSeqGradForwardSolution_fixedCenters_iff {m n : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (θ a : Fin m → ℝ) (φ : ℝ → Fin n → ℝ) :
    IsSeqGradForwardSolution (fixedCentersE β θ a) (fun i φ ↦ fixedCentersZ β θ a φ i) φ ↔
      ∀ t ∈ Ici (0 : ℝ), ∀ k : Fin n,
        HasDerivWithinAt (fun s : ℝ ↦ φ s k) (fixedCentersField β θ a (φ t) k) (Ici 0) t := by
  rw [isSeqGradForwardSolution_iff, seqGradField_fixedCenters_eq n hβ θ a]

private lemma fixedCentersZ_bds {m n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (θ a : Fin m → ℝ)
    (ha : ∀ j : Fin m, 1 ≤ a j) (k : Fin n) (φ : Fin n → ℝ) :
    (1 / 2 : ℝ) < fixedCentersZ β θ a φ k ∧
      fixedCentersZ β θ a φ k < (n : ℝ) + ∑ j : Fin m, a j + 1 := by
  have hha : ∀ j : Fin m, 0 ≤ a j := fun j ↦ by linarith [ha j]
  exact ⟨by linarith [one_le_fixedCentersZ β θ hha φ k],
    by linarith [fixedCentersZ_le_total hβ θ hha φ k]⟩

private lemma fixedCentersE_isolated_critPts_of_one_le {m n : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    (θ a : Fin m → ℝ) (ha : ∀ j : Fin m, 1 ≤ a j) (k : Fin n) (φ : Fin n → ℝ) (ψ : ℝ) :
    deriv (fun s : ℝ ↦ fixedCentersE β θ a k (Function.update φ k s)) ψ = 0 →
    ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ →
      deriv (fun s : ℝ ↦ fixedCentersE β θ a k (Function.update φ k s)) ψ' = 0 → ψ' = ψ :=
  fixedCentersE_isolated_critPts hβ θ (fun j ↦ by linarith [ha j])
    ⟨⟨0, hm⟩, by linarith [ha ⟨0, hm⟩]⟩ k φ ψ

private lemma clustered_of_isStronglyStableCritPt_fixedCenters {m n : ℕ} (hm : 0 < m)
    {β ε c : ℝ} (hβ : 0 < β) (hε : 0 < ε) (θ a : Fin m → ℝ) (ha : ∀ j : Fin m, 1 ≤ a j)
    (hsep : ∀ i j : Fin m, i ≠ j → c * β ^ (-1 / 2 : ℝ) < |wrapAngle (θ i - θ j)|)
    (hc : 2 + 2 * ε < c)
    (h_ineq_h : ((n : ℝ) + ∑ j : Fin m, a j) *
        interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)))
    (h_ineq_g : -((n : ℝ) + ∑ j : Fin m, a j) *
        interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ)))
    {φ_star : Fin n → ℝ} (hstab : IsStronglyStableCritPt (fixedCentersField β θ a) φ_star) :
    ∀ k : Fin n, ∃ j : Fin m, |wrapAngle (φ_star k - θ j)| < ε * β ^ (-1 / 2 : ℝ) := by
  have hcd_pre := contDiff_one_seqGradPrefixField
    (fun k ↦ (fixedCentersE_contDiff β θ a k).of_le (by norm_cast))
    (fun k ↦ (fixedCentersZ_contDiff β θ a k).of_le (by norm_cast))
    (by norm_num : (0 : ℝ) < 1 / 2) (fixedCentersZ_bds hβ.le θ a ha) n le_rfl
  have hcd : ContDiff ℝ 1 (fixedCentersField (n := n) β θ a) := by
    rwa [seqGradPrefixField_self, seqGradField_fixedCenters_eq n hβ.ne' θ a] at hcd_pre
  have hdiff : DifferentiableAt ℝ (fixedCentersField β θ a) φ_star :=
    hcd.differentiable one_ne_zero φ_star
  have h_causal : ∀ (k : Fin n) (u v : Fin n → ℝ),
      (∀ j : Fin n, j ≤ k → u j = v j) →
      fixedCentersField β θ a u k = fixedCentersField β θ a v k := by
    have hc_pre := causal_seqGradPrefixField (fixedCentersE_causal β θ a)
      (fixedCentersZ_causal β θ a) n le_rfl
    rwa [seqGradPrefixField_self, seqGradField_fixedCenters_eq n hβ.ne' θ a] at hc_pre
  obtain ⟨hcrit, hneg⟩ := (isStronglyStableCritPt_causal_iff hdiff h_causal).mp hstab
  exact (fixedCenters_critPt_clustered_and_stable hm hβ hε θ a ha hsep hc le_rfl
    h_ineq_h h_ineq_g hcrit fun k ↦ (hneg k).le).1

private lemma apply_fixedCenters_convergence {m n : ℕ} (hm : 0 < m) {β ε c : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (θ a : Fin m → ℝ) (ha : ∀ j : Fin m, 1 ≤ a j)
    (hsep : ∀ i j : Fin m, i ≠ j → c * β ^ (-1 / 2 : ℝ) < |wrapAngle (θ i - θ j)|)
    (hc : 2 + 2 * ε < c)
    (h_ineq_h : ((n : ℝ) + ∑ j : Fin m, a j) *
        interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)))
    (h_ineq_g : -((n : ℝ) + ∑ j : Fin m, a j) *
        interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ)))
    {P : Prop}
    (hconv :
      (∀ (k i : Fin n) (φ : Fin n → ℝ),
        fixedCentersE β θ a k (Function.update φ i (φ i + 2 * Real.pi)) =
          fixedCentersE β θ a k φ) →
      (∀ (k i : Fin n) (φ : Fin n → ℝ),
        fixedCentersZ β θ a (Function.update φ i (φ i + 2 * Real.pi)) k =
          fixedCentersZ β θ a φ k) →
      (∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
        fixedCentersE β θ a k φ = fixedCentersE β θ a k ψ) →
      (∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
        fixedCentersZ β θ a φ k = fixedCentersZ β θ a ψ k) →
      (∀ k : Fin n, ContDiff ℝ 2 (fixedCentersE β θ a k)) →
      (∀ k : Fin n, ContDiff ℝ 1 (fun φ ↦ fixedCentersZ β θ a φ k)) →
      (0 : ℝ) < 1 / 2 →
      (∀ (k : Fin n) (φ : Fin n → ℝ),
        (1 / 2 : ℝ) < fixedCentersZ β θ a φ k ∧
          fixedCentersZ β θ a φ k < (n : ℝ) + ∑ j : Fin m, a j + 1) →
      (∀ (k : Fin n) (φ : Fin n → ℝ) (ψ : ℝ),
        deriv (fun s : ℝ ↦ fixedCentersE β θ a k (Function.update φ k s)) ψ = 0 →
        ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ →
          deriv (fun s : ℝ ↦ fixedCentersE β θ a k (Function.update φ k s)) ψ' = 0 → ψ' = ψ) →
      (∀ (p_len : ℕ) (hp : p_len ≤ n) (p : Fin p_len → ℝ),
        seqGradPrefixField (fixedCentersE β θ a)
          (fun i φ ↦ fixedCentersZ β θ a φ i) p_len hp p = 0 →
        IsStronglyStableCritPt
          (seqGradPrefixField (fixedCentersE β θ a)
            (fun i φ ↦ fixedCentersZ β θ a φ i) p_len hp) p ∨
        IsStronglyUnstableCritPt
          (seqGradPrefixField (fixedCentersE β θ a)
            (fun i φ ↦ fixedCentersZ β θ a φ i) p_len hp) p) →
      P) : P :=
  hconv (fixedCentersE_per β θ a) (fun k i φ ↦ fixedCentersZ_per β θ a k i φ)
    (fixedCentersE_causal β θ a) (fixedCentersZ_causal β θ a)
    (fun k ↦ (fixedCentersE_contDiff β θ a k).of_le (by norm_cast))
    (fun k ↦ (fixedCentersZ_contDiff β θ a k).of_le (by norm_cast))
    (by norm_num : (0 : ℝ) < 1 / 2) (fixedCentersZ_bds hβ.le θ a ha)
    (fixedCentersE_isolated_critPts_of_one_le hm hβ θ a ha)
    (fixedCenters_prefix_dichotomy hm hβ hε θ a ha hsep hc h_ineq_h h_ineq_g)

/-- **Clustering to frozen tokens (`Theorem \ref{thm:fixed_centers}`, real/periodic formulation)**:
for Lebesgue almost every initial angle vector $\phi_0 \in \mathbb{R}^n$, every forward solution
$\phi(t)$ of the fixed-centers causal attention ODE converges exponentially fast to a strongly
stable equilibrium $\phi^* \in \mathbb{R}^n$ clustered within $\varepsilon \beta^{-1/2}$ of
$\{\theta_1, \ldots, \theta_m\}$. -/
theorem thm_fixed_centers_ae_real {m n : ℕ} (hm : 0 < m) {β ε c : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (θ a : Fin m → ℝ) (ha : ∀ j : Fin m, 1 ≤ a j)
    (hsep : ∀ i j : Fin m, i ≠ j → c * β ^ (-1 / 2 : ℝ) < |wrapAngle (θ i - θ j)|)
    (hc : 2 + 2 * ε < c)
    (h_ineq_h : ((n : ℝ) + ∑ j : Fin m, a j) *
        interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)))
    (h_ineq_g : -((n : ℝ) + ∑ j : Fin m, a j) *
        interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ))) :
    ∀ᵐ φ₀ : Fin n → ℝ ∂(volume : Measure (Fin n → ℝ)),
      ∃ φ_star : Fin n → ℝ, IsStronglyStableCritPt (fixedCentersField β θ a) φ_star ∧
        (∀ k : Fin n, ∃ j : Fin m, |wrapAngle (φ_star k - θ j)| < ε * β ^ (-1 / 2 : ℝ)) ∧
        ∃ C > 0, ∃ α > 0, ∀ φ : ℝ → Fin n → ℝ, φ 0 = φ₀ →
          (∀ t ∈ Ici (0 : ℝ), ∀ k : Fin n,
            HasDerivWithinAt (fun s : ℝ ↦ φ s k) (fixedCentersField β θ a (φ t) k) (Ici 0) t) →
          ∀ t : ℝ, 0 ≤ t → ‖φ t - φ_star‖ ≤ C * Real.exp (-α * t) := by
  have h_ae := apply_fixedCenters_convergence hm hβ hε θ a ha hsep hc h_ineq_h h_ineq_g
    (@lemma_convergence_ae_real n (fixedCentersE β θ a) (fun i φ ↦ fixedCentersZ β θ a φ i)
      (1 / 2) ((n : ℝ) + ∑ j : Fin m, a j + 1))
  rw [seqGradField_fixedCenters_eq n hβ.ne' θ a] at h_ae
  filter_upwards [h_ae] with φ₀ ⟨φ_star, hstab, C, hC, α, hα, hexp⟩
  have hclust := clustered_of_isStronglyStableCritPt_fixedCenters hm hβ hε θ a ha hsep hc
    h_ineq_h h_ineq_g hstab
  refine ⟨φ_star, hstab, hclust, C, hC, α, hα, fun φ h0 hsol ↦ ?_⟩
  exact hexp φ h0 ((isSeqGradForwardSolution_fixedCenters_iff hβ.ne' θ a φ).mpr hsol)

/-- **Clustering to frozen tokens (`Theorem \ref{thm:fixed_centers}`, additive torus formulation)**:
for any probability measure $\mu_0 \ll \mathrm{addCircleTorusMeasure}\ n$ on
$(\mathrm{AddCircle}(2\pi))^n$, for $\mu_0$-almost every initial configuration $x_0$, every lift
$\phi_0$ converges exponentially fast to a strongly stable equilibrium $\phi^*$ clustered within
$\varepsilon \beta^{-1/2}$ of $\{\theta_j\}$. -/
theorem thm_fixed_centers_ae_addCircle {m n : ℕ} (hm : 0 < m) {β ε c : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (θ a : Fin m → ℝ) (ha : ∀ j : Fin m, 1 ≤ a j)
    (hsep : ∀ i j : Fin m, i ≠ j → c * β ^ (-1 / 2 : ℝ) < |wrapAngle (θ i - θ j)|)
    (hc : 2 + 2 * ε < c)
    (h_ineq_h : ((n : ℝ) + ∑ j : Fin m, a j) *
        interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)))
    (h_ineq_g : -((n : ℝ) + ∑ j : Fin m, a j) *
        interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ)))
    (μ₀ : Measure (Fin n → AddCircle (2 * Real.pi)))
    (hμ₀ : μ₀ ≪ addCircleTorusMeasure n) :
    ∀ᵐ x₀ : Fin n → AddCircle (2 * Real.pi) ∂μ₀,
      ∀ φ₀ : Fin n → ℝ, (∀ k : Fin n, (φ₀ k : AddCircle (2 * Real.pi)) = x₀ k) →
        ∃ φ_star : Fin n → ℝ, IsStronglyStableCritPt (fixedCentersField β θ a) φ_star ∧
          (∀ k : Fin n, ∃ j : Fin m, |wrapAngle (φ_star k - θ j)| < ε * β ^ (-1 / 2 : ℝ)) ∧
          ∃ C > 0, ∃ α > 0, ∀ φ : ℝ → Fin n → ℝ, φ 0 = φ₀ →
            (∀ t ∈ Ici (0 : ℝ), ∀ k : Fin n,
              HasDerivWithinAt (fun s : ℝ ↦ φ s k)
                (fixedCentersField β θ a (φ t) k) (Ici 0) t) →
            (∀ t : ℝ, 0 ≤ t → ‖φ t - φ_star‖ ≤ C * Real.exp (-α * t)) ∧
            Filter.Tendsto (fun t : ℝ ↦ fun k : Fin n ↦ (φ t k : AddCircle (2 * Real.pi)))
              Filter.atTop (𝓝 (fun k : Fin n ↦ (φ_star k : AddCircle (2 * Real.pi)))) := by
  have h_ae := apply_fixedCenters_convergence hm hβ hε θ a ha hsep hc h_ineq_h h_ineq_g
    fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ↦
      @lemma_convergence_ae_addCircle n (fixedCentersE β θ a)
        (fun i φ ↦ fixedCentersZ β θ a φ i) (1 / 2) ((n : ℝ) + ∑ j : Fin m, a j + 1)
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 μ₀ hμ₀
  rw [seqGradField_fixedCenters_eq n hβ.ne' θ a] at h_ae
  filter_upwards [h_ae] with x₀ hx₀ φ₀ hφ₀
  obtain ⟨φ_star, hstab, C, hC, α, hα, hexp⟩ := hx₀ φ₀ hφ₀
  have hclust := clustered_of_isStronglyStableCritPt_fixedCenters hm hβ hε θ a ha hsep hc
    h_ineq_h h_ineq_g hstab
  refine ⟨φ_star, hstab, hclust, C, hC, α, hα, fun φ h0 hsol ↦ ?_⟩
  exact hexp φ h0 ((isSeqGradForwardSolution_fixedCenters_iff hβ.ne' θ a φ).mpr hsol)

/-- **Clustering to frozen tokens for $K = Q = V = I_2$ (`Theorem \ref{thm:fixed_centers}`,
`main_arxiv.tex:721-746`)**: let $\theta_1, \ldots, \theta_m$ ($m \ge 1$) be fixed tokens on
$\mathbb{S}^1$ separated by circular geodesic distance $|\theta_i - \theta_j| > c\beta^{-1/2}$
for $i \ne j$, with weights $a_j \ge 1$, $N = n + \sum_{j=1}^m a_j$, $\beta, \varepsilon > 0$,
and $c > 2 + 2\varepsilon$ satisfying
$N h((c - 1 - 2\varepsilon)\beta^{-1/2}) < h(\varepsilon \beta^{-1/2})$ and
$-N g((c - 2\varepsilon)\beta^{-1/2}) < g(\varepsilon \beta^{-1/2})$. Then for any initial
distribution $\mu_0 \ll \mathrm{sphereCircleTorusMeasure}\ n$ on $(\mathbb{S}^1)^n$, with
$\mu_0$-probability one every trajectory $\phi(t)$ converges exponentially fast to a strongly
stable equilibrium $\phi^* \in (\mathbb{S}^1)^n$ satisfying
$\forall k \in [n], \exists j \in [m] : |\phi_k^* - \theta_j| < \varepsilon \beta^{-1/2}$ (both in
circular geodesic distance and wrapped angular distance). -/
theorem thm_fixed_centers {m n : ℕ} (hm : 0 < m) {β ε c : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (θ a : Fin m → ℝ) (ha : ∀ j : Fin m, 1 ≤ a j)
    (hsep : ∀ i j : Fin m, i ≠ j → c * β ^ (-1 / 2 : ℝ) < |wrapAngle (θ i - θ j)|)
    (hc : 2 + 2 * ε < c)
    (h_ineq_h : ((n : ℝ) + ∑ j : Fin m, a j) *
        interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)))
    (h_ineq_g : -((n : ℝ) + ∑ j : Fin m, a j) *
        interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ)))
    (μ₀ : Measure (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hμ₀ : μ₀ ≪ sphereCircleTorusMeasure n) :
    ∀ᵐ x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂μ₀,
      ∀ φ₀ : Fin n → ℝ,
        (∀ k : Fin n, (polarSphere2D (φ₀ k) : EuclideanSpace ℝ (Fin 2)) =
          (x₀ k : EuclideanSpace ℝ (Fin 2))) →
        ∃ φ_star : Fin n → ℝ, IsStronglyStableCritPt (fixedCentersField β θ a) φ_star ∧
          (∀ k : Fin n, ∃ j : Fin m,
            |wrapAngle (φ_star k - θ j)| < ε * β ^ (-1 / 2 : ℝ) ∧
            Metric.sphericalDist 1 (polarSphere2D (φ_star k)) (polarSphere2D (θ j)) <
              ε * β ^ (-1 / 2 : ℝ)) ∧
          ∃ C > 0, ∃ α > 0, ∀ φ : ℝ → Fin n → ℝ, φ 0 = φ₀ →
            (∀ t ∈ Ici (0 : ℝ), ∀ k : Fin n,
              HasDerivWithinAt (fun s : ℝ ↦ φ s k)
                (fixedCentersField β θ a (φ t) k) (Ici 0) t) →
            (∀ t : ℝ, 0 ≤ t → ‖φ t - φ_star‖ ≤ C * Real.exp (-α * t)) ∧
            Filter.Tendsto (fun t : ℝ ↦ fun k : Fin n ↦ polarSphere2D (φ t k))
              Filter.atTop (𝓝 (fun k : Fin n ↦ polarSphere2D (φ_star k))) := by
  have h_ae := apply_fixedCenters_convergence hm hβ hε θ a ha hsep hc h_ineq_h h_ineq_g
    fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ↦
      @lemma_convergence_ae_sphere n (fixedCentersE β θ a)
        (fun i φ ↦ fixedCentersZ β θ a φ i) (1 / 2) ((n : ℝ) + ∑ j : Fin m, a j + 1)
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 μ₀ hμ₀
  rw [seqGradField_fixedCenters_eq n hβ.ne' θ a] at h_ae
  filter_upwards [h_ae] with x₀ hx₀ φ₀ hφ₀
  have hφ₀' : ∀ k : Fin n,
      (WithLp.toLp 2 ![Real.cos (φ₀ k), Real.sin (φ₀ k)] : EuclideanSpace ℝ (Fin 2)) =
        (x₀ k : EuclideanSpace ℝ (Fin 2)) := fun k ↦ by
    simpa [polarSphere2D_def] using hφ₀ k
  obtain ⟨φ_star, hstab, C, hC, α, hα, hexp⟩ := hx₀ φ₀ hφ₀'
  have hclust := clustered_of_isStronglyStableCritPt_fixedCenters hm hβ hε θ a ha hsep hc
    h_ineq_h h_ineq_g hstab
  refine ⟨φ_star, hstab, fun k ↦ ?_, C, hC, α, hα, fun φ h0 hsol ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hclust k
    exact ⟨j, hj, (sphericalDist_polarSphere2D_eq_abs_wrapAngle (φ_star k) (θ j)).symm ▸ hj⟩
  · obtain ⟨hbd, htend⟩ := hexp φ h0
      ((isSeqGradForwardSolution_fixedCenters_iff hβ.ne' θ a φ).mpr hsol)
    refine ⟨hbd, ?_⟩
    have hcoe_eq : ∀ u : Fin n → ℝ,
        (fun k : Fin n ↦ polarSphere2D (u k)) =
        fun k : Fin n ↦
          (⟨WithLp.toLp 2 ![Real.cos (u k), Real.sin (u k)],
            mem_sphere_zero_iff_norm.mpr (by
              rw [EuclideanSpace.norm_eq]
              simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq])⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun u ↦ by
      ext k i
      simp [polarSphere2D_def]
    rwa [funext fun t ↦ hcoe_eq (φ t), hcoe_eq φ_star]

/-- **Sufficient parameter regime (`Remark \ref{rem:interaction}`, `main_arxiv.tex:781-794`)**:
for any `0 < ε ≤ 1 / 10`, `5.5 + 2 * ε ≤ c`, `(c - 1 - 2 * ε) ^ 2 / 2 ≤ β`, and
`N ≤ (ε / (c - 1)) * exp (3 * (c - 1 - 2 * ε) ^ 2 / 8)` (where `N = n + ∑ j, a j`), all
parameter hypotheses of `Theorem \ref{thm:fixed_centers}` hold, and hence for every
$c \beta^{-1/2}$-separated configuration of fixed tokens $\theta_1, \ldots, \theta_m$ ($m \ge 1$)
with weights $a_j \ge 1$ and $\mu_0 \ll \mathrm{sphereCircleTorusMeasure}\ n$, trajectories converge
almost surely to an $\varepsilon \beta^{-1/2}$-clustered strongly stable equilibrium. -/
theorem remark_interaction_sufficient {m n : ℕ} (hm : 0 < m) {β ε c : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hc_reg : 5.5 + 2 * ε ≤ c)
    (hβ_reg : (c - 1 - 2 * ε) ^ 2 / 2 ≤ β)
    (θ a : Fin m → ℝ) (ha : ∀ j : Fin m, 1 ≤ a j)
    (hN_reg : ((n : ℝ) + ∑ j : Fin m, a j) ≤
      (ε / (c - 1)) * Real.exp (3 * (c - 1 - 2 * ε) ^ 2 / 8))
    (hsep : ∀ i j : Fin m, i ≠ j → c * β ^ (-1 / 2 : ℝ) < |wrapAngle (θ i - θ j)|)
    (μ₀ : Measure (Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hμ₀ : μ₀ ≪ sphereCircleTorusMeasure n) :
    0 < β ∧ 2 + 2 * ε < c ∧
      (((n : ℝ) + ∑ j : Fin m, a j) *
        interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ))) ∧
      (-((n : ℝ) + ∑ j : Fin m, a j) *
        interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ))) ∧
      ∀ᵐ x₀ : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∂μ₀,
        ∀ φ₀ : Fin n → ℝ,
          (∀ k : Fin n, (polarSphere2D (φ₀ k) : EuclideanSpace ℝ (Fin 2)) =
            (x₀ k : EuclideanSpace ℝ (Fin 2))) →
          ∃ φ_star : Fin n → ℝ, IsStronglyStableCritPt (fixedCentersField β θ a) φ_star ∧
            (∀ k : Fin n, ∃ j : Fin m,
              |wrapAngle (φ_star k - θ j)| < ε * β ^ (-1 / 2 : ℝ) ∧
              Metric.sphericalDist 1 (polarSphere2D (φ_star k)) (polarSphere2D (θ j)) <
                ε * β ^ (-1 / 2 : ℝ)) ∧
            ∃ C > 0, ∃ α > 0, ∀ φ : ℝ → Fin n → ℝ, φ 0 = φ₀ →
              (∀ t ∈ Ici (0 : ℝ), ∀ k : Fin n,
                HasDerivWithinAt (fun s : ℝ ↦ φ s k)
                  (fixedCentersField β θ a (φ t) k) (Ici 0) t) →
              (∀ t : ℝ, 0 ≤ t → ‖φ t - φ_star‖ ≤ C * Real.exp (-α * t)) ∧
              Filter.Tendsto (fun t : ℝ ↦ fun k : Fin n ↦ polarSphere2D (φ t k))
                Filter.atTop (𝓝 (fun k : Fin n ↦ polarSphere2D (φ_star k))) := by
  have hβ_pos : 0 < β := by nlinarith [sq_nonneg (c - 1 - 2 * ε)]
  have hc_gt : 2 + 2 * ε < c := by linarith
  obtain ⟨hineq_h, hineq_g⟩ := lem_interaction_eq_bound hε_pos hε_le hc_reg hβ_reg hN_reg
  exact ⟨hβ_pos, hc_gt, hineq_h, hineq_g,
    thm_fixed_centers hm hβ_pos hε_pos θ a ha hsep hc_gt hineq_h hineq_g μ₀ hμ₀⟩

end FixedCentersMainTheorem

end Papers.arxiv_2411_04990
