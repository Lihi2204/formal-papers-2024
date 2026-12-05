module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.FspdaSaDrift

/-!
# Primal-Dual Lyapunov Potential and Coupled Step-Size Descent for `FSPDA-SA`

This module constructs the coupled primal-dual Lyapunov potential
$$F(\mathbf{x}, \bm{\lambda}) := F(\bar{\mathbf{x}}) + a \|\mathbf{x}\|_{\mathbf{K}}^2 +
  b \|\mathbf{v}\|_{\mathbf{Q} + c\mathbf{K}}^2 +
  d \langle \mathbf{x} \mid \mathbf{v}\rangle_{\mathbf{K}}$$
for `FSPDA-SA` (`arXiv:2410.18774`) on `EuclideanSpace ℝ (Fin n × Fin d)` under standard Lean
axioms, establishes its pointwise lower bound and sharp one-step conditional expectation descent
recursion under coupled step-size conditions, and provides closed-form positive step-size
constructors witnessing non-vacuity.

## Main declarations

- **Lyapunov potential and stochastic-noise constant**:
  `fspdaSaPointPotential`, `fspdaSaPointPotential_def`, `fspdaSaNoiseConst`,
  `fspdaSaNoiseConst_def`.
- **Coupled step-size validity, integrability, and one-step Lyapunov descent**:
  `IsFspdaSaValidStepSizes`, `isFspdaSaValidStepSizes_def`, `isFspdaSaValidStepSizes_iff`,
  `IsFspdaSaValidStepSizes.eta_le_quarter`, `IsFspdaSaValidStepSizes.eta_le_one`,
  `IsFspdaSaValidStepSizes.alpha_le_one`, `integrable_fspdaSaPointPotential_next`,
  `fspdaSa_potential_step`.
- **Closed-form step-size upper bounds and satisfiability**:
  `fspdaSaGammaMax`, `fspdaSaGammaMax_def`, `fspdaSaGammaMax_pos`,
  `fspdaSaEtaMax`, `fspdaSaEtaMax_def`, `fspdaSaEtaMax_pos`,
  `fspdaSaAlphaMax`, `fspdaSaAlphaMax_def`, `fspdaSaAlphaMax_pos`,
  `isFspdaSaValidStepSizes_of_le`, `exists_isFspdaSaValidStepSizes`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`), Appendix C:
- Lyapunov Potential and Coupled Descent Theorem (`\label{lem:abcd_cond}`, lines 1349–1386 and
  1642–1735):
  `fspdaSaPointPotential`, `fspdaSaNoiseConst`, `IsFspdaSaValidStepSizes`,
  `integrable_fspdaSaPointPotential_next`, `fspdaSa_potential_step`,
  `fspdaSaGammaMax`, `fspdaSaEtaMax`, `fspdaSaAlphaMax`, `isFspdaSaValidStepSizes_of_le`,
  `exists_isFspdaSaValidStepSizes`.

## Formalization Notes

- In `\label{lem:abcd_cond}` (`\label{eq:ss_cond}`, lines 1362–1370, with proof lines 1677–1723),
  the summary step-size display decouples $\alpha \le \alpha_\infty$, $\eta \le \eta_\infty$,
  $\gamma \le \gamma_\infty$ at $(\eta_\infty, \gamma_\infty)$ and retains the extraneous
  $\rho_{\max}$ factor in $\gamma_\infty$ (refuted on $K_2$ by
  `fspdaSa_potential_literal_ss_counterexample` in `FspdaSaPl`, while lines 1697 and 1707 write
  $\alpha \le 1 / (2 L^2)$ and an extra $\rho_{\min}^{-1}$ factor in place of $4 L^2 \alpha \le 1$
  and $64 \delta_1 \bar{\rho}_{\max}^2 \eta \beta \le \rho_{\min}$). All coupled inequalities are
  formalized in `IsFspdaSaValidStepSizes` and shown jointly inhabited via `fspdaSaGammaMax`,
  `fspdaSaEtaMax`, `fspdaSaAlphaMax`, and `exists_isFspdaSaValidStepSizes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2410_18774

/-! ### 1. Pointwise Primal-Dual Potential and Noise Constant -/

/-- Pointwise primal-dual Lyapunov potential for `FSPDA-SA` at iterate pair
$(\mathbf{x}, \bm{\lambda})$:
$$F(\mathbf{x}, \bm{\lambda}) := F(\bar{\mathbf{x}}) + a \|\mathbf{x}\|_{\mathbf{K}}^2 +
  b \|\mathbf{v}\|_{\mathbf{Q} + c\mathbf{K}}^2 +
  d_{\mathrm{coef}} \langle \mathbf{x} \mid \mathbf{v}\rangle_{\mathbf{K}}$$
where $\mathbf{Q} = (\mathbf{A}^\top \mathbf{R}\mathbf{A})^\dagger$ and
$\mathbf{v} = \mathbf{A}^\top \bm{\lambda} +
\frac{\alpha}{\eta}\nabla \mathbf{f}(\mathbf{1}_\otimes \bar{\mathbf{x}})$. -/
def fspdaSaPointPotential {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (a b c d_coef α η : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) : ℝ :=
  globalObj f (netAvg x) +
    a * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x +
    b * (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • consensusMat n d)).weightedNormSq
      (dualTrackVec α η gradf A x lam) +
    d_coef * (consensusMat n d).weightedInner x (dualTrackVec α η gradf A x lam)

/-- Definitional unfolding of `fspdaSaPointPotential`. -/
theorem fspdaSaPointPotential_def {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    (a b c d_coef α η : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : Matrix (E × Fin d) (Fin n × Fin d) ℝ)
    (R : Matrix (E × Fin d) (E × Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    fspdaSaPointPotential a b c d_coef α η f gradf A R x lam =
      globalObj f (netAvg x) +
        a * (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x +
        b * (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • consensusMat n d)).weightedNormSq
          (dualTrackVec α η gradf A x lam) +
        d_coef * (consensusMat n d).weightedInner x (dualTrackVec α η gradf A x lam) := rfl

/-- Exact stochastic-gradient variance coefficient $\mathbb{C}_\sigma$ multiplying
$\alpha^2 \bar{\sigma}^2 / n$ in the one-step conditional expectation recursion for
`fspdaSaPointPotential`. -/
def fspdaSaNoiseConst (n : ℕ) (L ρ_min a b c d_coef α η : ℝ) : ℝ :=
  L / 2 + a * (n : ℝ) ^ 2 +
    b * (5 * (n : ℝ) * α * L ^ 2 / η ^ 2) * (ρ_min⁻¹ + c) +
    d_coef * (5 * (n : ℝ) * α * L ^ 2 / η + α * (n : ℝ) ^ 2 / (2 * η))

/-- Definitional unfolding of `fspdaSaNoiseConst`. -/
theorem fspdaSaNoiseConst_def (n : ℕ) (L ρ_min a b c d_coef α η : ℝ) :
    fspdaSaNoiseConst n L ρ_min a b c d_coef α η =
      L / 2 + a * (n : ℝ) ^ 2 +
        b * (5 * (n : ℝ) * α * L ^ 2 / η ^ 2) * (ρ_min⁻¹ + c) +
        d_coef * (5 * (n : ℝ) * α * L ^ 2 / η + α * (n : ℝ) ^ 2 / (2 * η)) := rfl

/-! ### 2. Coupled Step-Size Conditions and One-Step Lyapunov Descent -/

/-- Coupled step-size validity predicate for `FSPDA-SA` collecting the exact inequalities on
$(\alpha, \beta, \eta, \gamma)$ and auxiliary parameters $(a, \delta_1)$ required by the Lyapunov
potential lower bound and one-step expected descent recursion. -/
def IsFspdaSaValidStepSizes (n : ℕ) (L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 < η ∧ 0 < γ ∧ 8 ≤ δ_1 ∧ δ_1 * η ≤ 2 ∧ 4 * L * α ≤ 1 ∧ 4 * L ^ 2 * α ≤ 1 ∧
    γ ≤ ρ_min / ρ_max ^ 2 ∧ 2 * σ_A ^ 2 * γ ≤ ρ_min ∧ γ * σ_A ≤ 1 ∧ η * β ≤ γ ∧
    δ_1 ^ 2 * ρ_max * (η * β) ≤ 4 ∧ 64 * bar_ρ_max ^ 2 * (η * β) ≤ γ * ρ_min ^ 2 ∧
    64 * δ_1 * bar_ρ_max ^ 2 * (η * β) ≤ ρ_min ∧ 24 * δ_1 * ρ_max * (η * β) ≤ γ * ρ_min ∧
    6 * α ≤ η * β * ρ_min ∧ 6 * δ_1 * γ * α ≤ η * β ∧ 3 * δ_1 * α ≤ 2 * η ∧
    16 * (1 + 3 * L ^ 2 + 4 * δ_1) * α ≤ γ * ρ_min ∧ 80 * α ≤ γ * η * β * ρ_min ^ 2 ∧
    80 * δ_1 * α ≤ η * β * ρ_min ∧ 6 * L ^ 2 * α ≤ a * γ * (n : ℝ) * ρ_min ∧
    240 * a * (n : ℝ) * L ^ 2 * α ^ 2 ≤ η * β * ρ_min ∧
    240 * a * δ_1 * γ * (n : ℝ) * L ^ 2 * α ^ 2 ≤ η * β ∧
    240 * a * δ_1 * (n : ℝ) * L ^ 2 * α ^ 2 ≤ 1

/-- Definitional unfolding of `IsFspdaSaValidStepSizes`. -/
theorem isFspdaSaValidStepSizes_def (n : ℕ) (L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ : ℝ) :
    IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ =
      (0 < α ∧ 0 < β ∧ 0 < η ∧ 0 < γ ∧ 8 ≤ δ_1 ∧ δ_1 * η ≤ 2 ∧ 4 * L * α ≤ 1 ∧
        4 * L ^ 2 * α ≤ 1 ∧ γ ≤ ρ_min / ρ_max ^ 2 ∧ 2 * σ_A ^ 2 * γ ≤ ρ_min ∧ γ * σ_A ≤ 1 ∧
        η * β ≤ γ ∧ δ_1 ^ 2 * ρ_max * (η * β) ≤ 4 ∧
        64 * bar_ρ_max ^ 2 * (η * β) ≤ γ * ρ_min ^ 2 ∧
        64 * δ_1 * bar_ρ_max ^ 2 * (η * β) ≤ ρ_min ∧
        24 * δ_1 * ρ_max * (η * β) ≤ γ * ρ_min ∧
        6 * α ≤ η * β * ρ_min ∧ 6 * δ_1 * γ * α ≤ η * β ∧ 3 * δ_1 * α ≤ 2 * η ∧
        16 * (1 + 3 * L ^ 2 + 4 * δ_1) * α ≤ γ * ρ_min ∧ 80 * α ≤ γ * η * β * ρ_min ^ 2 ∧
        80 * δ_1 * α ≤ η * β * ρ_min ∧ 6 * L ^ 2 * α ≤ a * γ * (n : ℝ) * ρ_min ∧
        240 * a * (n : ℝ) * L ^ 2 * α ^ 2 ≤ η * β * ρ_min ∧
        240 * a * δ_1 * γ * (n : ℝ) * L ^ 2 * α ^ 2 ≤ η * β ∧
        240 * a * δ_1 * (n : ℝ) * L ^ 2 * α ^ 2 ≤ 1) := rfl

/-- Characterization of `IsFspdaSaValidStepSizes`. -/
@[simp, grind =] theorem isFspdaSaValidStepSizes_iff {n : ℕ}
    {L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ : ℝ} :
    IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ ↔
      0 < α ∧ 0 < β ∧ 0 < η ∧ 0 < γ ∧ 8 ≤ δ_1 ∧ δ_1 * η ≤ 2 ∧ 4 * L * α ≤ 1 ∧
        4 * L ^ 2 * α ≤ 1 ∧ γ ≤ ρ_min / ρ_max ^ 2 ∧ 2 * σ_A ^ 2 * γ ≤ ρ_min ∧ γ * σ_A ≤ 1 ∧
        η * β ≤ γ ∧ δ_1 ^ 2 * ρ_max * (η * β) ≤ 4 ∧
        64 * bar_ρ_max ^ 2 * (η * β) ≤ γ * ρ_min ^ 2 ∧
        64 * δ_1 * bar_ρ_max ^ 2 * (η * β) ≤ ρ_min ∧
        24 * δ_1 * ρ_max * (η * β) ≤ γ * ρ_min ∧
        6 * α ≤ η * β * ρ_min ∧ 6 * δ_1 * γ * α ≤ η * β ∧ 3 * δ_1 * α ≤ 2 * η ∧
        16 * (1 + 3 * L ^ 2 + 4 * δ_1) * α ≤ γ * ρ_min ∧ 80 * α ≤ γ * η * β * ρ_min ^ 2 ∧
        80 * δ_1 * α ≤ η * β * ρ_min ∧ 6 * L ^ 2 * α ≤ a * γ * (n : ℝ) * ρ_min ∧
        240 * a * (n : ℝ) * L ^ 2 * α ^ 2 ≤ η * β * ρ_min ∧
        240 * a * δ_1 * γ * (n : ℝ) * L ^ 2 * α ^ 2 ≤ η * β ∧
        240 * a * δ_1 * (n : ℝ) * L ^ 2 * α ^ 2 ≤ 1 := Iff.rfl

/-- Under `IsFspdaSaValidStepSizes`, the dual step size satisfies $\eta \le 1/4$. -/
theorem IsFspdaSaValidStepSizes.eta_le_quarter {n : ℕ}
    {L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ : ℝ}
    (h : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ) :
    η ≤ 1 / 4 := by
  rcases h with ⟨_, _, hη0, _, hδ8, hδη, _⟩
  nlinarith only [hη0, hδ8, hδη]

/-- Under `IsFspdaSaValidStepSizes`, the dual step size satisfies $\eta \le 1$. -/
theorem IsFspdaSaValidStepSizes.eta_le_one {n : ℕ}
    {L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ : ℝ}
    (h : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ) :
    η ≤ 1 := h.eta_le_quarter.trans (by norm_num)

/-- Under `IsFspdaSaValidStepSizes`, the primal step size satisfies $\alpha \le 1$. -/
theorem IsFspdaSaValidStepSizes.alpha_le_one {n : ℕ}
    {L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ : ℝ}
    (h : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ) :
    α ≤ 1 := by
  have hη := h.eta_le_quarter
  rcases h with ⟨hα0, _, _, _, hδ8, _, _, _, _, _, _, _, _, _, _, _, _, _, h3δα, _⟩
  nlinarith only [hα0, hδ8, h3δα, hη]

/-- Bochner integrability of the post-step Lyapunov potential `fspdaSaPointPotential` over
`(Measure.pi P_i).prod P_a`. -/
theorem integrable_fspdaSaPointPotential_next {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hmask : IsRandomMask mask) (hn : 0 < n)
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (a b c d_coef α β η γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      fspdaSaPointPotential a b c d_coef α η f gradf A (expectedMask P_a mask)
        (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
        (fspdaSaDualStep β A x lam (mask ω.2))) ((Measure.pi P_i).prod P_a) := by
  have h1 := integrable_fspdaSa_globalObj_next (mask := mask) P_i P_a hsmooth hvar hn hA0 α η γ
    x lam
  have h2 := (integrable_fspdaSa_consensus_next (A := A) P_i P_a hvar hmask α η γ x lam).const_mul a
  have h3 := (integrable_fspdaSa_dual_next P_i P_a hsmooth hvar hmask hn hA0
    α β η γ c x lam).const_mul b
  have h4 := (integrable_fspdaSa_xv_inner_next P_i P_a hsmooth hvar hmask hn hA0
    α β η γ x lam).const_mul d_coef
  exact (((h1.add h2).add h3).add h4).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private theorem potential_c_properties {a β η γ δ_1 : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hη : 0 < η) (hγ : 0 < γ) (hδ : 8 ≤ δ_1) (hηβ : η * β ≤ γ) :
    let b := a * η / β
    let d_coef := δ_1 * η * a
    let c := ((η * β + γ) * d_coef - 2 * η * γ * a) / (2 * β * b)
    0 < b ∧ c = ((η * β + γ) * δ_1 - 2 * γ) / 2 ∧ 0 < c ∧ c ≤ δ_1 * γ := by
  intro b d_coef c
  have hb_pos : 0 < b := div_pos (mul_pos ha hη) hβ
  have hc_eq : c = ((η * β + γ) * δ_1 - 2 * γ) / 2 := by
    dsimp only [c, b, d_coef]; field_simp [ha.ne', hβ.ne', hη.ne']
  have hc_pos : 0 < c := by
    rw [hc_eq]
    have h1 : 0 < η * β * δ_1 := mul_pos (mul_pos hη hβ) (by linarith)
    have h2 : 0 ≤ (δ_1 - 2) * γ := mul_nonneg (by linarith) hγ.le
    linarith only [h1, h2]
  have hc_le : c ≤ δ_1 * γ := by rw [hc_eq]; nlinarith only [hγ, hδ, hηβ]
  exact ⟨hb_pos, hc_eq, hc_pos, hc_le⟩

private theorem potential_pointwise_lower_bound {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max a β η γ δ_1 α : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ} {R : Matrix (E × Fin d) (E × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A R) (hn : 0 < n)
    (ha : 0 < a) (hβ : 0 < β) (hη : 0 < η) (hγ : 0 < γ) (hδ : 8 ≤ δ_1)
    (h_lb_cond : δ_1 ^ 2 * ρ_max * (η * β) ≤ 4)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    let b := a * η / β
    let d_coef := δ_1 * η * a
    let c := ((η * β + γ) * d_coef - 2 * η * γ * a) / (2 * β * b)
    globalObj f (netAvg x) ≤ fspdaSaPointPotential a b c d_coef α η f gradf A R x lam ∧
      f_star ≤ fspdaSaPointPotential a b c d_coef α η f gradf A R x lam := by
  intro b d_coef c
  let K := consensusMat n d
  let Q := lapPinv A R
  let v := dualTrackVec α η gradf A x lam
  have hb_pos : 0 < b := div_pos (mul_pos ha hη) hβ
  have hd_pos : 0 < d_coef := mul_pos (mul_pos (by linarith) hη) ha
  have hy := two_mul_weightedInner_le_of_posSemidef (posSemidef_consensusMat n d)
    (div_pos (by positivity : 0 < 2 * a) hd_pos) (-x) v
  rw [Matrix.weightedInner_def, inner_neg_left, ← Matrix.weightedInner_def,
    matWeightedNormSq_neg] at hy
  have hcross : -a * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x -
      (d_coef ^ 2 / (4 * a)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v ≤
      d_coef * K.weightedInner x v := by
    have hmul := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ d_coef / 2)
    have h2 : (d_coef / 2) * ((2 * a / d_coef) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
        (2 * a / d_coef)⁻¹ * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v) =
        a * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x +
          (d_coef ^ 2 / (4 * a)) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v := by
      field_simp [ha.ne', hd_pos.ne']; ring
    linarith only [hmul, h2]
  have hQ_lb : ρ_max⁻¹ * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v ≤
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).weightedNormSq v := by
    simpa only [matWeightedNormSq_smul_mat] using
      matWeightedNormSq_le_of_le hspec.inv_rho_max_le_lapPinv v
  have hW_lb : b * (ρ_max⁻¹ + c) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v ≤
      b * (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q + c • K)).weightedNormSq v := by
    rw [matWeightedNormSq_add_mat, matWeightedNormSq_smul_mat]; nlinarith only [hb_pos, hQ_lb]
  have hcoef_nn : 0 ≤ b * (ρ_max⁻¹ + c) - d_coef ^ 2 / (4 * a) := by
    have hrmax := hspec.rho_max_pos
    have hident : b * (ρ_max⁻¹ + c) - d_coef ^ 2 / (4 * a) =
        (a * η / (4 * β * ρ_max)) * (4 - δ_1 ^ 2 * ρ_max * (η * β)) +
          a * η * γ * (δ_1 - 2) / (2 * β) + a * δ_1 * η ^ 2 / 2 := by
      dsimp only [b, c, d_coef]; field_simp [ha.ne', hβ.ne', hη.ne', hrmax.ne']; ring
    rw [hident]
    have h1 : 0 ≤ (a * η / (4 * β * ρ_max)) * (4 - δ_1 ^ 2 * ρ_max * (η * β)) :=
      mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ a * η * γ * (δ_1 - 2) / (2 * β) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha.le hη.le) hγ.le) (by linarith))
        (by positivity)
    linarith only [h1, h2, show 0 ≤ a * δ_1 * η ^ 2 / 2 by positivity]
  have hprod_nn := mul_nonneg hcoef_nn
    (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) v)
  have hmain_lb : globalObj f (netAvg x) ≤
      fspdaSaPointPotential a b c d_coef α η f gradf A R x lam := by
    rw [fspdaSaPointPotential_def]; linarith only [hcross, hW_lb, hprod_nn]
  exact ⟨hmain_lb, (hsmooth.le_globalObj hn (netAvg x)).trans hmain_lb⟩

private theorem potential_cv_le {a β η γ δ_1 α ρ_min c : ℝ}
    (ha : 0 < a) (hα0 : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 < ρ_min) (hδ8 : 8 ≤ δ_1)
    (hc_le : c ≤ δ_1 * γ)
    (h1 : 6 * α ≤ η * β * ρ_min) (h2 : 6 * δ_1 * γ * α ≤ η * β) (h3 : 3 * δ_1 * α ≤ 2 * η) :
    let b := a * η / β
    let d_coef := δ_1 * η * a
    a * (2 * η ^ 2) + b * (2 * α * (ρ_min⁻¹ + c)) + d_coef * ((α - η) / 2) ≤ -(a * η ^ 2) := by
  intro b d_coef
  have hb_pos : 0 < b := div_pos (mul_pos ha hη) hβ
  have hstep1 : b * (2 * α * (ρ_min⁻¹ + c)) ≤
      (a * η / β) * (2 * α * (ρ_min⁻¹ + δ_1 * γ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hb_pos.le
  have ht1 : 2 * α / (β * ρ_min) ≤ η / 3 := by
    rw [div_le_div_iff₀ (mul_pos hβ hρ) (by norm_num)]; linarith only [h1]
  have ht2 : 2 * δ_1 * γ * α / β ≤ η / 3 := by
    rw [div_le_div_iff₀ hβ (by norm_num)]; linarith only [h2]
  have ht3 : δ_1 * α / 2 ≤ η / 3 := by linarith only [h3]
  have ht4 : -(δ_1 * η / 2) ≤ -(4 * η) := by nlinarith only [hη, hδ8]
  have hexp : a * (2 * η ^ 2) + (a * η / β) * (2 * α * (ρ_min⁻¹ + δ_1 * γ)) +
      d_coef * ((α - η) / 2) =
      a * η * (2 * η + 2 * α / (β * ρ_min) + 2 * δ_1 * γ * α / β +
        δ_1 * α / 2 - δ_1 * η / 2) := by
    dsimp only [d_coef]; field_simp [hβ.ne', hρ.ne']; ring
  have hpar : 2 * η + 2 * α / (β * ρ_min) + 2 * δ_1 * γ * α / β +
      δ_1 * α / 2 - δ_1 * η / 2 ≤ -η := by linarith only [ht1, ht2, ht3, ht4]
  have hmul := mul_le_mul_of_nonneg_left hpar (mul_pos ha hη).le
  linarith only [hstep1, hexp, hmul, show a * η * (-η) = -(a * η ^ 2) by ring]

private theorem potential_cx_le {n : ℕ}
    {L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ c : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hρ : 0 < ρ_min) (hrmax : 0 < ρ_max) (hbrmax : 0 < bar_ρ_max)
    (hσA0 : 0 ≤ σ_A) (hc_le : c ≤ δ_1 * γ)
    (hvalid : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ) :
    let b := a * η / β
    let d_coef := δ_1 * η * a
    3 * α * L ^ 2 / (4 * (n : ℝ)) +
      a * (-(γ / 2) * ρ_min + α * (1 + 3 * L ^ 2)) +
      b * (2 * β ^ 2 * bar_ρ_max ^ 2 + 10 * α ^ 3 * L ^ 4 / η ^ 2) * (ρ_min⁻¹ + c) +
      d_coef * (β * ρ_max +
        (α + 3 * α ^ 2 * L ^ 2 + α * γ ^ 2 * σ_A ^ 2 + 20 * α ^ 3 * L ^ 4) / (2 * η) +
        η * β ^ 2 * ρ_max ^ 2 / 2) ≤ -(a * γ * ρ_min / 8) := by
  intro b d_coef
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases hvalid with ⟨hα0, hβ0, hη0, hγ0, hδ8, _, _, h4L2α, _, _, hγσA, _,
    hδ2_rmax, h64_br, h64_δ_br, h24_δ_rmax, _, _, _,
    h16_lin, h80_α, h80_δα, h6_L2, _, _, _⟩
  have hb_pos : 0 < b := div_pos (mul_pos ha hη0) hβ0
  have hd_pos : 0 < d_coef := mul_pos (mul_pos (by linarith only [hδ8]) hη0) ha
  have hrc_nn : 0 ≤ ρ_min⁻¹ + δ_1 * γ := add_nonneg (inv_nonneg.mpr hρ.le) (by positivity)
  have hαL2_le : α * L ^ 2 ≤ 1 / 4 := by linarith only [h4L2α]
  have hα2L4_le : α ^ 2 * L ^ 4 ≤ 1 / 16 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ α * L ^ 2) hαL2_le 2
    linarith only [hsq, show (α * L ^ 2) ^ 2 = α ^ 2 * L ^ 4 by ring,
      show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
  have h10α3 : 10 * α ^ 3 * L ^ 4 ≤ (5 / 2) * α := by
    have hmul := mul_le_mul_of_nonneg_left hα2L4_le (by positivity : 0 ≤ 10 * α)
    linarith only [hmul, show 10 * α * (α ^ 2 * L ^ 4) = 10 * α ^ 3 * L ^ 4 by ring,
      show 10 * α * (1 / 16 : ℝ) = (5 / 8) * α by ring, hα0]
  have hb_term : b * (2 * β ^ 2 * bar_ρ_max ^ 2 + 10 * α ^ 3 * L ^ 4 / η ^ 2) * (ρ_min⁻¹ + c) ≤
      a * ((2 * (η * β) * bar_ρ_max ^ 2 + 5 * α / (2 * η * β)) * (ρ_min⁻¹ + δ_1 * γ)) := by
    have hdiv := div_le_div_of_nonneg_right h10α3 (sq_nonneg η)
    have hmid : 2 * β ^ 2 * bar_ρ_max ^ 2 + 10 * α ^ 3 * L ^ 4 / η ^ 2 ≤
        2 * β ^ 2 * bar_ρ_max ^ 2 + (5 / 2) * α / η ^ 2 := by
      linarith only [hdiv, show (5 / 2) * α / η ^ 2 = ((5 / 2) * α) / η ^ 2 by ring]
    have hnn1 : 0 ≤ b * (2 * β ^ 2 * bar_ρ_max ^ 2 + 10 * α ^ 3 * L ^ 4 / η ^ 2) := by positivity
    have hstep_c := mul_le_mul_of_nonneg_left
      (by linarith only [hc_le] : ρ_min⁻¹ + c ≤ ρ_min⁻¹ + δ_1 * γ) hnn1
    have hstep_m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hb_pos.le) hrc_nn
    have h1 := hstep_c.trans hstep_m
    exact h1.trans_eq (by dsimp only [b]; field_simp [hβ0.ne', hη0.ne'])
  have hγσA_sq : γ ^ 2 * σ_A ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hγ0.le hσA0) hγσA 2
    linarith only [hsq, show (γ * σ_A) ^ 2 = γ ^ 2 * σ_A ^ 2 by ring,
      show (1 : ℝ) ^ 2 = 1 by norm_num]
  have hd_poly : α + 3 * α ^ 2 * L ^ 2 + α * γ ^ 2 * σ_A ^ 2 + 20 * α ^ 3 * L ^ 4 ≤ 8 * α := by
    have hm1 := mul_le_mul_of_nonneg_left hαL2_le (by positivity : 0 ≤ 3 * α)
    have hm2 := mul_le_mul_of_nonneg_left hγσA_sq hα0.le
    have hm3 := mul_le_mul_of_nonneg_left hα2L4_le (by positivity : 0 ≤ 20 * α)
    linarith only [hm1, hm2, hm3, hα0,
      show 3 * α * (α * L ^ 2) = 3 * α ^ 2 * L ^ 2 by ring,
      show 20 * α * (α ^ 2 * L ^ 4) = 20 * α ^ 3 * L ^ 4 by ring]
  have hηβ_rmax : (η * β) * ρ_max ≤ 1 := by
    have h64 : 64 ≤ δ_1 ^ 2 := by
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hδ8 2
      linarith only [hsq, show (8 : ℝ) ^ 2 = 64 by norm_num]
    have hmul := mul_le_mul_of_nonneg_right h64 (by positivity : 0 ≤ ρ_max * (η * β))
    linarith only [hmul, hδ2_rmax]
  have hd_term : d_coef * (β * ρ_max +
        (α + 3 * α ^ 2 * L ^ 2 + α * γ ^ 2 * σ_A ^ 2 + 20 * α ^ 3 * L ^ 4) / (2 * η) +
        η * β ^ 2 * ρ_max ^ 2 / 2) ≤
      a * (4 * δ_1 * α + (3 / 2) * δ_1 * (η * β) * ρ_max) := by
    have hsub1 := div_le_div_of_nonneg_right hd_poly (by positivity : 0 ≤ 2 * η)
    have hsub2 : η * β ^ 2 * ρ_max ^ 2 / 2 ≤ β * ρ_max / 2 := by
      have hsq : ((η * β) * ρ_max) ^ 2 ≤ (η * β) * ρ_max := by
        have hm := mul_le_mul_of_nonneg_left hηβ_rmax (by positivity : 0 ≤ (η * β) * ρ_max)
        linarith only [hm,
          show (η * β) * ρ_max * ((η * β) * ρ_max) = ((η * β) * ρ_max) ^ 2 by ring]
      have hdiv := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hη0.le)
      linarith only [hdiv,
        show η⁻¹ * ((η * β) * ρ_max) ^ 2 = η * β ^ 2 * ρ_max ^ 2 by field_simp [hη0.ne'],
        show η⁻¹ * ((η * β) * ρ_max) = β * ρ_max by field_simp [hη0.ne']]
    have hsum_d : β * ρ_max +
        (α + 3 * α ^ 2 * L ^ 2 + α * γ ^ 2 * σ_A ^ 2 + 20 * α ^ 3 * L ^ 4) / (2 * η) +
        η * β ^ 2 * ρ_max ^ 2 / 2 ≤ β * ρ_max + 8 * α / (2 * η) + β * ρ_max / 2 := by
      linarith only [hsub1, hsub2]
    exact (mul_le_mul_of_nonneg_left hsum_d hd_pos.le).trans_eq
      (by dsimp only [d_coef]; field_simp [hη0.ne']; ring)
  have hs1 : α * (1 + 3 * L ^ 2 + 4 * δ_1) ≤ γ * ρ_min / 16 := by linarith only [h16_lin]
  have hs2 : 2 * (η * β) * bar_ρ_max ^ 2 * ρ_min⁻¹ ≤ γ * ρ_min / 32 := by
    rw [show 2 * (η * β) * bar_ρ_max ^ 2 * ρ_min⁻¹ =
      (2 * (η * β) * bar_ρ_max ^ 2) / ρ_min by ring, div_le_div_iff₀ hρ (by norm_num)]
    linarith only [h64_br]
  have hs3 : 2 * δ_1 * γ * (η * β) * bar_ρ_max ^ 2 ≤ γ * ρ_min / 32 := by
    have hm := mul_le_mul_of_nonneg_left h64_δ_br hγ0.le
    linarith only [hm]
  have hs4 : (5 * α / (2 * η * β)) * ρ_min⁻¹ ≤ γ * ρ_min / 32 := by
    rw [show (5 * α / (2 * η * β)) * ρ_min⁻¹ = 5 * α / (2 * η * β * ρ_min) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h80_α]
  have hs5 : (5 * α / (2 * η * β)) * (δ_1 * γ) ≤ γ * ρ_min / 32 := by
    have hsub : 5 * δ_1 * α / (2 * η * β) ≤ ρ_min / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h80_δα]
    have hm := mul_le_mul_of_nonneg_left hsub hγ0.le
    linarith only [hm,
      show γ * (5 * δ_1 * α / (2 * η * β)) = (5 * α / (2 * η * β)) * (δ_1 * γ) by ring,
      show γ * (ρ_min / 32) = γ * ρ_min / 32 by ring]
  have hs6 : (3 / 2) * δ_1 * (η * β) * ρ_max ≤ γ * ρ_min / 16 := by linarith only [h24_δ_rmax]
  have ha_comb : a * (-(γ / 2) * ρ_min + α * (1 + 3 * L ^ 2)) +
      a * ((2 * (η * β) * bar_ρ_max ^ 2 + 5 * α / (2 * η * β)) * (ρ_min⁻¹ + δ_1 * γ)) +
      a * (4 * δ_1 * α + (3 / 2) * δ_1 * (η * β) * ρ_max) ≤ -(a * γ * ρ_min / 4) := by
    have hexp : ((2 * (η * β) * bar_ρ_max ^ 2 + 5 * α / (2 * η * β)) * (ρ_min⁻¹ + δ_1 * γ)) =
        2 * (η * β) * bar_ρ_max ^ 2 * ρ_min⁻¹ + 2 * δ_1 * γ * (η * β) * bar_ρ_max ^ 2 +
          (5 * α / (2 * η * β)) * ρ_min⁻¹ + (5 * α / (2 * η * β)) * (δ_1 * γ) := by ring
    have hsum : (-(γ / 2) * ρ_min + α * (1 + 3 * L ^ 2)) +
        ((2 * (η * β) * bar_ρ_max ^ 2 + 5 * α / (2 * η * β)) * (ρ_min⁻¹ + δ_1 * γ)) +
        (4 * δ_1 * α + (3 / 2) * δ_1 * (η * β) * ρ_max) ≤ -(γ * ρ_min / 4) := by
      linarith only [hs1, hs2, hs3, hs4, hs5, hs6, hexp]
    have hm := mul_le_mul_of_nonneg_left hsum ha.le
    linarith only [hm, show a * (-(γ * ρ_min / 4)) = -(a * γ * ρ_min / 4) by ring]
  have hdesc_term : 3 * α * L ^ 2 / (4 * (n : ℝ)) ≤ a * γ * ρ_min / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h6_L2]
  linarith only [hb_term, hd_term, ha_comb, hdesc_term]

private theorem potential_cgrad_le {n : ℕ} {L ρ_min a δ_1 α β η γ c : ℝ}
    (ha : 0 < a) (hα0 : 0 < α) (hβ0 : 0 < β) (hη0 : 0 < η) (hρ : 0 < ρ_min) (hc_le : c ≤ δ_1 * γ)
    (hq1 : 240 * a * (n : ℝ) * L ^ 2 * α ^ 2 ≤ η * β * ρ_min)
    (hq2 : 240 * a * δ_1 * γ * (n : ℝ) * L ^ 2 * α ^ 2 ≤ η * β)
    (hq3 : 240 * a * δ_1 * (n : ℝ) * L ^ 2 * α ^ 2 ≤ 1) :
    let b := a * η / β
    let d_coef := δ_1 * η * a;
    -(α / 4) + b * (5 * α ^ 3 / η ^ 2) * L ^ 2 * (ρ_min⁻¹ + c) * (2 * (n : ℝ)) +
      d_coef * (10 * α ^ 3 * L ^ 2 * (n : ℝ) / η) ≤ -(α / 8) := by
  intro b d_coef
  have hb_pos : 0 < b := div_pos (mul_pos ha hη0) hβ0
  have hstep_c : b * (5 * α ^ 3 / η ^ 2) * L ^ 2 * (ρ_min⁻¹ + c) * (2 * (n : ℝ)) ≤
      (a * η / β) * (5 * α ^ 3 / η ^ 2) * L ^ 2 * (ρ_min⁻¹ + δ_1 * γ) * (2 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hc_le]) (by positivity)) (by positivity)
  have hexp : (a * η / β) * (5 * α ^ 3 / η ^ 2) * L ^ 2 * (ρ_min⁻¹ + δ_1 * γ) * (2 * (n : ℝ)) +
      d_coef * (10 * α ^ 3 * L ^ 2 * (n : ℝ) / η) =
      10 * a * (n : ℝ) * L ^ 2 * α ^ 3 / (η * β * ρ_min) +
        10 * a * δ_1 * γ * (n : ℝ) * L ^ 2 * α ^ 3 / (η * β) +
        10 * a * δ_1 * (n : ℝ) * L ^ 2 * α ^ 3 := by
    dsimp only [d_coef]; field_simp [hβ0.ne', hη0.ne', hρ.ne']; ring
  have ht1 : 10 * a * (n : ℝ) * L ^ 2 * α ^ 3 / (η * β * ρ_min) ≤ α / 24 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hq1 hα0.le]
  have ht2 : 10 * a * δ_1 * γ * (n : ℝ) * L ^ 2 * α ^ 3 / (η * β) ≤ α / 24 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hq2 hα0.le]
  have ht3 : 10 * a * δ_1 * (n : ℝ) * L ^ 2 * α ^ 3 ≤ α / 24 := by
    linarith only [mul_le_mul_of_nonneg_left hq3 hα0.le]
  linarith only [hstep_c, hexp, ht1, ht2, ht3]

private theorem potential_noise_le {n : ℕ} {L ρ_min a δ_1 α β η γ c : ℝ}
    (ha : 0 < a) (hα0 : 0 < α) (hβ0 : 0 < β) (hη0 : 0 < η) (hρ : 0 < ρ_min) (hc_le : c ≤ δ_1 * γ) :
    let b := a * η / β
    let d_coef := δ_1 * η * a
    fspdaSaNoiseConst n L ρ_min a b c d_coef α η ≤
      L / 2 + a * (n : ℝ) ^ 2 +
        a * (n : ℝ) * α * L ^ 2 *
          (5 / (η * β * ρ_min) + 5 * δ_1 * γ / (η * β) + 5 * δ_1) +
        a * δ_1 * (n : ℝ) ^ 2 * α / 2 := by
  intro b d_coef
  rw [fspdaSaNoiseConst_def]
  have hb_pos : 0 < b := div_pos (mul_pos ha hη0) hβ0
  have h1 : b * (5 * (n : ℝ) * α * L ^ 2 / η ^ 2) * (ρ_min⁻¹ + c) ≤
      b * (5 * (n : ℝ) * α * L ^ 2 / η ^ 2) * (ρ_min⁻¹ + δ_1 * γ) :=
    mul_le_mul_of_nonneg_left (by linarith only [hc_le]) (by positivity)
  have hexp : L / 2 + a * (n : ℝ) ^ 2 +
      b * (5 * (n : ℝ) * α * L ^ 2 / η ^ 2) * (ρ_min⁻¹ + δ_1 * γ) +
      d_coef * (5 * (n : ℝ) * α * L ^ 2 / η + α * (n : ℝ) ^ 2 / (2 * η)) =
      L / 2 + a * (n : ℝ) ^ 2 +
        a * (n : ℝ) * α * L ^ 2 *
          (5 / (η * β * ρ_min) + 5 * δ_1 * γ / (η * β) + 5 * δ_1) +
        a * δ_1 * (n : ℝ) ^ 2 * α / 2 := by
    dsimp only [b, d_coef]; field_simp [hβ0.ne', hη0.ne', hρ.ne']; ring
  linarith only [h1, hexp]

/-- Sharp coupled Lyapunov potential lower bound, one-step conditional expectation descent
recursion, and stochastic-noise constant upper bound for `FSPDA-SA` under
`IsFspdaSaValidStepSizes`. -/
theorem fspdaSa_potential_step {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star ρ_min ρ_max bar_ρ_min bar_ρ_max σ_A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hspec : HasSpectralGap ρ_min ρ_max bar_ρ_min bar_ρ_max A (expectedMask P_a mask))
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (hvarA : HasBoundedGraphVar P_a mask A σ_A) (hn : 0 < n)
    {a δ_1 α β η γ : ℝ} (ha : 0 < a)
    (hvalid : IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α β η γ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    let R := expectedMask P_a mask
    let K := consensusMat n d
    let v := dualTrackVec α η gradf A x lam
    let b := a * η / β
    let d_coef := δ_1 * η * a
    let c := ((η * β + γ) * d_coef - 2 * η * γ * a) / (2 * β * b)
    (globalObj f (netAvg x) ≤ fspdaSaPointPotential a b c d_coef α η f gradf A R x lam ∧
      f_star ≤ fspdaSaPointPotential a b c d_coef α η f gradf A R x lam) ∧
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      fspdaSaPointPotential a b c d_coef α η f gradf A R
        (fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2))
        (fspdaSaDualStep β A x lam (mask ω.2)) ∂((Measure.pi P_i).prod P_a) ≤
      fspdaSaPointPotential a b c d_coef α η f gradf A R x lam -
        (α / 8) * ‖globalGrad gradf (netAvg x)‖ ^ 2 -
        (a * γ * ρ_min / 8) * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq x -
        a * η ^ 2 * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq v +
        fspdaSaNoiseConst n L ρ_min a b c d_coef α η * α ^ 2 * avgVar σ / (n : ℝ) ∧
    fspdaSaNoiseConst n L ρ_min a b c d_coef α η ≤
      L / 2 + a * (n : ℝ) ^ 2 +
        a * (n : ℝ) * α * L ^ 2 *
          (5 / (η * β * ρ_min) + 5 * δ_1 * γ / (η * β) + 5 * δ_1) +
        a * δ_1 * (n : ℝ) ^ 2 * α / 2 := by
  intro R K v b d_coef c
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA0 := hspec.netAvg_toEuclideanLin_transpose
  have hα_le1 := hvalid.alpha_le_one
  have hη_le1 := hvalid.eta_le_one
  have hvalid' := hvalid
  rcases hvalid' with ⟨hα0, hβ0, hη0, hγ0, hδ8, _, h4Lα, _, hγ_lap, hγ_var, _, hηβ_γ,
    hδ2_rmax, _, _, _, h6α, h6δγα, h3δα, _, _, _, _, hq1, hq2, hq3⟩
  obtain ⟨hb_pos, _, hc_pos, hc_le⟩ := potential_c_properties ha hβ0 hη0 hγ0 hδ8 hηβ_γ
  have hd_pos : 0 < d_coef := mul_pos (mul_pos (by linarith only [hδ8]) hη0) ha
  refine ⟨potential_pointwise_lower_bound (α := α) hsmooth hspec hn ha hβ0 hη0 hγ0 hδ8
      hδ2_rmax x lam, ?_,
    potential_noise_le (n := n) (L := L) ha hα0 hβ0 hη0 hspec.1 hc_le⟩
  let μ_step := (Measure.pi P_i).prod P_a
  let x_s : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω ↦ fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ω.1) (mask ω.2)
  let lam_s : (∀ i, Ξ_i i) × Ξ_a → EuclideanSpace ℝ (E × Fin d) :=
    fun ω ↦ fspdaSaDualStep β A x lam (mask ω.2)
  have hint1 := integrable_fspdaSa_globalObj_next (mask := mask) P_i P_a hsmooth hvar hn hA0
    α η γ x lam
  have hint2 := integrable_fspdaSa_consensus_next (A := A) P_i P_a hvar hvarA.1 α η γ x lam
  have hint3 := integrable_fspdaSa_dual_next P_i P_a hsmooth hvar hvarA.1 hn hA0 α β η γ c x lam
  have hint4 := integrable_fspdaSa_xv_inner_next P_i P_a hsmooth hvar hvarA.1 hn hA0 α β η γ x lam
  have hp12 : Integrable
      (fun ω ↦ globalObj f (netAvg (x_s ω)) +
        a * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (x_s ω))
      μ_step := hint1.add (hint2.const_mul a)
  have hp123 : Integrable
      (fun ω ↦ globalObj f (netAvg (x_s ω)) +
        a * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (x_s ω) +
        b * (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • K)).weightedNormSq
          (dualTrackVec α η gradf A (x_s ω) (lam_s ω)))
      μ_step := hp12.add (hint3.const_mul b)
  have hsplit_int : ∫ ω, fspdaSaPointPotential a b c d_coef α η f gradf A R (x_s ω) (lam_s ω)
      ∂μ_step =
      (∫ ω, globalObj f (netAvg (x_s ω)) ∂μ_step) +
        a * (∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (x_s ω) ∂μ_step) +
        b * (∫ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • K)).weightedNormSq
          (dualTrackVec α η gradf A (x_s ω) (lam_s ω)) ∂μ_step) +
        d_coef * (∫ ω, K.weightedInner (x_s ω)
          (dualTrackVec α η gradf A (x_s ω) (lam_s ω)) ∂μ_step) := by
    change ∫ ω, ((globalObj f (netAvg (x_s ω)) +
      a * (Matrix.toEuclideanCLM (𝕜 := ℝ) K).weightedNormSq (x_s ω) +
      b * (Matrix.toEuclideanCLM (𝕜 := ℝ) (lapPinv A R + c • K)).weightedNormSq
        (dualTrackVec α η gradf A (x_s ω) (lam_s ω))) +
      d_coef * K.weightedInner (x_s ω) (dualTrackVec α η gradf A (x_s ω) (lam_s ω))) ∂μ_step = _
    rw [integral_add hp123 (hint4.const_mul d_coef), integral_add hp12 (hint3.const_mul b),
      integral_add hint1 (hint2.const_mul a),
      integral_const_mul, integral_const_mul, integral_const_mul]
  change ∫ ω, fspdaSaPointPotential a b c d_coef α η f gradf A R (x_s ω) (lam_s ω) ∂μ_step ≤ _
  rw [hsplit_int]
  have hd1 := fspdaSa_descent_prod (mask := mask) P_i P_a hsmooth hvar hn hA0 hα0.le h4Lα η γ x lam
  have hd2 := mul_le_mul_of_nonneg_left
    (fspdaSa_consensus P_i P_a hsmooth hspec hvar hvarA hn hα0 hα_le1 hη0.ne' hγ0.le
      hγ_lap hγ_var x lam) ha.le
  have hd3 := mul_le_mul_of_nonneg_left
    (fspdaSa_dual_err (β := β) (γ := γ) P_i P_a hsmooth hspec hvar hvarA.1 hn hα0 hα_le1
      hη0.ne' hc_pos x lam)
    hb_pos.le
  have hd4 := mul_le_mul_of_nonneg_left
    (fspdaSa_xv_inner P_i P_a hsmooth hspec hvar hvarA hn hα0.le hα_le1 hβ0.le hη0 hη_le1
      hγ0.le hγ_lap x lam) hd_pos.le
  have hcross_cancel :
      a * (-2 * η * (K - γ • (Aᵀ * R * A)).weightedInner x v) +
        b * (2 * β * (K + c • (Aᵀ * R * A)).weightedInner v x) +
        d_coef * (K - (γ + η * β) • (Aᵀ * R * A)).weightedInner x v =
      d_coef * K.weightedInner x v := by
    have hsymm_Kc : (K + c • (Aᵀ * R * A)).IsSymm :=
      (isSymm_consensusMat n d).add (hspec.isSymm_lap.smul c)
    rw [matWeightedInner_comm hsymm_Kc v x, matWeightedInner_sub_mat, matWeightedInner_add_mat,
      matWeightedInner_sub_mat, matWeightedInner_smul_mat, matWeightedInner_smul_mat,
      matWeightedInner_smul_mat]
    dsimp only [b, c, d_coef]; field_simp [ha.ne', hβ0.ne', hη0.ne']; ring
  have hvar_ident :
      (α ^ 2 * L / (2 * (n : ℝ))) * avgVar σ + a * (α ^ 2 * (n : ℝ) * avgVar σ) +
        b * ((5 * α ^ 3 / η ^ 2) * L ^ 2 * (ρ_min⁻¹ + c) * avgVar σ) +
        d_coef * (((10 * α ^ 3 * L ^ 2 + α ^ 3 * (n : ℝ)) / (2 * η)) * avgVar σ) =
      fspdaSaNoiseConst n L ρ_min a b c d_coef α η * α ^ 2 * avgVar σ / (n : ℝ) := by
    rw [fspdaSaNoiseConst_def]; field_simp [hn_pos.ne', hη0.ne']; ring
  have hcv := mul_le_mul_of_nonneg_right
    (potential_cv_le ha hα0 hβ0 hη0 hspec.1 hδ8 hc_le h6α h6δγα h3δα)
    (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) v)
  have hcx := mul_le_mul_of_nonneg_right
    (potential_cx_le hn ha hspec.1 hspec.rho_max_pos hspec.bar_rho_max_pos hvarA.2.1 hc_le hvalid)
    (matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x)
  have hcgrad := mul_le_mul_of_nonneg_right
    (potential_cgrad_le ha hα0 hβ0 hη0 hspec.1 hc_le hq1 hq2 hq3)
    (sq_nonneg ‖globalGrad gradf (netAvg x)‖)
  have hF_def := fspdaSaPointPotential_def a b c d_coef α η f gradf A R x lam
  dsimp only [x_s, lam_s, μ_step, R, K, v] at hd1 hd2 hd3 hd4 hcross_cancel hcv hcx hcgrad hF_def ⊢
  linarith only [hd1, hd2, hd3, hd4, hcross_cancel, hvar_ident, hcv, hcx, hcgrad, hF_def]

/-! ### 3. Closed-Form Positive Step-Size Constructors -/

/-- Closed-form positive upper bound $\gamma_{\max}$ on the gossip step size $\gamma$ for
`FSPDA-SA` (using $2\sigma_A^2 + 1$ and $\sigma_A + 1$ so $\sigma_A = 0$ requires no case split). -/
def fspdaSaGammaMax (ρ_min ρ_max σ_A : ℝ) : ℝ :=
  min (ρ_min / ρ_max ^ 2) (min (ρ_min / (2 * σ_A ^ 2 + 1)) (1 / (σ_A + 1)))

/-- Definitional unfolding of `fspdaSaGammaMax`. -/
theorem fspdaSaGammaMax_def (ρ_min ρ_max σ_A : ℝ) :
    fspdaSaGammaMax ρ_min ρ_max σ_A =
      min (ρ_min / ρ_max ^ 2) (min (ρ_min / (2 * σ_A ^ 2 + 1)) (1 / (σ_A + 1))) := rfl

/-- Closed-form positive upper bound $\eta_{\max}$ on the dual step size $\eta$ (at $\beta = 1$)
given $\gamma$. -/
def fspdaSaEtaMax (ρ_min ρ_max bar_ρ_max δ_1 γ : ℝ) : ℝ :=
  min (min (2 / δ_1) (min γ (4 / (δ_1 ^ 2 * ρ_max))))
    (min (γ * ρ_min ^ 2 / (64 * bar_ρ_max ^ 2))
      (min (ρ_min / (64 * δ_1 * bar_ρ_max ^ 2)) (γ * ρ_min / (24 * δ_1 * ρ_max))))

/-- Definitional unfolding of `fspdaSaEtaMax`. -/
theorem fspdaSaEtaMax_def (ρ_min ρ_max bar_ρ_max δ_1 γ : ℝ) :
    fspdaSaEtaMax ρ_min ρ_max bar_ρ_max δ_1 γ =
      min (min (2 / δ_1) (min γ (4 / (δ_1 ^ 2 * ρ_max))))
        (min (γ * ρ_min ^ 2 / (64 * bar_ρ_max ^ 2))
          (min (ρ_min / (64 * δ_1 * bar_ρ_max ^ 2)) (γ * ρ_min / (24 * δ_1 * ρ_max)))) := rfl

/-- Closed-form positive upper bound $\alpha_{\max}$ on the primal step size $\alpha$ (at
$\beta = 1$) given $(\eta, \gamma)$ and potential weight $a$. -/
def fspdaSaAlphaMax (n : ℕ) (L ρ_min a δ_1 η γ : ℝ) : ℝ :=
  min (min (min (1 / (4 * L)) (1 / (4 * L ^ 2)))
      (min (min (η * ρ_min / (80 * δ_1)) (η / (6 * δ_1 * γ))) (2 * η / (3 * δ_1))))
    (min (min (γ * ρ_min / (16 * (1 + 3 * L ^ 2 + 4 * δ_1)))
        (min (γ * η * ρ_min ^ 2 / 80) (a * γ * (n : ℝ) * ρ_min / (6 * L ^ 2))))
      (min (Real.sqrt (η * ρ_min / (240 * a * (n : ℝ) * L ^ 2)))
        (min (Real.sqrt (η / (240 * a * δ_1 * γ * (n : ℝ) * L ^ 2)))
          (Real.sqrt (1 / (240 * a * δ_1 * (n : ℝ) * L ^ 2))))))

/-- Definitional unfolding of `fspdaSaAlphaMax`. -/
theorem fspdaSaAlphaMax_def (n : ℕ) (L ρ_min a δ_1 η γ : ℝ) :
    fspdaSaAlphaMax n L ρ_min a δ_1 η γ =
      min (min (min (1 / (4 * L)) (1 / (4 * L ^ 2)))
          (min (min (η * ρ_min / (80 * δ_1)) (η / (6 * δ_1 * γ))) (2 * η / (3 * δ_1))))
        (min (min (γ * ρ_min / (16 * (1 + 3 * L ^ 2 + 4 * δ_1)))
            (min (γ * η * ρ_min ^ 2 / 80) (a * γ * (n : ℝ) * ρ_min / (6 * L ^ 2))))
          (min (Real.sqrt (η * ρ_min / (240 * a * (n : ℝ) * L ^ 2)))
            (min (Real.sqrt (η / (240 * a * δ_1 * γ * (n : ℝ) * L ^ 2)))
              (Real.sqrt (1 / (240 * a * δ_1 * (n : ℝ) * L ^ 2)))))) := rfl

/-- Strict positivity of `fspdaSaGammaMax` for positive spectral bounds and $\sigma_A \ge 0$. -/
theorem fspdaSaGammaMax_pos {ρ_min ρ_max σ_A : ℝ}
    (hρ : 0 < ρ_min) (hrmax : 0 < ρ_max) (hσA : 0 ≤ σ_A) :
    0 < fspdaSaGammaMax ρ_min ρ_max σ_A := by
  rw [fspdaSaGammaMax_def]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Strict positivity of `fspdaSaEtaMax` for positive spectral bounds, $\delta_1 > 0$, and
$\gamma > 0$. -/
theorem fspdaSaEtaMax_pos {ρ_min ρ_max bar_ρ_max δ_1 γ : ℝ}
    (hρ : 0 < ρ_min) (hrmax : 0 < ρ_max) (hbrmax : 0 < bar_ρ_max) (hδ : 0 < δ_1) (hγ : 0 < γ) :
    0 < fspdaSaEtaMax ρ_min ρ_max bar_ρ_max δ_1 γ := by
  rw [fspdaSaEtaMax_def]
  exact lt_min (lt_min (by positivity) (lt_min hγ (by positivity)))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- Strict positivity of `fspdaSaAlphaMax` for $n > 0, L > 0, \rho_{\min} > 0, a > 0, \delta_1 > 0,
\eta > 0, \gamma > 0$. -/
theorem fspdaSaAlphaMax_pos {n : ℕ} {L ρ_min a δ_1 η γ : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hρ : 0 < ρ_min) (ha : 0 < a)
    (hδ : 0 < δ_1) (hη : 0 < η) (hγ : 0 < γ) :
    0 < fspdaSaAlphaMax n L ρ_min a δ_1 η γ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [fspdaSaAlphaMax_def]
  refine lt_min (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (by positivity)))
    (lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
      (lt_min (Real.sqrt_pos.mpr (by positivity))
        (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))))

/-- Any positive step sizes $(\alpha, \eta, \gamma)$ with $\beta = 1$ satisfying
$\gamma \le \mathrm{fspdaSaGammaMax}$, $\eta \le \mathrm{fspdaSaEtaMax}(\gamma)$, and
$\alpha \le \mathrm{fspdaSaAlphaMax}(\eta, \gamma)$ satisfy `IsFspdaSaValidStepSizes`. -/
theorem isFspdaSaValidStepSizes_of_le {n : ℕ} {L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α η γ : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hρ : 0 < ρ_min) (hrmax : 0 < ρ_max) (hbrmax : 0 < bar_ρ_max)
    (hσA : 0 ≤ σ_A) (ha : 0 < a) (hδ8 : 8 ≤ δ_1)
    (hγ0 : 0 < γ) (hγ_le : γ ≤ fspdaSaGammaMax ρ_min ρ_max σ_A)
    (hη0 : 0 < η) (hη_le : η ≤ fspdaSaEtaMax ρ_min ρ_max bar_ρ_max δ_1 γ)
    (hα0 : 0 < α) (hα_le : α ≤ fspdaSaAlphaMax n L ρ_min a δ_1 η γ) :
    IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α 1 η γ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < δ_1 := by linarith
  rw [fspdaSaGammaMax_def] at hγ_le; rw [fspdaSaEtaMax_def] at hη_le
  rw [fspdaSaAlphaMax_def] at hα_le
  have hγ1 := hγ_le.trans (min_le_left _ _)
  have hγ2 := hγ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ3 := hγ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη1 := hη_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη2 := hη_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη3 := hη_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hη4 := hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη5 := hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη6 := hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hα_l := hα_le.trans (min_le_left _ _)
  have hα_r := hα_le.trans (min_le_right _ _)
  have hα1 := hα_l.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα2 := hα_l.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα3 := hα_l.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hα4 := hα_l.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hα5 := hα_l.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα6 := hα_r.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα7 := hα_r.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα8 := hα_r.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hα9 := hα_r.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα10 := hα_r.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hα11 := hα_r.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h80δα : 80 * δ_1 * α ≤ η * 1 * ρ_min := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 80 * δ_1)).mp hα3]
  refine ⟨hα0, zero_lt_one, hη0, hγ0, hδ8,
    ?_, ?_, ?_, hγ1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h80δα, ?_, ?_, ?_, ?_⟩
  · linarith only [(le_div_iff₀ hδ_pos).mp hη1]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 4 * L)).mp hα1]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 4 * L ^ 2)).mp hα2]
  · nlinarith only [(le_div_iff₀ (by positivity : 0 < 2 * σ_A ^ 2 + 1)).mp hγ2, hγ0]
  · nlinarith only [(le_div_iff₀ (by positivity : 0 < σ_A + 1)).mp hγ3, hγ0]
  · linarith only [hη2]
  · linarith only [(le_div_iff₀ (by positivity : 0 < δ_1 ^ 2 * ρ_max)).mp hη3]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 64 * bar_ρ_max ^ 2)).mp hη4]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 64 * δ_1 * bar_ρ_max ^ 2)).mp hη5]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 24 * δ_1 * ρ_max)).mp hη6]
  · nlinarith only [h80δα, hδ8, hα0]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 6 * δ_1 * γ)).mp hα4]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 3 * δ_1)).mp hα5]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 16 * (1 + 3 * L ^ 2 + 4 * δ_1))).mp hα6]
  · linarith only [(le_div_iff₀ (by positivity : 0 < (80 : ℝ))).mp hα7]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 6 * L ^ 2)).mp hα8]
  · have hsq := (pow_le_pow_left₀ hα0.le hα9 2).trans_eq (Real.sq_sqrt (by positivity))
    linarith only [(le_div_iff₀ (by positivity : 0 < 240 * a * (n : ℝ) * L ^ 2)).mp hsq]
  · have hsq := (pow_le_pow_left₀ hα0.le hα10 2).trans_eq (Real.sq_sqrt (by positivity))
    linarith only [(le_div_iff₀ (by positivity : 0 < 240 * a * δ_1 * γ * (n : ℝ) * L ^ 2)).mp hsq]
  · have hsq := (pow_le_pow_left₀ hα0.le hα11 2).trans_eq (Real.sq_sqrt (by positivity))
    linarith only [(le_div_iff₀ (by positivity : 0 < 240 * a * δ_1 * (n : ℝ) * L ^ 2)).mp hsq]

/-- Non-vacuity and existence of positive coupled step sizes satisfying `IsFspdaSaValidStepSizes`
for any $n > 0$, $L > 0$, positive spectral parameters, $\sigma_A \ge 0$, $a > 0$, and
$\delta_1 \ge 8$. -/
theorem exists_isFspdaSaValidStepSizes {n : ℕ} {L ρ_min ρ_max bar_ρ_max σ_A a δ_1 : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hρ : 0 < ρ_min) (hrmax : 0 < ρ_max) (hbrmax : 0 < bar_ρ_max)
    (hσA : 0 ≤ σ_A) (ha : 0 < a) (hδ8 : 8 ≤ δ_1) :
    let γ := fspdaSaGammaMax ρ_min ρ_max σ_A
    let η := fspdaSaEtaMax ρ_min ρ_max bar_ρ_max δ_1 γ
    let α_max := fspdaSaAlphaMax n L ρ_min a δ_1 η γ
    0 < γ ∧ 0 < η ∧ 0 < α_max ∧
      ∀ α : ℝ, 0 < α → α ≤ α_max →
        IsFspdaSaValidStepSizes n L ρ_min ρ_max bar_ρ_max σ_A a δ_1 α 1 η γ := by
  intro γ η α_max
  have hγ := fspdaSaGammaMax_pos hρ hrmax hσA
  have hη := fspdaSaEtaMax_pos (δ_1 := δ_1) hρ hrmax hbrmax (by linarith) hγ
  have hα := fspdaSaAlphaMax_pos (δ_1 := δ_1) hn hL hρ ha (by linarith) hη hγ
  exact ⟨hγ, hη, hα, fun α hα0 hα_le ↦
    isFspdaSaValidStepSizes_of_le hn hL hρ hrmax hbrmax hσA ha hδ8
      hγ le_rfl hη le_rfl hα0 hα_le⟩

end Papers.arxiv_2410_18774

end
