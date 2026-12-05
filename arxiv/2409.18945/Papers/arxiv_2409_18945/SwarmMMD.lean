module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Wu Fung, Levon Nurbekyan, "Mean-Field
   Control Barrier Functions: A Framework for Real-Time Swarm Control", arXiv:2409.18945 (v1),
   https://arxiv.org/abs/2409.18945. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2409_18945.Invariance

/-!
# Swarm Avoidance and Swarm Tracking via Maximum Mean Discrepancy

Formalization of Section III-C ("Examples: Swarm avoidance and Swarm tracking") and the
empirical-measure / double-integrator specialization in Section IV of Samy Wu Fung and
Levon Nurbekyan, *Mean-Field Control Barrier Functions: A Framework for Real-Time Swarm Control*
(`arXiv:2409.18945v1`):

- **Squared Maximum Mean Discrepancy ($\mathrm{MMD}^2$)** (`eq:calH`, `main_v1.tex:471-477`):
  measure-valued and density-valued $\mathrm{MMD}^2$, symmetry, self-vanishing, and nonnegativity
  via reproducing kernel Hilbert space (`RKHS`) embeddings.
- **First variations of $\frac{1}{2}\mathrm{MMD}^2$** (`eq:MMD_Frechet`, `eq:delta_rho_calH`,
  `main_v1.tex:479-490`): directional Fréchet derivatives with respect to $\rho$ and
  $\rho^\dagger$.
- **Swarm avoidance MF-CBF** (`eq:calH`, `eq:partial_s_calH`, `eq:K_CBF_MMD`,
  `main_v1.tex:464-518`): barrier $\mathcal{H}_{\mathrm{avoid}}(s, \rho) =
  \frac{1}{2}\mathrm{MMD}^2(\rho, \rho^\dagger(s)) - \epsilon$, safe policy set
  $\mathcal{K}_{\mathrm{CBF}}^{\mathrm{avoid}}(s, \rho)$, and guaranteed separation
  $\frac{1}{2}\mathrm{MMD}^2(\rho(s), \rho^\dagger(s)) \ge \epsilon$.
- **Swarm tracking MF-CBF** (`eq:calH_tracking`, `eq:K_CBF_MMD_tracking`, `main_v1.tex:534-553`):
  barrier $\mathcal{H}_{\mathrm{track}}(s, \rho) =
  \epsilon - \frac{1}{2}\mathrm{MMD}^2(\rho, \rho^\dagger(s))$, safe policy set
  $\mathcal{K}_{\mathrm{CBF}}^{\mathrm{track}}(s, \rho)$, and guaranteed proximity
  $\frac{1}{2}\mathrm{MMD}^2(\rho(s), \rho^\dagger(s)) \le \epsilon$.
- **Empirical Dirac measures and double integrator dynamics** (`main_v1.tex:558-619`): exact
  equivalence between the $L^2(\rho)$ tracking cost and the discrete $\ell_2$ norm on empirical
  swarms $\rho = \frac{1}{N}\sum_{i=1}^N \delta_{z_i}$, control-affine structure of double
  integrator dynamics, and joint non-vacuity verification.

## Main declarations

- `Papers.arxiv_2409_18945.mmdSq` and `Papers.arxiv_2409_18945.mmdSqDensity`
- `Papers.arxiv_2409_18945.mmdSq_nonneg_of_rkhs`
- `Papers.arxiv_2409_18945.hasDerivAt_mmdSqDensity_left` and
  `Papers.arxiv_2409_18945.hasDerivAt_mmdSqDensity_right`
- `Papers.arxiv_2409_18945.swarmAvoidanceBarrier`,
  `Papers.arxiv_2409_18945.swarmAvoidanceDensityBarrier`,
  `Papers.arxiv_2409_18945.swarmAvoidanceSafePolicySet`,
  `Papers.arxiv_2409_18945.swarmAvoidance_guaranteed_separation`
- `Papers.arxiv_2409_18945.swarmTrackingBarrier`,
  `Papers.arxiv_2409_18945.swarmTrackingDensityBarrier`,
  `Papers.arxiv_2409_18945.swarmTrackingSafePolicySet`,
  `Papers.arxiv_2409_18945.swarmTracking_guaranteed_proximity`
- `Papers.arxiv_2409_18945.empiricalSwarmMeasure`,
  `Papers.arxiv_2409_18945.mfCbfTrackingCost_empiricalSwarmMeasure`,
  `Papers.arxiv_2409_18945.doubleIntegratorDynamics`

## Source correspondence

- `main_v1.tex:471-477` (`eq:calH`): `mmdSq`, `mmdSqDensity`, `swarmAvoidanceBarrier`,
  `swarmAvoidanceDensityBarrier`.
- `main_v1.tex:479-490` (`eq:MMD_Frechet`, `eq:delta_rho_calH`): `mmdFirstVar`,
  `hasDerivAt_mmdSqDensity_left`, `hasDerivAt_mmdSqDensity_right`.
- `main_v1.tex:492-517` (`eq:partial_s_calH1`, `eq:cont_eq_dagger`, `eq:partial_s_calH`,
  `eq:K_CBF_MMD`): `swarmAvoidanceTimePartial`, `swarmAvoidanceSafePolicySet`,
  `swarmAvoidanceSafePolicySet_eq_mfCbfDensitySafePolicySet`,
  `swarmAvoidance_guaranteed_separation`.
- `main_v1.tex:537-552` (`eq:calH_tracking`, `eq:K_CBF_MMD_tracking`): `swarmTrackingBarrier`,
  `swarmTrackingDensityBarrier`, `swarmTrackingSafePolicySet`,
  `swarmTrackingSafePolicySet_eq_mfCbfDensitySafePolicySet`,
  `swarmTracking_guaranteed_proximity`.
- `main_v1.tex:558-619` (Section IV empirical swarms & double integrator):
  `empiricalSwarmMeasure`, `mfCbfTrackingCost_empiricalSwarmMeasure`,
  `mmdSq_empiricalSwarmMeasure`, `doubleIntegratorDynamics`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2409_18945

/-! ### Maximum Mean Discrepancy ($\mathrm{MMD}^2$) and RKHS Representation -/

section MMD

/-- Squared Maximum Mean Discrepancy $\mathrm{MMD}^2(K, \mu, \nu)$ between measures $\mu, \nu$:
`∫ x, ∫ y, K x y dμ(y) dμ(x) - 2 * ∫ x, ∫ y, K x y dν(y) dμ(x) + ∫ x, ∫ y, K x y dν(y) dν(x)`. -/
noncomputable def mmdSq {E : Type*} [MeasurableSpace E]
    (K : E → E → ℝ) (μ ν : Measure E) : ℝ :=
  (∫ x, ∫ y, K x y ∂μ ∂μ) - 2 * (∫ x, ∫ y, K x y ∂ν ∂μ) + (∫ x, ∫ y, K x y ∂ν ∂ν)

/-- Definitional equality unfolding `mmdSq`. -/
theorem mmdSq_def {E : Type*} [MeasurableSpace E]
    (K : E → E → ℝ) (μ ν : Measure E) :
    mmdSq K μ ν =
      (∫ x, ∫ y, K x y ∂μ ∂μ) - 2 * (∫ x, ∫ y, K x y ∂ν ∂μ) + (∫ x, ∫ y, K x y ∂ν ∂ν) := rfl

/-- Squared MMD vanishes when `μ = ν`. -/
@[simp, grind =]
theorem mmdSq_self {E : Type*} [MeasurableSpace E]
    (K : E → E → ℝ) (μ : Measure E) :
    mmdSq K μ μ = 0 := by
  dsimp [mmdSq]
  ring

/-- Symmetry of `mmdSq` for symmetric kernels when Fubini swap holds. -/
theorem mmdSq_symm {E : Type*} [MeasurableSpace E]
    {K : E → E → ℝ} {μ ν : Measure E}
    (hK_symm : ∀ x y, K x y = K y x)
    (hfubini : (∫ x, ∫ y, K x y ∂ν ∂μ) = ∫ y, ∫ x, K x y ∂μ ∂ν) :
    mmdSq K μ ν = mmdSq K ν μ := by
  dsimp [mmdSq]
  have hcross : (∫ x, ∫ y, K x y ∂ν ∂μ) = ∫ y, ∫ x, K y x ∂μ ∂ν := by
    rw [hfubini]
    simp_rw [hK_symm]
  rw [hcross]
  ring

/-- Density-based squared Maximum Mean Discrepancy on `EuclideanSpace ℝ (Fin d)`:
`∫ x, ∫ y, K x y * (ρ x - ρDagger x) * (ρ y - ρDagger y)`. -/
noncomputable def mmdSqDensity {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, ∫ y, K x y * (ρ x - ρDagger x) * (ρ y - ρDagger y)

/-- Definitional equality unfolding `mmdSqDensity`. -/
theorem mmdSqDensity_def {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) :
    mmdSqDensity K ρ ρDagger =
      ∫ x, ∫ y, K x y * (ρ x - ρDagger x) * (ρ y - ρDagger y) := rfl

/-- Density squared MMD vanishes when `ρ = ρDagger`. -/
@[simp, grind =]
theorem mmdSqDensity_self {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    mmdSqDensity K ρ ρ = 0 := by
  simp [mmdSqDensity]

/-- Symmetry of `mmdSqDensity` for symmetric kernels `K(x, y) = K(y, x)`. -/
theorem mmdSqDensity_symm {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_symm : ∀ x y, K x y = K y x)
    (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) :
    mmdSqDensity K ρ ρDagger = mmdSqDensity K ρDagger ρ := by
  dsimp [mmdSqDensity]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [hK_symm x y]
  ring

/-- **RKHS Representation and Nonnegativity of $\mathrm{MMD}^2$ (`main_v1.tex:470-476`)**:
for any real reproducing kernel Hilbert space `RKHS ℝ H E ℝ` with scalar kernel
`K x y = RKHS.kernel H x y 1` and Bochner-integrable feature map `x ↦ RKHS.kerFun H x 1`
under `μ` and `ν`, `mmdSq K μ ν = ‖(∫ x, RKHS.kerFun H x 1 ∂μ) - (∫ x, RKHS.kerFun H x 1 ∂ν)‖^2`,
and in particular `0 ≤ mmdSq K μ ν`. -/
theorem mmdSq_eq_norm_sub_sq_of_rkhs {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H E ℝ] [MeasurableSpace E]
    {μ ν : Measure E}
    (hμ : Integrable (fun x ↦ RKHS.kerFun H x (1 : ℝ)) μ)
    (hν : Integrable (fun x ↦ RKHS.kerFun H x (1 : ℝ)) ν) :
    mmdSq (fun x y ↦ RKHS.kernel H x y (1 : ℝ)) μ ν =
      ‖(∫ x, RKHS.kerFun H x (1 : ℝ) ∂μ) - (∫ x, RKHS.kerFun H x (1 : ℝ) ∂ν)‖ ^ 2 := by
  have hker : ∀ x y : E, RKHS.kernel H x y (1 : ℝ) =
      ⟪RKHS.kerFun H x (1 : ℝ), RKHS.kerFun H y (1 : ℝ)⟫_ℝ := by
    intro x y
    have h1 := RKHS.kernel_inner H x y (1 : ℝ) (1 : ℝ)
    rw [RCLike.inner_apply, real_inner_comm] at h1
    simpa [starRingEnd_apply] using h1
  have hpair : ∀ (α β : Measure E),
      Integrable (fun x ↦ RKHS.kerFun H x (1 : ℝ)) α →
      Integrable (fun x ↦ RKHS.kerFun H x (1 : ℝ)) β →
      (∫ x, ∫ y, RKHS.kernel H x y (1 : ℝ) ∂β ∂α) =
        ⟪∫ x, RKHS.kerFun H x (1 : ℝ) ∂α, ∫ y, RKHS.kerFun H y (1 : ℝ) ∂β⟫_ℝ := by
    intro α β hα hβ
    simp_rw [hker]
    have hinner_y : ∀ x : E, (∫ y, ⟪RKHS.kerFun H x (1 : ℝ), RKHS.kerFun H y (1 : ℝ)⟫_ℝ ∂β) =
        ⟪RKHS.kerFun H x (1 : ℝ), ∫ y, RKHS.kerFun H y (1 : ℝ) ∂β⟫_ℝ := by
      intro x
      exact (innerSL ℝ (RKHS.kerFun H x (1 : ℝ))).integral_comp_comm hβ
    simp_rw [hinner_y]
    have hinner_x :
        (∫ x, ⟪RKHS.kerFun H x (1 : ℝ), ∫ y, RKHS.kerFun H y (1 : ℝ) ∂β⟫_ℝ ∂α) =
          ⟪∫ x, RKHS.kerFun H x (1 : ℝ) ∂α, ∫ y, RKHS.kerFun H y (1 : ℝ) ∂β⟫_ℝ := by
      conv_lhs =>
        arg 2
        ext x
        rw [real_inner_comm, ← innerSL_apply_apply ℝ (∫ y, RKHS.kerFun H y (1 : ℝ) ∂β)]
      rw [(innerSL ℝ (∫ y, RKHS.kerFun H y (1 : ℝ) ∂β)).integral_comp_comm hα,
        innerSL_apply_apply, real_inner_comm]
    exact hinner_x
  rw [mmdSq_def, hpair μ μ hμ hμ, hpair μ ν hμ hν, hpair ν ν hν hν, norm_sub_sq_real,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `mmdSq` for any positive-definite reproducing kernel. -/
theorem mmdSq_nonneg_of_rkhs {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H E ℝ] [MeasurableSpace E]
    {μ ν : Measure E}
    (hμ : Integrable (fun x ↦ RKHS.kerFun H x (1 : ℝ)) μ)
    (hν : Integrable (fun x ↦ RKHS.kerFun H x (1 : ℝ)) ν) :
    0 ≤ mmdSq (fun x y ↦ RKHS.kernel H x y (1 : ℝ)) μ ν := by
  rw [mmdSq_eq_norm_sub_sq_of_rkhs hμ hν]
  exact sq_nonneg _

end MMD

/-! ### First Variations of $\frac{1}{2}\mathrm{MMD}^2$ (`eq:MMD_Frechet`, `eq:delta_rho_calH`) -/

section MMDFrechet

/-- First variation potential
`δ_ρ (1/2 MMD^2(ρ, ρDagger))(x) = ∫ y, K(x, y)(ρ(y) - ρDagger(y)) dy`. -/
noncomputable def mmdFirstVar {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, K x y * (ρ y - ρDagger y)

/-- Definitional equality unfolding `mmdFirstVar`. -/
theorem mmdFirstVar_def {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mmdFirstVar K ρ ρDagger x = ∫ y, K x y * (ρ y - ρDagger y) := rfl

/-- Evaluation lemma for `mmdFirstVar`. -/
@[simp, grind =]
theorem mmdFirstVar_apply {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mmdFirstVar K ρ ρDagger x = ∫ y, K x y * (ρ y - ρDagger y) := rfl

/-- Exact quadratic expansion of `1/2 MMD^2(ρ + ε η, ρDagger)` for symmetric kernels `K`:
`1/2 MMD^2(ρ + ε η, ρDagger) = 1/2 MMD^2(ρ, ρDagger) + ε ∫ δ_ρ(1/2 MMD^2)(x) η(x) dx
+ ε^2 / 2 MMD^2(η, 0)`. -/
theorem half_mmdSqDensity_add_smul_left {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_symm : ∀ x y, K x y = K y x)
    {ρ ρDagger η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint0 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * (ρ p.1 - ρDagger p.1) * (ρ p.2 - ρDagger p.2)))
    (hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * (ρ p.2 - ρDagger p.2) * η p.1))
    (hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * η p.1 * η p.2))
    (ε : ℝ) :
    mmdSqDensity K (fun x ↦ ρ x + ε * η x) ρDagger / 2 =
      mmdSqDensity K ρ ρDagger / 2 +
        ε * (∫ x, mmdFirstVar K ρ ρDagger x * η x) +
        ε ^ 2 * (mmdSqDensity K η 0 / 2) := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
      volume.prod volume :=
    (Measure.volume_eq_prod (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).symm
  have hint1_swap : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * (ρ p.1 - ρDagger p.1) * η p.2) := by
    have hsw := hint1.swap
    have heq : ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K p.1 p.2 * (ρ p.2 - ρDagger p.2) * η p.1) ∘ Prod.swap) =
        fun p ↦ K p.1 p.2 * (ρ p.1 - ρDagger p.1) * η p.2 := by
      ext p
      simp [hK_symm p.2 p.1]
    rw [heq] at hsw
    exact hsw
  have hswap : (∫ x, ∫ y, K x y * (ρ x - ρDagger x) * η y) =
      ∫ x, ∫ y, K x y * (ρ y - ρDagger y) * η x := by
    rw [← integral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * (ρ p.1 - ρDagger p.1) * η p.2) (hvol ▸ hint1_swap), ← hvol]
    have hprod_eq : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        K p.1 p.2 * (ρ p.1 - ρDagger p.1) * η p.2) =
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          K p.2 p.1 * (ρ p.2 - ρDagger p.2) * η p.1 := by
      rw [hvol]
      have hcomp := (Measure.measurePreserving_swap
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).integral_comp
        (MeasurableEquiv.prodComm
          (α := EuclideanSpace ℝ (Fin d))
          (β := EuclideanSpace ℝ (Fin d))).measurableEmbedding
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          K p.2 p.1 * (ρ p.2 - ρDagger p.2) * η p.1)
      simpa only [Prod.fst_swap, Prod.snd_swap] using hcomp
    rw [hprod_eq]
    have hsymm_fn : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K p.2 p.1 * (ρ p.2 - ρDagger p.2) * η p.1) =
        fun p ↦ K p.1 p.2 * (ρ p.2 - ρDagger p.2) * η p.1 := by
      ext p
      rw [hK_symm p.2 p.1]
    rw [hsymm_fn, hvol, integral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * (ρ p.2 - ρDagger p.2) * η p.1) (hvol ▸ hint1)]
  have h1 : (∫ x, ∫ y, K x y * (ρ x + ε * η x - ρDagger x) * (ρ y + ε * η y - ρDagger y)) =
      (∫ x, ∫ y, K x y * (ρ x - ρDagger x) * (ρ y - ρDagger y)) +
        ε * (∫ x, ∫ y, K x y * (ρ x - ρDagger x) * η y) +
        ε * (∫ x, ∫ y, K x y * (ρ y - ρDagger y) * η x) +
        ε ^ 2 * (∫ x, ∫ y, K x y * η x * η y) := by
    have hf1_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ε * (K p.1 p.2 * (ρ p.1 - ρDagger p.1) * η p.2)) := hint1_swap.const_mul ε
    have hf2_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ε * (K p.1 p.2 * (ρ p.2 - ρDagger p.2) * η p.1)) := hint1.const_mul ε
    have hf3_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ε ^ 2 * (K p.1 p.2 * η p.1 * η p.2)) := hint2.const_mul (ε ^ 2)
    have hpoint : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K p.1 p.2 * (ρ p.1 + ε * η p.1 - ρDagger p.1) * (ρ p.2 + ε * η p.2 - ρDagger p.2)) =
        fun p ↦ (K p.1 p.2 * (ρ p.1 - ρDagger p.1) * (ρ p.2 - ρDagger p.2)) +
          ((ε * (K p.1 p.2 * (ρ p.1 - ρDagger p.1) * η p.2)) +
          ((ε * (K p.1 p.2 * (ρ p.2 - ρDagger p.2) * η p.1)) +
            (ε ^ 2 * (K p.1 p.2 * η p.1 * η p.2)))) := by
      ext p
      ring
    have hint_all : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K p.1 p.2 * (ρ p.1 + ε * η p.1 - ρDagger p.1) *
          (ρ p.2 + ε * η p.2 - ρDagger p.2)) := by
      rw [hpoint]
      exact hint0.add (hf1_int.add (hf2_int.add hf3_int))
    have hsum_prod :
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          K p.1 p.2 * (ρ p.1 + ε * η p.1 - ρDagger p.1) * (ρ p.2 + ε * η p.2 - ρDagger p.2)) =
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          K p.1 p.2 * (ρ p.1 - ρDagger p.1) * (ρ p.2 - ρDagger p.2)) +
        ε * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          K p.1 p.2 * (ρ p.1 - ρDagger p.1) * η p.2) +
        ε * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          K p.1 p.2 * (ρ p.2 - ρDagger p.2) * η p.1) +
        ε ^ 2 * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          K p.1 p.2 * η p.1 * η p.2) := by
      have ha1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (ε * (K p.1 p.2 * (ρ p.1 - ρDagger p.1) * η p.2)) +
            ((ε * (K p.1 p.2 * (ρ p.2 - ρDagger p.2) * η p.1)) +
              (ε ^ 2 * (K p.1 p.2 * η p.1 * η p.2)))) volume :=
        hf1_int.add (hf2_int.add hf3_int)
      have ha2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (ε * (K p.1 p.2 * (ρ p.2 - ρDagger p.2) * η p.1)) +
            (ε ^ 2 * (K p.1 p.2 * η p.1 * η p.2))) volume :=
        hf2_int.add hf3_int
      rw [hpoint, integral_add hint0 ha1, integral_add hf1_int ha2, integral_add hf2_int hf3_int,
        integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    rw [← integral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K p.1 p.2 * (ρ p.1 + ε * η p.1 - ρDagger p.1) * (ρ p.2 + ε * η p.2 - ρDagger p.2))
        (hvol ▸ hint_all), ← hvol, hsum_prod, hvol,
      integral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K p.1 p.2 * (ρ p.1 - ρDagger p.1) * (ρ p.2 - ρDagger p.2)) (hvol ▸ hint0),
      integral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K p.1 p.2 * (ρ p.1 - ρDagger p.1) * η p.2) (hvol ▸ hint1_swap),
      integral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K p.1 p.2 * (ρ p.2 - ρDagger p.2) * η p.1) (hvol ▸ hint1),
      integral_prod (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        K p.1 p.2 * η p.1 * η p.2) (hvol ▸ hint2)]
  have hvar : (∫ x, mmdFirstVar K ρ ρDagger x * η x) =
      ∫ x, ∫ y, K x y * (ρ y - ρDagger y) * η x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [mmdFirstVar]
    rw [← integral_mul_const]
  dsimp only [mmdSqDensity]
  simp only [Pi.zero_apply, sub_zero]
  rw [h1, hswap, hvar]
  ring

/-- **First variation of $\frac{1}{2}\mathrm{MMD}^2(\rho, \rho^\dagger)$ with respect to $\rho$
(`eq:MMD_Frechet`, `main_v1.tex:481`)**:
`d/dε |_{ε=0} 1/2 MMD^2(ρ + ε η, ρDagger) = ∫ (∫ K(x, y)(ρ(y) - ρDagger(y)) dy) η(x) dx`. -/
theorem hasDerivAt_mmdSqDensity_left {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_symm : ∀ x y, K x y = K y x)
    {ρ ρDagger η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint0 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * (ρ p.1 - ρDagger p.1) * (ρ p.2 - ρDagger p.2)))
    (hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * (ρ p.2 - ρDagger p.2) * η p.1))
    (hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * η p.1 * η p.2)) :
    HasDerivAt (fun ε ↦ mmdSqDensity K (fun x ↦ ρ x + ε * η x) ρDagger / 2)
      (∫ x, mmdFirstVar K ρ ρDagger x * η x) 0 := by
  have heq : (fun ε ↦ mmdSqDensity K (fun x ↦ ρ x + ε * η x) ρDagger / 2) =
      (fun ε : ℝ ↦ mmdSqDensity K ρ ρDagger / 2 +
        ε * (∫ x, mmdFirstVar K ρ ρDagger x * η x)) +
      (fun ε : ℝ ↦ ε ^ 2 * (mmdSqDensity K η 0 / 2)) := by
    ext ε
    exact half_mmdSqDensity_add_smul_left hK_symm hint0 hint1 hint2 ε
  rw [heq]
  have hd1 : HasDerivAt (fun ε : ℝ ↦ mmdSqDensity K ρ ρDagger / 2 +
      ε * (∫ x, mmdFirstVar K ρ ρDagger x * η x))
      (∫ x, mmdFirstVar K ρ ρDagger x * η x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ x, mmdFirstVar K ρ ρDagger x * η x)).const_add
      (mmdSqDensity K ρ ρDagger / 2)
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * (mmdSqDensity K η 0 / 2)) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (mmdSqDensity K η 0 / 2))
  simpa using hd1.add hd2

/-- **First variation of $\frac{1}{2}\mathrm{MMD}^2(\rho, \rho^\dagger)$ with respect to
$\rho^\dagger$ (`eq:MMD_Frechet`, `main_v1.tex:482`)**:
`d/dε |_{ε=0} 1/2 MMD^2(ρ, ρDagger + ε η) = ∫ (∫ K(x, y)(ρDagger(y) - ρ(y)) dy) η(x) dx`. -/
theorem hasDerivAt_mmdSqDensity_right {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_symm : ∀ x y, K x y = K y x)
    {ρ ρDagger η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint0 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * (ρDagger p.1 - ρ p.1) * (ρDagger p.2 - ρ p.2)))
    (hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * (ρDagger p.2 - ρ p.2) * η p.1))
    (hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      K p.1 p.2 * η p.1 * η p.2)) :
    HasDerivAt (fun ε ↦ mmdSqDensity K ρ (fun x ↦ ρDagger x + ε * η x) / 2)
      (∫ x, mmdFirstVar K ρDagger ρ x * η x) 0 := by
  have heq : (fun ε ↦ mmdSqDensity K ρ (fun x ↦ ρDagger x + ε * η x) / 2) =
      fun ε ↦ mmdSqDensity K (fun x ↦ ρDagger x + ε * η x) ρ / 2 := by
    ext ε
    rw [mmdSqDensity_symm hK_symm]
  rw [heq]
  exact hasDerivAt_mmdSqDensity_left hK_symm hint0 hint1 hint2

end MMDFrechet

/-! ### Swarm Avoidance and Swarm Tracking MF-CBFs (`eq:calH`–`eq:K_CBF_MMD_tracking`) -/

section SwarmExamples

/-- **Swarm avoidance barrier (`eq:calH`, `main_v1.tex:471`, measure-valued form)**:
`H_avoid(ρ, ρDagger) = 1/2 MMD^2(K, ρ, ρDagger) - ε`. -/
noncomputable def swarmAvoidanceBarrier {E : Type*} [MeasurableSpace E]
    (K : E → E → ℝ) (ε : ℝ) (ρ ρDagger : Measure E) : ℝ :=
  mmdSq K ρ ρDagger / 2 - ε

/-- Definitional equality unfolding `swarmAvoidanceBarrier`. -/
theorem swarmAvoidanceBarrier_def {E : Type*} [MeasurableSpace E]
    (K : E → E → ℝ) (ε : ℝ) (ρ ρDagger : Measure E) :
    swarmAvoidanceBarrier K ε ρ ρDagger = mmdSq K ρ ρDagger / 2 - ε := rfl

/-- Nonnegativity of `swarmAvoidanceBarrier` is equivalent to `ε ≤ 1/2 MMD^2(K, ρ, ρDagger)`. -/
theorem swarmAvoidanceBarrier_nonneg_iff {E : Type*} [MeasurableSpace E]
    {K : E → E → ℝ} {ε : ℝ} {ρ ρDagger : Measure E} :
    0 ≤ swarmAvoidanceBarrier K ε ρ ρDagger ↔ ε ≤ mmdSq K ρ ρDagger / 2 := by
  simp [swarmAvoidanceBarrier]

/-- **Swarm tracking barrier (`eq:calH_tracking`, `main_v1.tex:537`, measure-valued form)**:
`H_track(ρ, ρDagger) = ε - 1/2 MMD^2(K, ρ, ρDagger)`. -/
noncomputable def swarmTrackingBarrier {E : Type*} [MeasurableSpace E]
    (K : E → E → ℝ) (ε : ℝ) (ρ ρDagger : Measure E) : ℝ :=
  ε - mmdSq K ρ ρDagger / 2

/-- Definitional equality unfolding `swarmTrackingBarrier`. -/
theorem swarmTrackingBarrier_def {E : Type*} [MeasurableSpace E]
    (K : E → E → ℝ) (ε : ℝ) (ρ ρDagger : Measure E) :
    swarmTrackingBarrier K ε ρ ρDagger = ε - mmdSq K ρ ρDagger / 2 := rfl

/-- `swarmTrackingBarrier` is the negation of `swarmAvoidanceBarrier` (`main_v1.tex:536`). -/
theorem swarmTrackingBarrier_eq_neg_swarmAvoidanceBarrier {E : Type*} [MeasurableSpace E]
    (K : E → E → ℝ) (ε : ℝ) (ρ ρDagger : Measure E) :
    swarmTrackingBarrier K ε ρ ρDagger = -swarmAvoidanceBarrier K ε ρ ρDagger := by
  dsimp [swarmTrackingBarrier, swarmAvoidanceBarrier]
  ring

/-- Nonnegativity of `swarmTrackingBarrier` is equivalent to `1/2 MMD^2(K, ρ, ρDagger) ≤ ε`. -/
theorem swarmTrackingBarrier_nonneg_iff {E : Type*} [MeasurableSpace E]
    {K : E → E → ℝ} {ε : ℝ} {ρ ρDagger : Measure E} :
    0 ≤ swarmTrackingBarrier K ε ρ ρDagger ↔ mmdSq K ρ ρDagger / 2 ≤ ε := by
  simp [swarmTrackingBarrier]

/-- **Swarm avoidance barrier (`eq:calH`, `main_v1.tex:471`, Euclidean density form)**:
`H_avoid(ρ, ρDagger) = 1/2 MMD_dens^2(K, ρ, ρDagger) - ε`. -/
noncomputable def swarmAvoidanceDensityBarrier {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  mmdSqDensity K ρ ρDagger / 2 - ε

/-- Definitional equality unfolding `swarmAvoidanceDensityBarrier`. -/
theorem swarmAvoidanceDensityBarrier_def {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) :
    swarmAvoidanceDensityBarrier K ε ρ ρDagger = mmdSqDensity K ρ ρDagger / 2 - ε := rfl

/-- Nonnegativity of `swarmAvoidanceDensityBarrier` is equivalent to
`ε ≤ 1/2 MMD_dens^2(K, ρ, ρDagger)`. -/
theorem swarmAvoidanceDensityBarrier_nonneg_iff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ} {ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ} :
    0 ≤ swarmAvoidanceDensityBarrier K ε ρ ρDagger ↔ ε ≤ mmdSqDensity K ρ ρDagger / 2 := by
  simp [swarmAvoidanceDensityBarrier]

/-- **Swarm tracking barrier (`eq:calH_tracking`, `main_v1.tex:537`, Euclidean density form)**:
`H_track(ρ, ρDagger) = ε - 1/2 MMD_dens^2(K, ρ, ρDagger)`. -/
noncomputable def swarmTrackingDensityBarrier {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ε - mmdSqDensity K ρ ρDagger / 2

/-- Definitional equality unfolding `swarmTrackingDensityBarrier`. -/
theorem swarmTrackingDensityBarrier_def {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) :
    swarmTrackingDensityBarrier K ε ρ ρDagger = ε - mmdSqDensity K ρ ρDagger / 2 := rfl

/-- `swarmTrackingDensityBarrier` is the negation of `swarmAvoidanceDensityBarrier`. -/
theorem swarmTrackingDensityBarrier_eq_neg_swarmAvoidanceDensityBarrier {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) :
    swarmTrackingDensityBarrier K ε ρ ρDagger =
      -swarmAvoidanceDensityBarrier K ε ρ ρDagger := by
  dsimp [swarmTrackingDensityBarrier, swarmAvoidanceDensityBarrier]
  ring

/-- Nonnegativity of `swarmTrackingDensityBarrier` is equivalent to
`1/2 MMD_dens^2(K, ρ, ρDagger) ≤ ε`. -/
theorem swarmTrackingDensityBarrier_nonneg_iff {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ} {ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ} :
    0 ≤ swarmTrackingDensityBarrier K ε ρ ρDagger ↔ mmdSqDensity K ρ ρDagger / 2 ≤ ε := by
  simp [swarmTrackingDensityBarrier]

/-- Explicit time partial derivative `∂_s H_avoid(s, ρ)` along
`∂_s ρDagger + div(ρDagger vDagger) = 0` (`eq:partial_s_calH`, `main_v1.tex:503-508`):
`∫∫ ⟪∇_x K(x, y), vDagger(s, x)⟫ (ρDagger(s, y) - ρ(y)) ρDagger(s, x) dx dy`. -/
noncomputable def swarmAvoidanceTimePartial {d : ℕ}
    (gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρDagger : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) : ℝ :=
  ∫ x, ∫ y, ⟪gradXK x y, vDagger s x⟫_ℝ * (ρDagger s y - ρ y) * ρDagger s x

/-- Definitional equality unfolding `swarmAvoidanceTimePartial`. -/
theorem swarmAvoidanceTimePartial_def {d : ℕ}
    (gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρDagger : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ) :
    swarmAvoidanceTimePartial gradXK ρ ρDagger vDagger s =
      ∫ x, ∫ y, ⟪gradXK x y, vDagger s x⟫_ℝ * (ρDagger s y - ρ y) * ρDagger s x := rfl

/-- **Swarm avoidance MF-CBF safe policy set (`eq:K_CBF_MMD`, `main_v1.tex:510-517`)**:
policies `q` satisfying
`∫∫ ⟪∇_x K(x, y), f(s, x, q(x))⟫ (ρ(y) - ρDagger(s, y)) ρ(x) dx dy
+ ∫∫ ⟪∇_x K(x, y), vDagger(s, x)⟫ (ρDagger(s, y) - ρ(y)) ρDagger(s, x) dx dy
+ α(1/2 MMD^2(ρ, ρDagger(s)) - ε) ≥ 0`. -/
noncomputable def swarmAvoidanceSafePolicySet {d : ℕ} {F : Type*}
    (gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d))
    (vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ → ℝ) (s : ℝ)
    (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → F) :=
  {q | 0 ≤
    (∫ x, ∫ y, ⟪gradXK x y, f s x (q x)⟫_ℝ * (ρ y - ρDagger y) * ρ x) +
    (∫ x, ∫ y, ⟪gradXK x y, vDagger s x⟫_ℝ * (ρDagger y - ρ y) * ρDagger x) +
    α (swarmAvoidanceDensityBarrier K ε ρ ρDagger)}

/-- Definitional equality unfolding `swarmAvoidanceSafePolicySet`. -/
theorem swarmAvoidanceSafePolicySet_def {d : ℕ} {F : Type*}
    (gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d))
    (vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ → ℝ) (s : ℝ)
    (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) :
    swarmAvoidanceSafePolicySet gradXK K ε f vDagger α s ρ ρDagger =
      {q | 0 ≤
        (∫ x, ∫ y, ⟪gradXK x y, f s x (q x)⟫_ℝ * (ρ y - ρDagger y) * ρ x) +
        (∫ x, ∫ y, ⟪gradXK x y, vDagger s x⟫_ℝ * (ρDagger y - ρ y) * ρDagger x) +
        α (swarmAvoidanceDensityBarrier K ε ρ ρDagger)} := rfl

/-- Membership characterization for `swarmAvoidanceSafePolicySet`. -/
@[simp, grind =]
theorem mem_swarmAvoidanceSafePolicySet_iff {d : ℕ} {F : Type*}
    {gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d)}
    {vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → ℝ} {s : ℝ}
    {ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → F} :
    q ∈ swarmAvoidanceSafePolicySet gradXK K ε f vDagger α s ρ ρDagger ↔
      0 ≤
        (∫ x, ∫ y, ⟪gradXK x y, f s x (q x)⟫_ℝ * (ρ y - ρDagger y) * ρ x) +
        (∫ x, ∫ y, ⟪gradXK x y, vDagger s x⟫_ℝ * (ρDagger y - ρ y) * ρDagger x) +
        α (swarmAvoidanceDensityBarrier K ε ρ ρDagger) := Iff.rfl

/-- **Swarm tracking MF-CBF safe policy set (`eq:K_CBF_MMD_tracking`, `main_v1.tex:545-552`)**:
policies `q` satisfying
`∫∫ ⟪∇_x K(x, y), f(s, x, q(x))⟫ (ρ(y) - ρDagger(s, y)) ρ(x) dx dy
+ ∫∫ ⟪∇_x K(x, y), vDagger(s, x)⟫ (ρDagger(s, y) - ρ(y)) ρDagger(s, x) dx dy
- α(ε - 1/2 MMD^2(ρ, ρDagger(s))) ≤ 0`. -/
noncomputable def swarmTrackingSafePolicySet {d : ℕ} {F : Type*}
    (gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d))
    (vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ → ℝ) (s : ℝ)
    (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → F) :=
  {q |
    (∫ x, ∫ y, ⟪gradXK x y, f s x (q x)⟫_ℝ * (ρ y - ρDagger y) * ρ x) +
    (∫ x, ∫ y, ⟪gradXK x y, vDagger s x⟫_ℝ * (ρDagger y - ρ y) * ρDagger x) -
    α (swarmTrackingDensityBarrier K ε ρ ρDagger) ≤ 0}

/-- Definitional equality unfolding `swarmTrackingSafePolicySet`. -/
theorem swarmTrackingSafePolicySet_def {d : ℕ} {F : Type*}
    (gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d))
    (vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ → ℝ) (s : ℝ)
    (ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ) :
    swarmTrackingSafePolicySet gradXK K ε f vDagger α s ρ ρDagger =
      {q |
        (∫ x, ∫ y, ⟪gradXK x y, f s x (q x)⟫_ℝ * (ρ y - ρDagger y) * ρ x) +
        (∫ x, ∫ y, ⟪gradXK x y, vDagger s x⟫_ℝ * (ρDagger y - ρ y) * ρDagger x) -
        α (swarmTrackingDensityBarrier K ε ρ ρDagger) ≤ 0} := rfl

/-- Membership characterization for `swarmTrackingSafePolicySet`. -/
@[simp, grind =]
theorem mem_swarmTrackingSafePolicySet_iff {d : ℕ} {F : Type*}
    {gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d)}
    {vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → ℝ} {s : ℝ}
    {ρ ρDagger : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → F} :
    q ∈ swarmTrackingSafePolicySet gradXK K ε f vDagger α s ρ ρDagger ↔
      (∫ x, ∫ y, ⟪gradXK x y, f s x (q x)⟫_ℝ * (ρ y - ρDagger y) * ρ x) +
      (∫ x, ∫ y, ⟪gradXK x y, vDagger s x⟫_ℝ * (ρDagger y - ρ y) * ρDagger x) -
      α (swarmTrackingDensityBarrier K ε ρ ρDagger) ≤ 0 := Iff.rfl

private lemma inner_integral_smul_gradXK {d : ℕ}
    (gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (diff : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (hint : ∀ x, Integrable (fun y ↦ diff y • gradXK x y)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪∫ y, diff y • gradXK x y, w⟫_ℝ =
      ∫ y, ⟪gradXK x y, w⟫_ℝ * diff y := by
  have hlin := (innerSL ℝ w).integral_comp_comm (hint x)
  simp only [innerSL_apply_apply] at hlin
  rw [real_inner_comm, ← hlin]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, real_inner_comm]
  ring

/-- **Swarm avoidance safe policy characterization (`eq:K_CBF_MMD`, `main_v1.tex:510`)**:
identifies `swarmAvoidanceSafePolicySet` with `mfCbfDensitySafePolicySet` for
`H_avoid(s, ρ) = 1/2 MMD^2(ρ, ρDagger(s)) - ε`. -/
theorem swarmAvoidanceSafePolicySet_eq_mfCbfDensitySafePolicySet {d : ℕ} {F : Type*}
    (gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d))
    (vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρDagger : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (s : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hint : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun y ↦ (ρ y - ρDagger s y) • gradXK x y)) :
    swarmAvoidanceSafePolicySet gradXK K ε f vDagger α s ρ (ρDagger s) =
      mfCbfDensitySafePolicySet
        (fun t r ↦ swarmAvoidanceTimePartial gradXK r ρDagger vDagger t)
        (fun t r x ↦ ∫ y, (r y - ρDagger t y) • gradXK x y)
        (fun t r ↦ swarmAvoidanceDensityBarrier K ε r (ρDagger t))
        f α s ρ := by
  ext q
  simp only [mem_swarmAvoidanceSafePolicySet_iff, mem_mfCbfDensitySafePolicySet_iff,
    swarmAvoidanceTimePartial_def]
  have hint_eq :
      (∫ x, ⟪∫ y, (ρ y - ρDagger s y) • gradXK x y, f s x (q x)⟫_ℝ * ρ x) =
        ∫ x, ∫ y, ⟪gradXK x y, f s x (q x)⟫_ℝ * (ρ y - ρDagger s y) * ρ x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_integral_smul_gradXK gradXK (fun y ↦ ρ y - ρDagger s y) (f s x (q x)) hint x,
      ← integral_mul_const]
  rw [hint_eq]
  constructor <;> intro h <;> linarith

/-- **Swarm tracking safe policy characterization (`eq:K_CBF_MMD_tracking`, `main_v1.tex:545`)**:
identifies `swarmTrackingSafePolicySet` with `mfCbfDensitySafePolicySet` for
`H_track(s, ρ) = ε - 1/2 MMD^2(ρ, ρDagger(s))`. -/
theorem swarmTrackingSafePolicySet_eq_mfCbfDensitySafePolicySet {d : ℕ} {F : Type*}
    (gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d))
    (vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρDagger : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ → ℝ) (s : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hint : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun y ↦ (ρDagger s y - ρ y) • gradXK x y)) :
    swarmTrackingSafePolicySet gradXK K ε f vDagger α s ρ (ρDagger s) =
      mfCbfDensitySafePolicySet
        (fun t r ↦ -swarmAvoidanceTimePartial gradXK r ρDagger vDagger t)
        (fun t r x ↦ ∫ y, (ρDagger t y - r y) • gradXK x y)
        (fun t r ↦ swarmTrackingDensityBarrier K ε r (ρDagger t))
        f α s ρ := by
  ext q
  simp only [mem_swarmTrackingSafePolicySet_iff, mem_mfCbfDensitySafePolicySet_iff,
    swarmAvoidanceTimePartial_def]
  have hint_eq :
      (∫ x, ⟪∫ y, (ρDagger s y - ρ y) • gradXK x y, f s x (q x)⟫_ℝ * ρ x) =
        -(∫ x, ∫ y, ⟪gradXK x y, f s x (q x)⟫_ℝ * (ρ y - ρDagger s y) * ρ x) := by
    have hneg_rhs : -(∫ x, ∫ y, ⟪gradXK x y, f s x (q x)⟫_ℝ * (ρ y - ρDagger s y) * ρ x) =
        ∫ x, -(∫ y, ⟪gradXK x y, f s x (q x)⟫_ℝ * (ρ y - ρDagger s y) * ρ x) :=
      (integral_neg _).symm
    rw [hneg_rhs]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_integral_smul_gradXK gradXK (fun y ↦ ρDagger s y - ρ y) (f s x (q x)) hint x,
      ← integral_mul_const, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    ring
  rw [hint_eq]
  constructor <;> intro h <;> linarith

/-- **Swarm avoidance guaranteed separation (`main_v1.tex:468, 510-517, 530`)**:
if `ε ≤ 1/2 MMD^2(ρ(0), ρDagger(0))` and
`q(s, ·) ∈ swarmAvoidanceSafePolicySet(s, ρ(s), ρDagger(s))` for all `s ≥ 0` along the MMD barrier
evolution, then `ε ≤ 1/2 MMD^2(ρ(s), ρDagger(s))` for all `s ≥ 0`. -/
theorem swarmAvoidance_guaranteed_separation {d : ℕ} {F : Type*}
    {gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d)}
    {vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → ℝ}
    {ρ ρDagger : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hα : IsBarrierComparisonFn α)
    (h0 : ε ≤ mmdSqDensity K (ρ 0) (ρDagger 0) / 2)
    (hchain : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun t ↦ swarmAvoidanceDensityBarrier K ε (ρ t) (ρDagger t))
        ((∫ x, ∫ y, ⟪gradXK x y, f s x (q s x)⟫_ℝ * (ρ s y - ρDagger s y) * ρ s x) +
          (∫ x, ∫ y, ⟪gradXK x y, vDagger s x⟫_ℝ * (ρDagger s y - ρ s y) * ρDagger s x)) s)
    (hmem : ∀ s ∈ Ici (0 : ℝ),
      q s ∈ swarmAvoidanceSafePolicySet gradXK K ε f vDagger α s (ρ s) (ρDagger s)) :
    ∀ s ∈ Ici (0 : ℝ), ε ≤ mmdSqDensity K (ρ s) (ρDagger s) / 2 := by
  have hnonneg : ∀ s ∈ Ici (0 : ℝ),
      0 ≤ swarmAvoidanceDensityBarrier K ε (ρ s) (ρDagger s) := by
    refine omega_nonneg_of_hasDerivAt_ge_neg_comp hα
      (swarmAvoidanceDensityBarrier_nonneg_iff.mpr h0) hchain fun s hs ↦ ?_
    have hle := mem_swarmAvoidanceSafePolicySet_iff.mp (hmem s hs)
    linarith
  exact fun s hs ↦ swarmAvoidanceDensityBarrier_nonneg_iff.mp (hnonneg s hs)

/-- **Swarm tracking guaranteed proximity (`main_v1.tex:530, 537-552, 614`)**:
if `1/2 MMD^2(ρ(0), ρDagger(0)) ≤ ε` and `q(s, ·) ∈ swarmTrackingSafePolicySet(s, ρ(s), ρDagger(s))`
for all `s ≥ 0` along the MMD barrier evolution, then `1/2 MMD^2(ρ(s), ρDagger(s)) ≤ ε` for all
`s ≥ 0`. -/
theorem swarmTracking_guaranteed_proximity {d : ℕ} {F : Type*}
    {gradXK : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d)}
    {vDagger : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → ℝ}
    {ρ ρDagger : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hα : IsBarrierComparisonFn α)
    (h0 : mmdSqDensity K (ρ 0) (ρDagger 0) / 2 ≤ ε)
    (hchain : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun t ↦ swarmTrackingDensityBarrier K ε (ρ t) (ρDagger t))
        (-(∫ x, ∫ y, ⟪gradXK x y, f s x (q s x)⟫_ℝ * (ρ s y - ρDagger s y) * ρ s x) -
          (∫ x, ∫ y, ⟪gradXK x y, vDagger s x⟫_ℝ * (ρDagger s y - ρ s y) * ρDagger s x)) s)
    (hmem : ∀ s ∈ Ici (0 : ℝ),
      q s ∈ swarmTrackingSafePolicySet gradXK K ε f vDagger α s (ρ s) (ρDagger s)) :
    ∀ s ∈ Ici (0 : ℝ), mmdSqDensity K (ρ s) (ρDagger s) / 2 ≤ ε := by
  have hnonneg : ∀ s ∈ Ici (0 : ℝ),
      0 ≤ swarmTrackingDensityBarrier K ε (ρ s) (ρDagger s) := by
    refine omega_nonneg_of_hasDerivAt_ge_neg_comp hα
      (swarmTrackingDensityBarrier_nonneg_iff.mpr h0) hchain fun s hs ↦ ?_
    have hle := mem_swarmTrackingSafePolicySet_iff.mp (hmem s hs)
    linarith
  exact fun s hs ↦ swarmTrackingDensityBarrier_nonneg_iff.mp (hnonneg s hs)

end SwarmExamples

/-! ### Empirical Dirac Measures and Double Integrator Dynamics (`main_v1.tex:558-619`) -/

section EmpiricalSwarmAndDoubleIntegrator

private lemma finset_sum_dirac_univ {E ι : Type*} [MeasurableSpace E]
    (s : Finset ι) (z : ι → E) :
    (∑ i ∈ s, Measure.dirac (z i)) univ = (s.card : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, add_apply, ih, Finset.card_insert_of_notMem hx,
      Nat.cast_add, Nat.cast_one, add_comm]
    simp

private lemma integral_finset_sum_dirac {E ι : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (s : Finset ι) (z : ι → E) (g : E → ℝ) :
    ∫ x, g x ∂(∑ i ∈ s, Measure.dirac (z i)) = ∑ i ∈ s, g (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x s hx ih =>
    have hint1 : Integrable g (Measure.dirac (z x)) := integrable_dirac (by simp)
    have hint2 : Integrable g (∑ i ∈ s, Measure.dirac (z i)) := by
      clear ih hx
      induction s using Finset.induction_on with
      | empty => exact integrable_zero_measure
      | @insert y t hy iht =>
        rw [Finset.sum_insert hy]
        exact (integrable_dirac (by simp)).add_measure iht
    rw [Finset.sum_insert hx, integral_add_measure hint1 hint2, integral_dirac, ih,
      Finset.sum_insert hx]

/-- Empirical swarm distribution `(1 / N) ∑_{i=1}^N δ_{z_i}` for `N` agents `z : Fin N → E`. -/
noncomputable def empiricalSwarmMeasure {E : Type*} [MeasurableSpace E] {N : ℕ}
    (z : Fin N → E) : Measure E :=
  ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (z i)

/-- Definitional equality unfolding `empiricalSwarmMeasure`. -/
theorem empiricalSwarmMeasure_def {E : Type*} [MeasurableSpace E] {N : ℕ}
    (z : Fin N → E) :
    empiricalSwarmMeasure z = ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, Measure.dirac (z i) := rfl

/-- When `0 < N`, `empiricalSwarmMeasure z` is a probability measure. -/
theorem isProbabilityMeasure_empiricalSwarmMeasure {E : Type*} [MeasurableSpace E] {N : ℕ}
    (hN : 0 < N) (z : Fin N → E) :
    IsProbabilityMeasure (empiricalSwarmMeasure z) := by
  refine ⟨?_⟩
  rw [empiricalSwarmMeasure_def, smul_apply, finset_sum_dirac_univ, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)

/-- Integration against `empiricalSwarmMeasure z` averages over the `N` agents:
`∫ x, g x ∂(empiricalSwarmMeasure z) = (N : ℝ)⁻¹ * ∑ i : Fin N, g (z i)`. -/
theorem integral_empiricalSwarmMeasure {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {N : ℕ} (z : Fin N → E) (g : E → ℝ) :
    ∫ x, g x ∂(empiricalSwarmMeasure z) = (N : ℝ)⁻¹ * ∑ i : Fin N, g (z i) := by
  rw [empiricalSwarmMeasure_def, integral_smul_measure, integral_finset_sum_dirac,
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- **Equivalence of $L^2(\rho)$ tracking objective and discrete $\ell_2$ norm
(`main_v1.tex:618`)**:
for an empirical swarm `ρ = (1 / N) ∑_{i=1}^N δ_{z_i}`,
`mfCbfTrackingCost ρ q qStar = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖q (z i) - qStar (z i)‖ ^ 2`. -/
theorem mfCbfTrackingCost_empiricalSwarmMeasure {E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F]
    {N : ℕ} (z : Fin N → E) (q qStar : E → F) :
    mfCbfTrackingCost (empiricalSwarmMeasure z) q qStar =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖q (z i) - qStar (z i)‖ ^ 2 :=
  integral_empiricalSwarmMeasure z (fun x ↦ ‖q x - qStar x‖ ^ 2)

/-- Double integrator dynamics `f(s, (p, v), u) = (v, u)` on position-velocity state
`(p, v) ∈ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` with acceleration control
`u ∈ EuclideanSpace ℝ (Fin n)` (`main_v1.tex:559-560`). -/
def doubleIntegratorDynamics {n : ℕ} (_s : ℝ)
    (pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (pv.2, u)

/-- Definitional equality unfolding `doubleIntegratorDynamics`. -/
theorem doubleIntegratorDynamics_def {n : ℕ} (s : ℝ)
    (pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) :
    doubleIntegratorDynamics s pv u = (pv.2, u) := rfl

/-- Evaluation lemma for `doubleIntegratorDynamics`. -/
@[simp, grind =]
theorem doubleIntegratorDynamics_apply {n : ℕ} (s : ℝ)
    (pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) :
    doubleIntegratorDynamics s pv u = (pv.2, u) := rfl

/-- Double integrator dynamics are control-affine:
`doubleIntegratorDynamics s (p, v) u = (v, 0) + (0, u)` (`main_v1.tex:560`). -/
theorem doubleIntegratorDynamics_eq_controlAffine {n : ℕ} (s : ℝ)
    (pv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) :
    doubleIntegratorDynamics s pv u =
      controlAffineDynamics
        (fun _ (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ (x.2, 0))
        (fun _ _ ↦ LinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        s pv u := by
  ext <;> simp

/-- **Intended-domain joint non-vacuity witness (`main_v1.tex:343-356, 464-517, 578-595`)**:
on a non-degenerate 2-agent 3D swarm (`z₀ ≠ z₁`, `N = 2`) separated from a stationary target
(`z† = 0`) under the linear reproducing kernel `K(x, y) = ⟪x, y⟫_ℝ`, comparison function
`α = id`, and constant-velocity policy `q = 0`, all hypotheses of the MF-CBF safety theorem
and `swarmAvoidanceBarrier` hold jointly and yield strict positive safety margin. -/
theorem swarmAvoidance_joint_nonvacuous :
    ∃ (z : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (zDagger : Fin 1 → EuclideanSpace ℝ (Fin 3))
      (ε : ℝ),
      z 0 ≠ z 1 ∧
      IsProbabilityMeasure (empiricalSwarmMeasure z) ∧
      IsProbabilityMeasure (empiricalSwarmMeasure zDagger) ∧
      0 < ε ∧
      0 < swarmAvoidanceBarrier (fun x y : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, y⟫_ℝ) ε
        (empiricalSwarmMeasure z) (empiricalSwarmMeasure zDagger) := by
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 2
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 2
  let z : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e0, e1]
  let zDagger : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![0]
  refine ⟨z, zDagger, (1 / 2 : ℝ), ?_,
    isProbabilityMeasure_empiricalSwarmMeasure (by norm_num) z,
    isProbabilityMeasure_empiricalSwarmMeasure (by norm_num) zDagger,
    by norm_num, ?_⟩
  · intro h
    have h0 : (z 0).ofLp 0 = (z 1).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) h
    simp [z, e0, e1] at h0
  · dsimp [swarmAvoidanceBarrier, mmdSq]
    rw [integral_empiricalSwarmMeasure]
    simp_rw [integral_empiricalSwarmMeasure]
    simp [z, zDagger, e0, e1, Fin.sum_univ_two, EuclideanSpace.inner_single_right]
    norm_num

end EmpiricalSwarmAndDoubleIntegrator

end Papers.arxiv_2409_18945
