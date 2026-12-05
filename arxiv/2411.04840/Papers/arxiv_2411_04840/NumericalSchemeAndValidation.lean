module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federica Ferrarese, Claudia Totzeck,
   "Localized KBO with genetic dynamics for multi-modal optimization", arXiv:2411.04840,
   https://arxiv.org/abs/2411.04840. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2411_04840.DiffusionAndInteractions

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Nanbu Time Discretization, Algorithm 1 Termination, and Benchmark Validation

Lean 4 formalization of Sections 5--6 of Federica Ferrarese and Claudia Totzeck, *Localized KBO
with genetic dynamics for multi-modal optimization* (`arXiv:2411.04840v1`), inside
`namespace Papers.arxiv_2411_04840` under standard Lean axioms:
1. **Nanbu gain-loss collision step (`\eqref{eq:collision}`)**: `nanbuCollisionStep`,
   nonnegativity under the CFL condition $\rho^* \Delta t \le \varepsilon$, total mass
   conservation when $\int q^+ = \rho^* \int f^n$, and reduction to $q^+ / \rho^*$ at the paper's
   maximal-interaction time step $\rho^* \Delta t = \varepsilon$.
2. **Discrete two-population binary update (`\eqref{eq:bin_2pop_disc}`)**: `discreteBinaryUpdate`,
   exact equivalence with `gkboBinaryUpdate` and `localizedBinaryUpdate` at rescaled parameters
   $(\varepsilon \nu_F, \varepsilon \nu_L, \sqrt{\varepsilon}\,\sigma_F)$, and deterministic
   contraction rates $(1 - \varepsilon \nu_F)$ for followers and $(1 - \varepsilon \nu_L)$ for
   leaders.
3. **Discrete label evolution (`\eqref{eq:lambda_evolution}`)**: `discreteLabelStep`, exact
   pointwise and integrated total density conservation $f_0^{n+1} + f_1^{n+1} = f_0^n + f_1^n$,
   and positivity preservation when $\varepsilon \pi_{F \to L}, \varepsilon \pi_{L \to F} \in
   [0, 1]$.
4. **Algorithm 1 stall counters and loop termination**: `linftyNorm`,
   `updateStallCounter`, `globalStallCounter`, `algContinueCond`, and exact termination criteria
   at iteration budget $n \ge N_t$ or global consensus stall $\min_i j_i \ge j_{\mathrm{stall}}$.
5. **Validation tests and Polarized CBO comparison (`\eqref{eq:success}`,
   `\eqref{eq:multi_rastrigin}`, `\eqref{eq:multi_ackley}`, `\eqref{eq:CBS}`)**:
   `isSuccessfulRun`, Euclidean and $\alpha \to \infty$ localized consensus convergence
   corollaries, the two-well and four-well multi-modal Rastrigin and Ackley center families
   `twoWellCenters5`, `fourWellCenters73`, and `twoWellCenters3` with exact global minimizer loci
   and counts, and Polarized CBO (`polarizedCBOCentroid`, `polarizedCBOEstimate`,
   `polarizedCBOUpdate`, `polarizedHardWeight`) compared against Localized GKBO.

## Main declarations

- `Papers.arxiv_2411_04840.nanbuCollisionStep`, `nanbuCollisionStep_nonneg`,
  `integral_nanbuCollisionStep_eq`, `nanbuCollisionStep_of_mul_eq`.
- `Papers.arxiv_2411_04840.discreteBinaryUpdate`,
  `discreteBinaryUpdate_eq_gkboBinaryUpdate`,
  `discreteBinaryUpdate_false_true_zero_noise_dist`, `discreteBinaryUpdate_true_dist`.
- `Papers.arxiv_2411_04840.discreteLabelStep`, `discreteLabelStep_false_add_true`,
  `integral_discreteLabelStep_false_add_true`, `discreteLabelStep_nonneg`.
- `Papers.arxiv_2411_04840.linftyNorm`, `linftyNorm_le_iff`, `linftyNorm_le_norm`,
  `updateStallCounter`, `globalStallCounter`, `algContinueCond`,
  `algContinueCond_false_of_ge_Nt`, `algContinueCond_false_of_all_stall`.
- `Papers.arxiv_2411_04840.isSuccessfulRun`, `isSuccessfulRun_of_dist_le`,
  `isSuccessfulRun_of_clusterConsensus_tendsto`, `twoWellCenters5`, `fourWellCenters73`,
  `twoWellCenters3`, `polarizedCBOCentroid`, `polarizedCBOEstimate`, `polarizedCBOUpdate`,
  `polarizedHardWeight`, `polarizedCBOEstimate_eq_empiricalLocalizedConsensus`,
  `localizedBinaryUpdate_true_eq_polarizedCBOUpdate_zero_noise`.

## Source correspondence

Anchored to `arxiv_FF_CT.tex`:
- Section 5 (`\label{sec:num_methods}`, `\eqref{eq:collision}`, `\eqref{eq:bin_2pop_disc}`,
  `\eqref{eq:lambda_evolution}`, Algorithm 1 `\label{alg_binary}`, lines 326--397):
  `nanbuCollisionStep`, `discreteBinaryUpdate`, `discreteLabelStep`, `linftyNorm`,
  `updateStallCounter`, `globalStallCounter`, `algContinueCond`.
- Section 6 (`\label{sec:validation}`, `\eqref{eq:success}`, `\eqref{eq:multi_rastrigin}`,
  `\eqref{eq:multi_ackley}`, `\eqref{eq:CBS}`, lines 399--527): `isSuccessfulRun`,
  `twoWellCenters5`, `fourWellCenters73`, `twoWellCenters3`, `polarizedCBOCentroid`,
  `polarizedCBOEstimate`, `polarizedCBOUpdate`, `polarizedHardWeight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_04840

open Filter Function MeasureTheory Set WithLp
open scoped ENNReal RealInnerProductSpace

/-! ### 1. Nanbu Gain-Loss Collision Discretization (`\eqref{eq:collision}`) -/

section NanbuCollision

variable {d : ℕ}

/-- Forward-Euler Nanbu gain-loss collision step `\eqref{eq:collision}`:
$f_\lambda^{n+1}(x) = (1 - \rho^* \Delta t / \varepsilon) f_\lambda^n(x) +
(\rho^* \Delta t / \varepsilon) (Q_\lambda^{\varepsilon,+}(x) / \rho^*)$. -/
noncomputable def nanbuCollisionStep (ρ_star Δt ε : ℝ)
    (f_n q_plus : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ρ_star * Δt / ε) * f_n x + (ρ_star * Δt / ε) * (q_plus x / ρ_star)

/-- Definitional unfolding of `nanbuCollisionStep`. -/
lemma nanbuCollisionStep_def (ρ_star Δt ε : ℝ)
    (f_n q_plus : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nanbuCollisionStep ρ_star Δt ε f_n q_plus x =
      (1 - ρ_star * Δt / ε) * f_n x + (ρ_star * Δt / ε) * (q_plus x / ρ_star) :=
  rfl

/-- At zero time step `Δt = 0`, `nanbuCollisionStep` leaves `f_n` unchanged. -/
@[simp, grind =]
theorem nanbuCollisionStep_zero_dt (ρ_star ε : ℝ)
    (f_n q_plus : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nanbuCollisionStep ρ_star 0 ε f_n q_plus x = f_n x := by
  simp [nanbuCollisionStep_def]

/-- Positivity preservation of `nanbuCollisionStep` under the CFL bound
$\rho^* \Delta t \le \varepsilon$ with $0 < \rho^*$, $0 \le \Delta t$, and $0 < \varepsilon$. -/
theorem nanbuCollisionStep_nonneg {ρ_star Δt ε : ℝ} (hρ : 0 < ρ_star)
    (hΔt : 0 ≤ Δt) (hε : 0 < ε) (hcfl : ρ_star * Δt ≤ ε)
    {f_n q_plus : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : 0 ≤ f_n x) (hq : 0 ≤ q_plus x) :
    0 ≤ nanbuCollisionStep ρ_star Δt ε f_n q_plus x := by
  rw [nanbuCollisionStep_def]
  have hprob : 0 ≤ ρ_star * Δt / ε := div_nonneg (mul_nonneg hρ.le hΔt) hε.le
  have hprob_le : ρ_star * Δt / ε ≤ 1 := (div_le_one hε).mpr hcfl
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hprob_le) hf)
    (mul_nonneg hprob (div_nonneg hq hρ.le))

/-- Integrability of `nanbuCollisionStep` from integrability of `f_n` and `q_plus`. -/
theorem integrable_nanbuCollisionStep (ρ_star Δt ε : ℝ)
    {f_n q_plus : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f_n) (hq : Integrable q_plus) :
    Integrable (nanbuCollisionStep ρ_star Δt ε f_n q_plus) := by
  rw [funext (nanbuCollisionStep_def ρ_star Δt ε f_n q_plus)]
  exact (hf.const_mul _).add ((hq.div_const _).const_mul _)

/-- Total mass conservation under `nanbuCollisionStep` whenever $0 < \rho^*$ and the gain term
has total mass $\int q^+(x)\,dx = \rho^* \int f^n(x)\,dx$. -/
theorem integral_nanbuCollisionStep_eq {ρ_star : ℝ} (hρ : 0 < ρ_star) (Δt ε : ℝ)
    {f_n q_plus : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f_n) (hq : Integrable q_plus)
    (hq_mass : ∫ x, q_plus x = ρ_star * ∫ x, f_n x) :
    ∫ x, nanbuCollisionStep ρ_star Δt ε f_n q_plus x = ∫ x, f_n x := by
  simp_rw [nanbuCollisionStep_def]
  rw [integral_add (hf.const_mul _) ((hq.div_const _).const_mul _),
    integral_const_mul, integral_const_mul, integral_div, hq_mass,
    mul_div_cancel_left₀ _ hρ.ne']
  ring

/-- Maximal-interaction regime (`\rho^* \Delta t = \varepsilon`, `\varepsilon \neq 0`): every
agent interacts with probability `1` and `nanbuCollisionStep` reduces to `q_plus x / ρ_star`. -/
theorem nanbuCollisionStep_of_mul_eq {ρ_star Δt ε : ℝ} (hmul : ρ_star * Δt = ε)
    (hε : ε ≠ 0) (f_n q_plus : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nanbuCollisionStep ρ_star Δt ε f_n q_plus x = q_plus x / ρ_star := by
  rw [nanbuCollisionStep_def, hmul, div_self hε]
  ring

end NanbuCollision

/-! ### 2. Discrete Two-Population Binary Interaction Step (`\eqref{eq:bin_2pop_disc}`) -/

section DiscreteBinaryUpdate

variable {d : ℕ} (ε ν_F ν_L σ_F : ℝ)
  (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x x_star ξ : EuclideanSpace ℝ (Fin d))

/-- Discrete-time two-population binary interaction update `\eqref{eq:bin_2pop_disc}` with step
size $\varepsilon > 0$ (Euler--Maruyama scaling $\varepsilon \nu_F$, $\varepsilon \nu_L$, and
$\sqrt{\varepsilon}\,\sigma_F$). -/
noncomputable def discreteBinaryUpdate (b b_star : Bool) :
    EuclideanSpace ℝ (Fin d) :=
  x + (labelVal b_star * (1 - labelVal b)) •
      (ε • ν_F • (x_star - x) + Real.sqrt ε • σ_F • D x ξ) +
    labelVal b • (ε • ν_L • (xHat x - x))

/-- Definitional unfolding of `discreteBinaryUpdate`. -/
lemma discreteBinaryUpdate_def (b b_star : Bool) :
    discreteBinaryUpdate ε ν_F ν_L σ_F D xHat x x_star ξ b b_star =
      x + (labelVal b_star * (1 - labelVal b)) •
          (ε • ν_F • (x_star - x) + Real.sqrt ε • σ_F • D x ξ) +
        labelVal b • (ε • ν_L • (xHat x - x)) :=
  rfl

/-- Follower-leader regime (`b = false`, `b_star = true`) of `discreteBinaryUpdate`. -/
@[simp, grind =]
theorem discreteBinaryUpdate_false_true :
    discreteBinaryUpdate ε ν_F ν_L σ_F D xHat x x_star ξ false true =
      x + (ε • ν_F • (x_star - x) + Real.sqrt ε • σ_F • D x ξ) := by
  simp [discreteBinaryUpdate_def]

/-- Follower-follower regime (`b = false`, `b_star = false`) of `discreteBinaryUpdate`. -/
@[simp, grind =]
theorem discreteBinaryUpdate_false_false :
    discreteBinaryUpdate ε ν_F ν_L σ_F D xHat x x_star ξ false false = x := by
  simp [discreteBinaryUpdate_def]

/-- Leader regime (`b = true`) of `discreteBinaryUpdate`. -/
@[simp, grind =]
theorem discreteBinaryUpdate_true (b_star : Bool) :
    discreteBinaryUpdate ε ν_F ν_L σ_F D xHat x x_star ξ true b_star =
      x + ε • ν_L • (xHat x - x) := by
  simp [discreteBinaryUpdate_def]

/-- Exact equivalence between `discreteBinaryUpdate` and the first component of
`gkboBinaryUpdate` with rescaled rates `ε * ν_F`, `ε * ν_L`, and `Real.sqrt ε * σ_F`. -/
theorem discreteBinaryUpdate_eq_gkboBinaryUpdate (b b_star : Bool) :
    discreteBinaryUpdate ε ν_F ν_L σ_F D xHat x x_star ξ b b_star =
      (gkboBinaryUpdate (ε * ν_F) (ε * ν_L) (Real.sqrt ε * σ_F) D (xHat x)
        x x_star ξ b b_star).1 := by
  rw [discreteBinaryUpdate_def, gkboBinaryUpdate_def]
  simp only [mul_smul]

/-- Exact equivalence between `discreteBinaryUpdate` and the first component of
`localizedBinaryUpdate` on `B1 = fun _ ↦ Set.univ` with rescaled rates. -/
theorem discreteBinaryUpdate_eq_localizedBinaryUpdate_univ (b b_star : Bool) :
    discreteBinaryUpdate ε ν_F ν_L σ_F D xHat x x_star ξ b b_star =
      (localizedBinaryUpdate (ε * ν_F) (ε * ν_L) (Real.sqrt ε * σ_F) D xHat
        (fun _ ↦ Set.univ) x x_star ξ b b_star).1 := by
  simp [discreteBinaryUpdate_def, localizedBinaryUpdate_def, mul_smul]

end DiscreteBinaryUpdate

section DiscreteContraction

variable {d : ℕ}

/-- Zero-noise follower contraction under `discreteBinaryUpdate`: when `ε * ν_F ≤ 1` and
`ξ = 0`, `dist (discreteBinaryUpdate ... x x_star 0 false true) x_star =
(1 - ε * ν_F) * dist x x_star`. -/
theorem discreteBinaryUpdate_false_true_zero_noise_dist {ε ν_F : ℝ}
    (hν : ε * ν_F ≤ 1) (ν_L σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x x_star : EuclideanSpace ℝ (Fin d)) :
    dist (discreteBinaryUpdate ε ν_F ν_L σ_F D xHat x x_star 0 false true) x_star =
      (1 - ε * ν_F) * dist x x_star := by
  rw [discreteBinaryUpdate_eq_localizedBinaryUpdate_univ]
  exact dist_localizedBinaryUpdate_false_true_zero_noise hν (ε * ν_L)
    (Real.sqrt ε * σ_F) D xHat (Set.mem_univ x_star)

/-- Leader contraction under `discreteBinaryUpdate`: for any noise `ξ` and partner label
`b_star`, when `ε * ν_L ≤ 1`,
`dist (discreteBinaryUpdate ... x x_star ξ true b_star) (xHat x) =
(1 - ε * ν_L) * dist x (xHat x)`. -/
theorem discreteBinaryUpdate_true_dist (ε ν_F : ℝ) {ν_L : ℝ} (hν : ε * ν_L ≤ 1)
    (σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x x_star ξ : EuclideanSpace ℝ (Fin d)) (b_star : Bool) :
    dist (discreteBinaryUpdate ε ν_F ν_L σ_F D xHat x x_star ξ true b_star) (xHat x) =
      (1 - ε * ν_L) * dist x (xHat x) := by
  rw [discreteBinaryUpdate_true, dist_eq_norm, dist_eq_norm]
  have hdiff : x + ε • ν_L • (xHat x - x) - xHat x = (1 - ε * ν_L) • (x - xHat x) := by
    module
  rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hν)]

end DiscreteContraction

/-! ### 3. Discrete Label Evolution (`\eqref{eq:lambda_evolution}`) -/

section DiscreteLabelEvolution

variable {d : ℕ}

/-- Explicit Euler discretization `\eqref{eq:lambda_evolution}` of the label transition
master equation:
$f_0^{n+1}(x) = (1 - \varepsilon \pi_{F \to L}(x)) f_0^n(x) + \varepsilon \pi_{L \to F}(x) f_1^n(x)$
and
$f_1^{n+1}(x) = (1 - \varepsilon \pi_{L \to F}(x)) f_1^n(x) +
\varepsilon \pi_{F \to L}(x) f_0^n(x)$. -/
noncomputable def discreteLabelStep (ε : ℝ)
    (π_FL π_LF : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (b : Bool) : ℝ :=
  if b then (1 - ε * π_LF x) * f x true + ε * π_FL x * f x false
  else (1 - ε * π_FL x) * f x false + ε * π_LF x * f x true

/-- Definitional unfolding of `discreteLabelStep`. -/
lemma discreteLabelStep_def (ε : ℝ)
    (π_FL π_LF : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (b : Bool) :
    discreteLabelStep ε π_FL π_LF f x b =
      if b then (1 - ε * π_LF x) * f x true + ε * π_FL x * f x false
      else (1 - ε * π_FL x) * f x false + ε * π_LF x * f x true :=
  rfl

/-- Follower marginal update (`b = false`) under `discreteLabelStep`. -/
@[simp, grind =]
theorem discreteLabelStep_false (ε : ℝ)
    (π_FL π_LF : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteLabelStep ε π_FL π_LF f x false =
      (1 - ε * π_FL x) * f x false + ε * π_LF x * f x true :=
  rfl

/-- Leader marginal update (`b = true`) under `discreteLabelStep`. -/
@[simp, grind =]
theorem discreteLabelStep_true (ε : ℝ)
    (π_FL π_LF : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteLabelStep ε π_FL π_LF f x true =
      (1 - ε * π_LF x) * f x true + ε * π_FL x * f x false :=
  rfl

/-- At `ε = 0`, `discreteLabelStep` leaves `f` invariant. -/
@[simp, grind =]
theorem discreteLabelStep_zero (π_FL π_LF : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (b : Bool) :
    discreteLabelStep 0 π_FL π_LF f x b = f x b := by
  cases b <;> simp

/-- Exact pointwise conservation of total spatial density under `discreteLabelStep`:
$f_0^{n+1}(x) + f_1^{n+1}(x) = f_0^n(x) + f_1^n(x)$. -/
theorem discreteLabelStep_false_add_true (ε : ℝ)
    (π_FL π_LF : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    discreteLabelStep ε π_FL π_LF f x false + discreteLabelStep ε π_FL π_LF f x true =
      f x false + f x true := by
  simp only [discreteLabelStep_false, discreteLabelStep_true]
  ring

/-- `totalPopDensity` is invariant under `discreteLabelStep`. -/
theorem totalPopDensity_discreteLabelStep (ε : ℝ)
    (π_FL π_LF : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    totalPopDensity (discreteLabelStep ε π_FL π_LF f) x = totalPopDensity f x :=
  discreteLabelStep_false_add_true ε π_FL π_LF f x

/-- Integrated total mass conservation under `discreteLabelStep`. -/
theorem integral_discreteLabelStep_false_add_true (ε : ℝ)
    (π_FL π_LF : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ) :
    ∫ x, (discreteLabelStep ε π_FL π_LF f x false +
        discreteLabelStep ε π_FL π_LF f x true) =
      ∫ x, (f x false + f x true) := by
  simp_rw [discreteLabelStep_false_add_true]

/-- Conservation of the sum of subpopulation masses `subpopMass` under `discreteLabelStep`. -/
theorem subpopMass_discreteLabelStep_false_add_true (ε : ℝ)
    (π_FL π_LF : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Bool → ℝ)
    (hf₀_next : Integrable (fun x ↦ discreteLabelStep ε π_FL π_LF f x false))
    (hf₁_next : Integrable (fun x ↦ discreteLabelStep ε π_FL π_LF f x true))
    (hf₀ : Integrable (fun x ↦ f x false))
    (hf₁ : Integrable (fun x ↦ f x true)) :
    subpopMass (discreteLabelStep ε π_FL π_LF f) false +
        subpopMass (discreteLabelStep ε π_FL π_LF f) true =
      subpopMass f false + subpopMass f true := by
  rw [← integral_totalPopDensity_eq_add_subpopMass hf₀_next hf₁_next,
    ← integral_totalPopDensity_eq_add_subpopMass hf₀ hf₁]
  simp_rw [totalPopDensity_discreteLabelStep]

/-- Positivity preservation of `discreteLabelStep` when $0 \le \varepsilon \le 1$,
$\pi_{F \to L}(x), \pi_{L \to F}(x) \in [0, 1]$, and $f(x, 0), f(x, 1) \ge 0$. -/
theorem discreteLabelStep_nonneg {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {π_FL π_LF : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → Bool → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hπFL : π_FL x ∈ Icc (0 : ℝ) 1) (hπLF : π_LF x ∈ Icc (0 : ℝ) 1)
    (hf₀ : 0 ≤ f x false) (hf₁ : 0 ≤ f x true) (b : Bool) :
    0 ≤ discreteLabelStep ε π_FL π_LF f x b := by
  have h1 : ε * π_FL x ≤ 1 := by nlinarith [hπFL.1, hπFL.2]
  have h2 : ε * π_LF x ≤ 1 := by nlinarith [hπLF.1, hπLF.2]
  have h3 : 0 ≤ ε * π_FL x := mul_nonneg hε₀ hπFL.1
  have h4 : 0 ≤ ε * π_LF x := mul_nonneg hε₀ hπLF.1
  cases b <;> simp only [discreteLabelStep_false, discreteLabelStep_true] <;> nlinarith

end DiscreteLabelEvolution

/-! ### 4. Algorithm 1 Stall Counters and Termination -/

section AlgorithmOne

/-- Coordinate-wise $\ell^\infty$ norm $\|v\|_\infty = \max_{1 \le i \le d} |v_i|$ on
`EuclideanSpace ℝ (Fin d)`, realized via `WithLp.toLp ⊤ v.ofLp`. -/
noncomputable def linftyNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.toLp ⊤ v.ofLp‖

/-- Definitional unfolding of `linftyNorm`. -/
lemma linftyNorm_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    linftyNorm v = ‖WithLp.toLp ⊤ v.ofLp‖ :=
  rfl

/-- Nonnegativity of `linftyNorm`. -/
theorem linftyNorm_nonneg {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ linftyNorm v :=
  norm_nonneg _

/-- `linftyNorm` vanishes at `0`. -/
@[simp, grind =]
theorem linftyNorm_zero (d : ℕ) :
    linftyNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [linftyNorm_def]

/-- Characterization of `linftyNorm v ≤ r` for `0 ≤ r` in terms of coordinate bounds. -/
theorem linftyNorm_le_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 ≤ r) :
    linftyNorm v ≤ r ↔ ∀ i : Fin d, |v.ofLp i| ≤ r := by
  rw [linftyNorm_def, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

/-- Coordinate-wise $\ell^\infty$ norm is bounded above by the Euclidean $\ell^2$ norm. -/
theorem linftyNorm_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    linftyNorm v ≤ ‖v‖ := by
  rw [linftyNorm_le_iff (norm_nonneg v)]
  intro i
  exact Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i

/-- Per-particle stall counter update in Algorithm 1: increments `j_i`
when $\|\hat{x}_i^{n+1} - \hat{x}_i^n\|_\infty \le \delta_{\mathrm{stall}}$. -/
noncomputable def updateStallCounter {d : ℕ} (δ_stall : ℝ)
    (xHat_prev xHat_curr : EuclideanSpace ℝ (Fin d)) (j_i : ℕ) : ℕ :=
  if linftyNorm (xHat_curr - xHat_prev) ≤ δ_stall then j_i + 1 else j_i

/-- Definitional unfolding of `updateStallCounter`. -/
lemma updateStallCounter_def {d : ℕ} (δ_stall : ℝ)
    (xHat_prev xHat_curr : EuclideanSpace ℝ (Fin d)) (j_i : ℕ) :
    updateStallCounter δ_stall xHat_prev xHat_curr j_i =
      if linftyNorm (xHat_curr - xHat_prev) ≤ δ_stall then j_i + 1 else j_i :=
  rfl

/-- `updateStallCounter` increments `j_i` when the $\ell^\infty$ consensus shift is within
`δ_stall`. -/
theorem updateStallCounter_of_le {d : ℕ} {δ_stall : ℝ}
    {xHat_prev xHat_curr : EuclideanSpace ℝ (Fin d)}
    (h : linftyNorm (xHat_curr - xHat_prev) ≤ δ_stall) (j_i : ℕ) :
    updateStallCounter δ_stall xHat_prev xHat_curr j_i = j_i + 1 :=
  ite_eq_left_iff.mpr fun h' ↦ (h' h).elim

/-- `updateStallCounter` keeps `j_i` unchanged when the $\ell^\infty$ consensus shift exceeds
`δ_stall`. -/
theorem updateStallCounter_of_gt {d : ℕ} {δ_stall : ℝ}
    {xHat_prev xHat_curr : EuclideanSpace ℝ (Fin d)}
    (h : δ_stall < linftyNorm (xHat_curr - xHat_prev)) (j_i : ℕ) :
    updateStallCounter δ_stall xHat_prev xHat_curr j_i = j_i :=
  ite_eq_right_iff.mpr fun h' ↦ (not_le.mpr h h').elim

/-- `updateStallCounter` is non-decreasing in the counter `j_i`. -/
theorem le_updateStallCounter {d : ℕ} (δ_stall : ℝ)
    (xHat_prev xHat_curr : EuclideanSpace ℝ (Fin d)) (j_i : ℕ) :
    j_i ≤ updateStallCounter δ_stall xHat_prev xHat_curr j_i := by
  rw [updateStallCounter_def]
  split_ifs
  · exact Nat.le_succ j_i
  · exact le_rfl

/-- Global stall counter $j = \min_{1 \le i \le N_s} j_i$ in Algorithm 1. -/
def globalStallCounter {N_s : ℕ} [NeZero N_s] (j_vec : Fin N_s → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty j_vec

/-- Definitional unfolding of `globalStallCounter`. -/
lemma globalStallCounter_def {N_s : ℕ} [NeZero N_s] (j_vec : Fin N_s → ℕ) :
    globalStallCounter j_vec = Finset.univ.inf' Finset.univ_nonempty j_vec :=
  rfl

/-- `globalStallCounter j_vec` is bounded above by every particle counter `j_vec i`. -/
theorem globalStallCounter_le {N_s : ℕ} [NeZero N_s]
    (j_vec : Fin N_s → ℕ) (i : Fin N_s) :
    globalStallCounter j_vec ≤ j_vec i :=
  Finset.inf'_le j_vec (Finset.mem_univ i)

/-- Lower-bound characterization of `globalStallCounter`. -/
theorem le_globalStallCounter_iff {N_s : ℕ} [NeZero N_s]
    {j_vec : Fin N_s → ℕ} {m : ℕ} :
    m ≤ globalStallCounter j_vec ↔ ∀ i : Fin N_s, m ≤ j_vec i := by
  simp [globalStallCounter_def]

/-- Monotonicity of `globalStallCounter` under componentwise counter updates. -/
theorem globalStallCounter_mono {N_s : ℕ} [NeZero N_s]
    {j₁ j₂ : Fin N_s → ℕ} (h : ∀ i : Fin N_s, j₁ i ≤ j₂ i) :
    globalStallCounter j₁ ≤ globalStallCounter j₂ :=
  le_globalStallCounter_iff.mpr fun i ↦ (globalStallCounter_le j₁ i).trans (h i)

/-- Boolean `while`-loop continuation predicate `n < N_t ∧ globalStallCounter j_vec < j_stall`
of Algorithm 1. -/
def algContinueCond (N_t j_stall n : ℕ) {N_s : ℕ} [NeZero N_s]
    (j_vec : Fin N_s → ℕ) : Bool :=
  decide (n < N_t ∧ globalStallCounter j_vec < j_stall)

/-- Definitional unfolding of `algContinueCond`. -/
lemma algContinueCond_def (N_t j_stall n : ℕ) {N_s : ℕ} [NeZero N_s]
    (j_vec : Fin N_s → ℕ) :
    algContinueCond N_t j_stall n j_vec =
      decide (n < N_t ∧ globalStallCounter j_vec < j_stall) :=
  rfl

/-- Exact termination characterization of `algContinueCond`: the loop halts (`= false`) if
and only if `N_t ≤ n` or every particle counter satisfies `j_stall ≤ j_vec i`. -/
theorem algContinueCond_eq_false_iff (N_t j_stall n : ℕ) {N_s : ℕ} [NeZero N_s]
    (j_vec : Fin N_s → ℕ) :
    algContinueCond N_t j_stall n j_vec = false ↔
      N_t ≤ n ∨ ∀ i : Fin N_s, j_stall ≤ j_vec i := by
  rw [algContinueCond_def, decide_eq_false_iff_not, not_and_or, not_lt, not_lt,
    le_globalStallCounter_iff]

/-- Algorithm 1 terminates once the iteration counter reaches `N_t`. -/
theorem algContinueCond_false_of_ge_Nt {N_t n : ℕ} (hn : N_t ≤ n) (j_stall : ℕ)
    {N_s : ℕ} [NeZero N_s] (j_vec : Fin N_s → ℕ) :
    algContinueCond N_t j_stall n j_vec = false :=
  (algContinueCond_eq_false_iff N_t j_stall n j_vec).mpr (Or.inl hn)

/-- Algorithm 1 terminates once every particle stall counter reaches `j_stall`. -/
theorem algContinueCond_false_of_all_stall (N_t j_stall n : ℕ)
    {N_s : ℕ} [NeZero N_s] {j_vec : Fin N_s → ℕ}
    (hstall : ∀ i : Fin N_s, j_stall ≤ j_vec i) :
    algContinueCond N_t j_stall n j_vec = false :=
  (algContinueCond_eq_false_iff N_t j_stall n j_vec).mpr (Or.inr hstall)

end AlgorithmOne

/-! ### 5. Validation Criterion, Multi-Modal Benchmarks, and Polarized CBO -/

section ValidationCriterion

/-- Simulation success criterion `\eqref{eq:success}`: every global minimizer
$\bar{x}_k$ is approximated within tolerance `0.25` in the $\ell^\infty$ norm by at least one
consensus estimate $\hat{x}_i$. -/
def isSuccessfulRun {d n_min N_est : ℕ}
    (minimizers : Fin n_min → EuclideanSpace ℝ (Fin d))
    (estimates : Fin N_est → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : Fin n_min, ∃ i : Fin N_est, linftyNorm (estimates i - minimizers k) ≤ 0.25

/-- Definitional unfolding of `isSuccessfulRun`. -/
lemma isSuccessfulRun_def {d n_min N_est : ℕ}
    (minimizers : Fin n_min → EuclideanSpace ℝ (Fin d))
    (estimates : Fin N_est → EuclideanSpace ℝ (Fin d)) :
    isSuccessfulRun minimizers estimates ↔
      ∀ k : Fin n_min, ∃ i : Fin N_est, linftyNorm (estimates i - minimizers k) ≤ 0.25 :=
  Iff.rfl

/-- Euclidean proximity within `0.25` to every minimizer implies `isSuccessfulRun`. -/
theorem isSuccessfulRun_of_dist_le {d n_min N_est : ℕ}
    {minimizers : Fin n_min → EuclideanSpace ℝ (Fin d)}
    {estimates : Fin N_est → EuclideanSpace ℝ (Fin d)}
    (h : ∀ k : Fin n_min, ∃ i : Fin N_est, dist (estimates i) (minimizers k) ≤ 0.25) :
    isSuccessfulRun minimizers estimates := by
  intro k
  obtain ⟨i, hi⟩ := h k
  exact ⟨i, (linftyNorm_le_norm (estimates i - minimizers k)).trans
    (dist_eq_norm (estimates i) (minimizers k) ▸ hi)⟩

/-- If each minimizer `minimizers k` is the $\alpha \to \infty$ limit of `clusterConsensus`
on some cluster `idx k`, then `isSuccessfulRun` holds for all sufficiently large `α`. -/
theorem isSuccessfulRun_of_clusterConsensus_tendsto {d n_min J_c : ℕ}
    (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ)
    (minimizers : Fin n_min → EuclideanSpace ℝ (Fin d))
    (idx : Fin n_min → Fin J_c)
    (htend : ∀ k : Fin n_min,
      Tendsto (fun α : ℝ ↦ clusterConsensus leaders g α E_obj (idx k))
        atTop (nhds (minimizers k))) :
    ∀ᶠ α : ℝ in atTop,
      isSuccessfulRun minimizers (fun j : Fin J_c ↦ clusterConsensus leaders g α E_obj j) := by
  have hball : ∀ k : Fin n_min, ∀ᶠ α : ℝ in atTop,
      dist (clusterConsensus leaders g α E_obj (idx k)) (minimizers k) ≤ 0.25 := fun k ↦ by
    filter_upwards [(htend k) (Metric.ball_mem_nhds (minimizers k) (by norm_num : (0 : ℝ) < 0.25))]
      with α hα
    exact (Metric.mem_ball.mp hα).le
  filter_upwards [eventually_all.mpr hball] with α hα
  exact isSuccessfulRun_of_dist_le fun k ↦ ⟨idx k, hα k⟩

/-- Asymptotic validation theorem combining `tendsto_clusterConsensus_atTop_of_unique_min` on each
assigned Voronoi cluster `idx k` with `isSuccessfulRun`. -/
theorem eventually_isSuccessfulRun_clusterConsensus {d n_min J_c : ℕ}
    (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ)
    (minimizers : Fin n_min → EuclideanSpace ℝ (Fin d))
    (idx : Fin n_min → Fin J_c)
    (hK : ∀ k : Fin n_min,
      IsCompact (closure (leaderCluster leaders (idx k) ∩ Function.support g)))
    (hμ : ∀ k : Fin n_min, densityMeasure g (leaderCluster leaders (idx k)) ≠ ⊤)
    (hcont : ∀ k : Fin n_min,
      ContinuousOn E_obj (closure (leaderCluster leaders (idx k) ∩ Function.support g)))
    (hmin_mem : ∀ k : Fin n_min, minimizers k ∈ leaderCluster leaders (idx k))
    (huniq : ∀ k : Fin n_min,
      ∀ x ∈ closure (leaderCluster leaders (idx k) ∩ Function.support g),
        x ≠ minimizers k → E_obj (minimizers k) < E_obj x)
    (hball : ∀ k : Fin n_min, ∀ δ > 0,
      0 < densityMeasure g (Metric.ball (minimizers k) δ ∩ leaderCluster leaders (idx k))) :
    ∀ᶠ α : ℝ in atTop,
      isSuccessfulRun minimizers (fun j : Fin J_c ↦ clusterConsensus leaders g α E_obj j) :=
  isSuccessfulRun_of_clusterConsensus_tendsto leaders g E_obj minimizers idx fun k ↦
    tendsto_clusterConsensus_atTop_of_unique_min (hK k) (hμ k) (hcont k) (hmin_mem k)
      (huniq k) (hball k)

end ValidationCriterion

section MultimodalBenchmarks

/-- Two-well center configuration `[-5, 5]` (diagonal embedding in `EuclideanSpace ℝ (Fin d)`,
specializing to `-5, 5` in `d = 1`) for multi-modal Rastrigin (`\eqref{eq:multi_rastrigin}`). -/
noncomputable def twoWellCenters5 {d : ℕ} : Fin 2 → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ WithLp.toLp 2 fun _ : Fin d ↦ (![-5, 5] : Fin 2 → ℝ) k

/-- Four-well center configuration `[-7, -3, 3, 7]` (diagonal embedding in
`EuclideanSpace ℝ (Fin d)`, specializing to `-7, -3, 3, 7` in `d = 1`) for 4-minima tests. -/
noncomputable def fourWellCenters73 {d : ℕ} : Fin 4 → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ WithLp.toLp 2 fun _ : Fin d ↦ (![-7, -3, 3, 7] : Fin 4 → ℝ) k

/-- Two-well center configuration `[-3, 3]` (diagonal embedding in `EuclideanSpace ℝ (Fin d)`,
specializing to `-3, 3` in `d = 1`) for the multi-modal Ackley test (`\eqref{eq:multi_ackley}`). -/
noncomputable def twoWellCenters3 {d : ℕ} : Fin 2 → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ WithLp.toLp 2 fun _ : Fin d ↦ (![-3, 3] : Fin 2 → ℝ) k

/-- Injectivity of `twoWellCenters5` in every positive dimension `d ≥ 1`. -/
theorem injective_twoWellCenters5 {d : ℕ} [NeZero d] :
    Function.Injective (twoWellCenters5 (d := d)) := by
  intro i j hij
  have hcoord : (![-5, 5] : Fin 2 → ℝ) i = (![-5, 5] : Fin 2 → ℝ) j := by
    simpa [twoWellCenters5] using congrFun (congrArg WithLp.ofLp hij) ⟨0, NeZero.pos d⟩
  fin_cases i <;> fin_cases j <;> simp at hcoord ⊢ <;> norm_num at hcoord

/-- Injectivity of `fourWellCenters73` in every positive dimension `d ≥ 1`. -/
theorem injective_fourWellCenters73 {d : ℕ} [NeZero d] :
    Function.Injective (fourWellCenters73 (d := d)) := by
  intro i j hij
  have hcoord : (![-7, -3, 3, 7] : Fin 4 → ℝ) i = (![-7, -3, 3, 7] : Fin 4 → ℝ) j := by
    simpa [fourWellCenters73] using congrFun (congrArg WithLp.ofLp hij) ⟨0, NeZero.pos d⟩
  fin_cases i <;> fin_cases j <;> simp at hcoord ⊢ <;> norm_num at hcoord

/-- Injectivity of `twoWellCenters3` in every positive dimension `d ≥ 1`. -/
theorem injective_twoWellCenters3 {d : ℕ} [NeZero d] :
    Function.Injective (twoWellCenters3 (d := d)) := by
  intro i j hij
  have hcoord : (![-3, 3] : Fin 2 → ℝ) i = (![-3, 3] : Fin 2 → ℝ) j := by
    simpa [twoWellCenters3] using congrFun (congrArg WithLp.ofLp hij) ⟨0, NeZero.pos d⟩
  fin_cases i <;> fin_cases j <;> simp at hcoord ⊢ <;> norm_num at hcoord

/-- Exact global minimizer set `Set.range twoWellCenters5` and cardinality `2` for the
two-well multi-modal Rastrigin objective in any dimension `d ≥ 1`. -/
theorem globalMin_multimodalRastrigin_twoWell5 {d : ℕ} [NeZero d] :
    {x : EuclideanSpace ℝ (Fin d) |
        IsMinOn (Optimization.multimodalMin Optimization.rastriginNormalized twoWellCenters5)
          Set.univ x} = Set.range twoWellCenters5 ∧
      {x : EuclideanSpace ℝ (Fin d) |
        IsMinOn (Optimization.multimodalMin Optimization.rastriginNormalized twoWellCenters5)
          Set.univ x}.ncard = 2 := by
  refine ⟨?_, Optimization.ncard_globalMin_multimodalMin_rastriginNormalized
    injective_twoWellCenters5⟩
  ext x
  exact Optimization.isMinOn_multimodalMin_rastriginNormalized_iff twoWellCenters5

/-- Exact global minimizer set `Set.range fourWellCenters73` and cardinality `4` for the
four-well multi-modal Rastrigin objective in any dimension `d ≥ 1`. -/
theorem globalMin_multimodalRastrigin_fourWell73 {d : ℕ} [NeZero d] :
    {x : EuclideanSpace ℝ (Fin d) |
        IsMinOn (Optimization.multimodalMin Optimization.rastriginNormalized fourWellCenters73)
          Set.univ x} = Set.range fourWellCenters73 ∧
      {x : EuclideanSpace ℝ (Fin d) |
        IsMinOn (Optimization.multimodalMin Optimization.rastriginNormalized fourWellCenters73)
          Set.univ x}.ncard = 4 := by
  refine ⟨?_, Optimization.ncard_globalMin_multimodalMin_rastriginNormalized
    injective_fourWellCenters73⟩
  ext x
  exact Optimization.isMinOn_multimodalMin_rastriginNormalized_iff fourWellCenters73

/-- Exact global minimizer set `Set.range twoWellCenters3` and cardinality `2` for the
two-well multi-modal Ackley objective in any dimension `d ≥ 1`. -/
theorem globalMin_multimodalAckley_twoWell3 {d : ℕ} [NeZero d] :
    {x : EuclideanSpace ℝ (Fin d) |
        IsMinOn (Optimization.multimodalMin Optimization.ackleyStandard twoWellCenters3)
          Set.univ x} = Set.range twoWellCenters3 ∧
      {x : EuclideanSpace ℝ (Fin d) |
        IsMinOn (Optimization.multimodalMin Optimization.ackleyStandard twoWellCenters3)
          Set.univ x}.ncard = 2 := by
  refine ⟨?_, Optimization.ncard_globalMin_multimodalMin_ackleyStandard
    injective_twoWellCenters3⟩
  ext x
  exact Optimization.isMinOn_multimodalMin_ackleyStandard_iff twoWellCenters3

/-- Exact global minimizer set `Set.range fourWellCenters73` and cardinality `4` for the
four-well multi-modal Ackley objective in any dimension `d ≥ 1`. -/
theorem globalMin_multimodalAckley_fourWell73 {d : ℕ} [NeZero d] :
    {x : EuclideanSpace ℝ (Fin d) |
        IsMinOn (Optimization.multimodalMin Optimization.ackleyStandard fourWellCenters73)
          Set.univ x} = Set.range fourWellCenters73 ∧
      {x : EuclideanSpace ℝ (Fin d) |
        IsMinOn (Optimization.multimodalMin Optimization.ackleyStandard fourWellCenters73)
          Set.univ x}.ncard = 4 := by
  refine ⟨?_, Optimization.ncard_globalMin_multimodalMin_ackleyStandard
    injective_fourWellCenters73⟩
  ext x
  exact Optimization.isMinOn_multimodalMin_ackleyStandard_iff fourWellCenters73

end MultimodalBenchmarks

section PolarizedCBO

/-- Polarized CBO cluster centroid $c_j = (\sum_{i=1}^N p_{ij} e^{-\alpha \mathcal{E}(x_i)})^{-1}
\sum_{i=1}^N p_{ij} e^{-\alpha \mathcal{E}(x_i)} x_i$ (Section 6.3, line 501). -/
noncomputable def polarizedCBOCentroid {d N J_c : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (p : Fin N → Fin J_c → ℝ) (α : ℝ)
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin J_c) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ i : Fin N, p i j * Real.exp (-α * E_obj (x i)))⁻¹ •
    ∑ i : Fin N, (p i j * Real.exp (-α * E_obj (x i))) • x i

/-- Definitional unfolding of `polarizedCBOCentroid`. -/
lemma polarizedCBOCentroid_def {d N J_c : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (p : Fin N → Fin J_c → ℝ) (α : ℝ)
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin J_c) :
    polarizedCBOCentroid x p α E_obj j =
      (∑ i : Fin N, p i j * Real.exp (-α * E_obj (x i)))⁻¹ •
        ∑ i : Fin N, (p i j * Real.exp (-α * E_obj (x i))) • x i :=
  rfl

/-- Polarized CBO weighted consensus estimate $\hat{x}_i = \sum_{j=1}^{J_c} p_{ij} c_j$
(Section 6.3, line 505). -/
noncomputable def polarizedCBOEstimate {d N J_c : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (p : Fin N → Fin J_c → ℝ) (α : ℝ)
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin J_c, p i j • polarizedCBOCentroid x p α E_obj j

/-- Definitional unfolding of `polarizedCBOEstimate`. -/
lemma polarizedCBOEstimate_def {d N J_c : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (p : Fin N → Fin J_c → ℝ) (α : ℝ)
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    polarizedCBOEstimate x p α E_obj i =
      ∑ j : Fin J_c, p i j • polarizedCBOCentroid x p α E_obj j :=
  rfl

/-- Polarized CBO particle step `\eqref{eq:CBS}`:
$x_i' = x_i + \nu(\hat{x}_i - x_i) + \sigma D(x_i)\xi$. -/
noncomputable def polarizedCBOUpdate {d : ℕ} (ν σ : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat_i x_i ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x_i + ν • (xHat_i - x_i) + σ • D x_i ξ

/-- Definitional unfolding of `polarizedCBOUpdate`. -/
lemma polarizedCBOUpdate_def {d : ℕ} (ν σ : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat_i x_i ξ : EuclideanSpace ℝ (Fin d)) :
    polarizedCBOUpdate ν σ D xHat_i x_i ξ =
      x_i + ν • (xHat_i - x_i) + σ • D x_i ξ :=
  rfl

/-- Hard Voronoi cluster assignment $p_{ij} = \mathbf{1}_{x_i \in \mathcal{C}_j}$ via
`leaderClusterIdx` (Section 6.3, lines 512--517). -/
noncomputable def polarizedHardWeight {d N J_c : ℕ} [NeZero J_c]
    (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (j : Fin J_c) : ℝ :=
  if leaderClusterIdx leaders (x i) = j then 1 else 0

/-- Definitional unfolding of `polarizedHardWeight`. -/
lemma polarizedHardWeight_def {d N J_c : ℕ} [NeZero J_c]
    (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (j : Fin J_c) :
    polarizedHardWeight leaders x i j =
      if leaderClusterIdx leaders (x i) = j then 1 else 0 :=
  rfl

/-- `polarizedHardWeight` equals `1` if and only if `x i ∈ leaderCluster leaders j`. -/
theorem polarizedHardWeight_eq_one_iff {d N J_c : ℕ} [NeZero J_c]
    (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (j : Fin J_c) :
    polarizedHardWeight leaders x i j = 1 ↔ x i ∈ leaderCluster leaders j := by
  rw [polarizedHardWeight_def, mem_leaderCluster_iff_leaderClusterIdx_eq]
  split_ifs with h <;> simp [h]

/-- Under hard Voronoi weights `polarizedHardWeight`, `polarizedCBOEstimate` evaluates to the
centroid of `x i`'s assigned cluster `leaderClusterIdx leaders (x i)`. -/
theorem polarizedCBOEstimate_eq_polarizedCBOCentroid_of_hardWeight {d N J_c : ℕ} [NeZero J_c]
    (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    polarizedCBOEstimate x (polarizedHardWeight leaders x) α E_obj i =
      polarizedCBOCentroid x (polarizedHardWeight leaders x) α E_obj
        (leaderClusterIdx leaders (x i)) := by
  rw [polarizedCBOEstimate_def, Finset.sum_eq_single (leaderClusterIdx leaders (x i))]
  · simp [polarizedHardWeight_def]
  · intro j _ hne
    simp [polarizedHardWeight_def, Ne.symm hne]
  · intro hk
    exact (hk (Finset.mem_univ _)).elim

/-- Under hard Voronoi weights $p_{ij} = \mathbf{1}_{x_i \in \mathcal{C}_j}$, the Polarized CBO
estimate $\hat{x}_i$ coincides with the empirical localized consensus centroid
`Optimization.consensusPoint` of the particle measure $\sum_{m=1}^N \delta_{x_m}$ restricted to
`leaderCluster leaders (leaderClusterIdx leaders (x i))`. -/
theorem polarizedCBOEstimate_eq_empiricalLocalizedConsensus {d N J_c : ℕ} [NeZero J_c]
    (leaders : Fin J_c → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (E_obj : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    polarizedCBOEstimate x (polarizedHardWeight leaders x) α E_obj i =
      Optimization.consensusPoint
        (Measure.sum fun m : Fin N ↦ Measure.dirac (x m))
        (leaderCluster leaders (leaderClusterIdx leaders (x i))) α E_obj := by
  classical
  rw [polarizedCBOEstimate_eq_polarizedCBOCentroid_of_hardWeight]
  set k := leaderClusterIdx leaders (x i)
  set S := leaderCluster leaders k
  have hS : MeasurableSet S := measurableSet_leaderCluster leaders k
  have hrest : (Measure.sum fun m : Fin N ↦ Measure.dirac (x m)).restrict S =
      Measure.sum fun m : Fin N ↦ (Measure.dirac (x m)).restrict S :=
    Measure.restrict_sum (fun m : Fin N ↦ Measure.dirac (x m)) hS
  have hZ : Optimization.gibbsPartition
      (Measure.sum fun m : Fin N ↦ Measure.dirac (x m)) S α E_obj =
      ∑ m : Fin N, polarizedHardWeight leaders x m k * Real.exp (-α * E_obj (x m)) := by
    rw [Optimization.gibbsPartition_def, hrest,
      integral_sum_measure
        (integrable_sum_measure (fun m ↦ (integrable_dirac eNorm_lt_top).restrict)
          Summable.of_finite)]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [setIntegral_dirac, Optimization.gibbsWeight_def, polarizedHardWeight_def,
      mem_leaderCluster_iff_leaderClusterIdx_eq]
    split_ifs <;> simp
  have hnum : ∫ y in S, Optimization.gibbsWeight α E_obj y • y ∂
      (Measure.sum fun m : Fin N ↦ Measure.dirac (x m)) =
      ∑ m : Fin N, (polarizedHardWeight leaders x m k * Real.exp (-α * E_obj (x m))) • x m := by
    rw [hrest,
      integral_sum_measure
        (integrable_sum_measure (fun m ↦ (integrable_dirac eNorm_lt_top).restrict)
          Summable.of_finite)]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [setIntegral_dirac, Optimization.gibbsWeight_def, polarizedHardWeight_def,
      mem_leaderCluster_iff_leaderClusterIdx_eq]
    split_ifs <;> simp
  rw [polarizedCBOCentroid_def, Optimization.consensusPoint_def, hZ, hnum]

/-- On leaders (`b = true`) with $\nu_L = \nu$ and zero noise ($\sigma = 0$), Localized GKBO
and Polarized CBO execute the exact same deterministic relaxation step toward $\hat{x}_i$. -/
theorem localizedBinaryUpdate_true_eq_polarizedCBOUpdate_zero_noise {d : ℕ}
    (ν_F ν σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (xHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B1 : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (x_i x_star ξ_F ξ_P : EuclideanSpace ℝ (Fin d)) (b_star : Bool) :
    (localizedBinaryUpdate ν_F ν σ_F D xHat B1 x_i x_star ξ_F true b_star).1 =
      polarizedCBOUpdate ν 0 D (xHat x_i) x_i ξ_P := by
  simp [localizedBinaryUpdate_true, polarizedCBOUpdate_def]

end PolarizedCBO

end Papers.arxiv_2411_04840
