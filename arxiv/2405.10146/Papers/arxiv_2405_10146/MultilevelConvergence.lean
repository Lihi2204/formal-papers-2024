module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146 (2024), https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2405_10146.BridgeParticles

/-!
# Multilevel Convergence Rate, Coupled Bridge Estimates, and Cost Regimes

Formalizes the multilevel convergence analysis from Sections 4.2 and 5 of Arne Bouillon,
Toon Ingelaere, and Giovanni Samaey, *Single-ensemble multilevel Monte Carlo for discrete ensemble
Kalman methods* (`arXiv:2405.10146v2`, `ms.tex`), proved under
standard Lean axioms:

1. **Multilevel sample allocation and coupled auxiliary ensemble**: `IsMlSampleAllocation`,
   `isMlSampleAllocation_mlSampleCount`, `mlAuxFineParticle`, and `mlAuxCoarseParticle`.
2. **Polylogarithmic domination & Remark 3 helper**:
   `asymptoticLe_logb_pow_rpow` and `asymptoticLe_mul_logb_pow_rpow_one_sub`.
3. **Lemma 2**: `memLpGeTwo_mlThetaHat_aux` and
   `mlThetaHat_aux_sub_theta_aux_le`, bounding the multilevel estimator on the coupled auxiliary
   ensemble against the level-$L$ mean-field functional at rate $\varepsilon$.

## Main declarations

* `IsMlSampleAllocation`, `isMlSampleAllocation_iff`, `isMlSampleAllocation_mlSampleCount`.
* `mlAuxFineParticle`, `mlAuxCoarseParticle`.
* `asymptoticLe_logb_pow_rpow`, `asymptoticLe_mul_logb_pow_rpow_one_sub` (Remark 3 helper).
* `memLpGeTwo_mlThetaHat_aux`, `mlThetaHat_aux_sub_theta_aux_le` (Lemma 2).

## Source correspondence

Anchored to `ms.tex`, Sections 4.2 and 5:
* Equation (16) and Section 5 (`ms.tex:270, 315`): `IsMlSampleAllocation`,
  `isMlSampleAllocation_mlSampleCount`, `mlAuxFineParticle`, `mlAuxCoarseParticle`.
* Remark 3 (`ms.tex:310`, logarithmic factor bound): `asymptoticLe_logb_pow_rpow`,
  `asymptoticLe_mul_logb_pow_rpow_one_sub`.
* Lemma 2 (`ms.tex:345`): `mlThetaHat_aux_sub_theta_aux_le`.

## Formalization Notes

None. (See `MultilevelCost.lean` for Theorem 1, Equation (18) in the $\beta = \gamma$
boundary regime.)
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

universe u

/-! ### 1. Multilevel Sample Allocation, Coupled Auxiliary Ensemble, and Log-Power Helpers -/

section AllocationAndAux

/-- Uniform two-sided multilevel sample scaling `J ε ℓ ≂ mlSampleCountIdeal β γ ε ℓ` across all
active levels `0 ≤ ℓ ≤ mlNumLevels β ε`. -/
def IsMlSampleAllocation (β γ : ℝ) (J : ℝ → ℕ → ℕ) : Prop :=
  ∃ ε₀ > (0 : ℝ), ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ℓ ≤ mlNumLevels β ε,
      0 < J ε ℓ ∧
      c_lo * mlSampleCountIdeal β γ ε ℓ ≤ (J ε ℓ : ℝ) ∧
      (J ε ℓ : ℝ) ≤ c_hi * mlSampleCountIdeal β γ ε ℓ

/-- Definitional expansion of `IsMlSampleAllocation`. -/
theorem isMlSampleAllocation_def (β γ : ℝ) (J : ℝ → ℕ → ℕ) :
    IsMlSampleAllocation β γ J =
      (∃ ε₀ > (0 : ℝ), ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ),
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ℓ ≤ mlNumLevels β ε,
          0 < J ε ℓ ∧
          c_lo * mlSampleCountIdeal β γ ε ℓ ≤ (J ε ℓ : ℝ) ∧
          (J ε ℓ : ℝ) ≤ c_hi * mlSampleCountIdeal β γ ε ℓ) := by
  unfold IsMlSampleAllocation; rfl

/-- Equivalence characterization of `IsMlSampleAllocation`. -/
@[grind =]
theorem isMlSampleAllocation_iff {β γ : ℝ} {J : ℝ → ℕ → ℕ} :
    IsMlSampleAllocation β γ J ↔
      ∃ ε₀ > (0 : ℝ), ∃ c_lo > (0 : ℝ), ∃ c_hi > (0 : ℝ),
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ℓ ≤ mlNumLevels β ε,
          0 < J ε ℓ ∧
          c_lo * mlSampleCountIdeal β γ ε ℓ ≤ (J ε ℓ : ℝ) ∧
          (J ε ℓ : ℝ) ≤ c_hi * mlSampleCountIdeal β γ ε ℓ := by
  unfold IsMlSampleAllocation; rfl

/-- Canonical integer sample counts `mlSampleCount cJ β γ` satisfy `IsMlSampleAllocation β γ` for
every `0 < cJ` and `0 < β`. -/
theorem isMlSampleAllocation_mlSampleCount {cJ β γ : ℝ} (hcJ : 0 < cJ) (hβ : 0 < β) :
    IsMlSampleAllocation β γ (mlSampleCount cJ β γ) := by
  refine ⟨(2 : ℝ) ^ (-β / 2), Real.rpow_pos_of_pos zero_lt_two _, cJ, hcJ, cJ + 1, by linarith,
    fun ε hε0 hε ℓ hℓ ↦ ⟨mlSampleCount_pos cJ β γ ε ℓ, ?_⟩⟩
  exact mlSampleCount_bounds_of_le_mlNumLevels hcJ hβ hε0 hε hℓ

/-- Step-indexed coupled fine auxiliary multilevel particle
`\bar u_n^{\ell, F, j} = \bar u_n^\ell(\omega^{\ell,j})`. -/
def mlAuxFineParticleStep {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin (L + 1)) (j : Fin (J ℓ))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) : EuclideanSpace ℝ (Fin du) :=
  auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ.1 n (ωs ⟨ℓ, j⟩)

/-- Definitional expansion of `mlAuxFineParticleStep`. -/
theorem mlAuxFineParticleStep_def {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) :
    mlAuxFineParticleStep G G_approx Θ Ψ u₀ ξ L J n =
      fun ℓ j ωs ↦ auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ.1 n (ωs ⟨ℓ, j⟩) := by
  unfold mlAuxFineParticleStep; rfl

/-- Pointwise evaluation formula for `mlAuxFineParticleStep`. -/
@[simp, grind =]
theorem mlAuxFineParticleStep_apply {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin (L + 1)) (j : Fin (J ℓ))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlAuxFineParticleStep G G_approx Θ Ψ u₀ ξ L J n ℓ j ωs =
      auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ.1 n (ωs ⟨ℓ, j⟩) := by
  unfold mlAuxFineParticleStep; rfl

/-- Coupled fine auxiliary multilevel particle
`\bar u_n^{\ell, F, j} = \bar u_n^\ell(\omega^{\ell,j})`. -/
def mlAuxFineParticle {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin (L + 1)) (j : Fin (J ℓ))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) : EuclideanSpace ℝ (Fin du) :=
  mlAuxFineParticleStep (fun _ ↦ G) (fun _ ↦ G_approx) Θ Ψ u₀ ξ L J n ℓ j ωs

/-- Definitional expansion of `mlAuxFineParticle`. -/
theorem mlAuxFineParticle_def {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) :
    mlAuxFineParticle G G_approx Θ Ψ u₀ ξ L J n =
      fun ℓ j ωs ↦ auxParticle G G_approx Θ Ψ u₀ ξ ℓ.1 n (ωs ⟨ℓ, j⟩) := by
  unfold mlAuxFineParticle mlAuxFineParticleStep; rfl

/-- Pointwise evaluation formula for `mlAuxFineParticle`. -/
@[simp, grind =]
theorem mlAuxFineParticle_apply {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin (L + 1)) (j : Fin (J ℓ))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlAuxFineParticle G G_approx Θ Ψ u₀ ξ L J n ℓ j ωs =
      auxParticle G G_approx Θ Ψ u₀ ξ ℓ.1 n (ωs ⟨ℓ, j⟩) := by
  unfold mlAuxFineParticle mlAuxFineParticleStep; rfl

/-- Step-indexed coupled coarse auxiliary multilevel particle
`\bar u_n^{\ell, C, j} = \bar u_n^{\ell - 1}(\omega^{\ell, j})`. -/
def mlAuxCoarseParticleStep {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin L) (j : Fin (J (ℓ.1 + 1)))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) : EuclideanSpace ℝ (Fin du) :=
  auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ.1 n (ωs ⟨ℓ.succ, j⟩)

/-- Definitional expansion of `mlAuxCoarseParticleStep`. -/
theorem mlAuxCoarseParticleStep_def {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) :
    mlAuxCoarseParticleStep G G_approx Θ Ψ u₀ ξ L J n =
      fun ℓ j ωs ↦ auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ.1 n (ωs ⟨ℓ.succ, j⟩) := by
  unfold mlAuxCoarseParticleStep; rfl

/-- Pointwise evaluation formula for `mlAuxCoarseParticleStep`. -/
@[simp, grind =]
theorem mlAuxCoarseParticleStep_apply {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin L) (j : Fin (J (ℓ.1 + 1)))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlAuxCoarseParticleStep G G_approx Θ Ψ u₀ ξ L J n ℓ j ωs =
      auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ.1 n (ωs ⟨ℓ.succ, j⟩) := by
  unfold mlAuxCoarseParticleStep; rfl

/-- Coupled coarse auxiliary multilevel particle
`\bar u_n^{\ell, C, j} = \bar u_n^{\ell - 1}(\omega^{\ell, j})`. -/
def mlAuxCoarseParticle {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin L) (j : Fin (J (ℓ.1 + 1)))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) : EuclideanSpace ℝ (Fin du) :=
  mlAuxCoarseParticleStep (fun _ ↦ G) (fun _ ↦ G_approx) Θ Ψ u₀ ξ L J n ℓ j ωs

/-- Definitional expansion of `mlAuxCoarseParticle`. -/
theorem mlAuxCoarseParticle_def {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) :
    mlAuxCoarseParticle G G_approx Θ Ψ u₀ ξ L J n =
      fun ℓ j ωs ↦ auxParticle G G_approx Θ Ψ u₀ ξ ℓ.1 n (ωs ⟨ℓ.succ, j⟩) := by
  unfold mlAuxCoarseParticle mlAuxCoarseParticleStep; rfl

/-- Pointwise evaluation formula for `mlAuxCoarseParticle`. -/
@[simp, grind =]
theorem mlAuxCoarseParticle_apply {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}
    (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin L) (j : Fin (J (ℓ.1 + 1)))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlAuxCoarseParticle G G_approx Θ Ψ u₀ ξ L J n ℓ j ωs =
      auxParticle G G_approx Θ Ψ u₀ ξ ℓ.1 n (ωs ⟨ℓ.succ, j⟩) := by
  unfold mlAuxCoarseParticle mlAuxCoarseParticleStep; rfl

/-- Polylogarithmic-to-power domination: `(log₂(ε⁻¹)) ^ k ≲ ε ^ (-δ)` as `ε → 0⁺` for every
`k : ℕ` and `δ > 0`. -/
theorem asymptoticLe_logb_pow_rpow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    AsymptoticLe (fun ε ↦ (Real.logb 2 ε⁻¹) ^ k) (fun ε ↦ ε ^ (-δ)) := by
  rw [asymptoticLe_iff]
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun ε hε0 hε1 ↦ ?_⟩
    rw [pow_zero, one_mul]
    simpa using Real.rpow_le_rpow_of_nonpos hε0 hε1 (neg_nonpos.mpr hδ.le)
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let α : ℝ := δ / (k : ℝ)
    have hα : 0 < α := div_pos hδ hk_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let c : ℝ := (1 / (α * Real.log 2)) ^ k
    refine ⟨1, zero_lt_one, c, pow_pos (by positivity) k, fun ε hε0 hε1 ↦ ?_⟩
    have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε0
    have hlogb_nn : 0 ≤ Real.logb 2 ε⁻¹ :=
      Real.logb_nonneg one_lt_two ((one_le_inv₀ hε0).mpr hε1)
    have hlog_le : Real.log ((ε⁻¹) ^ α) ≤ (ε⁻¹) ^ α := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hinv_pos α)]
    rw [Real.log_rpow hinv_pos] at hlog_le
    have hlogb_le : Real.logb 2 ε⁻¹ ≤ (1 / (α * Real.log 2)) * (ε⁻¹) ^ α := by
      rw [Real.logb, one_div_mul_eq_div, le_div_iff₀ (mul_pos hα hlog2)]
      calc Real.log ε⁻¹ / Real.log 2 * (α * Real.log 2)
          = α * Real.log ε⁻¹ := by field_simp [hlog2.ne']
        _ ≤ (ε⁻¹) ^ α := hlog_le
    calc (Real.logb 2 ε⁻¹) ^ k
        ≤ ((1 / (α * Real.log 2)) * (ε⁻¹) ^ α) ^ k := pow_le_pow_left₀ hlogb_nn hlogb_le k
      _ = c * ((ε⁻¹) ^ α) ^ k := mul_pow _ _ k
      _ = c * (ε⁻¹) ^ (α * (k : ℝ)) := by
          rw [← Real.rpow_natCast ((ε⁻¹) ^ α) k, ← Real.rpow_mul hinv_pos.le]
      _ = c * ε ^ (-δ) := by
          have hαk : α * (k : ℝ) = δ := div_mul_cancel₀ δ hk_pos.ne'
          rw [hαk, Real.inv_rpow hε0.le, Real.rpow_neg hε0.le]

/-- **Remark 3**: `ε * (log₂(ε⁻¹)) ^ N ≲ ε ^ (1 - δ)` as
`ε → 0⁺` for every `N : ℕ` and `δ > 0`. -/
theorem asymptoticLe_mul_logb_pow_rpow_one_sub (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    AsymptoticLe (fun ε ↦ ε * (Real.logb 2 ε⁻¹) ^ N) (fun ε ↦ ε ^ (1 - δ)) := by
  have hlog := asymptoticLe_logb_pow_rpow N hδ
  rw [asymptoticLe_iff] at hlog ⊢
  rcases hlog with ⟨ε₀, hε₀, c, hc, H⟩
  refine ⟨ε₀, hε₀, c, hc, fun ε hε0 hε ↦ ?_⟩
  calc ε * (Real.logb 2 ε⁻¹) ^ N
      ≤ ε * (c * ε ^ (-δ)) := mul_le_mul_of_nonneg_left (H ε hε0 hε) hε0.le
    _ = c * (ε ^ (1 : ℝ) * ε ^ (-δ)) := by rw [Real.rpow_one]; ring
    _ = c * ε ^ (1 - δ) := by rw [← Real.rpow_add hε0, sub_eq_add_neg]

private lemma exists_eps_mul_logb_pow_le (k : ℕ) {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    ∃ ε_small > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε_small →
      C * ε * (Real.logb 2 ε⁻¹) ^ k ≤ d := by
  have hsub := asymptoticLe_mul_logb_pow_rpow_one_sub k (δ := 1 / 2) (by norm_num)
  rw [asymptoticLe_iff] at hsub
  rcases hsub with ⟨ε₁, hε₁, c, hc, H⟩
  let r_target : ℝ := (d / (C * c)) ^ (2 : ℝ)
  have hr_pos : 0 < r_target := Real.rpow_pos_of_pos (by positivity) 2
  refine ⟨min ε₁ r_target, lt_min hε₁ hr_pos, fun ε hε0 hε ↦ ?_⟩
  have h1 := H ε hε0 (hε.trans (min_le_left _ _))
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at h1
  have h2 : ε ^ (1 / 2 : ℝ) ≤ d / (C * c) := by
    calc ε ^ (1 / 2 : ℝ)
        ≤ r_target ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hε0.le (hε.trans (min_le_right _ _)) (by norm_num)
      _ = d / (C * c) := by
          dsimp only [r_target]
          rw [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
            Real.rpow_one]
  calc C * ε * (Real.logb 2 ε⁻¹) ^ k
      = C * (ε * (Real.logb 2 ε⁻¹) ^ k) := by ring
    _ ≤ C * (c * ε ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h1 hC.le
    _ ≤ C * (c * (d / (C * c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hc.le) hC.le
    _ = d := by field_simp [hC.ne', hc.ne']

end AllocationAndAux

/-! ### 2. Lemma 2: Multilevel Estimator Error on the Coupled Auxiliary Ensemble -/

section BridgeTheta

private lemma memLpGeTwo_thetaHat_aux_level {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Eθ' : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Eθ']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {Θ' : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ'}
    {thetaHat' : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ'}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hΘ' : IsEstimatorRegular P IsAdmissible Θ' thetaHat')
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {L : ℕ} {J : ℕ → ℕ} {n : ℕ} (hn : n ≤ N) (m : Fin (L + 1)) (hJm : 0 < J m)
    (k : ℕ) :
    MemLpGeTwo (mlEnsembleMeasure P L J)
      (thetaHat'
        (fun j ωs ↦ auxParticleStep G G_approx Θ Ψ u₀ ξ k n (ωs ⟨m, j⟩))
        (fun j ↦ evalModel (G_approx n k) (fun ωs' ↦ ωs' ⟨m, j⟩)
          (fun ωs ↦ auxParticleStep G G_approx Θ Ψ u₀ ξ k n (ωs ⟨m, j⟩)))) := by
  let uAux := auxParticleStep G G_approx Θ Ψ u₀ ξ k n
  have huAux : MemLpGeTwo P uAux := memLpGeTwo_auxParticleStep hG hGapprox_adm hΨ hu₀ hξ k hn
  have hguAux : MemLpGeTwo P (evalModel (G_approx n k) id uAux) :=
    memLpGeTwo_evalModel_auxParticleStep hG hGapprox_adm hΨ hu₀ hξ k hn
  rw [isEstimatorRegular_iff] at hΘ'
  obtain ⟨r, hr, d, hd, _, _, _, _, _, _, _, _, h_i, -, -, -⟩ := hΘ' huAux 2 le_rfl
  let P' := mlEnsembleMeasure P L J
  let π : Fin (J m) → (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → Ω := fun j ωs ↦ ωs ⟨m, j⟩
  have hπ : ∀ j, MeasurePreserving (π j) P' P := measurePreserving_mlParticleProj P L J m
  have hu_j : ∀ j, MemLpGeTwo P' (fun ωs ↦ uAux (π j ωs)) :=
    fun j ↦ huAux.comp_measurePreserving (hπ j)
  have hgu_j : ∀ j, MemLpGeTwo P' (evalModel (G_approx n k) (π j) (fun ωs ↦ uAux (π j ωs))) :=
    fun j ↦ hguAux.comp_measurePreserving (hπ j)
  have hball : ∀ j, rvLpNorm P' r ((fun ωs ↦ uAux (π j ωs)) - uAux ∘ π j) ≤ d := fun j ↦ by
    have h0 : (fun ωs ↦ uAux (π j ωs)) - uAux ∘ π j = 0 := by ext ωs i; simp
    rw [h0, rvLpNorm_zero (by linarith)]
    exact hd.le
  exact (h_i _ P' hJm π hπ (hGapprox_adm n hn k) (hGapprox_adm n hn k)
    hu_j hu_j hgu_j hgu_j hball hball).1

/-- Step-indexed version of `memLpGeTwo_mlThetaHat_aux`. -/
theorem memLpGeTwo_mlThetaHatStep_aux {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Eθ' : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Eθ']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {Θ' : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ'}
    {thetaHat' : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ'}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hΘ' : IsEstimatorRegular P IsAdmissible Θ' thetaHat')
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {L : ℕ} {J : ℕ → ℕ} (hJ : ∀ ℓ ≤ L, 0 < J ℓ) {n : ℕ} (hn : n ≤ N) :
    MemLpGeTwo (mlEnsembleMeasure P L J)
      (mlThetaHatStep G_approx thetaHat' n L J
        (mlAuxFineParticleStep G G_approx Θ Ψ u₀ ξ L J n)
        (mlAuxCoarseParticleStep G G_approx Θ Ψ u₀ ξ L J n)) := by
  rw [mlThetaHatStep_def, mlAuxFineParticleStep_def, mlAuxCoarseParticleStep_def]
  refine (memLpGeTwo_thetaHat_aux_level hG hGapprox_adm hΨ hΘ' hu₀ hξ hn 0
    (hJ 0 (Nat.zero_le L)) 0).add (MemLpGeTwo.sum Finset.univ fun ℓ _ ↦ ?_)
  exact (memLpGeTwo_thetaHat_aux_level hG hGapprox_adm hΨ hΘ' hu₀ hξ hn ℓ.succ
    (hJ (ℓ.1 + 1) (by omega)) (ℓ.1 + 1)).sub
    (memLpGeTwo_thetaHat_aux_level hG hGapprox_adm hΨ hΘ' hu₀ hξ hn ℓ.succ
      (hJ (ℓ.1 + 1) (by omega)) ℓ.1)

/-- `mlThetaHat` evaluated on the coupled auxiliary ensemble belongs to `MemLpGeTwo` whenever all
active sample counts `J ℓ` (`ℓ ≤ L`) are positive. -/
theorem memLpGeTwo_mlThetaHat_aux {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Eθ' : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Eθ']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {Θ' : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ'}
    {thetaHat' : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ'}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hΘ' : IsEstimatorRegular P IsAdmissible Θ' thetaHat')
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {L : ℕ} {J : ℕ → ℕ} (hJ : ∀ ℓ ≤ L, 0 < J ℓ) {n : ℕ} (hn : n ≤ N) :
    MemLpGeTwo (mlEnsembleMeasure P L J)
      (mlThetaHat G_approx thetaHat' L J
        (mlAuxFineParticle G G_approx Θ Ψ u₀ ξ L J n)
        (mlAuxCoarseParticle G G_approx Θ Ψ u₀ ξ L J n)) :=
  memLpGeTwo_mlThetaHatStep_aux (fun _ _ ↦ hG) (fun _ _ ↦ hGapprox_adm) hΨ hΘ' hu₀ hξ hJ hn

private lemma sum_bridge_sample_bound {β γ ε c_lo : ℝ} (hβ : 0 < β) (hc_lo : 0 < c_lo)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε2 : ε ≤ (2 : ℝ) ^ (-β / 2))
    {J : ℕ → ℕ} (hJ : ∀ m ≤ mlNumLevels β ε, c_lo * mlSampleCountIdeal β γ ε m ≤ (J m : ℝ)) :
    let L := mlNumLevels β ε
    ∑ m : Fin (L + 1), (J m.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2) ≤
      c_lo ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (β / 2) *
        (if γ < β then (1 - (2 : ℝ) ^ ((γ - β) / 3))⁻¹
         else if β = γ then 2
         else (2 : ℝ) ^ ((γ - β) / 3) / ((2 : ℝ) ^ ((γ - β) / 3) - 1)) * ε := by
  intro L
  have hL_one : 1 ≤ (L : ℝ) := one_le_mlNumLevels_cast hβ hε0 hε2
  have hL_eps : (2 : ℝ) ^ (-β * (L : ℝ) / 2) ≤ (2 : ℝ) ^ (β / 2) * ε :=
    (two_rpow_neg_half_beta_mlNumLevels_bounds hβ hε0 hε1).2
  let q : ℝ := (2 : ℝ) ^ ((γ - β) / 3)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hterm : ∀ m : Fin (L + 1),
      (J m.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2) ≤
        c_lo ^ (-(1 / 2 : ℝ)) *
          ((mlSampleCountIdeal β γ ε m.1) ^ (-(1 / 2 : ℝ)) *
            (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2)) := fun m ↦ by
    have hm_le : m.1 ≤ L := Nat.lt_succ_iff.mp m.2
    have hid_pos : 0 < mlSampleCountIdeal β γ ε m.1 :=
      lt_of_lt_of_le zero_lt_one (one_le_mlSampleCountIdeal hβ hε0 hε2 hm_le)
    have hJ_lo := hJ m.1 hm_le
    have hrpow : (J m.1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (c_lo * mlSampleCountIdeal β γ ε m.1) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc_lo hid_pos) hJ_lo (by norm_num)
    rw [Real.mul_rpow hc_lo.le hid_pos.le] at hrpow
    calc (J m.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2)
        ≤ (c_lo ^ (-(1 / 2 : ℝ)) * (mlSampleCountIdeal β γ ε m.1) ^ (-(1 / 2 : ℝ))) *
            (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg zero_le_two _)
      _ = _ := by ring
  have h_id_m : ∀ m : Fin (L + 1),
      (mlSampleCountIdeal β γ ε m.1) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2) =
        q ^ m.1 *
          (if γ < β then (2 : ℝ) ^ (-β * (L : ℝ) / 2)
           else if β = γ then ((L : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β * (L : ℝ) / 2)
           else (2 : ℝ) ^ (-((β + 2 * γ) / 6) * (L : ℝ))) := fun m ↦ by
    rw [mlSampleCountIdeal_def]
    change ((2 : ℝ) ^ (-((β + 2 * γ) / 3) * (m.1 : ℝ)) * _) ^ (-(1 / 2 : ℝ)) * _ = _
    have hm_part : ((2 : ℝ) ^ (-((β + 2 * γ) / 3) * (m.1 : ℝ))) ^ (-(1 / 2 : ℝ)) *
        (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2) = q ^ m.1 := by
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      dsimp only [q]
      rw [← Real.rpow_natCast _ m.1, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (by split_ifs <;> positivity),
      mul_right_comm, hm_part]
    congr 1
    split_ifs with h1 h2
    · rw [← Real.rpow_mul zero_le_two]
      congr 1; ring
    · rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg zero_le_two _),
        ← Real.rpow_mul zero_le_two]
      congr 2; ring
    · rw [← Real.rpow_mul zero_le_two]
      congr 1; ring
  have hsum_le : ∑ m : Fin (L + 1),
      (J m.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2) ≤
      c_lo ^ (-(1 / 2 : ℝ)) * ((∑ m : Fin (L + 1), q ^ m.1) *
        (if γ < β then (2 : ℝ) ^ (-β * (L : ℝ) / 2)
         else if β = γ then ((L : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β * (L : ℝ) / 2)
         else (2 : ℝ) ^ (-((β + 2 * γ) / 6) * (L : ℝ)))) := by
    calc _ ≤ ∑ m : Fin (L + 1), c_lo ^ (-(1 / 2 : ℝ)) *
            ((mlSampleCountIdeal β γ ε m.1) ^ (-(1 / 2 : ℝ)) *
              (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2)) := Finset.sum_le_sum fun m _ ↦ hterm m
      _ = c_lo ^ (-(1 / 2 : ℝ)) * ∑ m : Fin (L + 1),
            ((mlSampleCountIdeal β γ ε m.1) ^ (-(1 / 2 : ℝ)) *
              (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2)) := (Finset.mul_sum _ _ _).symm
      _ = _ := by
          simp_rw [h_id_m]
          rw [← Finset.sum_mul]
  refine hsum_le.trans ?_
  have hclo_nn : 0 ≤ c_lo ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hc_lo.le _
  split_ifs with h1 h2
  · have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hgeom := sum_pow_fin_le_of_lt_one hq_pos.le hq_lt (L + 1)
    have hinv_nn : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hq_lt.le)
    calc c_lo ^ (-(1 / 2 : ℝ)) * ((∑ m : Fin (L + 1), q ^ m.1) * (2 : ℝ) ^ (-β * (L : ℝ) / 2))
        ≤ c_lo ^ (-(1 / 2 : ℝ)) * ((1 - q)⁻¹ * ((2 : ℝ) ^ (β / 2) * ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hgeom hL_eps (Real.rpow_nonneg zero_le_two _) hinv_nn) hclo_nn
      _ = _ := by ring
  · have hq1 : q = 1 := by
      dsimp only [q]
      rw [h2, sub_self, zero_div, Real.rpow_zero]
    have hsum_eq : ∑ m : Fin (L + 1), q ^ m.1 = (L : ℝ) + 1 := by
      simp [hq1, Nat.cast_add, Nat.cast_one]
    have hL_pos : 0 < (L : ℝ) := lt_of_lt_of_le zero_lt_one hL_one
    have hL_rpow : ((L : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = (L : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast (L : ℝ) 2, ← Real.rpow_mul hL_pos.le]
      norm_num
      rw [Real.rpow_neg_one]
    have hL_rat : ((L : ℝ) + 1) * (L : ℝ)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hL_pos]
      linarith
    rw [hsum_eq, hL_rpow]
    calc c_lo ^ (-(1 / 2 : ℝ)) *
          (((L : ℝ) + 1) * ((L : ℝ)⁻¹ * (2 : ℝ) ^ (-β * (L : ℝ) / 2)))
        = c_lo ^ (-(1 / 2 : ℝ)) *
          ((((L : ℝ) + 1) * (L : ℝ)⁻¹) * (2 : ℝ) ^ (-β * (L : ℝ) / 2)) := by ring
      _ ≤ c_lo ^ (-(1 / 2 : ℝ)) * (2 * ((2 : ℝ) ^ (β / 2) * ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hL_rat hL_eps (Real.rpow_nonneg zero_le_two _) zero_le_two) hclo_nn
      _ = _ := by ring
  · have hβ_lt_γ : β < γ := lt_of_le_of_ne (le_of_not_gt h1) h2
    have hq_gt : 1 < q := Real.one_lt_rpow one_lt_two (by linarith)
    have hgeom := sum_pow_fin_succ_le_of_one_lt hq_gt L
    have hqL : q ^ L * (2 : ℝ) ^ (-((β + 2 * γ) / 6) * (L : ℝ)) =
        (2 : ℝ) ^ (-β * (L : ℝ) / 2) := by
      dsimp only [q]
      rw [← Real.rpow_natCast _ L, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    have hq_rat_nn : 0 ≤ q / (q - 1) := div_nonneg hq_pos.le (sub_pos.mpr hq_gt).le
    calc c_lo ^ (-(1 / 2 : ℝ)) *
          ((∑ m : Fin (L + 1), q ^ m.1) * (2 : ℝ) ^ (-((β + 2 * γ) / 6) * (L : ℝ)))
        ≤ c_lo ^ (-(1 / 2 : ℝ)) *
          (((q / (q - 1)) * q ^ L) * (2 : ℝ) ^ (-((β + 2 * γ) / 6) * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hgeom (Real.rpow_nonneg zero_le_two _)) hclo_nn
      _ = c_lo ^ (-(1 / 2 : ℝ)) * ((q / (q - 1)) * (2 : ℝ) ^ (-β * (L : ℝ) / 2)) := by
          rw [mul_assoc (q / (q - 1)), hqL]
      _ ≤ c_lo ^ (-(1 / 2 : ℝ)) * ((q / (q - 1)) * ((2 : ℝ) ^ (β / 2) * ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_eps hq_rat_nn) hclo_nn
      _ = _ := by ring

/-- Step-indexed version of `mlThetaHat_aux_sub_theta_aux_le`. -/
theorem mlThetaHatStep_aux_sub_theta_aux_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Eθ' : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Eθ']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {Θ' : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ'}
    {thetaHat' : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ'}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : ∀ n ≤ N, IsModelHierarchy P (G n) (G_approx n) cost β γ)
    (hG_adm : ∀ n ≤ N, IsAdmissible (G n))
    (hGapprox_adm : ∀ n ≤ N, ∀ ℓ, IsAdmissible (G_approx n ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
      (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n))))
    (hΘ' : IsEstimatorRegular P IsAdmissible Θ' thetaHat')
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {J : ℝ → ℕ → ℕ} (hJ : IsMlSampleAllocation β γ J)
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uAuxF := mlAuxFineParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) n
      let uAuxC := mlAuxCoarseParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) n
      let uAuxL := auxParticleStep G G_approx Θ Ψ u₀ ξ L n
      rvLpNorm (mlEnsembleMeasure P L (J ε)) p
        (fun ωs ↦ mlThetaHatStep G_approx thetaHat' n L (J ε) uAuxF uAuxC ωs -
          Θ' uAuxL (evalModel (G_approx n L) id uAuxL)) ≤ C * ε := by
  have hp1 : 1 ≤ p := by linarith
  have hΘ'_orig : IsEstimatorRegular P IsAdmissible Θ' thetaHat' := hΘ'
  obtain ⟨hβ, _, hmod⟩ := isModelHierarchy_iff.mp (hG n hn)
  rw [isEstimatorRegular_iff] at hΘ'
  let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
  have huBar : MemLpGeTwo P uBar := memLpGeTwo_meanFieldParticleStep hG hG_adm hΨ hu₀ hξ hn
  let uAux := fun k : ℕ ↦ auxParticleStep G G_approx Θ Ψ u₀ ξ k n
  let guAux := fun k : ℕ ↦ evalModel (G_approx n k) id (uAux k)
  have huAux : ∀ k, MemLpGeTwo P (uAux k) :=
    fun k ↦ memLpGeTwo_auxParticleStep hG hGapprox_adm hΨ hu₀ hξ k hn
  have hguAux : ∀ k, MemLpGeTwo P (guAux k) :=
    fun k ↦ memLpGeTwo_evalModel_auxParticleStep hG hGapprox_adm hΨ hu₀ hξ k hn
  -- Fine-level parameters centered at uBar
  obtain ⟨rθ, hrθ, dθ, hdθ, _, _, c₂θ, hc₂θ, _, _, _, _, -, h_ii_bar, -, -⟩ := hΘ' huBar p hp
  obtain ⟨dg, hdg, cg₁, hcg₁, _, _, cg₃, hcg₃, _, _, rg, hrg, hG_bar⟩ := hmod rθ hrθ huBar
  let r_eff := max rθ rg
  have hr_eff : 2 ≤ r_eff := le_trans hrθ (le_max_left _ _)
  let d_eff := min dθ dg
  have hd_eff : 0 < d_eff := lt_min hdθ hdg
  obtain ⟨ℓ₁, C_bar, hC_bar, h_bar_le⟩ :=
    meanFieldParticleStep_sub_auxParticleStep_le hG hG_adm hGapprox_adm hΨ hSθ hu₀ hξ hn hr_eff
  obtain ⟨ℓ₃, C_diff, hC_diff, h_diff_le⟩ :=
    auxParticleStep_succ_sub_auxParticleStep_le hG hG_adm hGapprox_adm hΨ hSθ hu₀ hξ hn hr_eff
  -- Threshold ℓ₂ ensuring C_bar * 2^(-β * k / 2) ≤ d_eff for k ≥ ℓ₂
  have h_tend : ∃ ℓ₂ : ℕ, ∀ k ≥ ℓ₂, C_bar * (2 : ℝ) ^ (-β * (k : ℝ) / 2) ≤ d_eff := by
    let target := d_eff / C_bar
    have ht_pos : 0 < target := div_pos hd_eff hC_bar
    let ℓ₂ := Nat.ceil (2 * Real.logb 2 target⁻¹ / β)
    refine ⟨ℓ₂, fun k hk ↦ ?_⟩
    have hk_cast : 2 * Real.logb 2 target⁻¹ / β ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    have hexp : -β * (k : ℝ) / 2 ≤ -Real.logb 2 target⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hk_cast hβ.le
      rw [mul_div_cancel₀ _ hβ.ne'] at hmul
      linarith
    have hrpow : (2 : ℝ) ^ (-β * (k : ℝ) / 2) ≤ target := by
      calc (2 : ℝ) ^ (-β * (k : ℝ) / 2)
          ≤ (2 : ℝ) ^ (-Real.logb 2 target⁻¹) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = target := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two (by norm_num)
              (inv_pos.mpr ht_pos), inv_inv]
    calc C_bar * (2 : ℝ) ^ (-β * (k : ℝ) / 2)
        ≤ C_bar * target := mul_le_mul_of_nonneg_left hrpow hC_bar.le
      _ = d_eff := mul_div_cancel₀ d_eff hC_bar.ne'
  obtain ⟨ℓ₂, hℓ₂⟩ := h_tend
  let ℓ₀ : ℕ := max ℓ₁ (max ℓ₂ ℓ₃)
  -- Coarse-level single-estimator constants centered at uAux k for k ∈ Fin (ℓ₀ + 1)
  have h_coarse_single : ∀ k : Fin (ℓ₀ + 1), ∃ c₃k > (0 : ℝ),
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        {Jm : ℕ}, 0 < Jm → ∀ (π : Fin Jm → Ω' → Ω), iIndepFun π P' →
        (∀ j, MeasurePreserving (π j) P' P) →
        rvLpNorm P' p (fun ω' ↦
          thetaHat' (fun j ω'' ↦ uAux k.1 (π j ω''))
            (fun j ω'' ↦ guAux k.1 (π j ω'')) ω' - Θ' (uAux k.1) (guAux k.1)) ≤
          c₃k * (Jm : ℝ) ^ (-(1 / 2 : ℝ)) := fun k ↦ by
    obtain ⟨rk, hrk, dk, hdk, _, _, _, _, c₃k, hc₃k, _, _, -, -, h_iii_k, -⟩ :=
      hΘ' (huAux k.1) p hp
    refine ⟨c₃k, hc₃k, fun Ω' _ P' _ Jm hJm π hind hπ ↦ ?_⟩
    have hb0 : rvLpNorm P rk (uAux k.1 - uAux k.1) ≤ dk := by
      rw [sub_self, rvLpNorm_zero (by linarith)]; exact hdk.le
    exact h_iii_k Ω' P' hJm π hind hπ (hGapprox_adm n hn k.1) (huAux k.1) (hguAux k.1) hb0
  choose c₃_vec hc₃_pos hc₃_bound using h_coarse_single
  let C_coarse : ℝ := Finset.univ.sup' Finset.univ_nonempty c₃_vec
  have hC_coarse : 0 < C_coarse :=
    lt_of_lt_of_le (hc₃_pos 0) (Finset.le_sup' c₃_vec (Finset.mem_univ 0))
  let C_fine : ℝ := c₂θ * ((1 + cg₁) * C_diff + 2 * cg₃)
  have hC_fine : 0 < C_fine := by positivity
  let C_term : ℝ :=
    max (2 * C_coarse * (2 : ℝ) ^ (β * (ℓ₀ : ℝ) / 2)) (C_fine * (2 : ℝ) ^ (β / 2))
  have hC_term : 0 < C_term := lt_max_of_lt_left (by positivity)
  rw [isMlSampleAllocation_iff] at hJ
  rcases hJ with ⟨ε_J, hε_J, c_lo, hc_lo, _, _, hJ_bounds⟩
  let ε₀ : ℝ := min ε_J (min 1 ((2 : ℝ) ^ (-β / 2)))
  have hε₀ : 0 < ε₀ :=
    lt_min hε_J (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _))
  let R_reg : ℝ :=
    if γ < β then (1 - (2 : ℝ) ^ ((γ - β) / 3))⁻¹
    else if β = γ then 2
    else (2 : ℝ) ^ ((γ - β) / 3) / ((2 : ℝ) ^ ((γ - β) / 3) - 1)
  have hR_reg_pos : 0 < R_reg := by
    dsimp only [R_reg]
    split_ifs with h1 h2
    · exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
    · exact zero_lt_two
    · have hlt : β < γ := lt_of_le_of_ne (le_of_not_gt h1) h2
      have hgt1 : 1 < (2 : ℝ) ^ ((γ - β) / 3) := Real.one_lt_rpow one_lt_two (by linarith)
      exact div_pos (Real.rpow_pos_of_pos zero_lt_two _) (sub_pos.mpr hgt1)
  let C_total : ℝ := C_term * (c_lo ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (β / 2) * R_reg)
  refine ⟨ε₀, hε₀, C_total, by positivity, fun ε hε0 hε ↦ ?_⟩
  have hε_J' : ε ≤ ε_J := hε.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ (2 : ℝ) ^ (-β / 2) := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  let L := mlNumLevels β ε
  let P' := mlEnsembleMeasure P L (J ε)
  have hJ_pos : ∀ m ≤ L, 0 < J ε m := fun m hm ↦ (hJ_bounds ε hε0 hε_J' m hm).1
  have hJ_lo : ∀ m ≤ L, c_lo * mlSampleCountIdeal β γ ε m ≤ (J ε m : ℝ) :=
    fun m hm ↦ (hJ_bounds ε hε0 hε_J' m hm).2.1
  let term0 : (((ℓ' : Fin (L + 1)) × Fin (J ε ℓ')) → Ω) → Eθ' := fun ωs ↦
    thetaHat' (fun j ωs' ↦ uAux 0 (ωs' ⟨0, j⟩))
      (fun j ωs' ↦ guAux 0 (ωs' ⟨0, j⟩)) ωs - Θ' (uAux 0) (guAux 0)
  let termDiff : Fin L → (((ℓ' : Fin (L + 1)) × Fin (J ε ℓ')) → Ω) → Eθ' := fun ℓ ωs ↦
    (thetaHat' (fun j ωs' ↦ uAux (ℓ.1 + 1) (ωs' ⟨ℓ.succ, j⟩))
        (fun j ωs' ↦ guAux (ℓ.1 + 1) (ωs' ⟨ℓ.succ, j⟩)) ωs -
     thetaHat' (fun j ωs' ↦ uAux ℓ.1 (ωs' ⟨ℓ.succ, j⟩))
        (fun j ωs' ↦ guAux ℓ.1 (ωs' ⟨ℓ.succ, j⟩)) ωs) -
    (Θ' (uAux (ℓ.1 + 1)) (guAux (ℓ.1 + 1)) - Θ' (uAux ℓ.1) (guAux ℓ.1))
  have h_decomp : (fun ωs ↦
      mlThetaHatStep G_approx thetaHat' n L (J ε)
        (mlAuxFineParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) n)
        (mlAuxCoarseParticleStep G G_approx Θ Ψ u₀ ξ L (J ε) n) ωs -
      Θ' (uAux L) (guAux L)) =
      fun ωs ↦ term0 ωs + ∑ ℓ : Fin L, termDiff ℓ ωs := by
    ext ωs
    have htel := mlmcTelescope_pointwise (fun k (_ : Unit) ↦ Θ' (uAux k) (guAux k)) L ()
    rw [mlThetaHatStep_apply, htel, sub_add_eq_sub_sub, add_sub_right_comm, add_sub_assoc,
      ← Finset.sum_sub_distrib]
    simp only [term0, termDiff, uAux, guAux, mlAuxFineParticleStep_def,
      mlAuxCoarseParticleStep_def, evalModel_def, id_eq, Fin.val_zero, Fin.val_succ]
  have hm0 : MemLpGeTwo P' term0 :=
    (memLpGeTwo_thetaHat_aux_level hG hGapprox_adm hΨ hΘ'_orig hu₀ hξ hn 0
      (hJ_pos 0 (Nat.zero_le L)) 0).sub (MemLpGeTwo.const _)
  have hmDiff : ∀ ℓ : Fin L, MemLpGeTwo P' (termDiff ℓ) := fun ℓ ↦
    ((memLpGeTwo_thetaHat_aux_level hG hGapprox_adm hΨ hΘ'_orig hu₀ hξ hn ℓ.succ
        (hJ_pos (ℓ.1 + 1) (by omega)) (ℓ.1 + 1)).sub
      (memLpGeTwo_thetaHat_aux_level hG hGapprox_adm hΨ hΘ'_orig hu₀ hξ hn ℓ.succ
        (hJ_pos (ℓ.1 + 1) (by omega)) ℓ.1)).sub (MemLpGeTwo.const _)
  -- Bound term0
  have hb0 : rvLpNorm P' p term0 ≤
      C_term * ((J ε 0 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β * ((0 : ℕ) : ℝ) / 2)) := by
    have hc0 := hc₃_bound 0 _ P' (hJ_pos 0 (Nat.zero_le L)) (fun j ωs ↦ ωs ⟨0, j⟩)
      (iIndepFun_mlLevelProj P L (J ε) 0) (measurePreserving_mlParticleProj P L (J ε) 0)
    have hle_c : c₃_vec 0 ≤ C_coarse := Finset.le_sup' c₃_vec (Finset.mem_univ 0)
    have hle_term : C_coarse ≤ C_term := by
      have h1 : 1 ≤ (2 : ℝ) ^ (β * (ℓ₀ : ℝ) / 2) :=
        Real.one_le_rpow one_le_two (by positivity)
      have h2 : C_coarse ≤ 2 * C_coarse * (2 : ℝ) ^ (β * (ℓ₀ : ℝ) / 2) := by nlinarith
      exact h2.trans (le_max_left _ _)
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
    exact hc0.trans (mul_le_mul_of_nonneg_right (hle_c.trans hle_term)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  -- Bound each termDiff ℓ
  have hbDiff : ∀ ℓ : Fin L, rvLpNorm P' p (termDiff ℓ) ≤
      C_term * ((J ε (ℓ.1 + 1) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (2 : ℝ) ^ (-β * ((ℓ.1 + 1 : ℕ) : ℝ) / 2)) := fun ℓ ↦ by
    have hJ_succ : 0 < J ε (ℓ.1 + 1) := hJ_pos (ℓ.1 + 1) (by omega)
    let πℓ : Fin (J ε ℓ.succ) → (((ℓ' : Fin (L + 1)) × Fin (J ε ℓ')) → Ω) → Ω :=
      fun j ωs ↦ ωs ⟨ℓ.succ, j⟩
    have hindℓ := iIndepFun_mlLevelProj P L (J ε) ℓ.succ
    have hπℓ := measurePreserving_mlParticleProj P L (J ε) ℓ.succ
    by_cases hcoarse : ℓ.1 < ℓ₀
    · let kF : Fin (ℓ₀ + 1) := ⟨ℓ.1 + 1, by omega⟩
      let kC : Fin (ℓ₀ + 1) := ⟨ℓ.1, by omega⟩
      have hsplit : termDiff ℓ = fun ωs ↦
          (thetaHat' (fun j ωs' ↦ uAux kF.1 (πℓ j ωs'))
              (fun j ωs' ↦ guAux kF.1 (πℓ j ωs')) ωs - Θ' (uAux kF.1) (guAux kF.1)) -
          (thetaHat' (fun j ωs' ↦ uAux kC.1 (πℓ j ωs'))
              (fun j ωs' ↦ guAux kC.1 (πℓ j ωs')) ωs - Θ' (uAux kC.1) (guAux kC.1)) := by
        ext ωs; dsimp only [termDiff, kF, kC, πℓ]; abel
      have hmF := (memLpGeTwo_thetaHat_aux_level (Θ := Θ) hG hGapprox_adm hΨ hΘ'_orig
        hu₀ hξ hn ℓ.succ hJ_succ kF.1).sub (MemLpGeTwo.const (Θ' (uAux kF.1) (guAux kF.1)))
      have hmC := (memLpGeTwo_thetaHat_aux_level (Θ := Θ) hG hGapprox_adm hΨ hΘ'_orig
        hu₀ hξ hn ℓ.succ hJ_succ kC.1).sub (MemLpGeTwo.const (Θ' (uAux kC.1) (guAux kC.1)))
      have htri : rvLpNorm P' p (termDiff ℓ) ≤
          rvLpNorm P' p (fun ωs ↦
            thetaHat' (fun j ωs' ↦ uAux kF.1 (πℓ j ωs'))
              (fun j ωs' ↦ guAux kF.1 (πℓ j ωs')) ωs - Θ' (uAux kF.1) (guAux kF.1)) +
          rvLpNorm P' p (fun ωs ↦
            thetaHat' (fun j ωs' ↦ uAux kC.1 (πℓ j ωs'))
              (fun j ωs' ↦ guAux kC.1 (πℓ j ωs')) ωs - Θ' (uAux kC.1) (guAux kC.1)) := by
        rw [hsplit]; exact rvLpNorm_sub_le hp1 (hmF.memLp p hp) (hmC.memLp p hp)
      have hbF := (hc₃_bound kF _ P' hJ_succ πℓ hindℓ hπℓ).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' c₃_vec (Finset.mem_univ kF))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hbC := (hc₃_bound kC _ P' hJ_succ πℓ hindℓ hπℓ).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' c₃_vec (Finset.mem_univ kC))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hexp_le : (1 : ℝ) ≤
          (2 : ℝ) ^ (β * (ℓ₀ : ℝ) / 2) * (2 : ℝ) ^ (-β * ((ℓ.1 + 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add zero_lt_two]
        refine Real.one_le_rpow one_le_two ?_
        have hm_le : ((ℓ.1 + 1 : ℕ) : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast hcoarse
        have hsub : 0 ≤ β * ((ℓ₀ : ℝ) - ((ℓ.1 + 1 : ℕ) : ℝ)) / 2 :=
          div_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hm_le)) zero_le_two
        linarith
      have hJnn : 0 ≤ (J ε (ℓ.1 + 1) : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      calc rvLpNorm P' p (termDiff ℓ)
          ≤ 2 * C_coarse * (J ε (ℓ.1 + 1) : ℝ) ^ (-(1 / 2 : ℝ)) :=
            (htri.trans (add_le_add hbF hbC)).trans_eq (by dsimp only [C_coarse]; ring)
        _ ≤ 2 * C_coarse * (J ε (ℓ.1 + 1) : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((2 : ℝ) ^ (β * (ℓ₀ : ℝ) / 2) * (2 : ℝ) ^ (-β * ((ℓ.1 + 1 : ℕ) : ℝ) / 2)) :=
            le_mul_of_one_le_right (by positivity) hexp_le
        _ = (2 * C_coarse * (2 : ℝ) ^ (β * (ℓ₀ : ℝ) / 2)) *
              ((J ε (ℓ.1 + 1) : ℝ) ^ (-(1 / 2 : ℝ)) *
                (2 : ℝ) ^ (-β * ((ℓ.1 + 1 : ℕ) : ℝ) / 2)) := by ring
        _ ≤ C_term * ((J ε (ℓ.1 + 1) : ℝ) ^ (-(1 / 2 : ℝ)) *
              (2 : ℝ) ^ (-β * ((ℓ.1 + 1 : ℕ) : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (mul_nonneg hJnn (Real.rpow_nonneg zero_le_two _))
    · have hfine : ℓ₀ ≤ ℓ.1 := le_of_not_gt hcoarse
      have hℓ1 : ℓ₁ ≤ ℓ.1 := (le_max_left _ _).trans hfine
      have hℓ2 : ℓ₂ ≤ ℓ.1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hfine
      have hℓ3 : ℓ₃ ≤ ℓ.1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hfine
      have hball_k : ∀ k ≥ ℓ₀, rvLpNorm P r_eff (uAux k - uBar) ≤ d_eff := fun k hk ↦ by
        rw [show uAux k - uBar = -(uBar - uAux k) from by ext ω i; simp, rvLpNorm_neg]
        exact (h_bar_le k (le_trans (le_max_left _ _) hk)).trans
          (hℓ₂ k (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hk))
      have hb_F := hball_k (ℓ.1 + 1) (Nat.le_succ_of_le hfine)
      have hb_C := hball_k ℓ.1 hfine
      have hb_F_θ : rvLpNorm P rθ (uAux (ℓ.1 + 1) - uBar) ≤ dθ :=
        (rvLpNorm_le_of_le (by linarith) (le_max_left _ _)
          (((huAux (ℓ.1 + 1)).sub huBar).memLp r_eff hr_eff)).trans (hb_F.trans (min_le_left _ _))
      have hb_C_θ : rvLpNorm P rθ (uAux ℓ.1 - uBar) ≤ dθ :=
        (rvLpNorm_le_of_le (by linarith) (le_max_left _ _)
          (((huAux ℓ.1).sub huBar).memLp r_eff hr_eff)).trans (hb_C.trans (min_le_left _ _))
      have hb_F_g : rvLpNorm P rg (uAux (ℓ.1 + 1) - uBar ∘ id) ≤ dg :=
        (rvLpNorm_le_of_le (by linarith) (le_max_right _ _)
          (((huAux (ℓ.1 + 1)).sub huBar).memLp r_eff hr_eff)).trans (hb_F.trans (min_le_right _ _))
      have hb_C_g : rvLpNorm P rg (uAux ℓ.1 - uBar ∘ id) ≤ dg :=
        (rvLpNorm_le_of_le (by linarith) (le_max_right _ _)
          (((huAux ℓ.1).sub huBar).memLp r_eff hr_eff)).trans (hb_C.trans (min_le_right _ _))
      have hstep_θ := h_ii_bar _ P' hJ_succ πℓ hindℓ hπℓ (hGapprox_adm n hn (ℓ.1 + 1))
        (hGapprox_adm n hn ℓ.1) (huAux (ℓ.1 + 1)) (huAux ℓ.1) (hguAux (ℓ.1 + 1)) (hguAux ℓ.1)
        hb_F_θ hb_C_θ
      have hu_diff_eff := h_diff_le ℓ.1 hℓ3
      have hu_diff_rθ : rvLpNorm P rθ (uAux (ℓ.1 + 1) - uAux ℓ.1) ≤
          C_diff * (2 : ℝ) ^ (-β * (ℓ.1 : ℝ) / 2) :=
        (rvLpNorm_le_of_le (by linarith) (le_max_left _ _)
          (((huAux (ℓ.1 + 1)).sub (huAux ℓ.1)).memLp r_eff hr_eff)).trans hu_diff_eff
      have hu_diff_rg : rvLpNorm P rg (uAux (ℓ.1 + 1) - uAux ℓ.1) ≤
          C_diff * (2 : ℝ) ^ (-β * (ℓ.1 : ℝ) / 2) :=
        (rvLpNorm_le_of_le (by linarith) (le_max_right _ _)
          (((huAux (ℓ.1 + 1)).sub (huAux ℓ.1)).memLp r_eff hr_eff)).trans hu_diff_eff
      have hG_FC := hG_bar Ω P id (MeasurePreserving.id P) (huAux (ℓ.1 + 1)) (huAux ℓ.1)
        hb_F_g hb_C_g (ℓ.1 + 1)
      have hG_CC := hG_bar Ω P id (MeasurePreserving.id P) (huAux ℓ.1) (huAux ℓ.1)
        hb_C_g hb_C_g
      have hm_mid1 : MemLpGeTwo P (evalModel (G_approx n (ℓ.1 + 1)) id (uAux ℓ.1)) :=
        (hG_CC (ℓ.1 + 1)).1
      have hm_mid2 : MemLpGeTwo P (evalModel (G n) id (uAux ℓ.1)) := (hG_CC ℓ.1).2.1
      have hgu_diff : rvLpNorm P rθ (guAux (ℓ.1 + 1) - guAux ℓ.1) ≤
          (cg₁ * C_diff + 2 * cg₃) * (2 : ℝ) ^ (-β * (ℓ.1 : ℝ) / 2) := by
        have hsplit_g : guAux (ℓ.1 + 1) - guAux ℓ.1 =
            (guAux (ℓ.1 + 1) - evalModel (G_approx n (ℓ.1 + 1)) id (uAux ℓ.1)) +
            ((evalModel (G_approx n (ℓ.1 + 1)) id (uAux ℓ.1) - evalModel (G n) id (uAux ℓ.1)) -
             (guAux ℓ.1 - evalModel (G n) id (uAux ℓ.1))) := by
          ext ω i; simp [guAux]
        rw [hsplit_g]
        have ht1 := rvLpNorm_add_le (by linarith : 1 ≤ rθ)
          (((hguAux (ℓ.1 + 1)).sub hm_mid1).memLp rθ hrθ)
          (((hm_mid1.sub hm_mid2).sub ((hguAux ℓ.1).sub hm_mid2)).memLp rθ hrθ)
        have ht2 := rvLpNorm_sub_le (by linarith : 1 ≤ rθ)
          ((hm_mid1.sub hm_mid2).memLp rθ hrθ) (((hguAux ℓ.1).sub hm_mid2).memLp rθ hrθ)
        have hp1_g := hG_FC.2.2.1.trans (mul_le_mul_of_nonneg_left hu_diff_rg hcg₁.le)
        have hp2_g : rvLpNorm P rθ
            (evalModel (G_approx n (ℓ.1 + 1)) id (uAux ℓ.1) - evalModel (G n) id (uAux ℓ.1)) ≤
            cg₃ * (2 : ℝ) ^ (-β * (ℓ.1 : ℝ) / 2) := by
          refine (hG_CC (ℓ.1 + 1)).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left ?_ hcg₃.le)
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          rw [Nat.cast_add, Nat.cast_one]; linarith
        have hp3_g := (hG_CC ℓ.1).2.2.2.2.1
        dsimp only [guAux] at ht1 ht2 ⊢
        calc rvLpNorm P rθ _
            ≤ _ := ht1
          _ ≤ rvLpNorm P rθ
                (evalModel (G_approx n (ℓ.1 + 1)) id (uAux (ℓ.1 + 1)) -
                  evalModel (G_approx n (ℓ.1 + 1)) id (uAux ℓ.1)) +
              (rvLpNorm P rθ
                (evalModel (G_approx n (ℓ.1 + 1)) id (uAux ℓ.1) - evalModel (G n) id (uAux ℓ.1)) +
               rvLpNorm P rθ
                (evalModel (G_approx n ℓ.1) id (uAux ℓ.1) - evalModel (G n) id (uAux ℓ.1))) :=
              add_le_add le_rfl ht2
          _ ≤ cg₁ * (C_diff * (2 : ℝ) ^ (-β * (ℓ.1 : ℝ) / 2)) +
              (cg₃ * (2 : ℝ) ^ (-β * (ℓ.1 : ℝ) / 2) +
                cg₃ * (2 : ℝ) ^ (-β * (ℓ.1 : ℝ) / 2)) :=
              add_le_add hp1_g (add_le_add hp2_g hp3_g)
          _ = (cg₁ * C_diff + 2 * cg₃) * (2 : ℝ) ^ (-β * (ℓ.1 : ℝ) / 2) := by ring
      have hshift : (2 : ℝ) ^ (-β * (ℓ.1 : ℝ) / 2) =
          (2 : ℝ) ^ (β / 2) * (2 : ℝ) ^ (-β * ((ℓ.1 + 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add zero_lt_two, Nat.cast_add, Nat.cast_one]
        congr 1; ring
      have hJnn : 0 ≤ (J ε (ℓ.1 + 1) : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      calc rvLpNorm P' p (termDiff ℓ)
          ≤ c₂θ * (J ε (ℓ.1 + 1) : ℝ) ^ (-(1 / 2 : ℝ)) *
              (rvLpNorm P rθ (uAux (ℓ.1 + 1) - uAux ℓ.1) +
                rvLpNorm P rθ (guAux (ℓ.1 + 1) - guAux ℓ.1)) := hstep_θ
        _ ≤ c₂θ * (J ε (ℓ.1 + 1) : ℝ) ^ (-(1 / 2 : ℝ)) *
              (C_diff * (2 : ℝ) ^ (-β * (ℓ.1 : ℝ) / 2) +
                (cg₁ * C_diff + 2 * cg₃) * (2 : ℝ) ^ (-β * (ℓ.1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hu_diff_rθ hgu_diff)
              (mul_nonneg hc₂θ.le hJnn)
        _ = (C_fine * (2 : ℝ) ^ (β / 2)) *
              ((J ε (ℓ.1 + 1) : ℝ) ^ (-(1 / 2 : ℝ)) *
                (2 : ℝ) ^ (-β * ((ℓ.1 + 1 : ℕ) : ℝ) / 2)) := by
            rw [hshift]; dsimp only [C_fine]; ring
        _ ≤ C_term * ((J ε (ℓ.1 + 1) : ℝ) ^ (-(1 / 2 : ℝ)) *
              (2 : ℝ) ^ (-β * ((ℓ.1 + 1 : ℕ) : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg hJnn (Real.rpow_nonneg zero_le_two _))
  -- Combine level 0 and sum over Fin L
  have hsum_tri : rvLpNorm P' p (fun ωs ↦ term0 ωs + ∑ ℓ : Fin L, termDiff ℓ ωs) ≤
      rvLpNorm P' p term0 + ∑ ℓ : Fin L, rvLpNorm P' p (termDiff ℓ) :=
    (rvLpNorm_add_le hp1 (hm0.memLp p hp)
      ((MemLpGeTwo.sum Finset.univ fun ℓ _ ↦ hmDiff ℓ).memLp p hp)).trans
      (add_le_add le_rfl (rvLpNorm_sum_le Finset.univ hp1 fun ℓ _ ↦ (hmDiff ℓ).memLp p hp))
  have hsum_all : rvLpNorm P' p term0 + ∑ ℓ : Fin L, rvLpNorm P' p (termDiff ℓ) ≤
      C_term * ∑ m : Fin (L + 1),
        (J ε m.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2) := by
    rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    exact add_le_add hb0 (Finset.sum_le_sum fun ℓ _ ↦ hbDiff ℓ)
  dsimp only [uAux, guAux] at h_decomp
  dsimp only
  rw [h_decomp]
  calc rvLpNorm P' p (fun ωs ↦ term0 ωs + ∑ ℓ : Fin L, termDiff ℓ ωs)
      ≤ C_term * ∑ m : Fin (L + 1),
          (J ε m.1 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-β * (m.1 : ℝ) / 2) :=
        hsum_tri.trans hsum_all
    _ ≤ C_term * (c_lo ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (β / 2) * R_reg * ε) :=
        mul_le_mul_of_nonneg_left (sum_bridge_sample_bound hβ hc_lo hε0 hε1 hε2 hJ_lo) hC_term.le
    _ = C_total * ε := by dsimp only [C_total]; ring

/-- **Lemma 2**: for any regular estimator
`(Θ', thetaHat')`, `n ≤ N`, and `p ≥ 2`, the multilevel estimator evaluated on the coupled
auxiliary ensemble converges in $L^p$ at rate `ε` to the level-`L` functional
`Θ' (auxParticle ... L n) (evalModel (G_approx L) id (auxParticle ... L n))`. -/
theorem mlThetaHat_aux_sub_theta_aux_le {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ}
    {Eθ Eθ' : Type*} [NormedAddCommGroup Eθ] [NormedAddCommGroup Eθ']
    {P : Measure Ω} [IsProbabilityMeasure P]
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Sθ : ℕ → Eθ → Prop}
    {Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ}
    {Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du)}
    {Θ' : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ'}
    {thetaHat' : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ'}
    {N : ℕ} {u₀ : Ω → EuclideanSpace ℝ (Fin du)} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)}
    (hG : IsModelHierarchy P G G_approx cost β γ) (hG_adm : IsAdmissible G)
    (hGapprox_adm : ∀ ℓ, IsAdmissible (G_approx ℓ))
    (hΨ : IsUpdateLipschitzOn P IsAdmissible Sθ Ψ N)
    (hSθ : ∀ n < N, Sθ n (Θ (meanFieldParticle G Θ Ψ u₀ ξ n)
      (evalModel G id (meanFieldParticle G Θ Ψ u₀ ξ n))))
    (hΘ' : IsEstimatorRegular P IsAdmissible Θ' thetaHat')
    (hu₀ : MemLpGeTwo P u₀)
    (hξ : ∀ n < N, HasLaw (ξ n) (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P)
    {J : ℝ → ℕ → ℕ} (hJ : IsMlSampleAllocation β γ J)
    {n : ℕ} (hn : n ≤ N) {p : ℝ} (hp : 2 ≤ p) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let L := mlNumLevels β ε
      let uAuxF := mlAuxFineParticle G G_approx Θ Ψ u₀ ξ L (J ε) n
      let uAuxC := mlAuxCoarseParticle G G_approx Θ Ψ u₀ ξ L (J ε) n
      let uAuxL := auxParticle G G_approx Θ Ψ u₀ ξ L n
      rvLpNorm (mlEnsembleMeasure P L (J ε)) p
        (fun ωs ↦ mlThetaHat G_approx thetaHat' L (J ε) uAuxF uAuxC ωs -
          Θ' uAuxL (evalModel (G_approx L) id uAuxL)) ≤ C * ε :=
  mlThetaHatStep_aux_sub_theta_aux_le (fun _ _ ↦ hG) (fun _ _ ↦ hG_adm)
    (fun _ _ ↦ hGapprox_adm) hΨ hSθ hΘ' hu₀ hξ hJ hn hp

end BridgeTheta

end Papers.arxiv_2405_10146
