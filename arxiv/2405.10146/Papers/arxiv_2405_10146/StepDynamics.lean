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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-!
# Step-Indexed Ensemble Kalman Framework Dynamics

Extension of the discrete ensemble Kalman framework dynamics from Sections 3–5 of
Arne Bouillon, Toon Ingelaere, and Giovanni Samaey, *Single-ensemble multilevel Monte Carlo for
discrete ensemble Kalman methods* (`arXiv:2405.10146v2`, `ms.tex`) to step-indexed forward
models `G : ℕ → ℝ^{du} → Ω → ℝ^{dg}` and `G_approx : ℕ → ℕ → ℝ^{du} → Ω → ℝ^{dg}` (used to
draw independent Brownian increments on `[n, n + 1]` across assimilation steps in Section 7.1).

The step-independent framework dynamics in `Papers.arxiv_2405_10146.Framework` are definitionally
equal to the specialization `(fun _ ↦ G)` / `(fun _ ↦ G_approx)`.

## Main declarations

* `evalModel`, `evalModel_def`, `evalModel_apply`, `evalModel_comp_id`.
* `meanFieldParticleStep`, `auxParticleStep`, `meanFieldQoIStep`.
* `slEnsembleParticleStep`, `slEnsembleQoIStep`.
* `mlThetaHatStep`, `mlParticlePairStep`, `mlFineParticleStep`, `mlCoarseParticleStep`,
  `mlEnsembleQoIStep`.
-/

public section

namespace Papers.arxiv_2405_10146

universe u

section Dynamics

/-- Evaluation of a forward model `g : ℝ^{du} → Ω → ℝ^{dg}` on `u : Ω' → ℝ^{du}` coupled via
`π : Ω' → Ω`. -/
@[expose]
def evalModel {Ω : Type u} {Ω' : Type*} {du dg : ℕ}
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (π : Ω' → Ω) (u : Ω' → EuclideanSpace ℝ (Fin du)) :
    Ω' → EuclideanSpace ℝ (Fin dg) := fun ω' ↦ g (u ω') (π ω')

/-- Definitional expansion of `evalModel`. -/
theorem evalModel_def {Ω : Type u} {Ω' : Type*} {du dg : ℕ}
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (π : Ω' → Ω) (u : Ω' → EuclideanSpace ℝ (Fin du)) :
    evalModel g π u = fun ω' ↦ g (u ω') (π ω') := rfl

/-- Pointwise evaluation formula for `evalModel`. -/
@[simp, grind =]
theorem evalModel_apply {Ω : Type u} {Ω' : Type*} {du dg : ℕ}
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (π : Ω' → Ω) (u : Ω' → EuclideanSpace ℝ (Fin du)) (ω' : Ω') :
    evalModel g π u ω' = g (u ω') (π ω') := rfl

/-- Pullback identity for `evalModel`. -/
theorem evalModel_comp_id {Ω : Type u} {Ω' : Type*} {du dg : ℕ}
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (π : Ω' → Ω) (u : Ω → EuclideanSpace ℝ (Fin du)) :
    evalModel g id u ∘ π = evalModel g π (u ∘ π) := rfl

section MeanFieldAndAux

variable {Ω : Type u} {du dg dξ : ℕ} {Eθ : Type*}

/-- Step-indexed mean-field particle trajectory `\bar u_n`. -/
@[expose]
def meanFieldParticleStep
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin du)
  | 0 => u₀
  | n + 1 => fun ω ↦
      let u := meanFieldParticleStep G Θ Ψ u₀ ξ n
      Ψ n (u ω) (evalModel (G n) id u ω) (Θ u (evalModel (G n) id u)) (ξ n ω)

/-- Initial condition of `meanFieldParticleStep`. -/
@[simp, grind =]
theorem meanFieldParticleStep_zero
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)) :
    meanFieldParticleStep G Θ Ψ u₀ ξ 0 = u₀ := rfl

/-- One-step evolution of `meanFieldParticleStep`. -/
theorem meanFieldParticleStep_succ
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (n : ℕ) (ω : Ω) :
    meanFieldParticleStep G Θ Ψ u₀ ξ (n + 1) ω =
      Ψ n (meanFieldParticleStep G Θ Ψ u₀ ξ n ω)
        (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n) ω)
        (Θ (meanFieldParticleStep G Θ Ψ u₀ ξ n)
          (evalModel (G n) id (meanFieldParticleStep G Θ Ψ u₀ ξ n)))
        (ξ n ω) := rfl

/-- Step-indexed auxiliary bridge particle `\bar u_n^\ell`. -/
@[expose]
def auxParticleStep
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)) (ℓ : ℕ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin du)
  | 0 => u₀
  | n + 1 => fun ω ↦
      let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
      let uAux := auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n
      Ψ n (uAux ω) (evalModel (G_approx n ℓ) id uAux ω)
        (Θ uBar (evalModel (G n) id uBar)) (ξ n ω)

/-- Initial condition of `auxParticleStep`. -/
@[simp, grind =]
theorem auxParticleStep_zero
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ)) (ℓ : ℕ) :
    auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ 0 = u₀ := rfl

/-- One-step evolution of `auxParticleStep`. -/
theorem auxParticleStep_succ
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (ℓ n : ℕ) (ω : Ω) :
    auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ (n + 1) ω =
      let uBar := meanFieldParticleStep G Θ Ψ u₀ ξ n
      let uAux := auxParticleStep G G_approx Θ Ψ u₀ ξ ℓ n
      Ψ n (uAux ω) (evalModel (G_approx n ℓ) id uAux ω)
        (Θ uBar (evalModel (G n) id uBar)) (ξ n ω) := rfl

/-- Step-indexed mean-field quantity of interest `\bar\theta_N^\dagger`. -/
@[expose]
def meanFieldQoIStep {Edag : Type*}
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (N : ℕ) : Edag :=
  let uN := meanFieldParticleStep G Θ Ψ u₀ ξ N
  Θdag uN (evalModel (G N) id uN)

/-- Definitional expansion of `meanFieldQoIStep`. -/
theorem meanFieldQoIStep_def {Edag : Type*}
    (G : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (Θ : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Eθ)
    (Θdag : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (N : ℕ) :
    meanFieldQoIStep G Θ Θdag Ψ u₀ ξ N =
      let uN := meanFieldParticleStep G Θ Ψ u₀ ξ N
      Θdag uN (evalModel (G N) id uN) := rfl

end MeanFieldAndAux

section SingleLevel

variable {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ : Type*}
  (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
  (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
  (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
    EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
  (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))

/-- Step-indexed single-level ensemble particle trajectories `u_n^{L, j}`. -/
@[expose]
def slEnsembleParticleStep (L J : ℕ) : ℕ → Fin J → (Fin J → Ω) → EuclideanSpace ℝ (Fin du)
  | 0 => fun j ωs ↦ u₀ (ωs j)
  | n + 1 => fun j ωs ↦
      let u := slEnsembleParticleStep L J n
      let gU : Fin J → (Fin J → Ω) → EuclideanSpace ℝ (Fin dg) :=
        fun k ↦ evalModel (G_approx n L) (fun ωs' ↦ ωs' k) (u k)
      Ψ n (u j ωs) (gU j ωs) (thetaHat u gU ωs) (ξ n (ωs j))

/-- Initial condition of `slEnsembleParticleStep`. -/
@[simp, grind =]
theorem slEnsembleParticleStep_zero (L J : ℕ) (j : Fin J) (ωs : Fin J → Ω) :
    slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L J 0 j ωs = u₀ (ωs j) := rfl

/-- One-step evolution of `slEnsembleParticleStep`. -/
theorem slEnsembleParticleStep_succ (L J n : ℕ) (j : Fin J) (ωs : Fin J → Ω) :
    slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L J (n + 1) j ωs =
      let u := slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L J n
      let gU := fun k ↦ evalModel (G_approx n L) (fun ωs' ↦ ωs' k) (u k)
      Ψ n (u j ωs) (gU j ωs) (thetaHat u gU ωs) (ξ n (ωs j)) := rfl

end SingleLevel

section SingleLevelQoI

/-- Step-indexed single-level ensemble QoI estimator `\hat\theta_N^{\dagger, L}`. -/
@[expose]
def slEnsembleQoIStep {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L J N : ℕ) : (Fin J → Ω) → Edag :=
  let uN := slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L J N
  thetaHatDag uN (fun j ↦ evalModel (G_approx N L) (fun ωs ↦ ωs j) (uN j))

/-- Definitional expansion of `slEnsembleQoIStep`. -/
theorem slEnsembleQoIStep_def {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L J N : ℕ) :
    slEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ L J N =
      let uN := slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L J N
      thetaHatDag uN (fun j ↦ evalModel (G_approx N L) (fun ωs ↦ ωs j) (uN j)) := rfl

/-- Pointwise evaluation formula for `slEnsembleQoIStep`. -/
@[simp, grind =]
theorem slEnsembleQoIStep_apply {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L J N : ℕ) (ωs : Fin J → Ω) :
    slEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ L J N ωs =
      let uN := slEnsembleParticleStep G_approx thetaHat Ψ u₀ ξ L J N
      thetaHatDag uN (fun j ↦ evalModel (G_approx N L) (fun ωs' ↦ ωs' j) (uN j)) ωs := rfl

end SingleLevelQoI

section Multilevel

variable {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} {Eθ : Type*} [AddCommGroup Eθ]
  (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
  (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
    (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
    (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)

/-- Step-indexed multilevel sample statistic `\widehat\Theta^{\mathrm{ML}}`. -/
@[expose]
def mlThetaHatStep (n L : ℕ) (J : ℕ → ℕ)
    (uF : (ℓ : Fin (L + 1)) → Fin (J ℓ) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du))
    (uC : (ℓ : Fin L) → Fin (J (ℓ.1 + 1)) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du)) :
    (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → Eθ :=
  fun ωs ↦
    thetaHat (uF 0) (fun j ↦ evalModel (G_approx n 0) (fun ωs' ↦ ωs' ⟨0, j⟩) (uF 0 j)) ωs +
      ∑ ℓ : Fin L,
        (thetaHat (uF ℓ.succ)
            (fun j ↦ evalModel (G_approx n (ℓ.1 + 1))
              (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uF ℓ.succ j)) ωs -
         thetaHat (uC ℓ)
            (fun j ↦ evalModel (G_approx n ℓ.1)
              (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uC ℓ j)) ωs)

/-- Definitional expansion of `mlThetaHatStep`. -/
theorem mlThetaHatStep_def (n L : ℕ) (J : ℕ → ℕ)
    (uF : (ℓ : Fin (L + 1)) → Fin (J ℓ) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du))
    (uC : (ℓ : Fin L) → Fin (J (ℓ.1 + 1)) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du)) :
    mlThetaHatStep G_approx thetaHat n L J uF uC = fun ωs ↦
      thetaHat (uF 0) (fun j ↦ evalModel (G_approx n 0)
          (fun ωs' ↦ ωs' ⟨0, j⟩) (uF 0 j)) ωs +
        ∑ ℓ : Fin L,
          (thetaHat (uF ℓ.succ)
              (fun j ↦ evalModel (G_approx n (ℓ.1 + 1))
                (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uF ℓ.succ j)) ωs -
           thetaHat (uC ℓ)
              (fun j ↦ evalModel (G_approx n ℓ.1)
                (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uC ℓ j)) ωs) := rfl

/-- Pointwise evaluation formula for `mlThetaHatStep`. -/
@[simp, grind =]
theorem mlThetaHatStep_apply (n L : ℕ) (J : ℕ → ℕ)
    (uF : (ℓ : Fin (L + 1)) → Fin (J ℓ) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du))
    (uC : (ℓ : Fin L) → Fin (J (ℓ.1 + 1)) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlThetaHatStep G_approx thetaHat n L J uF uC ωs =
      thetaHat (uF 0) (fun j ↦ evalModel (G_approx n 0)
          (fun ωs' ↦ ωs' ⟨0, j⟩) (uF 0 j)) ωs +
        ∑ ℓ : Fin L,
          (thetaHat (uF ℓ.succ)
              (fun j ↦ evalModel (G_approx n (ℓ.1 + 1))
                (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uF ℓ.succ j)) ωs -
           thetaHat (uC ℓ)
              (fun j ↦ evalModel (G_approx n ℓ.1)
                (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uC ℓ j)) ωs) := rfl

section Particles

variable {dξ : ℕ}
  (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
    EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
  (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))

/-- Step-indexed joint fine and coarse multilevel particle trajectories. -/
@[expose]
def mlParticlePairStep (L : ℕ) (J : ℕ → ℕ) :
    ℕ →
      ((ℓ : Fin (L + 1)) → Fin (J ℓ) →
        (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du)) ×
      ((ℓ : Fin L) → Fin (J (ℓ.1 + 1)) →
        (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du))
  | 0 => (fun ℓ j ωs ↦ u₀ (ωs ⟨ℓ, j⟩), fun ℓ j ωs ↦ u₀ (ωs ⟨ℓ.succ, j⟩))
  | n + 1 =>
      let prev := mlParticlePairStep L J n
      let θML := mlThetaHatStep G_approx thetaHat n L J prev.1 prev.2
      (fun ℓ j ωs ↦ Ψ n (prev.1 ℓ j ωs)
        (evalModel (G_approx n ℓ.1) (fun ωs' ↦ ωs' ⟨ℓ, j⟩) (prev.1 ℓ j) ωs)
        (θML ωs) (ξ n (ωs ⟨ℓ, j⟩)),
       fun ℓ j ωs ↦ Ψ n (prev.2 ℓ j ωs)
        (evalModel (G_approx n ℓ.1) (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (prev.2 ℓ j) ωs)
        (θML ωs) (ξ n (ωs ⟨ℓ.succ, j⟩)))

/-- Step-indexed fine multilevel ensemble particle `u_n^{ℓ, F, j}`. -/
@[expose]
def mlFineParticleStep (L : ℕ) (J : ℕ → ℕ) (n : ℕ) :
    (ℓ : Fin (L + 1)) → Fin (J ℓ) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du) :=
  (mlParticlePairStep G_approx thetaHat Ψ u₀ ξ L J n).1

/-- Step-indexed coarse multilevel ensemble particle `u_n^{ℓ, C, j}`. -/
@[expose]
def mlCoarseParticleStep (L : ℕ) (J : ℕ → ℕ) (n : ℕ) :
    (ℓ : Fin L) → Fin (J (ℓ.1 + 1)) →
      (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → EuclideanSpace ℝ (Fin du) :=
  (mlParticlePairStep G_approx thetaHat Ψ u₀ ξ L J n).2

/-- Initial condition of `mlFineParticleStep`. -/
@[simp, grind =]
theorem mlFineParticleStep_zero (L : ℕ) (J : ℕ → ℕ) (ℓ : Fin (L + 1)) (j : Fin (J ℓ))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L J 0 ℓ j ωs = u₀ (ωs ⟨ℓ, j⟩) := rfl

/-- Initial condition of `mlCoarseParticleStep`. -/
@[simp, grind =]
theorem mlCoarseParticleStep_zero (L : ℕ) (J : ℕ → ℕ) (ℓ : Fin L) (j : Fin (J (ℓ.1 + 1)))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L J 0 ℓ j ωs = u₀ (ωs ⟨ℓ.succ, j⟩) := rfl

/-- One-step evolution of `mlFineParticleStep`. -/
theorem mlFineParticleStep_succ (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin (L + 1)) (j : Fin (J ℓ))
    (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L J (n + 1) ℓ j ωs =
      let uF := mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L J n
      let uC := mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L J n
      Ψ n (uF ℓ j ωs) (evalModel (G_approx n ℓ.1) (fun ωs' ↦ ωs' ⟨ℓ, j⟩) (uF ℓ j) ωs)
        (mlThetaHatStep G_approx thetaHat n L J uF uC ωs) (ξ n (ωs ⟨ℓ, j⟩)) := rfl

/-- One-step evolution of `mlCoarseParticleStep`. -/
theorem mlCoarseParticleStep_succ (L : ℕ) (J : ℕ → ℕ) (n : ℕ) (ℓ : Fin L)
    (j : Fin (J (ℓ.1 + 1))) (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L J (n + 1) ℓ j ωs =
      let uF := mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L J n
      let uC := mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L J n
      Ψ n (uC ℓ j ωs) (evalModel (G_approx n ℓ.1) (fun ωs' ↦ ωs' ⟨ℓ.succ, j⟩) (uC ℓ j) ωs)
        (mlThetaHatStep G_approx thetaHat n L J uF uC ωs) (ξ n (ωs ⟨ℓ.succ, j⟩)) := rfl

end Particles

end Multilevel

section MultilevelQoI

/-- Step-indexed multilevel ensemble QoI estimator `\hat\theta_N^{\dagger, \mathrm{ML}}`. -/
@[expose]
def mlEnsembleQoIStep {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    [AddCommGroup Eθ] [AddCommGroup Edag]
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (N : ℕ) :
    (((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) → Edag :=
  mlThetaHatStep G_approx thetaHatDag N L J
    (mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L J N)
    (mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L J N)

/-- Definitional expansion of `mlEnsembleQoIStep`. -/
theorem mlEnsembleQoIStep_def {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    [AddCommGroup Eθ] [AddCommGroup Edag]
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (N : ℕ) :
    mlEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ L J N =
      mlThetaHatStep G_approx thetaHatDag N L J
        (mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L J N)
        (mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L J N) := rfl

/-- Pointwise evaluation formula for `mlEnsembleQoIStep`. -/
@[simp, grind =]
theorem mlEnsembleQoIStep_apply {Ω : Type u} [MeasurableSpace Ω] {du dg dξ : ℕ} {Eθ Edag : Type*}
    [AddCommGroup Eθ] [AddCommGroup Edag]
    (G_approx : ℕ → ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (thetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Eθ)
    (thetaHatDag : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Edag)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dg) → Eθ →
      EuclideanSpace ℝ (Fin dξ) → EuclideanSpace ℝ (Fin du))
    (u₀ : Ω → EuclideanSpace ℝ (Fin du)) (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin dξ))
    (L : ℕ) (J : ℕ → ℕ) (N : ℕ) (ωs : ((ℓ' : Fin (L + 1)) × Fin (J ℓ')) → Ω) :
    mlEnsembleQoIStep G_approx thetaHat thetaHatDag Ψ u₀ ξ L J N ωs =
      mlThetaHatStep G_approx thetaHatDag N L J
        (mlFineParticleStep G_approx thetaHat Ψ u₀ ξ L J N)
        (mlCoarseParticleStep G_approx thetaHat Ψ u₀ ξ L J N) ωs := rfl

end MultilevelQoI

end Dynamics

end Papers.arxiv_2405_10146
