module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Okhrati, "Dynamic Estimation of
   Learning Rates Using a Non-Linear Autoregressive Model", arXiv:2410.09943 (v1),
   https://arxiv.org/abs/2410.09943. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2410_09943.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.Moments.Variance

/-!
# Gradient Descent, Iterative Nlar Algorithms, and Uniform Noise Law Bridge

Formalizes Section 2's basic gradient descent iteration (Eq. (1)), Algorithms 1–3 (`Nlarb`,
`Nlarcm`, `Nlarsm`) with exact loop-invariant equivalences to Section 3's closed-form estimators,
and the centered unit-variance uniform-noise criterion (Definition 6 and Definition 8) for Ramin
Okhrati's *Dynamic Estimation of Learning Rates Using a Non-Linear Autoregressive Model*
(`arXiv:2410.09943v1`).

## Main declarations

* `Papers.arxiv_2410_09943.gdStep`, `Papers.arxiv_2410_09943.gdIter`: vanilla gradient descent
  step and trajectory (Eq. (1)).
* `Papers.arxiv_2410_09943.NlarbState`, `Papers.arxiv_2410_09943.nlarbStep`,
  `Papers.arxiv_2410_09943.nlarbRun`, `Papers.arxiv_2410_09943.nlarbRun_invariant`,
  `Papers.arxiv_2410_09943.nlarbRun_rate_eq`: Algorithm 1 and its exact equivalence with
  `nlarBasicEstimator`.
* `Papers.arxiv_2410_09943.NlarMomState`, `Papers.arxiv_2410_09943.nlarcmStep`,
  `Papers.arxiv_2410_09943.nlarcmRun`, `Papers.arxiv_2410_09943.nlarcmRun_rate_eq`: Algorithm 2
  and its exact equivalence with `nlarMomentumEstimator`.
* `Papers.arxiv_2410_09943.nlarsmStep`, `Papers.arxiv_2410_09943.nlarsmRun`,
  `Papers.arxiv_2410_09943.nlarsmRun_rate_eq`: Algorithm 3 and its exact equivalence with
  `nlarSimpleMomentumEstimator`.
* `Papers.arxiv_2410_09943.isNlarNoise_of_hasLaw_uniform`: centered unit-variance uniform-noise
  criterion (`uniformMeasure (-√3) (√3)`).

## Source correspondence

* `sections/notation.tex` (Eq. (1)) -> `gdStep`, `gdIter`.
* `sections/nlar_aglorithms.tex`:
  - Algorithm 1 -> `NlarbState`, `nlarbStep`, `nlarbRun`, `nlarbRun_invariant`, `nlarbRun_rate_eq`.
  - Algorithm 2 -> `NlarMomState`, `nlarcmStep`, `nlarcmRun`, `nlarcmRun_rate_eq`.
  - Algorithm 3 -> `nlarsmStep`, `nlarsmRun`, `nlarsmRun_rate_eq`.
  - Definition 6, Definition 8 -> `isNlarNoise_of_hasLaw_uniform`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_09943

/-! ### Basic Gradient Descent (Eq. (1)) -/

section BasicGradientDescent

/-- Single coordinate step `θ d - γ * partialDeriv L d θ` of vanilla gradient descent. -/
noncomputable def gdStep {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (γ : ℝ) (θ : 𝒟 → ℝ) (d : 𝒟) : ℝ :=
  θ d - γ * partialDeriv L d θ

theorem gdStep_def {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (γ : ℝ) (θ : 𝒟 → ℝ) (d : 𝒟) :
    gdStep L γ θ d = θ d - γ * partialDeriv L d θ := by rfl

/-- Sequence of vanilla gradient descent iterates starting from `θ₀` with constant step size `γ`.
-/
noncomputable def gdIter {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (γ : ℝ) (θ₀ : 𝒟 → ℝ) :
    ℕ → 𝒟 → ℝ
  | 0 => θ₀
  | t + 1 => gdStep L γ (gdIter L γ θ₀ t)

@[simp, grind =] theorem gdIter_zero {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (γ : ℝ) (θ₀ : 𝒟 → ℝ) :
    gdIter L γ θ₀ 0 = θ₀ := by rfl

@[simp, grind =] theorem gdIter_succ {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (γ : ℝ) (θ₀ : 𝒟 → ℝ)
    (t : ℕ) :
    gdIter L γ θ₀ (t + 1) = gdStep L γ (gdIter L γ θ₀ t) := by rfl

end BasicGradientDescent

/-! ### Algorithm 1 (`Nlarb`), Algorithm 2 (`Nlarcm`), and Algorithm 3 (`Nlarsm`) -/

section IterativeAlgorithms

/-- Running state `(theta, S, G, rate)` of the basic `Nlarb` optimizer. -/
@[ext]
structure NlarbState (𝒟 : Type*) where
  /-- Current parameter vector `θ_t`. -/
  theta : 𝒟 → ℝ
  /-- Running numerator accumulator `S_t`. -/
  S : 𝒟 → ℝ
  /-- Running denominator accumulator `G_t`. -/
  G : 𝒟 → ℝ
  /-- Current coordinatewise learning-rate estimate. -/
  rate : 𝒟 → ℝ

/-- Running state `(theta, v, S, G, rate)` of the momentum `Nlarcm` and `Nlarsm` optimizers. -/
@[ext]
structure NlarMomState (𝒟 : Type*) where
  /-- Current parameter vector `θ_t`. -/
  theta : 𝒟 → ℝ
  /-- Current velocity vector `v_t`. -/
  v : 𝒟 → ℝ
  /-- Running numerator accumulator `S_t`. -/
  S : 𝒟 → ℝ
  /-- Running denominator accumulator `G_t`. -/
  G : 𝒟 → ℝ
  /-- Current coordinatewise learning-rate estimate. -/
  rate : 𝒟 → ℝ

/-- Single loop iteration `t ↦ t + 1` of the basic `Nlarb` optimizer. -/
noncomputable def nlarbStep {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (f : (𝒟 → ℝ) → 𝒟 → ℝ)
    (k' k c εNext : 𝒟 → ℝ) (st : NlarbState 𝒟) : NlarbState 𝒟 :=
  let g : 𝒟 → ℝ := fun d ↦ partialDeriv L d st.theta
  let fg : 𝒟 → ℝ := f g
  let σ : 𝒟 → ℝ := fun d ↦ noiseMag (c d) (g d) (fg d)
  let thetaNext : 𝒟 → ℝ := fun d ↦ st.theta d - st.rate d * fg d + σ d * εNext d
  let delta : 𝒟 → ℝ := fun d ↦ thetaNext d - st.theta d
  let SNext : 𝒟 → ℝ := fun d ↦ st.S d + (σ d)⁻¹ ^ 2 * fg d * delta d
  let GNext : 𝒟 → ℝ := fun d ↦ st.G d + (σ d)⁻¹ ^ 2 * (fg d) ^ 2
  { theta := thetaNext
    S := SNext
    G := GNext
    rate := fun d ↦ (k' d - SNext d) / (k d + GNext d) }

/-- Iterative state trajectory of `Nlarb` initialized at `(θ₀, 0, 0, lam₀)`. -/
noncomputable def nlarbRun {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (f : (𝒟 → ℝ) → 𝒟 → ℝ)
    (k' k c ε : ℕ → 𝒟 → ℝ) (θ₀ lam₀ : 𝒟 → ℝ) : ℕ → NlarbState 𝒟
  | 0 => { theta := θ₀, S := 0, G := 0, rate := lam₀ }
  | t + 1 => nlarbStep L f (k' t) (k t) (c t) (ε (t + 1)) (nlarbRun L f k' k c ε θ₀ lam₀ t)

@[simp, grind =] theorem nlarbRun_zero {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (f : (𝒟 → ℝ) → 𝒟 → ℝ)
    (k' k c ε : ℕ → 𝒟 → ℝ) (θ₀ lam₀ : 𝒟 → ℝ) :
    nlarbRun L f k' k c ε θ₀ lam₀ 0 = { theta := θ₀, S := 0, G := 0, rate := lam₀ } := by rfl

@[simp, grind =] theorem nlarbRun_succ {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (f : (𝒟 → ℝ) → 𝒟 → ℝ)
    (k' k c ε : ℕ → 𝒟 → ℝ) (θ₀ lam₀ : 𝒟 → ℝ) (t : ℕ) :
    nlarbRun L f k' k c ε θ₀ lam₀ (t + 1) =
      nlarbStep L f (k' t) (k t) (c t) (ε (t + 1)) (nlarbRun L f k' k c ε θ₀ lam₀ t) := by rfl

/-- Loop invariant for `nlarbRun`: the accumulators `S` and `G` at step `t` equal the partial sums
over `Finset.range t`. -/
theorem nlarbRun_invariant {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (f : (𝒟 → ℝ) → 𝒟 → ℝ)
    (k' k c ε : ℕ → 𝒟 → ℝ) (θ₀ lam₀ : 𝒟 → ℝ) (t : ℕ) (d : 𝒟) :
    let run := nlarbRun L f k' k c ε θ₀ lam₀
    let θ := fun s (_ : Unit) d' ↦ (run s).theta d'
    let F := fun s (_ : Unit) d' ↦ f (fun j ↦ partialDeriv L j ((run s).theta)) d'
    let σ := fun s (_ : Unit) d' ↦
      noiseMag (c s d') (partialDeriv L d' ((run s).theta)) (F s () d')
    (run t).S d = ∑ s ∈ Finset.range t, (σ s () d)⁻¹ ^ 2 * F s () d * stepDiff θ s d () ∧
      (run t).G d = ∑ s ∈ Finset.range t, ((σ s () d)⁻¹ * F s () d) ^ 2 := by
  induction t with
  | zero => simp
  | succ s ih =>
    rcases ih with ⟨ihS, ihG⟩
    dsimp only
    rw [nlarbRun_succ, nlarbStep]
    simp only
    constructor
    · rw [Finset.sum_range_succ, ← ihS, stepDiff_apply, nlarbRun_succ, nlarbStep]
    · rw [Finset.sum_range_succ, ← ihG]
      congr 1
      ring

/-- At every iteration `t`, the learning rate produced by `nlarbRun` at `t + 1` equals
`nlarBasicEstimator` evaluated along the iterate trajectory. -/
theorem nlarbRun_rate_eq {𝒟 : Type*} (L : (𝒟 → ℝ) → ℝ) (f : (𝒟 → ℝ) → 𝒟 → ℝ)
    (k' k c ε : ℕ → 𝒟 → ℝ) (θ₀ lam₀ : 𝒟 → ℝ) (t : ℕ) (d : 𝒟) :
    let run := nlarbRun L f k' k c ε θ₀ lam₀
    let θ := fun s (_ : Unit) d' ↦ (run s).theta d'
    let F := fun s (_ : Unit) d' ↦ f (fun j ↦ partialDeriv L j ((run s).theta)) d'
    let σ := fun s (_ : Unit) d' ↦
      noiseMag (c s d') (partialDeriv L d' ((run s).theta)) (F s () d')
    (run (t + 1)).rate d =
      nlarBasicEstimator (fun s _ d' ↦ k' s d') (fun s _ d' ↦ k s d') σ F θ t d () := by
  have hinv := nlarbRun_invariant L f k' k c ε θ₀ lam₀ (t + 1) d
  dsimp only at hinv ⊢
  have hrate : (nlarbRun L f k' k c ε θ₀ lam₀ (t + 1)).rate d =
      (k' t d - (nlarbRun L f k' k c ε θ₀ lam₀ (t + 1)).S d) /
        (k t d + (nlarbRun L f k' k c ε θ₀ lam₀ (t + 1)).G d) := rfl
  rw [hrate, hinv.1, hinv.2, nlarBasicEstimator_def]

/-- Single loop iteration `t ↦ t + 1` of the `Nlarcm` optimizer using `globalClip b` and
`nlarMomentumAux`. -/
noncomputable def nlarcmStep {𝒟 : Type*} [Fintype 𝒟] (L : (𝒟 → ℝ) → ℝ)
    (k b c ρ lam₀ : ℝ) (t : ℕ) (εNext : 𝒟 → ℝ) (st : NlarMomState 𝒟) : NlarMomState 𝒟 :=
  let g : 𝒟 → ℝ := fun d ↦ partialDeriv L d st.theta
  let fstar : 𝒟 → ℝ := globalClip b g
  let σ : 𝒟 → ℝ := fun d ↦ noiseMag c (g d) (fstar d)
  let m : 𝒟 → ℝ := fun d ↦ nlarMomentumAux c (σ d) t
  let rho : 𝒟 → ℝ := fun d ↦ nlarMomentumWeight ρ (st.rate d) (m d) (st.v d)
  let vNext : 𝒟 → ℝ := fun d ↦ rho d * st.v d - st.rate d * fstar d
  let thetaNext : 𝒟 → ℝ := fun d ↦
    st.theta d + rho d * st.v d - st.rate d * fstar d + σ d * εNext d
  let delta : 𝒟 → ℝ := fun d ↦ thetaNext d - st.theta d
  let SNext : 𝒟 → ℝ := fun d ↦ st.S d + (σ d)⁻¹ ^ 2 * fstar d * delta d
  let GNext : 𝒟 → ℝ := fun d ↦ st.G d + (σ d)⁻¹ ^ 2 * (fstar d) ^ 2
  { theta := thetaNext
    v := vNext
    S := SNext
    G := GNext
    rate := fun d ↦ (k * lam₀ - SNext d) / (k + GNext d) }

/-- Iterative state trajectory of `Nlarcm` initialized at `(θ₀, 0, 0, 0, lam₀)`. -/
noncomputable def nlarcmRun {𝒟 : Type*} [Fintype 𝒟] (L : (𝒟 → ℝ) → ℝ)
    (k b c ρ lam₀ : ℝ) (ε : ℕ → 𝒟 → ℝ) (θ₀ : 𝒟 → ℝ) : ℕ → NlarMomState 𝒟
  | 0 => { theta := θ₀, v := 0, S := 0, G := 0, rate := fun _ ↦ lam₀ }
  | t + 1 => nlarcmStep L k b c ρ lam₀ t (ε (t + 1)) (nlarcmRun L k b c ρ lam₀ ε θ₀ t)

@[simp, grind =] theorem nlarcmRun_zero {𝒟 : Type*} [Fintype 𝒟] (L : (𝒟 → ℝ) → ℝ)
    (k b c ρ lam₀ : ℝ) (ε : ℕ → 𝒟 → ℝ) (θ₀ : 𝒟 → ℝ) :
    nlarcmRun L k b c ρ lam₀ ε θ₀ 0 =
      { theta := θ₀, v := 0, S := 0, G := 0, rate := fun _ ↦ lam₀ } := by rfl

@[simp, grind =] theorem nlarcmRun_succ {𝒟 : Type*} [Fintype 𝒟] (L : (𝒟 → ℝ) → ℝ)
    (k b c ρ lam₀ : ℝ) (ε : ℕ → 𝒟 → ℝ) (θ₀ : 𝒟 → ℝ) (t : ℕ) :
    nlarcmRun L k b c ρ lam₀ ε θ₀ (t + 1) =
      nlarcmStep L k b c ρ lam₀ t (ε (t + 1)) (nlarcmRun L k b c ρ lam₀ ε θ₀ t) := by rfl

/-- At every iteration `t`, the learning rate produced by `nlarcmRun` at `t + 1` equals
`nlarMomentumEstimator` evaluated along the iterate trajectory. -/
theorem nlarcmRun_rate_eq {𝒟 : Type*} [Fintype 𝒟] (L : (𝒟 → ℝ) → ℝ)
    (k b c ρ lam₀ : ℝ) (ε : ℕ → 𝒟 → ℝ) (θ₀ : 𝒟 → ℝ) (t : ℕ) (d : 𝒟) :
    let run := nlarcmRun L k b c ρ lam₀ ε θ₀
    let θ := fun s (_ : Unit) d' ↦ (run s).theta d'
    let F := fun s (_ : Unit) d' ↦ globalClip b (fun j ↦ partialDeriv L j ((run s).theta)) d'
    let σ := fun s (_ : Unit) d' ↦ noiseMag c (partialDeriv L d' ((run s).theta)) (F s () d')
    (run (t + 1)).rate d = nlarMomentumEstimator k (fun _ _ ↦ lam₀) σ F θ t d () := by
  have hinv : ∀ n : ℕ,
      let run := nlarcmRun L k b c ρ lam₀ ε θ₀
      let θ := fun s (_ : Unit) d' ↦ (run s).theta d'
      let F := fun s (_ : Unit) d' ↦ globalClip b (fun j ↦ partialDeriv L j ((run s).theta)) d'
      let σ := fun s (_ : Unit) d' ↦ noiseMag c (partialDeriv L d' ((run s).theta)) (F s () d')
      (run n).S d = ∑ s ∈ Finset.range n, (σ s () d)⁻¹ ^ 2 * F s () d * stepDiff θ s d () ∧
        (run n).G d = ∑ s ∈ Finset.range n, ((σ s () d)⁻¹ * F s () d) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ s ih =>
      rcases ih with ⟨ihS, ihG⟩
      dsimp only
      rw [nlarcmRun_succ, nlarcmStep]
      simp only
      constructor
      · rw [Finset.sum_range_succ, ← ihS, stepDiff_apply, nlarcmRun_succ, nlarcmStep]
      · rw [Finset.sum_range_succ, ← ihG]
        congr 1
        ring
  have hinv1 := hinv (t + 1)
  dsimp only at hinv1 ⊢
  have hrate : (nlarcmRun L k b c ρ lam₀ ε θ₀ (t + 1)).rate d =
      (k * lam₀ - (nlarcmRun L k b c ρ lam₀ ε θ₀ (t + 1)).S d) /
        (k + (nlarcmRun L k b c ρ lam₀ ε θ₀ (t + 1)).G d) := rfl
  rw [hrate, hinv1.1, hinv1.2, nlarMomentumEstimator_def]

/-- Single loop iteration `t ↦ t + 1` of the simplified `Nlarsm` optimizer using
`lowerClip B' ∘ globalClip b` and constant noise scale `c'`. -/
noncomputable def nlarsmStep {𝒟 : Type*} [Fintype 𝒟] (L : (𝒟 → ℝ) → ℝ)
    (k b ρ B' c' lam₀ : ℝ) (t : ℕ) (εNext : 𝒟 → ℝ) (st : NlarMomState 𝒟) : NlarMomState 𝒟 :=
  let g : 𝒟 → ℝ := fun d ↦ partialDeriv L d st.theta
  let fclip : 𝒟 → ℝ := fun d ↦ lowerClip B' (globalClip b g d)
  let m : ℝ := nlarSimpleMomentumAux t
  let rho : 𝒟 → ℝ := fun d ↦ nlarMomentumWeight ρ (st.rate d) m (st.v d)
  let vNext : 𝒟 → ℝ := fun d ↦ rho d * st.v d - st.rate d * fclip d
  let thetaNext : 𝒟 → ℝ := fun d ↦
    st.theta d + rho d * st.v d - st.rate d * fclip d + c' * εNext d
  let delta : 𝒟 → ℝ := fun d ↦ thetaNext d - st.theta d
  let SNext : 𝒟 → ℝ := fun d ↦ st.S d + fclip d * delta d
  let GNext : 𝒟 → ℝ := fun d ↦ st.G d + (fclip d) ^ 2
  { theta := thetaNext
    v := vNext
    S := SNext
    G := GNext
    rate := fun d ↦ (k * lam₀ - SNext d) / (k + GNext d) }

/-- Iterative state trajectory of `Nlarsm` initialized at `(θ₀, 0, 0, 0, lam₀)`. -/
noncomputable def nlarsmRun {𝒟 : Type*} [Fintype 𝒟] (L : (𝒟 → ℝ) → ℝ)
    (k b ρ B' c' lam₀ : ℝ) (ε : ℕ → 𝒟 → ℝ) (θ₀ : 𝒟 → ℝ) : ℕ → NlarMomState 𝒟
  | 0 => { theta := θ₀, v := 0, S := 0, G := 0, rate := fun _ ↦ lam₀ }
  | t + 1 => nlarsmStep L k b ρ B' c' lam₀ t (ε (t + 1)) (nlarsmRun L k b ρ B' c' lam₀ ε θ₀ t)

@[simp, grind =] theorem nlarsmRun_zero {𝒟 : Type*} [Fintype 𝒟] (L : (𝒟 → ℝ) → ℝ)
    (k b ρ B' c' lam₀ : ℝ) (ε : ℕ → 𝒟 → ℝ) (θ₀ : 𝒟 → ℝ) :
    nlarsmRun L k b ρ B' c' lam₀ ε θ₀ 0 =
      { theta := θ₀, v := 0, S := 0, G := 0, rate := fun _ ↦ lam₀ } := by rfl

@[simp, grind =] theorem nlarsmRun_succ {𝒟 : Type*} [Fintype 𝒟] (L : (𝒟 → ℝ) → ℝ)
    (k b ρ B' c' lam₀ : ℝ) (ε : ℕ → 𝒟 → ℝ) (θ₀ : 𝒟 → ℝ) (t : ℕ) :
    nlarsmRun L k b ρ B' c' lam₀ ε θ₀ (t + 1) =
      nlarsmStep L k b ρ B' c' lam₀ t (ε (t + 1))
        (nlarsmRun L k b ρ B' c' lam₀ ε θ₀ t) := by rfl

/-- At every iteration `t`, the learning rate produced by `nlarsmRun` at `t + 1` equals
`nlarSimpleMomentumEstimator` evaluated along the iterate trajectory. -/
theorem nlarsmRun_rate_eq {𝒟 : Type*} [Fintype 𝒟] (L : (𝒟 → ℝ) → ℝ)
    (k b ρ B' c' lam₀ : ℝ) (ε : ℕ → 𝒟 → ℝ) (θ₀ : 𝒟 → ℝ) (t : ℕ) (d : 𝒟) :
    let run := nlarsmRun L k b ρ B' c' lam₀ ε θ₀
    let θ := fun s (_ : Unit) d' ↦ (run s).theta d'
    let F := fun s (_ : Unit) d' ↦
      lowerClip B' (globalClip b (fun j ↦ partialDeriv L j ((run s).theta)) d')
    (run (t + 1)).rate d = nlarSimpleMomentumEstimator k (fun _ _ ↦ lam₀) F θ t d () := by
  have hinv : ∀ n : ℕ,
      let run := nlarsmRun L k b ρ B' c' lam₀ ε θ₀
      let θ := fun s (_ : Unit) d' ↦ (run s).theta d'
      let F := fun s (_ : Unit) d' ↦
        lowerClip B' (globalClip b (fun j ↦ partialDeriv L j ((run s).theta)) d')
      (run n).S d = ∑ s ∈ Finset.range n, F s () d * stepDiff θ s d () ∧
        (run n).G d = ∑ s ∈ Finset.range n, (F s () d) ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ s ih =>
      rcases ih with ⟨ihS, ihG⟩
      dsimp only
      rw [nlarsmRun_succ, nlarsmStep]
      simp only
      constructor
      · rw [Finset.sum_range_succ, ← ihS, stepDiff_apply, nlarsmRun_succ, nlarsmStep]
      · rw [Finset.sum_range_succ, ← ihG]
  have hinv1 := hinv (t + 1)
  dsimp only at hinv1 ⊢
  have hrate : (nlarsmRun L k b ρ B' c' lam₀ ε θ₀ (t + 1)).rate d =
      (k * lam₀ - (nlarsmRun L k b ρ B' c' lam₀ ε θ₀ (t + 1)).S d) /
        (k + (nlarsmRun L k b ρ B' c' lam₀ ε θ₀ (t + 1)).G d) := rfl
  rw [hrate, hinv1.1, hinv1.2, nlarSimpleMomentumEstimator_def]

end IterativeAlgorithms

/-! ### Uniform Noise Law Bridge (Definitions 6 and 8) -/

section UniformNoiseLaw

private lemma neg_sqrt3_lt_sqrt3 : -Real.sqrt 3 < Real.sqrt 3 := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma memLp_id_stdUnif : MemLp id 2 (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) := by
  have hIoc : IntegrableOn (fun x : ℝ ↦ ‖id x‖ ^ (2 : ℕ))
      (Set.Ioc (-Real.sqrt 3) (Real.sqrt 3)) :=
    ((continuousOn_id.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint_sq : Integrable (fun x : ℝ ↦ ‖id x‖ ^ (2 : ℕ))
      (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) :=
    integrable_uniformMeasure hIoc
  rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
  simpa using hint_sq

/-- If `ε (t + 1) · d` is measurable, `ℱ t`-independent, and distributed according to the
zero-mean unit-variance uniform law `uniformMeasure (-√3) (√3)`, then `IsNlarNoise μ ℱ ε d`
holds. -/
theorem isNlarNoise_of_hasLaw_uniform
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → 𝒟 → ℝ} {d : 𝒟}
    (hε_meas : ∀ t, Measurable (fun ω ↦ ε (t + 1) ω d))
    (hε_law : ∀ t,
      HasLaw (fun ω ↦ ε (t + 1) ω d) (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) μ)
    (hε_indep : ∀ t,
      Indep (MeasurableSpace.comap (fun ω ↦ ε (t + 1) ω d) inferInstance) (ℱ t) μ) :
    IsNlarNoise μ ℱ ε d := by
  rw [isNlarNoise_iff]
  have hL2 : ∀ t, MemLp (fun ω ↦ ε (t + 1) ω d) 2 μ := fun t ↦
    (hε_law t).memLp memLp_id_stdUnif
  have hint0 : ∀ t, ∫ ω, ε (t + 1) ω d ∂μ = 0 := fun t ↦ by
    rw [(hε_law t).integral_eq, integral_id_uniformMeasure neg_sqrt3_lt_sqrt3]
    ring
  have hvar1 : ∀ t, variance (fun ω ↦ ε (t + 1) ω d) μ = 1 := fun t ↦ by
    rw [(hε_law t).variance_eq, variance_id_uniformMeasure neg_sqrt3_lt_sqrt3]
    have hsq : (Real.sqrt 3 - -Real.sqrt 3) ^ 2 = 12 := by
      calc (Real.sqrt 3 - -Real.sqrt 3) ^ 2 = 4 * (Real.sqrt 3) ^ 2 := by ring
        _ = 4 * 3 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 12 := by norm_num
    rw [hsq]
    norm_num
  refine ⟨hε_meas, hL2, hint0, ⟨1, fun t ↦ ?_⟩, hε_indep⟩
  have hv := variance_eq_sub (hL2 t)
  rw [hvar1 t] at hv
  have h0 : (∫ ω, ε (t + 1) ω d ∂μ) = 0 := hint0 t
  simp only [Pi.pow_apply] at hv h0
  rw [h0, zero_pow two_ne_zero, sub_zero] at hv
  linarith

end UniformNoiseLaw

end Papers.arxiv_2410_09943
