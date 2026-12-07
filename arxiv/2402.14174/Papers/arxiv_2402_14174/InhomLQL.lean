module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v3), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14174.Riccati
public import Papers.arxiv_2402_14174.Variational

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Inhomogeneous (Affine-Quadratic) KL-LQG Dynamic Games and Global FBNE

Extension of closed-loop and open-loop KL-LQG dynamic games to include affine dynamics drifts
`dynDrift`, first-order state and control cost gradients `(q, r)`, and constant stage terms `c0`
for exact second-order Linear–Quadratic–Laplace (*LQL*) approximations around arbitrary nominal
trajectories in Section III-C of Lidard et al., *Blending Data-Driven Priors in Dynamic Games*
(`arXiv:2402.14174v3`).

## Main declarations

* `Papers.arxiv_2402_14174.InhomogeneousKLLQGGame`,
  `Papers.arxiv_2402_14174.InhomogeneousOpenLoopKLLQGGame`: inhomogeneous KL-LQG game structures
  extending `ClosedLoopKLLQGGame` and `KLLQGGame` with `(dynDrift, q, r, c0)` and canonical
  `.toKLGame` embeddings.
* `Papers.arxiv_2402_14174.inhomStageOffset`, `Papers.arxiv_2402_14174.inhomStepz`,
  `Papers.arxiv_2402_14174.inhomStepEta`, `Papers.arxiv_2402_14174.inhomRiccatiz`,
  `Papers.arxiv_2402_14174.inhomRiccatiEta`, `Papers.arxiv_2402_14174.inhomRiccatiOffset`,
  `Papers.arxiv_2402_14174.inhomRiccatiPolicy`: coupled Riccati backward recursion incorporating
  linear cost gradients and affine dynamics drift while preserving `riccatiZ`, `riccatiGain`, and
  `riccatiCov`.
* `Papers.arxiv_2402_14174.inhomClosedLoop_existsUnique_feedbackNashEquilibrium`,
  `Papers.arxiv_2402_14174.inhomOpenLoop_existsUnique_feedbackNashEquilibrium`: global Feedback
  Nash Equilibrium existence and uniqueness over all `admissibleLQGPolicies`.
-/

public section

open GameTheory InformationTheory MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2402_14174

local postfix:1024 "ᴸ" => Matrix.toEuclideanLin
local prefix:max "𝔼 " => EuclideanSpace ℝ

/-! ### 1. Inhomogeneous KL-LQG Game Carriers -/

/-- **Inhomogeneous Closed-Loop KL-LQG Dynamic Game**: extends `ClosedLoopKLLQGGame` with an
affine dynamics drift `dynDrift`, linear state cost gradient `q`, linear control cost gradients `r`,
and constant stage offset `c0`. -/
@[ext]
structure InhomogeneousKLLQGGame (ι : Type*) (T : ℕ) (nx : Type*) [Fintype nx] [DecidableEq nx]
    (m : ι → Type*) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    extends ClosedLoopKLLQGGame ι T nx m where
  /-- Affine dynamics drift $c_{\mathrm{dyn},t}$ at stage $t$. -/
  dynDrift : Fin (T + 1) → 𝔼 nx
  /-- Linear state cost gradient $q_t^i$ of player $i$ at stage $t$. -/
  q : ι → Fin (T + 1) → 𝔼 nx
  /-- Linear control cost gradient $r_t^{ij}$ of player $j$'s control in player $i$'s cost. -/
  r : ι → ∀ j, Fin (T + 1) → 𝔼 (m j)
  /-- Constant stage cost offset $c_{0,t}^i$ of player $i$ at stage $t$. -/
  c0 : ι → Fin (T + 1) → ℝ

theorem InhomogeneousKLLQGGame.ext_of_toClosedLoop {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx]
    [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {G₁ G₂ : InhomogeneousKLLQGGame ι T nx m}
    (h0 : G₁.toClosedLoopKLLQGGame = G₂.toClosedLoopKLLQGGame)
    (hd : G₁.dynDrift = G₂.dynDrift) (hq : G₁.q = G₂.q) (hr : G₁.r = G₂.r)
    (hc : G₁.c0 = G₂.c0) : G₁ = G₂ := by
  cases G₁; cases G₂; dsimp only at h0 hd hq hr hc; subst h0 hd hq hr hc; rfl

/-- Well-posedness of an `InhomogeneousKLLQGGame` delegates to its quadratic/prior part
`toClosedLoopKLLQGGame`. -/
def InhomogeneousKLLQGGame.WellPosed {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*} [Fintype nx]
    [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : InhomogeneousKLLQGGame ι T nx m) : Prop :=
  G.toClosedLoopKLLQGGame.WellPosed

lemma InhomogeneousKLLQGGame.wellPosed_iff {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {G : InhomogeneousKLLQGGame ι T nx m} :
    G.WellPosed ↔ G.toClosedLoopKLLQGGame.WellPosed := by rfl

/-- Stagewise unique Riccati solvability of an `InhomogeneousKLLQGGame` (identical to its
underlying homogeneous `ClosedLoopKLLQGGame`, since linear terms do not alter the Hessian). -/
def InhomogeneousKLLQGGame.HasUniqueRiccatiSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G : InhomogeneousKLLQGGame ι T nx m) : Prop :=
  G.toClosedLoopKLLQGGame.HasUniqueRiccatiSolution

lemma InhomogeneousKLLQGGame.hasUniqueRiccatiSolution_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] {G : InhomogeneousKLLQGGame ι T nx m} :
    G.HasUniqueRiccatiSolution ↔ G.toClosedLoopKLLQGGame.HasUniqueRiccatiSolution := by rfl

/-- Canonical embedding of an `InhomogeneousKLLQGGame` into a general `KLGame`. -/
noncomputable def InhomogeneousKLLQGGame.toKLGame {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : InhomogeneousKLLQGGame ι T nx m) :
    KLGame ι T (𝔼 nx) (fun i ↦ 𝔼 (m i)) (𝔼 nx) where
  initLaw := multivariateGaussian G.initMean G.initCov
  dyn t x u d := (G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (u j) + G.dynDrift t + d
  distLaw _ := multivariateGaussian 0 G.distCov
  stageCost i t x u :=
    2⁻¹ * (⟪x, (G.Q i t)ᴸ x⟫ + ∑ j, ⟪u j, (G.R i j t)ᴸ (u j)⟫) +
      ⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, u j⟫ + G.c0 i t
  refPolicy i t := affineGaussianKernel (G.refGain i t) (G.refOffset i t) (G.refCov i t)
  regWeight := G.regWeight

@[simp] lemma InhomogeneousKLLQGGame.toKLGame_initLaw {ι : Type*} [Fintype ι] {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G : InhomogeneousKLLQGGame ι T nx m) :
    G.toKLGame.initLaw = multivariateGaussian G.initMean G.initCov := by rfl

@[simp] lemma InhomogeneousKLLQGGame.toKLGame_dyn {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : InhomogeneousKLLQGGame ι T nx m) (t : Fin (T + 1)) (x : 𝔼 nx)
    (u : ∀ j, 𝔼 (m j)) (d : 𝔼 nx) :
    G.toKLGame.dyn t x u d = (G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (u j) + G.dynDrift t + d := by rfl

@[simp] lemma InhomogeneousKLLQGGame.toKLGame_distLaw {ι : Type*} [Fintype ι] {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G : InhomogeneousKLLQGGame ι T nx m) (t : Fin (T + 1)) :
    G.toKLGame.distLaw t = multivariateGaussian 0 G.distCov := by rfl

@[simp] lemma InhomogeneousKLLQGGame.toKLGame_stageCost {ι : Type*} [Fintype ι] {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G : InhomogeneousKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (x : 𝔼 nx) (u : ∀ j, 𝔼 (m j)) :
    G.toKLGame.stageCost i t x u =
      2⁻¹ * (⟪x, (G.Q i t)ᴸ x⟫ + ∑ j, ⟪u j, (G.R i j t)ᴸ (u j)⟫) +
        ⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, u j⟫ + G.c0 i t := by rfl

@[simp] lemma InhomogeneousKLLQGGame.toKLGame_refPolicy {ι : Type*} [Fintype ι] {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G : InhomogeneousKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1)) :
    G.toKLGame.refPolicy i t =
      affineGaussianKernel (G.refGain i t) (G.refOffset i t) (G.refCov i t) := by rfl

@[simp] lemma InhomogeneousKLLQGGame.toKLGame_regWeight {ι : Type*} [Fintype ι] {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G : InhomogeneousKLLQGGame ι T nx m) :
    G.toKLGame.regWeight = G.regWeight := by rfl

/-- Embed a homogeneous `ClosedLoopKLLQGGame` into `InhomogeneousKLLQGGame` with zero linear and
drift terms. -/
def ClosedLoopKLLQGGame.toInhomogeneous {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx]
    [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) : InhomogeneousKLLQGGame ι T nx m where
  toClosedLoopKLLQGGame := G
  dynDrift := 0
  q := 0
  r := 0
  c0 := 0

@[simp] lemma ClosedLoopKLLQGGame.toInhomogeneous_toClosedLoop {ι : Type*} {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) : G.toInhomogeneous.toClosedLoopKLLQGGame = G := by rfl
@[simp] lemma ClosedLoopKLLQGGame.toInhomogeneous_dynDrift {ι : Type*} {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) : G.toInhomogeneous.dynDrift = 0 := by rfl
@[simp] lemma ClosedLoopKLLQGGame.toInhomogeneous_q {ι : Type*} {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) : G.toInhomogeneous.q = 0 := by rfl
@[simp] lemma ClosedLoopKLLQGGame.toInhomogeneous_r {ι : Type*} {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) : G.toInhomogeneous.r = 0 := by rfl
@[simp] lemma ClosedLoopKLLQGGame.toInhomogeneous_c0 {ι : Type*} {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) : G.toInhomogeneous.c0 = 0 := by rfl

lemma ClosedLoopKLLQGGame.toInhomogeneous_toKLGame {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G : ClosedLoopKLLQGGame ι T nx m) : G.toInhomogeneous.toKLGame = G.toKLGame := by
  refine KLGame.ext ?_ (funext fun t ↦ funext fun x ↦ funext fun u ↦ funext fun d ↦ ?_)
    (funext fun t ↦ ?_) (funext fun i ↦ funext fun t ↦ funext fun x ↦ funext fun u ↦ ?_)
    (funext₂ fun i t ↦ ?_) ?_
  · rw [InhomogeneousKLLQGGame.toKLGame_initLaw, ClosedLoopKLLQGGame.toKLGame_initLaw]
    exact show multivariateGaussian G.initMean G.initCov =
      multivariateGaussian G.initMean G.initCov from rfl
  · simp [ClosedLoopKLLQGGame.toInhomogeneous_toClosedLoop]
  · simp [ClosedLoopKLLQGGame.toInhomogeneous_toClosedLoop]
  · simp [ClosedLoopKLLQGGame.toInhomogeneous_toClosedLoop]
  · simp [ClosedLoopKLLQGGame.toInhomogeneous_toClosedLoop]
  · simp [ClosedLoopKLLQGGame.toInhomogeneous_toClosedLoop]

/-- **Inhomogeneous Open-Loop Reference KL-LQG Dynamic Game**: extends `KLLQGGame` with affine
dynamics drift `dynDrift`, linear cost gradients `(q, r)`, and constant stage terms `c0`. -/
@[ext]
structure InhomogeneousOpenLoopKLLQGGame (ι : Type*) (T : ℕ) (nx : Type*) [Fintype nx]
    [DecidableEq nx] (m : ι → Type*) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    extends KLLQGGame ι T nx m where
  /-- Affine dynamics drift $c_{\mathrm{dyn},t}$ at stage $t$. -/
  dynDrift : Fin (T + 1) → 𝔼 nx
  /-- Linear state cost gradient $q_t^i$ of player $i$ at stage $t$. -/
  q : ι → Fin (T + 1) → 𝔼 nx
  /-- Linear control cost gradient $r_t^{ij}$ of player $j$'s control in player $i$'s cost. -/
  r : ι → ∀ j, Fin (T + 1) → 𝔼 (m j)
  /-- Constant stage cost offset $c_{0,t}^i$ of player $i$ at stage $t$. -/
  c0 : ι → Fin (T + 1) → ℝ

/-- Embed a homogeneous `KLLQGGame` into `InhomogeneousOpenLoopKLLQGGame` with zero linear and
drift terms. -/
def KLLQGGame.toInhomogeneous {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (G₀ : KLLQGGame ι T nx m) :
    InhomogeneousOpenLoopKLLQGGame ι T nx m where
  toKLLQGGame := G₀
  dynDrift := 0
  q := 0
  r := 0
  c0 := 0

@[simp] lemma KLLQGGame.toInhomogeneous_toKLLQGGame {ι : Type*} {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G₀ : KLLQGGame ι T nx m) : G₀.toInhomogeneous.toKLLQGGame = G₀ := by rfl
@[simp] lemma KLLQGGame.toInhomogeneous_dynDrift {ι : Type*} {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G₀ : KLLQGGame ι T nx m) : G₀.toInhomogeneous.dynDrift = 0 := by rfl
@[simp] lemma KLLQGGame.toInhomogeneous_q {ι : Type*} {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G₀ : KLLQGGame ι T nx m) : G₀.toInhomogeneous.q = 0 := by rfl
@[simp] lemma KLLQGGame.toInhomogeneous_r {ι : Type*} {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G₀ : KLLQGGame ι T nx m) : G₀.toInhomogeneous.r = 0 := by rfl
@[simp] lemma KLLQGGame.toInhomogeneous_c0 {ι : Type*} {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G₀ : KLLQGGame ι T nx m) : G₀.toInhomogeneous.c0 = 0 := by rfl

/-- Convert an `InhomogeneousOpenLoopKLLQGGame` into an `InhomogeneousKLLQGGame` via
`toClosedLoop`. -/
def InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx]
    [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m) : InhomogeneousKLLQGGame ι T nx m where
  toClosedLoopKLLQGGame := G₀.toKLLQGGame.toClosedLoop
  dynDrift := G₀.dynDrift
  q := G₀.q
  r := G₀.r
  c0 := G₀.c0

@[simp] lemma InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_toClosedLoop {ι : Type*} {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m) :
    G₀.toInhomClosedLoop.toClosedLoopKLLQGGame = G₀.toKLLQGGame.toClosedLoop := by rfl
@[simp] lemma InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_dynDrift {ι : Type*} {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m) :
    G₀.toInhomClosedLoop.dynDrift = G₀.dynDrift := by rfl
@[simp] lemma InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_q {ι : Type*} {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m) :
    G₀.toInhomClosedLoop.q = G₀.q := by rfl
@[simp] lemma InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_r {ι : Type*} {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m) :
    G₀.toInhomClosedLoop.r = G₀.r := by rfl
@[simp] lemma InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_c0 {ι : Type*} {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m) :
    G₀.toInhomClosedLoop.c0 = G₀.c0 := by rfl

theorem InhomogeneousOpenLoopKLLQGGame.ext_of_toKLLQGGame {ι : Type*} {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {G₁ G₂ : InhomogeneousOpenLoopKLLQGGame ι T nx m}
    (h0 : G₁.toKLLQGGame = G₂.toKLLQGGame)
    (hd : G₁.dynDrift = G₂.dynDrift) (hq : G₁.q = G₂.q) (hr : G₁.r = G₂.r)
    (hc : G₁.c0 = G₂.c0) : G₁ = G₂ := by
  cases G₁; cases G₂; dsimp only at h0 hd hq hr hc; subst h0 hd hq hr hc; rfl

/-- Well-posedness of an `InhomogeneousOpenLoopKLLQGGame`. -/
def InhomogeneousOpenLoopKLLQGGame.WellPosed {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m) : Prop :=
  G₀.toKLLQGGame.WellPosed

lemma InhomogeneousOpenLoopKLLQGGame.wellPosed_iff {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m} :
    G₀.WellPosed ↔ G₀.toKLLQGGame.WellPosed := by rfl

/-- Stagewise unique Riccati solvability of an `InhomogeneousOpenLoopKLLQGGame`. -/
def InhomogeneousOpenLoopKLLQGGame.HasUniqueRiccatiSolution {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m) : Prop :=
  G₀.toInhomClosedLoop.HasUniqueRiccatiSolution

/-- Canonical embedding of an `InhomogeneousOpenLoopKLLQGGame` into a general `KLGame`. -/
noncomputable def InhomogeneousOpenLoopKLLQGGame.toKLGame {ι : Type*} [Fintype ι] {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m) :
    KLGame ι T (𝔼 nx) (fun i ↦ 𝔼 (m i)) (𝔼 nx) where
  initLaw := multivariateGaussian G₀.initMean G₀.initCov
  dyn t x u d := (G₀.A t)ᴸ x + ∑ j, (G₀.B j t)ᴸ (u j) + G₀.dynDrift t + d
  distLaw _ := multivariateGaussian 0 G₀.distCov
  stageCost i t x u :=
    2⁻¹ * (⟪x, (G₀.Q i t)ᴸ x⟫ + ∑ j, ⟪u j, (G₀.R i j t)ᴸ (u j)⟫) +
      ⟪G₀.q i t, x⟫ + ∑ j, ⟪G₀.r i j t, u j⟫ + G₀.c0 i t
  refPolicy i t := constGaussianKernel (G₀.refMean i t) (G₀.refCov i t)
  regWeight := G₀.regWeight

lemma KLLQGGame.toInhomogeneous_toKLGame {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (G₀ : KLLQGGame ι T nx m) : G₀.toInhomogeneous.toKLGame = G₀.toKLGame := by
  ext <;> simp [InhomogeneousOpenLoopKLLQGGame.toKLGame]

theorem InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_toKLGame {ι : Type*} [Fintype ι]
    {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m) :
    G₀.toInhomClosedLoop.toKLGame = G₀.toKLGame := by
  simp only [InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop,
    InhomogeneousOpenLoopKLLQGGame.toKLGame, InhomogeneousKLLQGGame.toKLGame,
    KLLQGGame.toClosedLoop_initMean, KLLQGGame.toClosedLoop_initCov,
    KLLQGGame.toClosedLoop_distCov, KLLQGGame.toClosedLoop_A, KLLQGGame.toClosedLoop_B,
    KLLQGGame.toClosedLoop_Q, KLLQGGame.toClosedLoop_R, KLLQGGame.toClosedLoop_regWeight,
    KLLQGGame.toClosedLoop_refCov]
  congr 1; funext i t
  exact Kernel.ext fun x ↦ by
    simp [affineGaussianKernel_apply, constGaussianKernel_apply, KLLQGGame.toClosedLoop_refGain,
      KLLQGGame.toClosedLoop_refOffset]

/-! ### 2. Inhomogeneous Coupled Riccati Offsets and Value Updates -/

section InhomRiccati

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  (G : InhomogeneousKLLQGGame ι T nx m)

/-- Stagewise affine feedback offsets $\kappa_t^i$ for `InhomogeneousKLLQGGame` via
`coupledRiccatiLin` inversion, incorporating the dynamics drift `G.dynDrift t` and self-control
linear cost gradient `G.r i i t`. -/
noncomputable def inhomStageOffset (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ)
    (znext : ι → 𝔼 nx) : ∀ i, 𝔼 (m i) := by
  classical
  exact if h : Function.Bijective (coupledRiccatiLin G.toClosedLoopKLLQGGame t Znext) then
    (LinearEquiv.ofBijective (coupledRiccatiLin G.toClosedLoopKLLQGGame t Znext) h).symm
      (fun i ↦ (G.B i t)ᵀᴸ (znext i + (Znext i)ᴸ (G.dynDrift t)) + G.r i i t +
        G.regWeight i • (G.refCov i t)⁻¹ᴸ (G.refOffset i t))
  else 0

/-- Under bijectivity of `coupledRiccatiLin`, `inhomStageOffset` solves the coupled affine
equilibrium offset equation. -/
theorem coupledRiccatiLin_inhomStageOffset {G : InhomogeneousKLLQGGame ι T nx m}
    {t : Fin (T + 1)} {Znext : ι → Matrix nx nx ℝ} (znext : ι → 𝔼 nx)
    (hbij : Function.Bijective (coupledRiccatiLin G.toClosedLoopKLLQGGame t Znext)) :
    coupledRiccatiLin G.toClosedLoopKLLQGGame t Znext (inhomStageOffset G t Znext znext) =
      fun i ↦ (G.B i t)ᵀᴸ (znext i + (Znext i)ᴸ (G.dynDrift t)) + G.r i i t +
        G.regWeight i • (G.refCov i t)⁻¹ᴸ (G.refOffset i t) := by
  classical
  rw [inhomStageOffset, dite_eq_left_of_eq_true (eq_true hbij)]
  exact (LinearEquiv.ofBijective _ hbij).apply_symm_apply _

/-- When `G.dynDrift t = 0` and diagonal control gradients `G.r i i t = 0`, `inhomStageOffset`
reduces to `stageOffset G.toClosedLoopKLLQGGame` under Riccati bijectivity. -/
theorem inhomStageOffset_eq_stageOffset_of_zero {G : InhomogeneousKLLQGGame ι T nx m}
    {t : Fin (T + 1)} {Znext : ι → Matrix nx nx ℝ} (znext : ι → 𝔼 nx)
    (hbij : Function.Bijective (coupledRiccatiLin G.toClosedLoopKLLQGGame t Znext))
    (hdrift : G.dynDrift t = 0) (hr : ∀ i, G.r i i t = 0) :
    inhomStageOffset G t Znext znext = stageOffset G.toClosedLoopKLLQGGame t Znext znext := by
  have h1 := coupledRiccatiLin_inhomStageOffset (G := G) znext hbij
  have h2 := ((isStageRiccatiSolution_iff_coupledRiccatiLin G.toClosedLoopKLLQGGame t Znext
    znext _ _).mp (isStageRiccatiSolution_stageGain_stageOffset znext hbij)).2
  simp_rw [hdrift, map_zero, add_zero, hr, add_zero] at h1
  exact hbij.injective (h1.trans h2.symm)

/-- Single-stage backward update of player `i`'s linear value vector $z_t^i$ for an inhomogeneous
KL-LQG game. -/
noncomputable def inhomStepz (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (K : ∀ j, Matrix (m j) nx ℝ) (κ : ∀ j, 𝔼 (m j)) : 𝔼 nx :=
  stepz G.toClosedLoopKLLQGGame i t Znext (znext + Znextᴸ (G.dynDrift t)) K κ +
    G.q i t - ∑ j, (K j)ᵀᴸ (G.r i j t)

omit [DecidableEq ι] in
/-- When `G.dynDrift t = 0`, `G.q i t = 0`, and `∀ j, G.r i j t = 0`, `inhomStepz` reduces to
`stepz G.toClosedLoopKLLQGGame`. -/
theorem inhomStepz_eq_stepz_of_zero {G : InhomogeneousKLLQGGame ι T nx m} (i : ι)
    (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (K : ∀ j, Matrix (m j) nx ℝ) (κ : ∀ j, 𝔼 (m j))
    (hdrift : G.dynDrift t = 0) (hq : G.q i t = 0) (hr : ∀ j, G.r i j t = 0) :
    inhomStepz G i t Znext znext K κ =
      stepz G.toClosedLoopKLLQGGame i t Znext znext K κ := by
  simp [inhomStepz, hdrift, hq, hr]

/-- Single-stage backward update of player `i`'s scalar value constant $\eta_t^i$ for an
inhomogeneous KL-LQG game. -/
noncomputable def inhomStepEta (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (ηnext : ℝ) (κ : ∀ j, 𝔼 (m j)) (covStar : ∀ j, Matrix (m j) (m j) ℝ) : ℝ :=
  stepEta G.toClosedLoopKLLQGGame i t Znext (znext + Znextᴸ (G.dynDrift t))
      (quadraticValue Znext znext ηnext (G.dynDrift t)) κ covStar +
    G.c0 i t - ∑ j, ⟪G.r i j t, κ j⟫

private noncomputable def inhomRiccatiState :
    Fin (T + 2) → (ι → 𝔼 nx) × (ι → ℝ) :=
  Fin.reverseInduction (0, 0) fun t st ↦
    let Znext := riccatiZ G.toClosedLoopKLLQGGame t.succ
    let K := riccatiGain G.toClosedLoopKLLQGGame t
    let κ := inhomStageOffset G t Znext st.1
    let cov := riccatiCov G.toClosedLoopKLLQGGame t
    (fun i ↦ inhomStepz G i t (Znext i) (st.1 i) K κ,
      fun i ↦ inhomStepEta G i t (Znext i) (st.1 i) (st.2 i) κ cov)

/-- Backward inhomogeneous linear value vectors $z_s^i$ with terminal condition `0`. -/
noncomputable def inhomRiccatiz (s : Fin (T + 2)) : ι → 𝔼 nx := (inhomRiccatiState G s).1

/-- Backward inhomogeneous scalar value constants $\eta_s^i$ with terminal condition `0`. -/
noncomputable def inhomRiccatiEta (s : Fin (T + 2)) : ι → ℝ := (inhomRiccatiState G s).2

/-- Candidate inhomogeneous equilibrium affine offsets $\kappa_t^i$. -/
noncomputable def inhomRiccatiOffset (t : Fin (T + 1)) : ∀ i, 𝔼 (m i) :=
  inhomStageOffset G t (riccatiZ G.toClosedLoopKLLQGGame t.succ) (inhomRiccatiz G t.succ)

/-- Candidate inhomogeneous equilibrium affine-Gaussian feedback policy profile. -/
noncomputable def inhomRiccatiPolicy (i : ι) (t : Fin (T + 1)) : Kernel (𝔼 nx) (𝔼 (m i)) :=
  affineGaussianKernel (riccatiGain G.toClosedLoopKLLQGGame t i) (inhomRiccatiOffset G t i)
    (riccatiCov G.toClosedLoopKLLQGGame t i)

@[simp] lemma inhomRiccatiPolicy_apply (i : ι) (t : Fin (T + 1)) (x : 𝔼 nx) :
    inhomRiccatiPolicy G i t x =
      multivariateGaussian (-(riccatiGain G.toClosedLoopKLLQGGame t i)ᴸ x -
        inhomRiccatiOffset G t i) (riccatiCov G.toClosedLoopKLLQGGame t i) := by
  simp [inhomRiccatiPolicy]

instance instIsMarkovKernelInhomRiccatiPolicy (i : ι) (t : Fin (T + 1)) :
    IsMarkovKernel (inhomRiccatiPolicy G i t) := by
  rw [inhomRiccatiPolicy]; infer_instance

@[simp] lemma inhomRiccatiz_last (i : ι) : inhomRiccatiz G (Fin.last (T + 1)) i = 0 := by
  simp [inhomRiccatiz, inhomRiccatiState]

@[simp] lemma inhomRiccatiEta_last (i : ι) : inhomRiccatiEta G (Fin.last (T + 1)) i = 0 := by
  simp [inhomRiccatiEta, inhomRiccatiState]

@[simp] lemma inhomRiccatiz_castSucc (t : Fin (T + 1)) (i : ι) :
    inhomRiccatiz G t.castSucc i =
      inhomStepz G i t (riccatiZ G.toClosedLoopKLLQGGame t.succ i) (inhomRiccatiz G t.succ i)
        (riccatiGain G.toClosedLoopKLLQGGame t) (inhomRiccatiOffset G t) := by
  simp [inhomRiccatiz, inhomRiccatiOffset, inhomRiccatiState]

@[simp] lemma inhomRiccatiEta_castSucc (t : Fin (T + 1)) (i : ι) :
    inhomRiccatiEta G t.castSucc i =
      inhomStepEta G i t (riccatiZ G.toClosedLoopKLLQGGame t.succ i) (inhomRiccatiz G t.succ i)
        (inhomRiccatiEta G t.succ i) (inhomRiccatiOffset G t)
        (riccatiCov G.toClosedLoopKLLQGGame t) := by
  simp only [inhomRiccatiEta, inhomRiccatiState, Fin.reverseInduction_castSucc]; rfl

/-- Under `G.WellPosed`, `inhomRiccatiPolicy G i` belongs to `IsAdmissibleLQGPolicy`. -/
theorem isAdmissibleLQGPolicy_inhomRiccatiPolicy {G : InhomogeneousKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) : IsAdmissibleLQGPolicy (inhomRiccatiPolicy G i) :=
  isAdmissibleLQGPolicy_affineGaussianKernel
    (fun t ↦ riccatiGain G.toClosedLoopKLLQGGame t i) (fun t ↦ inhomRiccatiOffset G t i)
    (fun t ↦ riccatiCov G.toClosedLoopKLLQGGame t i)
    fun t ↦ (posDef_riccatiCov hG t i).posSemidef

end InhomRiccati

/-! ### 3. Stage Expectation Identities and Global FBNE for Inhomogeneous KL-LQG Games -/

section InhomBellman

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

private lemma toEuclideanLin_injective_of_posDef' {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.PosDef) : Function.Injective Mᴸ := by
  intro x y hxy
  have h0 : Mᴸ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  by_contra hne
  have hne' : WithLp.equiv 2 (d → ℝ) (x - y) ≠ 0 :=
    fun h ↦ hne (sub_eq_zero.mp ((WithLp.equiv 2 (d → ℝ)).injective (by simpa using h)))
  have hpos := hM.dotProduct_mulVec_pos hne'
  have hinner (z : 𝔼 d) : ⟪z, Mᴸ z⟫ =
      star (WithLp.equiv 2 (d → ℝ) z) ⬝ᵥ M *ᵥ WithLp.equiv 2 (d → ℝ) z := by
    simp [PiLp.inner_apply, Matrix.toEuclideanLin, dotProduct, mulVec, mul_comm]
  have hzero : star (WithLp.equiv 2 (d → ℝ) (x - y)) ⬝ᵥ
      M *ᵥ WithLp.equiv 2 (d → ℝ) (x - y) = 0 := by
    rw [← hinner (x - y), h0, inner_zero_right]
  linarith

private lemma inner_transpose_toEuclideanLin' {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) (x : 𝔼 α) (y : 𝔼 β) :
    ⟪Aᵀᴸ x, y⟫ = ⟪x, Aᴸ y⟫ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  calc
    ⟪Aᵀᴸ x, y⟫ = ⟪(LinearMap.adjoint Aᴸ) x, y⟫ := by rw [← hadj]
    _ = ⟪x, Aᴸ y⟫ := LinearMap.adjoint_inner_left _ _ _

private lemma quadraticValue_add' {Z : Matrix nx nx ℝ} (hZ : Z.IsHermitian) (z : 𝔼 nx) (η : ℝ)
    (w d : 𝔼 nx) :
    quadraticValue Z z η (w + d) =
      quadraticValue Z (z + Zᴸ w) (quadraticValue Z z η w) d := by
  have hs1 : ⟪w, Zᴸ d⟫ = ⟪Zᴸ w, d⟫ := by
    have h1 := inner_transpose_toEuclideanLin' Z w d
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hZ
    rw [hZ] at h1; exact h1.symm
  have hs2 : ⟪d, Zᴸ w⟫ = ⟪Zᴸ w, d⟫ := real_inner_comm _ _
  simp only [quadraticValue_def, map_add, inner_add_left, inner_add_right, hs1, hs2]
  ring

private lemma integrable_quad_of_memLp_two' {d : Type*} [Fintype d] [DecidableEq d]
    {μ : Measure (𝔼 d)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (H : Matrix d d ℝ)
    (g : 𝔼 d) (c : ℝ) :
    Integrable (fun u : 𝔼 d ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c) μ := by
  have hq : Integrable (fun u : 𝔼 d ↦ ⟪u, Hᴸ u⟫) μ := by
    simpa using integrable_inner_toEuclideanLin_sub_of_memLp_two hμ H 0
  have hl : Integrable (fun u : 𝔼 d ↦ ⟪g, u⟫) μ :=
    Integrable.const_inner (𝕜 := ℝ) g (hμ.integrable one_le_two)
  exact ((hq.const_mul (2⁻¹ : ℝ)).add hl).add (integrable_const c)

private lemma aemeasurable_quad' {d : Type*} [Fintype d] [DecidableEq d]
    (γ : Measure (𝔼 d)) (H : Matrix d d ℝ) (g : 𝔼 d) (c : ℝ) :
    AEMeasurable (fun u : 𝔼 d ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c) γ := by
  have hc : Continuous (fun u : 𝔼 d ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c) :=
    ((continuous_const.mul (continuous_id.inner Hᴸ.toContinuousLinearMap.continuous)).add
      (continuous_const.inner continuous_id)).add continuous_const
  exact hc.aemeasurable

/-- Linear gradient coefficient for player `i` in `InhomogeneousKLLQGGame`. -/
noncomputable def inhomPlayerLinearGrad (G : InhomogeneousKLLQGGame ι T nx m) (i : ι)
    (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx) (x : 𝔼 nx)
    (mVec : ∀ j, 𝔼 (m j)) : 𝔼 (m i) :=
  playerLinearGrad G.toClosedLoopKLLQGGame i t Znext (znext + Znextᴸ (G.dynDrift t)) x mVec +
    G.r i i t

theorem inhomPlayerLinearGrad_congr (G : InhomogeneousKLLQGGame ι T nx m) (i : ι)
    (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx) (x : 𝔼 nx)
    {mVec₁ mVec₂ : ∀ j, 𝔼 (m j)} (h : ∀ j, j ≠ i → mVec₁ j = mVec₂ j) :
    inhomPlayerLinearGrad G i t Znext znext x mVec₁ =
      inhomPlayerLinearGrad G i t Znext znext x mVec₂ := by
  rw [inhomPlayerLinearGrad, inhomPlayerLinearGrad,
    playerLinearGrad_congr G.toClosedLoopKLLQGGame i t Znext _ x h]

/-- Constant term in player `i`'s inhomogeneous stage Bellman expectation, depending only on `x`
and opponent distributions `μ j` for `j ≠ i`. -/
noncomputable def inhomPlayerConstTerm (G : InhomogeneousKLLQGGame ι T nx m) (i : ι)
    (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx) (ηnext : ℝ) (x : 𝔼 nx)
    (μ : ∀ j, Measure (𝔼 (m j))) : ℝ :=
  playerConstTerm G.toClosedLoopKLLQGGame i t Znext (znext + Znextᴸ (G.dynDrift t))
      (quadraticValue Znext znext ηnext (G.dynDrift t)) x μ +
    ⟪G.q i t, x⟫ + ∑ j ∈ Finset.univ.erase i, ⟪G.r i j t, ∫ v, v ∂(μ j)⟫ + G.c0 i t

theorem inhomPlayerConstTerm_congr (G : InhomogeneousKLLQGGame ι T nx m) (i : ι)
    (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx) (ηnext : ℝ) (x : 𝔼 nx)
    {μ₁ μ₂ : ∀ j, Measure (𝔼 (m j))} (h : ∀ j, j ≠ i → μ₁ j = μ₂ j) :
    inhomPlayerConstTerm G i t Znext znext ηnext x μ₁ =
      inhomPlayerConstTerm G i t Znext znext ηnext x μ₂ := by
  rw [inhomPlayerConstTerm, inhomPlayerConstTerm,
    playerConstTerm_congr G.toClosedLoopKLLQGGame i t Znext _ _ x h]
  have hsum : ∑ j ∈ Finset.univ.erase i, ⟪G.r i j t, ∫ v, v ∂(μ₁ j)⟫ =
      ∑ j ∈ Finset.univ.erase i, ⟪G.r i j t, ∫ v, v ∂(μ₂ j)⟫ :=
    Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.ne_of_mem_erase hj)]
  rw [hsum]

omit [DecidableEq ι] in
/-- Integrability of the inhomogeneous stage-plus-continuation objective on the joint
product law. -/
theorem inhom_integrable_stageCost_add_quadraticValue (G : InhomogeneousKLLQGGame ι T nx m)
    (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.IsHermitian) (znext : 𝔼 nx)
    (ηnext : ℝ) (x : 𝔼 nx) (μ : ∀ j, Measure (𝔼 (m j))) [∀ j, IsProbabilityMeasure (μ j)]
    (hμ : ∀ j, MemLp id 2 (μ j)) :
    Integrable (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦ G.toKLGame.stageCost i t x p.1 +
      quadraticValue Znext znext ηnext (G.toKLGame.dyn t x p.1 p.2))
      ((Measure.pi μ).prod (G.toKLGame.distLaw t)) := by
  let P := (Measure.pi μ).prod (G.toClosedLoopKLLQGGame.toKLGame.distLaw t)
  have hd_prob : IsProbabilityMeasure (G.toClosedLoopKLLQGGame.toKLGame.distLaw t) := by
    rw [ClosedLoopKLLQGGame.toKLGame_distLaw]; infer_instance
  have hbase := integrable_stageCost_add_quadraticValue G.toClosedLoopKLLQGGame i t Znext
    (znext + Znextᴸ (G.dynDrift t)) (quadraticValue Znext znext ηnext (G.dynDrift t)) x μ hμ
  have hp1 (j : ι) : MemLp (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦ p.1 j) 2 P :=
    ((hμ j).comp_measurePreserving (measurePreserving_eval μ j)).comp_measurePreserving
      measurePreserving_fst
  have hlin : Integrable (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦
      ⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, p.1 j⟫ + G.c0 i t) P :=
    ((integrable_const _).add (integrable_finsetSum Finset.univ fun j _ ↦
      Integrable.const_inner (𝕜 := ℝ) (G.r i j t) ((hp1 j).integrable one_le_two))).add
      (integrable_const _)
  have heq : (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦ G.toKLGame.stageCost i t x p.1 +
        quadraticValue Znext znext ηnext (G.toKLGame.dyn t x p.1 p.2)) =
      (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦ G.toClosedLoopKLLQGGame.toKLGame.stageCost i t x p.1 +
        quadraticValue Znext (znext + Znextᴸ (G.dynDrift t))
          (quadraticValue Znext znext ηnext (G.dynDrift t))
          (G.toClosedLoopKLLQGGame.toKLGame.dyn t x p.1 p.2)) +
        fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦
          ⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, p.1 j⟫ + G.c0 i t := by
    funext p
    simp only [Pi.add_apply, InhomogeneousKLLQGGame.toKLGame_stageCost,
      ClosedLoopKLLQGGame.toKLGame_stageCost, InhomogeneousKLLQGGame.toKLGame_dyn,
      ClosedLoopKLLQGGame.toKLGame_dyn]
    have hdyn_eq : (G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (p.1 j) + G.dynDrift t + p.2 =
        G.dynDrift t + ((G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (p.1 j) + p.2) := by abel
    rw [hdyn_eq, quadraticValue_add' hZ]; ring
  have hdist : G.toKLGame.distLaw t = G.toClosedLoopKLLQGGame.toKLGame.distLaw t := by
    rw [InhomogeneousKLLQGGame.toKLGame_distLaw, ClosedLoopKLLQGGame.toKLGame_distLaw]
  rw [hdist, heq]
  exact hbase.add hlin

/-- Inhomogeneous stage Bellman expectation decomposition via `stage_expectation_quadraticValue`. -/
theorem inhom_stage_expectation_quadraticValue {G : InhomogeneousKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.IsHermitian)
    (znext : 𝔼 nx) (ηnext : ℝ) (x : 𝔼 nx) (μ : ∀ j, Measure (𝔼 (m j)))
    [∀ j, IsProbabilityMeasure (μ j)] (hμ : ∀ j, MemLp id 2 (μ j)) :
    ∫ p, (G.toKLGame.stageCost i t x p.1 +
        quadraticValue Znext znext ηnext (G.toKLGame.dyn t x p.1 p.2))
        ∂((Measure.pi μ).prod (G.toKLGame.distLaw t)) =
      ∫ ui, (2⁻¹ * ⟪ui, (playerControlHessian G.toClosedLoopKLLQGGame i t Znext)ᴸ ui⟫ +
          ⟪inhomPlayerLinearGrad G i t Znext znext x (fun j ↦ ∫ v, v ∂μ j), ui⟫ +
          inhomPlayerConstTerm G i t Znext znext ηnext x μ) ∂(μ i) := by
  let P := (Measure.pi μ).prod (G.toClosedLoopKLLQGGame.toKLGame.distLaw t)
  have hd_prob : IsProbabilityMeasure (G.toClosedLoopKLLQGGame.toKLGame.distLaw t) := by
    rw [ClosedLoopKLLQGGame.toKLGame_distLaw]; infer_instance
  have hbase := integrable_stageCost_add_quadraticValue G.toClosedLoopKLLQGGame i t Znext
    (znext + Znextᴸ (G.dynDrift t)) (quadraticValue Znext znext ηnext (G.dynDrift t)) x μ hμ
  have hp1 (j : ι) : MemLp (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦ p.1 j) 2 P :=
    ((hμ j).comp_measurePreserving (measurePreserving_eval μ j)).comp_measurePreserving
      measurePreserving_fst
  have hlin_j (j : ι) : Integrable (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦ ⟪G.r i j t, p.1 j⟫) P :=
    Integrable.const_inner (𝕜 := ℝ) (G.r i j t) ((hp1 j).integrable one_le_two)
  have hlin : Integrable (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦
      ⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, p.1 j⟫ + G.c0 i t) P :=
    ((integrable_const _).add (integrable_finsetSum Finset.univ fun j _ ↦ hlin_j j)).add
      (integrable_const _)
  have heq : (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦ G.toKLGame.stageCost i t x p.1 +
        quadraticValue Znext znext ηnext (G.toKLGame.dyn t x p.1 p.2)) =
      fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦
        (G.toClosedLoopKLLQGGame.toKLGame.stageCost i t x p.1 +
          quadraticValue Znext (znext + Znextᴸ (G.dynDrift t))
            (quadraticValue Znext znext ηnext (G.dynDrift t))
            (G.toClosedLoopKLLQGGame.toKLGame.dyn t x p.1 p.2)) +
        (⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, p.1 j⟫ + G.c0 i t) := by
    funext p
    simp only [InhomogeneousKLLQGGame.toKLGame_stageCost,
      ClosedLoopKLLQGGame.toKLGame_stageCost, InhomogeneousKLLQGGame.toKLGame_dyn,
      ClosedLoopKLLQGGame.toKLGame_dyn]
    have hdyn_eq : (G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (p.1 j) + G.dynDrift t + p.2 =
        G.dynDrift t + ((G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (p.1 j) + p.2) := by abel
    rw [hdyn_eq, quadraticValue_add' hZ]; ring
  have hdist : G.toKLGame.distLaw t = G.toClosedLoopKLLQGGame.toKLGame.distLaw t := by
    rw [InhomogeneousKLLQGGame.toKLGame_distLaw, ClosedLoopKLLQGGame.toKLGame_distLaw]
  have hbase' : Integrable (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦
      G.toClosedLoopKLLQGGame.toKLGame.stageCost i t x p.1 +
        quadraticValue Znext (znext + Znextᴸ (G.dynDrift t))
          (quadraticValue Znext znext ηnext (G.dynDrift t))
          (G.toClosedLoopKLLQGGame.toKLGame.dyn t x p.1 p.2))
      ((Measure.pi μ).prod (G.toKLGame.distLaw t)) := by
    rw [hdist]; exact hbase
  have hlin' : Integrable (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦
      ⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, p.1 j⟫ + G.c0 i t)
      ((Measure.pi μ).prod (G.toKLGame.distLaw t)) := by
    rw [hdist]; exact hlin
  rw [heq, integral_add hbase' hlin', hdist,
    stage_expectation_quadraticValue hG i t hZ _ _ x μ hμ]
  have hr_int (j : ι) : ∫ p, ⟪G.r i j t, p.1 j⟫ ∂P = ⟪G.r i j t, ∫ v, v ∂(μ j)⟫ := by
    change ∫ p : (∀ k, 𝔼 (m k)) × 𝔼 nx, ⟪G.r i j t, p.1 j⟫ ∂P = _
    rw [integral_prod _ (hlin_j j)]
    simp_rw [integral_const, probReal_univ, one_smul]
    have hcomp : ∫ u : ∀ k, 𝔼 (m k), ⟪G.r i j t, u j⟫ ∂Measure.pi μ =
        ∫ v, ⟪G.r i j t, v⟫ ∂(μ j) := by
      have hc : Continuous (fun v : 𝔼 (m j) ↦ ⟪G.r i j t, v⟫) :=
        continuous_const.inner continuous_id
      exact integral_comp_eval (μ := μ) (i := j) hc.aestronglyMeasurable
    rw [hcomp, integral_inner (𝕜 := ℝ) (f := fun v ↦ v) ((hμ j).integrable one_le_two)]
  have hlin_val : ∫ p, (⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, p.1 j⟫ + G.c0 i t) ∂P =
      ⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, ∫ v, v ∂(μ j)⟫ + G.c0 i t := by
    have hq_int : Integrable (fun _ : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦ ⟪G.q i t, x⟫) P :=
      integrable_const _
    have hsum_int : Integrable (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦ ∑ j, ⟪G.r i j t, p.1 j⟫) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ hlin_j j
    have hqr_int : Integrable (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦
        ⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, p.1 j⟫) P := hq_int.add hsum_int
    rw [integral_add hqr_int (integrable_const _), integral_add hq_int hsum_int,
      integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_finsetSum Finset.univ fun j _ ↦ hlin_j j]
    simp_rw [hr_int]
  rw [hlin_val]
  have hint_lhs : Integrable (fun ui ↦
      2⁻¹ * ⟪ui, (playerControlHessian G.toClosedLoopKLLQGGame i t Znext)ᴸ ui⟫ +
        ⟪playerLinearGrad G.toClosedLoopKLLQGGame i t Znext (znext + Znextᴸ (G.dynDrift t)) x
          (fun j ↦ ∫ v, v ∂μ j), ui⟫ +
        playerConstTerm G.toClosedLoopKLLQGGame i t Znext (znext + Znextᴸ (G.dynDrift t))
          (quadraticValue Znext znext ηnext (G.dynDrift t)) x μ) (μ i) :=
    integrable_quad_of_memLp_two' (hμ i)
      (playerControlHessian G.toClosedLoopKLLQGGame i t Znext)
      (playerLinearGrad G.toClosedLoopKLLQGGame i t Znext (znext + Znextᴸ (G.dynDrift t)) x
        (fun j ↦ ∫ v, v ∂μ j))
      (playerConstTerm G.toClosedLoopKLLQGGame i t Znext (znext + Znextᴸ (G.dynDrift t))
        (quadraticValue Znext znext ηnext (G.dynDrift t)) x μ)
  have hint_r : Integrable (fun ui ↦ ⟪G.r i i t, ui⟫) (μ i) :=
    Integrable.const_inner (𝕜 := ℝ) (G.r i i t) ((hμ i).integrable one_le_two)
  have hint_c : Integrable (fun _ : 𝔼 (m i) ↦
      ⟪G.q i t, x⟫ + ∑ j ∈ Finset.univ.erase i, ⟪G.r i j t, ∫ v, v ∂(μ j)⟫ + G.c0 i t) (μ i) :=
    integrable_const _
  have hint_rhs : Integrable (fun ui ↦ ⟪G.r i i t, ui⟫ +
      (⟪G.q i t, x⟫ + ∑ j ∈ Finset.univ.erase i, ⟪G.r i j t, ∫ v, v ∂(μ j)⟫ + G.c0 i t))
      (μ i) := hint_r.add hint_c
  have hsplit_rhs :
      (fun ui ↦ 2⁻¹ * ⟪ui, (playerControlHessian G.toClosedLoopKLLQGGame i t Znext)ᴸ ui⟫ +
          ⟪inhomPlayerLinearGrad G i t Znext znext x (fun j ↦ ∫ v, v ∂μ j), ui⟫ +
          inhomPlayerConstTerm G i t Znext znext ηnext x μ) =
        fun ui ↦ (2⁻¹ * ⟪ui, (playerControlHessian G.toClosedLoopKLLQGGame i t Znext)ᴸ ui⟫ +
          ⟪playerLinearGrad G.toClosedLoopKLLQGGame i t Znext (znext + Znextᴸ (G.dynDrift t)) x
            (fun j ↦ ∫ v, v ∂μ j), ui⟫ +
          playerConstTerm G.toClosedLoopKLLQGGame i t Znext (znext + Znextᴸ (G.dynDrift t))
            (quadraticValue Znext znext ηnext (G.dynDrift t)) x μ) +
          (⟪G.r i i t, ui⟫ +
            (⟪G.q i t, x⟫ + ∑ j ∈ Finset.univ.erase i, ⟪G.r i j t, ∫ v, v ∂(μ j)⟫ +
              G.c0 i t)) := by
    funext ui; simp only [inhomPlayerLinearGrad, inhomPlayerConstTerm, inner_add_left]; ring
  rw [hsplit_rhs, integral_add hint_lhs hint_rhs, integral_add hint_r hint_c,
    integral_inner (𝕜 := ℝ) (f := fun v ↦ v) ((hμ i).integrable one_le_two), integral_const,
    probReal_univ, one_smul, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ ⟪G.r i j t, ∫ v, v ∂(μ j)⟫) (Finset.mem_univ i)]
  ring

omit [DecidableEq ι] in
private lemma stage_gibbs_posterior_gaussian_inhom {G : InhomogeneousKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.PosSemidef)
    (g : 𝔼 (m i)) (c : ℝ) (x : 𝔼 nx) :
    scaledGibbsPosterior (G.toKLGame.refPolicy i t x) (G.regWeight i)
        (fun u ↦ 2⁻¹ * ⟪u, (playerControlHessian G.toClosedLoopKLLQGGame i t Znext)ᴸ u⟫ +
          ⟪g, u⟫ + c) =
      multivariateGaussian
        (gaussianTiltMean (G.regWeight i) (-(G.refGain i t)ᴸ x - G.refOffset i t)
          (G.refCov i t) (playerControlHessian G.toClosedLoopKLLQGGame i t Znext) g)
        (eqCov G.toClosedLoopKLLQGGame i t Znext) := by
  have hH : (playerControlHessian G.toClosedLoopKLLQGGame i t Znext).PosSemidef :=
    (posDef_playerControlHessian (hG.R_diag_pd i t) hZ).posSemidef
  rw [InhomogeneousKLLQGGame.toKLGame_refPolicy, affineGaussianKernel_apply,
    scaledGibbsPosterior_multivariateGaussian_quad (hG.reg_pos i)
      (-(G.refGain i t)ᴸ x - G.refOffset i t) (hG.refCov_pd i t) hH g c,
    eqCov_def, gaussianTiltCov_def]

private lemma stage_inhom_riccati_gaussianTiltMean_eq {G : InhomogeneousKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) (t : Fin (T + 1)) {Znext : ι → Matrix nx nx ℝ}
    (hZ : ∀ j, (Znext j).PosSemidef) (znext : ι → 𝔼 nx) {K : ∀ j, Matrix (m j) nx ℝ}
    (hK : ∀ i, ((G.regWeight i • (G.refCov i t)⁻¹ + G.R i i t +
        (G.B i t)ᵀ * Znext i * G.B i t) * K i +
        ∑ j ∈ Finset.univ.erase i, (G.B i t)ᵀ * Znext i * G.B j t * K j) =
      (G.B i t)ᵀ * Znext i * G.A t + G.regWeight i • ((G.refCov i t)⁻¹ * G.refGain i t))
    {κ : ∀ j, 𝔼 (m j)}
    (hκ : coupledRiccatiLin G.toClosedLoopKLLQGGame t Znext κ =
      fun i ↦ (G.B i t)ᵀᴸ (znext i + (Znext i)ᴸ (G.dynDrift t)) + G.r i i t +
        G.regWeight i • (G.refCov i t)⁻¹ᴸ (G.refOffset i t))
    (x : 𝔼 nx) :
    gaussianTiltMean (G.regWeight i) (-(G.refGain i t)ᴸ x - G.refOffset i t) (G.refCov i t)
        (playerControlHessian G.toClosedLoopKLLQGGame i t (Znext i))
        (inhomPlayerLinearGrad G i t (Znext i) (znext i) x (fun j ↦ -(K j)ᴸ x - κ j)) =
      -(K i)ᴸ x - κ i := by
  set G₀ := G.toClosedLoopKLLQGGame
  set H := playerControlHessian G₀ i t (Znext i)
  set μref := -(G.refGain i t)ᴸ x - G.refOffset i t
  set mVec := fun j ↦ -(K j)ᴸ x - κ j
  set g := inhomPlayerLinearGrad G i t (Znext i) (znext i) x mVec
  have hH_pd : H.PosDef := posDef_playerControlHessian (hG.R_diag_pd i t) (hZ i)
  have hP_pd : (G.regWeight i • (G.refCov i t)⁻¹ + H).PosDef :=
    ((hG.refCov_pd i t).inv.smul (hG.reg_pos i)).add_posSemidef hH_pd.posSemidef
  have h1 := gaussianTiltMean_firstOrder (hG.reg_pos i) μref (hG.refCov_pd i t) hH_pd.posSemidef g
  have hbridge := coupledRiccatiLin_add_playerLinearGrad G₀ t Znext
    (fun j ↦ znext j + (Znext j)ᴸ (G.dynDrift t)) x mVec i
  have hlin_mVec : coupledRiccatiLin G₀ t Znext mVec i =
      -(((G.B i t)ᵀ * Znext i * G.A t + G.regWeight i • ((G.refCov i t)⁻¹ * G.refGain i t))ᴸ x) -
      ((G.B i t)ᵀᴸ (znext i + (Znext i)ᴸ (G.dynDrift t)) + G.r i i t +
        G.regWeight i • (G.refCov i t)⁻¹ᴸ (G.refOffset i t)) := by
    have hm_split : mVec = (fun j ↦ -((K j)ᴸ x)) + (-κ) := by funext j; simp [mVec, sub_eq_add_neg]
    rw [hm_split, map_add, map_neg, Pi.add_apply, Pi.neg_apply]
    have hKx : coupledRiccatiLin G₀ t Znext (fun j ↦ -(K j)ᴸ x) i =
        -((G.B i t)ᵀ * Znext i * G.A t +
          G.regWeight i • ((G.refCov i t)⁻¹ * G.refGain i t))ᴸ x := by
      have hneg : (fun j ↦ -(K j)ᴸ x) = -fun j ↦ (K j)ᴸ x := rfl
      rw [hneg, map_neg, Pi.neg_apply, coupledRiccatiLin_apply]
      congr 1
      have hL := congrArg (fun M ↦ Mᴸ x) (hK i)
      simp only [Matrix.toEuclideanLin, map_add, map_sum, Matrix.toLpLin_mul_same,
        LinearMap.add_apply, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply] at hL ⊢
      exact hL
    have hκi := congr_fun hκ i
    rw [hκi] at *
    rw [hKx]; abel
  have h2 : (G.regWeight i • (G.refCov i t)⁻¹ + H)ᴸ (mVec i) + g =
      G.regWeight i • (G.refCov i t)⁻¹ᴸ μref := by
    rw [show g = playerLinearGrad G₀ i t (Znext i) (znext i + (Znext i)ᴸ (G.dynDrift t)) x mVec +
        G.r i i t from rfl, ← add_assoc, hbridge, hlin_mVec]
    simp only [μref, map_sub, map_neg, smul_sub, smul_neg, G₀]
    have hmul : ((G.B i t)ᵀ * Znext i * G.A t +
        G.regWeight i • ((G.refCov i t)⁻¹ * G.refGain i t))ᴸ x =
        ((G.B i t)ᵀ * Znext i)ᴸ ((G.A t)ᴸ x) +
          G.regWeight i • (G.refCov i t)⁻¹ᴸ ((G.refGain i t)ᴸ x) := by
      simp [Matrix.toEuclideanLin, map_add, map_smul, Matrix.toLpLin_mul_same]
    rw [hmul]; abel
  have h3 : (G.regWeight i • (G.refCov i t)⁻¹ + H)ᴸ (mVec i) =
      -g + G.regWeight i • (G.refCov i t)⁻¹ᴸ μref := eq_of_sub_eq_zero (by rw [← h2]; abel)
  exact toEuclideanLin_injective_of_posDef' hP_pd (h1.trans h3.symm)

theorem inhom_stagePolicyStep_riccatiPolicy {G : InhomogeneousKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) (t : Fin (T + 1)) (x : 𝔼 nx) :
    stagePolicyStep G.toKLGame i (inhomRiccatiPolicy G) t
        (fun y ↦ (quadraticValue (riccatiZ G.toClosedLoopKLLQGGame t.succ i)
          (inhomRiccatiz G t.succ i) (inhomRiccatiEta G t.succ i) y : EReal)) x =
      (quadraticValue (riccatiZ G.toClosedLoopKLLQGGame t.castSucc i)
        (inhomRiccatiz G t.castSucc i) (inhomRiccatiEta G t.castSucc i) x : EReal) := by
  let G₀ := G.toClosedLoopKLLQGGame
  have hadm : ∀ j, IsAdmissibleLQGPolicy (inhomRiccatiPolicy G j) :=
    fun j ↦ isAdmissibleLQGPolicy_inhomRiccatiPolicy hG j
  have hmarkov : ∀ j, IsMarkovKernel (inhomRiccatiPolicy G j t) :=
    fun j ↦ (isAdmissibleLQGPolicy_iff.mp (hadm j)).1 t
  have hZ_psd : (riccatiZ G₀ t.succ i).PosSemidef := posSemidef_riccatiZ hG t.succ i
  have hint := inhom_integrable_stageCost_add_quadraticValue G i t hZ_psd.isHermitian
    (inhomRiccatiz G t.succ i) (inhomRiccatiEta G t.succ i) x
    (fun j ↦ inhomRiccatiPolicy G j t x) fun j ↦ (isAdmissibleLQGPolicy_iff.mp (hadm j)).2.1 t x
  rw [← jointActionMeasure_def (fun j ↦ inhomRiccatiPolicy G j t) x] at hint
  have hkl_ne : klDiv (inhomRiccatiPolicy G i t x) (G.toKLGame.refPolicy i t x) ≠ ∞ := by
    rw [inhomRiccatiPolicy_apply, InhomogeneousKLLQGGame.toKLGame_refPolicy,
      affineGaussianKernel_apply]
    exact klDiv_multivariateGaussian_ne_top (posDef_riccatiCov hG t i) (hG.refCov_pd i t)
  change stagePolicyStep G.toKLGame i (inhomRiccatiPolicy G) t
      (fun y ↦ (quadraticValue (riccatiZ G₀ t.succ i) (inhomRiccatiz G t.succ i)
        (inhomRiccatiEta G t.succ i) y : EReal)) x = _
  rw [stagePolicyStep_coe_of_integrable _ _ _ _ _ _ hint,
    InhomogeneousKLLQGGame.toKLGame_regWeight, klPenalty_of_ne_top (G.regWeight i) hkl_ne,
    ← EReal.coe_add, EReal.coe_eq_coe_iff]
  simp only [inhomRiccatiPolicy, jointActionMeasure_def]
  let K := riccatiGain G₀ t
  let κ := inhomRiccatiOffset G t
  let cov := riccatiCov G₀ t
  let Znext := riccatiZ G₀ t.succ i
  let znext := inhomRiccatiz G t.succ i
  let ηnext := inhomRiccatiEta G t.succ i
  let zEff := znext + Znextᴸ (G.dynDrift t)
  let ηEff := quadraticValue Znext znext ηnext (G.dynDrift t)
  let μ := fun j ↦ affineGaussianKernel (K j) (κ j) (cov j) x
  have hμ_prob : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ by
    dsimp only [μ]; rw [affineGaussianKernel_apply]; infer_instance
  have hμ_mem : ∀ j, MemLp id 2 (μ j) := fun j ↦ by
    dsimp only [μ]; rw [affineGaussianKernel_apply]; exact IsGaussian.memLp_two_id
  have hbase_int : Integrable (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦
      G₀.toKLGame.stageCost i t x p.1 +
        quadraticValue Znext zEff ηEff (G₀.toKLGame.dyn t x p.1 p.2))
      ((Measure.pi μ).prod (G₀.toKLGame.distLaw t)) :=
    integrable_stageCost_add_quadraticValue G₀ i t Znext zEff ηEff x μ hμ_mem
  have hd_prob : IsProbabilityMeasure (G₀.toKLGame.distLaw t) := by
    rw [ClosedLoopKLLQGGame.toKLGame_distLaw]; infer_instance
  have hp1 (j : ι) : MemLp (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦ p.1 j) 2
      ((Measure.pi μ).prod (G₀.toKLGame.distLaw t)) :=
    ((hμ_mem j).comp_measurePreserving (measurePreserving_eval μ j)).comp_measurePreserving
      measurePreserving_fst
  have hlin_j (j : ι) : Integrable (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦ ⟪G.r i j t, p.1 j⟫)
      ((Measure.pi μ).prod (G₀.toKLGame.distLaw t)) :=
    Integrable.const_inner (𝕜 := ℝ) (G.r i j t) ((hp1 j).integrable one_le_two)
  have hlin_int : Integrable (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦
      ⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, p.1 j⟫ + G.c0 i t)
      ((Measure.pi μ).prod (G₀.toKLGame.distLaw t)) :=
    ((integrable_const _).add (integrable_finsetSum Finset.univ fun j _ ↦ hlin_j j)).add
      (integrable_const _)
  have heq_fun : (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦ G.toKLGame.stageCost i t x p.1 +
        quadraticValue Znext znext ηnext (G.toKLGame.dyn t x p.1 p.2)) =
      fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦
        (G₀.toKLGame.stageCost i t x p.1 +
          quadraticValue Znext zEff ηEff (G₀.toKLGame.dyn t x p.1 p.2)) +
        (⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, p.1 j⟫ + G.c0 i t) := by
    funext p
    simp only [InhomogeneousKLLQGGame.toKLGame_stageCost,
      ClosedLoopKLLQGGame.toKLGame_stageCost, InhomogeneousKLLQGGame.toKLGame_dyn,
      ClosedLoopKLLQGGame.toKLGame_dyn, G₀]
    have hdyn_eq : (G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (p.1 j) + G.dynDrift t + p.2 =
        G.dynDrift t + ((G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (p.1 j) + p.2) := by abel
    rw [hdyn_eq, quadraticValue_add' hZ_psd.isHermitian]; ring
  have hdist : G.toKLGame.distLaw t = G₀.toKLGame.distLaw t := by
    rw [InhomogeneousKLLQGGame.toKLGame_distLaw, ClosedLoopKLLQGGame.toKLGame_distLaw]
  have hkl_eq : G.toKLGame.refPolicy i t x = G₀.toKLGame.refPolicy i t x := by
    rw [InhomogeneousKLLQGGame.toKLGame_refPolicy, ClosedLoopKLLQGGame.toKLGame_refPolicy]
  rw [hdist, heq_fun, integral_add hbase_int hlin_int,
    add_right_comm (∫ p, _ ∂_) (∫ p, _ ∂_) _, hkl_eq]
  have hbase_eval := stage_expectation_add_klDiv_affineGaussianKernel hG i t hZ_psd.isHermitian
    zEff ηEff K κ (posDef_riccatiCov hG t) x
  rw [hbase_eval]
  have hr_int (j : ι) : ∫ p, ⟪G.r i j t, p.1 j⟫ ∂((Measure.pi μ).prod (G₀.toKLGame.distLaw t)) =
      ⟪G.r i j t, -(K j)ᴸ x - κ j⟫ := by
    change ∫ p : (∀ k, 𝔼 (m k)) × 𝔼 nx, ⟪G.r i j t, p.1 j⟫ ∂_ = _
    rw [integral_prod _ (hlin_j j)]
    simp_rw [integral_const, probReal_univ, one_smul]
    have hc : Continuous (fun v : 𝔼 (m j) ↦ ⟪G.r i j t, v⟫) :=
      continuous_const.inner continuous_id
    have hcomp : ∫ u : ∀ k, 𝔼 (m k), ⟪G.r i j t, u j⟫ ∂Measure.pi μ =
        ∫ v, ⟪G.r i j t, v⟫ ∂(μ j) :=
      integral_comp_eval (μ := μ) (i := j) hc.aestronglyMeasurable
    rw [hcomp, integral_inner (𝕜 := ℝ) (f := fun v ↦ v) ((hμ_mem j).integrable one_le_two)]
    dsimp only [μ]; rw [affineGaussianKernel_apply, integral_id_multivariateGaussian]
  have hlin_eval : ∫ p, (⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, p.1 j⟫ + G.c0 i t)
      ∂((Measure.pi μ).prod (G₀.toKLGame.distLaw t)) =
      ⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, -(K j)ᴸ x - κ j⟫ + G.c0 i t := by
    let Q := (Measure.pi μ).prod (G₀.toKLGame.distLaw t)
    have hq_int : Integrable (fun _ : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦ ⟪G.q i t, x⟫) Q :=
      integrable_const _
    have hsum_int : Integrable (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦ ∑ j, ⟪G.r i j t, p.1 j⟫) Q :=
      integrable_finsetSum Finset.univ fun j _ ↦ hlin_j j
    have hqr_int : Integrable (fun p : (∀ k, 𝔼 (m k)) × 𝔼 nx ↦
        ⟪G.q i t, x⟫ + ∑ j, ⟪G.r i j t, p.1 j⟫) Q := hq_int.add hsum_int
    rw [integral_add hqr_int (integrable_const _), integral_add hq_int hsum_int,
      integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_finsetSum Finset.univ fun j _ ↦ hlin_j j]
    simp_rw [hr_int]
  rw [hlin_eval]
  simp_rw [show ∀ j, ⟪G.r i j t, -(K j)ᴸ x - κ j⟫ = -⟪(K j)ᵀᴸ (G.r i j t), x⟫ - ⟪G.r i j t, κ j⟫
      from fun j ↦ by
    rw [inner_sub_right, inner_neg_right, inner_transpose_toEuclideanLin']]
  simp only [riccatiZ_castSucc, inhomRiccatiz_castSucc, inhomRiccatiEta_castSucc,
    inhomStepz, inhomStepEta, quadraticValue_def, inner_add_left, inner_sub_left, sum_inner,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, G₀, K, κ, Znext, znext, ηnext, zEff, ηEff]
  ring

theorem inhom_policyValue_riccatiPolicy {G : InhomogeneousKLLQGGame ι T nx m} (hG : G.WellPosed)
    (i : ι) (s : Fin (T + 2)) (x : 𝔼 nx) :
    policyValue G.toKLGame i (inhomRiccatiPolicy G) s x =
      (quadraticValue (riccatiZ G.toClosedLoopKLLQGGame s i) (inhomRiccatiz G s i)
        (inhomRiccatiEta G s i) x : EReal) := by
  induction s using Fin.reverseInduction generalizing x with
  | last => simp
  | cast t ih =>
    rw [policyValue_castSucc,
      show policyValue G.toKLGame i (inhomRiccatiPolicy G) t.succ = fun y ↦
        (quadraticValue (riccatiZ G.toClosedLoopKLLQGGame t.succ i) (inhomRiccatiz G t.succ i)
          (inhomRiccatiEta G t.succ i) y : EReal) from funext fun y ↦ ih y]
    exact inhom_stagePolicyStep_riccatiPolicy hG i t x

private lemma inhom_stagePolicyStep_quadratic_eq_and_le {G : InhomogeneousKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.PosSemidef)
    (znext : 𝔼 nx) (ηnext : ℝ) (x : 𝔼 nx) (pol : ∀ j, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m j)))
    (hpol : ∀ j, IsAdmissibleLQGPolicy (pol j)) :
    let μ : ∀ j, Measure (𝔼 (m j)) := fun j ↦ pol j t x
    let H := playerControlHessian G.toClosedLoopKLLQGGame i t Znext
    let g := inhomPlayerLinearGrad G i t Znext znext x (fun j ↦ ∫ v, v ∂(μ j))
    let c := inhomPlayerConstTerm G i t Znext znext ηnext x μ
    let q := fun u ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c
    stagePolicyStep G.toKLGame i pol t (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x =
      ((∫ u, q u ∂(μ i) : ℝ) : EReal) +
        klPenalty (G.regWeight i) (μ i) (G.toKLGame.refPolicy i t x) ∧
    ((scaledGibbsFreeEnergy (G.toKLGame.refPolicy i t x) (G.regWeight i) q : ℝ) : EReal) ≤
      stagePolicyStep G.toKLGame i pol t
        (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x ∧
    (stagePolicyStep G.toKLGame i pol t
        (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x =
      ((scaledGibbsFreeEnergy (G.toKLGame.refPolicy i t x) (G.regWeight i) q : ℝ) : EReal) ↔
      μ i = scaledGibbsPosterior (G.toKLGame.refPolicy i t x) (G.regWeight i) q) := by
  intro μ H g c q
  have hpol' := fun j ↦ isAdmissibleLQGPolicy_iff.mp (hpol j)
  have hprob : ∀ j, IsProbabilityMeasure (μ j) :=
    fun j ↦ ((hpol' j).1 t).isProbabilityMeasure x
  have hmem : ∀ j, MemLp id 2 (μ j) := fun j ↦ (hpol' j).2.1 t x
  have hprob_ref : IsProbabilityMeasure (G.toKLGame.refPolicy i t x) := by
    rw [InhomogeneousKLLQGGame.toKLGame_refPolicy]; infer_instance
  have hint : Integrable (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦
      G.toKLGame.stageCost i t x p.1 +
        quadraticValue Znext znext ηnext (G.toKLGame.dyn t x p.1 p.2))
      ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.toKLGame.distLaw t)) := by
    rw [jointActionMeasure_def]
    exact inhom_integrable_stageCost_add_quadraticValue G i t hZ.isHermitian znext ηnext x μ hmem
  have heq : stagePolicyStep G.toKLGame i pol t
      (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x =
      ((∫ u, q u ∂(μ i) : ℝ) : EReal) +
        klPenalty (G.regWeight i) (μ i) (G.toKLGame.refPolicy i t x) := by
    rw [stagePolicyStep_coe_of_integrable _ _ _ _ _ _ hint,
      InhomogeneousKLLQGGame.toKLGame_regWeight]
    congr 1; rw [EReal.coe_eq_coe_iff, jointActionMeasure_def]
    exact inhom_stage_expectation_quadraticValue hG i t hZ.isHermitian znext ηnext x μ hmem
  have hH_pd : H.PosDef := posDef_playerControlHessian (hG.R_diag_pd i t) hZ
  have hq_meas : AEMeasurable q (G.toKLGame.refPolicy i t x) :=
    aemeasurable_quad' (G.toKLGame.refPolicy i t x) H g c
  have hq_bdd : ∃ M : ℝ, ∀ᵐ u ∂(G.toKLGame.refPolicy i t x), M ≤ q u :=
    let ⟨M, hM⟩ := bddBelow_quad_of_posDef hH_pd g c
    ⟨M, ae_of_all _ hM⟩
  have hq_int : Integrable q (μ i) := integrable_quad_of_memLp_two' (hmem i) H g c
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact coe_scaledGibbsFreeEnergy_le_integral_add_klPenalty (hG.reg_pos i) hq_meas hq_bdd hq_int
  · rw [heq]
    exact integral_add_klPenalty_eq_coe_scaledGibbsFreeEnergy_iff (hG.reg_pos i) hq_meas hq_bdd
      hq_int

/-- **Existence and optimality of FBNE for `InhomogeneousKLLQGGame`**: under `G.WellPosed` and
`G.HasUniqueRiccatiSolution`, `inhomRiccatiPolicy G` is a global Feedback Nash Equilibrium of
`G.toKLGame` over all `admissibleLQGPolicies`. -/
theorem inhomClosedLoop_riccatiPolicy_isFeedbackNashEquilibrium
    {G : InhomogeneousKLLQGGame ι T nx m} (hG : G.WellPosed)
    (hsol : G.HasUniqueRiccatiSolution) :
    IsFeedbackNashEquilibrium G.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i))
      (inhomRiccatiPolicy G) := by
  let G₀ := G.toClosedLoopKLLQGGame
  have hsol₀ : G₀.HasUniqueRiccatiSolution := hsol
  rw [isFeedbackNashEquilibrium_iff]
  refine ⟨fun i ↦ mem_admissibleLQGPolicies_iff.mpr
      (isAdmissibleLQGPolicy_inhomRiccatiPolicy hG i),
    fun i s x ↦ ?_, fun i poli hpoli t x ↦ ?_⟩
  · rw [inhom_policyValue_riccatiPolicy hG i s x]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · suffices hle : ∀ (s : Fin (T + 2)) (y : 𝔼 nx),
        policyValue G.toKLGame i (inhomRiccatiPolicy G) s y ≤
          policyValue G.toKLGame i (Function.update (inhomRiccatiPolicy G) i poli) s y from
      hle t.castSucc x
    intro s
    induction s using Fin.reverseInduction with
    | last => intro y; simp
    | cast r ih =>
      intro y
      rw [policyValue_castSucc, policyValue_castSucc]
      set Znext := riccatiZ G₀ r.succ i
      set znext := inhomRiccatiz G r.succ i
      set ηnext := inhomRiccatiEta G r.succ i
      let vNext : 𝔼 nx → ℝ := quadraticValue Znext znext ηnext
      have hv_ric : policyValue G.toKLGame i (inhomRiccatiPolicy G) r.succ =
          fun z ↦ (vNext z : EReal) :=
        funext fun z ↦ inhom_policyValue_riccatiPolicy hG i r.succ z
      have hupd_adm :
          ∀ j, IsAdmissibleLQGPolicy (Function.update (inhomRiccatiPolicy G) i poli j) :=
        fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa using mem_admissibleLQGPolicies_iff.mp hpoli
          · simpa [hj] using isAdmissibleLQGPolicy_inhomRiccatiPolicy hG j
      have : ∀ j, IsProbabilityMeasure (Function.update (inhomRiccatiPolicy G) i poli j r y) :=
        fun j ↦ ((isAdmissibleLQGPolicy_iff.mp (hupd_adm j)).1 r).isProbabilityMeasure y
      have hZ_psd : Znext.PosSemidef := posSemidef_riccatiZ hG r.succ i
      have hint_upd : Integrable (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦
          G.toKLGame.stageCost i r y p.1 + vNext (G.toKLGame.dyn r y p.1 p.2))
          ((jointActionMeasure (fun j ↦ Function.update (inhomRiccatiPolicy G) i poli j r) y).prod
            (G.toKLGame.distLaw r)) := by
        rw [jointActionMeasure_def]
        exact inhom_integrable_stageCost_add_quadraticValue G i r hZ_psd.isHermitian znext ηnext y
          (fun j ↦ Function.update (inhomRiccatiPolicy G) i poli j r y)
          fun j ↦ (isAdmissibleLQGPolicy_iff.mp (hupd_adm j)).2.1 r y
      have hmono : stagePolicyStep G.toKLGame i (Function.update (inhomRiccatiPolicy G) i poli) r
            (fun z ↦ (vNext z : EReal)) y ≤
          stagePolicyStep G.toKLGame i (Function.update (inhomRiccatiPolicy G) i poli) r
            (policyValue G.toKLGame i
              (Function.update (inhomRiccatiPolicy G) i poli) r.succ) y := by
        refine stagePolicyStep_mono_of_coe_le G.toKLGame i _ r (fun z ↦ ?_) y hint_upd
        rw [← inhom_policyValue_riccatiPolicy hG i r.succ z]
        exact ih z
      refine le_trans ?_ hmono
      rw [hv_ric]
      have hric_adm : ∀ j, IsAdmissibleLQGPolicy (inhomRiccatiPolicy G j) :=
        fun j ↦ isAdmissibleLQGPolicy_inhomRiccatiPolicy hG j
      have hvar_ric := inhom_stagePolicyStep_quadratic_eq_and_le hG i r hZ_psd znext ηnext y
        (inhomRiccatiPolicy G) hric_adm
      have hvar_upd := inhom_stagePolicyStep_quadratic_eq_and_le hG i r hZ_psd znext ηnext y
        (Function.update (inhomRiccatiPolicy G) i poli) hupd_adm
      dsimp only at hvar_ric hvar_upd
      have hne_eq : ∀ j, j ≠ i →
          Function.update (inhomRiccatiPolicy G) i poli j r y = inhomRiccatiPolicy G j r y :=
        fun j hj ↦ by simp [hj]
      have hg_eq : inhomPlayerLinearGrad G i r Znext znext y
            (fun j ↦ ∫ v, v ∂(Function.update (inhomRiccatiPolicy G) i poli j r y)) =
          inhomPlayerLinearGrad G i r Znext znext y
            (fun j ↦ ∫ v, v ∂(inhomRiccatiPolicy G j r y)) :=
        inhomPlayerLinearGrad_congr G i r Znext znext y fun j hj ↦ by rw [hne_eq j hj]
      have hc_eq : inhomPlayerConstTerm G i r Znext znext ηnext y
            (fun j ↦ Function.update (inhomRiccatiPolicy G) i poli j r y) =
          inhomPlayerConstTerm G i r Znext znext ηnext y (fun j ↦ inhomRiccatiPolicy G j r y) :=
        inhomPlayerConstTerm_congr G i r Znext znext ηnext y hne_eq
      have hgibbs_eq : inhomRiccatiPolicy G i r y =
          scaledGibbsPosterior (G.toKLGame.refPolicy i r y) (G.regWeight i)
            (fun u ↦ 2⁻¹ * ⟪u, (playerControlHessian G₀ i r Znext)ᴸ u⟫ +
              ⟪inhomPlayerLinearGrad G i r Znext znext y
                (fun j ↦ ∫ v, v ∂(inhomRiccatiPolicy G j r y)), u⟫ +
              inhomPlayerConstTerm G i r Znext znext ηnext y
                (fun j ↦ inhomRiccatiPolicy G j r y)) := by
        have hm_ric : (fun j ↦ ∫ v, v ∂(inhomRiccatiPolicy G j r y)) =
            fun j ↦ -(riccatiGain G₀ r j)ᴸ y - inhomRiccatiOffset G r j := funext fun j ↦ by
          rw [inhomRiccatiPolicy_apply, integral_id_multivariateGaussian]
        have hsol_r := isStageRiccatiSolution_iff.mp (hsol₀.isStageRiccatiSolution r)
        have hκ_r : coupledRiccatiLin G.toClosedLoopKLLQGGame r (riccatiZ G₀ r.succ)
            (inhomRiccatiOffset G r) =
            fun i ↦ (G.B i r)ᵀᴸ (inhomRiccatiz G r.succ i +
              (riccatiZ G₀ r.succ i)ᴸ (G.dynDrift r)) + G.r i i r +
              G.regWeight i • (G.refCov i r)⁻¹ᴸ (G.refOffset i r) :=
          coupledRiccatiLin_inhomStageOffset (G := G) (inhomRiccatiz G r.succ)
            (ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff.mp hsol₀ r)
        rw [hm_ric, stage_gibbs_posterior_gaussian_inhom hG i r hZ_psd]
        have htilt := stage_inhom_riccati_gaussianTiltMean_eq hG i r
          (posSemidef_riccatiZ hG r.succ) (inhomRiccatiz G r.succ) hsol_r.1 hκ_r y
        dsimp only [Znext, znext, G₀] at htilt ⊢
        rw [htilt, inhomRiccatiPolicy_apply, riccatiCov_def]
      rw [hvar_ric.2.2.mpr hgibbs_eq]
      rw [hg_eq, hc_eq] at hvar_upd
      exact hvar_upd.2.1

/-- **Global uniqueness of FBNE for `InhomogeneousKLLQGGame`** over all `admissibleLQGPolicies`. -/
theorem inhomClosedLoop_existsUnique_feedbackNashEquilibrium
    {G : InhomogeneousKLLQGGame ι T nx m} (hG : G.WellPosed)
    (hsol : G.HasUniqueRiccatiSolution) :
    ∃! polStar : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)),
      IsFeedbackNashEquilibrium G.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i)) polStar := by
  let G₀ := G.toClosedLoopKLLQGGame
  have hsol₀ : G₀.HasUniqueRiccatiSolution := hsol
  refine ⟨inhomRiccatiPolicy G, inhomClosedLoop_riccatiPolicy_isFeedbackNashEquilibrium hG hsol,
    fun polStar hfbne ↦ ?_⟩
  suffices hrec : ∀ (s : Fin (T + 2)) (i : ι) (t : Fin (T + 1)),
      s ≤ t.castSucc → polStar i t = inhomRiccatiPolicy G i t by
    funext i t; exact hrec 0 i t (Fin.zero_le _)
  intro s
  induction s using Fin.reverseInduction with
  | last => intro i t ht; exact absurd ht (not_le_of_gt t.castSucc_lt_last)
  | cast r ih =>
    have hnext : ∀ j (y : 𝔼 nx), policyValue G.toKLGame j polStar r.succ y =
        (quadraticValue (riccatiZ G₀ r.succ j) (inhomRiccatiz G r.succ j)
          (inhomRiccatiEta G r.succ j) y : EReal) := fun j y ↦ by
      rw [← inhom_policyValue_riccatiPolicy hG j r.succ y]
      exact congrFun (policyValue_congr_of_le G.toKLGame j r.succ fun k t' ht' ↦ ih k t' ht') y
    have hfbne' := (isFeedbackNashEquilibrium_iff).mp hfbne
    have hpol_adm : ∀ j, IsAdmissibleLQGPolicy (polStar j) :=
      fun j ↦ (mem_admissibleLQGPolicies_iff).mp (hfbne'.1 j)
    have hstage_eq : ∀ j, polStar j r = inhomRiccatiPolicy G j r := by
      have hpt : ∀ x j, polStar j r x = inhomRiccatiPolicy G j r x := by
        intro x
        have hpol_eq : ∀ i, polStar i r x =
            scaledGibbsPosterior (G.toKLGame.refPolicy i r x) (G.regWeight i)
              (fun u ↦ 2⁻¹ * ⟪u, (playerControlHessian G₀ i r (riccatiZ G₀ r.succ i))ᴸ u⟫ +
                ⟪inhomPlayerLinearGrad G i r (riccatiZ G₀ r.succ i) (inhomRiccatiz G r.succ i) x
                  (fun j ↦ ∫ v, v ∂(polStar j r x)), u⟫ +
                inhomPlayerConstTerm G i r (riccatiZ G₀ r.succ i) (inhomRiccatiz G r.succ i)
                  (inhomRiccatiEta G r.succ i) x (fun j ↦ polStar j r x)) := by
          intro i
          set Znext := riccatiZ G₀ r.succ i
          set znext := inhomRiccatiz G r.succ i
          set ηnext := inhomRiccatiEta G r.succ i
          set μ := fun j ↦ polStar j r x
          set mVec := fun j ↦ ∫ v, v ∂(μ j)
          set H := playerControlHessian G₀ i r Znext
          set g := inhomPlayerLinearGrad G i r Znext znext x mVec
          set c := inhomPlayerConstTerm G i r Znext znext ηnext x μ
          set q := fun u ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c
          have hZ_psd : Znext.PosSemidef := posSemidef_riccatiZ hG r.succ i
          have hH_pd : H.PosDef := posDef_playerControlHessian (hG.R_diag_pd i r) hZ_psd
          set mCand := gaussianTiltMean (G.regWeight i) (-(G.refGain i r)ᴸ x - G.refOffset i r)
            (G.refCov i r) H g
          set covCand := eqCov G₀ i r Znext
          have hcovCand_pd : covCand.PosDef :=
            posDef_eqCov (hG.reg_pos i) (hG.R_diag_pd i r) (hG.refCov_pd i r) hZ_psd
          let kCand : Kernel (𝔼 nx) (𝔼 (m i)) := constGaussianKernel mCand covCand
          let devPol : Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)) :=
            Function.update (polStar i) r kCand
          have hconst_adm : IsAdmissibleLQGPolicy (fun _ : Fin (T + 1) ↦ kCand) :=
            isAdmissibleLQGPolicy_constGaussianKernel (fun _ ↦ mCand) (fun _ ↦ covCand)
              (fun _ ↦ hcovCand_pd.posSemidef)
          have hdev_adm : devPol ∈ admissibleLQGPolicies T nx (m i) := by
            rw [mem_admissibleLQGPolicies_iff]; exact (hpol_adm i).update hconst_adm r
          have hfbne_i := hfbne'.2.2 i devPol hdev_adm r x
          have hv_star : policyValue G.toKLGame i polStar r.succ =
              fun y ↦ (quadraticValue Znext znext ηnext y : EReal) := funext fun y ↦ hnext i y
          have hv_dev : policyValue G.toKLGame i (Function.update polStar i devPol) r.succ =
              fun y ↦ (quadraticValue Znext znext ηnext y : EReal) := by
            rw [← hv_star]
            refine policyValue_congr_of_le G.toKLGame i r.succ fun j r' hr' ↦ ?_
            by_cases hj : j = i
            · subst hj
              have hne : r' ≠ r := ne_of_gt (Fin.lt_def.mpr (Nat.lt_of_succ_le (Fin.le_def.mp hr')))
              simp [devPol, hne]
            · simp [hj]
          have hdev_all_adm : ∀ j, IsAdmissibleLQGPolicy (Function.update polStar i devPol j) := by
            intro j
            by_cases hj : j = i
            · subst hj; simpa using (mem_admissibleLQGPolicies_iff).mp hdev_adm
            · simpa [hj] using hpol_adm j
          have hvar_star := inhom_stagePolicyStep_quadratic_eq_and_le hG i r hZ_psd znext ηnext x
            polStar hpol_adm
          have hvar_dev := inhom_stagePolicyStep_quadratic_eq_and_le hG i r hZ_psd znext ηnext x
            (Function.update polStar i devPol) hdev_all_adm
          dsimp only at hvar_star hvar_dev
          have hne_eq : ∀ j, j ≠ i → Function.update polStar i devPol j r x = polStar j r x :=
            fun j hj ↦ by simp [hj]
          have hg_eq : inhomPlayerLinearGrad G i r Znext znext x
                (fun j ↦ ∫ v, v ∂(Function.update polStar i devPol j r x)) = g :=
            inhomPlayerLinearGrad_congr G i r Znext znext x fun j hj ↦ by rw [hne_eq j hj]
          have hc_eq : inhomPlayerConstTerm G i r Znext znext ηnext x
                (fun j ↦ Function.update polStar i devPol j r x) = c :=
            inhomPlayerConstTerm_congr G i r Znext znext ηnext x hne_eq
          have hgibbs_dev : Function.update polStar i devPol i r x =
              scaledGibbsPosterior (G.toKLGame.refPolicy i r x) (G.regWeight i) q := by
            rw [Function.update_self]; dsimp only [devPol]; rw [Function.update_self]
            change constGaussianKernel mCand covCand x = _
            rw [constGaussianKernel_apply,
              stage_gibbs_posterior_gaussian_inhom hG i r hZ_psd g c x]
          rw [policyValue_castSucc, policyValue_castSucc, hv_star, hv_dev] at hfbne_i
          rw [hg_eq, hc_eq] at hvar_dev
          have hdev_eq_free : stagePolicyStep G.toKLGame i (Function.update polStar i devPol) r
                (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x =
              ((scaledGibbsFreeEnergy (G.toKLGame.refPolicy i r x)
                (G.regWeight i) q : ℝ) : EReal) :=
            hvar_dev.2.2.mpr hgibbs_dev
          rw [hdev_eq_free] at hfbne_i
          exact hvar_star.2.2.mp (le_antisymm hfbne_i hvar_star.2.1)
        have hlin : coupledRiccatiLin G₀ r (riccatiZ G₀ r.succ)
            (fun j ↦ ∫ v, v ∂(polStar j r x)) =
            fun i ↦ -(((G.B i r)ᵀ * riccatiZ G₀ r.succ i)ᴸ ((G.A r)ᴸ x) +
              (G.B i r)ᵀᴸ (inhomRiccatiz G r.succ i +
                (riccatiZ G₀ r.succ i)ᴸ (G.dynDrift r)) + G.r i i r) +
              G.regWeight i • (G.refCov i r)⁻¹ᴸ (-(G.refGain i r)ᴸ x - G.refOffset i r) := by
          funext i
          set Znext := riccatiZ G₀ r.succ i
          set znext := inhomRiccatiz G r.succ i
          set ηnext := inhomRiccatiEta G r.succ i
          set mVec := fun j ↦ ∫ v, v ∂(polStar j r x)
          set H := playerControlHessian G₀ i r Znext
          set g := inhomPlayerLinearGrad G i r Znext znext x mVec
          set c := inhomPlayerConstTerm G i r Znext znext ηnext x (fun j ↦ polStar j r x)
          set μref := -(G.refGain i r)ᴸ x - G.refOffset i r
          have hZ_psd : Znext.PosSemidef := posSemidef_riccatiZ hG r.succ i
          have hH_pd : H.PosDef := posDef_playerControlHessian (hG.R_diag_pd i r) hZ_psd
          have hm_eq : mVec i = gaussianTiltMean (G.regWeight i) μref (G.refCov i r) H g := by
            dsimp only [mVec]
            rw [hpol_eq i, stage_gibbs_posterior_gaussian_inhom hG i r hZ_psd g c x,
              integral_id_multivariateGaussian]
          have hfo := gaussianTiltMean_firstOrder (hG.reg_pos i) μref (hG.refCov_pd i r)
            hH_pd.posSemidef g
          rw [← hm_eq] at hfo
          have hbridge := coupledRiccatiLin_add_playerLinearGrad G₀ r (riccatiZ G₀ r.succ)
            (fun j ↦ inhomRiccatiz G r.succ j + (riccatiZ G₀ r.succ j)ᴸ (G.dynDrift r)) x mVec i
          have hfo_add : (G.regWeight i • (G.refCov i r)⁻¹ + H)ᴸ (mVec i) + g =
              G.regWeight i • (G.refCov i r)⁻¹ᴸ μref := by
            rw [hfo]; abel
          have hg_eq : g = playerLinearGrad G₀ i r Znext (znext + Znextᴸ (G.dynDrift r)) x mVec +
              G.r i i r := rfl
          rw [hg_eq, ← add_assoc, hbridge] at hfo_add
          have hsum : coupledRiccatiLin G₀ r (riccatiZ G₀ r.succ) mVec i +
              (((G.B i r)ᵀ * Znext)ᴸ ((G.A r)ᴸ x) +
                (G.B i r)ᵀᴸ (znext + Znextᴸ (G.dynDrift r)) + G.r i i r) =
              G.regWeight i • (G.refCov i r)⁻¹ᴸ μref := by
            rw [← hfo_add]; abel
          exact (eq_sub_of_add_eq hsum).trans (neg_add_eq_sub _ _).symm
        have hbij := ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff.mp hsol₀ r
        have hsol_r := hsol₀.isStageRiccatiSolution r
        have hsol_r' := isStageRiccatiSolution_iff.mp hsol_r
        have hκ_r : coupledRiccatiLin G.toClosedLoopKLLQGGame r (riccatiZ G₀ r.succ)
            (inhomRiccatiOffset G r) =
            fun i ↦ (G.B i r)ᵀᴸ (inhomRiccatiz G r.succ i +
              (riccatiZ G₀ r.succ i)ᴸ (G.dynDrift r)) + G.r i i r +
              G.regWeight i • (G.refCov i r)⁻¹ᴸ (G.refOffset i r) :=
          coupledRiccatiLin_inhomStageOffset (G := G) (inhomRiccatiz G r.succ) hbij
        have hric_lin : coupledRiccatiLin G₀ r (riccatiZ G₀ r.succ)
            (fun j ↦ -(riccatiGain G₀ r j)ᴸ x - inhomRiccatiOffset G r j) =
            fun i ↦ -(((G.B i r)ᵀ * riccatiZ G₀ r.succ i)ᴸ ((G.A r)ᴸ x) +
              (G.B i r)ᵀᴸ (inhomRiccatiz G r.succ i +
                (riccatiZ G₀ r.succ i)ᴸ (G.dynDrift r)) + G.r i i r) +
              G.regWeight i • (G.refCov i r)⁻¹ᴸ (-(G.refGain i r)ᴸ x - G.refOffset i r) := by
          have hK_lin :=
            ((isStageRiccatiSolution_iff_coupledRiccatiLin G₀ r _ _ _ _).mp hsol_r).1 x
          have hsplit : (fun j ↦ -(riccatiGain G₀ r j)ᴸ x - inhomRiccatiOffset G r j) =
              -(fun j ↦ (riccatiGain G₀ r j)ᴸ x) - inhomRiccatiOffset G r := rfl
          rw [hsplit, map_sub, map_neg, hK_lin, hκ_r]
          funext i
          simp only [Pi.sub_apply, Pi.neg_apply, map_sub, map_neg, smul_sub, smul_neg]
          have hmul : ((G.B i r)ᵀ * riccatiZ G₀ r.succ i * G.A r +
              G.regWeight i • ((G.refCov i r)⁻¹ * G.refGain i r))ᴸ x =
              ((G.B i r)ᵀ * riccatiZ G₀ r.succ i)ᴸ ((G.A r)ᴸ x) +
              G.regWeight i • (G.refCov i r)⁻¹ᴸ ((G.refGain i r)ᴸ x) := by
            simp [Matrix.toEuclideanLin, map_add, map_smul, Matrix.toLpLin_mul_same]
          rw [hmul]; abel
        have hmVec : (fun j ↦ ∫ v, v ∂(polStar j r x)) =
            fun j ↦ -(riccatiGain G₀ r j)ᴸ x - inhomRiccatiOffset G r j :=
          hbij.injective (hlin.trans hric_lin.symm)
        intro j
        rw [hpol_eq j, hmVec, stage_gibbs_posterior_gaussian_inhom hG j r
            (posSemidef_riccatiZ hG r.succ j)]
        have htilt := stage_inhom_riccati_gaussianTiltMean_eq hG j r
          (posSemidef_riccatiZ hG r.succ) (inhomRiccatiz G r.succ) hsol_r'.1 hκ_r x
        dsimp only [G₀] at htilt ⊢
        rw [htilt, inhomRiccatiPolicy_apply, riccatiCov_def]
      exact fun j ↦ Kernel.ext fun x ↦ hpt x j
    intro i t ht
    rcases eq_or_lt_of_le ht with heq | hlt
    · have htr : r = t := Fin.castSucc_injective _ heq; subst htr; exact hstage_eq i
    · exact ih i t (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))

/-- **Global existence and uniqueness of FBNE for `InhomogeneousOpenLoopKLLQGGame`**. -/
theorem inhomOpenLoop_existsUnique_feedbackNashEquilibrium
    {G₀ : InhomogeneousOpenLoopKLLQGGame ι T nx m} (hG₀ : G₀.WellPosed)
    (hsol : G₀.HasUniqueRiccatiSolution) :
    ∃! polStar : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)),
      IsFeedbackNashEquilibrium G₀.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i)) polStar := by
  have hwp : G₀.toInhomClosedLoop.WellPosed := hG₀.toClosedLoop
  simpa only [InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_toKLGame] using
    inhomClosedLoop_existsUnique_feedbackNashEquilibrium hwp hsol

end InhomBellman

end Papers.arxiv_2402_14174
