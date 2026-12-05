/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janina Tikko, "Introduction: Swarm-based
   gradient descent for non convex optimization", arXiv:2404.00005,
   https://arxiv.org/abs/2404.00005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2404_00005.StepSizeAndDescent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Convergence of SBGD to a Band of Local Minima with Equal Heights

Formalization of Section 5.2 of `Thesis.tex` (`arXiv:2404.00005`),
establishing monotonicity of the active minimizer value `F(X_-^n)`, the uniform range bound
(`\eqref{eg:5.2.1}`), the one-step gradient-norm decrease and infinite-series bound of
Proposition 5.2 (`\label{prop}`, `\eqref{eg:5.2.2}`), active-set stabilization, gradient
convergence `‖∇F(X_-^n)‖ → 0`, and subsequential and full-sequence convergence to a band of
stationary points with equal objective heights in Theorem 5.3.

## Main declarations

* `sbgdMinPos`, `sbgdMaxMassPos`, `sbgdMinVal`, `sbgdMaxMassVal`: trajectory sequences `X_-^n`,
  `X_+^n`, `F(X_-^n)`, and `F(X_+^n)` of the discrete SBGD iteration.
* `sbgdMinVal_succ_le`, `sbgdMinVal_antitone`, `sbgdMaxMassVal_sub_sbgdMinVal_le`: monotonicity
  of `F(X_-^n)` and range bound `F(X_+^n) - F(X_-^n) ≤ max_i F(x_i^0) - FStar` (`\eqref{eg:5.2.1}`).
* `bandConstant`, `stepGradTerm`, `sbgdMinVal_one_step_decrease`,
  `sbgd_gradient_series_summable`, `sbgd_tsum_min_grad_sq_le`, `sbgd_tsum_min_grad_sq_lt`:
  one-step decrease and summability bound of Proposition 5.2 (`\label{prop}`, `\eqref{eg:5.2.2}`).
* `exists_stabilized_activeAgents`, `tendsto_norm_grad_sbgdMinPos`,
  `sbgdMinPos_subseq_critical_and_equal_heights`, `sbgdMinPos_tendsto_of_distinct_critical_values`:
  active-agent stabilization, vanishing minimizer gradients, and Theorem 5.3 convergence to a
  band of critical points with equal objective values.

## Source correspondence

From `Thesis.tex` (`arXiv:2404.00005`), Section 5.2:

* Range bound (`\eqref{eg:5.2.1}`): `sbgdRun_apply_le_fMax_init`,
  `sbgdMaxMassVal_sub_sbgdMinVal_le`.
* Proposition 5.2 (`\label{prop}`, `\eqref{eg:5.2.2}`, `\eqref{eg:5.2.4}`–`\eqref{eg:5.2.6}`):
  `bandConstant`, `stepGradTerm`, `sbgdMinVal_one_step_decrease`, `sbgd_gradient_series_summable`,
  `sbgd_tsum_min_grad_sq_le`, `sbgd_tsum_min_grad_sq_lt`.
* Theorem 5.3: `exists_stabilized_activeAgents`, `tendsto_norm_grad_sbgdMinPos`,
  `sbgdMinPos_subseq_critical_and_equal_heights`, `sbgdMinPos_tendsto_of_distinct_critical_values`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00005

open Filter Finset Topology

section TrajectorySequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Position `X_-^n := x_{i_n}^n` of the active minimizer agent at iteration `n` of `sbgdRun`. -/
def sbgdMinPos (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E) (n : ℕ) : E :=
  let s := sbgdRun F g L γ lam p q hp x₀ n
  s.pos (chosenMinIdx F s (isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n))

/-- Defining formula for `sbgdMinPos`. -/
theorem sbgdMinPos_def (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E)
    (n : ℕ) :
    sbgdMinPos F g L γ lam p q hp x₀ n =
      (sbgdRun F g L γ lam p q hp x₀ n).pos
        (chosenMinIdx F (sbgdRun F g L γ lam p q hp x₀ n)
          (isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n)) := by
  unfold sbgdMinPos; rfl

/-- Position `X_+^n := x_{j_n}^n` of the heaviest agent at iteration `n` of `sbgdRun`. -/
def sbgdMaxMassPos (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E)
    (n : ℕ) : E :=
  let s := sbgdRun F g L γ lam p q hp x₀ n
  s.pos (chosenMaxMassIdx s.mass)

/-- Defining formula for `sbgdMaxMassPos`. -/
theorem sbgdMaxMassPos_def (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E)
    (n : ℕ) :
    sbgdMaxMassPos F g L γ lam p q hp x₀ n =
      (sbgdRun F g L γ lam p q hp x₀ n).pos
        (chosenMaxMassIdx (sbgdRun F g L γ lam p q hp x₀ n).mass) := by
  unfold sbgdMaxMassPos; rfl

/-- Minimum active objective value `F(X_-^n) = F_min^n` at iteration `n` of `sbgdRun`. -/
def sbgdMinVal (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E) (n : ℕ) : ℝ :=
  F (sbgdMinPos F g L γ lam p q hp x₀ n)

/-- Defining formula for `sbgdMinVal`. -/
theorem sbgdMinVal_def (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E)
    (n : ℕ) :
    sbgdMinVal F g L γ lam p q hp x₀ n = F (sbgdMinPos F g L γ lam p q hp x₀ n) := by
  unfold sbgdMinVal; rfl

/-- `sbgdMinVal` equals the minimum active objective value `fMin` at iteration `n`. -/
theorem sbgdMinVal_eq_fMin (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E)
    (n : ℕ) :
    sbgdMinVal F g L γ lam p q hp x₀ n =
      fMin F (sbgdRun F g L γ lam p q hp x₀ n).pos (sbgdRun F g L γ lam p q hp x₀ n).mass
        (activeAgents_nonempty_of_isSimplexMass
          (isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n)) := by
  rw [sbgdMinVal_def, sbgdMinPos_def]
  exact apply_chosenMinIdx_eq_fMin F (sbgdRun F g L γ lam p q hp x₀ n)
    (isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n)

/-- Objective value `F(X_+^n)` of the heaviest agent at iteration `n` of `sbgdRun`. -/
def sbgdMaxMassVal (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E)
    (n : ℕ) : ℝ :=
  F (sbgdMaxMassPos F g L γ lam p q hp x₀ n)

/-- Defining formula for `sbgdMaxMassVal`. -/
theorem sbgdMaxMassVal_def (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E)
    (n : ℕ) :
    sbgdMaxMassVal F g L γ lam p q hp x₀ n = F (sbgdMaxMassPos F g L γ lam p q hp x₀ n) := by
  unfold sbgdMaxMassVal; rfl

/-- Every active agent's objective value at iteration `n` is at least `sbgdMinVal ... n`. -/
theorem sbgdMinVal_le_apply (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E)
    (n : ℕ) {i : ι} (hi : 0 < (sbgdRun F g L γ lam p q hp x₀ n).mass i) :
    sbgdMinVal F g L γ lam p q hp x₀ n ≤ F ((sbgdRun F g L γ lam p q hp x₀ n).pos i) := by
  rw [sbgdMinVal_eq_fMin]; exact fMin_le_apply F _ _ _ hi

/-- In particular, `F(X_-^n) ≤ F(X_+^n)` at every iteration `n`. -/
theorem sbgdMinVal_le_sbgdMaxMassVal (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p)
    (x₀ : ι → E) (n : ℕ) :
    sbgdMinVal F g L γ lam p q hp x₀ n ≤ sbgdMaxMassVal F g L γ lam p q hp x₀ n := by
  rw [sbgdMaxMassVal_def, sbgdMaxMassPos_def]
  exact sbgdMinVal_le_apply F g L γ lam p q hp x₀ n
    (chosenMaxMassIdx_mass_pos (isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n))

/-- Along `sbgdRun`, `F(X_-^{n+1}) ≤ F(X_-^n)` at every iteration `n`. -/
theorem sbgdMinVal_succ_le {L γ lam p q : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 0 < p) (hq : 0 < q) (x₀ : ι → E) (n : ℕ) :
    sbgdMinVal F g L γ lam p q hp x₀ (n + 1) ≤ sbgdMinVal F g L γ lam p q hp x₀ n := by
  let s := sbgdRun F g L γ lam p q hp x₀ n
  have hm : IsSimplexMass s.mass := isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n
  let iStar := chosenMinIdx F s hm
  have hiStar_pos : 0 < (sbgdRun F g L γ lam p q hp x₀ (n + 1)).mass iStar := by
    rw [sbgdRun_succ, sbgdStep_mass]
    exact massUpdate_min_pos F s.pos (isSimplexMass_iff.1 hm).1
      (activeAgents_nonempty_of_isSimplexMass hm) (chosenMinIdx_mass_pos F s hm) p
  calc
    sbgdMinVal F g L γ lam p q hp x₀ (n + 1)
        ≤ F ((sbgdRun F g L γ lam p q hp x₀ (n + 1)).pos iStar) :=
      sbgdMinVal_le_apply F g L γ lam p q hp x₀ (n + 1) hiStar_pos
    _ ≤ F (s.pos iStar) := by
      rw [sbgdRun_succ]; exact sbgdStep_apply_le hsmooth hL hγ0 hγ1 hlam0 hlam1 hp hq s hm iStar
    _ = sbgdMinVal F g L γ lam p q hp x₀ n := by rw [sbgdMinVal_def, sbgdMinPos_def]

/-- The sequence `n ↦ F(X_-^n)` of minimum active objective values is antitone. -/
theorem sbgdMinVal_antitone {L γ lam p q : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 0 < p) (hq : 0 < q) (x₀ : ι → E) :
    Antitone (sbgdMinVal F g L γ lam p q hp x₀) :=
  antitone_nat_of_succ_le (sbgdMinVal_succ_le hsmooth hL hγ0 hγ1 hlam0 hlam1 hp hq x₀)

/-- Every active agent's objective value at iteration `n` never exceeds the initial maximum
`fMax F x₀ (uniformMass ι) _`. -/
theorem sbgdRun_apply_le_fMax_init {L γ lam p q : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 0 < p) (hq : 0 < q) (x₀ : ι → E) (n : ℕ)
    {i : ι} (hi : 0 < (sbgdRun F g L γ lam p q hp x₀ n).mass i) :
    F ((sbgdRun F g L γ lam p q hp x₀ n).pos i) ≤
      fMax F x₀ (uniformMass ι)
        (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) := by
  induction n generalizing i with
  | zero =>
    rw [sbgdRun_zero] at hi ⊢; rw [Swarm.init_pos]; rw [Swarm.init_mass] at hi
    exact apply_le_fMax F x₀ (uniformMass ι) _ hi
  | succ n ih =>
    let s := sbgdRun F g L γ lam p q hp x₀ n
    have hm : IsSimplexMass s.mass := isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n
    have hi_prev : 0 < s.mass i := by
      have hmem : i ∈ activeAgents (sbgdRun F g L γ lam p q hp x₀ (n + 1)).mass :=
        mem_activeAgents.2 hi
      rw [sbgdRun_succ, sbgdStep_mass] at hmem
      exact mem_activeAgents.1
        (activeAgents_massUpdate_subset F s.pos s.mass (activeAgents_nonempty_of_isSimplexMass hm) p
          (chosenMinIdx F s hm) (chosenMinIdx_mass_pos F s hm) hmem)
    exact (by rw [sbgdRun_succ]; exact sbgdStep_apply_le hsmooth hL hγ0 hγ1 hlam0 hlam1 hp hq s hm i
      : F ((sbgdRun F g L γ lam p q hp x₀ (n + 1)).pos i) ≤ F (s.pos i)).trans (ih hi_prev)

/-- Active spread bound: at every iteration `n`, `fMax - fMin` among active agents is bounded
above by `fMax F x₀ (uniformMass ι) _ - FStar` whenever `FStar ≤ F x` globally. -/
theorem sbgdRun_fMax_sub_fMin_le {L γ lam p q FStar : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 0 < p) (hq : 0 < q)
    (hlower : ∀ x : E, FStar ≤ F x) (x₀ : ι → E) (n : ℕ) :
    let s := sbgdRun F g L γ lam p q hp x₀ n
    let hne := activeAgents_nonempty_of_isSimplexMass
      (isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n)
    fMax F s.pos s.mass hne - fMin F s.pos s.mass hne ≤
      fMax F x₀ (uniformMass ι) (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) -
        FStar := by
  intro s hne
  obtain ⟨k, hk_pos, hk_max⟩ := exists_active_eq_fMax F s.pos s.mass hne
  have hmax_le : fMax F s.pos s.mass hne ≤
      fMax F x₀ (uniformMass ι)
        (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) := by
    rw [← hk_max]; exact sbgdRun_apply_le_fMax_init hsmooth hL hγ0 hγ1 hlam0 hlam1 hp hq x₀ n hk_pos
  have hmin_ge : FStar ≤ fMin F s.pos s.mass hne := by rw [← sbgdMinVal_eq_fMin]; exact hlower _
  linarith

/-- **Range bound (`\eqref{eg:5.2.1}`):** at every iteration `n`,
`F(X_+^n) - F(X_-^n) ≤ max_{i ∈ J} F(x_i^0) - FStar`. -/
theorem sbgdMaxMassVal_sub_sbgdMinVal_le {L γ lam p q FStar : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 0 < p) (hq : 0 < q)
    (hlower : ∀ x : E, FStar ≤ F x) (x₀ : ι → E) (n : ℕ) :
    sbgdMaxMassVal F g L γ lam p q hp x₀ n - sbgdMinVal F g L γ lam p q hp x₀ n ≤
      fMax F x₀ (uniformMass ι) (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) -
        FStar := by
  have hm := isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n
  have hmax : sbgdMaxMassVal F g L γ lam p q hp x₀ n ≤
      fMax F x₀ (uniformMass ι)
        (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) := by
    rw [sbgdMaxMassVal_def, sbgdMaxMassPos_def]
    exact sbgdRun_apply_le_fMax_init hsmooth hL hγ0 hγ1 hlam0 hlam1 hp hq x₀ n
      (chosenMaxMassIdx_mass_pos hm)
  linarith [hlower (sbgdMinPos F g L γ lam p q hp x₀ n), sbgdMinVal_def F g L γ lam p q hp x₀ n]

end TrajectorySequences

section Proposition52

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Constant `C(γ, L, M, λ) := max { L / (γ(1 - λ)λ), 2 M L^2 / (γ^2 (1 - λ)^2 λ^2) }`
governing the one-step gradient decrease in Proposition 5.2. -/
def bandConstant (L γ lam M : ℝ) : ℝ :=
  max (L / (γ * (1 - lam) * lam)) (2 * M * L ^ 2 / (γ ^ 2 * (1 - lam) ^ 2 * lam ^ 2))

/-- Defining formula for `bandConstant`. -/
theorem bandConstant_def (L γ lam M : ℝ) :
    bandConstant L γ lam M =
      max (L / (γ * (1 - lam) * lam)) (2 * M * L ^ 2 / (γ ^ 2 * (1 - lam) ^ 2 * lam ^ 2)) := by
  unfold bandConstant; rfl

/-- `bandConstant L γ lam M` is strictly positive whenever `0 < L`, `0 < γ`, and `0 < lam < 1`. -/
theorem bandConstant_pos {L γ lam M : ℝ} (hL : 0 < L) (hγ0 : 0 < γ) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) : 0 < bandConstant L γ lam M := by
  rw [bandConstant_def]
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1
  exact (by positivity : 0 < L / (γ * (1 - lam) * lam)).trans_le (le_max_left _ _)

/-- Per-iteration gradient norm term
`min { ‖∇F(X_+^n)‖, ‖∇F(X_-^n)‖, ‖∇F(X_+^n)‖ * ‖∇F(X_-^n)‖ }` appearing in Proposition 5.2
(`\eqref{eg:5.2.2}`). -/
def stepGradTerm (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E)
    (n : ℕ) : ℝ :=
  min ‖g (sbgdMaxMassPos F g L γ lam p q hp x₀ n)‖
    (min ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖
      (‖g (sbgdMaxMassPos F g L γ lam p q hp x₀ n)‖ *
        ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖))

/-- Defining formula for `stepGradTerm`. -/
theorem stepGradTerm_def (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E)
    (n : ℕ) :
    stepGradTerm F g L γ lam p q hp x₀ n =
      min ‖g (sbgdMaxMassPos F g L γ lam p q hp x₀ n)‖
        (min ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖
          (‖g (sbgdMaxMassPos F g L γ lam p q hp x₀ n)‖ *
            ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖)) := by
  unfold stepGradTerm; rfl

/-- `stepGradTerm` is nonnegative at every iteration. -/
theorem stepGradTerm_nonneg (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p) (x₀ : ι → E)
    (n : ℕ) : 0 ≤ stepGradTerm F g L γ lam p q hp x₀ n := by
  rw [stepGradTerm_def]
  exact le_min (norm_nonneg _) (le_min (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

private theorem stepGradTerm_sq_le (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p)
    (x₀ : ι → E) (n : ℕ) :
    (stepGradTerm F g L γ lam p q hp x₀ n) ^ 2 ≤
        ‖g (sbgdMaxMassPos F g L γ lam p q hp x₀ n)‖ ^ 2 ∧
      (stepGradTerm F g L γ lam p q hp x₀ n) ^ 2 ≤
        ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖ ^ 2 ∧
      (stepGradTerm F g L γ lam p q hp x₀ n) ^ 2 ≤
        (‖g (sbgdMaxMassPos F g L γ lam p q hp x₀ n)‖ *
          ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖) ^ 2 := by
  have h0 := stepGradTerm_nonneg F g L γ lam p q hp x₀ n
  have h1 : stepGradTerm F g L γ lam p q hp x₀ n ≤
      ‖g (sbgdMaxMassPos F g L γ lam p q hp x₀ n)‖ := by
    rw [stepGradTerm_def]; exact min_le_left _ _
  have h2 : stepGradTerm F g L γ lam p q hp x₀ n ≤
      ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖ := by
    rw [stepGradTerm_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h3 : stepGradTerm F g L γ lam p q hp x₀ n ≤
      ‖g (sbgdMaxMassPos F g L γ lam p q hp x₀ n)‖ *
        ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖ := by
    rw [stepGradTerm_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem norm_grad_sq_le_two_mul_sub {L FStar : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hlower : ∀ y : E, FStar ≤ F y)
    (x : E) : ‖g x‖ ^ 2 ≤ 2 * L * (F x - FStar) := by
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - (1 / L) • g x)
  have hsub : x - (1 / L) • g x - x = (-(1 / L)) • g x := by rw [neg_smul]; abel
  rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (one_div_pos.2 hL)] at hquad
  have hmin : FStar ≤ F (x - (1 / L) • g x) := hlower _
  have hcomb : (-(1 / L)) * ‖g x‖ ^ 2 + L / 2 * ((1 / L) * ‖g x‖) ^ 2 =
      -(1 / (2 * L)) * ‖g x‖ ^ 2 := by
    field_simp [hL.ne']; ring
  have hdiv : (1 / (2 * L)) * ‖g x‖ ^ 2 ≤ F x - FStar := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * L)
  have hrew : (2 * L) * ((1 / (2 * L)) * ‖g x‖ ^ 2) = ‖g x‖ ^ 2 := by field_simp [hL.ne']
  linarith

private theorem step_coeff_ge_of_le {L γ lam r₀ r : ℝ} (hL : 0 < L) (hγ0 : 0 < γ)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hr₀ : 0 ≤ r₀) (hr₀_le : r₀ ≤ r) (hr1 : r ≤ 1) :
    (2 * γ / L) * (1 - lam) * (lam * r₀) ≤
      (2 * γ / L) * (1 - lam * r) * (lam * r) := by
  have h2gL : 0 ≤ 2 * γ / L := by positivity
  have h1lam : 0 ≤ 1 - lam := (sub_pos.2 hlam1).le
  have h1c : 1 - lam ≤ 1 - lam * r := by nlinarith
  have hc0 : 0 ≤ lam * r₀ := mul_nonneg hlam0.le hr₀
  have hc : lam * r₀ ≤ lam * r := mul_le_mul_of_nonneg_left hr₀_le hlam0.le
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul h1c hc hc0 (h1lam.trans h1c)) h2gL]

private theorem half_step_coeff_lt {L γ lam r : ℝ} (hL : 0 < L) (hγ0 : 0 < γ) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hr_half : 1 / 2 ≤ r) (hr1 : r ≤ 1) :
    (γ / L) * (1 - lam) * lam < (2 * γ / L) * (1 - lam * r) * (lam * r) := by
  have hgap : 0 < (1 - lam * r) * r - (1 - lam) * (1 / 2) := by
    have heq : (1 - lam * r) * r - (1 - lam) * (1 / 2) =
        (r - 1 / 2) * (1 - lam) + lam * r * (1 - r) := by ring
    rw [heq]
    rcases eq_or_lt_of_le hr1 with rfl | hlt
    · have : 0 < (1 - 1 / 2 : ℝ) * (1 - lam) := by nlinarith
      nlinarith
    · have h1 : 0 ≤ (r - 1 / 2) * (1 - lam) := mul_nonneg (by linarith) (sub_pos.2 hlam1).le
      have h2 : 0 < lam * r * (1 - r) := mul_pos (mul_pos hlam0 (by linarith)) (sub_pos.2 hlt)
      linarith
  have hmul := mul_lt_mul_of_pos_left hgap (by positivity : 0 < (2 * γ / L) * lam)
  have hL_eq : (2 * γ / L) * lam * ((1 - lam) * (1 / 2)) = (γ / L) * (1 - lam) * lam := by ring
  have hR_eq : (2 * γ / L) * lam * ((1 - lam * r) * r) =
      (2 * γ / L) * (1 - lam * r) * (lam * r) := by ring
  linarith

private theorem sbgdMinVal_one_step_decrease_aux {L γ lam FStar M : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlower : ∀ x : E, FStar ≤ F x) (x₀ : ι → E)
    (hM : fMax F x₀ (uniformMass ι)
      (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) - FStar ≤ M)
    (n : ℕ) :
    sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) ≤
        sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n -
          (1 / bandConstant L γ lam M) *
            (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 ∧
      (0 < stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n →
        sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) <
          sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n -
            (1 / bandConstant L γ lam M) *
              (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2) := by
  have hC_pos : 0 < bandConstant L γ lam M := bandConstant_pos hL hγ0 hlam0 hlam1
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam1
  let s := sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
  have hm : IsSimplexMass s.mass := isSimplexMass_sbgdRun F g L γ lam 1 1 zero_lt_one x₀ n
  have hm_nonneg : ∀ i : ι, 0 ≤ s.mass i := (isSimplexMass_iff.1 hm).1
  let hne := activeAgents_nonempty_of_isSimplexMass hm
  let iStar := chosenMinIdx F s hm
  let jMax := chosenMaxMassIdx s.mass
  let s' := sbgdStep F g L γ lam 1 1 s hm
  have hm' : IsSimplexMass s'.mass := isSimplexMass_sbgdStep F g L γ lam 1 1 zero_lt_one s hm
  have hm'_nonneg : ∀ i : ι, 0 ≤ s'.mass i := (isSimplexMass_iff.1 hm').1
  have hsucc_eq : sbgdRun F g L γ lam 1 1 zero_lt_one x₀ (n + 1) = s' :=
    sbgdRun_succ F g L γ lam 1 1 zero_lt_one x₀ n
  have hmin_pos : 0 < s.mass iStar := chosenMinIdx_mass_pos F s hm
  have hmax_pos : 0 < s.mass jMax := chosenMaxMassIdx_mass_pos hm
  have hiStar_next_pos : 0 < s'.mass iStar := by
    change 0 < (sbgdStep F g L γ lam 1 1 s hm).mass iStar
    rw [sbgdStep_mass]; exact massUpdate_min_pos F s.pos hm_nonneg hne hmin_pos 1
  let xMax := sbgdMaxMassPos F g L γ lam 1 1 zero_lt_one x₀ n
  let xMin := sbgdMinPos F g L γ lam 1 1 zero_lt_one x₀ n
  have hpos_i : s.pos iStar = xMin := (sbgdMinPos_def F g L γ lam 1 1 zero_lt_one x₀ n).symm
  have hpos_j : s.pos jMax = xMax := (sbgdMaxMassPos_def F g L γ lam 1 1 zero_lt_one x₀ n).symm
  obtain ⟨hgrad_max, hgrad_min, hgrad_prod⟩ := stepGradTerm_sq_le F g L γ lam 1 1 zero_lt_one x₀ n
  have hlin_bound : ∀ {x : E},
      (x = xMin ∨ x = xMax) →
      (1 / bandConstant L γ lam M) * (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 ≤
        (γ / (2 * L)) * (1 - lam) * lam * ‖g x‖ ^ 2 := by
    intro x hx
    rcases le_or_gt (γ * (1 - lam) * lam) (M * L) with hML | hML
    · have hinvC_lin : 1 / bandConstant L γ lam M ≤ (γ / (2 * L)) * (1 - lam) * lam := by
        have hpos : 0 < 2 * L / (γ * (1 - lam) * lam) := by positivity
        have h1 : 2 * L / (γ * (1 - lam) * lam) ≤
            2 * M * L ^ 2 / (γ ^ 2 * (1 - lam) ^ 2 * lam ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_right hML
            (by positivity : 0 ≤ 2 * L / (γ ^ 2 * (1 - lam) ^ 2 * lam ^ 2))
          have hL_eq : γ * (1 - lam) * lam * (2 * L / (γ ^ 2 * (1 - lam) ^ 2 * lam ^ 2)) =
              2 * L / (γ * (1 - lam) * lam) := by
            field_simp [hγ0.ne', h1lam.ne', hlam0.ne']
          have hR_eq : M * L * (2 * L / (γ ^ 2 * (1 - lam) ^ 2 * lam ^ 2)) =
              2 * M * L ^ 2 / (γ ^ 2 * (1 - lam) ^ 2 * lam ^ 2) := by ring
          linarith
        have hle : 2 * L / (γ * (1 - lam) * lam) ≤ bandConstant L γ lam M :=
          h1.trans (by rw [bandConstant_def]; exact le_max_right _ _)
        have hdiv := one_div_le_one_div_of_le hpos hle
        have hrew : 1 / (2 * L / (γ * (1 - lam) * lam)) = (γ / (2 * L)) * (1 - lam) * lam := by
          field_simp [hL.ne', hγ0.ne', h1lam.ne', hlam0.ne']
        linarith
      have hgx : (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 ≤ ‖g x‖ ^ 2 := by
        rcases hx with rfl | rfl <;> assumption
      exact mul_le_mul hinvC_lin hgx (sq_nonneg _) ((one_div_nonneg.2 hC_pos.le).trans hinvC_lin)
    · have hinvC_1 : 1 / bandConstant L γ lam M ≤ (γ / L) * (1 - lam) * lam := by
        have hpos : 0 < L / (γ * (1 - lam) * lam) := by positivity
        have hle : L / (γ * (1 - lam) * lam) ≤ bandConstant L γ lam M := by
          rw [bandConstant_def]; exact le_max_left _ _
        have hdiv := one_div_le_one_div_of_le hpos hle
        have hrew : 1 / (L / (γ * (1 - lam) * lam)) = (γ / L) * (1 - lam) * lam := by
          field_simp [hL.ne', hγ0.ne', h1lam.ne', hlam0.ne']
        linarith
      have hlam_quarter : (1 - lam) * lam ≤ 1 / 4 := by nlinarith [sq_nonneg (lam - 1 / 2)]
      have h2LM_half : 2 * L * M ≤ 1 / 2 := by nlinarith
      have hF_le : ∀ {z : E}, F z ≤ FStar + M → ‖g z‖ ^ 2 ≤ 1 / 2 := fun hz ↦
        (norm_grad_sq_le_two_mul_sub hsmooth hL hlower _).trans (by nlinarith)
      have hxMin_F : F xMin ≤ FStar + M := by
        have h1 : F xMin ≤ fMax F x₀ (uniformMass ι)
            (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) := by
          rw [← hpos_i]
          exact sbgdRun_apply_le_fMax_init hsmooth hL hγ0 hγ1 hlam0 hlam1 zero_lt_one zero_lt_one
            x₀ n hmin_pos
        linarith
      have hxMax_F : F xMax ≤ FStar + M := by
        have h1 : F xMax ≤ fMax F x₀ (uniformMass ι)
            (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) := by
          rw [← hpos_j]
          exact sbgdRun_apply_le_fMax_init hsmooth hL hγ0 hγ1 hlam0 hlam1 zero_lt_one zero_lt_one
            x₀ n hmax_pos
        linarith
      have hgx_half :
          (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 ≤ (1 / 2) * ‖g x‖ ^ 2 := by
        rcases hx with rfl | rfl
        · have h1 := hF_le hxMax_F
          have h2 : ‖g xMax‖ ^ 2 * ‖g xMin‖ ^ 2 ≤ (1 / 2) * ‖g xMin‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          have hmul : (‖g xMax‖ * ‖g xMin‖) ^ 2 = ‖g xMax‖ ^ 2 * ‖g xMin‖ ^ 2 := by ring
          linarith
        · have h1 := hF_le hxMin_F
          have h2 : ‖g xMax‖ ^ 2 * ‖g xMin‖ ^ 2 ≤ ‖g xMax‖ ^ 2 * (1 / 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          have hmul : (‖g xMax‖ * ‖g xMin‖) ^ 2 = ‖g xMax‖ ^ 2 * ‖g xMin‖ ^ 2 := by ring
          linarith
      have hmul :=
        mul_le_mul hinvC_1 hgx_half (sq_nonneg _) ((one_div_nonneg.2 hC_pos.le).trans hinvC_1)
      have heq : (γ / L) * (1 - lam) * lam * ((1 / 2) * ‖g x‖ ^ 2) =
          (γ / (2 * L)) * (1 - lam) * lam * ‖g x‖ ^ 2 := by ring
      linarith
  have hlin_min := hlin_bound (Or.inl rfl)
  have hlin_max := hlin_bound (Or.inr rfl)
  have h_half_case : 1 / 2 ≤ relMass s'.mass iStar →
      sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) ≤
          sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n -
            (1 / bandConstant L γ lam M) *
              (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 ∧
        (0 < stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n →
          sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) <
            sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n -
              (1 / bandConstant L γ lam M) *
                (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2) := by
    intro hhalf
    have hr1 : relMass s'.mass iStar ≤ 1 := relMass_le_one hm' iStar
    have hdesc : F (s'.pos iStar) ≤
        F (s.pos iStar) -
          (2 * γ / L) * (1 - lam * stepModulation 1 (relMass s'.mass iStar)) *
            (lam * stepModulation 1 (relMass s'.mass iStar)) * ‖g (s.pos iStar)‖ ^ 2 :=
      sbgdStep_agent_descent hsmooth hL hγ0 hγ1 hlam0 hlam1 zero_lt_one zero_lt_one s hm iStar
    rw [stepModulation_one, hpos_i, ← sbgdMinVal_def F g L γ lam 1 1 zero_lt_one x₀ n] at hdesc
    have hcoeff_lt := half_step_coeff_lt hL hγ0 hlam0 hlam1 hhalf hr1
    have hnext_le : sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) ≤ F (s'.pos iStar) := by
      have hle := sbgdMinVal_le_apply F g L γ lam 1 1 zero_lt_one x₀ (n + 1)
        (by rw [hsucc_eq]; exact hiStar_next_pos)
      rwa [hsucc_eq] at hle
    have hhalf_lt : (γ / (2 * L)) * (1 - lam) * lam <
        (2 * γ / L) * (1 - lam * relMass s'.mass iStar) * (lam * relMass s'.mass iStar) := by
      have hpos : 0 < (γ / (2 * L)) * (1 - lam) * lam := by positivity
      have hdbl : (γ / L) * (1 - lam) * lam = 2 * ((γ / (2 * L)) * (1 - lam) * lam) := by ring
      linarith
    refine ⟨?_, fun hpos ↦ ?_⟩
    · have hmul := mul_le_mul_of_nonneg_right hhalf_lt.le (sq_nonneg ‖g xMin‖)
      linarith
    · have hg_pos : 0 < ‖g xMin‖ ^ 2 := by
        have h1 : stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n ≤ ‖g xMin‖ := by
          rw [stepGradTerm_def]; exact (min_le_right _ _).trans (min_le_left _ _)
        exact sq_pos_of_pos (hpos.trans_le h1)
      have hmul := mul_lt_mul_of_pos_right hhalf_lt hg_pos
      linarith
  by_cases hcase1 : maxMass s'.mass ≤ s'.mass iStar
  · exact h_half_case (by rw [relMass_eq_one_of_eq_maxMass hm'
      (le_antisymm (le_maxMass s'.mass iStar) hcase1)]; linarith)
  · push Not at hcase1
    have hmax_le : maxMass s'.mass ≤ maxMass s.mass := by
      obtain ⟨k, hk⟩ := exists_eq_maxMass s'.mass
      have hk_ne : k ≠ iStar := fun hki ↦ by subst hki; linarith
      have hk_le : s'.mass k ≤ s.mass k := by
        change (sbgdStep F g L γ lam 1 1 s hm).mass k ≤ s.mass k
        rw [sbgdStep_mass]; exact massUpdate_le_of_ne F s.pos hm_nonneg hne 1 hk_ne
      rw [← hk]; exact hk_le.trans (le_maxMass s.mass k)
    have hj_ne : jMax ≠ iStar := by
      intro heq
      have hi_ge : s.mass iStar ≤ s'.mass iStar := by
        change s.mass iStar ≤ (sbgdStep F g L γ lam 1 1 s hm).mass iStar
        rw [sbgdStep_mass, massUpdate_self]
        have hsum0 : 0 ≤ ∑ j ∈ Finset.univ.erase iStar,
            if 0 < s.mass j then commKernel 1 (relHeight F s.pos s.mass hne j) * s.mass j
            else 0 := Finset.sum_nonneg fun j _ ↦ by
          split_ifs with hj0
          · exact mul_nonneg (commKernel_nonneg (relHeight_nonneg F s.pos s.mass hne hj0))
              (hm_nonneg j)
          · exact le_rfl
        linarith
      have hmax_eq : s.mass iStar = maxMass s.mass := by
        rw [← heq]; exact chosenMaxMassIdx_eq_maxMass s.mass
      linarith
    let ηj := relHeight F s.pos s.mass hne jMax
    have hm_jMax : s.mass jMax = maxMass s.mass := chosenMaxMassIdx_eq_maxMass s.mass
    have hm'_j : s'.mass jMax = (1 - ηj) * maxMass s.mass := by
      change (sbgdStep F g L γ lam 1 1 s hm).mass jMax = _
      rw [sbgdStep_mass, massUpdate_ne_of_pos F s.pos s.mass hne 1 hj_ne hmax_pos,
        commKernel_one, hm_jMax]
      ring
    have hm'_i : ηj * maxMass s.mass < s'.mass iStar := by
      change ηj * maxMass s.mass < (sbgdStep F g L γ lam 1 1 s hm).mass iStar
      rw [sbgdStep_mass, massUpdate_self]
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ if 0 < s.mass j then
          commKernel 1 (relHeight F s.pos s.mass hne j) * s.mass j else 0)
        (fun j _ ↦ by
          split_ifs with hj0
          · exact mul_nonneg (commKernel_nonneg (relHeight_nonneg F s.pos s.mass hne hj0))
              (hm_nonneg j)
          · exact le_rfl) (Finset.mem_erase.2 ⟨hj_ne, Finset.mem_univ jMax⟩)
      rw [ite_eq_left_iff.2 fun h ↦ (h hmax_pos).elim, commKernel_one, hm_jMax] at hsingle
      linarith
    have hmax_s_pos : 0 < maxMass s.mass := maxMass_pos_of_isSimplexMass hm
    have hmax_s'_pos : 0 < maxMass s'.mass := maxMass_pos_of_isSimplexMass hm'
    have hηj_lt_one : ηj < 1 := by
      by_contra hge; push Not at hge
      linarith [mul_le_mul_of_nonneg_right hge hmax_s_pos.le]
    have hm'_j_pos : 0 < s'.mass jMax := by
      rw [hm'_j]; exact mul_pos (sub_pos.2 hηj_lt_one) hmax_s_pos
    have hrm_j_ge : 1 - ηj ≤ relMass s'.mass jMax := by
      rw [relMass_def, hm'_j]
      have hdiv := div_le_div_of_nonneg_left (mul_nonneg (sub_pos.2 hηj_lt_one).le hmax_s_pos.le)
        hmax_s'_pos hmax_le
      rwa [mul_div_cancel_right₀ _ hmax_s_pos.ne'] at hdiv
    have hrm_i_gt : ηj < relMass s'.mass iStar := by
      rw [relMass_def]
      have h1 : ηj = (ηj * maxMass s.mass) / maxMass s.mass :=
        (mul_div_cancel_right₀ ηj hmax_s_pos.ne').symm
      have h2 := div_lt_div_of_pos_right hm'_i hmax_s_pos
      have h3 := div_le_div_of_nonneg_left (hm'_nonneg iStar) hmax_s'_pos hmax_le
      linarith
    rcases le_or_gt ηj (1 / 2) with hη_le | hη_gt
    · rcases le_or_gt (F xMax - F xMin) ((γ / (2 * L)) * (1 - lam) * lam * ‖g xMax‖ ^ 2) with
        hgap_le | hgap_gt
      · have hrm_j_half : 1 / 2 ≤ relMass s'.mass jMax := by linarith
        have hr1 : relMass s'.mass jMax ≤ 1 := relMass_le_one hm' jMax
        have hdesc : F (s'.pos jMax) ≤
            F (s.pos jMax) -
              (2 * γ / L) * (1 - lam * stepModulation 1 (relMass s'.mass jMax)) *
                (lam * stepModulation 1 (relMass s'.mass jMax)) * ‖g (s.pos jMax)‖ ^ 2 :=
          sbgdStep_agent_descent hsmooth hL hγ0 hγ1 hlam0 hlam1 zero_lt_one zero_lt_one s hm jMax
        rw [stepModulation_one, hpos_j] at hdesc
        have hcoeff_j_lt := half_step_coeff_lt hL hγ0 hlam0 hlam1 hrm_j_half hr1
        have hnext_le : sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) ≤ F (s'.pos jMax) := by
          have hle := sbgdMinVal_le_apply F g L γ lam 1 1 zero_lt_one x₀ (n + 1)
            (by rw [hsucc_eq]; exact hm'_j_pos)
          rwa [hsucc_eq] at hle
        have hsplit : (γ / L) * (1 - lam) * lam * ‖g xMax‖ ^ 2 =
            (γ / (2 * L)) * (1 - lam) * lam * ‖g xMax‖ ^ 2 +
              (γ / (2 * L)) * (1 - lam) * lam * ‖g xMax‖ ^ 2 := by ring
        have hval_min := sbgdMinVal_def F g L γ lam 1 1 zero_lt_one x₀ n
        refine ⟨?_, fun hpos ↦ ?_⟩
        · have hmul := mul_le_mul_of_nonneg_right hcoeff_j_lt.le (sq_nonneg ‖g xMax‖)
          linarith
        · have hg_pos : 0 < ‖g xMax‖ ^ 2 := by
            have h1 : stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n ≤ ‖g xMax‖ := by
              rw [stepGradTerm_def]; exact min_le_left _ _
            exact sq_pos_of_pos (hpos.trans_le h1)
          have hmul := mul_lt_mul_of_pos_right hcoeff_j_lt hg_pos
          linarith
      · have hthr_nonneg : 0 ≤ (γ / (2 * L)) * (1 - lam) * lam * ‖g xMax‖ ^ 2 := by positivity
        have hgap_pos : 0 < F xMax - F xMin := hthr_nonneg.trans_lt hgap_gt
        have hfMin_eq : fMin F s.pos s.mass hne = F xMin := by
          rw [← hpos_i]; exact (apply_chosenMinIdx_eq_fMin F s hm).symm
        have hfMax_ge : F xMax ≤ fMax F s.pos s.mass hne := by
          rw [← hpos_j]; exact apply_le_fMax F s.pos s.mass hne hmax_pos
        have hspread_pos : 0 < fMax F s.pos s.mass hne - fMin F s.pos s.mass hne := by linarith
        have hspread_le_M : fMax F s.pos s.mass hne - fMin F s.pos s.mass hne ≤ M :=
          (sbgdRun_fMax_sub_fMin_le hsmooth hL hγ0 hγ1 hlam0 hlam1 zero_lt_one zero_lt_one
            hlower x₀ n).trans hM
        have hM_pos : 0 < M := hspread_pos.trans_le hspread_le_M
        have hη_ge_divM : (F xMax - F xMin) / M ≤ ηj := by
          have hη_eq : ηj =
              (F xMax - F xMin) / (fMax F s.pos s.mass hne - fMin F s.pos s.mass hne) := by
            change relHeight F s.pos s.mass hne jMax = _
            rw [relHeight_def,
              ite_eq_right_iff.2 fun heq ↦ (sub_ne_zero.1 hspread_pos.ne' heq).elim,
              hpos_j, hfMin_eq]
          rw [hη_eq]; exact div_le_div_of_nonneg_left hgap_pos.le hspread_pos hspread_le_M
        have hrm_i_ge : (γ / (2 * M * L)) * (1 - lam) * lam * ‖g xMax‖ ^ 2 ≤
            relMass s'.mass iStar := by
          have hdiv_le := div_le_div_of_nonneg_right hgap_gt.le hM_pos.le
          have hrew : ((γ / (2 * L)) * (1 - lam) * lam * ‖g xMax‖ ^ 2) / M =
              (γ / (2 * M * L)) * (1 - lam) * lam * ‖g xMax‖ ^ 2 := by
            field_simp [hL.ne', hM_pos.ne']
          linarith
        have hinvC_quad :
            1 / bandConstant L γ lam M ≤ (γ ^ 2 / (2 * M * L ^ 2)) * (1 - lam) ^ 2 * lam ^ 2 := by
          have hpos : 0 < 2 * M * L ^ 2 / (γ ^ 2 * (1 - lam) ^ 2 * lam ^ 2) := by positivity
          have hle : 2 * M * L ^ 2 / (γ ^ 2 * (1 - lam) ^ 2 * lam ^ 2) ≤
              bandConstant L γ lam M := by rw [bandConstant_def]; exact le_max_right _ _
          have hdiv := one_div_le_one_div_of_le hpos hle
          have hrew : 1 / (2 * M * L ^ 2 / (γ ^ 2 * (1 - lam) ^ 2 * lam ^ 2)) =
              (γ ^ 2 / (2 * M * L ^ 2)) * (1 - lam) ^ 2 * lam ^ 2 := by
            field_simp [hL.ne', hγ0.ne', h1lam.ne', hlam0.ne', hM_pos.ne']
          linarith
        have hdesc : F (s'.pos iStar) ≤
            F (s.pos iStar) -
              (2 * γ / L) * (1 - lam * stepModulation 1 (relMass s'.mass iStar)) *
                (lam * stepModulation 1 (relMass s'.mass iStar)) * ‖g (s.pos iStar)‖ ^ 2 :=
          sbgdStep_agent_descent hsmooth hL hγ0 hγ1 hlam0 hlam1 zero_lt_one zero_lt_one s hm iStar
        rw [stepModulation_one, hpos_i] at hdesc
        have hmid := step_coeff_ge_of_le hL hγ0 hlam0 hlam1 (by positivity) hrm_i_ge
          (relMass_le_one hm' iStar)
        have heq_quad : (2 * γ / L) * (1 - lam) *
            (lam * ((γ / (2 * M * L)) * (1 - lam) * lam * ‖g xMax‖ ^ 2)) =
            (γ ^ 2 / (M * L ^ 2)) * (1 - lam) ^ 2 * lam ^ 2 * ‖g xMax‖ ^ 2 := by
          field_simp [hL.ne', hM_pos.ne']
        have hhalf_eq : (γ ^ 2 / (2 * M * L ^ 2)) * (1 - lam) ^ 2 * lam ^ 2 * ‖g xMax‖ ^ 2 =
            (1 / 2) * ((γ ^ 2 / (M * L ^ 2)) * (1 - lam) ^ 2 * lam ^ 2 * ‖g xMax‖ ^ 2) := by ring
        have hnext_le : sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) ≤ F (s'.pos iStar) := by
          have hle := sbgdMinVal_le_apply F g L γ lam 1 1 zero_lt_one x₀ (n + 1)
            (by rw [hsucc_eq]; exact hiStar_next_pos)
          rwa [hsucc_eq] at hle
        have hval_min := sbgdMinVal_def F g L γ lam 1 1 zero_lt_one x₀ n
        have hprod_term_le := mul_le_mul_of_nonneg_left
          (show (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 ≤ (‖g xMax‖ * ‖g xMin‖) ^ 2 from
            hgrad_prod) (one_div_nonneg.2 hC_pos.le)
        have hsq : (1 / bandConstant L γ lam M) * (‖g xMax‖ * ‖g xMin‖) ^ 2 =
            ((1 / bandConstant L γ lam M) * ‖g xMax‖ ^ 2) * ‖g xMin‖ ^ 2 := by ring
        have hhalf_le : (γ ^ 2 / (2 * M * L ^ 2)) * (1 - lam) ^ 2 * lam ^ 2 * ‖g xMax‖ ^ 2 ≤
            (γ ^ 2 / (M * L ^ 2)) * (1 - lam) ^ 2 * lam ^ 2 * ‖g xMax‖ ^ 2 := by
          have hpos : 0 ≤ (γ ^ 2 / (M * L ^ 2)) * (1 - lam) ^ 2 * lam ^ 2 * ‖g xMax‖ ^ 2 := by
            positivity
          linarith
        have h1 : (1 / bandConstant L γ lam M) * ‖g xMax‖ ^ 2 ≤
            (2 * γ / L) * (1 - lam * relMass s'.mass iStar) * (lam * relMass s'.mass iStar) :=
          (mul_le_mul_of_nonneg_right hinvC_quad (sq_nonneg _)).trans (hhalf_le.trans (by linarith))
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖g xMin‖)
        refine ⟨by linarith, fun hpos ↦ ?_⟩
        have hgMax_pos : 0 < ‖g xMax‖ ^ 2 := sq_pos_of_pos (hpos.trans_le
          (by rw [stepGradTerm_def]; exact min_le_left _ _))
        have hgMin_pos : 0 < ‖g xMin‖ ^ 2 := sq_pos_of_pos (hpos.trans_le
          (by rw [stepGradTerm_def]; exact (min_le_right _ _).trans (min_le_left _ _)))
        have hhalf_lt : (γ ^ 2 / (2 * M * L ^ 2)) * (1 - lam) ^ 2 * lam ^ 2 * ‖g xMax‖ ^ 2 <
            (γ ^ 2 / (M * L ^ 2)) * (1 - lam) ^ 2 * lam ^ 2 * ‖g xMax‖ ^ 2 := by
          have hpos2 : 0 < (γ ^ 2 / (M * L ^ 2)) * (1 - lam) ^ 2 * lam ^ 2 * ‖g xMax‖ ^ 2 := by
            positivity
          linarith
        have h1_lt : (1 / bandConstant L γ lam M) * ‖g xMax‖ ^ 2 <
            (2 * γ / L) * (1 - lam * relMass s'.mass iStar) * (lam * relMass s'.mass iStar) :=
          (mul_le_mul_of_nonneg_right hinvC_quad hgMax_pos.le).trans_lt
            (hhalf_lt.trans_le (by linarith))
        have h2_lt := mul_lt_mul_of_pos_right h1_lt hgMin_pos
        linarith
    · exact h_half_case (by linarith)

/-- **One-step decrease for `SBGD_{1,1}` (`\eqref{eg:5.2.4}`–`\eqref{eg:5.2.6}`):**
at every iteration `n`,
`F(X_-^{n+1}) ≤ F(X_-^n) - (1 / bandConstant L γ lam M) * (stepGradTerm ... n)^2`. -/
theorem sbgdMinVal_one_step_decrease {L γ lam FStar M : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlower : ∀ x : E, FStar ≤ F x) (x₀ : ι → E)
    (hM : fMax F x₀ (uniformMass ι)
      (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) - FStar ≤ M)
    (n : ℕ) :
    sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) ≤
      sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n -
        (1 / bandConstant L γ lam M) *
          (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 :=
  (sbgdMinVal_one_step_decrease_aux hsmooth hL hγ0 hγ1 hlam0 hlam1 hlower x₀ hM n).1

/-- Partial-sum bound for `SBGD_{1,1}`: for every `N : ℕ`,
`∑ n ∈ range N, (stepGradTerm ... n)^2 ≤ bandConstant L γ lam M * (F(X_-^0) - FStar)`. -/
theorem sbgd_sum_range_min_grad_sq_le {L γ lam FStar M : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlower : ∀ x : E, FStar ≤ F x) (x₀ : ι → E)
    (hM : fMax F x₀ (uniformMass ι)
      (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) - FStar ≤ M)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 ≤
      bandConstant L γ lam M * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ 0 - FStar) := by
  have hC_pos : 0 < bandConstant L γ lam M := bandConstant_pos hL hγ0 hlam0 hlam1
  have hstep : ∀ n : ℕ, (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 ≤
      bandConstant L γ lam M * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n -
        sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1)) := by
    intro n
    have hdec := sbgdMinVal_one_step_decrease hsmooth hL hγ0 hγ1 hlam0 hlam1 hlower x₀ hM n
    have hsub : (1 / bandConstant L γ lam M) *
        (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 ≤
        sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n -
          sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hC_pos.le
    have hrew : bandConstant L γ lam M *
        ((1 / bandConstant L γ lam M) * (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2) =
        (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 := by field_simp [hC_pos.ne']
    linarith
  calc
    ∑ n ∈ Finset.range N, (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2
        ≤ ∑ n ∈ Finset.range N,
            bandConstant L γ lam M * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n -
              sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1)) :=
      Finset.sum_le_sum fun n _ ↦ hstep n
    _ = bandConstant L γ lam M * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ 0 -
          sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ N) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ bandConstant L γ lam M * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ 0 - FStar) := by
      have hN : FStar ≤ sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ N := hlower _
      exact mul_le_mul_of_nonneg_left (by linarith) hC_pos.le

/-- **Proposition 5.2, summability:** the series
`∑_{n=0}^∞ min { ‖∇F(X_+^n)‖, ‖∇F(X_-^n)‖, ‖∇F(X_+^n)‖ * ‖∇F(X_-^n)‖ }^2` converges. -/
theorem sbgd_gradient_series_summable {L γ lam FStar M : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlower : ∀ x : E, FStar ≤ F x) (x₀ : ι → E)
    (hM : fMax F x₀ (uniformMass ι)
      (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) - FStar ≤ M) :
    Summable (fun n : ℕ ↦ (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (sbgd_sum_range_min_grad_sq_le hsmooth hL hγ0 hγ1 hlam0 hlam1 hlower x₀ hM)

/-- **Proposition 5.2 (`\label{prop}`, `\eqref{eg:5.2.2}`), non-strict bound:**
`∑' n, (stepGradTerm ... n)^2 ≤ bandConstant L γ lam M * (F(X_-^0) - FStar)`. -/
theorem sbgd_tsum_min_grad_sq_le {L γ lam FStar M : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlower : ∀ x : E, FStar ≤ F x) (x₀ : ι → E)
    (hM : fMax F x₀ (uniformMass ι)
      (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) - FStar ≤ M) :
    ∑' n : ℕ, (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 ≤
      bandConstant L γ lam M * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ 0 - FStar) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (sbgd_sum_range_min_grad_sq_le hsmooth hL hγ0 hγ1 hlam0 hlam1 hlower x₀ hM)

/-- **Proposition 5.2 (`\label{prop}`, `\eqref{eg:5.2.2}`), strict bound:**
whenever at least one iteration has a strictly positive gradient term `stepGradTerm ... n₀ > 0`,
`∑' n, (stepGradTerm ... n)^2 < bandConstant L γ lam M * (F(X_-^0) - FStar)`. -/
theorem sbgd_tsum_min_grad_sq_lt {L γ lam FStar M : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlower : ∀ x : E, FStar ≤ F x) (x₀ : ι → E)
    (hM : fMax F x₀ (uniformMass ι)
      (activeAgents_nonempty_of_isSimplexMass isSimplexMass_uniformMass) - FStar ≤ M)
    (hnonzero : ∃ n₀ : ℕ, 0 < stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n₀) :
    ∑' n : ℕ, (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2 <
      bandConstant L γ lam M * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ 0 - FStar) := by
  obtain ⟨n₀, hn₀⟩ := hnonzero
  have hC_pos : 0 < bandConstant L γ lam M := bandConstant_pos hL hγ0 hlam0 hlam1
  let f : ℕ → ℝ := fun n ↦ (stepGradTerm F g L γ lam 1 1 zero_lt_one x₀ n) ^ 2
  let d : ℕ → ℝ := fun n ↦ bandConstant L γ lam M *
    (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n -
      sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1))
  have hle_step : ∀ n : ℕ, f n ≤ d n := fun n ↦ by
    have hdec := (sbgdMinVal_one_step_decrease_aux hsmooth hL hγ0 hγ1 hlam0 hlam1 hlower x₀ hM n).1
    have hsub : (1 / bandConstant L γ lam M) * f n ≤ sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n -
        sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n + 1) := by dsimp [f]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hC_pos.le
    have hrew : bandConstant L γ lam M * ((1 / bandConstant L γ lam M) * f n) = f n := by
      field_simp [hC_pos.ne']
    dsimp [d]; linarith
  have hlt_n₀ : f n₀ < d n₀ := by
    have hdec := (sbgdMinVal_one_step_decrease_aux hsmooth hL hγ0 hγ1 hlam0 hlam1 hlower x₀ hM n₀).2
      hn₀
    have hsub : (1 / bandConstant L γ lam M) * f n₀ <
        sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ n₀ -
          sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ (n₀ + 1) := by dsimp [f]; linarith
    have hmul := mul_lt_mul_of_pos_left hsub hC_pos
    have hrew : bandConstant L γ lam M * ((1 / bandConstant L γ lam M) * f n₀) = f n₀ := by
      field_simp [hC_pos.ne']
    dsimp [d]; linarith
  let δ := d n₀ - f n₀
  have hδ_pos : 0 < δ := sub_pos.2 hlt_n₀
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, f n ≤
      bandConstant L γ lam M * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ 0 - FStar) - δ := by
    intro N
    have hsum_ge : ∑ n ∈ Finset.range (max N (n₀ + 1)), f n ≥ ∑ n ∈ Finset.range N, f n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
        (fun _ _ _ ↦ sq_nonneg _)
    let M₁ := max N (n₀ + 1)
    have hn₀_mem : n₀ ∈ Finset.range M₁ :=
      Finset.mem_range.2 ((Nat.lt_succ_self n₀).trans_le (le_max_right _ _))
    have hsplit_f : ∑ n ∈ Finset.range M₁, f n =
        f n₀ + ∑ n ∈ (Finset.range M₁).erase n₀, f n :=
      (Finset.add_sum_erase (Finset.range M₁) f hn₀_mem).symm
    have hsplit_d : ∑ n ∈ Finset.range M₁, d n =
        d n₀ + ∑ n ∈ (Finset.range M₁).erase n₀, d n :=
      (Finset.add_sum_erase (Finset.range M₁) d hn₀_mem).symm
    have hrest : ∑ n ∈ (Finset.range M₁).erase n₀, f n ≤
        ∑ n ∈ (Finset.range M₁).erase n₀, d n := Finset.sum_le_sum fun k _ ↦ hle_step k
    have htele : ∑ n ∈ Finset.range M₁, d n = bandConstant L γ lam M *
        (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ 0 -
          sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ M₁) := by
      dsimp [d]; rw [← Finset.mul_sum, Finset.sum_range_sub']
    have hF_M₁ : FStar ≤ sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ M₁ := hlower _
    have hM₁_bd : bandConstant L γ lam M * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ 0 -
          sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ M₁) ≤
        bandConstant L γ lam M * (sbgdMinVal F g L γ lam 1 1 zero_lt_one x₀ 0 - FStar) :=
      mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
    linarith
  exact (Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hbound).trans_lt (by linarith)

end Proposition52

section Theorem53

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- **Active-set and mass stabilization:** because the active-agent count is a non-increasing
sequence of positive integers and strictly drops whenever `fMin < fMax`, there exists a threshold
iteration `N₀ : ℕ` beyond which all active agents share the same objective value and the mass
distribution `(sbgdRun ... n).mass` remains constant. -/
theorem exists_stabilized_activeAgents (F : E → ℝ) (g : E → E) (L γ lam p q : ℝ) (hp : 0 < p)
    (x₀ : ι → E) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      activeAgents (sbgdRun F g L γ lam p q hp x₀ n).mass =
        activeAgents (sbgdRun F g L γ lam p q hp x₀ N₀).mass ∧
      (sbgdRun F g L γ lam p q hp x₀ n).mass =
        (sbgdRun F g L γ lam p q hp x₀ N₀).mass := by
  let c : ℕ → ℕ := fun n ↦ (activeAgents (sbgdRun F g L γ lam p q hp x₀ n).mass).card
  have hc_anti : Antitone c := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [c]
    let s := sbgdRun F g L γ lam p q hp x₀ n
    have hm : IsSimplexMass s.mass := isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n
    rw [sbgdRun_succ, sbgdStep_mass]
    exact card_activeAgents_massUpdate_le F s.pos s.mass
      (activeAgents_nonempty_of_isSimplexMass hm) p
      (chosenMinIdx F s hm) (chosenMinIdx_mass_pos F s hm)
  obtain ⟨N₀, hN₀⟩ := Nat.sInf_mem (⟨c 0, 0, rfl⟩ : (Set.range c).Nonempty)
  have hc_const : ∀ n : ℕ, N₀ ≤ n → c n = c N₀ := fun n hn ↦
    le_antisymm (hc_anti hn) (hN₀ ▸ Nat.sInf_le ⟨n, rfl⟩)
  have hmass_step : ∀ n : ℕ, N₀ ≤ n →
      (sbgdRun F g L γ lam p q hp x₀ (n + 1)).mass =
        (sbgdRun F g L γ lam p q hp x₀ n).mass := by
    intro n hn
    let s := sbgdRun F g L γ lam p q hp x₀ n
    have hm : IsSimplexMass s.mass := isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n
    have hm_nonneg : ∀ j : ι, 0 ≤ s.mass j := (isSimplexMass_iff.1 hm).1
    let hne := activeAgents_nonempty_of_isSimplexMass hm
    let iStar := chosenMinIdx F s hm
    have hf_eq : fMin F s.pos s.mass hne = fMax F s.pos s.mass hne := by
      by_contra hne_f
      have hlt := lt_of_le_of_ne (fMin_le_fMax F s.pos s.mass hne) hne_f
      obtain ⟨iMax, hiMax_pos, hiMax_eq⟩ := exists_active_eq_fMax F s.pos s.mass hne
      have hiMax_ne : iMax ≠ iStar := fun heq ↦ by
        have hmin_eq := apply_chosenMinIdx_eq_fMin F s hm
        change F (s.pos iStar) = fMin F s.pos s.mass hne at hmin_eq
        rw [← heq] at hmin_eq; linarith
      have hcard_lt : c (n + 1) < c n := by
        dsimp only [c]; rw [sbgdRun_succ, sbgdStep_mass]
        exact card_activeAgents_massUpdate_lt F s.pos s.mass hne hlt p iStar
          (chosenMinIdx_mass_pos F s hm) hiMax_pos hiMax_ne hiMax_eq
      have h1 := hc_const n hn; have h2 := hc_const (n + 1) (Nat.le_succ_of_le hn); omega
    have hrel_zero : ∀ j : ι, 0 < s.mass j → relHeight F s.pos s.mass hne j = 0 := fun j _ ↦ by
      rw [relHeight_def, ite_eq_left_iff.2 fun h ↦ (h hf_eq.symm).elim]
    ext idx
    rw [sbgdRun_succ, sbgdStep_mass]
    by_cases his : idx = iStar
    · rw [his, massUpdate_self]
      have hsum_zero : ∑ j ∈ Finset.univ.erase iStar,
          (if 0 < s.mass j then commKernel p (relHeight F s.pos s.mass hne j) * s.mass j
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hj0
        · rw [hrel_zero j hj0, commKernel_at_zero hp, zero_mul]
        · rfl
      rw [hsum_zero, add_zero]
    · by_cases hipos : 0 < s.mass idx
      · rw [massUpdate_ne_of_pos F s.pos s.mass hne p his hipos, hrel_zero idx hipos,
          commKernel_at_zero hp, zero_mul, sub_zero]
      · have hnonpos : s.mass idx ≤ 0 := not_lt.1 hipos
        rw [massUpdate_ne_of_nonpos F s.pos s.mass hne p his hnonpos,
          le_antisymm hnonpos (hm_nonneg idx)]
  have hmass_add : ∀ k : ℕ,
      (sbgdRun F g L γ lam p q hp x₀ (N₀ + k)).mass =
        (sbgdRun F g L γ lam p q hp x₀ N₀).mass := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc, hmass_step (N₀ + k) (Nat.le_add_right N₀ k), ih]
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨by rw [hmass_add k], hmass_add k⟩

/-- **Minimizer gradient convergence:** when `F` is `L`-smooth and bounded below along the
minimizer trajectory, `‖∇F(X_-^n)‖ → 0` as `n → ∞` for every `p > 0, q > 0`. -/
theorem tendsto_norm_grad_sbgdMinPos {L γ lam p q FStar : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 0 < p) (hq : 0 < q) (x₀ : ι → E)
    (hlower : ∀ n : ℕ, FStar ≤ sbgdMinVal F g L γ lam p q hp x₀ n) :
    Tendsto (fun n : ℕ ↦ ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖) atTop (nhds 0) := by
  obtain ⟨N₀, hstab⟩ := exists_stabilized_activeAgents F g L γ lam p q hp x₀
  let m₀ := (sbgdRun F g L γ lam p q hp x₀ N₀).mass
  have hm₀ : IsSimplexMass m₀ := isSimplexMass_sbgdRun F g L γ lam p q hp x₀ N₀
  let hne₀ := activeAgents_nonempty_of_isSimplexMass hm₀
  let mMin : ℝ := (activeAgents m₀).inf' hne₀ m₀
  have hmMin_pos : 0 < mMin := (Finset.lt_inf'_iff hne₀).2 fun _ hi ↦ mem_activeAgents.1 hi
  have hmax_m₀_pos : 0 < maxMass m₀ := maxMass_pos_of_isSimplexMass hm₀
  have hmax_m₀_le : maxMass m₀ ≤ 1 := maxMass_le_one_of_isSimplexMass hm₀
  have hrel_ge : ∀ i : ι, 0 < m₀ i → mMin ≤ relMass m₀ i := fun i hi ↦ by
    rw [relMass_def]
    calc
      mMin = mMin / 1 := (div_one mMin).symm
      _ ≤ mMin / maxMass m₀ := div_le_div_of_nonneg_left hmMin_pos.le hmax_m₀_pos hmax_m₀_le
      _ ≤ m₀ i / maxMass m₀ :=
        div_le_div_of_nonneg_right (Finset.inf'_le m₀ (mem_activeAgents.2 hi)) hmax_m₀_pos.le
  let cMin : ℝ := (2 * γ / L) * (1 - lam) * (lam * stepModulation q mMin)
  have hpsi_mMin_pos : 0 < stepModulation q mMin := stepModulation_pos hmMin_pos
  have hcMin_pos : 0 < cMin := by have h1lam : 0 < 1 - lam := sub_pos.2 hlam1; positivity
  have hdesc_after : ∀ n : ℕ, N₀ ≤ n →
      ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖ ^ 2 ≤
        (1 / cMin) * (sbgdMinVal F g L γ lam p q hp x₀ n -
          sbgdMinVal F g L γ lam p q hp x₀ (n + 1)) := by
    intro n hn
    let s := sbgdRun F g L γ lam p q hp x₀ n
    have hm : IsSimplexMass s.mass := isSimplexMass_sbgdRun F g L γ lam p q hp x₀ n
    let iStar := chosenMinIdx F s hm
    let s' := sbgdStep F g L γ lam p q s hm
    have hm' : IsSimplexMass s'.mass := isSimplexMass_sbgdStep F g L γ lam p q hp s hm
    have hsucc_eq : sbgdRun F g L γ lam p q hp x₀ (n + 1) = s' :=
      sbgdRun_succ F g L γ lam p q hp x₀ n
    have hm_n_eq : s.mass = m₀ := (hstab n hn).2
    have hm'_eq : s'.mass = m₀ := by
      have h := (hstab (n + 1) (Nat.le_succ_of_le hn)).2; rwa [hsucc_eq] at h
    have hiStar_pos : 0 < m₀ iStar := by rw [← hm_n_eq]; exact chosenMinIdx_mass_pos F s hm
    have hiStar_next_pos : 0 < s'.mass iStar := by rw [hm'_eq]; exact hiStar_pos
    have hrm_ge_mMin : mMin ≤ relMass s'.mass iStar := by
      rw [hm'_eq]; exact hrel_ge iStar hiStar_pos
    have hpsi_ge : stepModulation q mMin ≤ stepModulation q (relMass s'.mass iStar) := by
      rw [stepModulation_def, stepModulation_def]
      exact Real.rpow_le_rpow hmMin_pos.le hrm_ge_mMin hq.le
    have hpsi_le : stepModulation q (relMass s'.mass iStar) ≤ 1 :=
      stepModulation_le_one hq.le (relMass_nonneg hm' iStar) (relMass_le_one hm' iStar)
    have hdesc : F (s'.pos iStar) ≤
        F (s.pos iStar) -
          (2 * γ / L) * (1 - lam * stepModulation q (relMass s'.mass iStar)) *
            (lam * stepModulation q (relMass s'.mass iStar)) * ‖g (s.pos iStar)‖ ^ 2 :=
      sbgdStep_agent_descent hsmooth hL hγ0 hγ1 hlam0 hlam1 hp hq s hm iStar
    have hcoeff : cMin ≤
        (2 * γ / L) * (1 - lam * stepModulation q (relMass s'.mass iStar)) *
          (lam * stepModulation q (relMass s'.mass iStar)) :=
      step_coeff_ge_of_le hL hγ0 hlam0 hlam1 hpsi_mMin_pos.le hpsi_ge hpsi_le
    have hnext_le : sbgdMinVal F g L γ lam p q hp x₀ (n + 1) ≤ F (s'.pos iStar) := by
      have hle := sbgdMinVal_le_apply F g L γ lam p q hp x₀ (n + 1)
        (by rw [hsucc_eq]; exact hiStar_next_pos)
      rwa [hsucc_eq] at hle
    have hpos_i : s.pos iStar = sbgdMinPos F g L γ lam p q hp x₀ n :=
      (sbgdMinPos_def F g L γ lam p q hp x₀ n).symm
    rw [hpos_i, ← sbgdMinVal_def F g L γ lam p q hp x₀ n] at hdesc
    have hdec_cMin : cMin * ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖ ^ 2 ≤
        sbgdMinVal F g L γ lam p q hp x₀ n -
          sbgdMinVal F g L γ lam p q hp x₀ (n + 1) := by
      linarith [mul_le_mul_of_nonneg_right hcoeff
        (sq_nonneg ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖)]
    have hmul := mul_le_mul_of_nonneg_left hdec_cMin (one_div_nonneg.2 hcMin_pos.le)
    have hrew : (1 / cMin) * (cMin * ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖ ^ 2) =
        ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖ ^ 2 := by field_simp [hcMin_pos.ne']
    linarith
  have hanti := sbgdMinVal_antitone hsmooth hL hγ0 hγ1 hlam0 hlam1 hp hq x₀
  have hbdd : BddBelow (Set.range (sbgdMinVal F g L γ lam p q hp x₀)) :=
    ⟨FStar, by rintro _ ⟨n, rfl⟩; exact hlower n⟩
  have htend_val := tendsto_atTop_ciInf hanti hbdd
  have htend_succ : Tendsto (fun n : ℕ ↦ sbgdMinVal F g L γ lam p q hp x₀ (n + 1)) atTop
      (nhds (⨅ n : ℕ, sbgdMinVal F g L γ lam p q hp x₀ n)) :=
    htend_val.comp (tendsto_add_atTop_nat 1)
  have htend_rhs : Tendsto (fun n : ℕ ↦
      (1 / cMin) * (sbgdMinVal F g L γ lam p q hp x₀ n -
        sbgdMinVal F g L γ lam p q hp x₀ (n + 1))) atTop (nhds 0) := by
    have hsub := htend_val.sub htend_succ
    rw [sub_self] at hsub
    have hmul := hsub.const_mul (1 / cMin)
    rwa [mul_zero] at hmul
  have htend_sq : Tendsto (fun n : ℕ ↦ ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖ ^ 2)
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (eventually_atTop.2 ⟨N₀, hdesc_after⟩)
  have hnorm_eq : (fun n : ℕ ↦ ‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖) =
      fun n : ℕ ↦ Real.sqrt (‖g (sbgdMinPos F g L γ lam p q hp x₀ n)‖ ^ 2) := by
    ext n; exact (Real.sqrt_sq (norm_nonneg _)).symm
  rw [hnorm_eq]
  simpa only [Real.sqrt_zero] using htend_sq.sqrt

/-- **Theorem 5.3 (convergence to a band of stationary points with equal heights):**
if `F` has `L`-Lipschitz gradient `g` and the minimizer sequence `{X_-^n}_{n ≥ 0}` remains inside a
compact set `K ⊆ E`, then `{X_-^n}` admits at least one convergent subsequence in `K`, and every
cluster point `xStar` of `{X_-^n}` satisfies `g xStar = 0` and
`F xStar = ⨅ n, F(X_-^n)` (so all subsequential limits share the exact same objective height). -/
theorem sbgdMinPos_subseq_critical_and_equal_heights {L γ lam p q : ℝ} {F : E → ℝ} {g : E → E}
    {K : Set E} (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 0 < p) (hq : 0 < q) (x₀ : ι → E)
    (hK : IsCompact K) (hmem : ∀ n : ℕ, sbgdMinPos F g L γ lam p q hp x₀ n ∈ K) :
    (∃ xStar ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k : ℕ ↦ sbgdMinPos F g L γ lam p q hp x₀ (φ k)) atTop (nhds xStar)) ∧
    (∀ {φ : ℕ → ℕ} {xStar : E}, StrictMono φ →
      Tendsto (fun k : ℕ ↦ sbgdMinPos F g L γ lam p q hp x₀ (φ k)) atTop (nhds xStar) →
      g xStar = 0 ∧ F xStar = ⨅ n : ℕ, sbgdMinVal F g L γ lam p q hp x₀ n) ∧
    (∀ {φ ψ : ℕ → ℕ} {x₁ x₂ : E}, StrictMono φ → StrictMono ψ →
      Tendsto (fun k : ℕ ↦ sbgdMinPos F g L γ lam p q hp x₀ (φ k)) atTop (nhds x₁) →
      Tendsto (fun k : ℕ ↦ sbgdMinPos F g L γ lam p q hp x₀ (ψ k)) atTop (nhds x₂) →
      g x₁ = 0 ∧ g x₂ = 0 ∧ F x₁ = F x₂) := by
  obtain ⟨xMin, _, hxMin⟩ := hK.exists_isMinOn ⟨sbgdMinPos F g L γ lam p q hp x₀ 0, hmem 0⟩
    hsmooth.continuous.continuousOn
  have hlower : ∀ n : ℕ, F xMin ≤ sbgdMinVal F g L γ lam p q hp x₀ n := fun n ↦ hxMin (hmem n)
  have htend_grad := tendsto_norm_grad_sbgdMinPos hsmooth hL hγ0 hγ1 hlam0 hlam1 hp hq x₀ hlower
  have hanti := sbgdMinVal_antitone hsmooth hL hγ0 hγ1 hlam0 hlam1 hp hq x₀
  have hbdd : BddBelow (Set.range (sbgdMinVal F g L γ lam p q hp x₀)) :=
    ⟨F xMin, by rintro _ ⟨n, rfl⟩; exact hlower n⟩
  have htend_val := tendsto_atTop_ciInf hanti hbdd
  have hcluster : ∀ {φ : ℕ → ℕ} {xStar : E}, StrictMono φ →
      Tendsto (fun k : ℕ ↦ sbgdMinPos F g L γ lam p q hp x₀ (φ k)) atTop (nhds xStar) →
      g xStar = 0 ∧ F xStar = ⨅ n : ℕ, sbgdMinVal F g L γ lam p q hp x₀ n := by
    intro φ xStar hφ htend_φ
    have hnorm_zero : ‖g xStar‖ = 0 := tendsto_nhds_unique
      ((hsmooth.continuous_grad.norm.tendsto xStar).comp htend_φ)
      (htend_grad.comp hφ.tendsto_atTop)
    have hval_eq : F xStar = ⨅ n : ℕ, sbgdMinVal F g L γ lam p q hp x₀ n := tendsto_nhds_unique
      ((hsmooth.continuous.tendsto xStar).comp htend_φ) (htend_val.comp hφ.tendsto_atTop)
    exact ⟨norm_eq_zero.1 hnorm_zero, hval_eq⟩
  refine ⟨hK.tendsto_subseq hmem, @hcluster, ?_⟩
  intro φ ψ x₁ x₂ hφ hψ ht1 ht2
  obtain ⟨hg1, hf1⟩ := hcluster hφ ht1
  obtain ⟨hg2, hf2⟩ := hcluster hψ ht2
  exact ⟨hg1, hg2, hf1.trans hf2.symm⟩

/-- **Theorem 5.3 (full-sequence convergence for distinct critical values):**
if in addition `F` takes distinct values on distinct stationary points in `K`, then the entire
minimizer trajectory `X_-^n` converges to a stationary point `xStar ∈ K`. -/
theorem sbgdMinPos_tendsto_of_distinct_critical_values {L γ lam p q : ℝ} {F : E → ℝ} {g : E → E}
    {K : Set E} (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 0 < p) (hq : 0 < q) (x₀ : ι → E)
    (hK : IsCompact K) (hmem : ∀ n : ℕ, sbgdMinPos F g L γ lam p q hp x₀ n ∈ K)
    (huniq : ∀ x ∈ K, ∀ y ∈ K, g x = 0 → g y = 0 → F x = F y → x = y) :
    ∃ xStar ∈ K, g xStar = 0 ∧
      Tendsto (sbgdMinPos F g L γ lam p q hp x₀) atTop (nhds xStar) := by
  obtain ⟨⟨xStar, hxStarK, φ, hφ, ht_φ⟩, hcluster, _⟩ :=
    sbgdMinPos_subseq_critical_and_equal_heights hsmooth hL hγ0 hγ1 hlam0 hlam1 hp hq x₀ hK hmem
  obtain ⟨hgStar, hfStar⟩ := hcluster hφ ht_φ
  refine ⟨xStar, hxStarK, hgStar, ?_⟩
  by_contra hnot; rw [tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨U, hU_open, hxStar_U, hnot_ev⟩ := hnot
  have hfreq : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ sbgdMinPos F g L γ lam p q hp x₀ n ∉ U := fun k ↦ by
    by_contra hall; push Not at hall; exact hnot_ev (Filter.mem_atTop_sets.2 ⟨k, hall⟩)
  choose ψ hψ_ge hψ_notU using hfreq
  let ρ : ℕ → ℕ := Nat.rec (ψ 0) (fun _ prev ↦ ψ (prev + 1))
  have hρ_mono : StrictMono ρ := strictMono_nat_of_lt_succ fun k ↦ by
    have hge : ρ k + 1 ≤ ψ (ρ k + 1) := hψ_ge (ρ k + 1)
    change ρ k < ψ (ρ k + 1); omega
  have hρ_notU : ∀ k : ℕ, sbgdMinPos F g L γ lam p q hp x₀ (ρ k) ∉ U
    | 0 => hψ_notU 0
    | k + 1 => hψ_notU (ρ k + 1)
  obtain ⟨yStar, hyStarK, τ, hτ, ht_τ⟩ := hK.tendsto_subseq (fun k ↦ hmem (ρ k))
  have ht_comp : Tendsto (fun k : ℕ ↦ sbgdMinPos F g L γ lam p q hp x₀ ((ρ ∘ τ) k))
      atTop (nhds yStar) := ht_τ
  obtain ⟨hgyStar, hfyStar⟩ := hcluster (hρ_mono.comp hτ) ht_comp
  have hy_eq : yStar = xStar :=
    huniq yStar hyStarK xStar hxStarK hgyStar hgStar (hfyStar.trans hfStar.symm)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (ht_comp.eventually (hU_open.mem_nhds (hy_eq ▸ hxStar_U)))
  exact hρ_notU (τ k₀) (hk₀ k₀ le_rfl)

end Theorem53

end Papers.arxiv_2404_00005
