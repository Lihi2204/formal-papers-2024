module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11022.DistributionalSuperiority
public import Papers.arxiv_2410_11022.GaussianReturnLaw
public import Papers.arxiv_2410_11022.ItoSDESolution
public import Papers.arxiv_2410_11022.Setting

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Two-Action Brownian Witness, Action Gap Lower Bounds, and Rescaled Superiority

Formalization under standard Lean axioms of the two-action Brownian witness MDP and Theorems 3.6
and 4.5 from Wiltzer, Bellemare, Meger, Shafto, and Jhaveri, *Action Gaps and Advantages in
Continuous-Time Distributional Reinforcement Learning* (`arXiv:2410.11022v1`):
`brownianTwoActionMDP`, `alwaysZeroPolicy`, `witnessPolicyProcess`, `witnessActionProcess`, exact
finite- and infinite-horizon Gaussian return laws, action `a = 0` degeneracy, `h^{1/2}` bounds
(Theorem 3.6), `q`-rescaled superiority gaps and `q < 1/2`, `q = 1/2`, `q > 1/2` regimes
(Theorem 4.5), and packaged existential witnesses.

## Main declarations

* `Papers.«arxiv-2410.11022».brownianTwoActionMDP`, `alwaysZeroPolicy`, `witnessPolicyProcess`,
  `witnessActionProcess`, `infHorizonReturn`, `infReturnDist`, `infActionReturnDist`.
* `wassersteinDist_brownianTwoActionMDP_zero_eq_zero`, `wpActionGap_witness_one_ge`,
  `wpActionGap_witness_finite_lt_one_ge`, `wpActionGap_witness_infHorizon_ge`,
  `exists_mdp_witness_wpActionGap_ge`, `exists_finiteHorizon_mdp_witness_wpActionGap_ge`.
* `wpActionGap_rescaledSuperiorityDist_witness_one_ge`,
  `wpActionGap_rescaledSuperiorityDist_witness_finite_lt_one_ge`,
  `wpActionGap_rescaledSuperiorityDist_witness_infHorizon_ge`,
  `exists_mdp_witness_rescaledSuperiorityDist_wpActionGap_ge`,
  `exists_finiteHorizon_mdp_witness_rescaledSuperiorityDist_wpActionGap_ge`.

## Source correspondence

* `sections/distributional-action-gap.tex`: Theorem 3.6
  (`\label{thm:witnesslargegap}`).
* `sections/distributional-superiority.tex`: Theorem 4.5
  (`\label{thm:rescaleddsuppreserve1}`).
* `sections/appendix/proofs.tex`: Appendix B.2–B.3 (`212-256`,
  `340-357`).

## Formalization notes

In `arXiv:2410.11022v1`, Theorem 3.6 (`\label{thm:witnesslargegap}`) states
`W_p(\zeta_h^\pi(t, x, a), \eta^\pi(t, x)) \gtrsim h^{1/2}` for all `(t, x, a)`. Under the
witness MDP and always-zero policy `\pi(\cdot \mid s, y) = \delta_0` from Appendix B.2, action
`a = 0` gives `\zeta_h^\pi(t, x, 0) = \eta^\pi(t, x)` and hence
`W_p(\zeta_h^\pi(t, x, 0), \eta^\pi(t, x)) = 0`
(`wassersteinDist_brownianTwoActionMDP_zero_eq_zero`), while action `a = 1` and
`\mathrm{Gap}_p(\zeta_h^\pi, t, x)` satisfy the `\gtrsim h^{1/2}` lower bound in Case 1
(`\gamma = 1, T < \infty`) and Case 2 (`\gamma \in (0, 1)`, finite and infinite horizon).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology Matrix
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_11022

/-! ### 1. Two-Action Brownian Witness MDP, Policy, Regularity, and SDE Solutions -/

section WitnessMDP

/-- Two-action Brownian witness MDP from Appendix B.2: `b ≡ 0`, `σ(s, y, a) = 1_{a ≠ 0}`,
`r(s, y) = y_0`, and `f ≡ 0`. -/
def brownianTwoActionMDP (T γ : ℝ) : ContinuousTimeMDP 1 (Fin 2) where
  horizon := T
  discount := γ
  drift := fun _ _ _ ↦ 0
  diffusion := fun _ _ a ↦ if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ)
  reward := fun _ x ↦ x 0
  terminalReward := fun _ ↦ 0

theorem brownianTwoActionMDP_def (T γ : ℝ) :
    brownianTwoActionMDP T γ =
      { horizon := T, discount := γ, drift := fun _ _ _ ↦ 0,
        diffusion := fun _ _ a ↦ if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ),
        reward := fun _ x ↦ x 0, terminalReward := fun _ ↦ 0 } := by rfl

@[simp, grind =] theorem brownianTwoActionMDP_horizon (T γ : ℝ) :
    (brownianTwoActionMDP T γ).horizon = T := by rfl

@[simp, grind =] theorem brownianTwoActionMDP_discount (T γ : ℝ) :
    (brownianTwoActionMDP T γ).discount = γ := by rfl

@[simp, grind =] theorem brownianTwoActionMDP_drift (T γ s : ℝ) (y : EuclideanSpace ℝ (Fin 1))
    (a : Fin 2) : (brownianTwoActionMDP T γ).drift s y a = 0 := by rfl

@[simp, grind =] theorem brownianTwoActionMDP_diffusion (T γ s : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    (brownianTwoActionMDP T γ).diffusion s y a =
      if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

@[simp, grind =] theorem brownianTwoActionMDP_reward (T γ s : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) : (brownianTwoActionMDP T γ).reward s y = y 0 := by rfl

@[simp, grind =] theorem brownianTwoActionMDP_terminalReward (T γ : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) : (brownianTwoActionMDP T γ).terminalReward y = 0 := by rfl

/-- Deterministic policy selecting action `0` everywhere: `π(· | s, y) = δ_0`. -/
def alwaysZeroPolicy {n : ℕ} : ℝ → EuclideanSpace ℝ (Fin n) → Measure (Fin 2) :=
  fun _ _ ↦ Measure.dirac 0

theorem alwaysZeroPolicy_def {n : ℕ} :
    (alwaysZeroPolicy : ℝ → EuclideanSpace ℝ (Fin n) → Measure (Fin 2)) =
      fun _ _ ↦ Measure.dirac 0 := by rfl

@[simp, grind =] theorem alwaysZeroPolicy_apply {n : ℕ} (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : alwaysZeroPolicy t x = Measure.dirac 0 := by rfl

/-- `alwaysZeroPolicy` is a valid Markov policy. -/
theorem isPolicy_alwaysZeroPolicy {n : ℕ} : IsPolicy (alwaysZeroPolicy (n := n)) := isPolicy_dirac 0

/-- `brownianTwoActionMDP T γ` satisfies `IsActionItoRegular` with constant `1`. -/
theorem isActionItoRegular_brownianTwoActionMDP (T γ : ℝ) :
    IsActionItoRegular (brownianTwoActionMDP T γ).drift
      (brownianTwoActionMDP T γ).diffusion 1 := by
  refine isActionItoRegular_iff.mpr ⟨zero_lt_one, fun t x a ↦ ?_, fun t x y a ↦ ?_⟩
  · simp only [brownianTwoActionMDP_drift, norm_zero, zero_add, brownianTwoActionMDP_diffusion,
      one_mul]
    have hnorm : ‖if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
      split_ifs; · simp
      exact Matrix.l2_opNorm_one_le
    exact hnorm.trans (le_add_of_nonneg_right (norm_nonneg x))
  · simp

private lemma actionDiffCov_brownianTwoActionMDP (T γ s : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    actionDiffCov (brownianTwoActionMDP T γ).diffusion s y a =
      if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [actionDiffCov_def, brownianTwoActionMDP_diffusion]; split_ifs <;> simp

private lemma sqrt_actionDiffCov_brownianTwoActionMDP (T γ s : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    CFC.sqrt (actionDiffCov (brownianTwoActionMDP T γ).diffusion s y a) =
      if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [actionDiffCov_brownianTwoActionMDP]; split_ifs; · exact CFC.sqrt_zero
  exact CFC.sqrt_one

/-- Policy-averaged drift of `brownianTwoActionMDP T γ` under `alwaysZeroPolicy` is `0`. -/
@[simp] theorem avgDrift_brownianTwoActionMDP_alwaysZeroPolicy (T γ s : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    avgDrift (brownianTwoActionMDP T γ).drift alwaysZeroPolicy s y = 0 := by
  rw [alwaysZeroPolicy_def, avgDrift_dirac, brownianTwoActionMDP_drift]

/-- Policy-averaged diffusion covariance under `alwaysZeroPolicy` is `0`. -/
@[simp] theorem avgDiffCov_brownianTwoActionMDP_alwaysZeroPolicy (T γ s : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    avgDiffCov (brownianTwoActionMDP T γ).diffusion alwaysZeroPolicy s y = 0 := by
  rw [alwaysZeroPolicy_def, avgDiffCov_dirac, actionDiffCov_brownianTwoActionMDP]; simp

/-- Policy-averaged diffusion matrix under `alwaysZeroPolicy` is `0`. -/
@[simp] theorem avgDiffusion_brownianTwoActionMDP_alwaysZeroPolicy (T γ s : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) :
    avgDiffusion (brownianTwoActionMDP T γ).diffusion alwaysZeroPolicy s y = 0 := by
  rw [avgDiffusion_def, avgDiffCov_brownianTwoActionMDP_alwaysZeroPolicy]; exact CFC.sqrt_zero

/-- `brownianTwoActionMDP T γ` and `alwaysZeroPolicy` satisfy `IsAveragedItoRegular 1`. -/
theorem isAveragedItoRegular_brownianTwoActionMDP_alwaysZeroPolicy (T γ : ℝ) :
    IsAveragedItoRegular (brownianTwoActionMDP T γ).drift
      (brownianTwoActionMDP T γ).diffusion alwaysZeroPolicy 1 := by
  refine isAveragedItoRegular_iff.mpr ⟨zero_lt_one, fun t x y ↦ ?_⟩
  simp [norm_nonneg]

/-- Policy-averaged drift under `persistentMod alwaysZeroPolicy h a t` vanishes everywhere. -/
@[simp] theorem avgDrift_brownianTwoActionMDP_persistentMod (T γ h : ℝ) (a : Fin 2)
    (t s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    avgDrift (brownianTwoActionMDP T γ).drift (persistentMod alwaysZeroPolicy h a t) s y = 0 := by
  by_cases hs : s ∈ Set.Ico t (t + h)
  · rw [avgDrift_persistentMod_of_mem_Ico _ _ a hs y, brownianTwoActionMDP_drift]
  · rw [avgDrift_persistentMod_of_notMem_Ico _ _ a hs y,
      avgDrift_brownianTwoActionMDP_alwaysZeroPolicy]

/-- On `[t, t + h)`, policy-averaged diffusion under `persistentMod` is `1_{a ≠ 0}`. -/
theorem avgDiffusion_brownianTwoActionMDP_persistentMod_of_mem_Ico (T γ : ℝ) {h : ℝ}
    (a : Fin 2) {t s : ℝ} (hs : s ∈ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin 1)) :
    avgDiffusion (brownianTwoActionMDP T γ).diffusion
        (persistentMod alwaysZeroPolicy h a t) s y =
      if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [avgDiffusion_persistentMod_of_mem_Ico _ _ a hs y, sqrt_actionDiffCov_brownianTwoActionMDP]

/-- Outside `[t, t + h)`, policy-averaged diffusion under `persistentMod` is `0`. -/
theorem avgDiffusion_brownianTwoActionMDP_persistentMod_of_notMem_Ico (T γ : ℝ) {h : ℝ}
    (a : Fin 2) {t s : ℝ} (hs : s ∉ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin 1)) :
    avgDiffusion (brownianTwoActionMDP T γ).diffusion
        (persistentMod alwaysZeroPolicy h a t) s y = 0 := by
  rw [avgDiffusion_persistentMod_of_notMem_Ico _ _ a hs y,
    avgDiffusion_brownianTwoActionMDP_alwaysZeroPolicy]

/-- Every `(h, a)`-persistent modification of `alwaysZeroPolicy` is `IsAveragedItoRegular 1`. -/
theorem isAveragedItoRegular_brownianTwoActionMDP_persistentMod (T γ h : ℝ) (a : Fin 2) (t : ℝ) :
    IsAveragedItoRegular (brownianTwoActionMDP T γ).drift
      (brownianTwoActionMDP T γ).diffusion (persistentMod alwaysZeroPolicy h a t) 1 := by
  refine isAveragedItoRegular_iff.mpr ⟨zero_lt_one, fun s x y ↦ ?_⟩
  by_cases hs : s ∈ Set.Ico t (t + h)
  · simp [avgDiffusion_brownianTwoActionMDP_persistentMod_of_mem_Ico T γ a hs, norm_nonneg]
  · simp [avgDiffusion_brownianTwoActionMDP_persistentMod_of_notMem_Ico T γ a hs, norm_nonneg]

/-- Canonical policy-induced strong SDE solution path for `alwaysZeroPolicy`. -/
def witnessPolicyProcess (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  constCoeffWienerProcess t x 0 0

theorem witnessPolicyProcess_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessPolicyProcess t x = constCoeffWienerProcess t x 0 0 := by rfl

@[simp, grind =] theorem witnessPolicyProcess_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (s : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    witnessPolicyProcess t x s ω = constCoeffWienerProcess t x 0 0 s ω := by rfl

/-- The policy process under `alwaysZeroPolicy` stays fixed at `x`. -/
theorem witnessPolicyProcess_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ)
    (ω : MultiWienerSpace (Fin 1)) : witnessPolicyProcess t x s ω = x := by
  rw [witnessPolicyProcess_apply, constCoeffWienerProcess_apply]; ext i; simp

/-- `witnessPolicyProcess t x` is a strong Itô SDE solution under `alwaysZeroPolicy`. -/
theorem isStrongItoSDESolution_witnessPolicyProcess (T γ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
      (avgDrift (brownianTwoActionMDP T γ).drift alwaysZeroPolicy)
      (avgDiffusion (brownianTwoActionMDP T γ).diffusion alwaysZeroPolicy)
      (witnessPolicyProcess t x) :=
  isStrongItoSDESolution_constCoeffWienerProcess ht x 0 0
    (fun u _ y ↦ avgDrift_brownianTwoActionMDP_alwaysZeroPolicy T γ u y)
    (fun u _ y ↦ avgDiffusion_brownianTwoActionMDP_alwaysZeroPolicy T γ u y)

/-- Canonical `(h, a)`-persistent strong SDE solution path for
`persistentMod alwaysZeroPolicy h a t` on `MultiWienerSpace (Fin 1)`. -/
def witnessActionProcess (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  piecewiseConstWienerProcess t h x 0 (if a = 0 then 0 else 1) 0 0

theorem witnessActionProcess_def (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    witnessActionProcess t h x a =
      piecewiseConstWienerProcess t h x 0 (if a = 0 then 0 else 1) 0 0 := by rfl

@[simp, grind =] theorem witnessActionProcess_apply (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (a : Fin 2) (s : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    witnessActionProcess t h x a s ω =
      piecewiseConstWienerProcess t h x 0 (if a = 0 then 0 else 1) 0 0 s ω := by rfl

/-- At action `a = 0`, `witnessActionProcess` stays fixed at `x`. -/
theorem witnessActionProcess_zero_eq (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ)
    (ω : MultiWienerSpace (Fin 1)) : witnessActionProcess t h x 0 s ω = x := by
  rw [witnessActionProcess_apply, piecewiseConstWienerProcess_apply]; ext i; simp

/-- At action `a = 1`, on `[t, t + h]`, `witnessActionProcess` equals `x + (W_s - W_t)`. -/
theorem witnessActionProcess_one_mem_Icc {t h : ℝ} (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin 1))
    {s : ℝ} (hs : s ∈ Set.Icc t (t + h)) (ω : MultiWienerSpace (Fin 1)) :
    witnessActionProcess t h x 1 s ω 0 = x 0 +
      (multiWienerCoord (0 : Fin 1) s.toNNReal ω - multiWienerCoord (0 : Fin 1) t.toNNReal ω) := by
  rw [witnessActionProcess_apply, piecewiseConstWienerProcess_mem_Icc hh x 0 _ 0 0 hs ω]; simp

/-- At action `a = 1`, on `[t + h, ∞)`, `witnessActionProcess` freezes at `x + (W_{t+h} - W_t)`. -/
theorem witnessActionProcess_one_of_add_le {t h : ℝ} (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin 1))
    {s : ℝ} (hs : t + h ≤ s) (ω : MultiWienerSpace (Fin 1)) :
    witnessActionProcess t h x 1 s ω 0 = x 0 + (multiWienerCoord (0 : Fin 1) (t + h).toNNReal ω -
      multiWienerCoord (0 : Fin 1) t.toNNReal ω) := by
  rw [witnessActionProcess_apply, piecewiseConstWienerProcess_of_add_le hh x 0 _ 0 0 hs ω]; simp

/-- `witnessActionProcess t h x a` is a strong Itô SDE solution under `persistentMod`. -/
theorem isStrongItoSDESolution_witnessActionProcess (T γ : ℝ) {t h : ℝ} (ht : 0 ≤ t)
    (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
      (avgDrift (brownianTwoActionMDP T γ).drift (persistentMod alwaysZeroPolicy h a t))
      (avgDiffusion (brownianTwoActionMDP T γ).diffusion (persistentMod alwaysZeroPolicy h a t))
      (witnessActionProcess t h x a) := by
  refine isStrongItoSDESolution_piecewiseConstWienerProcess ht hh x 0
    (if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
    (fun u _ y ↦ avgDrift_brownianTwoActionMDP_persistentMod T γ h a t u y)
    (fun u hu y ↦ avgDiffusion_brownianTwoActionMDP_persistentMod_of_mem_Ico T γ a
      ⟨hu.1.le, hu.2⟩ y)
    (fun u _ y ↦ avgDrift_brownianTwoActionMDP_persistentMod T γ h a t u y)
    (fun u hu y ↦ avgDiffusion_brownianTwoActionMDP_persistentMod_of_notMem_Ico T γ a
      (fun hm ↦ hu.not_ge hm.2.le) y)
    fun _ ↦ by
      rw [show avgDiffusion (brownianTwoActionMDP T γ).diffusion
          (persistentMod alwaysZeroPolicy h a t) (t + h) = fun _ ↦ 0 from funext fun y ↦
        avgDiffusion_brownianTwoActionMDP_persistentMod_of_notMem_Ico T γ a
          (fun hm ↦ lt_irrefl _ hm.2) y]
      exact measurable_const

private lemma continuous_witnessActionProcess_one (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (ω : MultiWienerSpace (Fin 1)) :
    Continuous (fun s : ℝ ↦ witnessActionProcess t h x 1 s ω 0) := by
  have heq : (fun s : ℝ ↦ witnessActionProcess t h x 1 s ω 0) = fun s : ℝ ↦ x 0 +
      (multiWienerCoord 0 (min (max s t) (t + max h 0)).toNNReal ω -
        multiWienerCoord 0 t.toNNReal ω) := by
    ext s; simp [witnessActionProcess_apply, piecewiseConstWienerProcess_apply]
  rw [heq]
  exact continuous_const.add (((continuous_multiWienerCoord 0 ω).comp
    (continuous_real_toNNReal.comp ((continuous_id.max continuous_const).min
      continuous_const))).sub continuous_const)

private lemma intervalIntegrable_rpow_sub {γ t a b : ℝ} (hγ : 0 < γ) :
    IntervalIntegrable (fun s : ℝ ↦ γ ^ (s - t)) volume a b :=
  (continuous_const.rpow (continuous_id.sub continuous_const)
    fun _ ↦ Or.inl hγ.ne').intervalIntegrable a b

private lemma integral_witnessAction_phase_one {γ t h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin 1)) (ω : MultiWienerSpace (Fin 1)) :
    (∫ s in t..(t + h), γ ^ (s - t) * witnessActionProcess t h x 1 s ω 0) =
      (∫ s in t..(t + h), γ ^ (s - t)) * x 0 +
        ∫ u in (0 : ℝ)..h, γ ^ u *
          (multiWienerCoord (0 : Fin 1) (t + u).toNNReal ω -
            multiWienerCoord (0 : Fin 1) t.toNNReal ω) := by
  let dW : ℝ → ℝ := fun s ↦
    multiWienerCoord (0 : Fin 1) s.toNNReal ω - multiWienerCoord (0 : Fin 1) t.toNNReal ω
  have hW_int : IntervalIntegrable (fun s : ℝ ↦ γ ^ (s - t) * dW s) volume t (t + h) :=
    ((continuous_const.rpow (continuous_id.sub continuous_const) fun _ ↦ Or.inl hγ.ne').mul
      (((continuous_multiWienerCoord 0 ω).comp continuous_real_toNNReal).sub
        continuous_const)).intervalIntegrable t (t + h)
  rw [intervalIntegral.integral_congr (g := fun s ↦ γ ^ (s - t) * x 0 + γ ^ (s - t) * dW s)
      fun s hs ↦ by
        rw [uIcc_of_le (le_add_of_nonneg_right hh)] at hs
        rw [witnessActionProcess_one_mem_Icc hh x hs ω, mul_add],
    intervalIntegral.integral_add ((intervalIntegrable_rpow_sub hγ).mul_const (x 0)) hW_int,
    intervalIntegral.integral_mul_const]
  congr 1
  simpa only [add_zero, add_sub_cancel_left] using (intervalIntegral.integral_comp_add_left
    (fun s : ℝ ↦ γ ^ (s - t) * dW s) t (a := 0) (b := h)).symm

end WitnessMDP

/-! ### 2. Finite-Horizon Return Random Variables and Gaussian Return Laws -/

section FiniteHorizonReturnLaws

/-- Deterministic finite-horizon baseline return `(∫ s in t..T, γ^(s - t)) * x_0`. -/
def witnessBaseMean (T γ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (∫ s in t..T, γ ^ (s - t)) * x 0

theorem witnessBaseMean_def (T γ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessBaseMean T γ t x = (∫ s in t..T, γ ^ (s - t)) * x 0 := by rfl

@[simp, grind =] theorem witnessBaseMean_apply (T γ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessBaseMean T γ t x = (∫ s in t..T, γ ^ (s - t)) * x 0 := by rfl

/-- When `γ = 1`, `witnessBaseMean T 1 t x = (T - t) * x 0`. -/
theorem witnessBaseMean_one (T t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessBaseMean T 1 t x = (T - t) * x 0 := by simp [witnessBaseMean_apply]

/-- Post-persistence discount integral `∫ s in (t + h)..T, γ^(s - t)`. -/
def witnessPhaseCoeff (T γ t h : ℝ) : ℝ := ∫ s in (t + h)..T, γ ^ (s - t)

theorem witnessPhaseCoeff_def (T γ t h : ℝ) :
    witnessPhaseCoeff T γ t h = ∫ s in (t + h)..T, γ ^ (s - t) := by rfl

@[simp, grind =] theorem witnessPhaseCoeff_apply (T γ t h : ℝ) :
    witnessPhaseCoeff T γ t h = ∫ s in (t + h)..T, γ ^ (s - t) := by rfl

/-- When `γ = 1`, `witnessPhaseCoeff T 1 t h = T - t - h`. -/
theorem witnessPhaseCoeff_one (T t h : ℝ) : witnessPhaseCoeff T 1 t h = T - t - h := by
  simp only [witnessPhaseCoeff_apply, Real.one_rpow, intervalIntegral.integral_const, smul_eq_mul,
    mul_one]
  ring

/-- Closed-form evaluation of `witnessPhaseCoeff` for `0 < γ`, `γ ≠ 1`. -/
theorem witnessPhaseCoeff_eq_of_ne_one {T γ t h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) :
    witnessPhaseCoeff T γ t h = (γ ^ h - γ ^ (T - t)) / (-Real.log γ) := by
  have hlog : Real.log γ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hγ0 hγ1
  have hderiv : ∀ s ∈ Set.uIcc (t + h) T,
      HasDerivAt (fun u : ℝ ↦ γ ^ (u - t) / Real.log γ) (γ ^ (s - t)) s := fun s _ ↦ by
    have h2 := ((((hasDerivAt_id s).sub_const t).const_mul (Real.log γ)).exp).div_const
      (Real.log γ)
    have heq : (fun u : ℝ ↦ Real.exp (Real.log γ * (u - t)) / Real.log γ) =
        fun u : ℝ ↦ γ ^ (u - t) / Real.log γ := by ext u; rw [Real.rpow_def_of_pos hγ0]
    simpa [heq, hlog, ← Real.rpow_def_of_pos hγ0] using h2
  rw [witnessPhaseCoeff_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_rpow_sub hγ0),
    add_sub_cancel_left]
  field_simp [hlog]; ring

/-- Nonnegativity of `witnessPhaseCoeff T γ t h` when `0 < γ` and `t + h ≤ T`. -/
theorem witnessPhaseCoeff_nonneg {T γ t h : ℝ} (hγ : 0 < γ) (hhT : t + h ≤ T) :
    0 ≤ witnessPhaseCoeff T γ t h :=
  intervalIntegral.integral_nonneg hhT fun _ _ ↦ Real.rpow_nonneg hγ.le _

/-- Strict positivity of `(γ ^ ((T - t) / 2) - γ ^ (T - t)) / (-Real.log γ)`. -/
theorem witnessPhaseCoeff_lower_pos {T γ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (htT : t < T) :
    0 < (γ ^ ((T - t) / 2) - γ ^ (T - t)) / (-Real.log γ) :=
  div_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt hγ0 hγ1 (by linarith)))
    (neg_pos.mpr (Real.log_neg hγ0 hγ1))

/-- Uniform-in-`h` positive lower bound on `witnessPhaseCoeff T γ t h` for `h ≤ (T - t) / 2`. -/
theorem le_witnessPhaseCoeff_of_lt_one {T γ t h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hhT : h ≤ (T - t) / 2) :
    (γ ^ ((T - t) / 2) - γ ^ (T - t)) / (-Real.log γ) ≤ witnessPhaseCoeff T γ t h := by
  rw [witnessPhaseCoeff_eq_of_ne_one hγ0 hγ1.ne]
  exact div_le_div_of_nonneg_right (sub_le_sub_right
    (Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le hhT) _) (neg_pos.mpr (Real.log_neg hγ0 hγ1)).le

/-- Nonincreasing upper bound `witnessPhaseCoeff T γ t h ≤ witnessPhaseCoeff T γ t 0`. -/
theorem witnessPhaseCoeff_le_zero {T γ t h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hh : 0 ≤ h) :
    witnessPhaseCoeff T γ t h ≤ witnessPhaseCoeff T γ t 0 := by
  rw [witnessPhaseCoeff_eq_of_ne_one hγ0 hγ1.ne, witnessPhaseCoeff_eq_of_ne_one hγ0 hγ1.ne,
    Real.rpow_zero]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (Real.rpow_le_one hγ0.le hγ1.le hh) _)
    (neg_pos.mpr (Real.log_neg hγ0 hγ1)).le

/-- Finite-horizon return under `alwaysZeroPolicy` is identically `witnessBaseMean T γ t x`. -/
theorem trajectoryReturn_witnessPolicyProcess (T γ t : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (ω : MultiWienerSpace (Fin 1)) :
    trajectoryReturn (brownianTwoActionMDP T γ) (witnessPolicyProcess t x) t ω =
      witnessBaseMean T γ t x := by
  rw [trajectoryReturn_def, brownianTwoActionMDP_horizon, brownianTwoActionMDP_discount,
    brownianTwoActionMDP_terminalReward, mul_zero, add_zero, witnessBaseMean_apply,
    ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [brownianTwoActionMDP_reward, witnessPolicyProcess_eq]

/-- Finite-horizon return under action `0` is identically `witnessBaseMean T γ t x`. -/
theorem trajectoryReturn_witnessActionProcess_zero (T γ t h : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (ω : MultiWienerSpace (Fin 1)) :
    trajectoryReturn (brownianTwoActionMDP T γ) (witnessActionProcess t h x 0) t ω =
      witnessBaseMean T γ t x := by
  rw [trajectoryReturn_def, brownianTwoActionMDP_horizon, brownianTwoActionMDP_discount,
    brownianTwoActionMDP_terminalReward, mul_zero, add_zero, witnessBaseMean_apply,
    ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [brownianTwoActionMDP_reward, witnessActionProcess_zero_eq]

/-- Exact affine single-phase Brownian decomposition of the finite-horizon return under action
`a = 1`. -/
theorem trajectoryReturn_witnessActionProcess_one {T γ t h : ℝ} (hγ : 0 < γ)
    (hh : 0 ≤ h) (hhT : t + h ≤ T) (x : EuclideanSpace ℝ (Fin 1))
    (ω : MultiWienerSpace (Fin 1)) :
    trajectoryReturn (brownianTwoActionMDP T γ) (witnessActionProcess t h x 1) t ω =
      witnessBaseMean T γ t x +
        singlePhaseBrownianFunctional γ 1 (witnessPhaseCoeff T γ t h) t h ω := by
  have hf_int : ∀ a b : ℝ, IntervalIntegrable
      (fun s : ℝ ↦ γ ^ (s - t) * witnessActionProcess t h x 1 s ω 0) volume a b := fun a b ↦
    ((continuous_const.rpow (continuous_id.sub continuous_const) fun _ ↦ Or.inl hγ.ne').mul
      (continuous_witnessActionProcess_one t h x ω)).intervalIntegrable a b
  have hI₂ : (∫ s in (t + h)..T, γ ^ (s - t) * witnessActionProcess t h x 1 s ω 0) =
      witnessPhaseCoeff T γ t h * (x 0 + (multiWienerCoord (0 : Fin 1) (t + h).toNNReal ω -
        multiWienerCoord (0 : Fin 1) t.toNNReal ω)) := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ γ ^ (s - t) * (x 0 +
        (multiWienerCoord (0 : Fin 1) (t + h).toNNReal ω -
          multiWienerCoord (0 : Fin 1) t.toNNReal ω))) fun s hs ↦ by
        rw [uIcc_of_le hhT] at hs
        exact congrArg (γ ^ (s - t) * ·) (witnessActionProcess_one_of_add_le hh x hs.1 ω),
      intervalIntegral.integral_mul_const, ← witnessPhaseCoeff_apply]
  have hbase : (∫ s in t..(t + h), γ ^ (s - t)) + witnessPhaseCoeff T γ t h =
      ∫ s in t..T, γ ^ (s - t) := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rpow_sub hγ) (intervalIntegrable_rpow_sub hγ)
  rw [trajectoryReturn_def, brownianTwoActionMDP_horizon, brownianTwoActionMDP_discount,
    brownianTwoActionMDP_terminalReward, mul_zero, add_zero]
  simp only [brownianTwoActionMDP_reward]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int t (t + h)) (hf_int (t + h) T),
    integral_witnessAction_phase_one hγ hh x ω, hI₂, witnessBaseMean_apply,
    singlePhaseBrownianFunctional_apply, one_mul, ← hbase]
  ring

/-- Shorthand for the finite-horizon policy return distribution `η(t, x)` of `brownianTwoActionMDP`
under `alwaysZeroPolicy`. -/
def witnessReturnDist (T γ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) → Measure ℝ :=
  returnDist (multiWienerMeasure (Fin 1))
    (fun t' x' ω ↦ trajectoryReturn (brownianTwoActionMDP T γ) (witnessPolicyProcess t' x') t' ω)

theorem witnessReturnDist_def (T γ : ℝ) :
    witnessReturnDist T γ = returnDist (multiWienerMeasure (Fin 1))
      (fun t' x' ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
        (witnessPolicyProcess t' x') t' ω) := by rfl

@[simp, grind =] theorem witnessReturnDist_apply (T γ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessReturnDist T γ t x = returnDist (multiWienerMeasure (Fin 1))
      (fun t' x' ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
        (witnessPolicyProcess t' x') t' ω) t x := by rfl

/-- Shorthand for the finite-horizon action-return distribution `ζ_h(t, x, a)` of
`brownianTwoActionMDP` under `alwaysZeroPolicy`. -/
def witnessActionReturnDist (T γ h : ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → Measure ℝ :=
  actionReturnDist (multiWienerMeasure (Fin 1))
    (fun t' x' a ω ↦
      trajectoryReturn (brownianTwoActionMDP T γ) (witnessActionProcess t' h x' a) t' ω)

theorem witnessActionReturnDist_def (T γ h : ℝ) :
    witnessActionReturnDist T γ h = actionReturnDist (multiWienerMeasure (Fin 1))
      (fun t' x' a ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
        (witnessActionProcess t' h x' a) t' ω) := by rfl

@[simp, grind =] theorem witnessActionReturnDist_apply (T γ h t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    witnessActionReturnDist T γ h t x a = actionReturnDist (multiWienerMeasure (Fin 1))
      (fun t' x' a' ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
        (witnessActionProcess t' h x' a') t' ω) t x a := by rfl

/-- Finite-horizon policy return distribution under `alwaysZeroPolicy`. -/
theorem returnDist_witnessPolicyProcess (T γ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
          (witnessPolicyProcess t' x') t' ω) t x = Measure.dirac (witnessBaseMean T γ t x) := by
  have hfn : (fun ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
      (witnessPolicyProcess t x) t ω) = fun _ ↦ witnessBaseMean T γ t x :=
    funext (trajectoryReturn_witnessPolicyProcess T γ t x)
  rw [returnDist_def, hfn, Measure.map_const, measure_univ, one_smul]

/-- Finite-horizon action-return distribution at `a = 0` under `alwaysZeroPolicy`. -/
theorem actionReturnDist_witnessActionProcess_zero (T γ t h : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
          (witnessActionProcess t' h x' a) t' ω) t x 0 =
      Measure.dirac (witnessBaseMean T γ t x) := by
  have hfn : (fun ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
      (witnessActionProcess t h x 0) t ω) = fun _ ↦ witnessBaseMean T γ t x :=
    funext (trajectoryReturn_witnessActionProcess_zero T γ t h x)
  rw [actionReturnDist_def, hfn, Measure.map_const, measure_univ, one_smul]

/-- Exact Gaussian law of the finite-horizon action-return distribution at `a = 1`. -/
theorem actionReturnDist_witnessActionProcess_one {T γ t h : ℝ} (hγ : 0 < γ)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hhT : t + h ≤ T) (x : EuclideanSpace ℝ (Fin 1)) :
    actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
          (witnessActionProcess t' h x' a) t' ω) t x 1 =
      gaussianReal (witnessBaseMean T γ t x)
        (singlePhaseBrownianVar γ 1 (witnessPhaseCoeff T γ t h) h).toNNReal := by
  have hlaw := hasLaw_add_const_singlePhaseBrownianFunctional
    (witnessBaseMean T γ t x) 1 1 (witnessPhaseCoeff T γ t h) hγ ht hh
  rw [one_pow, one_mul] at hlaw
  have hfn : (fun ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
      (witnessActionProcess t h x 1) t ω) = fun ω ↦ witnessBaseMean T γ t x +
        1 * singlePhaseBrownianFunctional γ 1 (witnessPhaseCoeff T γ t h) t h ω :=
    funext fun ω ↦ by rw [one_mul, trajectoryReturn_witnessActionProcess_one hγ hh hhT x ω]
  rw [actionReturnDist_def, hfn, hlaw.map_eq]

/-- **Action `a = 0` degeneracy under `alwaysZeroPolicy`**:
`W_p(ζ_h(t, x, 0), η(t, x)) = 0` for all `p, T, γ, t, h, x`. -/
theorem wassersteinDist_brownianTwoActionMDP_zero_eq_zero (T γ p t h : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    wassersteinDist p
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
          (witnessActionProcess t' h x' a) t' ω) t x 0)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn (brownianTwoActionMDP T γ)
          (witnessPolicyProcess t' x') t' ω) t x) = 0 := by
  rw [actionReturnDist_witnessActionProcess_zero, returnDist_witnessPolicyProcess,
    wassersteinDist_self]

theorem witnessReturnDist_eq (T γ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessReturnDist T γ t x = Measure.dirac (witnessBaseMean T γ t x) :=
  returnDist_witnessPolicyProcess T γ t x

theorem witnessActionReturnDist_zero (T γ t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessActionReturnDist T γ h t x 0 = Measure.dirac (witnessBaseMean T γ t x) :=
  actionReturnDist_witnessActionProcess_zero T γ t h x

theorem witnessActionReturnDist_one {T γ t h : ℝ} (hγ : 0 < γ)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hhT : t + h ≤ T) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessActionReturnDist T γ h t x 1 = gaussianReal (witnessBaseMean T γ t x)
      (singlePhaseBrownianVar γ 1 (witnessPhaseCoeff T γ t h) h).toNNReal :=
  actionReturnDist_witnessActionProcess_one hγ ht hh hhT x

end FiniteHorizonReturnLaws

/-! ### 3. Infinite-Horizon Return Random Variables and Gaussian Return Laws (`γ ∈ (0, 1)`) -/

section InfiniteHorizonReturnLaws

/-- Infinite-horizon discounted return functional `∫ s in (t, ∞), γ^(s - t) * r(s, X_s(ω))`. -/
def infHorizonReturn {n : ℕ} {Ω : Type*} (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioi t, γ ^ (s - t) * r s (X s ω)

theorem infHorizonReturn_def {n : ℕ} {Ω : Type*} (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin n)) (t : ℝ) (ω : Ω) :
    infHorizonReturn r γ X t ω = ∫ s in Set.Ioi t, γ ^ (s - t) * r s (X s ω) := by rfl

@[simp, grind =] theorem infHorizonReturn_apply {n : ℕ} {Ω : Type*}
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (ω : Ω) :
    infHorizonReturn r γ X t ω = ∫ s in Set.Ioi t, γ ^ (s - t) * r s (X s ω) := by rfl

/-- Infinite-horizon policy return distribution `η^π(t, x) = P.map (infHorizonReturn ...)`. -/
def infReturnDist {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Measure ℝ :=
  returnDist P (fun t' x' ω ↦ infHorizonReturn r γ (X t' x') t' ω) t x

theorem infReturnDist_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    infReturnDist P r γ X t x =
      returnDist P (fun t' x' ω ↦ infHorizonReturn r γ (X t' x') t' ω) t x := by rfl

@[simp, grind =] theorem infReturnDist_apply {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    infReturnDist P r γ X t x = P.map (fun ω ↦ infHorizonReturn r γ (X t x) t ω) := by
  rw [infReturnDist_def, returnDist_def]

/-- Infinite-horizon `(h, a)`-persistent action-return distribution
`ζ_h^π(t, x, a) = P.map (infHorizonReturn ...)`. -/
def infActionReturnDist {n : ℕ} {A Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) : Measure ℝ :=
  actionReturnDist P (fun t' x' a' ω ↦ infHorizonReturn r γ (X t' x' a') t' ω) t x a

theorem infActionReturnDist_def {n : ℕ} {A Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    infActionReturnDist P r γ X t x a =
      actionReturnDist P (fun t' x' a' ω ↦ infHorizonReturn r γ (X t' x' a') t' ω) t x a := by
  rfl

@[simp, grind =] theorem infActionReturnDist_apply {n : ℕ} {A Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (r : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin n) → A → ℝ → Ω → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (a : A) :
    infActionReturnDist P r γ X t x a =
      P.map (fun ω ↦ infHorizonReturn r γ (X t x a) t ω) := by
  rw [infActionReturnDist_def, actionReturnDist_def]

private lemma rpow_sub_eq_exp_mul {γ : ℝ} (hγ0 : 0 < γ) (t : ℝ) :
    (fun s : ℝ ↦ γ ^ (s - t)) = fun s : ℝ ↦ γ ^ (-t) * Real.exp (Real.log γ * s) := by
  ext s; rw [Real.rpow_def_of_pos hγ0, Real.rpow_def_of_pos hγ0, ← Real.exp_add]; congr 1; ring

private lemma integrableOn_rpow_sub_Ioi {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (t a : ℝ) :
    IntegrableOn (fun s : ℝ ↦ γ ^ (s - t)) (Set.Ioi a) volume := by
  rw [rpow_sub_eq_exp_mul hγ0 t]
  exact (integrableOn_exp_mul_Ioi (Real.log_neg hγ0 hγ1) a).const_mul (γ ^ (-t))

private lemma integral_rpow_sub_Ioi {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (t a : ℝ) :
    ∫ s in Set.Ioi a, γ ^ (s - t) = γ ^ (a - t) / (-Real.log γ) := by
  rw [rpow_sub_eq_exp_mul hγ0 t, integral_const_mul,
    integral_exp_mul_Ioi (Real.log_neg hγ0 hγ1) a, ← Real.rpow_def_of_pos hγ0,
    show γ ^ (-t) * (-γ ^ a / Real.log γ) = (γ ^ (-t) * γ ^ a) / (-Real.log γ) by ring,
    ← Real.rpow_add hγ0, neg_add_eq_sub]

/-- Infinite-horizon return under `alwaysZeroPolicy` equals `x 0 / (-Real.log γ)`. -/
theorem infHorizonReturn_witnessPolicyProcess (T γ : ℝ) {hγ0 : 0 < γ} (hγ1 : γ < 1)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ω : MultiWienerSpace (Fin 1)) :
    infHorizonReturn (brownianTwoActionMDP T γ).reward γ (witnessPolicyProcess t x) t ω =
      x 0 / (-Real.log γ) := by
  have hfn : (fun s : ℝ ↦ γ ^ (s - t) * (brownianTwoActionMDP T γ).reward s
      (witnessPolicyProcess t x s ω)) = fun s : ℝ ↦ γ ^ (s - t) * x 0 :=
    funext fun _ ↦ by rw [brownianTwoActionMDP_reward, witnessPolicyProcess_eq]
  rw [infHorizonReturn_apply, hfn, integral_mul_const, integral_rpow_sub_Ioi hγ0 hγ1 t t,
    sub_self, Real.rpow_zero, one_div, inv_mul_eq_div]

/-- Infinite-horizon return under action `0` equals `x 0 / (-Real.log γ)`. -/
theorem infHorizonReturn_witnessActionProcess_zero (T γ : ℝ) {hγ0 : 0 < γ} (hγ1 : γ < 1)
    (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (ω : MultiWienerSpace (Fin 1)) :
    infHorizonReturn (brownianTwoActionMDP T γ).reward γ (witnessActionProcess t h x 0) t ω =
      x 0 / (-Real.log γ) := by
  have hfn : (fun s : ℝ ↦ γ ^ (s - t) * (brownianTwoActionMDP T γ).reward s
      (witnessActionProcess t h x 0 s ω)) = fun s : ℝ ↦ γ ^ (s - t) * x 0 :=
    funext fun _ ↦ by rw [brownianTwoActionMDP_reward, witnessActionProcess_zero_eq]
  rw [infHorizonReturn_apply, hfn, integral_mul_const, integral_rpow_sub_Ioi hγ0 hγ1 t t,
    sub_self, Real.rpow_zero, one_div, inv_mul_eq_div]

/-- Integrability on `(t, ∞)` of the discounted witness return integrand under action `a = 1`. -/
theorem integrableOn_infHorizon_witnessActionProcess_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (t : ℝ) {h : ℝ} (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin 1))
    (ω : MultiWienerSpace (Fin 1)) :
    IntegrableOn (fun s : ℝ ↦ γ ^ (s - t) * witnessActionProcess t h x 1 s ω 0)
      (Set.Ioi t) volume := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (le_add_of_nonneg_right hh)]
  refine (((continuous_const.rpow (continuous_id.sub continuous_const) fun _ ↦ Or.inl hγ0.ne').mul
    (continuous_witnessActionProcess_one t h x ω)).continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self).union (IntegrableOn.congr_fun
    ((integrableOn_rpow_sub_Ioi hγ0 hγ1 t (t + h)).mul_const (x 0 +
      (multiWienerCoord (0 : Fin 1) (t + h).toNNReal ω -
        multiWienerCoord (0 : Fin 1) t.toNNReal ω)))
    (fun s hs ↦ congrArg (γ ^ (s - t) * ·) (witnessActionProcess_one_of_add_le hh x hs.le ω).symm)
    measurableSet_Ioi)

/-- Exact affine single-phase Brownian decomposition of the infinite-horizon discounted return
under action `a = 1`. -/
theorem infHorizonReturn_witnessActionProcess_one (T : ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (t : ℝ) {h : ℝ} (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin 1))
    (ω : MultiWienerSpace (Fin 1)) :
    infHorizonReturn (brownianTwoActionMDP T γ).reward γ (witnessActionProcess t h x 1) t ω =
      x 0 / (-Real.log γ) +
        singlePhaseBrownianFunctional γ 1 (γ ^ h / (-Real.log γ)) t h ω := by
  have hrew := eq_add_of_sub_eq (intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_infHorizon_witnessActionProcess_one hγ0 hγ1 t hh x ω) (le_add_of_nonneg_right hh))
  have hI₂ : (∫ s in Set.Ioi (t + h), γ ^ (s - t) * witnessActionProcess t h x 1 s ω 0) =
      (γ ^ h / (-Real.log γ)) * x 0 + (γ ^ h / (-Real.log γ)) *
        (multiWienerCoord (0 : Fin 1) (t + h).toNNReal ω -
          multiWienerCoord (0 : Fin 1) t.toNNReal ω) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      congrArg (γ ^ (s - t) * ·) (witnessActionProcess_one_of_add_le hh x hs.le ω),
      integral_mul_const, integral_rpow_sub_Ioi hγ0 hγ1 t (t + h), add_sub_cancel_left, mul_add]
  have hbase : (∫ s in t..(t + h), γ ^ (s - t)) + γ ^ h / (-Real.log γ) = 1 / (-Real.log γ) := by
    have hsr := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_rpow_sub_Ioi hγ0 hγ1 t t)
      (le_add_of_nonneg_right hh)
    rw [integral_rpow_sub_Ioi hγ0 hγ1 t t, sub_self, Real.rpow_zero,
      integral_rpow_sub_Ioi hγ0 hγ1 t (t + h), add_sub_cancel_left] at hsr
    linarith
  rw [infHorizonReturn_apply]; simp only [brownianTwoActionMDP_reward]
  rw [hrew, integral_witnessAction_phase_one hγ0 hh x ω, hI₂, singlePhaseBrownianFunctional_apply,
    one_mul, show x 0 / (-Real.log γ) = (1 / (-Real.log γ)) * x 0 by ring, ← hbase]
  ring

/-- Shorthand for the infinite-horizon policy return distribution `η(t, x)`. -/
def witnessInfReturnDist (T γ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) → Measure ℝ :=
  infReturnDist (multiWienerMeasure (Fin 1)) (brownianTwoActionMDP T γ).reward γ
    witnessPolicyProcess

theorem witnessInfReturnDist_def (T γ : ℝ) :
    witnessInfReturnDist T γ = infReturnDist (multiWienerMeasure (Fin 1))
      (brownianTwoActionMDP T γ).reward γ witnessPolicyProcess := by rfl

@[simp, grind =] theorem witnessInfReturnDist_apply (T γ t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessInfReturnDist T γ t x = infReturnDist (multiWienerMeasure (Fin 1))
      (brownianTwoActionMDP T γ).reward γ witnessPolicyProcess t x := by rfl

/-- Shorthand for the infinite-horizon action-return distribution `ζ_h(t, x, a)`. -/
def witnessInfActionReturnDist (T γ h : ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → Measure ℝ :=
  infActionReturnDist (multiWienerMeasure (Fin 1)) (brownianTwoActionMDP T γ).reward γ
    (fun t' x' a ↦ witnessActionProcess t' h x' a)

theorem witnessInfActionReturnDist_def (T γ h : ℝ) :
    witnessInfActionReturnDist T γ h = infActionReturnDist (multiWienerMeasure (Fin 1))
      (brownianTwoActionMDP T γ).reward γ (fun t' x' a ↦ witnessActionProcess t' h x' a) := by
  rfl

@[simp, grind =] theorem witnessInfActionReturnDist_apply (T γ h t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    witnessInfActionReturnDist T γ h t x a = infActionReturnDist (multiWienerMeasure (Fin 1))
      (brownianTwoActionMDP T γ).reward γ (fun t' x' a' ↦ witnessActionProcess t' h x' a')
      t x a := by rfl

/-- The infinite-horizon policy return distribution under `alwaysZeroPolicy` is
`Measure.dirac (x 0 / (-Real.log γ))`. -/
theorem infReturnDist_witnessPolicyProcess (T γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    infReturnDist (multiWienerMeasure (Fin 1)) (brownianTwoActionMDP T γ).reward γ
        witnessPolicyProcess t x = Measure.dirac (x 0 / (-Real.log γ)) := by
  have hfn : (fun ω ↦ infHorizonReturn (brownianTwoActionMDP T γ).reward γ
      (witnessPolicyProcess t x) t ω) = fun _ ↦ x 0 / (-Real.log γ) :=
    funext (infHorizonReturn_witnessPolicyProcess T γ (hγ0 := hγ0) hγ1 t x)
  rw [infReturnDist_apply, hfn, Measure.map_const, measure_univ, one_smul]

/-- The infinite-horizon action-return distribution at `a = 0` under `alwaysZeroPolicy` is
`Measure.dirac (x 0 / (-Real.log γ))`. -/
theorem infActionReturnDist_witnessActionProcess_zero (T γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    infActionReturnDist (multiWienerMeasure (Fin 1)) (brownianTwoActionMDP T γ).reward γ
        (fun t' x' a ↦ witnessActionProcess t' h x' a) t x 0 =
      Measure.dirac (x 0 / (-Real.log γ)) := by
  have hfn : (fun ω ↦ infHorizonReturn (brownianTwoActionMDP T γ).reward γ
      (witnessActionProcess t h x 0) t ω) = fun _ ↦ x 0 / (-Real.log γ) :=
    funext (infHorizonReturn_witnessActionProcess_zero T γ (hγ0 := hγ0) hγ1 t h x)
  rw [infActionReturnDist_apply, hfn, Measure.map_const, measure_univ, one_smul]

/-- Exact Gaussian law of the infinite-horizon action-return distribution at `a = 1`. -/
theorem infActionReturnDist_witnessActionProcess_one (T : ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin 1)) :
    infActionReturnDist (multiWienerMeasure (Fin 1)) (brownianTwoActionMDP T γ).reward γ
        (fun t' x' a ↦ witnessActionProcess t' h x' a) t x 1 =
      gaussianReal (x 0 / (-Real.log γ))
        (singlePhaseBrownianVar γ 1 (γ ^ h / (-Real.log γ)) h).toNNReal := by
  have hlaw := hasLaw_add_const_singlePhaseBrownianFunctional
    (x 0 / (-Real.log γ)) 1 1 (γ ^ h / (-Real.log γ)) hγ0 ht hh
  rw [one_pow, one_mul] at hlaw
  have hfn : (fun ω ↦ infHorizonReturn (brownianTwoActionMDP T γ).reward γ
      (witnessActionProcess t h x 1) t ω) = fun ω ↦ x 0 / (-Real.log γ) +
        1 * singlePhaseBrownianFunctional γ 1 (γ ^ h / (-Real.log γ)) t h ω :=
    funext fun ω ↦ by rw [one_mul, infHorizonReturn_witnessActionProcess_one T hγ0 hγ1 t hh x ω]
  rw [infActionReturnDist_apply, hfn, hlaw.map_eq]

/-- **Infinite-horizon action `a = 0` degeneracy under `alwaysZeroPolicy`**. -/
theorem wassersteinDist_infHorizon_brownianTwoActionMDP_zero_eq_zero (T : ℝ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (p t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    wassersteinDist p
      (infActionReturnDist (multiWienerMeasure (Fin 1)) (brownianTwoActionMDP T γ).reward γ
        (fun t' x' a ↦ witnessActionProcess t' h x' a) t x 0)
      (infReturnDist (multiWienerMeasure (Fin 1)) (brownianTwoActionMDP T γ).reward γ
        witnessPolicyProcess t x) = 0 := by
  rw [infActionReturnDist_witnessActionProcess_zero T γ hγ0 hγ1,
    infReturnDist_witnessPolicyProcess T γ hγ0 hγ1, wassersteinDist_self]

theorem witnessInfReturnDist_eq (T γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    witnessInfReturnDist T γ t x = Measure.dirac (x 0 / (-Real.log γ)) :=
  infReturnDist_witnessPolicyProcess T γ hγ0 hγ1 t x

theorem witnessInfActionReturnDist_zero (T γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (t h : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    witnessInfActionReturnDist T γ h t x 0 = Measure.dirac (x 0 / (-Real.log γ)) :=
  infActionReturnDist_witnessActionProcess_zero T γ hγ0 hγ1 t h x

theorem witnessInfActionReturnDist_one (T : ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessInfActionReturnDist T γ h t x 1 = gaussianReal (x 0 / (-Real.log γ))
      (singlePhaseBrownianVar γ 1 (γ ^ h / (-Real.log γ)) h).toNNReal :=
  infActionReturnDist_witnessActionProcess_one T hγ0 hγ1 ht hh x

end InfiniteHorizonReturnLaws

/-! ### 4. Theorems 3.6 and 4.5: Action Gap Lower Bounds, Upper Bounds, and Regimes -/

section ActionGapTheorems

private lemma sqrt_mul_rpow_half_le_gaussianReal_dirac {μ v c : ℝ} (hc : 0 ≤ c) {h : ℝ}
    (hh : 0 ≤ h) (hv : c ^ 2 * h ≤ v) {p : ℝ} (hp : 1 ≤ p) :
    √(2 / Real.pi) * c * h ^ (1 / 2 : ℝ) ≤
      wassersteinDist p (gaussianReal μ v.toNNReal) (Measure.dirac μ) := by
  have hv0 : 0 ≤ v := (mul_nonneg (sq_nonneg c) hh).trans hv
  have hsqrt_le : c * h ^ (1 / 2 : ℝ) ≤ √((v.toNNReal : ℝ≥0) : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c),
      Real.coe_toNNReal v hv0]
    exact Real.sqrt_le_sqrt hv
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)).trans
    (sqrt_le_wassersteinDist_gaussianReal_dirac μ μ v.toNNReal hp)

private lemma gaussianReal_dirac_le_sqrt_mul_rpow_half {μ v C h : ℝ} (hC : 0 ≤ C)
    (hv0 : 0 ≤ v) (hv : v ≤ C * h) {p : ℝ} (hp : 1 ≤ p) :
    wassersteinDist p (gaussianReal μ v.toNNReal) (Measure.dirac μ) ≤
      √C * wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) * h ^ (1 / 2 : ℝ) := by
  have hsqrt_le : √((v.toNNReal : ℝ≥0) : ℝ) ≤ √C * h ^ (1 / 2 : ℝ) := by
    rw [Real.coe_toNNReal v hv0, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt hv
  rw [wassersteinDist_gaussianReal_dirac_self μ v.toNNReal hp, mul_right_comm]
  exact mul_le_mul_of_nonneg_right hsqrt_le (wassersteinDist_nonneg _ _ _)

private lemma wpActionGap_witness_eq_one_dirac {T X : Type*} (p : ℝ)
    (ζ : T → X → Fin 2 → Measure ℝ) (η : T → X → Measure ℝ) (t : T) (x : X)
    (h0 : ζ t x 0 = η t x) : wpActionGap p ζ t x = wassersteinDist p (ζ t x 1) (η t x) := by
  rw [wpActionGap_def, distActionGap_fin_two _ ζ t x (wassersteinDist_comm p _ _), h0,
    wassersteinDist_comm]

private lemma wpActionGap_dirac_gaussian_ge {T X : Type*} {p h : ℝ} (hp : 1 ≤ p)
    (hh : 0 ≤ h) (ζ : T → X → Fin 2 → Measure ℝ) (η : T → X → Measure ℝ) (t : T) (x : X)
    {μ v c : ℝ} (hc : 0 ≤ c) (hv : c ^ 2 * h ≤ v) (h0 : ζ t x 0 = Measure.dirac μ)
    (hη : η t x = Measure.dirac μ) (h1 : ζ t x 1 = gaussianReal μ v.toNNReal) :
    √(2 / Real.pi) * c * h ^ (1 / 2 : ℝ) ≤ wpActionGap p ζ t x := by
  rw [wpActionGap_witness_eq_one_dirac p ζ η t x (h0.trans hη.symm), h1, hη]
  exact sqrt_mul_rpow_half_le_gaussianReal_dirac hc hh hv hp

private lemma wpActionGap_dirac_gaussian_le {T X : Type*} {p h C : ℝ} (hp : 1 ≤ p)
    (hC : 0 ≤ C) (ζ : T → X → Fin 2 → Measure ℝ) (η : T → X → Measure ℝ) (t : T) (x : X)
    {μ v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ C * h) (h0 : ζ t x 0 = Measure.dirac μ)
    (hη : η t x = Measure.dirac μ) (h1 : ζ t x 1 = gaussianReal μ v.toNNReal) :
    wpActionGap p ζ t x ≤
      √C * wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) * h ^ (1 / 2 : ℝ) := by
  rw [wpActionGap_witness_eq_one_dirac p ζ η t x (h0.trans hη.symm), h1, hη]
  exact gaussianReal_dirac_le_sqrt_mul_rpow_half hC hv0 hv hp

private lemma mul_rpow_neg_mul_rpow_half {c h : ℝ} (hh : 0 < h) (q : ℝ) :
    h ^ (-q) * (c * h ^ (1 / 2 : ℝ)) = c * h ^ (1 / 2 - q) := by
  rw [mul_left_comm, ← Real.rpow_add hh]; congr 2; ring

private lemma wpActionGap_rescaled_dirac_gaussian {T X : Type*} {p h : ℝ} (hp : 1 ≤ p)
    (hh : 0 < h) (q : ℝ) (ζ : T → X → Fin 2 → Measure ℝ) (η : T → X → Measure ℝ) (t : T)
    (x : X) {μ v : ℝ} (h0 : ζ t x 0 = Measure.dirac μ) (hη : η t x = Measure.dirac μ)
    (h1 : ζ t x 1 = gaussianReal μ v.toNNReal) :
    wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q (ζ t' x' a) (η t' x')) t x =
      h ^ (-q) * wpActionGap p ζ t x := by
  have hprob : ∀ a : Fin 2, IsProbabilityMeasure (ζ t x a) := fun a ↦ by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    · rw [h0]; infer_instance
    · rw [h1]; infer_instance
  exact @wpActionGap_rescaledSuperiorityDist_of_monotoneOn _ _ _ _ _ _ hp hh q ζ η t x hprob
    fun a ↦ hη ▸ monotoneOn_quantile_sub_dirac (ζ t x a) μ

private lemma wpActionGap_rescaled_dirac_gaussian_ge {T X : Type*} {p h : ℝ} (hp : 1 ≤ p)
    (hh : 0 < h) (q : ℝ) (ζ : T → X → Fin 2 → Measure ℝ) (η : T → X → Measure ℝ) (t : T)
    (x : X) {μ v c : ℝ} (hc : 0 ≤ c) (hv : c ^ 2 * h ≤ v) (h0 : ζ t x 0 = Measure.dirac μ)
    (hη : η t x = Measure.dirac μ) (h1 : ζ t x 1 = gaussianReal μ v.toNNReal) :
    √(2 / Real.pi) * c * h ^ (1 / 2 - q) ≤
      wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q (ζ t' x' a) (η t' x')) t x := by
  rw [wpActionGap_rescaled_dirac_gaussian hp hh q ζ η t x h0 hη h1,
    ← mul_rpow_neg_mul_rpow_half hh q]
  exact mul_le_mul_of_nonneg_left
    (wpActionGap_dirac_gaussian_ge hp hh.le ζ η t x hc hv h0 hη h1) (Real.rpow_nonneg hh.le (-q))

private lemma wpActionGap_rescaled_dirac_gaussian_le {T X : Type*} {p h : ℝ} (hp : 1 ≤ p)
    (hh : 0 < h) (q : ℝ) (ζ : T → X → Fin 2 → Measure ℝ) (η : T → X → Measure ℝ) (t : T)
    (x : X) {μ v C : ℝ} (hC : 0 ≤ C) (hv0 : 0 ≤ v) (hv : v ≤ C * h)
    (h0 : ζ t x 0 = Measure.dirac μ) (hη : η t x = Measure.dirac μ)
    (h1 : ζ t x 1 = gaussianReal μ v.toNNReal) :
    wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q (ζ t' x' a) (η t' x')) t x ≤
      √C * wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) * h ^ (1 / 2 - q) := by
  rw [wpActionGap_rescaled_dirac_gaussian hp hh q ζ η t x h0 hη h1,
    ← mul_rpow_neg_mul_rpow_half hh q]
  exact mul_le_mul_of_nonneg_left
    (wpActionGap_dirac_gaussian_le hp hC ζ η t x hv0 hv h0 hη h1) (Real.rpow_nonneg hh.le (-q))

private lemma singlePhaseBrownianVar_ge_sq_mul {γ c₀ c h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc0 : 0 ≤ c₀) (hcc : c₀ ≤ c) (hh : 0 ≤ h) :
    c₀ ^ 2 * h ≤ singlePhaseBrownianVar γ 1 c h := by
  have hvar := le_singlePhaseBrownianVar_of_nonneg hγ0 hγ1 (hc0.trans hcc) hh
  have hmul := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hcc 2) hh
  have hterm : 0 ≤ γ ^ (2 * h) * (h ^ 3 / 3) := by positivity
  linarith

private lemma singlePhaseBrownianVar_one_le_of_le {γ c C H h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hc0 : 0 ≤ c) (hcC : c ≤ C) (hh0 : 0 ≤ h) (hhH : h ≤ H) :
    singlePhaseBrownianVar γ 1 c h ≤ (H ^ 2 / 3 + C * H + C ^ 2) * h := by
  have h0 : (1 : ℝ) ^ 2 * (∫ u in (0 : ℝ)..h, ∫ v in (0 : ℝ)..h, γ ^ u * γ ^ v * min u v) ≤
      h ^ 3 / 3 := by
    simpa [singlePhaseBrownianVar_apply] using singlePhaseBrownianVar_one_zero_le hγ0 hγ1 hh0
  have h1 : h ^ 3 / 3 ≤ (H ^ 2 / 3) * h := by
    rw [show h ^ 3 / 3 = (h ^ 2 / 3) * h by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hh0 hhH 2) (by norm_num)) hh0
  have hcross : ∫ u in (0 : ℝ)..h, γ ^ u * u ≤ h ^ 2 / 2 := by
    have hle := intervalIntegral.integral_mono_on hh0
      (((continuous_const.rpow continuous_id fun _ ↦ Or.inl hγ0.ne').mul
        continuous_id).intervalIntegrable (μ := volume) 0 h)
      ((continuous_id : Continuous fun u : ℝ ↦ u).intervalIntegrable (μ := volume) 0 h)
      fun u hu ↦ mul_le_of_le_one_left hu.1 (Real.rpow_le_one hγ0.le hγ1 hu.1)
    simpa [integral_id] using hle
  have h2 : 2 * 1 * c * (∫ u in (0 : ℝ)..h, γ ^ u * u) ≤ C * H * h :=
    (mul_le_mul_of_nonneg_left hcross (by positivity)).trans (by
      rw [show 2 * 1 * c * (h ^ 2 / 2) = c * h * h by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hcC hhH hh0 (hc0.trans hcC)) hh0)
  have h3 : c ^ 2 * h ≤ C ^ 2 * h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hcC 2) hh0
  rw [singlePhaseBrownianVar_apply]; linarith

private lemma tendsto_wpActionGap_lt_half_of_bound {f : ℝ → ℝ} {C H q : ℝ} (hH : 0 < H)
    (hq : q < 1 / 2) (hf0 : ∀ h, 0 ≤ f h)
    (hf : ∀ h ∈ Set.Ioc (0 : ℝ) H, f h ≤ C * h ^ (1 / 2 - q)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hpos : 0 < (1 / 2 - q : ℝ) := by linarith
  have hcont := (Real.continuousAt_rpow_const 0 (1 / 2 - q) (Or.inr hpos.le)).tendsto
  rw [Real.zero_rpow hpos.ne'] at hcont
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using (hcont.mono_left nhdsWithin_le_nhds).const_mul C)
    (Filter.Eventually.of_forall hf0)
    (Filter.Eventually.mono (inter_mem_nhdsWithin _ (Iic_mem_nhds hH)) hf)

private lemma tendsto_wpActionGap_half_lt_of_bound {f : ℝ → ℝ} {c H q : ℝ} (hc : 0 < c)
    (hH : 0 < H) (hq : 1 / 2 < q)
    (hf : ∀ h ∈ Set.Ioc (0 : ℝ) H, c * h ^ (1 / 2 - q) ≤ f h) :
    Tendsto f (𝓝[>] 0) atTop :=
  tendsto_atTop_mono' _ (Filter.Eventually.mono (inter_mem_nhdsWithin _ (Iic_mem_nhds hH)) hf)
    ((tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop hc)

/-! #### Case 1: Finite Horizon `γ = 1` -/

/-- Variance lower bound in Case 1 (`γ = 1`). -/
theorem singlePhaseBrownianVar_witness_one_ge {T t h : ℝ} (htT : t < T) (hh : 0 ≤ h)
    (hhT : h ≤ T - t) :
    ((T - t) / 2) ^ 2 * h ≤ singlePhaseBrownianVar 1 1 (witnessPhaseCoeff T 1 t h) h := by
  rw [witnessPhaseCoeff_one, singlePhaseBrownianVar_one_eq_sq_add 1 (T - t - h) hh]
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
    (by linarith : (T - t) / 2 ≤ 1 * h / 2 + (T - t - h)) 2) hh
  linarith [show (0 : ℝ) ≤ (1 : ℝ) ^ 2 * h ^ 3 / 12 by positivity]

/-- Variance upper bound in Case 1 (`γ = 1`). -/
theorem singlePhaseBrownianVar_witness_one_le {T t h : ℝ} (htT : t < T) (hh : 0 ≤ h)
    (hhT : h ≤ T - t) :
    singlePhaseBrownianVar 1 1 (witnessPhaseCoeff T 1 t h) h ≤
      (13 / 12 : ℝ) * (T - t) ^ 2 * h := by
  rw [witnessPhaseCoeff_one, singlePhaseBrownianVar_one_eq_sq_add 1 (T - t - h) hh]
  have h1 : (1 * h / 2 + (T - t - h)) ^ 2 * h ≤ (T - t) ^ 2 * h :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hh
  have h2 : (1 : ℝ) ^ 2 * h ^ 3 / 12 ≤ (T - t) ^ 2 * h / 12 := by
    rw [one_pow, one_mul, show h ^ 3 = h ^ 2 * h by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hhT 2) hh) (by norm_num)
  linarith

/-- **Theorem 3.6 (Case 1, `γ = 1`, `a = 1`)**:
`√(2/π) * ((T - t)/2) * h^{1/2} ≤ W_p(ζ_h(t, x, 1), η(t, x))`. -/
theorem wassersteinDist_witness_one_ge {T t h p : ℝ} (ht : 0 ≤ t) (htT : t < T) (hh : 0 ≤ h)
    (hhT : h ≤ T - t) (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin 1)) :
    √(2 / Real.pi) * ((T - t) / 2) * h ^ (1 / 2 : ℝ) ≤
      wassersteinDist p (witnessActionReturnDist T 1 h t x 1) (witnessReturnDist T 1 t x) := by
  rw [witnessActionReturnDist_one zero_lt_one ht hh (by linarith) x, witnessReturnDist_eq]
  exact sqrt_mul_rpow_half_le_gaussianReal_dirac (by linarith) hh
    (singlePhaseBrownianVar_witness_one_ge htT hh hhT) hp

/-- **Theorem 3.6 (Case 1, `γ = 1`)**: `√(2/π) * ((T - t)/2) * h^{1/2} ≤ Gap_p(ζ_h, t, x)`. -/
theorem wpActionGap_witness_one_ge {T t h p : ℝ} (ht : 0 ≤ t) (htT : t < T) (hh : 0 ≤ h)
    (hhT : h ≤ T - t) (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin 1)) :
    √(2 / Real.pi) * ((T - t) / 2) * h ^ (1 / 2 : ℝ) ≤
      wpActionGap p (witnessActionReturnDist T 1 h) t x :=
  wpActionGap_dirac_gaussian_ge hp hh _ (witnessReturnDist T 1) t x (by linarith)
    (singlePhaseBrownianVar_witness_one_ge htT hh hhT) (witnessActionReturnDist_zero T 1 t h x)
    (witnessReturnDist_eq T 1 t x) (witnessActionReturnDist_one zero_lt_one ht hh (by linarith) x)

/-- Matching `O(h^{1/2})` upper bound on `Gap_p(ζ_h, t, x)` in Case 1 (`γ = 1`). -/
theorem wpActionGap_witness_one_le {T t h p : ℝ} (ht : 0 ≤ t) (htT : t < T) (hh : 0 ≤ h)
    (hhT : h ≤ T - t) (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin 1)) :
    wpActionGap p (witnessActionReturnDist T 1 h) t x ≤
      √((13 / 12 : ℝ) * (T - t) ^ 2) *
        wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) * h ^ (1 / 2 : ℝ) :=
  wpActionGap_dirac_gaussian_le hp (by positivity) _ (witnessReturnDist T 1) t x
    (singlePhaseBrownianVar_nonneg zero_lt_one hh 1 _)
    (singlePhaseBrownianVar_witness_one_le htT hh hhT) (witnessActionReturnDist_zero T 1 t h x)
    (witnessReturnDist_eq T 1 t x) (witnessActionReturnDist_one zero_lt_one ht hh (by linarith) x)

/-- **Theorem 4.5 (Case 1, `γ = 1`)**: `c(T, t) * h^{1/2 - q} ≤ Gap_p(ψ_{h, q}, t, x)`. -/
theorem wpActionGap_rescaledSuperiorityDist_witness_one_ge {T t h p : ℝ} (q : ℝ)
    (ht : 0 ≤ t) (htT : t < T) (hh : 0 < h) (hhT : h ≤ T - t) (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 1)) :
    √(2 / Real.pi) * ((T - t) / 2) * h ^ (1 / 2 - q) ≤
      wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (witnessActionReturnDist T 1 h t' x' a) (witnessReturnDist T 1 t' x')) t x :=
  wpActionGap_rescaled_dirac_gaussian_ge hp hh q _ (witnessReturnDist T 1) t x (by linarith)
    (singlePhaseBrownianVar_witness_one_ge htT hh.le hhT) (witnessActionReturnDist_zero T 1 t h x)
    (witnessReturnDist_eq T 1 t x)
    (witnessActionReturnDist_one zero_lt_one ht hh.le (by linarith) x)

/-- Matching `O(h^{1/2 - q})` upper bound in Case 1 (`γ = 1`). -/
theorem wpActionGap_rescaledSuperiorityDist_witness_one_le {T t h p : ℝ} (q : ℝ)
    (ht : 0 ≤ t) (htT : t < T) (hh : 0 < h) (hhT : h ≤ T - t) (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 1)) :
    wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (witnessActionReturnDist T 1 h t' x' a) (witnessReturnDist T 1 t' x')) t x ≤
      √((13 / 12 : ℝ) * (T - t) ^ 2) *
        wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) * h ^ (1 / 2 - q) :=
  wpActionGap_rescaled_dirac_gaussian_le hp hh q _ (witnessReturnDist T 1) t x (by positivity)
    (singlePhaseBrownianVar_nonneg zero_lt_one hh.le 1 _)
    (singlePhaseBrownianVar_witness_one_le htT hh.le hhT) (witnessActionReturnDist_zero T 1 t h x)
    (witnessReturnDist_eq T 1 t x)
    (witnessActionReturnDist_one zero_lt_one ht hh.le (by linarith) x)

/-! #### Case 2A: Finite Horizon `γ ∈ (0, 1)` -/

/-- Variance lower bound in finite-horizon Case 2 (`0 < γ < 1`, `0 ≤ h ≤ (T - t) / 2`). -/
theorem singlePhaseBrownianVar_witness_finite_lt_one_ge {T γ t h : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (htT : t < T) (hh : 0 ≤ h) (hhT : h ≤ (T - t) / 2) :
    ((γ ^ ((T - t) / 2) - γ ^ (T - t)) / (-Real.log γ)) ^ 2 * h ≤
      singlePhaseBrownianVar γ 1 (witnessPhaseCoeff T γ t h) h :=
  singlePhaseBrownianVar_ge_sq_mul hγ0 hγ1.le
    (witnessPhaseCoeff_lower_pos hγ0 hγ1 htT).le (le_witnessPhaseCoeff_of_lt_one hγ0 hγ1 hhT) hh

/-- Variance upper bound in finite-horizon Case 2 (`0 < γ < 1`, `0 ≤ h ≤ (T - t) / 2`). -/
theorem singlePhaseBrownianVar_witness_finite_lt_one_le {T γ t h : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (htT : t < T) (hh : 0 ≤ h) (hhT : h ≤ (T - t) / 2) :
    singlePhaseBrownianVar γ 1 (witnessPhaseCoeff T γ t h) h ≤
      ((T - t) ^ 2 / 3 + witnessPhaseCoeff T γ t 0 * (T - t) +
        (witnessPhaseCoeff T γ t 0) ^ 2) * h :=
  singlePhaseBrownianVar_one_le_of_le hγ0 hγ1.le
    ((witnessPhaseCoeff_lower_pos hγ0 hγ1 htT).le.trans
      (le_witnessPhaseCoeff_of_lt_one hγ0 hγ1 hhT))
    (witnessPhaseCoeff_le_zero (T := T) (t := t) hγ0 hγ1 hh) hh (by linarith)

/-- **Theorem 3.6 (Case 2A, finite horizon `0 < γ < 1`, `a = 1`)**. -/
theorem wassersteinDist_witness_finite_lt_one_ge {T γ t h p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ht : 0 ≤ t) (htT : t < T) (hh : 0 ≤ h) (hhT : h ≤ (T - t) / 2) (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 1)) :
    √(2 / Real.pi) * ((γ ^ ((T - t) / 2) - γ ^ (T - t)) / (-Real.log γ)) * h ^ (1 / 2 : ℝ) ≤
      wassersteinDist p (witnessActionReturnDist T γ h t x 1) (witnessReturnDist T γ t x) := by
  rw [witnessActionReturnDist_one hγ0 ht hh (by linarith) x, witnessReturnDist_eq]
  exact sqrt_mul_rpow_half_le_gaussianReal_dirac (witnessPhaseCoeff_lower_pos hγ0 hγ1 htT).le hh
    (singlePhaseBrownianVar_witness_finite_lt_one_ge hγ0 hγ1 htT hh hhT) hp

/-- **Theorem 3.6 (Case 2A, finite horizon `0 < γ < 1`)**: lower bound on `Gap_p(ζ_h, t, x)`. -/
theorem wpActionGap_witness_finite_lt_one_ge {T γ t h p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ht : 0 ≤ t) (htT : t < T) (hh : 0 ≤ h) (hhT : h ≤ (T - t) / 2) (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 1)) :
    √(2 / Real.pi) * ((γ ^ ((T - t) / 2) - γ ^ (T - t)) / (-Real.log γ)) * h ^ (1 / 2 : ℝ) ≤
      wpActionGap p (witnessActionReturnDist T γ h) t x :=
  wpActionGap_dirac_gaussian_ge hp hh _ (witnessReturnDist T γ) t x
    (witnessPhaseCoeff_lower_pos hγ0 hγ1 htT).le
    (singlePhaseBrownianVar_witness_finite_lt_one_ge hγ0 hγ1 htT hh hhT)
    (witnessActionReturnDist_zero T γ t h x) (witnessReturnDist_eq T γ t x)
    (witnessActionReturnDist_one hγ0 ht hh (by linarith) x)

/-- Matching `O(h^{1/2})` upper bound in finite-horizon Case 2 (`0 < γ < 1`). -/
theorem wpActionGap_witness_finite_lt_one_le {T γ t h p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ht : 0 ≤ t) (htT : t < T) (hh : 0 ≤ h) (hhT : h ≤ (T - t) / 2) (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 1)) :
    wpActionGap p (witnessActionReturnDist T γ h) t x ≤
      √((T - t) ^ 2 / 3 + witnessPhaseCoeff T γ t 0 * (T - t) +
          (witnessPhaseCoeff T γ t 0) ^ 2) *
        wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) * h ^ (1 / 2 : ℝ) := by
  have hc0 := witnessPhaseCoeff_nonneg hγ0 (by linarith : t + 0 ≤ T)
  exact wpActionGap_dirac_gaussian_le hp (by positivity) _ (witnessReturnDist T γ) t x
    (singlePhaseBrownianVar_nonneg hγ0 hh 1 _)
    (singlePhaseBrownianVar_witness_finite_lt_one_le hγ0 hγ1 htT hh hhT)
    (witnessActionReturnDist_zero T γ t h x) (witnessReturnDist_eq T γ t x)
    (witnessActionReturnDist_one hγ0 ht hh (by linarith) x)

/-- **Theorem 4.5 (Case 2A, finite horizon `0 < γ < 1`)**: lower bound `c * h^{1/2 - q} ≤ Gap_p`. -/
theorem wpActionGap_rescaledSuperiorityDist_witness_finite_lt_one_ge {T γ t h p : ℝ} (q : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 ≤ t) (htT : t < T) (hh : 0 < h)
    (hhT : h ≤ (T - t) / 2) (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin 1)) :
    √(2 / Real.pi) * ((γ ^ ((T - t) / 2) - γ ^ (T - t)) / (-Real.log γ)) * h ^ (1 / 2 - q) ≤
      wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (witnessActionReturnDist T γ h t' x' a) (witnessReturnDist T γ t' x')) t x :=
  wpActionGap_rescaled_dirac_gaussian_ge hp hh q _ (witnessReturnDist T γ) t x
    (witnessPhaseCoeff_lower_pos hγ0 hγ1 htT).le
    (singlePhaseBrownianVar_witness_finite_lt_one_ge hγ0 hγ1 htT hh.le hhT)
    (witnessActionReturnDist_zero T γ t h x) (witnessReturnDist_eq T γ t x)
    (witnessActionReturnDist_one hγ0 ht hh.le (by linarith) x)

/-- Matching `O(h^{1/2 - q})` upper bound in finite-horizon Case 2 (`0 < γ < 1`). -/
theorem wpActionGap_rescaledSuperiorityDist_witness_finite_lt_one_le {T γ t h p : ℝ} (q : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 ≤ t) (htT : t < T) (hh : 0 < h)
    (hhT : h ≤ (T - t) / 2) (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin 1)) :
    wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (witnessActionReturnDist T γ h t' x' a) (witnessReturnDist T γ t' x')) t x ≤
      √((T - t) ^ 2 / 3 + witnessPhaseCoeff T γ t 0 * (T - t) +
          (witnessPhaseCoeff T γ t 0) ^ 2) *
        wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) * h ^ (1 / 2 - q) := by
  have hc0 := witnessPhaseCoeff_nonneg hγ0 (by linarith : t + 0 ≤ T)
  exact wpActionGap_rescaled_dirac_gaussian_le hp hh q _ (witnessReturnDist T γ) t x
    (by positivity) (singlePhaseBrownianVar_nonneg hγ0 hh.le 1 _)
    (singlePhaseBrownianVar_witness_finite_lt_one_le hγ0 hγ1 htT hh.le hhT)
    (witnessActionReturnDist_zero T γ t h x) (witnessReturnDist_eq T γ t x)
    (witnessActionReturnDist_one hγ0 ht hh.le (by linarith) x)

/-! #### Case 2B: Infinite Horizon `γ ∈ (0, 1)` (Uniform in `t ≥ 0` and `x`) -/

/-- Positivity of `γ / (-Real.log γ)` when `0 < γ < 1`. -/
theorem div_neg_log_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) : 0 < γ / (-Real.log γ) :=
  div_pos hγ0 (neg_pos.mpr (Real.log_neg hγ0 hγ1))

/-- Uniform lower bound `γ / (-Real.log γ) ≤ γ ^ h / (-Real.log γ)` for `0 < γ < 1`, `h ≤ 1`. -/
theorem div_neg_log_le_rpow {γ h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hh : h ≤ 1) :
    γ / (-Real.log γ) ≤ γ ^ h / (-Real.log γ) :=
  div_le_div_of_nonneg_right (by simpa [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge hγ0 hγ1.le hh) (neg_pos.mpr (Real.log_neg hγ0 hγ1)).le

/-- Variance lower bound in the infinite-horizon case (`0 < γ < 1`, `0 ≤ h ≤ 1`). -/
theorem singlePhaseBrownianVar_witness_infHorizon_ge {γ h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (γ / (-Real.log γ)) ^ 2 * h ≤ singlePhaseBrownianVar γ 1 (γ ^ h / (-Real.log γ)) h :=
  singlePhaseBrownianVar_ge_sq_mul hγ0 hγ1.le (div_neg_log_pos hγ0 hγ1).le
    (div_neg_log_le_rpow hγ0 hγ1 hh1) hh0

/-- Uniform variance upper bound in the infinite-horizon case (`0 < γ < 1`, `0 ≤ h ≤ 1`). -/
theorem singlePhaseBrownianVar_witness_infHorizon_le {γ h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    singlePhaseBrownianVar γ 1 (γ ^ h / (-Real.log γ)) h ≤
      (1 / 3 + 1 / (-Real.log γ) + 1 / (-Real.log γ) ^ 2) * h := by
  have hlog : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ0 hγ1)
  have hle := singlePhaseBrownianVar_one_le_of_le hγ0 hγ1.le
    (div_nonneg (Real.rpow_nonneg hγ0.le h) hlog.le)
    (div_le_div_of_nonneg_right (Real.rpow_le_one hγ0.le hγ1.le hh0) hlog.le) hh0 hh1
  rwa [one_pow, mul_one, _root_.one_div_pow] at hle

/-- **Theorem 3.6 (Case 2B, infinite horizon `0 < γ < 1`, `a = 1`)**: uniform-in-`(t, x)`
lower bound `√(2/π) * (γ / (-log γ)) * h^{1/2} ≤ W_p(ζ_h(t, x, 1), η(t, x))`. -/
theorem wassersteinDist_witness_infHorizon_ge (T : ℝ) {γ t h p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ht : 0 ≤ t) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin 1)) :
    √(2 / Real.pi) * (γ / (-Real.log γ)) * h ^ (1 / 2 : ℝ) ≤
      wassersteinDist p (witnessInfActionReturnDist T γ h t x 1)
        (witnessInfReturnDist T γ t x) := by
  rw [witnessInfActionReturnDist_one T hγ0 hγ1 ht hh0 x,
    witnessInfReturnDist_eq T γ hγ0 hγ1 t x]
  exact sqrt_mul_rpow_half_le_gaussianReal_dirac (div_neg_log_pos hγ0 hγ1).le hh0
    (singlePhaseBrownianVar_witness_infHorizon_ge hγ0 hγ1 hh0 hh1) hp

/-- **Theorem 3.6 (Case 2B, infinite horizon `0 < γ < 1`)**: uniform-in-`(t, x)` lower bound. -/
theorem wpActionGap_witness_infHorizon_ge (T : ℝ) {γ t h p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ht : 0 ≤ t) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin 1)) :
    √(2 / Real.pi) * (γ / (-Real.log γ)) * h ^ (1 / 2 : ℝ) ≤
      wpActionGap p (witnessInfActionReturnDist T γ h) t x :=
  wpActionGap_dirac_gaussian_ge hp hh0 _ (witnessInfReturnDist T γ) t x
    (div_neg_log_pos hγ0 hγ1).le (singlePhaseBrownianVar_witness_infHorizon_ge hγ0 hγ1 hh0 hh1)
    (witnessInfActionReturnDist_zero T γ hγ0 hγ1 t h x) (witnessInfReturnDist_eq T γ hγ0 hγ1 t x)
    (witnessInfActionReturnDist_one T hγ0 hγ1 ht hh0 x)

/-- Uniform-in-`(t, x)` upper bound `O(h^{1/2})` in the infinite-horizon case (`0 < γ < 1`). -/
theorem wpActionGap_witness_infHorizon_le (T : ℝ) {γ t h p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ht : 0 ≤ t) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin 1)) :
    wpActionGap p (witnessInfActionReturnDist T γ h) t x ≤
      √(1 / 3 + 1 / (-Real.log γ) + 1 / (-Real.log γ) ^ 2) *
        wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) * h ^ (1 / 2 : ℝ) :=
  wpActionGap_dirac_gaussian_le hp
    (by have := neg_pos.mpr (Real.log_neg hγ0 hγ1); positivity)
    _ (witnessInfReturnDist T γ) t x (singlePhaseBrownianVar_nonneg hγ0 hh0 1 _)
    (singlePhaseBrownianVar_witness_infHorizon_le hγ0 hγ1 hh0 hh1)
    (witnessInfActionReturnDist_zero T γ hγ0 hγ1 t h x) (witnessInfReturnDist_eq T γ hγ0 hγ1 t x)
    (witnessInfActionReturnDist_one T hγ0 hγ1 ht hh0 x)

/-- **Theorem 4.5 (Case 2B, infinite horizon `0 < γ < 1`)**: uniform-in-`(t, x)` lower bound
`√(2/π) * (γ / (-log γ)) * h^{1/2 - q} ≤ Gap_p(ψ_{h, q}, t, x)`. -/
theorem wpActionGap_rescaledSuperiorityDist_witness_infHorizon_ge (T : ℝ) {γ t h p : ℝ} (q : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 ≤ t) (hh0 : 0 < h) (hh1 : h ≤ 1) (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 1)) :
    √(2 / Real.pi) * (γ / (-Real.log γ)) * h ^ (1 / 2 - q) ≤
      wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (witnessInfActionReturnDist T γ h t' x' a) (witnessInfReturnDist T γ t' x')) t x :=
  wpActionGap_rescaled_dirac_gaussian_ge hp hh0 q _ (witnessInfReturnDist T γ) t x
    (div_neg_log_pos hγ0 hγ1).le (singlePhaseBrownianVar_witness_infHorizon_ge hγ0 hγ1 hh0.le hh1)
    (witnessInfActionReturnDist_zero T γ hγ0 hγ1 t h x) (witnessInfReturnDist_eq T γ hγ0 hγ1 t x)
    (witnessInfActionReturnDist_one T hγ0 hγ1 ht hh0.le x)

/-- Uniform-in-`(t, x)` upper bound `O(h^{1/2 - q})` in the infinite-horizon case (`0 < γ < 1`). -/
theorem wpActionGap_rescaledSuperiorityDist_witness_infHorizon_le (T : ℝ) {γ t h p : ℝ} (q : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 ≤ t) (hh0 : 0 < h) (hh1 : h ≤ 1) (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 1)) :
    wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (witnessInfActionReturnDist T γ h t' x' a) (witnessInfReturnDist T γ t' x')) t x ≤
      √(1 / 3 + 1 / (-Real.log γ) + 1 / (-Real.log γ) ^ 2) *
        wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) * h ^ (1 / 2 - q) :=
  wpActionGap_rescaled_dirac_gaussian_le hp hh0 q _ (witnessInfReturnDist T γ) t x
    (by have := neg_pos.mpr (Real.log_neg hγ0 hγ1); positivity)
    (singlePhaseBrownianVar_nonneg hγ0 hh0.le 1 _)
    (singlePhaseBrownianVar_witness_infHorizon_le hγ0 hγ1 hh0.le hh1)
    (witnessInfActionReturnDist_zero T γ hγ0 hγ1 t h x) (witnessInfReturnDist_eq T γ hγ0 hγ1 t x)
    (witnessInfActionReturnDist_one T hγ0 hγ1 ht hh0.le x)

/-! #### Asymptotic Scaling Regimes of Theorem 4.5 (`q < 1/2`, `q = 1/2`, `q > 1/2`) -/

/-- **Theorem 4.5 regime `q < 1/2`** (infinite horizon): `Gap_p(ψ_{h, q}, t, x) → 0` as
`h ↓ 0`. -/
theorem tendsto_wpActionGap_rescaledSuperiorityDist_infHorizon_lt_half (T : ℝ) {γ t p q : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 ≤ t) (hp : 1 ≤ p) (hq : q < 1 / 2)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun h : ℝ ↦ wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (witnessInfActionReturnDist T γ h t' x' a) (witnessInfReturnDist T γ t' x')) t x)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_wpActionGap_lt_half_of_bound zero_lt_one hq (fun _ ↦ wpActionGap_nonneg _ _ _ _)
    fun _ hh ↦ wpActionGap_rescaledSuperiorityDist_witness_infHorizon_le T q hγ0 hγ1 ht hh.1 hh.2
      hp x

/-- **Theorem 4.5 regime `q = 1/2`** (infinite horizon): uniform positive lower & upper bounds. -/
theorem wpActionGap_rescaledSuperiorityDist_infHorizon_half (T : ℝ) {γ t h p : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 ≤ t) (hh0 : 0 < h) (hh1 : h ≤ 1) (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 1)) :
    0 < √(2 / Real.pi) * (γ / (-Real.log γ)) ∧
      √(2 / Real.pi) * (γ / (-Real.log γ)) ≤
        wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h (1 / 2)
          (witnessInfActionReturnDist T γ h t' x' a) (witnessInfReturnDist T γ t' x')) t x ∧
      wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h (1 / 2)
          (witnessInfActionReturnDist T γ h t' x' a) (witnessInfReturnDist T γ t' x')) t x ≤
        √(1 / 3 + 1 / (-Real.log γ) + 1 / (-Real.log γ) ^ 2) *
          wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) := by
  have hlo := wpActionGap_rescaledSuperiorityDist_witness_infHorizon_ge T (1 / 2) hγ0 hγ1 ht hh0 hh1
    hp x
  have hhi := wpActionGap_rescaledSuperiorityDist_witness_infHorizon_le T (1 / 2) hγ0 hγ1 ht hh0 hh1
    hp x
  simp only [sub_self, Real.rpow_zero, mul_one] at hlo hhi
  exact ⟨mul_pos (Real.sqrt_pos.mpr (by positivity)) (div_neg_log_pos hγ0 hγ1), hlo, hhi⟩

/-- **Theorem 4.5 regime `q > 1/2`** (infinite horizon): `Gap_p(ψ_{h, q}, t, x) → +∞` as
`h ↓ 0`. -/
theorem tendsto_wpActionGap_rescaledSuperiorityDist_infHorizon_half_lt (T : ℝ) {γ t p q : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 ≤ t) (hp : 1 ≤ p) (hq : 1 / 2 < q)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun h : ℝ ↦ wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (witnessInfActionReturnDist T γ h t' x' a) (witnessInfReturnDist T γ t' x')) t x)
      (𝓝[>] 0) atTop :=
  tendsto_wpActionGap_half_lt_of_bound
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (div_neg_log_pos hγ0 hγ1)) zero_lt_one hq
    fun _ hh ↦ wpActionGap_rescaledSuperiorityDist_witness_infHorizon_ge T q hγ0 hγ1 ht hh.1 hh.2
      hp x

/-- **Theorem 4.5 regime `q < 1/2`** (finite horizon `γ = 1`): `Gap_p(ψ_{h, q}, t, x) → 0` as
`h ↓ 0`. -/
theorem tendsto_wpActionGap_rescaledSuperiorityDist_one_lt_half {T t p q : ℝ}
    (ht : 0 ≤ t) (htT : t < T) (hp : 1 ≤ p) (hq : q < 1 / 2)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun h : ℝ ↦ wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (witnessActionReturnDist T 1 h t' x' a) (witnessReturnDist T 1 t' x')) t x)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_wpActionGap_lt_half_of_bound (sub_pos.mpr htT) hq (fun _ ↦ wpActionGap_nonneg _ _ _ _)
    fun _ hh ↦ wpActionGap_rescaledSuperiorityDist_witness_one_le q ht htT hh.1 hh.2 hp x

/-- **Theorem 4.5 regime `q = 1/2`** (finite horizon `γ = 1`): uniform bounds for
`0 < h ≤ T - t`. -/
theorem wpActionGap_rescaledSuperiorityDist_one_half {T t h p : ℝ}
    (ht : 0 ≤ t) (htT : t < T) (hh : 0 < h) (hhT : h ≤ T - t) (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 1)) :
    0 < √(2 / Real.pi) * ((T - t) / 2) ∧
      √(2 / Real.pi) * ((T - t) / 2) ≤
        wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h (1 / 2)
          (witnessActionReturnDist T 1 h t' x' a) (witnessReturnDist T 1 t' x')) t x ∧
      wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h (1 / 2)
          (witnessActionReturnDist T 1 h t' x' a) (witnessReturnDist T 1 t' x')) t x ≤
        √((13 / 12 : ℝ) * (T - t) ^ 2) *
          wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0) := by
  have hlo := wpActionGap_rescaledSuperiorityDist_witness_one_ge (1 / 2) ht htT hh hhT hp x
  have hhi := wpActionGap_rescaledSuperiorityDist_witness_one_le (1 / 2) ht htT hh hhT hp x
  simp only [sub_self, Real.rpow_zero, mul_one] at hlo hhi
  exact ⟨mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith), hlo, hhi⟩

/-- **Theorem 4.5 regime `q > 1/2`** (finite horizon `γ = 1`): `Gap_p(ψ_{h, q}, t, x) → +∞` as
`h ↓ 0`. -/
theorem tendsto_wpActionGap_rescaledSuperiorityDist_one_half_lt {T t p q : ℝ}
    (ht : 0 ≤ t) (htT : t < T) (hp : 1 ≤ p) (hq : 1 / 2 < q)
    (x : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun h : ℝ ↦ wpActionGap p (fun t' x' a ↦ rescaledSuperiorityDist h q
        (witnessActionReturnDist T 1 h t' x' a) (witnessReturnDist T 1 t' x')) t x)
      (𝓝[>] 0) atTop :=
  tendsto_wpActionGap_half_lt_of_bound
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)) (sub_pos.mpr htT) hq
    fun _ hh ↦ wpActionGap_rescaledSuperiorityDist_witness_one_ge q ht htT hh.1 hh.2 hp x

/-! #### Packaged Existential Witnesses (Theorems 3.6 & 4.5) -/

/-- **Theorem 3.6 existential witness (`thm:witnesslargegap`)**: infinite-horizon discounted witness
MDP `M`, policy `π`, regularity, strong Wiener-space SDE solutions, `a = 0` degeneracy, and uniform
`c * h^{1/2}` lower bounds. -/
theorem exists_mdp_witness_wpActionGap_ge :
    ∃ (M : ContinuousTimeMDP 1 (Fin 2)) (π : ℝ → EuclideanSpace ℝ (Fin 1) → Measure (Fin 2))
      (X_pi : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → MultiWienerSpace (Fin 1) →
        EuclideanSpace ℝ (Fin 1)) (X_act : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ →
        MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)) (C₁ C₂ c : ℝ),
      0 < M.discount ∧ M.discount < 1 ∧ 0 < c ∧ IsActionItoRegular M.drift M.diffusion C₁ ∧
      IsPolicy π ∧ IsAveragedItoRegular M.drift M.diffusion π C₂ ∧
      (∀ t ≥ 0, ∀ x, IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1))
        t x (avgDrift M.drift π) (avgDiffusion M.diffusion π) (X_pi t x)) ∧
      (∀ t ≥ 0, ∀ h ≥ 0, ∀ x a, IsStrongItoSDESolution
        (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
        (avgDrift M.drift (persistentMod π h a t))
        (avgDiffusion M.diffusion (persistentMod π h a t)) (X_act t h x a)) ∧
      (∀ p ≥ 1, ∀ t ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ x,
        let η := infReturnDist (multiWienerMeasure (Fin 1)) M.reward M.discount X_pi
        let ζ := fun t' x' a ↦ infActionReturnDist (multiWienerMeasure (Fin 1)) M.reward
          M.discount (fun t'' x'' a' ↦ X_act t'' h x'' a') t' x' a
        wassersteinDist p (ζ t x 0) (η t x) = 0 ∧
        c * h ^ (1 / 2 : ℝ) ≤ wassersteinDist p (ζ t x 1) (η t x) ∧
        c * h ^ (1 / 2 : ℝ) ≤ wpActionGap p ζ t x) := by
  have ⟨hγ0, hγ1⟩ : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  exact ⟨brownianTwoActionMDP 1 (1 / 2), alwaysZeroPolicy, witnessPolicyProcess,
    witnessActionProcess, 1, 1, √(2 / Real.pi) * ((1 / 2 : ℝ) / (-Real.log (1 / 2))), hγ0, hγ1,
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (div_neg_log_pos hγ0 hγ1),
    isActionItoRegular_brownianTwoActionMDP 1 (1 / 2), isPolicy_alwaysZeroPolicy,
    isAveragedItoRegular_brownianTwoActionMDP_alwaysZeroPolicy 1 (1 / 2),
    fun t ht x ↦ isStrongItoSDESolution_witnessPolicyProcess 1 (1 / 2) ht x,
    fun t ht h hh x a ↦ isStrongItoSDESolution_witnessActionProcess 1 (1 / 2) ht hh x a,
    fun p hp t ht h hh x ↦
      ⟨wassersteinDist_infHorizon_brownianTwoActionMDP_zero_eq_zero 1 hγ0 hγ1 p t h x,
       wassersteinDist_witness_infHorizon_ge 1 hγ0 hγ1 ht hh.1.le hh.2 hp x,
       wpActionGap_witness_infHorizon_ge 1 hγ0 hγ1 ht hh.1.le hh.2 hp x⟩⟩

/-- **Theorem 3.6 finite-horizon existential witness** (`IsFiniteHorizonMDP`, `γ = 1`). -/
theorem exists_finiteHorizon_mdp_witness_wpActionGap_ge {T : ℝ} (hT : 0 < T) :
    ∃ (M : ContinuousTimeMDP 1 (Fin 2)) (π : ℝ → EuclideanSpace ℝ (Fin 1) → Measure (Fin 2))
      (X_pi : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → MultiWienerSpace (Fin 1) →
        EuclideanSpace ℝ (Fin 1)) (X_act : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ →
        MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)) (C₁ C₂ : ℝ),
      M.horizon = T ∧ IsFiniteHorizonMDP M ∧ IsActionItoRegular M.drift M.diffusion C₁ ∧
      IsPolicy π ∧ IsAveragedItoRegular M.drift M.diffusion π C₂ ∧
      (∀ t ≥ 0, ∀ x, IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1))
        t x (avgDrift M.drift π) (avgDiffusion M.diffusion π) (X_pi t x)) ∧
      (∀ t ≥ 0, ∀ h ≥ 0, ∀ x a, IsStrongItoSDESolution
        (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
        (avgDrift M.drift (persistentMod π h a t))
        (avgDiffusion M.diffusion (persistentMod π h a t)) (X_act t h x a)) ∧
      (∀ t ≥ 0, t < T → ∃ c > 0, ∀ p ≥ 1, ∀ h ∈ Set.Ioc (0 : ℝ) ((T - t) / 2), ∀ x,
        let η := returnDist (multiWienerMeasure (Fin 1))
          (fun t' x' ω ↦ trajectoryReturn M (X_pi t' x') t' ω)
        let ζ := fun t' x' a ↦ actionReturnDist (multiWienerMeasure (Fin 1))
          (fun t'' x'' a' ω ↦ trajectoryReturn M (X_act t'' h x'' a') t'' ω) t' x' a
        wassersteinDist p (ζ t x 0) (η t x) = 0 ∧
        c * h ^ (1 / 2 : ℝ) ≤ wassersteinDist p (ζ t x 1) (η t x) ∧
        c * h ^ (1 / 2 : ℝ) ≤ wpActionGap p ζ t x) :=
  ⟨brownianTwoActionMDP T 1, alwaysZeroPolicy, witnessPolicyProcess, witnessActionProcess, 1, 1,
    rfl, isFiniteHorizonMDP_iff.mpr ⟨hT, zero_lt_one, le_rfl⟩,
    isActionItoRegular_brownianTwoActionMDP T 1, isPolicy_alwaysZeroPolicy,
    isAveragedItoRegular_brownianTwoActionMDP_alwaysZeroPolicy T 1,
    fun t ht x ↦ isStrongItoSDESolution_witnessPolicyProcess T 1 ht x,
    fun t ht h hh x a ↦ isStrongItoSDESolution_witnessActionProcess T 1 ht hh x a,
    fun t ht htT ↦ ⟨√(2 / Real.pi) * ((T - t) / 2),
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith), fun p hp h hh x ↦
        ⟨wassersteinDist_brownianTwoActionMDP_zero_eq_zero T 1 p t h x,
         wassersteinDist_witness_one_ge ht htT hh.1.le (by linarith [hh.2]) hp x,
         wpActionGap_witness_one_ge ht htT hh.1.le (by linarith [hh.2]) hp x⟩⟩⟩

/-- **Theorem 4.5 existential witness (`thm:rescaleddsuppreserve1`)**: infinite-horizon discounted
witness with uniform `c * h^{1/2 - q} ≤ Gap_p(ψ_{h, q}, t, x)`. -/
theorem exists_mdp_witness_rescaledSuperiorityDist_wpActionGap_ge :
    ∃ (M : ContinuousTimeMDP 1 (Fin 2)) (π : ℝ → EuclideanSpace ℝ (Fin 1) → Measure (Fin 2))
      (X_pi : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → MultiWienerSpace (Fin 1) →
        EuclideanSpace ℝ (Fin 1)) (X_act : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ →
        MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)) (C₁ C₂ c : ℝ),
      0 < M.discount ∧ M.discount < 1 ∧ 0 < c ∧ IsActionItoRegular M.drift M.diffusion C₁ ∧
      IsPolicy π ∧ IsAveragedItoRegular M.drift M.diffusion π C₂ ∧
      (∀ t ≥ 0, ∀ x, IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1))
        t x (avgDrift M.drift π) (avgDiffusion M.diffusion π) (X_pi t x)) ∧
      (∀ t ≥ 0, ∀ h ≥ 0, ∀ x a, IsStrongItoSDESolution
        (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
        (avgDrift M.drift (persistentMod π h a t))
        (avgDiffusion M.diffusion (persistentMod π h a t)) (X_act t h x a)) ∧
      (∀ p ≥ 1, ∀ q : ℝ, ∀ t ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ x,
        let η := infReturnDist (multiWienerMeasure (Fin 1)) M.reward M.discount X_pi
        let ζ := fun t' x' a ↦ infActionReturnDist (multiWienerMeasure (Fin 1)) M.reward
          M.discount (fun t'' x'' a' ↦ X_act t'' h x'' a') t' x' a
        c * h ^ (1 / 2 - q) ≤ wpActionGap p
          (fun t' x' a ↦ rescaledSuperiorityDist h q (ζ t' x' a) (η t' x')) t x) := by
  have ⟨hγ0, hγ1⟩ : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  exact ⟨brownianTwoActionMDP 1 (1 / 2), alwaysZeroPolicy, witnessPolicyProcess,
    witnessActionProcess, 1, 1, √(2 / Real.pi) * ((1 / 2 : ℝ) / (-Real.log (1 / 2))), hγ0, hγ1,
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (div_neg_log_pos hγ0 hγ1),
    isActionItoRegular_brownianTwoActionMDP 1 (1 / 2), isPolicy_alwaysZeroPolicy,
    isAveragedItoRegular_brownianTwoActionMDP_alwaysZeroPolicy 1 (1 / 2),
    fun t ht x ↦ isStrongItoSDESolution_witnessPolicyProcess 1 (1 / 2) ht x,
    fun t ht h hh x a ↦ isStrongItoSDESolution_witnessActionProcess 1 (1 / 2) ht hh x a,
    fun p hp q t ht h hh x ↦
      wpActionGap_rescaledSuperiorityDist_witness_infHorizon_ge 1 q hγ0 hγ1 ht hh.1 hh.2 hp x⟩

/-- **Theorem 4.5 finite-horizon existential witness** (`IsFiniteHorizonMDP`, `γ = 1`). -/
theorem exists_finiteHorizon_mdp_witness_rescaledSuperiorityDist_wpActionGap_ge
    {T : ℝ} (hT : 0 < T) :
    ∃ (M : ContinuousTimeMDP 1 (Fin 2)) (π : ℝ → EuclideanSpace ℝ (Fin 1) → Measure (Fin 2))
      (X_pi : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → MultiWienerSpace (Fin 1) →
        EuclideanSpace ℝ (Fin 1)) (X_act : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ →
        MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)) (C₁ C₂ : ℝ),
      M.horizon = T ∧ IsFiniteHorizonMDP M ∧ IsActionItoRegular M.drift M.diffusion C₁ ∧
      IsPolicy π ∧ IsAveragedItoRegular M.drift M.diffusion π C₂ ∧
      (∀ t ≥ 0, ∀ x, IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1))
        t x (avgDrift M.drift π) (avgDiffusion M.diffusion π) (X_pi t x)) ∧
      (∀ t ≥ 0, ∀ h ≥ 0, ∀ x a, IsStrongItoSDESolution
        (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
        (avgDrift M.drift (persistentMod π h a t))
        (avgDiffusion M.diffusion (persistentMod π h a t)) (X_act t h x a)) ∧
      (∀ t ≥ 0, t < T → ∃ c > 0, ∀ p ≥ 1, ∀ q : ℝ, ∀ h ∈ Set.Ioc (0 : ℝ) ((T - t) / 2), ∀ x,
        let η := returnDist (multiWienerMeasure (Fin 1))
          (fun t' x' ω ↦ trajectoryReturn M (X_pi t' x') t' ω)
        let ζ := fun t' x' a ↦ actionReturnDist (multiWienerMeasure (Fin 1))
          (fun t'' x'' a' ω ↦ trajectoryReturn M (X_act t'' h x'' a') t'' ω) t' x' a
        c * h ^ (1 / 2 - q) ≤ wpActionGap p
          (fun t' x' a ↦ rescaledSuperiorityDist h q (ζ t' x' a) (η t' x')) t x) :=
  ⟨brownianTwoActionMDP T 1, alwaysZeroPolicy, witnessPolicyProcess, witnessActionProcess, 1, 1,
    rfl, isFiniteHorizonMDP_iff.mpr ⟨hT, zero_lt_one, le_rfl⟩,
    isActionItoRegular_brownianTwoActionMDP T 1, isPolicy_alwaysZeroPolicy,
    isAveragedItoRegular_brownianTwoActionMDP_alwaysZeroPolicy T 1,
    fun t ht x ↦ isStrongItoSDESolution_witnessPolicyProcess T 1 ht x,
    fun t ht h hh x a ↦ isStrongItoSDESolution_witnessActionProcess T 1 ht hh x a,
    fun t ht htT ↦ ⟨√(2 / Real.pi) * ((T - t) / 2),
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith), fun p hp q h hh x ↦
        wpActionGap_rescaledSuperiorityDist_witness_one_ge q ht htT hh.1 (by linarith [hh.2])
          hp x⟩⟩

end ActionGapTheorems

end Papers.arxiv_2410_11022
