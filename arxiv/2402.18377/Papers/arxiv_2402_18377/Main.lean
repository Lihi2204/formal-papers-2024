module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niclas Göring, Florian Hess, Manuel
   Brenner, Zahra Monfared, Daniel Durstewitz, "Out-of-Domain Generalization in Dynamical
   Systems Reconstruction", arXiv:2402.18377 (v1), https://arxiv.org/abs/2402.18377v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2402_18377.Basics
public import Papers.arxiv_2402_18377.Sensitivity
public import Papers.arxiv_2402_18377.StrongPrior
public import Papers.arxiv_2402_18377.UniversalApproximators
public import Papers.arxiv_2402_18377.WhyOODGFails

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Concrete Multistable Double-Well Flow and Joint OODG Instantiation

This module constructs the concrete multistable one-dimensional double-well dynamical system
$\dot{x} = x - x^3$ (smoothly cut off outside $[-3, 3]$) on the compact invariant state space
$M = [-2, 2] \subseteq \mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`) and jointly instantiates the
main results of Göring, Hess, Brenner, Monfared, and Durstewitz (*Out-of-Domain Generalization
in Dynamical Systems Reconstruction*, `arXiv:2402.18377v1`) under standard Lean axioms:

- **Smooth vector field and global flow** (`doubleWellVF`, `doubleWellFlow`,
  `hasDerivAt_doubleWellFlow`): global $C^1$ flow via `ODE.boundedLipschitzFlow` agreeing with
  $\dot{x} = x - x^3$ on `closedBall 0 3`.
- **Closed-form trajectories and $\omega$-limit sets** (`doubleWellFlow_apply_of_neg`,
  `doubleWellFlow_zero_pt`, `doubleWellFlow_apply_of_pos`, `omegaLimitPt_doubleWellFlow_of_neg`,
  `omegaLimitPt_doubleWellFlow_zero`, `omegaLimitPt_doubleWellFlow_of_pos`).
- **Multistable state-space decomposition** (`isMultistableDecomposition_doubleWellFlow`):
  attractors $A_0 = \{-e_0\}$, $A_1 = \{e_0\}$ with basins $B_0 = [-2, 0)$, $B_1 = (0, 2]$ and
  Lebesgue-null separatrix $\tilde{M} = \{0\}$.
- **Joint instantiation of Theorems 3.3, 4.1, and 4.2** (`doubleWell_theorems_instantiated`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2402_18377

/-! ### 1. Coordinate Isometry, Smooth Cutoff, and Global Double-Well Flow -/

private def finOneLIE : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun r := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ r
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := by rfl
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]; rfl

private lemma finOneLIE_apply (x : EuclideanSpace ℝ (Fin 1)) : finOneLIE x = x 0 := rfl
private lemma finOneLIE_symm_apply (r : ℝ) : finOneLIE.symm r 0 = r := rfl

private lemma image_finOneLIE_symm (S : Set ℝ) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ S} = finOneLIE.symm '' S := by
  ext x; exact ⟨fun hx ↦ ⟨x 0, hx, by ext i; fin_cases i; rfl⟩, fun ⟨_, hr, h⟩ ↦ h ▸ hr⟩

private lemma dist_finOne_eq (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [← finOneLIE.isometry.dist_eq, Real.dist_eq, finOneLIE_apply, finOneLIE_apply]

private lemma norm_finOne_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  simpa [dist_zero_right] using dist_finOne_eq x 0

private lemma volume_preimage_finOne {S : Set ℝ} (hS : MeasurableSet S) :
    volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ S} = volume S :=
  finOneLIE.measurePreserving.measure_preimage hS.nullMeasurableSet

private instance instNontrivialFinOne : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
  ⟨0, finOneLIE.symm 1, fun h ↦ zero_ne_one (congrArg (fun x ↦ x 0) h)⟩

private lemma compactSupport_lip {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hg : ContDiff ℝ 1 g) : ∀ y, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (ball y r) := fun y ↦ by
  obtain ⟨My, hMy⟩ := (isCompact_closedBall y 1).exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨1, zero_lt_one, ⟨max My 0, le_max_right _ _⟩,
    ((convex_closedBall y 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ hg.differentiable_one z) fun z hz ↦ ?_).mono ball_subset_closedBall⟩
  exact_mod_cast (hMy z hz).trans (le_max_left My 0)

private lemma compactSupport_bdd {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hg : ContDiff ℝ 1 g) (hg0 : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4, g x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖g y‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4)
    |>.exists_bound_of_continuousOn hg.continuous.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun y ↦ ?_⟩
  by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4
  · exact (hM₀ y hy).trans (le_max_left M₀ 0)
  · simp [hg0 y hy]

private def compactSupportFlow (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (hg : ContDiff ℝ 1 g) (hg0 : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4, g x = 0) :
    Flow ℝ (EuclideanSpace ℝ (Fin 1)) where
  toFun t x := ODE.boundedLipschitzFlow g (compactSupport_lip hg) (compactSupport_bdd hg hg0) x t
  cont' := (ODE.continuous_boundedLipschitzFlow g (compactSupport_lip hg)
    (compactSupport_bdd hg hg0)).comp continuous_swap
  map_add' _ _ _ := by rw [add_comm, ODE.boundedLipschitzFlow_add]
  map_zero' x := ODE.boundedLipschitzFlow_zero g (compactSupport_lip hg)
    (compactSupport_bdd hg hg0) x

private lemma hasDerivAt_compactSupportFlow
    (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (hg : ContDiff ℝ 1 g)
    (hg0 : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4, g x = 0)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ compactSupportFlow g hg hg0 s x)
      (g (compactSupportFlow g hg hg0 t x)) t :=
  ODE.hasDerivAt_boundedLipschitzFlow g (compactSupport_lip hg) (compactSupport_bdd hg hg0) x t

private lemma compactSupportFlow_eq_self_of_zero
    (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (hg : ContDiff ℝ 1 g)
    (hg0 : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4, g x = 0)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : g x = 0) (t : ℝ) :
    compactSupportFlow g hg hg0 t x = x :=
  ODE.boundedLipschitzFlow_eq_self_of_zero g (compactSupport_lip hg) (compactSupport_bdd hg hg0)
    hx t

private lemma compactSupportFlow_eqOn_Ici
    (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (hg : ContDiff ℝ 1 g)
    (hg0 : ∀ x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4, g x = 0)
    {x₀ : EuclideanSpace ℝ (Fin 1)} {γ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hγ0 : γ 0 = x₀) (hγd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (g (γ t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    compactSupportFlow g hg hg0 t x₀ = γ t :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hg.contDiffOn
    (fun s _ ↦ ⟨mem_univ _, (hasDerivAt_compactSupportFlow g hg hg0 x₀ s).hasDerivWithinAt⟩)
    (fun s hs ↦ ⟨mem_univ _, hγd s hs⟩) (by simp [compactSupportFlow, hγ0]) ht

/-- Standard unit basis vector $e_0 = (1) \in \mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`). -/
def doubleWellUnit : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1

/-- Definitional equality for `doubleWellUnit`. -/
lemma doubleWellUnit_def :
    doubleWellUnit = (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1 := by rfl

/-- Coordinate evaluation of `doubleWellUnit`. -/
@[simp, grind =]
lemma doubleWellUnit_apply (i : Fin 1) : doubleWellUnit i = 1 := by rfl

/-- Smooth radial cutoff on `EuclideanSpace ℝ (Fin 1)` with `rIn = 3` and `rOut = 4`. -/
def doubleWellBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
  ⟨3, 4, by norm_num, by norm_num⟩

/-- Inner radius of `doubleWellBump`. -/
@[simp, grind =]
lemma doubleWellBump_rIn : doubleWellBump.rIn = 3 := by rfl

/-- Outer radius of `doubleWellBump`. -/
@[simp, grind =]
lemma doubleWellBump_rOut : doubleWellBump.rOut = 4 := by rfl

/-- Smooth compactly-supported 1D double-well vector field $f(x) = b(x)(x_0 - x_0^3) e_0$. -/
def doubleWellVF (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  doubleWellBump x • ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ x 0 - (x 0) ^ 3)

/-- Definitional equality for `doubleWellVF`. -/
lemma doubleWellVF_def : doubleWellVF = fun x ↦
    doubleWellBump x • ((WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ x 0 - (x 0) ^ 3) := by rfl

/-- Coordinate evaluation of `doubleWellVF`. -/
@[simp, grind =]
lemma doubleWellVF_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    doubleWellVF x i = doubleWellBump x * (x 0 - (x 0) ^ 3) := by rfl

/-- `doubleWellVF` is $C^1$ on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_doubleWellVF : ContDiff ℝ 1 doubleWellVF :=
  doubleWellBump.contDiff.smul
    (finOneLIE.symm.contDiff.comp (finOneLIE.contDiff.sub (finOneLIE.contDiff.pow 3)))

private lemma doubleWellVF_zero_outside {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4) : doubleWellVF x = 0 := by
  have hle : doubleWellBump.rOut ≤ dist x 0 := (not_le.mp (by simpa [mem_closedBall] using hx)).le
  simp [doubleWellVF_def, doubleWellBump.zero_of_le_dist hle]

/-- On `closedBall 0 3`, `doubleWellVF` agrees identically with $x_0 - x_0^3$. -/
theorem doubleWellVF_apply_of_mem_closedBall {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3) :
    doubleWellVF x 0 = x 0 - (x 0) ^ 3 := by
  simp [doubleWellBump.one_of_mem_closedBall (by simpa using hx)]

/-- Global continuous $C^1$ flow generated by `doubleWellVF` via `ODE.boundedLipschitzFlow`. -/
def doubleWellFlow : Flow ℝ (EuclideanSpace ℝ (Fin 1)) :=
  compactSupportFlow doubleWellVF contDiff_doubleWellVF fun _ ↦ doubleWellVF_zero_outside

/-- Initial-condition evaluation for `doubleWellFlow`. -/
@[simp, grind =]
lemma doubleWellFlow_zero (x : EuclideanSpace ℝ (Fin 1)) : doubleWellFlow 0 x = x :=
  doubleWellFlow.map_zero_apply x

/-- Every trajectory of `doubleWellFlow` solves $\dot{\bm{x}} = \mathrm{doubleWellVF}(\bm{x})$. -/
theorem hasDerivAt_doubleWellFlow (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ doubleWellFlow s x) (doubleWellVF (doubleWellFlow t x)) t :=
  hasDerivAt_compactSupportFlow doubleWellVF contDiff_doubleWellVF _ x t

/-! ### 2. State-Space Decomposition Sets, Closed-Form Solutions, and $\omega$-Limit Sets -/

/-- Compact invariant state space $M = \{x \in \mathbb{R}^1 \mid x_0 \in [-2, 2]\}$. -/
def doubleWellStateSpace : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Icc (-2 : ℝ) 2}

/-- Definitional equality for `doubleWellStateSpace`. -/
lemma doubleWellStateSpace_def :
    doubleWellStateSpace = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (-2 : ℝ) 2} := by rfl

/-- Membership characterization for `doubleWellStateSpace`. -/
@[simp, grind =]
lemma mem_doubleWellStateSpace_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ doubleWellStateSpace ↔ x 0 ∈ Icc (-2 : ℝ) 2 := by rfl

/-- Two-point attractor family $A_0 = \{-e_0\}$, $A_1 = \{e_0\}$ of `doubleWellFlow` on $M$. -/
def doubleWellAttractors : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
  ![{-doubleWellUnit}, {doubleWellUnit}]

/-- Definitional equality for `doubleWellAttractors`. -/
lemma doubleWellAttractors_def :
    doubleWellAttractors = ![{-doubleWellUnit}, {doubleWellUnit}] := by rfl

/-- Evaluation of `doubleWellAttractors 0` and `doubleWellAttractors 1`. -/
@[simp, grind =]
lemma doubleWellAttractors_zero : doubleWellAttractors 0 = {-doubleWellUnit} := by rfl

/-- Evaluation of `doubleWellAttractors 1`. -/
@[simp, grind =]
lemma doubleWellAttractors_one : doubleWellAttractors 1 = {doubleWellUnit} := by rfl

/-- Two-basin family $B_0 = [-2, 0)$ and $B_1 = (0, 2]$ of `doubleWellFlow` on $M$. -/
def doubleWellBasins : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
  ![{x | x 0 ∈ Ico (-2 : ℝ) 0}, {x | x 0 ∈ Ioc (0 : ℝ) 2}]

/-- Definitional equality for `doubleWellBasins`. -/
lemma doubleWellBasins_def : doubleWellBasins =
    ![{x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ico (-2 : ℝ) 0},
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioc (0 : ℝ) 2}] := by rfl

/-- Membership characterization for `doubleWellBasins 0`. -/
@[simp, grind =]
lemma mem_doubleWellBasins_zero_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ doubleWellBasins 0 ↔ x 0 ∈ Ico (-2 : ℝ) 0 := by rfl

/-- Membership characterization for `doubleWellBasins 1`. -/
@[simp, grind =]
lemma mem_doubleWellBasins_one_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ doubleWellBasins 1 ↔ x 0 ∈ Ioc (0 : ℝ) 2 := by rfl

/-- Separatrix $\tilde{M} = \{0\}$ between the two basins on $M$. -/
def doubleWellSeparatrix : Set (EuclideanSpace ℝ (Fin 1)) := {0}

/-- Definitional equality for `doubleWellSeparatrix`. -/
lemma doubleWellSeparatrix_def :
    doubleWellSeparatrix = ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by rfl

/-- Membership characterization for `doubleWellSeparatrix`. -/
@[simp, grind =]
lemma mem_doubleWellSeparatrix_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ doubleWellSeparatrix ↔ x = 0 := by rfl

private def dwDenom (r₀ t : ℝ) : ℝ := 1 + (r₀⁻¹ ^ 2 - 1) * Real.exp (-2 * t)

private lemma quarter_le_dwDenom {r₀ t : ℝ} (hr₀ : r₀ ≠ 0) (hr₂ : |r₀| ≤ 2) (ht : 0 ≤ t) :
    1 / 4 ≤ dwDenom r₀ t := by
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb := abs_le.mp hr₂
  have hinv_ge : 1 / 4 ≤ r₀⁻¹ ^ 2 := by
    rw [inv_pow, one_div]
    exact (inv_le_inv₀ (by norm_num) (sq_pos_of_ne_zero hr₀)).mpr (by nlinarith [hb.1, hb.2])
  have hid : dwDenom r₀ t = (1 - Real.exp (-2 * t)) + r₀⁻¹ ^ 2 * Real.exp (-2 * t) := by
    dsimp [dwDenom]; ring
  nlinarith

private lemma hasDerivAt_inv_sqrt_dwDenom {r₀ t : ℝ} (hr₀ : r₀ ≠ 0) (hr₂ : |r₀| ≤ 2)
    (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ 1 / Real.sqrt (dwDenom r₀ s))
      (1 / Real.sqrt (dwDenom r₀ t) - (1 / Real.sqrt (dwDenom r₀ t)) ^ 3) t := by
  have hD_pos : 0 < dwDenom r₀ t := lt_of_lt_of_le (by norm_num) (quarter_le_dwDenom hr₀ hr₂ ht)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2)).exp
  have hD_deriv : HasDerivAt (dwDenom r₀) (-2 * (dwDenom r₀ t - 1)) t :=
    ((hexp.const_mul (r₀⁻¹ ^ 2 - 1)).const_add 1).congr_deriv (by dsimp [dwDenom]; ring)
  have hsqrt_pos : 0 < Real.sqrt (dwDenom r₀ t) := Real.sqrt_pos.mpr hD_pos
  simp only [one_div]
  refine ((hD_deriv.sqrt hD_pos.ne').inv hsqrt_pos.ne').congr_deriv ?_
  set s := Real.sqrt (dwDenom r₀ t)
  have hsub : dwDenom r₀ t - 1 = s ^ 2 - 1 := by linarith [Real.sq_sqrt hD_pos.le]
  rw [hsub]; field_simp [hsqrt_pos.ne']

private lemma inv_sqrt_dwDenom_le_two {r₀ t : ℝ} (hr₀ : r₀ ≠ 0) (hr₂ : |r₀| ≤ 2) (ht : 0 ≤ t) :
    1 / Real.sqrt (dwDenom r₀ t) ≤ 2 := by
  have h4 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [one_div, one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsq := h4.trans_le (Real.sqrt_le_sqrt (quarter_le_dwDenom hr₀ hr₂ ht))
  exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsq)).mpr (by linarith)

private lemma omegaLimitPt_eq_singleton_of_tendsto
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin 1))} {x p : EuclideanSpace ℝ (Fin 1)}
    (h : Tendsto (fun t : ℝ ↦ φ t x) atTop (𝓝 p)) : φ.omegaLimitPt x = {p} := by
  ext y; rw [mem_singleton_iff]; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨s, hs_top, hs_lim⟩ := (Flow.mem_omegaLimitPt_iff_exists_seq (φ := φ)).mp hy
    exact tendsto_nhds_unique hs_lim (h.comp hs_top)
  · rw [hy, Flow.mem_omegaLimitPt_iff_mapClusterPt]; exact h.mapClusterPt

/-- Closed-form trajectory on the left basin $B_0 = [-2, 0)$ for all $t \ge 0$. -/
theorem doubleWellFlow_apply_of_neg {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ∈ doubleWellBasins 0) {t : ℝ} (ht : 0 ≤ t) :
    doubleWellFlow t x₀ 0 = -1 / Real.sqrt (1 + ((x₀ 0)⁻¹ ^ 2 - 1) * Real.exp (-2 * t)) ∧
    doubleWellFlow t x₀ ∈ doubleWellBasins 0 := by
  have hr_neg : x₀ 0 < 0 := hx₀.2
  have hr_abs : |x₀ 0| ≤ 2 := abs_le.mpr ⟨hx₀.1, by linarith⟩
  let y : ℝ → ℝ := fun s ↦ -(1 / Real.sqrt (dwDenom (x₀ 0) s))
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ finOneLIE.symm (y s)
  have hy_mem : ∀ s ≥ 0, y s ∈ Ico (-2 : ℝ) 0 := fun s hs ↦ by
    have hD := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4)
      (quarter_le_dwDenom hr_neg.ne hr_abs hs)
    have hpos : 0 < 1 / Real.sqrt (dwDenom (x₀ 0) s) := one_div_pos.mpr (Real.sqrt_pos.mpr hD)
    have hle := inv_sqrt_dwDenom_le_two hr_neg.ne hr_abs hs
    exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hγ0 : γ 0 = x₀ := by
    ext i; fin_cases i; dsimp
    have hd0 : dwDenom (x₀ 0) 0 = ((-x₀ 0)⁻¹) ^ 2 := by simp [dwDenom]
    rw [finOneLIE_symm_apply]
    simp only [y, hd0, Real.sqrt_sq (inv_pos.mpr (neg_pos.mpr hr_neg)).le, one_div, inv_inv,
      neg_neg]
  have hγd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt γ (doubleWellVF (γ s)) (Ici 0) s := fun s hs ↦ by
    have hcb : γ s ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 := by
      rw [mem_closedBall, dist_zero_right, norm_finOne_eq, finOneLIE_symm_apply, abs_le]
      exact ⟨by linarith [(hy_mem s hs).1], by linarith [(hy_mem s hs).2]⟩
    have hv : doubleWellVF (γ s) = finOneLIE.symm (y s - (y s) ^ 3) := by
      ext i; fin_cases i; dsimp
      rw [doubleWellVF_apply_of_mem_closedBall hcb, finOneLIE_symm_apply, finOneLIE_symm_apply]
    rw [hv]
    exact (finOneLIE.symm.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_inv_sqrt_dwDenom hr_neg.ne hr_abs hs).neg.congr_deriv
        (by dsimp [y]; ring))).hasDerivWithinAt
  have heq : doubleWellFlow t x₀ = γ t :=
    compactSupportFlow_eqOn_Ici doubleWellVF contDiff_doubleWellVF _ hγ0 hγd ht
  exact ⟨by rw [heq, finOneLIE_symm_apply]; dsimp [y, dwDenom]; ring,
    by rw [mem_doubleWellBasins_zero_iff, heq, finOneLIE_symm_apply]; exact hy_mem t ht⟩

/-- Equilibrium stationarity of `0` under `doubleWellFlow` for all $t \in \mathbb{R}$. -/
theorem doubleWellFlow_zero_pt (t : ℝ) : doubleWellFlow t 0 = 0 :=
  compactSupportFlow_eq_self_of_zero doubleWellVF contDiff_doubleWellVF _
    (by ext i; fin_cases i; simp) t

/-- Closed-form trajectory on the right basin $B_1 = (0, 2]$ for all $t \ge 0$. -/
theorem doubleWellFlow_apply_of_pos {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ∈ doubleWellBasins 1) {t : ℝ} (ht : 0 ≤ t) :
    doubleWellFlow t x₀ 0 = 1 / Real.sqrt (1 + ((x₀ 0)⁻¹ ^ 2 - 1) * Real.exp (-2 * t)) ∧
    doubleWellFlow t x₀ ∈ doubleWellBasins 1 := by
  have hr_pos : 0 < x₀ 0 := hx₀.1
  have hr_abs : |x₀ 0| ≤ 2 := abs_le.mpr ⟨by linarith, hx₀.2⟩
  let y : ℝ → ℝ := fun s ↦ 1 / Real.sqrt (dwDenom (x₀ 0) s)
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ finOneLIE.symm (y s)
  have hy_mem : ∀ s ≥ 0, y s ∈ Ioc (0 : ℝ) 2 := fun s hs ↦
    ⟨one_div_pos.mpr (Real.sqrt_pos.mpr
      (lt_of_lt_of_le (by norm_num) (quarter_le_dwDenom hr_pos.ne' hr_abs hs))),
     inv_sqrt_dwDenom_le_two hr_pos.ne' hr_abs hs⟩
  have hγ0 : γ 0 = x₀ := by
    ext i; fin_cases i; dsimp
    have hd0 : dwDenom (x₀ 0) 0 = (x₀ 0)⁻¹ ^ 2 := by simp [dwDenom]
    rw [finOneLIE_symm_apply]
    simp only [y, hd0, Real.sqrt_sq (inv_pos.mpr hr_pos).le, one_div, inv_inv]
  have hγd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt γ (doubleWellVF (γ s)) (Ici 0) s := fun s hs ↦ by
    have hcb : γ s ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 := by
      rw [mem_closedBall, dist_zero_right, norm_finOne_eq, finOneLIE_symm_apply, abs_le]
      exact ⟨by linarith [(hy_mem s hs).1], by linarith [(hy_mem s hs).2]⟩
    have hv : doubleWellVF (γ s) = finOneLIE.symm (y s - (y s) ^ 3) := by
      ext i; fin_cases i; dsimp
      rw [doubleWellVF_apply_of_mem_closedBall hcb, finOneLIE_symm_apply, finOneLIE_symm_apply]
    rw [hv]
    exact (finOneLIE.symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_inv_sqrt_dwDenom hr_pos.ne' hr_abs hs)).hasDerivWithinAt
  have heq : doubleWellFlow t x₀ = γ t :=
    compactSupportFlow_eqOn_Ici doubleWellVF contDiff_doubleWellVF _ hγ0 hγd ht
  exact ⟨by rw [heq, finOneLIE_symm_apply]; rfl,
    by rw [mem_doubleWellBasins_one_iff, heq, finOneLIE_symm_apply]; exact hy_mem t ht⟩

private lemma tendsto_inv_sqrt_dwDenom_one (r₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ 1 / Real.sqrt (1 + (r₀⁻¹ ^ 2 - 1) * Real.exp (-2 * t))) atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hD : Tendsto (fun t : ℝ ↦ 1 + (r₀⁻¹ ^ 2 - 1) * Real.exp (-2 * t)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (hexp.const_mul (r₀⁻¹ ^ 2 - 1))
    rwa [mul_zero, add_zero] at h1
  have hsq : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + (r₀⁻¹ ^ 2 - 1) * Real.exp (-2 * t)))
      atTop (𝓝 1) := by
    have h2 := (Real.continuous_sqrt.tendsto 1).comp hD
    rwa [Real.sqrt_one] at h2
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).div hsq one_ne_zero
  rwa [div_one] at h3

/-- Every point $x_0 \in B_0 = [-2, 0)$ has $\omega$-limit set $\{-e_0\}$. -/
theorem omegaLimitPt_doubleWellFlow_of_neg {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ∈ doubleWellBasins 0) : doubleWellFlow.omegaLimitPt x₀ = {-doubleWellUnit} := by
  refine omegaLimitPt_eq_singleton_of_tendsto ?_
  have hev : (fun t : ℝ ↦ doubleWellFlow t x₀) =ᶠ[atTop] fun t : ℝ ↦
      finOneLIE.symm (-1 / Real.sqrt (1 + ((x₀ 0)⁻¹ ^ 2 - 1) * Real.exp (-2 * t))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    ext i; fin_cases i; dsimp; exact (doubleWellFlow_apply_of_neg hx₀ ht).1
  have h1 : Tendsto (fun t : ℝ ↦ -1 / Real.sqrt (1 + ((x₀ 0)⁻¹ ^ 2 - 1) * Real.exp (-2 * t)))
      atTop (𝓝 (-1)) := by simpa [neg_div] using (tendsto_inv_sqrt_dwDenom_one (x₀ 0)).neg
  have heq_u : finOneLIE.symm (-1) = -doubleWellUnit := by
    ext i; fin_cases i; dsimp; rw [finOneLIE_symm_apply]; simp
  exact (heq_u ▸ (finOneLIE.symm.continuous.tendsto (-1)).comp h1).congr' hev.symm

/-- The origin $0$ has $\omega$-limit set $\{0\}$ under `doubleWellFlow`. -/
theorem omegaLimitPt_doubleWellFlow_zero : doubleWellFlow.omegaLimitPt 0 = {0} :=
  omegaLimitPt_eq_singleton_of_tendsto
    (tendsto_const_nhds.congr fun t ↦ (doubleWellFlow_zero_pt t).symm)

/-- Every point $x_0 \in B_1 = (0, 2]$ has $\omega$-limit set $\{e_0\}$. -/
theorem omegaLimitPt_doubleWellFlow_of_pos {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ∈ doubleWellBasins 1) : doubleWellFlow.omegaLimitPt x₀ = {doubleWellUnit} := by
  refine omegaLimitPt_eq_singleton_of_tendsto ?_
  have hev : (fun t : ℝ ↦ doubleWellFlow t x₀) =ᶠ[atTop] fun t : ℝ ↦
      finOneLIE.symm (1 / Real.sqrt (1 + ((x₀ 0)⁻¹ ^ 2 - 1) * Real.exp (-2 * t))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    ext i; fin_cases i; dsimp; exact (doubleWellFlow_apply_of_pos hx₀ ht).1
  have heq_u : finOneLIE.symm 1 = doubleWellUnit := by ext i; fin_cases i; rfl
  exact (heq_u ▸ (finOneLIE.symm.continuous.tendsto 1).comp
    (tendsto_inv_sqrt_dwDenom_one (x₀ 0))).congr' hev.symm

/-! ### 3. Full Verification of `IsMultistableDecomposition` -/

private lemma doubleWellFlow_eq_self_unit (t : ℝ) :
    doubleWellFlow t doubleWellUnit = doubleWellUnit ∧
    doubleWellFlow t (-doubleWellUnit) = -doubleWellUnit :=
  ⟨compactSupportFlow_eq_self_of_zero doubleWellVF contDiff_doubleWellVF _
    (by ext i; fin_cases i; simp) t,
   compactSupportFlow_eq_self_of_zero doubleWellVF contDiff_doubleWellVF _
    (by ext i; fin_cases i; simp; norm_num) t⟩

private lemma isCompact_doubleWellStateSpace : IsCompact doubleWellStateSpace := by
  rw [doubleWellStateSpace_def, image_finOneLIE_symm]
  exact isCompact_Icc.image finOneLIE.symm.continuous

private lemma forwardInvariant_doubleWellStateSpace (t : ℝ) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ doubleWellStateSpace) :
    doubleWellFlow t x ∈ doubleWellStateSpace := by
  rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
  · have h := (doubleWellFlow_apply_of_neg ⟨hx.1, hlt⟩ ht).2
    exact ⟨h.1, h.2.le.trans (by norm_num)⟩
  · rw [show x = 0 by ext i; fin_cases i; exact heq, doubleWellFlow_zero_pt]
    exact ⟨by norm_num, by norm_num⟩
  · have h := (doubleWellFlow_apply_of_pos ⟨hgt, hx.2⟩ ht).2
    exact ⟨(by norm_num : (-2 : ℝ) ≤ 0).trans h.1.le, h.2⟩

private lemma isAttractor_singleton {p : EuclideanSpace ℝ (Fin 1)}
    {B : Set (EuclideanSpace ℝ (Fin 1))}
    (hpB : p ∈ B) (hBM : B ⊆ doubleWellStateSpace) (hfix : ∀ t, doubleWellFlow t p = p)
    (hopen : IsOpen ((Subtype.val : doubleWellStateSpace → EuclideanSpace ℝ (Fin 1)) ⁻¹' B))
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ B, doubleWellFlow t x ∈ B)
    (hω : ∀ x ∈ B, doubleWellFlow.omegaLimitPt x = {p})
    (hnot : ∀ x ∈ doubleWellStateSpace, x ∉ B → ¬ doubleWellFlow.omegaLimitPt x ⊆ {p}) :
    IsAttractor doubleWellFlow doubleWellStateSpace {p} B where
  attractor_subset := singleton_subset_iff.mpr (hBM hpB)
  basin_subset := hBM
  attractor_nonempty := singleton_nonempty p
  isClosed_attractor := isClosed_singleton
  isInvariant_attractor t _ hx := by rw [mem_singleton_iff.mp hx, hfix t]; exact mem_singleton p
  isOpen_basin := hopen
  forward_invariant_basin := hinv
  basin_eq := by
    ext x; exact ⟨fun hx ↦ ⟨hBM hx, (hω x hx).symm ▸ Subset.rfl⟩,
      fun ⟨hxM, hsub⟩ ↦ by_contra fun hxB ↦ hnot x hxM hxB hsub⟩
  omegaLimit_basin_eq := by
    have hun : (⋃ x ∈ B, doubleWellFlow.omegaLimitPt x) = {p} := by
      ext y; simp only [mem_iUnion, mem_singleton_iff]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ mem_singleton_iff.mp (hω x hx ▸ hy),
        fun hy ↦ ⟨p, hpB, hω p hpB ▸ mem_singleton_iff.mpr hy⟩⟩
    rw [hun, closure_singleton]
  minimal _ _ hsub hne _ _ _ _ _ _ :=
    let ⟨y, hy⟩ := hne
    Subset.antisymm hsub (singleton_subset_iff.mpr (mem_singleton_iff.mp (hsub hy) ▸ hy))

/-- `A 0 = {-e₀}` is a genuine attractor of `doubleWellFlow` on `M` with basin `B 0 = [-2, 0)`. -/
theorem isAttractor_doubleWellFlow_zero :
    IsAttractor doubleWellFlow doubleWellStateSpace
      (doubleWellAttractors 0) (doubleWellBasins 0) := by
  rw [doubleWellAttractors_zero]
  refine isAttractor_singleton (by simp) (fun _ hx ↦ ⟨hx.1, hx.2.le.trans (by norm_num)⟩)
    (fun t ↦ (doubleWellFlow_eq_self_unit t).2) ?_
    (fun _ ht _ hx ↦ (doubleWellFlow_apply_of_neg hx ht).2)
    (fun _ hx ↦ omegaLimitPt_doubleWellFlow_of_neg hx) ?_
  · have heq : (Subtype.val : doubleWellStateSpace → EuclideanSpace ℝ (Fin 1)) ⁻¹'
        doubleWellBasins 0 = (fun y : doubleWellStateSpace ↦ y.1 0) ⁻¹' Iio 0 := by
      ext y; exact ⟨fun h ↦ h.2, fun h ↦ ⟨y.2.1, h⟩⟩
    rw [heq]; exact isOpen_Iio.preimage (finOneLIE.continuous.comp continuous_subtype_val)
  · intro x hxM hxB hsub
    rcases eq_or_lt_of_le (not_lt.mp fun hlt ↦ hxB ⟨hxM.1, hlt⟩) with heq | hgt
    · rw [show x = 0 by ext i; fin_cases i; exact heq.symm, omegaLimitPt_doubleWellFlow_zero,
        singleton_subset_iff, mem_singleton_iff] at hsub
      exact (by simpa using congrArg (fun z ↦ z 0) hsub)
    · rw [omegaLimitPt_doubleWellFlow_of_pos ⟨hgt, hxM.2⟩, singleton_subset_iff,
        mem_singleton_iff] at hsub
      have h10 := congrArg (fun z ↦ z 0) hsub; simp at h10; norm_num at h10

/-- `A 1 = {e₀}` is a genuine attractor of `doubleWellFlow` on `M` with basin `B 1 = (0, 2]`. -/
theorem isAttractor_doubleWellFlow_one :
    IsAttractor doubleWellFlow doubleWellStateSpace
      (doubleWellAttractors 1) (doubleWellBasins 1) := by
  rw [doubleWellAttractors_one]
  refine isAttractor_singleton (by simp)
    (fun _ hx ↦ ⟨(by norm_num : (-2 : ℝ) ≤ 0).trans hx.1.le, hx.2⟩)
    (fun t ↦ (doubleWellFlow_eq_self_unit t).1) ?_
    (fun _ ht _ hx ↦ (doubleWellFlow_apply_of_pos hx ht).2)
    (fun _ hx ↦ omegaLimitPt_doubleWellFlow_of_pos hx) ?_
  · have heq : (Subtype.val : doubleWellStateSpace → EuclideanSpace ℝ (Fin 1)) ⁻¹'
        doubleWellBasins 1 = (fun y : doubleWellStateSpace ↦ y.1 0) ⁻¹' Ioi 0 := by
      ext y; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, y.2.2⟩⟩
    rw [heq]; exact isOpen_Ioi.preimage (finOneLIE.continuous.comp continuous_subtype_val)
  · intro x hxM hxB hsub
    rcases lt_or_eq_of_le (not_lt.mp fun hgt ↦ hxB ⟨hgt, hxM.2⟩) with hlt | heq
    · rw [omegaLimitPt_doubleWellFlow_of_neg ⟨hxM.1, hlt⟩, singleton_subset_iff,
        mem_singleton_iff] at hsub
      have h10 := congrArg (fun z ↦ z 0) hsub; simp at h10; norm_num at h10
    · rw [show x = 0 by ext i; fin_cases i; exact heq, omegaLimitPt_doubleWellFlow_zero,
        singleton_subset_iff, mem_singleton_iff] at hsub
      exact (by simpa using congrArg (fun z ↦ z 0) hsub)

/-- Complete multistable decomposition of $M = [-2, 2]$ under `doubleWellFlow` into basins
$B_0 = [-2, 0)$, $B_1 = (0, 2]$ and Lebesgue-null separatrix $\tilde{M} = \{0\}$. -/
theorem isMultistableDecomposition_doubleWellFlow :
    IsMultistableDecomposition doubleWellFlow doubleWellStateSpace
      doubleWellAttractors doubleWellBasins doubleWellSeparatrix where
  two_le := le_rfl
  isAttractor i := by fin_cases i; exacts [isAttractor_doubleWellFlow_zero,
    isAttractor_doubleWellFlow_one]
  pairwise_disjoint i j hij := by
    rw [Function.onFun, disjoint_left]; intro x hxi hxj
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | linarith [hxi.1, hxi.2, hxj.1, hxj.2]
  disjoint_rem i := by
    rw [disjoint_left]; intro x hxi hx0; rw [mem_doubleWellSeparatrix_iff] at hx0; subst hx0
    fin_cases i <;> exact lt_irrefl (0 : ℝ) (by first | exact hxi.2 | exact hxi.1)
  union_eq := by
    ext x; constructor
    · rintro (hxB | hx0)
      · rcases mem_iUnion.mp hxB with ⟨i, hi⟩
        fin_cases i
        · exact isAttractor_doubleWellFlow_zero.basin_subset hi
        · exact isAttractor_doubleWellFlow_one.basin_subset hi
      · rw [mem_doubleWellSeparatrix_iff] at hx0; subst hx0; exact ⟨by norm_num, by norm_num⟩
    · intro hxM
      rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
      · exact Or.inl (mem_iUnion.mpr ⟨0, hxM.1, hlt⟩)
      · exact Or.inr (by ext i; fin_cases i; exact heq)
      · exact Or.inl (mem_iUnion.mpr ⟨1, hgt, hxM.2⟩)
  volume_rem_eq_zero := by
    have heq : doubleWellSeparatrix = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ ({0} : Set ℝ)} := by
      ext x; rw [mem_doubleWellSeparatrix_iff]
      exact ⟨fun h ↦ by subst h; exact mem_singleton 0,
        fun h ↦ by ext i; fin_cases i; exact mem_singleton_iff.mp h⟩
    rw [heq, volume_preimage_finOne (measurableSet_singleton (0 : ℝ)), Real.volume_singleton]

/-! ### 4. Joint Instantiation of Theorems 3.3, 4.1, and 4.2 -/

/-- Smooth compactly-supported monostable vector field $g_R(x) = -b(x)(x - e_0)$ collapsing all
of $M = [-2, 2]$ onto $e_0$. -/
def monostableVF (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  doubleWellBump x • (-(x - doubleWellUnit))

/-- Definitional equality for `monostableVF`. -/
lemma monostableVF_def : monostableVF = fun x ↦ doubleWellBump x • (-(x - doubleWellUnit)) := by
  rfl

/-- Coordinate evaluation of `monostableVF`. -/
@[simp, grind =]
lemma monostableVF_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    monostableVF x i = -(doubleWellBump x * (x i - 1)) := by simp [monostableVF_def]; ring

private lemma contDiff_monostableVF : ContDiff ℝ 1 monostableVF :=
  doubleWellBump.contDiff.smul (contDiff_id.sub contDiff_const).neg

private lemma monostableVF_zero_outside {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4) : monostableVF x = 0 := by
  have hle : doubleWellBump.rOut ≤ dist x 0 := (not_le.mp (by simpa [mem_closedBall] using hx)).le
  simp [monostableVF_def, doubleWellBump.zero_of_le_dist hle]

/-- Global continuous $C^1$ monostable flow generated by `monostableVF`. -/
def monostableFlow : Flow ℝ (EuclideanSpace ℝ (Fin 1)) :=
  compactSupportFlow monostableVF contDiff_monostableVF fun _ ↦ monostableVF_zero_outside

/-- Initial-condition evaluation for `monostableFlow`. -/
@[simp, grind =]
lemma monostableFlow_zero (x : EuclideanSpace ℝ (Fin 1)) : monostableFlow 0 x = x :=
  monostableFlow.map_zero_apply x

/-- Every trajectory of `monostableFlow` solves $\dot{\bm{x}} = \mathrm{monostableVF}(\bm{x})$. -/
theorem hasDerivAt_monostableFlow (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ monostableFlow s x) (monostableVF (monostableFlow t x)) t :=
  hasDerivAt_compactSupportFlow monostableVF contDiff_monostableVF _ x t

private lemma monostableFlow_eq_exp_on_stateSpace {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ∈ doubleWellStateSpace) {t : ℝ} (ht : 0 ≤ t) :
    monostableFlow t x₀ = doubleWellUnit + Real.exp (-t) • (x₀ - doubleWellUnit) ∧
    monostableFlow t x₀ ∈ doubleWellStateSpace := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun s ↦ doubleWellUnit + Real.exp (-s) • (x₀ - doubleWellUnit)
  have hγ_M : ∀ s ≥ 0, γ s ∈ doubleWellStateSpace := fun s hs ↦ by
    have hexp_pos : 0 < Real.exp (-s) := Real.exp_pos _
    have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [mem_doubleWellStateSpace_iff, show γ s 0 = 1 + Real.exp (-s) * (x₀ 0 - 1) by simp [γ]]
    exact ⟨by nlinarith [hx₀.1], by nlinarith [hx₀.2]⟩
  have hγd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt γ (monostableVF (γ s)) (Ici 0) s := fun s hs ↦ by
    have hM := hγ_M s hs
    have hcb : γ s ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 := by
      rw [mem_closedBall, dist_zero_right, norm_finOne_eq, abs_le]
      exact ⟨by linarith [hM.1], by linarith [hM.2]⟩
    have hb1 : doubleWellBump (γ s) = 1 :=
      doubleWellBump.one_of_mem_closedBall (by simpa using hcb)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-s) * (-1)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    have hvf : monostableVF (γ s) = (Real.exp (-s) * (-1)) • (x₀ - doubleWellUnit) := by
      ext i; fin_cases i; simp [monostableVF_def, hb1, γ]
    rw [hvf]
    exact ((hexp.smul_const (x₀ - doubleWellUnit)).const_add doubleWellUnit).hasDerivWithinAt
  have heq : monostableFlow t x₀ = γ t :=
    compactSupportFlow_eqOn_Ici monostableVF contDiff_monostableVF _ (by simp [γ]) hγd ht
  exact ⟨heq, heq ▸ hγ_M t ht⟩

private lemma omegaLimitPt_monostableFlow_of_mem {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ∈ doubleWellStateSpace) : monostableFlow.omegaLimitPt x₀ = {doubleWellUnit} := by
  refine omegaLimitPt_eq_singleton_of_tendsto ?_
  have hev : (fun t : ℝ ↦ monostableFlow t x₀) =ᶠ[atTop]
      fun t : ℝ ↦ doubleWellUnit + Real.exp (-t) • (x₀ - doubleWellUnit) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (monostableFlow_eq_exp_on_stateSpace hx₀ ht).1
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have htend : Tendsto (fun t : ℝ ↦ doubleWellUnit + Real.exp (-t) • (x₀ - doubleWellUnit))
      atTop (𝓝 doubleWellUnit) := by
    simpa using (tendsto_const_nhds (x := doubleWellUnit)).add
      (hexp.smul (tendsto_const_nhds (x := x₀ - doubleWellUnit)))
  exact htend.congr' hev.symm

private lemma pos_volume_basin_zero_nhds {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x 0 ∈ Ioo (-2 : ℝ) 0) : ∀ U ∈ 𝓝 x, 0 < volume (doubleWellBasins 0 ∩ U) := by
  intro U hU
  have hVU : finOneLIE ⁻¹' Ioo (-2 : ℝ) 0 ∩ U ∈ 𝓝 x :=
    Filter.inter_mem ((isOpen_Ioo.preimage finOneLIE.continuous).mem_nhds hx) hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hVU
  exact (isOpen_ball.measure_pos volume ⟨x, mem_ball_self hδ⟩).trans_le
    (measure_mono fun y hy ↦ ⟨⟨(hball hy).1.1.le, (hball hy).1.2⟩, (hball hy).2⟩)

private lemma volume_real_doubleWellBasins_zero : volume.real (doubleWellBasins 0) = 2 := by
  rw [Measure.real_def, doubleWellBasins_def, Matrix.cons_val_zero,
    volume_preimage_finOne measurableSet_Ico, Real.volume_Ico]; norm_num

private lemma volume_real_doubleWellStateSpace : volume.real doubleWellStateSpace = 4 := by
  rw [Measure.real_def, doubleWellStateSpace_def,
    volume_preimage_finOne measurableSet_Icc, Real.volume_Icc]; norm_num

/-- **Theorem 3.3 instantiated on `doubleWellFlow` vs. `monostableFlow`**: missing the left
attractor $A_0 = \{-e_0\}$ yields strictly positive statistical error on $B_0$ and topological
error $\ge 1/2$ on $M$. -/
theorem doubleWell_missingAttractor_errors :
    0 < statisticalError doubleWellFlow monostableFlow 1 (doubleWellBasins 0) ∧
    1 / 2 ≤ topologicalError doubleWellFlow monostableFlow 0.25 1 doubleWellStateSpace := by
  have hB0_meas : MeasurableSet (doubleWellBasins 0) :=
    measurableSet_Ico.preimage finOneLIE.continuous.measurable
  have hB0_conn : IsConnected (doubleWellBasins 0) := by
    rw [doubleWellBasins_def, Matrix.cons_val_zero, image_finOneLIE_symm]
    exact (isConnected_Ico (by norm_num)).image _ finOneLIE.symm.continuous.continuousOn
  have hB0_vol : 0 < volume.real (doubleWellBasins 0) := by
    rw [volume_real_doubleWellBasins_zero]; norm_num
  have hM_vol : 0 < volume.real doubleWellStateSpace := by
    rw [volume_real_doubleWellStateSpace]; norm_num
  have hM_invR : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ doubleWellStateSpace,
      monostableFlow t x ∈ doubleWellStateSpace :=
    fun _ ht _ hx ↦ (monostableFlow_eq_exp_on_stateSpace hx ht).2
  have hmiss : ∀ x ∈ doubleWellBasins 0,
      ∃ j ≠ (0 : Fin 2), monostableFlow.omegaLimitPt x ⊆ doubleWellAttractors j :=
    fun x hx ↦ ⟨1, by decide, by
      rw [omegaLimitPt_monostableFlow_of_mem (isAttractor_doubleWellFlow_zero.basin_subset hx),
        doubleWellAttractors_one]⟩
  have hdens : ∀ x ∈ doubleWellAttractors 0, ∀ U ∈ 𝓝 x, 0 < volume (doubleWellBasins 0 ∩ U) := by
    rintro x rfl; exact pos_volume_basin_zero_nhds (by simp)
  have hstat := (statisticalError_missingAttractor_case1 isCompact_doubleWellStateSpace hM_invR
    zero_lt_one isMultistableDecomposition_doubleWellFlow 0 hB0_conn hB0_meas hB0_vol hdens
    hmiss).1
  have hsep : ∀ j ≠ (0 : Fin 2), ∀ a ∈ doubleWellAttractors 0,
      ∀ b ∈ doubleWellAttractors j, (1 : ℝ) ≤ dist a b := by
    intro j hj a ha b hb; fin_cases j
    · exact False.elim (hj rfl)
    · dsimp at hb; rw [doubleWellAttractors_zero, mem_singleton_iff] at ha
      rw [doubleWellAttractors_one, mem_singleton_iff] at hb
      rw [ha, hb, dist_finOne_eq]; simp; norm_num
  have htop := topologicalError_missingAttractor_case1_le_of_sep doubleWellFlow monostableFlow
    isCompact_doubleWellStateSpace (fun t ht _ hx ↦ forwardInvariant_doubleWellStateSpace t ht hx)
    hM_invR isMultistableDecomposition_doubleWellFlow 0 hB0_meas hM_vol hmiss
    (epsLam := 0.25) hsep
  rw [volume_real_doubleWellBasins_zero, volume_real_doubleWellStateSpace] at htop
  exact ⟨hstat, by linarith⟩

/-- Pure cubic polynomial basis $\psi_{\mathrm{cubic}}(x) = (x_0, x_0^3)$ on $\mathbb{R}^1$. -/
def cubicLibrary : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun x ↦ x 0, fun x ↦ (x 0) ^ 3]

/-- Definitional equality for `cubicLibrary`. -/
lemma cubicLibrary_def :
    cubicLibrary = ![fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0, fun x ↦ (x 0) ^ 3] := by rfl

/-- Evaluation of `cubicLibrary 0` and `cubicLibrary 1`. -/
@[simp, grind =]
lemma cubicLibrary_zero (x : EuclideanSpace ℝ (Fin 1)) : cubicLibrary 0 x = x 0 := by rfl

/-- Evaluation of `cubicLibrary 1`. -/
@[simp, grind =]
lemma cubicLibrary_one (x : EuclideanSpace ℝ (Fin 1)) : cubicLibrary 1 x = (x 0) ^ 3 := by rfl

/-- Smoothly cut-off cubic basis $\psi(x) = (b(x) x_0, b(x) x_0^3)$ agreeing with `cubicLibrary`
on $M = [-2, 2]$ and generating global $C^1$ flows for all $\theta$. -/
def doubleWellLibrary : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  ![fun x ↦ doubleWellBump x * x 0, fun x ↦ doubleWellBump x * (x 0) ^ 3]

/-- Definitional equality for `doubleWellLibrary`. -/
lemma doubleWellLibrary_def : doubleWellLibrary =
    ![fun x : EuclideanSpace ℝ (Fin 1) ↦ doubleWellBump x * x 0,
      fun x ↦ doubleWellBump x * (x 0) ^ 3] := by rfl

/-- Evaluation of `doubleWellLibrary 0`. -/
@[simp, grind =]
lemma doubleWellLibrary_zero (x : EuclideanSpace ℝ (Fin 1)) :
    doubleWellLibrary 0 x = doubleWellBump x * x 0 := by rfl

/-- Evaluation of `doubleWellLibrary 1`. -/
@[simp, grind =]
lemma doubleWellLibrary_one (x : EuclideanSpace ℝ (Fin 1)) :
    doubleWellLibrary 1 x = doubleWellBump x * (x 0) ^ 3 := by rfl

/-- Ground-truth parameter matrix $\theta_{\mathrm{GT}} = [1, -1]^T$ of `doubleWellVF`. -/
def doubleWellTheta : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]

/-- Definitional equality for `doubleWellTheta`. -/
lemma doubleWellTheta_def : doubleWellTheta = Matrix.of ![![1], ![-1]] := by rfl

/-- On $M = [-2, 2]$, `doubleWellVF` equals `linearLibraryVF cubicLibrary doubleWellTheta`. -/
theorem doubleWellVF_eq_cubicLibrary_on_stateSpace {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ doubleWellStateSpace) :
    doubleWellVF x = linearLibraryVF cubicLibrary doubleWellTheta x := by
  have hcb : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 := by
    rw [mem_closedBall, dist_zero_right, norm_finOne_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  ext j; fin_cases j; dsimp
  rw [doubleWellVF_apply_of_mem_closedBall hcb, linearLibraryVF_apply, Fin.sum_univ_two]
  simp [doubleWellTheta_def]; ring

/-- The trajectory of `doubleWellFlow` starting at $x_0 = -\frac{1}{2} e_0 \in B_0$ does not solve
any nontrivial algebraic equation in $\{x_0, x_0^3\}$ on $[0, 1]$. -/
theorem not_solvesAlgebraicEqOn_cubicLibrary_doubleWellFlow :
    ¬ SolvesAlgebraicEqOn cubicLibrary
        (fun t ↦ doubleWellFlow t (-(1 / 2 : ℝ) • doubleWellUnit)) (Icc 0 1) := by
  rw [solvesAlgebraicEqOn_def]; rintro ⟨v, hv_ne, hv_eq⟩
  set x₀ : EuclideanSpace ℝ (Fin 1) := -(1 / 2 : ℝ) • doubleWellUnit
  have hx₀0 : x₀ 0 = -1 / 2 := by simp [x₀]; norm_num
  have hx₀_B : x₀ ∈ doubleWellBasins 0 := by rw [mem_doubleWellBasins_zero_iff, hx₀0]; norm_num
  have h0 := hv_eq 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hv_eq 1 ⟨zero_le_one, le_rfl⟩
  rw [Fin.sum_univ_two] at h0 h1
  simp only [cubicLibrary_zero, cubicLibrary_one, doubleWellFlow_zero] at h0 h1
  rw [hx₀0] at h0
  have hv0 : v 0 = -(1 / 4) * v 1 := by linarith
  have hy1 := doubleWellFlow_apply_of_neg hx₀_B (zero_le_one : (0 : ℝ) ≤ 1)
  have hfactor : v 0 * doubleWellFlow 1 x₀ 0 + v 1 * (doubleWellFlow 1 x₀ 0) ^ 3 =
      doubleWellFlow 1 x₀ 0 * (v 0 + v 1 * (doubleWellFlow 1 x₀ 0) ^ 2) := by ring
  rw [hfactor] at h1
  have hquad : v 0 + v 1 * (doubleWellFlow 1 x₀ 0) ^ 2 = 0 :=
    (mul_eq_zero.mp h1).resolve_left hy1.2.2.ne
  have hden_pos : 0 < 1 + ((x₀ 0)⁻¹ ^ 2 - 1) * Real.exp (-2 * (1 : ℝ)) := by rw [hx₀0]; positivity
  have hsq1 : (doubleWellFlow 1 x₀ 0) ^ 2 = 1 / (1 + 3 * Real.exp (-2)) := by
    rw [hy1.1, div_pow, Real.sq_sqrt hden_pos.le, hx₀0]; norm_num
  have hsq_ne : (doubleWellFlow 1 x₀ 0) ^ 2 ≠ 1 / 4 := by
    rw [hsq1]; intro heq
    have hne : 1 + 3 * Real.exp (-2) ≠ 0 := by positivity
    have h4 : 1 + 3 * Real.exp (-2) = 4 := by field_simp [hne] at heq; linarith
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  rw [hv0] at hquad
  have hv1 : v 1 = 0 := (mul_eq_zero.mp
    (show v 1 * ((doubleWellFlow 1 x₀ 0) ^ 2 - 1 / 4) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr hsq_ne)
  exact hv_ne (by ext i; fin_cases i <;> simp [hv0, hv1])

/-- **Theorem 4.1 instantiated on `doubleWellFlow`**: `doubleWellFlow` belongs to
`libraryFlowClass doubleWellLibrary` and is strictly learnable across all horizons $T > 0$ from
training basin $B_0 = [-2, 0)$ to unseen test basin $B_1 = (0, 2]$. -/
theorem strictlyLearnable_doubleWellLibrary :
    doubleWellFlow ∈ libraryFlowClass doubleWellLibrary ∧
    IsStrictlyLearnableStatAllHorizons doubleWellFlow
      (libraryFlowClass doubleWellLibrary) (doubleWellBasins 0) (doubleWellBasins 1) := by
  have hvf_eq : ∀ y, linearLibraryVF doubleWellLibrary doubleWellTheta y = doubleWellVF y := by
    intro y; ext j; fin_cases j
    rw [linearLibraryVF_apply, Fin.sum_univ_two]; simp [doubleWellTheta_def]; ring
  have hφ_lib : ∀ x t, HasDerivAt (fun s ↦ doubleWellFlow s x)
      (linearLibraryVF doubleWellLibrary doubleWellTheta (doubleWellFlow t x)) t := by
    intro x t; rw [hvf_eq]; exact hasDerivAt_doubleWellFlow x t
  have hψ_cd : ∀ i : Fin 2, ContDiff ℝ 1 (doubleWellLibrary i) := fun i ↦ by
    fin_cases i
    · exact doubleWellBump.contDiff.mul finOneLIE.contDiff
    · exact doubleWellBump.contDiff.mul (finOneLIE.contDiff.pow 3)
  let x₀ : EuclideanSpace ℝ (Fin 1) := -(1 / 2 : ℝ) • doubleWellUnit
  have hx₀0 : x₀ 0 = -1 / 2 := by simp [x₀]; norm_num
  have hx₀_B : x₀ ∈ doubleWellBasins 0 := by rw [mem_doubleWellBasins_zero_iff, hx₀0]; norm_num
  have hno_alg : ¬ SolvesAlgebraicEqOn doubleWellLibrary (fun t ↦ doubleWellFlow t x₀)
      (Icc 0 1) := by
    rw [solvesAlgebraicEqOn_def]; rintro ⟨v, hv_ne, hv_eq⟩
    refine not_solvesAlgebraicEqOn_cubicLibrary_doubleWellFlow ?_
    rw [solvesAlgebraicEqOn_def]; refine ⟨v, hv_ne, fun t ht ↦ ?_⟩
    change ∑ i : Fin 2, v i * cubicLibrary i (doubleWellFlow t x₀) = 0
    have htM := forwardInvariant_doubleWellStateSpace t ht.1
      (isAttractor_doubleWellFlow_zero.basin_subset hx₀_B)
    have hcb : doubleWellFlow t x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 := by
      rw [mem_closedBall, dist_zero_right, norm_finOne_eq, abs_le]
      exact ⟨by linarith [htM.1], by linarith [htM.2]⟩
    have hb1 : doubleWellBump (doubleWellFlow t x₀) = 1 :=
      doubleWellBump.one_of_mem_closedBall (by simpa using hcb)
    have h := hv_eq t ht; rw [Fin.sum_univ_two] at h ⊢
    simp only [doubleWellLibrary_zero, doubleWellLibrary_one, hb1, one_mul] at h
    simpa only [cubicLibrary_zero, cubicLibrary_one] using h
  refine ⟨(mem_libraryFlowClass_iff doubleWellLibrary doubleWellFlow).mpr
      ⟨doubleWellTheta, hφ_lib⟩,
    strictlyLearnableStatAllHorizons_libraryVF hψ_cd doubleWellTheta hφ_lib (doubleWellBasins 1)
      (isCompact_doubleWellStateSpace.isBounded.subset
        isAttractor_doubleWellFlow_zero.basin_subset)
      (pos_volume_basin_zero_nhds (by rw [hx₀0]; norm_num)) zero_lt_one hno_alg⟩

/-- **Theorem 4.2 instantiated on `doubleWellFlow`**: `contDiffOneFlows` is not strictly learnable
from $B_0$ to $B_1$, admitting an infinite $C^1$ family with zero error on $B_0$ and uniform
positive error on $B_1$. -/
theorem not_strictlyLearnable_contDiffOne_doubleWellFlow :
    ¬ IsStrictlyLearnableStat doubleWellFlow
        (contDiffOneFlows (EuclideanSpace ℝ (Fin 1)))
        (doubleWellBasins 0) (doubleWellBasins 1) 1 ∧
    ∃ (H₀ : Set (Flow ℝ (EuclideanSpace ℝ (Fin 1)))) (ε : ℝ),
      0 < ε ∧ H₀.Infinite ∧ H₀ ⊆ contDiffOneFlows (EuclideanSpace ℝ (Fin 1)) ∧
      ∀ ψ ∈ H₀, statisticalError doubleWellFlow ψ 1 (doubleWellBasins 0) = 0 ∧
        ε ≤ statisticalError doubleWellFlow ψ 1 (doubleWellBasins 1) := by
  let xstar : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • doubleWellUnit
  have hball_sub : ball xstar (2 * (1 / 8 : ℝ)) ⊆
      doubleWellBasins 1 \ doubleWellAttractors 1 := by
    intro x hx; rw [mem_ball, dist_finOne_eq, show xstar 0 = 1 / 2 by simp [xstar]] at hx
    have hb := abs_lt.mp hx
    refine ⟨⟨by linarith, by linarith⟩, fun heq ↦ ?_⟩
    rw [doubleWellAttractors_one, mem_singleton_iff] at heq
    have h1 : x 0 = 1 := by rw [heq, doubleWellUnit_apply]
    linarith
  have hdisj : Disjoint (doubleWellBasins 0) (ball xstar (2 * (1 / 8 : ℝ))) :=
    disjoint_left.mpr fun _ hx0 hxb ↦ by linarith [hx0.2, (hball_sub hxb).1.1]
  exact not_isStrictlyLearnableStat_contDiffOne isMultistableDecomposition_doubleWellFlow
    contDiff_doubleWellVF hasDerivAt_doubleWellFlow (by norm_num : (0 : ℝ) < 1 / 8) zero_lt_one
    hball_sub (hball_sub.trans sdiff_subset)
    (isCompact_doubleWellStateSpace.isBounded.subset isAttractor_doubleWellFlow_one.basin_subset)
    isAttractor_doubleWellFlow_zero.forward_invariant_basin hdisj

/-- **Joint OODG theorem instantiation on the 1D multistable double-well system**: simultaneously
witnesses `IsMultistableDecomposition`, Theorem 3.3, Theorem 4.1, and Theorem 4.2. -/
theorem doubleWell_theorems_instantiated :
    IsMultistableDecomposition doubleWellFlow doubleWellStateSpace
      doubleWellAttractors doubleWellBasins doubleWellSeparatrix ∧
    0 < statisticalError doubleWellFlow monostableFlow 1 (doubleWellBasins 0) ∧
    1 / 2 ≤ topologicalError doubleWellFlow monostableFlow 0.25 1 doubleWellStateSpace ∧
    IsStrictlyLearnableStatAllHorizons doubleWellFlow
      (libraryFlowClass doubleWellLibrary) (doubleWellBasins 0) (doubleWellBasins 1) ∧
    ¬ IsStrictlyLearnableStat doubleWellFlow
      (contDiffOneFlows (EuclideanSpace ℝ (Fin 1)))
      (doubleWellBasins 0) (doubleWellBasins 1) 1 ∧
    ∃ (H₀ : Set (Flow ℝ (EuclideanSpace ℝ (Fin 1)))) (ε : ℝ),
      0 < ε ∧ H₀.Infinite ∧ H₀ ⊆ contDiffOneFlows (EuclideanSpace ℝ (Fin 1)) ∧
      ∀ ψ ∈ H₀, statisticalError doubleWellFlow ψ 1 (doubleWellBasins 0) = 0 ∧
        ε ≤ statisticalError doubleWellFlow ψ 1 (doubleWellBasins 1) :=
  ⟨isMultistableDecomposition_doubleWellFlow,
    doubleWell_missingAttractor_errors.1,
    doubleWell_missingAttractor_errors.2,
    strictlyLearnable_doubleWellLibrary.2,
    not_strictlyLearnable_contDiffOne_doubleWellFlow.1,
    not_strictlyLearnable_contDiffOne_doubleWellFlow.2⟩

end Papers.arxiv_2402_18377
