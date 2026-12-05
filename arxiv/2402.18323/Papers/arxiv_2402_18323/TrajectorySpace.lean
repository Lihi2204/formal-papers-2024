module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Topology.PathSpace.Moore

import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Space of Continuous Finite-Duration Trajectories

This module formalizes the space $\mathcal{X} = \bigcup_{T \in \mathbb{R}_{\ge 0}} C([0, T], X)$
of continuous finite-duration trajectories in $X$, its stopped-path metric $\varrho_{\mathcal{X}}$,
its Polish space structure when $X$ is Polish, its homeomorphism with `TauCeti.MoorePath X`, and
the continuity of running suprema over variable closed intervals $[0, h(z)]$.

## Main declarations

- `Papers.«arxiv-2402.18323».Trajectory`: continuous trajectories `γ : [0, T] → X` of duration
  `T : ℝ≥0`.
- `Papers.«arxiv-2402.18323».Trajectory.eval`, `Papers.«arxiv-2402.18323».Trajectory.source`,
  `Papers.«arxiv-2402.18323».Trajectory.target`, `Papers.«arxiv-2402.18323».Trajectory.refl`,
  `Papers.«arxiv-2402.18323».Trajectory.constOfLength`,
  `Papers.«arxiv-2402.18323».Trajectory.map`: stopped-path evaluation, endpoints, constant
  trajectories, and pushforward along continuous maps.
- `Papers.«arxiv-2402.18323».Trajectory.ext_eval`,
  `Papers.«arxiv-2402.18323».Trajectory.continuous_eval`,
  `Papers.«arxiv-2402.18323».Trajectory.eval_of_le`,
  `Papers.«arxiv-2402.18323».Trajectory.eval_of_ge`: extensionality and stopped-path evaluation
  properties.
- `Papers.«arxiv-2402.18323».trajectoryEquivMoorePath`: equivalence
  `Trajectory X ≃ TauCeti.MoorePath X`.
- `Papers.«arxiv-2402.18323».Trajectory.toBoundedContinuous`,
  `Papers.«arxiv-2402.18323».Trajectory.instMetricSpaceTrajectory`,
  `Papers.«arxiv-2402.18323».Trajectory.dist_eq_sSup_Icc`,
  `Papers.«arxiv-2402.18323».Trajectory.continuous_duration`,
  `Papers.«arxiv-2402.18323».Trajectory.continuous_eval_uncurry`: stopped-path metric on
  `Trajectory X` and joint continuity of evaluation.
- `Papers.«arxiv-2402.18323».Trajectory.instCompleteSpaceTrajectory`,
  `Papers.«arxiv-2402.18323».Trajectory.instSeparableSpaceTrajectory`: completeness and
  separability of `Trajectory X` (so `PolishSpace (Trajectory X)` synthesizes automatically under
  standard Lean axioms).
- `Papers.«arxiv-2402.18323».trajectoryHomeomorphMoorePath`: homeomorphism
  `Trajectory X ≃ₜ TauCeti.MoorePath X`.
- `Papers.«arxiv-2402.18323».continuous_sSup_Icc_le`,
  `Papers.«arxiv-2402.18323».continuous_sSup_Icc_le_real`: continuity of
  `z ↦ sup_{t ∈ [0, h z]} f (z, t)`.
- `Papers.«arxiv-2402.18323».not_triangle_minDurationDist_real`: counterexample showing the
  literal `min`-interval formula in `\label{eq:RhoXX}` violates the triangle inequality on `ℝ`.

## Source correspondence

- `main.tex` (`arXiv:2402.18323v1`):
  - Equation `\label{eq:defofXX}` (lines 771–774): `Papers.«arxiv-2402.18323».Trajectory`.
  - Equation `\label{eq:RhoXX}` (lines 779–782):
    `Papers.«arxiv-2402.18323».Trajectory.instMetricSpaceTrajectory`,
    `Papers.«arxiv-2402.18323».Trajectory.dist_eq_sSup_Icc`,
    `Papers.«arxiv-2402.18323».not_triangle_minDurationDist_real`.
  - Proposition `\label{prop:XPolish}` (lines 786–802):
    `Papers.«arxiv-2402.18323».Trajectory.instCompleteSpaceTrajectory`,
    `Papers.«arxiv-2402.18323».Trajectory.instSeparableSpaceTrajectory`,
    `Papers.«arxiv-2402.18323».Trajectory.polishSpace`.
  - Lemma `\label{lemma:supCont}` (lines 950–985):
    `Papers.«arxiv-2402.18323».continuous_sSup_Icc_le`,
    `Papers.«arxiv-2402.18323».continuous_sSup_Icc_le_real`.

## Formalization notes

In `main.tex` (`\label{eq:RhoXX}`, lines 779–782), the supremum in
$\varrho_{\mathcal{X}}(\bar x_1, \bar x_2)$ is written over $[0, \min\{T_1, T_2\}]$ instead of
$[0, \max\{T_1, T_2\}]$, which violates the triangle inequality on $X = \mathbb{R}$
(`not_triangle_minDurationDist_real`). Extending each trajectory constantly by its terminal state
(`Trajectory.eval`) yields the genuine Polish metric `dist_eq_sSup_Icc` over
$[0, \max\{T_1, T_2\}]$.
-/

public section

open Filter Topology
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2402_18323

/-- A continuous finite-duration trajectory in `X`: a duration `T ≥ 0` together with a continuous
path `[0, T] → X`. -/
@[ext]
structure Trajectory (X : Type*) [TopologicalSpace X] where
  /-- The duration `T ≥ 0` of the trajectory. -/
  duration : ℝ≥0
  /-- The continuous path `[0, duration] → X`. -/
  toFun : Set.Icc (0 : ℝ) duration → X
  /-- Continuity of the underlying path on `[0, duration]`. -/
  continuous_toFun : Continuous toFun

section Basic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace Trajectory

/-- Stopped-path evaluation of a trajectory `γ` at time `t : ℝ≥0`, extending `γ` constantly by
its terminal state for `t ≥ γ.duration`. -/
def eval (γ : Trajectory X) (t : ℝ≥0) : X :=
  γ.toFun ⟨min t γ.duration, le_min t.2 γ.duration.2, min_le_right _ _⟩

theorem eval_def (γ : Trajectory X) (t : ℝ≥0) :
    γ.eval t = γ.toFun ⟨min t γ.duration, le_min t.2 γ.duration.2, min_le_right _ _⟩ := by
  rfl

/-- The initial state `γ(0)` of a trajectory. -/
def source (γ : Trajectory X) : X :=
  γ.eval 0

/-- The terminal state `γ(duration)` of a trajectory. -/
def target (γ : Trajectory X) : X :=
  γ.eval γ.duration

theorem source_def (γ : Trajectory X) : γ.source = γ.eval 0 := by
  rfl

theorem target_def (γ : Trajectory X) : γ.target = γ.eval γ.duration := by
  rfl

@[simp]
theorem eval_zero (γ : Trajectory X) : γ.eval 0 = γ.source := by
  rfl

@[simp]
theorem eval_duration (γ : Trajectory X) : γ.eval γ.duration = γ.target := by
  rfl

/-- On `[0, γ.duration]`, stopped-path evaluation agrees with `γ.toFun`. -/
theorem eval_of_le (γ : Trajectory X) {t : ℝ≥0} (ht : t ≤ γ.duration) :
    γ.eval t = γ.toFun ⟨t, t.2, ht⟩ := by
  simp only [eval_def]
  congr 1
  ext
  exact min_eq_left ht

/-- For `t ≥ γ.duration`, stopped-path evaluation is constant at `γ.target`. -/
theorem eval_of_ge (γ : Trajectory X) {t : ℝ≥0} (ht : γ.duration ≤ t) :
    γ.eval t = γ.target := by
  rw [target_def, eval_def, eval_def]
  congr 1
  ext
  dsimp only
  rw [min_eq_right (NNReal.coe_le_coe.2 ht), min_self]

@[simp]
theorem eval_min_duration (γ : Trajectory X) (t : ℝ≥0) :
    γ.eval (min t γ.duration) = γ.eval t := by
  rcases le_total t γ.duration with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, γ.eval_of_ge ht, target_def]

/-- Two trajectories are equal iff they have the same duration and agree at all times
`t : ℝ≥0`. -/
@[ext]
theorem ext_eval {γ₁ γ₂ : Trajectory X} (hd : γ₁.duration = γ₂.duration)
    (h : ∀ t : ℝ≥0, γ₁.eval t = γ₂.eval t) : γ₁ = γ₂ := by
  rcases γ₁ with ⟨T₁, f₁, hf₁⟩
  rcases γ₂ with ⟨T₂, f₂, hf₂⟩
  dsimp only at hd
  subst hd
  congr 1
  ext ⟨t, ht0, htT⟩
  exact (eval_of_le ⟨T₁, f₁, hf₁⟩ (t := ⟨t, ht0⟩) htT).symm.trans
    ((h ⟨t, ht0⟩).trans (eval_of_le ⟨T₁, f₂, hf₂⟩ (t := ⟨t, ht0⟩) htT))

/-- Stopped-path evaluation `γ.eval : ℝ≥0 → X` is continuous for every trajectory `γ`. -/
@[fun_prop]
theorem continuous_eval (γ : Trajectory X) : Continuous γ.eval :=
  γ.continuous_toFun.comp (Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _)

/-- The constant trajectory at `x : X` of duration `0`. -/
def refl (x : X) : Trajectory X where
  duration := 0
  toFun _ := x
  continuous_toFun := continuous_const

@[simp]
theorem duration_refl (x : X) : (refl x).duration = 0 := by
  rfl

@[simp]
theorem eval_refl (x : X) (t : ℝ≥0) : (refl x).eval t = x := by
  rfl

@[simp]
theorem source_refl (x : X) : (refl x).source = x := by
  rfl

@[simp]
theorem target_refl (x : X) : (refl x).target = x := by
  rfl

/-- The constant trajectory at `x : X` of duration `T`. -/
def constOfLength (x : X) (T : ℝ≥0) : Trajectory X where
  duration := T
  toFun _ := x
  continuous_toFun := continuous_const

@[simp]
theorem duration_constOfLength (x : X) (T : ℝ≥0) : (constOfLength x T).duration = T := by
  rfl

@[simp]
theorem eval_constOfLength (x : X) (T t : ℝ≥0) : (constOfLength x T).eval t = x := by
  rfl

@[simp]
theorem source_constOfLength (x : X) (T : ℝ≥0) : (constOfLength x T).source = x := by
  rfl

@[simp]
theorem target_constOfLength (x : X) (T : ℝ≥0) : (constOfLength x T).target = x := by
  rfl

@[simp]
theorem constOfLength_zero (x : X) : constOfLength x 0 = refl x := by
  rfl

/-- Pushforward of a trajectory along a continuous map `f : C(X, Y)`. -/
def map (f : C(X, Y)) (γ : Trajectory X) : Trajectory Y where
  duration := γ.duration
  toFun t := f (γ.toFun t)
  continuous_toFun := f.continuous.comp γ.continuous_toFun

@[simp]
theorem duration_map (f : C(X, Y)) (γ : Trajectory X) : (γ.map f).duration = γ.duration := by
  rfl

@[simp]
theorem eval_map (f : C(X, Y)) (γ : Trajectory X) (t : ℝ≥0) :
    (γ.map f).eval t = f (γ.eval t) := by
  rfl

@[simp]
theorem source_map (f : C(X, Y)) (γ : Trajectory X) : (γ.map f).source = f γ.source := by
  rfl

@[simp]
theorem target_map (f : C(X, Y)) (γ : Trajectory X) : (γ.map f).target = f γ.target := by
  rfl

@[simp]
theorem map_refl (f : C(X, Y)) (x : X) : (refl x).map f = refl (f x) := by
  rfl

@[simp]
theorem map_id (γ : Trajectory X) : γ.map (.id X) = γ := by
  rfl

@[simp]
theorem map_map (g : C(Y, Z)) (f : C(X, Y)) (γ : Trajectory X) :
    (γ.map f).map g = γ.map (g.comp f) := by
  rfl

end Trajectory

/-- Equivalence between `Trajectory X` and `TauCeti.MoorePath X` via stopped-path extension. -/
@[expose]
def trajectoryEquivMoorePath : Trajectory X ≃ TauCeti.MoorePath X where
  toFun γ :=
    { toContinuousMap := ⟨γ.eval, γ.continuous_eval⟩
      length := γ.duration
      apply_of_length_le' t ht := (γ.eval_of_ge ht).trans (Trajectory.target_def γ) }
  invFun γ :=
    { duration := γ.length
      toFun t := γ ⟨t.1, t.2.1⟩
      continuous_toFun := γ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _) }
  left_inv γ := by
    refine Trajectory.ext_eval rfl fun t ↦ ?_
    change γ.eval (min t γ.duration) = γ.eval t
    exact γ.eval_min_duration t
  right_inv γ := by
    refine TauCeti.MoorePath.ext rfl fun t ↦ ?_
    change γ (min t γ.length) = γ t
    exact γ.apply_min_length t

@[simp]
theorem trajectoryEquivMoorePath_apply_length (γ : Trajectory X) :
    (trajectoryEquivMoorePath γ).length = γ.duration := by
  rfl

@[simp]
theorem trajectoryEquivMoorePath_apply_coe (γ : Trajectory X) (t : ℝ≥0) :
    trajectoryEquivMoorePath γ t = γ.eval t := by
  rfl

@[simp]
theorem trajectoryEquivMoorePath_symm_apply_duration (γ : TauCeti.MoorePath X) :
    (trajectoryEquivMoorePath.symm γ).duration = γ.length := by
  rfl

@[simp]
theorem trajectoryEquivMoorePath_symm_apply_coe (γ : TauCeti.MoorePath X) (t : ℝ≥0) :
    (trajectoryEquivMoorePath.symm γ).eval t = γ t :=
  γ.apply_min_length t

@[simp]
theorem trajectoryEquivMoorePath_symm_apply_toFun (γ : TauCeti.MoorePath X)
    (t : Set.Icc (0 : ℝ) γ.length) :
    (trajectoryEquivMoorePath.symm γ).toFun t = γ ⟨t.1, t.2.1⟩ := by
  rfl

end Basic

section MetricAndPolish

variable {X : Type*} [MetricSpace X]

namespace Trajectory

/-- View a trajectory `γ` as a bounded continuous function `ℝ≥0 →ᵇ X` via `γ.eval`. -/
noncomputable def toBoundedContinuous (γ : Trajectory X) : ℝ≥0 →ᵇ X where
  toFun := γ.eval
  continuous_toFun := γ.continuous_eval
  map_bounded' := by
    obtain ⟨C, hC⟩ :=
      (BoundedContinuousFunction.mkOfCompact ⟨γ.toFun, γ.continuous_toFun⟩).bounded
    exact ⟨C, fun t₁ t₂ ↦ hC _ _⟩

theorem toBoundedContinuous_def (γ : Trajectory X) :
    (γ.toBoundedContinuous : ℝ≥0 → X) = γ.eval := by
  rfl

@[simp]
theorem toBoundedContinuous_apply (γ : Trajectory X) (t : ℝ≥0) :
    γ.toBoundedContinuous t = γ.eval t := by
  rfl

/-- The stopped-path metric `ϱ_𝒳` on `Trajectory X`:
`dist γ₁ γ₂ = (⨆ t : ℝ≥0, dist (γ₁.eval t) (γ₂.eval t)) + dist γ₁.duration γ₂.duration`. -/
noncomputable instance instMetricSpaceTrajectory : MetricSpace (Trajectory X) where
  dist γ₁ γ₂ :=
    dist γ₁.toBoundedContinuous γ₂.toBoundedContinuous + dist γ₁.duration γ₂.duration
  dist_self γ := by simp
  dist_comm γ₁ γ₂ := by simp only [dist_comm]
  dist_triangle γ₁ γ₂ γ₃ :=
    (add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)).trans_eq (add_add_add_comm ..)
  eq_of_dist_eq_zero {γ₁ γ₂} h := by
    have h1 : dist γ₁.toBoundedContinuous γ₂.toBoundedContinuous = 0 :=
      le_antisymm ((le_add_of_nonneg_right dist_nonneg).trans_eq h) dist_nonneg
    have h2 : dist γ₁.duration γ₂.duration = 0 :=
      le_antisymm ((le_add_of_nonneg_left dist_nonneg).trans_eq h) dist_nonneg
    exact ext_eval (eq_of_dist_eq_zero h2) fun t ↦
      DFunLike.congr_fun (eq_of_dist_eq_zero h1) t

theorem dist_def (γ₁ γ₂ : Trajectory X) :
    dist γ₁ γ₂ =
      dist γ₁.toBoundedContinuous γ₂.toBoundedContinuous + dist γ₁.duration γ₂.duration := by
  rfl

/-- The stopped-path distance equals the supremum of pointwise distances over `ℝ≥0` plus the
duration difference. -/
theorem dist_eq_iSup (γ₁ γ₂ : Trajectory X) :
    dist γ₁ γ₂ = (⨆ t : ℝ≥0, dist (γ₁.eval t) (γ₂.eval t)) + dist γ₁.duration γ₂.duration := by
  rw [dist_def, BoundedContinuousFunction.dist_eq_iSup]
  rfl

private lemma eval_min_eq_of_duration_le {γ : Trajectory X} {M : ℝ≥0}
    (hM : γ.duration ≤ M) (t : ℝ≥0) :
    γ.eval ⟨min (t : ℝ) M, le_min t.2 M.2⟩ = γ.eval t := by
  rcases le_total t M with ht | ht
  · congr 1
    ext
    exact min_eq_left (NNReal.coe_le_coe.2 ht)
  · have h1 : γ.duration ≤ ⟨min (t : ℝ) M, le_min t.2 M.2⟩ := by
      change (γ.duration : ℝ) ≤ min (t : ℝ) M
      exact le_min (NNReal.coe_le_coe.2 (hM.trans ht)) (NNReal.coe_le_coe.2 hM)
    rw [γ.eval_of_ge h1, γ.eval_of_ge (hM.trans ht)]

/-- The stopped-path distance equals the supremum of pointwise distances over `[0, max T₁ T₂]`
plus `|T₁ - T₂|`. -/
theorem dist_eq_sSup_Icc (γ₁ γ₂ : Trajectory X) :
    dist γ₁ γ₂ =
      sSup {d | ∃ t : Set.Icc (0 : ℝ) (max γ₁.duration γ₂.duration),
        dist (γ₁.eval ⟨t.1, t.2.1⟩) (γ₂.eval ⟨t.1, t.2.1⟩) = d} +
      |(γ₁.duration : ℝ) - γ₂.duration| := by
  rw [dist_eq_iSup, NNReal.dist_eq]
  congr 1
  set M : ℝ≥0 := max γ₁.duration γ₂.duration
  set S : Set ℝ :=
    {d | ∃ t : Set.Icc (0 : ℝ) M, dist (γ₁.eval ⟨t.1, t.2.1⟩) (γ₂.eval ⟨t.1, t.2.1⟩) = d}
  have hne : S.Nonempty := ⟨_, ⟨⟨0, le_rfl, M.2⟩, rfl⟩⟩
  have hbdd : BddAbove S := by
    refine ⟨dist γ₁.toBoundedContinuous γ₂.toBoundedContinuous, ?_⟩
    rintro d ⟨t, rfl⟩
    exact BoundedContinuousFunction.dist_coe_le_dist
      (f := γ₁.toBoundedContinuous) (g := γ₂.toBoundedContinuous) ⟨t.1, t.2.1⟩
  have hbdd_range : BddAbove (Set.range fun t : ℝ≥0 ↦ dist (γ₁.eval t) (γ₂.eval t)) :=
    ⟨dist γ₁.toBoundedContinuous γ₂.toBoundedContinuous,
      Set.forall_mem_range.2 fun t ↦
        BoundedContinuousFunction.dist_coe_le_dist
          (f := γ₁.toBoundedContinuous) (g := γ₂.toBoundedContinuous) t⟩
  refine le_antisymm (ciSup_le fun t ↦ ?_) (csSup_le hne ?_)
  · refine le_csSup hbdd ⟨⟨min t M, le_min t.2 M.2, min_le_right _ _⟩, ?_⟩
    rw [eval_min_eq_of_duration_le (le_max_left _ _) t,
      eval_min_eq_of_duration_le (le_max_right _ _) t]
  · rintro d ⟨t, rfl⟩
    exact le_ciSup hbdd_range ⟨t.1, t.2.1⟩

/-- The duration projection `Trajectory.duration` is `1`-Lipschitz. -/
theorem lipschitz_duration : LipschitzWith 1 (duration : Trajectory X → ℝ≥0) :=
  LipschitzWith.mk_one fun _ _ ↦ le_add_of_nonneg_left dist_nonneg

@[fun_prop]
theorem continuous_duration : Continuous (duration : Trajectory X → ℝ≥0) :=
  lipschitz_duration.continuous

/-- The stopped-path map `Trajectory.toBoundedContinuous` is `1`-Lipschitz. -/
theorem lipschitz_toBoundedContinuous :
    LipschitzWith 1 (toBoundedContinuous : Trajectory X → ℝ≥0 →ᵇ X) :=
  LipschitzWith.mk_one fun _ _ ↦ le_add_of_nonneg_right dist_nonneg

@[fun_prop]
theorem continuous_toBoundedContinuous :
    Continuous (toBoundedContinuous : Trajectory X → ℝ≥0 →ᵇ X) :=
  lipschitz_toBoundedContinuous.continuous

/-- Evaluation of trajectories is jointly continuous in the trajectory and time. -/
theorem continuous_eval_uncurry :
    Continuous (Function.uncurry (eval : Trajectory X → ℝ≥0 → X)) := by
  have h : (Function.uncurry (eval : Trajectory X → ℝ≥0 → X)) =
      (fun p : (ℝ≥0 →ᵇ X) × ℝ≥0 ↦ p.1 p.2) ∘
        Prod.map (toBoundedContinuous : Trajectory X → ℝ≥0 →ᵇ X) id :=
    rfl
  rw [h]
  exact ContinuousEval.continuous_eval.comp (continuous_toBoundedContinuous.prodMap continuous_id)

@[fun_prop]
theorem continuous_eval_comp {Z : Type*} [TopologicalSpace Z]
    {f : Z → Trajectory X} {g : Z → ℝ≥0} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z ↦ (f z).eval (g z) :=
  continuous_eval_uncurry.comp (hf.prodMk hg)

@[fun_prop]
theorem continuous_source : Continuous (source : Trajectory X → X) :=
  continuous_eval_uncurry.comp (continuous_id.prodMk continuous_const)

@[fun_prop]
theorem continuous_target : Continuous (target : Trajectory X → X) :=
  continuous_eval_uncurry.comp (continuous_id.prodMk continuous_duration)

private noncomputable def toBoundedContinuousProdDuration (γ : Trajectory X) :
    (ℝ≥0 →ᵇ X) × ℝ≥0 :=
  (γ.toBoundedContinuous, γ.duration)

private theorem isUniformEmbedding_toBoundedContinuousProdDuration :
    IsUniformEmbedding (toBoundedContinuousProdDuration : Trajectory X → (ℝ≥0 →ᵇ X) × ℝ≥0) := by
  have hLip :
      LipschitzWith 1 (toBoundedContinuousProdDuration : Trajectory X → (ℝ≥0 →ᵇ X) × ℝ≥0) :=
    LipschitzWith.mk_one fun _ _ ↦
      max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  have hAnti :
      AntilipschitzWith 2 (toBoundedContinuousProdDuration : Trajectory X → (ℝ≥0 →ᵇ X) × ℝ≥0) := by
    refine AntilipschitzWith.of_le_mul_dist fun _ _ ↦ ?_
    rw [NNReal.coe_ofNat, two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  exact hAnti.isUniformEmbedding hLip.uniformContinuous

private theorem range_toBoundedContinuousProdDuration :
    Set.range (toBoundedContinuousProdDuration : Trajectory X → (ℝ≥0 →ᵇ X) × ℝ≥0) =
      ⋂ s : ℝ≥0, {p : (ℝ≥0 →ᵇ X) × ℝ≥0 | p.1 (p.2 + s) = p.1 p.2} := by
  ext ⟨f, T⟩
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq,
    toBoundedContinuousProdDuration, Prod.mk.injEq]
  constructor
  · rintro ⟨γ, rfl, rfl⟩ s
    exact γ.eval_of_ge le_self_add
  · intro h
    let γ : Trajectory X :=
      { duration := T
        toFun := fun t ↦ f ⟨t.1, t.2.1⟩
        continuous_toFun := f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _) }
    refine ⟨γ, ?_, rfl⟩
    ext t
    simp only [toBoundedContinuous_apply]
    rcases le_total t T with ht | ht
    · exact γ.eval_of_le ht
    · obtain ⟨s, rfl⟩ := exists_add_of_le ht
      rw [γ.eval_of_ge le_self_add, target_def, γ.eval_of_le le_rfl]
      exact (h s).symm

private theorem isClosed_range_toBoundedContinuousProdDuration :
    IsClosed
      (Set.range (toBoundedContinuousProdDuration : Trajectory X → (ℝ≥0 →ᵇ X) × ℝ≥0)) := by
  rw [range_toBoundedContinuousProdDuration]
  refine isClosed_iInter fun s ↦ isClosed_eq ?_ ?_
  · exact ContinuousEval.continuous_eval.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))
  · exact ContinuousEval.continuous_eval.comp (continuous_fst.prodMk continuous_snd)

/-- When `X` is complete, `Trajectory X` is complete under the stopped-path metric. -/
noncomputable instance instCompleteSpaceTrajectory [CompleteSpace X] :
    CompleteSpace (Trajectory X) := by
  rw [completeSpace_iff_isComplete_range
    isUniformEmbedding_toBoundedContinuousProdDuration.isUniformInducing]
  exact isClosed_range_toBoundedContinuousProdDuration.isComplete

private noncomputable def boundedDurationPiece (N : ℕ)
    (γ : {γ : Trajectory X // γ.duration ≤ N}) :
    C(Set.Icc (0 : ℝ) N, X) × Set.Icc (0 : ℝ≥0) N :=
  (⟨fun t ↦ γ.1.eval ⟨t.1, t.2.1⟩,
    γ.1.continuous_eval.comp (Continuous.subtype_mk continuous_subtype_val _)⟩,
   ⟨γ.1.duration, zero_le, γ.2⟩)

private theorem isEmbedding_boundedDurationPiece (N : ℕ) :
    Topology.IsEmbedding (boundedDurationPiece (X := X) N) := by
  have hLip : LipschitzWith 1 (boundedDurationPiece (X := X) N) := by
    refine LipschitzWith.mk_one fun γ₁ γ₂ ↦ max_le ?_ ?_
    · rw [ContinuousMap.dist_le dist_nonneg]
      intro t
      exact (BoundedContinuousFunction.dist_coe_le_dist
        (f := γ₁.1.toBoundedContinuous) (g := γ₂.1.toBoundedContinuous) ⟨t.1, t.2.1⟩).trans
        (le_add_of_nonneg_right dist_nonneg)
    · exact le_add_of_nonneg_left dist_nonneg
  have hAnti : AntilipschitzWith 2 (boundedDurationPiece (X := X) N) := by
    refine AntilipschitzWith.of_le_mul_dist fun γ₁ γ₂ ↦ ?_
    rw [NNReal.coe_ofNat, two_mul]
    refine add_le_add ?_ (le_max_right _ _)
    refine (BoundedContinuousFunction.dist_le (le_trans dist_nonneg (le_max_left _ _))).2
      fun t ↦ ?_
    simp only [toBoundedContinuous_apply]
    let t' : Set.Icc (0 : ℝ) N :=
      ⟨min (t : ℝ) N, le_min t.2 (Nat.cast_nonneg N), min_le_right _ _⟩
    rw [← eval_min_eq_of_duration_le (show γ₁.1.duration ≤ (N : ℝ≥0) from γ₁.2) t,
      ← eval_min_eq_of_duration_le (show γ₂.1.duration ≤ (N : ℝ≥0) from γ₂.2) t]
    simp only [NNReal.coe_natCast]
    exact (ContinuousMap.dist_apply_le_dist
      (f := (boundedDurationPiece (X := X) N γ₁).1)
      (g := (boundedDurationPiece (X := X) N γ₂).1) t').trans (le_max_left _ _)
  exact (hAnti.isUniformEmbedding hLip.uniformContinuous).isEmbedding

/-- When `X` is separable, `Trajectory X` is separable under the stopped-path metric. -/
instance instSeparableSpaceTrajectory [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.SeparableSpace (Trajectory X) := by
  have h_piece : ∀ N : ℕ,
      TopologicalSpace.IsSeparable {γ : Trajectory X | γ.duration ≤ N} := by
    intro N
    have hsub : SecondCountableTopology {γ : Trajectory X // γ.duration ≤ N} :=
      (isEmbedding_boundedDurationPiece N).secondCountableTopology
    have hsep : TopologicalSpace.SeparableSpace {γ : Trajectory X // γ.duration ≤ N} :=
      inferInstance
    exact TopologicalSpace.IsSeparable.of_subtype {γ : Trajectory X | γ.duration ≤ N}
  have huniv :
      (Set.univ : Set (Trajectory X)) = ⋃ N : ℕ, {γ : Trajectory X | γ.duration ≤ N} := by
    ext γ
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact exists_nat_ge γ.duration
  rw [← TopologicalSpace.isSeparable_univ_iff, huniv]
  exact TopologicalSpace.isSeparable_iUnion.2 h_piece

/-- When `X` carries a Polish metric (`CompleteSpace X` and `SeparableSpace X`), `Trajectory X`
equipped with the stopped-path metric is a Polish space. -/
theorem polishSpace [CompleteSpace X] [TopologicalSpace.SeparableSpace X] :
    PolishSpace (Trajectory X) :=
  inferInstance

end Trajectory

/-- Homeomorphism between `Trajectory X` (with the stopped-path metric topology) and
`TauCeti.MoorePath X` (with the subspace topology from `ℝ≥0 × C(ℝ≥0, X)`). -/
noncomputable def trajectoryHomeomorphMoorePath : Trajectory X ≃ₜ TauCeti.MoorePath X where
  toEquiv := trajectoryEquivMoorePath
  continuous_toFun :=
    TauCeti.MoorePath.continuous_iff.2
      ⟨Trajectory.continuous_duration, Trajectory.continuous_eval_uncurry⟩
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro γ₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    set δ : ℝ := min (ε / 3) 1
    have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
    have h_unif : ∀ᶠ γ in 𝓝 γ₀,
        ∀ t ∈ Set.Icc (0 : ℝ≥0) (γ₀.length + 1), dist (γ t) (γ₀ t) < δ := by
      have htend : Tendsto (fun γ : TauCeti.MoorePath X ↦ γ.toContinuousMap)
          (𝓝 γ₀) (𝓝 γ₀.toContinuousMap) :=
        TauCeti.MoorePath.continuous_toContinuousMap.continuousAt
      have htu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 htend)
        (Set.Icc 0 (γ₀.length + 1)) isCompact_Icc
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 htu δ hδ_pos] with γ hγ t ht
      rw [dist_comm]
      exact hγ t ht
    have h_len : ∀ᶠ γ in 𝓝 γ₀, dist γ.length γ₀.length < δ :=
      (TauCeti.MoorePath.continuous_length.tendsto γ₀).eventually
        (Metric.ball_mem_nhds γ₀.length hδ_pos)
    filter_upwards [h_unif, h_len] with γ hγ_unif hγ_len
    have h_dur_le : γ.length ≤ γ₀.length + 1 := by
      have h1 : (γ.length : ℝ) - γ₀.length ≤ dist γ.length γ₀.length := by
        rw [NNReal.dist_eq]
        exact le_abs_self _
      have hδ1 : δ ≤ 1 := min_le_right _ _
      have h2 : (γ.length : ℝ) ≤ γ₀.length + 1 := by linarith
      exact h2
    have h_bc :
        dist (trajectoryEquivMoorePath.symm γ).toBoundedContinuous
          (trajectoryEquivMoorePath.symm γ₀).toBoundedContinuous ≤ δ := by
      rw [BoundedContinuousFunction.dist_le hδ_pos.le]
      intro t
      simp only [Trajectory.toBoundedContinuous_apply, trajectoryEquivMoorePath_symm_apply_coe]
      let t' : ℝ≥0 := min t (γ₀.length + 1)
      have ht'_mem : t' ∈ Set.Icc 0 (γ₀.length + 1) := ⟨zero_le, min_le_right _ _⟩
      have h1 : γ t = γ t' := by
        rcases le_total t (γ₀.length + 1) with ht | ht
        · simp [t', min_eq_left ht]
        · simp only [t', min_eq_right ht]
          rw [γ.apply_of_length_le (h_dur_le.trans ht), γ.apply_of_length_le h_dur_le]
      have h2 : γ₀ t = γ₀ t' := by
        rcases le_total t (γ₀.length + 1) with ht | ht
        · simp [t', min_eq_left ht]
        · simp only [t', min_eq_right ht]
          rw [γ₀.apply_of_length_le (le_self_add.trans ht), γ₀.apply_of_length_le le_self_add]
      rw [h1, h2]
      exact (hγ_unif t' ht'_mem).le
    have h_dur :
        dist (trajectoryEquivMoorePath.symm γ).duration
          (trajectoryEquivMoorePath.symm γ₀).duration < δ := by
      simpa using hγ_len
    calc
      dist (trajectoryEquivMoorePath.symm γ) (trajectoryEquivMoorePath.symm γ₀)
          = dist (trajectoryEquivMoorePath.symm γ).toBoundedContinuous
              (trajectoryEquivMoorePath.symm γ₀).toBoundedContinuous +
            dist (trajectoryEquivMoorePath.symm γ).duration
              (trajectoryEquivMoorePath.symm γ₀).duration := rfl
      _ < δ + δ := add_lt_add_of_le_of_lt h_bc h_dur
      _ ≤ ε := by
        have hδ3 : δ ≤ ε / 3 := min_le_left _ _
        linarith

@[simp]
theorem trajectoryHomeomorphMoorePath_toEquiv :
    (trajectoryHomeomorphMoorePath (X := X)).toEquiv = trajectoryEquivMoorePath := by
  rfl

@[simp]
theorem trajectoryHomeomorphMoorePath_apply (γ : Trajectory X) :
    trajectoryHomeomorphMoorePath γ = trajectoryEquivMoorePath γ := by
  rfl

@[simp]
theorem trajectoryHomeomorphMoorePath_symm_apply (γ : TauCeti.MoorePath X) :
    trajectoryHomeomorphMoorePath.symm γ = trajectoryEquivMoorePath.symm γ := by
  rfl

end MetricAndPolish

section RunningSupremum

/-- Continuity of the running supremum `z ↦ sup_{t ∈ [0, h z]} f (z, t)` for continuous
`f : Z × Set.Icc (0 : ℝ) T → ℝ` and `h : Z → Set.Icc (0 : ℝ) T`. -/
theorem continuous_sSup_Icc_le {Z : Type*} [TopologicalSpace Z] {T : ℝ≥0}
    {f : Z × Set.Icc (0 : ℝ) T → ℝ} (hf : Continuous f)
    {h : Z → Set.Icc (0 : ℝ) T} (hh : Continuous h) :
    Continuous fun z ↦ sSup {y : ℝ | ∃ t : Set.Icc (0 : ℝ) T, t ≤ h z ∧ f (z, t) = y} := by
  have h_eq : ∀ z, {y : ℝ | ∃ t : Set.Icc (0 : ℝ) T, t ≤ h z ∧ f (z, t) = y} =
      (fun t : Set.Icc (0 : ℝ) T ↦ f (z, min t (h z))) '' Set.univ := by
    intro z
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, by rw [min_eq_left ht]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨min t (h z), min_le_right _ _, rfl⟩
  simp_rw [h_eq]
  refine isCompact_univ.continuous_sSup ?_
  exact hf.comp (continuous_fst.prodMk (continuous_snd.min (hh.comp continuous_fst)))

/-- Continuity of the running supremum `z ↦ sup_{t ∈ [0, h z]} f (z, t)` when `h : Z → ℝ` is
continuous and takes values in `[0, T]`. -/
theorem continuous_sSup_Icc_le_real {Z : Type*} [TopologicalSpace Z] {T : ℝ≥0}
    {f : Z × Set.Icc (0 : ℝ) T → ℝ} (hf : Continuous f)
    {h : Z → ℝ} (hh : Continuous h) (hh_mem : ∀ z, 0 ≤ h z ∧ h z ≤ T) :
    Continuous fun z ↦ sSup {y : ℝ | ∃ t : Set.Icc (0 : ℝ) T, (t : ℝ) ≤ h z ∧ f (z, t) = y} := by
  let h' : Z → Set.Icc (0 : ℝ) T := fun z ↦ ⟨h z, (hh_mem z).1, (hh_mem z).2⟩
  have hh' : Continuous h' := hh.subtype_mk hh_mem
  have h_eq : ∀ z,
      {y : ℝ | ∃ t : Set.Icc (0 : ℝ) T, (t : ℝ) ≤ h z ∧ f (z, t) = y} =
      {y : ℝ | ∃ t : Set.Icc (0 : ℝ) T, t ≤ h' z ∧ f (z, t) = y} := by
    intro z
    ext y
    simp only [Set.mem_ofPred_eq, h', ← Subtype.coe_le_coe]
  simp_rw [h_eq]
  exact continuous_sSup_Icc_le hf hh'

end RunningSupremum

section MinDurationErratum

/-- The literal `min`-duration distance expression written in `\label{eq:RhoXX}`, taking the
supremum over `[0, min T₁ T₂]` rather than `[0, max T₁ T₂]`. -/
noncomputable def minDurationDist {X : Type*} [MetricSpace X] (γ₁ γ₂ : Trajectory X) : ℝ :=
  sSup {d | ∃ t : Set.Icc (0 : ℝ≥0) (min γ₁.duration γ₂.duration),
    dist (γ₁.eval t.1) (γ₂.eval t.1) = d} +
  |(γ₁.duration : ℝ) - γ₂.duration|

private lemma minDurationDist_def {X : Type*} [MetricSpace X] (γ₁ γ₂ : Trajectory X) :
    minDurationDist γ₁ γ₂ =
      sSup {d | ∃ t : Set.Icc (0 : ℝ≥0) (min γ₁.duration γ₂.duration),
        dist (γ₁.eval t.1) (γ₂.eval t.1) = d} +
      |(γ₁.duration : ℝ) - γ₂.duration| := by
  rfl

/-- On the Polish space `ℝ`, the literal `min`-duration formula `minDurationDist` fails the
triangle inequality: for `γ₁(t) = 0` on `[0, 1]`, `γ₂(0) = 0` on `[0, 0]`, and `γ₃(t) = 3 t` on
`[0, 1]`, `minDurationDist γ₁ γ₃ = 3 > 1 + 1 = minDurationDist γ₁ γ₂ + minDurationDist γ₂ γ₃`. -/
theorem not_triangle_minDurationDist_real :
    ∃ γ₁ γ₂ γ₃ : Trajectory ℝ,
      minDurationDist γ₁ γ₂ + minDurationDist γ₂ γ₃ < minDurationDist γ₁ γ₃ := by
  let γ₁ : Trajectory ℝ := Trajectory.constOfLength 0 1
  let γ₂ : Trajectory ℝ := Trajectory.refl 0
  let γ₃ : Trajectory ℝ :=
    { duration := 1
      toFun := fun t ↦ 3 * (t : ℝ)
      continuous_toFun := continuous_const.mul continuous_subtype_val }
  refine ⟨γ₁, γ₂, γ₃, ?_⟩
  have hγ₃_eval : ∀ {s : ℝ≥0}, s ≤ 1 → γ₃.eval s = 3 * (s : ℝ) := fun hs ↦ γ₃.eval_of_le hs
  have hd1 : γ₁.duration = 1 := Trajectory.duration_constOfLength 0 1
  have hd2 : γ₂.duration = 0 := Trajectory.duration_refl 0
  have hd3 : γ₃.duration = 1 := rfl
  have h12 : minDurationDist γ₁ γ₂ = 1 := by
    rw [minDurationDist_def]
    have hset :
        {d | ∃ t : Set.Icc (0 : ℝ≥0) (min γ₁.duration γ₂.duration),
          dist (γ₁.eval t.1) (γ₂.eval t.1) = d} = {0} := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, rfl⟩
        simp [γ₁, γ₂]
      · rintro rfl
        exact ⟨⟨0, Set.mem_Icc.2 ⟨le_rfl, zero_le⟩⟩, by simp [γ₁, γ₂]⟩
    rw [hset, csSup_singleton, hd1, hd2]
    norm_num
  have h23 : minDurationDist γ₂ γ₃ = 1 := by
    rw [minDurationDist_def]
    have hset :
        {d | ∃ t : Set.Icc (0 : ℝ≥0) (min γ₂.duration γ₃.duration),
          dist (γ₂.eval t.1) (γ₃.eval t.1) = d} = {0} := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, rfl⟩
        have ht0 : t.1 = 0 :=
          le_antisymm ((Set.mem_Icc.1 t.2).2.trans_eq (by simp [hd2])) zero_le
        rw [ht0, show γ₂.eval 0 = 0 by simp [γ₂], hγ₃_eval zero_le]
        simp
      · rintro rfl
        refine ⟨⟨0, Set.mem_Icc.2 ⟨le_rfl, zero_le⟩⟩, ?_⟩
        rw [show γ₂.eval 0 = 0 by simp [γ₂], hγ₃_eval zero_le]
        simp
    rw [hset, csSup_singleton, hd2, hd3]
    norm_num
  have h13 : minDurationDist γ₁ γ₃ = 3 := by
    rw [minDurationDist_def]
    let S : Set ℝ :=
      {d | ∃ t : Set.Icc (0 : ℝ≥0) (min γ₁.duration γ₃.duration),
        dist (γ₁.eval t.1) (γ₃.eval t.1) = d}
    have hmin13 : min γ₁.duration γ₃.duration = 1 := by simp [hd1, hd3]
    have h3mem : (3 : ℝ) ∈ S := by
      refine ⟨⟨1, Set.mem_Icc.2 ⟨zero_le, by simp [hmin13]⟩⟩, ?_⟩
      rw [show γ₁.eval 1 = 0 by simp [γ₁], hγ₃_eval le_rfl]
      norm_num
    have hbound : ∀ d ∈ S, d ≤ 3 := by
      rintro d ⟨t, rfl⟩
      have ht1 : t.1 ≤ 1 := (Set.mem_Icc.1 t.2).2.trans_eq hmin13
      have ht1_real : (t.1 : ℝ) ≤ 1 := ht1
      have hnonneg : 0 ≤ 3 * (t.1 : ℝ) := mul_nonneg (by norm_num) (NNReal.coe_nonneg t.1)
      rw [show γ₁.eval t.1 = 0 by simp [γ₁], hγ₃_eval ht1, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg hnonneg]
      linarith
    have hsup : sSup S = 3 :=
      le_antisymm (csSup_le ⟨3, h3mem⟩ hbound) (le_csSup ⟨3, hbound⟩ h3mem)
    change sSup S + |(γ₁.duration : ℝ) - γ₃.duration| = 3
    rw [hsup, hd1, hd3]
    norm_num
  linarith

end MinDurationErratum

end Papers.arxiv_2402_18323
