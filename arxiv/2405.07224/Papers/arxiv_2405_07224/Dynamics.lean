module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2405_07224.HarmonicEquivalence
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.IntegralCurve.Basic


/-!
# Exponential Weights `(EW)` and Global Replicator Flow `(RD)` / `(RD₀)`

This module formalizes the dynamical foundations of exponential weights `(EW)` and the replicator
dynamics `(RD)` / `(RD₀)` in `arXiv:2405.07224v2` (`Body/Dynamics.tex`, `Body/Results.tex`,
`Appendix/App-Geometry.tex`):

- Global two-sided solutions `ewScore` and `ewStrategy` to `(EW)` via `ODE.globalSolution`, and
  the proof that `ewStrategy` solves `(RD)` on `interiorSimplexWeights` while `effEwStrategy`
  solves `(RD₀)` on `openCornerOfCube a₀`.
- Inverse logit lift `logitInverse` from `openCornerOfCube a₀` to dual score space.
- Completeness (`TauCeti.IsCompleteVectorField`), smoothness, global flow `effRepFlow`, and time-`t`
  diffeomorphisms `effRepFlowDiffeomorph` of `liftWithMetricField (effProdShahMetric a₀)
  (effRepField u a₀)` on `TauCeti.WithMetric (effProdShahMetric a₀)`.
- Forward (`eqOn_Ici_effEwStrategy_of_hasDerivWithinAt`) and two-sided
  (`eq_effEwStrategy_of_hasDerivAt`) uniqueness in `openCornerOfCube a₀`.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open Set
open scoped ContDiff Manifold NNReal Topology

section ExponentialWeightsFlow

variable {ι : Type*} {A : ι → Type*}

/-- Score vector field $y \mapsto v(\Lambda(y))$ governing exponential weights `(EW)`. -/
noncomputable def scoreField [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (y : Weights ι A) : Weights ι A :=
  payoffField u (logitChoiceProfile y)

theorem scoreField_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (y : Weights ι A) :
    scoreField u y = payoffField u (logitChoiceProfile y) :=
  rfl

/-- The logit choice map on `α → ℝ` is globally `2`-Lipschitz in the sup norm. -/
theorem lipschitzWith_logitChoice {α : Type*} [Fintype α] [Nonempty α] :
    LipschitzWith 2 (logitChoice (α := α)) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (contDiff_logitChoice.differentiable one_ne_zero) ?_
  intro y
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ logitChoice (y + s • v))
      (fderiv ℝ (logitChoice (α := α)) y v) 0 := by
    have hp := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    rw [one_smul] at hp
    have hc : HasFDerivAt (logitChoice (α := α)) (fderiv ℝ (logitChoice (α := α)) y)
        (y + (0 : ℝ) • v) := by
      simpa using ((contDiff_logitChoice.differentiable one_ne_zero) y).hasFDerivAt
    exact hc.comp_hasDerivAt 0 hp
  have heval (a : α) : fderiv ℝ (logitChoice (α := α)) y v a =
      logitChoice y a * (v a - ∑ b : α, logitChoice y b * v b) := by
    have hcoord :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a).hasFDerivAt.comp_hasDerivAt 0 hd
    have hp_eq : HasDerivAt (fun s : ℝ ↦ y + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hl := hasDerivAt_logitChoice (y := y) hp_eq (by simp) a
    exact hcoord.unique hl
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg (2 : ℝ≥0))
    (norm_nonneg v))).mpr fun a ↦ ?_
  rw [heval a, Real.norm_eq_abs, abs_mul]
  have hpos : ∀ b : α, 0 < logitChoice y b := logitChoice_pos y
  have hsum1 : ∑ b : α, logitChoice y b = 1 := sum_logitChoice y
  have hle1 : logitChoice y a ≤ 1 := by
    calc logitChoice y a ≤ ∑ b : α, logitChoice y b :=
          Finset.single_le_sum (fun b _ ↦ (hpos b).le) (Finset.mem_univ a)
      _ = 1 := hsum1
  have habs : |v a - ∑ b : α, logitChoice y b * v b| ≤ 2 * ‖v‖ := by
    calc |v a - ∑ b : α, logitChoice y b * v b|
        ≤ |v a| + |∑ b : α, logitChoice y b * v b| := abs_sub _ _
      _ ≤ ‖v‖ + ∑ b : α, |logitChoice y b * v b| :=
          add_le_add ((Real.norm_eq_abs (v a)).symm.trans_le (norm_le_pi_norm v a))
            (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ‖v‖ + ∑ b : α, logitChoice y b * ‖v‖ := by
          gcongr with b
          rw [abs_mul, abs_of_pos (hpos b)]
          exact mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs (v b)).symm.trans_le (norm_le_pi_norm v b)) (hpos b).le
      _ = 2 * ‖v‖ := by rw [← Finset.sum_mul, hsum1, one_mul, two_mul]
  calc |logitChoice y a| * |v a - ∑ b : α, logitChoice y b * v b|
      = logitChoice y a * |v a - ∑ b : α, logitChoice y b * v b| := by
        rw [abs_of_pos (hpos a)]
    _ ≤ 1 * (2 * ‖v‖) := mul_le_mul hle1 habs (abs_nonneg _) zero_le_one
    _ = ((2 : ℝ≥0) : ℝ) * ‖v‖ := by norm_num

/-- Profile-level logit choice map `logitChoiceProfile` is globally `2`-Lipschitz. -/
theorem lipschitzWith_logitChoiceProfile [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    LipschitzWith 2 (logitChoiceProfile (ι := ι) (A := A)) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
  intro i
  exact (lipschitzWith_logitChoice.dist_le_mul (y₁ i) (y₂ i)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist y₁ y₂ i) (by norm_num))

theorem logitChoiceProfile_mem_closedBall [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (y : Weights ι A) :
    logitChoiceProfile y ∈ Metric.closedBall (0 : Weights ι A) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  rw [logitChoiceProfile_apply, Real.norm_eq_abs, abs_of_pos (logitChoice_pos (y i) a)]
  calc logitChoice (y i) a ≤ ∑ b : A i, logitChoice (y i) b :=
        Finset.single_le_sum (fun b _ ↦ (logitChoice_pos (y i) b).le) (Finset.mem_univ a)
    _ = 1 := sum_logitChoice (y i)

/-- The score field `scoreField u` is globally Lipschitz on `Weights ι A`. -/
theorem exists_lipschitzWith_scoreField [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (scoreField u) := by
  let S : Set (Weights ι A) := Metric.closedBall 0 1
  have hcomp : IsCompact S := isCompact_closedBall 0 1
  have hne : S.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hcont : Continuous fun x : Weights ι A ↦ ‖fderiv ℝ (payoffField u) x‖₊ :=
    ((contDiff_payoffField u (n := 1)).continuous_fderiv one_ne_zero).nnNorm
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨‖fderiv ℝ (payoffField u) x₀‖₊ * 2, ?_⟩
  have hlip : LipschitzOnWith ‖fderiv ℝ (payoffField u) x₀‖₊ (payoffField u) S := by
    refine (convex_closedBall (0 : Weights ι A) 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (contDiff_payoffField u (n := 1)).differentiable one_ne_zero x) fun x hx ↦ ?_
    exact hx₀ hx
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  calc dist (scoreField u y₁) (scoreField u y₂)
      ≤ ↑‖fderiv ℝ (payoffField u) x₀‖₊ *
          dist (logitChoiceProfile y₁) (logitChoiceProfile y₂) :=
        hlip.dist_le_mul _ (logitChoiceProfile_mem_closedBall y₁) _
          (logitChoiceProfile_mem_closedBall y₂)
    _ ≤ ↑‖fderiv ℝ (payoffField u) x₀‖₊ * ((2 : ℝ≥0) * dist y₁ y₂) := by
        gcongr
        exact lipschitzWith_logitChoiceProfile.dist_le_mul y₁ y₂
    _ = ↑(‖fderiv ℝ (payoffField u) x₀‖₊ * 2) * dist y₁ y₂ := by
        rw [NNReal.coe_mul, mul_assoc]

/-- Lipschitz constant witnessing global Lipschitz continuity of `scoreField u`. -/
noncomputable def scoreFieldLip [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ) : ℝ≥0 :=
  (exists_lipschitzWith_scoreField u).choose

theorem lipschitzWith_scoreField [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ) :
    LipschitzWith (scoreFieldLip u) (scoreField u) :=
  (exists_lipschitzWith_scoreField u).choose_spec

/-- Global two-sided score trajectory $y(t)$ solving `(EW)` from initial scores $y_0$. -/
noncomputable def ewScore [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ)
    (y₀ : Weights ι A) : ℝ → Weights ι A :=
  ODE.globalSolution (scoreField u) (lipschitzWith_scoreField u) y₀

/-- Induced mixed strategy trajectory $x(t) = \Lambda(y(t))$ of exponential weights `(EW)`. -/
noncomputable def ewStrategy [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ)
    (y₀ : Weights ι A) (t : ℝ) : Weights ι A :=
  logitChoiceProfile (ewScore u y₀ t)

theorem ewStrategy_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ)
    (y₀ : Weights ι A) (t : ℝ) :
    ewStrategy u y₀ t = logitChoiceProfile (ewScore u y₀ t) :=
  rfl

/-- Effective open-corner-of-cube trajectory $\tilde{x}(t) = \pi_0(x(t))$ induced by `(EW)`. -/
noncomputable def effEwStrategy [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (a₀ : ∀ i, A i)
    (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) (t : ℝ) : EffWeights A a₀ :=
  piZero a₀ (ewStrategy u y₀ t)

theorem effEwStrategy_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (a₀ : ∀ i, A i)
    (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) (t : ℝ) :
    effEwStrategy a₀ u y₀ t = piZero a₀ (ewStrategy u y₀ t) :=
  rfl

section EWProperties

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Nonempty (A i)]

@[simp]
theorem ewScore_zero (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) :
    ewScore u y₀ 0 = y₀ :=
  ODE.globalSolution_zero _ _ y₀

@[simp]
theorem ewStrategy_zero (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) :
    ewStrategy u y₀ 0 = logitChoiceProfile y₀ := by
  simp [ewStrategy]

theorem continuous_ewScore (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) :
    Continuous (ewScore u y₀) :=
  ODE.continuous_globalSolution_apply _ _ y₀

theorem continuous_ewStrategy (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) :
    Continuous (ewStrategy u y₀) :=
  (contDiff_logitChoiceProfile (n := 0)).continuous.comp (continuous_ewScore u y₀)

theorem ewStrategy_mem_interiorSimplexWeights (u : ι → (∀ j, A j) → ℝ)
    (y₀ : Weights ι A) (t : ℝ) :
    ewStrategy u y₀ t ∈ interiorSimplexWeights :=
  logitChoiceProfile_mem_interiorSimplexWeights _

theorem effEwStrategy_mem_openCornerOfCube (a₀ : ∀ i, A i)
    (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) (t : ℝ) :
    effEwStrategy a₀ u y₀ t ∈ openCornerOfCube a₀ :=
  piZero_mem_openCornerOfCube_of_mem a₀ (ewStrategy_mem_interiorSimplexWeights u y₀ t)

/-- Integral equation (`eq:EW`): $y(t) = y_0 + \int_0^t v(x(s))\,ds$. -/
theorem ewScore_eq_integral (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) (t : ℝ) :
    ewScore u y₀ t = y₀ + ∫ s in (0 : ℝ)..t, payoffField u (ewStrategy u y₀ s) :=
  ODE.globalSolution_eq_integral (scoreField u) (lipschitzWith_scoreField u) y₀ t

theorem hasDerivAt_ewScore (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) (t : ℝ) :
    HasDerivAt (ewScore u y₀) (payoffField u (ewStrategy u y₀ t)) t :=
  ODE.hasDerivAt_globalSolution (scoreField u) (lipschitzWith_scoreField u) y₀ t

theorem ewScore_add (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) (t₁ t₂ : ℝ) :
    ewScore u y₀ (t₁ + t₂) = ewScore u (ewScore u y₀ t₁) t₂ :=
  ODE.globalSolution_add (scoreField u) (lipschitzWith_scoreField u) y₀ t₁ t₂

/-- Uniqueness for `(EW)`: every curve solving $y'(t) = v(\Lambda(y(t)))$ is `ewScore`. -/
theorem eq_ewScore (u : ι → (∀ j, A j) → ℝ) {γ : ℝ → Weights ι A}
    (hγ : ∀ t, HasDerivAt γ (payoffField u (logitChoiceProfile (γ t))) t) :
    γ = ewScore u (γ 0) :=
  ODE.eq_globalSolution (scoreField u) (lipschitzWith_scoreField u) hγ

/-- **Equation `(EW)` $\implies$ `(RD)`** (`Body/Dynamics.tex:50-60`): the strategy curve
`ewStrategy u y₀` solves the full replicator dynamical system `HasDerivAt x (repField u (x t)) t`
for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_ewStrategy (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) (t : ℝ) :
    HasDerivAt (ewStrategy u y₀) (repField u (ewStrategy u y₀ t)) t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun a ↦ ?_
  have hi : HasDerivAt (fun s ↦ ewScore u y₀ s i) (payoffField u (ewStrategy u y₀ t) i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ A j → ℝ) i).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_ewScore u y₀ t)
  exact hasDerivAt_logitChoice hi rfl a

/-- The projected effective curve `effEwStrategy a₀ u y₀` solves `(RD₀)` on `EffWeights A a₀`. -/
theorem hasDerivAt_effEwStrategy (a₀ : ∀ i, A i)
    (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) (t : ℝ) :
    HasDerivAt (effEwStrategy a₀ u y₀) (effRepField u a₀ (effEwStrategy a₀ u y₀ t)) t := by
  have hd := (piZeroCLM a₀).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ewStrategy u y₀ t)
  refine hd.congr_deriv ?_
  change piZero a₀ (repField u (ewStrategy u y₀ t)) = _
  exact piZero_repField_eq_effRepField u a₀
    fun i ↦ (ewStrategy_mem_interiorSimplexWeights u y₀ t i).2

theorem ewStrategy_add (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) (t₁ t₂ : ℝ) :
    ewStrategy u y₀ (t₁ + t₂) = ewStrategy u (ewScore u y₀ t₁) t₂ := by
  simp only [ewStrategy, ewScore_add]

theorem iotaZero_effEwStrategy (a₀ : ∀ i, A i)
    (u : ι → (∀ j, A j) → ℝ) (y₀ : Weights ι A) (t : ℝ) :
    iotaZero a₀ (effEwStrategy a₀ u y₀ t) = ewStrategy u y₀ t :=
  iotaZero_piZero_eq_self a₀ fun i ↦ (ewStrategy_mem_interiorSimplexWeights u y₀ t i).2

end EWProperties

end ExponentialWeightsFlow

section ReplicatorGlobalFlow

variable {ι : Type*} {A : ι → Type*}

/-- Inverse logit lift from `openCornerOfCube a₀` to dual scores:
$y_{i,a} = \log(\iota_0(\tilde{x})_{i,a})$. -/
noncomputable def logitInverse [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) : Weights ι A :=
  fun i a ↦ Real.log (iotaZero a₀ xe i a)

theorem logitChoiceProfile_logitInverse [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) {xe : EffWeights A a₀} (hxe : xe ∈ openCornerOfCube a₀) :
    logitChoiceProfile (logitInverse a₀ xe) = iotaZero a₀ xe := by
  ext i a
  have _ : Nonempty (A i) := ⟨a₀ i⟩
  have hx : iotaZero a₀ xe ∈ interiorSimplexWeights :=
    (iotaZero_mem_interiorSimplexWeights_iff a₀ xe).mpr hxe
  have hexp (b : A i) : Real.exp (logitInverse a₀ xe i b) = iotaZero a₀ xe i b :=
    Real.exp_log ((hx i).1 b)
  simp only [logitChoiceProfile_apply, logitChoice_apply, hexp, (hx i).2, div_one]

theorem piZero_logitChoiceProfile_logitInverse [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) {xe : EffWeights A a₀} (hxe : xe ∈ openCornerOfCube a₀) :
    piZero a₀ (logitChoiceProfile (logitInverse a₀ xe)) = xe := by
  rw [logitChoiceProfile_logitInverse a₀ hxe, piZero_iotaZero]

theorem contMDiff_liftWithMetricField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens F}
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x))
    {X_raw : F → F} (hX : ContDiff ℝ ⊤ X_raw) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ⊤
      (fun z : TauCeti.WithMetric g ↦
        (⟨z, liftWithMetricField g X_raw z⟩ : TangentBundle 𝓘(ℝ, F) (TauCeti.WithMetric g))) := by
  let s₀ : (y : U) → TangentSpace 𝓘(ℝ, F) y := fun y ↦ X_raw y.1
  have hs₀ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ⊤
      (fun y : U ↦ (⟨y, s₀ y⟩ : TangentBundle 𝓘(ℝ, F) U)) := by
    intro y
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    have hcoord : (fun w : U ↦
          (trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) y ⟨w, s₀ w⟩).2) =ᶠ[𝓝 y]
        fun w : U ↦ X_raw w.1 := by
      have hbaseU :
          (trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) y).baseSet ∈ 𝓝 y :=
        (trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) y).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt _ _ _)
      have hsymm_open : ∀ᶠ w in 𝓝 y, ∀ z : F,
          ((trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) y).symmL ℝ w z : F) = z := by
        filter_upwards
          [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
            (I := 𝓘(ℝ, F)) y] with w hw z
        have hwz := hw z
        rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hwz
        rw [hwz, TangentBundle.symmL_trivializationAt_eq_core (by simp)]
        exact DFunLike.congr_fun
          (tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, F)) (y : F) (w : F) (w : F)) z
      filter_upwards [hbaseU, hsymm_open] with w hwU hsymm
      let eU := trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) y
      have hsymm_eq : eU.symmL ℝ w (X_raw w.1) = s₀ w := hsymm (X_raw w.1)
      rw [← eU.continuousLinearMapAt_apply_of_mem ℝ hwU, ← hsymm_eq,
        eU.continuousLinearMapAt_symmL hwU]
    exact ((hX.contDiffAt.contMDiffAt).comp y (contMDiff_subtype_val y)).congr_of_eventuallyEq
      hcoord
  have heq : (fun z : TauCeti.WithMetric g ↦
        (⟨z, liftWithMetricField g X_raw z⟩ : TangentBundle 𝓘(ℝ, F) (TauCeti.WithMetric g))) =
      tangentMap 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.toWithMetric g) ∘
        (fun y : U ↦ (⟨y, s₀ y⟩ : TangentBundle 𝓘(ℝ, F) U)) ∘
        TauCeti.WithMetric.ofWithMetric := by
    funext z
    have hfib : (TauCeti.Manifold.tangentSpaceOpenEquiv z.ofWithMetric).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (z.ofWithMetric : F)).symm
          (X_raw z.ofWithMetric.1)) = s₀ z.ofWithMetric := by
      rw [TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply,
        NormedSpace.fromTangentSpace_symm_apply]
    simp only [Function.comp_apply, tangentMap, liftWithMetricField_def, hfib]
  rw [heq]
  have htm : ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, F).tangent ⊤
      (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.toWithMetric g)) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := g) (k := ⊤)).contMDiff_tangentMap
      (m := ⊤) (by simp)
  exact (htm.comp hs₀).comp (TauCeti.WithMetric.contMDiff_ofWithMetric (g := g))

theorem isMIntegralCurve_liftWithMetricField_of_hasDerivAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : TopologicalSpace.Opens F}
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x))
    {X_raw : F → F} {γ : ℝ → F} (hmem : ∀ t, γ t ∈ U)
    (hderiv : ∀ t, HasDerivAt γ (X_raw (γ t)) t) :
    IsMIntegralCurve (I := 𝓘(ℝ, F))
      (fun t ↦ TauCeti.WithMetric.toWithMetric g ⟨γ t, hmem t⟩)
      (liftWithMetricField g X_raw) := by
  let γU : ℝ → U := fun t ↦ ⟨γ t, hmem t⟩
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hγU_cont : Continuous γU := hγ_cont.subtype_mk hmem
  let vU : (y : U) → TangentSpace 𝓘(ℝ, F) y := fun y ↦ X_raw y.1
  have hγU_ic : IsMIntegralCurve (I := 𝓘(ℝ, F)) γU vU := by
    intro t
    have hcont : ContinuousAt γU t := hγU_cont.continuousAt
    refine ⟨hcont, ?_⟩
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq, ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ)]
    have hself : HasFDerivWithinAt γ
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X_raw (γ t))) Set.univ t := by
      rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
      exact (hderiv t).hasFDerivAt.hasFDerivWithinAt
    have hchart : HasFDerivWithinAt (extChartAt 𝓘(ℝ, F) (γU t) ∘ γU)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X_raw (γ t))) Set.univ t :=
      hself.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) rfl
    refine hchart.congr_fderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
    rfl
  intro t
  have hto := (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := g) (γU t)).comp t (hγU_ic t)
  refine hto.congr_mfderiv ?_
  have hfib : (TauCeti.Manifold.tangentSpaceOpenEquiv (γU t)).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (γU t : F)).symm (X_raw (γU t).1)) =
      vU (γU t) := by
    rw [TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply,
      NormedSpace.fromTangentSpace_symm_apply]
  have hv_eq : liftWithMetricField g X_raw (TauCeti.WithMetric.toWithMetric g (γU t)) =
      vU (γU t) := by
    rw [liftWithMetricField_def, TauCeti.WithMetric.ofWithMetric_toWithMetric,
      TauCeti.WithMetric.mfderiv_toWithMetric_apply]
    exact hfib
  change (ContinuousLinearMap.id ℝ F).comp
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (vU (γU t))) =
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (liftWithMetricField g X_raw (TauCeti.WithMetric.toWithMetric g (γU t)))
  rw [ContinuousLinearMap.id_comp, hv_eq]
  rfl

/-- Completeness (`App-Geometry.tex:189-190`) of `liftWithMetricField (effProdShahMetric a₀)
(effRepField u a₀)` on `TauCeti.WithMetric (effProdShahMetric a₀)`. -/
theorem isCompleteVectorField_effRepField [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    TauCeti.IsCompleteVectorField
      (liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀)) := by
  refine TauCeti.isCompleteVectorField_of_forall_exists_isMIntegralCurve fun z ↦ ?_
  let y₀ : Weights ι A := logitInverse a₀ z.ofWithMetric.1
  refine ⟨fun t ↦ TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀)
      ⟨effEwStrategy a₀ u y₀ t, effEwStrategy_mem_openCornerOfCube a₀ u y₀ t⟩, ?_, ?_⟩
  · apply TauCeti.WithMetric.ofWithMetric_injective
    apply Subtype.ext
    simp only [effEwStrategy, ewStrategy_zero]
    exact piZero_logitChoiceProfile_logitInverse a₀ z.ofWithMetric.2
  · exact isMIntegralCurve_liftWithMetricField_of_hasDerivAt (effProdShahMetric a₀)
      (effEwStrategy_mem_openCornerOfCube a₀ u y₀)
      (hasDerivAt_effEwStrategy a₀ u y₀)

theorem contMDiff_effRepField_withMetric [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    ContMDiff 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀).tangent ⊤
      (fun z : TauCeti.WithMetric (effProdShahMetric a₀) ↦
        (⟨z, liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀) z⟩ :
          TangentBundle 𝓘(ℝ, EffWeights A a₀) (TauCeti.WithMetric (effProdShahMetric a₀)))) :=
  contMDiff_liftWithMetricField (effProdShahMetric a₀) (contDiff_effRepField u a₀)

/-- Smooth global flow of the effective replicator field on
`TauCeti.WithMetric (effProdShahMetric a₀)`. -/
noncomputable def effRepFlow [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    Flow ℝ (TauCeti.WithMetric (effProdShahMetric a₀)) :=
  let _ : T2Space (TauCeti.WithMetric (effProdShahMetric a₀)) :=
    (TauCeti.WithMetric.homeomorph _).symm.t2Space
  TauCeti.globalFlow (liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀))
    ((contMDiff_effRepField_withMetric u a₀).of_le le_top)
    (isCompleteVectorField_effRepField u a₀)

/-- Time-$t$ $C^\infty$ diffeomorphism of the effective replicator flow on
`TauCeti.WithMetric (effProdShahMetric a₀)`. -/
noncomputable def effRepFlowDiffeomorph [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (t : ℝ) :
    TauCeti.WithMetric (effProdShahMetric a₀) ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, EffWeights A a₀),
      𝓘(ℝ, EffWeights A a₀)⟯ TauCeti.WithMetric (effProdShahMetric a₀) :=
  let _ : T2Space (TauCeti.WithMetric (effProdShahMetric a₀)) :=
    (TauCeti.WithMetric.homeomorph _).symm.t2Space
  TauCeti.globalFlowDiffeomorph (isCompleteVectorField_effRepField u a₀)
    (le_top : (1 : ℕ∞) ≤ ⊤) ((contMDiff_effRepField_withMetric u a₀).of_le le_top) t

theorem effRepFlowDiffeomorph_apply [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (t : ℝ) (z : TauCeti.WithMetric (effProdShahMetric a₀)) :
    effRepFlowDiffeomorph u a₀ t z = effRepFlow u a₀ t z := by
  let _ : T2Space (TauCeti.WithMetric (effProdShahMetric a₀)) :=
    (TauCeti.WithMetric.homeomorph _).symm.t2Space
  exact TauCeti.globalFlowDiffeomorph_apply _ _ _ t z

theorem effRepFlow_eq_effEwStrategy [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (y₀ : Weights ι A) (t : ℝ) :
    effRepFlow u a₀ t
        (TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀)
          ⟨effEwStrategy a₀ u y₀ 0, effEwStrategy_mem_openCornerOfCube a₀ u y₀ 0⟩) =
      TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀)
        ⟨effEwStrategy a₀ u y₀ t, effEwStrategy_mem_openCornerOfCube a₀ u y₀ t⟩ := by
  let _ : T2Space (TauCeti.WithMetric (effProdShahMetric a₀)) :=
    (TauCeti.WithMetric.homeomorph _).symm.t2Space
  have hic : IsMIntegralCurve (I := 𝓘(ℝ, EffWeights A a₀))
      (fun s ↦ TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀)
        ⟨effEwStrategy a₀ u y₀ s, effEwStrategy_mem_openCornerOfCube a₀ u y₀ s⟩)
      (liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀)) :=
    isMIntegralCurve_liftWithMetricField_of_hasDerivAt (effProdShahMetric a₀)
      (effEwStrategy_mem_openCornerOfCube a₀ u y₀) (hasDerivAt_effEwStrategy a₀ u y₀)
  exact TauCeti.globalFlow_eq_of_isMIntegralCurve
    ((contMDiff_effRepField_withMetric u a₀).of_le le_top)
    (isCompleteVectorField_effRepField u a₀) hic t

/-- Forward uniqueness of `(RD₀)` trajectories in `openCornerOfCube a₀`. -/
theorem eqOn_Ici_effEwStrategy_of_hasDerivWithinAt [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) {γ : ℝ → EffWeights A a₀}
    (hγ_mem : ∀ t ∈ Set.Ici (0 : ℝ), γ t ∈ openCornerOfCube a₀)
    (hγ_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt γ (effRepField u a₀ (γ t)) (Set.Ici 0) t)
    {y₀ : Weights ι A} (h0 : γ 0 = effEwStrategy a₀ u y₀ 0) :
    Set.EqOn γ (effEwStrategy a₀ u y₀) (Set.Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open (isOpen_openCornerOfCube a₀)
    ((contDiff_effRepField u a₀).contDiffOn)
    (fun t ht ↦ ⟨hγ_mem t ht, hγ_deriv t ht⟩)
    (fun t _ ↦ ⟨effEwStrategy_mem_openCornerOfCube a₀ u y₀ t,
      (hasDerivAt_effEwStrategy a₀ u y₀ t).hasDerivWithinAt⟩)
    h0

/-- Two-sided uniqueness of `(RD₀)` trajectories in `openCornerOfCube a₀`. -/
theorem eq_effEwStrategy_of_hasDerivAt [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {γ : ℝ → EffWeights A a₀} (hγ_mem : ∀ t, γ t ∈ openCornerOfCube a₀)
    (hγ_deriv : ∀ t, HasDerivAt γ (effRepField u a₀ (γ t)) t)
    {xe₀ : EffWeights A a₀} (h0 : γ 0 = xe₀) :
    ∀ t, γ t = effEwStrategy a₀ u (logitInverse a₀ xe₀) t := by
  intro t
  let _ : T2Space (TauCeti.WithMetric (effProdShahMetric a₀)) :=
    (TauCeti.WithMetric.homeomorph _).symm.t2Space
  have hxe₀ : xe₀ ∈ openCornerOfCube a₀ := h0 ▸ hγ_mem 0
  have hic : IsMIntegralCurve (I := 𝓘(ℝ, EffWeights A a₀))
      (fun s ↦ TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀) ⟨γ s, hγ_mem s⟩)
      (liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀)) :=
    isMIntegralCurve_liftWithMetricField_of_hasDerivAt (effProdShahMetric a₀) hγ_mem hγ_deriv
  have hflow : effRepFlow u a₀ t
      (TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀) ⟨γ 0, hγ_mem 0⟩) =
      TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀) ⟨γ t, hγ_mem t⟩ :=
    TauCeti.globalFlow_eq_of_isMIntegralCurve
      ((contMDiff_effRepField_withMetric u a₀).of_le le_top)
      (isCompleteVectorField_effRepField u a₀) hic t
  have h0_val : γ 0 = effEwStrategy a₀ u (logitInverse a₀ xe₀) 0 := by
    rw [h0, effEwStrategy, ewStrategy_zero, piZero_logitChoiceProfile_logitInverse a₀ hxe₀]
  have h0_eq :
      TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀) ⟨γ 0, hγ_mem 0⟩ =
        TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀)
          ⟨effEwStrategy a₀ u (logitInverse a₀ xe₀) 0,
            effEwStrategy_mem_openCornerOfCube a₀ u (logitInverse a₀ xe₀) 0⟩ :=
    congrArg (TauCeti.WithMetric.toWithMetric (effProdShahMetric a₀)) (Subtype.ext h0_val)
  rw [h0_eq, effRepFlow_eq_effEwStrategy] at hflow
  exact congrArg (fun z : TauCeti.WithMetric (effProdShahMetric a₀) ↦ z.ofWithMetric.1) hflow.symm

end ReplicatorGlobalFlow

end Papers.arxiv_2405_07224
