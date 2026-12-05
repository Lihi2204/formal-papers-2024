module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Saber Jafarpour, Yongxin Chen,
   "Probabilistic Reachability of Discrete-Time Nonlinear Stochastic Systems", arXiv:2409.09334
   (v1), https://arxiv.org/abs/2409.09334v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2409_09334.Defs
public import Papers.arxiv_2409_09334.StochasticDeviation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Probabilistic Reachable Sets, Reachability Case Studies, and System Instantiations

This module formalizes Sections 2.3, 5, and 6 of `arXiv:2409.09334v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

1. **Separation strategy & main $\delta$-PRS theorem (`prop: separation`, `thm: reachable set`)**:
   - `Papers.arxiv_2409_09334.separation_strategy_isDeltaPRS`: combining any over-approximation
     $\overline{\mathcal{R}}_t$ of the deterministic reachable set with a probabilistic deviation
     bound $\mathbb{P}(\|X_t - x_t\| \le r) \ge 1 - \delta$ yields a $\delta$-PRS
     $\overline{\mathcal{R}}_t \oplus \mathcal{B}(r, 0)$.
   - `Papers.arxiv_2409_09334.mem_add_closedBall_zero_iff`: membership characterization
     $x \in \overline{\mathcal{R}}_t \oplus \mathcal{B}(r, 0) \iff \exists y \in
     \overline{\mathcal{R}}_t,\, \|x - y\| \le r$.
   - `Papers.arxiv_2409_09334.reachable_set_isDeltaPRS`: main $\delta$-PRS theorem combining
     `stochDev_prob_bound` and `separation_strategy_isDeltaPRS`.
2. **Weighted Euclidean norm coordinate transformation (`sec: high-prob bound`)**:
   - `Papers.arxiv_2409_09334.isDriftLipschitz_conj_of_weighted`,
     `Papers.arxiv_2409_09334.stochDev_weighted_prob_bound`: conjugating dynamics and noise by an
     invertible factor $A$ with $A^{\mathsf{T}} A = M$ reduces $M$-weighted stochastic deviation
     bounds to Euclidean bounds.
3. **Case Study 1: Lipschitz bound reachability (`assum:1`, `prop: case 1`)**:
   - `Papers.arxiv_2409_09334.HasDiffDriftBounds`, `Papers.arxiv_2409_09334.geomSum`,
     `Papers.arxiv_2409_09334.detTrajectory_norm_sub_le_of_hasDiffDriftBounds`,
     `Papers.arxiv_2409_09334.lipschitzBound_isOverApproxDRS`,
     `Papers.arxiv_2409_09334.lipschitzBound_isDeltaPRS`: discrete Gronwall error propagation
     under arbitrary norms $\|\cdot\|_{\mathbb{X}}$, $\|\cdot\|_{\mathbb{U}}$ and the resulting
     $\delta$-PRS.
4. **Case Study 2: Interval-based reachability (`eq:embedding`, `prop: case 2`)**:
   - `Papers.arxiv_2409_09334.intervalBox`, `Papers.arxiv_2409_09334.IsInclusionFun`,
     `Papers.arxiv_2409_09334.embeddingTrajectory`,
     `Papers.arxiv_2409_09334.detTrajectory_mem_embeddingTrajectory`,
     `Papers.arxiv_2409_09334.intervalEmbedding_isOverApproxDRS`,
     `Papers.arxiv_2409_09334.intervalReachability_isDeltaPRS`:
     $2n$-dimensional inclusion-function embedding system and interval-based $\delta$-PRS.
5. **Section 6 system models & joint intended-domain non-vacuity witness**:
   - `Papers.arxiv_2409_09334.cobwebDrift`, `Papers.arxiv_2409_09334.isDriftLipschitz_cobweb`,
     `Papers.arxiv_2409_09334.uavDrift`,
     `Papers.arxiv_2409_09334.nonlinear_reachability_joint_witness`: Cobweb supply-demand
     Lipschitz verification (`eq: eco sys`), fixed-wing UAV step model (`sys: UAV`), and a
     non-degenerate nonlinear $2$-dimensional stochastic system witnessing joint satisfiability of
     all main theorem hypotheses (including both Lipschitz-bound and interval reachability).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.09334v1`):
- `\label{prop: separation}`, `\eqref{eq: lemma traj2set}`, `\eqref{eq:separation}`:
  `separation_strategy_isDeltaPRS`.
- `\label{sec: high-prob bound}` (`main.tex:648-651`):
  `isDriftLipschitz_conj_of_weighted`, `stochDev_weighted_prob_bound`.
- `\label{thm: reachable set}`, `\label{sec: PRS}` (`main.tex:745-763`):
  `reachable_set_isDeltaPRS`, `mem_add_closedBall_zero_iff`.
- `\label{assum:1}`, `\eqref{eq:over-c}`, `\label{prop: case 1}`:
  `HasDiffDriftBounds`, `geomSum`, `detTrajectory_norm_sub_le_of_hasDiffDriftBounds`,
  `lipschitzBound_isOverApproxDRS`, `lipschitzBound_isDeltaPRS`.
- `\eqref{eq:embedding}`, `\eqref{eq:overapprox-interval}`, `\label{prop: case 2}`:
  `intervalBox`, `IsInclusionFun`, `embeddingTrajectory`,
  `detTrajectory_mem_embeddingTrajectory`, `intervalEmbedding_isOverApproxDRS`,
  `intervalReachability_isDeltaPRS`.
- `\eqref{eq: eco sys}`, `\eqref{sys: UAV}`: `cobwebDrift`, `isDriftLipschitz_cobweb`, `uavDrift`,
  `nonlinear_reachability_joint_witness`.

## Formalization Notes

- In `eq:over-c` and `prop: case 1` (`main.tex:787, 794`), the paper writes
  $\rho \frac{L_d^{t-1}-1}{L_d-1} r_2$ (which vanishes at $t = 1$ instead of $\rho r_2$ and divides
  by zero when $L_d = 1$). `detTrajectory_norm_sub_le_of_hasDiffDriftBounds`,
  `lipschitzBound_isOverApproxDRS`, and `lipschitzBound_isDeltaPRS` use the exact finite geometric
  sum `geomSum Ld t = ∑ k ∈ Finset.range t, Ld ^ k` (equal to $(L_d^t - 1) / (L_d - 1)$ for
  $L_d \ne 1$ and $t$ for $L_d = 1$).
- In `assum:1` (`main.tex:771-778`), the paper omits convexity of $\mathcal{U}$ when applying the
  Mean Value Theorem between $u_t$ and $u^*_t$; `detTrajectory_norm_sub_le_of_hasDiffDriftBounds`
  includes `Convex ℝ UsetX` explicitly.
- In `eq: eco sys` (`main.tex:939-951`), $\log(1 + q_t)$ requires $q_t > -1$; `cobwebDrift`
  uses $\log(1 + \max(0, q_t))$, which agrees verbatim with `eq: eco sys` on $q_t \ge 0$ and is
  globally Lipschitz on $\mathbb{R}^2$ with constant $|b|\sqrt{1 + c^2}$.
-/

public section

namespace Papers.arxiv_2409_09334

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Pointwise Matrix

/-! ### 1. Separation Strategy & Main PRS Theorem (`prop: separation`, `thm: reachable set`) -/

section SeparationStrategy

/-- **Separation strategy**: if $\overline{\mathcal{R}}_t$ over-approximates the deterministic
reachable set at time $t$ and every pair of associated stochastic and deterministic trajectories
satisfies $\mathbb{P}(\|X_t - x_t\| \le r) \ge 1 - \delta$, then the Minkowski sum
$\overline{\mathcal{R}}_t \oplus \mathcal{B}(r, 0)$ is a $\delta$-PRS. -/
theorem separation_strategy_isDeltaPRS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E U : Type*} [NormedAddCommGroup E]
    {f : E → U → ℕ → E} {w : ℕ → Ω → E} {X₀ : Set E} {Uset : Set U}
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {t : ℕ} {r : ℝ} {Rbar : Set E}
    (hRbar : IsOverApproxDRS f X₀ Uset t Rbar)
    (hdev : ∀ x₀ ∈ X₀, ∀ u : ℕ → U, (∀ τ : ℕ, u τ ∈ Uset) →
      1 - δ ≤
        P.real {ω | ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤ r}) :
    IsDeltaPRS P f w X₀ Uset δ t (Rbar + Metric.closedBall 0 r) := by
  refine ⟨⟨hδ0, hδ1⟩, fun x₀ hx₀ u hu ↦ ?_⟩
  have hxt : detTrajectory f x₀ u t ∈ Rbar :=
    hRbar (detTrajectory_mem_detReachableSet hx₀ hu t)
  have hsub :
      {ω | ‖stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t‖ ≤ r} ⊆
        {ω | stochTrajectory f w x₀ u t ω ∈ Rbar + Metric.closedBall 0 r} := by
    intro ω hω
    have hball :
        stochTrajectory f w x₀ u t ω - detTrajectory f x₀ u t ∈ Metric.closedBall (0 : E) r := by
      simpa only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using hω
    change stochTrajectory f w x₀ u t ω ∈ Rbar + Metric.closedBall 0 r
    rw [← add_sub_cancel (detTrajectory f x₀ u t) (stochTrajectory f w x₀ u t ω)]
    exact Set.add_mem_add hxt hball
  exact (hdev x₀ hx₀ u hu).trans (measureReal_mono hsub (measure_ne_top P _))

/-- Minkowski-ball membership equivalence: a point $x$ belongs to
$\overline{\mathcal{R}}_t \oplus \mathcal{B}(r, 0)$ if and only if there exists
$y \in \overline{\mathcal{R}}_t$ with $\|x - y\| \le r$. -/
theorem mem_add_closedBall_zero_iff {E : Type*} [NormedAddCommGroup E]
    {Rbar : Set E} {r : ℝ} {x : E} :
    x ∈ Rbar + Metric.closedBall (0 : E) r ↔ ∃ y ∈ Rbar, ‖x - y‖ ≤ r := by
  rw [Set.mem_add]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine ⟨y, hy, ?_⟩
    simpa only [add_sub_cancel_left] using hz
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxy

/-- **Main $\delta$-PRS theorem**: under Lipschitz drift `IsDriftLipschitz f L`, independent
sub-Gaussian disturbances `w k ~ subG(σ_k^2)`, and any deterministic reachable set
over-approximation `IsOverApproxDRS f X₀ Uset t Rbar`, the Minkowski sum
$\overline{\mathcal{R}}_t \oplus \mathcal{B}^n(r_{\delta, t}, 0)$ with
$r_{\delta, t} = \sqrt{\Psi_t (\varepsilon_1 n + \varepsilon_2 \log(1 / \delta))}$ is a
$\delta$-PRS for all $\delta, \varepsilon \in (0, 1)$. -/
theorem reachable_set_isDeltaPRS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℕ → ℝ} (hLip : IsDriftLipschitz f L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P) (hw_indep : iIndepFun w P)
    {X₀ : Set (EuclideanSpace ℝ (Fin n))} {Uset : Set (EuclideanSpace ℝ (Fin p))}
    {t : ℕ} {Rbar : Set (EuclideanSpace ℝ (Fin n))}
    (hRbar : IsOverApproxDRS f X₀ Uset t Rbar)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsDeltaPRS P f w X₀ Uset δ t
      (Rbar + Metric.closedBall 0 (stochDevRadius n L σ δ ε t)) :=
  separation_strategy_isDeltaPRS hδ0 hδ1.le hRbar fun x₀ _ u _ ↦
    stochDev_prob_bound hLip hw_meas hw_subG hw_indep x₀ u t hδ0 hδ1 hε0 hε1

end SeparationStrategy

/-! ### 2. Weighted Euclidean Norm Coordinate Transformation -/

section WeightedNormTransform

private lemma detTrajectory_conj {E U : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (T : E ≃L[ℝ] E)
    (f : E → U → ℕ → E) (x₀ : E) (u : ℕ → U) (t : ℕ) :
    detTrajectory (fun y v k ↦ T (f (T.symm y) v k)) (T x₀) u t = T (detTrajectory f x₀ u t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [detTrajectory_succ, detTrajectory_succ, ih, ContinuousLinearEquiv.symm_apply_apply]

private lemma stochTrajectory_conj {Ω E U : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (T : E ≃L[ℝ] E)
    (f : E → U → ℕ → E) (w : ℕ → Ω → E) (x₀ : E) (u : ℕ → U) (t : ℕ) (ω : Ω) :
    stochTrajectory (fun y v k ↦ T (f (T.symm y) v k)) (fun k ω' ↦ T (w k ω')) (T x₀) u t ω =
      T (stochTrajectory f w x₀ u t ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stochTrajectory_succ, stochTrajectory_succ, ih,
      ContinuousLinearEquiv.symm_apply_apply, map_add]

/-- Coordinate conjugation for weighted Euclidean norms: if $M = A^{\mathsf{T}} A$ with
invertible $A$ and $f$ is $L_t$-Lipschitz with respect to `Matrix.weightedDist M`, then the
conjugated drift $y \mapsto A f(A^{-1} y, u, t)$ satisfies `IsDriftLipschitz` with respect to the
standard Euclidean norm. -/
theorem isDriftLipschitz_conj_of_weighted {n : ℕ} {U : Type*}
    {A M : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (hM : Aᵀ * A = M)
    {f : EuclideanSpace ℝ (Fin n) → U → ℕ → EuclideanSpace ℝ (Fin n)}
    {L : ℕ → ℝ} (hL0 : ∀ t, 0 ≤ L t)
    (hLipM : ∀ (t : ℕ) (x y : EuclideanSpace ℝ (Fin n)) (u : U),
      Matrix.weightedDist M (f x u t) (f y u t) ≤ L t * Matrix.weightedDist M x y) :
    let hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
    let T := A.toEuclideanCLE hdet
    IsDriftLipschitz (fun y u t ↦ T (f (T.symm y) u t)) L := by
  intro hdet T t
  refine ⟨hL0 t, fun y₁ y₂ u ↦ ?_⟩
  dsimp only [T]
  rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply,
    ← Matrix.weightedDist_eq_dist_toEuclideanLin hM]
  refine (hLipM t _ _ u).trans_eq ?_
  congr 1
  rw [Matrix.weightedDist_eq_dist_toEuclideanLin hM,
    ← Matrix.toEuclideanCLE_apply A hdet, ← Matrix.toEuclideanCLE_apply A hdet,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Weighted Euclidean norm stochastic deviation bound: if $M = A^{\mathsf{T}} A$ with invertible
$A$, $f$ is $L_t$-Lipschitz in `Matrix.weightedDist M`, and the transformed disturbances $A w_k$
are independent $\sigma_k$-sub-Gaussian vectors in Euclidean norm, then
$\mathbb{P}(\|X_t - x_t\|_M \le r_{\delta, t}) \ge 1 - \delta$. -/
theorem stochDev_weighted_prob_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    {A M : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (hM : Aᵀ * A = M)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℕ → ℝ} (hL0 : ∀ t, 0 ≤ L t)
    (hLipM : ∀ (t : ℕ) (x y : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)),
      Matrix.weightedDist M (f x u t) (f y u t) ≤ L t * Matrix.weightedDist M x y)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (fun ω ↦ A.toEuclideanLin (w k ω)) (σ k) P)
    (hw_indep : iIndepFun w P)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin p))
    (t : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - δ ≤
      P.real {ω |
        Matrix.weightedDist M (stochTrajectory f w x₀ u t ω) (detTrajectory f x₀ u t) ≤
          stochDevRadius n L σ δ ε t} := by
  let hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  let T := A.toEuclideanCLE hdet
  let fT : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n) :=
    fun y v k ↦ T (f (T.symm y) v k)
  let wT : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦ T (w k ω)
  have hLipT : IsDriftLipschitz fT L :=
    isDriftLipschitz_conj_of_weighted hA hM hL0 hLipM
  have hwT_meas : ∀ k, Measurable (wT k) :=
    fun k ↦ T.continuous.measurable.comp (hw_meas k)
  have hwT_subG : ∀ k, IsSubGaussianVec (wT k) (σ k) P := by
    intro k
    simpa only [wT, T, Matrix.toEuclideanCLE_apply] using hw_subG k
  have hwT_indep : iIndepFun wT P :=
    hw_indep.comp (fun _ ↦ T) (fun _ ↦ T.continuous.measurable)
  have hbound :=
    stochDev_prob_bound hLipT hwT_meas hwT_subG hwT_indep (T x₀) u t hδ0 hδ1 hε0 hε1
  have hset :
      {ω | ‖stochTrajectory fT wT (T x₀) u t ω - detTrajectory fT (T x₀) u t‖ ≤
        stochDevRadius n L σ δ ε t} =
      {ω | Matrix.weightedDist M (stochTrajectory f w x₀ u t ω) (detTrajectory f x₀ u t) ≤
        stochDevRadius n L σ δ ε t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, fT, wT, stochTrajectory_conj, detTrajectory_conj,
      ← dist_eq_norm]
    dsimp only [T]
    rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply,
      ← Matrix.weightedDist_eq_dist_toEuclideanLin hM]
  rwa [hset] at hbound

end WeightedNormTransform

/-! ### 3. Case Study 1: Lipschitz Bound Reachability (`assum:1`, `prop: case 1`) -/

section LipschitzBoundReachability

/-- Differentiable Jacobian-norm bounds on `fX : EX → EU → ℕ → EX` over an input set
`UsetX : Set EU` with respect to arbitrary norms `‖·‖` on `EX` and `EU`: $L_d, \rho \ge 0$,
$\|D_x f(x, u, t)\|_{\mathbb{X}} \le L_d$ and $\|D_u f(x, u, t)\|_{\mathbb{X}, \mathbb{U}} \le \rho$
for all $x \in \mathbb{X}$, $u \in \mathcal{U}$, and $t \in \mathbb{Z}_{\ge 0}$. -/
def HasDiffDriftBounds {EX EU : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [NormedAddCommGroup EU] [NormedSpace ℝ EU]
    (fX : EX → EU → ℕ → EX) (UsetX : Set EU) (Ld ρ : ℝ) : Prop :=
  0 ≤ Ld ∧ 0 ≤ ρ ∧
    ∀ (x : EX) (u : EU) (t : ℕ), u ∈ UsetX →
      DifferentiableAt ℝ (fun x' ↦ fX x' u t) x ∧
      ‖fderiv ℝ (fun x' ↦ fX x' u t) x‖ ≤ Ld ∧
      DifferentiableAt ℝ (fun u' ↦ fX x u' t) u ∧
      ‖fderiv ℝ (fun u' ↦ fX x u' t) u‖ ≤ ρ

lemma hasDiffDriftBounds_def {EX EU : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [NormedAddCommGroup EU] [NormedSpace ℝ EU]
    (fX : EX → EU → ℕ → EX) (UsetX : Set EU) (Ld ρ : ℝ) :
    HasDiffDriftBounds fX UsetX Ld ρ =
      (0 ≤ Ld ∧ 0 ≤ ρ ∧
        ∀ (x : EX) (u : EU) (t : ℕ), u ∈ UsetX →
          DifferentiableAt ℝ (fun x' ↦ fX x' u t) x ∧
          ‖fderiv ℝ (fun x' ↦ fX x' u t) x‖ ≤ Ld ∧
          DifferentiableAt ℝ (fun u' ↦ fX x u' t) u ∧
          ‖fderiv ℝ (fun u' ↦ fX x u' t) u‖ ≤ ρ) := by
  rw [HasDiffDriftBounds]

@[simp, grind =]
lemma hasDiffDriftBounds_iff {EX EU : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [NormedAddCommGroup EU] [NormedSpace ℝ EU]
    {fX : EX → EU → ℕ → EX} {UsetX : Set EU} {Ld ρ : ℝ} :
    HasDiffDriftBounds fX UsetX Ld ρ ↔
      0 ≤ Ld ∧ 0 ≤ ρ ∧
        ∀ (x : EX) (u : EU) (t : ℕ), u ∈ UsetX →
          DifferentiableAt ℝ (fun x' ↦ fX x' u t) x ∧
          ‖fderiv ℝ (fun x' ↦ fX x' u t) x‖ ≤ Ld ∧
          DifferentiableAt ℝ (fun u' ↦ fX x u' t) u ∧
          ‖fderiv ℝ (fun u' ↦ fX x u' t) u‖ ≤ ρ := by
  rw [HasDiffDriftBounds]

/-- Finite geometric series $\sum_{k=0}^{t-1} r^k$, equal to $(r^t - 1) / (r - 1)$ when $r \ne 1$
and $t$ when $r = 1$. -/
def geomSum (r : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, r ^ k

lemma geomSum_def (r : ℝ) (t : ℕ) : geomSum r t = ∑ k ∈ Finset.range t, r ^ k := by
  rw [geomSum]

@[simp, grind =]
lemma geomSum_zero (r : ℝ) : geomSum r 0 = 0 := by
  rw [geomSum_def, Finset.range_zero, Finset.sum_empty]

@[simp, grind =]
lemma geomSum_succ (r : ℝ) (t : ℕ) : geomSum r (t + 1) = geomSum r t + r ^ t := by
  rw [geomSum_def, geomSum_def, Finset.sum_range_succ]

lemma geomSum_succ' (r : ℝ) (t : ℕ) : geomSum r (t + 1) = r * geomSum r t + 1 := by
  rw [geomSum_def, Finset.sum_range_succ', pow_zero, geomSum_def, Finset.mul_sum]
  simp only [pow_succ', add_comm]

lemma geomSum_nonneg {r : ℝ} (hr : 0 ≤ r) (t : ℕ) : 0 ≤ geomSum r t := by
  rw [geomSum_def]
  exact Finset.sum_nonneg fun k _ ↦ pow_nonneg hr k

/-- Quotient form $\sum_{k=0}^{t-1} r^k = (r^t - 1) / (r - 1)$ when $r \ne 1$. -/
theorem geomSum_eq_div {r : ℝ} (hr : r ≠ 1) (t : ℕ) :
    geomSum r t = (r ^ t - 1) / (r - 1) := by
  rw [geomSum_def]
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hr) (geom_sum_mul r t)

/-- Boundary evaluation $\sum_{k=0}^{t-1} 1^k = t$ when $r = 1$. -/
@[simp, grind =]
theorem geomSum_one (t : ℕ) : geomSum 1 t = (t : ℝ) := by
  rw [geomSum_def]
  simp

/-- Discrete Gronwall trajectory separation bound: under `HasDiffDriftBounds` on a convex input
set `UsetX`, if $x_0 \in \mathcal{B}_{\mathbb{X}}(r_1, x^*_0)$ and
$u_\tau \in \mathcal{U} \cap \mathcal{B}_{\mathbb{U}}(r_2, u^*_\tau)$ with $u^*_\tau \in
\mathcal{U}$ for all $\tau$, then
$\|x_t - x^*_t\|_{\mathbb{X}} \le L_d^t r_1 + \rho (\sum_{k=0}^{t-1} L_d^k) r_2$ for all
$t \ge 0$. -/
theorem detTrajectory_norm_sub_le_of_hasDiffDriftBounds {EX EU : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [NormedAddCommGroup EU] [NormedSpace ℝ EU]
    {fX : EX → EU → ℕ → EX} {UsetX : Set EU} {Ld ρ : ℝ}
    (hDiff : HasDiffDriftBounds fX UsetX Ld ρ) (hU : Convex ℝ UsetX)
    {x₀ x₀Star : EX} {r₁ r₂ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall x₀Star r₁)
    {u uStar : ℕ → EU} (hu : ∀ τ : ℕ, u τ ∈ UsetX) (huStar : ∀ τ : ℕ, uStar τ ∈ UsetX)
    (hu_ball : ∀ τ : ℕ, u τ ∈ Metric.closedBall (uStar τ) r₂) (t : ℕ) :
    ‖detTrajectory fX x₀ u t - detTrajectory fX x₀Star uStar t‖ ≤
      Ld ^ t * r₁ + ρ * geomSum Ld t * r₂ := by
  obtain ⟨hLd0, hρ0, hbounds⟩ := hDiff
  induction t with
  | zero =>
    rw [detTrajectory_zero, detTrajectory_zero, pow_zero, one_mul, geomSum_zero, mul_zero,
      zero_mul, add_zero]
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx₀
  | succ t ih =>
    let x := detTrajectory fX x₀ u t
    let xStar := detTrajectory fX x₀Star uStar t
    have hx_lip : ‖fX x (u t) t - fX xStar (u t) t‖ ≤ Ld * ‖x - xStar‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hbounds z (u t) t (hu t)).1)
        (fun z _ ↦ (hbounds z (u t) t (hu t)).2.1)
        (trivial : xStar ∈ Set.univ) (trivial : x ∈ Set.univ)
    have hu_lip : ‖fX xStar (u t) t - fX xStar (uStar t) t‖ ≤ ρ * ‖u t - uStar t‖ :=
      hU.norm_image_sub_le_of_norm_fderiv_le
        (fun v hv ↦ (hbounds xStar v t hv).2.2.1)
        (fun v hv ↦ (hbounds xStar v t hv).2.2.2)
        (huStar t) (hu t)
    have hu_dist : ‖u t - uStar t‖ ≤ r₂ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hu_ball t
    have hstep :
        ‖detTrajectory fX x₀ u (t + 1) - detTrajectory fX x₀Star uStar (t + 1)‖ ≤
          Ld * ‖x - xStar‖ + ρ * r₂ := by
      rw [detTrajectory_succ, detTrajectory_succ]
      have hsplit :
          fX x (u t) t - fX xStar (uStar t) t =
            (fX x (u t) t - fX xStar (u t) t) + (fX xStar (u t) t - fX xStar (uStar t) t) := by
        abel
      rw [hsplit]
      exact (norm_add_le _ _).trans
        (add_le_add hx_lip (hu_lip.trans (mul_le_mul_of_nonneg_left hu_dist hρ0)))
    calc
      ‖detTrajectory fX x₀ u (t + 1) - detTrajectory fX x₀Star uStar (t + 1)‖
          ≤ Ld * ‖x - xStar‖ + ρ * r₂ := hstep
      _ ≤ Ld * (Ld ^ t * r₁ + ρ * geomSum Ld t * r₂) + ρ * r₂ :=
            add_le_add (mul_le_mul_of_nonneg_left ih hLd0) le_rfl
      _ = Ld ^ (t + 1) * r₁ + ρ * geomSum Ld (t + 1) * r₂ := by
            rw [pow_succ', geomSum_succ']
            ring

private lemma detTrajectory_linearEquiv_conj {EX EU FX FU : Type*}
    [AddCommMonoid EX] [Module ℝ EX] [AddCommMonoid EU] [Module ℝ EU]
    [AddCommMonoid FX] [Module ℝ FX] [AddCommMonoid FU] [Module ℝ FU]
    (eX : EX ≃ₗ[ℝ] FX) (eU : EU ≃ₗ[ℝ] FU)
    (fX : EX → EU → ℕ → EX) (x₀ : EX) (u : ℕ → EU) (t : ℕ) :
    detTrajectory (fun x v k ↦ eX (fX (eX.symm x) (eU.symm v) k)) (eX x₀) (fun τ ↦ eU (u τ)) t =
      eX (detTrajectory fX x₀ u t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [detTrajectory_succ, detTrajectory_succ, ih, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]

/-- Over-approximation of the deterministic reachable set via Lipschitz Jacobian bounds in
coordinates `eX : EX ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzBound_isOverApproxDRS {EX EU : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [NormedAddCommGroup EU] [NormedSpace ℝ EU] {n p : ℕ}
    (eX : EX ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (eU : EU ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    {fX : EX → EU → ℕ → EX} {UsetX : Set EU} {Ld ρ : ℝ}
    (hDiff : HasDiffDriftBounds fX UsetX Ld ρ) (hU : Convex ℝ UsetX)
    {x₀Star : EX} {r₁ r₂ : ℝ} {uStar : ℕ → EU} (huStar : ∀ τ : ℕ, uStar τ ∈ UsetX) (t : ℕ) :
    IsOverApproxDRS (fun x v k ↦ eX (fX (eX.symm x) (eU.symm v) k))
      (eX '' Metric.closedBall x₀Star r₁)
      (eU '' (UsetX ∩ ⋂ τ : ℕ, Metric.closedBall (uStar τ) r₂)) t
      (eX '' Metric.closedBall (detTrajectory fX x₀Star uStar t)
        (Ld ^ t * r₁ + ρ * geomSum Ld t * r₂)) := by
  rintro _ ⟨x₀_e, ⟨x₀, hx₀, rfl⟩, u_e, hu_e, rfl⟩
  let u : ℕ → EU := fun τ ↦ eU.symm (u_e τ)
  have hu_eq : u_e = fun τ ↦ eU (u τ) := by
    funext τ
    exact (eU.apply_symm_apply (u_e τ)).symm
  have hu_mem : ∀ τ : ℕ, u τ ∈ UsetX := by
    intro τ
    obtain ⟨v, hv, hveq⟩ := hu_e τ
    have hveq' : u τ = v := by
      dsimp only [u]
      rw [← hveq, LinearEquiv.symm_apply_apply]
    exact hveq' ▸ hv.1
  have hu_ball : ∀ τ : ℕ, u τ ∈ Metric.closedBall (uStar τ) r₂ := by
    intro τ
    obtain ⟨v, hv, hveq⟩ := hu_e τ
    have hveq' : u τ = v := by
      dsimp only [u]
      rw [← hveq, LinearEquiv.symm_apply_apply]
    exact hveq' ▸ Set.mem_iInter.mp hv.2 τ
  rw [hu_eq, detTrajectory_linearEquiv_conj]
  refine ⟨detTrajectory fX x₀ u t, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact detTrajectory_norm_sub_le_of_hasDiffDriftBounds hDiff hU hx₀ hu_mem huStar hu_ball t

/-- **Lipschitz bound $\delta$-PRS**: under `IsDriftLipschitz`, independent sub-Gaussian
disturbances, and `HasDiffDriftBounds` on a convex input set `UsetX`, for any nominal trajectory
$x^*_t$ with input $u^*_t \in \mathcal{U}$, any initial state $x_0 \in
\mathcal{B}_{\mathbb{X}}(r_1, x^*_0)$, and any input sequence $u_\tau \in \mathcal{U} \cap
\mathcal{B}_{\mathbb{U}}(r_2, u^*_\tau)$, the stochastic state $X_t$ belongs to
$\mathcal{B}_{\mathbb{X}}(L_d^t r_1 + \rho (\sum_{k=0}^{t-1} L_d^k) r_2, x^*_t) \oplus
\mathcal{B}^n(r_{\delta, t}, 0)$ with probability at least $1 - \delta$. -/
theorem lipschitzBound_isDeltaPRS {Ω EX EU : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [NormedAddCommGroup EU] [NormedSpace ℝ EU] {n p : ℕ}
    (eX : EX ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (eU : EU ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    {fX : EX → EU → ℕ → EX} {UsetX : Set EU} {Ld ρ : ℝ}
    (hDiff : HasDiffDriftBounds fX UsetX Ld ρ) (hU : Convex ℝ UsetX)
    {L σ : ℕ → ℝ}
    (hLip : IsDriftLipschitz (fun x v k ↦ eX (fX (eX.symm x) (eU.symm v) k)) L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P) (hw_indep : iIndepFun w P)
    {x₀Star x₀ : EX} {r₁ r₂ : ℝ} (hx₀ : x₀ ∈ Metric.closedBall x₀Star r₁)
    {uStar u : ℕ → EU} (huStar : ∀ τ : ℕ, uStar τ ∈ UsetX)
    (hu : ∀ τ : ℕ, u τ ∈ UsetX) (hu_ball : ∀ τ : ℕ, u τ ∈ Metric.closedBall (uStar τ) r₂)
    (t : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let f := fun x v k ↦ eX (fX (eX.symm x) (eU.symm v) k)
    let Rbar := eX '' Metric.closedBall (detTrajectory fX x₀Star uStar t)
      (Ld ^ t * r₁ + ρ * geomSum Ld t * r₂)
    1 - δ ≤
      P.real {ω | stochTrajectory f w (eX x₀) (fun τ ↦ eU (u τ)) t ω ∈
        Rbar + Metric.closedBall 0 (stochDevRadius n L σ δ ε t)} := by
  intro f Rbar
  have hdet_mem : detTrajectory f (eX x₀) (fun τ ↦ eU (u τ)) t ∈ Rbar := by
    dsimp only [f, Rbar]
    rw [detTrajectory_linearEquiv_conj]
    refine ⟨detTrajectory fX x₀ u t, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact detTrajectory_norm_sub_le_of_hasDiffDriftBounds hDiff hU hx₀ hu huStar hu_ball t
  have hdev := stochDev_prob_bound hLip hw_meas hw_subG hw_indep
    (eX x₀) (fun τ ↦ eU (u τ)) t hδ0 hδ1 hε0 hε1
  have hsub :
      {ω | ‖stochTrajectory f w (eX x₀) (fun τ ↦ eU (u τ)) t ω -
          detTrajectory f (eX x₀) (fun τ ↦ eU (u τ)) t‖ ≤ stochDevRadius n L σ δ ε t} ⊆
        {ω | stochTrajectory f w (eX x₀) (fun τ ↦ eU (u τ)) t ω ∈
          Rbar + Metric.closedBall 0 (stochDevRadius n L σ δ ε t)} := by
    intro ω hω
    have hball :
        stochTrajectory f w (eX x₀) (fun τ ↦ eU (u τ)) t ω -
          detTrajectory f (eX x₀) (fun τ ↦ eU (u τ)) t ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (stochDevRadius n L σ δ ε t) := by
      simpa only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] using hω
    change stochTrajectory f w (eX x₀) (fun τ ↦ eU (u τ)) t ω ∈
      Rbar + Metric.closedBall 0 (stochDevRadius n L σ δ ε t)
    rw [← add_sub_cancel (detTrajectory f (eX x₀) (fun τ ↦ eU (u τ)) t)
      (stochTrajectory f w (eX x₀) (fun τ ↦ eU (u τ)) t ω)]
    exact Set.add_mem_add hdet_mem hball
  exact hdev.trans (measureReal_mono hsub (measure_ne_top P _))

end LipschitzBoundReachability

/-! ### 4. Case Study 2: Interval-Based Reachability (`eq:embedding`, `prop: case 2`) -/

section IntervalReachability

/-- Coordinate-wise closed hyperrectangle $[\underline{x}, \overline{x}]$ in
`EuclideanSpace ℝ (Fin m)`. -/
def intervalBox {m : ℕ} (lo hi : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i : Fin m, lo i ≤ x i ∧ x i ≤ hi i}

lemma intervalBox_def {m : ℕ} (lo hi : EuclideanSpace ℝ (Fin m)) :
    intervalBox lo hi = {x | ∀ i : Fin m, lo i ≤ x i ∧ x i ≤ hi i} := by
  rw [intervalBox]

@[simp, grind =]
lemma mem_intervalBox_iff {m : ℕ} {lo hi x : EuclideanSpace ℝ (Fin m)} :
    x ∈ intervalBox lo hi ↔ ∀ i : Fin m, lo i ≤ x i ∧ x i ≤ hi i := by
  rw [intervalBox_def]
  rfl

lemma intervalBox_nonempty_iff {m : ℕ} {lo hi : EuclideanSpace ℝ (Fin m)} :
    (intervalBox lo hi).Nonempty ↔ ∀ i : Fin m, lo i ≤ hi i := by
  constructor
  · rintro ⟨x, hx⟩ i
    rw [mem_intervalBox_iff] at hx
    exact (hx i).1.trans (hx i).2
  · intro h
    refine ⟨lo, ?_⟩
    rw [mem_intervalBox_iff]
    exact fun i ↦ ⟨le_rfl, h i⟩

/-- Inclusion function property for a pair $(\underline{\mathsf{F}}, \overline{\mathsf{F}})$
bounding $f(x, u, t)$ on every box $[\underline{x}, \overline{x}] \times
[\underline{u}, \overline{u}]$. -/
def IsInclusionFun {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n))
    (loF hiF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ (loX hiX : EuclideanSpace ℝ (Fin n)) (loU hiU : EuclideanSpace ℝ (Fin p)) (t : ℕ),
    ∀ x ∈ intervalBox loX hiX, ∀ u ∈ intervalBox loU hiU,
      f x u t ∈ intervalBox (loF loX hiX loU hiU t) (hiF loX hiX loU hiU t)

lemma isInclusionFun_def {n p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n))
    (loF hiF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)) :
    IsInclusionFun f loF hiF =
      ∀ (loX hiX : EuclideanSpace ℝ (Fin n)) (loU hiU : EuclideanSpace ℝ (Fin p)) (t : ℕ),
        ∀ x ∈ intervalBox loX hiX, ∀ u ∈ intervalBox loU hiU,
          f x u t ∈ intervalBox (loF loX hiX loU hiU t) (hiF loX hiX loU hiU t) := by
  rw [IsInclusionFun]

@[simp, grind =]
lemma isInclusionFun_iff {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {loF hiF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)} :
    IsInclusionFun f loF hiF ↔
      ∀ (loX hiX : EuclideanSpace ℝ (Fin n)) (loU hiU : EuclideanSpace ℝ (Fin p)) (t : ℕ),
        ∀ x ∈ intervalBox loX hiX, ∀ u ∈ intervalBox loU hiU,
          f x u t ∈ intervalBox (loF loX hiX loU hiU t) (hiF loX hiX loU hiU t) := by
  rw [IsInclusionFun]

/-- Trajectory $(\underline{x}_t, \overline{x}_t)$ of the $2n$-dimensional interval embedding
system starting from $(\underline{x}_0, \overline{x}_0)$ under constant input bounds
$[\underline{u}, \overline{u}]$. -/
def embeddingTrajectory {n p : ℕ}
    (loF hiF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n))
    (loX₀ hiX₀ : EuclideanSpace ℝ (Fin n))
    (loU hiU : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  Nat.rec (loX₀, hiX₀)
    (fun k pair ↦ (loF pair.1 pair.2 loU hiU k, hiF pair.1 pair.2 loU hiU k)) t

lemma embeddingTrajectory_def {n p : ℕ}
    (loF hiF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n))
    (loX₀ hiX₀ : EuclideanSpace ℝ (Fin n))
    (loU hiU : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    embeddingTrajectory loF hiF loX₀ hiX₀ loU hiU t =
      Nat.rec (loX₀, hiX₀)
        (fun k pair ↦ (loF pair.1 pair.2 loU hiU k, hiF pair.1 pair.2 loU hiU k)) t := by
  rw [embeddingTrajectory]

@[simp, grind =]
lemma embeddingTrajectory_zero {n p : ℕ}
    (loF hiF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n))
    (loX₀ hiX₀ : EuclideanSpace ℝ (Fin n))
    (loU hiU : EuclideanSpace ℝ (Fin p)) :
    embeddingTrajectory loF hiF loX₀ hiX₀ loU hiU 0 = (loX₀, hiX₀) := by
  rw [embeddingTrajectory_def]
  rfl

@[simp, grind =]
lemma embeddingTrajectory_succ {n p : ℕ}
    (loF hiF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n))
    (loX₀ hiX₀ : EuclideanSpace ℝ (Fin n))
    (loU hiU : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    embeddingTrajectory loF hiF loX₀ hiX₀ loU hiU (t + 1) =
      let prev := embeddingTrajectory loF hiF loX₀ hiX₀ loU hiU t
      (loF prev.1 prev.2 loU hiU t, hiF prev.1 prev.2 loU hiU t) := by
  rw [embeddingTrajectory_def, embeddingTrajectory_def]

/-- Interval enclosure of deterministic trajectories: if
$(\underline{\mathsf{F}}, \overline{\mathsf{F}})$ is an inclusion function for $f$,
$x_0 \in [\underline{x}_0, \overline{x}_0]$, and $u_\tau \in [\underline{u}, \overline{u}]$ for
all $\tau$, then $x_t \in [\underline{x}_t, \overline{x}_t]$ for all $t \ge 0$. -/
theorem detTrajectory_mem_embeddingTrajectory {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {loF hiF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    (hInc : IsInclusionFun f loF hiF)
    {loX₀ hiX₀ x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ intervalBox loX₀ hiX₀)
    {loU hiU : EuclideanSpace ℝ (Fin p)} {u : ℕ → EuclideanSpace ℝ (Fin p)}
    (hu : ∀ τ : ℕ, u τ ∈ intervalBox loU hiU) (t : ℕ) :
    let bounds := embeddingTrajectory loF hiF loX₀ hiX₀ loU hiU t
    detTrajectory f x₀ u t ∈ intervalBox bounds.1 bounds.2 := by
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    exact hInc _ _ loU hiU t _ ih (u t) (hu t)

/-- Deterministic reachable set over-approximation via interval embedding. -/
theorem intervalEmbedding_isOverApproxDRS {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {loF hiF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    (hInc : IsInclusionFun f loF hiF)
    (loX₀ hiX₀ : EuclideanSpace ℝ (Fin n)) (loU hiU : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    let bounds := embeddingTrajectory loF hiF loX₀ hiX₀ loU hiU t
    IsOverApproxDRS f (intervalBox loX₀ hiX₀) (intervalBox loU hiU) t
      (intervalBox bounds.1 bounds.2) := by
  rw [isOverApproxDRS_iff]
  intro x hx
  rw [mem_detReachableSet_iff] at hx
  rcases hx with ⟨x₀, hx₀, u, hu, rfl⟩
  exact detTrajectory_mem_embeddingTrajectory hInc hx₀ hu t

/-- **Interval-based $\delta$-PRS**: under `IsDriftLipschitz` and independent sub-Gaussian
disturbances, for any inclusion function $(\underline{\mathsf{F}}, \overline{\mathsf{F}})$,
interval initial set $[\underline{x}_0, \overline{x}_0]$, and interval input set
$[\underline{u}, \overline{u}]$,
$[\underline{x}_t, \overline{x}_t] \oplus \mathcal{B}^n(r_{\delta, t}, 0)$ is a $\delta$-PRS. -/
theorem intervalReachability_isDeltaPRS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    {L σ : ℕ → ℝ} (hLip : IsDriftLipschitz f L)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_subG : ∀ k, IsSubGaussianVec (w k) (σ k) P) (hw_indep : iIndepFun w P)
    {loF hiF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℕ → EuclideanSpace ℝ (Fin n)}
    (hInc : IsInclusionFun f loF hiF)
    (loX₀ hiX₀ : EuclideanSpace ℝ (Fin n)) (loU hiU : EuclideanSpace ℝ (Fin p))
    (t : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let bounds := embeddingTrajectory loF hiF loX₀ hiX₀ loU hiU t
    IsDeltaPRS P f w (intervalBox loX₀ hiX₀) (intervalBox loU hiU) δ t
      (intervalBox bounds.1 bounds.2 + Metric.closedBall 0 (stochDevRadius n L σ δ ε t)) :=
  reachable_set_isDeltaPRS hLip hw_meas hw_subG hw_indep
    (intervalEmbedding_isOverApproxDRS hInc loX₀ hiX₀ loU hiU t) hδ0 hδ1 hε0 hε1

end IntervalReachability

/-! ### 5. Section 6 System Models & Joint Intended-Domain Non-Vacuity Witness -/

section SystemInstantiations

/-- Deterministic drift of the Cobweb supply-demand model, with $q_+ = \max(0, x_1)$ so that
$\log(1 + \max(0, x_1))$ is globally well-defined on $\mathbb{R}^2$ and agrees verbatim with the
un-clamped supply-demand equation whenever $q = x_1 \ge 0$. -/
noncomputable def cobwebDrift (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![a - b * Real.log (1 + max 0 (x 1)),
      (c * a - d) - c * b * Real.log (1 + max 0 (x 1))]

lemma cobwebDrift_def (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cobwebDrift a b c d x =
      WithLp.toLp 2
        ![a - b * Real.log (1 + max 0 (x 1)),
          (c * a - d) - c * b * Real.log (1 + max 0 (x 1))] := by
  rw [cobwebDrift]

@[simp, grind =]
lemma cobwebDrift_apply_zero (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cobwebDrift a b c d x 0 = a - b * Real.log (1 + max 0 (x 1)) := by
  rw [cobwebDrift_def]
  rfl

@[simp, grind =]
lemma cobwebDrift_apply_one (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cobwebDrift a b c d x 1 = (c * a - d) - c * b * Real.log (1 + max 0 (x 1)) := by
  rw [cobwebDrift_def]
  rfl

/-- On the nonnegative-quantity orthant $q = x_1 \ge 0$, `cobwebDrift` matches the un-clamped
Cobweb supply-demand formula verbatim. -/
theorem cobwebDrift_eq_of_nonneg (a b c d : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hq : 0 ≤ x 1) :
    cobwebDrift a b c d x =
      WithLp.toLp 2
        ![a - b * Real.log (1 + x 1), (c * a - d) - c * b * Real.log (1 + x 1)] := by
  simp only [cobwebDrift_def, max_eq_right hq]

private lemma log_one_add_max_lipschitz (q₁ q₂ : ℝ) :
    |Real.log (1 + max 0 q₁) - Real.log (1 + max 0 q₂)| ≤ |q₁ - q₂| := by
  have hmono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.log (1 + v) - Real.log (1 + u) ≤ v - u := by
    intro u v hu huv
    have hu1 : 0 < 1 + u := by linarith
    have hv1 : 0 < 1 + v := by linarith
    calc
      Real.log (1 + v) - Real.log (1 + u)
          = Real.log ((1 + v) / (1 + u)) := (Real.log_div hv1.ne' hu1.ne').symm
      _ ≤ (1 + v) / (1 + u) - 1 := Real.log_le_sub_one_of_pos (div_pos hv1 hu1)
      _ = (v - u) / (1 + u) := by
            field_simp [hu1.ne']
            ring
      _ ≤ v - u := div_le_self (by linarith) (by linarith)
  set u₁ := max (0 : ℝ) q₁
  set u₂ := max (0 : ℝ) q₂
  have hu₁0 : 0 ≤ u₁ := le_max_left 0 q₁
  have hu₂0 : 0 ≤ u₂ := le_max_left 0 q₂
  have hlog_bound : |Real.log (1 + u₁) - Real.log (1 + u₂)| ≤ |u₁ - u₂| := by
    rcases le_total u₁ u₂ with h12 | h21
    · have hle : Real.log (1 + u₁) ≤ Real.log (1 + u₂) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr h12),
        neg_sub, neg_sub]
      exact hmono u₁ u₂ hu₁0 h12
    · have hle : Real.log (1 + u₂) ≤ Real.log (1 + u₁) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hmono u₂ u₁ hu₂0 h21
  have hmax_bound : |u₁ - u₂| ≤ |q₁ - q₂| := by
    dsimp only [u₁, u₂]
    rcases le_total 0 q₁ with h1 | h1 <;> rcases le_total 0 q₂ with h2 | h2
    · simp [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2,
        abs_of_nonpos (by linarith), neg_sub]
      linarith
    · simp [max_eq_left h1, max_eq_left h2]
  exact hlog_bound.trans hmax_bound

/-- Global Euclidean Lipschitz bound $|b| \sqrt{1 + c^2}$ for the Cobweb supply-demand model. -/
theorem isDriftLipschitz_cobweb (a b c d : ℝ) :
    IsDriftLipschitz (fun (x : EuclideanSpace ℝ (Fin 2)) (_ : Unit) (_ : ℕ) ↦
      cobwebDrift a b c d x) (fun _ ↦ |b| * √(1 + c ^ 2)) := by
  rw [isDriftLipschitz_iff]
  intro _
  refine ⟨mul_nonneg (abs_nonneg b) (Real.sqrt_nonneg _), fun x y _ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (abs_nonneg b) (Real.sqrt_nonneg _)) (norm_nonneg _))]
  conv_lhs => rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, cobwebDrift_apply_zero, cobwebDrift_apply_one]
  set Δ : ℝ := Real.log (1 + max 0 (x 1)) - Real.log (1 + max 0 (y 1))
  have hdiff0 : (a - b * Real.log (1 + max 0 (x 1))) - (a - b * Real.log (1 + max 0 (y 1))) =
      -(b * Δ) := by
    dsimp only [Δ]
    ring
  have hdiff1 :
      ((c * a - d) - c * b * Real.log (1 + max 0 (x 1))) -
        ((c * a - d) - c * b * Real.log (1 + max 0 (y 1))) = -(c * b * Δ) := by
    dsimp only [Δ]
    ring
  rw [hdiff0, hdiff1]
  have hfactor : (-(b * Δ)) ^ 2 + (-(c * b * Δ)) ^ 2 = (1 + c ^ 2) * (b ^ 2 * Δ ^ 2) := by ring
  rw [hfactor, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hΔ : Δ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have h1 : |Δ| ≤ |x 1 - y 1| := log_one_add_max_lipschitz (x 1) (y 1)
    have h2 : |x 1 - y 1| ≤ ‖x - y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (1 : Fin 2)
    have h12 : |Δ| ≤ ‖x - y‖ := h1.trans h2
    have hsq := (sq_le_sq₀ (abs_nonneg Δ) (norm_nonneg (x - y))).mpr h12
    simpa only [sq_abs] using hsq
  have hcoeff : 0 ≤ (1 + c ^ 2) * b ^ 2 := by positivity
  calc
    (1 + c ^ 2) * (b ^ 2 * Δ ^ 2)
        = ((1 + c ^ 2) * b ^ 2) * Δ ^ 2 := by ring
    _ ≤ ((1 + c ^ 2) * b ^ 2) * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_left hΔ hcoeff
    _ = b ^ 2 * (1 + c ^ 2) * ‖x - y‖ ^ 2 := by ring

/-- Deterministic kinematic step of the fixed-wing UAV path-following model with state
$X = [p_x, p_y, p_z, \theta]^{\mathsf{T}}$ and disturbance input $u = [u_x, u_y, u_z]^{\mathsf{T}}$
under flight path angle $\gamma$, roll angle $\varphi$, airspeed $v$, gravity $g$, and
discretization step $\eta$. -/
noncomputable def uavDrift (η v g : ℝ) (γ φ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 3)) (t : ℕ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![x 0 + η * (v * Real.cos (x 3) * Real.cos (γ t) + u 0),
      x 1 + η * (v * Real.sin (x 3) * Real.cos (γ t) + u 1),
      x 2 + η * (v * Real.sin (γ t) + u 2),
      x 3 + η * (g / v * Real.tan (φ t))]

lemma uavDrift_def (η v g : ℝ) (γ φ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : EuclideanSpace ℝ (Fin 3)) (t : ℕ) :
    uavDrift η v g γ φ x u t =
      WithLp.toLp 2
        ![x 0 + η * (v * Real.cos (x 3) * Real.cos (γ t) + u 0),
          x 1 + η * (v * Real.sin (x 3) * Real.cos (γ t) + u 1),
          x 2 + η * (v * Real.sin (γ t) + u 2),
          x 3 + η * (g / v * Real.tan (φ t))] := by
  rw [uavDrift]

section JointNonVacuityWitness

private noncomputable def witnessDrift
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) (_ : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 4 : ℝ) * Real.sin (x 0) + u 0, (1 / 4 : ℝ) * Real.cos (x 1)]

private noncomputable def witnessFDerivX (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦
        WithLp.toLp 2 ![(1 / 4 : ℝ) * Real.cos (x 0) * h 0, -((1 / 4 : ℝ) * Real.sin (x 1)) * h 1]
      map_add' := fun h₁ h₂ ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r h ↦ by
        ext i
        fin_cases i <;> simp <;> ring }

private noncomputable def witnessFDerivU :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, 0]
      map_add' := fun v₁ v₂ ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r v ↦ by
        ext i
        fin_cases i <;> simp }

private lemma witnessDrift_hasFDerivAt_x (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    HasFDerivAt (fun x' ↦ witnessDrift x' u t) (witnessFDerivX x) x := by
  let toE : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
    fun x' ↦ ![(1 / 4 : ℝ) * Real.sin (x' 0) + u 0, (1 / 4 : ℝ) * Real.cos (x' 1)]
  have hg : HasFDerivAt g
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        match i with
        | 0 => ((1 / 4 : ℝ) * Real.cos (x 0)) •
            PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
        | 1 => (-((1 / 4 : ℝ) * Real.sin (x 1))) •
            PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1)
      x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · have h0 : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * Real.sin (x' 0))
          (((1 / 4 : ℝ) * Real.cos (x 0)) •
            PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) x := by
        simpa [smul_smul] using
          ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt).const_mul
              (1 / 4 : ℝ)
      simpa [g] using h0.add_const (u 0)
    · have h1 : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * Real.cos (x' 1))
          ((-((1 / 4 : ℝ) * Real.sin (x 1))) •
            PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1)
          x := by
        simpa [smul_smul] using
          ((Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x
            (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).const_mul
              (1 / 4 : ℝ)
      simpa [g] using h1
  have hcomp := toE.hasFDerivAt.comp x hg
  have hfun : (toE ∘ g) = fun x' ↦ witnessDrift x' u t := by
    ext x' i
    fin_cases i <;> rfl
  have hlin : toE.comp (ContinuousLinearMap.pi fun i : Fin 2 ↦
      match i with
      | 0 => ((1 / 4 : ℝ) * Real.cos (x 0)) •
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
      | 1 => (-((1 / 4 : ℝ) * Real.sin (x 1))) •
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) =
      witnessFDerivX x := by
    ext h i
    fin_cases i <;> simp [toE, witnessFDerivX]
  rwa [hfun, hlin] at hcomp

private lemma witnessDrift_hasFDerivAt_u (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    HasFDerivAt (fun u' ↦ witnessDrift x u' t) witnessFDerivU u := by
  have heq : (fun u' ↦ witnessDrift x u' t) =
      fun u' ↦ witnessFDerivU u' + witnessDrift x 0 t := by
    ext u' i
    fin_cases i <;> simp [witnessDrift, witnessFDerivU, add_comm]
  rw [heq]
  exact witnessFDerivU.hasFDerivAt.add_const (witnessDrift x 0 t)

private lemma norm_witnessFDerivX_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessFDerivX x‖ ≤ (1 / 4 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  conv_lhs => rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  conv_rhs => rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [witnessFDerivX, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcos : Real.cos (x 0) ^ 2 ≤ 1 := Real.cos_sq_le_one (x 0)
  have hsin : Real.sin (x 1) ^ 2 ≤ 1 := Real.sin_sq_le_one (x 1)
  nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]

private lemma norm_witnessFDerivU_le : ‖witnessFDerivU‖ ≤ (1 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  conv_lhs => rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  conv_rhs => rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  simp only [witnessFDerivU, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma witnessDrift_hasDiffDriftBounds :
    HasDiffDriftBounds witnessDrift Set.univ (1 / 4) 1 := by
  refine ⟨by norm_num, zero_le_one, fun x u t _ ↦ ?_⟩
  have hfx := witnessDrift_hasFDerivAt_x x u t
  have hfu := witnessDrift_hasFDerivAt_u x u t
  refine ⟨hfx.differentiableAt, ?_, hfu.differentiableAt, ?_⟩
  · rw [hfx.fderiv]
    exact norm_witnessFDerivX_le x
  · rw [hfu.fderiv]
    exact norm_witnessFDerivU_le

private lemma witnessDrift_isDriftLipschitz :
    IsDriftLipschitz witnessDrift (fun _ ↦ 1 / 4) := by
  rw [isDriftLipschitz_iff]
  intro t
  refine ⟨by norm_num, fun x y u ↦ ?_⟩
  rw [dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (witnessDrift_hasFDerivAt_x z u t).differentiableAt)
    (fun z _ ↦ by rw [(witnessDrift_hasFDerivAt_x z u t).fderiv]; exact norm_witnessFDerivX_le z)
    (trivial : y ∈ Set.univ) (trivial : x ∈ Set.univ)

private noncomputable def witnessMeasure (T : ℕ) : Measure (Fin T → Fin 2 → Bool) :=
  Measure.pi fun _ : Fin T ↦ ProbabilityTheory.rademacherProductMeasure (Fin 2)

private instance instIsProbabilityMeasureWitnessMeasure (T : ℕ) :
    IsProbabilityMeasure (witnessMeasure T) := by
  rw [witnessMeasure]
  infer_instance

private noncomputable def witnessNoise (T : ℕ) (k : ℕ) (ω : Fin T → Fin 2 → Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  if hk : k < T then
    (1 / 2 : ℝ) • ProbabilityTheory.rademacherEuclideanVec (Fin 2) (ω ⟨k, hk⟩)
  else 0

private noncomputable def witnessSigma (T : ℕ) (k : ℕ) : ℝ :=
  if k < T then 1 / 2 else 0

private lemma measurable_rademacherVec2 :
    Measurable (ProbabilityTheory.rademacherEuclideanVec (Fin 2)) :=
  Measurable.of_discrete

private lemma measurable_witnessNoise (T k : ℕ) : Measurable (witnessNoise T k) := by
  unfold witnessNoise
  split_ifs with hk
  · exact (measurable_rademacherVec2.comp
      (measurable_pi_apply (⟨k, hk⟩ : Fin T))).const_smul (1 / 2 : ℝ)
  · exact measurable_const

private lemma isSubGaussianVec_witnessNoise (T k : ℕ) :
    IsSubGaussianVec (witnessNoise T k) (witnessSigma T k) (witnessMeasure T) := by
  unfold witnessNoise witnessSigma
  split_ifs with hk
  · refine isSubGaussianVec_of_isSubgaussianVec_euclidean (by norm_num) ?_
    let idx : Fin T := ⟨k, hk⟩
    have hbase : ∀ u : EuclideanSpace ℝ (Fin 2),
        ProbabilityTheory.HasSubgaussianMGF
          (fun ω : Fin T → Fin 2 → Bool ↦
            inner ℝ u (ProbabilityTheory.rademacherEuclideanVec (Fin 2) (ω idx)))
          (‖u‖₊ ^ 2 * 1) (witnessMeasure T) := by
      intro u
      have hmp : MeasurePreserving (fun ω : Fin T → Fin 2 → Bool ↦ ω idx)
          (Measure.pi fun _ : Fin T ↦ ProbabilityTheory.rademacherProductMeasure (Fin 2))
          (ProbabilityTheory.rademacherProductMeasure (Fin 2)) :=
        measurePreserving_eval (fun _ : Fin T ↦ ProbabilityTheory.rademacherProductMeasure (Fin 2))
          idx
      have hu := ProbabilityTheory.isSubgaussianVec_rademacherEuclideanVec (Fin 2) u
      refine ProbabilityTheory.HasSubgaussianMGF.mk (fun lam ↦ ?_) (fun lam ↦ ?_)
      · let g : (Fin 2 → Bool) → ℝ := fun b ↦
          Real.exp (lam * inner ℝ u (ProbabilityTheory.rademacherEuclideanVec (Fin 2) b))
        have hg_meas : Measurable g := Measurable.of_discrete
        have hg_int : Integrable g (ProbabilityTheory.rademacherProductMeasure (Fin 2)) :=
          hu.integrable_exp_mul lam
        have hmap : Measure.map (fun ω : Fin T → Fin 2 → Bool ↦ ω idx) (witnessMeasure T) =
            ProbabilityTheory.rademacherProductMeasure (Fin 2) := hmp.map_eq
        rw [← hmap] at hg_int
        exact (integrable_map_measure hg_meas.aestronglyMeasurable
          (measurable_pi_apply idx).aemeasurable).mp hg_int
      · let g : (Fin 2 → Bool) → ℝ := fun b ↦
          Real.exp (lam * inner ℝ u (ProbabilityTheory.rademacherEuclideanVec (Fin 2) b))
        have hg_meas : Measurable g := Measurable.of_discrete
        simp only [ProbabilityTheory.mgf]
        have hmap : Measure.map (fun ω : Fin T → Fin 2 → Bool ↦ ω idx) (witnessMeasure T) =
            ProbabilityTheory.rademacherProductMeasure (Fin 2) := hmp.map_eq
        have hint : ∫ ω, g (ω idx) ∂witnessMeasure T =
            ∫ b, g b ∂ProbabilityTheory.rademacherProductMeasure (Fin 2) := by
          rw [← hmap]
          exact (integral_map (measurable_pi_apply idx).aemeasurable
            hg_meas.aestronglyMeasurable).symm
        exact hint.trans_le (hu.mgf_le lam)
    have hsmul := ProbabilityTheory.IsSubgaussianVec.const_smul
      (Z := fun ω : Fin T → Fin 2 → Bool ↦
        ProbabilityTheory.rademacherEuclideanVec (Fin 2) (ω idx))
      (c := 1) (μ := witnessMeasure T) hbase (1 / 2 : ℝ)
    have hproxy : ‖(1 / 2 : ℝ)‖₊ ^ 2 * (1 : ℝ≥0) = varProxy (1 / 2 : ℝ) := by
      ext
      simp [coe_varProxy]
    rwa [hproxy] at hsmul
  · refine isSubGaussianVec_of_isSubgaussianVec_euclidean le_rfl ?_
    have hproxy : (0 : ℝ≥0) = varProxy 0 := by ext; simp [coe_varProxy]
    rw [← hproxy]
    exact ProbabilityTheory.IsSubgaussianVec.fun_zero

private lemma iIndepFun_witnessNoise (T : ℕ) :
    iIndepFun (witnessNoise T) (witnessMeasure T) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let Slt := S.filter (· < T)
  let Sge := S.filter (fun k ↦ ¬ k < T)
  have hS_union : S = Slt ∪ Sge := by
    ext k
    simp only [Slt, Sge, Finset.mem_union, Finset.mem_filter]
    tauto
  have hS_disj : Disjoint Slt Sge :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  by_cases hzero : ∃ k ∈ Sge, (0 : EuclideanSpace ℝ (Fin 2)) ∉ sets k
  · obtain ⟨k₀, hk₀_mem, hk₀_not⟩ := hzero
    have hk₀_S : k₀ ∈ S := (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_ge : ¬ k₀ < T := (Finset.mem_filter.mp hk₀_mem).2
    have hpre_empty : (witnessNoise T k₀) ⁻¹' sets k₀ = ∅ := by
      ext ω
      simp [witnessNoise, hk₀_ge, hk₀_not]
    have hinter_empty : (⋂ i ∈ S, (witnessNoise T i) ⁻¹' sets i) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ by
        have hmem := Set.mem_iInter₂.mp hω k₀ hk₀_S
        rw [hpre_empty] at hmem
        exact hmem
    rw [hinter_empty, measure_empty,
      Finset.prod_eq_zero hk₀_S (by rw [hpre_empty, measure_empty])]
  · push Not at hzero
    have hge_univ : ∀ k ∈ Sge, (witnessNoise T k) ⁻¹' sets k = Set.univ := by
      intro k hk
      have hk_ge : ¬ k < T := (Finset.mem_filter.mp hk).2
      ext ω
      simp [witnessNoise, hk_ge, hzero k hk]
    have hinter_eq :
        (⋂ i ∈ S, (witnessNoise T i) ⁻¹' sets i) =
          ⋂ i ∈ Slt, (witnessNoise T i) ⁻¹' sets i := by
      rw [hS_union]
      ext ω
      simp only [Finset.mem_union, Set.mem_iInter, or_imp, forall_and]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun k hk ↦ ?_⟩⟩
      rw [hge_univ k hk]
      exact Set.mem_univ ω
    have hprod_eq :
        (∏ i ∈ S, witnessMeasure T ((witnessNoise T i) ⁻¹' sets i)) =
          ∏ i ∈ Slt, witnessMeasure T ((witnessNoise T i) ⁻¹' sets i) := by
      rw [hS_union, Finset.prod_union hS_disj]
      have hprod_one : (∏ i ∈ Sge, witnessMeasure T ((witnessNoise T i) ⁻¹' sets i)) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by rw [hge_univ k hk, measure_univ]
      rw [hprod_one, mul_one]
    rw [hinter_eq, hprod_eq]
    let φ : Fin T → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun _ b ↦ (1 / 2 : ℝ) • ProbabilityTheory.rademacherEuclideanVec (Fin 2) b
    have hφ_meas : ∀ i : Fin T, Measurable (φ i) :=
      fun _ ↦ measurable_rademacherVec2.const_smul (1 / 2 : ℝ)
    have hpi_indep : iIndepFun (fun i : Fin T ↦ fun ω : Fin T → Fin 2 → Bool ↦ φ i (ω i))
        (witnessMeasure T) := by
      rw [witnessMeasure]
      exact iIndepFun_pi fun i ↦ (hφ_meas i).aemeasurable
    let Sfin : Finset (Fin T) :=
      Slt.biUnion fun k ↦ if hk : k < T then {(⟨k, hk⟩ : Fin T)} else ∅
    have hmem_Sfin : ∀ j : Fin T, j ∈ Sfin ↔ j.1 ∈ Slt := by
      intro j
      simp only [Sfin, Finset.mem_biUnion]
      constructor
      · rintro ⟨k, hk_S, hj⟩
        split_ifs at hj with hkT
        · rw [Finset.mem_singleton] at hj
          subst hj
          exact hk_S
        · simp at hj
      · intro hj
        refine ⟨j.1, hj, ?_⟩
        split_ifs with h
        · exact Finset.mem_singleton_self j
        · exact (h j.2).elim
    let setsFin : Fin T → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun j ↦ sets j.1
    have hsetsFin : ∀ j ∈ Sfin, MeasurableSet (setsFin j) := by
      intro j hj
      exact hsets j.1 (Finset.mem_filter.mp ((hmem_Sfin j).mp hj)).1
    have hpi_eq :=
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpi_indep) Sfin (sets := setsFin) hsetsFin
    have hinter_fin :
        (⋂ i ∈ Slt, (witnessNoise T i) ⁻¹' sets i) =
          ⋂ j ∈ Sfin, (fun ω ↦ φ j (ω j)) ⁻¹' setsFin j := by
      ext ω
      simp only [Set.mem_iInter, hmem_Sfin]
      refine ⟨fun h j hj ↦ ?_, fun h k hk ↦ ?_⟩
      · have hw := h j.1 hj
        simp only [Set.mem_preimage, witnessNoise, φ, setsFin] at hw ⊢
        split_ifs at hw with hlt
        · exact hw
        · exact (hlt j.2).elim
      · have hkT : k < T := (Finset.mem_filter.mp hk).2
        have hw := h ⟨k, hkT⟩ hk
        simp only [Set.mem_preimage, witnessNoise, φ, setsFin] at hw ⊢
        split_ifs
        exact hw
    have hprod_fin :
        (∏ i ∈ Slt, witnessMeasure T ((witnessNoise T i) ⁻¹' sets i)) =
          ∏ j ∈ Sfin, witnessMeasure T ((fun ω ↦ φ j (ω j)) ⁻¹' setsFin j) := by
      refine Finset.prod_bij (fun (k : ℕ) (hk : k ∈ Slt) ↦
          (⟨k, (Finset.mem_filter.mp hk).2⟩ : Fin T))
        (fun k hk ↦ (hmem_Sfin _).mpr hk)
        (fun k₁ _ k₂ _ h ↦ Fin.mk.inj h)
        (fun j hj ↦ ⟨j.1, (hmem_Sfin j).mp hj, rfl⟩)
        (fun k hk ↦ ?_)
      have hkT : k < T := (Finset.mem_filter.mp hk).2
      congr 1
      ext ω
      simp only [Set.mem_preimage, witnessNoise, φ, setsFin]
      split_ifs
      rfl
    rw [hinter_fin, hprod_fin]
    exact hpi_eq

/-- Lower interval inclusion bound for the nonlinear witness drift. -/
noncomputable def witnessLoF
    (_ _ : EuclideanSpace ℝ (Fin 2)) (loU _ : EuclideanSpace ℝ (Fin 1)) (_ : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(1 / 4 : ℝ) + loU 0, -(1 / 4 : ℝ)]

/-- Upper interval inclusion bound for the nonlinear witness drift. -/
noncomputable def witnessHiF
    (_ _ : EuclideanSpace ℝ (Fin 2)) (_ hiU : EuclideanSpace ℝ (Fin 1)) (_ : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 4 : ℝ) + hiU 0, (1 / 4 : ℝ)]

private lemma witnessDrift_isInclusionFun :
    IsInclusionFun witnessDrift witnessLoF witnessHiF := by
  rw [isInclusionFun_iff]
  intro _ _ loU hiU _ x _ u hu i
  rw [mem_intervalBox_iff] at hu
  obtain ⟨hu0_lo, hu0_hi⟩ := hu 0
  fin_cases i
  · simp only [witnessDrift, witnessLoF, witnessHiF, WithLp.ofLp_toLp,
      Fin.zero_eta, Matrix.cons_val_zero]
    have hsin_lo : -1 ≤ Real.sin (x 0) := Real.neg_one_le_sin (x 0)
    have hsin_hi : Real.sin (x 0) ≤ 1 := Real.sin_le_one (x 0)
    constructor <;> linarith
  · simp only [witnessDrift, witnessLoF, witnessHiF, WithLp.ofLp_toLp,
      Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hcos_lo : -1 ≤ Real.cos (x 1) := Real.neg_one_le_cos (x 1)
    have hcos_hi : Real.cos (x 1) ≤ 1 := Real.cos_le_one (x 1)
    constructor <;> linarith

/-- **Joint intended-domain non-vacuity witness**: for every horizon $T \ge 1$, there exists a
nontrivial probability space $(\Omega, P)$, a genuinely nonlinear drift $f : \mathbb{R}^2 \times
\mathbb{R}^1 \times \mathbb{N} \to \mathbb{R}^2$ ($f(x, u, t) = (\frac{1}{4}\sin x_0 + u_0,\,
\frac{1}{4}\cos x_1)$), and an independent Rademacher disturbance sequence $(w_k)_{k \ge 0}$ that
is non-vanishing on $k < T$ and jointly inhabits every hypothesis and conclusion of
`stochDev_prob_bound`, `reachable_set_isDeltaPRS`, `lipschitzBound_isDeltaPRS`, and
`intervalReachability_isDeltaPRS`. -/
theorem nonlinear_reachability_joint_witness {T : ℕ} (hT : 1 ≤ T) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℕ → EuclideanSpace ℝ (Fin 2))
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (σ : ℕ → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      Nontrivial Ω ∧
      (∃ x u t, f (2 • x) (2 • u) t ≠ 2 • f x u t) ∧
      IsDriftLipschitz f (fun _ ↦ 1 / 4) ∧
      HasDiffDriftBounds f Set.univ (1 / 4) 1 ∧
      IsInclusionFun f witnessLoF witnessHiF ∧
      (∀ k, @Measurable Ω _ mΩ _ (w k)) ∧
      (∀ k, @IsSubGaussianVec Ω _ mΩ _ _ (w k) (σ k) P) ∧
      iIndepFun w P ∧
      (¬ w 0 =ᵐ[P] 0) ∧
      @IsDeltaPRS _ _ _ Ω mΩ P f w (Metric.closedBall 0 1) (Metric.closedBall 0 1) (1 / 10) T
        (Metric.closedBall (detTrajectory f 0 (fun _ ↦ 0) T)
            ((1 / 4 : ℝ) ^ T * 1 + 1 * geomSum (1 / 4) T * 1) +
          Metric.closedBall 0 (stochDevRadius 2 (fun _ ↦ 1 / 4) σ (1 / 10) (1 / 4) T)) ∧
      let loX₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
      let hiX₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
      let loU : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
      let hiU : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      let bounds := embeddingTrajectory witnessLoF witnessHiF loX₀ hiX₀ loU hiU T
      @IsDeltaPRS _ _ _ Ω mΩ P f w (intervalBox loX₀ hiX₀) (intervalBox loU hiU) (1 / 10) T
        (intervalBox bounds.1 bounds.2 +
          Metric.closedBall 0 (stochDevRadius 2 (fun _ ↦ 1 / 4) σ (1 / 10) (1 / 4) T)) := by
  refine ⟨Fin T → Fin 2 → Bool, inferInstance, witnessMeasure T, witnessDrift,
    witnessNoise T, witnessSigma T, instIsProbabilityMeasureWitnessMeasure T, ?_, ?_,
    witnessDrift_isDriftLipschitz, witnessDrift_hasDiffDriftBounds, witnessDrift_isInclusionFun,
    measurable_witnessNoise T, isSubGaussianVec_witnessNoise T, iIndepFun_witnessNoise T,
    ?_, ?_, ?_⟩
  · have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    infer_instance
  · refine ⟨WithLp.toLp 2 ![Real.pi / 2, 0], 0, 0, fun heq ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [PiLp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, witnessDrift,
      Matrix.cons_val_zero, PiLp.zero_apply, mul_zero, add_zero] at h0
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.sin_pi_div_two] at h0
    norm_num at h0
  · intro hae
    have h0_lt : 0 < T := hT
    have hfalse : ∀ᵐ _ω ∂witnessMeasure T, False := by
      filter_upwards [hae] with ω hω
      have hnorm : ‖witnessNoise T 0 ω‖ = 0 := by simp [hω]
      simp only [witnessNoise] at hnorm
      split_ifs at hnorm
      rw [norm_smul, Real.norm_of_nonneg (by norm_num),
        ProbabilityTheory.norm_rademacherEuclideanVec] at hnorm
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) * √(Fintype.card (Fin 2)) by positivity]
    rw [ae_iff] at hfalse
    simp at hfalse
  · refine ⟨⟨by norm_num, by norm_num⟩, fun x₀ hx₀ u hu ↦ ?_⟩
    have hcase1 :=
      lipschitzBound_isDeltaPRS (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
        (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)))
        witnessDrift_hasDiffDriftBounds convex_univ witnessDrift_isDriftLipschitz
        (measurable_witnessNoise T) (isSubGaussianVec_witnessNoise T) (iIndepFun_witnessNoise T)
        (x₀Star := 0) hx₀ (uStar := fun _ ↦ 0) (fun _ ↦ Set.mem_univ _)
        (fun _ ↦ Set.mem_univ _) hu T (δ := 1 / 10) (ε := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have himg :
        (⇑(LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) ''
          Metric.closedBall (detTrajectory witnessDrift 0 (fun _ ↦ 0) T)
            ((1 / 4 : ℝ) ^ T * 1 + 1 * geomSum (1 / 4) T * 1)) =
        Metric.closedBall (detTrajectory witnessDrift 0 (fun _ ↦ 0) T)
          ((1 / 4 : ℝ) ^ T * 1 + 1 * geomSum (1 / 4) T * 1) := by
      ext y
      simp
    rw [himg] at hcase1
    simpa only [LinearEquiv.refl_apply, LinearEquiv.refl_symm] using hcase1
  · exact intervalReachability_isDeltaPRS witnessDrift_isDriftLipschitz
      (measurable_witnessNoise T) (isSubGaussianVec_witnessNoise T) (iIndepFun_witnessNoise T)
      witnessDrift_isInclusionFun _ _ _ _ T (δ := 1 / 10) (ε := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end JointNonVacuityWitness

end SystemInstantiations

end Papers.arxiv_2409_09334
