module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Dante Kalise,
   "Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic
   modelling", arXiv:2404.02825 (v2, 2025-07-14), https://arxiv.org/abs/2404.02825v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2404_02825.BinaryDynamics
public import Papers.arxiv_2404_02825.NeuralFeedback

import TauCeti.Topology.Instances.Matrix

/-!
# Infinite-Horizon Optimal Control and DSDRE Synthesis for Binary Dynamics

Formalization of Section 4 (`\eqref{dynamicsc}`–`\eqref{dsdre}`, Remark 4.1, and repaired
Algorithm 1) of Albi, Bicego, and Kalise (`arXiv:2404.02825v2`, `2025-07-14`), proved under
standard Lean axioms: Bellman verification, LQR/DARE optimality, Remark 4.1 CARE and `Δt → 0⁺`
limits, DSDRE existence/uniqueness, and `alg1Step` (consensus-subspace algebraic DARE fixed
points and optimality follow in `ConsensusDARE.lean`).

## Main declarations

- **Control-affine Bellman verification**: `controlAffineRollout`, `infHorizonQuadStageCost`,
  `infHorizonQuadCost`, `IsBellmanSolution`, `bellman_verification_le`, `bellman_verification`.
- **Discrete LQR/DARE bridge**: `lqrValueAnsatz`, `bellman_lqrValueAnsatz_of_riccatiStep`,
  `bellman_lqrValueAnsatz_of_isStabilizingDARE`,
  `infHorizonQuadCost_lqr_eq_iff_of_isStabilizingDARE`,
  `existsUnique_posDef_isStabilizingDARE_of_isControllable`.
- **Remark 4.1 binary CARE and `Δt → 0⁺` limit**: `binary1stContDrift`, `binaryCareDiag`,
  `binaryCareOffDiag`, `binaryCareSol`, `posDef_binaryCareSol`, `binaryCareSol_solve_dare_ex`,
  `isStabilizingCARE_binaryCareSol`, `tendsto_riccatiStep_sub_div_dt_binary1st`,
  `tendsto_lqrGain_binary1st`, `binaryCareFeedback`,
  `meanFieldInteractionOp_add_binaryCareControlOp`.
- **Semilinear DSDRE & repaired Algorithm 1**: `semilinearRollout`, `sdreGain`, `sdreFeedback`,
  `alg1Step`, `alg1Rollout`, `alg1LiteralStep`, `IsPointwiseStabilizingDSDRE`,
  `existsUnique_sdre_of_observable`, `existsUnique_sdre_of_posDef_smul_one`,
  `tendsto_alg1Rollout_linear_zero`, `alg1Step_vs_literal_zero_plant`.

## Source correspondence

In `main.tex`:
- Section 4 (`lines 470–490`): `\eqref{dynamicsc}`, `\eqref{ocp}`, `\eqref{bellman}`.
- Section 4.1 (`lines 492–570`): `\eqref{lqr_hj}`, `\eqref{u_dare}`, `\eqref{dare}`, and Remark 4.1
  `\eqref{binary_ex}`–`\eqref{eq:FP_ex}`.
- Sections 4.2–4.3 (`lines 572–615`): `\eqref{semilinear}`, `\eqref{u_sdre}`, `\eqref{dsdre}`, and
  `alg1`.

## Formalization Notes

- Section 4.3 `alg1` (`line 610`): applies an extra Forward Euler step `s + Δt(As + Bu)` after
  `A, B` already incorporate `Δt` (`alg1Step_vs_literal_zero_plant`; counterexample in
  `Errata.lean`).
- Section 4.3 (`line 598`): assumes `Π ≻ 0` for the algebraic DARE `\eqref{dsdre}`, whereas under
  the velocity-consensus weights of Sections 6.2–6.3 no `PosDef` or full-state Schur-stabilizing
  solution exists; instead a unique positive-semidefinite consensus solution solves `\eqref{dsdre}`.
-/

@[expose] public section

open Filter MeasureTheory PaperLib Set
open scoped Matrix Topology RealInnerProductSpace Kronecker

namespace Papers.arxiv_2404_02825

/-! ### Section 4.0: Discrete Control-Affine OCP and Bellman Verification -/

section ControlAffineRollout
variable {n m : Type*} [Fintype m] (𝒜 : (n → ℝ) → (n → ℝ)) (ℬ : (n → ℝ) → Matrix n m ℝ)

/-- State rollout `\eqref{dynamicsc}`: `z (k + 1) = 𝒜 (z k) + ℬ (z k) *ᵥ u k`. -/
def controlAffineRollout (s₀ : n → ℝ) (u : ℕ → m → ℝ) : ℕ → n → ℝ :=
  Dynamics.stateRollout (fun _ z w ↦ 𝒜 z + ℬ z *ᵥ w) s₀ u
theorem controlAffineRollout_def (s₀ : n → ℝ) (u : ℕ → m → ℝ) : controlAffineRollout 𝒜 ℬ s₀ u =
    Dynamics.stateRollout (fun _ z w ↦ 𝒜 z + ℬ z *ᵥ w) s₀ u := rfl
@[simp, grind =] lemma controlAffineRollout_zero (s₀ : n → ℝ) (u : ℕ → m → ℝ) :
    controlAffineRollout 𝒜 ℬ s₀ u 0 = s₀ := rfl
@[simp, grind =] lemma controlAffineRollout_succ (s₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    controlAffineRollout 𝒜 ℬ s₀ u (k + 1) =
      𝒜 (controlAffineRollout 𝒜 ℬ s₀ u k) + ℬ (controlAffineRollout 𝒜 ℬ s₀ u k) *ᵥ u k := rfl
end ControlAffineRollout

section ControlAffineOCP
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Specialization of `controlAffineRollout` to time-invariant linear dynamics `(A, B)`. -/
theorem controlAffineRollout_linear_eq_controlTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (s₀ : n → ℝ) (u : ℕ → m → ℝ) :
    controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u = Matrix.controlTrajectory A B s₀ u :=
  Dynamics.stateRollout_linear_eq_controlTrajectory A B s₀ u

/-- Quadratic stage cost `z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)` in `\eqref{ocp}`. -/
def infHorizonQuadStageCost (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (z : n → ℝ) (w : m → ℝ) : ℝ :=
  z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)
theorem infHorizonQuadStageCost_def (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    infHorizonQuadStageCost Q R = fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w) := rfl
@[simp, grind =] lemma infHorizonQuadStageCost_apply (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (z : n → ℝ) (w : m → ℝ) :
    infHorizonQuadStageCost Q R z w = z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w) := rfl
lemma infHorizonQuadStageCost_nonneg {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (z : n → ℝ) (w : m → ℝ) :
    0 ≤ infHorizonQuadStageCost Q R z w :=
  add_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg z)
    (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg w)

section CostAndBellman
variable (𝒜 : (n → ℝ) → (n → ℝ)) (ℬ : (n → ℝ) → Matrix n m ℝ)
  (Q : Matrix n n ℝ) (R : Matrix m m ℝ)

/-- Infinite-horizon quadratic objective `\eqref{ocp}`. -/
noncomputable def infHorizonQuadCost (s₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  ∑' k : ℕ, infHorizonQuadStageCost Q R (controlAffineRollout 𝒜 ℬ s₀ u k) (u k)
theorem infHorizonQuadCost_def (s₀ : n → ℝ) : infHorizonQuadCost 𝒜 ℬ Q R s₀ = fun u ↦
    ∑' k : ℕ, infHorizonQuadStageCost Q R (controlAffineRollout 𝒜 ℬ s₀ u k) (u k) := rfl
@[simp, grind =] lemma infHorizonQuadCost_apply (s₀ : n → ℝ) (u : ℕ → m → ℝ) :
    infHorizonQuadCost 𝒜 ℬ Q R s₀ u =
      ∑' k : ℕ, infHorizonQuadStageCost Q R (controlAffineRollout 𝒜 ℬ s₀ u k) (u k) := rfl

/-- Bellman equation `\eqref{bellman}`: `V z` attains the pointwise minimum over `w : m → ℝ`. -/
def IsBellmanSolution (V : (n → ℝ) → ℝ) : Prop :=
  ∀ z : n → ℝ,
    (∀ w : m → ℝ, V z ≤ infHorizonQuadStageCost Q R z w + V (𝒜 z + ℬ z *ᵥ w)) ∧
      ∃ wStar : m → ℝ, V z = infHorizonQuadStageCost Q R z wStar + V (𝒜 z + ℬ z *ᵥ wStar)
theorem isBellmanSolution_def (V : (n → ℝ) → ℝ) : IsBellmanSolution 𝒜 ℬ Q R V = (∀ z : n → ℝ,
    (∀ w : m → ℝ, V z ≤ infHorizonQuadStageCost Q R z w + V (𝒜 z + ℬ z *ᵥ w)) ∧
      ∃ wStar : m → ℝ, V z = infHorizonQuadStageCost Q R z wStar + V (𝒜 z + ℬ z *ᵥ wStar)) := rfl
@[simp, grind =] lemma isBellmanSolution_iff {V : (n → ℝ) → ℝ} :
    IsBellmanSolution 𝒜 ℬ Q R V ↔ ∀ z : n → ℝ,
      (∀ w : m → ℝ, V z ≤ infHorizonQuadStageCost Q R z w + V (𝒜 z + ℬ z *ᵥ w)) ∧
        ∃ wStar : m → ℝ,
          V z = infHorizonQuadStageCost Q R z wStar + V (𝒜 z + ℬ z *ᵥ wStar) := Iff.rfl
end CostAndBellman

/-- Nonnegativity of `infHorizonQuadCost` when `Q` and `R` are positive semidefinite. -/
theorem infHorizonQuadCost_nonneg {𝒜 : (n → ℝ) → (n → ℝ)} {ℬ : (n → ℝ) → Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (s₀ : n → ℝ) (u : ℕ → m → ℝ) : 0 ≤ infHorizonQuadCost 𝒜 ℬ Q R s₀ u :=
  tsum_nonneg fun k ↦ infHorizonQuadStageCost_nonneg hQ hR _ (u k)

private lemma bellman_finite_horizon_le {𝒜 : (n → ℝ) → (n → ℝ)} {ℬ : (n → ℝ) → Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {V : (n → ℝ) → ℝ}
    (hB : IsBellmanSolution 𝒜 ℬ Q R V) (s₀ : n → ℝ) (u : ℕ → m → ℝ) (N : ℕ) :
    V s₀ ≤ (∑ k ∈ Finset.range N,
      infHorizonQuadStageCost Q R (controlAffineRollout 𝒜 ℬ s₀ u k) (u k)) +
        V (controlAffineRollout 𝒜 ℬ s₀ u N) := by
  induction N with | zero => simp | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc, controlAffineRollout_succ]
    linarith [(hB (controlAffineRollout 𝒜 ℬ s₀ u N)).1 (u N)]

/-- **Bellman lower-bound verification**: any control with `V (z_k) → 0` and summable stage cost
incurs infinite-horizon cost at least `V s₀`. -/
theorem bellman_verification_le {𝒜 : (n → ℝ) → (n → ℝ)} {ℬ : (n → ℝ) → Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {V : (n → ℝ) → ℝ}
    (hB : IsBellmanSolution 𝒜 ℬ Q R V) {s₀ : n → ℝ} {u : ℕ → m → ℝ}
    (hV_lim : Tendsto (fun k ↦ V (controlAffineRollout 𝒜 ℬ s₀ u k)) atTop (𝓝 0))
    (hsum : Summable (fun k ↦
      infHorizonQuadStageCost Q R (controlAffineRollout 𝒜 ℬ s₀ u k) (u k))) :
    V s₀ ≤ infHorizonQuadCost 𝒜 ℬ Q R s₀ u :=
  infHorizonQuadCost_apply 𝒜 ℬ Q R s₀ u ▸ le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa only [add_zero] using hsum.hasSum.tendsto_sum_nat.add hV_lim)
    (bellman_finite_horizon_le hB s₀ u)

/-- **Bellman verification theorem**: lower bound for stabilizing controls, optimality of Bellman
minimizers, and existence of a pointwise-optimal feedback policy. -/
theorem bellman_verification {𝒜 : (n → ℝ) → (n → ℝ)} {ℬ : (n → ℝ) → Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {V : (n → ℝ) → ℝ}
    (hB : IsBellmanSolution 𝒜 ℬ Q R V) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hV_nn : ∀ z, 0 ≤ V z) (s₀ : n → ℝ) :
    (∀ u : ℕ → m → ℝ,
      Tendsto (fun k ↦ V (controlAffineRollout 𝒜 ℬ s₀ u k)) atTop (𝓝 0) →
      Summable (fun k ↦ infHorizonQuadStageCost Q R (controlAffineRollout 𝒜 ℬ s₀ u k) (u k)) →
      V s₀ ≤ infHorizonQuadCost 𝒜 ℬ Q R s₀ u) ∧
    (∀ uStar : ℕ → m → ℝ,
      (∀ k : ℕ, V (controlAffineRollout 𝒜 ℬ s₀ uStar k) =
        infHorizonQuadStageCost Q R (controlAffineRollout 𝒜 ℬ s₀ uStar k) (uStar k) +
          V (controlAffineRollout 𝒜 ℬ s₀ uStar (k + 1))) →
      Summable (fun k ↦
        infHorizonQuadStageCost Q R (controlAffineRollout 𝒜 ℬ s₀ uStar k) (uStar k)) ∧
      infHorizonQuadCost 𝒜 ℬ Q R s₀ uStar ≤ V s₀ ∧
      (Tendsto (fun k ↦ V (controlAffineRollout 𝒜 ℬ s₀ uStar k)) atTop (𝓝 0) →
        infHorizonQuadCost 𝒜 ℬ Q R s₀ uStar = V s₀)) ∧
    (∃ π : (n → ℝ) → (m → ℝ), ∀ z,
      V z = infHorizonQuadStageCost Q R z (π z) + V (𝒜 z + ℬ z *ᵥ π z)) := by
  refine ⟨fun _ hlim hsum ↦ bellman_verification_le hB hlim hsum, fun uStar hu ↦ ?_, ?_⟩
  · set r := controlAffineRollout 𝒜 ℬ s₀ uStar
    have htele (N : ℕ) : V s₀ =
        (∑ k ∈ Finset.range N, infHorizonQuadStageCost Q R (r k) (uStar k)) + V (r N) := by
      induction N with | zero => simp [r] | succ N ih =>
        rw [Finset.sum_range_succ, add_assoc, ← hu N, ih]
    have hbd (N) : ∑ k ∈ Finset.range N, infHorizonQuadStageCost Q R (r k) (uStar k) ≤ V s₀ := by
      linarith [htele N, hV_nn (r N)]
    have hsum := summable_of_sum_range_le (fun k ↦ infHorizonQuadStageCost_nonneg hQ hR _ _) hbd
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbd, fun hlim ↦
      le_antisymm (hsum.tsum_le_of_sum_range_le hbd) (bellman_verification_le hB hlim hsum)⟩
  · choose π hπ using fun z ↦ (hB z).2; exact ⟨π, hπ⟩
end ControlAffineOCP

/-! ### Section 4.1: Discrete-Time LQR Optimality Bridge -/

section DiscreteLQR
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Quadratic LQR value ansatz `V(z) = z ⬝ᵥ (P *ᵥ z)`. -/
def lqrValueAnsatz (P : Matrix n n ℝ) (z : n → ℝ) : ℝ := z ⬝ᵥ (P *ᵥ z)
theorem lqrValueAnsatz_def (P : Matrix n n ℝ) : lqrValueAnsatz P = fun z ↦ z ⬝ᵥ (P *ᵥ z) := rfl
@[simp, grind =] lemma lqrValueAnsatz_apply (P : Matrix n n ℝ) (z : n → ℝ) :
    lqrValueAnsatz P z = z ⬝ᵥ (P *ᵥ z) := rfl
lemma lqrValueAnsatz_nonneg {P : Matrix n n ℝ} (hP : P.PosSemidef) (z : n → ℝ) :
    0 ≤ lqrValueAnsatz P z := by
  simpa only [lqrValueAnsatz_apply, star_trivial] using hP.dotProduct_mulVec_nonneg z
lemma tendsto_lqrValueAnsatz_zero {x : ℕ → n → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (P : Matrix n n ℝ) : Tendsto (fun k ↦ lqrValueAnsatz P (x k)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, lqrValueAnsatz_apply, Matrix.mulVec_zero, dotProduct_zero] using
    ((by fun_prop : Continuous fun w : n → ℝ ↦ w ⬝ᵥ (P *ᵥ w)).tendsto 0).comp hx

/-- **DARE-to-Bellman equivalence (`\eqref{lqr_hj}` and `\eqref{u_dare}`)**: `riccatiStep` fixed
points yield `IsBellmanSolution`, attained uniquely at `-(Matrix.lqrGain A B R P *ᵥ z)`. -/
theorem bellman_lqrValueAnsatz_of_riccatiStep [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P) :
    IsBellmanSolution (fun z ↦ A *ᵥ z) (fun _ ↦ B) Q R (lqrValueAnsatz P) ∧
      ∀ z w, lqrValueAnsatz P z =
        infHorizonQuadStageCost Q R z w + lqrValueAnsatz P (A *ᵥ z + B *ᵥ w) ↔
          w = -(Matrix.lqrGain A B R P *ᵥ z) := by
  have heq (z w) : lqrValueAnsatz P z = infHorizonQuadStageCost Q R z w +
      lqrValueAnsatz P (A *ᵥ z + B *ᵥ w) ↔ w = -(Matrix.lqrGain A B R P *ᵥ z) := by
    have h := Matrix.lqr_step_cost_eq_iff A B Q hR hP z w; rw [hdare] at h; exact eq_comm.trans h
  exact ⟨fun z ↦ ⟨fun w ↦ by
    have h := Matrix.le_lqr_step_cost A B Q hR hP z w; rwa [hdare] at h,
    ⟨_, (heq z _).mpr rfl⟩⟩, heq⟩

/-- Specialization of `bellman_lqrValueAnsatz_of_riccatiStep` to a stabilizing DARE solution. -/
theorem bellman_lqrValueAnsatz_of_isStabilizingDARE [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hR : R.PosDef) (hP : Matrix.IsStabilizingDARE A B Q R P) :
    IsBellmanSolution (fun z ↦ A *ᵥ z) (fun _ ↦ B) Q R (lqrValueAnsatz P) ∧
      ∀ z w, lqrValueAnsatz P z =
        infHorizonQuadStageCost Q R z w + lqrValueAnsatz P (A *ᵥ z + B *ᵥ w) ↔
          w = -(Matrix.lqrGain A B R P *ᵥ z) :=
  bellman_lqrValueAnsatz_of_riccatiStep hR (Matrix.isStabilizingDARE_iff.mp hP).1
    (Matrix.isStabilizingDARE_iff.mp hP).2.1

/-- Closed-loop state trajectory under linear feedback `K : Matrix m n ℝ`. -/
theorem controlAffineRollout_lqrClosedLoop [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) (s₀ : n → ℝ) (k : ℕ) :
    controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀
      (fun j ↦ -(K *ᵥ (((A - B * K) ^ j) *ᵥ s₀))) k = ((A - B * K) ^ k) *ᵥ s₀ := by
  rw [controlAffineRollout_linear_eq_controlTrajectory,
    Matrix.controlTrajectory_closedLoop_feedback]

/-- **Infinite-horizon LQR optimality and uniqueness bridge**: for `Q ⪰ 0`, `R ≻ 0`, and
`IsStabilizingDARE`, the stabilizing feedback uniquely attains `lqrValueAnsatz P`. -/
theorem infHorizonQuadCost_lqr_eq_iff_of_isStabilizingDARE [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hP : Matrix.IsStabilizingDARE A B Q R P) (s₀ : n → ℝ) :
    let K := Matrix.lqrGain A B R P
    let uStar : ℕ → m → ℝ := fun k ↦ -(K *ᵥ (((A - B * K) ^ k) *ᵥ s₀))
    Tendsto (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ uStar) atTop (𝓝 0) ∧
      Summable (fun k ↦ infHorizonQuadStageCost Q R
        (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ uStar k) (uStar k)) ∧
      infHorizonQuadCost (fun z ↦ A *ᵥ z) (fun _ ↦ B) Q R s₀ uStar = lqrValueAnsatz P s₀ ∧
      ∀ u : ℕ → m → ℝ,
        Tendsto (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u) atTop (𝓝 0) →
        Summable (fun k ↦ infHorizonQuadStageCost Q R
          (controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ u k) (u k)) →
        lqrValueAnsatz P s₀ ≤ infHorizonQuadCost (fun z ↦ A *ᵥ z) (fun _ ↦ B) Q R s₀ u ∧
          (infHorizonQuadCost (fun z ↦ A *ᵥ z) (fun _ ↦ B) Q R s₀ u = lqrValueAnsatz P s₀ ↔
            ∀ k : ℕ, u k = uStar k) := by
  intro K uStar
  have hroll : controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀ uStar =
      fun k ↦ ((A - B * K) ^ k) *ᵥ s₀ := funext (controlAffineRollout_lqrClosedLoop A B K s₀)
  have hlim : Tendsto (fun k ↦ ((A - B * K) ^ k) *ᵥ s₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Matrix.zero_mulVec] using
      ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ s₀).tendsto 0).comp
        (Matrix.isSchurStable_iff.mp (Matrix.isStabilizingDARE_iff.mp hP).2.2)
  refine ⟨hroll ▸ hlim, by simpa only [hroll, infHorizonQuadStageCost_apply] using
      Matrix.summable_stageCost_of_isStabilizingDARE hQ hR hP s₀,
    by rw [infHorizonQuadCost]; simpa only [hroll, infHorizonQuadStageCost_apply,
      lqrValueAnsatz_apply] using Matrix.tsum_stageCost_of_isStabilizingDARE hQ hR hP s₀,
    fun u hu_lim hu_sum ↦ ?_⟩
  rw [controlAffineRollout_linear_eq_controlTrajectory] at hu_lim hu_sum
  simpa only [infHorizonQuadCost, controlAffineRollout_linear_eq_controlTrajectory,
    infHorizonQuadStageCost_apply, lqrValueAnsatz_apply] using
    ⟨Matrix.le_tsum_stageCost_of_isStabilizingDARE hR hP hu_lim hu_sum,
      Matrix.tsum_stageCost_eq_iff_of_isStabilizingDARE hQ hR hP hu_lim hu_sum⟩

/-- **Unique positive-definite DARE solution**: controllability, observability, and `R.PosDef`
yield a unique stabilizing DARE solution and it is `PosDef`. -/
theorem existsUnique_posDef_isStabilizingDARE_of_isControllable [DecidableEq n] [DecidableEq m]
    {p : Type*} [Fintype p] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} (hR : R.PosDef) (hctrl : Matrix.IsControllable A B)
    (hobs : Matrix.IsObservable A C) :
    (∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B (Cᵀ * C) R P) ∧
      ∀ P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B (Cᵀ * C) R P → P.PosDef := by
  have hex := Matrix.existsUnique_isStabilizingDARE hR hctrl.isStabilizable hobs.isDetectable
  exact ⟨hex, fun P hP ↦ hex.unique hP (Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR
      hctrl.isStabilizable hobs.isDetectable) ▸
    Matrix.posDef_loewnerLim_riccatiIter_of_isObservable hR hctrl.isStabilizable hobs⟩
end DiscreteLQR

/-! ### Section 4.1 (Remark 4.1): Continuous-Limit Binary CARE and `Δt → 0⁺` Convergence -/

section Remark41BinaryCARE

/-- **General negative-definite Hurwitz criterion**: `(-S).PosDef → S.IsHurwitzStable`. -/
theorem isHurwitzStable_of_neg_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : (-S).PosDef) : S.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
  let vr : n → ℝ := fun i ↦ (v i).re; let vi : n → ℝ := fun i ↦ (v i).im
  let r : ℝ := ∑ i : n, Complex.normSq (v i)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  have hr : 0 < r := lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (v i)) (Finset.mem_univ i₀))
  have hvv : star v ⬝ᵥ v = (r : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, r, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj]
  have h1 : z.re * r = vr ⬝ᵥ (S *ᵥ vr) + vi ⬝ᵥ (S *ᵥ vi) := by
    rw [show z.re * r = (star v ⬝ᵥ (S.map (algebraMap ℝ ℂ) *ᵥ v)).re by
      rw [hmv, dotProduct_smul, smul_eq_mul, hvv]; simp]
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change (star (v i) * ((S i j : ℂ) * v j)).re = vr i * (S i j * vr j) + vi i * (S i j * vi j)
    simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, vr, vi]; ring
  have hneg (w : n → ℝ) : w ⬝ᵥ (S *ᵥ w) = -(w ⬝ᵥ ((-S) *ᵥ w)) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, neg_neg]
  rw [hneg vr, hneg vi] at h1
  have hri : vr ≠ 0 ∨ vi ≠ 0 := by
    by_contra h; push Not at h
    exact hv (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  have hnn (w : n → ℝ) : 0 ≤ w ⬝ᵥ ((-S) *ᵥ w) := by
    simpa only [star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg w
  rcases hri with h0 | h0 <;> have hpos := hS.dotProduct_mulVec_pos h0 <;>
    simp only [star_trivial] at hpos <;> nlinarith [hnn vr, hnn vi]

private lemma dotProduct_blockSymm_mulVec_eq {a b : ℝ} {d : ℕ}
    {M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ}
    (hM : ∀ x y : Fin 2, ∀ i j : Fin d,
      M (x, i) (y, j) = if i = j then (if x = y then a else b) else 0)
    (z : Fin 2 × Fin d → ℝ) :
    z ⬝ᵥ (M *ᵥ z) = ((a + b) / 2) * ∑ i : Fin d, (z (0, i) + z (1, i)) ^ 2 +
      ((a - b) / 2) * ∑ i : Fin d, (z (0, i) - z (1, i)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, hM, Fin.isValue,
    ↓reduceIte, zero_ne_one, one_ne_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma posDef_of_sumDiff_quad {d : ℕ} {M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ}
    (hM : M.IsSymm) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hquad : ∀ z : Fin 2 × Fin d → ℝ, z ⬝ᵥ (M *ᵥ z) =
      c₁ * ∑ i : Fin d, (z (0, i) + z (1, i)) ^ 2 +
        c₂ * ∑ i : Fin d, (z (0, i) - z (1, i)) ^ 2) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hM) fun z hz ↦ ?_
  rw [star_trivial, hquad]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, z (0, i₀) ≠ 0 ∨ z (1, i₀) ≠ 0 := by
    by_contra h; push Not at h
    exact hz (funext fun ⟨a, i⟩ ↦ by fin_cases a <;> [exact (h i).1; exact (h i).2])
  have hs1 := mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun i _ ↦ sq_nonneg (z (0, i) + z (1, i))) (Finset.mem_univ i₀)) hc₁.le
  have hs2 := mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun i _ ↦ sq_nonneg (z (0, i) - z (1, i))) (Finset.mem_univ i₀)) hc₂.le
  rcases hi₀ with h0 | h0 <;>
    nlinarith [sq_pos_iff.mpr h0, sq_nonneg (z (0, i₀)), sq_nonneg (z (1, i₀)),
      sq_nonneg (z (0, i₀) + z (1, i₀)), sq_nonneg (z (0, i₀) - z (1, i₀)),
      min_le_left c₁ c₂, min_le_right c₁ c₂, lt_min hc₁ hc₂]

/-- Continuous-time drift `\tilde A = [[-p, p], [p, -p]] ⊗ I_d` from Remark 4.1. -/
def binary1stContDrift (p : ℝ) (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  binaryInteractionBlock (fun _ _ : Fin d → ℝ ↦ p) 0 0
theorem binary1stContDrift_def (p : ℝ) (d : ℕ) :
    binary1stContDrift p d = binaryInteractionBlock (fun _ _ : Fin d → ℝ ↦ p) 0 0 := rfl
@[simp, grind =] lemma binary1stContDrift_apply (p : ℝ) (d : ℕ) (a b : Fin 2) (i j : Fin d) :
    binary1stContDrift p d (a, i) (b, j) = if i = j then (if a = b then -p else p) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [binary1stContDrift]

/-- Symmetry of `binary1stContDrift p d`. -/
theorem isSymm_binary1stContDrift (p : ℝ) (d : ℕ) : (binary1stContDrift p d).IsSymm := by
  ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp [eq_comm]

/-- Exact Kronecker factorization `\tilde A = [[-p, p], [p, -p]] ⊗ₖ 1`. -/
theorem binary1stContDrift_eq_kronecker (p : ℝ) (d : ℕ) :
    binary1stContDrift p d = ![![-p, p], ![p, -p]] ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext ⟨a, i⟩ ⟨b, j⟩; dsimp only [Matrix.kronecker, Matrix.kroneckerMap]
  simp only [Matrix.of_apply, binary1stContDrift_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;> simp [hij]

/-- Discrete-time LQR matrix `A = 1 + Δt • \tilde A` in Remark 4.1. -/
def binary1stDiscA (p Δt : ℝ) (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  1 + Δt • binary1stContDrift p d
/-- Discrete-time control matrix `B = Δt • 1` in Remark 4.1. -/
def binary1stDiscB (Δt : ℝ) (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := Δt • 1
/-- Discrete-time state weight `Q = Δt • 1` in Remark 4.1. -/
def binary1stDiscQ (Δt : ℝ) (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := Δt • 1
/-- Discrete-time control weight `R = (Δt * γ) • 1` in Remark 4.1. -/
def binary1stDiscR (Δt γ : ℝ) (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := (Δt * γ) • 1

/-- Symmetry of `binary1stDiscA p Δt d`. -/
theorem isSymm_binary1stDiscA (p Δt : ℝ) (d : ℕ) : (binary1stDiscA p Δt d).IsSymm :=
  Matrix.isSymm_one.add ((isSymm_binary1stContDrift p d).smul Δt)

/-- Exact equivalence between `binary1stDiscA`, `binary1stDiscB` and `\eqref{binary2disc}`. -/
theorem binary1stDisc_step_pairVec {d : ℕ} (p Δt : ℝ) (v v_star u u_star : Fin d → ℝ) :
    binary1stDiscA p Δt d *ᵥ pairVec v v_star + binary1stDiscB Δt d *ᵥ pairVec u u_star =
      pairVec (fun i ↦ v i + Δt * (p * (v_star i - v i) + u i))
        (fun i ↦ v_star i + Δt * (p * (v i - v_star i) + u_star i)) := by
  simp only [binary1stDiscA, binary1stDiscB, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, binary1stContDrift, binaryInteractionBlock_mulVec_pairVec]
  ext ⟨a, i⟩; rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairVec_zero, pairVec_one] <;> ring

/-- Exact equivalence between `infHorizonQuadStageCost` and `\eqref{binary_ex}`. -/
theorem infHorizonQuadStageCost_binary1st {d : ℕ} (Δt γ : ℝ) (v v_star u u_star : Fin d → ℝ) :
    infHorizonQuadStageCost (binary1stDiscQ Δt d) (binary1stDiscR Δt γ d)
        (pairVec v v_star) (pairVec u u_star) =
      Δt * (∑ i : Fin d, v i ^ 2 + ∑ i : Fin d, v_star i ^ 2 +
        γ * (∑ i : Fin d, u i ^ 2 + ∑ i : Fin d, u_star i ^ 2)) := by
  simp only [infHorizonQuadStageCost_apply, binary1stDiscQ, binary1stDiscR, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul, pairVec_zero, pairVec_one, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Controllability of `(binary1stDiscA p Δt d, binary1stDiscB Δt d)` for every `Δt ≠ 0`. -/
theorem isControllable_binary1stDisc (p : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) (d : ℕ) :
    Matrix.IsControllable (binary1stDiscA p Δt d) (binary1stDiscB Δt d) :=
  isControllable_binaryVelocityMat (fun _ _ : Fin d → ℝ ↦ p) hΔt 0 0

/-- Diagonal entry `π_d` of the closed-form CARE matrix `\eqref{riccati_ex}`. -/
noncomputable def binaryCareDiag (p γ : ℝ) : ℝ :=
  (Real.sqrt γ / 2) * (1 - 2 * Real.sqrt γ * p + Real.sqrt (1 + 4 * γ * p ^ 2))
/-- Off-diagonal entry `π_o = √γ - π_d` of the closed-form CARE matrix `\eqref{riccati_ex}`. -/
noncomputable def binaryCareOffDiag (p γ : ℝ) : ℝ := Real.sqrt γ - binaryCareDiag p γ
/-- Exact closed-form block CARE matrix `Π` in `\eqref{riccati_ex}`. -/
noncomputable def binaryCareSol (p γ : ℝ) (d : ℕ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ :=
  Matrix.of fun (a, i) (b, j) ↦
    if i = j then (if a = b then binaryCareDiag p γ else binaryCareOffDiag p γ) else 0
@[simp, grind =] lemma binaryCareSol_apply (p γ : ℝ) (d : ℕ) (a b : Fin 2) (i j : Fin d) :
    binaryCareSol p γ d (a, i) (b, j) =
      if i = j then (if a = b then binaryCareDiag p γ else binaryCareOffDiag p γ) else 0 := rfl

lemma binaryCareDiag_add_binaryCareOffDiag (p γ : ℝ) :
    binaryCareDiag p γ + binaryCareOffDiag p γ = Real.sqrt γ := by rw [binaryCareOffDiag]; ring
lemma binaryCareDiag_sub_binaryCareOffDiag (p γ : ℝ) :
    binaryCareDiag p γ - binaryCareOffDiag p γ =
      Real.sqrt γ * (Real.sqrt (1 + 4 * γ * p ^ 2) - 2 * Real.sqrt γ * p) := by
  rw [binaryCareOffDiag, binaryCareDiag]; ring
lemma binaryCareDiag_sub_binaryCareOffDiag_pos {γ : ℝ} (hγ : 0 < γ) (p : ℝ) :
    0 < binaryCareDiag p γ - binaryCareOffDiag p γ := by
  rw [binaryCareDiag_sub_binaryCareOffDiag]
  have hlt : (2 * Real.sqrt γ * p) ^ 2 < Real.sqrt (1 + 4 * γ * p ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; nlinarith [Real.sq_sqrt hγ.le]
  exact mul_pos (Real.sqrt_pos.mpr hγ)
    (by linarith [(abs_lt_of_sq_lt_sq' hlt (Real.sqrt_nonneg _)).2])

/-- Symmetry of `binaryCareSol p γ d`. -/
theorem isSymm_binaryCareSol (p γ : ℝ) (d : ℕ) : (binaryCareSol p γ d).IsSymm := by
  ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp [eq_comm]

/-- Exact Kronecker factorization `Π = [[π_d, π_o], [π_o, π_d]] ⊗ₖ 1`. -/
theorem binaryCareSol_eq_kronecker (p γ : ℝ) (d : ℕ) :
    binaryCareSol p γ d = ![![binaryCareDiag p γ, binaryCareOffDiag p γ],
      ![binaryCareOffDiag p γ, binaryCareDiag p γ]] ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext ⟨a, i⟩ ⟨b, j⟩; dsimp only [Matrix.kronecker, Matrix.kroneckerMap]
  simp only [Matrix.of_apply, binaryCareSol_apply, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;> simp [hij]

/-- Commutativity `\tilde A * Π = Π * \tilde A` in Remark 4.1. -/
theorem binary1stContDrift_mul_binaryCareSol_comm (p γ : ℝ) (d : ℕ) :
    binary1stContDrift p d * binaryCareSol p γ d =
      binaryCareSol p γ d * binary1stContDrift p d := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, binary1stContDrift_apply,
    binaryCareSol_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j <;> [subst hij; simp [hij]]
  fin_cases a <;> fin_cases b <;> (norm_num [Fin.ext_iff]; ring)

/-- Exact orthogonal block quadratic form identity for `binaryCareSol p γ d`. -/
theorem dotProduct_binaryCareSol_mulVec_eq (p γ : ℝ) (d : ℕ) (z : Fin 2 × Fin d → ℝ) :
    z ⬝ᵥ (binaryCareSol p γ d *ᵥ z) =
      ((binaryCareDiag p γ + binaryCareOffDiag p γ) / 2) *
        ∑ i : Fin d, (z (0, i) + z (1, i)) ^ 2 +
      ((binaryCareDiag p γ - binaryCareOffDiag p γ) / 2) *
        ∑ i : Fin d, (z (0, i) - z (1, i)) ^ 2 :=
  dotProduct_blockSymm_mulVec_eq (binaryCareSol_apply p γ d) z

/-- **Strict positive definiteness of `binaryCareSol`** for ALL `d : ℕ`, `0 < γ`, and `p : ℝ`. -/
theorem posDef_binaryCareSol {γ : ℝ} (hγ : 0 < γ) (p : ℝ) (d : ℕ) :
    (binaryCareSol p γ d).PosDef := posDef_of_sumDiff_quad (isSymm_binaryCareSol p γ d)
  (binaryCareDiag_add_binaryCareOffDiag p γ ▸ div_pos (Real.sqrt_pos.mpr hγ) two_pos)
  (div_pos (binaryCareDiag_sub_binaryCareOffDiag_pos hγ p) two_pos)
  (dotProduct_binaryCareSol_mulVec_eq p γ d)

/-- **Exact algebraic CARE identity `\eqref{dare_ex}`**:
`2 • (\tilde A * Π) - (1 / γ) • (Π * Π) + 1 = 0` for all `d : ℕ`, `0 < γ`, and `p : ℝ`. -/
theorem binaryCareSol_solve_dare_ex {γ : ℝ} (hγ : 0 < γ) (p : ℝ) (d : ℕ) :
    (2 : ℝ) • (binary1stContDrift p d * binaryCareSol p γ d) -
        (1 / γ) • (binaryCareSol p γ d * binaryCareSol p γ d) + 1 = 0 := by
  set πd := binaryCareDiag p γ; set πo := binaryCareOffDiag p γ
  have hs_sq := Real.sq_sqrt hγ.le
  have h1 : (πd + πo) ^ 2 = γ := by rw [binaryCareDiag_add_binaryCareOffDiag, hs_sq]
  have h2 : 4 * γ * p * (πd - πo) + (πd - πo) ^ 2 = γ := by
    rw [binaryCareDiag_sub_binaryCareOffDiag]
    have ha : 4 * Real.sqrt γ ^ 2 * p * (Real.sqrt γ * (Real.sqrt (1 + 4 * γ * p ^ 2) -
          2 * Real.sqrt γ * p)) + (Real.sqrt γ * (Real.sqrt (1 + 4 * γ * p ^ 2) -
          2 * Real.sqrt γ * p)) ^ 2 = Real.sqrt γ ^ 2 * (Real.sqrt (1 + 4 * γ * p ^ 2) ^ 2 -
          4 * Real.sqrt γ ^ 2 * p ^ 2) := by ring
    rw [hs_sq, Real.sq_sqrt (by positivity)] at ha; linear_combination ha
  have hγne := hγ.ne'
  have hdiag : -2 * p * (πd - πo) - γ⁻¹ * (πd * πd + πo * πo) + 1 = 0 := by field_simp; linarith
  have hoff : 2 * p * (πd - πo) - γ⁻¹ * (πd * πo + πo * πd) = 0 := by field_simp; linarith
  ext ⟨a, i⟩ ⟨b, j⟩; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    binary1stContDrift_apply, binaryCareSol_apply, Matrix.zero_apply, smul_eq_mul, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> by_cases hij : i = j <;> simp [hij,
    show binaryCareDiag p γ = πd from rfl, show binaryCareOffDiag p γ = πo from rfl] <;>
    linarith [hdiag, hoff]

private lemma smul_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = (1 / c) • (1 : Matrix ι ι ℝ) := Matrix.inv_eq_right_inv <| by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_one_div_cancel hc,
    one_smul]

/-- **CARE satisfaction (`Matrix.IsContinuousARE`)** for `binaryCareSol p γ d`. -/
theorem isContinuousARE_binaryCareSol {γ : ℝ} (hγ : 0 < γ) (p : ℝ) (d : ℕ) :
    Matrix.IsContinuousARE (binary1stContDrift p d)
      (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (γ • 1) 1 (binaryCareSol p γ d) := by
  refine ⟨isSymm_binaryCareSol p γ d, ?_⟩
  rw [Matrix.careResidual_def, (isSymm_binary1stContDrift p d).eq, smul_one_inv hγ.ne',
    Matrix.mul_one, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, ← binary1stContDrift_mul_binaryCareSol_comm, ← two_smul ℝ]
  exact binaryCareSol_solve_dare_ex hγ p d

/-- Negated closed-loop matrix `-(careClosedLoop \tilde A 1 (γ • 1) Π)` is positive definite. -/
theorem posDef_neg_careClosedLoop_binaryCareSol {γ : ℝ} (hγ : 0 < γ) (p : ℝ) (d : ℕ) :
    (-(Matrix.careClosedLoop (binary1stContDrift p d)
      (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (γ • 1) (binaryCareSol p γ d))).PosDef := by
  set CL := Matrix.careClosedLoop (binary1stContDrift p d)
    (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (γ • 1) (binaryCareSol p γ d)
  have hCL : -CL = (1 / γ) • binaryCareSol p γ d - binary1stContDrift p d := by
    simp [CL, Matrix.careClosedLoop_def, Matrix.careGain_def, smul_one_inv hγ.ne', neg_sub]
  have hcl (x y : Fin 2) (i j : Fin d) : (-CL) (x, i) (y, j) = if i = j then
      (if x = y then binaryCareDiag p γ / γ + p else binaryCareOffDiag p γ / γ - p) else 0 := by
    rw [hCL]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      binaryCareSol_apply, binary1stContDrift_apply, one_div]
    by_cases hij : i = j <;> [subst hij; simp [hij]]
    by_cases hxy : x = y <;> (simp [hxy]; ring)
  have hs_pos := Real.sqrt_pos.mpr hγ; have hs_sq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  refine posDef_of_sumDiff_quad (hCL ▸ ((isSymm_binaryCareSol p γ d).smul (1 / γ)).sub
    (isSymm_binary1stContDrift p d)) (c₁ := 1 / (2 * Real.sqrt γ))
    (c₂ := Real.sqrt (1 + 4 * γ * p ^ 2) / (2 * Real.sqrt γ)) (by positivity)
    (div_pos (Real.sqrt_pos.mpr (by positivity)) (mul_pos two_pos hs_pos)) fun z ↦ ?_
  rw [dotProduct_blockSymm_mulVec_eq hcl z]; have hγne := hγ.ne'
  rw [show ((binaryCareDiag p γ / γ + p) + (binaryCareOffDiag p γ / γ - p)) / 2 =
      1 / (2 * Real.sqrt γ) by
    field_simp; linear_combination Real.sqrt γ * binaryCareDiag_add_binaryCareOffDiag p γ + hs_sq,
    show ((binaryCareDiag p γ / γ + p) - (binaryCareOffDiag p γ / γ - p)) / 2 =
      Real.sqrt (1 + 4 * γ * p ^ 2) / (2 * Real.sqrt γ) by
    field_simp; rw [show 1 + γ * p ^ 2 * 4 = 1 + 4 * γ * p ^ 2 by ring]
    linear_combination Real.sqrt γ * binaryCareDiag_sub_binaryCareOffDiag p γ +
      (Real.sqrt (1 + 4 * γ * p ^ 2) - 2 * Real.sqrt γ * p) * hs_sq]

/-- Closed-loop Hurwitz stability of `careClosedLoop (binary1stContDrift p d) 1 (γ • 1) Π`. -/
theorem isHurwitzStable_careClosedLoop_binaryCareSol {γ : ℝ} (hγ : 0 < γ) (p : ℝ) (d : ℕ) :
    (Matrix.careClosedLoop (binary1stContDrift p d)
      (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (γ • 1)
      (binaryCareSol p γ d)).IsHurwitzStable :=
  isHurwitzStable_of_neg_posDef (posDef_neg_careClosedLoop_binaryCareSol hγ p d)

/-- **Stabilizing CARE theorem for Remark 4.1**: `binaryCareSol p γ d` is the stabilizing CARE
solution for all `d : ℕ`, `0 < γ`, and `p : ℝ`. -/
theorem isStabilizingCARE_binaryCareSol {γ : ℝ} (hγ : 0 < γ) (p : ℝ) (d : ℕ) :
    Matrix.IsStabilizingCARE (binary1stContDrift p d)
      (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (γ • 1) 1 (binaryCareSol p γ d) :=
  ⟨isContinuousARE_binaryCareSol hγ p d, isHurwitzStable_careClosedLoop_binaryCareSol hγ p d⟩

private lemma binary1st_hessian_inv {γ : ℝ} (hγ : 0 < γ) (p : ℝ) (d : ℕ) {Δt : ℝ}
    (hΔt : 0 < Δt) :
    (Matrix.lqrControlHessian (binary1stDiscB Δt d) (binary1stDiscR Δt γ d)
        (binaryCareSol p γ d))⁻¹ =
      Δt⁻¹ • (γ • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) +
        Δt • binaryCareSol p γ d)⁻¹ := by
  let M := γ • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) + Δt • binaryCareSol p γ d
  have hM := ((Matrix.PosDef.one.smul hγ).add_posSemidef
    ((posDef_binaryCareSol hγ p d).posSemidef.smul hΔt.le)).isUnit
  rw [show Matrix.lqrControlHessian (binary1stDiscB Δt d) (binary1stDiscR Δt γ d)
      (binaryCareSol p γ d) = Δt • M by
    simp [Matrix.lqrControlHessian_def, binary1stDiscB, binary1stDiscR, M, smul_add, smul_smul]]
  exact Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv M
      ((Matrix.isUnit_iff_isUnit_det M).mp hM), smul_smul, mul_inv_cancel₀ hΔt.ne', one_smul]

private lemma tendsto_binary1st_M_inv {γ : ℝ} (hγ : 0 < γ) (p : ℝ) (d : ℕ) :
    Tendsto (fun Δt : ℝ ↦ (γ • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) +
      Δt • binaryCareSol p γ d)⁻¹) (𝓝 0) (𝓝 ((1 / γ) • 1)) := by
  have hdet : (γ • 1 + (0 : ℝ) • binaryCareSol p γ d).det ≠ 0 := by simpa only [zero_smul,
    add_zero] using ((Matrix.PosDef.one (R := ℝ) (n := Fin 2 × Fin d)).smul hγ).det_pos.ne'
  simpa only [zero_smul, add_zero, smul_one_inv hγ.ne'] using
    ((by fun_prop : ContinuousAt (fun Δt : ℝ ↦ γ • 1 + Δt • binaryCareSol p γ d) 0).matrix_inv
      hdet).tendsto

private lemma tendsto_binary1stDiscA (p : ℝ) (d : ℕ) :
    Tendsto (fun Δt : ℝ ↦ binary1stDiscA p Δt d) (𝓝 0) (𝓝 1) := by
  simpa only [binary1stDiscA, zero_smul, add_zero] using
    (by fun_prop : Continuous fun Δt : ℝ ↦ 1 + Δt • binary1stContDrift p d).tendsto 0

/-- **`Δt → 0⁺` convergence of the discrete Riccati residual** (`\eqref{dare}` →
`\eqref{dare_ex}`): `(1 / Δt) • (riccatiStep ... P - P) → 0` as `Δt → 0⁺`. -/
theorem tendsto_riccatiStep_sub_div_dt_binary1st {γ : ℝ} (hγ : 0 < γ) (p : ℝ) (d : ℕ) :
    Tendsto (fun Δt : ℝ ↦ (1 / Δt) • (Matrix.riccatiStep (binary1stDiscA p Δt d)
      (binary1stDiscB Δt d) (binary1stDiscQ Δt d) (binary1stDiscR Δt γ d)
      (binaryCareSol p γ d) - binaryCareSol p γ d)) (𝓝[>] 0) (𝓝 0) := by
  let Atil := binary1stContDrift p d; let P := binaryCareSol p γ d
  let g (Δt : ℝ) := 1 + (Atil * P + P * Atil) + Δt • (Atil * P * Atil) -
    binary1stDiscA p Δt d * P * (γ • 1 + Δt • P)⁻¹ * P * binary1stDiscA p Δt d
  have hlim_g : Tendsto g (𝓝 0) (𝓝 0) := by
    have ht : 1 + (Atil * P + P * Atil) + (0 : ℝ) • (Atil * P * Atil) -
        1 * P * ((1 / γ) • 1) * P * 1 = 0 := by
      rw [zero_smul, add_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, ← binary1stContDrift_mul_binaryCareSol_comm, ← two_smul ℝ]
      have hsol := binaryCareSol_solve_dare_ex hγ p d; dsimp only [Atil, P]
      abel_nf at hsol ⊢; exact hsol
    rw [← ht]; exact ((by fun_prop : Continuous fun Δt : ℝ ↦ 1 + (Atil * P + P * Atil) +
      Δt • (Atil * P * Atil)).tendsto 0).sub (((((tendsto_binary1stDiscA p d).mul
        tendsto_const_nhds).mul (tendsto_binary1st_M_inv hγ p d)).mul
      tendsto_const_nhds).mul (tendsto_binary1stDiscA p d))
  refine (hlim_g.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
  set A := binary1stDiscA p Δt d; have hAt := (isSymm_binary1stDiscA p Δt d).eq
  have hs1 : Aᵀ * P * A = P + Δt • (Atil * P + P * Atil) + (Δt * Δt) • (Atil * P * Atil) := by
    rw [hAt]; simp only [A, Atil, binary1stDiscA, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]; module
  have hs2 : Aᵀ * P * binary1stDiscB Δt d *
      (Matrix.lqrControlHessian (binary1stDiscB Δt d) (binary1stDiscR Δt γ d) P)⁻¹ *
      ((binary1stDiscB Δt d)ᵀ * P * A) = Δt • (A * P * (γ • 1 + Δt • P)⁻¹ * P * A) := by
    rw [hAt, binary1st_hessian_inv hγ p d hΔt, binary1stDiscB, Matrix.transpose_smul,
      Matrix.transpose_one]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, smul_smul, Matrix.mul_assoc]; congr 1; field_simp [hΔt.ne']
  rw [Matrix.riccatiStep_def, hs1, hs2, binary1stDiscQ,
    show Δt • 1 + (P + Δt • (Atil * P + P * Atil) + (Δt * Δt) • (Atil * P * Atil)) -
      Δt • (A * P * (γ • 1 + Δt • P)⁻¹ * P * A) - P = Δt • g Δt by
        simp only [g, A, smul_sub, smul_add, smul_smul]; abel,
    smul_smul, one_div_mul_cancel hΔt.ne', one_smul]

/-- **`Δt → 0⁺` convergence of the discrete LQR gain** (`\eqref{u_dare}` →
`\eqref{eq:control_ex}`): `lqrGain ... P → (1 / γ) • P` as `Δt → 0⁺`. -/
theorem tendsto_lqrGain_binary1st {γ : ℝ} (hγ : 0 < γ) (p : ℝ) (d : ℕ) :
    Tendsto (fun Δt : ℝ ↦ Matrix.lqrGain (binary1stDiscA p Δt d) (binary1stDiscB Δt d)
      (binary1stDiscR Δt γ d) (binaryCareSol p γ d)) (𝓝[>] 0)
      (𝓝 ((1 / γ) • binaryCareSol p γ d)) := by
  let P := binaryCareSol p γ d
  have hlim : Tendsto (fun Δt ↦ (γ • 1 + Δt • P)⁻¹ * P * binary1stDiscA p Δt d) (𝓝 0)
      (𝓝 ((1 / γ) • P)) := by
    simpa only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one] using
      ((tendsto_binary1st_M_inv hγ p d).mul (tendsto_const_nhds (x := P))).mul
        (tendsto_binary1stDiscA p d)
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt (hΔt : 0 < Δt)
  rw [Matrix.lqrGain_def, binary1st_hessian_inv hγ p d hΔt, binary1stDiscB, Matrix.transpose_smul,
    Matrix.transpose_one]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ hΔt.ne', one_smul, P, Matrix.mul_assoc]

/-- Individual limiting optimal feedback law `\tilde u(v, v_*) = -(1/γ)(π_d v + π_o v_*)` from
`\eqref{eq:control_ex}`. -/
noncomputable def binaryCareFeedback (p γ : ℝ) {d : ℕ} (v v_star : Fin d → ℝ) : Fin d → ℝ :=
  -((1 / γ) • (binaryCareDiag p γ • v + binaryCareOffDiag p γ • v_star))
@[simp, grind =] lemma binaryCareFeedback_apply (p γ : ℝ) {d : ℕ} (v v_star : Fin d → ℝ)
    (i : Fin d) : binaryCareFeedback p γ v v_star i =
      -(1 / γ * (binaryCareDiag p γ * v i + binaryCareOffDiag p γ * v_star i)) := by
  simp only [binaryCareFeedback, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]

/-- Symmetry and block evaluation `\eqref{eq:control_ex}` of `-(1/γ) • (P *ᵥ pairVec v v_*)`. -/
theorem binaryCareFeedback_pairVec (p γ : ℝ) {d : ℕ} (v v_star : Fin d → ℝ) :
    -((1 / γ) • (binaryCareSol p γ d *ᵥ pairVec v v_star)) =
      pairVec (binaryCareFeedback p γ v v_star) (binaryCareFeedback p γ v_star v) := by
  ext ⟨a, i⟩
  simp only [Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, binaryCareSol_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, pairVec_zero, pairVec_one, smul_eq_mul]
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
  · simp only [↓reduceIte, zero_ne_one, pairVec_zero, binaryCareFeedback_apply]
  · simp only [↓reduceIte, one_ne_zero, pairVec_one, binaryCareFeedback_apply]; ring

/-- EuclideanSpace wrapper for `binaryCareFeedback` used in the mean-field equation. -/
noncomputable def binaryCareFeedbackEucl (p γ : ℝ) {d : ℕ}
    (v v_star : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (binaryCareFeedback p γ v.ofLp v_star.ofLp)

/-- **Limiting mean-field drift operator `\eqref{eq:FP_ex}`**: combining `meanFieldInteractionOp`
with `meanFieldControlOp` driven by `binaryCareFeedbackEucl`. -/
theorem meanFieldInteractionOp_add_binaryCareControlOp {d : ℕ} (p γ : ℝ) (f : PhaseSpace d → ℝ)
    (x v : EuclideanSpace ℝ (Fin d))
    (hIntP : Integrable (fun z : PhaseSpace d ↦ (p * f z) • (z.2 - v)))
    (hIntU : Integrable (fun z : PhaseSpace d ↦ f z • binaryCareFeedbackEucl p γ v z.2)) :
    meanFieldInteractionOp (fun _ _ ↦ p) f x v +
        meanFieldControlOp (fun _ v' _ v_star' ↦ binaryCareFeedbackEucl p γ v' v_star') f x v =
      ∫ z : PhaseSpace d, f z • (p • (z.2 - v) -
        (1 / γ) • (binaryCareDiag p γ • v + binaryCareOffDiag p γ • z.2)) := by
  rw [meanFieldInteractionOp_apply, meanFieldControlOp_apply, ← integral_add hIntP hIntU]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); dsimp only
  rw [show (p * f z) • (z.2 - v) = f z • (p • (z.2 - v)) by rw [mul_comm, smul_smul],
    show binaryCareFeedbackEucl p γ v z.2 =
      -((1 / γ) • (binaryCareDiag p γ • v + binaryCareOffDiag p γ • z.2)) by ext i; rfl,
    smul_neg, ← sub_eq_add_neg, ← smul_sub]
end Remark41BinaryCARE

/-! ### Section 4.2–4.3: Semilinear DSDRE and Repaired Algorithm 1 -/

section SemilinearDSDRE
variable {n m : Type*} [Fintype n] [Fintype m]

section SemilinearDefs
variable (A_mat : (n → ℝ) → Matrix n n ℝ) (B_mat : (n → ℝ) → Matrix n m ℝ)

/-- Semilinear state rollout `\eqref{semilinear}`: `z(k+1) = A(z(k)) z(k) + B(z(k)) u(k)`. -/
def semilinearRollout (s₀ : n → ℝ) (u : ℕ → m → ℝ) : ℕ → n → ℝ :=
  controlAffineRollout (fun z ↦ A_mat z *ᵥ z) B_mat s₀ u
theorem semilinearRollout_def (s₀ : n → ℝ) (u : ℕ → m → ℝ) : semilinearRollout A_mat B_mat s₀ u =
    controlAffineRollout (fun z ↦ A_mat z *ᵥ z) B_mat s₀ u := rfl
@[simp, grind =] lemma semilinearRollout_zero (s₀ : n → ℝ) (u : ℕ → m → ℝ) :
    semilinearRollout A_mat B_mat s₀ u 0 = s₀ := rfl
@[simp, grind =] lemma semilinearRollout_succ (s₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    semilinearRollout A_mat B_mat s₀ u (k + 1) =
      A_mat (semilinearRollout A_mat B_mat s₀ u k) *ᵥ semilinearRollout A_mat B_mat s₀ u k +
        B_mat (semilinearRollout A_mat B_mat s₀ u k) *ᵥ u k := rfl

section SDREAndAlg1
variable [DecidableEq m] (R : Matrix m m ℝ) (P_fn : (n → ℝ) → Matrix n n ℝ)

/-- State-dependent Riccati feedback gain `K(z)` in `\eqref{u_sdre}`. -/
noncomputable def sdreGain (z : n → ℝ) : Matrix m n ℝ :=
  Matrix.lqrGain (A_mat z) (B_mat z) R (P_fn z)
theorem sdreGain_def :
    sdreGain A_mat B_mat R P_fn = fun z ↦ Matrix.lqrGain (A_mat z) (B_mat z) R (P_fn z) := rfl
@[simp, grind =] lemma sdreGain_apply (z : n → ℝ) :
    sdreGain A_mat B_mat R P_fn z = Matrix.lqrGain (A_mat z) (B_mat z) R (P_fn z) := rfl

/-- State-dependent Riccati feedback control `\tilde u(z) = -K(z) z` in `\eqref{u_sdre}`. -/
noncomputable def sdreFeedback (z : n → ℝ) : m → ℝ := -(sdreGain A_mat B_mat R P_fn z *ᵥ z)
theorem sdreFeedback_def :
    sdreFeedback A_mat B_mat R P_fn = fun z ↦ -(sdreGain A_mat B_mat R P_fn z *ᵥ z) := rfl
@[simp, grind =] lemma sdreFeedback_apply (z : n → ℝ) :
    sdreFeedback A_mat B_mat R P_fn z = -(sdreGain A_mat B_mat R P_fn z *ᵥ z) := rfl

/-- **Repaired Algorithm 1 (`alg1`) one-step update**: `A(s) *ᵥ s + B(s) *ᵥ u(s)`. -/
noncomputable def alg1Step (s : n → ℝ) : n → ℝ :=
  A_mat s *ᵥ s + B_mat s *ᵥ sdreFeedback A_mat B_mat R P_fn s
theorem alg1Step_def : alg1Step A_mat B_mat R P_fn =
    fun s ↦ A_mat s *ᵥ s + B_mat s *ᵥ sdreFeedback A_mat B_mat R P_fn s := rfl

/-- Closed-loop matrix factorization `alg1Step A_mat B_mat R P_fn s = (A(s) - B(s) K(s)) *ᵥ s`. -/
theorem alg1Step_eq_closedLoop (s : n → ℝ) :
    alg1Step A_mat B_mat R P_fn s = (A_mat s - B_mat s * sdreGain A_mat B_mat R P_fn s) *ᵥ s := by
  rw [alg1Step, sdreFeedback_apply, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
    sub_eq_add_neg]

/-- **Repaired Algorithm 1 (`alg1`) trajectory rollout**. -/
noncomputable def alg1Rollout (s₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => s₀ | k + 1 => alg1Step A_mat B_mat R P_fn (alg1Rollout s₀ k)
@[simp, grind =] lemma alg1Rollout_zero (s₀ : n → ℝ) :
    alg1Rollout A_mat B_mat R P_fn s₀ 0 = s₀ := rfl
@[simp, grind =] lemma alg1Rollout_succ (s₀ : n → ℝ) (k : ℕ) :
    alg1Rollout A_mat B_mat R P_fn s₀ (k + 1) =
      alg1Step A_mat B_mat R P_fn (alg1Rollout A_mat B_mat R P_fn s₀ k) := rfl

/-- Identification of `alg1Rollout` with `semilinearRollout` under feedback `sdreFeedback`. -/
theorem alg1Rollout_eq_semilinearRollout (s₀ : n → ℝ) :
    alg1Rollout A_mat B_mat R P_fn s₀ =
      semilinearRollout A_mat B_mat s₀
        (fun k ↦ sdreFeedback A_mat B_mat R P_fn (alg1Rollout A_mat B_mat R P_fn s₀ k)) := by
  funext k; induction k with
  | zero => rfl | succ k ih => rw [alg1Rollout_succ, alg1Step, semilinearRollout_succ, ← ih]

/-- Literal line-610 update `s + Δt • (A(s) *ᵥ s + B(s) *ᵥ u(s))` for errata comparison. -/
noncomputable def alg1LiteralStep (Δt : ℝ) (s : n → ℝ) : n → ℝ :=
  s + Δt • alg1Step A_mat B_mat R P_fn s
theorem alg1LiteralStep_def (Δt : ℝ) :
    alg1LiteralStep A_mat B_mat R P_fn Δt = fun s ↦ s + Δt • alg1Step A_mat B_mat R P_fn s := rfl
end SDREAndAlg1
end SemilinearDefs

/-- Pointwise stabilizing DSDRE predicate on `Ω` (`\eqref{dsdre}`). -/
def IsPointwiseStabilizingDSDRE [DecidableEq n] [DecidableEq m] (Ω : Set (n → ℝ))
    (A_mat : (n → ℝ) → Matrix n n ℝ) (B_mat : (n → ℝ) → Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P_fn : (n → ℝ) → Matrix n n ℝ) : Prop :=
  ∀ z ∈ Ω, Matrix.IsStabilizingDARE (A_mat z) (B_mat z) Q R (P_fn z)
theorem isPointwiseStabilizingDSDRE_def [DecidableEq n] [DecidableEq m] (Ω : Set (n → ℝ))
    (A_mat : (n → ℝ) → Matrix n n ℝ) (B_mat : (n → ℝ) → Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P_fn : (n → ℝ) → Matrix n n ℝ) : IsPointwiseStabilizingDSDRE Ω A_mat
      B_mat Q R P_fn = ∀ z ∈ Ω, Matrix.IsStabilizingDARE (A_mat z) (B_mat z) Q R (P_fn z) := rfl
@[simp, grind =] lemma isPointwiseStabilizingDSDRE_iff [DecidableEq n] [DecidableEq m]
    {Ω : Set (n → ℝ)} {A_mat : (n → ℝ) → Matrix n n ℝ} {B_mat : (n → ℝ) → Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P_fn : (n → ℝ) → Matrix n n ℝ} :
    IsPointwiseStabilizingDSDRE Ω A_mat B_mat Q R P_fn ↔
      ∀ z ∈ Ω, Matrix.IsStabilizingDARE (A_mat z) (B_mat z) Q R (P_fn z) := Iff.rfl

/-- Any scalar multiple `c • 1` (`c ≠ 0`) makes `(A, c • 1)` observable. -/
theorem isObservable_smul_one [DecidableEq n] (A : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) :
    Matrix.IsObservable A (c • (1 : Matrix n n ℝ)) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]; intro x hx
  have h0 := hx 0; rw [pow_zero, Matrix.mul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
  exact (smul_eq_zero.mp h0).resolve_left hc

/-- **Existence and pointwise uniqueness of stabilizing DSDRE solutions** via
`Matrix.existsUnique_isStabilizingDARE`. -/
theorem existsUnique_sdre_of_observable [DecidableEq n] [DecidableEq m] {p : Type*} [Fintype p]
    (Ω : Set (n → ℝ)) (A_mat : (n → ℝ) → Matrix n n ℝ) (B_mat : (n → ℝ) → Matrix n m ℝ)
    (C : Matrix p n ℝ) {R : Matrix m m ℝ} (hR : R.PosDef)
    (hctrl : ∀ z ∈ Ω, Matrix.IsControllable (A_mat z) (B_mat z))
    (hobs : ∀ z ∈ Ω, Matrix.IsObservable (A_mat z) C) :
    (∀ z ∈ Ω, ∃! P : Matrix n n ℝ,
      Matrix.IsStabilizingDARE (A_mat z) (B_mat z) (Cᵀ * C) R P) ∧
      ∃ P_fn : (n → ℝ) → Matrix n n ℝ,
        IsPointwiseStabilizingDSDRE Ω A_mat B_mat (Cᵀ * C) R P_fn ∧ (∀ z ∈ Ω, (P_fn z).PosDef) ∧
          ∀ P_fn', IsPointwiseStabilizingDSDRE Ω A_mat B_mat (Cᵀ * C) R P_fn' →
            ∀ z ∈ Ω, P_fn' z = P_fn z := by
  have hex (z) (hz : z ∈ Ω) := Matrix.existsUnique_isStabilizingDARE hR
    (hctrl z hz).isStabilizable (hobs z hz).isDetectable
  have hstab (z) (hz : z ∈ Ω) := Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR
    (hctrl z hz).isStabilizable (hobs z hz).isDetectable
  exact ⟨hex, fun z ↦ Matrix.loewnerLim (Matrix.riccatiIter (A_mat z) (B_mat z) (Cᵀ * C) R 0),
    hstab, fun z hz ↦ Matrix.posDef_loewnerLim_riccatiIter_of_isObservable hR
      (hctrl z hz).isStabilizable (hobs z hz),
    fun _ h' z hz ↦ (hex z hz).unique (h' z hz) (hstab z hz)⟩

/-- Corollary of `existsUnique_sdre_of_observable` when `Q = c • 1` (`0 < c`). -/
theorem existsUnique_sdre_of_posDef_smul_one [DecidableEq n] [DecidableEq m]
    (Ω : Set (n → ℝ)) (A_mat : (n → ℝ) → Matrix n n ℝ) (B_mat : (n → ℝ) → Matrix n m ℝ)
    {c : ℝ} (hc : 0 < c) {R : Matrix m m ℝ} (hR : R.PosDef)
    (hctrl : ∀ z ∈ Ω, Matrix.IsControllable (A_mat z) (B_mat z)) :
    ∃ P_fn : (n → ℝ) → Matrix n n ℝ,
      IsPointwiseStabilizingDSDRE Ω A_mat B_mat (c • 1) R P_fn ∧ (∀ z ∈ Ω, (P_fn z).PosDef) ∧
        ∀ P_fn', IsPointwiseStabilizingDSDRE Ω A_mat B_mat (c • 1) R P_fn' →
          ∀ z ∈ Ω, P_fn' z = P_fn z := by
  have hQ : (Real.sqrt c • (1 : Matrix n n ℝ))ᵀ * (Real.sqrt c • 1) = c • 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, Real.mul_self_sqrt hc.le]
  obtain ⟨-, P_fn, h1, h2, h3⟩ := existsUnique_sdre_of_observable Ω A_mat B_mat (Real.sqrt c • 1)
    hR hctrl fun z _ ↦ isObservable_smul_one (A_mat z) (Real.sqrt_pos.mpr hc).ne'
  exact ⟨P_fn, hQ ▸ h1, h2, hQ ▸ h3⟩

/-- For a constant stabilizing LQR system, `alg1Rollout` decays to `0`. -/
theorem tendsto_alg1Rollout_linear_zero [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hP : Matrix.IsStabilizingDARE A B Q R P) (s₀ : n → ℝ) :
    Tendsto (alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P) s₀) atTop (𝓝 0) := by
  have hpow (k : ℕ) : alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P) s₀ k =
      ((A - B * Matrix.lqrGain A B R P) ^ k) *ᵥ s₀ := by
    induction k with | zero => simp | succ k ih =>
      simp [ih, alg1Step_eq_closedLoop, Matrix.mulVec_mulVec, ← pow_succ']
  rw [funext hpow]; simpa only [Function.comp_def, Matrix.zero_mulVec] using
    ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M *ᵥ s₀).tendsto 0).comp
      (Matrix.isSchurStable_iff.mp (Matrix.isStabilizingDARE_iff.mp hP).2.2)

/-- Repaired `alg1Step` preserves `1` whereas `alg1LiteralStep` scales by `1 + Δt`. -/
theorem alg1Step_vs_literal_zero_plant [DecidableEq n] [DecidableEq m] (Δt : ℝ) (R : Matrix m m ℝ)
    (P_fn : (n → ℝ) → Matrix n n ℝ) (s : n → ℝ) :
    alg1Step (fun _ ↦ (1 : Matrix n n ℝ)) (fun _ ↦ (0 : Matrix n m ℝ)) R P_fn s = s ∧
      alg1LiteralStep (fun _ ↦ (1 : Matrix n n ℝ)) (fun _ ↦ (0 : Matrix n m ℝ)) R P_fn Δt s =
        (1 + Δt) • s :=
  ⟨by simp [alg1Step], by simp [alg1LiteralStep, alg1Step, add_smul]⟩
end SemilinearDSDRE

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- **Remark 4.1 non-vacuity witness** at `d = 2`, `γ = 1`, `p = 1 / 2`. -/
theorem witness_remark41_binaryCare :
    binaryCareDiag (1 / 2) 1 = Real.sqrt 2 / 2 ∧
      binaryCareOffDiag (1 / 2) 1 = 1 - Real.sqrt 2 / 2 ∧
      binaryCareSol (1 / 2) 1 2 ≠ 0 ∧ (binaryCareSol (1 / 2) 1 2).PosDef ∧
      Matrix.IsContinuousARE (binary1stContDrift (1 / 2) 2)
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 1 1 (binaryCareSol (1 / 2) 1 2) ∧
      Matrix.IsStabilizingCARE (binary1stContDrift (1 / 2) 2)
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) 1 1 (binaryCareSol (1 / 2) 1 2) ∧
      Tendsto (fun Δt : ℝ ↦ (1 / Δt) • (Matrix.riccatiStep (binary1stDiscA (1 / 2) Δt 2)
        (binary1stDiscB Δt 2) (binary1stDiscQ Δt 2) (binary1stDiscR Δt 1 2)
        (binaryCareSol (1 / 2) 1 2) - binaryCareSol (1 / 2) 1 2)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun Δt : ℝ ↦ Matrix.lqrGain (binary1stDiscA (1 / 2) Δt 2) (binary1stDiscB Δt 2)
        (binary1stDiscR Δt 1 2) (binaryCareSol (1 / 2) 1 2))
        (𝓝[>] 0) (𝓝 (binaryCareSol (1 / 2) 1 2)) := by
  have hd : binaryCareDiag (1 / 2) 1 = Real.sqrt 2 / 2 := by
    rw [binaryCareDiag, Real.sqrt_one]; norm_num; ring
  exact ⟨hd, by rw [binaryCareOffDiag, Real.sqrt_one, hd], fun h0 ↦ by
      have h00 := congrFun (congrFun h0 (0, 0)) (0, 0)
      simp only [binaryCareSol_apply, ↓reduceIte, Matrix.zero_apply, hd] at h00
      linarith [Real.sqrt_pos.mpr two_pos],
    posDef_binaryCareSol one_pos (1 / 2) 2,
    by simpa only [one_smul] using isContinuousARE_binaryCareSol one_pos (1 / 2) 2,
    by simpa only [one_smul] using isStabilizingCARE_binaryCareSol one_pos (1 / 2) 2,
    tendsto_riccatiStep_sub_div_dt_binary1st one_pos (1 / 2) 2,
    by simpa only [div_one, one_smul] using tendsto_lqrGain_binary1st one_pos (1 / 2) 2⟩

/-- **DSDRE & Algorithm 1 witness** on the `4d` Cucker–Smale second-order binary system. -/
theorem witness_binaryFull_dsdre_alg1 :
    let A_mat : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ) → _ := fun z ↦
      binaryFullStateMat (cuckerSmaleKernel (d := 2)) (1 / 10)
        (fun i ↦ z (Sum.inl (0, i))) (fun i ↦ z (Sum.inl (1, i)))
    let B_mat : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ) → _ := fun _ ↦
      binaryFullControlMat (1 / 10)
    let R : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 / 100 : ℝ) • 1
    let z₀ := Sum.elim (pairVec witnessPosA witnessPosB) (pairVec (fun _ ↦ 1) (fun _ ↦ -1))
    ∃ P_fn, IsPointwiseStabilizingDSDRE Set.univ A_mat B_mat 1 R P_fn ∧
      (∀ z, (P_fn z).PosDef) ∧ z₀ ≠ 0 ∧
      alg1Rollout A_mat B_mat R P_fn z₀ 1 = alg1Step A_mat B_mat R P_fn z₀ ∧
      alg1Rollout A_mat B_mat R P_fn z₀ 1 ≠ 0 := by
  intro A_mat B_mat R z₀
  obtain ⟨P_fn, hdsdre, hpd, -⟩ := existsUnique_sdre_of_posDef_smul_one (c := (1 : ℝ)) Set.univ
    A_mat B_mat one_pos (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 100))
    (fun z _ ↦ isControllable_binaryFullStateMat (cuckerSmaleKernel (d := 2)) (by norm_num) _ _)
  have hwa : witnessPosA 0 = 1 := by change ((0 : Fin 2) : ℝ) + 1 = 1; norm_num
  refine ⟨P_fn, by simpa only [one_smul] using hdsdre, fun z ↦ hpd z (Set.mem_univ z),
    fun h0 ↦ by have hc := congrFun h0 (Sum.inl (0, 0)); simp [z₀, hwa] at hc, rfl, fun h0 ↦ ?_⟩
  have hc := congrFun h0 (Sum.inl (0, 0)); dsimp only [A_mat, B_mat] at hc
  rw [alg1Rollout_succ, alg1Rollout_zero, alg1Step, binaryFullStateMat_eq_fromBlocks,
    binaryFullControlMat_eq_fromRows, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec] at hc
  simp [z₀, hwa, Matrix.smul_mulVec] at hc; norm_num at hc
end Witnesses

end Papers.arxiv_2404_02825
