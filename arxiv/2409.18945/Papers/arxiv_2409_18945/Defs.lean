module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Wu Fung, Levon Nurbekyan, "Mean-Field
   Control Barrier Functions: A Framework for Real-Time Swarm Control", arXiv:2409.18945 (v1),
   https://arxiv.org/abs/2409.18945. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.PDE.ContinuityTransport

/-!
# Mean-Field Control Barrier Functions: Core Definitions

Core definitions for Samy Wu Fung and Levon Nurbekyan, *Mean-Field Control Barrier Functions: A
Framework for Real-Time Swarm Control* (`arXiv:2409.18945v1`), formulated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2409_18945.IsBarrierComparisonFn` and
  `Papers.arxiv_2409_18945.IsContinuousBarrierComparisonFn`: extended class-$\mathcal{K}$
  comparison functions $\alpha : \mathbb{R} \to \mathbb{R}$ (`StrictMono α ∧ α 0 = 0`).
- `Papers.arxiv_2409_18945.IsTrajSolution`,
  `Papers.arxiv_2409_18945.controlAffineDynamics`,
  `Papers.arxiv_2409_18945.IsFeedbackPolicy`: deterministic control systems, control-affine
  systems, and feedback policies.
- `Papers.arxiv_2409_18945.singleAgentCbfSet`,
  `Papers.arxiv_2409_18945.pairwiseAvoidanceBarrier`,
  `Papers.arxiv_2409_18945.multiAgentCbfSet`: single-agent and concatenated multi-agent control
  barrier safe control sets.
- `Papers.arxiv_2409_18945.HasWeakContinuityPairing` and
  `Papers.arxiv_2409_18945.HasDensityContinuityPairing`: weak pairing identities along
  measure-valued (`MeasureTheory.Measure`) and smooth density
  (`TauCeti.PDE.IsClassicalContinuityEquation`) continuity equations.
- `Papers.arxiv_2409_18945.mfCbfSafePolicySet`,
  `Papers.arxiv_2409_18945.mfCbfDensitySafePolicySet`,
  `Papers.arxiv_2409_18945.admissibleMfCbfPolicySet`,
  `Papers.arxiv_2409_18945.IsMfCbfOptimalPolicy`: mean-field control barrier safe policy sets
  $\mathcal{K}_{\mathrm{CBF}}(s, \rho)$ and the $L^2(\rho)$ minimum-norm MF-CBF optimal
  control problem.

## Source correspondence

- `main_v1.tex:115-123` (`eq: dynamics_single_agent`, `eq: affine_controller`):
  `IsTrajSolution`, `controlAffineDynamics`.
- `main_v1.tex:143-145` (`eq:oc_feedbackform`): `IsFeedbackPolicy`.
- `main_v1.tex:181-197` (`eq:cbf_condition`, `eq: general_CBF`): `singleAgentCbfSet`.
- `main_v1.tex:204-244` (`eq: dynamics_multiple_agent`, `eq: general_CBF_swarm`):
  `pairwiseAvoidanceBarrier`, `multiAgentCbfSet`.
- `main_v1.tex:266-271` (`eq:cont_eq`): `HasWeakContinuityPairing`, `HasDensityContinuityPairing`.
- `main_v1.tex:323-325`: `IsBarrierComparisonFn`, `IsContinuousBarrierComparisonFn`.
- `main_v1.tex:345-351` (`eq:K_CBF_gen`): `mfCbfSafePolicySet`, `mfCbfDensitySafePolicySet`.
- `main_v1.tex:388-393` (`eq: MF_CBF`): `admissibleMfCbfPolicySet`, `mfCbfTrackingCost`,
  `IsMfCbfOptimalPolicy`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2409_18945

/-! ### Extended Class-$\mathcal{K}$ Barrier Comparison Functions -/

section ComparisonFn

/-- A function `α : ℝ → ℝ` is a barrier comparison function if it is strictly increasing and
vanishes at `0`. -/
def IsBarrierComparisonFn (α : ℝ → ℝ) : Prop :=
  StrictMono α ∧ α 0 = 0

/-- Definitional equality unfolding `IsBarrierComparisonFn`. -/
theorem isBarrierComparisonFn_def (α : ℝ → ℝ) :
    IsBarrierComparisonFn α = (StrictMono α ∧ α 0 = 0) := rfl

/-- Characterization of `IsBarrierComparisonFn`. -/
@[simp, grind =]
theorem isBarrierComparisonFn_iff {α : ℝ → ℝ} :
    IsBarrierComparisonFn α ↔ StrictMono α ∧ α 0 = 0 := Iff.rfl

/-- A continuous barrier comparison function `α ∈ C(ℝ)` with `StrictMono α` and `α 0 = 0`. -/
def IsContinuousBarrierComparisonFn (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ StrictMono α ∧ α 0 = 0

/-- Definitional equality unfolding `IsContinuousBarrierComparisonFn`. -/
theorem isContinuousBarrierComparisonFn_def (α : ℝ → ℝ) :
    IsContinuousBarrierComparisonFn α = (Continuous α ∧ StrictMono α ∧ α 0 = 0) := rfl

/-- Characterization of `IsContinuousBarrierComparisonFn`. -/
@[simp, grind =]
theorem isContinuousBarrierComparisonFn_iff {α : ℝ → ℝ} :
    IsContinuousBarrierComparisonFn α ↔ Continuous α ∧ StrictMono α ∧ α 0 = 0 := Iff.rfl

/-- Every continuous barrier comparison function is a barrier comparison function. -/
theorem IsContinuousBarrierComparisonFn.toIsBarrierComparisonFn {α : ℝ → ℝ}
    (hα : IsContinuousBarrierComparisonFn α) : IsBarrierComparisonFn α :=
  ⟨hα.2.1, hα.2.2⟩

/-- For `r < 0`, a barrier comparison function satisfies `0 < -α r`. -/
theorem IsBarrierComparisonFn.neg_pos_of_neg {α : ℝ → ℝ} (hα : IsBarrierComparisonFn α)
    {r : ℝ} (hr : r < 0) : 0 < -α r := by
  have hlt : α r < α 0 := hα.1 hr
  rw [hα.2] at hlt
  linarith

/-- For `0 ≤ r`, a barrier comparison function satisfies `-α r ≤ 0`. -/
theorem IsBarrierComparisonFn.neg_nonpos_of_nonneg {α : ℝ → ℝ} (hα : IsBarrierComparisonFn α)
    {r : ℝ} (hr : 0 ≤ r) : -α r ≤ 0 := by
  have hle : α 0 ≤ α r := hα.1.monotone hr
  rw [hα.2] at hle
  linarith

/-- The identity map `id : ℝ → ℝ` is a continuous barrier comparison function. -/
theorem isContinuousBarrierComparisonFn_id : IsContinuousBarrierComparisonFn (id : ℝ → ℝ) :=
  ⟨continuous_id, strictMono_id, rfl⟩

/-- The identity map `id : ℝ → ℝ` is a barrier comparison function. -/
theorem isBarrierComparisonFn_id : IsBarrierComparisonFn (id : ℝ → ℝ) :=
  isContinuousBarrierComparisonFn_id.toIsBarrierComparisonFn

/-- Positive linear scaling `r ↦ c * r` (`0 < c`) is a continuous barrier comparison function. -/
theorem isContinuousBarrierComparisonFn_mul {c : ℝ} (hc : 0 < c) :
    IsContinuousBarrierComparisonFn (fun r ↦ c * r) :=
  ⟨continuous_const.mul continuous_id, fun _ _ hab ↦ mul_lt_mul_of_pos_left hab hc, mul_zero c⟩

end ComparisonFn

/-! ### Single-Agent, Control-Affine, and Multi-Agent Control Systems -/

section ControlSystems

variable {E F : Type*}

/-- A trajectory `z : ℝ → E` solves the control system `∂_s z(s) = f(s, z(s), u(s))` on `I`. -/
def IsTrajSolution [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → F → E) (z : ℝ → E) (u : ℝ → F) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, HasDerivAt z (f s (z s) (u s)) s

/-- Definitional equality unfolding `IsTrajSolution`. -/
theorem isTrajSolution_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → F → E) (z : ℝ → E) (u : ℝ → F) (I : Set ℝ) :
    IsTrajSolution f z u I = (∀ s ∈ I, HasDerivAt z (f s (z s) (u s)) s) := rfl

/-- Characterization of `IsTrajSolution`. -/
@[simp, grind =]
theorem isTrajSolution_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → F → E} {z : ℝ → E} {u : ℝ → F} {I : Set ℝ} :
    IsTrajSolution f z u I ↔ ∀ s ∈ I, HasDerivAt z (f s (z s) (u s)) s := Iff.rfl

/-- Control-affine dynamics `f(s, z, u) = A(s, z) + B(s, z) u`. -/
def controlAffineDynamics [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (A : ℝ → E → E) (B : ℝ → E → (F →ₗ[ℝ] E)) (s : ℝ) (z : E) (u : F) : E :=
  A s z + B s z u

/-- Definitional equality unfolding `controlAffineDynamics`. -/
theorem controlAffineDynamics_def [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (A : ℝ → E → E) (B : ℝ → E → (F →ₗ[ℝ] E)) (s : ℝ) (z : E) (u : F) :
    controlAffineDynamics A B s z u = A s z + B s z u := rfl

/-- Evaluation lemma for `controlAffineDynamics`. -/
@[simp, grind =]
theorem controlAffineDynamics_apply [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (A : ℝ → E → E) (B : ℝ → E → (F →ₗ[ℝ] E)) (s : ℝ) (z : E) (u : F) :
    controlAffineDynamics A B s z u = A s z + B s z u := rfl

/-- A control signal `u : ℝ → F` has feedback policy form `u(s) = q(s, z(s))`. -/
def IsFeedbackPolicy (u : ℝ → F) (q : ℝ → E → F) (z : ℝ → E) : Prop :=
  ∀ s, u s = q s (z s)

/-- Definitional equality unfolding `IsFeedbackPolicy`. -/
theorem isFeedbackPolicy_def (u : ℝ → F) (q : ℝ → E → F) (z : ℝ → E) :
    IsFeedbackPolicy u q z = (∀ s, u s = q s (z s)) := rfl

/-- Characterization of `IsFeedbackPolicy`. -/
@[simp, grind =]
theorem isFeedbackPolicy_iff {u : ℝ → F} {q : ℝ → E → F} {z : ℝ → E} :
    IsFeedbackPolicy u q z ↔ ∀ s, u s = q s (z s) := Iff.rfl

/-- Single-agent Control Barrier Function safe control set at time `s` and state `z`:
`{u ∈ U | Dh(z)(f(s, z, u)) ≥ -α(h(z))}`. -/
noncomputable def singleAgentCbfSet [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (f : ℝ → E → F → E) (α : ℝ → ℝ) (U : Set F) (s : ℝ) (z : E) : Set F :=
  {u ∈ U | -α (h z) ≤ fderiv ℝ h z (f s z u)}

/-- Definitional equality unfolding `singleAgentCbfSet`. -/
theorem singleAgentCbfSet_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (f : ℝ → E → F → E) (α : ℝ → ℝ) (U : Set F) (s : ℝ) (z : E) :
    singleAgentCbfSet h f α U s z = {u ∈ U | -α (h z) ≤ fderiv ℝ h z (f s z u)} := rfl

/-- Membership characterization for `singleAgentCbfSet`. -/
@[simp, grind =]
theorem mem_singleAgentCbfSet_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {f : ℝ → E → F → E} {α : ℝ → ℝ} {U : Set F} {s : ℝ} {z : E} {u : F} :
    u ∈ singleAgentCbfSet h f α U s z ↔ u ∈ U ∧ -α (h z) ≤ fderiv ℝ h z (f s z u) := Iff.rfl

/-- Bridge between superlevel-set `singleAgentCbfSet` (with linear rate `c`) and sublevel-set
`ODE.cbfInputSet` for negated barrier `g = -h`. -/
theorem singleAgentCbfSet_eq_ode_cbfInputSet_neg [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ιCtrl : Type*} [Fintype ιCtrl] (F₀ : E → E) (B : ιCtrl → E → E)
    (h : E → ℝ) (c : ℝ) (U : Set (ιCtrl → ℝ)) (s : ℝ) (z : E) :
    singleAgentCbfSet h (fun _ x u ↦ ODE.controlAffineField F₀ B u x) (fun r ↦ c * r) U s z =
      ODE.cbfInputSet F₀ B (fun (_ : Unit) x ↦ -h x) (fun (_ : Empty) _ ↦ 0) c U z := by
  ext u
  simp only [mem_singleAgentCbfSet_iff, ODE.mem_cbfInputSet_iff, fderiv_fun_neg,
    FunLike.coe_neg, Pi.neg_apply, IsEmpty.forall_iff, and_true, forall_const]
  constructor
  · rintro ⟨huU, hle⟩
    exact ⟨huU, by linarith⟩
  · rintro ⟨huU, hle⟩
    exact ⟨huU, by linarith⟩

/-- Pairwise collision avoidance barrier `h_{ij}(z_i, z_j) = ‖z_i - z_j‖^2 - ε_safe^2`. -/
def pairwiseAvoidanceBarrier [NormedAddCommGroup E] (εSafe : ℝ) (z₁ z₂ : E) : ℝ :=
  ‖z₁ - z₂‖ ^ 2 - εSafe ^ 2

/-- Definitional equality unfolding `pairwiseAvoidanceBarrier`. -/
theorem pairwiseAvoidanceBarrier_def [NormedAddCommGroup E] (εSafe : ℝ) (z₁ z₂ : E) :
    pairwiseAvoidanceBarrier εSafe z₁ z₂ = ‖z₁ - z₂‖ ^ 2 - εSafe ^ 2 := rfl

/-- Evaluation lemma for `pairwiseAvoidanceBarrier`. -/
@[simp, grind =]
theorem pairwiseAvoidanceBarrier_apply [NormedAddCommGroup E] (εSafe : ℝ) (z₁ z₂ : E) :
    pairwiseAvoidanceBarrier εSafe z₁ z₂ = ‖z₁ - z₂‖ ^ 2 - εSafe ^ 2 := rfl

/-- Nonnegativity of `pairwiseAvoidanceBarrier εSafe z₁ z₂` is equivalent to
`εSafe ^ 2 ≤ ‖z₁ - z₂‖ ^ 2`. -/
theorem pairwiseAvoidanceBarrier_nonneg_iff [NormedAddCommGroup E] {εSafe : ℝ} {z₁ z₂ : E} :
    0 ≤ pairwiseAvoidanceBarrier εSafe z₁ z₂ ↔ εSafe ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
  simp [pairwiseAvoidanceBarrier_apply]

/-- Concatenated multi-agent CBF safe control set enforcing individual barriers `hIndiv i`
for all `1 ≤ i ≤ n` and pairwise barriers `hPair i j` for all `i ≠ j`. -/
noncomputable def multiAgentCbfSet [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (hIndiv : Fin n → E → ℝ) (hPair : Fin n → Fin n → E → E → ℝ)
    (f : Fin n → E → F → E) (α : ℝ → ℝ) (U : Set F) (z : Fin n → E) : Set (Fin n → F) :=
  {u | (∀ i, u i ∈ U) ∧
    (∀ i, -α (hIndiv i (z i)) ≤ fderiv ℝ (hIndiv i) (z i) (f i (z i) (u i))) ∧
    (∀ i j, i ≠ j →
      -α (hPair i j (z i) (z j)) ≤
        fderiv ℝ (fun y ↦ hPair i j y (z j)) (z i) (f i (z i) (u i)) +
        fderiv ℝ (fun y ↦ hPair i j (z i) y) (z j) (f j (z j) (u j)))}

/-- Definitional equality unfolding `multiAgentCbfSet`. -/
theorem multiAgentCbfSet_def [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (hIndiv : Fin n → E → ℝ) (hPair : Fin n → Fin n → E → E → ℝ)
    (f : Fin n → E → F → E) (α : ℝ → ℝ) (U : Set F) (z : Fin n → E) :
    multiAgentCbfSet hIndiv hPair f α U z =
      {u | (∀ i, u i ∈ U) ∧
        (∀ i, -α (hIndiv i (z i)) ≤ fderiv ℝ (hIndiv i) (z i) (f i (z i) (u i))) ∧
        (∀ i j, i ≠ j →
          -α (hPair i j (z i) (z j)) ≤
            fderiv ℝ (fun y ↦ hPair i j y (z j)) (z i) (f i (z i) (u i)) +
            fderiv ℝ (fun y ↦ hPair i j (z i) y) (z j) (f j (z j) (u j)))} := rfl

/-- Membership characterization for `multiAgentCbfSet`. -/
@[simp, grind =]
theorem mem_multiAgentCbfSet_iff [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {hIndiv : Fin n → E → ℝ} {hPair : Fin n → Fin n → E → E → ℝ}
    {f : Fin n → E → F → E} {α : ℝ → ℝ} {U : Set F} {z : Fin n → E} {u : Fin n → F} :
    u ∈ multiAgentCbfSet hIndiv hPair f α U z ↔
      (∀ i, u i ∈ U) ∧
      (∀ i, -α (hIndiv i (z i)) ≤ fderiv ℝ (hIndiv i) (z i) (f i (z i) (u i))) ∧
      (∀ i j, i ≠ j →
        -α (hPair i j (z i) (z j)) ≤
          fderiv ℝ (fun y ↦ hPair i j y (z j)) (z i) (f i (z i) (u i)) +
          fderiv ℝ (fun y ↦ hPair i j (z i) y) (z j) (f j (z j) (u j))) := Iff.rfl

end ControlSystems

/-! ### Continuity Equation Pairings and MF-CBF Safe Policy Sets -/

section MeanFieldCBF

/-- Weak pairing derivative along a measure-valued trajectory `ρ : ℝ → Measure E` driven by
policy `q : ℝ → E → F` and dynamics `f`:
`(d/ds) ∫ φ(x) dρ(s)(x) = ∫ Dφ(x)(f(s, x, q(s, x))) dρ(s)(x)`. -/
def HasWeakContinuityPairing {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (ρ : ℝ → Measure E) (f : ℝ → E → F → E)
    (q : ℝ → E → F) (I : Set ℝ) (φ : E → ℝ) : Prop :=
  ∀ s ∈ I, HasDerivAt (fun t ↦ ∫ x, φ x ∂(ρ t))
    (∫ x, fderiv ℝ φ x (f s x (q s x)) ∂(ρ s)) s

/-- Definitional equality unfolding `HasWeakContinuityPairing`. -/
theorem hasWeakContinuityPairing_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (ρ : ℝ → Measure E) (f : ℝ → E → F → E)
    (q : ℝ → E → F) (I : Set ℝ) (φ : E → ℝ) :
    HasWeakContinuityPairing ρ f q I φ =
      (∀ s ∈ I, HasDerivAt (fun t ↦ ∫ x, φ x ∂(ρ t))
        (∫ x, fderiv ℝ φ x (f s x (q s x)) ∂(ρ s)) s) := rfl

/-- Characterization of `HasWeakContinuityPairing`. -/
@[simp, grind =]
theorem hasWeakContinuityPairing_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {ρ : ℝ → Measure E} {f : ℝ → E → F → E}
    {q : ℝ → E → F} {I : Set ℝ} {φ : E → ℝ} :
    HasWeakContinuityPairing ρ f q I φ ↔
      ∀ s ∈ I, HasDerivAt (fun t ↦ ∫ x, φ x ∂(ρ t))
        (∫ x, fderiv ℝ φ x (f s x (q s x)) ∂(ρ s)) s := Iff.rfl

/-- Density pairing derivative on `EuclideanSpace ℝ (Fin d)` along `ρ : ℝ → E → ℝ`:
`(d/ds) ∫ φ(x) ρ(s, x) dx = ∫ ⟪∇φ(x), f(s, x, q(s, x))⟫ ρ(s, x) dx`. -/
def HasDensityContinuityPairing {d : ℕ} {F : Type*}
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d))
    (q : ℝ → EuclideanSpace ℝ (Fin d) → F) (I : Set ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ s ∈ I, HasDerivAt (fun t ↦ ∫ x, φ x * ρ t x)
    (∫ x, ⟪PaperLib.Analysis.PDE.spatialGrad φ x, f s x (q s x)⟫_ℝ * ρ s x) s

/-- Definitional equality unfolding `HasDensityContinuityPairing`. -/
theorem hasDensityContinuityPairing_def {d : ℕ} {F : Type*}
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d))
    (q : ℝ → EuclideanSpace ℝ (Fin d) → F) (I : Set ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasDensityContinuityPairing ρ f q I φ =
      (∀ s ∈ I, HasDerivAt (fun t ↦ ∫ x, φ x * ρ t x)
        (∫ x, ⟪PaperLib.Analysis.PDE.spatialGrad φ x, f s x (q s x)⟫_ℝ * ρ s x) s) := rfl

/-- Characterization of `HasDensityContinuityPairing`. -/
@[simp, grind =]
theorem hasDensityContinuityPairing_iff {d : ℕ} {F : Type*}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d)}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → F} {I : Set ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasDensityContinuityPairing ρ f q I φ ↔
      ∀ s ∈ I, HasDerivAt (fun t ↦ ∫ x, φ x * ρ t x)
        (∫ x, ⟪PaperLib.Analysis.PDE.spatialGrad φ x, f s x (q s x)⟫_ℝ * ρ s x) s := Iff.rfl

/-- Mean-Field Control Barrier Function (MF-CBF) safe policy set `𝒦_CBF(s, ρ)` for
measure-valued states `ρ : Measure E`:
`{q : E → F | ∫ x, D_x δ_ρ H(s, ρ)(x) (f(s, x, q(x))) dρ(x) ≥ -∂_s H(s, ρ) - α(H(s, ρ))}`. -/
noncomputable def mfCbfSafePolicySet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    (partialTimeH : ℝ → Measure E → ℝ)
    (gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ))
    (H : ℝ → Measure E → ℝ)
    (f : ℝ → E → F → E) (α : ℝ → ℝ)
    (s : ℝ) (ρ : Measure E) : Set (E → F) :=
  {q | -partialTimeH s ρ - α (H s ρ) ≤ ∫ x, gradVarH s ρ x (f s x (q x)) ∂ρ}

/-- Definitional equality unfolding `mfCbfSafePolicySet`. -/
theorem mfCbfSafePolicySet_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    (partialTimeH : ℝ → Measure E → ℝ)
    (gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ))
    (H : ℝ → Measure E → ℝ)
    (f : ℝ → E → F → E) (α : ℝ → ℝ)
    (s : ℝ) (ρ : Measure E) :
    mfCbfSafePolicySet partialTimeH gradVarH H f α s ρ =
      {q | -partialTimeH s ρ - α (H s ρ) ≤ ∫ x, gradVarH s ρ x (f s x (q x)) ∂ρ} := rfl

/-- Membership characterization for `mfCbfSafePolicySet`. -/
@[simp, grind =]
theorem mem_mfCbfSafePolicySet_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    {partialTimeH : ℝ → Measure E → ℝ}
    {gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ)}
    {H : ℝ → Measure E → ℝ}
    {f : ℝ → E → F → E} {α : ℝ → ℝ}
    {s : ℝ} {ρ : Measure E} {q : E → F} :
    q ∈ mfCbfSafePolicySet partialTimeH gradVarH H f α s ρ ↔
      -partialTimeH s ρ - α (H s ρ) ≤ ∫ x, gradVarH s ρ x (f s x (q x)) ∂ρ := Iff.rfl

/-- MF-CBF safe policy set `𝒦_CBF(s, ρ)` on `EuclideanSpace ℝ (Fin d)` for density `ρ`:
`{q | ∫ ⟪∇ δ_ρ H(s, ρ)(x), f(s, x, q(x))⟫ ρ(x) dx ≥ -∂_s H(s, ρ) - α(H(s, ρ))}`. -/
noncomputable def mfCbfDensitySafePolicySet {d : ℕ} {F : Type*}
    (partialTimeH : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (gradVarH : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d))
    (α : ℝ → ℝ)
    (s : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → F) :=
  {q | -partialTimeH s ρ - α (H s ρ) ≤
    ∫ x, ⟪gradVarH s ρ x, f s x (q x)⟫_ℝ * ρ x}

/-- Definitional equality unfolding `mfCbfDensitySafePolicySet`. -/
theorem mfCbfDensitySafePolicySet_def {d : ℕ} {F : Type*}
    (partialTimeH : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (gradVarH : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d))
    (α : ℝ → ℝ)
    (s : ℝ) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    mfCbfDensitySafePolicySet partialTimeH gradVarH H f α s ρ =
      {q | -partialTimeH s ρ - α (H s ρ) ≤
        ∫ x, ⟪gradVarH s ρ x, f s x (q x)⟫_ℝ * ρ x} := rfl

/-- Membership characterization for `mfCbfDensitySafePolicySet`. -/
@[simp, grind =]
theorem mem_mfCbfDensitySafePolicySet_iff {d : ℕ} {F : Type*}
    {partialTimeH : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {gradVarH : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → ℝ}
    {s : ℝ} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → F} :
    q ∈ mfCbfDensitySafePolicySet partialTimeH gradVarH H f α s ρ ↔
      -partialTimeH s ρ - α (H s ρ) ≤
        ∫ x, ⟪gradVarH s ρ x, f s x (q x)⟫_ℝ * ρ x := Iff.rfl

/-- Admissible MF-CBF safe policy set `{q ∈ 𝒦_CBF(s, ρ) | ∀ x, q x ∈ U}`. -/
noncomputable def admissibleMfCbfPolicySet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    (partialTimeH : ℝ → Measure E → ℝ)
    (gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ))
    (H : ℝ → Measure E → ℝ)
    (f : ℝ → E → F → E) (α : ℝ → ℝ) (U : Set F)
    (s : ℝ) (ρ : Measure E) : Set (E → F) :=
  {q ∈ mfCbfSafePolicySet partialTimeH gradVarH H f α s ρ | ∀ x, q x ∈ U}

/-- Definitional equality unfolding `admissibleMfCbfPolicySet`. -/
theorem admissibleMfCbfPolicySet_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    (partialTimeH : ℝ → Measure E → ℝ)
    (gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ))
    (H : ℝ → Measure E → ℝ)
    (f : ℝ → E → F → E) (α : ℝ → ℝ) (U : Set F)
    (s : ℝ) (ρ : Measure E) :
    admissibleMfCbfPolicySet partialTimeH gradVarH H f α U s ρ =
      {q ∈ mfCbfSafePolicySet partialTimeH gradVarH H f α s ρ | ∀ x, q x ∈ U} := rfl

/-- Membership characterization for `admissibleMfCbfPolicySet`. -/
@[simp, grind =]
theorem mem_admissibleMfCbfPolicySet_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    {partialTimeH : ℝ → Measure E → ℝ}
    {gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ)}
    {H : ℝ → Measure E → ℝ}
    {f : ℝ → E → F → E} {α : ℝ → ℝ} {U : Set F}
    {s : ℝ} {ρ : Measure E} {q : E → F} :
    q ∈ admissibleMfCbfPolicySet partialTimeH gradVarH H f α U s ρ ↔
      q ∈ mfCbfSafePolicySet partialTimeH gradVarH H f α s ρ ∧ ∀ x, q x ∈ U := Iff.rfl

/-- Squared $L^2(\rho)$ tracking objective `∫ x, ‖q x - qStar x‖^2 dρ(x)`. -/
noncomputable def mfCbfTrackingCost {E F : Type*} [NormedAddCommGroup F] [MeasurableSpace E]
    (ρ : Measure E) (q qStar : E → F) : ℝ :=
  ∫ x, ‖q x - qStar x‖ ^ 2 ∂ρ

/-- Definitional equality unfolding `mfCbfTrackingCost`. -/
theorem mfCbfTrackingCost_def {E F : Type*} [NormedAddCommGroup F] [MeasurableSpace E]
    (ρ : Measure E) (q qStar : E → F) :
    mfCbfTrackingCost ρ q qStar = ∫ x, ‖q x - qStar x‖ ^ 2 ∂ρ := rfl

/-- Optimality predicate for the minimum-norm MF-CBF policy problem at time `s` and state
distribution `ρ`: `qOpt` is an admissible MF-CBF safe policy minimizing
`‖q - qStar(s, ·)‖_{L^2(ρ)}^2`. -/
def IsMfCbfOptimalPolicy {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [MeasurableSpace E]
    (partialTimeH : ℝ → Measure E → ℝ)
    (gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ))
    (H : ℝ → Measure E → ℝ)
    (f : ℝ → E → F → E) (α : ℝ → ℝ) (U : Set F)
    (qStar : ℝ → E → F) (s : ℝ) (ρ : Measure E) (qOpt : E → F) : Prop :=
  qOpt ∈ admissibleMfCbfPolicySet partialTimeH gradVarH H f α U s ρ ∧
    ∀ q ∈ admissibleMfCbfPolicySet partialTimeH gradVarH H f α U s ρ,
      mfCbfTrackingCost ρ qOpt (qStar s) ≤ mfCbfTrackingCost ρ q (qStar s)

/-- Definitional equality unfolding `IsMfCbfOptimalPolicy`. -/
theorem isMfCbfOptimalPolicy_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [MeasurableSpace E]
    (partialTimeH : ℝ → Measure E → ℝ)
    (gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ))
    (H : ℝ → Measure E → ℝ)
    (f : ℝ → E → F → E) (α : ℝ → ℝ) (U : Set F)
    (qStar : ℝ → E → F) (s : ℝ) (ρ : Measure E) (qOpt : E → F) :
    IsMfCbfOptimalPolicy partialTimeH gradVarH H f α U qStar s ρ qOpt =
      (qOpt ∈ admissibleMfCbfPolicySet partialTimeH gradVarH H f α U s ρ ∧
        ∀ q ∈ admissibleMfCbfPolicySet partialTimeH gradVarH H f α U s ρ,
          mfCbfTrackingCost ρ qOpt (qStar s) ≤ mfCbfTrackingCost ρ q (qStar s)) := rfl

/-- Characterization of `IsMfCbfOptimalPolicy`. -/
@[simp, grind =]
theorem isMfCbfOptimalPolicy_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [MeasurableSpace E]
    {partialTimeH : ℝ → Measure E → ℝ}
    {gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ)}
    {H : ℝ → Measure E → ℝ}
    {f : ℝ → E → F → E} {α : ℝ → ℝ} {U : Set F}
    {qStar : ℝ → E → F} {s : ℝ} {ρ : Measure E} {qOpt : E → F} :
    IsMfCbfOptimalPolicy partialTimeH gradVarH H f α U qStar s ρ qOpt ↔
      qOpt ∈ admissibleMfCbfPolicySet partialTimeH gradVarH H f α U s ρ ∧
        ∀ q ∈ admissibleMfCbfPolicySet partialTimeH gradVarH H f α U s ρ,
          mfCbfTrackingCost ρ qOpt (qStar s) ≤ mfCbfTrackingCost ρ q (qStar s) := Iff.rfl

end MeanFieldCBF

end Papers.arxiv_2409_18945
