module

public import PaperLib.Analysis.DelayDifferential.LinearHistoryEvolution
public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing, Hyers--Ulam stability and hyperbolicity for nonautonomous linear delay
   differential equations", arXiv:2401.10764, https://arxiv.org/abs/2401.10764, DOI:
   https://doi.org/10.1142/s0219199724500123. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Core Definitions for Nonautonomous Linear Delay Differential Equations (`arXiv:2401.10764`)

This module defines the principal properties studied by Backes, Dragičević, and Pituk for the
nonautonomous linear delay differential equation $x'(t) = L(t) x_t$ on $[0, \infty)$ with delay
$r \ge 0$ and phase space $C([-r, 0], E)$:

- `IsShadowable`: the shadowing property (`Definition \ref{shadow}`).
- `IsHyersUlamStable`: Hyers–Ulam stability (`Definition \ref{hus}`).
- `HasExponentialDichotomy`: exponential dichotomy on $[0, \infty)$ (`Definition \ref{ed}`),
  defined directly via `Dynamics.HasUniformContMuDichotomyOn (Set.Ici 0) (ODE.delayEvolOp r L)
  Real.exp` and equipped with paper-form characterization lemmas.
- `IsUniformlyBounded`: uniform boundedness $\sup_{t \ge 0} \|L(t)\| < \infty$ (`\eqref{bc}`).
- `stableSubspace`: the stable subspace $\mathcal{S}(s) = \{\phi \in C : \sup_{t \ge s}
  \|T(t, s)\phi\| < \infty\}$.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2401_10764

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Shadowing property** (`Definition \ref{shadow}`): Eq. `\eqref{LDE}` is shadowable if for
every $\varepsilon > 0$ there exists $\delta > 0$ such that every $y \in C([-r, \infty), E) \cap
C^1([0, \infty), E)$ satisfying $\sup_{t \ge 0} |y'(t) - L(t) y_t| \le \delta$ is
$\varepsilon$-shadowed on $[0, \infty)$ by a homogeneous solution $x$ of `\eqref{LDE}`. -/
def IsShadowable (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) : Prop :=
  ∀ ε > 0, ∃ δ > 0,
    ∀ y : ℝ → E, ContinuousOn y (Set.Ici (-r)) → ContDiffOn ℝ 1 y (Set.Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Set.Ici 0) t - L t (ODE.historySlice r y t)‖ ≤ δ) →
      ∃ x : ℝ → E, ODE.IsHomDelaySolOn r L 0 x ∧
        ∀ t ≥ 0, ‖ODE.historySlice r x t - ODE.historySlice r y t‖ ≤ ε

lemma isShadowable_def (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) :
    IsShadowable r L =
      (∀ ε > 0, ∃ δ > 0,
        ∀ y : ℝ → E, ContinuousOn y (Set.Ici (-r)) → ContDiffOn ℝ 1 y (Set.Ici 0) →
          (∀ t ≥ 0, ‖derivWithin y (Set.Ici 0) t - L t (ODE.historySlice r y t)‖ ≤ δ) →
          ∃ x : ℝ → E, ODE.IsHomDelaySolOn r L 0 x ∧
            ∀ t ≥ 0, ‖ODE.historySlice r x t - ODE.historySlice r y t‖ ≤ ε) := by
  unfold IsShadowable
  rfl

@[simp]
lemma isShadowable_iff {r : ℝ} {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} :
    IsShadowable r L ↔
      ∀ ε > 0, ∃ δ > 0,
        ∀ y : ℝ → E, ContinuousOn y (Set.Ici (-r)) → ContDiffOn ℝ 1 y (Set.Ici 0) →
          (∀ t ≥ 0, ‖derivWithin y (Set.Ici 0) t - L t (ODE.historySlice r y t)‖ ≤ δ) →
          ∃ x : ℝ → E, ODE.IsHomDelaySolOn r L 0 x ∧
            ∀ t ≥ 0, ‖ODE.historySlice r x t - ODE.historySlice r y t‖ ≤ ε := by
  rw [isShadowable_def]

/-- **Hyers–Ulam stability** (`Definition \ref{hus}`): there exists $\kappa > 0$ such that for
every $\delta > 0$ and every $y \in C([-r, \infty), E) \cap C^1([0, \infty), E)$ satisfying
$\sup_{t \ge 0} |y'(t) - L(t) y_t| \le \delta$, there exists a homogeneous solution $x$ of
`\eqref{LDE}` on $[0, \infty)$ with $\sup_{t \ge 0} \|x_t - y_t\| \le \kappa \delta$. -/
def IsHyersUlamStable (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) : Prop :=
  ∃ κ > 0,
    ∀ (y : ℝ → E) (δ : ℝ), 0 < δ →
      ContinuousOn y (Set.Ici (-r)) → ContDiffOn ℝ 1 y (Set.Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Set.Ici 0) t - L t (ODE.historySlice r y t)‖ ≤ δ) →
      ∃ x : ℝ → E, ODE.IsHomDelaySolOn r L 0 x ∧
        ∀ t ≥ 0, ‖ODE.historySlice r x t - ODE.historySlice r y t‖ ≤ κ * δ

lemma isHyersUlamStable_def (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) :
    IsHyersUlamStable r L =
      (∃ κ > 0,
        ∀ (y : ℝ → E) (δ : ℝ), 0 < δ →
          ContinuousOn y (Set.Ici (-r)) → ContDiffOn ℝ 1 y (Set.Ici 0) →
          (∀ t ≥ 0, ‖derivWithin y (Set.Ici 0) t - L t (ODE.historySlice r y t)‖ ≤ δ) →
          ∃ x : ℝ → E, ODE.IsHomDelaySolOn r L 0 x ∧
            ∀ t ≥ 0, ‖ODE.historySlice r x t - ODE.historySlice r y t‖ ≤ κ * δ) := by
  unfold IsHyersUlamStable
  rfl

@[simp]
lemma isHyersUlamStable_iff {r : ℝ} {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} :
    IsHyersUlamStable r L ↔
      ∃ κ > 0,
        ∀ (y : ℝ → E) (δ : ℝ), 0 < δ →
          ContinuousOn y (Set.Ici (-r)) → ContDiffOn ℝ 1 y (Set.Ici 0) →
          (∀ t ≥ 0, ‖derivWithin y (Set.Ici 0) t - L t (ODE.historySlice r y t)‖ ≤ δ) →
          ∃ x : ℝ → E, ODE.IsHomDelaySolOn r L 0 x ∧
            ∀ t ≥ 0, ‖ODE.historySlice r x t - ODE.historySlice r y t‖ ≤ κ * δ := by
  rw [isHyersUlamStable_def]

/-- Immediate implication (`Sec. 2`): every Hyers–Ulam stable linear delay equation is
shadowable. -/
theorem IsHyersUlamStable.isShadowable {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (h : IsHyersUlamStable r L) :
    IsShadowable r L := by
  rcases h with ⟨κ, hκ, hstab⟩
  intro ε hε
  refine ⟨ε / κ, div_pos hε hκ, fun y hy_cont hy_c1 hy_bdd ↦ ?_⟩
  obtain ⟨x, hx_sol, hx_bdd⟩ := hstab y (ε / κ) (div_pos hε hκ) hy_cont hy_c1 hy_bdd
  refine ⟨x, hx_sol, fun t ht ↦ ?_⟩
  have hk : κ * (ε / κ) = ε := mul_div_cancel₀ ε hκ.ne'
  exact (hx_bdd t ht).trans_eq hk

/-- **Uniform boundedness** (`\eqref{bc}`): $\sup_{t \ge 0} \|L(t)\| < \infty$. -/
def IsUniformlyBounded {r : ℝ} (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) : Prop :=
  ∃ M : ℝ, ∀ t ≥ 0, ‖L t‖ ≤ M

lemma isUniformlyBounded_def {r : ℝ} (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) :
    IsUniformlyBounded L = ∃ M : ℝ, ∀ t ≥ 0, ‖L t‖ ≤ M := by
  unfold IsUniformlyBounded
  rfl

@[simp]
lemma isUniformlyBounded_iff {r : ℝ} {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} :
    IsUniformlyBounded L ↔ ∃ M : ℝ, ∀ t ≥ 0, ‖L t‖ ≤ M := by
  rw [isUniformlyBounded_def]

lemma IsUniformlyBounded.exists_nonneg {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} (hL : IsUniformlyBounded L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, ‖L t‖ ≤ M := by
  rcases hL with ⟨M, hM⟩
  exact ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM t ht).trans (le_max_left _ _)⟩

end CoreDefinitions

section DichotomyAndStableSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Exponential dichotomy** (`Definition \ref{ed}`) for $x'(t) = L(t) x_t$ on $[0, \infty)$:
uniform continuous-time exponential dichotomy (`Dynamics.HasUniformContMuDichotomyOn` with
$\mu(t) = e^t$) for the solution operator family `ODE.delayEvolOp r L`. -/
def HasExponentialDichotomy (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) : Prop :=
  Dynamics.HasUniformContMuDichotomyOn (Set.Ici 0) (ODE.delayEvolOp r L) Real.exp

lemma hasExponentialDichotomy_def (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) :
    HasExponentialDichotomy r L =
      Dynamics.HasUniformContMuDichotomyOn (Set.Ici 0) (ODE.delayEvolOp r L) Real.exp := by
  unfold HasExponentialDichotomy
  rfl

@[simp]
lemma hasExponentialDichotomy_iff {r : ℝ} {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} :
    HasExponentialDichotomy r L ↔
      Dynamics.HasUniformContMuDichotomyOn (Set.Ici 0) (ODE.delayEvolOp r L) Real.exp := by
  rw [hasExponentialDichotomy_def]

private lemma mul_exp_div_exp_neg_rpow (D a b c lam : ℝ) :
    D * (Real.exp a / Real.exp b) ^ (-lam) * Real.exp c ^ (0 : ℝ) =
      D * Real.exp (-lam * (a - b)) := by
  rw [mul_assoc, Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul]
  congr 2
  ring

/-- Paper-statement extraction for `HasExponentialDichotomy` (`Definition \ref{ed}`): extracts
bounded projections $(P(t))_{t \ge 0}$ and constants $D, \lambda > 0$ satisfying `\eqref{pro}`,
bijective restrictions on $\ker P$, `\eqref{eq: def est stable}`, and
`\eqref{eq: def est unstable}`. -/
theorem hasExponentialDichotomy_iff_projections {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} :
    HasExponentialDichotomy r L ↔
      ∃ (P : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] C(Set.Icc (-r) (0 : ℝ), E)) (D lam : ℝ),
        0 < D ∧ 0 < lam ∧
        (∀ t ≥ 0, IsIdempotentElem (P t)) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
          (ODE.delayEvolOp r L t s).comp (P s) = (P t).comp (ODE.delayEvolOp r L t s)) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
          Dynamics.RestrictsToKerEquiv (ODE.delayEvolOp r L t s) (P s) (P t)) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
          ‖(ODE.delayEvolOp r L t s).comp (P s)‖ ≤ D * Real.exp (-lam * (t - s))) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
          ‖(Dynamics.contEvolBack (ODE.delayEvolOp r L) P t s).comp
              (ContinuousLinearMap.id ℝ _ - P s)‖ ≤ D * Real.exp (-lam * (s - t))) := by
  constructor
  · rintro ⟨lam, D, P, hlam, _, _, hidem, hcomm, hker, hfwd, hbwd⟩
    refine ⟨P, D, lam, by linarith, hlam, fun t ht ↦ hidem t ht,
      fun t ht s hs hst ↦ hcomm t ht s hs hst,
      fun t ht s hs hst ↦ hker t ht s hs hst,
      fun t ht s hs hst ↦ ?_,
      fun t ht s hs hts ↦ ?_⟩
    · have hf := hfwd t ht s hs hst
      rw [mul_exp_div_exp_neg_rpow] at hf
      exact hf
    · have hb := hbwd t ht s hs hts
      rw [mul_exp_div_exp_neg_rpow] at hb
      exact hb
  · rintro ⟨P, D, lam, hD, hlam, hidem, hcomm, hker, hfwd, hbwd⟩
    refine ⟨lam, max D 1, P, hlam, le_rfl, le_max_right _ _, fun t ht ↦ hidem t ht,
      fun t ht s hs hst ↦ hcomm t ht s hs hst,
      fun t ht s hs hst ↦ hker t ht s hs hst,
      fun t ht s hs hst ↦ ?_,
      fun t ht s hs hts ↦ ?_⟩
    · rw [mul_exp_div_exp_neg_rpow]
      exact (hfwd t ht s hs hst).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · rw [mul_exp_div_exp_neg_rpow]
      exact (hbwd t ht s hs hts).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- Bounded-inverse constructor for `Dynamics.RestrictsToKerEquiv`: if a bounded linear operator
`T` maps `ker P₁` bijectively onto `ker P₂` (with $E$ complete), then it defines a continuous
linear equivalence `ker P₁ ≃L[ℝ] ker P₂`. -/
theorem restrictsToKerEquiv_of_bijective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T P₁ P₂ : X →L[ℝ] X}
    (hmap : ∀ v : LinearMap.ker (P₁ : X →ₗ[ℝ] X), T v ∈ LinearMap.ker (P₂ : X →ₗ[ℝ] X))
    (hinj : ∀ v : LinearMap.ker (P₁ : X →ₗ[ℝ] X), T v = 0 → v = 0)
    (hsurj : ∀ w : LinearMap.ker (P₂ : X →ₗ[ℝ] X),
      ∃ v : LinearMap.ker (P₁ : X →ₗ[ℝ] X), T (v : X) = w) :
    Dynamics.RestrictsToKerEquiv T P₁ P₂ := by
  have : CompleteSpace (LinearMap.ker (P₁ : X →ₗ[ℝ] X)) :=
    (ContinuousLinearMap.isClosed_ker P₁).completeSpace_coe
  have : CompleteSpace (LinearMap.ker (P₂ : X →ₗ[ℝ] X)) :=
    (ContinuousLinearMap.isClosed_ker P₂).completeSpace_coe
  let R : LinearMap.ker (P₁ : X →ₗ[ℝ] X) →L[ℝ] LinearMap.ker (P₂ : X →ₗ[ℝ] X) :=
    (T.comp (LinearMap.ker (P₁ : X →ₗ[ℝ] X)).subtypeL).codRestrict
      (LinearMap.ker (P₂ : X →ₗ[ℝ] X)) hmap
  have hR_ker : LinearMap.ker R.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro v₁ v₂ h
    have hsub : T ((v₁ - v₂ : LinearMap.ker (P₁ : X →ₗ[ℝ] X)) : X) = 0 := by
      have hval := congrArg Subtype.val h
      change T v₁ = T v₂ at hval
      simp [map_sub, hval]
    exact sub_eq_zero.mp (hinj (v₁ - v₂) hsub)
  have hR_range : LinearMap.range R.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    obtain ⟨v, hv⟩ := hsurj w
    exact ⟨v, Subtype.ext hv⟩
  refine ⟨ContinuousLinearEquiv.ofBijective R hR_ker hR_range, fun v ↦ rfl⟩

/-- The **stable subspace** $\mathcal{S}(s) = \{\phi \in C : \sup_{t \ge s} \|T(t, s) \phi\| <
\infty\}$ at time $s$. -/
def stableSubspace (r : ℝ) (L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E) (s : ℝ) :
    Submodule ℝ C(Set.Icc (-r) (0 : ℝ), E) where
  carrier := {φ | ∃ M : ℝ, ∀ t ≥ s, ‖ODE.delayEvolOp r L t s φ‖ ≤ M}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro φ ψ ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    refine ⟨M₁ + M₂, fun t ht ↦ ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (h₁ t ht) (h₂ t ht))
  smul_mem' := by
    rintro c φ ⟨M, h⟩
    refine ⟨‖c‖ * max M 0, fun t ht ↦ ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left ((h t ht).trans (le_max_left _ _)) (norm_nonneg c)

@[simp]
lemma mem_stableSubspace_iff {r s : ℝ} {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    {φ : C(Set.Icc (-r) (0 : ℝ), E)} :
    φ ∈ stableSubspace r L s ↔ ∃ M : ℝ, ∀ t ≥ s, ‖ODE.delayEvolOp r L t s φ‖ ≤ M := by
  rfl

end DichotomyAndStableSubspace

section CalculusHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A $C^1$ function on `[0, ∞)` is differentiable on `[0, ∞)` and has continuous derivative
`derivWithin y (Set.Ici 0)` on `[0, ∞)`. -/
lemma continuousOn_derivWithin_Ici_of_contDiffOn {y : ℝ → E}
    (hy : ContDiffOn ℝ 1 y (Set.Ici 0)) :
    DifferentiableOn ℝ y (Set.Ici 0) ∧ ContinuousOn (derivWithin y (Set.Ici 0)) (Set.Ici 0) :=
  ⟨hy.differentiableOn one_ne_zero, hy.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl⟩

/-- A function that is continuous, differentiable, and has continuous `derivWithin` on `[s, ∞)`
is `ContDiffOn ℝ 1` on `[s, ∞)`. -/
lemma contDiffOn_one_Ici_of_continuousOn_derivWithin {s : ℝ} {y : ℝ → E}
    (hy_cont : ContinuousOn y (Set.Ici s))
    (hy_diff : DifferentiableOn ℝ y (Set.Ici s))
    (hy_dcont : ContinuousOn (derivWithin y (Set.Ici s)) (Set.Ici s)) :
    ContDiffOn ℝ 1 y (Set.Ici s) := by
  refine contDiffOn_of_continuousOn_differentiableOn_deriv (n := (1 : ℕ∞)) ?_ ?_
  · intro m hm
    have hm_le : m ≤ 1 := Nat.cast_le.mp hm
    interval_cases m
    · simpa [iteratedDerivWithin_zero] using hy_cont
    · simpa [iteratedDerivWithin_one] using hy_dcont
  · intro m hm
    have hm_lt : m < 1 := Nat.cast_lt.mp hm
    interval_cases m
    simpa [iteratedDerivWithin_zero] using hy_diff

/-- Any solution of $x'(t) = L(t) x_t + z(t)$ on $[s, \infty)$ with continuous $L$ and $z$ on
$[s, \infty)$ belongs to $C^1([s, \infty), E)$. -/
theorem isNonhomDelaySolOn_contDiffOn_one {r s : ℝ} {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E}
    {z x : ℝ → E} (hr : 0 ≤ r) (hL : ContinuousOn L (Set.Ici s))
    (hz : ContinuousOn z (Set.Ici s)) (hx : ODE.IsNonhomDelaySolOn r L z s x) :
    ContDiffOn ℝ 1 x (Set.Ici s) := by
  obtain ⟨hx_cont, hx_diff, hx_eq⟩ := (ODE.isNonhomDelaySolOn_iff_differentiableOn).mp hx
  have hx_ici : ContinuousOn x (Set.Ici s) :=
    hx_cont.mono (Set.Ici_subset_Ici.mpr (by linarith))
  have hx_dcont : ContinuousOn (derivWithin x (Set.Ici s)) (Set.Ici s) := by
    have hcont : ContinuousOn (fun t ↦ L t (ODE.historySlice r x t) + z t) (Set.Ici s) :=
      (hL.clm_apply (ODE.historySlice_continuousOn hx_cont le_rfl)).add hz
    exact hcont.congr fun t ht ↦ hx_eq t ht
  exact contDiffOn_one_Ici_of_continuousOn_derivWithin hx_ici hx_diff hx_dcont

/-- Any $y \in C([-r, \infty), E) \cap C^1([0, \infty), E)$ satisfies
`ODE.IsNonhomDelaySolOn` on $[0, \infty)$ for the residual $z(t) = y'(t) - L(t) y_t$,
with continuous $z$ on $[0, \infty)$. -/
lemma isNonhomDelaySolOn_residual_of_contDiffOn {r : ℝ}
    {L : ℝ → C(Set.Icc (-r) (0 : ℝ), E) →L[ℝ] E} {y : ℝ → E}
    (hL : ContinuousOn L (Set.Ici 0)) (hy_cont : ContinuousOn y (Set.Ici (-r)))
    (hy_c1 : ContDiffOn ℝ 1 y (Set.Ici 0)) :
    let z : ℝ → E := fun t ↦ derivWithin y (Set.Ici 0) t - L t (ODE.historySlice r y t)
    ContinuousOn z (Set.Ici 0) ∧ ODE.IsNonhomDelaySolOn r L z 0 y := by
  intro z
  obtain ⟨hy_diff, hy_dcont⟩ := continuousOn_derivWithin_Ici_of_contDiffOn hy_c1
  have hcont_y : ContinuousOn y (Set.Ici (0 - r)) := by simpa only [zero_sub] using hy_cont
  have hz_cont : ContinuousOn z (Set.Ici 0) :=
    hy_dcont.sub (hL.clm_apply (ODE.historySlice_continuousOn hcont_y le_rfl))
  refine ⟨hz_cont, hcont_y, fun t ht ↦ ?_⟩
  have h1 : L t (ODE.historySlice r y t) + z t = derivWithin y (Set.Ici 0) t := by
    dsimp [z]
    abel
  rw [h1]
  exact (hy_diff t ht).hasDerivWithinAt

end CalculusHelpers

end Papers.arxiv_2401_10764

end
