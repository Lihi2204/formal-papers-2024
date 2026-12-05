module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipanwita Thakur, Antonella Guzzo,
   Giancarlo Fortino, Sajal K. Das, "Non-Convex Optimization in Federated Learning via Variance
   Reduction and Adaptive Learning", arXiv:2412.11660, https://arxiv.org/abs/2412.11660.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity

/-!
# Non-Convex Federated Learning via Variance Reduction and Adaptive Learning: Definitions

Core definitions, assumptions, and algorithm recurrences for the formalization of
Dipanwita Thakur, Antonella Guzzo, Giancarlo Fortino, and Sajal K. Das,
*Non-Convex Optimization in Federated Learning via Variance Reduction and Adaptive Learning*
(`arXiv:2412.11660`).

## Main definitions

* `Papers.arxiv_2412_11660.globalObjective`, `Papers.arxiv_2412_11660.weightedObjective`:
  the uniform and sample-weighted federated objectives (`main.tex:300-306`, `431-434`).
* `Papers.arxiv_2412_11660.IsLSmooth`, `Papers.arxiv_2412_11660.IsMeanSquaredSmooth`,
  `Papers.arxiv_2412_11660.HasBoundedLocalVariance`,
  `Papers.arxiv_2412_11660.HasBoundedHeterogeneity`,
  `Papers.arxiv_2412_11660.HasBoundedStochasticGrad`,
  `Papers.arxiv_2412_11660.HasUnbiasedStochasticGrad`,
  `Papers.arxiv_2412_11660.IsNonnegObjective`:
  Assumptions 1–5 (`main.tex:314-338`) and mean-squared sample smoothness.
* `Papers.arxiv_2412_11660.IsEpsStationary`, `Papers.arxiv_2412_11660.IsSqEpsStationary`:
  norm and squared-norm `ε`-stationarity (`main.tex:310`, `339`, `347`).
* `Papers.arxiv_2412_11660.FedMVRState`, `Papers.arxiv_2412_11660.fedMVR`:
  the two-sided momentum variance-reduced federated learning recursion analyzed in the Appendix.
* `Papers.arxiv_2412_11660.FedProblem`:
  bundled multi-client federated non-convex optimization problem satisfying Assumptions 1–5.
-/

public section

open MeasureTheory Finset Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_11660

/-! ### Federated objectives and gradients -/

section Objectives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The uniform federated objective `f(ω) = (1 / N) ∑_{i=1}^N F_i(ω)` (`main.tex:300-306`). -/
@[expose]
noncomputable def globalObjective {N : ℕ} (F : Fin N → E → ℝ) (x : E) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, F i x

/-- The sample-weighted federated objective `F(ω) = ∑_{i=1}^N S_i F_i(ω)` (`main.tex:431-434`). -/
@[expose]
noncomputable def weightedObjective {N : ℕ} (S : Fin N → ℝ) (F : Fin N → E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin N, S i * F i x

/-- The averaged client gradient `(1 / N) ∑_{i=1}^N ∇ F_i(ω)`. -/
@[expose]
noncomputable def globalGrad {N : ℕ} (gradF : Fin N → E → E) (x : E) : E :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, gradF i x

/-- If each local objective `F_i` has gradient `gradF i x` at `x`, then `globalObjective F`
has gradient `globalGrad gradF x` at `x`. -/
theorem hasGradientAt_globalObjective [CompleteSpace E] {N : ℕ} {F : Fin N → E → ℝ}
    {gradF : Fin N → E → E} {x : E} (hF : ∀ i, HasGradientAt (F i) (gradF i x) x) :
    HasGradientAt (globalObjective F) (globalGrad gradF x) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin N, F i y)
      ((InnerProductSpace.toDual ℝ E) (∑ i : Fin N, gradF i x)) x := by
    simpa [HasGradientAt, map_sum] using
      HasFDerivAt.fun_sum (u := Finset.univ) (A := fun i y ↦ F i y)
        (A' := fun i ↦ (InnerProductSpace.toDual ℝ E) (gradF i x))
        (fun i _ ↦ hF i)
  have hmul : HasFDerivAt (fun y ↦ ((N : ℝ)⁻¹) * ∑ i : Fin N, F i y)
      (((N : ℝ)⁻¹) • (InnerProductSpace.toDual ℝ E) (∑ i : Fin N, gradF i x)) x :=
    hsum.const_mul ((N : ℝ)⁻¹)
  unfold HasGradientAt HasGradientAtFilter globalGrad
  rw [map_smul]
  exact hmul

end Objectives

/-! ### Assumptions 1–5 and Definition I -/

section Assumptions

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Assumption 1 (Smoothness)** (`main.tex:314-316`):
`F` is differentiable everywhere with gradient `gradF` that is `L`-Lipschitz. -/
structure IsLSmooth [CompleteSpace E] (L : ℝ) (F : E → ℝ) (gradF : E → E) : Prop where
  /-- Positivity/nonnegativity of the Lipschitz constant `L`. -/
  L_nonneg : 0 ≤ L
  /-- `gradF x` is the gradient of `F` at every `x`. -/
  hasGrad : ∀ x, HasGradientAt F (gradF x) x
  /-- `gradF` is `L`-Lipschitz: `‖gradF x - gradF y‖ ≤ L * ‖x - y‖`. -/
  grad_lip : ∀ x y, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖

/-- Quadratic descent upper bound for an `L`-smooth function (`main.tex:315`):
`F(y) ≤ F(x) + ⟪∇ F(x), y - x⟫ + (L / 2) ‖y - x‖^2`.
Proved by reusing `CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv`. -/
theorem descent_lemma_of_isLSmooth [CompleteSpace E] {L : ℝ} {F : E → ℝ} {gradF : E → E}
    (h : IsLSmooth L F gradF) (x y : E) :
    F y ≤ F x + ⟪gradF x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  let β : NNReal := ⟨L, h.L_nonneg⟩
  let f' : E → E →L[ℝ] ℝ := fun z ↦ InnerProductSpace.toDual ℝ E (gradF z)
  have hf : ∀ z, HasFDerivAt F (f' z) z := fun z ↦ h.hasGrad z
  have hlip : LipschitzWith β f' := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    have hnorm : ‖f' u - f' v‖ = ‖gradF u - gradF v‖ := by
      rw [show f' u - f' v = InnerProductSpace.toDual ℝ E (gradF u - gradF v) by
        simp [f', map_sub]]
      exact (InnerProductSpace.toDual ℝ E).norm_map (gradF u - gradF v)
    rw [hnorm]
    exact h.grad_lip u v
  have hdesc := image_le_of_lipschitzWith_hasFDerivAt hf hlip x y
  have hβ : (β : ℝ) = L := rfl
  rw [hβ] at hdesc
  simpa only [f', InnerProductSpace.toDual_apply_apply] using hdesc

/-- If every client objective `F_i` is `L`-smooth, then the global objective
`globalObjective F` is also `L`-smooth (for `N > 0`). -/
theorem isLSmooth_globalObjective [CompleteSpace E] {N : ℕ} (hN : 0 < N) {L : ℝ}
    {F : Fin N → E → ℝ} {gradF : Fin N → E → E} (hF : ∀ i, IsLSmooth L (F i) (gradF i)) :
    IsLSmooth L (globalObjective F) (globalGrad gradF) where
  L_nonneg := (hF ⟨0, hN⟩).L_nonneg
  hasGrad := fun x ↦ hasGradientAt_globalObjective (fun i ↦ (hF i).hasGrad x)
  grad_lip := fun x y ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc
      ‖globalGrad gradF x - globalGrad gradF y‖
          = ‖((N : ℝ)⁻¹) • ∑ i : Fin N, (gradF i x - gradF i y)‖ := by
            simp only [globalGrad, ← smul_sub, ← Finset.sum_sub_distrib]
      _ = (N : ℝ)⁻¹ * ‖∑ i : Fin N, (gradF i x - gradF i y)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradF i x - gradF i y‖ := by
            gcongr
            exact norm_sum_le _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (L * ‖x - y‖) := by
            gcongr with i
            exact (hF i).grad_lip x y
      _ = L * ‖x - y‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']

/-- **Mean-squared sample smoothness**: the stochastic gradient oracle `g` satisfies
`𝔼_ξ[‖g(x, ξ) - g(y, ξ)‖^2] ≤ L^2 ‖x - y‖^2`. This standard STORM/STEM hypothesis is strictly
stronger than population `L`-smoothness of `F_i` (see `Witnesses.lean`). -/
@[expose]
def IsMeanSquaredSmooth [MeasurableSpace Ξ] (L : ℝ) (D : Measure Ξ) (g : E → Ξ → E) : Prop :=
  0 ≤ L ∧ ∀ x y : E, ∫ ξ, ‖g x ξ - g y ξ‖ ^ 2 ∂D ≤ L ^ 2 * ‖x - y‖ ^ 2

/-- **Assumption 2a (Bounded Local Variance)** (`main.tex:317-318`):
`𝔼_ξ[‖g_i(x, ξ) - ∇ F_i(x)‖^2] ≤ σ^2`. -/
@[expose]
def HasBoundedLocalVariance [MeasurableSpace Ξ] (σ : ℝ) (D : Measure Ξ)
    (gradF : E → E) (g : E → Ξ → E) : Prop :=
  ∀ x : E, ∫ ξ, ‖g x ξ - gradF x‖ ^ 2 ∂D ≤ σ ^ 2

/-- **Assumption 2b (Bounded Global Variance / Heterogeneity)**
(`main.tex:318-319`):
`(1 / N) ∑_{i=1}^N ‖∇ F_i(x) - ∇ f(x)‖^2 ≤ ζ^2` (written `∇^2` in `main.tex`). -/
@[expose]
def HasBoundedHeterogeneity {N : ℕ} (ζ : ℝ) (gradF : Fin N → E → E) : Prop :=
  ∀ x : E, ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖gradF i x - globalGrad gradF x‖ ^ 2 ≤ ζ ^ 2

/-- **Assumption 3 (Bounded Gradients)** (`main.tex:320-322`):
`‖g_i(x, ξ)‖ ≤ G` for all `x` and `ξ`. -/
@[expose]
def HasBoundedStochasticGrad (G : ℝ) (g : E → Ξ → E) : Prop :=
  ∀ x : E, ∀ ξ : Ξ, ‖g x ξ‖ ≤ G

/-- **Assumption 4 (Unbiased Gradients)** (`main.tex:323-325`):
`𝔼_ξ[g_i(x, ξ)] = ∇ F_i(x)` for all `x`. -/
@[expose]
def HasUnbiasedStochasticGrad [MeasurableSpace Ξ] (D : Measure Ξ)
    (gradF : E → E) (g : E → Ξ → E) : Prop :=
  ∀ x : E, ∫ ξ, g x ξ ∂D = gradF x

/-- **Assumption 5 (Non-negativity)** (`main.tex:336-338`):
each client objective satisfies `0 ≤ F_i(x)` for all `x`. -/
@[expose]
def IsNonnegObjective (F : E → ℝ) : Prop :=
  ∀ x : E, 0 ≤ F x

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Non-negativity of all client objectives implies non-negativity of the global objective. -/
theorem globalObjective_nonneg {N : ℕ} {F : Fin N → E → ℝ}
    (hF : ∀ i, IsNonnegObjective (F i)) (x : E) :
    0 ≤ globalObjective F x := by
  unfold globalObjective
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ hF i x)

/-- Mean-squared sample smoothness together with unbiasedness and integrability implies
`L`-Lipschitz continuity of the population gradient (`Assumption 1`). -/
theorem grad_lip_of_isMeanSquaredSmooth [MeasurableSpace Ξ] {L : ℝ} {D : Measure Ξ}
    [IsProbabilityMeasure D] {gradF : E → E} {g : E → Ξ → E}
    (hms : IsMeanSquaredSmooth L D g)
    (hunb : HasUnbiasedStochasticGrad D gradF g)
    (hint : ∀ x, Integrable (g x) D)
    (hsq : ∀ x y, Integrable (fun ξ ↦ ‖g x ξ - g y ξ‖ ^ 2) D)
    (x y : E) :
    ‖gradF x - gradF y‖ ≤ L * ‖x - y‖ := by
  have hdiff : gradF x - gradF y = ∫ ξ, (g x ξ - g y ξ) ∂D := by
    rw [← hunb x, ← hunb y, ← integral_sub (hint x) (hint y)]
  have hnorm_le : ‖gradF x - gradF y‖ ≤ ∫ ξ, ‖g x ξ - g y ξ‖ ∂D := by
    rw [hdiff]
    exact norm_integral_le_integral_norm _
  have hsq_le : (∫ ξ, ‖g x ξ - g y ξ‖ ∂D) ^ 2 ≤ ∫ ξ, ‖g x ξ - g y ξ‖ ^ 2 ∂D := by
    have hnorm_int : Integrable (fun ξ ↦ ‖g x ξ - g y ξ‖) D := (hint x |>.sub (hint y)).norm
    set m := ∫ η, ‖g x η - g y η‖ ∂D
    have hvar : 0 ≤ ∫ ξ, (‖g x ξ - g y ξ‖ - m) ^ 2 ∂D :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand :
        (fun ξ ↦ (‖g x ξ - g y ξ‖ - m) ^ 2) =
          fun ξ ↦ (‖g x ξ - g y ξ‖ ^ 2 - 2 * m * ‖g x ξ - g y ξ‖) + m ^ 2 := by
      ext ξ; ring
    rw [hexpand] at hvar
    have h1 : Integrable (fun ξ ↦ 2 * m * ‖g x ξ - g y ξ‖) D := hnorm_int.const_mul (2 * m)
    have hsub : Integrable (fun ξ ↦ ‖g x ξ - g y ξ‖ ^ 2 - 2 * m * ‖g x ξ - g y ξ‖) D :=
      (hsq x y).sub h1
    rw [integral_add hsub (integrable_const _), integral_sub (hsq x y) h1,
      integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
    nlinarith
  have hbound : ‖gradF x - gradF y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    calc
      ‖gradF x - gradF y‖ ^ 2 ≤ (∫ ξ, ‖g x ξ - g y ξ‖ ∂D) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ ∫ ξ, ‖g x ξ - g y ξ‖ ^ 2 ∂D := hsq_le
      _ ≤ L ^ 2 * ‖x - y‖ ^ 2 := hms.2 x y
      _ = (L * ‖x - y‖) ^ 2 := by ring
  nlinarith [norm_nonneg (gradF x - gradF y), mul_nonneg hms.1 (norm_nonneg (x - y))]

/-- **Definition I (`ε`-stationary point, norm form)** (`main.tex:339`):
`‖∇ f(x)‖ ≤ ε`. -/
@[expose]
def IsEpsStationary (ε : ℝ) (gradf : E → E) (x : E) : Prop :=
  ‖gradf x‖ ≤ ε

/-- **Squared-norm `ε`-stationarity in expectation** (`main.tex:290, 310, 347`, Theorem 2):
`𝔼[‖∇ f(x)‖^2] ≤ ε`. -/
@[expose]
def IsSqEpsStationary {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ε : ℝ) (gradf : E → E) (X : Ω → E) : Prop :=
  ∫ ω, ‖gradf (X ω)‖ ^ 2 ∂μ ≤ ε

omit [InnerProductSpace ℝ E] in
/-- Jensen bridge between squared-norm and norm stationarity:
`𝔼[‖∇ f(X)‖^2] ≤ ε^2` implies `𝔼[‖∇ f(X)‖] ≤ ε` for `0 ≤ ε`. -/
theorem integral_norm_le_of_isSqEpsStationary {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 ≤ ε)
    {gradf : E → E} {X : Ω → E}
    (hint : Integrable (fun ω ↦ ‖gradf (X ω)‖) μ)
    (hsq : Integrable (fun ω ↦ ‖gradf (X ω)‖ ^ 2) μ)
    (hstat : IsSqEpsStationary μ (ε ^ 2) gradf X) :
    ∫ ω, ‖gradf (X ω)‖ ∂μ ≤ ε := by
  set m := ∫ ω, ‖gradf (X ω)‖ ∂μ
  have hm_nonneg : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
  have hvar : 0 ≤ ∫ ω, (‖gradf (X ω)‖ - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand :
      (fun ω ↦ (‖gradf (X ω)‖ - m) ^ 2) =
        fun ω ↦ (‖gradf (X ω)‖ ^ 2 - 2 * m * ‖gradf (X ω)‖) + m ^ 2 := by
    ext ω; ring
  rw [hexpand] at hvar
  have h1 : Integrable (fun ω ↦ 2 * m * ‖gradf (X ω)‖) μ := hint.const_mul (2 * m)
  have hsub : Integrable (fun ω ↦ ‖gradf (X ω)‖ ^ 2 - 2 * m * ‖gradf (X ω)‖) μ := hsq.sub h1
  rw [integral_add hsub (integrable_const _), integral_sub hsq h1,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
  unfold IsSqEpsStationary at hstat
  have hm2 : m ^ 2 ≤ ε ^ 2 := by nlinarith
  nlinarith

end Assumptions

/-! ### STORM momentum update and two-sided momentum FL algorithm -/

section ParametersAndAlgorithm

/-- One step of the STORM momentum-based variance-reduced update (`main.tex:393-399`, `eq:vr`):
`m_new = g(ω_new, ξ) + (1 - β) (m_old - g(ω_old, ξ))`. -/
@[expose]
noncomputable def stormDirection {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β : ℝ) (mOld gNew gOld : E) : E :=
  gNew + (1 - β) • (mOld - gOld)

/-- Algebraic rewrite of `stormDirection` matching `main.tex:395`:
`m_new = (1 - β) m_old + β g_new + (1 - β)(g_new - g_old)`. -/
theorem stormDirection_eq_convex_comb {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (β : ℝ) (mOld gNew gOld : E) :
    stormDirection β mOld gNew gOld =
      (1 - β) • mOld + β • gNew + (1 - β) • (gNew - gOld) := by
  unfold stormDirection
  rw [smul_sub, smul_sub]
  have h1 : gNew = β • gNew + (1 - β) • gNew := by
    rw [← add_smul]
    simp
  conv_lhs => rw [h1]
  abel

/-- Sample draw at a single iteration: each of `N` clients draws up to `B = b * E` samples
from `Ξ`. Non-synchronization steps use the first `b` samples; initialization and
synchronization steps use all `b * E` samples. -/
abbrev StepDraw (N B : ℕ) (Ξ : Type*) : Type _ :=
  Fin N × Fin B → Ξ

/-- Full product sample space for `T` iterations (index `0` for initialization,
indices `1, …, T` for transitions `0 → 1, …, T - 1 → T`). -/
abbrev SampleSpace (T N B : ℕ) (Ξ : Type*) : Type _ :=
  Fin (T + 1) → StepDraw N B Ξ

/-- Product probability measure on a single step draw `Fin N × Fin B → Ξ`. -/
@[expose]
noncomputable def stepMeasure {N B : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (D : Fin N → Measure Ξ) : Measure (StepDraw N B Ξ) :=
  Measure.pi (fun p : Fin N × Fin B ↦ D p.1)

/-- Product probability measure on the full sample space `SampleSpace T N B Ξ`. -/
@[expose]
noncomputable def sampleMeasure {T N B : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (D : Fin N → Measure Ξ) : Measure (SampleSpace T N B Ξ) :=
  Measure.pi (fun _ : Fin (T + 1) ↦ stepMeasure (B := B) D)

/-- State of all `N` clients at a given iteration: local iterates `ω_t^{(i)}` and local
momentum gradient trackers `d_t^{(i)}`. -/
@[ext]
structure FedMVRState (N : ℕ) (E : Type*) where
  /-- Local iterate `ω_t^{(i)}` for each client `i`. -/
  iter : Fin N → E
  /-- Local momentum vector `d_t^{(i)}` for each client `i`. -/
  mom : Fin N → E

/-- Mini-batch stochastic gradient average for client `i` over the first `m` samples
of a draw `z : StepDraw N B Ξ`. -/
@[expose]
noncomputable def batchGrad {N B : ℕ} {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (g : Fin N → E → Ξ → E) (i : Fin N) (m : ℕ) (hm : m ≤ B)
    (x : E) (z : StepDraw N B Ξ) : E :=
  ((m : ℝ)⁻¹) • ∑ r : Fin m, g i x (z (i, Fin.castLE hm r))

/-- Uniform average across all `N` clients. -/
@[expose]
noncomputable def clientAvg {N : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (v : Fin N → E) : E :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, v i

/-- Initial state `t = 0` of the two-sided momentum variance-reduced FL algorithm:
all clients start at `ω_0` and aggregate initial mini-batch gradients of size `B = b * E`. -/
@[expose]
noncomputable def fedMVRInit {N b E : ℕ} {V Ξ : Type*} [NormedAddCommGroup V] [Module ℝ V]
    (g : Fin N → V → Ξ → V) (x₀ : V) (z₀ : StepDraw N (b * E) Ξ) : FedMVRState N V where
  iter := fun _ ↦ x₀
  mom := fun _ ↦ clientAvg fun i ↦ batchGrad g i (b * E) le_rfl x₀ z₀

/-- One iteration `t → t + 1` of the two-sided momentum variance-reduced FL algorithm.
When `(t + 1) % E = 0`, clients synchronize both iterates and momentum vectors using a
synchronization batch of size `b * E`; otherwise clients perform local STORM updates with
mini-batch size `b`. -/
@[expose]
noncomputable def fedMVRStep {N b E : ℕ} (hE : 0 < E) {V Ξ : Type*}
    [NormedAddCommGroup V] [Module ℝ V]
    (g : Fin N → V → Ξ → V) (η β : ℝ) (t : ℕ)
    (st : FedMVRState N V) (z : StepDraw N (b * E) Ξ) : FedMVRState N V :=
  let xTilde : Fin N → V := fun i ↦ st.iter i - η • st.mom i
  let isSync : Bool := decide ((t + 1) % E = 0)
  let xNext : Fin N → V :=
    if isSync then fun _ ↦ clientAvg xTilde else xTilde
  let hb : b ≤ b * E := Nat.le_mul_of_pos_right b hE
  let dTilde : Fin N → V := fun i ↦
    if isSync then
      stormDirection β (st.mom i)
        (batchGrad g i (b * E) le_rfl (xNext i) z)
        (batchGrad g i (b * E) le_rfl (st.iter i) z)
    else
      stormDirection β (st.mom i)
        (batchGrad g i b hb (xNext i) z)
        (batchGrad g i b hb (st.iter i) z)
  let dNext : Fin N → V :=
    if isSync then fun _ ↦ clientAvg dTilde else dTilde
  ⟨xNext, dNext⟩

/-- Trajectory `t ↦ FedMVRState N V` for `t = 0, …, T` on sample realization
`ξ : SampleSpace T N (b * E) Ξ`, given step sizes `η : ℕ → ℝ` and momentum weights
`β : ℕ → ℝ`. For `t ≥ T`, states remain frozen at `t = T`. -/
noncomputable def fedMVR {T N b E : ℕ} (hE : 0 < E) {V Ξ : Type*}
    [NormedAddCommGroup V] [Module ℝ V]
    (g : Fin N → V → Ξ → V) (η β : ℕ → ℝ) (x₀ : V)
    (ξ : SampleSpace T N (b * E) Ξ) : ℕ → FedMVRState N V
  | 0 => fedMVRInit g x₀ (ξ 0)
  | t + 1 =>
    if h : t < T then
      fedMVRStep hE g (η t) (β t) t (fedMVR hE g η β x₀ ξ t) (ξ ⟨t + 1, Nat.succ_lt_succ h⟩)
    else
      fedMVR hE g η β x₀ ξ t

/-- Client-averaged iterate `ω̄_t = (1 / N) ∑_i ω_t^{(i)}`. -/
@[expose]
noncomputable def avgIter {N : ℕ} {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    (st : FedMVRState N V) : V :=
  clientAvg st.iter

/-- Client-averaged momentum `d̄_t = (1 / N) ∑_i d_t^{(i)}`. -/
@[expose]
noncomputable def avgMom {N : ℕ} {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    (st : FedMVRState N V) : V :=
  clientAvg st.mom

/-- Client-averaged true gradient `ḡ_t = (1 / N) ∑_i ∇ F_i(ω_t^{(i)})`. -/
@[expose]
noncomputable def avgTrueGrad {N : ℕ} {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    (gradF : Fin N → V → V) (st : FedMVRState N V) : V :=
  clientAvg fun i ↦ gradF i (st.iter i)

/-- Global gradient estimation error `e_t = d̄_t - ḡ_t` (`ε_t` in Lemma 1, `main.tex:1308`). -/
@[expose]
noncomputable def gradError {N : ℕ} {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    (gradF : Fin N → V → V) (st : FedMVRState N V) : V :=
  avgMom st - avgTrueGrad gradF st

/-- Iterate consensus error `Δ_t^ω = (1 / N) ∑_i ‖ω_t^{(i)} - ω̄_t‖^2`. -/
@[expose]
noncomputable def iterConsensusErr {N : ℕ} {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    (st : FedMVRState N V) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖st.iter i - avgIter st‖ ^ 2

/-- Momentum consensus error `Δ_t^d = (1 / N) ∑_i ‖d_t^{(i)} - d̄_t‖^2`. -/
@[expose]
noncomputable def momConsensusErr {N : ℕ} {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    (st : FedMVRState N V) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖st.mom i - avgMom st‖ ^ 2

/-- Number of stochastic gradient evaluations per client over `T` iterations of `fedMVR`:
`b * E` at initialization, `2 * b` on each local step, and `2 * b * E` on each sync step. -/
@[expose]
def clientGradEvals (T b E : ℕ) : ℕ :=
  b * E + ∑ t ∈ Finset.range T, if (t + 1) % E = 0 then 2 * b * E else 2 * b

/-- Number of client-server communication rounds over `T` iterations (initial sync + periodic
syncs whenever `(t + 1) % E = 0`). -/
@[expose]
def commRounds (T E : ℕ) : ℕ :=
  1 + ((Finset.range T).filter (fun t ↦ (t + 1) % E = 0)).card

/-- Upper bound `clientGradEvals T b E ≤ b * E + 4 * b * T` (hence `≤ 5 * b * T` for `E ≤ T`). -/
theorem clientGradEvals_le (T b E : ℕ) (hE : 0 < E) :
    clientGradEvals T b E ≤ b * E + 4 * b * T := by
  unfold clientGradEvals
  suffices h : ∑ t ∈ Finset.range T, (if (t + 1) % E = 0 then 2 * b * E else 2 * b) ≤
      4 * b * T by omega
  have hsplit :
      ∑ t ∈ Finset.range T, (if (t + 1) % E = 0 then 2 * b * E else 2 * b) ≤
        ∑ t ∈ Finset.range T, (2 * b) +
          ∑ t ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0), (2 * b * E) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    split_ifs <;> omega
  have hcard : ((Finset.range T).filter (fun t ↦ (t + 1) % E = 0)).card * E ≤ T := by
    have hinj : ∀ s ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0),
        (s + 1) / E ∈ Finset.Icc 1 (T / E) := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_range] at hs
      rw [Finset.mem_Icc]
      constructor
      · have hpos : 0 < s + 1 := Nat.succ_pos s
        have hle : E ≤ s + 1 := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hs.2)
        exact Nat.div_pos hle hE
      · exact Nat.div_le_div_right hs.1
    have hcard_le :
        ((Finset.range T).filter (fun t ↦ (t + 1) % E = 0)).card ≤
          (Finset.Icc 1 (T / E)).card := by
      refine Finset.card_le_card_of_injOn (fun s ↦ (s + 1) / E) hinj ?_
      intro a ha b' hb' hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb'
      dsimp only at hab
      have h1 : E * ((a + 1) / E) = a + 1 := by
        have := Nat.div_add_mod (a + 1) E; omega
      have h2 : E * ((b' + 1) / E) = b' + 1 := by
        have := Nat.div_add_mod (b' + 1) E; omega
      have : a + 1 = b' + 1 := by rw [← h1, ← h2, hab]
      omega
    have hIcc : (Finset.Icc 1 (T / E)).card = T / E := by simp
    calc
      ((Finset.range T).filter (fun t ↦ (t + 1) % E = 0)).card * E
          ≤ (T / E) * E := Nat.mul_le_mul_right E (hcard_le.trans_eq hIcc)
      _ ≤ T := Nat.div_mul_le_self T E
  calc
    ∑ t ∈ Finset.range T, (if (t + 1) % E = 0 then 2 * b * E else 2 * b)
        ≤ ∑ _t ∈ Finset.range T, (2 * b) +
            ∑ _t ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0), (2 * b * E) := hsplit
    _ = T * (2 * b) +
          ((Finset.range T).filter (fun t ↦ (t + 1) % E = 0)).card * (2 * b * E) := by
          simp
    _ = 2 * b * T +
          2 * b * (((Finset.range T).filter (fun t ↦ (t + 1) % E = 0)).card * E) := by
          ring
    _ ≤ 2 * b * T + 2 * b * T := by
          gcongr
    _ = 4 * b * T := by ring

/-- Upper bound `commRounds T E ≤ 1 + T / E` (`main.tex:1359`). -/
theorem commRounds_le (T E : ℕ) (hE : 0 < E) : commRounds T E ≤ 1 + T / E := by
  unfold commRounds
  suffices h : ((Finset.range T).filter (fun t ↦ (t + 1) % E = 0)).card ≤ T / E by omega
  have hmul : ((Finset.range T).filter (fun t ↦ (t + 1) % E = 0)).card * E ≤ T := by
    have hinj : ∀ s ∈ (Finset.range T).filter (fun t ↦ (t + 1) % E = 0),
        (s + 1) / E ∈ Finset.Icc 1 (T / E) := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_range] at hs
      rw [Finset.mem_Icc]
      exact ⟨Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos s) (Nat.dvd_of_mod_eq_zero hs.2)) hE,
        Nat.div_le_div_right hs.1⟩
    have hcard_le := Finset.card_le_card_of_injOn (fun s ↦ (s + 1) / E) hinj (by
      intro a ha b' hb' hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb'
      dsimp only at hab
      have h1 : E * ((a + 1) / E) = a + 1 := by have := Nat.div_add_mod (a + 1) E; omega
      have h2 : E * ((b' + 1) / E) = b' + 1 := by have := Nat.div_add_mod (b' + 1) E; omega
      have : a + 1 = b' + 1 := by rw [← h1, ← h2, hab]
      omega)
    have hIcc : (Finset.Icc 1 (T / E)).card = T / E := by simp
    exact (Nat.mul_le_mul_right E (hcard_le.trans_eq hIcc)).trans (Nat.div_mul_le_self T E)
  exact (Nat.le_div_iff_mul_le hE).mpr hmul

/-- A bundled multi-client federated non-convex optimization problem satisfying Assumptions 1–5
and mean-squared sample smoothness. -/
structure FedProblem (N : ℕ) (V Ξ : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace Ξ] where
  /-- At least one client participates (`N > 0`). -/
  hN : 0 < N
  /-- Local objective function `F_i` for each client `i`. -/
  obj : Fin N → V → ℝ
  /-- Gradient `∇ F_i` of each local objective. -/
  grad : Fin N → V → V
  /-- Local data distribution `D_i` for each client `i`. -/
  dist : Fin N → Measure Ξ
  /-- Each `D_i` is a probability measure. -/
  isProb : ∀ i, IsProbabilityMeasure (dist i)
  /-- Stochastic gradient oracle `g_i(x, ξ)` for each client `i`. -/
  stochGrad : Fin N → V → Ξ → V
  /-- Joint measurability of each stochastic gradient oracle. -/
  meas_stochGrad : ∀ i, Measurable (Function.uncurry (stochGrad i))
  /-- Smoothness constant `L > 0`. -/
  L : ℝ
  /-- Strict positivity of `L`. -/
  hL : 0 < L
  /-- Local variance bound `σ > 0`. -/
  σ : ℝ
  /-- Strict positivity of `σ`. -/
  hσ : 0 < σ
  /-- Gradient norm bound `G ≥ 0`. -/
  G : ℝ
  /-- Nonnegativity of `G`. -/
  hG : 0 ≤ G
  /-- Global heterogeneity bound `ζ ≥ 0` (written `∇` in `main.tex`). -/
  ζ : ℝ
  /-- Nonnegativity of `ζ`. -/
  hζ : 0 ≤ ζ
  /-- Lower bound `f*` on the global objective (`f* ≥ 0` under Assumption 5). -/
  fStar : ℝ
  /-- Assumption 1: every client objective `F_i` is `L`-smooth. -/
  smooth : ∀ i, IsLSmooth L (obj i) (grad i)
  /-- Mean-squared sample smoothness of every stochastic gradient oracle. -/
  msSmooth : ∀ i, IsMeanSquaredSmooth L (dist i) (stochGrad i)
  /-- Assumption 2a: `σ`-bounded local variance. -/
  boundedVar : ∀ i, HasBoundedLocalVariance σ (dist i) (grad i) (stochGrad i)
  /-- Assumption 2b: `ζ`-bounded global gradient heterogeneity. -/
  boundedHet : HasBoundedHeterogeneity ζ grad
  /-- Assumption 3: `G`-bounded stochastic gradients. -/
  boundedGrad : ∀ i, HasBoundedStochasticGrad G (stochGrad i)
  /-- Assumption 4: unbiased stochastic gradients. -/
  unbiased : ∀ i, HasUnbiasedStochasticGrad (dist i) (grad i) (stochGrad i)
  /-- Assumption 5 / lower boundedness: `fStar ≤ globalObjective obj x` for all `x`. -/
  lowerBound : ∀ x, fStar ≤ globalObjective obj x

/-! ### Semantic API lemmas for `clientAvg`, `fedMVR`, and consensus quantities -/

/-- `stepMeasure` is a probability measure whenever every client distribution is. -/
theorem isProbabilityMeasure_stepMeasure {N B : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)] :
    IsProbabilityMeasure (stepMeasure (B := B) D) := by
  unfold stepMeasure
  infer_instance

/-- `sampleMeasure` is a probability measure whenever every client distribution is. -/
theorem isProbabilityMeasure_sampleMeasure {T N B : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)] :
    IsProbabilityMeasure (sampleMeasure (T := T) (B := B) D) := by
  have _ := isProbabilityMeasure_stepMeasure (B := B) (D := D)
  unfold sampleMeasure
  infer_instance

section ClientAvgAPI

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [Module ℝ V]

/-- Client average of a constant vector equals that vector when `0 < N`. -/
theorem clientAvg_const (hN : 0 < N) (v : V) :
    clientAvg (fun _ : Fin N ↦ v) = v := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [clientAvg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ N v, smul_smul, inv_mul_cancel₀ hNpos, one_smul]

/-- Client average is additive. -/
theorem clientAvg_add (u v : Fin N → V) :
    clientAvg (fun i ↦ u i + v i) = clientAvg u + clientAvg v := by
  simp [clientAvg, Finset.sum_add_distrib, smul_add]

/-- Client average respects subtraction. -/
theorem clientAvg_sub (u v : Fin N → V) :
    clientAvg (fun i ↦ u i - v i) = clientAvg u - clientAvg v := by
  simp [clientAvg, Finset.sum_sub_distrib, smul_sub]

/-- Client average respects scalar multiplication. -/
theorem clientAvg_smul (a : ℝ) (u : Fin N → V) :
    clientAvg (fun i ↦ a • u i) = a • clientAvg u := by
  rw [clientAvg, ← Finset.smul_sum, smul_comm]
  rfl

/-- Sum of centered client deviations vanishes when `0 < N`. -/
theorem sum_sub_clientAvg (hN : 0 < N) (u : Fin N → V) :
    ∑ i : Fin N, (u i - clientAvg u) = 0 := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ N (clientAvg u)]
  rw [clientAvg, smul_smul, mul_inv_cancel₀ hNpos, one_smul, sub_self]

/-- Average of squared norms decomposes into squared norm of the average plus variance
(Pythagorean identity in any real inner product space). -/
theorem avg_norm_sq_eq_norm_avg_sq_add_var {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (hN : 0 < N) (u : Fin N → W) :
    ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖u i‖ ^ 2 =
      ‖clientAvg u‖ ^ 2 + ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖u i - clientAvg u‖ ^ 2 := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdecomp : ∀ i : Fin N,
      ‖u i‖ ^ 2 = ‖clientAvg u‖ ^ 2 + ‖u i - clientAvg u‖ ^ 2 +
        2 * ⟪clientAvg u, u i - clientAvg u⟫ := fun i ↦ by
    have hsplit : u i = clientAvg u + (u i - clientAvg u) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real]
    ring
  have hcross : ∑ i : Fin N, ⟪clientAvg u, u i - clientAvg u⟫ = 0 := by
    rw [← inner_sum, sum_sub_clientAvg hN u, inner_zero_right]
  calc
    ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖u i‖ ^ 2
        = ((N : ℝ)⁻¹) * ∑ i : Fin N,
            (‖clientAvg u‖ ^ 2 + ‖u i - clientAvg u‖ ^ 2 +
              2 * ⟪clientAvg u, u i - clientAvg u⟫) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hdecomp i
    _ = ((N : ℝ)⁻¹) * (∑ _i : Fin N, ‖clientAvg u‖ ^ 2 +
          ∑ i : Fin N, ‖u i - clientAvg u‖ ^ 2 +
          2 * ∑ i : Fin N, ⟪clientAvg u, u i - clientAvg u⟫) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ‖clientAvg u‖ ^ 2 + ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖u i - clientAvg u‖ ^ 2 := by
          rw [hcross, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add]
          field_simp [hNpos]

/-- Variance is bounded by the second moment around any reference point `v`. -/
theorem avg_norm_sub_avg_sq_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (hN : 0 < N) (u : Fin N → W) (v : W) :
    ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖u i - clientAvg u‖ ^ 2 ≤
      ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖u i - v‖ ^ 2 := by
  have h1 := avg_norm_sq_eq_norm_avg_sq_add_var hN (fun i ↦ u i - v)
  have havg : clientAvg (fun i ↦ u i - v) = clientAvg u - v := by
    rw [clientAvg_sub, clientAvg_const hN v]
  have hsub : ∀ i : Fin N, (u i - v) - clientAvg (fun j ↦ u j - v) = u i - clientAvg u := by
    intro i; rw [havg]; abel
  simp_rw [hsub] at h1
  nlinarith [sq_nonneg ‖clientAvg (fun i ↦ u i - v)‖]

/-- Cauchy-Schwarz / triangle inequality for the squared norm of a finite sum in a normed group:
`‖∑ i ∈ s, u i‖^2 ≤ s.card * ∑ i ∈ s, ‖u i‖^2`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι W : Type*} [NormedAddCommGroup W]
    (s : Finset ι) (u : ι → W) :
    ‖∑ i ∈ s, u i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖u i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, u i‖ ≤ ∑ i ∈ s, ‖u i‖ := norm_sum_le s u
  have h2 : (∑ i ∈ s, ‖u i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖u i‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖u i‖)
    simpa using hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Squared norm of a client average is at most the average of squared norms. -/
theorem norm_clientAvg_sq_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (hN : 0 < N) (u : Fin N → W) :
    ‖clientAvg u‖ ^ 2 ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
  have h := avg_norm_sq_eq_norm_avg_sq_add_var hN u
  have hvar : 0 ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖u i - clientAvg u‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

end ClientAvgAPI

section FedMVRAPI

variable {T N b E : ℕ} {V Ξ : Type*} [NormedAddCommGroup V] [Module ℝ V]

/-- `fedMVR` at time `0` equals `fedMVRInit`. -/
@[simp]
theorem fedMVR_zero (hE : 0 < E) (g : Fin N → V → Ξ → V) (η β : ℕ → ℝ) (x₀ : V)
    (ξ : SampleSpace T N (b * E) Ξ) :
    fedMVR hE g η β x₀ ξ 0 = fedMVRInit g x₀ (ξ 0) := by
  rw [fedMVR]

/-- `fedMVR` at time `t + 1` for `t < T` applies `fedMVRStep`. -/
theorem fedMVR_succ (hE : 0 < E) (g : Fin N → V → Ξ → V) (η β : ℕ → ℝ) (x₀ : V)
    (ξ : SampleSpace T N (b * E) Ξ) {t : ℕ} (ht : t < T) :
    fedMVR hE g η β x₀ ξ (t + 1) =
      fedMVRStep hE g (η t) (β t) t (fedMVR hE g η β x₀ ξ t) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩) := by
  simp [fedMVR, ht]

/-- `fedMVR` freezes once `t ≥ T`. -/
theorem fedMVR_succ_of_not_lt (hE : 0 < E) (g : Fin N → V → Ξ → V) (η β : ℕ → ℝ) (x₀ : V)
    (ξ : SampleSpace T N (b * E) Ξ) {t : ℕ} (ht : ¬ t < T) :
    fedMVR hE g η β x₀ ξ (t + 1) = fedMVR hE g η β x₀ ξ t := by
  simp [fedMVR, ht]

/-- `fedMVR` at time `t` depends only on sample coordinates `≤ t`. -/
theorem fedMVR_congr (hE : 0 < E) (g : Fin N → V → Ξ → V) (η β : ℕ → ℝ) (x₀ : V)
    {ξ ξ' : SampleSpace T N (b * E) Ξ} (t : ℕ)
    (hξ : ∀ s : Fin (T + 1), (s : ℕ) ≤ t → ξ s = ξ' s) :
    fedMVR hE g η β x₀ ξ t = fedMVR hE g η β x₀ ξ' t := by
  induction t with
  | zero =>
    simp only [fedMVR_zero]
    rw [hξ 0 (le_refl 0)]
  | succ t ih =>
    have ih' := ih fun s hs ↦ hξ s (Nat.le_succ_of_le hs)
    by_cases ht : t < T
    · rw [fedMVR_succ hE g η β x₀ ξ ht, fedMVR_succ hE g η β x₀ ξ' ht, ih',
        hξ ⟨t + 1, Nat.succ_lt_succ ht⟩ (le_refl _)]
    · simp [fedMVR, ht, ih']

/-- Updating coordinate `t + 1` of the sample does not change `fedMVR ... t`. -/
theorem fedMVR_update_succ (hE : 0 < E) (g : Fin N → V → Ξ → V) (η β : ℕ → ℝ) (x₀ : V)
    (ξ : SampleSpace T N (b * E) Ξ) {t : ℕ} (ht : t < T) (z : StepDraw N (b * E) Ξ) :
    fedMVR hE g η β x₀ (Function.update ξ ⟨t + 1, Nat.succ_lt_succ ht⟩ z) t =
      fedMVR hE g η β x₀ ξ t := by
  refine fedMVR_congr hE g η β x₀ t fun s hs ↦ ?_
  have hne : s ≠ ⟨t + 1, Nat.succ_lt_succ ht⟩ := by
    intro heq
    have : (s : ℕ) = t + 1 := congrArg Fin.val heq
    omega
  exact Function.update_of_ne hne z ξ

/-- Initial average iterate equals `x₀` when `0 < N`. -/
theorem avgIter_fedMVRInit (hN : 0 < N) (g : Fin N → V → Ξ → V) (x₀ : V)
    (z₀ : StepDraw N (b * E) Ξ) :
    avgIter (fedMVRInit g x₀ z₀) = x₀ :=
  clientAvg_const hN x₀

/-- Initial iterate consensus error is zero when `0 < N`. -/
theorem iterConsensusErr_fedMVRInit (hN : 0 < N) (g : Fin N → V → Ξ → V) (x₀ : V)
    (z₀ : StepDraw N (b * E) Ξ) :
    iterConsensusErr (fedMVRInit g x₀ z₀) = 0 := by
  rw [iterConsensusErr, avgIter_fedMVRInit hN]
  simp [fedMVRInit]

/-- Initial momentum consensus error is zero when `0 < N`. -/
theorem momConsensusErr_fedMVRInit (hN : 0 < N) (g : Fin N → V → Ξ → V) (x₀ : V)
    (z₀ : StepDraw N (b * E) Ξ) :
    momConsensusErr (fedMVRInit g x₀ z₀) = 0 := by
  have havg : avgMom (fedMVRInit g x₀ z₀) =
      clientAvg fun i ↦ batchGrad g i (b * E) le_rfl x₀ z₀ :=
    clientAvg_const hN _
  rw [momConsensusErr, havg]
  simp [fedMVRInit]

/-- The average iterate always evolves by `ω̄_{t+1} = ω̄_t - η_t d̄_t`, whether or not step `t + 1`
is a synchronization step. -/
theorem avgIter_fedMVRStep (hN : 0 < N) (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℝ) (t : ℕ) (st : FedMVRState N V) (z : StepDraw N (b * E) Ξ) :
    avgIter (fedMVRStep hE g η β t st z) = avgIter st - η • avgMom st := by
  unfold avgIter fedMVRStep
  dsimp only
  split_ifs
  · rw [clientAvg_const hN, clientAvg_sub, clientAvg_smul]
    rfl
  · rw [clientAvg_sub, clientAvg_smul]
    rfl

/-- At a synchronization step `(t + 1) % E = 0`, all clients share the averaged iterate. -/
theorem iter_fedMVRStep_sync (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℝ) {t : ℕ} (hsync : (t + 1) % E = 0) (st : FedMVRState N V)
    (z : StepDraw N (b * E) Ξ) (i : Fin N) :
    (fedMVRStep hE g η β t st z).iter i = avgIter st - η • avgMom st := by
  unfold fedMVRStep
  dsimp only
  simp only [hsync, decide_true, ↓reduceIte]
  rw [clientAvg_sub, clientAvg_smul]
  rfl

/-- At a non-synchronization step `(t + 1) % E ≠ 0`, each client takes a local step
`ω_{t+1}^{(i)} = ω_t^{(i)} - η_t d_t^{(i)}`. -/
theorem iter_fedMVRStep_local (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℝ) {t : ℕ} (hloc : (t + 1) % E ≠ 0) (st : FedMVRState N V)
    (z : StepDraw N (b * E) Ξ) (i : Fin N) :
    (fedMVRStep hE g η β t st z).iter i = st.iter i - η • st.mom i := by
  unfold fedMVRStep
  dsimp only
  simp only [hloc, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- Iterate consensus error vanishes immediately after a synchronization step. -/
theorem iterConsensusErr_fedMVRStep_sync (hN : 0 < N) (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℝ) {t : ℕ} (hsync : (t + 1) % E = 0) (st : FedMVRState N V)
    (z : StepDraw N (b * E) Ξ) :
    iterConsensusErr (fedMVRStep hE g η β t st z) = 0 := by
  simp [iterConsensusErr, avgIter_fedMVRStep hN, iter_fedMVRStep_sync hE g η β hsync]

/-- Momentum consensus error vanishes immediately after a synchronization step. -/
theorem momConsensusErr_fedMVRStep_sync (hN : 0 < N) (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℝ) {t : ℕ} (hsync : (t + 1) % E = 0) (st : FedMVRState N V)
    (z : StepDraw N (b * E) Ξ) :
    momConsensusErr (fedMVRStep hE g η β t st z) = 0 := by
  unfold momConsensusErr avgMom fedMVRStep
  dsimp only
  simp only [hsync, decide_true, ↓reduceIte, clientAvg_const hN, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]

/-- At a non-synchronization step, each client's momentum follows the local STORM update. -/
theorem mom_fedMVRStep_local (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℝ) {t : ℕ} (hloc : (t + 1) % E ≠ 0) (st : FedMVRState N V)
    (z : StepDraw N (b * E) Ξ) (i : Fin N) :
    (fedMVRStep hE g η β t st z).mom i =
      stormDirection β (st.mom i)
        (batchGrad g i b (Nat.le_mul_of_pos_right b hE) (st.iter i - η • st.mom i) z)
        (batchGrad g i b (Nat.le_mul_of_pos_right b hE) (st.iter i) z) := by
  unfold fedMVRStep
  dsimp only
  simp only [hloc, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- The averaged momentum satisfies the averaged STORM update on both local and sync steps. -/
theorem avgMom_fedMVRStep (hN : 0 < N) (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℝ) (t : ℕ) (st : FedMVRState N V) (z : StepDraw N (b * E) Ξ) :
    avgMom (fedMVRStep hE g η β t st z) =
      (1 - β) • avgMom st +
        clientAvg fun i ↦
          if (t + 1) % E = 0 then
            batchGrad g i (b * E) le_rfl ((fedMVRStep hE g η β t st z).iter i) z -
              (1 - β) • batchGrad g i (b * E) le_rfl (st.iter i) z
          else
            batchGrad g i b (Nat.le_mul_of_pos_right b hE)
                ((fedMVRStep hE g η β t st z).iter i) z -
              (1 - β) • batchGrad g i b (Nat.le_mul_of_pos_right b hE) (st.iter i) z := by
  by_cases hsync : (t + 1) % E = 0
  · have hstep : avgMom (fedMVRStep hE g η β t st z) =
        clientAvg fun i ↦
          stormDirection β (st.mom i)
            (batchGrad g i (b * E) le_rfl ((fedMVRStep hE g η β t st z).iter i) z)
            (batchGrad g i (b * E) le_rfl (st.iter i) z) := by
      unfold avgMom fedMVRStep
      dsimp only
      simp only [hsync, decide_true, ↓reduceIte, clientAvg_const hN]
    rw [hstep]
    simp only [hsync, ↓reduceIte, stormDirection]
    have heq : (fun i ↦
        batchGrad g i (b * E) le_rfl ((fedMVRStep hE g η β t st z).iter i) z +
          (1 - β) • (st.mom i - batchGrad g i (b * E) le_rfl (st.iter i) z)) =
        fun i ↦ (1 - β) • st.mom i +
          (batchGrad g i (b * E) le_rfl ((fedMVRStep hE g η β t st z).iter i) z -
            (1 - β) • batchGrad g i (b * E) le_rfl (st.iter i) z) := by
      ext i; rw [smul_sub]; abel
    rw [heq, clientAvg_add, clientAvg_smul]
    rfl
  · have hstep : avgMom (fedMVRStep hE g η β t st z) =
        clientAvg fun i ↦
          stormDirection β (st.mom i)
            (batchGrad g i b (Nat.le_mul_of_pos_right b hE)
              ((fedMVRStep hE g η β t st z).iter i) z)
            (batchGrad g i b (Nat.le_mul_of_pos_right b hE) (st.iter i) z) := by
      unfold avgMom fedMVRStep
      dsimp only
      simp only [hsync, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hstep]
    simp only [hsync, ↓reduceIte, stormDirection]
    have heq : (fun i ↦
        batchGrad g i b (Nat.le_mul_of_pos_right b hE)
            ((fedMVRStep hE g η β t st z).iter i) z +
          (1 - β) • (st.mom i -
            batchGrad g i b (Nat.le_mul_of_pos_right b hE) (st.iter i) z)) =
        fun i ↦ (1 - β) • st.mom i +
          (batchGrad g i b (Nat.le_mul_of_pos_right b hE)
              ((fedMVRStep hE g η β t st z).iter i) z -
            (1 - β) • batchGrad g i b (Nat.le_mul_of_pos_right b hE) (st.iter i) z) := by
      ext i; rw [smul_sub]; abel
    rw [heq, clientAvg_add, clientAvg_smul]
    rfl

/-- Note: the client iterate at step `t + 1` depends only on `st`, not on the fresh draw `z`. -/
theorem iter_fedMVRStep_indep_draw (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℝ) (t : ℕ) (st : FedMVRState N V) (z z' : StepDraw N (b * E) Ξ) :
    (fedMVRStep hE g η β t st z).iter = (fedMVRStep hE g η β t st z').iter := by
  unfold fedMVRStep
  rfl

/-- Exact client displacement identity on a local step (`(t + 1) % E ≠ 0`):
`(1 / N) ∑_i ‖ω_{t+1}^{(i)} - ω_t^{(i)}‖^2 = η^2 ‖d̄_t‖^2 + η^2 Δ_t^d`. -/
theorem displacement_sq_fedMVRStep_local {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (hN : 0 < N) (hE : 0 < E) (g : Fin N → W → Ξ → W)
    (η β : ℝ) {t : ℕ} (hloc : (t + 1) % E ≠ 0) (st : FedMVRState N W)
    (z : StepDraw N (b * E) Ξ) :
    ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(fedMVRStep hE g η β t st z).iter i - st.iter i‖ ^ 2 =
      η ^ 2 * ‖avgMom st‖ ^ 2 + η ^ 2 * momConsensusErr st := by
  have hdiff : ∀ i : Fin N,
      ‖(fedMVRStep hE g η β t st z).iter i - st.iter i‖ ^ 2 = η ^ 2 * ‖st.mom i‖ ^ 2 := by
    intro i
    rw [iter_fedMVRStep_local hE g η β hloc st z i, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hdiff]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ℝ)⁻¹) (η ^ 2), mul_assoc,
    avg_norm_sq_eq_norm_avg_sq_add_var hN st.mom]
  simp only [avgMom, momConsensusErr]
  ring

/-- Exact client displacement identity on a synchronization step (`(t + 1) % E = 0`):
`(1 / N) ∑_i ‖ω_{t+1}^{(i)} - ω_t^{(i)}‖^2 = Δ_t^ω + η^2 ‖d̄_t‖^2`. -/
theorem displacement_sq_fedMVRStep_sync {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (hN : 0 < N) (hE : 0 < E) (g : Fin N → W → Ξ → W)
    (η β : ℝ) {t : ℕ} (hsync : (t + 1) % E = 0) (st : FedMVRState N W)
    (z : StepDraw N (b * E) Ξ) :
    ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(fedMVRStep hE g η β t st z).iter i - st.iter i‖ ^ 2 =
      iterConsensusErr st + η ^ 2 * ‖avgMom st‖ ^ 2 := by
  have hdiff : ∀ i : Fin N,
      (fedMVRStep hE g η β t st z).iter i - st.iter i =
        (-(η • avgMom st)) + (avgIter st - st.iter i) := by
    intro i
    rw [iter_fedMVRStep_sync hE g η β hsync st z i]
    abel
  have hsq : ∀ i : Fin N,
      ‖(fedMVRStep hE g η β t st z).iter i - st.iter i‖ ^ 2 =
        η ^ 2 * ‖avgMom st‖ ^ 2 + ‖st.iter i - avgIter st‖ ^ 2 +
          2 * ⟪-(η • avgMom st), avgIter st - st.iter i⟫ := by
    intro i
    rw [hdiff i, norm_add_sq_real, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_sub_rev]
    ring
  have hcross : ∑ i : Fin N, ⟪-(η • avgMom st), avgIter st - st.iter i⟫ = 0 := by
    rw [← inner_sum]
    have h0 : ∑ i : Fin N, (avgIter st - st.iter i) = 0 := by
      have := sum_sub_clientAvg hN st.iter
      have hneg : ∑ i : Fin N, (avgIter st - st.iter i) =
          -∑ i : Fin N, (st.iter i - clientAvg st.iter) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by unfold avgIter; abel
      rw [hneg, this, neg_zero]
    rw [h0, inner_zero_right]
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [hsq]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold iterConsensusErr
  field_simp [hNpos]
  ring

/-- Characterization of the STORM variance-reduced direction `stormDirection`. -/
theorem stormDirection_eq (β : ℝ) (dPrev gCurr gPrev : V) :
    stormDirection β dPrev gCurr gPrev = gCurr + (1 - β) • (dPrev - gPrev) := rfl

/-- Product-measure formula for `stepMeasure`. -/
theorem stepMeasure_eq {B : ℕ} [MeasurableSpace Ξ] (D : Fin N → Measure Ξ) :
    stepMeasure (B := B) D = Measure.pi fun p : Fin N × Fin B ↦ D p.1 := rfl

/-- Product-measure formula for `sampleMeasure`. -/
theorem sampleMeasure_eq {B : ℕ} [MeasurableSpace Ξ] (D : Fin N → Measure Ξ) :
    sampleMeasure (T := T) (B := B) D =
      Measure.pi fun _ : Fin (T + 1) ↦ stepMeasure (B := B) D := rfl

/-- Mini-batch gradient average formula for `batchGrad`. -/
theorem batchGrad_eq {B : ℕ} (g : Fin N → V → Ξ → V) (i : Fin N) (m : ℕ) (hm : m ≤ B)
    (x : V) (z : StepDraw N B Ξ) :
    batchGrad g i m hm x z = ((m : ℝ)⁻¹) • ∑ r : Fin m, g i x (z (i, Fin.castLE hm r)) := rfl

/-- Client average formula for `clientAvg`. -/
theorem clientAvg_eq (u : Fin N → V) :
    clientAvg u = ((N : ℝ)⁻¹) • ∑ i : Fin N, u i := rfl

/-- Initial iterate of every client in `fedMVRInit`. -/
theorem iter_fedMVRInit (g : Fin N → V → Ξ → V) (x₀ : V) (z₀ : StepDraw N (b * E) Ξ)
    (i : Fin N) :
    (fedMVRInit g x₀ z₀).iter i = x₀ := rfl

/-- Initial momentum of every client in `fedMVRInit`. -/
theorem mom_fedMVRInit (g : Fin N → V → Ξ → V) (x₀ : V) (z₀ : StepDraw N (b * E) Ξ)
    (i : Fin N) :
    (fedMVRInit g x₀ z₀).mom i =
      clientAvg fun j ↦ batchGrad g j (b * E) le_rfl x₀ z₀ := rfl

/-- Initial average momentum of `fedMVRInit` when `0 < N`. -/
theorem avgMom_fedMVRInit (hN : 0 < N) (g : Fin N → V → Ξ → V) (x₀ : V)
    (z₀ : StepDraw N (b * E) Ξ) :
    avgMom (fedMVRInit g x₀ z₀) =
      clientAvg fun j ↦ batchGrad g j (b * E) le_rfl x₀ z₀ :=
  clientAvg_const hN _

/-- At a synchronization step `(t + 1) % E = 0`, every client receives the client-averaged
STORM momentum. -/
theorem mom_fedMVRStep_sync (hE : 0 < E) (g : Fin N → V → Ξ → V)
    (η β : ℝ) {t : ℕ} (hsync : (t + 1) % E = 0) (st : FedMVRState N V)
    (z : StepDraw N (b * E) Ξ) (i : Fin N) :
    (fedMVRStep hE g η β t st z).mom i =
      clientAvg fun j ↦
        stormDirection β (st.mom j)
          (batchGrad g j (b * E) le_rfl ((fedMVRStep hE g η β t st z).iter j) z)
          (batchGrad g j (b * E) le_rfl (st.iter j) z) := by
  unfold fedMVRStep
  dsimp only
  simp only [hsync, decide_true, ↓reduceIte]

/-- Client-averaged iterate formula `avgIter`. -/
theorem avgIter_eq (st : FedMVRState N V) : avgIter st = clientAvg st.iter := rfl

/-- Client-averaged momentum formula `avgMom`. -/
theorem avgMom_eq (st : FedMVRState N V) : avgMom st = clientAvg st.mom := rfl

/-- Client-averaged true gradient formula `avgTrueGrad`. -/
theorem avgTrueGrad_eq (gradF : Fin N → V → V) (st : FedMVRState N V) :
    avgTrueGrad gradF st = clientAvg fun i ↦ gradF i (st.iter i) := rfl

/-- Global gradient estimation error formula `gradError`. -/
theorem gradError_eq (gradF : Fin N → V → V) (st : FedMVRState N V) :
    gradError gradF st = avgMom st - avgTrueGrad gradF st := rfl

/-- Iterate consensus error formula `iterConsensusErr`. -/
theorem iterConsensusErr_eq (st : FedMVRState N V) :
    iterConsensusErr st = ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖st.iter i - avgIter st‖ ^ 2 := rfl

/-- Momentum consensus error formula `momConsensusErr`. -/
theorem momConsensusErr_eq (st : FedMVRState N V) :
    momConsensusErr st = ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖st.mom i - avgMom st‖ ^ 2 := rfl

/-- Nonnegativity of `momConsensusErr`. -/
theorem momConsensusErr_nonneg (st : FedMVRState N V) : 0 ≤ momConsensusErr st :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end FedMVRAPI

/-- Formula for the uniform global objective `globalObjective`. -/
theorem globalObjective_apply {N : ℕ} {V : Type*} {F : Fin N → V → ℝ} (x : V) :
    globalObjective F x = ((N : ℝ)⁻¹) * ∑ i : Fin N, F i x := rfl

/-- Formula for the uniform global gradient `globalGrad`. -/
theorem globalGrad_apply {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {gradF : Fin N → V → V} (x : V) :
    globalGrad gradF x = ((N : ℝ)⁻¹) • ∑ i : Fin N, gradF i x := rfl

/-- Characterization of squared-gradient `ε`-stationarity `IsSqEpsStationary`. -/
theorem isSqEpsStationary_iff {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    {μ : Measure Ω} {ε : ℝ} {gradF : V → V} {X : Ω → V} :
    IsSqEpsStationary μ ε gradF X ↔ ∫ ω, ‖gradF (X ω)‖ ^ 2 ∂μ ≤ ε := Iff.rfl

end ParametersAndAlgorithm

end Papers.arxiv_2412_11660
