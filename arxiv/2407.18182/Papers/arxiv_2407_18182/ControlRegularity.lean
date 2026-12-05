module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalCovering
public import PaperLib.Optimization.VariationalAnalysis.CompositeProximal
public import PaperLib.Probability.EmpiricalProcess.HilbertChainingExt
public import Papers.arxiv_2407_18182.GradientRegularity

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral

/-!
# Control Regularity via Gradient Regularity and Proximal Covering Bounds

Deterministic compact control-regularity set $\mathcal{C}$, proximal-gradient criticality
measures $\chi$ and $\widehat{\chi}_N$, stationary and optimal control predicates, and all four
parts of the control regularity theorem (diameter bound, metric covering and binary entropy
bounds, Dudley entropy integral bound, and containment of population and SAA critical points and
minimizers) for Melnikov and Milz (`arXiv:2407.18182v2`, Section 5 and Section 1.1), formalized
under standard Lean axioms.

## Main declarations

- Deterministic control-regularity set (`(5.1)`): `criticalControlSet`, `criticalControlSet_def`,
  `mem_criticalControlSet_iff`, `criticalControlSet_subset_effectiveDomain`,
  `nonempty_criticalControlSet`, `isCompact_criticalControlSet`, `isClosed_criticalControlSet`.
- Criticality measures & stationarity predicates: `trueCriticality`, `saaCriticality`,
  `IsCriticalPoint`, `IsSAACriticalPoint`, `isCriticalPoint_iff_neg_mem_subdifferential`,
  `isCriticalPoint_iff_eq_proximalOp_inv_alpha`, `isSAACriticalPoint_iff_neg_mem_subdifferential`,
  `isSAACriticalPoint_iff_eq_proximalOp_inv_alpha`, `isCriticalPoint_of_isLocalMinOn`,
  `isCriticalPoint_of_isMinOn`, `isSAACriticalPoint_of_isLocalMinOn`,
  `isSAACriticalPoint_of_isMinOn`.
- Control regularity theorem (`\label{thm:controlregularity}` (a)–(d)):
  `diam_criticalControlSet_le`, `coveringNumber_criticalControlSet_lt_top`,
  `coveringNumber_criticalControlSet_le`, `logb_coveringNumber_criticalControlSet_le`,
  `entropyIntegral_criticalControlSet_le`, `mem_criticalControlSet_of_isCriticalPoint`,
  `mem_criticalControlSet_of_isLocalMinOn`, `mem_criticalControlSet_of_isMinOn`,
  `mem_criticalControlSet_of_isSAACriticalPoint`, `mem_criticalControlSet_of_isSAALocalMinOn`,
  `mem_criticalControlSet_of_isSAAMinOn`, `controlRegularity_theorem`,
  `exists_initial_bound_controlRegularity`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`):
`\label{eq:truecriticalitymeausre}`, and
`\label{thm:controlregularity}`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2407_18182

/-! ### 1. Deterministic Control Regularity Set $\mathcal{C}$ -/

section CriticalControlSet

/-- Deterministic control regularity set
$\mathcal{C} :=
\mathrm{prox}_{(1/\alpha)\psi_\alpha}(-(1/\alpha)\overline{\mathbb{B}}_{W_1^2}(0; R))$
in `ControlSpace m`. -/
noncomputable def criticalControlSet (m : ℕ) (ψ : ControlSpace m → EReal) (α R : ℝ) :
    Set (ControlSpace m) :=
  VariationalAnalysis.proximalOp (VariationalAnalysis.shiftedPotential ψ α)
      (Real.toNNReal (1 / α)) ''
    ((-(1 / α)) • MeasureTheory.w12BallInL2 m R)

theorem criticalControlSet_def (m : ℕ) (ψ : ControlSpace m → EReal) (α R : ℝ) :
    criticalControlSet m ψ α R =
      VariationalAnalysis.proximalOp (VariationalAnalysis.shiftedPotential ψ α)
          (Real.toNNReal (1 / α)) ''
        ((-(1 / α)) • MeasureTheory.w12BallInL2 m R) := by rfl

@[simp, grind =]
theorem mem_criticalControlSet_iff {m : ℕ} {ψ : ControlSpace m → EReal} {α R : ℝ}
    {u : ControlSpace m} :
    u ∈ criticalControlSet m ψ α R ↔
      ∃ w ∈ MeasureTheory.w12BallInL2 m R,
        VariationalAnalysis.proximalOp (VariationalAnalysis.shiftedPotential ψ α)
          (Real.toNNReal (1 / α)) (-(1 / α) • w) = u := by
  simp only [criticalControlSet_def, Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨-(1 / α) • w, ⟨w, hw, rfl⟩, rfl⟩

/-- The rescaled proximal map $w \mapsto \mathrm{prox}_{(1/\alpha)\psi_\alpha}(-(1/\alpha) w)$
is $(1/\alpha)$-Lipschitz on `ControlSpace m`. -/
theorem lipschitzWith_proximalOp_shiftedPotential_neg_inv_alpha {m : ℕ}
    {ψ : ControlSpace m → EReal} {α : ℝ}
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α) :
    LipschitzWith (Real.toNNReal (1 / α))
      (fun w : ControlSpace m ↦
        VariationalAnalysis.proximalOp (VariationalAnalysis.shiftedPotential ψ α)
          (Real.toNNReal (1 / α)) (-(1 / α) • w)) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (1 / α) (one_div_pos.mpr hψ_sc.alpha_pos).le]
  exact VariationalAnalysis.dist_proximalOp_shiftedPotential_inv_alpha_le
    hψ_prop hψ_lsc hψ_sc w₁ w₂

private lemma criticalControlSet_eq_image_rescaled_prox (m : ℕ) (ψ : ControlSpace m → EReal)
    (α R : ℝ) :
    criticalControlSet m ψ α R =
      (fun w : ControlSpace m ↦
        VariationalAnalysis.proximalOp (VariationalAnalysis.shiftedPotential ψ α)
          (Real.toNNReal (1 / α)) (-(1 / α) • w)) '' MeasureTheory.w12BallInL2 m R := by
  ext u
  simp [mem_criticalControlSet_iff]

/-- Every element of `criticalControlSet m ψ α R` belongs to
`VariationalAnalysis.effectiveDomain ψ` when $\psi$ is proper, lower semicontinuous, and
$\alpha$-strongly convex. -/
theorem criticalControlSet_subset_effectiveDomain {m : ℕ} {ψ : ControlSpace m → EReal} {α R : ℝ}
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α) :
    criticalControlSet m ψ α R ⊆ VariationalAnalysis.effectiveDomain ψ := by
  rintro u hu
  obtain ⟨w, -, rfl⟩ := mem_criticalControlSet_iff.mp hu
  have hγ_pos : 0 < Real.toNNReal (1 / α) :=
    Real.toNNReal_pos.mpr (one_div_pos.mpr hψ_sc.alpha_pos)
  exact VariationalAnalysis.proximalOp_shiftedPotential_mem_effectiveDomain
    hψ_prop hψ_lsc hψ_sc hγ_pos (-(1 / α) • w)

/-- Nonemptiness of `criticalControlSet m ψ α R` whenever $0 \le R$. -/
theorem nonempty_criticalControlSet {m : ℕ} {ψ : ControlSpace m → EReal} {α R : ℝ}
    (hR : 0 ≤ R) : (criticalControlSet m ψ α R).Nonempty :=
  ⟨_, mem_criticalControlSet_iff.mpr ⟨0, MeasureTheory.zero_mem_w12BallInL2 hR, rfl⟩⟩

/-- Compactness of `criticalControlSet m ψ α R` in `ControlSpace m` via Rellich--Kondrachov
compactness of `MeasureTheory.w12BallInL2` and Lipschitz continuity of the proximal operator. -/
theorem isCompact_criticalControlSet {m : ℕ} {ψ : ControlSpace m → EReal} {α R : ℝ}
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α) :
    IsCompact (criticalControlSet m ψ α R) := by
  rw [criticalControlSet_eq_image_rescaled_prox]
  exact (MeasureTheory.isCompact_w12BallInL2 m R).image
    (lipschitzWith_proximalOp_shiftedPotential_neg_inv_alpha hψ_prop hψ_lsc hψ_sc).continuous

/-- Norm closedness of `criticalControlSet m ψ α R` in `ControlSpace m`. -/
theorem isClosed_criticalControlSet {m : ℕ} {ψ : ControlSpace m → EReal} {α R : ℝ}
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α) :
    IsClosed (criticalControlSet m ψ α R) :=
  (isCompact_criticalControlSet hψ_prop hψ_lsc hψ_sc).isClosed

/-- At radius $R = 0$, `criticalControlSet m ψ α 0` collapses to a singleton. -/
theorem criticalControlSet_zero_radius (m : ℕ) (ψ : ControlSpace m → EReal) (α : ℝ) :
    criticalControlSet m ψ α 0 =
      {VariationalAnalysis.proximalOp (VariationalAnalysis.shiftedPotential ψ α)
        (Real.toNNReal (1 / α)) 0} := by
  rw [criticalControlSet_eq_image_rescaled_prox, MeasureTheory.w12BallInL2_zero_radius,
    Set.image_singleton, smul_zero]

end CriticalControlSet

/-! ### 2. Criticality Measures and Stationarity Predicates -/

section CriticalityMeasures

/-- Population proximal-gradient criticality measure
$\chi(u) := \|u - \mathrm{prox}_{\psi_\alpha}(u - \nabla g(u) - \alpha u)\|_{L^2}$
for the risk-neutral optimal control problem. -/
noncomputable def trueCriticality {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (P : MeasureTheory.Measure Ω) (ξ : Ω → Ξ) (u : ControlSpace m) : ℝ :=
  VariationalAnalysis.compositeCriticality ψ α
    (VariationalAnalysis.relGateauxGrad (expectedReducedCost f₀ f₁ F x₀ P ξ)
      (lInftyOpenBall m (2 * rψ)) u)
    u

theorem trueCriticality_def {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (P : MeasureTheory.Measure Ω) (ξ : Ω → Ξ) :
    trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ = fun u ↦
      VariationalAnalysis.compositeCriticality ψ α
        (VariationalAnalysis.relGateauxGrad (expectedReducedCost f₀ f₁ F x₀ P ξ)
          (lInftyOpenBall m (2 * rψ)) u)
        u := by rfl

@[simp, grind =]
theorem trueCriticality_apply {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (P : MeasureTheory.Measure Ω) (ξ : Ω → Ξ) (u : ControlSpace m) :
    trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ u =
      VariationalAnalysis.compositeCriticality ψ α
        (VariationalAnalysis.relGateauxGrad (expectedReducedCost f₀ f₁ F x₀ P ξ)
          (lInftyOpenBall m (2 * rψ)) u)
        u := by rfl

/-- Nonnegativity of `trueCriticality`. -/
theorem trueCriticality_nonneg {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (P : MeasureTheory.Measure Ω) (ξ : Ω → Ξ) (u : ControlSpace m) :
    0 ≤ trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ u :=
  VariationalAnalysis.compositeCriticality_nonneg _ _ _ _

/-- Sample-average approximation (SAA) proximal-gradient criticality measure
$\widehat{\chi}_N(u, \omega) :=
\|u - \mathrm{prox}_{\psi_\alpha}(u - \nabla \widehat{g}_N(u, \omega) - \alpha u)\|_{L^2}$. -/
noncomputable def saaCriticality {n m N : ℕ} {Ω Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (ξ : Fin N → Ω → Ξ) (ω : Ω) (u : ControlSpace m) : ℝ :=
  VariationalAnalysis.compositeCriticality ψ α
    (VariationalAnalysis.relGateauxGrad (saaReducedCost f₀ f₁ F x₀ ξ ω)
      (lInftyOpenBall m (2 * rψ)) u)
    u

theorem saaCriticality_def {n m N : ℕ} {Ω Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (ξ : Fin N → Ω → Ξ) (ω : Ω) :
    saaCriticality f₀ f₁ F x₀ ψ α rψ ξ ω = fun u ↦
      VariationalAnalysis.compositeCriticality ψ α
        (VariationalAnalysis.relGateauxGrad (saaReducedCost f₀ f₁ F x₀ ξ ω)
          (lInftyOpenBall m (2 * rψ)) u)
        u := by rfl

@[simp, grind =]
theorem saaCriticality_apply {n m N : ℕ} {Ω Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (ξ : Fin N → Ω → Ξ) (ω : Ω) (u : ControlSpace m) :
    saaCriticality f₀ f₁ F x₀ ψ α rψ ξ ω u =
      VariationalAnalysis.compositeCriticality ψ α
        (VariationalAnalysis.relGateauxGrad (saaReducedCost f₀ f₁ F x₀ ξ ω)
          (lInftyOpenBall m (2 * rψ)) u)
        u := by rfl

/-- Nonnegativity of `saaCriticality`. -/
theorem saaCriticality_nonneg {n m N : ℕ} {Ω Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (ξ : Fin N → Ω → Ξ) (ω : Ω) (u : ControlSpace m) :
    0 ≤ saaCriticality f₀ f₁ F x₀ ψ α rψ ξ ω u :=
  VariationalAnalysis.compositeCriticality_nonneg _ _ _ _

/-- Critical point predicate for the risk-neutral control problem: $u \in \mathrm{dom}(\psi)$
with $\chi(u) = 0$. -/
def IsCriticalPoint {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (P : MeasureTheory.Measure Ω) (ξ : Ω → Ξ) (u : ControlSpace m) : Prop :=
  u ∈ VariationalAnalysis.effectiveDomain ψ ∧ trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ u = 0

theorem isCriticalPoint_def {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (P : MeasureTheory.Measure Ω) (ξ : Ω → Ξ) (u : ControlSpace m) :
    IsCriticalPoint f₀ f₁ F x₀ ψ α rψ P ξ u =
      (u ∈ VariationalAnalysis.effectiveDomain ψ ∧
        trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ u = 0) := by rfl

@[simp, grind =]
theorem isCriticalPoint_iff {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω]
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
    {ψ : ControlSpace m → EReal} {α rψ : ℝ}
    {P : MeasureTheory.Measure Ω} {ξ : Ω → Ξ} {u : ControlSpace m} :
    IsCriticalPoint f₀ f₁ F x₀ ψ α rψ P ξ u ↔
      u ∈ VariationalAnalysis.effectiveDomain ψ ∧
        trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ u = 0 := by rw [isCriticalPoint_def]

/-- Critical point predicate for the SAA control problem at sample $\omega$:
$u \in \mathrm{dom}(\psi)$ with $\widehat{\chi}_N(u, \omega) = 0$. -/
def IsSAACriticalPoint {n m N : ℕ} {Ω Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (ξ : Fin N → Ω → Ξ) (ω : Ω) (u : ControlSpace m) : Prop :=
  u ∈ VariationalAnalysis.effectiveDomain ψ ∧ saaCriticality f₀ f₁ F x₀ ψ α rψ ξ ω u = 0

theorem isSAACriticalPoint_def {n m N : ℕ} {Ω Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n)
    (ψ : ControlSpace m → EReal) (α rψ : ℝ)
    (ξ : Fin N → Ω → Ξ) (ω : Ω) (u : ControlSpace m) :
    IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω u =
      (u ∈ VariationalAnalysis.effectiveDomain ψ ∧
        saaCriticality f₀ f₁ F x₀ ψ α rψ ξ ω u = 0) := by rfl

@[simp, grind =]
theorem isSAACriticalPoint_iff {n m N : ℕ} {Ω Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
    {ψ : ControlSpace m → EReal} {α rψ : ℝ}
    {ξ : Fin N → Ω → Ξ} {ω : Ω} {u : ControlSpace m} :
    IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω u ↔
      u ∈ VariationalAnalysis.effectiveDomain ψ ∧
        saaCriticality f₀ f₁ F x₀ ψ α rψ ξ ω u = 0 := by rw [isSAACriticalPoint_def]

section StationarityEquivalences

variable {n m N : ℕ} {Ω Ξ : Type*}
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {ψ : ControlSpace m → EReal} {α rψ : ℝ}

/-- Subdifferential equivalence for `IsCriticalPoint`:
`IsCriticalPoint ... u ↔ -∇g(u) ∈ ∂ψ(u)`. -/
theorem isCriticalPoint_iff_neg_mem_subdifferential [MeasurableSpace Ω]
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (P : MeasureTheory.Measure Ω) (ξ : Ω → Ξ) (u : ControlSpace m) :
    IsCriticalPoint f₀ f₁ F x₀ ψ α rψ P ξ u ↔
      -VariationalAnalysis.relGateauxGrad (expectedReducedCost f₀ f₁ F x₀ P ξ)
        (lInftyOpenBall m (2 * rψ)) u ∈
          TauCeti.subdifferential (innerₗ (ControlSpace m)) ψ u := by
  rw [isCriticalPoint_iff, trueCriticality_apply,
    VariationalAnalysis.compositeCriticality_eq_zero_iff hψ_prop hψ_lsc hψ_sc]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨VariationalAnalysis.mem_effectiveDomain_of_mem_subdifferential h,
    VariationalAnalysis.mem_effectiveDomain_of_mem_subdifferential h, h⟩⟩

/-- Inverse-curvature proximal fixed-point equivalence for `IsCriticalPoint`:
`IsCriticalPoint ... u ↔ u = prox_{(1/α)ψ_α}(-(1/α) ∇g(u))`. -/
theorem isCriticalPoint_iff_eq_proximalOp_inv_alpha [MeasurableSpace Ω]
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (P : MeasureTheory.Measure Ω) (ξ : Ω → Ξ) (u : ControlSpace m) :
    IsCriticalPoint f₀ f₁ F x₀ ψ α rψ P ξ u ↔
      u = VariationalAnalysis.proximalOp (VariationalAnalysis.shiftedPotential ψ α)
        (Real.toNNReal (1 / α))
        (-(1 / α) • VariationalAnalysis.relGateauxGrad
          (expectedReducedCost f₀ f₁ F x₀ P ξ) (lInftyOpenBall m (2 * rψ)) u) :=
  (isCriticalPoint_iff_neg_mem_subdifferential hψ_prop hψ_lsc hψ_sc P ξ u).trans
    (VariationalAnalysis.neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential_inv_alpha
      hψ_prop hψ_lsc hψ_sc)

/-- Subdifferential equivalence for `IsSAACriticalPoint`:
`IsSAACriticalPoint ... u ↔ -∇ĝ_N(u, ω) ∈ ∂ψ(u)`. -/
theorem isSAACriticalPoint_iff_neg_mem_subdifferential
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (ξ : Fin N → Ω → Ξ) (ω : Ω) (u : ControlSpace m) :
    IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω u ↔
      -VariationalAnalysis.relGateauxGrad (saaReducedCost f₀ f₁ F x₀ ξ ω)
        (lInftyOpenBall m (2 * rψ)) u ∈
          TauCeti.subdifferential (innerₗ (ControlSpace m)) ψ u := by
  rw [isSAACriticalPoint_iff, saaCriticality_apply,
    VariationalAnalysis.compositeCriticality_eq_zero_iff hψ_prop hψ_lsc hψ_sc]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨VariationalAnalysis.mem_effectiveDomain_of_mem_subdifferential h,
    VariationalAnalysis.mem_effectiveDomain_of_mem_subdifferential h, h⟩⟩

/-- Inverse-curvature proximal fixed-point equivalence for `IsSAACriticalPoint`:
`IsSAACriticalPoint ... u ↔ u = prox_{(1/α)ψ_α}(-(1/α) ∇ĝ_N(u, ω))`. -/
theorem isSAACriticalPoint_iff_eq_proximalOp_inv_alpha
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (ξ : Fin N → Ω → Ξ) (ω : Ω) (u : ControlSpace m) :
    IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω u ↔
      u = VariationalAnalysis.proximalOp (VariationalAnalysis.shiftedPotential ψ α)
        (Real.toNNReal (1 / α))
        (-(1 / α) • VariationalAnalysis.relGateauxGrad
          (saaReducedCost f₀ f₁ F x₀ ξ ω) (lInftyOpenBall m (2 * rψ)) u) :=
  (isSAACriticalPoint_iff_neg_mem_subdifferential hψ_prop hψ_lsc hψ_sc ξ ω u).trans
    (VariationalAnalysis.neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential_inv_alpha
      hψ_prop hψ_lsc hψ_sc)

end StationarityEquivalences

section OptimalityToCriticality

variable {n m N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' α rψ : ℝ}

private lemma effectiveDomain_subset_lInftyOpenBall_two
    (hψ : IsBoundedControlRegularizer ψ rψ) :
    VariationalAnalysis.effectiveDomain ψ ⊆ lInftyOpenBall m (2 * rψ) :=
  (VariationalAnalysis.effectiveDomain_eq_setOf_ne_top ψ ▸ hψ.setOf_ne_top_subset).trans
    (lInftyClosedBall_subset_lInftyOpenBall (show rψ < 2 * rψ by linarith [hψ.rψ_pos]))

section PopulationOptimality

variable [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}

/-- First-order necessary condition: every local minimizer of the population composite problem on
`effectiveDomain ψ` is a critical point (`IsCriticalPoint`). -/
theorem isCriticalPoint_of_isLocalMinOn [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ)
    (hmin : IsLocalMinOn
      (VariationalAnalysis.compositeObj (expectedReducedCost f₀ f₁ F x₀ P ξ) ψ)
      (VariationalAnalysis.effectiveDomain ψ) u) :
    IsCriticalPoint f₀ f₁ F x₀ ψ α rψ P ξ u := by
  have hg : VariationalAnalysis.HasRelGateauxGradAt (expectedReducedCost f₀ f₁ F x₀ P ξ)
      (lInftyOpenBall m (2 * rψ))
      (VariationalAnalysis.relGateauxGrad (expectedReducedCost f₀ f₁ F x₀ P ξ)
        (lInftyOpenBall m (2 * rψ)) u) u := by
    rw [relGateauxGrad_expectedReducedCost_eq hψ hX hR hx₀ hξ hint₀ hu]
    exact hasRelGateauxGradAt_expectedReducedCost hψ hX hR hx₀ hξ hint₀ hu
  have hsub := VariationalAnalysis.neg_mem_subdifferential_of_isLocalMinOn_compositeObj
    hψ_sc (effectiveDomain_subset_lInftyOpenBall_two hψ) hu hmin hg
  exact (isCriticalPoint_iff_neg_mem_subdifferential hψ_prop hψ_lsc hψ_sc P ξ u).mpr hsub

/-- First-order necessary condition: every global minimizer of the population composite problem on
`effectiveDomain ψ` is a critical point (`IsCriticalPoint`). -/
theorem isCriticalPoint_of_isMinOn [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P)
    {u : ControlSpace m}
    (hmin : IsMinOn
      (VariationalAnalysis.compositeObj (expectedReducedCost f₀ f₁ F x₀ P ξ) ψ)
      (VariationalAnalysis.effectiveDomain ψ) u) :
    IsCriticalPoint f₀ f₁ F x₀ ψ α rψ P ξ u := by
  obtain ⟨z, hz⟩ := hψ_prop.nonempty_effectiveDomain
  have hu : u ∈ VariationalAnalysis.effectiveDomain ψ :=
    VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mpr
      (VariationalAnalysis.compositeObj_ne_top_iff.mp
        (ne_top_of_le_ne_top
          (VariationalAnalysis.compositeObj_ne_top_iff.mpr
            (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hz))
          (hmin hz)))
  exact isCriticalPoint_of_isLocalMinOn hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀ hξ hint₀ hu
    hmin.isLocalMinOn

end PopulationOptimality

/-- First-order necessary condition: every local minimizer of the SAA composite problem on
`effectiveDomain ψ` is an SAA critical point (`IsSAACriticalPoint`). -/
theorem isSAACriticalPoint_of_isLocalMinOn
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (ξ : Fin N → Ω → Ξ) (ω : Ω)
    {u : ControlSpace m} (hu : u ∈ VariationalAnalysis.effectiveDomain ψ)
    (hmin : IsLocalMinOn
      (VariationalAnalysis.compositeObj (saaReducedCost f₀ f₁ F x₀ ξ ω) ψ)
      (VariationalAnalysis.effectiveDomain ψ) u) :
    IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω u := by
  have hg : VariationalAnalysis.HasRelGateauxGradAt (saaReducedCost f₀ f₁ F x₀ ξ ω)
      (lInftyOpenBall m (2 * rψ))
      (VariationalAnalysis.relGateauxGrad (saaReducedCost f₀ f₁ F x₀ ξ ω)
        (lInftyOpenBall m (2 * rψ)) u) u := by
    rw [relGateauxGrad_saaReducedCost_eq hψ hX hR ξ ω hu]
    exact hasRelGateauxGradAt_saaReducedCost hψ hX hR ξ ω hu
  have hsub := VariationalAnalysis.neg_mem_subdifferential_of_isLocalMinOn_compositeObj
    hψ_sc (effectiveDomain_subset_lInftyOpenBall_two hψ) hu hmin hg
  exact (isSAACriticalPoint_iff_neg_mem_subdifferential hψ_prop hψ_lsc hψ_sc ξ ω u).mpr hsub

/-- First-order necessary condition: every global minimizer of the SAA composite problem on
`effectiveDomain ψ` is an SAA critical point (`IsSAACriticalPoint`). -/
theorem isSAACriticalPoint_of_isMinOn
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (ξ : Fin N → Ω → Ξ) (ω : Ω) {u : ControlSpace m}
    (hmin : IsMinOn
      (VariationalAnalysis.compositeObj (saaReducedCost f₀ f₁ F x₀ ξ ω) ψ)
      (VariationalAnalysis.effectiveDomain ψ) u) :
    IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω u := by
  obtain ⟨z, hz⟩ := hψ_prop.nonempty_effectiveDomain
  have hu : u ∈ VariationalAnalysis.effectiveDomain ψ :=
    VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mpr
      (VariationalAnalysis.compositeObj_ne_top_iff.mp
        (ne_top_of_le_ne_top
          (VariationalAnalysis.compositeObj_ne_top_iff.mpr
            (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hz))
          (hmin hz)))
  exact isSAACriticalPoint_of_isLocalMinOn hψ hψ_prop hψ_lsc hψ_sc hX hR ξ ω hu hmin.isLocalMinOn

end OptimalityToCriticality

end CriticalityMeasures

/-! ### 3. Control Regularity Theorem (`thm:controlregularity`) -/

section ControlRegularityTheorem

section MetricAndEntropy

variable {m : ℕ} {ψ : ControlSpace m → EReal} {α R rψ : ℝ}

/-- **Theorem 5.1 (a) — Diameter bound**:
`Metric.diam (criticalControlSet m ψ α R) ≤ 2 * rψ`. -/
theorem diam_criticalControlSet_le
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α) :
    Metric.diam (criticalControlSet m ψ α R) ≤ 2 * rψ :=
  diam_le_of_subset_lInftyClosedBall hψ.rψ_pos.le fun _ hu ↦
    hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp
      (criticalControlSet_subset_effectiveDomain hψ_prop hψ_lsc hψ_sc hu))

private lemma coveringNumber_criticalControlSet_le_w12BallInL2
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    {ν : ℝ} :
    Metric.coveringNumber (Real.toNNReal ν) (criticalControlSet m ψ α R) ≤
      Metric.coveringNumber (Real.toNNReal (α * ν)) (MeasureTheory.w12BallInL2 m R) := by
  have hα := hψ_sc.alpha_pos
  have hlip := (lipschitzWith_proximalOp_shiftedPotential_neg_inv_alpha
    hψ_prop hψ_lsc hψ_sc).lipschitzOnWith (s := MeasureTheory.w12BallInL2 m R)
  have himg := Metric.coveringNumber_toNNReal_image_le_of_lipschitzOnWith
    (one_div_nonneg.mpr hα.le) (α * ν) hlip
  have hmul : (1 / α) * (α * ν) = ν := by field_simp [hα.ne']
  rw [← criticalControlSet_eq_image_rescaled_prox, hmul] at himg
  exact himg

/-- **Finiteness of covering numbers of `criticalControlSet m ψ α R`** for all $\nu > 0$. -/
theorem coveringNumber_criticalControlSet_lt_top
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    {ν : ℝ} (hν : 0 < ν) :
    Metric.coveringNumber (Real.toNNReal ν) (criticalControlSet m ψ α R) < ⊤ :=
  (coveringNumber_criticalControlSet_le_w12BallInL2 hψ_prop hψ_lsc hψ_sc).trans_lt
    (MeasureTheory.coveringNumber_w12BallInL2_lt_top m R (mul_pos hψ_sc.alpha_pos hν))

/-- **Theorem 5.1 (b) — Quantitative $L^2$-covering bound**: for $0 \le R$ and $\nu > 0$,
$\mathcal{N}(\mathcal{C}, \nu) \le 2^{\varrho \sqrt{m} (R m / (\alpha \nu))}$ with
$\varrho = \mathrm{sobolevIntervalCoveringConst}$. -/
theorem coveringNumber_criticalControlSet_le
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hR : 0 ≤ R) {ν : ℝ} (hν : 0 < ν) :
    ((Metric.coveringNumber (Real.toNNReal ν) (criticalControlSet m ψ α R)).toNat : ℝ) ≤
      (2 : ℝ) ^ (MeasureTheory.sobolevIntervalCoveringConst * Real.sqrt m *
        (R * m / (α * ν))) := by
  have hα := hψ_sc.alpha_pos
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · rw [criticalControlSet_zero_radius, Metric.coveringNumber_singleton]
    simp
  · have hcov := coveringNumber_criticalControlSet_le_w12BallInL2 (R := R) (ν := ν)
      hψ_prop hψ_lsc hψ_sc
    have hfin := MeasureTheory.coveringNumber_w12BallInL2_lt_top m R (mul_pos hα hν)
    have hnat := ENat.toNat_le_toNat hcov hfin.ne
    have hw12 := MeasureTheory.coveringNumber_w12BallInL2_le m hR_pos (mul_pos hα hν)
    rw [mul_comm (m : ℝ) R] at hw12
    exact (Nat.cast_le.mpr hnat).trans hw12

/-- **Theorem 5.1 (b) — Binary metric entropy bound**: for $0 \le R$ and $\nu > 0$,
$\log_2 \mathcal{N}(\mathcal{C}, \nu) \le \varrho \sqrt{m} (R m / (\alpha \nu))$. -/
theorem logb_coveringNumber_criticalControlSet_le
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hR : 0 ≤ R) {ν : ℝ} (hν : 0 < ν) :
    Real.logb 2 ((Metric.coveringNumber (Real.toNNReal ν)
        (criticalControlSet m ψ α R)).toNat : ℝ) ≤
      MeasureTheory.sobolevIntervalCoveringConst * Real.sqrt m * (R * m / (α * ν)) := by
  have hpos_enat : 0 < Metric.coveringNumber (Real.toNNReal ν) (criticalControlSet m ψ α R) :=
    Metric.coveringNumber_pos_iff.mpr (nonempty_criticalControlSet hR)
  have hpos_nat : 0 < (Metric.coveringNumber (Real.toNNReal ν)
      (criticalControlSet m ψ α R)).toNat :=
    ENat.toNat_pos hpos_enat.ne'
      (coveringNumber_criticalControlSet_lt_top hψ_prop hψ_lsc hψ_sc hν).ne
  exact (Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr hpos_nat)).mpr
    (coveringNumber_criticalControlSet_le hψ_prop hψ_lsc hψ_sc hR hν)

/-- **Theorem 5.1 (c) — Metric entropy integral bound**: for $0 < r_\psi$ and $0 \le R$,
$\int_0^{r_\psi} \sqrt{\ln(2 \mathcal{N}(\mathcal{C}, \varepsilon))}\,\mathrm{d}\varepsilon \le
2 \sqrt{r_\psi \varrho (R m^{3/2} / \alpha)} + r_\psi$. -/
theorem entropyIntegral_criticalControlSet_le
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hrψ : 0 < rψ) (hR : 0 ≤ R) :
    ∫ ε in (0 : ℝ)..rψ, ProbabilityTheory.coveringEntropyIntegrand
        (criticalControlSet m ψ α R) ε ≤
      2 * Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
        (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α))) + rψ := by
  have hα := hψ_sc.alpha_pos
  have := MeasureTheory.sobolevIntervalCoveringConst_nonneg
  let c : ℝ := MeasureTheory.sobolevIntervalCoveringConst * Real.sqrt m * (R * m / α)
  have hc : 0 ≤ c := by positivity
  have hD : 0 < 2 * rψ := by positivity
  have hhalf : (2 * rψ) / 2 = rψ := by ring
  have hent := ProbabilityTheory.integral_coveringEntropyIntegrand_le_of_rpow_le
    (nonempty_criticalControlSet hR) hc hD
    (fun ε hε ↦ coveringNumber_criticalControlSet_lt_top hψ_prop hψ_lsc hψ_sc hε.1)
    (fun ε hε ↦ by
      have hexp : c / ε =
          MeasureTheory.sobolevIntervalCoveringConst * Real.sqrt m * (R * m / (α * ε)) := by
        dsimp only [c]; rw [mul_div_assoc, div_div]
      rw [hexp]
      exact coveringNumber_criticalControlSet_le hψ_prop hψ_lsc hψ_sc hR hε.1)
  rw [hhalf] at hent
  have hm_pow : Real.sqrt (m : ℝ) * (m : ℝ) = (m : ℝ) ^ ((3 : ℝ) / 2) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
      exact (Real.zero_rpow (by norm_num)).symm
    · rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add (Nat.cast_pos.mpr hm)]
      norm_num
  have hrad : 2 * c * (2 * rψ) =
      2 ^ 2 * (rψ * MeasureTheory.sobolevIntervalCoveringConst *
        (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α))) := by
    dsimp only [c]
    rw [← hm_pow]
    ring
  refine hent.trans_eq ?_
  rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]

end MetricAndEntropy

section ContainmentAndBundled

variable {n m N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' α rψ V₀ : ℝ}

section PopulationContainment

variable [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}

/-- **Theorem 5.1 (d) — Population critical point containment**: every population critical point
lies in `criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀)`. -/
theorem mem_criticalControlSet_of_isCriticalPoint [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P)
    (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀) {u : ControlSpace m}
    (hu : IsCriticalPoint f₀ f₁ F x₀ ψ α rψ P ξ u) :
    u ∈ criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀) := by
  have hu_eq := (isCriticalPoint_iff_eq_proximalOp_inv_alpha hψ_prop hψ_lsc hψ_sc P ξ u).mp hu
  rw [relGateauxGrad_expectedReducedCost_eq hψ hX hR hx₀ hξ hint₀ hu.1] at hu_eq
  have hg_mem : (∫ ω, reducedGradL2 f₀ f₁ F x₀ u (ξ ω) ∂P) ∈
      MeasureTheory.w12BallInL2 m (gradSobolevRadius Lf LF' rψ V₀) :=
    (MeasureTheory.convex_w12BallInL2 m _).integral_mem
      (MeasureTheory.isClosed_w12BallInL2 m _)
      (Eventually.of_forall fun ω ↦ w1InftyClosedBall_subset_w12BallInL2 m _
        (reducedGradL2_mem_w1InftyClosedBall hψ hX hR hV₀ hu.1 (ξ ω)))
      (integrable_reducedGradL2 hψ hX hR hx₀ hξ hu.1)
  exact mem_criticalControlSet_iff.mpr ⟨_, hg_mem, hu_eq.symm⟩

/-- Every local minimizer of the population composite problem on `effectiveDomain ψ` belongs to
`criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀)`. -/
theorem mem_criticalControlSet_of_isLocalMinOn [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P)
    (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀) {u : ControlSpace m}
    (hu : u ∈ VariationalAnalysis.effectiveDomain ψ)
    (hmin : IsLocalMinOn
      (VariationalAnalysis.compositeObj (expectedReducedCost f₀ f₁ F x₀ P ξ) ψ)
      (VariationalAnalysis.effectiveDomain ψ) u) :
    u ∈ criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀) :=
  mem_criticalControlSet_of_isCriticalPoint hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀ hξ hint₀ hV₀
    (isCriticalPoint_of_isLocalMinOn hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀ hξ hint₀ hu hmin)

/-- Every global minimizer of the population composite problem on `effectiveDomain ψ` belongs to
`criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀)`. -/
theorem mem_criticalControlSet_of_isMinOn [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P)
    (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀) {u : ControlSpace m}
    (hmin : IsMinOn
      (VariationalAnalysis.compositeObj (expectedReducedCost f₀ f₁ F x₀ P ξ) ψ)
      (VariationalAnalysis.effectiveDomain ψ) u) :
    u ∈ criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀) :=
  mem_criticalControlSet_of_isCriticalPoint hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀ hξ hint₀ hV₀
    (isCriticalPoint_of_isMinOn hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀ hξ hint₀ hmin)

end PopulationContainment

/-- **Theorem 5.1 (d) — SAA critical point containment**: for every $N \in \mathbb{N}$ (with
$0 \le V_0$), every SAA critical point belongs to
`criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀)`. -/
theorem mem_criticalControlSet_of_isSAACriticalPoint
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (hV₀_nn : 0 ≤ V₀) (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀)
    {ξ : Fin N → Ω → Ξ} {ω : Ω} {u : ControlSpace m}
    (hu : IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω u) :
    u ∈ criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀) := by
  have hu_eq :=
    (isSAACriticalPoint_iff_eq_proximalOp_inv_alpha hψ_prop hψ_lsc hψ_sc ξ ω u).mp hu
  rw [relGateauxGrad_saaReducedCost_eq hψ hX hR ξ ω hu.1] at hu_eq
  have havg_mem : ((N : ℝ)⁻¹ • ∑ i : Fin N, reducedGradL2 f₀ f₁ F x₀ u (ξ i ω)) ∈
      MeasureTheory.w12BallInL2 m (gradSobolevRadius Lf LF' rψ V₀) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, inv_zero, zero_smul]
      exact MeasureTheory.zero_mem_w12BallInL2
        (gradSobolevRadius_pos hR.lf_pos hR.lf'_pos hψ.rψ_pos.le hV₀_nn).le
    · rw [Finset.smul_sum]
      refine (MeasureTheory.convex_w12BallInL2 m _).sum_mem
        (fun _ _ ↦ by positivity) ?_ fun i _ ↦ w1InftyClosedBall_subset_w12BallInL2 m _
          (reducedGradL2_mem_w1InftyClosedBall hψ hX hR hV₀ hu.1 (ξ i ω))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
  exact mem_criticalControlSet_iff.mpr ⟨_, havg_mem, hu_eq.symm⟩

/-- SAA critical point containment for positive sample counts $0 < N$ (deriving $0 \le V_0$
automatically from any sample $\xi_0(\omega)$). -/
theorem mem_criticalControlSet_of_isSAACriticalPoint_of_pos
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀) (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ω : Ω} {u : ControlSpace m}
    (hu : IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω u) :
    u ∈ criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀) :=
  mem_criticalControlSet_of_isSAACriticalPoint hψ hψ_prop hψ_lsc hψ_sc hX hR
    ((norm_nonneg (x₀ (ξ ⟨0, hN⟩ ω))).trans (hV₀ _)) hV₀ hu

/-- Every local minimizer of the SAA composite problem on `effectiveDomain ψ` belongs to
`criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀)`. -/
theorem mem_criticalControlSet_of_isSAALocalMinOn
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (hV₀_nn : 0 ≤ V₀) (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀)
    {ξ : Fin N → Ω → Ξ} {ω : Ω} {u : ControlSpace m}
    (hu : u ∈ VariationalAnalysis.effectiveDomain ψ)
    (hmin : IsLocalMinOn
      (VariationalAnalysis.compositeObj (saaReducedCost f₀ f₁ F x₀ ξ ω) ψ)
      (VariationalAnalysis.effectiveDomain ψ) u) :
    u ∈ criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀) :=
  mem_criticalControlSet_of_isSAACriticalPoint hψ hψ_prop hψ_lsc hψ_sc hX hR hV₀_nn hV₀
    (isSAACriticalPoint_of_isLocalMinOn hψ hψ_prop hψ_lsc hψ_sc hX hR ξ ω hu hmin)

/-- Every global minimizer of the SAA composite problem on `effectiveDomain ψ` belongs to
`criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀)`. -/
theorem mem_criticalControlSet_of_isSAAMinOn
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (hV₀_nn : 0 ≤ V₀) (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀)
    {ξ : Fin N → Ω → Ξ} {ω : Ω} {u : ControlSpace m}
    (hmin : IsMinOn
      (VariationalAnalysis.compositeObj (saaReducedCost f₀ f₁ F x₀ ξ ω) ψ)
      (VariationalAnalysis.effectiveDomain ψ) u) :
    u ∈ criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀) :=
  mem_criticalControlSet_of_isSAACriticalPoint hψ hψ_prop hψ_lsc hψ_sc hX hR hV₀_nn hV₀
    (isSAACriticalPoint_of_isMinOn hψ hψ_prop hψ_lsc hψ_sc hX hR ξ ω hmin)

section CombinedControlRegularity

variable [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}

/-- **Combined Control Regularity Theorem (Theorem 5.1 (a)–(d))**:
for $R = \mathrm{gradSobolevRadius}\ L_f\ L_F'\ r_\psi\ V_0$ ($0 \le V_0$), the deterministic
compact set $\mathcal{C} = \mathrm{criticalControlSet}\ m\ \psi\ \alpha\ R$ satisfies:
(a) $\mathrm{diam}(\mathcal{C}) \le 2 r_\psi$;
(b) $\log_2 \mathcal{N}(\mathcal{C}, \nu) \le \varrho \sqrt{m} (R m / (\alpha \nu))$ for all
    $\nu > 0$;
(c) $\int_0^{r_\psi} \sqrt{\ln(2 \mathcal{N}(\mathcal{C}, \varepsilon))}\,\mathrm{d}\varepsilon
    \le 2 \sqrt{r_\psi \varrho (R m^{3/2} / \alpha)} + r_\psi$;
(d) $\mathcal{C}$ contains every population critical point (under $P$-integrability of
    $T(0, \xi)$) and every SAA critical point (for any sample count and realization). -/
theorem controlRegularity_theorem [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    (hV₀_nn : 0 ≤ V₀) (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀)
    {ξ_base : Ω → Ξ} (hξ_base : AEMeasurable ξ_base P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)) P) :
    let R := gradSobolevRadius Lf LF' rψ V₀
    let C := criticalControlSet m ψ α R
    Metric.diam C ≤ 2 * rψ ∧
      (∀ ν : ℝ, 0 < ν →
        Real.logb 2 ((Metric.coveringNumber (Real.toNNReal ν) C).toNat : ℝ) ≤
          MeasureTheory.sobolevIntervalCoveringConst * Real.sqrt m * (R * m / (α * ν))) ∧
      (∫ ε in (0 : ℝ)..rψ, ProbabilityTheory.coveringEntropyIntegrand C ε ≤
        2 * Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
          (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α))) + rψ) ∧
      (∀ u, IsCriticalPoint f₀ f₁ F x₀ ψ α rψ P ξ_base u → u ∈ C) ∧
      (∀ (N' : ℕ) (ξ : Fin N' → Ω → Ξ) (ω : Ω) (u : ControlSpace m),
        IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω u → u ∈ C) := by
  have hR_nn : 0 ≤ gradSobolevRadius Lf LF' rψ V₀ :=
    (gradSobolevRadius_pos hR.lf_pos hR.lf'_pos hψ.rψ_pos.le hV₀_nn).le
  exact ⟨diam_criticalControlSet_le hψ hψ_prop hψ_lsc hψ_sc,
    fun _ hν ↦ logb_coveringNumber_criticalControlSet_le hψ_prop hψ_lsc hψ_sc hR_nn hν,
    entropyIntegral_criticalControlSet_le hψ_prop hψ_lsc hψ_sc hψ.rψ_pos hR_nn,
    fun _ hu ↦ mem_criticalControlSet_of_isCriticalPoint hψ hψ_prop hψ_lsc hψ_sc
      hX hR hx₀ hξ_base hint₀ hV₀ hu,
    fun _ _ _ _ hu ↦ mem_criticalControlSet_of_isSAACriticalPoint hψ hψ_prop hψ_lsc hψ_sc
      hX hR hV₀_nn hV₀ hu⟩

/-- Tube-derived form of `controlRegularity_theorem` obtaining $V_0 > 0$ directly from
`HasInvariantCompactTube.exists_initial_bound`. -/
theorem exists_initial_bound_controlRegularity [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ_base : Ω → Ξ} (hξ_base : AEMeasurable ξ_base P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)) P) :
    ∃ V₀ : ℝ, 0 < V₀ ∧ (∀ z, ‖x₀ z‖ ≤ V₀) ∧
      let R := gradSobolevRadius Lf LF' rψ V₀
      let C := criticalControlSet m ψ α R
      Metric.diam C ≤ 2 * rψ ∧
        (∀ ν : ℝ, 0 < ν →
          Real.logb 2 ((Metric.coveringNumber (Real.toNNReal ν) C).toNat : ℝ) ≤
            MeasureTheory.sobolevIntervalCoveringConst * Real.sqrt m * (R * m / (α * ν))) ∧
        (∫ ε in (0 : ℝ)..rψ, ProbabilityTheory.coveringEntropyIntegrand C ε ≤
          2 * Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
            (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α))) + rψ) ∧
        (∀ u, IsCriticalPoint f₀ f₁ F x₀ ψ α rψ P ξ_base u → u ∈ C) ∧
        (∀ (N' : ℕ) (ξ : Fin N' → Ω → Ξ) (ω : Ω) (u : ControlSpace m),
          IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω u → u ∈ C) := by
  obtain ⟨V₀, hV₀_pos, hV₀⟩ := hX.exists_initial_bound hψ.rψ_pos
  exact ⟨V₀, hV₀_pos, hV₀, controlRegularity_theorem hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀
    hV₀_pos.le hV₀ hξ_base hint₀⟩

end CombinedControlRegularity

end ContainmentAndBundled

end ControlRegularityTheorem

end Papers.arxiv_2407_18182
