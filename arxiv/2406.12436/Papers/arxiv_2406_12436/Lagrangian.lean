module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Affordable
   mixed-integer Lagrangian methods: optimality conditions and convergence analysis",
   arXiv:2406.12436, https://arxiv.org/abs/2406.12436. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.DistanceProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2406_12436.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# First-Order Criticality, Stationarity Concepts, and Augmented Lagrangian Calculus

This module formalizes the partial-localization criticality measure, KKT / AKKT / $\varepsilon$-KKT
stationarity concepts, the partial augmented Lagrangian function, and the squared-distance
feasibility measure together with their exact primal/dual gradient and $C^1$ smoothness formulas
under standard Lean axioms.

## Main declarations

- First-order criticality measure `psiMeas` with attainment, nonnegativity, radius monotonicity, and
  gradient perturbation bounds, plus `IsEpsDeltaCritical`, `IsEpsCritical`, and `IsCriticalPoint`.
- Classical Lagrangian `MixedIntegerNLP.lagrangian` with primal and dual gradients, together with
  $\Delta$-KKT, KKT, asymptotically KKT (AKKT), and $\varepsilon$-KKT criticality concepts.
- Partial augmented Lagrangian `MixedIntegerNLP.augLagrangian`, auxiliary slack
  `MixedIntegerNLP.augSlack` and multiplier update `MixedIntegerNLP.augMultiplier`, exact partial
  gradients, $C^1$ regularity, normal-cone inclusion, and the feasibility objective
  `MixedIntegerNLP.feasibilityObj`.

## Source correspondence

- Equation `\eqref{eq:psimeas}` and Definition 2.2 `\label{def:criticality}` (`main.tex:340-362`,
  `arXiv:2406.12436`): `psiMeas`, `IsEpsDeltaCritical`, `IsEpsCritical`, `IsCriticalPoint`.
- Equation `\eqref{eq:classicalLagrangian}` and Definitions 2.5--2.7 `\label{def:KKTcritical}`,
  `\label{def:epsKKTcritical}` (`main.tex:490-553`):
  `MixedIntegerNLP.lagrangian`, `MixedIntegerNLP.IsDeltaKKTWithMultiplier`,
  `MixedIntegerNLP.IsDeltaKKTCritical`, `MixedIntegerNLP.IsKKTWithMultiplier`,
  `MixedIntegerNLP.IsKKTCritical`, `MixedIntegerNLP.IsAKKTCritical`,
  `MixedIntegerNLP.IsEpsKKTCritical`, `MixedIntegerNLP.isEpsKKTCritical_zero_iff_isKKTCritical`.
- Equations `\eqref{eq:augLagr}`--`\eqref{eq:ALauxiliaries}`, `\eqref{eq:gradLagrIdentity}`, and
  `\label{thm:minimalInfeasibility}` (`main.tex:683-705`, `785-791`, `906-910`, `950-956`):
  `MixedIntegerNLP.augSlack`, `MixedIntegerNLP.augMultiplier`, `MixedIntegerNLP.augLagrangian`,
  `MixedIntegerNLP.gradient_augLagrangian_primal`, `MixedIntegerNLP.gradient_augLagrangian_dual`,
  `MixedIntegerNLP.gradient_augLagrangian_primal_eq_lagrangian`,
  `MixedIntegerNLP.augMultiplier_mem_normalCone`, `MixedIntegerNLP.feasibilityObj`,
  `MixedIntegerNLP.gradient_feasibilityObj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12436

open scoped Topology InnerProductSpace Gradient

/-! ### First-order criticality measure and simply constrained critical points -/

/-- First-order partial-localization criticality measure
$\Psi_{\varphi, X}(x, \Delta) = \sup_{w \in X \cap \mathbb{B}_{\mathrm{PL}}(x, \Delta)}
\langle \nabla \varphi(x), x - w \rangle$. -/
noncomputable def psiMeas {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) : ℝ :=
  sSup ((fun w ↦ ⟪∇ φ x, x - w⟫_ℝ) '' (X ∩ plBall N x Δ))

/-- Definitional equality for `psiMeas`. -/
lemma psiMeas_def {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    psiMeas N φ X x Δ = sSup ((fun w ↦ ⟪∇ φ x, x - w⟫_ℝ) '' (X ∩ plBall N x Δ)) := by rfl

/-- `psiMeas` depends on `φ` only through its gradient at `x`. -/
lemma psiMeas_congr_gradient {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (X : Set (EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} (Δ : ℝ) (h : ∇ φ₁ x = ∇ φ₂ x) :
    psiMeas N φ₁ X x Δ = psiMeas N φ₂ X x Δ := by rw [psiMeas_def, psiMeas_def, h]

private lemma continuous_inner_sub_right {n : ℕ} (g x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪g, x - w⟫_ℝ :=
  continuous_const.inner (continuous_const.sub continuous_id)

/-- Attainment of `psiMeas` on compact neighborhoods containing `x`. -/
theorem exists_mem_eq_psiMeas {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hK : IsCompact (X ∩ plBall N x Δ)) (hx : x ∈ X) (hΔ : 0 ≤ Δ) :
    ∃ w ∈ X ∩ plBall N x Δ, ⟪∇ φ x, x - w⟫_ℝ = psiMeas N φ X x Δ := by
  rw [psiMeas_def]
  have hne : (X ∩ plBall N x Δ).Nonempty := ⟨x, hx, self_mem_plBall N x hΔ⟩
  exact (hK.image (continuous_inner_sub_right (∇ φ x) x)).sSup_mem (hne.image _)

/-- Lower bound on `psiMeas` from any member of a compact neighborhood. -/
lemma le_psiMeas_of_mem {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {X : Set (EuclideanSpace ℝ (Fin n))}
    {x w : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hK : IsCompact (X ∩ plBall N x Δ)) (hw : w ∈ X ∩ plBall N x Δ) :
    ⟪∇ φ x, x - w⟫_ℝ ≤ psiMeas N φ X x Δ := by
  rw [psiMeas_def]
  exact le_csSup (hK.image (continuous_inner_sub_right (∇ φ x) x)).bddAbove ⟨w, hw, rfl⟩

/-- Nonnegativity of `psiMeas` when `X ∩ plBall N x Δ` is compact, `x ∈ X`, and `0 ≤ Δ`. -/
theorem psiMeas_nonneg {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hK : IsCompact (X ∩ plBall N x Δ)) (hx : x ∈ X) (hΔ : 0 ≤ Δ) :
    0 ≤ psiMeas N φ X x Δ := by
  simpa using le_psiMeas_of_mem N φ hK ⟨hx, self_mem_plBall N x hΔ⟩

/-- Upper-bound characterization of `psiMeas` over a compact partial-localization neighborhood. -/
theorem psiMeas_le_iff {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {Δ ε : ℝ}
    (hK : IsCompact (X ∩ plBall N x Δ)) (hx : x ∈ X) (hΔ : 0 ≤ Δ) :
    psiMeas N φ X x Δ ≤ ε ↔ ∀ w ∈ X ∩ plBall N x Δ, ⟪∇ φ x, x - w⟫_ℝ ≤ ε := by
  have hne : ((fun w ↦ ⟪∇ φ x, x - w⟫_ℝ) '' (X ∩ plBall N x Δ)).Nonempty :=
    ⟨0, x, ⟨hx, self_mem_plBall N x hΔ⟩, by simp⟩
  have hBdd := (hK.image (continuous_inner_sub_right (∇ φ x) x)).bddAbove
  rw [psiMeas_def, csSup_le_iff hBdd hne, Set.forall_mem_image]

/-- Vanishing characterization of `psiMeas` over a compact partial-localization neighborhood. -/
theorem psiMeas_eq_zero_iff {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hK : IsCompact (X ∩ plBall N x Δ)) (hx : x ∈ X) (hΔ : 0 ≤ Δ) :
    psiMeas N φ X x Δ = 0 ↔ ∀ w ∈ X ∩ plBall N x Δ, ⟪∇ φ x, x - w⟫_ℝ ≤ 0 := by
  rw [le_antisymm_iff, and_iff_left (psiMeas_nonneg N φ hK hx hΔ), psiMeas_le_iff N φ hK hx hΔ]

/-- Monotonicity of `psiMeas` with respect to the trust-region radius $\Delta$. -/
theorem psiMeas_mono_delta {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {Δ₁ Δ₂ : ℝ}
    (hx : x ∈ X) (hΔ₁ : 0 ≤ Δ₁) (hΔ : Δ₁ ≤ Δ₂) (hK₂ : IsCompact (X ∩ plBall N x Δ₂)) :
    psiMeas N φ X x Δ₁ ≤ psiMeas N φ X x Δ₂ := by
  rw [psiMeas_def, psiMeas_def]
  have hne₁ : ((fun w ↦ ⟪∇ φ x, x - w⟫_ℝ) '' (X ∩ plBall N x Δ₁)).Nonempty :=
    ⟨0, x, ⟨hx, self_mem_plBall N x hΔ₁⟩, by simp⟩
  exact csSup_le_csSup (hK₂.image (continuous_inner_sub_right (∇ φ x) x)).bddAbove hne₁
    (Set.image_mono (Set.inter_subset_inter_right X (plBall_mono N x hΔ)))

/-- Perturbation bound for `psiMeas` under changes of the objective gradient. -/
theorem psiMeas_le_add_norm_gradient_sub {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ) {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {Δ D : ℝ}
    (hK : IsCompact (X ∩ plBall N x Δ)) (hx : x ∈ X) (hΔ : 0 ≤ Δ)
    (hD : ∀ w ∈ X ∩ plBall N x Δ, ‖x - w‖ ≤ D) :
    psiMeas N φ₁ X x Δ ≤ psiMeas N φ₂ X x Δ + ‖∇ φ₁ x - ∇ φ₂ x‖ * D := by
  rw [psiMeas_le_iff N φ₁ hK hx hΔ]
  intro w hw
  calc
    ⟪∇ φ₁ x, x - w⟫_ℝ = ⟪∇ φ₂ x, x - w⟫_ℝ + ⟪∇ φ₁ x - ∇ φ₂ x, x - w⟫_ℝ := by
      rw [inner_sub_left, add_sub_cancel]
    _ ≤ psiMeas N φ₂ X x Δ + ‖∇ φ₁ x - ∇ φ₂ x‖ * ‖x - w‖ :=
      add_le_add (le_psiMeas_of_mem N φ₂ hK hw) (real_inner_le_norm _ _)
    _ ≤ psiMeas N φ₂ X x Δ + ‖∇ φ₁ x - ∇ φ₂ x‖ * D :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hD w hw) (norm_nonneg _))

/-- Lipschitz continuity of `psiMeas` with respect to the gradient at `x` on bounded
neighborhoods. -/
theorem abs_psiMeas_sub_le {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ) {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {Δ D : ℝ}
    (hK : IsCompact (X ∩ plBall N x Δ)) (hx : x ∈ X) (hΔ : 0 ≤ Δ)
    (hD : ∀ w ∈ X ∩ plBall N x Δ, ‖x - w‖ ≤ D) :
    |psiMeas N φ₁ X x Δ - psiMeas N φ₂ X x Δ| ≤ ‖∇ φ₁ x - ∇ φ₂ x‖ * D := by
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (psiMeas_le_add_norm_gradient_sub N φ₁ φ₂ hK hx hΔ hD), ?_⟩
  rw [norm_sub_rev]
  exact sub_le_iff_le_add'.mpr (psiMeas_le_add_norm_gradient_sub N φ₂ φ₁ hK hx hΔ hD)

/-- $\varepsilon$-$\Delta$-criticality for minimizing `φ` over `X`. -/
def IsEpsDeltaCritical {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (ε Δ : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ X ∧ 0 < Δ ∧ psiMeas N φ X xBar Δ ≤ ε

/-- Definitional equality for `IsEpsDeltaCritical`. -/
lemma isEpsDeltaCritical_def {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (ε Δ : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsEpsDeltaCritical N φ X ε Δ xBar = (xBar ∈ X ∧ 0 < Δ ∧ psiMeas N φ X xBar Δ ≤ ε) := by rfl

/-- Equivalence characterization for `IsEpsDeltaCritical`. -/
@[simp, grind =]
lemma isEpsDeltaCritical_iff {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (ε Δ : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsEpsDeltaCritical N φ X ε Δ xBar ↔ xBar ∈ X ∧ 0 < Δ ∧ psiMeas N φ X xBar Δ ≤ ε := by
  rw [isEpsDeltaCritical_def]

/-- $\varepsilon$-criticality for minimizing `φ` over `X` at some positive radius $\Delta > 0$. -/
def IsEpsCritical {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ X ∧ ∃ Δ > 0, psiMeas N φ X xBar Δ ≤ ε

/-- Definitional equality for `IsEpsCritical`. -/
lemma isEpsCritical_def {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsEpsCritical N φ X ε xBar = (xBar ∈ X ∧ ∃ Δ > 0, psiMeas N φ X xBar Δ ≤ ε) := by rfl

/-- Equivalence characterization for `IsEpsCritical`. -/
@[simp, grind =]
lemma isEpsCritical_iff {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsEpsCritical N φ X ε xBar ↔ xBar ∈ X ∧ ∃ Δ > 0, psiMeas N φ X xBar Δ ≤ ε := by
  rw [isEpsCritical_def]

/-- `IsEpsCritical` holds if and only if `IsEpsDeltaCritical` holds for some radius `Δ`. -/
lemma isEpsCritical_iff_exists_isEpsDeltaCritical {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsEpsCritical N φ X ε xBar ↔ ∃ Δ, IsEpsDeltaCritical N φ X ε Δ xBar := by
  simp only [isEpsCritical_iff, isEpsDeltaCritical_iff]
  exact ⟨fun ⟨hx, Δ, hΔ, hle⟩ ↦ ⟨Δ, hx, hΔ, hle⟩, fun ⟨Δ, hx, hΔ, hle⟩ ↦ ⟨hx, Δ, hΔ, hle⟩⟩

/-- A critical point for minimizing `φ` over `X` is a $0$-critical point. -/
def IsCriticalPoint {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsEpsCritical N φ X 0 xBar

/-- Definitional equality for `IsCriticalPoint`. -/
lemma isCriticalPoint_def {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (xBar : EuclideanSpace ℝ (Fin n)) : IsCriticalPoint N φ X xBar = IsEpsCritical N φ X 0 xBar :=
  by rfl

/-- Equivalence characterization for `IsCriticalPoint`. -/
@[simp, grind =]
lemma isCriticalPoint_iff {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (xBar : EuclideanSpace ℝ (Fin n)) :
    IsCriticalPoint N φ X xBar ↔ xBar ∈ X ∧ ∃ Δ > 0, psiMeas N φ X xBar Δ ≤ 0 := by
  rw [isCriticalPoint_def, isEpsCritical_iff]

/-- Over compact partial-localization neighborhoods, `IsCriticalPoint` is equivalent to
`psiMeas N φ X xBar Δ = 0` for some `Δ > 0`. -/
theorem isCriticalPoint_iff_eq_zero {n : ℕ} {I : Set (Fin n)} (N : PLNorm n I)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {X : Set (EuclideanSpace ℝ (Fin n))}
    {xBar : EuclideanSpace ℝ (Fin n)} (hK : ∀ Δ > 0, IsCompact (X ∩ plBall N xBar Δ)) :
    IsCriticalPoint N φ X xBar ↔ xBar ∈ X ∧ ∃ Δ > 0, psiMeas N φ X xBar Δ = 0 := by
  rw [isCriticalPoint_iff]
  refine and_congr_right fun hx ↦ exists_congr fun Δ ↦ and_congr_right fun hΔ ↦ ?_
  exact ⟨fun hle ↦ le_antisymm hle (psiMeas_nonneg N φ (hK Δ hΔ) hx hΔ.le), le_of_eq⟩

/-! ### Classical Lagrangian and KKT / AKKT / $\varepsilon$-KKT criticality -/

namespace MixedIntegerNLP

/-- Classical Lagrangian $\mathcal{L}(x, y) = f(x) + \langle y, c(x) \rangle$. -/
noncomputable def lagrangian {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.obj x + ⟪y, P.constr x⟫_ℝ

/-- Unapplied functional definition of `lagrangian`. -/
lemma lagrangian_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.lagrangian = fun x y ↦ P.obj x + ⟪y, P.constr x⟫_ℝ := by rfl

/-- Pointwise evaluation of `lagrangian`. -/
@[simp, grind =]
lemma lagrangian_apply {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.lagrangian x y = P.obj x + ⟪y, P.constr x⟫_ℝ := by rw [lagrangian_def]

/-- Primal `HasGradientAt` formula $\nabla_x \mathcal{L}(x, y) = \nabla f(x) + D c(x)^* y$ under
$C^1$ smoothness. -/
theorem hasGradientAt_lagrangian_primal {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun w ↦ P.lagrangian w y)
      (∇ P.obj x + (fderiv ℝ P.constr x).adjoint y) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, lagrangian_def]
  have hObj := hasGradientAt_iff_hasFDerivAt.mp (hSmooth.differentiable_obj x).hasGradientAt
  have hConstr := (innerSL ℝ y).hasFDerivAt.comp x (hSmooth.differentiable_constr x).hasFDerivAt
  have hDualEq : (innerSL ℝ y).comp (fderiv ℝ P.constr x) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((fderiv ℝ P.constr x).adjoint y) := by
    ext u; simp [ContinuousLinearMap.adjoint_inner_left]
  exact hObj.fun_add (hDualEq ▸ hConstr)

/-- Primal gradient formula $\nabla_x \mathcal{L}(x, y) = \nabla f(x) + D c(x)^* y$ under $C^1$
smoothness. -/
theorem gradient_lagrangian_primal {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun w ↦ P.lagrangian w y) x = ∇ P.obj x + (fderiv ℝ P.constr x).adjoint y :=
  (P.hasGradientAt_lagrangian_primal hSmooth x y).gradient

/-- Dual `HasGradientAt` formula $\nabla_y \mathcal{L}(x, y) = c(x)$ (unconditional). -/
theorem hasGradientAt_lagrangian_dual {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun v ↦ P.lagrangian x v) (P.constr x) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hLin :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (P.constr x)).hasFDerivAt
      (x := y)).const_add (P.obj x)
  have hEq : (fun v : EuclideanSpace ℝ (Fin m) ↦ P.lagrangian x v) = fun v ↦
      P.obj x + InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (P.constr x) v := by
    ext v; simp [lagrangian_apply, real_inner_comm]
  exact hEq ▸ hLin

/-- Dual gradient formula $\nabla_y \mathcal{L}(x, y) = c(x)$ (unconditional). -/
theorem gradient_lagrangian_dual {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun v ↦ P.lagrangian x v) y = P.constr x :=
  (P.hasGradientAt_lagrangian_dual x y).gradient

/-- Dual `HasGradientAt` formula for the negated Lagrangian $\nabla_y (-\mathcal{L}(x, y)) =
-c(x)$. -/
theorem hasGradientAt_neg_lagrangian_dual {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun v ↦ -P.lagrangian x v) (-P.constr x) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact (hasGradientAt_iff_hasFDerivAt.mp (P.hasGradientAt_lagrangian_dual x y)).fun_neg

/-- Dual gradient formula for the negated Lagrangian $\nabla_y (-\mathcal{L}(x, y)) = -c(x)$. -/
theorem gradient_neg_lagrangian_dual {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun v ↦ -P.lagrangian x v) y = -P.constr x :=
  (P.hasGradientAt_neg_lagrangian_dual x y).gradient

/-- $\Delta$-KKT criticality of `xBar` with specific multiplier `y`. -/
def IsDeltaKKTWithMultiplier {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (Δ : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  xBar ∈ P.mixedIntSet ∧ 0 < Δ ∧
    psiMeas N (fun x ↦ P.lagrangian x y) P.mixedIntSet xBar Δ = 0 ∧
    y ∈ Optimization.normalCone P.constrSet (P.constr xBar)

/-- Definitional equality for `IsDeltaKKTWithMultiplier`. -/
lemma isDeltaKKTWithMultiplier_def {n m : ℕ} (P : MixedIntegerNLP n m)
    (N : PLNorm n P.intVars) (Δ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.IsDeltaKKTWithMultiplier N Δ xBar y = (xBar ∈ P.mixedIntSet ∧ 0 < Δ ∧
      psiMeas N (fun x ↦ P.lagrangian x y) P.mixedIntSet xBar Δ = 0 ∧
      y ∈ Optimization.normalCone P.constrSet (P.constr xBar)) := by rfl

/-- Equivalence characterization for `IsDeltaKKTWithMultiplier`. -/
@[simp, grind =]
lemma isDeltaKKTWithMultiplier_iff {n m : ℕ} (P : MixedIntegerNLP n m)
    (N : PLNorm n P.intVars) (Δ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.IsDeltaKKTWithMultiplier N Δ xBar y ↔ xBar ∈ P.mixedIntSet ∧ 0 < Δ ∧
      psiMeas N (fun x ↦ P.lagrangian x y) P.mixedIntSet xBar Δ = 0 ∧
      y ∈ Optimization.normalCone P.constrSet (P.constr xBar) := by
  rw [isDeltaKKTWithMultiplier_def]

/-- $\Delta$-KKT criticality of `xBar` for some multiplier `y`. -/
def IsDeltaKKTCritical {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (Δ : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ y, P.IsDeltaKKTWithMultiplier N Δ xBar y

/-- Definitional equality for `IsDeltaKKTCritical`. -/
lemma isDeltaKKTCritical_def {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (Δ : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsDeltaKKTCritical N Δ xBar = ∃ y, P.IsDeltaKKTWithMultiplier N Δ xBar y := by rfl

/-- Equivalence characterization for `IsDeltaKKTCritical`. -/
@[simp, grind =]
lemma isDeltaKKTCritical_iff {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (Δ : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsDeltaKKTCritical N Δ xBar ↔ ∃ y, P.IsDeltaKKTWithMultiplier N Δ xBar y := by
  rw [isDeltaKKTCritical_def]

/-- KKT criticality of `xBar` with multiplier `y` at some positive radius `Δ > 0`. -/
def IsKKTWithMultiplier {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ Δ > 0, P.IsDeltaKKTWithMultiplier N Δ xBar y

/-- Definitional equality for `IsKKTWithMultiplier`. -/
lemma isKKTWithMultiplier_def {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.IsKKTWithMultiplier N xBar y = ∃ Δ > 0, P.IsDeltaKKTWithMultiplier N Δ xBar y := by rfl

/-- Equivalence characterization for `IsKKTWithMultiplier`. -/
@[simp, grind =]
lemma isKKTWithMultiplier_iff {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.IsKKTWithMultiplier N xBar y ↔ ∃ Δ > 0, P.IsDeltaKKTWithMultiplier N Δ xBar y := by
  rw [isKKTWithMultiplier_def]

/-- KKT criticality of `xBar`: $\Delta$-KKT criticality for some positive radius `Δ > 0` and
multiplier `y`. -/
def IsKKTCritical {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ y, P.IsKKTWithMultiplier N xBar y

/-- Definitional equality for `IsKKTCritical`. -/
lemma isKKTCritical_def {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsKKTCritical N xBar = ∃ y, P.IsKKTWithMultiplier N xBar y := by rfl

/-- Equivalence characterization for `IsKKTCritical`. -/
@[simp, grind =]
lemma isKKTCritical_iff {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsKKTCritical N xBar ↔ ∃ y, P.IsKKTWithMultiplier N xBar y := by rw [isKKTCritical_def]

/-- `IsKKTCritical` is equivalent to `IsDeltaKKTCritical` holding for some positive radius `Δ > 0`.
-/
lemma isKKTCritical_iff_exists_delta {n m : ℕ} (P : MixedIntegerNLP n m)
    (N : PLNorm n P.intVars) (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsKKTCritical N xBar ↔ ∃ Δ > 0, P.IsDeltaKKTCritical N Δ xBar := by
  simp only [isKKTCritical_iff, isKKTWithMultiplier_iff, isDeltaKKTCritical_iff]
  exact ⟨fun ⟨y, Δ, hΔ, h⟩ ↦ ⟨Δ, hΔ, y, h⟩, fun ⟨Δ, hΔ, y, h⟩ ↦ ⟨y, Δ, hΔ, h⟩⟩

/-- Primal feasibility extracted from `IsDeltaKKTWithMultiplier`. -/
lemma IsDeltaKKTWithMultiplier.isFeasible {n m : ℕ} {P : MixedIntegerNLP n m}
    {N : PLNorm n P.intVars} {Δ : ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} (h : P.IsDeltaKKTWithMultiplier N Δ xBar y) :
    P.IsFeasible xBar := by
  obtain ⟨hxBar, _, _, hy⟩ := (P.isDeltaKKTWithMultiplier_iff N Δ xBar y).mp h
  exact P.isFeasible_iff.mpr ⟨hxBar, (Optimization.mem_normalCone_iff.mp hy).1⟩

/-- Primal feasibility extracted from `IsKKTCritical`. -/
lemma IsKKTCritical.isFeasible {n m : ℕ} {P : MixedIntegerNLP n m}
    {N : PLNorm n P.intVars} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : P.IsKKTCritical N xBar) : P.IsFeasible xBar := by
  obtain ⟨y, hKKTy⟩ := (P.isKKTCritical_iff N xBar).mp h
  obtain ⟨_, _, hΔKKT⟩ := (P.isKKTWithMultiplier_iff N xBar y).mp hKKTy
  exact hΔKKT.isFeasible

/-- Infimum identity relating linearized Lagrangian directional variation over
`P.mixedIntSet ∩ plBall N xBar Δ` to `-psiMeas`. -/
theorem sInf_inner_lagrangian_eq_neg_psiMeas {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (Δ : ℝ) :
    sInf ((fun x ↦ ⟪∇ P.obj xBar + (fderiv ℝ P.constr xBar).adjoint y, x - xBar⟫_ℝ) ''
      (P.mixedIntSet ∩ plBall N xBar Δ)) =
      -psiMeas N (fun x ↦ P.lagrangian x y) P.mixedIntSet xBar Δ := by
  rw [Real.sInf_def, psiMeas_def, P.gradient_lagrangian_primal hSmooth xBar y]
  congr 2; ext r; simp only [Set.mem_neg, Set.mem_image]
  refine ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, ?_⟩⟩
  · rw [← neg_eq_iff_eq_neg.mpr hr, ← inner_neg_right, neg_sub]
  · rw [← hr, ← inner_neg_right, neg_sub]

/-- Minimum-form reformulation of `IsDeltaKKTWithMultiplier` under $C^1$ smoothness. -/
theorem isDeltaKKTWithMultiplier_iff_sInf_eq_zero {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) (N : PLNorm n P.intVars) (Δ : ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.IsDeltaKKTWithMultiplier N Δ xBar y ↔
      xBar ∈ P.mixedIntSet ∧ 0 < Δ ∧
        sInf ((fun x ↦ ⟪∇ P.obj xBar + (fderiv ℝ P.constr xBar).adjoint y, x - xBar⟫_ℝ) ''
          (P.mixedIntSet ∩ plBall N xBar Δ)) = 0 ∧
        y ∈ Optimization.normalCone P.constrSet (P.constr xBar) := by
  rw [isDeltaKKTWithMultiplier_iff, P.sInf_inner_lagrangian_eq_neg_psiMeas hSmooth N xBar y Δ,
    neg_eq_zero]

/-- Asymptotic KKT (AKKT) criticality of `xBar`. -/
def IsAKKTCritical {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ P.mixedIntSet ∧
    ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (ySeq zSeq : ℕ → EuclideanSpace ℝ (Fin m))
      (ΔSeq : ℕ → ℝ),
      (∀ k, xSeq k ∈ P.mixedIntSet) ∧ (∀ k, zSeq k ∈ P.constrSet) ∧ (∀ k, 0 < ΔSeq k) ∧
      Filter.Tendsto xSeq Filter.atTop (𝓝 xBar) ∧
      Filter.Tendsto
        (fun k ↦ psiMeas N (fun x ↦ P.lagrangian x (ySeq k)) P.mixedIntSet (xSeq k) (ΔSeq k))
        Filter.atTop (𝓝 0) ∧
      (∀ k, ySeq k ∈ Optimization.normalCone P.constrSet (zSeq k)) ∧
      Filter.Tendsto (fun k ↦ P.constr (xSeq k) - zSeq k) Filter.atTop (𝓝 0)

/-- Definitional equality for `IsAKKTCritical`. -/
lemma isAKKTCritical_def {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) : P.IsAKKTCritical N xBar = (xBar ∈ P.mixedIntSet ∧
      ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (ySeq zSeq : ℕ → EuclideanSpace ℝ (Fin m))
        (ΔSeq : ℕ → ℝ),
        (∀ k, xSeq k ∈ P.mixedIntSet) ∧ (∀ k, zSeq k ∈ P.constrSet) ∧ (∀ k, 0 < ΔSeq k) ∧
        Filter.Tendsto xSeq Filter.atTop (𝓝 xBar) ∧
        Filter.Tendsto
          (fun k ↦ psiMeas N (fun x ↦ P.lagrangian x (ySeq k)) P.mixedIntSet (xSeq k) (ΔSeq k))
          Filter.atTop (𝓝 0) ∧
        (∀ k, ySeq k ∈ Optimization.normalCone P.constrSet (zSeq k)) ∧
        Filter.Tendsto (fun k ↦ P.constr (xSeq k) - zSeq k) Filter.atTop (𝓝 0)) := by rfl

/-- Equivalence characterization for `IsAKKTCritical`. -/
@[simp, grind =]
lemma isAKKTCritical_iff {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) : P.IsAKKTCritical N xBar ↔ xBar ∈ P.mixedIntSet ∧
      ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (ySeq zSeq : ℕ → EuclideanSpace ℝ (Fin m))
        (ΔSeq : ℕ → ℝ),
        (∀ k, xSeq k ∈ P.mixedIntSet) ∧ (∀ k, zSeq k ∈ P.constrSet) ∧ (∀ k, 0 < ΔSeq k) ∧
        Filter.Tendsto xSeq Filter.atTop (𝓝 xBar) ∧
        Filter.Tendsto
          (fun k ↦ psiMeas N (fun x ↦ P.lagrangian x (ySeq k)) P.mixedIntSet (xSeq k) (ΔSeq k))
          Filter.atTop (𝓝 0) ∧
        (∀ k, ySeq k ∈ Optimization.normalCone P.constrSet (zSeq k)) ∧
        Filter.Tendsto (fun k ↦ P.constr (xSeq k) - zSeq k) Filter.atTop (𝓝 0) := by
  rw [isAKKTCritical_def]

/-- Every KKT-critical point is AKKT-critical via constant sequences. -/
theorem IsKKTCritical.isAKKTCritical {n m : ℕ} {P : MixedIntegerNLP n m}
    {N : PLNorm n P.intVars} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : P.IsKKTCritical N xBar) : P.IsAKKTCritical N xBar := by
  obtain ⟨y, hKKTy⟩ := (P.isKKTCritical_iff N xBar).mp h
  obtain ⟨Δ, _, hΔKKT⟩ := (P.isKKTWithMultiplier_iff N xBar y).mp hKKTy
  obtain ⟨hxBar, hΔ, hPsi, hy⟩ := (P.isDeltaKKTWithMultiplier_iff N Δ xBar y).mp hΔKKT
  have hz : P.constr xBar ∈ P.constrSet := (Optimization.mem_normalCone_iff.mp hy).1
  refine (P.isAKKTCritical_iff N xBar).mpr ⟨hxBar, fun _ ↦ xBar, fun _ ↦ y,
    fun _ ↦ P.constr xBar, fun _ ↦ Δ, fun _ ↦ hxBar, fun _ ↦ hz, fun _ ↦ hΔ,
    tendsto_const_nhds, ?_, fun _ ↦ hy, by simp⟩
  simpa only [hPsi] using tendsto_const_nhds

/-- Primal feasibility of any AKKT-critical point under $C^1$ smoothness. -/
theorem IsAKKTCritical.isFeasible {n m : ℕ} {P : MixedIntegerNLP n m}
    {N : PLNorm n P.intVars} {xBar : EuclideanSpace ℝ (Fin n)}
    (hSmooth : P.IsSmooth) (h : P.IsAKKTCritical N xBar) : P.IsFeasible xBar := by
  obtain ⟨hxBar, xSeq, _, zSeq, _, _, hz, _, hxLim, _, _, hDiffLim⟩ :=
    (P.isAKKTCritical_iff N xBar).mp h
  refine P.isFeasible_iff.mpr ⟨hxBar, ?_⟩
  have hConstrLim := (hSmooth.continuous_constr.tendsto xBar).comp hxLim
  have hzLim : Filter.Tendsto zSeq Filter.atTop (𝓝 (P.constr xBar)) := by
    simpa [sub_sub_cancel] using hConstrLim.sub hDiffLim
  exact P.isClosed_constrSet.mem_of_tendsto hzLim (Filter.Eventually.of_forall hz)

/-- Approximate $\varepsilon$-KKT criticality of `xBar`. -/
def IsEpsKKTCritical {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (ε : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ P.mixedIntSet ∧
    ∃ (y z : EuclideanSpace ℝ (Fin m)) (Δ : ℝ),
      z ∈ P.constrSet ∧ 0 < Δ ∧
      psiMeas N (fun x ↦ P.lagrangian x y) P.mixedIntSet xBar Δ ≤ ε ∧
      y ∈ Optimization.normalCone P.constrSet z ∧ ‖P.constr xBar - z‖ ≤ ε

/-- Definitional equality for `IsEpsKKTCritical`. -/
lemma isEpsKKTCritical_def {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (ε : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : P.IsEpsKKTCritical N ε xBar =
      (xBar ∈ P.mixedIntSet ∧
        ∃ (y z : EuclideanSpace ℝ (Fin m)) (Δ : ℝ),
          z ∈ P.constrSet ∧ 0 < Δ ∧
          psiMeas N (fun x ↦ P.lagrangian x y) P.mixedIntSet xBar Δ ≤ ε ∧
          y ∈ Optimization.normalCone P.constrSet z ∧ ‖P.constr xBar - z‖ ≤ ε) := by rfl

/-- Equivalence characterization for `IsEpsKKTCritical`. -/
@[simp, grind =]
lemma isEpsKKTCritical_iff {n m : ℕ} (P : MixedIntegerNLP n m) (N : PLNorm n P.intVars)
    (ε : ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : P.IsEpsKKTCritical N ε xBar ↔
      xBar ∈ P.mixedIntSet ∧
        ∃ (y z : EuclideanSpace ℝ (Fin m)) (Δ : ℝ),
          z ∈ P.constrSet ∧ 0 < Δ ∧
          psiMeas N (fun x ↦ P.lagrangian x y) P.mixedIntSet xBar Δ ≤ ε ∧
          y ∈ Optimization.normalCone P.constrSet z ∧ ‖P.constr xBar - z‖ ≤ ε := by
  rw [isEpsKKTCritical_def]

/-- Monotonicity of `IsEpsKKTCritical` with respect to tolerance $\varepsilon$. -/
lemma IsEpsKKTCritical.mono {n m : ℕ} {P : MixedIntegerNLP n m}
    {N : PLNorm n P.intVars} {ε₁ ε₂ : ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : P.IsEpsKKTCritical N ε₁ xBar) (hε : ε₁ ≤ ε₂) :
    P.IsEpsKKTCritical N ε₂ xBar := by
  obtain ⟨hxBar, y, z, Δ, hz, hΔ, hPsi, hy, hNorm⟩ := (P.isEpsKKTCritical_iff N ε₁ xBar).mp h
  exact (P.isEpsKKTCritical_iff N ε₂ xBar).mpr
    ⟨hxBar, y, z, Δ, hz, hΔ, hPsi.trans hε, hy, hNorm.trans hε⟩

/-- Under integer boundedness, $0$-KKT criticality coincides with exact KKT criticality. -/
theorem isEpsKKTCritical_zero_iff_isKKTCritical {n m : ℕ} (P : MixedIntegerNLP n m)
    (hInt : P.IsIntegerBounded) (N : PLNorm n P.intVars)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    P.IsEpsKKTCritical N 0 xBar ↔ P.IsKKTCritical N xBar := by
  rw [isEpsKKTCritical_iff, isKKTCritical_iff]
  refine ⟨fun ⟨hxBar, y, z, Δ, _, hΔ, hPsiLe, hy, hNormLe⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hzEq : P.constr xBar = z := sub_eq_zero.mp (norm_le_zero_iff.mp hNormLe)
    have hComp := P.isCompact_mixedIntSet_inter_plBall hInt N xBar Δ
    have hPsiEq : psiMeas N (fun x ↦ P.lagrangian x y) P.mixedIntSet xBar Δ = 0 :=
      le_antisymm hPsiLe (psiMeas_nonneg N (fun x ↦ P.lagrangian x y) hComp hxBar hΔ.le)
    exact ⟨y, (P.isKKTWithMultiplier_iff N xBar y).mpr
      ⟨Δ, hΔ, (P.isDeltaKKTWithMultiplier_iff N Δ xBar y).mpr ⟨hxBar, hΔ, hPsiEq, hzEq ▸ hy⟩⟩⟩
  · obtain ⟨y, hKKTy⟩ := h
    obtain ⟨Δ, _, hΔKKT⟩ := (P.isKKTWithMultiplier_iff N xBar y).mp hKKTy
    obtain ⟨hxBar, hΔ, hPsi, hy⟩ := (P.isDeltaKKTWithMultiplier_iff N Δ xBar y).mp hΔKKT
    have hz : P.constr xBar ∈ P.constrSet := (Optimization.mem_normalCone_iff.mp hy).1
    exact ⟨hxBar, y, P.constr xBar, Δ, hz, hΔ, hPsi.le, hy, by simp⟩

/-! ### Partial augmented Lagrangian and squared-distance feasibility measure -/

/-- Auxiliary projected slack $s_\mu(x, y) = \mathrm{proj}_{\mathcal{C}}(c(x) + \mu y)$. -/
noncomputable def augSlack {n m : ℕ} (P : MixedIntegerNLP n m) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  Optimization.metricProj P.constrSet (P.constr x + μ • y)

/-- Unapplied definition of `augSlack`. -/
lemma augSlack_def {n m : ℕ} (P : MixedIntegerNLP n m) (μ : ℝ) :
    P.augSlack μ = fun x y ↦ Optimization.metricProj P.constrSet (P.constr x + μ • y) := by rfl

/-- Pointwise evaluation of `augSlack`. -/
@[simp, grind =]
lemma augSlack_apply {n m : ℕ} (P : MixedIntegerNLP n m) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.augSlack μ x y = Optimization.metricProj P.constrSet (P.constr x + μ • y) := by rfl

/-- Membership `s_\mu(x, y) ∈ \mathcal{C}`. -/
lemma augSlack_mem {n m : ℕ} (P : MixedIntegerNLP n m) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.augSlack μ x y ∈ P.constrSet :=
  Optimization.metricProj_mem P.constrSet_nonempty P.isClosed_constrSet P.convex_constrSet _

/-- Auxiliary multiplier update $y_\mu(x, y) = y + \mu^{-1}(c(x) - s_\mu(x, y))$. -/
noncomputable def augMultiplier {n m : ℕ} (P : MixedIntegerNLP n m) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  y + μ⁻¹ • (P.constr x - P.augSlack μ x y)

/-- Unapplied definition of `augMultiplier`. -/
lemma augMultiplier_def {n m : ℕ} (P : MixedIntegerNLP n m) (μ : ℝ) :
    P.augMultiplier μ = fun x y ↦ y + μ⁻¹ • (P.constr x - P.augSlack μ x y) := by rfl

/-- Pointwise evaluation of `augMultiplier`. -/
@[simp, grind =]
lemma augMultiplier_apply {n m : ℕ} (P : MixedIntegerNLP n m) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.augMultiplier μ x y = y + μ⁻¹ • (P.constr x - P.augSlack μ x y) := by rfl

/-- Scaled residual identity `μ⁻¹ • ((c(x) + μ • y) - s_μ(x, y)) = y_μ(x, y)` for `μ ≠ 0`. -/
lemma inv_smul_sub_augSlack_eq_augMultiplier {n m : ℕ} (P : MixedIntegerNLP n m) {μ : ℝ}
    (hμ : μ ≠ 0) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    μ⁻¹ • (P.constr x + μ • y - P.augSlack μ x y) = P.augMultiplier μ x y := by
  have hSub : P.constr x + μ • y - P.augSlack μ x y = μ • y + (P.constr x - P.augSlack μ x y) := by
    abel
  rw [hSub, smul_add, inv_smul_smul₀ hμ, augMultiplier_apply]

/-- Normal-cone inclusion `y_μ(x, y) ∈ N_{\mathcal{C}}(s_μ(x, y))` for `0 < μ`. -/
theorem augMultiplier_mem_normalCone {n m : ℕ} (P : MixedIntegerNLP n m) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.augMultiplier μ x y ∈ Optimization.normalCone P.constrSet (P.augSlack μ x y) := by
  rw [← P.inv_smul_sub_augSlack_eq_augMultiplier hμ.ne', augSlack_apply]
  exact Optimization.smul_sub_metricProj_mem_normalCone P.constrSet_nonempty P.isClosed_constrSet
    P.convex_constrSet (P.constr x + μ • y) (inv_nonneg.mpr hμ.le)

/-- Partial augmented Lagrangian
$\mathcal{L}_\mu(x, y) = f(x) + \frac{1}{2\mu} \mathrm{dist}_{\mathcal{C}}^2(c(x) + \mu y)
- \frac{\mu}{2}\|y\|^2$. -/
noncomputable def augLagrangian {n m : ℕ} (P : MixedIntegerNLP n m) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.obj x + (1 / (2 * μ)) * Metric.infDist (P.constr x + μ • y) P.constrSet ^ 2 -
    (μ / 2) * ‖y‖ ^ 2

/-- Unapplied definition of `augLagrangian`. -/
lemma augLagrangian_def {n m : ℕ} (P : MixedIntegerNLP n m) (μ : ℝ) :
    P.augLagrangian μ = fun x y ↦
      P.obj x + (1 / (2 * μ)) * Metric.infDist (P.constr x + μ • y) P.constrSet ^ 2 -
        (μ / 2) * ‖y‖ ^ 2 := by rfl

/-- Pointwise evaluation of `augLagrangian`. -/
@[simp, grind =]
lemma augLagrangian_apply {n m : ℕ} (P : MixedIntegerNLP n m) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.augLagrangian μ x y =
      P.obj x + (1 / (2 * μ)) * Metric.infDist (P.constr x + μ • y) P.constrSet ^ 2 -
        (μ / 2) * ‖y‖ ^ 2 := by rfl

/-- Primal `HasGradientAt` formula for `augLagrangian`:
$\nabla_x \mathcal{L}_\mu(x, y) = \nabla f(x) + D c(x)^* y_\mu(x, y)$ for `0 < μ`. -/
theorem hasGradientAt_augLagrangian_primal {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun w ↦ P.augLagrangian μ w y)
      (∇ P.obj x + (fderiv ℝ P.constr x).adjoint (P.augMultiplier μ x y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  have hObj := hasGradientAt_iff_hasFDerivAt.mp (hSmooth.differentiable_obj x).hasGradientAt
  have hHalf := Optimization.hasFDerivAt_half_infDist_sq P.constrSet_nonempty P.isClosed_constrSet
    P.convex_constrSet (P.constr x + μ • y)
  have hInner : HasFDerivAt (fun w ↦ P.constr w + μ • y) (fderiv ℝ P.constr x) x :=
    (hSmooth.differentiable_constr x).hasFDerivAt.add_const (μ • y)
  have hPen := (hHalf.comp x hInner).const_mul μ⁻¹
  have hFnEq : (fun w ↦ P.augLagrangian μ w y) = fun w ↦
      (P.obj w + μ⁻¹ * ((1 / 2 : ℝ) * Metric.infDist (P.constr w + μ • y) P.constrSet ^ 2)) -
        (μ / 2) * ‖y‖ ^ 2 := by
    ext w; simp only [augLagrangian_apply]; ring
  rw [hFnEq]
  have hDerivEq : μ⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (P.constr x + μ • y - P.augSlack μ x y)).comp (fderiv ℝ P.constr x) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((fderiv ℝ P.constr x).adjoint (P.augMultiplier μ x y)) := by
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      ← P.inv_smul_sub_augSlack_eq_augMultiplier hμ.ne', inner_smul_left, RCLike.conj_to_real,
      smul_eq_mul]
  exact (hObj.fun_add (hDerivEq ▸ hPen)).sub_const ((μ / 2) * ‖y‖ ^ 2)

/-- Primal gradient formula $\nabla_x \mathcal{L}_\mu(x, y) = \nabla f(x) + D c(x)^* y_\mu(x, y)$.
-/
theorem gradient_augLagrangian_primal {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun w ↦ P.augLagrangian μ w y) x =
      ∇ P.obj x + (fderiv ℝ P.constr x).adjoint (P.augMultiplier μ x y) :=
  (P.hasGradientAt_augLagrangian_primal hSmooth hμ x y).gradient

/-- Primal gradient identity $\nabla_x \mathcal{L}_\mu(x, \widehat{y}) =
\nabla_x \mathcal{L}(x, y_\mu(x, \widehat{y}))$. -/
theorem gradient_augLagrangian_primal_eq_lagrangian {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) {μ : ℝ} (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun w ↦ P.augLagrangian μ w yHat) x =
      ∇ (fun w ↦ P.lagrangian w (P.augMultiplier μ x yHat)) x := by
  rw [P.gradient_augLagrangian_primal hSmooth hμ x yHat,
    P.gradient_lagrangian_primal hSmooth x (P.augMultiplier μ x yHat)]

/-- Primal $C^1$ regularity of `augLagrangian` for `0 < μ` under `P.IsSmooth`. -/
theorem contDiff_augLagrangian_primal {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) {μ : ℝ} (_hμ : 0 < μ) (y : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ 1 (fun w ↦ P.augLagrangian μ w y) := by
  have hHalf := Optimization.contDiff_half_infDist_sq P.constrSet_nonempty P.isClosed_constrSet
    P.convex_constrSet
  have hComp : ContDiff ℝ 1
      (fun w ↦ (1 / 2 : ℝ) * Metric.infDist (P.constr w + μ • y) P.constrSet ^ 2) :=
    hHalf.comp (hSmooth.contDiff_constr.add contDiff_const)
  have hFnEq : (fun w ↦ P.augLagrangian μ w y) = fun w ↦
      P.obj w + μ⁻¹ * ((1 / 2 : ℝ) * Metric.infDist (P.constr w + μ • y) P.constrSet ^ 2) -
        (μ / 2) * ‖y‖ ^ 2 := by
    ext w; simp only [augLagrangian_apply]; ring
  rw [hFnEq]
  exact (hSmooth.contDiff_obj.add (contDiff_const.mul hComp)).sub contDiff_const

/-- Dual `HasGradientAt` formula $\nabla_y \mathcal{L}_\mu(x, y) = c(x) - s_\mu(x, y)$ for `0 < μ`.
-/
theorem hasGradientAt_augLagrangian_dual {n m : ℕ} (P : MixedIntegerNLP n m) {μ : ℝ}
    (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun v ↦ P.augLagrangian μ x v) (P.constr x - P.augSlack μ x y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hHalf := Optimization.hasFDerivAt_half_infDist_sq P.constrSet_nonempty P.isClosed_constrSet
    P.convex_constrSet (P.constr x + μ • y)
  have hAff : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) ↦ P.constr x + μ • v)
      (μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) y :=
    ((hasFDerivAt_id y).const_smul μ).const_add (P.constr x)
  have hPen := ((hHalf.comp y hAff).const_mul μ⁻¹).const_add (P.obj x)
  have hQuad := ((hasFDerivAt_id y).norm_sq).const_mul (μ / 2)
  have hFnEq : (fun v ↦ P.augLagrangian μ x v) = fun v ↦
      (P.obj x + μ⁻¹ * ((1 / 2 : ℝ) * Metric.infDist (P.constr x + μ • v) P.constrSet ^ 2)) -
        (μ / 2) * ‖v‖ ^ 2 := by
    ext v; simp only [augLagrangian_apply]; ring
  rw [hFnEq]
  have hDiff := hPen.sub hQuad
  have hLinEq : μ⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (P.constr x + μ • y - P.augSlack μ x y)).comp
          (μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) -
        (μ / 2) • ((2 : ℕ) • innerSL ℝ y) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (P.constr x - P.augSlack μ x y) := by
    ext u
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      inner_smul_right, inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    rw [show P.augSlack μ x y = Optimization.metricProj P.constrSet (P.constr x + μ • y) from rfl]
    field_simp [hμ.ne']
    ring
  exact hLinEq ▸ hDiff

/-- Dual gradient formula $\nabla_y \mathcal{L}_\mu(x, y) = c(x) - s_\mu(x, y)$ for `0 < μ`. -/
theorem gradient_augLagrangian_dual {n m : ℕ} (P : MixedIntegerNLP n m) {μ : ℝ}
    (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun v ↦ P.augLagrangian μ x v) y = P.constr x - P.augSlack μ x y :=
  (P.hasGradientAt_augLagrangian_dual hμ x y).gradient

/-- Dual `HasGradientAt` formula for the negated augmented Lagrangian
$\nabla_y (-\mathcal{L}_\mu(x, y)) = -(c(x) - s_\mu(x, y))$ for `0 < μ`. -/
theorem hasGradientAt_neg_augLagrangian_dual {n m : ℕ} (P : MixedIntegerNLP n m) {μ : ℝ}
    (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun v ↦ -P.augLagrangian μ x v) (-(P.constr x - P.augSlack μ x y)) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact (hasGradientAt_iff_hasFDerivAt.mp (P.hasGradientAt_augLagrangian_dual hμ x y)).fun_neg

/-- Dual gradient formula for the negated augmented Lagrangian
$\nabla_y (-\mathcal{L}_\mu(x, y)) = -(c(x) - s_\mu(x, y))$ for `0 < μ`. -/
theorem gradient_neg_augLagrangian_dual {n m : ℕ} (P : MixedIntegerNLP n m) {μ : ℝ}
    (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun v ↦ -P.augLagrangian μ x v) y = -(P.constr x - P.augSlack μ x y) :=
  (P.hasGradientAt_neg_augLagrangian_dual hμ x y).gradient

/-- Squared-distance constraint-violation feasibility measure
$\mathcal{F}(x) = \frac{1}{2} \mathrm{dist}_{\mathcal{C}}^2(c(x))$. -/
noncomputable def feasibilityObj {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * Metric.infDist (P.constr x) P.constrSet ^ 2

/-- Unapplied definition of `feasibilityObj`. -/
lemma feasibilityObj_def {n m : ℕ} (P : MixedIntegerNLP n m) :
    P.feasibilityObj = fun x ↦ (1 / 2 : ℝ) * Metric.infDist (P.constr x) P.constrSet ^ 2 := by rfl

/-- Pointwise evaluation of `feasibilityObj`. -/
@[simp, grind =]
lemma feasibilityObj_apply {n m : ℕ} (P : MixedIntegerNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.feasibilityObj x = (1 / 2 : ℝ) * Metric.infDist (P.constr x) P.constrSet ^ 2 := by rfl

/-- `HasGradientAt` formula for the feasibility measure:
$\nabla \mathcal{F}(x) = D c(x)^* (c(x) - \mathrm{proj}_{\mathcal{C}}(c(x)))$. -/
theorem hasGradientAt_feasibilityObj {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt P.feasibilityObj
      ((fderiv ℝ P.constr x).adjoint
        (P.constr x - Optimization.metricProj P.constrSet (P.constr x))) x := by
  rw [hasGradientAt_iff_hasFDerivAt, feasibilityObj_def]
  have hHalf := Optimization.hasFDerivAt_half_infDist_sq P.constrSet_nonempty P.isClosed_constrSet
    P.convex_constrSet (P.constr x)
  have hComp := hHalf.comp x (hSmooth.differentiable_constr x).hasFDerivAt
  have hEq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
        (P.constr x - Optimization.metricProj P.constrSet (P.constr x))).comp
        (fderiv ℝ P.constr x) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((fderiv ℝ P.constr x).adjoint
          (P.constr x - Optimization.metricProj P.constrSet (P.constr x))) := by
    ext u; simp [ContinuousLinearMap.adjoint_inner_left]
  exact hEq ▸ hComp

/-- Gradient formula $\nabla \mathcal{F}(x) = D c(x)^* (c(x) - \mathrm{proj}_{\mathcal{C}}(c(x)))$.
-/
theorem gradient_feasibilityObj {n m : ℕ} (P : MixedIntegerNLP n m)
    (hSmooth : P.IsSmooth) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ P.feasibilityObj x =
      (fderiv ℝ P.constr x).adjoint
        (P.constr x - Optimization.metricProj P.constrSet (P.constr x)) :=
  (P.hasGradientAt_feasibilityObj hSmooth x).gradient

/-- `C¹` regularity of `feasibilityObj` under `P.IsSmooth`. -/
theorem contDiff_feasibilityObj {n m : ℕ} (P : MixedIntegerNLP n m) (hSmooth : P.IsSmooth) :
    ContDiff ℝ 1 P.feasibilityObj :=
  (Optimization.contDiff_half_infDist_sq P.constrSet_nonempty P.isClosed_constrSet
    P.convex_constrSet).comp hSmooth.contDiff_constr

end MixedIntegerNLP

end Papers.arxiv_2406_12436
