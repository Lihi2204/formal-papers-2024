module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin, Asmaa
   Abdo, Mohammad Alcheikh, "Optimal Convergence Rate for Mirror Descent Methods with special
   Time-Varying Step Sizes Rules", arXiv:2401.04754, https://arxiv.org/abs/2401.04754. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Fundamentals of Mirror Descent and Time-Varying Summation Bounds

This module formalizes the foundational convex-analytic, dual-norm, Bregman-divergence, and
summation machinery under standard Lean axioms for `arXiv:2401.04754` ("Optimal Convergence Rate
for Mirror Descent Methods with special Time-Varying Step Sizes Rules"), establishing the tools of
the fundamentals section together with the shared subgradient, telescoping, and real power-sum
infrastructure used across the constrained, composite, and functionally constrained mirror-descent
analyses.

## Main declarations

- Dual norm and Fenchel–Young inequality:
  `norm_strongDual_eq_sSup_closedUnitBall`, `exists_isGreatest_dual_apply_closedUnitBall`,
  `exists_mem_closedUnitBall_dual_apply_eq_norm`, `abs_apply_le_fenchel_young`,
  `fenchel_young_ineq`.
- Extended-real domains, subdifferentials, and constrained subgradients:
  `effDom`, `effDom_def`, `mem_effDom_iff`, `effDom_eq_setOf_ne_top`,
  `normedSubdiff`, `normedSubdiff_def`, `mem_normedSubdiff_iff`, `mem_normedSubdiff_iff_toReal`,
  `toReal_add_le_toReal_of_mem_normedSubdiff`, `subdiffDom`, `subdiffDom_def`,
  `mem_subdiffDom_iff`, `subdiffDom_subset_effDom`, `IsProperClosedConvex`,
  `isProperClosedConvex_def`, `IsProperClosedConvex.ne_bot`, `IsProperClosedConvex.exists_ne_top`,
  `IsProperClosedConvex.lowerSemicontinuous`, `IsProperClosedConvex.convex_epigraph`,
  `IsProperClosedConvex.convex_effDom`, `IsProperClosedConvex.convexOn_toReal`,
  `isProperClosedConvex_ite`, `subdiffOn`, `subdiffOn_def`, `mem_subdiffOn_iff`,
  `subdiffOn_mono_set`, `mem_subdiffOn_univ_iff_mem_normedSubdiff_coe`,
  `mem_subdiffOn_iff_mem_normedSubdiff_ite`, `normedSubdiff_eq_subdiffOn_toReal`,
  `normedSubdiff_subset_subdiffOn_toReal`, `hasFDerivWithinAt_mem_subdiffOn`,
  `hasFDerivAt_mem_subdiffOn`, `mem_subdiffOn_finset_sup'`, `exists_mem_subdiffOn_norm_le`,
  `exists_mem_subdiffOn_norm_le_of_lipschitzOnWith`, `lipschitz_of_subdiffOn_norm_le`,
  `convexOn_of_subdiffOn_nonempty`, `convexOn_and_lipschitz_iff_subdiffOn_norm_le`,
  `chooseSubgrad`, `chooseSubgrad_def`, `chooseSubgrad_mem_subdiffOn`, `norm_chooseSubgrad_le`.
- Bregman strong convexity, three-points identity, and one-step mirror-descent bound:
  `bregmanDivergence_ge_half_sigma_norm_sq`, `bregman_three_points_identity`,
  `HasFDerivAt.bregman_three_points_identity`, `ereal_subdiff_eq_singleton_fderiv`,
  `three_points_lemma`, `three_points_lemma_ereal`, `mirror_step_subgrad_le`.
- Weighted ergodic averages and Bregman telescoping inequalities:
  `weightedAvg`, `weightedAvg_def`, `weightedAvg_mem`, `weightedAvg_mem_of_pos`,
  `convexOn_weightedAvg_le`, `convexOn_weightedAvg_le_of_pos`, `convexOn_weightedAvg_le_const`,
  `weightedAvg_const_mul`, `weightedAvg_const_one`, `weightedAvg_rpow_zero`,
  `weightedAvg_rpow_neg_one`, `sum_Icc_sub_succ`, `weighted_bregman_telescope_le_of_upper_bound`,
  `weighted_bregman_telescope_le`, `weighted_bregman_telescope_m_neg_one_le`,
  `weighted_composite_shift_le`.
- Canonical time-varying step sizes and harmonic / fractional-power sum bounds:
  `canonicalStepSize`, `canonicalStepSize_def`, `canonicalStepSize_pos`, `canonicalStepSize_anti`,
  `canonicalStepSize_rpow_neg`, `weightedAvg_canonicalStepSize_rpow`, `sum_inv_le_one_add_log`,
  `two_mul_sqrt_succ_sub_two_lt_sum_inv_sqrt`, `two_mul_sqrt_succ_sub_two_le_sum_inv_sqrt`,
  `sqrt_le_two_sqrt_two_mul_sqrt_succ_sub_one`, `sum_inv_sqrt_lt_two_mul_sqrt`,
  `sum_inv_sqrt_le_two_mul_sqrt`, `two_mul_sqrt_rpow_div_lt_sum_sqrt_rpow`,
  `two_mul_sqrt_rpow_div_le_sum_sqrt_rpow`, `sum_sqrt_rpow_sub_one_le`.

## Source correspondence

- `mainFullpaper.tex`:
  - Dual norm formula on $\mathbf{E}^*$: `norm_strongDual_eq_sSup_closedUnitBall`,
    `exists_isGreatest_dual_apply_closedUnitBall`, `exists_mem_closedUnitBall_dual_apply_eq_norm`.
  - `\label{eq_breg}`: `bregmanDivergence_ge_half_sigma_norm_sq`.
  - Effective domain and subdifferentials: `effDom`, `normedSubdiff`, `subdiffDom`,
    `IsProperClosedConvex`, `subdiffOn`, `exists_mem_subdiffOn_norm_le`, `chooseSubgrad`.
  - `\label{three_points_lemma}`:
    `ereal_subdiff_eq_singleton_fderiv`, `three_points_lemma`, `three_points_lemma_ereal`,
    `bregman_three_points_identity`, `HasFDerivAt.bregman_three_points_identity`.
  - `\label{Fenchel_Young_ineq}`: `fenchel_young_ineq`, `abs_apply_le_fenchel_young`.
  - Shared mirror-descent step, weighted telescoping, and step-size / power-sum inequalities:
    `mirror_step_subgrad_le`, `weightedAvg`,
    `weighted_bregman_telescope_le`, `weighted_bregman_telescope_m_neg_one_le`,
    `weighted_composite_shift_le`, `canonicalStepSize`, `sum_inv_le_one_add_log`,
    `two_mul_sqrt_succ_sub_two_le_sum_inv_sqrt`, `sqrt_le_two_sqrt_two_mul_sqrt_succ_sub_one`,
    `sum_inv_sqrt_lt_two_mul_sqrt`, `sum_inv_sqrt_le_two_mul_sqrt`,
    `two_mul_sqrt_rpow_div_lt_sum_sqrt_rpow`, `two_mul_sqrt_rpow_div_le_sum_sqrt_rpow`,
    `sum_sqrt_rpow_sub_one_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2401_04754

/-! ### Dual Norm Characterization and Fenchel–Young Inequality -/

section DualNormAndFenchelYoung

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any real seminormed space `E`, the dual operator norm `‖y‖` of `y : StrongDual ℝ E` equals
the supremum of `y x` over `x` in the closed unit ball `Metric.closedBall 0 1`. -/
theorem norm_strongDual_eq_sSup_closedUnitBall (y : StrongDual ℝ E) :
    ‖y‖ = sSup ((fun x : E ↦ y x) '' Metric.closedBall (0 : E) 1) := by
  set S : Set ℝ := (fun x : E ↦ y x) '' Metric.closedBall (0 : E) 1
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, Metric.mem_closedBall_self zero_le_one, y.map_zero⟩
  have hub : ∀ r ∈ S, r ≤ ‖y‖ := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
    exact (le_abs_self (y x)).trans <| (Real.norm_eq_abs (y x)).symm ▸
      (y.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg y) hx_norm)
  have hbdd : BddAbove S := ⟨‖y‖, hub⟩
  have h_apply_le : ∀ z : E, y z ≤ sSup S * ‖z‖ := fun z ↦ by
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
    · have hyz : |y z| ≤ 0 := (Real.norm_eq_abs (y z)) ▸
        (y.le_opNorm z).trans (by rw [← hz0, mul_zero])
      rw [← hz0, mul_zero]; exact (le_abs_self (y z)).trans hyz
    · set u : E := ‖z‖⁻¹ • z
      have hu_ball : u ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
      have hu_le : y u ≤ sSup S := le_csSup hbdd ⟨u, hu_ball, rfl⟩
      rwa [show y u = ‖z‖⁻¹ * y z by simp [u], inv_mul_le_iff₀ hz_pos, mul_comm] at hu_le
  refine le_antisymm ?_ (csSup_le ⟨0, h0_mem⟩ hub)
  refine ContinuousLinearMap.opNorm_le_bound y (le_csSup hbdd h0_mem) fun x ↦ ?_
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_, h_apply_le x⟩
  have hneg := h_apply_le (-x); rw [map_neg, norm_neg] at hneg; linarith

/-- Two-sided **Fenchel–Young inequality** on a real seminormed space `E`: for any `a : E`,
`b : StrongDual ℝ E`, and `0 < lam`, `|b a| ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2`. -/
theorem abs_apply_le_fenchel_young (a : E) (b : StrongDual ℝ E) {lam : ℝ} (hlam : 0 < lam) :
    |b a| ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2 := by
  have hop : |b a| ≤ ‖b‖ * ‖a‖ := (Real.norm_eq_abs (b a)) ▸ b.le_opNorm a
  have hsq : 0 ≤ (‖a‖ - lam * ‖b‖) ^ 2 / (2 * lam) :=
    div_nonneg (sq_nonneg _) (mul_pos zero_lt_two hlam).le
  have hid : ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2 - ‖b‖ * ‖a‖ =
      (‖a‖ - lam * ‖b‖) ^ 2 / (2 * lam) := by
    have hne : lam ≠ 0 := hlam.ne'; field_simp; ring
  linarith

/-- **Fenchel–Young inequality** on a real seminormed space `E`: for any `a : E`,
`b : StrongDual ℝ E`, and `0 < lam`, `b a ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2`. -/
theorem fenchel_young_ineq (a : E) (b : StrongDual ℝ E) {lam : ℝ} (hlam : 0 < lam) :
    b a ≤ ‖a‖ ^ 2 / (2 * lam) + lam * ‖b‖ ^ 2 / 2 :=
  (le_abs_self (b a)).trans (abs_apply_le_fenchel_young a b hlam)

end Seminormed

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space `E`, the dual norm `‖y‖` of `y : StrongDual ℝ E` is
attained as the maximum of `y x` over the compact closed unit ball `Metric.closedBall 0 1`. -/
theorem exists_isGreatest_dual_apply_closedUnitBall (y : StrongDual ℝ E) :
    IsGreatest ((fun x : E ↦ y x) '' Metric.closedBall (0 : E) 1) ‖y‖ := by
  set S : Set ℝ := (fun x : E ↦ y x) '' Metric.closedBall (0 : E) 1
  have hK : IsCompact S := (isCompact_closedBall (0 : E) 1).image y.continuous
  have hne : S.Nonempty := ⟨y 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  rw [norm_strongDual_eq_sSup_closedUnitBall y]
  exact ⟨hK.sSup_mem hne, fun _ hr ↦ le_csSup hK.bddAbove hr⟩

/-- On a finite-dimensional real normed space `E`, every `y : StrongDual ℝ E` attains its dual norm
`‖y‖` at some vector `x` in the closed unit ball `Metric.closedBall 0 1`. -/
theorem exists_mem_closedUnitBall_dual_apply_eq_norm (y : StrongDual ℝ E) :
    ∃ x ∈ Metric.closedBall (0 : E) 1, y x = ‖y‖ :=
  (exists_isGreatest_dual_apply_closedUnitBall y).1

end FiniteDim

end DualNormAndFenchelYoung

/-! ### Extended-Real Domains, Subdifferentials, and McShane–Hahn–Banach Theorem -/

section Subdifferentials

section DomainOnly

variable {E : Type*}

/-- The finite effective domain `{x : E | f x ≠ ⊥ ∧ f x ≠ ⊤}` of `f : E → EReal`. -/
def effDom (f : E → EReal) : Set E := {x : E | f x ≠ ⊥ ∧ f x ≠ ⊤}

theorem effDom_def (f : E → EReal) : effDom f = {x : E | f x ≠ ⊥ ∧ f x ≠ ⊤} := rfl

@[simp, grind =]
theorem mem_effDom_iff {f : E → EReal} {x : E} : x ∈ effDom f ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ := Iff.rfl

/-- When `f : E → EReal` never takes `⊥`, `effDom f` coincides with `{x : E | f x ≠ ⊤}`. -/
theorem effDom_eq_setOf_ne_top {f : E → EReal} (hbot : ∀ x, f x ≠ ⊥) :
    effDom f = {x : E | f x ≠ ⊤} := by ext x; simp [hbot x]

end DomainOnly

section SeminormedSubdiff

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The convex subdifferential `∂f(x) ⊆ StrongDual ℝ E` of `f : E → EReal` at `x : E`. -/
def normedSubdiff (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  TauCeti.subdifferential (topDualPairing ℝ E).flip f x

theorem normedSubdiff_def (f : E → EReal) (x : E) :
    normedSubdiff f x = TauCeti.subdifferential (topDualPairing ℝ E).flip f x := rfl

@[simp, grind =]
theorem mem_normedSubdiff_iff {f : E → EReal} {x : E} {g : StrongDual ℝ E} :
    g ∈ normedSubdiff f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y : E, f x + (g (y - x) : EReal) ≤ f y :=
  TauCeti.mem_subdifferential_iff (topDualPairing ℝ E).flip

/-- Characterization of `normedSubdiff` via real representatives on `effDom f`. -/
theorem mem_normedSubdiff_iff_toReal {f : E → EReal} {x : E} {g : StrongDual ℝ E}
    (hbot : ∀ z, f z ≠ ⊥) (hx : f x ≠ ⊤) :
    g ∈ normedSubdiff f x ↔ ∀ y ∈ effDom f, (f x).toReal + g (y - x) ≤ (f y).toReal := by
  rw [normedSubdiff_def,
    TauCeti.mem_subdifferential_iff_forall_toReal_add_le (topDualPairing ℝ E).flip hbot hx]
  exact forall_congr' fun y ↦ by simp [mem_effDom_iff, hbot y]

/-- Real-representative subgradient inequality for `g ∈ normedSubdiff f x` when `f y ≠ ⊤`. -/
theorem toReal_add_le_toReal_of_mem_normedSubdiff {f : E → EReal} {x y : E}
    {g : StrongDual ℝ E} (hg : g ∈ normedSubdiff f x) (hy : f y ≠ ⊤) :
    (f x).toReal + g (y - x) ≤ (f y).toReal :=
  TauCeti.toReal_add_le_toReal_of_mem_subdifferential (topDualPairing ℝ E).flip hg hy

/-- The domain of subdifferentiability `dom(∂f) = {x : E | (normedSubdiff f x).Nonempty}`. -/
def subdiffDom (f : E → EReal) : Set E := {x : E | (normedSubdiff f x).Nonempty}

theorem subdiffDom_def (f : E → EReal) : subdiffDom f = {x : E | (normedSubdiff f x).Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_subdiffDom_iff {f : E → EReal} {x : E} :
    x ∈ subdiffDom f ↔ (normedSubdiff f x).Nonempty := Iff.rfl

/-- Every point of subdifferentiability lies in the finite effective domain. -/
theorem subdiffDom_subset_effDom (f : E → EReal) : subdiffDom f ⊆ effDom f := by
  rintro x ⟨g, hg⟩; exact ⟨(mem_normedSubdiff_iff.mp hg).1, (mem_normedSubdiff_iff.mp hg).2.1⟩

/-- Predicate stating that `f : E → EReal` is proper, closed (lower semicontinuous), and convex. -/
def IsProperClosedConvex (f : E → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧ LowerSemicontinuous f ∧
    Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

theorem isProperClosedConvex_def (f : E → EReal) :
    IsProperClosedConvex f ↔
      (∀ x, f x ≠ ⊥) ∧ (∃ x, f x ≠ ⊤) ∧ LowerSemicontinuous f ∧
        Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := Iff.rfl

/-- A proper closed convex extended-real function never takes `⊥`. -/
theorem IsProperClosedConvex.ne_bot {f : E → EReal} (hf : IsProperClosedConvex f) (x : E) :
    f x ≠ ⊥ := hf.1 x

/-- A proper closed convex extended-real function is finite at some point. -/
theorem IsProperClosedConvex.exists_ne_top {f : E → EReal} (hf : IsProperClosedConvex f) :
    ∃ x, f x ≠ ⊤ := hf.2.1

/-- A proper closed convex extended-real function is lower semicontinuous. -/
theorem IsProperClosedConvex.lowerSemicontinuous {f : E → EReal} (hf : IsProperClosedConvex f) :
    LowerSemicontinuous f := hf.2.2.1

/-- A proper closed convex extended-real function has convex real epigraph. -/
theorem IsProperClosedConvex.convex_epigraph {f : E → EReal} (hf : IsProperClosedConvex f) :
    Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := hf.2.2.2

/-- The effective domain `effDom f` of a proper closed convex function is convex. -/
theorem IsProperClosedConvex.convex_effDom {f : E → EReal} (hf : IsProperClosedConvex f) :
    Convex ℝ (effDom f) := by
  rw [effDom_eq_setOf_ne_top hf.ne_bot]; exact TauCeti.convex_setOf_ne_top hf.convex_epigraph

/-- The real representative `x ↦ (f x).toReal` of `hf : IsProperClosedConvex f` is convex on
`effDom f`. -/
theorem IsProperClosedConvex.convexOn_toReal {f : E → EReal} (hf : IsProperClosedConvex f) :
    ConvexOn ℝ (effDom f) (fun x ↦ (f x).toReal) := by
  rw [effDom_eq_setOf_ne_top hf.ne_bot]
  exact TauCeti.convexOn_toReal hf.convex_epigraph hf.ne_bot

/-- Extending a continuous convex function `h : E → ℝ` on a nonempty closed convex set `Q` by `⊤`
outside `Q` yields an `IsProperClosedConvex` functional. -/
theorem isProperClosedConvex_ite {Q : Set E} [DecidablePred (· ∈ Q)] {h : E → ℝ}
    (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q) (hh_conv : ConvexOn ℝ Q h)
    (hh_cont : ContinuousOn h Q) :
    IsProperClosedConvex (fun x ↦ if x ∈ Q then (h x : EReal) else ⊤) := by
  refine ⟨TauCeti.ite_ne_bot, ?_, ?_, TauCeti.convexOn_iff_convex_epigraph_ite.mp hh_conv⟩
  · obtain ⟨x₀, hx₀⟩ := hQ_ne; exact ⟨x₀, by simp [hx₀]⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      suffices (fun x ↦ if x ∈ Q then (h x : EReal) else ⊤) ⁻¹' Iic (⊥ : EReal) = ∅ by
        rw [this]; exact isClosed_empty
      ext x; simp [TauCeti.ite_ne_bot x]
    | top =>
      suffices (fun x ↦ if x ∈ Q then (h x : EReal) else ⊤) ⁻¹' Iic (⊤ : EReal) = univ by
        rw [this]; exact isClosed_univ
      ext x; simp
    | coe r =>
      have hsub : (fun x ↦ if x ∈ Q then (h x : EReal) else ⊤) ⁻¹' Iic (r : EReal) =
          Q ∩ h ⁻¹' Iic r := by ext x; by_cases hx : x ∈ Q <;> simp [hx]
      rw [hsub]; exact hh_cont.preimage_isClosed_of_isClosed hQ_cl isClosed_Iic

/-- The constrained subdifferential of `f : E → ℝ` on `Q : Set E` at `x : E`. -/
def subdiffOn (f : E → ℝ) (Q : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {g : StrongDual ℝ E | ∀ y ∈ Q, f x + g (y - x) ≤ f y}

theorem subdiffOn_def (f : E → ℝ) (Q : Set E) (x : E) :
    subdiffOn f Q x = {g : StrongDual ℝ E | ∀ y ∈ Q, f x + g (y - x) ≤ f y} := rfl

@[simp, grind =]
theorem mem_subdiffOn_iff {f : E → ℝ} {Q : Set E} {x : E} {g : StrongDual ℝ E} :
    g ∈ subdiffOn f Q x ↔ ∀ y ∈ Q, f x + g (y - x) ≤ f y := Iff.rfl

/-- Restricting the constraint set `Q` enlarges `subdiffOn f Q x`. -/
theorem subdiffOn_mono_set {f : E → ℝ} {Q₁ Q₂ : Set E} (hQ : Q₁ ⊆ Q₂) (x : E) :
    subdiffOn f Q₂ x ⊆ subdiffOn f Q₁ x := fun _ hg y hy ↦ hg y (hQ hy)

/-- On `Set.univ`, `subdiffOn f Set.univ x` coincides with `normedSubdiff (f · : EReal) x`. -/
theorem mem_subdiffOn_univ_iff_mem_normedSubdiff_coe {f : E → ℝ} {x : E} {g : StrongDual ℝ E} :
    g ∈ subdiffOn f univ x ↔ g ∈ normedSubdiff (fun z ↦ (f z : EReal)) x := by
  rw [normedSubdiff_def, TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ E).flip f]
  simp [mem_subdiffOn_iff]

/-- At any `x ∈ Q`, `subdiffOn f Q x` coincides with `normedSubdiff` of `f` extended by `⊤`. -/
theorem mem_subdiffOn_iff_mem_normedSubdiff_ite {f : E → ℝ} {Q : Set E} [DecidablePred (· ∈ Q)]
    {x : E} (hx : x ∈ Q) {g : StrongDual ℝ E} :
    g ∈ subdiffOn f Q x ↔
      g ∈ normedSubdiff (fun z ↦ if z ∈ Q then (f z : EReal) else ⊤) x := by
  rw [normedSubdiff_def, TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ E).flip hx,
    mem_subdiffOn_iff]; rfl

/-- When `∀ z, f z ≠ ⊥` and `x ∈ effDom f`, `normedSubdiff f x` equals
`subdiffOn (fun z ↦ (f z).toReal) (effDom f) x`. -/
theorem normedSubdiff_eq_subdiffOn_toReal {f : E → EReal} {x : E}
    (hbot : ∀ z, f z ≠ ⊥) (hx : x ∈ effDom f) :
    normedSubdiff f x = subdiffOn (fun z ↦ (f z).toReal) (effDom f) x := by
  ext g; rw [mem_normedSubdiff_iff_toReal hbot hx.2, mem_subdiffOn_iff]

/-- Any `g ∈ normedSubdiff f x` restricts to `subdiffOn (fun z ↦ (f z).toReal) Q x` whenever
`Q ⊆ effDom f`. -/
theorem normedSubdiff_subset_subdiffOn_toReal {f : E → EReal} {Q : Set E}
    (hQ : Q ⊆ effDom f) (x : E) :
    normedSubdiff f x ⊆ subdiffOn (fun z ↦ (f z).toReal) Q x :=
  fun _ hg _ hy ↦ toReal_add_le_toReal_of_mem_normedSubdiff hg (hQ hy).2

/-- **Active-index subgradient rule for finite pointwise maxima**: if `i₀ ∈ s` attains
`s.sup' hs (fun i ↦ F i x) = F i₀ x` and `v ∈ subdiffOn (F i₀) Q x`, then `v` belongs to
`subdiffOn (fun z ↦ s.sup' hs (fun i ↦ F i z)) Q x`. -/
theorem mem_subdiffOn_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {F : ι → E → ℝ} {Q : Set E} {x : E} {i₀ : ι} {v : StrongDual ℝ E}
    (hi₀ : i₀ ∈ s) (hmax : s.sup' hs (fun i ↦ F i x) = F i₀ x)
    (hv : v ∈ subdiffOn (F i₀) Q x) :
    v ∈ subdiffOn (fun z ↦ s.sup' hs (fun i ↦ F i z)) Q x := fun y hy ↦ by
  change s.sup' hs (fun i ↦ F i x) + v (y - x) ≤ s.sup' hs (fun i ↦ F i y)
  rw [hmax]; exact (hv y hy).trans (le_sup' (fun i ↦ F i y) hi₀)

/-- **McShane–Hahn–Banach subgradient existence theorem**: if `f : E → ℝ` is convex and
`M`-Lipschitz (`0 ≤ M`) on `Q : Set E`, then at every `x ∈ Q` there exists a constrained
subgradient `g ∈ subdiffOn f Q x` with dual norm `‖g‖ ≤ M`. -/
theorem exists_mem_subdiffOn_norm_le {f : E → ℝ} {Q : Set E} {M : ℝ}
    (hf : ConvexOn ℝ Q f) (hM : 0 ≤ M)
    (hlip : ∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ M * ‖u - v‖) {x : E} (hx : x ∈ Q) :
    ∃ g ∈ subdiffOn f Q x, ‖g‖ ≤ M := by
  let S : E → Set ℝ := fun z ↦ (fun y ↦ f y + M * ‖z - y‖) '' Q
  let F : E → ℝ := fun z ↦ sInf (S z)
  have hS_ne : ∀ z : E, (S z).Nonempty := fun z ↦ ⟨f x + M * ‖z - x‖, x, hx, rfl⟩
  have hS_bdd : ∀ z : E, BddBelow (S z) := fun z ↦ by
    refine ⟨f x - M * ‖z - x‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have htri : ‖x - y‖ ≤ ‖z - y‖ + ‖z - x‖ := by
      rw [show x - y = (z - y) - (z - x) by abel]; exact norm_sub_le _ _
    linarith [(le_abs_self (f x - f y)).trans (hlip x hx y hy),
      mul_le_mul_of_nonneg_left htri hM]
  have hF_eq : ∀ u ∈ Q, F u = f u := fun u hu ↦ by
    refine le_antisymm (by simpa using csInf_le (hS_bdd u) ⟨u, hu, rfl⟩) (le_csInf (hS_ne u) ?_)
    rintro _ ⟨y, hy, rfl⟩; linarith [(le_abs_self (f u - f y)).trans (hlip u hu y hy)]
  have hF_sub_le : ∀ z₁ z₂ : E, F z₁ - M * ‖z₁ - z₂‖ ≤ F z₂ := fun z₁ z₂ ↦ by
    refine le_csInf (hS_ne z₂) ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [csInf_le (hS_bdd z₁) ⟨y, hy, rfl⟩,
      mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub z₁ z₂ y) hM]
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]; intro z₀; rw [Metric.continuousAt_iff]; intro ε hε
    have hM1 : 0 < M + 1 := by linarith
    refine ⟨ε / (M + 1), div_pos hε hM1, fun {z} hz ↦ ?_⟩
    rw [Real.dist_eq]
    have h2 := hF_sub_le z₀ z; rw [norm_sub_rev z₀ z] at h2
    have habs : |F z - F z₀| ≤ M * ‖z - z₀‖ :=
      abs_le.mpr ⟨by linarith [hF_sub_le z z₀], by linarith [hF_sub_le z z₀]⟩
    rw [dist_eq_norm] at hz
    have hlt2 : (M + 1) * ‖z - z₀‖ < ε := by
      have h := mul_lt_mul_of_pos_left hz hM1; rwa [mul_div_cancel₀ ε hM1.ne'] at h
    exact (habs.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))).trans_lt hlt2
  have hF_conv : ∀ z₁ z₂ : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      F (a • z₁ + b • z₂) ≤ a * F z₁ + b * F z₂ := by
    intro z₁ z₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [add_zero] at hab; subst hab; simp
    have hstep1 : ∀ y₂ ∈ Q,
        (F (a • z₁ + b • z₂) - b * (f y₂ + M * ‖z₂ - y₂‖)) / a ≤ F z₁ := fun y₂ hy₂ ↦ by
      refine le_csInf (hS_ne z₁) ?_
      rintro _ ⟨y₁, hy₁, rfl⟩
      rw [div_le_iff₀ ha_pos]
      have hy_comb : a • y₁ + b • y₂ ∈ Q := hf.1 hy₁ hy₂ ha hb hab
      have hF_le := csInf_le (hS_bdd (a • z₁ + b • z₂)) ⟨a • y₁ + b • y₂, hy_comb, rfl⟩
      have hf_comb : f (a • y₁ + b • y₂) ≤ a * f y₁ + b * f y₂ := by
        simpa [smul_eq_mul] using hf.2 hy₁ hy₂ ha hb hab
      have hnorm : ‖(a • z₁ + b • z₂) - (a • y₁ + b • y₂)‖ ≤
          a * ‖z₁ - y₁‖ + b * ‖z₂ - y₂‖ := by
        rw [show (a • z₁ + b • z₂) - (a • y₁ + b • y₂) = a • (z₁ - y₁) + b • (z₂ - y₂) by module]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      linarith [mul_le_mul_of_nonneg_left hnorm hM]
    have hstep2 : (F (a • z₁ + b • z₂) - a * F z₁) / b ≤ F z₂ := by
      refine le_csInf (hS_ne z₂) ?_
      rintro _ ⟨y₂, hy₂, rfl⟩
      rw [div_le_iff₀ hb_pos]; linarith [(div_le_iff₀ ha_pos).mp (hstep1 y₂ hy₂)]
    linarith [(div_le_iff₀ hb_pos).mp hstep2]
  let U : Set (E × ℝ) := {p : E × ℝ | F p.1 < p.2}
  have hU_open : IsOpen U := isOpen_lt (hF_cont.comp continuous_fst) continuous_snd
  have hU_conv : Convex ℝ U := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
    change F (a • p₁.1 + b • p₂.1) < a * p₁.2 + b * p₂.2
    have hle := hF_conv p₁.1 p₂.1 a b ha hb hab
    have hp₁' : F p₁.1 < p₁.2 := hp₁
    have hp₂' : F p₂.1 < p₂.2 := hp₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; linarith
    · linarith [mul_lt_mul_of_pos_left hp₁' ha_pos, mul_le_mul_of_nonneg_left hp₂'.le hb]
  have hx_notMem : (x, F x) ∉ U := lt_irrefl (F x)
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hU_conv hU_open hx_notMem
  let φL : StrongDual ℝ E := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hφ_decomp : ∀ (z : E) (r : ℝ), φ (z, r) = φL z + r * φ (0, 1) := fun z r ↦ by
    have hpair : ((z, r) : E × ℝ) = (z, 0) + r • ((0 : E), (1 : ℝ)) := by simp
    rw [hpair, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  have hc_pos : 0 < φ (0, 1) := by
    have hlt := hφ (x, F x + 1) (lt_add_one (F x))
    rw [hφ_decomp x (F x), hφ_decomp x (F x + 1)] at hlt; linarith
  set g : StrongDual ℝ E := -((φ (0, 1))⁻¹ • φL)
  have hg_sub_F : ∀ z : E, F x + g (z - x) ≤ F z := fun z ↦ by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlt := hφ (z, F z + ε) (lt_add_of_pos_right (F z) hε)
    rw [hφ_decomp x (F x), hφ_decomp z (F z + ε)] at hlt
    have hgx : g (z - x) = -(φ (0, 1))⁻¹ * (φL z - φL x) := by
      simp only [g, map_sub, neg_apply, smul_apply, smul_eq_mul]; ring
    rw [hgx]
    have hdiv := div_lt_div_of_pos_right hlt hc_pos
    have hc_ne : φ (0, 1) ≠ 0 := hc_pos.ne'
    have halg : F x + -(φ (0, 1))⁻¹ * (φL z - φL x) - (F z + ε) =
        (φL x + F x * φ (0, 1)) / φ (0, 1) - (φL z + (F z + ε) * φ (0, 1)) / φ (0, 1) := by
      field_simp; ring
    linarith
  refine ⟨g, fun y hy ↦ by simpa only [hF_eq x hx, hF_eq y hy] using hg_sub_F y, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound g hM fun v ↦ ?_
  have hv_upper : ∀ w : E, g w ≤ M * ‖w‖ := fun w ↦ by
    have h1 := hg_sub_F (x + w); have h2 := hF_sub_le (x + w) x
    rw [add_sub_cancel_left] at h1 h2; linarith
  rw [Real.norm_eq_abs]; refine abs_le.mpr ⟨?_, hv_upper v⟩
  have hneg := hv_upper (-v); rw [map_neg, norm_neg] at hneg; linarith

/-- `LipschitzOnWith` formulation of `exists_mem_subdiffOn_norm_le`. -/
theorem exists_mem_subdiffOn_norm_le_of_lipschitzOnWith {f : E → ℝ} {Q : Set E} {K : ℝ≥0}
    (hf : ConvexOn ℝ Q f) (hlip : LipschitzOnWith K f Q) {x : E} (hx : x ∈ Q) :
    ∃ g ∈ subdiffOn f Q x, ‖g‖ ≤ (K : ℝ) :=
  exists_mem_subdiffOn_norm_le hf K.coe_nonneg
    (fun u hu v hv ↦ by simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul u hu v hv) hx

/-- **Lipschitz continuity from bounded constrained subgradients**: if every `x ∈ Q` admits
`g ∈ subdiffOn f Q x` with `‖g‖ ≤ M`, then `|f x - f y| ≤ M * ‖x - y‖` for all `x, y ∈ Q`. -/
theorem lipschitz_of_subdiffOn_norm_le {f : E → ℝ} {Q : Set E} {M : ℝ}
    (hsub : ∀ x ∈ Q, ∃ g ∈ subdiffOn f Q x, ‖g‖ ≤ M) :
    ∀ x ∈ Q, ∀ y ∈ Q, |f x - f y| ≤ M * ‖x - y‖ := by
  have hone : ∀ u ∈ Q, ∀ v ∈ Q, f u - f v ≤ M * ‖u - v‖ := fun u hu v hv ↦ by
    obtain ⟨gu, hgu, hgu_norm⟩ := hsub u hu
    have h1 := hgu v hv; rw [show v - u = -(u - v) by abel, map_neg] at h1
    have h2 : gu (u - v) ≤ M * ‖u - v‖ :=
      (le_abs_self _).trans <| (Real.norm_eq_abs _).symm ▸
        (gu.le_opNorm (u - v)).trans (mul_le_mul_of_nonneg_right hgu_norm (norm_nonneg _))
    linarith
  exact fun x hx y hy ↦ abs_sub_le_iff.mpr ⟨hone x hx y hy, norm_sub_rev y x ▸ hone y hy x hx⟩

/-- If `Q` is convex and `subdiffOn f Q x` is nonempty across `Q`, then `f` is convex on `Q`. -/
theorem convexOn_of_subdiffOn_nonempty {f : E → ℝ} {Q : Set E} (hQ : Convex ℝ Q)
    (hsub : ∀ x ∈ Q, (subdiffOn f Q x).Nonempty) :
    ConvexOn ℝ Q f := by
  refine ⟨hQ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  obtain ⟨g, hg⟩ := hsub z (hQ hx hy ha hb hab)
  have h1 := mul_le_mul_of_nonneg_left (hg x hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hg y hy) hb
  have hcomb : a * g (x - z) + b * g (y - z) = 0 := by
    calc
      a * g (x - z) + b * g (y - z) = g (a • (x - z) + b • (y - z)) := by simp
      _ = g ((a • x + b • y) - (a + b) • z) := by congr 1; module
      _ = 0 := by simp [z, hab]
  simp only [smul_eq_mul]
  have hsum : (a + b) * f z ≤ a * f x + b * f y := by linarith
  rwa [hab, one_mul] at hsum

/-- **Subgradient characterization of convex `M`-Lipschitz functions** on convex `Q` (`0 ≤ M`). -/
theorem convexOn_and_lipschitz_iff_subdiffOn_norm_le {f : E → ℝ} {Q : Set E} {M : ℝ}
    (hQ : Convex ℝ Q) (hM : 0 ≤ M) :
    (ConvexOn ℝ Q f ∧ ∀ x ∈ Q, ∀ y ∈ Q, |f x - f y| ≤ M * ‖x - y‖) ↔
      ∀ x ∈ Q, ∃ g ∈ subdiffOn f Q x, ‖g‖ ≤ M := by
  refine ⟨fun ⟨hf, hlip⟩ x hx ↦ exists_mem_subdiffOn_norm_le hf hM hlip hx, fun hsub ↦ ?_⟩
  refine ⟨convexOn_of_subdiffOn_nonempty hQ fun x hx ↦ ?_, lipschitz_of_subdiffOn_norm_le hsub⟩
  obtain ⟨g, hg, -⟩ := hsub x hx; exact ⟨g, hg⟩

/-- Canonical classical selector returning an `M`-bounded constrained subgradient in
`subdiffOn f Q x` whenever one exists, and defaulting to `0` otherwise. -/
noncomputable def chooseSubgrad (f : E → ℝ) (Q : Set E) (M : ℝ) (x : E) : StrongDual ℝ E :=
  @dite (StrongDual ℝ E) (∃ g ∈ subdiffOn f Q x, ‖g‖ ≤ M) (Classical.propDecidable _)
    Classical.choose (fun _ ↦ 0)

theorem chooseSubgrad_def (f : E → ℝ) (Q : Set E) (M : ℝ) (x : E) :
    chooseSubgrad f Q M x =
      @dite (StrongDual ℝ E) (∃ g ∈ subdiffOn f Q x, ‖g‖ ≤ M) (Classical.propDecidable _)
        Classical.choose (fun _ ↦ 0) := rfl

/-- For convex `M`-Lipschitz `f` on `Q` (`0 ≤ M`), `chooseSubgrad f Q M x ∈ subdiffOn f Q x` for
all `x ∈ Q`. -/
theorem chooseSubgrad_mem_subdiffOn {f : E → ℝ} {Q : Set E} {M : ℝ}
    (hf : ConvexOn ℝ Q f) (hM : 0 ≤ M)
    (hlip : ∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ M * ‖u - v‖) {x : E} (hx : x ∈ Q) :
    chooseSubgrad f Q M x ∈ subdiffOn f Q x := by
  have hex := exists_mem_subdiffOn_norm_le hf hM hlip hx
  rw [chooseSubgrad_def, dite_eq_left hex]; exact (Classical.choose_spec hex).1

/-- Whenever `0 ≤ M`, `‖chooseSubgrad f Q M x‖ ≤ M` at every `x : E`. -/
theorem norm_chooseSubgrad_le (f : E → ℝ) (Q : Set E) {M : ℝ} (hM : 0 ≤ M) (x : E) :
    ‖chooseSubgrad f Q M x‖ ≤ M := by
  rw [chooseSubgrad_def]; split_ifs with h
  · exact (Classical.choose_spec h).2
  · simpa using hM

end SeminormedSubdiff

section NormedDerivBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f : E → ℝ` is convex on `Q`, `x ∈ Q`, and `f` has Fréchet derivative `f'` within `Q` at
`x`, then `f' ∈ subdiffOn f Q x`. -/
theorem hasFDerivWithinAt_mem_subdiffOn {f : E → ℝ} {Q : Set E} {x : E} {f' : StrongDual ℝ E}
    (hf : ConvexOn ℝ Q f) (hx : x ∈ Q) (hf' : HasFDerivWithinAt f f' Q x) :
    f' ∈ subdiffOn f Q x := fun _ hy ↦ by
  linarith [(strongConvexOn_zero.mpr hf).add_add_le_of_hasFDerivWithinAt hx hy hf']

/-- If `f : E → ℝ` is convex on `Q`, `x ∈ Q`, and `f` has Fréchet derivative `f'` at `x`, then
`f' ∈ subdiffOn f Q x`. -/
theorem hasFDerivAt_mem_subdiffOn {f : E → ℝ} {Q : Set E} {x : E} {f' : StrongDual ℝ E}
    (hf : ConvexOn ℝ Q f) (hx : x ∈ Q) (hf' : HasFDerivAt f f' x) :
    f' ∈ subdiffOn f Q x :=
  hasFDerivWithinAt_mem_subdiffOn hf hx hf'.hasFDerivWithinAt

end NormedDerivBridge

end Subdifferentials

/-! ### Bregman Strong Convexity, Three-Points Identity, and One-Step Mirror Descent -/

section BregmanAndMirrorStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Quadratic lower bound on the Bregman divergence**: if `ψ : E → ℝ` is `σ`-strongly convex on
`Q`, `x, y ∈ Q`, and `ψ` is Fréchet differentiable at `y`, then
`(σ / 2) * ‖y - x‖ ^ 2 ≤ bregmanDivergence ψ x y`. -/
theorem bregmanDivergence_ge_half_sigma_norm_sq {Q : Set E} {ψ : E → ℝ} {σ : ℝ} {x y : E}
    (hψ : StrongConvexOn Q σ ψ) (hx : x ∈ Q) (hy : y ∈ Q) (hdiff : DifferentiableAt ℝ ψ y) :
    (σ / 2) * ‖y - x‖ ^ 2 ≤ bregmanDivergence ψ x y := by
  rw [norm_sub_rev y x]; exact Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hx hy hdiff

/-- **Bregman three-points identity** (real-valued `fderiv` form):
`(fderiv ℝ ψ b - fderiv ℝ ψ a) (c - a) =
  bregmanDivergence ψ c a + bregmanDivergence ψ a b - bregmanDivergence ψ c b`. -/
theorem bregman_three_points_identity (ψ : E → ℝ) (a b c : E) :
    (fderiv ℝ ψ b - fderiv ℝ ψ a) (c - a) =
      bregmanDivergence ψ c a + bregmanDivergence ψ a b - bregmanDivergence ψ c b := by
  have h := bregmanDivergence_three_point ψ c a b
  rw [← neg_sub (fderiv ℝ ψ a), neg_apply]
  linarith

/-- **Bregman three-points identity** (`HasFDerivAt` form). -/
theorem HasFDerivAt.bregman_three_points_identity {ψ : E → ℝ} {ψ'a ψ'b : StrongDual ℝ E}
    {a b : E} (ha : HasFDerivAt ψ ψ'a a) (hb : HasFDerivAt ψ ψ'b b) (c : E) :
    (ψ'b - ψ'a) (c - a) =
      bregmanDivergence ψ c a + bregmanDivergence ψ a b - bregmanDivergence ψ c b := by
  rw [← ha.fderiv, ← hb.fderiv]
  exact Papers.arxiv_2401_04754.bregman_three_points_identity ψ a b c

/-- At an interior point `x` of `{z : E | ψ z ≠ ⊤}` where `z ↦ (ψ z).toReal` is Fréchet
differentiable, `normedSubdiff ψ x` reduces to `{fderiv ℝ (fun z ↦ (ψ z).toReal) x}`. -/
theorem ereal_subdiff_eq_singleton_fderiv {ψ : E → EReal} {x : E}
    (hbot : ∀ z, ψ z ≠ ⊥) (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hx : x ∈ interior {z : E | ψ z ≠ ⊤})
    (hdiff : DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x) :
    normedSubdiff ψ x = {fderiv ℝ (fun z ↦ (ψ z).toReal) x} := by
  ext g; rw [normedSubdiff_def, mem_singleton_iff]; refine ⟨fun hg ↦ ?_, ?_⟩
  · ext v
    exact (TauCeti.fderiv_apply_eq_of_mem_subdifferential (topDualPairing ℝ E).flip hg
      (mem_interior_iff_mem_nhds.mp hx) hdiff v).symm
  · rintro rfl
    exact TauCeti.mem_subdifferential_of_hasFDerivAt (topDualPairing ℝ E).flip hconv hbot
      (interior_subset hx) hdiff.hasFDerivAt fun _ ↦ rfl

/-- **Three-points identity** (extended-real subgradient form, Chen–Teboulle): if every
`x ∈ subdiffDom ψ` lies in `interior (effDom ψ)` with `z ↦ (ψ z).toReal` Fréchet differentiable at
`x`, then for any `ga ∈ normedSubdiff ψ a`, `gb ∈ normedSubdiff ψ b`, and `c : E`,
`(gb - ga) (c - a) =
  Optimization.erealBregmanDiv ψ c a + Optimization.erealBregmanDiv ψ a b -
    Optimization.erealBregmanDiv ψ c b`. -/
theorem three_points_lemma {ψ : E → EReal}
    (hdiff : ∀ x ∈ subdiffDom ψ,
      x ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) x)
    {a b : E} (c : E) {ga gb : StrongDual ℝ E}
    (hga : ga ∈ normedSubdiff ψ a) (hgb : gb ∈ normedSubdiff ψ b) :
    (gb - ga) (c - a) =
      Optimization.erealBregmanDiv ψ c a + Optimization.erealBregmanDiv ψ a b -
        Optimization.erealBregmanDiv ψ c b := by
  obtain ⟨ha_int, hda⟩ := hdiff a ⟨ga, hga⟩
  obtain ⟨hb_int, hdb⟩ := hdiff b ⟨gb, hgb⟩
  have hga_eq : ga = fderiv ℝ (fun z ↦ (ψ z).toReal) a := by
    ext v
    exact (TauCeti.fderiv_apply_eq_of_mem_subdifferential (topDualPairing ℝ E).flip hga
      (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp ha_int) fun _ hz ↦ hz.2) hda v).symm
  have hgb_eq : gb = fderiv ℝ (fun z ↦ (ψ z).toReal) b := by
    ext v
    exact (TauCeti.fderiv_apply_eq_of_mem_subdifferential (topDualPairing ℝ E).flip hgb
      (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hb_int) fun _ hz ↦ hz.2) hdb v).symm
  rw [hga_eq, hgb_eq, Optimization.erealBregmanDiv_def, Optimization.erealBregmanDiv_def,
    Optimization.erealBregmanDiv_def]
  exact bregman_three_points_identity (fun z ↦ (ψ z).toReal) a b c

/-- **Extended-real three-points identity and domain finiteness**: for `hψ : IsProperClosedConvex ψ`
differentiable at `a, b ∈ interior (effDom ψ)` and `c ∈ effDom ψ`, the subdifferentials at `a` and
`b` are singletons, `Optimization.erealBregmanDiv ψ c a` is nonnegative and represents
`ψ c - ψ a - (fderiv ℝ (fun z ↦ (ψ z).toReal) a (c - a) : EReal)` in `EReal`, and the three-points
identity holds. -/
theorem three_points_lemma_ereal {ψ : E → EReal} (hψ : IsProperClosedConvex ψ)
    {a b c : E} (ha : a ∈ interior (effDom ψ)) (hb : b ∈ interior (effDom ψ))
    (hc : c ∈ effDom ψ) (hda : DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) a)
    (hdb : DifferentiableAt ℝ (fun z ↦ (ψ z).toReal) b) :
    normedSubdiff ψ a = {fderiv ℝ (fun z ↦ (ψ z).toReal) a} ∧
      normedSubdiff ψ b = {fderiv ℝ (fun z ↦ (ψ z).toReal) b} ∧
      ψ c - ψ a - (fderiv ℝ (fun z ↦ (ψ z).toReal) a (c - a) : EReal) =
        (Optimization.erealBregmanDiv ψ c a : EReal) ∧
      0 ≤ Optimization.erealBregmanDiv ψ c a ∧
      (fderiv ℝ (fun z ↦ (ψ z).toReal) b - fderiv ℝ (fun z ↦ (ψ z).toReal) a) (c - a) =
        Optimization.erealBregmanDiv ψ c a + Optimization.erealBregmanDiv ψ a b -
          Optimization.erealBregmanDiv ψ c b := by
  have heff : effDom ψ = {z : E | ψ z ≠ ⊤} := effDom_eq_setOf_ne_top hψ.ne_bot
  have hsub_a := ereal_subdiff_eq_singleton_fderiv hψ.ne_bot hψ.convex_epigraph (heff ▸ ha) hda
  have hsub_b := ereal_subdiff_eq_singleton_fderiv hψ.ne_bot hψ.convex_epigraph (heff ▸ hb) hdb
  have hmem_a : fderiv ℝ (fun z ↦ (ψ z).toReal) a ∈ normedSubdiff ψ a := hsub_a ▸ mem_singleton _
  have ha_eff : a ∈ effDom ψ := interior_subset ha
  have hereal : ψ c - ψ a - (fderiv ℝ (fun z ↦ (ψ z).toReal) a (c - a) : EReal) =
      (Optimization.erealBregmanDiv ψ c a : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hc.2 hc.1, ← EReal.coe_toReal ha_eff.2 ha_eff.1]
    rw [Optimization.erealBregmanDiv_def, bregmanDivergence_def, ← EReal.coe_sub, ← EReal.coe_sub]
  have hnonneg : 0 ≤ Optimization.erealBregmanDiv ψ c a := by
    have hle := toReal_add_le_toReal_of_mem_normedSubdiff hmem_a hc.2
    rw [Optimization.erealBregmanDiv_def, bregmanDivergence_def]; linarith
  refine ⟨hsub_a, hsub_b, hereal, hnonneg, ?_⟩
  rw [Optimization.erealBregmanDiv_def, Optimization.erealBregmanDiv_def,
    Optimization.erealBregmanDiv_def]
  exact bregman_three_points_identity (fun z ↦ (ψ z).toReal) a b c

/-- **Mirror-descent one-step subgradient inequality**: if `ψ : E → ℝ` is `σ`-strongly convex on
`Q` (`0 < σ`), `0 < γ`, `xNext ∈ Q` minimizes `Optimization.bregmanProxObj ψ g γ⁻¹ xk` over `Q`
with `xk, u ∈ Q`, `ψ` is Fréchet differentiable at `xNext` and `xk`, and `g ∈ subdiffOn f Q xk`,
then `f xk - f u ≤ (bregmanDivergence ψ u xk - bregmanDivergence ψ u xNext) / γ +
  γ * ‖g‖ ^ 2 / (2 * σ)`. -/
theorem mirror_step_subgrad_le {Q : Set E} {ψ f : E → ℝ} {σ γ : ℝ} {g : StrongDual ℝ E}
    {xk xNext u : E} (hψ : StrongConvexOn Q σ ψ) (hσ : 0 < σ) (hγ : 0 < γ)
    (hxNext : xNext ∈ Q) (hxk : xk ∈ Q) (hu : u ∈ Q)
    (hmin : IsMinOn (Optimization.bregmanProxObj ψ g γ⁻¹ xk) Q xNext)
    (hdiff_next : DifferentiableAt ℝ ψ xNext) (hdiff_xk : DifferentiableAt ℝ ψ xk)
    (hg : g ∈ subdiffOn f Q xk) :
    f xk - f u ≤ (bregmanDivergence ψ u xk - bregmanDivergence ψ u xNext) / γ +
      γ * ‖g‖ ^ 2 / (2 * σ) := by
  have hstep := Optimization.bregman_prox_mirror_step_le hψ hσ (inv_pos.mpr hγ)
    hxNext hxk hu hmin hdiff_next hdiff_xk
  have hsub : f xk - f u ≤ g (xk - u) := by
    have h1 := hg u hu; rw [show u - xk = -(xk - u) by abel, map_neg] at h1; linarith
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hrhs : γ⁻¹ * (bregmanDivergence ψ u xk - bregmanDivergence ψ u xNext) +
      ‖g‖ ^ 2 / (2 * σ * γ⁻¹) =
      (bregmanDivergence ψ u xk - bregmanDivergence ψ u xNext) / γ +
        γ * ‖g‖ ^ 2 / (2 * σ) := by field_simp
  linarith

end BregmanAndMirrorStep

/-! ### Weighted Ergodic Averages and Weighted Bregman Telescoping -/

section TelescopingAndAveraging

section Averaging

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The weighted ergodic average `(∑ k ∈ s, w k)⁻¹ • ∑ k ∈ s, w k • x k`. -/
noncomputable def weightedAvg (s : Finset ι) (w : ι → ℝ) (x : ι → E) : E :=
  (∑ k ∈ s, w k)⁻¹ • ∑ k ∈ s, w k • x k

theorem weightedAvg_def (s : Finset ι) (w : ι → ℝ) (x : ι → E) :
    weightedAvg s w x = (∑ k ∈ s, w k)⁻¹ • ∑ k ∈ s, w k • x k := rfl

/-- Convex sets are closed under `weightedAvg` for nonnegative weights with positive sum. -/
theorem weightedAvg_mem {Q : Set E} {s : Finset ι} {w : ι → ℝ} {x : ι → E}
    (hQ : Convex ℝ Q) (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : 0 < ∑ k ∈ s, w k)
    (hx : ∀ k ∈ s, x k ∈ Q) :
    weightedAvg s w x ∈ Q := hQ.centerMass_mem hw hsum hx

/-- Convex sets are closed under `weightedAvg` on nonempty index sets with positive weights. -/
theorem weightedAvg_mem_of_pos {Q : Set E} {s : Finset ι} {w : ι → ℝ} {x : ι → E}
    (hQ : Convex ℝ Q) (hs : s.Nonempty) (hw : ∀ k ∈ s, 0 < w k) (hx : ∀ k ∈ s, x k ∈ Q) :
    weightedAvg s w x ∈ Q := weightedAvg_mem hQ (fun k hk ↦ (hw k hk).le) (sum_pos hw hs) hx

/-- **Jensen's inequality for shifted objective gaps**:
`(∑ k ∈ s, w k) * (f (weightedAvg s w x) - f xStar) ≤ ∑ k ∈ s, w k * (f (x k) - f xStar)`. -/
theorem convexOn_weightedAvg_le {Q : Set E} {f : E → ℝ} {s : Finset ι} {w : ι → ℝ}
    {x : ι → E} (hf : ConvexOn ℝ Q f) (hw : ∀ k ∈ s, 0 ≤ w k)
    (hsum : 0 < ∑ k ∈ s, w k) (hx : ∀ k ∈ s, x k ∈ Q) (xStar : E) :
    (∑ k ∈ s, w k) * (f (weightedAvg s w x) - f xStar) ≤
      ∑ k ∈ s, w k * (f (x k) - f xStar) := by
  have hj := hf.map_centerMass_le hw hsum hx
  change f (weightedAvg s w x) ≤ (∑ k ∈ s, w k)⁻¹ * ∑ k ∈ s, w k * f (x k) at hj
  have hmul := mul_le_mul_of_nonneg_left hj hsum.le
  rw [← mul_assoc, mul_inv_cancel₀ hsum.ne', one_mul] at hmul
  have hsub : ∑ k ∈ s, w k * (f (x k) - f xStar) =
      (∑ k ∈ s, w k * f (x k)) - (∑ k ∈ s, w k) * f xStar := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  linarith

/-- Specialization of `convexOn_weightedAvg_le` to nonempty sets with positive weights. -/
theorem convexOn_weightedAvg_le_of_pos {Q : Set E} {f : E → ℝ} {s : Finset ι} {w : ι → ℝ}
    {x : ι → E} (hf : ConvexOn ℝ Q f) (hs : s.Nonempty) (hw : ∀ k ∈ s, 0 < w k)
    (hx : ∀ k ∈ s, x k ∈ Q) (xStar : E) :
    (∑ k ∈ s, w k) * (f (weightedAvg s w x) - f xStar) ≤
      ∑ k ∈ s, w k * (f (x k) - f xStar) :=
  convexOn_weightedAvg_le hf (fun k hk ↦ (hw k hk).le) (sum_pos hw hs) hx xStar

/-- Sublevel preservation under `weightedAvg`: if `f (x k) ≤ c` across `s`, then
`f (weightedAvg s w x) ≤ c`. -/
theorem convexOn_weightedAvg_le_const {Q : Set E} {f : E → ℝ} {s : Finset ι} {w : ι → ℝ}
    {x : ι → E} {c : ℝ} (hf : ConvexOn ℝ Q f) (hw : ∀ k ∈ s, 0 ≤ w k)
    (hsum : 0 < ∑ k ∈ s, w k) (hx : ∀ k ∈ s, x k ∈ Q) (hc : ∀ k ∈ s, f (x k) ≤ c) :
    f (weightedAvg s w x) ≤ c := by
  have hj := hf.map_centerMass_le hw hsum hx
  change f (weightedAvg s w x) ≤ (∑ k ∈ s, w k)⁻¹ * ∑ k ∈ s, w k * f (x k) at hj
  refine hj.trans <| (inv_mul_le_iff₀ hsum).mpr ?_
  calc
    ∑ k ∈ s, w k * f (x k) ≤ ∑ k ∈ s, w k * c :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hc k hk) (hw k hk)
    _ = (∑ k ∈ s, w k) * c := (sum_mul s w c).symm

/-- Scaling all weights by a nonzero constant `c ≠ 0` leaves `weightedAvg` invariant. -/
theorem weightedAvg_const_mul {s : Finset ι} {w : ι → ℝ} {x : ι → E} {c : ℝ} (hc : c ≠ 0) :
    weightedAvg s (fun k ↦ c * w k) x = weightedAvg s w x := by
  have h1 : ∑ k ∈ s, c * w k = c * ∑ k ∈ s, w k := (mul_sum s w c).symm
  have h2 : ∑ k ∈ s, (c * w k) • x k = c • ∑ k ∈ s, w k • x k := by
    simp only [mul_smul, ← smul_sum]
  rw [weightedAvg_def, weightedAvg_def, h1, h2, mul_inv, mul_comm c⁻¹, mul_smul,
    inv_smul_smul₀ hc]

/-- Unit-weight specialization (`m = 0`): `weightedAvg s (fun _ ↦ 1) x = (s.card : ℝ)⁻¹ • ∑ x`. -/
@[simp, grind =]
theorem weightedAvg_const_one (s : Finset ι) (x : ι → E) :
    weightedAvg s (fun _ ↦ (1 : ℝ)) x = (s.card : ℝ)⁻¹ • ∑ k ∈ s, x k := by simp [weightedAvg_def]

/-- Zero-exponent specialization (`m = 0`). -/
theorem weightedAvg_rpow_zero (s : Finset ι) (γ : ι → ℝ) (x : ι → E) :
    weightedAvg s (fun k ↦ (γ k) ^ (-(0 : ℝ))) x = (s.card : ℝ)⁻¹ • ∑ k ∈ s, x k := by
  simp [weightedAvg_def]

/-- Minus-one exponent specialization (`m = -1`): `(γ k) ^ (-(-1 : ℝ)) = γ k`. -/
theorem weightedAvg_rpow_neg_one (s : Finset ι) (γ : ι → ℝ) (x : ι → E) :
    weightedAvg s (fun k ↦ (γ k) ^ (-(-1 : ℝ))) x = weightedAvg s γ x := by
  simp [weightedAvg_def]

end Averaging

section Telescoping

/-- Exact telescoping of consecutive differences `V k - V (k + 1)` over `Finset.Icc 1 N`. -/
theorem sum_Icc_sub_succ {N : ℕ} (hN : 1 ≤ N) (V : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, (V k - V (k + 1)) = V 1 - V (N + 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]; ring

private lemma sum_Icc_mul_sub_succ {N : ℕ} (hN : 1 ≤ N) (w V : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 N, w k * (V k - V (k + 1)) =
      w 1 * V 1 + (∑ k ∈ Finset.Icc 2 N, (w k - w (k - 1)) * V k) - w N * V (N + 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp; ring
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
    simp only [Nat.add_sub_cancel]; ring

private lemma add_sum_Icc_two_sub_pred {N : ℕ} (hN : 1 ≤ N) (w : ℕ → ℝ) :
    w 1 + ∑ k ∈ Finset.Icc 2 N, (w k - w (k - 1)) = w N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1), ← add_assoc, ih]; simp

/-- **Weighted Bregman telescoping inequality (general upper-bound form)**: if `1 ≤ N`, `γ` is
positive and non-increasing on `Finset.Icc 1 N`, `-1 ≤ m`, `0 ≤ V (N + 1)`, and `V k ≤ θ` for all
`k ∈ Finset.Icc 1 N`, then
`∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-(m + 1)) * (V k - V (k + 1)) ≤ (γ N) ^ (-(m + 1)) * θ`. -/
theorem weighted_bregman_telescope_le_of_upper_bound {N : ℕ} (hN : 1 ≤ N) {γ V : ℕ → ℝ}
    {m θ : ℝ} (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < γ k)
    (hγ_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N, k₁ ≤ k₂ → γ k₂ ≤ γ k₁)
    (hm : -1 ≤ m) (hV_nonneg : 0 ≤ V (N + 1)) (hV_le : ∀ k ∈ Finset.Icc 1 N, V k ≤ θ) :
    ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-(m + 1)) * (V k - V (k + 1)) ≤
      (γ N) ^ (-(m + 1)) * θ := by
  set w : ℕ → ℝ := fun k ↦ (γ k) ^ (-(m + 1))
  rw [sum_Icc_mul_sub_succ hN w V]
  have h1_mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hN_mem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have hw1_le : w 1 * V 1 ≤ w 1 * θ :=
    mul_le_mul_of_nonneg_left (hV_le 1 h1_mem) (Real.rpow_nonneg (hγ_pos 1 h1_mem).le _)
  have htail_nonneg : 0 ≤ w N * V (N + 1) :=
    mul_nonneg (Real.rpow_nonneg (hγ_pos N hN_mem).le _) hV_nonneg
  have hmid_le : ∑ k ∈ Finset.Icc 2 N, (w k - w (k - 1)) * V k ≤
      ∑ k ∈ Finset.Icc 2 N, (w k - w (k - 1)) * θ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_mem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hk.2⟩
    have hk1_mem : k - 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hγk_pos : 0 < γ k := hγ_pos k hk_mem
    have hrpow_le : (γ k) ^ (m + 1) ≤ (γ (k - 1)) ^ (m + 1) :=
      Real.rpow_le_rpow hγk_pos.le (hγ_anti (k - 1) hk1_mem k hk_mem (by omega)) (by linarith)
    have hwk1_le_wk : w (k - 1) ≤ w k := by
      dsimp only [w]
      rw [Real.rpow_neg (hγ_pos (k - 1) hk1_mem).le, Real.rpow_neg hγk_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hγk_pos _) hrpow_le
    exact mul_le_mul_of_nonneg_left (hV_le k hk_mem) (sub_nonneg.mpr hwk1_le_wk)
  have hsum_θ : w 1 * θ + (∑ k ∈ Finset.Icc 2 N, (w k - w (k - 1)) * θ) = w N * θ := by
    rw [← sum_mul, ← add_mul, add_sum_Icc_two_sub_pred hN w]
  linarith

/-- **Weighted Bregman telescoping inequality**: if `1 ≤ N`, `γ` is positive and non-increasing on
`Finset.Icc 1 N`, `-1 ≤ m`, `0 ≤ V (N + 1)`, and `V k ≤ V 1` for all `k ∈ Finset.Icc 1 N`, then
`∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-(m + 1)) * (V k - V (k + 1)) ≤ (γ N) ^ (-(m + 1)) * V 1`. -/
theorem weighted_bregman_telescope_le {N : ℕ} (hN : 1 ≤ N) {γ V : ℕ → ℝ} {m : ℝ}
    (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < γ k)
    (hγ_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N, k₁ ≤ k₂ → γ k₂ ≤ γ k₁)
    (hm : -1 ≤ m) (hV_nonneg : 0 ≤ V (N + 1)) (hV_le : ∀ k ∈ Finset.Icc 1 N, V k ≤ V 1) :
    ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-(m + 1)) * (V k - V (k + 1)) ≤
      (γ N) ^ (-(m + 1)) * V 1 :=
  weighted_bregman_telescope_le_of_upper_bound hN hγ_pos hγ_anti hm hV_nonneg hV_le

/-- **`m = -1` Bregman telescoping inequality** (requiring neither monotonicity of `γ` nor an
upper bound on intermediate `V k`). -/
theorem weighted_bregman_telescope_m_neg_one_le {N : ℕ} (hN : 1 ≤ N) (γ : ℕ → ℝ) {V : ℕ → ℝ}
    (hV_nonneg : 0 ≤ V (N + 1)) :
    ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-((-1 : ℝ) + 1)) * (V k - V (k + 1)) ≤ V 1 := by
  simp only [show -((-1 : ℝ) + 1) = 0 by ring, Real.rpow_zero, one_mul]
  linarith [sum_Icc_sub_succ hN V]

/-- **Composite index-shift inequality** for `m ≤ 0`: if `1 ≤ N`, `γ` is positive and
non-increasing on `Finset.Icc 1 N`, `m ≤ 0`, and `0 ≤ H k` for all `k ∈ Finset.Icc 2 (N + 1)`,
then `∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m) * H k ≤
  (γ 1) ^ (-m) * H 1 + ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m) * H (k + 1)`. -/
theorem weighted_composite_shift_le {N : ℕ} (hN : 1 ≤ N) {γ H : ℕ → ℝ} {m : ℝ}
    (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < γ k)
    (hγ_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N, k₁ ≤ k₂ → γ k₂ ≤ γ k₁)
    (hm : m ≤ 0) (hH_nonneg : ∀ k ∈ Finset.Icc 2 (N + 1), 0 ≤ H k) :
    ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m) * H k ≤
      (γ 1) ^ (-m) * H 1 + ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m) * H (k + 1) := by
  set w : ℕ → ℝ := fun k ↦ (γ k) ^ (-m)
  have hdiff : (∑ k ∈ Finset.Icc 1 N, w k * H k) - (∑ k ∈ Finset.Icc 1 N, w k * H (k + 1)) =
      ∑ k ∈ Finset.Icc 1 N, w k * (H k - H (k + 1)) := by
    simp only [← sum_sub_distrib, mul_sub]
  rw [sum_Icc_mul_sub_succ hN w H] at hdiff
  have htail : 0 ≤ w N * H (N + 1) :=
    mul_nonneg (Real.rpow_nonneg (hγ_pos N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).le _)
      (hH_nonneg (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hmid : ∑ k ∈ Finset.Icc 2 N, (w k - w (k - 1)) * H k ≤ 0 := by
    refine Finset.sum_nonpos fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_mem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hk.2⟩
    have hk1_mem : k - 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hwk_le : w k ≤ w (k - 1) :=
      Real.rpow_le_rpow (hγ_pos k hk_mem).le
        (hγ_anti (k - 1) hk1_mem k hk_mem (by omega)) (neg_nonneg.mpr hm)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hwk_le)
      (hH_nonneg k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩))
  linarith

end Telescoping

end TelescopingAndAveraging

/-! ### Canonical Time-Varying Step Sizes and Harmonic / Power-Sum Inequalities -/

section StepSizesAndPowerSums

/-- The canonical non-adaptive time-varying step size `γ_k = √(2 * σ) / (M * √k)`. -/
noncomputable def canonicalStepSize (σ M : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * σ) / (M * Real.sqrt (k : ℝ))

theorem canonicalStepSize_def (σ M : ℝ) (k : ℕ) :
    canonicalStepSize σ M k = Real.sqrt (2 * σ) / (M * Real.sqrt (k : ℝ)) := rfl

/-- Positivity of `canonicalStepSize σ M k` for `0 < σ`, `0 < M`, and `1 ≤ k`. -/
theorem canonicalStepSize_pos {σ M : ℝ} {k : ℕ} (hσ : 0 < σ) (hM : 0 < M) (hk : 1 ≤ k) :
    0 < canonicalStepSize σ M k := by
  rw [canonicalStepSize_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega); positivity

/-- Antitonicity (non-increasing property) of `canonicalStepSize σ M` for `0 < M` and
`1 ≤ k₁ ≤ k₂`. -/
theorem canonicalStepSize_anti (σ : ℝ) {M : ℝ} {k₁ k₂ : ℕ} (hM : 0 < M)
    (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    canonicalStepSize σ M k₂ ≤ canonicalStepSize σ M k₁ := by
  rw [canonicalStepSize_def, canonicalStepSize_def]
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg (2 * σ))
    (mul_pos hM (Real.sqrt_pos.mpr hk₁_pos))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hle)) hM.le)

/-- Power identity `(canonicalStepSize σ M k) ^ (-p) = (M / √(2 * σ)) ^ p * (√k) ^ p`. -/
theorem canonicalStepSize_rpow_neg {σ M : ℝ} {k : ℕ} (hσ : 0 < σ) (hM : 0 ≤ M)
    (hk : 1 ≤ k) (p : ℝ) :
    (canonicalStepSize σ M k) ^ (-p) =
      (M / Real.sqrt (2 * σ)) ^ p * (Real.sqrt (k : ℝ)) ^ p := by
  rw [canonicalStepSize_def]
  have h2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr (by positivity)
  have hk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hdiv_nonneg : 0 ≤ Real.sqrt (2 * σ) / (M * Real.sqrt (k : ℝ)) := by positivity
  rw [Real.rpow_neg hdiv_nonneg, ← Real.inv_rpow hdiv_nonneg, inv_div,
    mul_div_right_comm, Real.mul_rpow (div_nonneg hM h2σ_pos.le) hk_pos.le]

/-- Under `canonicalStepSize σ M` (`0 < σ`, `0 < M`), `weightedAvg` with weights
`k ↦ (canonicalStepSize σ M k) ^ (-m)` simplifies to weights `k ↦ (Real.sqrt (k : ℝ)) ^ m`. -/
theorem weightedAvg_canonicalStepSize_rpow {E : Type*} [AddCommGroup E] [Module ℝ E]
    {σ M : ℝ} (hσ : 0 < σ) (hM : 0 < M) {s : Finset ℕ} (hs : ∀ k ∈ s, 1 ≤ k)
    (m : ℝ) (x : ℕ → E) :
    weightedAvg s (fun k ↦ (canonicalStepSize σ M k) ^ (-m)) x =
      weightedAvg s (fun k ↦ (Real.sqrt (k : ℝ)) ^ m) x := by
  set c : ℝ := (M / Real.sqrt (2 * σ)) ^ m
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hM (Real.sqrt_pos.mpr (by positivity))) m
  have hcongr_sum : (∑ k ∈ s, (canonicalStepSize σ M k) ^ (-m)) =
      ∑ k ∈ s, c * (Real.sqrt (k : ℝ)) ^ m :=
    Finset.sum_congr rfl fun k hk ↦ canonicalStepSize_rpow_neg hσ hM.le (hs k hk) m
  have hcongr_vec : (∑ k ∈ s, (canonicalStepSize σ M k) ^ (-m) • x k) =
      ∑ k ∈ s, (c * (Real.sqrt (k : ℝ)) ^ m) • x k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [canonicalStepSize_rpow_neg hσ hM.le (hs k hk) m]
  rw [weightedAvg_def, hcongr_sum, hcongr_vec, ← weightedAvg_def]
  exact weightedAvg_const_mul hc_pos.ne'

/-- **Harmonic sum upper bound**: for `1 ≤ N`, `∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + Real.log N`.
-/
theorem sum_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
    rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
    have hfrac : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(((n : ℝ) + 1)⁻¹) := by
      have hne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'; field_simp; ring
    rw [hfrac] at hlog; push_cast at *; linarith

/-- **Strict lower bound on the inverse-square-root sum**: for `1 ≤ N`,
`2 * Real.sqrt ((N : ℝ) + 1) - 2 < ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ))⁻¹`. -/
theorem two_mul_sqrt_succ_sub_two_lt_sum_inv_sqrt {N : ℕ} (hN : 1 ≤ N) :
    2 * Real.sqrt ((N : ℝ) + 1) - 2 < ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ))⁻¹ := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) < (Real.sqrt (k : ℝ))⁻¹ := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hlt_sqrt : Real.sqrt (k : ℝ) < Real.sqrt ((k : ℝ) + 1) :=
      Real.sqrt_lt_sqrt hk_pos.le (lt_add_one (k : ℝ))
    have hprod : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
        (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
      nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
        Real.mul_self_sqrt hk_pos.le]
    rw [inv_eq_one_div, lt_div_iff₀ hsk_pos]; nlinarith [sub_pos.mpr hlt_sqrt]
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one, inv_one]
    have h1 := hstep 1 le_rfl; norm_num at h1 ⊢; linarith
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have h1 := hstep (n + 1) (by omega); push_cast at h1 ⊢; linarith

/-- **Lower bound on the inverse-square-root sum**: for `1 ≤ N`,
`2 * Real.sqrt ((N : ℝ) + 1) - 2 ≤ ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ))⁻¹`. -/
theorem two_mul_sqrt_succ_sub_two_le_sum_inv_sqrt {N : ℕ} (hN : 1 ≤ N) :
    2 * Real.sqrt ((N : ℝ) + 1) - 2 ≤ ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ))⁻¹ :=
  (two_mul_sqrt_succ_sub_two_lt_sum_inv_sqrt hN).le

/-- **Algebraic square-root comparison**: for `1 ≤ N`,
`Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt 2 * (Real.sqrt ((N : ℝ) + 1) - 1)`. -/
theorem sqrt_le_two_sqrt_two_mul_sqrt_succ_sub_one {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt 2 * (Real.sqrt ((N : ℝ) + 1) - 1) := by
  set x : ℝ := (N : ℝ)
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hN
  have hx_nonneg : 0 ≤ x := by linarith
  have hx1_nonneg : 0 ≤ x + 1 := by linarith
  have hsq_x1 : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt hx1_nonneg
  have h1 : 2 * Real.sqrt (x + 1) ≤ 7 * x - 2 := by
    have hdiff_sq : (2 * Real.sqrt (x + 1)) ^ 2 ≤ (7 * x - 2) ^ 2 := by
      calc
        (2 * Real.sqrt (x + 1)) ^ 2 = 4 * Real.sqrt (x + 1) ^ 2 := by ring
        _ = 4 * (x + 1) := by rw [hsq_x1]
        _ ≤ (7 * x - 2) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg (x + 1)]
  have hsum_sq : (Real.sqrt (x + 1) + 1) ^ 2 ≤ (2 * Real.sqrt 2 * Real.sqrt x) ^ 2 := by
    calc
      (Real.sqrt (x + 1) + 1) ^ 2 = Real.sqrt (x + 1) ^ 2 + 2 * Real.sqrt (x + 1) + 1 := by ring
      _ = x + 2 + 2 * Real.sqrt (x + 1) := by rw [hsq_x1]; ring
      _ ≤ 8 * x := by linarith
      _ = 4 * Real.sqrt 2 ^ 2 * Real.sqrt x ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hx_nonneg]; ring
      _ = (2 * Real.sqrt 2 * Real.sqrt x) ^ 2 := by ring
  have hsum_le : Real.sqrt (x + 1) + 1 ≤ 2 * Real.sqrt 2 * Real.sqrt x := by
    nlinarith [(by positivity : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt x),
      (by positivity : 0 < Real.sqrt (x + 1) + 1)]
  have hprod : (Real.sqrt (x + 1) - 1) * (Real.sqrt (x + 1) + 1) = x := by
    nlinarith [Real.mul_self_sqrt hx1_nonneg]
  have hrhs_eq : (2 * Real.sqrt 2 * (Real.sqrt (x + 1) - 1)) * (Real.sqrt (x + 1) + 1) =
      2 * Real.sqrt 2 * x := by
    calc
      (2 * Real.sqrt 2 * (Real.sqrt (x + 1) - 1)) * (Real.sqrt (x + 1) + 1)
          = 2 * Real.sqrt 2 * ((Real.sqrt (x + 1) - 1) * (Real.sqrt (x + 1) + 1)) := by ring
      _ = 2 * Real.sqrt 2 * x := by rw [hprod]
  have hmul : Real.sqrt x * (Real.sqrt (x + 1) + 1) ≤
      (2 * Real.sqrt 2 * (Real.sqrt (x + 1) - 1)) * (Real.sqrt (x + 1) + 1) := by
    rw [hrhs_eq]
    calc
      Real.sqrt x * (Real.sqrt (x + 1) + 1)
          ≤ Real.sqrt x * (2 * Real.sqrt 2 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg x)
      _ = 2 * Real.sqrt 2 * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 2 * Real.sqrt 2 * x := by rw [Real.mul_self_sqrt hx_nonneg]
  exact le_of_mul_le_mul_right hmul (by positivity : 0 < Real.sqrt (x + 1) + 1)

/-- **Strict upper bound on the inverse-square-root sum**: for `1 ≤ N`,
`∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ))⁻¹ < 2 * Real.sqrt (N : ℝ)`. -/
theorem sum_inv_sqrt_lt_two_mul_sqrt {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ))⁻¹ < 2 * Real.sqrt (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt_sqrt : Real.sqrt (n : ℝ) < Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_lt_sqrt hn_nonneg (lt_add_one (n : ℝ))
    have hprod : (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) *
        (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)) = 1 := by
      nlinarith [Real.mul_self_sqrt hn1_pos.le, Real.mul_self_sqrt hn_nonneg]
    have hstep : (Real.sqrt ((n : ℝ) + 1))⁻¹ <
        2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
      rw [inv_lt_iff_one_lt_mul₀ (Real.sqrt_pos.mpr hn1_pos)]; nlinarith [sub_pos.mpr hlt_sqrt]
    push_cast at ih ⊢; linarith

/-- **Upper bound on the inverse-square-root sum**: for `1 ≤ N`,
`∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ))⁻¹ ≤ 2 * Real.sqrt (N : ℝ)`. -/
theorem sum_inv_sqrt_le_two_mul_sqrt {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ))⁻¹ ≤ 2 * Real.sqrt (N : ℝ) :=
  (sum_inv_sqrt_lt_two_mul_sqrt hN).le

/-- **Strict integral-comparison lower bound for positive real power sums**: for `1 ≤ N` and
`0 < m`, `2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2) <
  ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m`. -/
theorem two_mul_sqrt_rpow_div_lt_sum_sqrt_rpow {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m) :
    2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2) <
      ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m := by
  set p : ℝ := (m + 2) / 2
  have hp1 : 1 ≤ p := by dsimp [p]; linarith
  have hm2_pos : 0 < m + 2 := by linarith
  let G : ℝ → ℝ := fun x ↦ 2 / (m + 2) * x ^ p
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (x ^ (m / 2)) x := fun x ↦ by
    convert (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inr hp1)).const_mul
      (2 / (m + 2)) using 1
    rw [show p - 1 = m / 2 by dsimp [p]; ring]
    dsimp [p]; have hne : m + 2 ≠ 0 := hm2_pos.ne'; field_simp
  have hG_step : ∀ j : ℕ, G ((j : ℝ) + 1) - G (j : ℝ) < (Real.sqrt ((j : ℝ) + 1)) ^ m := by
    intro j
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G (fun x ↦ x ^ (m / 2))
      (lt_add_one (j : ℝ)) (fun x _ ↦ (hG_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hG_deriv x)
    rw [add_sub_cancel_left, div_one] at hslope
    have hlt_c : c ^ (m / 2) < ((j : ℝ) + 1) ^ (m / 2) :=
      Real.rpow_lt_rpow (lt_of_le_of_lt (Nat.cast_nonneg j) hc.1).le hc.2 (half_pos hm)
    have hsqrt_eq : ((j : ℝ) + 1) ^ (m / 2) = (Real.sqrt ((j : ℝ) + 1)) ^ m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
    linarith
  have hG_zero : G 0 = 0 := by dsimp [G]; rw [Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
  have hsum_gt : G (N : ℝ) < ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m := by
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
      simpa [hG_zero] using hG_step 0
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hstep_n := hG_step n; push_cast at hstep_n ⊢; linarith
  have hGN : G (N : ℝ) = 2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2) := by
    dsimp [G, p]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]; ring_nf
  rwa [← hGN]

/-- **Lower bound for positive real power sums**: for `1 ≤ N` and `0 < m`,
`2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2) ≤ ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m`. -/
theorem two_mul_sqrt_rpow_div_le_sum_sqrt_rpow {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m) :
    2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2) ≤
      ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m :=
  (two_mul_sqrt_rpow_div_lt_sum_sqrt_rpow hN hm).le

/-- **Upper bound on `(√k) ^ (m - 1)` sums**: for every `N : ℕ` and `1 ≤ m`,
`∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1) ≤ (Real.sqrt (N : ℝ)) ^ (m + 1)`. -/
theorem sum_sqrt_rpow_sub_one_le (N : ℕ) {m : ℝ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1) ≤ (Real.sqrt (N : ℝ)) ^ (m + 1) := by
  have hm_nonneg : 0 ≤ m - 1 := sub_nonneg.mpr hm
  calc
    ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)
        ≤ ∑ _k ∈ Finset.Icc 1 N, (Real.sqrt (N : ℝ)) ^ (m - 1) :=
      Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2)) hm_nonneg
    _ = (N : ℝ) * (Real.sqrt (N : ℝ)) ^ (m - 1) := by simp [Nat.card_Icc]
    _ = (Real.sqrt (N : ℝ)) ^ (2 : ℝ) * (Real.sqrt (N : ℝ)) ^ (m - 1) := by
      rw [Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg N)]
    _ = (Real.sqrt (N : ℝ)) ^ (m + 1) := by
      rw [← Real.rpow_add' (Real.sqrt_nonneg _) (by linarith : (2 : ℝ) + (m - 1) ≠ 0)]; ring_nf

end StepSizesAndPowerSums

end Papers.arxiv_2401_04754
