module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Thomas B. Schön, Dave
   Zachariah, Francis Bach, "Efficient Optimization Algorithms for Linear Adversarial Training",
   arXiv:2410.12677 (v2), https://arxiv.org/abs/2410.12677. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Core Definitions for Linear Adversarial Training

Core mathematical definitions and foundational APIs for *Efficient Optimization Algorithms for
Linear Adversarial Training* (`arXiv:2410.12677v2`).

## Main declarations

* `l1Seminorm`, `l2Seminorm`, `linfSeminorm`, `dualNorm`, `dualNormSeminorm`: $\ell_1$, $\ell_2$,
  $\ell_\infty$ norms and general dual norms on `EuclideanSpace ℝ (Fin p)`.
* `advSampleLoss`, `advEmpiricalRisk`, `advRegObj`, `advClassifObj`: min-max adversarial training
  objectives and closed-form regression/classification reformulations.
* `logisticLoss`, `empiricalCov`, `classifObj`, `classifGrad`, `classifCone`: smooth constrained
  extended formulation for adversarially trained classification.
* `openSimplex`, `regrEtaObjLinf`, `regrEtaObjL2`: simplex-extended formulations for
  $\ell_\infty$ and $\ell_2$ adversarial linear regression.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.12677v2`), Section 1
(`\label{eq:advtrain}`), Section 3 (`\label{sec:reformulation}`, `\label{sec:projection-step}`),
and Section 4 (`\label{blockwise-coordinate-descent}`, `\label{irr}`).
-/

public section

noncomputable section

open Finset Set
open scoped InnerProductSpace

namespace Papers.arxiv_2410_12677

/-! ### Norms and Dual Norms on Euclidean Feature Space -/

section Norms

variable (p : ℕ)

/-- The $\ell_2$ seminorm on `EuclideanSpace ℝ (Fin p)`. -/
def l2Seminorm : Seminorm ℝ (EuclideanSpace ℝ (Fin p)) :=
  normSeminorm ℝ (EuclideanSpace ℝ (Fin p))

/-- The $\ell_1$ seminorm `x ↦ ∑ j, |x j|` on `EuclideanSpace ℝ (Fin p)`. -/
def l1Seminorm : Seminorm ℝ (EuclideanSpace ℝ (Fin p)) :=
  Seminorm.of (fun x : EuclideanSpace ℝ (Fin p) ↦ ∑ j : Fin p, |x j|)
    (fun x y ↦ by
      simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ abs_add_le (x j) (y j))
    (fun a x ↦ by
      simp only [Real.norm_eq_abs, PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum])

/-- The $\ell_\infty$ seminorm `x ↦ ‖WithLp.equiv 2 _ x‖` on `EuclideanSpace ℝ (Fin p)`. -/
def linfSeminorm : Seminorm ℝ (EuclideanSpace ℝ (Fin p)) :=
  Seminorm.of (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖(WithLp.equiv 2 (Fin p → ℝ)) x‖)
    (fun x y ↦ norm_add_le _ _)
    (fun a x ↦ by
      change ‖a • (WithLp.equiv 2 (Fin p → ℝ)) x‖ = |a| * ‖(WithLp.equiv 2 (Fin p → ℝ)) x‖
      rw [norm_smul, Real.norm_eq_abs])

/-- Defining formula for `l2Seminorm`. -/
lemma l2Seminorm_def : l2Seminorm p = normSeminorm ℝ (EuclideanSpace ℝ (Fin p)) := by
  rw [l2Seminorm]

/-- Evaluation of `l2Seminorm` as the Euclidean norm. -/
@[simp, grind =] lemma l2Seminorm_apply (x : EuclideanSpace ℝ (Fin p)) :
    l2Seminorm p x = ‖x‖ := by
  rw [l2Seminorm_def, coe_normSeminorm]

/-- Evaluation of `l1Seminorm` as the sum of absolute coordinates. -/
@[simp, grind =] lemma l1Seminorm_apply (x : EuclideanSpace ℝ (Fin p)) :
    l1Seminorm p x = ∑ j : Fin p, |x j| := by
  rw [l1Seminorm]; rfl

/-- Evaluation of `linfSeminorm` as the supremum norm on `Fin p → ℝ`. -/
@[simp, grind =] lemma linfSeminorm_apply (x : EuclideanSpace ℝ (Fin p)) :
    linfSeminorm p x = ‖(WithLp.equiv 2 (Fin p → ℝ)) x‖ := by
  rw [linfSeminorm]; rfl

/-- `l2Seminorm p` is nondegenerate. -/
lemma l2Seminorm_eq_zero_iff {x : EuclideanSpace ℝ (Fin p)} :
    l2Seminorm p x = 0 ↔ x = 0 := by
  simp [l2Seminorm_apply]

/-- `l1Seminorm p` is nondegenerate. -/
lemma l1Seminorm_eq_zero_iff {x : EuclideanSpace ℝ (Fin p)} :
    l1Seminorm p x = 0 ↔ x = 0 := by
  rw [l1Seminorm_apply, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [PiLp.ext_iff]

/-- `linfSeminorm p` is nondegenerate. -/
lemma linfSeminorm_eq_zero_iff {x : EuclideanSpace ℝ (Fin p)} :
    linfSeminorm p x = 0 ↔ x = 0 := by
  rw [linfSeminorm_apply, norm_eq_zero]
  refine ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ by subst h; rfl⟩

/-- Coordinate bound for `linfSeminorm`: `|x j| ≤ linfSeminorm p x`. -/
lemma abs_apply_le_linfSeminorm (x : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    |x j| ≤ linfSeminorm p x := by
  rw [linfSeminorm_apply, ← Real.norm_eq_abs]
  exact norm_le_pi_norm (WithLp.equiv 2 (Fin p → ℝ) x) j

/-- `linfSeminorm p x ≤ C` iff every coordinate satisfies `|x j| ≤ C` (for `0 ≤ C`). -/
lemma linfSeminorm_le_iff {x : EuclideanSpace ℝ (Fin p)} {C : ℝ} (hC : 0 ≤ C) :
    linfSeminorm p x ≤ C ↔ ∀ j : Fin p, |x j| ≤ C := by
  rw [linfSeminorm_apply, pi_norm_le_iff_of_nonneg hC]
  simp [Real.norm_eq_abs]

/-- Explicit supremum characterization of `linfSeminorm`. -/
lemma linfSeminorm_eq_sup' [NeZero p] (x : EuclideanSpace ℝ (Fin p)) :
    linfSeminorm p x = Finset.univ.sup' Finset.univ_nonempty (fun j : Fin p ↦ |x j|) := by
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
    abs_apply_le_linfSeminorm p x j)
  have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin p ↦ |x j|) :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun j : Fin p ↦ |x j|) (Finset.mem_univ 0))
  exact (linfSeminorm_le_iff p hnonneg).mpr fun j ↦
    Finset.le_sup' (fun k : Fin p ↦ |x k|) (Finset.mem_univ j)

end Norms

section DualNorm

variable {p : ℕ}

/-- The dual norm `‖β‖_* = sup {⟪β, x⟫ : ν x ≤ 1}` associated with a seminorm `ν`. -/
def dualNorm (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin p), ν x ≤ 1 ∧ r = ⟪β, x⟫_ℝ}

/-- Definitional formula for `dualNorm`. -/
lemma dualNorm_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (β : EuclideanSpace ℝ (Fin p)) :
    dualNorm ν β = sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin p), ν x ≤ 1 ∧ r = ⟪β, x⟫_ℝ} := by
  rw [dualNorm]

/-- `dualNorm ν 0 = 0`. -/
@[simp, grind =] lemma dualNorm_zero (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) :
    dualNorm ν 0 = 0 := by
  rw [dualNorm_def]
  refine le_antisymm (csSup_le ⟨0, ⟨0, by simp, (inner_zero_right _).symm⟩⟩ ?_) ?_
  · rintro r ⟨x, _, rfl⟩
    simp
  · exact le_csSup ⟨0, by rintro r ⟨x, _, rfl⟩; simp⟩
      ⟨0, by simp, (inner_zero_left _).symm⟩

private lemma seminorm_sum_le {ι : Type*} (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin p)) :
    ν (∑ j ∈ s, f j) ≤ ∑ j ∈ s, ν (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)

/-- Every seminorm on `EuclideanSpace ℝ (Fin p)` is Lipschitz bounded by a multiple of `‖·‖`. -/
lemma exists_seminorm_le_mul_norm (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : EuclideanSpace ℝ (Fin p), ν x ≤ M * ‖x‖ := by
  let w : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun j : Fin p ↦ ν (EuclideanSpace.basisFun (Fin p) ℝ j))
  refine ⟨‖w‖ + 1, by positivity, fun x ↦ ?_⟩
  have hx : x = ∑ j : Fin p, x j • EuclideanSpace.basisFun (Fin p) ℝ j := by
    have hrepr := (EuclideanSpace.basisFun (Fin p) ℝ).sum_repr x
    simp only [EuclideanSpace.basisFun_repr] at hrepr
    exact hrepr.symm
  have h1 : ν x ≤ ∑ j : Fin p, |x j| * ν (EuclideanSpace.basisFun (Fin p) ℝ j) := by
    calc ν x
        = ν (∑ j : Fin p, x j • EuclideanSpace.basisFun (Fin p) ℝ j) := by rw [← hx]
      _ ≤ ∑ j : Fin p, ν (x j • EuclideanSpace.basisFun (Fin p) ℝ j) :=
          seminorm_sum_le ν Finset.univ _
      _ = ∑ j : Fin p, |x j| * ν (EuclideanSpace.basisFun (Fin p) ℝ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul_eq_mul, Real.norm_eq_abs]
  have h2 : ∑ j : Fin p, |x j| * ν (EuclideanSpace.basisFun (Fin p) ℝ j) ≤
      ‖(WithLp.toLp 2 (fun j ↦ |x j|) : EuclideanSpace ℝ (Fin p))‖ * ‖w‖ := by
    have hcs := real_inner_le_norm
      (WithLp.toLp 2 (fun j : Fin p ↦ |x j|)) w
    have hinner : ⟪(WithLp.toLp 2 (fun j : Fin p ↦ |x j|) : EuclideanSpace ℝ (Fin p)), w⟫_ℝ =
        ∑ j : Fin p, |x j| * ν (EuclideanSpace.basisFun (Fin p) ℝ j) := by
      simp [PiLp.inner_apply, w, mul_comm]
    linarith
  have hxnorm : ‖(WithLp.toLp 2 (fun j ↦ |x j|) : EuclideanSpace ℝ (Fin p))‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [sq_abs]
  rw [hxnorm] at h2
  nlinarith [norm_nonneg x]

/-- Every seminorm on `EuclideanSpace ℝ (Fin p)` is continuous with respect to the Euclidean
topology. -/
lemma continuous_of_seminorm (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) : Continuous ν := by
  obtain ⟨M, hMpos, hM⟩ := exists_seminorm_le_mul_norm ν
  refine Metric.continuous_iff.2 fun x ε hε ↦ ⟨ε / (M + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  have hdiff : |ν y - ν x| ≤ ν (y - x) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hle := map_add_le_add ν (x - y) y
      rw [sub_add_cancel, show x - y = -(y - x) by abel, map_neg_eq_map] at hle
      linarith
    · have hle := map_add_le_add ν (y - x) x
      rw [sub_add_cancel] at hle
      linarith
  calc |ν y - ν x| ≤ ν (y - x) := hdiff
    _ ≤ M * ‖y - x‖ := hM (y - x)
    _ ≤ (M + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
    _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := by field_simp

/-- Every nondegenerate seminorm on `EuclideanSpace ℝ (Fin p)` dominates a positive multiple of the
Euclidean norm. -/
lemma exists_pos_mul_norm_le_seminorm (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : EuclideanSpace ℝ (Fin p), m * ‖x‖ ≤ ν x := by
  by_cases hp : p = 0
  · subst hp
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  · have : NeZero p := ⟨hp⟩
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1).Nonempty := by
      refine ⟨EuclideanSpace.single 0 1, ?_⟩
      simp
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :=
      isCompact_sphere _ _
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      hcomp.exists_isMinOn hne (continuous_of_seminorm ν).continuousOn
    rw [Metric.mem_sphere, dist_zero_right] at hx₀_mem
    have hx₀_ne : x₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hx₀_mem
      norm_num at hx₀_mem
    have hm : 0 < ν x₀ := lt_of_le_of_ne (apply_nonneg ν x₀) fun h ↦ hx₀_ne (hν x₀ h.symm)
    refine ⟨ν x₀, hm, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu_mem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
          hnx.le), inv_mul_cancel₀ hnx.ne']
      have hmin : ν x₀ ≤ ν (‖x‖⁻¹ • x) := hx₀_min hu_mem
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le)] at hmin
      calc ν x₀ * ‖x‖ ≤ (‖x‖⁻¹ * ν x) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hmin hnx.le
        _ = ν x := by field_simp

/-- The unit ball `{x | ν x ≤ 1}` of a nondegenerate seminorm on `EuclideanSpace ℝ (Fin p)` is
compact and nonempty. -/
lemma isCompact_closedBall_seminorm (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) (δ : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin p) | ν x ≤ δ} := by
  obtain ⟨m, hm, hm_le⟩ := exists_pos_mul_norm_le_seminorm ν hν
  have hsub : {x : EuclideanSpace ℝ (Fin p) | ν x ≤ δ} ⊆ Metric.closedBall 0 (max δ 0 / m) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : m * ‖x‖ ≤ max δ 0 := (hm_le x).trans (hx.trans (le_max_left _ _))
    exact (le_div_iff₀ hm).mpr (by linarith)
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin p) | ν x ≤ δ} :=
    isClosed_le (continuous_of_seminorm ν) continuous_const
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) (max δ 0 / m)).of_isClosed_subset
    hclosed hsub

/-- Nonnegativity of `dualNorm`. -/
lemma dualNorm_nonneg (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) (β : EuclideanSpace ℝ (Fin p)) :
    0 ≤ dualNorm ν β := by
  rw [dualNorm_def]
  refine le_csSup ?_ ⟨0, by simp, by simp⟩
  obtain ⟨m, hm, hm_le⟩ := exists_pos_mul_norm_le_seminorm ν hν
  refine ⟨‖β‖ / m, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  have hnx : ‖x‖ ≤ 1 / m := (le_div_iff₀' hm).mpr ((hm_le x).trans hx)
  calc ⟪β, x⟫_ℝ ≤ ‖β‖ * ‖x‖ := real_inner_le_norm β x
    _ ≤ ‖β‖ * (1 / m) := mul_le_mul_of_nonneg_left hnx (norm_nonneg β)
    _ = ‖β‖ / m := by ring

/-- Dual pairing bound `⟪β, x⟫_ℝ ≤ dualNorm ν β * ν x`. -/
lemma inner_le_dualNorm_mul (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) (β x : EuclideanSpace ℝ (Fin p)) :
    ⟪β, x⟫_ℝ ≤ dualNorm ν β * ν x := by
  obtain ⟨m, hm, hm_le⟩ := exists_pos_mul_norm_le_seminorm ν hν
  have hbdd : BddAbove {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin p), ν y ≤ 1 ∧ r = ⟪β, y⟫_ℝ} := by
    refine ⟨‖β‖ / m, ?_⟩
    rintro r ⟨y, hy, rfl⟩
    have hny : ‖y‖ ≤ 1 / m := (le_div_iff₀' hm).mpr ((hm_le y).trans hy)
    calc ⟪β, y⟫_ℝ ≤ ‖β‖ * ‖y‖ := real_inner_le_norm β y
      _ ≤ ‖β‖ * (1 / m) := mul_le_mul_of_nonneg_left hny (norm_nonneg β)
      _ = ‖β‖ / m := by ring
  by_cases hnx : ν x = 0
  · have hx0 : x = 0 := hν x hnx
    simp [hx0]
  · have hpos : 0 < ν x := lt_of_le_of_ne (apply_nonneg ν x) (Ne.symm hnx)
    have hunit : ν ((ν x)⁻¹ • x) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hmem : ⟪β, (ν x)⁻¹ • x⟫_ℝ ≤ dualNorm ν β := by
      rw [dualNorm_def]
      exact le_csSup hbdd ⟨(ν x)⁻¹ • x, hunit, rfl⟩
    rw [real_inner_smul_right] at hmem
    calc ⟪β, x⟫_ℝ = (ν x) * ((ν x)⁻¹ * ⟪β, x⟫_ℝ) := by field_simp
      _ ≤ (ν x) * dualNorm ν β := mul_le_mul_of_nonneg_left hmem hpos.le
      _ = dualNorm ν β * ν x := mul_comm _ _

/-- Absolute dual pairing bound `|⟪β, x⟫_ℝ| ≤ dualNorm ν β * ν x`. -/
lemma abs_inner_le_dualNorm_mul (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) (β x : EuclideanSpace ℝ (Fin p)) :
    |⟪β, x⟫_ℝ| ≤ dualNorm ν β * ν x := by
  refine abs_le.2 ⟨?_, inner_le_dualNorm_mul ν hν β x⟩
  have hneg := inner_le_dualNorm_mul ν hν β (-x)
  rw [inner_neg_right, map_neg_eq_map] at hneg
  linarith

/-- Positive homogeneity of `dualNorm`. -/
lemma dualNorm_smul (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) (a : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    dualNorm ν (a • β) = |a| * dualNorm ν β := by
  by_cases ha : a = 0
  · subst ha
    simp
  · refine le_antisymm ?_ ?_
    · rw [dualNorm_def]
      refine csSup_le ⟨0, ⟨0, by simp, (inner_zero_right _).symm⟩⟩ ?_
      rintro r ⟨x, hx, rfl⟩
      rw [real_inner_smul_left]
      calc a * ⟪β, x⟫_ℝ ≤ |a * ⟪β, x⟫_ℝ| := le_abs_self _
        _ = |a| * |⟪β, x⟫_ℝ| := abs_mul a _
        _ ≤ |a| * (dualNorm ν β * ν x) :=
            mul_le_mul_of_nonneg_left (abs_inner_le_dualNorm_mul ν hν β x) (abs_nonneg a)
        _ ≤ |a| * (dualNorm ν β * 1) := by
            gcongr
            exact dualNorm_nonneg ν hν β
        _ = |a| * dualNorm ν β := by ring
    · have ha_pos : 0 < |a| := abs_pos.mpr ha
      have h1 : dualNorm ν β ≤ |a|⁻¹ * dualNorm ν (a • β) := by
        rw [dualNorm_def]
        refine csSup_le ⟨0, ⟨0, by simp, (inner_zero_right _).symm⟩⟩ ?_
        rintro r ⟨x, hx, rfl⟩
        have hsign : ⟪a • β, (a⁻¹ * |a|) • x⟫_ℝ = |a| * ⟪β, x⟫_ℝ := by
          rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
          have hmul : a * (a⁻¹ * |a|) = |a| := by field_simp
          rw [hmul]
        have hunit : ν ((a⁻¹ * |a|) • x) ≤ 1 := by
          rw [map_smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs,
            inv_mul_cancel₀ ha_pos.ne', one_mul]
          exact hx
        have hle := inner_le_dualNorm_mul ν hν (a • β) ((a⁻¹ * |a|) • x)
        have hle' : |a| * ⟪β, x⟫_ℝ ≤ dualNorm ν (a • β) * 1 := by
          calc |a| * ⟪β, x⟫_ℝ = ⟪a • β, (a⁻¹ * |a|) • x⟫_ℝ := hsign.symm
            _ ≤ dualNorm ν (a • β) * ν ((a⁻¹ * |a|) • x) := hle
            _ ≤ dualNorm ν (a • β) * 1 :=
                mul_le_mul_of_nonneg_left hunit (dualNorm_nonneg ν hν (a • β))
        rw [mul_one] at hle'
        exact (le_inv_mul_iff₀ ha_pos).mpr (by linarith)
      exact (le_inv_mul_iff₀ ha_pos).mp h1

/-- Triangle inequality for `dualNorm`. -/
lemma dualNorm_add_le (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) (β₁ β₂ : EuclideanSpace ℝ (Fin p)) :
    dualNorm ν (β₁ + β₂) ≤ dualNorm ν β₁ + dualNorm ν β₂ := by
  rw [dualNorm_def]
  refine csSup_le ⟨0, ⟨0, by simp, (inner_zero_right _).symm⟩⟩ ?_
  rintro r ⟨x, hx, rfl⟩
  rw [inner_add_left]
  have h1 : ⟪β₁, x⟫_ℝ ≤ dualNorm ν β₁ :=
    (inner_le_dualNorm_mul ν hν β₁ x).trans
      (mul_le_of_le_one_right (dualNorm_nonneg ν hν β₁) hx)
  have h2 : ⟪β₂, x⟫_ℝ ≤ dualNorm ν β₂ :=
    (inner_le_dualNorm_mul ν hν β₂ x).trans
      (mul_le_of_le_one_right (dualNorm_nonneg ν hν β₂) hx)
  linarith

/-- The dual norm packaged as a `Seminorm ℝ (EuclideanSpace ℝ (Fin p))`. -/
def dualNormSeminorm (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) : Seminorm ℝ (EuclideanSpace ℝ (Fin p)) :=
  Seminorm.of (dualNorm ν) (dualNorm_add_le ν hν) fun a β ↦ by
    rw [Real.norm_eq_abs, dualNorm_smul ν hν a β]

/-- Evaluation of `dualNormSeminorm`. -/
@[simp, grind =] lemma dualNormSeminorm_apply
    (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (hν : ∀ x, ν x = 0 → x = 0)
    (β : EuclideanSpace ℝ (Fin p)) :
    dualNormSeminorm ν hν β = dualNorm ν β := by
  rw [dualNormSeminorm]; rfl

/-- `dualNormSeminorm ν hν` is nondegenerate. -/
lemma dualNorm_eq_zero_iff (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) {β : EuclideanSpace ℝ (Fin p)} :
    dualNorm ν β = 0 ↔ β = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨M, hM, hM_le⟩ := exists_seminorm_le_mul_norm ν
  by_contra hβ
  have hnβ : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  let x := (M * ‖β‖)⁻¹ • β
  have hx : ν x ≤ 1 := by
    calc ν x ≤ M * ‖x‖ := hM_le x
      _ = M * ((M * ‖β‖)⁻¹ * ‖β‖) := by
          simp only [x, norm_smul, Real.norm_eq_abs, abs_inv, abs_mul,
            abs_of_pos hM, abs_of_pos hnβ]
      _ = 1 := by field_simp
  have hpair := inner_le_dualNorm_mul ν hν β x
  rw [h, zero_mul] at hpair
  have hpos : 0 < ⟪β, x⟫_ℝ := by
    simp only [x, real_inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  linarith

/-- On `EuclideanSpace ℝ (Fin p)`, the dual norm supremum over `{ν x ≤ 1}` is attained. -/
lemma exists_mem_unitBall_inner_eq (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) (β : EuclideanSpace ℝ (Fin p)) :
    ∃ x : EuclideanSpace ℝ (Fin p), ν x ≤ 1 ∧ ⟪β, x⟫_ℝ = dualNorm ν β := by
  have hcomp := isCompact_closedBall_seminorm ν hν 1
  have hne : {x : EuclideanSpace ℝ (Fin p) | ν x ≤ 1}.Nonempty := ⟨0, by simp⟩
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪β, x⟫_ℝ :=
    continuous_const.inner continuous_id
  obtain ⟨x₀, hx₀, hx₀_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨x₀, hx₀, le_antisymm ?_ ?_⟩
  · rw [dualNorm_def]
    obtain ⟨m, hm, hm_le⟩ := exists_pos_mul_norm_le_seminorm ν hν
    refine le_csSup ⟨‖β‖ / m, ?_⟩ ⟨x₀, hx₀, rfl⟩
    rintro r ⟨y, hy, rfl⟩
    have hny : ‖y‖ ≤ 1 / m := (le_div_iff₀' hm).mpr ((hm_le y).trans hy)
    calc ⟪β, y⟫_ℝ ≤ ‖β‖ * ‖y‖ := real_inner_le_norm β y
      _ ≤ ‖β‖ * (1 / m) := mul_le_mul_of_nonneg_left hny (norm_nonneg β)
      _ = ‖β‖ / m := by ring
  · rw [dualNorm_def]
    refine csSup_le ⟨0, ⟨0, by simp, (inner_zero_right _).symm⟩⟩ ?_
    rintro r ⟨y, hy, rfl⟩
    exact hx₀_max hy

/-- Scaled ball attainment: for `δ ≥ 0`, there exist `d₊, d₋` with `ν d₊ ≤ δ`, `ν d₋ ≤ δ`,
`⟪β, d₊⟫_ℝ = δ * dualNorm ν β`, and `⟪β, d₋⟫_ℝ = -(δ * dualNorm ν β)`. -/
lemma exists_mem_ball_inner_eq_pm (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (β : EuclideanSpace ℝ (Fin p)) :
    ∃ dPos dNeg : EuclideanSpace ℝ (Fin p),
      ν dPos ≤ δ ∧ ν dNeg ≤ δ ∧
      ⟪β, dPos⟫_ℝ = δ * dualNorm ν β ∧
      ⟪β, dNeg⟫_ℝ = -(δ * dualNorm ν β) := by
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_unitBall_inner_eq ν hν β
  refine ⟨δ • u, (-δ) • u, ?_, ?_, ?_, ?_⟩
  · rw [map_smul_eq_mul, Real.norm_of_nonneg hδ]
    nlinarith
  · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hδ]
    nlinarith
  · rw [real_inner_smul_right, hu_eq]
  · rw [real_inner_smul_right, hu_eq, neg_mul]

/-- The dual of `l2Seminorm p` is `l2Seminorm p`. -/
@[simp, grind =] lemma dualNorm_l2Seminorm (β : EuclideanSpace ℝ (Fin p)) :
    dualNorm (l2Seminorm p) β = ‖β‖ := by
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine csSup_le ⟨0, ⟨0, by simp, (inner_zero_right _).symm⟩⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    rw [l2Seminorm_apply] at hx
    exact (real_inner_le_norm β x).trans (mul_le_of_le_one_right (norm_nonneg β) hx)
  · by_cases hβ : β = 0
    · simp [hβ]
    · have hnβ : 0 < ‖β‖ := norm_pos_iff.mpr hβ
      let u := ‖β‖⁻¹ • β
      have hu : l2Seminorm p u ≤ 1 := by
        rw [l2Seminorm_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnβ.le),
          inv_mul_cancel₀ hnβ.ne']
      have hpair := inner_le_dualNorm_mul (l2Seminorm p)
        (fun _ ↦ (l2Seminorm_eq_zero_iff p).mp) β u
      have hu_val : ⟪β, u⟫_ℝ = ‖β‖ := by
        simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      calc ‖β‖ = ⟪β, u⟫_ℝ := hu_val.symm
        _ ≤ dualNorm (l2Seminorm p) β * l2Seminorm p u := hpair
        _ ≤ dualNorm (l2Seminorm p) β * 1 :=
            mul_le_mul_of_nonneg_left hu
              (dualNorm_nonneg (l2Seminorm p) (fun _ ↦ (l2Seminorm_eq_zero_iff p).mp) β)
        _ = dualNorm (l2Seminorm p) β := mul_one _

/-- The dual of `linfSeminorm p` is `l1Seminorm p`. -/
@[simp, grind =] lemma dualNorm_linfSeminorm (β : EuclideanSpace ℝ (Fin p)) :
    dualNorm (linfSeminorm p) β = l1Seminorm p β := by
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine csSup_le ⟨0, ⟨0, by simp, (inner_zero_right _).symm⟩⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    rw [PiLp.inner_apply, l1Seminorm_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc x j * β j ≤ |x j * β j| := le_abs_self _
      _ = |x j| * |β j| := abs_mul _ _
      _ ≤ 1 * |β j| :=
          mul_le_mul_of_nonneg_right ((abs_apply_le_linfSeminorm p x j).trans hx) (abs_nonneg _)
      _ = |β j| := one_mul _
  · let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j : Fin p ↦ Real.sign (β j)
    have hu : linfSeminorm p u ≤ 1 := by
      rw [linfSeminorm_le_iff p zero_le_one]
      intro j
      change |Real.sign (β j)| ≤ 1
      rcases lt_trichotomy (β j) 0 with h | h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
    have hinner : ⟪β, u⟫_ℝ = l1Seminorm p β := by
      rw [PiLp.inner_apply, l1Seminorm_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Real.sign (β j) * β j = |β j|
      rcases lt_trichotomy (β j) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp [h]
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    calc l1Seminorm p β = ⟪β, u⟫_ℝ := hinner.symm
      _ ≤ dualNorm (linfSeminorm p) β * linfSeminorm p u :=
          inner_le_dualNorm_mul (linfSeminorm p)
            (fun _ ↦ (linfSeminorm_eq_zero_iff p).mp) β u
      _ ≤ dualNorm (linfSeminorm p) β * 1 :=
          mul_le_mul_of_nonneg_left hu
            (dualNorm_nonneg (linfSeminorm p) (fun _ ↦ (linfSeminorm_eq_zero_iff p).mp) β)
      _ = dualNorm (linfSeminorm p) β := mul_one _

/-- The dual of `l1Seminorm p` is `linfSeminorm p`. -/
@[simp, grind =] lemma dualNorm_l1Seminorm (β : EuclideanSpace ℝ (Fin p)) :
    dualNorm (l1Seminorm p) β = linfSeminorm p β := by
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine csSup_le ⟨0, ⟨0, by simp, (inner_zero_right _).symm⟩⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    rw [PiLp.inner_apply]
    calc ∑ j : Fin p, x j * β j
        ≤ ∑ j : Fin p, |x j| * |β j| :=
          Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ j : Fin p, |x j| * linfSeminorm p β :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (abs_apply_le_linfSeminorm p β j) (abs_nonneg _)
      _ = (∑ j : Fin p, |x j|) * linfSeminorm p β := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * linfSeminorm p β :=
          mul_le_mul_of_nonneg_right (by simpa [l1Seminorm_apply] using hx)
            (apply_nonneg (linfSeminorm p) β)
      _ = linfSeminorm p β := one_mul _
  · by_cases hp : p = 0
    · subst hp
      have hβ : β = 0 := Subsingleton.elim β 0
      simp [hβ]
    · have : NeZero p := ⟨hp⟩
      rw [linfSeminorm_eq_sup']
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      let u : EuclideanSpace ℝ (Fin p) :=
        WithLp.toLp 2 fun k : Fin p ↦ if k = j then Real.sign (β j) else 0
      have hu : l1Seminorm p u ≤ 1 := by
        rw [l1Seminorm_apply]
        calc ∑ k : Fin p, |u k|
            = |Real.sign (β j)| := by
              rw [Finset.sum_eq_single j]
              · simp [u]
              · intro k _ hkj; simp [u, hkj]
              · intro h; exact absurd (Finset.mem_univ j) h
          _ ≤ 1 := by
              rcases lt_trichotomy (β j) 0 with h | h | h <;>
                simp [Real.sign_of_neg, Real.sign_of_pos, h]
      have hinner : ⟪β, u⟫_ℝ = |β j| := by
        rw [PiLp.inner_apply, Finset.sum_eq_single j]
        · change (if j = j then Real.sign (β j) else 0) * β j = |β j|
          simp only [↓reduceIte]
          rcases lt_trichotomy (β j) 0 with h | h | h
          · rw [Real.sign_of_neg h, abs_of_neg h]; ring
          · simp [h]
          · rw [Real.sign_of_pos h, abs_of_pos h]; ring
        · intro k _ hkj
          change (if k = j then Real.sign (β j) else 0) * β k = 0
          simp [hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      calc |β j| = ⟪β, u⟫_ℝ := hinner.symm
        _ ≤ dualNorm (l1Seminorm p) β * l1Seminorm p u :=
            inner_le_dualNorm_mul (l1Seminorm p) (fun _ ↦ (l1Seminorm_eq_zero_iff p).mp) β u
        _ ≤ dualNorm (l1Seminorm p) β * 1 :=
            mul_le_mul_of_nonneg_left hu
              (dualNorm_nonneg (l1Seminorm p) (fun _ ↦ (l1Seminorm_eq_zero_iff p).mp) β)
        _ = dualNorm (l1Seminorm p) β := mul_one _

/-- Bidual norm theorem on finite-dimensional `EuclideanSpace ℝ (Fin p)`: `(ν_*)_* = ν` for every
nondegenerate seminorm `ν`. -/
theorem dualNorm_dualNormSeminorm (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) (x : EuclideanSpace ℝ (Fin p)) :
    dualNorm (dualNormSeminorm ν hν) x = ν x := by
  refine le_antisymm ?_ ?_
  · rw [dualNorm_def]
    refine csSup_le ⟨0, ⟨0, by simp, (inner_zero_right _).symm⟩⟩ ?_
    rintro r ⟨β, hβ, rfl⟩
    rw [real_inner_comm]
    calc ⟪β, x⟫_ℝ ≤ dualNorm ν β * ν x := inner_le_dualNorm_mul ν hν β x
      _ ≤ 1 * ν x :=
          mul_le_mul_of_nonneg_right (by simpa [dualNormSeminorm_apply] using hβ)
            (apply_nonneg ν x)
      _ = ν x := one_mul _
  · by_cases hx : x = 0
    · simp [hx]
    · let S : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.span ℝ {x}
      let f0 : S →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦
            let c : ℝ := Classical.choose (Submodule.mem_span_singleton.mp v.2)
            c * ν x
          map_add' := fun u v ↦ by
            have hu := Classical.choose_spec (Submodule.mem_span_singleton.mp u.2)
            have hv := Classical.choose_spec (Submodule.mem_span_singleton.mp v.2)
            have huv := Classical.choose_spec (Submodule.mem_span_singleton.mp (u + v).2)
            have hlin : (Classical.choose (Submodule.mem_span_singleton.mp (u + v).2) -
                (Classical.choose (Submodule.mem_span_singleton.mp u.2) +
                 Classical.choose (Submodule.mem_span_singleton.mp v.2))) • x = 0 := by
              rw [sub_smul, add_smul, huv, Submodule.coe_add, hu, hv, sub_self]
            have hcoeff : Classical.choose (Submodule.mem_span_singleton.mp (u + v).2) =
                Classical.choose (Submodule.mem_span_singleton.mp u.2) +
                Classical.choose (Submodule.mem_span_singleton.mp v.2) :=
              sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_right hx)
            rw [hcoeff, add_mul]
          map_smul' := fun r u ↦ by
            have hu := Classical.choose_spec (Submodule.mem_span_singleton.mp u.2)
            have hru := Classical.choose_spec (Submodule.mem_span_singleton.mp (r • u).2)
            have hlin : (Classical.choose (Submodule.mem_span_singleton.mp (r • u).2) -
                r * Classical.choose (Submodule.mem_span_singleton.mp u.2)) • x = 0 := by
              rw [sub_smul, mul_smul, hru, SetLike.val_smul, hu, sub_self]
            have hcoeff : Classical.choose (Submodule.mem_span_singleton.mp (r • u).2) =
                r * Classical.choose (Submodule.mem_span_singleton.mp u.2) :=
              sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_right hx)
            simp only [RingHom.id_apply, smul_eq_mul, hcoeff]
            ring }
      let f : EuclideanSpace ℝ (Fin p) →ₗ.[ℝ] ℝ := ⟨S, f0⟩
      have hf_le : ∀ v : f.domain, f v ≤ ν v := fun v ↦ by
        have hv := Classical.choose_spec (Submodule.mem_span_singleton.mp v.2)
        change Classical.choose (Submodule.mem_span_singleton.mp v.2) * ν x ≤ ν (v : _)
        calc Classical.choose (Submodule.mem_span_singleton.mp v.2) * ν x
            ≤ |Classical.choose (Submodule.mem_span_singleton.mp v.2)| * ν x :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg ν x)
          _ = ν (Classical.choose (Submodule.mem_span_singleton.mp v.2) • x) := by
              rw [map_smul_eq_mul, Real.norm_eq_abs]
          _ = ν (v : _) := by rw [hv]
      obtain ⟨g, hgf, hg_le⟩ := exists_extension_of_le_sublinear f (fun y ↦ ν y)
        (fun c hc y ↦ by rw [map_smul_eq_mul, Real.norm_of_nonneg hc.le])
        (fun y₁ y₂ ↦ ν.add_le' y₁ y₂) hf_le
      let gCont : StrongDual ℝ (EuclideanSpace ℝ (Fin p)) :=
        { toLinearMap := g
          cont := g.continuous_of_finiteDimensional }
      let β : EuclideanSpace ℝ (Fin p) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm gCont
      have hβ_pair : ∀ y, ⟪β, y⟫_ℝ = g y := fun y ↦ by
        rw [InnerProductSpace.toDual_symm_apply]
        rfl
      have hβ_dual : dualNorm ν β ≤ 1 := by
        rw [dualNorm_def]
        refine csSup_le ⟨0, ⟨0, by simp, (inner_zero_right _).symm⟩⟩ ?_
        rintro r ⟨y, hy, rfl⟩
        rw [hβ_pair]
        exact (hg_le y).trans hy
      have hmemx : x ∈ S := Submodule.subset_span (Set.mem_singleton x)
      have hfx : f ⟨x, hmemx⟩ = ν x := by
        change Classical.choose (Submodule.mem_span_singleton.mp hmemx) * ν x = ν x
        have hspec := Classical.choose_spec (Submodule.mem_span_singleton.mp hmemx)
        have hlin : (Classical.choose (Submodule.mem_span_singleton.mp hmemx) - 1) • x = 0 := by
          rw [sub_smul, one_smul, hspec, sub_self]
        have h1 := sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_right hx)
        rw [h1, one_mul]
      have hβx : ⟪β, x⟫_ℝ = ν x := by
        rw [hβ_pair]
        exact (hgf ⟨x, hmemx⟩).trans hfx
      calc ν x = ⟪x, β⟫_ℝ := by rw [real_inner_comm, hβx]
        _ ≤ dualNorm (dualNormSeminorm ν hν) x * dualNormSeminorm ν hν β :=
            inner_le_dualNorm_mul (dualNormSeminorm ν hν)
              (fun _ ↦ (dualNorm_eq_zero_iff ν hν).mp) x β
        _ ≤ dualNorm (dualNormSeminorm ν hν) x * 1 :=
            mul_le_mul_of_nonneg_left (by simpa [dualNormSeminorm_apply] using hβ_dual)
              (dualNorm_nonneg _ (fun _ ↦ (dualNorm_eq_zero_iff ν hν).mp) x)
        _ = dualNorm (dualNormSeminorm ν hν) x := mul_one _

end DualNorm

/-! ### Adversarial Training Objectives and Extended Formulations -/

section Objectives

variable {n p : ℕ}

/-- Worst-case inner adversarial sample loss `sup {ℓ y ⟪x + d, β⟫ | ν d ≤ δ}`. -/
def advSampleLoss (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ)
    (ℓ : ℝ → ℝ → ℝ) (x β : EuclideanSpace ℝ (Fin p)) (y : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ d : EuclideanSpace ℝ (Fin p), ν d ≤ δ ∧ r = ℓ y ⟪x + d, β⟫_ℝ}

/-- Definitional formula for `advSampleLoss`. -/
lemma advSampleLoss_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ)
    (ℓ : ℝ → ℝ → ℝ) (x β : EuclideanSpace ℝ (Fin p)) (y : ℝ) :
    advSampleLoss ν δ ℓ x β y =
      sSup {r : ℝ | ∃ d : EuclideanSpace ℝ (Fin p), ν d ≤ δ ∧ r = ℓ y ⟪x + d, β⟫_ℝ} := by
  rw [advSampleLoss]

/-- Empirical adversarial training risk `(1/n) ∑ i, advSampleLoss ν δ ℓ (x i) β (y i)`
(Eq. `(1)` / `\label{eq:advtrain}`). -/
def advEmpiricalRisk (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ)
    (ℓ : ℝ → ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, advSampleLoss ν δ ℓ (x i) β (y i)

/-- Definitional formula for `advEmpiricalRisk`. -/
lemma advEmpiricalRisk_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ)
    (ℓ : ℝ → ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    advEmpiricalRisk ν δ ℓ x y β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, advSampleLoss ν δ ℓ (x i) β (y i) := by
  rw [advEmpiricalRisk]

/-- Closed-form adversarial regression objective `(1/n) ∑ i, (|y_i - x_iᵀ β| + δ ‖β‖_*)^2`. -/
def advRegObj (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (|y i - ⟪x i, β⟫_ℝ| + δ * dualNorm ν β) ^ 2

/-- Definitional formula for `advRegObj`. -/
lemma advRegObj_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    advRegObj ν δ x y β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (|y i - ⟪x i, β⟫_ℝ| + δ * dualNorm ν β) ^ 2 := by
  rw [advRegObj]

/-- Closed-form adversarial classification objective `(1/n) ∑ i, h(y_i x_iᵀ β - δ ‖β‖_*)`. -/
def advClassifObj (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ)
    (h : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, h (y i * ⟪x i, β⟫_ℝ - δ * dualNorm ν β)

/-- Definitional formula for `advClassifObj`. -/
lemma advClassifObj_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ : ℝ)
    (h : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    advClassifObj ν δ h x y β =
      (n : ℝ)⁻¹ * ∑ i : Fin n, h (y i * ⟪x i, β⟫_ℝ - δ * dualNorm ν β) := by
  rw [advClassifObj]

/-- Logistic loss `z ↦ log (1 + exp (-z))`. -/
def logisticLoss (z : ℝ) : ℝ := Real.log (1 + Real.exp (-z))

/-- Definitional formula for `logisticLoss`. -/
lemma logisticLoss_def (z : ℝ) : logisticLoss z = Real.log (1 + Real.exp (-z)) := by
  rw [logisticLoss]

/-- First derivative of `logisticLoss` at `z` is `-Real.sigmoid (-z)`. -/
lemma hasDerivAt_logisticLoss (z : ℝ) :
    HasDerivAt logisticLoss (-Real.sigmoid (-z)) z := by
  have hd := (Real.hasDerivAt_log_one_add_exp (-z)).comp z (hasDerivAt_neg z)
  have hfun : logisticLoss = fun u : ℝ ↦ Real.log (1 + Real.exp (-u)) := funext logisticLoss_def
  rw [hfun]
  simpa [Function.comp_def] using hd

/-- Second derivative of `logisticLoss` at `z` is `Real.sigmoid (-z) * (1 - Real.sigmoid (-z))`. -/
lemma hasDerivAt_neg_sigmoid_neg (z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -Real.sigmoid (-u))
      (Real.sigmoid (-z) * (1 - Real.sigmoid (-z))) z := by
  have hd := (hasDerivAt_neg (Real.sigmoid (-z))).comp z
    ((Real.hasDerivAt_sigmoid (-z)).comp z (hasDerivAt_neg z))
  simpa [Function.comp_def] using hd

/-- Logistic loss is antitone (non-increasing) on `ℝ`. -/
lemma antitone_logisticLoss : Antitone logisticLoss := by
  refine antitone_of_deriv_nonpos (fun z ↦ (hasDerivAt_logisticLoss z).differentiableAt) ?_
  intro z
  rw [(hasDerivAt_logisticLoss z).deriv]
  exact neg_nonpos.mpr (Real.sigmoid_pos (-z)).le

/-- Logistic loss is convex on `ℝ`. -/
lemma convexOn_logisticLoss : ConvexOn ℝ univ logisticLoss := by
  have hderiv1 : deriv logisticLoss = fun u ↦ -Real.sigmoid (-u) :=
    funext fun u ↦ (hasDerivAt_logisticLoss u).deriv
  refine convexOn_of_deriv2_nonneg' convex_univ
    (fun z _ ↦ (hasDerivAt_logisticLoss z).differentiableAt.differentiableWithinAt)
    (fun z _ ↦ by
      rw [hderiv1]
      exact (hasDerivAt_neg_sigmoid_neg z).differentiableAt.differentiableWithinAt)
    fun z _ ↦ ?_
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hderiv1,
    (hasDerivAt_neg_sigmoid_neg z).deriv]
  exact mul_nonneg (Real.sigmoid_pos (-z)).le (sub_nonneg.mpr (Real.sigmoid_lt_one (-z)).le)

/-- Logistic loss is `(1/4)`-smooth (`|h'(a) - h'(b)| ≤ (1/4) * |a - b|`). -/
lemma lipschitzWith_deriv_logisticLoss :
    ∀ a b : ℝ, |(-Real.sigmoid (-a)) - (-Real.sigmoid (-b))| ≤ (1 / 4 : ℝ) * |a - b| := by
  intro a b
  have hbnd : ∀ z : ℝ, ‖Real.sigmoid (-z) * (1 - Real.sigmoid (-z))‖ ≤ (1 / 4 : ℝ) := fun z ↦ by
    have hp := (Real.sigmoid_pos (-z)).le
    have hl := (Real.sigmoid_lt_one (-z)).le
    have hnn : 0 ≤ Real.sigmoid (-z) * (1 - Real.sigmoid (-z)) := mul_nonneg hp (sub_nonneg.2 hl)
    rw [Real.norm_of_nonneg hnn]
    nlinarith [sq_nonneg (Real.sigmoid (-z) - 1 / 2)]
  have hlip := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hasDerivAt_neg_sigmoid_neg z).hasDerivWithinAt)
    (fun z _ ↦ hbnd z) (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using hlip

/-- Empirical covariance matrix `(1/n) ∑ i, x_i x_iᵀ`. -/
def empiricalCov (x : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i) (x i)

/-- Definitional formula for `empiricalCov`. -/
lemma empiricalCov_def (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    empiricalCov x = (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i) (x i) := by
  rw [empiricalCov]

/-- `empiricalCov x` is positive semidefinite. -/
lemma posSemidef_empiricalCov (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (empiricalCov x).PosSemidef := by
  rw [empiricalCov_def]
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have hsum : (∑ i : Fin n, Matrix.vecMulVec (x i) (x i)).PosSemidef := by
    refine Finset.sum_induction _ (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
    simpa using Matrix.posSemidef_vecMulVec_self_star (x i : Fin p → ℝ)
  exact hsum.smul (by positivity)

/-- Augmented classification objective `\mathcal{R}(β, t) = (1/n) ∑ i, h(y_i x_iᵀ β - ρ t)`. -/
def classifObj (ρ : ℝ) (h : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, h (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd)

/-- Definitional formula for `classifObj`. -/
lemma classifObj_def (ρ : ℝ) (h : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    classifObj ρ h x y w = (n : ℝ)⁻¹ * ∑ i : Fin n, h (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) := by
  rw [classifObj]

/-- Gradient field of `classifObj` in `WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)`. -/
def classifGrad (ρ : ℝ) (h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) :=
  WithLp.toLp 2
    ((n : ℝ)⁻¹ • ∑ i : Fin n, (h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * y i) • x i,
     (n : ℝ)⁻¹ * ∑ i : Fin n, h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * (-ρ))

/-- Definitional formula for `classifGrad`. -/
lemma classifGrad_def (ρ : ℝ) (h' : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    classifGrad ρ h' x y w = WithLp.toLp 2
      ((n : ℝ)⁻¹ • ∑ i : Fin n, (h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * y i) • x i,
       (n : ℝ)⁻¹ * ∑ i : Fin n, h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * (-ρ)) := by
  rw [classifGrad]

/-- First component of `classifGrad`. -/
@[simp, grind =] lemma classifGrad_fst (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    (classifGrad ρ h' x y w).fst =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * y i) • x i := by
  rw [classifGrad_def]; rfl

/-- Second component of `classifGrad`. -/
@[simp, grind =] lemma classifGrad_snd (ρ : ℝ) (h' : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    (classifGrad ρ h' x y w).snd =
      (n : ℝ)⁻¹ * ∑ i : Fin n, h' (y i * ⟪x i, w.fst⟫_ℝ - ρ * w.snd) * (-ρ) := by
  rw [classifGrad_def]; rfl

/-- Feasible cone `C = {(β, t) | δ * ‖β‖_* ≤ ρ * t}` for the augmented formulation. -/
def classifCone (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :=
  {w | δ * dualNorm ν w.fst ≤ ρ * w.snd}

/-- Definitional formula for `classifCone`. -/
lemma classifCone_def (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) :
    classifCone ν δ ρ = {w | δ * dualNorm ν w.fst ≤ ρ * w.snd} := by
  rw [classifCone]

/-- Membership characterization for `classifCone`. -/
@[simp, grind =] lemma mem_classifCone_iff (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (δ ρ : ℝ) (w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) :
    w ∈ classifCone ν δ ρ ↔ δ * dualNorm ν w.fst ≤ ρ * w.snd := by
  rw [classifCone_def]; rfl

/-- `0 ∈ classifCone ν δ ρ`. -/
lemma zero_mem_classifCone (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) (δ ρ : ℝ) :
    (0 : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ)) ∈ classifCone ν δ ρ := by
  simp [mem_classifCone_iff, dualNorm_zero]

/-- `classifCone ν δ ρ` is convex when `ν` is nondegenerate and `0 ≤ δ`. -/
lemma convex_classifCone (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) {δ : ℝ} (hδ : 0 ≤ δ) (ρ : ℝ) :
    Convex ℝ (classifCone ν δ ρ) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_classifCone_iff] at hw₁ hw₂ ⊢
  have hsmul1 : dualNorm ν (a • w₁.fst) = a * dualNorm ν w₁.fst := by
    rw [dualNorm_smul ν hν, abs_of_nonneg ha]
  have hsmul2 : dualNorm ν (b • w₂.fst) = b * dualNorm ν w₂.fst := by
    rw [dualNorm_smul ν hν, abs_of_nonneg hb]
  have hadd := dualNorm_add_le ν hν (a • w₁.fst) (b • w₂.fst)
  rw [hsmul1, hsmul2] at hadd
  have hfst : (a • w₁ + b • w₂).fst = a • w₁.fst + b • w₂.fst := rfl
  have hsnd : (a • w₁ + b • w₂).snd = a * w₁.snd + b * w₂.snd := rfl
  rw [hfst, hsnd]
  calc δ * dualNorm ν (a • w₁.fst + b • w₂.fst)
      ≤ δ * (a * dualNorm ν w₁.fst + b * dualNorm ν w₂.fst) :=
        mul_le_mul_of_nonneg_left hadd hδ
    _ = a * (δ * dualNorm ν w₁.fst) + b * (δ * dualNorm ν w₂.fst) := by ring
    _ ≤ a * (ρ * w₁.snd) + b * (ρ * w₂.snd) := by
        gcongr
    _ = ρ * (a * w₁.snd + b * w₂.snd) := by ring

/-- `classifCone ν δ ρ` is closed when `ν` is nondegenerate. -/
lemma isClosed_classifCone (ν : Seminorm ℝ (EuclideanSpace ℝ (Fin p)))
    (hν : ∀ x, ν x = 0 → x = 0) (δ ρ : ℝ) :
    IsClosed (classifCone ν δ ρ) := by
  rw [classifCone_def]
  have hcont_dual : Continuous (fun β : EuclideanSpace ℝ (Fin p) ↦ dualNorm ν β) :=
    continuous_of_seminorm (dualNormSeminorm ν hν)
  have hcont_fst : Continuous (fun w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) ↦ w.fst) :=
    WithLp.continuous_fst 2 (EuclideanSpace ℝ (Fin p)) ℝ
  have hcont_snd : Continuous (fun w : WithLp 2 (EuclideanSpace ℝ (Fin p) × ℝ) ↦ w.snd) :=
    WithLp.continuous_snd 2 (EuclideanSpace ℝ (Fin p)) ℝ
  exact isClosed_le (continuous_const.mul (hcont_dual.comp hcont_fst))
    (continuous_const.mul hcont_snd)

/-- Open positive simplex `Δ_T = {η : Fin T → ℝ | (∀ t, 0 < η t) ∧ ∑ t, η t = 1}`. -/
def openSimplex (T : ℕ) : Set (Fin T → ℝ) :=
  {η | (∀ t, 0 < η t) ∧ ∑ t, η t = 1}

/-- Definitional formula for `openSimplex`. -/
lemma openSimplex_def (T : ℕ) :
    openSimplex T = {η : Fin T → ℝ | (∀ t, 0 < η t) ∧ ∑ t, η t = 1} := by
  rw [openSimplex]

/-- Membership characterization for `openSimplex`. -/
@[simp, grind =] lemma mem_openSimplex_iff (T : ℕ) (η : Fin T → ℝ) :
    η ∈ openSimplex T ↔ (∀ t, 0 < η t) ∧ ∑ t, η t = 1 := by
  rw [openSimplex_def]; rfl

/-- Repaired $\eta$-trick extended objective $\mathcal{G}_\infty^\varepsilon(\beta, \eta)$ for
$\ell_\infty$ regression (using $\delta^2$ and complete $1/\eta_t$ stabilization). -/
def regrEtaObjLinf (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (η : Fin n → Fin (p + 1) → ℝ) : ℝ :=
  ∑ i : Fin n,
    ((y i - ⟪x i, β⟫_ℝ) ^ 2 / η i 0 +
      δ ^ 2 * ∑ j : Fin p, (β j) ^ 2 / η i j.succ +
      ε * ∑ t : Fin (p + 1), (η i t)⁻¹)

/-- Definitional formula for `regrEtaObjLinf`. -/
lemma regrEtaObjLinf_def (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (η : Fin n → Fin (p + 1) → ℝ) :
    regrEtaObjLinf δ ε x y β η = ∑ i : Fin n,
      ((y i - ⟪x i, β⟫_ℝ) ^ 2 / η i 0 +
        δ ^ 2 * ∑ j : Fin p, (β j) ^ 2 / η i j.succ +
        ε * ∑ t : Fin (p + 1), (η i t)⁻¹) := by
  rw [regrEtaObjLinf]

/-- Repaired $\eta$-trick extended objective $\mathcal{G}_2^\varepsilon(\beta, \eta)$ for
$\ell_2$ regression (using $\delta^2$). -/
def regrEtaObjL2 (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (η : Fin n → Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin n,
    ((y i - ⟪x i, β⟫_ℝ) ^ 2 / η i 0 +
      δ ^ 2 * ‖β‖ ^ 2 / η i 1 +
      ε * ((η i 0)⁻¹ + (η i 1)⁻¹))

/-- Definitional formula for `regrEtaObjL2`. -/
lemma regrEtaObjL2_def (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (η : Fin n → Fin 2 → ℝ) :
    regrEtaObjL2 δ ε x y β η = ∑ i : Fin n,
      ((y i - ⟪x i, β⟫_ℝ) ^ 2 / η i 0 +
        δ ^ 2 * ‖β‖ ^ 2 / η i 1 +
        ε * ((η i 0)⁻¹ + (η i 1)⁻¹)) := by
  rw [regrEtaObjL2]

end Objectives

end Papers.arxiv_2410_12677

end

end
