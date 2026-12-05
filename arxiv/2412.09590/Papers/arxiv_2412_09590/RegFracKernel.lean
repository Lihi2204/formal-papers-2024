module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590 (v1), https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.TensorYoungMeasure
public import PaperLib.Analysis.CalculusOfVariations.TightYoungMeasure
public import Papers.arxiv_2412_09590.Defs
public import Papers.arxiv_2412_09590.RelativeEnergyBounds
public import Papers.arxiv_2412_09590.ViscousTimeEqui
public import Papers.arxiv_2412_09590.YoungCWeakLimit

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Regularized Fractional Kernel and Uniform Torus Convolution Helpers

This module constructs a globally continuous monotone regularization `regFracKernel` of the
periodic fractional kernel $\kappa_\lambda$ on $\mathbb{T}^d$ and proves uniform torus convolution
convergence from $C_{\mathrm{weak}}$ slice convergence together with algebraic product expansions
against symmetric continuous kernels (`arXiv:2412.09590 (v1)`, Section 3, `\eqref{today9}`), all
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».regFracKernel`,
  `Papers.«arxiv-2412.09590».continuous_regFracKernel`,
  `Papers.«arxiv-2412.09590».iSup_ofReal_regFracKernel_of_ne_zero`: globally continuous monotone
  regularization of `periodicFracKernel lam` on `PeriodicTorus d`.
- `Papers.«arxiv-2412.09590».ae_tendsto_sup_conv_scalar`,
  `Papers.«arxiv-2412.09590».tendsto_weighted_conv_diff_zero`: uniform spatial convolution
  convergence from $C_{\mathrm{weak}}$ convergence on full-measure good-time sets.

## Source correspondence

- `arXiv:2412.09590 (v1)` (`main.tex`), Section 3
  (`\eqref{today9}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

/-! ### 1. Globally continuous monotone regularization of `periodicFracKernel` -/

/-- Outer radial cutoff truncating distances `r ≥ m + 2`. -/
noncomputable def regOuterCut (m : ℕ) (r : ℝ) : ℝ :=
  min 1 (max 0 ((m : ℝ) + 2 - r))

/-- Inner radial cutoff excising the singularity near `r = 0`. -/
noncomputable def regInnerCut (m : ℕ) (r : ℝ) : ℝ :=
  min 1 (max 0 (((m : ℝ) + 2) * r - 1))

/-- Regularized single-lattice-term fractional alignment kernel on `ℝ^d`. -/
noncomputable def regFracTerm {d : ℕ} (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  regOuterCut m ‖x‖ * regInnerCut m ‖x‖ *
    (max ‖x‖ (1 / ((m : ℝ) + 2)) ^ ((d : ℝ) + 2 * lam))⁻¹

private lemma regOuterCut_nonneg (m : ℕ) (r : ℝ) : 0 ≤ regOuterCut m r :=
  le_min zero_le_one (le_max_left _ _)

private lemma regOuterCut_le_one (m : ℕ) (r : ℝ) : regOuterCut m r ≤ 1 :=
  min_le_left _ _

private lemma regInnerCut_nonneg (m : ℕ) (r : ℝ) : 0 ≤ regInnerCut m r :=
  le_min zero_le_one (le_max_left _ _)

private lemma regInnerCut_le_one (m : ℕ) (r : ℝ) : regInnerCut m r ≤ 1 :=
  min_le_left _ _

private lemma regOuterCut_of_ge {m : ℕ} {r : ℝ} (hr : (m : ℝ) + 2 ≤ r) :
    regOuterCut m r = 0 := by
  dsimp only [regOuterCut]
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

private lemma regInnerCut_of_le {m : ℕ} {r : ℝ} (hr : r ≤ 1 / ((m : ℝ) + 2)) :
    regInnerCut m r = 0 := by
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hmul : ((m : ℝ) + 2) * r ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hr hm.le
    rwa [mul_one_div_cancel hm.ne'] at this
  dsimp only [regInnerCut]
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

private lemma regFracTerm_eq_inv_rpow {d : ℕ} (m : ℕ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regFracTerm m lam x =
      regOuterCut m ‖x‖ * regInnerCut m ‖x‖ * (‖x‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by
  rcases le_or_gt ‖x‖ (1 / ((m : ℝ) + 2)) with hle | hgt
  · rw [regFracTerm, regInnerCut_of_le hle, mul_zero, zero_mul, zero_mul]
  · rw [regFracTerm, max_eq_left hgt.le]

private lemma continuous_regFracTerm {d : ℕ} (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (@regFracTerm d m lam) := by
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ regOuterCut m ‖x‖) :=
    continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))
  have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ regInnerCut m ‖x‖) :=
    continuous_const.min
      (continuous_const.max ((continuous_const.mul continuous_norm).sub continuous_const))
  have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  have hc_max : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ max ‖x‖ (1 / ((m : ℝ) + 2))) :=
    continuous_norm.max continuous_const
  have hc3 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (max ‖x‖ (1 / ((m : ℝ) + 2)) ^ ((d : ℝ) + 2 * lam))⁻¹) :=
    (hc_max.rpow_const fun _ ↦ Or.inr (by positivity)).inv₀ fun x ↦
      (Real.rpow_pos_of_pos (hm_pos.trans_le (le_max_right _ _)) _).ne'
  exact (hc1.mul hc2).mul hc3

private lemma regFracTerm_neg {d : ℕ} (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regFracTerm m lam (-x) = regFracTerm m lam x := by
  simp [regFracTerm, regOuterCut, regInnerCut]

private lemma regFracTerm_nonneg {d : ℕ} (m : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ regFracTerm m lam x := by
  rw [regFracTerm_eq_inv_rpow]
  exact mul_nonneg (mul_nonneg (regOuterCut_nonneg m _) (regInnerCut_nonneg m _))
    (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg x) _))

private lemma regFracTerm_mono {d : ℕ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regFracTerm m₁ lam x ≤ regFracTerm m₂ lam x := by
  have hm_cast : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
  have hc1 : regOuterCut m₁ ‖x‖ ≤ regOuterCut m₂ ‖x‖ :=
    min_le_min le_rfl (max_le_max le_rfl (by linarith))
  have hc2 : regInnerCut m₁ ‖x‖ ≤ regInnerCut m₂ ‖x‖ :=
    min_le_min le_rfl (max_le_max le_rfl
      (sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)) 1))
  rw [regFracTerm_eq_inv_rpow, regFracTerm_eq_inv_rpow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hc1 hc2 (regInnerCut_nonneg m₁ _) (regOuterCut_nonneg m₂ _))
    (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg x) _))

private lemma regFracTerm_le_inv_rpow {d : ℕ} (m : ℕ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regFracTerm m lam x ≤ (‖x‖ ^ ((d : ℝ) + 2 * lam))⁻¹ := by
  rw [regFracTerm_eq_inv_rpow]
  have h1 : regOuterCut m ‖x‖ * regInnerCut m ‖x‖ ≤ 1 := by
    have := mul_le_mul (regOuterCut_le_one m ‖x‖) (regInnerCut_le_one m ‖x‖)
      (regInnerCut_nonneg m ‖x‖) zero_le_one
    linarith
  exact (mul_le_mul_of_nonneg_right h1
    (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg x) _))).trans_eq (one_mul _)

private lemma tendsto_regFracTerm_of_ne_zero {d : ℕ} (lam : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) :
    Tendsto (fun m : ℕ ↦ regFracTerm m lam x) atTop
      (𝓝 ((‖x‖ ^ ((d : ℝ) + 2 * lam))⁻¹)) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ‖x‖
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ‖x‖)
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with m hm
  have hm1 : ‖x‖ ≤ (m : ℝ) := hN₁.le.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hm))
  have hm2 : 2 / ‖x‖ ≤ (m : ℝ) := hN₂.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hm))
  have hc1 : regOuterCut m ‖x‖ = 1 := by
    dsimp only [regOuterCut]
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have hc2 : regInnerCut m ‖x‖ = 1 := by
    have hmul : 2 ≤ (m : ℝ) * ‖x‖ := (div_le_iff₀ hx_pos).mp hm2
    dsimp only [regInnerCut]
    have hge1 : 1 ≤ ((m : ℝ) + 2) * ‖x‖ - 1 := by
      have : 0 ≤ 2 * ‖x‖ := by positivity
      linarith [show ((m : ℝ) + 2) * ‖x‖ = (m : ℝ) * ‖x‖ + 2 * ‖x‖ by ring]
    rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
  rw [regFracTerm_eq_inv_rpow, hc1, hc2, one_mul, one_mul]

/-- Finite integer lattice box containing all nonzero shifts of `regFracTerm` on `‖y‖ ≤ N`. -/
noncomputable def latticeBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  let R : ℕ := Nat.ceil ((N : ℝ) / (2 * Real.pi))
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)

private lemma latticeBox_mono {d N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    latticeBox d N₁ ⊆ latticeBox d N₂ := by
  intro n hn
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hR : Nat.ceil ((N₁ : ℝ) / (2 * Real.pi)) ≤ Nat.ceil ((N₂ : ℝ) / (2 * Real.pi)) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hN) h2pi_pos.le)
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc] at hn ⊢
  exact fun i ↦ ⟨by have := (hn i).1; omega, by have := (hn i).2; omega⟩

private lemma regFracTerm_sub_latticePoint_eq_zero {d : ℕ} {m N : ℕ} {lam : ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ N) {n : Fin d → ℤ}
    (hn : n ∉ latticeBox d (N + m + 2)) :
    regFracTerm m lam (y - latticePoint n) = 0 := by
  set R : ℕ := Nat.ceil (((N + m + 2 : ℕ) : ℝ) / (2 * Real.pi))
  simp only [latticeBox, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and_or,
    not_le] at hn
  obtain ⟨i, hi⟩ := hn
  have hni_ge : (R : ℝ) ≤ |(n i : ℝ)| := by
    have h1 : (R : ℤ) < |n i| := by
      rcases hi with hlt | hgt
      · exact lt_abs.mpr (Or.inr (by omega))
      · exact lt_abs.mpr (Or.inl hgt)
    exact_mod_cast h1.le
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hR_ge : ((N + m + 2 : ℕ) : ℝ) ≤ 2 * Real.pi * (R : ℝ) := by
    have hceil : ((N + m + 2 : ℕ) : ℝ) / (2 * Real.pi) ≤ (R : ℝ) := Nat.le_ceil _
    linarith [(div_le_iff₀ h2pi_pos).mp hceil]
  have hlat_i : ((N + m + 2 : ℕ) : ℝ) ≤ ‖latticePoint n‖ := by
    calc ((N + m + 2 : ℕ) : ℝ)
        ≤ 2 * Real.pi * |(n i : ℝ)| :=
          hR_ge.trans (mul_le_mul_of_nonneg_left hni_ge h2pi_pos.le)
      _ = |latticePoint n i| := by
          rw [latticePoint_apply, abs_mul, abs_of_pos h2pi_pos]
      _ ≤ ‖latticePoint n‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (latticePoint n) i
  have htri : ‖latticePoint n‖ - ‖y‖ ≤ ‖y - latticePoint n‖ := by
    have h1 := norm_le_insert' (latticePoint n) y
    rw [norm_sub_rev] at h1
    linarith
  have hge : (m : ℝ) + 2 ≤ ‖y - latticePoint n‖ := by
    push_cast at hlat_i
    linarith
  rw [regFracTerm, regOuterCut_of_ge hge, zero_mul, zero_mul]

/-- Periodized lift of `regFracTerm` on `ℝ^d` via `2πℤ^d` lattice summation. -/
noncomputable def regFracLift {d : ℕ} (m : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' n : Fin d → ℤ, regFracTerm m lam (y - latticePoint n)

private lemma regFracLift_eq_sum {d : ℕ} (m : ℕ) (lam : ℝ) {N : ℕ}
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ N) :
    regFracLift m lam y =
      ∑ n ∈ latticeBox d (N + m + 2), regFracTerm m lam (y - latticePoint n) :=
  tsum_eq_sum fun _ hn ↦ regFracTerm_sub_latticePoint_eq_zero hy hn

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuous_regFracLift {d : ℕ} (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (@regFracLift d m lam) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  let N : ℕ := Nat.ceil ‖y₀‖ + 1
  have hy₀_lt : ‖y₀‖ < (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil ‖y₀‖]
  have hcont_sum : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ n ∈ latticeBox d (N + m + 2), regFracTerm m lam (y - latticePoint n)) :=
    continuous_sum_finset _ fun _ _ ↦
      (continuous_regFracTerm m hlam).comp (continuous_id.sub continuous_const)
  refine hcont_sum.continuousAt.congr_of_eventuallyEq ?_
  have hmem_nhds : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ) ∈ 𝓝 y₀ :=
    Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hy₀_lt)
  filter_upwards [hmem_nhds] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact regFracLift_eq_sum m lam hy.le

private lemma regFracLift_add_latticePoint {d : ℕ} (m : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    regFracLift m lam (y + latticePoint k) = regFracLift m lam y := by
  dsimp only [regFracLift]
  rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  change regFracTerm m lam (y + latticePoint k - latticePoint (n + k)) = _
  rw [latticePoint_add]
  exact congrArg (regFracTerm m lam) (by abel)

private lemma exists_latticePoint_shift {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ∃ k : Fin d → ℤ, y = torusCenteredRep (torusQuot y) + latticePoint k := by
  have hcoord : ∀ i : Fin d, ∃ k : ℤ,
      y i = torusCenteredRep (torusQuot y) i + 2 * Real.pi * (k : ℝ) := fun i ↦ by
    have hq : ((y i : ℝ) : AddCircle (2 * Real.pi)) =
        ((torusCenteredRep (torusQuot y) i : ℝ) : AddCircle (2 * Real.pi)) := by
      simpa only [torusQuot_apply] using
        (congrFun (torusQuot_torusCenteredRep (torusQuot y)) i).symm
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
    rcases hq with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hk' : (k : ℝ) * (2 * Real.pi) = -y i + torusCenteredRep (torusQuot y) i := by
      simpa [zsmul_eq_mul] using hk
    push_cast; linarith
  choose k hk using hcoord
  exact ⟨k, by ext i; simpa using hk i⟩

/-- Globally continuous monotone regularization $\widetilde{K}_m$ of `periodicFracKernel lam`
on `PeriodicTorus d`, vanishing near $0$ and increasing pointwise to `periodicFracKernel lam z`
for all $z \ne 0$. -/
noncomputable def regFracKernel {d : ℕ} (m : ℕ) (lam : ℝ) (z : PeriodicTorus d) : ℝ :=
  regFracLift m lam (torusCenteredRep z)

lemma regFracKernel_def {d : ℕ} (m : ℕ) (lam : ℝ) (z : PeriodicTorus d) :
    regFracKernel m lam z =
      ∑' n : Fin d → ℤ, regFracTerm m lam (torusCenteredRep z - latticePoint n) := by
  rfl

/-- Continuity of `regFracKernel m lam` on `PeriodicTorus d`. -/
theorem continuous_regFracKernel {d : ℕ} (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (@regFracKernel d m lam) := by
  rw [← continuous_torusLift_iff]
  refine (continuous_regFracLift m hlam).congr fun y ↦ ?_
  obtain ⟨k, hk⟩ := exists_latticePoint_shift y
  conv_lhs => rw [hk]
  rw [regFracLift_add_latticePoint, torusLift_apply, regFracKernel]

/-- Symmetry `regFracKernel m lam (-z) = regFracKernel m lam z` on `PeriodicTorus d`. -/
theorem regFracKernel_neg {d : ℕ} (m : ℕ) (lam : ℝ) (z : PeriodicTorus d) :
    regFracKernel m lam (-z) = regFracKernel m lam z := by
  obtain ⟨k, hk⟩ := exists_latticePoint_shift (-torusCenteredRep z)
  have hq : torusQuot (-torusCenteredRep z) = -z := by
    rw [torusQuot_neg, torusQuot_torusCenteredRep]
  rw [hq] at hk
  have heq : torusCenteredRep (-z) = -torusCenteredRep z + latticePoint (-k) := by
    rw [latticePoint_neg]; ext i; have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hk
    dsimp only [PiLp.add_apply, PiLp.neg_apply] at this ⊢; linarith
  rw [regFracKernel, heq, regFracLift_add_latticePoint, regFracKernel]
  dsimp only [regFracLift]
  rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  change regFracTerm m lam (-torusCenteredRep z - latticePoint (-n)) = _
  have hv : -torusCenteredRep z - latticePoint (-n) = -(torusCenteredRep z - latticePoint n) := by
    rw [latticePoint_neg]; abel
  rw [hv, regFracTerm_neg]

/-- Nonnegativity of `regFracKernel m lam`. -/
theorem regFracKernel_nonneg {d : ℕ} (m : ℕ) (lam : ℝ) (z : PeriodicTorus d) :
    0 ≤ regFracKernel m lam z :=
  tsum_nonneg fun _ ↦ regFracTerm_nonneg m lam _

/-- Monotonicity of `regFracKernel m lam` in $m$. -/
theorem regFracKernel_mono {d : ℕ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (lam : ℝ) (z : PeriodicTorus d) :
    regFracKernel m₁ lam z ≤ regFracKernel m₂ lam z := by
  let K₀ : ℕ := Nat.ceil ‖torusCenteredRep z‖
  have hz : ‖torusCenteredRep z‖ ≤ (K₀ : ℝ) := Nat.le_ceil _
  have hsub : latticeBox d (K₀ + m₁ + 2) ⊆ latticeBox d (K₀ + m₂ + 2) :=
    latticeBox_mono (by omega)
  have hbox1 : ∀ n ∉ latticeBox d (K₀ + m₂ + 2),
      regFracTerm m₁ lam (torusCenteredRep z - latticePoint n) = 0 :=
    fun n hn ↦ regFracTerm_sub_latticePoint_eq_zero hz (fun hmem ↦ hn (hsub hmem))
  have hbox2 : ∀ n ∉ latticeBox d (K₀ + m₂ + 2),
      regFracTerm m₂ lam (torusCenteredRep z - latticePoint n) = 0 :=
    fun n hn ↦ regFracTerm_sub_latticePoint_eq_zero hz hn
  rw [regFracKernel_def, regFracKernel_def, tsum_eq_sum hbox1, tsum_eq_sum hbox2]
  exact Finset.sum_le_sum fun n _ ↦ regFracTerm_mono hm lam _

/-- Pointwise domination `regFracKernel m lam z ≤ periodicFracKernel lam z`. -/
theorem regFracKernel_le_periodicFracKernel {d : ℕ} (m : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (z : PeriodicTorus d) :
    regFracKernel m lam z ≤ periodicFracKernel lam z := by
  rw [regFracKernel, regFracLift_eq_sum m lam (Nat.le_ceil _), periodicFracKernel_apply]
  refine (Finset.sum_le_sum fun n _ ↦ regFracTerm_le_inv_rpow m lam _).trans ?_
  exact (summable_periodicFracKernel_term hlam z).sum_le_tsum _ fun _ _ ↦ by positivity

/-- Pointwise convergence `regFracKernel m lam z → periodicFracKernel lam z` for $z \ne 0$. -/
theorem tendsto_regFracKernel_of_ne_zero {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {z : PeriodicTorus d} (hz : z ≠ 0) :
    Tendsto (fun m : ℕ ↦ regFracKernel m lam z) atTop (𝓝 (periodicFracKernel lam z)) := by
  simp_rw [regFracKernel_def, periodicFracKernel_apply]
  refine tendsto_tsum_of_dominated_convergence (summable_periodicFracKernel_term hlam z)
    (fun n ↦ tendsto_regFracTerm_of_ne_zero lam ?_)
    (Eventually.of_forall fun m n ↦ ?_)
  · intro h0
    have hq := congrArg torusQuot (sub_eq_zero.mp h0)
    rw [torusQuot_torusCenteredRep, torusQuot_latticePoint] at hq
    exact hz hq
  · rw [Real.norm_of_nonneg (regFracTerm_nonneg m lam _)]
    exact regFracTerm_le_inv_rpow m lam _

/-- Monotone supremum identity in `ℝ≥0∞` for $z \ne 0$. -/
theorem iSup_ofReal_regFracKernel_of_ne_zero {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {z : PeriodicTorus d} (hz : z ≠ 0) :
    (⨆ m : ℕ, ENNReal.ofReal (regFracKernel m lam z)) =
      ENNReal.ofReal (periodicFracKernel lam z) := by
  have hmono : Monotone (fun m : ℕ ↦ ENNReal.ofReal (regFracKernel m lam z)) :=
    fun _ _ hm ↦ ENNReal.ofReal_le_ofReal (regFracKernel_mono hm lam z)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono)
    ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_regFracKernel_of_ne_zero hlam hz))

/-! ### 2. Uniform torus convolution convergence and kernel product expansions -/

lemma continuous_torus_conv {d : ℕ} {K : PeriodicTorus d → ℝ} (hK : Continuous K)
    {f : PeriodicTorus d → ℝ} (hf : Integrable f volume) :
    Continuous (fun x : PeriodicTorus d ↦ ∫ y, K (x - y) * f y) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  set M : ℝ := ∫ y, ‖f y‖
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  have hη : 0 < ε / (M + 1) := div_pos hε (by positivity)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hK) (ε / (M + 1)) hη
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨CK, hCK⟩ := (isCompact_range hK.abs).bddAbove
  have hint : ∀ z : PeriodicTorus d, Integrable (fun y ↦ K (z - y) * f y) volume := fun z ↦
    (hf.norm.const_mul (max CK 0)).mono'
      (continuous_mul.comp_aestronglyMeasurable
        ((hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.prodMk
          hf.aestronglyMeasurable))
      (Eventually.of_forall fun y ↦ by
        rw [norm_mul, Real.norm_eq_abs (K _)]
        exact mul_le_mul_of_nonneg_right
          ((hCK ⟨z - y, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
  rw [Real.dist_eq, ← integral_sub (hint x) (hint x₀)]
  have hle : |∫ y, (K (x - y) * f y - K (x₀ - y) * f y)| ≤ (ε / (M + 1)) * M := by
    calc |∫ y, (K (x - y) * f y - K (x₀ - y) * f y)|
        ≤ ∫ y, ‖K (x - y) * f y - K (x₀ - y) * f y‖ :=
          Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ y, (ε / (M + 1)) * ‖f y‖ := by
          refine integral_mono (int_sub_fn (hint x) (hint x₀)).norm
            (hf.norm.const_mul _) fun y ↦ ?_
          dsimp only; rw [← sub_mul, norm_mul, Real.norm_eq_abs (K _ - K _)]
          have hd : dist (x - y) (x₀ - y) < δ := by rwa [dist_sub_right]
          exact mul_le_mul_of_nonneg_right
            ((Real.dist_eq _ _ ▸ huc hd).le) (norm_nonneg _)
      _ = (ε / (M + 1)) * M := integral_const_mul _ _
  have hlt : (ε / (M + 1)) * M < (ε / (M + 1)) * (M + 1) :=
    mul_lt_mul_of_pos_left (lt_add_one M) hη
  linarith [div_mul_cancel₀ ε (by positivity : M + 1 ≠ 0)]

lemma ae_tendsto_sup_conv_scalar {d : ℕ} {T M : ℝ} (hM0 : 0 ≤ M)
    {K : PeriodicTorus d → ℝ} (hK : Continuous K)
    {f : ℕ → ℝ → PeriodicTorus d → ℝ} {f_lim : ℝ → PeriodicTorus d → ℝ}
    {G : ℕ → Set ℝ} (hGnull : ∀ k, volume (Ioo 0 T \ G k) = 0)
    (hf_G : ∀ k, ∀ t ∈ G k, Integrable (f k t) volume ∧ ∫ y, ‖f k t y‖ ≤ M)
    (hlim_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (f_lim t) volume ∧ ∫ y, ‖f_lim t y‖ ≤ M)
    (hcweak : ∀ ψ : C(PeriodicTorus d, ℝ), ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Tendsto (fun k ↦ ∫ y, f k t y * ψ y) atTop (𝓝 (∫ y, f_lim t y * ψ y))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Tendsto (fun k ↦ sSup (range fun x : PeriodicTorus d ↦
        |(∫ y, K (x - y) * f k t y) - (∫ y, K (x - y) * f_lim t y)|)) atTop (𝓝 0) := by
  classical
  have huc := CompactSpace.uniformContinuous_of_continuous hK
  have hnet : ∀ n : ℕ, ∃ S : Finset (PeriodicTorus d),
      ∀ x : PeriodicTorus d, ∃ z ∈ S, ∀ y : PeriodicTorus d,
        |K (x - y) - K (z - y)| < 1 / (((n : ℝ) + 1) * (3 * (M + 1))) := fun n ↦ by
    have hη : 0 < 1 / (((n : ℝ) + 1) * (3 * (M + 1))) := by positivity
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp huc _ hη
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun z : PeriodicTorus d ↦ ball z δ)
      (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self hδ⟩)
    refine ⟨S, fun x ↦ ?_⟩
    have hx := hS (mem_univ x); rw [mem_iUnion₂] at hx
    rcases hx with ⟨z, hzS, hxz⟩
    exact ⟨z, hzS, fun y ↦ by
      simpa [Real.dist_eq] using hd (by rwa [dist_sub_right] : dist (x - y) (z - y) < δ)⟩
  choose S hS using hnet
  have hae_S : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ n : ℕ, ∀ z ∈ S n,
      Tendsto (fun k ↦ ∫ y, f k t y * K (z - y)) atTop
        (𝓝 (∫ y, f_lim t y * K (z - y))) := by
    rw [ae_all_iff]
    intro n
    have hfin : ∀ s : Finset (PeriodicTorus d), ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ z ∈ s,
        Tendsto (fun k ↦ ∫ y, f k t y * K (z - y)) atTop
          (𝓝 (∫ y, f_lim t y * K (z - y))) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact Eventually.of_forall fun _ _ hz ↦ absurd hz (Finset.notMem_empty _)
      | insert z s _ ih =>
        let ψz : C(PeriodicTorus d, ℝ) :=
          ⟨fun y ↦ K (z - y), hK.comp (continuous_const.sub continuous_id)⟩
        filter_upwards [hcweak ψz, ih] with t htz hts w hw
        rcases Finset.mem_insert.mp hw with rfl | hws
        · exact htz
        · exact hts w hws
    exact hfin (S n)
  have hall_G : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ k, t ∈ G k :=
    ae_all_iff.mpr fun k ↦ ae_mem_of_diff_null (hGnull k)
  obtain ⟨CK, hCK⟩ := (isCompact_range hK.abs).bddAbove
  filter_upwards [hall_G, hlim_ae, hae_S] with t htG ⟨hfl_int, hfl_bd⟩ htS
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hfin_ev : ∀ s : Finset (PeriodicTorus d),
      (∀ z ∈ s, Tendsto (fun k ↦ ∫ y, f k t y * K (z - y)) atTop
        (𝓝 (∫ y, f_lim t y * K (z - y)))) →
      ∀ᶠ k in atTop, ∀ z ∈ s,
        |(∫ y, f k t y * K (z - y)) - (∫ y, f_lim t y * K (z - y))| <
          1 / ((n : ℝ) + 1) / 3 := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => exact Eventually.of_forall fun _ _ hz ↦ absurd hz (Finset.notMem_empty _)
    | insert z s _ ih =>
      have hz_ev : ∀ᶠ k in atTop,
          |(∫ y, f k t y * K (z - y)) - (∫ y, f_lim t y * K (z - y))| <
            1 / ((n : ℝ) + 1) / 3 := by
        simpa only [Real.dist_eq] using
          (Metric.tendsto_atTop.mp (hs z (Finset.mem_insert_self z s))
            (1 / ((n : ℝ) + 1) / 3) (by positivity) |> eventually_atTop.mpr)
      filter_upwards [hz_ev, ih fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)]
        with k hkz hks w hw
      rcases Finset.mem_insert.mp hw with rfl | hws
      · exact hkz
      · exact hks w hws
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hfin_ev (S n) (htS n))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hfk := hf_G k t (htG k)
  have hdiff_cont : Continuous (fun x : PeriodicTorus d ↦
      |(∫ y, K (x - y) * f k t y) - (∫ y, K (x - y) * f_lim t y)|) :=
    ((continuous_torus_conv hK hfk.1).sub (continuous_torus_conv hK hfl_int)).abs
  have hsup_nn : 0 ≤ sSup (range fun x : PeriodicTorus d ↦
      |(∫ y, K (x - y) * f k t y) - (∫ y, K (x - y) * f_lim t y)|) :=
    le_csSup_of_le (isCompact_range hdiff_cont).bddAbove ⟨0, rfl⟩ (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  have hpt_le : ∀ x : PeriodicTorus d,
      |(∫ y, K (x - y) * f k t y) - (∫ y, K (x - y) * f_lim t y)| ≤ 1 / ((n : ℝ) + 1) := by
    intro x
    obtain ⟨z, hzS, hxz⟩ := hS n x
    have hint_g : ∀ (g : PeriodicTorus d → ℝ), Integrable g volume → ∀ w : PeriodicTorus d,
        Integrable (fun y ↦ K (w - y) * g y) volume := fun g hg w ↦
      (hg.norm.const_mul (max CK 0)).mono'
        (continuous_mul.comp_aestronglyMeasurable
          ((hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.prodMk
            hg.aestronglyMeasurable))
        (Eventually.of_forall fun y ↦ by
          rw [norm_mul, Real.norm_eq_abs (K _)]
          exact mul_le_mul_of_nonneg_right
            ((hCK ⟨w - y, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
    have herr : ∀ (g : PeriodicTorus d → ℝ), Integrable g volume → (∫ y, ‖g y‖ ≤ M) →
        |(∫ y, K (x - y) * g y) - (∫ y, K (z - y) * g y)| ≤ 1 / ((n : ℝ) + 1) / 3 := by
      intro g hg hgM
      rw [← integral_sub (hint_g g hg x) (hint_g g hg z)]
      set δ_n : ℝ := 1 / (((n : ℝ) + 1) * (3 * (M + 1)))
      have h1 : |∫ y, (K (x - y) * g y - K (z - y) * g y)| ≤ δ_n * M := by
        calc |∫ y, (K (x - y) * g y - K (z - y) * g y)|
            ≤ ∫ y, ‖K (x - y) * g y - K (z - y) * g y‖ :=
              Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
          _ ≤ ∫ y, δ_n * ‖g y‖ := by
              refine integral_mono (int_sub_fn (hint_g g hg x) (hint_g g hg z)).norm
                (hg.norm.const_mul _) fun y ↦ ?_
              dsimp only; rw [← sub_mul, norm_mul, Real.norm_eq_abs (K _ - K _)]
              exact mul_le_mul_of_nonneg_right (hxz y).le (norm_nonneg _)
          _ = δ_n * ∫ y, ‖g y‖ := integral_const_mul _ _
          _ ≤ δ_n * M := mul_le_mul_of_nonneg_left hgM (by positivity)
      have h2 : δ_n * M ≤ δ_n * (M + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      have h3 : δ_n * (M + 1) = 1 / ((n : ℝ) + 1) / 3 := by
        dsimp only [δ_n]; field_simp
      linarith
    have he1 := herr (f k t) hfk.1 hfk.2
    have he2 := herr (f_lim t) hfl_int hfl_bd
    have hmid : |(∫ y, K (z - y) * f k t y) - (∫ y, K (z - y) * f_lim t y)| <
        1 / ((n : ℝ) + 1) / 3 := by
      simpa only [mul_comm (K _)] using hN k hk z hzS
    have ht1 := abs_sub_le (∫ y, K (x - y) * f k t y) (∫ y, K (z - y) * f k t y)
      (∫ y, K (x - y) * f_lim t y)
    have ht2 := abs_sub_le (∫ y, K (z - y) * f k t y) (∫ y, K (z - y) * f_lim t y)
      (∫ y, K (x - y) * f_lim t y)
    rw [abs_sub_comm (∫ y, K (z - y) * f_lim t y)] at ht2
    linarith
  exact (csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hpt_le x)).trans_lt hn

lemma integral_prod_viscous_regKernel_eq {d : ℕ} {K : PeriodicTorus d → ℝ}
    (hK : Continuous K) (hK_symm : ∀ z, K (-z) = K z)
    {ρ_t : PeriodicTorus d → ℝ} {u_t : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hρ_int : Integrable ρ_t volume)
    (hk_int : Integrable (fun x ↦ ρ_t x * ‖u_t x‖ ^ 2) volume)
    (hm_int : Integrable (fun x ↦ ρ_t x • u_t x) volume) :
    Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      ρ_t p.1 * ρ_t p.2 * ‖u_t p.1 - u_t p.2‖ ^ 2 * K (p.1 - p.2)) volume ∧
    (∫ p : PeriodicTorus d × PeriodicTorus d,
      ρ_t p.1 * ρ_t p.2 * ‖u_t p.1 - u_t p.2‖ ^ 2 * K (p.1 - p.2)) =
      2 * (∫ x, (ρ_t x * ‖u_t x‖ ^ 2) * (∫ y, K (x - y) * ρ_t y)) -
      2 * ∑ i : Fin d, ∫ x, (ρ_t x * u_t x i) * (∫ y, K (x - y) * (ρ_t y * u_t y i)) := by
  obtain ⟨CK, hCK⟩ := (isCompact_range hK.abs).bddAbove
  let B : ℝ := max CK 0
  have hK_bd : ∀ z, |K z| ≤ B := fun z ↦ (hCK ⟨z, rfl⟩).trans (le_max_left _ _)
  have hK_prod : Continuous (fun p : PeriodicTorus d × PeriodicTorus d ↦ K (p.1 - p.2)) :=
    hK.comp (continuous_fst.sub continuous_snd)
  have hb_mul : ∀ {g₁ g₂ : PeriodicTorus d → ℝ}, Integrable g₁ volume → Integrable g₂ volume →
      Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ g₁ p.1 * g₂ p.2 * K (p.1 - p.2))
        volume ∧
      (∫ p : PeriodicTorus d × PeriodicTorus d, g₁ p.1 * g₂ p.2 * K (p.1 - p.2)) =
        ∫ x, g₁ x * ∫ y, K (x - y) * g₂ y := by
    intro g₁ g₂ hg₁ hg₂
    have hp_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        g₁ p.1 * g₂ p.2 * K (p.1 - p.2)) (volume.prod volume) :=
      ((hg₁.mul_prod hg₂).bdd_mul (c := B) hK_prod.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hK_bd _)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hp_vol : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        g₁ p.1 * g₂ p.2 * K (p.1 - p.2)) volume := by rwa [Measure.volume_eq_prod]
    refine ⟨hp_vol, ?_⟩
    rw [Measure.volume_eq_prod, integral_prod _ hp_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have heq : (fun y ↦ g₁ x * g₂ y * K (x - y)) = fun y ↦ g₁ x * (K (x - y) * g₂ y) :=
      funext fun _ ↦ by ring
    rw [heq, integral_const_mul]
  let projL : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hm_i : ∀ i : Fin d, Integrable (fun x ↦ ρ_t x * u_t x i) volume := fun i ↦
    ((projL i).integrable_comp hm_int).congr (Eventually.of_forall fun x ↦ by simp [projL])
  have hterm1 := hb_mul hk_int hρ_int
  have hterm2 := hb_mul hρ_int hk_int
  have hterm3 : ∀ i : Fin d,
      Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        (ρ_t p.1 * u_t p.1 i) * (ρ_t p.2 * u_t p.2 i) * K (p.1 - p.2)) volume ∧
      (∫ p : PeriodicTorus d × PeriodicTorus d,
        (ρ_t p.1 * u_t p.1 i) * (ρ_t p.2 * u_t p.2 i) * K (p.1 - p.2)) =
        ∫ x, (ρ_t x * u_t x i) * ∫ y, K (x - y) * (ρ_t y * u_t y i) :=
    fun i ↦ hb_mul (hm_i i) (hm_i i)
  have hsum_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      ∑ i : Fin d, (ρ_t p.1 * u_t p.1 i) * (ρ_t p.2 * u_t p.2 i) * K (p.1 - p.2)) volume := by
    refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact int_add_fn (hterm3 i).1 ih
  have hpt_id : ∀ p : PeriodicTorus d × PeriodicTorus d,
      ρ_t p.1 * ρ_t p.2 * ‖u_t p.1 - u_t p.2‖ ^ 2 * K (p.1 - p.2) =
        (ρ_t p.1 * ‖u_t p.1‖ ^ 2) * ρ_t p.2 * K (p.1 - p.2) +
        ρ_t p.1 * (ρ_t p.2 * ‖u_t p.2‖ ^ 2) * K (p.1 - p.2) -
        2 * ∑ i : Fin d, (ρ_t p.1 * u_t p.1 i) * (ρ_t p.2 * u_t p.2 i) * K (p.1 - p.2) := by
    intro ⟨x, y⟩
    dsimp only
    rw [norm_sub_sq_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    have hinner : (∑ i : Fin d, u_t y i * u_t x i) = ∑ i : Fin d, u_t x i * u_t y i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner]
    have hsum_mul : 2 * ∑ i : Fin d, (ρ_t x * u_t x i) * (ρ_t y * u_t y i) * K (x - y) =
        (2 * ρ_t x * ρ_t y * K (x - y)) * ∑ i : Fin d, u_t x i * u_t y i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_mul]; ring
  have hfull_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      ρ_t p.1 * ρ_t p.2 * ‖u_t p.1 - u_t p.2‖ ^ 2 * K (p.1 - p.2)) volume :=
    (int_sub_fn (int_add_fn hterm1.1 hterm2.1) (hsum_int.const_mul 2)).congr
      (Eventually.of_forall fun p ↦ (hpt_id p).symm)
  have hsymm12 : (∫ p : PeriodicTorus d × PeriodicTorus d,
      ρ_t p.1 * (ρ_t p.2 * ‖u_t p.2‖ ^ 2) * K (p.1 - p.2)) =
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        (ρ_t p.1 * ‖u_t p.1‖ ^ 2) * ρ_t p.2 * K (p.1 - p.2) := by
    have heq : (fun p : PeriodicTorus d × PeriodicTorus d ↦
        ρ_t p.1 * (ρ_t p.2 * ‖u_t p.2‖ ^ 2) * K (p.1 - p.2)) =
        (fun p : PeriodicTorus d × PeriodicTorus d ↦
          (ρ_t p.1 * ‖u_t p.1‖ ^ 2) * ρ_t p.2 * K (p.1 - p.2)) ∘ Prod.swap := by
      ext ⟨x, y⟩; dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      rw [← neg_sub y x, hK_symm]; ring
    rw [heq, Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure (PeriodicTorus d)))
      (ν := (volume : Measure (PeriodicTorus d)))).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding
      (fun p : PeriodicTorus d × PeriodicTorus d ↦
        (ρ_t p.1 * ‖u_t p.1‖ ^ 2) * ρ_t p.2 * K (p.1 - p.2))
  refine ⟨hfull_int, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt_id),
    integral_sub (int_add_fn hterm1.1 hterm2.1) (hsum_int.const_mul 2),
    integral_add_fn' hterm1.1 hterm2.1, hsymm12, hterm1.2, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ (hterm3 i).1]
  simp_rw [(hterm3 _).2]
  ring

lemma youngPairing_binaryTensor_vel_diff_sq {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ)
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} (hν : IsYoungMeasure ν)
    {t : ℝ} {x y : PeriodicTorus d}
    (hx : Integrable (energyIntegrand γ) (ν (t, x)))
    (hy : Integrable (energyIntegrand γ) (ν (t, y))) :
    Integrable (fun w : StateSpace d × StateSpace d ↦
      stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2)
      (binaryTensorYoungMeasure ν (t, x, y)) ∧
    youngPairing (binaryTensorYoungMeasure ν (t, x, y))
      (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) =
      youngPairing (ν (t, x)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) *
        youngDensity (ν (t, y)) +
      youngDensity (ν (t, x)) *
        youngPairing (ν (t, y)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) -
      2 * ∑ i : Fin d, youngMomentum (ν (t, x)) i * youngMomentum (ν (t, y)) i := by
  have := hν.isProbabilityMeasure (t, x)
  have := hν.isProbabilityMeasure (t, y)
  let projL : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hsum_e : ∀ {μ : Measure (StateSpace d)} [IsProbabilityMeasure μ],
      Integrable (energyIntegrand γ) μ →
      Integrable (fun z : StateSpace d ↦ stateDensity z) μ ∧
      Integrable (fun z : StateSpace d ↦ stateDensity z * ‖stateVel z‖ ^ 2) μ ∧
      Integrable (fun z : StateSpace d ↦ stateDensity z • stateVel z) μ ∧
      ∀ i : Fin d, Integrable (fun z : StateSpace d ↦ stateDensity z * stateVel z i) μ := by
    intro μ _ hE
    have hE' : Integrable (fun z : StateSpace d ↦
        stateDensity z ^ γ + stateDensity z * ‖stateVel z‖ ^ 2) μ :=
      (hE.const_mul (max (γ - 1) 2)).mono'
        (((continuous_stateDensity d).rpow_const fun _ ↦ Or.inr (by linarith)).add
          ((continuous_stateDensity d).mul
            ((continuous_stateVel d).norm.pow 2))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (stateDensity_nonneg z) γ)
            (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)))]
          exact stateDensity_rpow_add_vel_sq_le_energyIntegrand hγ z)
    obtain ⟨_, hs, hsv, _⟩ := integrable_state_moments_of_energy hγ hE'
    have hk : Integrable (fun z : StateSpace d ↦ stateDensity z * ‖stateVel z‖ ^ 2) μ :=
      hE'.mono'
        ((continuous_stateDensity d).mul
          ((continuous_stateVel d).norm.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _))]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (stateDensity_nonneg z) γ))
    exact ⟨hs, hk, hsv, fun i ↦ ((projL i).integrable_comp hsv).congr
      (Eventually.of_forall fun z ↦ by simp [projL])⟩
  obtain ⟨hsx, hkx, hsvx, hmx⟩ := hsum_e hx
  obtain ⟨hsy, hky, hsvy, hmy⟩ := hsum_e hy
  let μ₂ := binaryTensorYoungMeasure ν (t, x, y)
  have hμ₂ : μ₂ = (ν (t, x)).prod (ν (t, y)) := binaryTensorYoungMeasure_apply ν t x y
  have hi1 : Integrable (fun w : StateSpace d × StateSpace d ↦
      (stateDensity w.1 * ‖stateVel w.1‖ ^ 2) * stateDensity w.2) μ₂ := by
    rw [hμ₂]; exact hkx.mul_prod hsy
  have hi2 : Integrable (fun w : StateSpace d × StateSpace d ↦
      stateDensity w.1 * (stateDensity w.2 * ‖stateVel w.2‖ ^ 2)) μ₂ := by
    rw [hμ₂]; exact hsx.mul_prod hky
  have hi3 : ∀ i : Fin d, Integrable (fun w : StateSpace d × StateSpace d ↦
      (stateDensity w.1 * stateVel w.1 i) * (stateDensity w.2 * stateVel w.2 i)) μ₂ := fun i ↦ by
    rw [hμ₂]; exact (hmx i).mul_prod (hmy i)
  have hsum3 : Integrable (fun w : StateSpace d × StateSpace d ↦
      ∑ i : Fin d, (stateDensity w.1 * stateVel w.1 i) * (stateDensity w.2 * stateVel w.2 i))
      μ₂ := by
    refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact int_add_fn (hi3 i) ih
  have hpt : ∀ w : StateSpace d × StateSpace d,
      stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2 =
        (stateDensity w.1 * ‖stateVel w.1‖ ^ 2) * stateDensity w.2 +
        stateDensity w.1 * (stateDensity w.2 * ‖stateVel w.2‖ ^ 2) -
        2 * ∑ i : Fin d,
          (stateDensity w.1 * stateVel w.1 i) * (stateDensity w.2 * stateVel w.2 i) := by
    intro ⟨z₁, z₂⟩
    dsimp only
    rw [norm_sub_sq_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    have hinner : (∑ i : Fin d, stateVel z₂ i * stateVel z₁ i) =
        ∑ i : Fin d, stateVel z₁ i * stateVel z₂ i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner]
    have hsum_mul : 2 * ∑ i : Fin d,
        (stateDensity z₁ * stateVel z₁ i) * (stateDensity z₂ * stateVel z₂ i) =
        (2 * stateDensity z₁ * stateDensity z₂) * ∑ i : Fin d, stateVel z₁ i * stateVel z₂ i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_mul]; ring
  have hint_tot := (int_sub_fn (int_add_fn hi1 hi2) (hsum3.const_mul 2)).congr
    (Eventually.of_forall fun w ↦ (hpt w).symm)
  refine ⟨hint_tot, ?_⟩
  rw [youngPairing_apply, integral_congr_ae (Eventually.of_forall hpt),
    integral_sub (int_add_fn hi1 hi2) (hsum3.const_mul 2),
    integral_add_fn' hi1 hi2, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ hi3 i]
  have hf1 : ∫ w, (stateDensity w.1 * ‖stateVel w.1‖ ^ 2) * stateDensity w.2 ∂μ₂ =
      youngPairing (ν (t, x)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) *
        youngDensity (ν (t, y)) := by
    rw [hμ₂, integral_prod_mul (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) stateDensity,
      ← youngPairing_apply, ← youngPairing_apply, youngDensity_def]
  have hf2 : ∫ w, stateDensity w.1 * (stateDensity w.2 * ‖stateVel w.2‖ ^ 2) ∂μ₂ =
      youngDensity (ν (t, x)) *
        youngPairing (ν (t, y)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) := by
    rw [hμ₂, integral_prod_mul stateDensity (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2),
      ← youngPairing_apply, ← youngPairing_apply, youngDensity_def]
  have hmom_coord : ∀ {q : ℝ × PeriodicTorus d},
      Integrable (fun z : StateSpace d ↦ stateDensity z • stateVel z) (ν q) →
      ∀ i : Fin d,
        youngPairing (ν q) (fun z ↦ stateDensity z * stateVel z i) = youngMomentum (ν q) i := by
    intro q hq i
    rw [youngMomentum_def, youngVecPairing_def, youngPairing_apply]
    simpa only [projL, EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul] using
      (projL i).integral_comp_comm hq
  have hf3 : ∀ i : Fin d,
      ∫ w, (stateDensity w.1 * stateVel w.1 i) * (stateDensity w.2 * stateVel w.2 i) ∂μ₂ =
        youngMomentum (ν (t, x)) i * youngMomentum (ν (t, y)) i := fun i ↦ by
    rw [hμ₂, integral_prod_mul (fun z ↦ stateDensity z * stateVel z i)
        (fun z ↦ stateDensity z * stateVel z i),
      ← youngPairing_apply, ← youngPairing_apply, hmom_coord hsvx i, hmom_coord hsvy i]
  rw [hf1, hf2]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ hf3 i

lemma integral_prod_limit_regKernel_eq {d : ℕ} {γ : ℝ} (hγ : 2 ≤ γ)
    {K : PeriodicTorus d → ℝ} (hK : Continuous K) (hK_symm : ∀ z, K (-z) = K z)
    {ν : ℝ × PeriodicTorus d → Measure (StateSpace d)} (hν : IsYoungMeasure ν)
    {t : ℝ} (ht_z : ∀ᵐ x ∂volume, Integrable (energyIntegrand γ) (ν (t, x)))
    (ht_e : Integrable (fun x ↦ youngPairing (ν (t, x)) (energyIntegrand γ)) volume)
    (hρ_int : Integrable (fun x ↦ youngDensity (ν (t, x))) volume)
    (hm_int : Integrable (fun x ↦ youngMomentum (ν (t, x))) volume) :
    Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        K (p.1 - p.2)) volume ∧
    (∫ p : PeriodicTorus d × PeriodicTorus d,
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        K (p.1 - p.2)) =
      2 * (∫ x, youngPairing (ν (t, x)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) *
        (∫ y, K (x - y) * youngDensity (ν (t, y)))) -
      2 * ∑ i : Fin d, ∫ x, youngMomentum (ν (t, x)) i *
        (∫ y, K (x - y) * youngMomentum (ν (t, y)) i) := by
  obtain ⟨CK, hCK⟩ := (isCompact_range hK.abs).bddAbove
  let B : ℝ := max CK 0
  have hK_bd : ∀ z, |K z| ≤ B := fun z ↦ (hCK ⟨z, rfl⟩).trans (le_max_left _ _)
  have hK_prod : Continuous (fun p : PeriodicTorus d × PeriodicTorus d ↦ K (p.1 - p.2)) :=
    hK.comp (continuous_fst.sub continuous_snd)
  have hνt : IsYoungMeasure (fun x : PeriodicTorus d ↦ ν (t, x)) :=
    hν.comp_measurable (measurable_const.prodMk measurable_id)
  have hk_sm : StronglyMeasurable (fun x : PeriodicTorus d ↦
      youngPairing (ν (t, x)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2)) :=
    hνt.stronglyMeasurable_youngPairing
      (((continuous_stateDensity d).mul ((continuous_stateVel d).norm.pow 2)).stronglyMeasurable)
  have hk_int : Integrable (fun x : PeriodicTorus d ↦
      youngPairing (ν (t, x)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2)) volume := by
    refine (ht_e.const_mul 2).mono' hk_sm.aestronglyMeasurable ?_
    filter_upwards [ht_z] with x hxE
    have := hν.isProbabilityMeasure (t, x)
    have hnn : 0 ≤ youngPairing (ν (t, x)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) :=
      integral_nonneg fun z ↦ mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)
    have hkz : Integrable (fun z : StateSpace d ↦ stateDensity z * ‖stateVel z‖ ^ 2) (ν (t, x)) :=
      (hxE.const_mul 2).mono'
        (((continuous_stateDensity d).mul
          ((continuous_stateVel d).norm.pow 2)).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (stateDensity_nonneg z) (sq_nonneg _)),
            energyIntegrand_def]
          linarith [pressurePotential_nonneg (by linarith : 1 < γ) (stateDensity z)])
    rw [Real.norm_of_nonneg hnn, ← youngPairing_const_mul]
    exact youngPairing_mono_ae hkz (hxE.const_mul 2) (Eventually.of_forall fun z ↦ by
      dsimp only; rw [energyIntegrand_def]
      linarith [pressurePotential_nonneg (by linarith : 1 < γ) (stateDensity z)])
  have hb_mul : ∀ {g₁ g₂ : PeriodicTorus d → ℝ}, Integrable g₁ volume → Integrable g₂ volume →
      Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ g₁ p.1 * g₂ p.2 * K (p.1 - p.2))
        volume ∧
      (∫ p : PeriodicTorus d × PeriodicTorus d, g₁ p.1 * g₂ p.2 * K (p.1 - p.2)) =
        ∫ x, g₁ x * ∫ y, K (x - y) * g₂ y := by
    intro g₁ g₂ hg₁ hg₂
    have hp_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        g₁ p.1 * g₂ p.2 * K (p.1 - p.2)) (volume.prod volume) :=
      ((hg₁.mul_prod hg₂).bdd_mul (c := B) hK_prod.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hK_bd _)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hp_vol : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        g₁ p.1 * g₂ p.2 * K (p.1 - p.2)) volume := by rwa [Measure.volume_eq_prod]
    refine ⟨hp_vol, ?_⟩
    rw [Measure.volume_eq_prod, integral_prod _ hp_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have heq : (fun y ↦ g₁ x * g₂ y * K (x - y)) = fun y ↦ g₁ x * (K (x - y) * g₂ y) :=
      funext fun _ ↦ by ring
    rw [heq, integral_const_mul]
  let projL : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hm_i : ∀ i : Fin d, Integrable (fun x ↦ youngMomentum (ν (t, x)) i) volume := fun i ↦
    ((projL i).integrable_comp hm_int).congr (Eventually.of_forall fun _ ↦ by simp [projL])
  have hterm1 := hb_mul hk_int hρ_int
  have hterm2 := hb_mul hρ_int hk_int
  have hterm3 : ∀ i : Fin d,
      Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
        youngMomentum (ν (t, p.1)) i * youngMomentum (ν (t, p.2)) i * K (p.1 - p.2)) volume ∧
      (∫ p : PeriodicTorus d × PeriodicTorus d,
        youngMomentum (ν (t, p.1)) i * youngMomentum (ν (t, p.2)) i * K (p.1 - p.2)) =
        ∫ x, youngMomentum (ν (t, x)) i * ∫ y, K (x - y) * youngMomentum (ν (t, y)) i :=
    fun i ↦ hb_mul (hm_i i) (hm_i i)
  have hsum_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦
      ∑ i : Fin d, youngMomentum (ν (t, p.1)) i * youngMomentum (ν (t, p.2)) i *
        K (p.1 - p.2)) volume := by
    refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact int_add_fn (hterm3 i).1 ih
  have hae_prod : ∀ᵐ p : PeriodicTorus d × PeriodicTorus d ∂volume,
      Integrable (energyIntegrand γ) (ν (t, p.1)) ∧
        Integrable (energyIntegrand γ) (ν (t, p.2)) := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae ht_z).and
      (Measure.quasiMeasurePreserving_snd.ae ht_z)
  have hae_id : (fun p : PeriodicTorus d × PeriodicTorus d ↦
      youngPairing (binaryTensorYoungMeasure ν (t, p))
        (fun w ↦ stateDensity w.1 * stateDensity w.2 * ‖stateVel w.1 - stateVel w.2‖ ^ 2) *
        K (p.1 - p.2)) =ᵐ[volume]
      fun p ↦
        youngPairing (ν (t, p.1)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) *
          youngDensity (ν (t, p.2)) * K (p.1 - p.2) +
        youngDensity (ν (t, p.1)) *
          youngPairing (ν (t, p.2)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) *
          K (p.1 - p.2) -
        2 * ∑ i : Fin d,
          youngMomentum (ν (t, p.1)) i * youngMomentum (ν (t, p.2)) i * K (p.1 - p.2) := by
    filter_upwards [hae_prod] with ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy ⊢
    rw [(youngPairing_binaryTensor_vel_diff_sq hγ hν hx hy).2, sub_mul, add_mul,
      mul_assoc 2 _ (K (x - y)), Finset.sum_mul]
  have hsymm12 : (∫ p : PeriodicTorus d × PeriodicTorus d,
      youngDensity (ν (t, p.1)) *
        youngPairing (ν (t, p.2)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) * K (p.1 - p.2)) =
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        youngPairing (ν (t, p.1)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) *
          youngDensity (ν (t, p.2)) * K (p.1 - p.2) := by
    have heq : (fun p : PeriodicTorus d × PeriodicTorus d ↦
        youngDensity (ν (t, p.1)) *
          youngPairing (ν (t, p.2)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) *
          K (p.1 - p.2)) =
        (fun p : PeriodicTorus d × PeriodicTorus d ↦
          youngPairing (ν (t, p.1)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) *
            youngDensity (ν (t, p.2)) * K (p.1 - p.2)) ∘ Prod.swap := by
      ext ⟨x, y⟩; dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      rw [← neg_sub y x, hK_symm]; ring
    rw [heq, Measure.volume_eq_prod]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure (PeriodicTorus d)))
      (ν := (volume : Measure (PeriodicTorus d)))).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding
      (fun p : PeriodicTorus d × PeriodicTorus d ↦
        youngPairing (ν (t, p.1)) (fun z ↦ stateDensity z * ‖stateVel z‖ ^ 2) *
          youngDensity (ν (t, p.2)) * K (p.1 - p.2))
  have hrhs_int := int_sub_fn (int_add_fn hterm1.1 hterm2.1) (hsum_int.const_mul 2)
  refine ⟨hrhs_int.congr hae_id.symm, ?_⟩
  rw [integral_congr_ae hae_id,
    integral_sub (int_add_fn hterm1.1 hterm2.1) (hsum_int.const_mul 2),
    integral_add_fn' hterm1.1 hterm2.1, hsymm12, hterm1.2, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦ (hterm3 i).1]
  simp_rw [(hterm3 _).2]
  ring

lemma conv_bound_of_integrable {d : ℕ} {K : PeriodicTorus d → ℝ} (hK : Continuous K)
    {CK : ℝ} (hCK0 : 0 ≤ CK) (hK_bd : ∀ z, |K z| ≤ CK)
    {f : PeriodicTorus d → ℝ} (hf : Integrable f volume) {M : ℝ} (hf_bd : ∫ y, ‖f y‖ ≤ M)
    (x : PeriodicTorus d) :
    Integrable (fun y ↦ K (x - y) * f y) volume ∧ |∫ y, K (x - y) * f y| ≤ CK * M := by
  have hint : Integrable (fun y ↦ K (x - y) * f y) volume :=
    (hf.norm.const_mul CK).mono'
      (continuous_mul.comp_aestronglyMeasurable
        ((hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.prodMk
          hf.aestronglyMeasurable))
      (Eventually.of_forall fun y ↦ by
        rw [norm_mul, Real.norm_eq_abs (K _)]
        exact mul_le_mul_of_nonneg_right (hK_bd _) (norm_nonneg _))
  refine ⟨hint, ?_⟩
  calc |∫ y, K (x - y) * f y|
      ≤ ∫ y, ‖K (x - y) * f y‖ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ y, CK * ‖f y‖ := integral_mono hint.norm (hf.norm.const_mul CK) fun y ↦ by
        dsimp only; rw [norm_mul, Real.norm_eq_abs (K _)]
        exact mul_le_mul_of_nonneg_right (hK_bd _) (norm_nonneg _)
    _ = CK * ∫ y, ‖f y‖ := integral_const_mul _ _
    _ ≤ CK * M := mul_le_mul_of_nonneg_left hf_bd hCK0

lemma mul_cont_bound_of_integrable {d : ℕ} {g w : PeriodicTorus d → ℝ}
    (hg : Integrable g volume) {Mg : ℝ} (hg_bd : ∫ x, ‖g x‖ ≤ Mg)
    (hw : Continuous w) {Bw : ℝ} (hBw0 : 0 ≤ Bw) (hw_bd : ∀ x, |w x| ≤ Bw) :
    Integrable (fun x ↦ g x * w x) volume ∧ |∫ x, g x * w x| ≤ Mg * Bw := by
  have hint : Integrable (fun x ↦ g x * w x) volume :=
    (hg.norm.mul_const Bw).mono'
      (continuous_mul.comp_aestronglyMeasurable
        (hg.aestronglyMeasurable.prodMk hw.aestronglyMeasurable))
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs (w x)]
        exact mul_le_mul_of_nonneg_left (hw_bd x) (norm_nonneg _))
  refine ⟨hint, ?_⟩
  calc |∫ x, g x * w x|
      ≤ ∫ x, ‖g x * w x‖ := Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖g x‖ * Bw := integral_mono hint.norm (hg.norm.mul_const Bw) fun x ↦ by
        dsimp only; rw [norm_mul, Real.norm_eq_abs (w x)]
        exact mul_le_mul_of_nonneg_left (hw_bd x) (norm_nonneg _)
    _ = (∫ x, ‖g x‖) * Bw := integral_mul_const _ _
    _ ≤ Mg * Bw := mul_le_mul_of_nonneg_right hg_bd hBw0

lemma tendsto_weighted_conv_diff_zero {d : ℕ} {T B CK Mg Mf : ℝ}
    (hB0 : 0 ≤ B) (hCK0 : 0 ≤ CK) (hMg0 : 0 ≤ Mg) (hMf0 : 0 ≤ Mf)
    {K : PeriodicTorus d → ℝ} (hK : Continuous K) (hK_bd : ∀ z, |K z| ≤ CK)
    {η : ℝ → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ t, 0 ≤ η t) (hη_le : ∀ t, η t ≤ B)
    {G : ℕ → Set ℝ} (hG_meas : ∀ k, MeasurableSet (G k))
    (hG_null : ∀ k, volume (Ioo 0 T \ G k) = 0)
    {G_lim : Set ℝ} (hGlim_meas : MeasurableSet G_lim)
    (hGlim_null : volume (Ioo 0 T \ G_lim) = 0)
    {g_k f_k : ℕ → ℝ → PeriodicTorus d → ℝ} {f_lim : ℝ → PeriodicTorus d → ℝ}
    (hg_m : ∀ k, AEStronglyMeasurable (uncurry (g_k k))
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hf_m : ∀ k, AEStronglyMeasurable (uncurry (f_k k))
      ((volume.restrict (Ioo 0 T)).prod volume))
    (hfl_sm : StronglyMeasurable (uncurry f_lim))
    (hg_G : ∀ k, ∀ t ∈ G k, Integrable (g_k k t) volume ∧ ∫ x, ‖g_k k t x‖ ≤ Mg)
    (hf_G : ∀ k, ∀ t ∈ G k, Integrable (f_k k t) volume ∧ ∫ y, ‖f_k k t y‖ ≤ Mf)
    (hfl_G : ∀ t ∈ G_lim, Integrable (f_lim t) volume ∧ ∫ y, ‖f_lim t y‖ ≤ Mf)
    (hunif : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Tendsto (fun k ↦ sSup (range fun x : PeriodicTorus d ↦
        |(∫ y, K (x - y) * f_k k t y) - (∫ y, K (x - y) * f_lim t y)|)) atTop (𝓝 0)) :
    let w_lim : ℝ × PeriodicTorus d → ℝ :=
      (G_lim ×ˢ (univ : Set (PeriodicTorus d))).indicator
        (fun q ↦ ∫ y, K (q.2 - y) * f_lim q.1 y)
    (∀ k, Integrable (fun t ↦ η t * ∫ x, g_k k t x *
      ((∫ y, K (x - y) * f_k k t y) - w_lim (t, x))) (volume.restrict (Ioo 0 T))) ∧
    Tendsto (fun k ↦ ∫ t, η t * (∫ x, g_k k t x *
      ((∫ y, K (x - y) * f_k k t y) - w_lim (t, x))) ∂volume.restrict (Ioo 0 T))
      atTop (𝓝 0) := by
  let μ_T : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ_Q : Measure (ℝ × PeriodicTorus d) := μ_T.prod volume
  have : IsFiniteMeasure μ_T :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let w_raw : ℝ × PeriodicTorus d → ℝ := fun q ↦ ∫ y, K (q.2 - y) * f_lim q.1 y
  let w_lim : ℝ × PeriodicTorus d → ℝ :=
    (G_lim ×ˢ (univ : Set (PeriodicTorus d))).indicator w_raw
  have hw_raw_sm : StronglyMeasurable w_raw := by
    have hm_in : StronglyMeasurable (fun r : (ℝ × PeriodicTorus d) × PeriodicTorus d ↦
        K (r.1.2 - r.2) * uncurry f_lim (r.1.1, r.2)) :=
      ((hK.comp
        ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable).mul
        (hfl_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hm_in.integral_prod_right'
  have hw_lim_meas : Measurable w_lim :=
    hw_raw_sm.measurable.indicator (hGlim_meas.prod MeasurableSet.univ)
  have hw_lim_bd : ∀ q, |w_lim q| ≤ CK * Mf := fun q ↦ by
    by_cases hq : q.1 ∈ G_lim
    · have hm : q ∈ G_lim ×ˢ univ := ⟨hq, mem_univ _⟩
      dsimp only [w_lim]; rw [indicator_of_mem hm]
      exact (conv_bound_of_integrable hK hCK0 hK_bd (hfl_G q.1 hq).1 (hfl_G q.1 hq).2 q.2).2
    · have hm : q ∉ G_lim ×ˢ univ := fun h ↦ hq h.1
      dsimp only [w_lim]; rw [indicator_of_notMem hm, abs_zero]; positivity
  have hint_k : ∀ k, Integrable (fun t ↦ η t * ∫ x, g_k k t x *
      ((∫ y, K (x - y) * f_k k t y) - w_lim (t, x))) μ_T := fun k ↦ by
    let f_mk := (hf_m k).mk (uncurry (f_k k))
    have hm_conv_mk : StronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦
        ∫ y, K (q.2 - y) * f_mk (q.1, y)) :=
      (((hK.comp
        ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable).mul
        ((hf_m k).stronglyMeasurable_mk.comp_measurable
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).integral_prod_right'
    have hm_conv : AEStronglyMeasurable (fun q : ℝ × PeriodicTorus d ↦
        ∫ y, K (q.2 - y) * f_k k q.1 y) μ_Q := by
      refine hm_conv_mk.aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (Measure.ae_ae_of_ae_prod (hf_m k).ae_eq_mk)] with q hq
      exact integral_congr_ae (hq.mono fun y hy ↦ by
        dsimp only [uncurry, f_mk] at hy ⊢; rw [hy])
    have hm_s := (continuous_mul.comp_aestronglyMeasurable
      ((hg_m k).prodMk (hm_conv.sub hw_lim_meas.aestronglyMeasurable))).integral_prod_right'
    refine Integrable.of_bound
      (continuous_mul.comp_aestronglyMeasurable (hη_meas.aestronglyMeasurable.prodMk hm_s))
      (B * (Mg * (2 * CK * Mf)))
      ((ae_mem_of_diff_null (hG_null k)).mono fun t htG ↦ ?_)
    have hg_t := hg_G k t htG
    have hf_t := hf_G k t htG
    have hw_c : Continuous (fun x ↦ w_lim (t, x)) := by
      by_cases htGl : t ∈ G_lim
      · have heq : (fun x : PeriodicTorus d ↦ w_lim (t, x)) = fun x ↦ w_raw (t, x) :=
          funext fun x ↦ indicator_of_mem (show (t, x) ∈ G_lim ×ˢ univ from ⟨htGl, mem_univ x⟩) _
        rw [heq]; exact continuous_torus_conv hK (hfl_G t htGl).1
      · have heq : (fun x : PeriodicTorus d ↦ w_lim (t, x)) = fun _ ↦ 0 :=
          funext fun x ↦ indicator_of_notMem
            (show (t, x) ∉ G_lim ×ˢ univ from fun h ↦ htGl h.1) _
        rw [heq]; exact continuous_const
    have hdiff_c := (continuous_torus_conv hK hf_t.1).sub hw_c
    have hbd_x : ∀ x, |(∫ y, K (x - y) * f_k k t y) - w_lim (t, x)| ≤ 2 * CK * Mf := fun x ↦ by
      have h1 := (conv_bound_of_integrable hK hCK0 hK_bd hf_t.1 hf_t.2 x).2
      have h2 := hw_lim_bd (t, x)
      exact (abs_sub _ _).trans (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη_nn t)]
    exact mul_le_mul (hη_le t)
      (mul_cont_bound_of_integrable hg_t.1 hg_t.2 hdiff_c (by positivity) hbd_x).2
      (abs_nonneg _) hB0
  refine ⟨hint_k, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let dom : ℝ → ℝ := fun _ ↦ B * (Mg * (2 * CK * Mf))
  let g_sup : ℕ → ℝ → ℝ := fun k ↦
    (G k ∩ G_lim).indicator fun t ↦
      B * (Mg * sSup (range fun x : PeriodicTorus d ↦
        |(∫ y, K (x - y) * f_k k t y) - w_raw (t, x)|))
  obtain ⟨zseq, hz_dense⟩ := TopologicalSpace.exists_dense_seq (PeriodicTorus d)
  have hg_meas : ∀ k, AEStronglyMeasurable (g_sup k) μ_T := fun k ↦ by
    let f_mk := (hf_m k).mk (uncurry (f_k k))
    have hm_r : Measurable (fun q : ℝ × PeriodicTorus d ↦
        |(∫ y, K (q.2 - y) * f_mk (q.1, y)) - w_raw q|) := by
      have hm1 : StronglyMeasurable (fun r : (ℝ × PeriodicTorus d) × PeriodicTorus d ↦
          K (r.1.2 - r.2) * f_mk (r.1.1, r.2)) :=
        ((hK.comp
          ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable).mul
          ((hf_m k).stronglyMeasurable_mk.comp_measurable
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact (continuous_abs.comp_stronglyMeasurable
        (hm1.integral_prod_right'.sub hw_raw_sm)).measurable
    let g_enn : ℝ → ℝ :=
      (G k ∩ G_lim).indicator fun t ↦
        B * (Mg * (⨆ j : ℕ, ENNReal.ofReal
          |(∫ y, K (zseq j - y) * f_mk (t, y)) - w_raw (t, zseq j)|).toReal)
    have hm_enn : Measurable g_enn :=
      (measurable_const.mul (measurable_const.mul
        (ENNReal.measurable_toReal.comp
          (Measurable.iSup fun j ↦ ENNReal.measurable_ofReal.comp
            (hm_r.comp (measurable_id.prodMk measurable_const)))))).indicator
        ((hG_meas k).inter hGlim_meas)
    refine hm_enn.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (hf_m k).ae_eq_mk] with t ht_mk
    by_cases htG : t ∈ G k ∩ G_lim
    · dsimp only [g_enn, g_sup]
      rw [indicator_of_mem htG, indicator_of_mem htG]
      congr 2
      have hconv_eq : ∀ x : PeriodicTorus d,
          (∫ y, K (x - y) * f_k k t y) = ∫ y, K (x - y) * f_mk (t, y) := fun x ↦
        integral_congr_ae (ht_mk.mono fun y hy ↦ by dsimp only [uncurry, f_mk] at hy ⊢; rw [hy])
      simp_rw [hconv_eq]
      have hmk_i : Integrable (fun y ↦ f_mk (t, y)) volume :=
        (hf_G k t htG.1).1.congr (ht_mk.mono fun _ hy ↦ hy)
      let F : PeriodicTorus d → ℝ := fun x ↦
        |(∫ y, K (x - y) * f_mk (t, y)) - w_raw (t, x)|
      have hF_cont : Continuous F :=
        ((continuous_torus_conv hK hmk_i).sub (continuous_torus_conv hK (hfl_G t htG.2).1)).abs
      obtain ⟨CF, hCF⟩ := (isCompact_range hF_cont).bddAbove
      have hsup_ne : (⨆ j : ℕ, ENNReal.ofReal (F (zseq j))) ≠ ⊤ :=
        ne_of_lt ((iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (hCF ⟨zseq j, rfl⟩)).trans_lt
          ENNReal.ofReal_lt_top)
      refine le_antisymm ?_ ?_
      · refine ENNReal.toReal_le_of_le_ofReal
          (le_csSup_of_le ⟨CF, hCF⟩ ⟨0, rfl⟩ (abs_nonneg _))
          (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (le_csSup ⟨CF, hCF⟩ ⟨zseq j, rfl⟩))
      · refine csSup_le (range_nonempty F) ?_
        rintro _ ⟨x, rfl⟩
        refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
        obtain ⟨r, hr_pos, hr_lt⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt δ hδ
        obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hz_dense x) r hr_pos
        have hFj_nn : 0 ≤ F (zseq j) := abs_nonneg _
        have hle_j : F (zseq j) ≤ (⨆ n : ℕ, ENNReal.ofReal (F (zseq n))).toReal := by
          rw [← ENNReal.toReal_ofReal hFj_nn]
          exact ENNReal.toReal_mono hsup_ne (le_iSup (fun n ↦ ENNReal.ofReal (F (zseq n))) j)
        have hdist := hr_lt (by simpa only [dist_comm] using hj)
        rw [Real.dist_eq] at hdist
        linarith [hle_j, (abs_lt.mp hdist).1, (abs_lt.mp hdist).2]
    · dsimp only [g_enn, g_sup]
      rw [indicator_of_notMem htG, indicator_of_notMem htG]
  have hg_bd : ∀ k t, ‖g_sup k t‖ ≤ dom t := fun k t ↦ by
    by_cases htG : t ∈ G k ∩ G_lim
    · dsimp only [g_sup, dom]; rw [indicator_of_mem htG]
      have hf_t := hf_G k t htG.1
      have hfl_t := hfl_G t htG.2
      have hdiff_c := ((continuous_torus_conv hK hf_t.1).sub (continuous_torus_conv hK hfl_t.1)).abs
      have hsup_nn : 0 ≤ sSup (range fun x : PeriodicTorus d ↦
          |(∫ y, K (x - y) * f_k k t y) - w_raw (t, x)|) :=
        le_csSup_of_le (isCompact_range hdiff_c).bddAbove ⟨0, rfl⟩ (abs_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg hB0 (mul_nonneg hMg0 hsup_nn))]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (csSup_le (range_nonempty _) ?_) hMg0) hB0
      rintro _ ⟨x, rfl⟩
      have h1 := (conv_bound_of_integrable hK hCK0 hK_bd hf_t.1 hf_t.2 x).2
      have h2 := (conv_bound_of_integrable hK hCK0 hK_bd hfl_t.1 hfl_t.2 x).2
      exact (abs_sub _ _).trans (by linarith)
    · dsimp only [g_sup, dom]; rw [indicator_of_notMem htG, norm_zero]; positivity
  have hg_tend : Tendsto (fun k ↦ ∫ t, g_sup k t ∂μ_T) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence dom hg_meas (integrable_const _)
      (fun k ↦ Eventually.of_forall (hg_bd k)) (f := fun _ ↦ (0 : ℝ))
      (by
        filter_upwards [ae_all_iff.mpr fun k ↦ ae_mem_of_diff_null (hG_null k),
          ae_mem_of_diff_null hGlim_null, hunif] with t htG htGl htu
        have heq : (fun k ↦ g_sup k t) = fun k ↦
            B * (Mg * sSup (range fun x : PeriodicTorus d ↦
              |(∫ y, K (x - y) * f_k k t y) - w_raw (t, x)|)) :=
          funext fun k ↦ indicator_of_mem (show t ∈ G k ∩ G_lim from ⟨htG k, htGl⟩) _
        rw [heq]
        simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul htu))
    rwa [integral_zero] at h0
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_tend ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have herr_le : |∫ t, η t * (∫ x, g_k k t x *
      ((∫ y, K (x - y) * f_k k t y) - w_lim (t, x))) ∂μ_T| ≤ ∫ t, g_sup k t ∂μ_T := by
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans <|
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_const _).mono' (hg_meas k) (Eventually.of_forall (hg_bd k))) ?_
    filter_upwards [ae_mem_of_diff_null (hG_null k), ae_mem_of_diff_null hGlim_null]
      with t htG htGl
    dsimp only [g_sup]
    rw [indicator_of_mem (show t ∈ G k ∩ G_lim from ⟨htG, htGl⟩), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hη_nn t)]
    have hg_t := hg_G k t htG
    have hf_t := hf_G k t htG
    have hfl_t := hfl_G t htGl
    have hdiff_c := (continuous_torus_conv hK hf_t.1).sub (continuous_torus_conv hK hfl_t.1)
    let S_t := sSup (range fun x : PeriodicTorus d ↦
      |(∫ y, K (x - y) * f_k k t y) - w_raw (t, x)|)
    have hS_nn : 0 ≤ S_t :=
      le_csSup_of_le (isCompact_range hdiff_c.abs).bddAbove ⟨0, rfl⟩ (abs_nonneg _)
    have hw_eq : ∀ x, w_lim (t, x) = w_raw (t, x) :=
      fun x ↦ indicator_of_mem (show (t, x) ∈ G_lim ×ˢ univ from ⟨htGl, mem_univ x⟩) _
    simp_rw [hw_eq]
    have hinner := (mul_cont_bound_of_integrable hg_t.1 hg_t.2 hdiff_c hS_nn
      fun x ↦ le_csSup (isCompact_range hdiff_c.abs).bddAbove ⟨x, rfl⟩).2
    exact mul_le_mul (hη_le t) hinner (abs_nonneg _) hB0
  have hlt_N := hN k hk
  rw [Real.dist_eq, sub_zero] at hlt_N
  exact herr_le.trans_lt ((le_abs_self _).trans_lt hlt_N)

end Papers.arxiv_2412_09590
