module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caldana, Paola F. Antonietti, Luca
   Dede', "Discovering Artificial Viscosity Models for Discontinuous Galerkin Approximation of
   Conservation Laws using Physics-Informed Machine Learning", arXiv:2402.16517,
   https://arxiv.org/abs/2402.16517, DOI: https://doi.org/10.1016/j.jcp.2024.113476. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2402_16517.AlgebraicAndTimeStepping
public import Papers.arxiv_2402_16517.ArtificialViscosity
public import Papers.arxiv_2402_16517.ConvectiveFluxes
public import Papers.arxiv_2402_16517.Defs
public import Papers.arxiv_2402_16517.DiscontinuousGalerkin
public import Papers.arxiv_2402_16517.PhysicsInformedTraining

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Broken-Polynomial Convergence, Smoothed Neural Viscosity, and End-to-End Synthesis

High-order `O(h^{k+1})` broken-polynomial Taylor approximation in `brokenPolySubmodule`, sharp
`L^2((0, 1))` discretization error and periodic interface-jump bounds, `O(h^{k+1})` preservation
for the globally continuous 3-step smoothed neural viscosity operator, and a concrete multi-cell
(`N = 4`, `k = 1`, `8` Legendre degrees of freedom, `19` local features, `85` trainable `gelu` +
`softplus` parameters) end-to-end synthesis for Matteo Caldana, Paola F. Antonietti, and Luca Dede',
*"Discovering Artificial Viscosity Models for Discontinuous Galerkin approximation of Conservation
Laws using Physics-Informed Machine Learning"* (`arXiv:2402.16517`, *Journal of Computational
Physics*, DOI `10.1016/j.jcp.2024.113476`).

## Main declarations

* **Cellwise degree-`k` Taylor polynomials in `brokenPolySubmodule`**: `cellTaylorPoly1D`,
  `brokenTaylorInterp1D`, `brokenTaylorInterp1D_of_mem`,
  `brokenTaylorInterp1D_mem_brokenPolySubmodule`.
* **Sharp `O(h^{k+1})` remainder, `L^2((0, 1))` error, and periodic jumps**:
  `cellTaylorPoly1D_approx_bound`, `integrableOn_brokenTaylorInterp1D_sub_sq`,
  `brokenTaylorInterp1D_l2_sq_bound`, `brokenTaylorInterp1D_l2_bound`, `taylorPeriodicJump1D`,
  `taylorCellMaxJump1D`, `cellTaylorPoly1D_periodic_jump_bound`.
* **Smoothed neural viscosity `O(h^{k+1})` rate and Test Case 1 convergence**:
  `smoothedNeuralVisc1D`, `onlineNeuralViscosity1D_smooth_rate`,
  `onlineParamNeuralViscosity1D_smooth_rate`, `testCase1Profile`,
  `abs_iteratedDeriv_testCase1Profile_le`, `testCase1_brokenTaylor_l2_bound`,
  `testCase1_onlineNeuralViscosity1D_smooth_rate`.
* **Concrete `N = 4`, `8`-DOF, `19`-feature, `85`-parameter coupled system and synthesis**:
  `concreteAdvectionFlux4`, `concreteAdvectionDGRHS4`, `discreteMass4`,
  `discreteMass4_eq_integral_basisExpansion`, `discreteMass4_concreteAdvectionDGRHS4`,
  `concreteCellFeatures4`, `concreteViscPolicy4`, `concreteSSPRK3Step4`,
  `discreteMass4_policyRollout_concrete4`, `contDiff_policyRollout_concrete4`,
  `differentiable_policyRollout_concrete4`, `testCase1PeriodicWeakResidual4`,
  `neuralViscosity_endToEnd_synthesis`.

## Source correspondence

* `main.tex`, Section 2, Section 3.4 (`\label{sec:neural-viscosity}`,
  lines 425–437), Section 4 (`\label{eq:loss}`, lines 439–675), and
  Section 5.1 (`lines 727–750`, Test Case 1 convergence rate verification).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2402_16517

/-! ### Part 1: Broken-Polynomial `O(h^{k+1})` Approximation and Smoothed Neural Viscosity -/

section BrokenTaylorPolynomial
/-- Local degree-`k` Taylor polynomial of `g : ℝ → ℝ` on uniform cell `j : Fin N` centered at
`a_j = uniformIntervalNode N j.1` (`main.tex:429–436, 729–734`). -/
def cellTaylorPoly1D (N k : ℕ) (g : ℝ → ℝ) (j : Fin N) (ξ : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), (iteratedDeriv m g (uniformIntervalNode N j.1) / (m.factorial : ℝ)) *
    (ξ - uniformIntervalNode N j.1) ^ m
theorem cellTaylorPoly1D_def (N k : ℕ) (g : ℝ → ℝ) (j : Fin N) (ξ : ℝ) :
    cellTaylorPoly1D N k g j ξ = ∑ m ∈ Finset.range (k + 1),
      (iteratedDeriv m g (uniformIntervalNode N j.1) / (m.factorial : ℝ)) *
        (ξ - uniformIntervalNode N j.1) ^ m := rfl
@[simp, grind =] theorem cellTaylorPoly1D_self (N k : ℕ) (g : ℝ → ℝ) (j : Fin N) :
    cellTaylorPoly1D N k g j (uniformIntervalNode N j.1) = g (uniformIntervalNode N j.1) := by
  rw [cellTaylorPoly1D_def, Finset.sum_range_succ']; simp
/-- Continuity of `ξ ↦ cellTaylorPoly1D N k g j ξ` for every `N k : ℕ`, `g : ℝ → ℝ`, `j : Fin N`. -/
theorem continuous_cellTaylorPoly1D (N k : ℕ) (g : ℝ → ℝ) (j : Fin N) :
    Continuous (cellTaylorPoly1D N k g j) := by
  rw [funext (cellTaylorPoly1D_def N k g j)]; fun_prop
private lemma uniformIntervalCell_pairwise_disjoint {N : ℕ} {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) :
    Disjoint (uniformIntervalCell N j₁) (uniformIntervalCell N j₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [mem_uniformIntervalCell_iff] at hx₁ hx₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : uniformIntervalNode N (j₁.1 + 1) ≤ uniformIntervalNode N j₂.1 := by
      rw [uniformIntervalNode_def, uniformIntervalNode_def]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j₁.1 + 1 ≤ j₂.1))
        (Nat.cast_nonneg N)
    linarith [hx₁.2, hx₂.1]
  · have hle : uniformIntervalNode N (j₂.1 + 1) ≤ uniformIntervalNode N j₁.1 := by
      rw [uniformIntervalNode_def, uniformIntervalNode_def]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j₂.1 + 1 ≤ j₁.1))
        (Nat.cast_nonneg N)
    linarith [hx₂.2, hx₁.1]
private lemma uniformIntervalCell_eq_of_mem {N : ℕ} {j₁ j₂ : Fin N}
    {x : EuclideanSpace ℝ (Fin 1)} (hx₁ : x ∈ uniformIntervalCell N j₁)
    (hx₂ : x ∈ uniformIntervalCell N j₂) : j₁ = j₂ := by
  by_contra hne; exact Set.disjoint_left.mp (uniformIntervalCell_pairwise_disjoint hne) hx₁ hx₂
/-- Piecewise-polynomial broken Taylor interpolant of degree `k` on `uniformIntervalCells N`,
evaluating `cellTaylorPoly1D N k g j (x 0)` on `x ∈ uniformIntervalCell N j` and `0` outside all
cells of `uniformIntervalCells N` (`main.tex:187, 729–734`). -/
def brokenTaylorInterp1D (N k : ℕ) (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ∑ j : Fin N, (uniformIntervalCell N j).indicator (fun z ↦ cellTaylorPoly1D N k g j (z 0)) x
theorem brokenTaylorInterp1D_def (N k : ℕ) (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    brokenTaylorInterp1D N k g x = ∑ j : Fin N,
      (uniformIntervalCell N j).indicator (fun z ↦ cellTaylorPoly1D N k g j (z 0)) x := rfl
/-- On cell `uniformIntervalCell N j`, `brokenTaylorInterp1D N k g` evaluates `cellTaylorPoly1D`. -/
theorem brokenTaylorInterp1D_of_mem {N k : ℕ} {g : ℝ → ℝ} {j : Fin N}
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ uniformIntervalCell N j) :
    brokenTaylorInterp1D N k g x = cellTaylorPoly1D N k g j (x 0) := by
  rw [brokenTaylorInterp1D_def, Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · exact fun j' _ hne ↦ Set.indicator_of_notMem
      (fun hx' ↦ hne (uniformIntervalCell_eq_of_mem hx' hx)) _
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj
/-- Outside all cells `uniformIntervalCell N j`, `brokenTaylorInterp1D N k g` vanishes. -/
theorem brokenTaylorInterp1D_of_forall_not_mem {N k : ℕ} {g : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hx : ∀ j : Fin N, x ∉ uniformIntervalCell N j) :
    brokenTaylorInterp1D N k g x = 0 := by
  rw [brokenTaylorInterp1D_def]
  exact Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hx j) _
private lemma totalDegree_linear_shift_pow (a : ℝ) (m : ℕ) :
    ((MvPolynomial.X (0 : Fin 1) - MvPolynomial.C a : MvPolynomial (Fin 1) ℝ) ^ m).totalDegree ≤
      m := by
  refine (MvPolynomial.totalDegree_pow _ m).trans ((Nat.mul_le_mul_left m ?_).trans_eq (m.mul_one))
  rw [sub_eq_add_neg, ← map_neg MvPolynomial.C a]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_X]
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
/-- For every cell count `N`, polynomial degree `k`, and scalar profile `g : ℝ → ℝ`,
`brokenTaylorInterp1D N k g ∈ brokenPolySubmodule (uniformIntervalCells N) k` (`X_k^h`). -/
theorem brokenTaylorInterp1D_mem_brokenPolySubmodule (N k : ℕ) (g : ℝ → ℝ) :
    brokenTaylorInterp1D N k g ∈ brokenPolySubmodule (uniformIntervalCells N) k := by
  rw [mem_brokenPolySubmodule_iff]
  refine ⟨fun x hx ↦ brokenTaylorInterp1D_of_forall_not_mem fun j hj ↦ ?_, fun K hK ↦ ?_⟩
  · rw [uniformIntervalCells_def] at hx
    exact hx (uniformIntervalCell N j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hj
  · rw [uniformIntervalCells_def] at hK; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hK
    let a := uniformIntervalNode N j.1
    let p : MvPolynomial (Fin 1) ℝ := ∑ m ∈ Finset.range (k + 1),
      MvPolynomial.C (iteratedDeriv m g a / (m.factorial : ℝ)) *
        (MvPolynomial.X 0 - MvPolynomial.C a) ^ m
    refine ⟨p, ?_, fun x hx ↦ ?_⟩
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (totalDegree_linear_shift_pow a m).trans hm_le
    · rw [brokenTaylorInterp1D_of_mem hx, evalMvPolyEuclid_def, cellTaylorPoly1D_def]
      simp [p, a, map_sum, map_pow]
end BrokenTaylorPolynomial

/-! ### Sharp `O(h^{k+1})` Remainder, `L^2((0, 1))` Error, and Periodic Interface Jumps -/

section TaylorConvergenceAndJumps
private lemma uniformIntervalNode_mem_Icc {N : ℕ} (hN : 1 ≤ N) {j : ℕ} (hj : j ≤ N) :
    uniformIntervalNode N j ∈ Set.Icc (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [uniformIntervalNode_def]
  exact ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hj)⟩
private lemma uniformIntervalNode_succ_sub {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    uniformIntervalNode N (j + 1) - uniformIntervalNode N j = 1 / (N : ℝ) := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [uniformIntervalNode_def, uniformIntervalNode_def, Nat.cast_add, Nat.cast_one]
  field_simp [hNne]; ring
private lemma cellTaylorPoly1D_eq_taylorWithinEval {N k : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (k + 1) g)
    (j : Fin N) {ξ : ℝ} (hne : uniformIntervalNode N j.1 ≠ ξ) :
    cellTaylorPoly1D N k g j ξ =
      taylorWithinEval g k (Set.uIcc (uniformIntervalNode N j.1) ξ)
        (uniformIntervalNode N j.1) ξ := by
  let a := uniformIntervalNode N j.1
  have hs : UniqueDiffOn ℝ (Set.uIcc a ξ) := uniqueDiffOn_uIcc hne
  rw [cellTaylorPoly1D_def, taylor_within_apply]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : (m : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  rw [iteratedDerivWithin_eq_iteratedDeriv hs (hg.of_le hm_le).contDiffAt left_mem_uIcc,
    smul_eq_mul]; ring
/-- Sharp cellwise uniform Taylor approximation bound: for `1 ≤ N`, `g ∈ C^{k+1}(ℝ)` with
`|g^{(k+1)}| ≤ M` on `[0, 1]`, and `ξ ∈ [x_j, x_{j+1}]`,
`|cellTaylorPoly1D N k g j ξ - g ξ| ≤ M / (k + 1)! * (1 / N)^{k+1}`. -/
theorem cellTaylorPoly1D_approx_bound {N k : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiff ℝ (k + 1) g) (hM_nonneg : 0 ≤ M)
    (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) g ξ| ≤ M) (j : Fin N) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (uniformIntervalNode N j.1) (uniformIntervalNode N (j.1 + 1))) :
    |cellTaylorPoly1D N k g j ξ - g ξ| ≤
      M / ((k + 1).factorial : ℝ) * (1 / (N : ℝ)) ^ (k + 1) := by
  let a := uniformIntervalNode N j.1
  rcases eq_or_lt_of_le hξ.1 with rfl | hlt
  · rw [cellTaylorPoly1D_self, sub_self, abs_zero]; positivity
  · have hne : a ≠ ξ := hlt.ne
    have hg_on : ContDiffOn ℝ (k + 1) g (Set.uIcc a ξ) := by simpa using hg.contDiffOn
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hg_on
    rw [cellTaylorPoly1D_eq_taylorWithinEval hg j hne, abs_sub_comm, hrem, abs_div, abs_mul]
    have ha_Icc := uniformIntervalNode_mem_Icc hN (Nat.le_of_lt j.2)
    have hb_Icc := uniformIntervalNode_mem_Icc hN j.2
    have hx'_Ioo : x' ∈ Set.Ioo a ξ := by rwa [Set.uIoo_of_lt hlt] at hx'
    have hx'_Icc : x' ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ha_Icc.1.trans hx'_Ioo.1.le, hx'_Ioo.2.le.trans (hξ.2.trans hb_Icc.2)⟩
    have hsub_nn : 0 ≤ ξ - a := sub_nonneg.mpr hlt.le
    have hsub_le : ξ - a ≤ 1 / (N : ℝ) := by linarith [hξ.2, uniformIntervalNode_succ_sub hN j.1]
    have hfact_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
    rw [abs_of_pos hfact_pos, abs_pow, abs_of_nonneg hsub_nn]
    have hprod : |iteratedDeriv (k + 1) g x'| * (ξ - a) ^ (k + 1) ≤ M * (1 / (N : ℝ)) ^ (k + 1) :=
      mul_le_mul (hM x' hx'_Icc) (pow_le_pow_left₀ hsub_nn hsub_le (k + 1))
        (pow_nonneg hsub_nn _) hM_nonneg
    exact (div_le_div_of_nonneg_right hprod hfact_pos.le).trans_eq (by ring)
private def finOneIso : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0; invFun := pt1D; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv := pt1D_coord_zero; right_inv := pt1D_apply_zero
  norm_map' x := by change |x 0| = ‖x‖; simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
@[simp] private lemma finOneIso_apply (x : EuclideanSpace ℝ (Fin 1)) : finOneIso x = x 0 := rfl
private lemma integrableOn_Ω1_of_Ioo {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0))
      {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} volume := by
  have hcomp := (finOneIso.measurePreserving.integrableOn_comp_preimage
    finOneIso.toHomeomorph.measurableEmbedding (f := f) (s := Set.Ioo (0 : ℝ) 1)).mpr hf
  exact hcomp.congr_fun (fun x _ ↦ by simp [Function.comp_apply])
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable)
private lemma measurable_brokenTaylor_pt1D_sub_sq (N k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun ξ : ℝ ↦ (brokenTaylorInterp1D N k g (pt1D ξ) - g ξ) ^ 2) := by
  have h1 : Measurable (fun ξ : ℝ ↦ brokenTaylorInterp1D N k g (pt1D ξ)) := by
    have heq : (fun ξ : ℝ ↦ brokenTaylorInterp1D N k g (pt1D ξ)) = fun ξ ↦ ∑ j : Fin N,
        (Set.Ioo (uniformIntervalNode N j.1) (uniformIntervalNode N (j.1 + 1))).indicator
          (cellTaylorPoly1D N k g j) ξ := funext fun ξ ↦ by
      rw [brokenTaylorInterp1D_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : ξ ∈ Set.Ioo (uniformIntervalNode N j.1) (uniformIntervalNode N (j.1 + 1))
      · have hj : pt1D ξ ∈ uniformIntervalCell N j := by simpa [mem_uniformIntervalCell_iff] using h
        rw [Set.indicator_of_mem hj, Set.indicator_of_mem h, pt1D_apply_zero]
      · have hj : pt1D ξ ∉ uniformIntervalCell N j := by simpa [mem_uniformIntervalCell_iff] using h
        rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem h]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (continuous_cellTaylorPoly1D N k g j).measurable.indicator measurableSet_Ioo
  exact (h1.sub hg.measurable).pow_const 2
private lemma ae_Ioo_mem_cell_of_not_node {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ξ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ j : Fin N, pt1D ξ ∈ uniformIntervalCell N j := by
  let nodes : Finset ℝ := (Finset.range (N + 1)).image (uniformIntervalNode N)
  have hae_not_node : ∀ᵐ ξ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ξ ∉ (nodes : Set ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (nodes.finite_toSet.measure_zero volume))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_not_node] with ξ hξ hnot
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNξ_nn : 0 ≤ (N : ℝ) * ξ := mul_nonneg hNpos.le hξ.1.le
  let j : Fin N := ⟨⌊(N : ℝ) * ξ⌋₊, (Nat.floor_lt hNξ_nn).mpr (by nlinarith [hξ.2])⟩
  refine ⟨j, ?_⟩; rw [mem_uniformIntervalCell_iff, pt1D_apply_zero]
  have hlo : uniformIntervalNode N j.1 ≤ ξ := by
    rw [uniformIntervalNode_def, div_le_iff₀ hNpos]
    simpa [mul_comm, j] using Nat.floor_le hNξ_nn
  have hhi : ξ < uniformIntervalNode N (j.1 + 1) := by
    rw [uniformIntervalNode_def, lt_div_iff₀ hNpos, Nat.cast_add, Nat.cast_one]
    simpa [mul_comm, j] using Nat.lt_floor_add_one ((N : ℝ) * ξ)
  refine ⟨lt_of_le_of_ne hlo fun heq ↦ hnot ?_, hhi⟩; rw [← heq]
  exact Finset.mem_coe.mpr
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt j.2)))
private lemma integrable_and_integral_sq_le_1d {N k : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiff ℝ (k + 1) g) (hM_nonneg : 0 ≤ M)
    (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) g ξ| ≤ M) :
    (IntegrableOn (fun ξ : ℝ ↦ (brokenTaylorInterp1D N k g (pt1D ξ) - g ξ) ^ 2)
        (Set.Ioo (0 : ℝ) 1) volume ∧
      (∫ ξ in Set.Ioo (0 : ℝ) 1, (brokenTaylorInterp1D N k g (pt1D ξ) - g ξ) ^ 2) ≤
        (M / ((k + 1).factorial : ℝ) * (1 / (N : ℝ)) ^ (k + 1)) ^ 2) := by
  let E := M / ((k + 1).factorial : ℝ) * (1 / (N : ℝ)) ^ (k + 1)
  have hE_nonneg : 0 ≤ E := by positivity
  have hae_le : ∀ᵐ ξ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (brokenTaylorInterp1D N k g (pt1D ξ) - g ξ) ^ 2 ≤ E ^ 2 := by
    filter_upwards [ae_Ioo_mem_cell_of_not_node hN] with ξ ⟨j, hj⟩
    rw [brokenTaylorInterp1D_of_mem hj, pt1D_apply_zero]
    have hξ_Icc : ξ ∈ Set.Icc (uniformIntervalNode N j.1) (uniformIntervalNode N (j.1 + 1)) := by
      rw [mem_uniformIntervalCell_iff, pt1D_apply_zero] at hj; exact ⟨hj.1.le, hj.2.le⟩
    have habs := cellTaylorPoly1D_approx_bound hN hg hM_nonneg hM j hξ_Icc
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg hE_nonneg])
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ E ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [integrableOn_const_iff]; right; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun ξ : ℝ ↦ (brokenTaylorInterp1D N k g (pt1D ξ) - g ξ) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' hconst_int
      (measurable_brokenTaylor_pt1D_sub_sq N k hg.continuous).aestronglyMeasurable ?_
    filter_upwards [hae_le] with ξ hle; rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hval : (∫ _ξ in Set.Ioo (0 : ℝ) 1, E ^ 2) = E ^ 2 := by simp
  exact ⟨hint, (integral_mono_ae hint hconst_int hae_le).trans_eq hval⟩
/-- Integrability of `(brokenTaylorInterp1D N k g x - g (x 0))^2` on `Ω = (0, 1) ⊂ ℝ^1`, guarding
Bochner `L^2((0, 1))` error integrals against degenerate non-integrable evaluation. -/
theorem integrableOn_brokenTaylorInterp1D_sub_sq {N k : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiff ℝ (k + 1) g) (hM_nonneg : 0 ≤ M)
    (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) g ξ| ≤ M) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ (brokenTaylorInterp1D N k g x - g (x 0)) ^ 2)
      {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} volume :=
  (integrableOn_Ω1_of_Ioo (integrable_and_integral_sq_le_1d hN hg hM_nonneg hM).1).congr_fun
    (fun x _ ↦ by simp) (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable)
/-- Squared global `L^2((0, 1))` broken-polynomial approximation bound (`main.tex:729–734`):
`∫_{Ω_1} (brokenTaylorInterp1D N k g x - g (x 0))^2 ≤ (M / (k + 1)! * (1 / N)^{k+1})^2`. -/
theorem brokenTaylorInterp1D_l2_sq_bound {N k : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiff ℝ (k + 1) g) (hM_nonneg : 0 ≤ M)
    (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) g ξ| ≤ M) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
        (brokenTaylorInterp1D N k g x - g (x 0)) ^ 2) ≤
      (M / ((k + 1).factorial : ℝ) * (1 / (N : ℝ)) ^ (k + 1)) ^ 2 := by
  let φ : ℝ → ℝ := fun ξ ↦ (brokenTaylorInterp1D N k g (pt1D ξ) - g ξ) ^ 2
  have hpre : {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} =
      finOneIso ⁻¹' Set.Ioo (0 : ℝ) 1 := rfl
  have heq : (∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
        (brokenTaylorInterp1D N k g x - g (x 0)) ^ 2) =
      ∫ x in finOneIso ⁻¹' Set.Ioo (0 : ℝ) 1, φ (finOneIso x) := by
    rw [hpre]
    exact setIntegral_congr_fun
      (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable) fun x _ ↦ by simp [φ]
  rw [heq, finOneIso.measurePreserving.setIntegral_preimage_emb
    finOneIso.toHomeomorph.measurableEmbedding φ (Set.Ioo (0 : ℝ) 1)]
  exact (integrable_and_integral_sq_le_1d hN hg hM_nonneg hM).2
/-- Global `L^2((0, 1))` broken-polynomial error bound `O((1 / N)^{k+1})` (`main.tex:729–734`):
`√(∫_{Ω_1} (brokenTaylorInterp1D N k g x - g (x 0))^2) ≤ M / (k + 1)! * (1 / N)^{k+1}`. -/
theorem brokenTaylorInterp1D_l2_bound {N k : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiff ℝ (k + 1) g) (hM_nonneg : 0 ≤ M)
    (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) g ξ| ≤ M) :
    Real.sqrt (∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
        (brokenTaylorInterp1D N k g x - g (x 0)) ^ 2) ≤
      M / ((k + 1).factorial : ℝ) * (1 / (N : ℝ)) ^ (k + 1) := by
  let E := M / ((k + 1).factorial : ℝ) * (1 / (N : ℝ)) ^ (k + 1)
  have hE : 0 ≤ E := by positivity
  exact (Real.sqrt_le_sqrt (brokenTaylorInterp1D_l2_sq_bound hN hg hM_nonneg hM)).trans_eq
    (Real.sqrt_sq hE)
/-- Inter-element jump magnitude `|⟦u_h⟧|` of `cellTaylorPoly1D N k g` across periodic interface
`j : Fin N` separating cell `j` at `b_j` from `jNext = (j + 1) mod N` at `a_{jNext}`. -/
def taylorPeriodicJump1D (N k : ℕ) (g : ℝ → ℝ) (j : Fin N) : ℝ :=
  |cellTaylorPoly1D N k g ⟨(j.1 + 1) % N, Nat.mod_lt _ j.pos⟩
      (uniformIntervalNode N ((j.1 + 1) % N)) -
    cellTaylorPoly1D N k g j (uniformIntervalNode N (j.1 + 1))|
theorem taylorPeriodicJump1D_def (N k : ℕ) (g : ℝ → ℝ) (j : Fin N) :
    taylorPeriodicJump1D N k g j =
      |cellTaylorPoly1D N k g ⟨(j.1 + 1) % N, Nat.mod_lt _ j.pos⟩
          (uniformIntervalNode N ((j.1 + 1) % N)) -
        cellTaylorPoly1D N k g j (uniformIntervalNode N (j.1 + 1))| := rfl
theorem taylorPeriodicJump1D_nonneg (N k : ℕ) (g : ℝ → ℝ) (j : Fin N) :
    0 ≤ taylorPeriodicJump1D N k g j := abs_nonneg _
/-- Maximum boundary jump `max_{∂K} |⟦u_h⟧|` across the two periodic interfaces incident to cell
`K : Fin N` for `cellTaylorPoly1D N k g` (`main.tex:426–436`). -/
def taylorCellMaxJump1D (N k : ℕ) (g : ℝ → ℝ) (K : Fin N) : ℝ :=
  max (taylorPeriodicJump1D N k g ⟨(K.1 + N - 1) % N, Nat.mod_lt _ K.pos⟩)
    (taylorPeriodicJump1D N k g K)
theorem taylorCellMaxJump1D_def (N k : ℕ) (g : ℝ → ℝ) (K : Fin N) :
    taylorCellMaxJump1D N k g K =
      max (taylorPeriodicJump1D N k g ⟨(K.1 + N - 1) % N, Nat.mod_lt _ K.pos⟩)
        (taylorPeriodicJump1D N k g K) := rfl
theorem taylorCellMaxJump1D_nonneg (N k : ℕ) (g : ℝ → ℝ) (K : Fin N) :
    0 ≤ taylorCellMaxJump1D N k g K :=
  (taylorPeriodicJump1D_nonneg N k g _).trans (le_max_left _ _)
/-- Sharp `O((1 / N)^{k+1})` periodic interface jump bound (`main.tex:429–436`): for `1 ≤ N` and
`1`-periodic `g ∈ C^{k+1}(ℝ)` (`g 1 = g 0`), the polynomial trace jump across every periodic
interface `j : Fin N` is bounded by `M / (k + 1)! * (1 / N)^{k+1}`. -/
theorem cellTaylorPoly1D_periodic_jump_bound {N k : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiff ℝ (k + 1) g) (hper : g 1 = g 0) (hM_nonneg : 0 ≤ M)
    (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) g ξ| ≤ M) (j : Fin N) :
    |cellTaylorPoly1D N k g ⟨(j.1 + 1) % N, Nat.mod_lt _ j.pos⟩
        (uniformIntervalNode N ((j.1 + 1) % N)) -
      cellTaylorPoly1D N k g j (uniformIntervalNode N (j.1 + 1))| ≤
      M / ((k + 1).factorial : ℝ) * (1 / (N : ℝ)) ^ (k + 1) := by
  let jNext : Fin N := ⟨(j.1 + 1) % N, Nat.mod_lt _ j.pos⟩
  have hleft : cellTaylorPoly1D N k g jNext (uniformIntervalNode N ((j.1 + 1) % N)) =
      g (uniformIntervalNode N (j.1 + 1)) := by
    have hself := cellTaylorPoly1D_self N k g jNext; dsimp only [jNext] at hself; rw [hself]
    by_cases hlt : j.1 + 1 < N
    · rw [Nat.mod_eq_of_lt hlt]
    · have hjlt := j.2; have heq : j.1 + 1 = N := by omega
      have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      rw [heq, Nat.mod_self, uniformIntervalNode_def, uniformIntervalNode_def, Nat.cast_zero,
        zero_div, div_self hNne, hper]
  rw [show (⟨(j.1 + 1) % N, Nat.mod_lt _ j.pos⟩ : Fin N) = jNext from rfl, hleft, abs_sub_comm]
  have hb_mem : uniformIntervalNode N (j.1 + 1) ∈
      Set.Icc (uniformIntervalNode N j.1) (uniformIntervalNode N (j.1 + 1)) :=
    ⟨by rw [uniformIntervalNode_def, uniformIntervalNode_def]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.1) (Nat.cast_nonneg N),
      le_rfl⟩
  exact cellTaylorPoly1D_approx_bound hN hg hM_nonneg hM j hb_mem
theorem taylorCellMaxJump1D_le {N k : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {M : ℝ}
    (hg : ContDiff ℝ (k + 1) g) (hper : g 1 = g 0) (hM_nonneg : 0 ≤ M)
    (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) g ξ| ≤ M) (K : Fin N) :
    taylorCellMaxJump1D N k g K ≤ M / ((k + 1).factorial : ℝ) * (1 / (N : ℝ)) ^ (k + 1) := by
  rw [taylorCellMaxJump1D_def, taylorPeriodicJump1D_def, taylorPeriodicJump1D_def]
  exact max_le (cellTaylorPoly1D_periodic_jump_bound hN hg hper hM_nonneg hM _)
    (cellTaylorPoly1D_periodic_jump_bound hN hg hper hM_nonneg hM K)
end TaylorConvergenceAndJumps

/-! ### Global 3-Step Smoothed Neural Viscosity `O(h^{k+1})` Rate and Test Case 1 Verification -/

section SmoothedNeuralViscosityRate
/-- 3-step smoothed 1D neural viscosity field obtained by rescaling cell network outputs `nnOut`
with `localWaveSpeed` and `effectiveMeshScale (taylorCellMaxJump1D N k g K) (1 / N)`, averaging at
mesh vertices via `vertexVisc1D`, and interpolating via `piecewiseLinear1D` (`main.tex:402–438`). -/
def smoothedNeuralVisc1D (N k : ℕ) (g : ℝ → ℝ) (nnOut localWaveSpeed : Fin N → ℝ) (x : ℝ) : ℝ :=
  piecewiseLinear1D N (vertexVisc1D fun K ↦
    neuralCellViscosity (nnOut K) (localWaveSpeed K) (taylorCellMaxJump1D N k g K) (1 / (N : ℝ))) x
theorem smoothedNeuralVisc1D_def (N k : ℕ) (g : ℝ → ℝ)
    (nnOut localWaveSpeed : Fin N → ℝ) (x : ℝ) :
    smoothedNeuralVisc1D N k g nnOut localWaveSpeed x = piecewiseLinear1D N
      (vertexVisc1D fun K ↦ neuralCellViscosity (nnOut K) (localWaveSpeed K)
        (taylorCellMaxJump1D N k g K) (1 / (N : ℝ))) x := rfl
private lemma smoothedNeuralVisc1D_smooth_rate_aux {N k : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    {M ΛMax : ℝ} (hg : ContDiff ℝ (k + 1) g) (hper : g 1 = g 0) (hM_nonneg : 0 ≤ M)
    (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) g ξ| ≤ M)
    (nnOut localWaveSpeed : Fin N → ℝ) (hy_nonneg : ∀ K, 0 ≤ nnOut K)
    (hΛ_nonneg : ∀ K, 0 ≤ localWaveSpeed K) (hΛ_le : ∀ K, localWaveSpeed K ≤ ΛMax) :
    Continuous (smoothedNeuralVisc1D N k g nnOut localWaveSpeed) ∧
      (∀ x : ℝ, 0 ≤ smoothedNeuralVisc1D N k g nnOut localWaveSpeed x) ∧
      ∀ x : ℝ, smoothedNeuralVisc1D N k g nnOut localWaveSpeed x ≤
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ nnOut *
          ΛMax * (M / ((k + 1).factorial : ℝ)) * (1 / (N : ℝ)) ^ (k + 1) := by
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let μCell : Fin N → ℝ := fun K ↦
    neuralCellViscosity (nnOut K) (localWaveSpeed K) (taylorCellMaxJump1D N k g K) (1 / (N : ℝ))
  have hh : 0 ≤ 1 / (N : ℝ) := by positivity
  have hμ_nn : ∀ K : Fin N, 0 ≤ μCell K := fun K ↦
    neuralCellViscosity_nonneg (hy_nonneg K) (hΛ_nonneg K) (taylorCellMaxJump1D_nonneg N k g K) hh
  have hvert_nn : ∀ i : Fin (N + 1), 0 ≤ vertexVisc1D μCell i := fun i ↦
    vertexPatchAvg_nonneg (vertexPatch1D i) fun K _ ↦ hμ_nn K
  have hvert_le : ∀ i : Fin (N + 1), vertexVisc1D μCell i ≤ Finset.univ.sup' hne μCell := fun i ↦
    let hp := vertexPatch1D_nonempty hN i
    (vertexPatchAvg_le_sup' hp μCell).trans
      (Finset.sup'_le hp μCell fun K _ ↦ Finset.le_sup' μCell (Finset.mem_univ K))
  have hfun : smoothedNeuralVisc1D N k g nnOut localWaveSpeed =
      piecewiseLinear1D N (vertexVisc1D μCell) := rfl
  rw [hfun]
  refine ⟨continuous_piecewiseLinear1D N (vertexVisc1D μCell),
    piecewiseLinear1D_nonneg N hvert_nn, fun x ↦ ?_⟩
  refine ((piecewiseLinear1D_le_sup' N (vertexVisc1D μCell) x).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hvert_le i)).trans
    (Finset.sup'_le hne μCell fun K _ ↦ ?_)
  let Ymax := Finset.univ.sup' hne nnOut
  have hyK_le : nnOut K ≤ Ymax := Finset.le_sup' nnOut (Finset.mem_univ K)
  have hcell := (neuralCellViscosity_smooth_bound (C₀ := M / ((k + 1).factorial : ℝ)) (k := k)
    (hy_nonneg K) (hΛ_nonneg K) (taylorCellMaxJump1D_nonneg N k g K) hh
    (by simpa [mul_assoc] using taylorCellMaxJump1D_le hN hg hper hM_nonneg hM K)).2
  have hprod1 : nnOut K * localWaveSpeed K ≤ Ymax * ΛMax :=
    mul_le_mul hyK_le (hΛ_le K) (hΛ_nonneg K) ((hy_nonneg K).trans hyK_le)
  have hC_nn : 0 ≤ (M / ((k + 1).factorial : ℝ)) * (1 / (N : ℝ)) ^ (k + 1) := by positivity
  exact ((by simpa [μCell, mul_assoc] using hcell : μCell K ≤ (nnOut K * localWaveSpeed K) *
    ((M / ((k + 1).factorial : ℝ)) * (1 / (N : ℝ)) ^ (k + 1))).trans
    (mul_le_mul_of_nonneg_right hprod1 hC_nn)).trans_eq (by ring)
/-- Global `O((1 / N)^{k+1})` preservation for the 3-step smoothed neural viscosity operator
(`main.tex:429–437, 729–734`) with arbitrary `NeuralNetwork.ANN` softplus policy. -/
theorem onlineNeuralViscosity1D_smooth_rate {N k : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ} {M ΛMax : ℝ}
    (hg : ContDiff ℝ (k + 1) g) (hper : g 1 = g 0) (hM_nonneg : 0 ≤ M)
    (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) g ξ| ≤ M)
    (σ : ℝ → ℝ) (Φ : NeuralNetwork.ANN) (wOut : Fin Φ.outDim → ℝ) (bOut : ℝ)
    (feat : Fin N → Fin Φ.inDim → ℝ) (localWaveSpeed : Fin N → ℝ)
    (hΛ_nonneg : ∀ K, 0 ≤ localWaveSpeed K) (hΛ_le : ∀ K, localWaveSpeed K ≤ ΛMax) :
    Continuous (smoothedNeuralVisc1D N k g (fun K ↦ evalSoftplusFNN σ Φ wOut bOut (feat K))
        localWaveSpeed) ∧
      (∀ x : ℝ, 0 ≤ smoothedNeuralVisc1D N k g (fun K ↦ evalSoftplusFNN σ Φ wOut bOut (feat K))
        localWaveSpeed x) ∧
      ∀ x : ℝ, smoothedNeuralVisc1D N k g (fun K ↦ evalSoftplusFNN σ Φ wOut bOut (feat K))
          localWaveSpeed x ≤
        (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          fun K ↦ evalSoftplusFNN σ Φ wOut bOut (feat K)) *
          ΛMax * (M / ((k + 1).factorial : ℝ)) * (1 / (N : ℝ)) ^ (k + 1) :=
  smoothedNeuralVisc1D_smooth_rate_aux hN hg hper hM_nonneg hM
    (fun K ↦ evalSoftplusFNN σ Φ wOut bOut (feat K)) localWaveSpeed
    (fun K ↦ (evalSoftplusFNN_pos σ Φ wOut bOut (feat K)).le) hΛ_nonneg hΛ_le
/-- Parameterized 2-layer FNN (`paramSoftplusFNN`) `O((1 / N)^{k+1})` smoothed viscosity rate. -/
theorem onlineParamNeuralViscosity1D_smooth_rate {N k nIn width : ℕ} (hN : 1 ≤ N)
    {g : ℝ → ℝ} {M ΛMax : ℝ} (hg : ContDiff ℝ (k + 1) g) (hper : g 1 = g 0)
    (hM_nonneg : 0 ≤ M) (hM : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (k + 1) g ξ| ≤ M)
    (σ : ℝ → ℝ) (θ : Fin (width * nIn + width + width + 1) → ℝ)
    (feat : Fin N → Fin nIn → ℝ) (localWaveSpeed : Fin N → ℝ)
    (hΛ_nonneg : ∀ K, 0 ≤ localWaveSpeed K) (hΛ_le : ∀ K, localWaveSpeed K ≤ ΛMax) :
    Continuous (smoothedNeuralVisc1D N k g (fun K ↦ paramSoftplusFNN σ θ (feat K))
        localWaveSpeed) ∧
      (∀ x : ℝ, 0 ≤ smoothedNeuralVisc1D N k g (fun K ↦ paramSoftplusFNN σ θ (feat K))
        localWaveSpeed x) ∧
      ∀ x : ℝ, smoothedNeuralVisc1D N k g (fun K ↦ paramSoftplusFNN σ θ (feat K))
          localWaveSpeed x ≤
        (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun K ↦ paramSoftplusFNN σ θ (feat K)) *
          ΛMax * (M / ((k + 1).factorial : ℝ)) * (1 / (N : ℝ)) ^ (k + 1) :=
  smoothedNeuralVisc1D_smooth_rate_aux hN hg hper hM_nonneg hM
    (fun K ↦ paramSoftplusFNN σ θ (feat K)) localWaveSpeed
    (fun K ↦ (paramSoftplusFNN_pos σ θ (feat K)).le) hΛ_nonneg hΛ_le
/-- Exact 1D scalar spatial profile `ξ ↦ 1 / 2 + sin(2π(ξ - t))` of Test Case 1 (`main.tex:735`). -/
def testCase1Profile (t ξ : ℝ) : ℝ := 1 / 2 + Real.sin (2 * Real.pi * (ξ - t))
theorem testCase1Profile_def (t ξ : ℝ) :
    testCase1Profile t ξ = 1 / 2 + Real.sin (2 * Real.pi * (ξ - t)) := rfl
@[simp, grind =] theorem testCase1Profile_eq_exactSol (t ξ : ℝ) :
    testCase1Profile t ξ = testCase1ExactSol (pt1D ξ) t 0 := by
  simp only [testCase1Profile_def, testCase1ExactSol_apply, pt1D_apply_zero]
/-- Smoothness (`ContDiff ℝ ⊤`) of `testCase1Profile t`. -/
theorem contDiff_testCase1Profile (t : ℝ) : ContDiff ℝ ⊤ (testCase1Profile t) := by
  rw [funext (testCase1Profile_def t)]
  exact contDiff_const.add
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
/-- Spatial `1`-periodicity `testCase1Profile t 1 = testCase1Profile t 0` at every `t : ℝ`. -/
theorem testCase1Profile_periodic (t : ℝ) : testCase1Profile t 1 = testCase1Profile t 0 := by
  rw [testCase1Profile_def, testCase1Profile_def,
    show 2 * Real.pi * (1 - t) = 2 * Real.pi * (0 - t) + 2 * Real.pi by ring, Real.sin_add_two_pi]
/-- Sharp `(2π)^{k+1}` derivative bound for `testCase1Profile t` at every order `k + 1`. -/
theorem abs_iteratedDeriv_testCase1Profile_le (k : ℕ) (t ξ : ℝ) :
    |iteratedDeriv (k + 1) (testCase1Profile t) ξ| ≤ (2 * Real.pi) ^ (k + 1) := by
  have hfun : testCase1Profile t =
      fun z ↦ (1 / 2 : ℝ) + (fun w ↦ Real.sin (2 * Real.pi * w)) (z - t) := funext fun _ ↦ rfl
  rw [hfun, iteratedDeriv_const_add (Nat.succ_pos k) (1 / 2)]
  have hshift := congrFun (iteratedDeriv_comp_sub_const (k + 1)
    (fun w : ℝ ↦ Real.sin (2 * Real.pi * w)) t) ξ
  have hsin : ContDiff ℝ (k + 1) Real.sin := Real.contDiff_sin.of_le le_top
  have hscale := congrFun (iteratedDeriv_comp_const_mul (n := k + 1) hsin (2 * Real.pi)) (ξ - t)
  rw [hshift, hscale, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  exact (mul_le_mul_of_nonneg_left
    (Real.abs_iteratedDeriv_sin_le_one (k + 1) (2 * Real.pi * (ξ - t)))
    (by positivity)).trans_eq (mul_one _)
/-- Explicit `O((1 / N)^{k+1})` `L^2((0, 1))` broken-polynomial convergence on Test Case 1. -/
theorem testCase1_brokenTaylor_l2_bound {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (t : ℝ) :
    brokenTaylorInterp1D N k (testCase1Profile t) ∈
        brokenPolySubmodule (uniformIntervalCells N) k ∧
      Real.sqrt (∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
          (brokenTaylorInterp1D N k (testCase1Profile t) x - testCase1ExactSol x t 0) ^ 2) ≤
        (2 * Real.pi) ^ (k + 1) / ((k + 1).factorial : ℝ) * (1 / (N : ℝ)) ^ (k + 1) := by
  refine ⟨brokenTaylorInterp1D_mem_brokenPolySubmodule N k (testCase1Profile t), ?_⟩
  have hbound := brokenTaylorInterp1D_l2_bound hN
    ((contDiff_testCase1Profile t).of_le le_top) (by positivity : 0 ≤ (2 * Real.pi) ^ (k + 1))
    (fun ξ _ ↦ abs_iteratedDeriv_testCase1Profile_le k t ξ)
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (brokenTaylorInterp1D N k (testCase1Profile t) x - testCase1ExactSol x t 0) ^ 2) =
      fun x ↦ (brokenTaylorInterp1D N k (testCase1Profile t) x - testCase1Profile t (x 0)) ^ 2 :=
    funext fun x ↦ by simp only [testCase1Profile_def, testCase1ExactSol_apply]
  rwa [heq]
/-- Explicit `O((1 / N)^{k+1})` 3-step smoothed neural viscosity bound on Test Case 1. -/
theorem testCase1_onlineNeuralViscosity1D_smooth_rate {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (t : ℝ)
    (σ : ℝ → ℝ) (Φ : NeuralNetwork.ANN) (wOut : Fin Φ.outDim → ℝ) (bOut : ℝ)
    (feat : Fin N → Fin Φ.inDim → ℝ) :
    Continuous (smoothedNeuralVisc1D N k (testCase1Profile t)
        (fun K ↦ evalSoftplusFNN σ Φ wOut bOut (feat K)) (fun _ ↦ 1)) ∧
      (∀ x : ℝ, 0 ≤ smoothedNeuralVisc1D N k (testCase1Profile t)
        (fun K ↦ evalSoftplusFNN σ Φ wOut bOut (feat K)) (fun _ ↦ 1) x) ∧
      ∀ x : ℝ, smoothedNeuralVisc1D N k (testCase1Profile t)
          (fun K ↦ evalSoftplusFNN σ Φ wOut bOut (feat K)) (fun _ ↦ 1) x ≤
        (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          fun K ↦ evalSoftplusFNN σ Φ wOut bOut (feat K)) *
          ((2 * Real.pi) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (1 / (N : ℝ)) ^ (k + 1) := by
  obtain ⟨hcont, hnn, hle⟩ := onlineNeuralViscosity1D_smooth_rate hN
    ((contDiff_testCase1Profile t).of_le le_top) (testCase1Profile_periodic t)
    (by positivity : 0 ≤ (2 * Real.pi) ^ (k + 1))
    (fun ξ _ ↦ abs_iteratedDeriv_testCase1Profile_le k t ξ)
    σ Φ wOut bOut feat (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  exact ⟨hcont, hnn, fun x ↦ (hle x).trans_eq (by ring)⟩
end SmoothedNeuralViscosityRate

/-! ### Part 2: Concrete Multi-Cell (`N = 4`, `8`-DOF, `19`-Feature, `85`-Param) Synthesis -/

section ConcreteSynthesis
/-- Combined upwind Rusanov convective plus symmetric interior-penalty diffusive flux across
periodic interface `j : Fin 4` for the 4-cell `8`-DOF DG discretization of 1D linear advection. -/
def concreteAdvectionFlux4 (U : Fin 8 → ℝ) (μFace : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  let jN : Fin 4 := ⟨(j.1 + 1) % 4, Nat.mod_lt _ j.pos⟩
  (U ⟨2 * j.1, by have := j.2; omega⟩ + U ⟨2 * j.1 + 1, by have := j.2; omega⟩) -
    μFace j * (4 * (U ⟨2 * jN.1 + 1, by have := jN.2; omega⟩ +
        U ⟨2 * j.1 + 1, by have := j.2; omega⟩) +
      4 * ((U ⟨2 * jN.1, by have := jN.2; omega⟩ - U ⟨2 * jN.1 + 1, by have := jN.2; omega⟩) -
        (U ⟨2 * j.1, by have := j.2; omega⟩ + U ⟨2 * j.1 + 1, by have := j.2; omega⟩)))
theorem concreteAdvectionFlux4_def (U : Fin 8 → ℝ) (μFace : Fin 4 → ℝ) (j : Fin 4) :
    concreteAdvectionFlux4 U μFace j = let jN : Fin 4 := ⟨(j.1 + 1) % 4, Nat.mod_lt _ j.pos⟩
      (U ⟨2 * j.1, by have := j.2; omega⟩ + U ⟨2 * j.1 + 1, by have := j.2; omega⟩) -
        μFace j * (4 * (U ⟨2 * jN.1 + 1, by have := jN.2; omega⟩ +
            U ⟨2 * j.1 + 1, by have := j.2; omega⟩) +
          4 * ((U ⟨2 * jN.1, by have := jN.2; omega⟩ - U ⟨2 * jN.1 + 1, by have := jN.2; omega⟩) -
            (U ⟨2 * j.1, by have := j.2; omega⟩ + U ⟨2 * j.1 + 1, by have := j.2; omega⟩))) := rfl
/-- Exact `M_4⁻¹`-scaled `8`-DOF periodic Rusanov + SIPG semi-discrete DG right-hand side for unit
1D linear advection on `uniformIntervalCells 4`, inverting `diag(1/4, 1/12, ..., 1/4, 1/12)`. -/
def concreteAdvectionDGRHS4 (U : Fin 8 → ℝ) (μFace : Fin 4 → ℝ) (i : Fin 8) : ℝ :=
  let j : Fin 4 := ⟨i.1 / 2, by have := i.2; omega⟩
  let jP : Fin 4 := ⟨(j.1 + 3) % 4, Nat.mod_lt _ j.pos⟩
  if i.1 % 2 = 0 then -4 * (concreteAdvectionFlux4 U μFace j - concreteAdvectionFlux4 U μFace jP)
  else 12 * (2 * U ⟨2 * j.1, by have := j.2; omega⟩ -
    (concreteAdvectionFlux4 U μFace j + concreteAdvectionFlux4 U μFace jP) -
    8 * μFace j * (2 / 3) * U ⟨2 * j.1 + 1, by have := j.2; omega⟩)
theorem concreteAdvectionDGRHS4_def (U : Fin 8 → ℝ) (μFace : Fin 4 → ℝ) (i : Fin 8) :
    concreteAdvectionDGRHS4 U μFace i = let j : Fin 4 := ⟨i.1 / 2, by have := i.2; omega⟩
      let jP : Fin 4 := ⟨(j.1 + 3) % 4, Nat.mod_lt _ j.pos⟩
      if i.1 % 2 = 0 then
        -4 * (concreteAdvectionFlux4 U μFace j - concreteAdvectionFlux4 U μFace jP)
      else 12 * (2 * U ⟨2 * j.1, by have := j.2; omega⟩ -
        (concreteAdvectionFlux4 U μFace j + concreteAdvectionFlux4 U μFace jP) -
        8 * μFace j * (2 / 3) * U ⟨2 * j.1 + 1, by have := j.2; omega⟩) := rfl
/-- Joint `C^∞` smoothness of `(U, μFace) ↦ concreteAdvectionDGRHS4 U μFace`. -/
theorem contDiff_concreteAdvectionDGRHS4 :
    ContDiff ℝ ⊤ (fun p : (Fin 8 → ℝ) × (Fin 4 → ℝ) ↦ concreteAdvectionDGRHS4 p.1 p.2) := by
  have hU : ∀ k : Fin 8, ContDiff ℝ ⊤ (fun p : (Fin 8 → ℝ) × (Fin 4 → ℝ) ↦ p.1 k) :=
    fun k ↦ (contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) k).comp contDiff_fst
  have hμ : ∀ l : Fin 4, ContDiff ℝ ⊤ (fun p : (Fin 8 → ℝ) × (Fin 4 → ℝ) ↦ p.2 l) :=
    fun l ↦ (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) l).comp contDiff_snd
  have hflux : ∀ j : Fin 4,
      ContDiff ℝ ⊤ (fun p : (Fin 8 → ℝ) × (Fin 4 → ℝ) ↦ concreteAdvectionFlux4 p.1 p.2 j) :=
    fun j ↦ by dsimp only [concreteAdvectionFlux4]; fun_prop
  rw [contDiff_pi]; intro i; dsimp only [concreteAdvectionDGRHS4]; split_ifs <;> fun_prop
/-- Discrete total-mass linear functional `∑_{j=0}^3 (1 / 4) U_{2 j}` on `Fin 8 → ℝ`. -/
def discreteMass4 : (Fin 8 → ℝ) →ₗ[ℝ] ℝ where
  toFun U := ∑ j : Fin 4, (1 / 4 : ℝ) * U ⟨2 * j.1, by have := j.2; omega⟩
  map_add' U V := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c U := by simp [Finset.mul_sum, mul_left_comm]
theorem discreteMass4_def (U : Fin 8 → ℝ) :
    discreteMass4 U = ∑ j : Fin 4, (1 / 4 : ℝ) * U ⟨2 * j.1, by have := j.2; omega⟩ := rfl
@[simp, grind =] theorem discreteMass4_apply (U : Fin 8 → ℝ) :
    discreteMass4 U = ∑ j : Fin 4, (1 / 4 : ℝ) * U ⟨2 * j.1, by have := j.2; omega⟩ := rfl
private lemma localLegendre4_self_mul_cellMean (i : Fin (2 * 4))
    (x : EuclideanSpace ℝ (Fin 1)) :
    localLegendreBasis1D 4 i x 0 =
      localLegendreBasis1D 4 ⟨2 * (i.1 / 2), by have := i.2; omega⟩ x 0 *
        localLegendreBasis1D 4 i x 0 := by
  rw [localLegendreBasis1D_def, localLegendreBasis1D_def]; dsimp only
  rw [localLegendreMode1D_def, localLegendreMode1D_def]
  fin_cases i <;> dsimp <;> split_ifs <;> ring
private lemma integrableOn_localLegendre4 (i : Fin (2 * 4)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ localLegendreBasis1D 4 i x 0)
      {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} volume := by
  have hi := i.2; let j : Fin 4 := ⟨i.1 / 2, by omega⟩
  let g1 : ℝ → ℝ := fun ξ ↦
    (Set.Ioo (uniformIntervalNode 4 j.1) (uniformIntervalNode 4 (j.1 + 1))).indicator
      (fun s ↦ if i.1 % 2 = 0 then (1 : ℝ) else 8 * s - (2 * (j.1 : ℝ) + 1)) ξ
  have hg1_meas : Measurable g1 := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    by_cases hm : i.1 % 2 = 0 <;> simp only [hm, ↓reduceIte] <;> fun_prop
  have hconst : IntegrableOn (fun _ : ℝ ↦ (10 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [integrableOn_const_iff]; right; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hg1_int : IntegrableOn g1 (Set.Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' hconst hg1_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ; dsimp only [g1]
    by_cases hmem : ξ ∈ Set.Ioo (uniformIntervalNode 4 j.1) (uniformIntervalNode 4 (j.1 + 1))
    · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs]
      have hj_le : (j.1 : ℝ) ≤ 3 := by exact_mod_cast (by have := j.2; omega : j.1 ≤ 3)
      have hj_nn : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg j.1
      split_ifs <;> [norm_num; exact abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩]
    · simp [Set.indicator_of_notMem hmem]
  refine (integrableOn_Ω1_of_Ioo hg1_int).congr_fun (fun x _ ↦ ?_)
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ 0).measurable)
  rw [localLegendreBasis1D_def]; dsimp only [g1, j]; rw [localLegendreMode1D_def]
  by_cases hc : uniformIntervalNode 4 (i.1 / 2) < x 0 ∧ x 0 < uniformIntervalNode 4 (i.1 / 2 + 1)
  · have hmem : x 0 ∈ Set.Ioo (uniformIntervalNode 4 (i.1 / 2))
        (uniformIntervalNode 4 (i.1 / 2 + 1)) := hc
    rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ (h hc).elim]; split_ifs <;> ring
  · have hnot : x 0 ∉ Set.Ioo (uniformIntervalNode 4 (i.1 / 2))
        (uniformIntervalNode 4 (i.1 / 2 + 1)) := hc
    rw [Set.indicator_of_notMem hnot, ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
/-- Exact agreement between `discreteMass4 U` and the Lebesgue integral of the `P^1` broken
Legendre expansion `basisExpansion (localLegendreBasis1D 4 _) U` on `(0, 1)`. -/
theorem discreteMass4_eq_integral_basisExpansion (U : Fin 8 → ℝ) :
    discreteMass4 U = ∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
      basisExpansion (localLegendreBasis1D 4) U x 0 := by
  have hbasis_int : ∀ i : Fin (2 * 4),
      (∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
        localLegendreBasis1D 4 i x 0) =
        if i.1 % 2 = 0 then (1 / 4 : ℝ) else 0 := fun i ↦ by
    let i₀ : Fin (2 * 4) := ⟨2 * (i.1 / 2), by have := i.2; omega⟩
    have hmass := dgMassMatrix_localLegendreBasis1D_apply (N := 4) (by omega) i₀ i
    rw [dgMassMatrix_apply] at hmass; simp_rw [Fin.sum_univ_one] at hmass
    have hpt : (fun x ↦ localLegendreBasis1D 4 i x 0) =
        fun x ↦ localLegendreBasis1D 4 i₀ x 0 *
          localLegendreBasis1D 4 i x 0 :=
      funext fun x ↦ localLegendre4_self_mul_cellMean i x
    rw [hpt, hmass]
    by_cases hm : i.1 % 2 = 0
    · have heq : i₀ = i := Fin.ext (by dsimp [i₀]; omega)
      simp [heq, hm]
    · have hne : i₀ ≠ i := fun h ↦ hm (by have hv := congrArg Fin.val h; dsimp [i₀] at hv; omega)
      simp [hm, hne]
  have hexp : (fun x ↦ basisExpansion (localLegendreBasis1D 4) U x 0) =
      fun x ↦ ∑ i : Fin (2 * 4), U i * localLegendreBasis1D 4 i x 0 :=
    funext fun x ↦ basisExpansion_apply (localLegendreBasis1D 4) U x 0
  rw [hexp, integral_finsetSum Finset.univ
    (fun i _ ↦ (integrableOn_localLegendre4 i).const_mul (U i))]
  have hterm : ∀ i : Fin (2 * 4),
      (∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
        U i * localLegendreBasis1D 4 i x 0) =
        U i * (if i.1 % 2 = 0 then (1 / 4 : ℝ) else 0) := fun i ↦ by
    rw [integral_const_mul, hbasis_int i]
  simp_rw [hterm]; rw [discreteMass4_apply, Fin.sum_univ_four, Fin.sum_univ_eight]; norm_num; ring
/-- Exact semi-discrete mass conservation: `discreteMass4 (concreteAdvectionDGRHS4 U μFace) = 0`. -/
@[grind =] theorem discreteMass4_concreteAdvectionDGRHS4 (U : Fin 8 → ℝ)
    (μFace : Fin 4 → ℝ) : discreteMass4 (concreteAdvectionDGRHS4 U μFace) = 0 := by
  rw [discreteMass4_apply, Fin.sum_univ_four]; simp only [concreteAdvectionDGRHS4_def]
  norm_num; ring
/-- Smooth `19`-dimensional (`neuralInputDim 1 2 = 19`) local feature extractor on cell `j : Fin 4`
encoding cell state, neighbor gradients, preview, flux, periodic jumps, and degree `k = 1`. -/
def concreteCellFeatures4 (U : Fin 8 → ℝ) (j : Fin 4) : Fin 19 → ℝ :=
  let jP : Fin 4 := ⟨(j.1 + 3) % 4, Nat.mod_lt _ j.pos⟩
  let jN : Fin 4 := ⟨(j.1 + 1) % 4, Nat.mod_lt _ j.pos⟩
  let m := U ⟨2 * j.1, by have := j.2; omega⟩; let s := U ⟨2 * j.1 + 1, by have := j.2; omega⟩
  let mP := U ⟨2 * jP.1, by have := jP.2; omega⟩; let sP := U ⟨2 * jP.1 + 1, by have := jP.2; omega⟩
  let mN := U ⟨2 * jN.1, by have := jN.2; omega⟩; let sN := U ⟨2 * jN.1 + 1, by have := jN.2; omega⟩
  ![m, s ^ 2, m - s, m + s, 8 * s, (8 * s) ^ 2, 8 * sP, 8 * sN, m - 2 * s, mP, mN, sP - sN,
    m, s, m - s, m + s, (m - s) - (mP + sP), (mN - sN) - (m + s), 1]
theorem concreteCellFeatures4_def (U : Fin 8 → ℝ) (j : Fin 4) :
    concreteCellFeatures4 U j = let jP : Fin 4 := ⟨(j.1 + 3) % 4, Nat.mod_lt _ j.pos⟩
      let jN : Fin 4 := ⟨(j.1 + 1) % 4, Nat.mod_lt _ j.pos⟩
      let m := U ⟨2 * j.1, by have := j.2; omega⟩; let s := U ⟨2 * j.1 + 1, by have := j.2; omega⟩
      let mP := U ⟨2 * jP.1, by have := jP.2; omega⟩
      let sP := U ⟨2 * jP.1 + 1, by have := jP.2; omega⟩
      let mN := U ⟨2 * jN.1, by have := jN.2; omega⟩
      let sN := U ⟨2 * jN.1 + 1, by have := jN.2; omega⟩
      ![m, s ^ 2, m - s, m + s, 8 * s, (8 * s) ^ 2, 8 * sP, 8 * sN, m - 2 * s, mP, mN, sP - sN,
        m, s, m - s, m + s, (m - s) - (mP + sP), (mN - sN) - (m + s), 1] := rfl
/-- Smoothness (`ContDiff ℝ ⊤`) of `U ↦ concreteCellFeatures4 U j` for every cell `j : Fin 4`. -/
theorem contDiff_concreteCellFeatures4 (j : Fin 4) :
    ContDiff ℝ ⊤ (fun U : Fin 8 → ℝ ↦ concreteCellFeatures4 U j) := by
  have hU : ∀ k : Fin 8, ContDiff ℝ ⊤ (fun U : Fin 8 → ℝ ↦ U k) :=
    fun k ↦ contDiff_apply ℝ (fun _ : Fin 8 ↦ ℝ) k
  rw [contDiff_pi]; intro idx; fin_cases idx <;> dsimp [concreteCellFeatures4] <;> fun_prop
/-- Concrete `19`-input, width-`4` (`85`-parameter) `gelu`-activated softplus neural viscosity
policy `concreteViscPolicy4 : (Fin 8 → ℝ) → (Fin 85 → ℝ) → (Fin 4 → ℝ)` scaled by `1 / 4`. -/
def concreteViscPolicy4 (U : Fin 8 → ℝ) (θ : Fin 85 → ℝ) (j : Fin 4) : ℝ :=
  (1 / 4 : ℝ) * paramSoftplusFNN (nIn := 19) (width := 4) gelu θ (concreteCellFeatures4 U j)
theorem concreteViscPolicy4_def (U : Fin 8 → ℝ) (θ : Fin 85 → ℝ) (j : Fin 4) :
    concreteViscPolicy4 U θ j = (1 / 4 : ℝ) *
      paramSoftplusFNN (nIn := 19) (width := 4) gelu θ (concreteCellFeatures4 U j) := rfl
/-- Strict positivity of `concreteViscPolicy4 U θ j` for all `U`, `θ`, and `j`. -/
theorem concreteViscPolicy4_pos (U : Fin 8 → ℝ) (θ : Fin 85 → ℝ) (j : Fin 4) :
    0 < concreteViscPolicy4 U θ j :=
  mul_pos (by norm_num)
    (paramSoftplusFNN_pos (nIn := 19) (width := 4) gelu θ (concreteCellFeatures4 U j))
/-- Joint `C^∞` smoothness of `(U, θ) ↦ concreteViscPolicy4 U θ`. -/
theorem contDiff_concreteViscPolicy4 :
    ContDiff ℝ ⊤ (fun p : (Fin 8 → ℝ) × (Fin 85 → ℝ) ↦ concreteViscPolicy4 p.1 p.2) := by
  rw [contDiff_pi]; intro j
  have hfnn := contDiff_uncurry_paramSoftplusFNN (nIn := 19) (width := 4) contDiff_gelu
  exact contDiff_const.mul (hfnn.comp (contDiff_snd.prodMk
    ((contDiff_concreteCellFeatures4 j).comp contDiff_fst)))
/-- Concrete 3-stage, 3rd-order Strong Stability Preserving Runge–Kutta (`SSPRK3`) solver step for
`concreteAdvectionDGRHS4` (`main.tex:250, 454`). -/
def concreteSSPRK3Step4 (dt : ℝ) (U : Fin 8 → ℝ) (μFace : Fin 4 → ℝ) : Fin 8 → ℝ :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (fun V ↦ concreteAdvectionDGRHS4 V μFace) dt U 3
theorem concreteSSPRK3Step4_def (dt : ℝ) (U : Fin 8 → ℝ) (μFace : Fin 4 → ℝ) :
    concreteSSPRK3Step4 dt U μFace = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (fun V ↦ concreteAdvectionDGRHS4 V μFace) dt U 3 := rfl
/-- Exact single-step mass conservation of `concreteSSPRK3Step4`. -/
@[grind =] theorem discreteMass4_concreteSSPRK3Step4 (dt : ℝ) (U : Fin 8 → ℝ)
    (μFace : Fin 4 → ℝ) : discreteMass4 (concreteSSPRK3Step4 dt U μFace) = discreteMass4 U :=
  (shuOsherStages_rk3_preserves_linearInvariant discreteMass4
    (fun V ↦ discreteMass4_concreteAdvectionDGRHS4 V μFace) dt U).2
private lemma contDiff_shuOsherStages_param (α β : ℕ → ℕ → ℝ) (dt : ℝ) :
    ∀ s : ℕ, ContDiff ℝ ⊤ (fun p : (Fin 8 → ℝ) × (Fin 4 → ℝ) ↦
      shuOsherStages α β (fun V ↦ concreteAdvectionDGRHS4 V p.2) dt p.1 s)
  | 0 => by simp_rw [shuOsherStages_zero]; exact contDiff_fst
  | s + 1 => by
      simp_rw [shuOsherStages_succ]; refine ContDiff.sum fun k _ ↦ ?_
      have ih := contDiff_shuOsherStages_param α β dt k
      exact (ih.const_smul (α (s + 1) k)).add ((contDiff_concreteAdvectionDGRHS4.comp
        (ih.prodMk contDiff_snd)).const_smul (dt * β (s + 1) k))
/-- Joint `C^∞` smoothness of `(U, μFace) ↦ concreteSSPRK3Step4 dt U μFace` for every `dt : ℝ`. -/
theorem contDiff_concreteSSPRK3Step4 (dt : ℝ) :
    ContDiff ℝ ⊤ (fun p : (Fin 8 → ℝ) × (Fin 4 → ℝ) ↦ concreteSSPRK3Step4 dt p.1 p.2) :=
  contDiff_shuOsherStages_param shuOsherRK3Alpha shuOsherRK3Beta dt 3
/-- Exact multi-step closed-loop mass conservation for `policyRollout` of `concreteSSPRK3Step4`
coupled with `concreteViscPolicy4` and equality with the `(0, 1)` Lebesgue integral. -/
theorem discreteMass4_policyRollout_concrete4 (dt : ℝ) (U₀ : Fin 8 → ℝ) (θ : Fin 85 → ℝ) (n : ℕ) :
    discreteMass4 (policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4 U₀ θ n) =
        discreteMass4 U₀ ∧
      (∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
          basisExpansion (localLegendreBasis1D 4)
            (policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4 U₀ θ n) x 0) =
        ∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
          basisExpansion (localLegendreBasis1D 4) U₀ x 0 := by
  have hmass : discreteMass4 (policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4 U₀ θ n) =
      discreteMass4 U₀ := by
    induction n with
    | zero => rw [policyRollout_zero]
    | succ _ ih => rw [policyRollout_succ, discreteMass4_concreteSSPRK3Step4, ih]
  exact ⟨hmass, by rw [← discreteMass4_eq_integral_basisExpansion,
    ← discreteMass4_eq_integral_basisExpansion, hmass]⟩
/-- End-to-end `C^∞` smoothness (`ContDiff ℝ ⊤`) of `θ ↦ policyRollout ... θ n` on `Fin 85 → ℝ`. -/
theorem contDiff_policyRollout_concrete4 (dt : ℝ) (U₀ : Fin 8 → ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (fun θ : Fin 85 → ℝ ↦
      policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4 U₀ θ n) :=
  contDiff_policyRollout (contDiff_concreteSSPRK3Step4 dt) contDiff_concreteViscPolicy4 U₀ n
/-- Fréchet differentiability of `θ ↦ policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4`
with respect to all `85` neural-network weights at every horizon `n : ℕ` (`main.tex:454–459`). -/
theorem differentiable_policyRollout_concrete4 (dt : ℝ) (U₀ : Fin 8 → ℝ) (n : ℕ) :
    Differentiable ℝ (fun θ : Fin 85 → ℝ ↦
      policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4 U₀ θ n) :=
  (contDiff_policyRollout_concrete4 dt U₀ n).differentiable (by decide)
/-- 4-cell periodic semi-discrete DG weak residual of `testCase1ExactSol` at time `t` against
broken polynomial test tuple `p : Fin 4 → Fin 1 → Polynomial ℝ` and stabilization `lam`. -/
def testCase1PeriodicWeakResidual4 (t : ℝ) (p : Fin 4 → Fin 1 → Polynomial ℝ)
    (lam : Fin 4 → ℝ) : ℝ :=
  let a : Fin 4 → ℝ := fun j ↦ uniformIntervalNode 4 j.1
  let b : Fin 4 → ℝ := fun j ↦ uniformIntervalNode 4 (j.1 + 1)
  let jN : Fin 4 → Fin 4 := fun j ↦ ⟨(j.1 + 1) % 4, Nat.mod_lt _ j.pos⟩
  (∑ j : Fin 4, ∫ ξ in a j..b j,
      deriv (fun s ↦ testCase1ExactSol (pt1D ξ) s 0) t * (p j 0).eval ξ) -
    ((∑ j : Fin 4, ∫ ξ in a j..b j,
        advection1DFlux 1 (testCase1ExactSol (pt1D ξ) t) 0 0 * (p j 0).derivative.eval ξ) -
      ∑ j : Fin 4, frobeniusInner (stabilizedFlux (advection1DFlux 1) (lam j)
          (testCase1ExactSol (pt1D (b j)) t) (testCase1ExactSol (pt1D (a (jN j))) t)
          (pt1D 1) (-pt1D 1))
        (vecOuterJump (fun r ↦ (p j r).eval (b j)) (fun r ↦ (p (jN j) r).eval (a (jN j)))
          (pt1D 1) (-pt1D 1)))
theorem testCase1PeriodicWeakResidual4_def (t : ℝ) (p : Fin 4 → Fin 1 → Polynomial ℝ)
    (lam : Fin 4 → ℝ) : testCase1PeriodicWeakResidual4 t p lam =
      let a : Fin 4 → ℝ := fun j ↦ uniformIntervalNode 4 j.1
      let b : Fin 4 → ℝ := fun j ↦ uniformIntervalNode 4 (j.1 + 1)
      let jN : Fin 4 → Fin 4 := fun j ↦ ⟨(j.1 + 1) % 4, Nat.mod_lt _ j.pos⟩
      (∑ j : Fin 4, ∫ ξ in a j..b j,
          deriv (fun s ↦ testCase1ExactSol (pt1D ξ) s 0) t * (p j 0).eval ξ) -
        ((∑ j : Fin 4, ∫ ξ in a j..b j,
            advection1DFlux 1 (testCase1ExactSol (pt1D ξ) t) 0 0 * (p j 0).derivative.eval ξ) -
          ∑ j : Fin 4, frobeniusInner (stabilizedFlux (advection1DFlux 1) (lam j)
              (testCase1ExactSol (pt1D (b j)) t) (testCase1ExactSol (pt1D (a (jN j))) t)
              (pt1D 1) (-pt1D 1))
            (vecOuterJump (fun r ↦ (p j r).eval (b j)) (fun r ↦ (p (jN j) r).eval (a (jN j)))
              (pt1D 1) (-pt1D 1))) := rfl
private lemma testCase1ExactSol_isStrongSol_univ :
    IsStrongConvectionDiffusionSol Set.univ (2 / 5) (fun _ ↦ 0) (advection1DFlux 1)
      testCase1Init testCase1ExactSol := by
  have hproj : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiable
  have hg : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦
      1 / 2 + Real.sin (2 * Real.pi * z 0)) :=
    (differentiable_const (1 / 2)).add
      (Real.differentiable_sin.comp (hproj.const_mul (2 * Real.pi)))
  have hsol := isStrongConvectionDiffusionSol_advectionFlux_travelingWave
    (fun _ : Fin 1 ↦ (1 : ℝ)) Set.univ (by norm_num : (0 : ℝ) < 2 / 5) hg
  have heq : (fun x t (_ : Fin 1) ↦
      1 / 2 + Real.sin (2 * Real.pi * (x - t • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) 0)) =
      testCase1ExactSol := by funext x t r; simp
  rwa [heq] at hsol
private lemma coordPartial_testCase1ExactSol (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (r : Fin 1) :
    coordPartial (fun z ↦ testCase1ExactSol z t r) 0 x =
      2 * Real.pi * Real.cos (2 * Real.pi * (x 0 - t)) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (x 0 + s - t)) (2 * Real.pi) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_add (x 0)).sub_const t).const_mul
      (2 * Real.pi)).congr_deriv (by ring)
  have hd : HasDerivAt (fun s : ℝ ↦ testCase1ExactSol (coordSlice x 0 s) t r)
      (2 * Real.pi * Real.cos (2 * Real.pi * (x 0 - t))) 0 :=
    ((hlin.sin.const_add (1 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [coordSlice_def])).congr_deriv (by simp; ring)
  exact coordPartial_eq_of_hasDerivAt hd
private lemma testCase1PeriodicWeakResidual4_eq_zero {t : ℝ} (ht : t ∈ Set.Ioc 0 (2 / 5))
    (p : Fin 4 → Fin 1 → Polynomial ℝ) (lam : Fin 4 → ℝ) :
    testCase1PeriodicWeakResidual4 t p lam = 0 := by
  have hper_du : ∀ s, HasSpatialPeriod (fun _ ↦ 1)
      (fun x ↦ spatialGradMatrix (fun z ↦ testCase1ExactSol z s) x) := fun s ↦ by
    rw [hasSpatialPeriod_iff]; intro x j; obtain rfl : j = 0 := Subsingleton.elim j 0
    ext r c; obtain rfl : c = 0 := Subsingleton.elim c 0
    rw [spatialGradMatrix_apply, spatialGradMatrix_apply, coordPartial_testCase1ExactSol,
      coordPartial_testCase1ExactSol]
    have hslice : coordSlice x 0 1 0 = x 0 + 1 := by simp [coordSlice_def]
    rw [hslice, show 2 * Real.pi * (x 0 + 1 - s) = 2 * Real.pi * (x 0 - s) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hu_cont : ∀ r : Fin 1,
      Continuous (fun ξ : ℝ ↦ coordPartial (fun z ↦ testCase1ExactSol z t r) 0 (pt1D ξ)) :=
    fun r ↦ by
      have hfn : (fun ξ : ℝ ↦ coordPartial (fun z ↦ testCase1ExactSol z t r) 0 (pt1D ξ)) =
          fun ξ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * (ξ - t)) :=
        funext fun ξ ↦ by rw [coordPartial_testCase1ExactSol, pt1D_apply_zero]
      rw [hfn]; fun_prop
  have hflux_cont : ∀ r : Fin 1, Continuous (fun ξ : ℝ ↦ coordPartial
      (fun z ↦ convectionDiffusionFlux (fun _ ↦ 0) (advection1DFlux 1) testCase1ExactSol z t r 0)
      0 (pt1D ξ)) := fun r ↦ by
    have hfn : (fun z ↦ convectionDiffusionFlux (fun _ ↦ 0) (advection1DFlux 1)
          testCase1ExactSol z t r 0) = fun z ↦ testCase1ExactSol z t r := funext fun z ↦ by
      obtain rfl : r = 0 := Subsingleton.elim r 0; simp
    simp_rw [hfn]; exact hu_cont r
  have hf_cont : ∀ r : Fin 1,
      Continuous (fun ξ : ℝ ↦ advection1DFlux 1 (testCase1ExactSol (pt1D ξ) t) r 0) := fun _ ↦ by
    simp only [advection1DFlux_apply, testCase1ExactSol_apply, pt1D_apply_zero, one_mul]; fun_prop
  have hcons := strong_sol_1d_periodic_weak_consistency (N := 4) (by omega)
    testCase1ExactSol_isStrongSol_univ testCase1ExactSol_periodic hper_du ht hu_cont hflux_cont
    hf_cont continuous_const p lam
  simpa [testCase1PeriodicWeakResidual4_def, Fin.sum_univ_one] using hcons

/-- **Joint End-to-End Neural-Viscosity Synthesis (`main.tex` Sections 2–5)**:
unconditional multi-cell synthesis on the concrete 1D `N = 4` (`h = 1 / 4`), degree `k = 1`,
`8`-DOF Legendre DG system coupled with the `19`-feature, `85`-parameter `gelu` + `softplus`
neural viscosity policy on Test Case 1, establishing simultaneously: (i) strong PDE satisfaction,
`1`-periodicity, and 4-cell periodic DG weak consistency; (ii) `brokenVecPolySubmodule` membership
and `PosDef` `8 × 8` mass matrix; (iii) `O((1 / N)^2)` `L^2((0, 1))` broken-Taylor error and
3-step smoothed neural viscosity bound; (iv) adaptive CFL positivity, Courant saturation, and exact
`SSPRK3` closed-loop mass conservation; and (v) `ContDiff ℝ ⊤` / `Differentiable ℝ` closed-loop
rollout, `pimlPaperTrajectoryLoss1` nonnegativity, AdamW admissibility/positivity, and
`checkpointEpochRollout` stability invariants. -/
theorem neuralViscosity_endToEnd_synthesis :
    (IsStrongConvectionDiffusionSol {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1}
        (2 / 5) (fun _ ↦ 0) (advection1DFlux 1) testCase1Init testCase1ExactSol ∧
      (∀ t : ℝ, HasSpatialPeriod (fun _ ↦ 1) (fun x ↦ testCase1ExactSol x t)) ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) (2 / 5), ∀ (p : Fin 4 → Fin 1 → Polynomial ℝ) (lam : Fin 4 → ℝ),
        testCase1PeriodicWeakResidual4 t p lam = 0) ∧
    ((∀ i : Fin 8, localLegendreBasis1D 4 i ∈
          brokenVecPolySubmodule (uniformIntervalCells 4) 1 1) ∧
      (dgMassMatrix {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} volume
        (localLegendreBasis1D 4)).PosDef) ∧
    (∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (θ : Fin 85 → ℝ) (feat : Fin N → Fin 19 → ℝ),
      brokenTaylorInterp1D N 1 (testCase1Profile t) ∈
          brokenPolySubmodule (uniformIntervalCells N) 1 ∧
        Real.sqrt (∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
            (brokenTaylorInterp1D N 1 (testCase1Profile t) x - testCase1ExactSol x t 0) ^ 2) ≤
          (2 * Real.pi) ^ 2 / 2 * (1 / (N : ℝ)) ^ 2 ∧
        Continuous (smoothedNeuralVisc1D N 1 (testCase1Profile t)
          (fun K ↦ paramSoftplusFNN (nIn := 19) (width := 4) gelu θ (feat K)) (fun _ ↦ 1)) ∧
        (∀ x : ℝ, 0 ≤ smoothedNeuralVisc1D N 1 (testCase1Profile t)
          (fun K ↦ paramSoftplusFNN (nIn := 19) (width := 4) gelu θ (feat K)) (fun _ ↦ 1) x) ∧
        ∀ x : ℝ, smoothedNeuralVisc1D N 1 (testCase1Profile t)
            (fun K ↦ paramSoftplusFNN (nIn := 19) (width := 4) gelu θ (feat K)) (fun _ ↦ 1) x ≤
          (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun K ↦
            paramSoftplusFNN (nIn := 19) (width := 4) gelu θ (feat K)) *
            ((2 * Real.pi) ^ 2 / 2) * (1 / (N : ℝ)) ^ 2) ∧
    (0 < cflTimeStep (1 / 20) 1 (1 / 4) 1 0 ∧
      courantNumber 1 (cflTimeStep (1 / 20) 1 (1 / 4) 1 0) (1 / 4) = 1 / 20 ∧
      ∀ (dt : ℝ) (U₀ : Fin 8 → ℝ) (θ : Fin 85 → ℝ) (n : ℕ),
        discreteMass4 (policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4 U₀ θ n) =
          discreteMass4 U₀ ∧
        discreteMass4 (policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4 U₀ θ n) =
          ∫ x in {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
            basisExpansion (localLegendreBasis1D 4) U₀ x 0) ∧
    ((∀ (dt : ℝ) (U₀ : Fin 8 → ℝ) (n : ℕ),
        ContDiff ℝ ⊤ (fun θ : Fin 85 → ℝ ↦
          policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4 U₀ θ n) ∧
        Differentiable ℝ (fun θ : Fin 85 → ℝ ↦
          policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4 U₀ θ n)) ∧
      (∀ (dt : ℝ) (U₀ : Fin 8 → ℝ) (θ : Fin 85 → ℝ) (Nsteps : ℕ)
          (uRefSeq gradSeq gradRefSeq : ℕ → Fin 8 → ℝ),
        0 ≤ pimlPaperTrajectoryLoss1 1 1 1 pimlDefaultStabEps (1 / 4) Nsteps
          (fun m ↦ ∑ j : Fin 4, (1 / 4 : ℝ) * concreteViscPolicy4
            (policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4 U₀ θ m) θ j)
          (policyRollout (concreteSSPRK3Step4 dt) concreteViscPolicy4 U₀ θ)
          uRefSeq gradSeq gradRefSeq) ∧
      (Optimization.adamDefaultParams.IsAdmissible ∧ 0 < adamWDefaultWeightDecay ∧
        ∀ (θ₀ g : Fin 85 → ℝ) (i : Fin 85),
          0 < Real.sqrt (Optimization.adamSecondMomentHat Optimization.adamDefaultParams
            (adamWStep Optimization.adamDefaultParams adamWDefaultWeightDecay
              (Optimization.AdamState.init θ₀) g) i) + Optimization.adamDefaultParams.eps) ∧
      ∀ (testLossSeq : ℕ → ℝ) (θ₀ : Fin 85 → ℝ) (e : ℕ),
        (checkpointEpochRollout defaultMaxLossThreshold testLossSeq
          (TrainingCheckpoint.init θ₀ (1 / 1000)) (e + 1)).bestLoss ≤
          (checkpointEpochRollout defaultMaxLossThreshold testLossSeq
            (TrainingCheckpoint.init θ₀ (1 / 1000)) e).bestLoss ∧
        ((checkpointEpochRollout defaultMaxLossThreshold testLossSeq
            (TrainingCheckpoint.init θ₀ (1 / 1000)) e).bestLoss ≠ ⊤ →
          (checkpointEpochRollout defaultMaxLossThreshold testLossSeq
            (TrainingCheckpoint.init θ₀ (1 / 1000)) e).bestLoss ≤
            (defaultMaxLossThreshold : WithTop ℝ)) ∧
        0 < (checkpointEpochRollout defaultMaxLossThreshold testLossSeq
          (TrainingCheckpoint.init θ₀ (1 / 1000)) e).learningRate) := by
  refine ⟨?_, dgMassMatrix_fourCells_posDef, ?_, ?_, ?_⟩
  · exact ⟨testCase1ExactSol_isStrongSol, testCase1ExactSol_periodic,
      fun _ ht p lam ↦ testCase1PeriodicWeakResidual4_eq_zero ht p lam⟩
  · intro N hN t θ feat
    obtain ⟨hmem, hl2⟩ := testCase1_brokenTaylor_l2_bound hN 1 t
    obtain ⟨hcont, hnn, hvisc⟩ := onlineParamNeuralViscosity1D_smooth_rate
      (nIn := 19) (width := 4) (k := 1) hN
      ((contDiff_testCase1Profile t).of_le le_top) (testCase1Profile_periodic t)
      (by positivity : 0 ≤ (2 * Real.pi) ^ 2)
      (fun ξ _ ↦ abs_iteratedDeriv_testCase1Profile_le 1 t ξ)
      gelu θ feat (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    have hfact2 : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num
    refine ⟨hmem, hl2.trans_eq (by rw [hfact2]), hcont, hnn, fun x ↦ ?_⟩
    exact (hvisc x).trans_eq (by rw [hfact2]; ring)
  · refine ⟨cflTimeStep_pos (by norm_num) (by norm_num) (by omega) zero_le_one le_rfl
        (Or.inl one_pos), ?_, fun dt U₀ θ n ↦ ?_⟩
    · simpa using courantNumber_cflTimeStep_eq_cfl_div_sq_of_zero_visc (1 / 20)
        (h := 1 / 4) (k := 1) (Λ := 1) (by norm_num) (by omega) one_pos
    · have hmass := (discreteMass4_policyRollout_concrete4 dt U₀ θ n).1
      exact ⟨hmass, hmass.trans (discreteMass4_eq_integral_basisExpansion U₀)⟩
  · refine ⟨fun dt U₀ n ↦ ⟨contDiff_policyRollout_concrete4 dt U₀ n,
        differentiable_policyRollout_concrete4 dt U₀ n⟩, ?_, ?_, ?_⟩
    · intro dt U₀ θ Nsteps uRefSeq gradSeq gradRefSeq
      refine pimlPaperTrajectoryLoss1_nonneg zero_le_one zero_le_one zero_le_one
        (by norm_num) pimlDefaultStabEps_pos (fun m _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) _ _ _ _
      exact mul_nonneg (by norm_num) (concreteViscPolicy4_pos _ θ j).le
    · refine ⟨adamW_defaultParams_admissible.1, adamW_defaultParams_admissible.2.1,
        fun θ₀ g i ↦ ?_⟩
      exact (adamWStep_denom_pos Optimization.adamDefaultParams_isAdmissible
        adamWDefaultWeightDecay (Optimization.AdamState.init θ₀) g i
        (by simp only [Optimization.AdamState.init_secondMoment, Pi.zero_apply, le_rfl])).2
    · intro testLossSeq θ₀ e
      obtain ⟨h1, h2, h3⟩ := checkpointEpochRollout_invariants defaultMaxLossThreshold
        testLossSeq θ₀ (by norm_num : (0 : ℝ) < 1 / 1000)
      exact ⟨h1 e, h2 e, h3 e⟩
end ConcreteSynthesis

end Papers.arxiv_2402_16517
