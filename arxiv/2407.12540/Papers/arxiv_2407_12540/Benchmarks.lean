module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Izzo, Eleonora Messina, Mario
   Pezzella, Antonia Vecchio, "Modified Patankar Linear Multistep methods for
   production-destruction systems", arXiv:2407.12540 (v1), https://arxiv.org/abs/2407.12540,
   DOI: https://doi.org/10.1007/s10915-025-02804-5. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_12540.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2407_12540.Consistency
import Papers.arxiv_2407_12540.SchemeProperties

/-!
# Numerical Benchmark Systems (Tests 1–4)

Formalization of Tests 1–4 from Section 4 of Izzo, Messina, Pezzella, and Vecchio
(`arXiv:2407.12540`): the 2-component linear exchange model, the 3-component nonlinear
Michaelis–Menten algal bloom model with partial-derivative bound `(4.4)`, the 6-component
Brusselator chemical kinetics system, and the 8-component SACEIRQD COVID-19 epidemic model with
integral parameter evaluation.

## Main declarations

* **Test 1 (2-component linear exchange)**:
  `Papers.arxiv_2407_12540.test1PDS_isNonnegPDS`,
  `Papers.arxiv_2407_12540.test1PDS_isFullyConservative`,
  `Papers.arxiv_2407_12540.test1PDS_contDiff`, `Papers.arxiv_2407_12540.test1PDS_isPositivePDS`,
  `Papers.arxiv_2407_12540.test1Traj`, `Papers.arxiv_2407_12540.test1Traj_isODETrajectory`,
  `Papers.arxiv_2407_12540.test1Traj_pos`, `Papers.arxiv_2407_12540.test1Init_pos`,
  `Papers.arxiv_2407_12540.test1_mplm22_joint_nonvacuity`.
* **Test 2 (3-component nonlinear Michaelis–Menten algal bloom)**:
  `Papers.arxiv_2407_12540.test2PDS_isNonnegPDS`,
  `Papers.arxiv_2407_12540.test2PDS_isFullyConservative`,
  `Papers.arxiv_2407_12540.test2PDS_contDiffOn`,
  `Papers.arxiv_2407_12540.test2PDS_contDiffOn_omegaZero`,
  `Papers.arxiv_2407_12540.test2Init_pos`, `Papers.arxiv_2407_12540.test2PDS_isPositivePDS`,
  `Papers.arxiv_2407_12540.test2PDS_fderiv_prod_bound`.
* **Test 3 (6-component Brusselator)**:
  `Papers.arxiv_2407_12540.brusselatorPDS_isNonnegPDS`,
  `Papers.arxiv_2407_12540.brusselatorPDS_isFullyConservative`,
  `Papers.arxiv_2407_12540.brusselatorPDS_contDiff`,
  `Papers.arxiv_2407_12540.brusselatorInit_pos`,
  `Papers.arxiv_2407_12540.brusselatorPDS_isPositivePDS`.
* **Test 4 (8-component SACEIRQD epidemic model)**:
  `Papers.arxiv_2407_12540.saceirqdPDS_isNonnegPDS`,
  `Papers.arxiv_2407_12540.saceirqdPDS_isFullyConservative`,
  `Papers.arxiv_2407_12540.saceirqdPDS_contDiff`,
  `Papers.arxiv_2407_12540.saceirqdInit_pos`,
  `Papers.arxiv_2407_12540.saceirqdPDS_isPositivePDS`,
  `Papers.arxiv_2407_12540.saceirqdItalyParams`,
  `Papers.arxiv_2407_12540.saceirqdItalyParams_lam`,
  `Papers.arxiv_2407_12540.saceirqdItalyParams_kd`,
  `Papers.arxiv_2407_12540.saceirqdItalyParams_all_pos`.

## Source correspondence

* `Izzo_Messina_Pezzella_Vecchio.tex`:
  - Section 4.1:
    `test1PDS_isNonnegPDS`, `test1PDS_isFullyConservative`, `test1PDS_contDiff`,
    `test1PDS_isPositivePDS`, `test1Traj`, `test1Traj_isODETrajectory`, `test1Traj_pos`,
    `test1Init_pos`, `test1_mplm22_joint_nonvacuity`.
  - Section 4.2:
    `test2PDS_isNonnegPDS`, `test2PDS_isFullyConservative`, `test2PDS_contDiffOn`,
    `test2PDS_contDiffOn_omegaZero`, `test2Init_pos`, `test2PDS_isPositivePDS`,
    `test2PDS_fderiv_prod_bound`.
  - Section 4.3:
    `brusselatorPDS_isNonnegPDS`, `brusselatorPDS_isFullyConservative`, `brusselatorPDS_contDiff`,
    `brusselatorInit_pos`, `brusselatorPDS_isPositivePDS`.
  - Section 4.4:
    `saceirqdPDS_isNonnegPDS`, `saceirqdPDS_isFullyConservative`, `saceirqdPDS_contDiff`,
    `saceirqdInit_pos`, `saceirqdPDS_isPositivePDS`, `saceirqdItalyParams`,
    `saceirqdItalyParams_lam`, `saceirqdItalyParams_kd`, `saceirqdItalyParams_all_pos`.
-/

public section

open scoped BigOperators ContDiff Matrix

namespace Papers.arxiv_2407_12540

/-! ### Private ODE Positivity and Finite-Sum Helpers -/

section PositivityHelpers

private lemma contDiff_coord {N : ℕ} (i : Fin N) :
    ContDiff ℝ ∞ (fun z : Fin N → ℝ ↦ z i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff

private lemma sum_fin_eq_add {N : ℕ} (f : Fin N → ℝ) (a b : Fin N) (hab : a ≠ b)
    (h0 : ∀ j : Fin N, j ≠ a → j ≠ b → f j = 0) :
    ∑ j : Fin N, f j = f a + f b := by
  rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)
    (fun j _ hj ↦ h0 j (by simp_all) (by simp_all)),
    Finset.sum_pair hab]

private lemma pos_of_hasDerivWithinAt_ge_mul {T : ℝ} (hT : 0 ≤ T) {y d b : ℝ → ℝ}
    (hy : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (d t) (Set.Icc 0 T) t)
    (hb_cont : ContinuousOn b (Set.Icc 0 T))
    (hge : ∀ t ∈ Set.Icc 0 T, b t * y t ≤ d t) (hy0 : 0 < y 0) :
    ∀ t ∈ Set.Icc 0 T, 0 < y t := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc 0 T :=
    fun s ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  let bExt : ℝ → ℝ := fun s ↦ b (clamp s)
  have hbExt_cont : Continuous bExt := hb_cont.comp_continuous hclamp_cont hclamp_mem
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, bExt s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (bExt t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hbExt_cont.intervalIntegrable 0 t)
      (hbExt_cont.stronglyMeasurableAtFilter _ _) hbExt_cont.continuousAt
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-F t) * y t
  have hφ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt φ (Real.exp (-F t) * (d t - b t * y t)) (Set.Icc 0 T) t := by
    intro t ht
    have hb_eq : bExt t = b t := by
      simp [bExt, clamp, min_eq_right ht.2, max_eq_right ht.1]
    have hexp : HasDerivAt (fun s ↦ Real.exp (-F s)) (Real.exp (-F t) * (-b t)) t := by
      simpa [hb_eq] using ((hF_deriv t).neg).exp
    convert hexp.hasDerivWithinAt.mul (hy t ht) using 1
    ring
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    fun t ht ↦ (hφ_deriv t ht).continuousWithinAt
  have hφ_mono : MonotoneOn φ (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hφ_cont
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).mono interior_subset)
      fun t ht ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hge t (interior_subset ht)))
  intro t ht
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hφ0 : φ 0 = y 0 := by simp [φ, hF0]
  have hle : y 0 ≤ Real.exp (-F t) * y t := by
    rw [← hφ0]
    exact hφ_mono ⟨le_rfl, hT⟩ ht ht.1
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (-F t))).mp (lt_of_lt_of_le hy0 hle)

private lemma isPositivePDS_of_lower_bound {N : ℕ} (pds : ProdDestruction N)
    (b : Fin N → (Fin N → ℝ) → ℝ) (hb_cont : ∀ i : Fin N, Continuous (b i))
    (hb_bound : ∀ z : Fin N → ℝ, (∀ l, 0 ≤ z l) → ∀ i : Fin N, b i z * z i ≤ pds.rhsVec z i) :
    IsPositivePDS pds where
  pos_of_pos {T} hT {y y₀} hy hy₀ t ht i := by
    have hy' := isODETrajectory_iff.mp hy
    let S : Set ℝ := {s ∈ Set.Icc 0 T | ∃ j : Fin N, y s j ≤ 0}
    by_cases hS : S.Nonempty
    · have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
        fun s hs ↦ (hy'.2 s hs).continuousWithinAt
      have hS_closed : IsClosed S := by
        have hEq : S = ⋃ j : Fin N, (Set.Icc 0 T ∩ (fun s ↦ y s j) ⁻¹' Set.Iic 0) := by
          ext s; simp [S]
        rw [hEq]
        refine isClosed_iUnion_of_finite fun j ↦ ?_
        exact ((continuous_apply j).continuousOn.comp hy_cont
          (Set.mapsTo_univ _ _)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
      have ht0_mem : sInf S ∈ S := hS_closed.csInf_mem hS hS_bdd
      have ht0_pos : 0 < sInf S := by
        refine lt_of_le_of_ne ht0_mem.1.1 fun h0 ↦ ?_
        rcases ht0_mem.2 with ⟨j, hj⟩
        rw [← h0, congrFun hy'.1 j] at hj
        exact not_le_of_gt (hy₀ j) hj
      have hy_nonneg : ∀ s ∈ Set.Icc 0 (sInf S), ∀ j : Fin N, 0 ≤ y s j := by
        intro s hs j
        by_cases hlt : s < sInf S
        · have hs_not : s ∉ S := notMem_of_lt_csInf hlt hS_bdd
          by_contra hneg
          exact hs_not ⟨⟨hs.1, hs.2.trans ht0_mem.1.2⟩, j, (not_le.mp hneg).le⟩
        · have hseq : s = sInf S := le_antisymm hs.2 (not_lt.mp hlt)
          subst hseq
          have hcont_j : ContinuousWithinAt (fun u ↦ y u j) (Set.Icc 0 T) (sInf S) :=
            (continuous_apply j).continuousAt.comp_continuousWithinAt (hy_cont _ ht0_mem.1)
          have hsub : Set.Ico 0 (sInf S) ⊆ Set.Icc 0 T :=
            fun u hu ↦ ⟨hu.1, hu.2.le.trans ht0_mem.1.2⟩
          have : (nhdsWithin (sInf S) (Set.Ico 0 (sInf S))).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp
              (by rw [closure_Ico ht0_pos.ne]; exact ⟨ht0_pos.le, le_rfl⟩)
          refine isClosed_Ici.mem_of_tendsto (hcont_j.mono hsub) ?_
          rw [eventually_nhdsWithin_iff]
          filter_upwards with u hu
          have hu_not : u ∉ S := notMem_of_lt_csInf hu.2 hS_bdd
          by_contra hneg
          exact hu_not ⟨⟨hu.1, hu.2.le.trans ht0_mem.1.2⟩, j, (not_le.mp hneg).le⟩
      have hsub_t0 : Set.Icc 0 (sInf S) ⊆ Set.Icc 0 T :=
        fun s hs ↦ ⟨hs.1, hs.2.trans ht0_mem.1.2⟩
      have hall_pos : ∀ j : Fin N, 0 < y (sInf S) j := by
        intro j
        refine pos_of_hasDerivWithinAt_ge_mul ht0_pos.le
          (fun s hs ↦ ((hasDerivWithinAt_pi.mp (hy'.2 s (hsub_t0 hs))) j).mono hsub_t0)
          ((hb_cont j).comp_continuousOn (hy_cont.mono hsub_t0))
          (fun s hs ↦ hb_bound (y s) (hy_nonneg s hs) j)
          ?_ (sInf S) ⟨ht0_pos.le, le_rfl⟩
        rw [congrFun hy'.1 j]
        exact hy₀ j
      rcases ht0_mem.2 with ⟨j₀, hj₀⟩
      exact False.elim (not_le_of_gt (hall_pos j₀) hj₀)
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      by_contra hneg
      have hmem : t ∈ S := ⟨ht, i, not_lt.mp hneg⟩
      rw [hS] at hmem
      exact hmem

end PositivityHelpers

/-! ### 1. Test 1: Linear Exchange System -/

section Test1Linear

/-- Non-negativity of production and destruction rates for `test1PDS a` when `0 ≤ a`. -/
theorem test1PDS_isNonnegPDS {a : ℝ} (ha : 0 ≤ a) : IsNonnegPDS (test1PDS a) where
  nonneg y hy i j := by
    fin_cases i <;> fin_cases j <;> simp [hy 1, mul_nonneg ha (hy 0)]

/-- Full conservativity of `test1PDS a` for every parameter `a : ℝ`. -/
theorem test1PDS_isFullyConservative (a : ℝ) : IsFullyConservative (test1PDS a) where
  conservative _ _ i j := by
    fin_cases i <;> fin_cases j <;> simp

/-- Smoothness (`ContDiff ℝ ∞`) of all production and destruction entries of `test1PDS a`. -/
theorem test1PDS_contDiff (a : ℝ) :
    (∀ i j : Fin 2, ContDiff ℝ ∞ fun z ↦ (test1PDS a).prod z i j) ∧
      (∀ i j : Fin 2, ContDiff ℝ ∞ fun z ↦ (test1PDS a).dest z i j) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp only [test1PDS_prod, test1PDS_dest]
  all_goals
    split_ifs
    all_goals first
      | exact contDiff_const
      | exact contDiff_coord _
      | exact ContDiff.mul contDiff_const (contDiff_coord _)

private lemma test1PDS_rhsVec_0 (a : ℝ) (z : Fin 2 → ℝ) :
    (test1PDS a).rhsVec z 0 = z 1 - a * z 0 := by
  simp [ProdDestruction.rhsVec_apply]

private lemma test1PDS_rhsVec_1 (a : ℝ) (z : Fin 2 → ℝ) :
    (test1PDS a).rhsVec z 1 = a * z 0 - z 1 := by
  simp [ProdDestruction.rhsVec_apply]

/-- Strict positivity of continuous trajectories of `test1PDS a` when `0 ≤ a`. -/
theorem test1PDS_isPositivePDS {a : ℝ} (ha : 0 ≤ a) : IsPositivePDS (test1PDS a) := by
  refine isPositivePDS_of_lower_bound (test1PDS a)
    (fun i _ ↦ match i with | 0 => -a | 1 => -1)
    (fun i ↦ by fin_cases i <;> exact continuous_const)
    fun z hz i ↦ ?_
  fin_cases i <;> simp only [Fin.reduceFinMk]
  · rw [test1PDS_rhsVec_0]; linarith [hz 1]
  · rw [test1PDS_rhsVec_1]; nlinarith [hz 0]

/-- Closed-form analytical trajectory of the linear exchange Test 1. -/
@[expose, nolint defsWithUnderscore]
noncomputable def test1Traj (a y1₀ y2₀ : ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![(y1₀ + y2₀ + (a * y1₀ - y2₀) * Real.exp (-(a + 1) * t)) / (a + 1),
    (a * (y1₀ + y2₀) - (a * y1₀ - y2₀) * Real.exp (-(a + 1) * t)) / (a + 1)]

/-- Definitional unfolding of `test1Traj`. -/
lemma test1Traj_def (a y1₀ y2₀ : ℝ) (t : ℝ) :
    test1Traj a y1₀ y2₀ t =
      ![(y1₀ + y2₀ + (a * y1₀ - y2₀) * Real.exp (-(a + 1) * t)) / (a + 1),
        (a * (y1₀ + y2₀) - (a * y1₀ - y2₀) * Real.exp (-(a + 1) * t)) / (a + 1)] := rfl

/-- Coordinate evaluation of `test1Traj`. -/
@[simp, grind =] lemma test1Traj_apply (a y1₀ y2₀ : ℝ) (t : ℝ) (i : Fin 2) :
    test1Traj a y1₀ y2₀ t i =
      ![(y1₀ + y2₀ + (a * y1₀ - y2₀) * Real.exp (-(a + 1) * t)) / (a + 1),
        (a * (y1₀ + y2₀) - (a * y1₀ - y2₀) * Real.exp (-(a + 1) * t)) / (a + 1)] i := rfl

/-- `test1Traj a y1₀ y2₀` solves `(test1PDS a).IsODETrajectory` from `![y1₀, y2₀]` whenever
`a + 1 ≠ 0`. -/
theorem test1Traj_isODETrajectory {a y1₀ y2₀ : ℝ} (ha : a + 1 ≠ 0) (s : Set ℝ) :
    (test1PDS a).IsODETrajectory (test1Traj a y1₀ y2₀) ![y1₀, y2₀] s := by
  rw [isODETrajectory_iff]
  refine ⟨?_, fun t _ ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  · ext i
    fin_cases i <;> simp [test1Traj_apply] <;> field_simp [ha] <;> ring
  · have hexp : HasDerivAt (fun u ↦ Real.exp (-(a + 1) * u))
        (Real.exp (-(a + 1) * t) * -(a + 1)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(a + 1))).exp
    fin_cases i <;> simp only [Fin.reduceFinMk]
    · have hd0 : HasDerivAt (fun u ↦ test1Traj a y1₀ y2₀ u 0)
          (((a * y1₀ - y2₀) * (Real.exp (-(a + 1) * t) * -(a + 1))) / (a + 1)) t := by
        simpa [test1Traj_apply] using
          ((hexp.const_mul (a * y1₀ - y2₀)).const_add (y1₀ + y2₀)).div_const (a + 1)
      have hrhs0 : (test1PDS a).rhsVec (test1Traj a y1₀ y2₀ t) 0 =
          ((a * y1₀ - y2₀) * (Real.exp (-(a + 1) * t) * -(a + 1))) / (a + 1) := by
        rw [test1PDS_rhsVec_0]
        simp only [test1Traj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [ha]
        ring
      convert hd0.hasDerivWithinAt using 1
    · have hd1 : HasDerivAt (fun u ↦ test1Traj a y1₀ y2₀ u 1)
          ((0 - (a * y1₀ - y2₀) * (Real.exp (-(a + 1) * t) * -(a + 1))) / (a + 1)) t := by
        simpa [test1Traj_apply] using
          ((hasDerivAt_const t (a * (y1₀ + y2₀))).sub
            (hexp.const_mul (a * y1₀ - y2₀))).div_const (a + 1)
      have hrhs1 : (test1PDS a).rhsVec (test1Traj a y1₀ y2₀ t) 1 =
          ((0 - (a * y1₀ - y2₀) * (Real.exp (-(a + 1) * t) * -(a + 1))) / (a + 1)) := by
        rw [test1PDS_rhsVec_1]
        simp only [test1Traj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [ha]
        ring
      convert hd1.hasDerivWithinAt using 1

/-- Componentwise strict positivity of `test1Traj a y1₀ y2₀ t` for `0 < a`, `0 < y1₀`, `0 < y2₀`,
and `0 ≤ t`. -/
theorem test1Traj_pos {a y1₀ y2₀ t : ℝ} (ha : 0 < a) (hy1 : 0 < y1₀) (hy2 : 0 < y2₀)
    (ht : 0 ≤ t) (i : Fin 2) :
    0 < test1Traj a y1₀ y2₀ t i := by
  have ha1 : 0 < a + 1 := by linarith
  have hexp_pos : 0 < Real.exp (-(a + 1) * t) := Real.exp_pos _
  have hexp_le : Real.exp (-(a + 1) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  fin_cases i
  · simp only [test1Traj_apply]
    refine div_pos ?_ ha1
    by_cases hdiff : 0 ≤ a * y1₀ - y2₀ <;> nlinarith
  · simp only [test1Traj_apply]
    refine div_pos ?_ ha1
    by_cases hdiff : a * y1₀ - y2₀ ≤ 0 <;> nlinarith

/-- Strict positivity of the Test 1 initial vector `test1Init = ![0.9, 0.1]`. -/
theorem test1Init_pos : ∀ i : Fin 2, 0 < test1Init i := by
  intro i
  fin_cases i <;> norm_num [test1Init_apply]

/-- Joint non-vacuity witness instantiating continuous properties, exact trajectory mass
conservation, unconditional discrete positivity (`mplmIterate_pos_of_sum_alpha_eq_one`),
discrete mass conservation (`mplmIterate_sum_eq`), and order-2 consistency truncation error
bounds (`localTruncationError_bound_of_sigma`) for `mplm22` on `(test1PDS 5, test1Init)`. -/
theorem test1_mplm22_joint_nonvacuity :
    let pds := test1PDS 5
    let y := test1Traj 5 0.9 0.1
    let σ : (Fin 2 → Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun x i ↦ max (2 * x 0 i - x 1 i) (x 0 i / 2)
    IsNonnegPDS pds ∧ IsFullyConservative pds ∧ IsPositivePDS pds ∧
      pds.IsODETrajectory y test1Init (Set.Icc 0 2) ∧
      (∀ t ∈ Set.Icc 0 2, ∑ i : Fin 2, y t i = 1) ∧
      (∀ (h : ℝ) (y_init : Fin 2 → Fin 2 → ℝ),
        (∀ m l, 0 < y_init m l) → (∀ m, ∑ i : Fin 2, y_init m i = 1) → 0 ≤ h →
        ∀ n : ℕ, (∀ i : Fin 2, 0 < mplm22.mplmIterate pds h (fun _ ↦ σ) y_init n i) ∧
          ∑ i : Fin 2, mplm22.mplmIterate pds h (fun _ ↦ σ) y_init n i = 1) ∧
      (∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, 2 ≤ n → (n : ℝ) * h ≤ 2 →
        ∀ i : Fin 2, |mplm22.localTruncationError pds σ y h n i| ≤ C * h ^ 3) := by
  intro pds y σ
  have hnn : IsNonnegPDS pds := test1PDS_isNonnegPDS (by norm_num)
  have hfc : IsFullyConservative pds := test1PDS_isFullyConservative 5
  have hpos : IsPositivePDS pds := test1PDS_isPositivePDS (by norm_num)
  have hinit_eq : (![(0.9 : ℝ), 0.1] : Fin 2 → ℝ) = test1Init := by
    ext i
    fin_cases i <;> norm_num [test1Init_apply]
  have hy_traj : pds.IsODETrajectory y test1Init (Set.Icc 0 2) := by
    rw [← hinit_eq]
    exact test1Traj_isODETrajectory (by norm_num) (Set.Icc 0 2)
  have hsum_init : ∑ i : Fin 2, test1Init i = 1 := by
    norm_num [Fin.sum_univ_two, test1Init_apply]
  have hy_mass : ∀ t ∈ Set.Icc 0 2, ∑ i : Fin 2, y t i = 1 := by
    intro t ht
    rw [continuous_mass_conservation_of_isPositivePDS pds (by norm_num) hy_traj test1Init_pos t ht,
      hsum_init]
  have hα_sum : ∑ r : Fin 2, mplm22.alpha r = 1 := by
    norm_num [Fin.sum_univ_two]
  have hσ_pos : ∀ (_ : ℕ) (x : Fin 2 → Fin 2 → ℝ),
      (∀ r l, 0 < x r l) → ∀ i, 0 < σ x i :=
    fun _ x hx i ↦ lt_of_lt_of_le (half_pos (hx 0 i)) (le_max_right _ _)
  have hdisc : ∀ (h : ℝ) (y_init : Fin 2 → Fin 2 → ℝ),
      (∀ m l, 0 < y_init m l) → (∀ m, ∑ i : Fin 2, y_init m i = 1) → 0 ≤ h →
      ∀ n : ℕ, (∀ i : Fin 2, 0 < mplm22.mplmIterate pds h (fun _ ↦ σ) y_init n i) ∧
        ∑ i : Fin 2, mplm22.mplmIterate pds h (fun _ ↦ σ) y_init n i = 1 := by
    intro h y_init hyi_pos hyi_sum hh n
    exact ⟨mplmIterate_pos_of_sum_alpha_eq_one pds hα_sum hσ_pos hyi_pos hh n,
      mplmIterate_sum_eq pds hα_sum hσ_pos hyi_pos hyi_sum hh n⟩
  let dy : Fin 2 → ℝ → ℝ := fun i t ↦
    match i with | 0 => -4.4 * Real.exp (-6 * t) | 1 => 4.4 * Real.exp (-6 * t)
  let d2y : Fin 2 → ℝ → ℝ := fun i t ↦
    match i with | 0 => 26.4 * Real.exp (-6 * t) | 1 => -26.4 * Real.exp (-6 * t)
  have hy_hasDeriv : ∀ (i : Fin 2) (t : ℝ), HasDerivAt (fun u ↦ y u i) (dy i t) t := by
    intro i t
    have hexp : HasDerivAt (fun u ↦ Real.exp (-6 * u)) (Real.exp (-6 * t) * -6) t := by
      simpa using ((hasDerivAt_id t).const_mul (-6 : ℝ)).exp
    fin_cases i <;> simp only [Fin.reduceFinMk]
    · have h0 : HasDerivAt (fun u ↦ (1 + 4.4 * Real.exp (-6 * u)) / 6)
          (4.4 * (Real.exp (-6 * t) * -6) / 6) t :=
        ((hexp.const_mul 4.4).const_add 1).div_const 6
      have heq : (fun u ↦ y u 0) = (fun u ↦ (1 + 4.4 * Real.exp (-6 * u)) / 6) := by
        ext u; simp only [y, test1Traj_apply, Matrix.cons_val_zero]; ring
      dsimp only [dy]; rw [heq]; convert h0 using 1; ring
    · have h1 : HasDerivAt (fun u ↦ (5 - 4.4 * Real.exp (-6 * u)) / 6)
          ((0 - 4.4 * (Real.exp (-6 * t) * -6)) / 6) t :=
        ((hasDerivAt_const t (5 : ℝ)).sub (hexp.const_mul 4.4)).div_const 6
      have heq : (fun u ↦ y u 1) = (fun u ↦ (5 - 4.4 * Real.exp (-6 * u)) / 6) := by
        ext u; simp only [y, test1Traj_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      dsimp only [dy]; rw [heq]; convert h1 using 1; ring
  have hdy_hasDeriv : ∀ (i : Fin 2) (t : ℝ), HasDerivAt (dy i) (d2y i t) t := by
    intro i t
    have hexp : HasDerivAt (fun u ↦ Real.exp (-6 * u)) (Real.exp (-6 * t) * -6) t := by
      simpa using ((hasDerivAt_id t).const_mul (-6 : ℝ)).exp
    fin_cases i
    · convert hexp.const_mul (-4.4 : ℝ) using 1
      dsimp [d2y]; ring
    · convert hexp.const_mul (4.4 : ℝ) using 1
      dsimp [d2y]; ring
  obtain ⟨μ, hμ_pos, hμ_le⟩ := odeTrajectory_pos_lower_bound pds (by norm_num) hy_traj test1Init_pos
  have hexp_unit : ∀ t ∈ Set.Icc (0 : ℝ) 2, 0 ≤ Real.exp (-6 * t) ∧ Real.exp (-6 * t) ≤ 1 := by
    intro t ht
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [Real.exp_le_one_iff]
    linarith [ht.1]
  have hL_bound : ∀ (i : Fin 2) (s t : ℝ), s ∈ Set.Icc 0 2 → t ∈ Set.Icc 0 2 →
      |y s i - y t i| ≤ 5 * |s - t| := by
    intro i s t hs ht
    have hbnd : ∀ u ∈ Set.Icc (0 : ℝ) 2, ‖dy i u‖ ≤ 5 := by
      intro u hu
      rcases hexp_unit u hu with ⟨he0, he1⟩
      rw [Real.norm_eq_abs]
      fin_cases i <;> simp only [dy] <;> rw [abs_le] <;> constructor <;> nlinarith
    simpa [Real.norm_eq_abs] using
      (convex_Icc 0 2).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ (hy_hasDeriv i u).hasDerivWithinAt) hbnd ht hs
  have hM2_bound : ∀ (i : Fin 2) (s t : ℝ), s ∈ Set.Icc 0 2 → t ∈ Set.Icc 0 2 →
      |dy i s - dy i t| ≤ 27 * |s - t| := by
    intro i s t hs ht
    have hbnd : ∀ u ∈ Set.Icc (0 : ℝ) 2, ‖d2y i u‖ ≤ 27 := by
      intro u hu
      rcases hexp_unit u hu with ⟨he0, he1⟩
      rw [Real.norm_eq_abs]
      fin_cases i <;> simp only [d2y] <;> rw [abs_le] <;> constructor <;> nlinarith
    simpa [Real.norm_eq_abs] using
      (convex_Icc 0 2).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ (hdy_hasDeriv i u).hasDerivWithinAt) hbnd ht hs
  let hσ₀ : ℝ := μ / 10
  have hhσ₀ : 0 < hσ₀ := div_pos hμ_pos (by norm_num)
  have hσ_approx : ∀ h : ℝ, 0 < h → h ≤ hσ₀ → ∀ n : ℕ, 2 ≤ n → (n : ℝ) * h ≤ 2 → ∀ i : Fin 2,
      |σ (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i - y ((n : ℝ) * h) i| ≤ 27 * h ^ 2 := by
    intro h hh hh_le n hn hnT i
    let t0 : ℝ := ((n - 2 : ℕ) : ℝ) * h
    let t1 : ℝ := ((n - 1 : ℕ) : ℝ) * h
    let t2 : ℝ := (n : ℝ) * h
    have ht1_eq : t1 = t2 - h := by
      dsimp [t1, t2]; rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have ht0_eq : t0 = t1 - h := by
      dsimp [t0, t1]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
    have ht0_mem : t0 ∈ Set.Icc 0 2 :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hh.le,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh.le).trans hnT⟩
    have ht1_mem : t1 ∈ Set.Icc 0 2 :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hh.le,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hh.le).trans hnT⟩
    have ht2_mem : t2 ∈ Set.Icc 0 2 := ⟨mul_nonneg (Nat.cast_nonneg _) hh.le, hnT⟩
    have hpast1 : ((n - 1 - 1 : ℕ) : ℝ) * h = t0 := by
      have : n - 1 - 1 = n - 2 := by omega
      simp [t0, this]
    have hσ_eval : σ (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i = 2 * y t1 i - y t0 i := by
      dsimp [σ]
      rw [hpast1, max_eq_left]
      have hdiff10 : |y t1 i - y t0 i| ≤ 5 * h := by
        have h1 := hL_bound i t1 t0 ht1_mem ht0_mem
        have habs : |t1 - t0| = h := by rw [ht0_eq, sub_sub_cancel, abs_of_pos hh]
        rwa [habs] at h1
      have hLh : 5 * h ≤ μ / 2 := by dsimp [hσ₀] at hh_le; linarith
      have hy1_lb : μ ≤ y t1 i := hμ_le t1 ht1_mem i
      linarith [(abs_le.mp hdiff10).1]
    rw [hσ_eval]
    let g : ℝ → ℝ := fun u ↦ y u i - y (u - h) i
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (dy i u - dy i (u - h)) u := by
      intro u
      have hd2 : HasDerivAt (fun s ↦ y (s - h) i) (dy i (u - h)) u := by
        convert (hy_hasDeriv i (u - h)).comp u ((hasDerivAt_id u).sub_const h) using 1
        · ext s; simp [sub_eq_neg_add]
        · ring
      exact (hy_hasDeriv i u).sub hd2
    have hg_bound : ∀ u ∈ Set.Icc t1 t2, |dy i u - dy i (u - h)| ≤ 27 * h := by
      intro u hu
      have hu_mem : u ∈ Set.Icc 0 2 := ⟨ht1_mem.1.trans hu.1, hu.2.trans ht2_mem.2⟩
      have huh_mem : u - h ∈ Set.Icc 0 2 :=
        ⟨by linarith [hu.1, ht1_eq, ht0_eq, ht0_mem.1], by linarith [hu.2, ht2_mem.2, hh]⟩
      have h1 := hM2_bound i u (u - h) hu_mem huh_mem
      have habs : |u - (u - h)| = h := by rw [sub_sub_cancel, abs_of_pos hh]
      rwa [habs] at h1
    have hmvt := (convex_Icc t1 t2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hg_deriv u).hasDerivWithinAt) hg_bound
      ⟨by linarith [ht1_eq, hh], le_rfl⟩ ⟨le_rfl, by linarith [ht1_eq, hh]⟩
    have hg_diff : g t1 - g t2 = 2 * y t1 i - y t0 i - y t2 i := by
      dsimp [g]; rw [← ht1_eq, ← ht0_eq]; ring
    have habs_t12 : |t1 - t2| = h := by rw [ht1_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hg_diff, habs_t12] at hmvt
    calc |2 * y t1 i - y t0 i - y t2 i| ≤ 27 * h * h := hmvt
      _ = 27 * h ^ 2 := by ring
  refine ⟨hnn, hfc, hpos, hy_traj, hy_mass, hdisc, ?_⟩
  exact localTruncationError_bound_of_sigma mplm22 pds (by norm_num) hy_traj test1Init_pos
    (by omega)
    (fun i j ↦ ((test1PDS_contDiff 5).1 i j).contDiffOn.of_le (by simp))
    (fun i j ↦ ((test1PDS_contDiff 5).2 i j).contDiffOn.of_le (by simp))
    lmPreConsistent_mplm22 σ (by norm_num) hhσ₀ hσ_approx

end Test1Linear

/-! ### 2. Test 2: Nonlinear Michaelis–Menten Algal Bloom -/

section Test2Nonlinear

/-- Non-negativity of production and destruction rates for `test2PDS a` when `0 ≤ a`. -/
theorem test2PDS_isNonnegPDS {a : ℝ} (ha : 0 ≤ a) : IsNonnegPDS (test2PDS a) where
  nonneg y hy i j := by
    have hmm : 0 ≤ y 0 * y 1 / (y 0 + 1) :=
      div_nonneg (mul_nonneg (hy 0) (hy 1)) (by linarith [hy 0])
    fin_cases i <;> fin_cases j <;> simp [test2PDS_prod, test2PDS_dest, hmm, mul_nonneg ha (hy 1)]

/-- Full conservativity of `test2PDS a` for every parameter `a : ℝ`. -/
theorem test2PDS_isFullyConservative (a : ℝ) : IsFullyConservative (test2PDS a) where
  conservative _ _ i j := by
    fin_cases i <;> fin_cases j <;> simp

/-- Smoothness (`ContDiffOn ℝ ∞`) of all production and destruction entries of `test2PDS a` on
`{z : Fin 3 → ℝ | 0 ≤ z 0}`. -/
theorem test2PDS_contDiffOn (a : ℝ) :
    (∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun z ↦ (test2PDS a).prod z i j) {z : Fin 3 → ℝ | 0 ≤ z 0}) ∧
      (∀ i j : Fin 3,
        ContDiffOn ℝ ∞ (fun z ↦ (test2PDS a).dest z i j) {z : Fin 3 → ℝ | 0 ≤ z 0}) := by
  have hmm : ContDiffOn ℝ ∞ (fun z : Fin 3 → ℝ ↦ z 0 * z 1 / (z 0 + 1)) {z | 0 ≤ z 0} :=
    ((contDiff_coord (0 : Fin 3)).contDiffOn.mul
        (contDiff_coord (1 : Fin 3)).contDiffOn).div
      ((contDiff_coord (0 : Fin 3)).contDiffOn.add contDiffOn_const)
      fun z hz ↦ by dsimp at hz; linarith
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp only [test2PDS_prod, test2PDS_dest]
  all_goals
    split_ifs
    all_goals first
      | exact contDiffOn_const
      | exact hmm
      | exact contDiffOn_const.mul (contDiff_coord _).contDiffOn

/-- Smoothness (`ContDiffOn ℝ ∞`) of `test2PDS a` on the invariant box `omegaZero y₀`. -/
theorem test2PDS_contDiffOn_omegaZero (a : ℝ) (y₀ : Fin 3 → ℝ) :
    (∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun z ↦ (test2PDS a).prod z i j) (omegaZero y₀)) ∧
      (∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun z ↦ (test2PDS a).dest z i j) (omegaZero y₀)) := by
  have hsub : omegaZero y₀ ⊆ {z : Fin 3 → ℝ | 0 ≤ z 0} := fun z hz ↦ (hz 0).1
  exact ⟨fun i j ↦ ((test2PDS_contDiffOn a).1 i j).mono hsub,
    fun i j ↦ ((test2PDS_contDiffOn a).2 i j).mono hsub⟩

/-- Strict positivity of the Test 2 initial vector `test2Init = ![9.98, 0.01, 0.01]`. -/
theorem test2Init_pos : ∀ i : Fin 3, 0 < test2Init i := by
  intro i
  fin_cases i <;> norm_num [test2Init_apply]

/-- Strict positivity of continuous trajectories of `test2PDS a` when `0 ≤ a`. -/
theorem test2PDS_isPositivePDS {a : ℝ} (ha : 0 ≤ a) : IsPositivePDS (test2PDS a) := by
  refine isPositivePDS_of_lower_bound (test2PDS a)
    (fun i z ↦ match i with | 0 => -(z 1 / (max (z 0) 0 + 1)) | 1 => -a | 2 => 0)
    (fun i ↦ by
      fin_cases i
      · exact ((continuous_apply (1 : Fin 3)).div
          (((continuous_apply (0 : Fin 3)).max continuous_const).add continuous_const)
          fun z ↦ by linarith [le_max_right (z 0) 0]).neg
      · exact continuous_const
      · exact continuous_const)
    fun z hz i ↦ ?_
  have hmax0 : max (z 0) 0 = z 0 := max_eq_left (hz 0)
  fin_cases i
  · simp [ProdDestruction.rhsVec_apply, Fin.sum_univ_three, test2PDS_prod, test2PDS_dest, hmax0]
    ring_nf
    exact le_rfl
  · simp only [ProdDestruction.rhsVec_apply, Fin.sum_univ_three, test2PDS_prod, test2PDS_dest]
    norm_num
    have hmm : 0 ≤ z 0 * z 1 / (z 0 + 1) :=
      div_nonneg (mul_nonneg (hz 0) (hz 1)) (by linarith [hz 0])
    linarith
  · simp only [ProdDestruction.rhsVec_apply, Fin.sum_univ_three, test2PDS_prod, test2PDS_dest]
    norm_num
    nlinarith [hz 1]

/-- Partial derivative bound `(4.4)` on `omegaZero y₀`: for `0 ≤ a` and `x ∈ omegaZero y₀`,
`‖fderiv ℝ (fun z ↦ (test2PDS a).prod z i j) x (Pi.single l 1)‖ ≤ max a (∑ m, y₀ m)`. -/
theorem test2PDS_fderiv_prod_bound {a : ℝ} (ha : 0 ≤ a) {y₀ : Fin 3 → ℝ}
    {x : Fin 3 → ℝ} (hx : x ∈ omegaZero y₀) (i j l : Fin 3) :
    ‖fderiv ℝ (fun z ↦ (test2PDS a).prod z i j) x (Pi.single l 1)‖ ≤ max a (∑ m, y₀ m) := by
  have hx0 : 0 ≤ x 0 := (hx 0).1
  have hx0_le : x 0 ≤ ∑ m, y₀ m := (hx 0).2
  have hx1 : 0 ≤ x 1 := (hx 1).1
  have hx1_le : x 1 ≤ ∑ m, y₀ m := (hx 1).2
  have hmax_nonneg : 0 ≤ max a (∑ m, y₀ m) := le_trans ha (le_max_left _ _)
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  simp only [test2PDS_prod]
  split_ifs
  · have hden : x 0 + 1 ≠ 0 := by linarith
    have hinv : HasFDerivAt (fun z : Fin 3 → ℝ ↦ (p0 z + 1)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-((x 0 + 1) ^ 2)⁻¹)).comp p0) x :=
      (hasFDerivAt_inv hden).comp x (p0.hasFDerivAt.add_const 1)
    have hprod := (p0.hasFDerivAt.mul p1.hasFDerivAt).mul hinv
    have hfun : (fun z : Fin 3 → ℝ ↦ z 0 * z 1 / (z 0 + 1)) =
        ((⇑p0 * ⇑p1) * fun z : Fin 3 → ℝ ↦ (p0 z + 1)⁻¹) := by
      ext z; simp [p0, p1, div_eq_mul_inv]
    rw [hfun]
    fin_cases l
    · rw [hprod.fderiv]
      have h1 : 1 ≤ (x 0 + 1) ^ 2 := by nlinarith
      have hsimp : -(x 0 * x 1 * ((x 0 + 1) ^ 2)⁻¹) + (x 0 + 1)⁻¹ * x 1 =
          x 1 / (x 0 + 1) ^ 2 := by field_simp [hden]; ring
      simpa [p0, p1, Real.norm_eq_abs, hsimp, abs_of_nonneg hx1] using
        (div_le_self hx1 h1).trans (hx1_le.trans (le_max_right _ _))
    · rw [hprod.fderiv]
      have h1 : 1 ≤ x 0 + 1 := by linarith
      have hsimp : (x 0 + 1)⁻¹ * x 0 = x 0 / (x 0 + 1) := by field_simp [hden]
      simpa [p0, p1, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x 0 + 1),
        abs_of_nonneg hx0, hsimp] using
        (div_le_self hx0 h1).trans (hx0_le.trans (le_max_right _ _))
    · rw [hprod.fderiv]
      simp [p0, p1, hmax_nonneg]
  · have hlin : HasFDerivAt (fun z : Fin 3 → ℝ ↦ a * p1 z) (a • p1) x :=
      p1.hasFDerivAt.const_mul a
    have hfun : (fun z : Fin 3 → ℝ ↦ a * z 1) = (fun z : Fin 3 → ℝ ↦ a * p1 z) := rfl
    rw [hfun, hlin.fderiv]
    fin_cases l <;> simp [p1, Real.norm_eq_abs, abs_of_nonneg ha, hmax_nonneg]
  · simp [hmax_nonneg]

end Test2Nonlinear

/-! ### 3. Test 3: Six-Component Brusselator -/

section Test3Brusselator

/-- Non-negativity of production and destruction rates for `brusselatorPDS` when
`0 ≤ k1, k2, k3, k4`. -/
theorem brusselatorPDS_isNonnegPDS {k1 k2 k3 k4 : ℝ}
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4) :
    IsNonnegPDS (brusselatorPDS k1 k2 k3 k4) where
  nonneg y hy i j := by
    simp only [brusselatorPDS_prod, brusselatorPDS_dest]
    refine ⟨?_, ?_⟩ <;>
    · split_ifs
      all_goals first
        | exact le_rfl
        | exact mul_nonneg hk1 (hy 0)
        | exact mul_nonneg hk4 (hy 4)
        | exact mul_nonneg (mul_nonneg hk2 (hy 1)) (hy 4)
        | exact mul_nonneg (mul_nonneg hk3 (sq_nonneg (y 4))) (hy 5)

/-- Full conservativity of `brusselatorPDS` for all rate constants. -/
theorem brusselatorPDS_isFullyConservative (k1 k2 k3 k4 : ℝ) :
    IsFullyConservative (brusselatorPDS k1 k2 k3 k4) where
  conservative _ _ i j := by
    simp only [brusselatorPDS_prod, brusselatorPDS_dest]
    refine ⟨?_, ?_, ?_⟩
    · trivial
    · split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega

/-- Smoothness (`ContDiff ℝ ∞`) of all production and destruction entries of `brusselatorPDS`. -/
theorem brusselatorPDS_contDiff (k1 k2 k3 k4 : ℝ) :
    (∀ i j : Fin 6, ContDiff ℝ ∞ fun z ↦ (brusselatorPDS k1 k2 k3 k4).prod z i j) ∧
      (∀ i j : Fin 6, ContDiff ℝ ∞ fun z ↦ (brusselatorPDS k1 k2 k3 k4).dest z i j) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp only [brusselatorPDS_prod, brusselatorPDS_dest] <;>
    split_ifs <;>
    first
    | exact contDiff_const
    | exact ContDiff.mul contDiff_const (contDiff_coord _)
    | exact ContDiff.mul (ContDiff.mul contDiff_const (contDiff_coord _)) (contDiff_coord _)
    | exact ContDiff.mul (ContDiff.mul contDiff_const (ContDiff.pow (contDiff_coord _) 2))
        (contDiff_coord _)

/-- Strict positivity of the perturbed Brusselator initial vector `brusselatorInit eps` for
`0 < eps`. -/
theorem brusselatorInit_pos {eps : ℝ} (heps : 0 < eps) :
    ∀ i : Fin 6, 0 < brusselatorInit eps i := by
  intro i
  fin_cases i <;> norm_num [brusselatorInit_apply, heps]

private lemma brusselatorPDS_rhsVec_coord (k1 k2 k3 k4 : ℝ) (z : Fin 6 → ℝ) (i : Fin 6) :
    (brusselatorPDS k1 k2 k3 k4).rhsVec z i =
      match i with
      | 0 => -k1 * z 0
      | 1 => -k2 * z 1 * z 4
      | 2 => k2 * z 1 * z 4
      | 3 => k4 * z 4
      | 4 => k1 * z 0 - k2 * z 1 * z 4 + k3 * z 4 ^ 2 * z 5 - k4 * z 4
      | 5 => k2 * z 1 * z 4 - k3 * z 4 ^ 2 * z 5 := by
  rw [ProdDestruction.rhsVec_apply]
  fin_cases i <;> dsimp only
  · rw [Finset.sum_eq_zero (fun j _ ↦ by fin_cases j <;> simp),
      Finset.sum_eq_single (4 : Fin 6)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  · rw [Finset.sum_eq_zero (fun j _ ↦ by fin_cases j <;> simp),
      Finset.sum_eq_single (2 : Fin 6)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  · rw [Finset.sum_eq_single (1 : Fin 6)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_zero (fun j _ ↦ by fin_cases j <;> simp)]
    simp
  · rw [Finset.sum_eq_single (4 : Fin 6)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_zero (fun j _ ↦ by fin_cases j <;> simp)]
    simp
  · rw [sum_fin_eq_add _ (0 : Fin 6) (5 : Fin 6) (by decide)
        (fun j h0 h5 ↦ by fin_cases j <;> simp at h0 h5 ⊢),
      sum_fin_eq_add _ (3 : Fin 6) (5 : Fin 6) (by decide)
        (fun j h3 h5 ↦ by fin_cases j <;> simp at h3 h5 ⊢)]
    simp; ring
  · rw [Finset.sum_eq_single (4 : Fin 6)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_single (4 : Fin 6)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp

/-- Strict positivity of continuous trajectories of `brusselatorPDS` when `0 ≤ k1, k2, k3, k4`. -/
theorem brusselatorPDS_isPositivePDS {k1 k2 k3 k4 : ℝ}
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk3 : 0 ≤ k3) (hk4 : 0 ≤ k4) :
    IsPositivePDS (brusselatorPDS k1 k2 k3 k4) := by
  refine isPositivePDS_of_lower_bound (brusselatorPDS k1 k2 k3 k4)
    (fun i z ↦ match i with
      | 0 => -k1 | 1 => -k2 * z 4 | 2 => 0 | 3 => 0
      | 4 => -k2 * z 1 - k4 | 5 => -k3 * z 4 ^ 2)
    (fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact continuous_const.mul (continuous_apply (4 : Fin 6))
      · exact continuous_const
      · exact continuous_const
      · exact (continuous_const.mul (continuous_apply (1 : Fin 6))).sub continuous_const
      · exact continuous_const.mul ((continuous_apply (4 : Fin 6)).pow 2))
    fun z hz i ↦ ?_
  rw [brusselatorPDS_rhsVec_coord]
  fin_cases i <;> simp only [Fin.reduceFinMk]
  · exact le_rfl
  · exact le_of_eq (by ring)
  · simp only [zero_mul]; exact mul_nonneg (mul_nonneg hk2 (hz 1)) (hz 4)
  · simp only [zero_mul]; exact mul_nonneg hk4 (hz 4)
  · have h0 : 0 ≤ k1 * z 0 := mul_nonneg hk1 (hz 0)
    have h45 : 0 ≤ k3 * z 4 ^ 2 * z 5 :=
      mul_nonneg (mul_nonneg hk3 (sq_nonneg (z 4))) (hz 5)
    linarith
  · have h14 : 0 ≤ k2 * z 1 * z 4 := mul_nonneg (mul_nonneg hk2 (hz 1)) (hz 4)
    linarith

end Test3Brusselator

/-! ### 4. Test 4: SACEIRQD COVID-19 Epidemic Model -/

section Test4Saceirqd

/-- Non-negativity of production and destruction rates for `saceirqdPDS prm` under positive
population `0 < prm.NP` and non-negative transition rates. -/
theorem saceirqdPDS_isNonnegPDS (prm : SaceirqdParams) (hNP : 0 < prm.NP)
    (hα : 0 ≤ prm.alpha) (hβ : 0 ≤ prm.beta) (hγ : 0 ≤ prm.gamma) (hδ : 0 ≤ prm.delta)
    (hσ : 0 ≤ prm.sigma) (hη : 0 ≤ prm.eta) (hτ : 0 ≤ prm.tau) (hξ : 0 ≤ prm.xi)
    (hμ : 0 ≤ prm.mu) (hlam : 0 ≤ prm.lam) (hkd : 0 ≤ prm.kd) :
    IsNonnegPDS (saceirqdPDS prm) where
  nonneg y hy i j := by
    have hinf : 0 ≤ y 0 * (prm.eta + (prm.beta * y 4 + prm.sigma * y 1) / prm.NP) :=
      mul_nonneg (hy 0) (add_nonneg hη
        (div_nonneg (add_nonneg (mul_nonneg hβ (hy 4)) (mul_nonneg hσ (hy 1))) hNP.le))
    simp only [saceirqdPDS_prod, saceirqdPDS_dest]
    refine ⟨?_, ?_⟩ <;>
    · split_ifs
      all_goals first
        | exact le_rfl | exact hinf
        | exact mul_nonneg hα (hy 0) | exact mul_nonneg hγ (hy 3)
        | exact mul_nonneg hδ (hy 4) | exact mul_nonneg hτ (hy 1)
        | exact mul_nonneg hξ (hy 3) | exact mul_nonneg hμ (hy 2)
        | exact mul_nonneg hlam (hy 6) | exact mul_nonneg hkd (hy 6)

/-- Full conservativity of `saceirqdPDS prm` for any parameter record `prm`. -/
theorem saceirqdPDS_isFullyConservative (prm : SaceirqdParams) :
    IsFullyConservative (saceirqdPDS prm) where
  conservative _ _ i j := by
    simp only [saceirqdPDS_prod, saceirqdPDS_dest]
    refine ⟨?_, ?_, ?_⟩
    · trivial
    · split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega

/-- Smoothness (`ContDiff ℝ ∞`) of all production and destruction entries of `saceirqdPDS prm`. -/
theorem saceirqdPDS_contDiff (prm : SaceirqdParams) :
    (∀ i j : Fin 8, ContDiff ℝ ∞ fun z ↦ (saceirqdPDS prm).prod z i j) ∧
      (∀ i j : Fin 8, ContDiff ℝ ∞ fun z ↦ (saceirqdPDS prm).dest z i j) := by
  have hinf : ContDiff ℝ ∞
      (fun z : Fin 8 → ℝ ↦ z 0 * (prm.eta + (prm.beta * z 4 + prm.sigma * z 1) / prm.NP)) :=
    ContDiff.mul (contDiff_coord (0 : Fin 8)) (ContDiff.add contDiff_const
      (ContDiff.div_const (ContDiff.add (ContDiff.mul contDiff_const (contDiff_coord (4 : Fin 8)))
        (ContDiff.mul contDiff_const (contDiff_coord (1 : Fin 8)))) prm.NP))
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp only [saceirqdPDS_prod, saceirqdPDS_dest] <;>
    split_ifs <;>
    first
    | exact contDiff_const
    | exact hinf
    | exact ContDiff.mul contDiff_const (contDiff_coord _)

/-- Strict positivity of the perturbed SACEIRQD initial vector `saceirqdInit eps` for `0 < eps`. -/
theorem saceirqdInit_pos {eps : ℝ} (heps : 0 < eps) : ∀ i : Fin 8, 0 < saceirqdInit eps i := by
  intro i
  fin_cases i <;> simp [saceirqdInit_apply, heps]

private lemma saceirqdPDS_rhsVec_coord (prm : SaceirqdParams) (z : Fin 8 → ℝ) (i : Fin 8) :
    (saceirqdPDS prm).rhsVec z i =
      match i with
      | 0 => -(prm.alpha + (prm.beta * z 4 + prm.sigma * z 1) / prm.NP + prm.eta) * z 0
      | 1 => prm.xi * z 3 - prm.tau * z 1
      | 2 => prm.alpha * z 0 - prm.mu * z 2
      | 3 => z 0 * (prm.eta + (prm.beta * z 4 + prm.sigma * z 1) / prm.NP) +
              prm.mu * z 2 - (prm.gamma + prm.xi) * z 3
      | 4 => prm.tau * z 1 + prm.gamma * z 3 - prm.delta * z 4
      | 5 => prm.lam * z 6
      | 6 => prm.delta * z 4 - (prm.lam + prm.kd) * z 6
      | 7 => prm.kd * z 6 := by
  rw [ProdDestruction.rhsVec_apply]
  fin_cases i <;> dsimp only
  · rw [Finset.sum_eq_zero (fun j _ ↦ by fin_cases j <;> simp),
      sum_fin_eq_add _ (2 : Fin 8) (3 : Fin 8) (by decide)
        (fun j h2 h3 ↦ by fin_cases j <;> simp at h2 h3 ⊢)]
    simp; ring
  · rw [Finset.sum_eq_single (3 : Fin 8)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_single (4 : Fin 8)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  · rw [Finset.sum_eq_single (0 : Fin 8)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_single (3 : Fin 8)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  · rw [sum_fin_eq_add _ (0 : Fin 8) (2 : Fin 8) (by decide)
        (fun j h0 h2 ↦ by fin_cases j <;> simp at h0 h2 ⊢),
      sum_fin_eq_add _ (1 : Fin 8) (4 : Fin 8) (by decide)
        (fun j h1 h4 ↦ by fin_cases j <;> simp at h1 h4 ⊢)]
    simp; ring
  · rw [sum_fin_eq_add _ (1 : Fin 8) (3 : Fin 8) (by decide)
        (fun j h1 h3 ↦ by fin_cases j <;> simp at h1 h3 ⊢),
      Finset.sum_eq_single (6 : Fin 8)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  · rw [Finset.sum_eq_single (6 : Fin 8)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_zero (fun j _ ↦ by fin_cases j <;> simp)]
    simp
  · rw [Finset.sum_eq_single (4 : Fin 8)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      sum_fin_eq_add _ (5 : Fin 8) (7 : Fin 8) (by decide)
        (fun j h5 h7 ↦ by fin_cases j <;> simp at h5 h7 ⊢)]
    simp; ring
  · rw [Finset.sum_eq_single (6 : Fin 8)
        (fun j _ h ↦ by fin_cases j <;> simp at h ⊢)
        (fun h ↦ False.elim (h (Finset.mem_univ _))),
      Finset.sum_eq_zero (fun j _ ↦ by fin_cases j <;> simp)]
    simp

/-- Strict positivity of continuous trajectories of `saceirqdPDS prm` under positive population
`0 < prm.NP` and non-negative transition rates. -/
theorem saceirqdPDS_isPositivePDS (prm : SaceirqdParams) (hNP : 0 < prm.NP)
    (hα : 0 ≤ prm.alpha) (hβ : 0 ≤ prm.beta) (hγ : 0 ≤ prm.gamma) (hδ : 0 ≤ prm.delta)
    (hσ : 0 ≤ prm.sigma) (hη : 0 ≤ prm.eta) (hτ : 0 ≤ prm.tau) (hξ : 0 ≤ prm.xi)
    (hμ : 0 ≤ prm.mu) (hlam : 0 ≤ prm.lam) (hkd : 0 ≤ prm.kd) :
    IsPositivePDS (saceirqdPDS prm) := by
  refine isPositivePDS_of_lower_bound (saceirqdPDS prm)
    (fun i z ↦ match i with
      | 0 => -(prm.alpha + (prm.beta * z 4 + prm.sigma * z 1) / prm.NP + prm.eta)
      | 1 => -prm.tau | 2 => -prm.mu | 3 => -(prm.gamma + prm.xi)
      | 4 => -prm.delta | 5 => 0 | 6 => -(prm.lam + prm.kd) | 7 => 0)
    (fun i ↦ by
      have hc4 : Continuous (fun z : Fin 8 → ℝ ↦ z 4) := continuous_apply (4 : Fin 8)
      have hc1 : Continuous (fun z : Fin 8 → ℝ ↦ z 1) := continuous_apply (1 : Fin 8)
      fin_cases i
      · exact ((continuous_const.add
          (((continuous_const.mul hc4).add (continuous_const.mul hc1)).div_const prm.NP)).add
          continuous_const).neg
      all_goals exact continuous_const)
    fun z hz i ↦ ?_
  rw [saceirqdPDS_rhsVec_coord]
  fin_cases i <;> simp only [Fin.reduceFinMk]
  · exact le_rfl
  · nlinarith [hz 3]
  · nlinarith [hz 0]
  · have hinf : 0 ≤ z 0 * (prm.eta + (prm.beta * z 4 + prm.sigma * z 1) / prm.NP) :=
      mul_nonneg (hz 0) (add_nonneg hη
        (div_nonneg (add_nonneg (mul_nonneg hβ (hz 4)) (mul_nonneg hσ (hz 1))) hNP.le))
    nlinarith [hz 2]
  · nlinarith [hz 1, hz 3]
  · simp only [zero_mul]; exact mul_nonneg hlam (hz 6)
  · nlinarith [hz 4]
  · simp only [zero_mul]; exact mul_nonneg hkd (hz 6)

/-- Fitted COVID-19 epidemic parameters for Italy from Section 4.4. -/
@[expose, nolint defsWithUnderscore]
noncomputable def saceirqdItalyParams : SaceirqdParams where
  NP := 6.046e7
  alpha := 0.0194
  beta := 7.567
  gamma := 0.021
  delta := 0.077
  sigma := 1.4633e-3
  eta := 9.180e-7
  tau := 1.109e-4
  xi := 0.263
  mu := 2.278e-6
  lam := 1e-4 * 0.157 * ∫ t in (0 : ℝ)..1e4, Real.exp (-0.025 * t)
  kd := 1e-4 * 0.779 * ∫ t in (0 : ℝ)..1e4, Real.exp (-0.061 * t)

/-- Definitional unfolding of `saceirqdItalyParams`. -/
lemma saceirqdItalyParams_def :
    saceirqdItalyParams =
      ⟨6.046e7, 0.0194, 7.567, 0.021, 0.077, 1.4633e-3, 9.180e-7, 1.109e-4, 0.263, 2.278e-6,
        1e-4 * 0.157 * ∫ t in (0 : ℝ)..1e4, Real.exp (-0.025 * t),
        1e-4 * 0.779 * ∫ t in (0 : ℝ)..1e4, Real.exp (-0.061 * t)⟩ := rfl

private lemma integral_exp_neg_mul_zero_right {c b : ℝ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..b, Real.exp (-c * t) = (1 - Real.exp (-c * b)) / c := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun s ↦ -Real.exp (-c * s) / c) (Real.exp (-c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * -c) t := by
      simpa using ((hasDerivAt_id t).const_mul (-c)).exp
    convert h1.neg.div_const c using 1
    field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 b)]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hc]
  ring

/-- Closed-form evaluation of the recovery rate `saceirqdItalyParams.lam`. -/
theorem saceirqdItalyParams_lam :
    saceirqdItalyParams.lam = 1e-4 * 0.157 * ((1 - Real.exp (-250)) / 0.025) := by
  dsimp [saceirqdItalyParams]
  rw [integral_exp_neg_mul_zero_right (by norm_num)]
  norm_num

/-- Closed-form evaluation of the mortality rate `saceirqdItalyParams.kd`. -/
theorem saceirqdItalyParams_kd :
    saceirqdItalyParams.kd = 1e-4 * 0.779 * ((1 - Real.exp (-610)) / 0.061) := by
  dsimp [saceirqdItalyParams]
  rw [integral_exp_neg_mul_zero_right (by norm_num)]
  norm_num

/-- Strict positivity of every scalar parameter in `saceirqdItalyParams`. -/
theorem saceirqdItalyParams_all_pos :
    0 < saceirqdItalyParams.NP ∧ 0 < saceirqdItalyParams.alpha ∧
      0 < saceirqdItalyParams.beta ∧ 0 < saceirqdItalyParams.gamma ∧
      0 < saceirqdItalyParams.delta ∧ 0 < saceirqdItalyParams.sigma ∧
      0 < saceirqdItalyParams.eta ∧ 0 < saceirqdItalyParams.tau ∧
      0 < saceirqdItalyParams.xi ∧ 0 < saceirqdItalyParams.mu ∧
      0 < saceirqdItalyParams.lam ∧ 0 < saceirqdItalyParams.kd := by
  have hexp250 : Real.exp (-250) < 1 := by simp
  have hexp610 : Real.exp (-610) < 1 := by simp
  refine ⟨by norm_num [saceirqdItalyParams], by norm_num [saceirqdItalyParams],
    by norm_num [saceirqdItalyParams], by norm_num [saceirqdItalyParams],
    by norm_num [saceirqdItalyParams], by norm_num [saceirqdItalyParams],
    by norm_num [saceirqdItalyParams], by norm_num [saceirqdItalyParams],
    by norm_num [saceirqdItalyParams], by norm_num [saceirqdItalyParams], ?_, ?_⟩
  · rw [saceirqdItalyParams_lam]
    have hnum : 0 < 1 - Real.exp (-250) := sub_pos.mpr hexp250
    positivity
  · rw [saceirqdItalyParams_kd]
    have hnum : 0 < 1 - Real.exp (-610) := sub_pos.mpr hexp610
    positivity

end Test4Saceirqd

end Papers.arxiv_2407_12540
