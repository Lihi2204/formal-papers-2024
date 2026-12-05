module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C Berselli, Stefanos Georgiadis,
   Athanasios E Tzavaras, "Absence of anomalous dissipation for weak solutions of the
   Maxwell–Stefan system", arXiv:2407.10134, https://arxiv.org/abs/2407.10134, DOI:
   https://doi.org/10.1088/1361-6544/ada7b8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2407_10134.EntropyIdentity
public import Papers.arxiv_2407_10134.WeakSolution

import PaperLib.Analysis.PDE.NeumannEvolution.Compactness
import PaperLib.Analysis.PDE.NeumannEvolution.Parabolic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2407_10134.AlgebraicSystem
import Papers.arxiv_2407_10134.LogarithmicTestCurve
import Papers.arxiv_2407_10134.SpaceTimeTestCurves
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Order.Interval

/-!
# Three-Dimensional Non-Degenerate Maxwell--Stefan Witness

Constructs a genuine 3D binary (`n = 2`) weak Maxwell--Stefan solution on the smooth bounded
unit ball `Ω = B(0, 1) ⊂ ℝ³` with `T = 1` and `D₀₁ = D₁₀ = 1` from a linear homogeneous Neumann
parabolic trajectory with non-constant initial concentration
(`main.tex`, `arXiv:2407.10134`), verifying joint satisfiability of
`IsWeakMaxwellStefanSolution`, nonzero flux `m ≠ 0`, strictly positive entropy dissipation, and
strict Boltzmann entropy decay `H(c(1)) < H(c⁰)`.

## Main declarations

* `Papers.«arxiv-2407.10134».exists_nondegenerate_weak_solution_3d`:
  existence of a genuine 3D weak solution on `B(0, 1) ⊂ ℝ³` satisfying Definition 1 with nonzero
  molar flux, strictly positive entropy dissipation (`\label{theorem}`, compiled Theorem 2), and
  strictly decreasing Boltzmann entropy `H(c(1)) < H(c⁰)`.

## Source correspondence (`main.tex`)

* Non-vacuity and non-degeneracy witness for Definition 1 (`\label{def:def-weak}`, lines 170--183)
  and compiled Theorem 2 (`\label{theorem}`, `\label{entropy-eq}`, lines 240--247) on a smooth
  bounded domain `Ω ⊂ ℝ³`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

section Witness3D

private def sqrtBump (r : ℝ) : ℝ :=
  Real.smoothTransition (16 * r - 1) * (1 - Real.smoothTransition (r - 2)) * Real.sqrt r

private lemma sqrtBump_zero : sqrtBump 0 = 0 := by
  simp [sqrtBump]

private lemma sqrtBump_eq_sqrt {r : ℝ} (hr1 : 1 / 8 ≤ r) (hr2 : r ≤ 2) :
    sqrtBump r = Real.sqrt r := by
  simp [sqrtBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 16 * r - 1),
    Real.smoothTransition.zero_of_nonpos (by linarith : r - 2 ≤ 0)]

private lemma contDiff_sqrtBump : ContDiff ℝ 1 sqrtBump := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases lt_or_ge r (1 / 16 : ℝ) with hlt | hge
  · have hev : sqrtBump =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        rw [sqrtBump,
          Real.smoothTransition.zero_of_nonpos (by linarith [hs.out] : 16 * s - 1 ≤ 0),
          zero_mul, zero_mul]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · have hpos : r ≠ 0 := by linarith
    have hs1 : ContDiffAt ℝ 1 (fun s : ℝ ↦ Real.smoothTransition (16 * s - 1)) r :=
      ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hs2 : ContDiffAt ℝ 1 (fun s : ℝ ↦ 1 - Real.smoothTransition (s - 2)) r :=
      ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_id.sub contDiff_const))).of_le
        (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    exact (hs1.mul hs2).mul (Real.contDiffAt_sqrt hpos)

private lemma exists_bound_deriv_sqrtBump :
    ∃ K : ℝ≥0, ∀ r : ℝ, ‖deriv sqrtBump r‖₊ ≤ K := by
  have hcont : Continuous (deriv sqrtBump) := (contDiff_one_iff_deriv.mp contDiff_sqrtBump).2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨Real.toNNReal (max B 0), fun r ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
  by_cases hlt : r < 0
  · have hev : sqrtBump =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        rw [sqrtBump,
          Real.smoothTransition.zero_of_nonpos (by linarith [hs.out] : 16 * s - 1 ≤ 0),
          zero_mul, zero_mul]
    rw [hev.deriv_eq, deriv_const, norm_zero]
    exact le_max_right _ _
  · by_cases hgt : 4 < r
    · have hev : sqrtBump =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
          rw [sqrtBump,
            Real.smoothTransition.one_of_one_le (by linarith [hs.out] : 1 ≤ s - 2),
            sub_self, mul_zero, zero_mul]
      rw [hev.deriv_eq, deriv_const, norm_zero]
      exact le_max_right _ _
    · exact (hB r ⟨not_lt.mp hlt, not_lt.mp hgt⟩).trans (le_max_left _ _)

private lemma deriv_sqrtBump_eq {r : ℝ} (hr1 : 1 / 8 < r) (hr2 : r < 2) :
    deriv sqrtBump r = (2 * Real.sqrt r)⁻¹ := by
  have hev : sqrtBump =ᶠ[𝓝 r] Real.sqrt :=
    Filter.eventually_of_mem (Ioo_mem_nhds hr1 hr2) fun s hs ↦
      sqrtBump_eq_sqrt hs.1.le hs.2.le
  rw [hev.deriv_eq, (Real.hasDerivAt_sqrt (by linarith)).deriv, one_div]

private lemma isFiniteMeasure_ball3D :
    IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩

private lemma weak_eq_const_one_ball (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : ∃ a b, 0 < a ∧ a ≤ b ∧ b < 1 ∧ ∀ x t, t ∉ Icc a b → φ (x, t) = 0) :
    ∫ t in Ioo (0 : ℝ) 1, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      deriv (fun τ ↦ φ (x, τ)) t = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨Ψ, Ψ', hΨ_cont, hΨ'_cont, hΨ_val, _, hΨ'_ae, hΨ_wd⟩ :=
    spaceTime_contDiff_test_curve hΩ 1 hφ
  obtain ⟨a, b, ha, _, hb, hφ0⟩ := hsupp
  have hΨ_val_cont : Continuous (fun t ↦ TauCeti.W1p.value (Ψ t)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp hΨ_cont).congr
      fun t ↦ TauCeti.W1p.valueL_apply (Ψ t)
  have hΨ'_int : IntegrableOn Ψ' (Ioo 0 1) volume :=
    hΨ'_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hΨ0 : TauCeti.W1p.value (Ψ 0) = 0 := Lp.ext <| by
    filter_upwards [hΨ_val 0, Lp.coeFn_zero ℝ 2 μΩ] with x hx hz
    rw [hx, hz, Pi.zero_apply, hφ0 x 0 fun h ↦ ha.not_ge h.1]
  have hΨ1 : TauCeti.W1p.value (Ψ 1) = 0 := Lp.ext <| by
    filter_upwards [hΨ_val 1, Lp.coeFn_zero ℝ 2 μΩ] with x hx hz
    rw [hx, hz, Pi.zero_apply, hφ0 x 1 fun h ↦ hb.not_ge h.2]
  have hftc := hΨ_wd.integral_eq_sub hΨ'_int hΨ_val_cont.continuousOn .rfl
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [hΨ1, hΨ0, sub_self, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at hftc
  let c1 : Lp ℝ 2 μΩ := Lp.const 2 μΩ (1 : ℝ)
  have hcomm : ∫ t in Ioo (0 : ℝ) 1, innerSL ℝ c1 (Ψ' t) =
      (innerSL ℝ c1) (∫ t in Ioo (0 : ℝ) 1, Ψ' t) :=
    (innerSL ℝ c1).integral_comp_comm hΨ'_int.integrable
  rw [hftc, map_zero] at hcomm
  have h_eq : ∫ t in Ioo (0 : ℝ) 1, innerSL ℝ c1 (Ψ' t) =
      ∫ t in Ioo (0 : ℝ) 1, ∫ x in ↑Ω, deriv (fun τ ↦ φ (x, τ)) t := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΨ'_ae t, Lp.coeFn_const 2 μΩ (1 : ℝ)] with x hx h1
    rw [RCLike.inner_apply, conj_trivial, hx, h1, Function.const_apply, mul_one]
  exact h_eq.symm.trans hcomm

private lemma weak_eq_of_linearNeumannHeat {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {u₀ : TauCeti.W1p volume Ω 2}
    {u : ℝ → TauCeti.W1p volume Ω 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hsol : IsLinearNeumannParabolicSolution Ω 1 1 u₀ 0 u u')
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : ∃ a b, 0 < a ∧ a ≤ b ∧ b < 1 ∧ ∀ x t, t ∉ Icc a b → φ (x, t) = 0) :
    (∫ t in Ioo (0 : ℝ) 1, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (u t) x * deriv (fun τ ↦ φ (x, τ)) t) -
    (∫ t in Ioo (0 : ℝ) 1, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      inner ℝ (TauCeti.W1p.gradient (u t) x) (gradient (fun y ↦ φ (y, t)) x)) = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨hu_contOn, _, hu'_mem, hu_prim, hu_pde⟩ := isLinearNeumannParabolicSolution_iff.mp hsol
  let vL := TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
  have hu_val_contOn : ContinuousOn (fun t ↦ TauCeti.W1p.value (u t)) (Icc 0 1) :=
    (vL.continuous.comp_continuousOn hu_contOn).congr fun t _ ↦
      (TauCeti.W1p.valueL_apply (u t)).symm
  have hu_val_mem : MemLp (fun t ↦ TauCeti.W1p.value (u t)) 2 (volume.restrict (Ioo 0 1)) :=
    hu_val_contOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hwd_prim : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩
      (fun t ↦ TauCeti.W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) u' 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (TauCeti.W1p.value u₀)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hu'_mem.integrable one_le_two)))
      |>.congr_ae_deriv (.of_forall fun t ↦ zero_add (u' t))
  have hwd_u : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 1, isOpen_Ioo⟩
      (fun t ↦ TauCeti.W1p.value (u t)) u' 1 :=
    hwd_prim.congr_ae <| (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      (hu_prim t (Ioo_subset_Icc_self ht)).symm
  obtain ⟨Ψ, Ψ', hΨ_cont, hΨ'_cont, hΨ_val, hΨ_grad, hΨ'_ae, hΨ_wd⟩ :=
    spaceTime_contDiff_test_curve hΩ 1 hφ
  obtain ⟨a, b, ha, _, hb, hφ0⟩ := hsupp
  have hΨ_val_cont : Continuous (fun t ↦ TauCeti.W1p.value (Ψ t)) :=
    (vL.continuous.comp hΨ_cont).congr fun t ↦ TauCeti.W1p.valueL_apply (Ψ t)
  have hΨ_val_mem : MemLp (fun t ↦ TauCeti.W1p.value (Ψ t)) 2 (volume.restrict (Ioo 0 1)) :=
    hΨ_val_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hΨ'_mem : MemLp Ψ' 2 (volume.restrict (Ioo 0 1)) :=
    hΨ'_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  let B : Lp ℝ 2 μΩ →L[ℝ] Lp ℝ 2 μΩ →L[ℝ] ℝ := innerSL ℝ
  have hB : B.flip = B := by ext x y; exact real_inner_comm x y
  have hwd_prod := (hwd_u.clm_comp B).bilin hB (hΨ_wd.clm_comp B) hu_val_mem
    (B.comp_memLp' hu'_mem) hΨ_val_mem (B.comp_memLp' hΨ'_mem)
  have hu'_int : IntegrableOn (fun t ↦ ⟪u' t, TauCeti.W1p.value (Ψ t)⟫_ℝ) (Ioo 0 1) volume :=
    hu'_mem.integrable_inner hΨ_val_mem
  have hΨ'_int : IntegrableOn (fun t ↦ ⟪Ψ' t, TauCeti.W1p.value (u t)⟫_ℝ) (Ioo 0 1) volume :=
    hΨ'_mem.integrable_inner hu_val_mem
  have hprod_contOn : ContinuousOn
      (fun t ↦ ⟪TauCeti.W1p.value (u t), TauCeti.W1p.value (Ψ t)⟫_ℝ) (Icc 0 1) :=
    hu_val_contOn.inner hΨ_val_cont.continuousOn
  have hΨ0 : TauCeti.W1p.value (Ψ 0) = 0 := Lp.ext <| by
    filter_upwards [hΨ_val 0, Lp.coeFn_zero ℝ 2 μΩ] with x hx hz
    rw [hx, hz, Pi.zero_apply, hφ0 x 0 fun h ↦ ha.not_ge h.1]
  have hΨ1 : TauCeti.W1p.value (Ψ 1) = 0 := Lp.ext <| by
    filter_upwards [hΨ_val 1, Lp.coeFn_zero ℝ 2 μΩ] with x hx hz
    rw [hx, hz, Pi.zero_apply, hφ0 x 1 fun h ↦ hb.not_ge h.2]
  have hftc := hwd_prod.integral_eq_sub (hu'_int.add hΨ'_int) hprod_contOn .rfl
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [hΨ1, hΨ0, inner_zero_right, inner_zero_right, sub_self,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
  change (∫ t in Ioo (0 : ℝ) 1,
    ⟪u' t, TauCeti.W1p.value (Ψ t)⟫_ℝ + ⟪Ψ' t, TauCeti.W1p.value (u t)⟫_ℝ) = 0 at hftc
  rw [integral_add hu'_int hΨ'_int] at hftc
  have ht1 : (∫ t in Ioo (0 : ℝ) 1, ⟪u' t, TauCeti.W1p.value (Ψ t)⟫_ℝ) =
      -(∫ t in Ioo (0 : ℝ) 1, ∫ x in ↑Ω,
        inner ℝ (TauCeti.W1p.gradient (u t) x) (gradient (fun y ↦ φ (y, t)) x)) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hu_pde] with t hpde
    have hpde_t := hpde (Ψ t)
    have hlin : ⟪u' t, TauCeti.W1p.value (Ψ t)⟫_ℝ =
        -⟪TauCeti.W1p.gradient (u t), TauCeti.W1p.gradient (Ψ t)⟫_ℝ := by
      have h1 : ⟪u' t, TauCeti.W1p.value (Ψ t)⟫_ℝ +
          ⟪TauCeti.W1p.gradient (u t), TauCeti.W1p.gradient (Ψ t)⟫_ℝ = 0 := by
        simpa only [one_mul, Pi.zero_apply, inner_zero_left] using hpde_t
      exact eq_neg_of_add_eq_zero_left h1
    rw [hlin]
    refine congrArg Neg.neg ?_
    rw [L2.inner_def]
    refine integral_congr_ae ((hΨ_grad t).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
  have ht2 : (∫ t in Ioo (0 : ℝ) 1, ⟪Ψ' t, TauCeti.W1p.value (u t)⟫_ℝ) =
      ∫ t in Ioo (0 : ℝ) 1, ∫ x in ↑Ω,
        TauCeti.W1p.value (u t) x * deriv (fun τ ↦ φ (x, τ)) t := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [L2.inner_def]
    refine integral_congr_ae ((hΨ'_ae t).mono fun x hx ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, hx]
  rw [ht1, ht2, neg_add_eq_sub] at hftc
  exact hftc

private lemma witness3d_initial_data
    (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ_eq : Ω = ⟨Metric.ball 0 1, Metric.isOpen_ball⟩)
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    ∃ u₀ : TauCeti.W1p volume Ω 2,
      (∀ᵐ x ∂μΩ, 1 / 4 ≤ TauCeti.W1p.value u₀ x ∧ TauCeti.W1p.value u₀ x ≤ 3 / 4) ∧
      0 < ‖TauCeti.W1p.gradient u₀‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (0 : Fin 3)
  obtain ⟨u_lin, hu_lin_val, hu_lin_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω)
      (p := 2) hΩ.isBounded ℓ
  let u₀ : TauCeti.W1p volume Ω 2 := TauCeti.W1p.const (1 / 2 : ℝ) + (1 / 4 : ℝ) • u_lin
  have hu₀_val_ae : (TauCeti.W1p.value u₀ : _ → ℝ) =ᵐ[μΩ]
      fun x ↦ (1 / 2 : ℝ) + (1 / 4 : ℝ) * ℓ x := by
    have hv : TauCeti.W1p.value u₀ =
        TauCeti.W1p.value (TauCeti.W1p.const (1 / 2 : ℝ)) +
          (1 / 4 : ℝ) • TauCeti.W1p.value u_lin := by
      rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.value (TauCeti.W1p.const (1 / 2 : ℝ)))
        ((1 / 4 : ℝ) • TauCeti.W1p.value u_lin),
      Lp.coeFn_smul (1 / 4 : ℝ) (TauCeti.W1p.value u_lin),
      Lp.coeFn_const 2 μΩ (1 / 2 : ℝ), hu_lin_val] with x hadd hsm hconst hlin
    rw [hv, hadd, Pi.add_apply, hsm, Pi.smul_apply, TauCeti.W1p.value_const, hconst,
      Function.const_apply, smul_eq_mul, hlin]
  have hu₀_bd : ∀ᵐ x ∂μΩ,
      1 / 4 ≤ TauCeti.W1p.value u₀ x ∧ TauCeti.W1p.value u₀ x ≤ 3 / 4 := by
    filter_upwards [hu₀_val_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    have hnorm : |ℓ x| ≤ 1 := by
      have hx1 : ‖x‖ < 1 := by simpa [hΩ_eq, Metric.mem_ball, dist_zero_right] using hxΩ
      exact (PiLp.norm_apply_le x 0).trans hx1.le
    obtain ⟨hlo, hhi⟩ := abs_le.mp hnorm
    rw [hx]
    exact ⟨by linarith, by linarith⟩
  have hu₀_grad_norm_pos : 0 < ‖TauCeti.W1p.gradient u₀‖ ^ 2 := by
    let g₀ : EuclideanSpace ℝ (Fin 3) := (InnerProductSpace.toDual ℝ _).symm ℓ
    have hg₀_ge : 1 ≤ ‖g₀‖ := by
      have hin : ⟪g₀, e₀⟫_ℝ = 1 := by
        rw [InnerProductSpace.toDual_symm_apply]
        simp [ℓ, e₀]
      have hcs : |⟪g₀, e₀⟫_ℝ| ≤ ‖g₀‖ * ‖e₀‖ := abs_real_inner_le_norm g₀ e₀
      rw [hin, abs_one, show ‖e₀‖ = 1 from EuclideanSpace.orthonormal_single.norm_eq_one 0,
        mul_one] at hcs
      exact hcs
    have hgu₀ : (TauCeti.W1p.gradient u₀ : _ → EuclideanSpace ℝ (Fin 3)) =ᵐ[μΩ]
        fun _ ↦ (1 / 4 : ℝ) • g₀ := by
      have hg : TauCeti.W1p.gradient u₀ = (1 / 4 : ℝ) • TauCeti.W1p.gradient u_lin := by
        rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, TauCeti.W1p.gradientL_apply,
          TauCeti.W1p.gradient_const, zero_add, TauCeti.W1p.gradientL_apply]
      filter_upwards [Lp.coeFn_smul (1 / 4 : ℝ) (TauCeti.W1p.gradient u_lin),
        hu_lin_grad] with x hsm hlin
      rw [hg, hsm, Pi.smul_apply, hlin]
    have hvol_pos : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin 3)))).toReal :=
      ENNReal.toReal_pos
        (Ω.isOpen.measure_pos volume ⟨0, by rw [hΩ_eq]; simp⟩).ne'
        hΩ.isBounded.measure_lt_top.ne
    have hlow : (1 / 16 : ℝ) * (volume (Ω : Set (EuclideanSpace ℝ (Fin 3)))).toReal ≤
        ‖TauCeti.W1p.gradient u₀‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      calc (1 / 16 : ℝ) * (volume (Ω : Set (EuclideanSpace ℝ (Fin 3)))).toReal
          = ∫ _ in ↑Ω, (1 / 16 : ℝ) := by
            rw [setIntegral_const (1 / 16 : ℝ), Measure.real, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in ↑Ω, ‖TauCeti.W1p.gradient u₀ x‖ ^ 2 := by
            refine integral_mono_ae (integrable_const _)
              ((Lp.memLp (TauCeti.W1p.gradient u₀)).integrable_norm_pow two_ne_zero)
              (hgu₀.mono fun x hx ↦ ?_)
            dsimp only
            rw [hx, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
            nlinarith [sq_nonneg ‖g₀‖]
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 16) hvol_pos]
  exact ⟨u₀, hu₀_bd, hu₀_grad_norm_pos⟩

private lemma witness3d_u_bounds
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {u₀ : TauCeti.W1p volume Ω 2}
    {u : ℝ → TauCeti.W1p volume Ω 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))}
    (hsol : IsLinearNeumannParabolicSolution Ω 1 1 u₀ 0 u u')
    (hu₀_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      1 / 4 ≤ TauCeti.W1p.value u₀ x ∧ TauCeti.W1p.value u₀ x ≤ 3 / 4) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        1 / 4 ≤ TauCeti.W1p.value (u t) x ∧ TauCeti.W1p.value (u t) x ≤ 3 / 4 := fun t ht ↦ by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  have hsrc1 : ∀ᵐ (s : ℝ) ∂volume.restrict (Ioo 0 1),
      ∀ᵐ x ∂μΩ, 3 / 4 < TauCeti.W1p.value (u s) x → ((0 : ℝ → Lp ℝ 2 μΩ) s) x ≤ 0 := by
    filter_upwards with _
    exact (Lp.coeFn_zero ℝ 2 μΩ).mono fun x hx _ ↦ by
      change (0 : Lp ℝ 2 μΩ) x ≤ 0
      rw [hx, Pi.zero_apply]
  have hsrc2 : ∀ᵐ (s : ℝ) ∂volume.restrict (Ioo 0 1),
      ∀ᵐ x ∂μΩ, TauCeti.W1p.value (u s) x < 1 / 4 → 0 ≤ ((0 : ℝ → Lp ℝ 2 μΩ) s) x := by
    filter_upwards with _
    exact (Lp.coeFn_zero ℝ 2 μΩ).mono fun x hx _ ↦ by
      change 0 ≤ (0 : Lp ℝ 2 μΩ) x
      rw [hx, Pi.zero_apply]
  have hle := ae_le_const_of_isLinearNeumannParabolicSolution zero_le_one zero_lt_one (3 / 4)
    hsol (hu₀_bd.mono fun x hx ↦ hx.2) hsrc1 ht
  have hge := ae_ge_const_of_isLinearNeumannParabolicSolution zero_le_one zero_lt_one (1 / 4)
    hsol (hu₀_bd.mono fun x hx ↦ hx.1) hsrc2 ht
  exact hge.2.and hle.2

private lemma witness3d_flux_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {D : Fin 2 → Fin 2 → ℝ} (hD01 : D 0 1 = 1) (hD10 : D 1 0 = 1)
    {c s : Fin 2 → TauCeti.W1p volume Ω 2}
    {m : Fin 2 → Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))}
    (hm_def : ∀ i, m i = (-2 : ℝ) • TauCeti.W1p.gradient (s i))
    (hc_sum : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      ∑ i : Fin 2, TauCeti.W1p.value (c i) x = 1)
    (hc_bd : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      1 / 4 ≤ TauCeti.W1p.value (c i) x ∧ TauCeti.W1p.value (c i) x ≤ 3 / 4)
    (hs_val : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      TauCeti.W1p.value (s i) x = Real.sqrt (TauCeti.W1p.value (c i) x))
    (hm_sqrt_grad : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      Real.sqrt (TauCeti.W1p.value (c i) x) • m i x = -TauCeti.W1p.gradient (c i) x)
    (hc1_grad : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      TauCeti.W1p.gradient (c 1) x = -TauCeti.W1p.gradient (c 0) x) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      IsMaxwellStefanFlux D (fun i ↦ TauCeti.W1p.value (c i) x)
        (fun i ↦ TauCeti.W1p.gradient (s i) x) (fun i ↦ m i x) := by
  filter_upwards [hc_sum, ae_all_iff.mpr hc_bd, ae_all_iff.mpr hs_val,
    ae_all_iff.mpr hm_sqrt_grad, hc1_grad,
    ae_all_iff.mpr fun i ↦ Lp.coeFn_smul (-2 : ℝ) (TauCeti.W1p.gradient (s i))] with
    x hsum hbd _ hmg hcg1 hsm
  rw [isMaxwellStefanFlux_iff]
  have hcon : ∑ i : Fin 2, Real.sqrt (TauCeti.W1p.value (c i) x) • m i x = 0 := by
    rw [Fin.sum_univ_two, hmg 0, hmg 1, hcg1, neg_neg, neg_add_cancel]
  refine ⟨fun i ↦ ?_, hcon⟩
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hci0 : 0 ≤ TauCeti.W1p.value (c 0) x := by linarith [(hbd 0).1]
  have hci1 : 0 ≤ TauCeti.W1p.value (c 1) x := by linarith [(hbd 1).1]
  have hcon01 : -(Real.sqrt (TauCeti.W1p.value (c 0) x) • m 0 x) =
      Real.sqrt (TauCeti.W1p.value (c 1) x) • m 1 x := by
    rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add, add_comm]
    simpa only [Fin.sum_univ_two] using hcon
  have hcon10 : -(Real.sqrt (TauCeti.W1p.value (c 1) x) • m 1 x) =
      Real.sqrt (TauCeti.W1p.value (c 0) x) • m 0 x := by
    rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add]
    simpa only [Fin.sum_univ_two] using hcon
  have hsum' : TauCeti.W1p.value (c 0) x + TauCeti.W1p.value (c 1) x = 1 := by
    simpa only [Fin.sum_univ_two] using hsum
  have hm_eq : ∀ k : Fin 2,
      -(∑ j : Fin 2, maxwellStefanMatrix D (fun l ↦ TauCeti.W1p.value (c l) x) k j •
        m j x) = -m k x := fun k ↦ by
    fin_cases k <;> dsimp
    · rw [Fin.sum_univ_two, maxwellStefanMatrix_diag,
        maxwellStefanMatrix_of_ne_nonneg D (by decide) hci0 hci1, her0, Finset.sum_singleton,
        hD01, div_one, div_one]
      have hswap : (-(Real.sqrt (TauCeti.W1p.value (c 0) x) *
          Real.sqrt (TauCeti.W1p.value (c 1) x))) • m 1 x =
          -(Real.sqrt (TauCeti.W1p.value (c 0) x) •
            (Real.sqrt (TauCeti.W1p.value (c 1) x) • m 1 x)) := by
        rw [neg_smul, mul_smul]
      have hsum_1 : TauCeti.W1p.value (c 1) x • m 0 x +
          (-(Real.sqrt (TauCeti.W1p.value (c 0) x) *
            Real.sqrt (TauCeti.W1p.value (c 1) x))) • m 1 x = m 0 x := by
        rw [hswap, ← hcon01, smul_neg, neg_neg, smul_smul, Real.mul_self_sqrt hci0, ← add_smul,
          add_comm (TauCeti.W1p.value (c 1) x), hsum', one_smul]
      rw [hsum_1]
    · rw [Fin.sum_univ_two,
        maxwellStefanMatrix_of_ne_nonneg D (by decide) hci1 hci0, maxwellStefanMatrix_diag,
        her1, Finset.sum_singleton, hD10, div_one, div_one]
      have hswap : (-(Real.sqrt (TauCeti.W1p.value (c 1) x) *
          Real.sqrt (TauCeti.W1p.value (c 0) x))) • m 0 x =
          -(Real.sqrt (TauCeti.W1p.value (c 1) x) •
            (Real.sqrt (TauCeti.W1p.value (c 0) x) • m 0 x)) := by
        rw [neg_smul, mul_smul]
      rw [hswap, ← hcon10, smul_neg, neg_neg, smul_smul, Real.mul_self_sqrt hci1, ← add_smul,
        add_comm (TauCeti.W1p.value (c 1) x), hsum', one_smul]
  rw [hm_eq i, hm_def i, hsm i, Pi.smul_apply, neg_smul, neg_neg]

private lemma witness3d_weak_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {u₀ : TauCeti.W1p volume Ω 2}
    {u : ℝ → TauCeti.W1p volume Ω 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))}
    (hsol : IsLinearNeumannParabolicSolution Ω 1 1 u₀ 0 u u')
    {c : Fin 2 → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin 2 → ℝ → Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))}
    (hc0_eq : ∀ t, c 0 t = u (projIcc 0 1 zero_le_one t))
    (hc0_cont : Continuous (c 0))
    (hc1_ae : ∀ t, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      TauCeti.W1p.value (c 1 t) x = 1 - TauCeti.W1p.value (c 0 t) x)
    (hm_sqrt_grad : ∀ (i : Fin 2) (t : ℝ),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x = -TauCeti.W1p.gradient (c i t) x)
    (hc1_grad : ∀ t : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      TauCeti.W1p.gradient (c 1 t) x = -TauCeti.W1p.gradient (c 0 t) x)
    (i : Fin 2) (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hsupp : ∃ a b, 0 < a ∧ a ≤ b ∧ b < 1 ∧ ∀ x t, t ∉ Icc a b → φ (x, t) = 0) :
    (∫ t in Ioo 0 1, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      TauCeti.W1p.value (c i t) x * deriv (fun τ ↦ φ (x, τ)) t) +
    (∫ t in Ioo 0 1, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
        (gradient (fun y ↦ φ (y, t)) x)) = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  have hweak0 : (∫ t in Ioo 0 1, ∫ x in ↑Ω,
        TauCeti.W1p.value (c 0 t) x * deriv (fun τ ↦ φ (x, τ)) t) +
      (∫ t in Ioo 0 1, ∫ x in ↑Ω,
        inner ℝ (Real.sqrt (TauCeti.W1p.value (c 0 t) x) • m 0 t x)
          (gradient (fun y ↦ φ (y, t)) x)) = 0 := by
    have h1 : (∫ t in Ioo 0 1, ∫ x in ↑Ω,
          TauCeti.W1p.value (c 0 t) x * deriv (fun τ ↦ φ (x, τ)) t) =
        ∫ t in Ioo 0 1, ∫ x in ↑Ω,
          TauCeti.W1p.value (u t) x * deriv (fun τ ↦ φ (x, τ)) t := by
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      dsimp only
      rw [hc0_eq t, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
    have h2 : (∫ t in Ioo 0 1, ∫ x in ↑Ω,
          inner ℝ (Real.sqrt (TauCeti.W1p.value (c 0 t) x) • m 0 t x)
            (gradient (fun y ↦ φ (y, t)) x)) =
        -(∫ t in Ioo 0 1, ∫ x in ↑Ω,
          inner ℝ (TauCeti.W1p.gradient (u t) x) (gradient (fun y ↦ φ (y, t)) x)) := by
      rw [← integral_neg]
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      dsimp only
      rw [← integral_neg]
      refine integral_congr_ae ((hm_sqrt_grad 0 t).mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, hc0_eq t, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht), inner_neg_left]
    rw [h1, h2, ← sub_eq_add_neg]
    exact weak_eq_of_linearNeumannHeat Ω hΩ.isBounded hsol hφ hsupp
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · exact hweak0
  · obtain ⟨_, Ψ', _, hΨ'_cont, _, _, hΨ'_ae, _⟩ :=
      spaceTime_contDiff_test_curve hΩ.isBounded 1 hφ
    have hc0_mem : MemLp (fun t ↦ TauCeti.W1p.value (c 0 t)) 2 (volume.restrict (Ioo 0 1)) :=
      ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp'
        (hc0_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
          measurableSet_Ioo Ioo_subset_Icc_self 2)).ae_eq
        (.of_forall fun t ↦ TauCeti.W1p.valueL_apply (c 0 t))
    have hΨ'_mem : MemLp Ψ' 2 (volume.restrict (Ioo 0 1)) :=
      hΨ'_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    have hc1_int : IntegrableOn (fun t ↦ ∫ x in ↑Ω,
        TauCeti.W1p.value (c 0 t) x * deriv (fun τ ↦ φ (x, τ)) t) (Ioo 0 1) volume := by
      refine (hc0_mem.integrable_inner hΨ'_mem).congr (.of_forall fun t ↦ ?_)
      dsimp only
      rw [L2.inner_def]
      refine integral_congr_ae ((hΨ'_ae t).mono fun x hx ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    have h1_int : IntegrableOn (fun t ↦ ∫ x in ↑Ω, deriv (fun τ ↦ φ (x, τ)) t)
        (Ioo 0 1) volume := by
      refine ((memLp_const (Lp.const 2 μΩ (1 : ℝ))).integrable_inner hΨ'_mem).congr
        (.of_forall fun t ↦ ?_)
      dsimp only
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hΨ'_ae t, Lp.coeFn_const 2 μΩ (1 : ℝ)] with x hx h1
      rw [RCLike.inner_apply, conj_trivial, hx, h1, Function.const_apply, mul_one]
    have hterm1 : (∫ t in Ioo 0 1, ∫ x in ↑Ω,
          TauCeti.W1p.value (c 1 t) x * deriv (fun τ ↦ φ (x, τ)) t) =
        -(∫ t in Ioo 0 1, ∫ x in ↑Ω,
          TauCeti.W1p.value (c 0 t) x * deriv (fun τ ↦ φ (x, τ)) t) := by
      have hsub_t : (∫ t in Ioo 0 1, ∫ x in ↑Ω,
            TauCeti.W1p.value (c 1 t) x * deriv (fun τ ↦ φ (x, τ)) t) =
          ∫ t in Ioo 0 1, ((∫ x in ↑Ω, deriv (fun τ ↦ φ (x, τ)) t) -
            ∫ x in ↑Ω, TauCeti.W1p.value (c 0 t) x * deriv (fun τ ↦ φ (x, τ)) t) := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        have hd_x : Integrable (fun x ↦ deriv (fun τ ↦ φ (x, τ)) t) μΩ :=
          ((Lp.memLp (Ψ' t)).integrable one_le_two).congr (hΨ'_ae t)
        have hc0d_x : Integrable (fun x ↦
            TauCeti.W1p.value (c 0 t) x * deriv (fun τ ↦ φ (x, τ)) t) μΩ := by
          refine ((Lp.memLp (TauCeti.W1p.value (c 0 t))).integrable_inner
            (Lp.memLp (Ψ' t))).congr ((hΨ'_ae t).mono fun x hx ↦ ?_)
          dsimp only
          rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
        rw [← integral_sub hd_x hc0d_x]
        refine integral_congr_ae ((hc1_ae t).mono fun x hx ↦ ?_)
        dsimp only
        rw [hx]
        ring
      rw [hsub_t, integral_sub h1_int hc1_int,
        weak_eq_const_one_ball Ω hΩ.isBounded hφ hsupp, zero_sub]
    have hterm2 : (∫ t in Ioo 0 1, ∫ x in ↑Ω,
          inner ℝ (Real.sqrt (TauCeti.W1p.value (c 1 t) x) • m 1 t x)
            (gradient (fun y ↦ φ (y, t)) x)) =
        -(∫ t in Ioo 0 1, ∫ x in ↑Ω,
          inner ℝ (Real.sqrt (TauCeti.W1p.value (c 0 t) x) • m 0 t x)
            (gradient (fun y ↦ φ (y, t)) x)) := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hm_sqrt_grad 0 t, hm_sqrt_grad 1 t, hc1_grad t] with x hm0 hm1 hg1
      rw [hm1, hg1, neg_neg, hm0, inner_neg_left, neg_neg]
    rw [hterm1, hterm2, ← neg_add, hweak0, neg_zero]

private lemma witness3d_integral_grad_sq_pos
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    {u₀ : TauCeti.W1p volume Ω 2}
    {u : ℝ → TauCeti.W1p volume Ω 2}
    (hu_contOn : ContinuousOn u (Icc 0 1))
    (hu_init : u 0 = u₀)
    (hu₀_grad_norm_pos : 0 < ‖TauCeti.W1p.gradient u₀‖ ^ 2) :
    0 < ∫ t in Ioo (0 : ℝ) 1, ‖TauCeti.W1p.gradient (u t)‖ ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ ‖TauCeti.W1p.gradient (u t)‖ ^ 2
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    ((((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      hu_contOn).congr fun t _ ↦ (TauCeti.W1p.gradientL_apply (u t)).symm).norm).pow 2
  have hf0 : 0 < f 0 := by
    change 0 < ‖TauCeti.W1p.gradient (u 0)‖ ^ 2
    rw [hu_init]
    exact hu₀_grad_norm_pos
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousOn_iff.mp hf_cont 0
    (left_mem_Icc.mpr zero_le_one) (f 0 / 2) (half_pos hf0)
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη_lt1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hf_int1 : IntegrableOn f (Ioo 0 1) volume :=
    (hf_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hf_intη : IntegrableOn f (Ioo 0 η) volume :=
    hf_int1.mono_set (Ioo_subset_Ioo_right hη_lt1.le)
  have h1 : ∫ t in Ioo 0 η, (f 0 / 2) ≤ ∫ t in Ioo 0 η, f t := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      hf_intη measurableSet_Ioo fun t ht ↦ ?_
    have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hη_lt1.le⟩
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le ((min_le_left _ _).trans (by linarith))
    have habs := hδ_bd t htIcc hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at habs
    linarith
  have h2 : ∫ t in Ioo 0 η, f t ≤ ∫ t in Ioo 0 1, f t :=
    setIntegral_mono_set hf_int1 (.of_forall fun t ↦ sq_nonneg _)
      (Eventually.of_forall fun _ ht ↦ Ioo_subset_Ioo_right hη_lt1.le ht)
  have hconst : ∫ _ in Ioo 0 η, (f 0 / 2) = η * (f 0 / 2) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hη_pos.le, smul_eq_mul]
  linarith [mul_pos hη_pos (half_pos hf0)]

private lemma witness3d_dissipation_pos
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {D : Fin 2 → Fin 2 → ℝ} (hD_one : ∀ i j : Fin 2, i ≠ j → D i j = 1)
    {c s : Fin 2 → ℝ → TauCeti.W1p volume Ω 2}
    {m : Fin 2 → ℝ → Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))}
    {w : Fin 2 → C(Icc (0 : ℝ) 1,
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))}
    (hsol_w : IsWeakMaxwellStefanSolution Ω zero_lt_one D
      (fun i ↦ w i ⟨0, left_mem_Icc.mpr zero_le_one⟩) c s m w)
    {u₀ : TauCeti.W1p volume Ω 2}
    {u : ℝ → TauCeti.W1p volume Ω 2}
    (hu_contOn : ContinuousOn u (Icc 0 1))
    (hu_init : u 0 = u₀)
    (hu₀_grad_norm_pos : 0 < ‖TauCeti.W1p.gradient u₀‖ ^ 2)
    (hc0_u : ∀ t ∈ Icc (0 : ℝ) 1, c 0 t = u t)
    (hm_cont : ∀ i, Continuous (m i))
    (hc_bd : ∀ (i : Fin 2) (t : ℝ),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        1 / 4 ≤ TauCeti.W1p.value (c i t) x ∧ TauCeti.W1p.value (c i t) x ≤ 3 / 4)
    (hc_sum : ∀ t : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      ∑ i : Fin 2, TauCeti.W1p.value (c i t) x = 1)
    (hflux : ∀ t : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
      IsMaxwellStefanFlux D (fun i ↦ TauCeti.W1p.value (c i t) x)
        (fun i ↦ TauCeti.W1p.gradient (s i t) x) (fun i ↦ m i t x))
    (hm_sqrt_grad : ∀ (i : Fin 2) (t : ℝ),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x = -TauCeti.W1p.gradient (c i t) x) :
    0 < (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
      ∫ t in Ioo 0 1, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        let u_vel : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
          fun k τ y ↦ if TauCeti.W1p.value (c k τ) y = 0 then 0
            else (Real.sqrt (TauCeti.W1p.value (c k τ) y))⁻¹ • m k τ y
        (TauCeti.W1p.value (c i t) x * TauCeti.W1p.value (c j t) x / D i j) *
          ‖u_vel i t x - u_vel j t x‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have hid_m := theorem_2_entropy_identity_of_m hΩ.isBounded hsol_w
    (right_mem_Ioc.mpr zero_lt_one)
  have hid_u := theorem_2_entropy_identity hΩ.isBounded hsol_w
    (right_mem_Ioc.mpr zero_lt_one)
  have heq_diss :
      ((1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∫ t in Ioo 0 1, ∫ x in ↑Ω,
          let u_vel : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
            fun k τ y ↦ if TauCeti.W1p.value (c k τ) y = 0 then 0
              else (Real.sqrt (TauCeti.W1p.value (c k τ) y))⁻¹ • m k τ y
          (TauCeti.W1p.value (c i t) x * TauCeti.W1p.value (c j t) x / D i j) *
            ‖u_vel i t x - u_vel j t x‖ ^ 2) =
      (1 / 2 : ℝ) * ∫ t in Ioo 0 1, ∫ x in ↑Ω,
        ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) *
          ‖Real.sqrt (TauCeti.W1p.value (c j t) x) • m i t x -
            Real.sqrt (TauCeti.W1p.value (c i t) x) • m j t x‖ ^ 2 := by
    dsimp only at hid_u ⊢
    exact add_left_cancel (hid_u.trans hid_m.symm)
  have hslice_m : ∀ t : ℝ,
      (∫ x in ↑Ω, ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) *
        ‖Real.sqrt (TauCeti.W1p.value (c j t) x) • m i t x -
          Real.sqrt (TauCeti.W1p.value (c i t) x) • m j t x‖ ^ 2) =
      2 * ∑ i : Fin 2, ‖m i t‖ ^ 2 := fun t ↦ by
    have heq_x : (∫ x in ↑Ω, ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) *
          ‖Real.sqrt (TauCeti.W1p.value (c j t) x) • m i t x -
            Real.sqrt (TauCeti.W1p.value (c i t) x) • m j t x‖ ^ 2) =
        ∫ x in ↑Ω, 2 * ∑ i : Fin 2, ‖m i t x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr fun i ↦ hc_bd i t, hc_sum t, hflux t] with
          x hx_bd hx_sum hx_flux
      calc ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) *
            ‖Real.sqrt (TauCeti.W1p.value (c j t) x) • m i t x -
              Real.sqrt (TauCeti.W1p.value (c i t) x) • m j t x‖ ^ 2
          = ∑ i, ∑ j ∈ Finset.univ.erase i,
              ‖Real.sqrt (TauCeti.W1p.value (c j t) x) • m i t x -
                Real.sqrt (TauCeti.W1p.value (c i t) x) • m j t x‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
              rw [hD_one i j (Finset.mem_erase.mp hj).1.symm, div_one, one_mul]
        _ = 2 * ∑ i : Fin 2, ‖m i t x‖ ^ 2 :=
            sum_norm_sub_sq_eq_of_constraint (fun i ↦ by linarith [(hx_bd i).1])
              hx_sum hx_flux.constraint
    rw [heq_x, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ (Lp.memLp (m i t)).integrable_norm_pow two_ne_zero]
    simp_rw [Lp.integral_norm_sq_eq_norm_sq]
  have hle_slice : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * ‖TauCeti.W1p.gradient (u t)‖ ^ 2 ≤ 2 * ∑ i : Fin 2, ‖m i t‖ ^ 2 := fun t ht ↦ by
    have h0 : ‖TauCeti.W1p.gradient (u t)‖ ^ 2 ≤ ‖m 0 t‖ ^ 2 := by
      rw [← hc0_u t ht, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_mono_ae
        ((Lp.memLp (TauCeti.W1p.gradient (c 0 t))).integrable_norm_pow two_ne_zero)
        ((Lp.memLp (m 0 t)).integrable_norm_pow two_ne_zero) ?_
      filter_upwards [hc_bd 0 t, hm_sqrt_grad 0 t] with x hcx hmx
      have hneg : TauCeti.W1p.gradient (c 0 t) x =
          -(Real.sqrt (TauCeti.W1p.value (c 0 t) x) • m 0 t x) := by
        rw [hmx, neg_neg]
      rw [hneg, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsq_le : Real.sqrt (TauCeti.W1p.value (c 0 t) x) ≤ 1 :=
        (Real.sqrt_le_sqrt (by linarith [hcx.2])).trans_eq Real.sqrt_one
      exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) hsq_le) 2
    have h1 : ‖m 0 t‖ ^ 2 ≤ ∑ i : Fin 2, ‖m i t‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖m i t‖) (Finset.mem_univ 0)
    linarith
  have hf_pos := witness3d_integral_grad_sq_pos hu_contOn hu_init hu₀_grad_norm_pos
  have hf_cont : ContinuousOn (fun t ↦ ‖TauCeti.W1p.gradient (u t)‖ ^ 2) (Icc 0 1) :=
    ((((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      hu_contOn).congr fun t _ ↦ (TauCeti.W1p.gradientL_apply (u t)).symm).norm).pow 2
  have hf_int1 : IntegrableOn (fun t ↦ ‖TauCeti.W1p.gradient (u t)‖ ^ 2) (Ioo 0 1) volume :=
    (hf_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hm_cont_sum : Continuous (fun t ↦ 2 * ∑ i : Fin 2, ‖m i t‖ ^ 2) := by
    simp_rw [Fin.sum_univ_two]
    exact continuous_const.mul (((hm_cont 0).norm.pow 2).add ((hm_cont 1).norm.pow 2))
  have hm_int : IntegrableOn (fun t ↦ 2 * ∑ i : Fin 2, ‖m i t‖ ^ 2) (Ioo 0 1) volume :=
    hm_cont_sum.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlow_diss : (∫ t in Ioo 0 1, ‖TauCeti.W1p.gradient (u t)‖ ^ 2) ≤
      (1 / 2 : ℝ) * ∫ t in Ioo 0 1, ∫ x in ↑Ω,
        ∑ i, ∑ j ∈ Finset.univ.erase i, (1 / D i j) *
          ‖Real.sqrt (TauCeti.W1p.value (c j t) x) • m i t x -
            Real.sqrt (TauCeti.W1p.value (c i t) x) • m j t x‖ ^ 2 := by
    simp_rw [hslice_m]
    rw [← integral_const_mul]
    refine setIntegral_mono_on hf_int1 (hm_int.const_mul (1 / 2 : ℝ)) measurableSet_Ioo
      fun t ht ↦ ?_
    linarith [hle_slice t (Ioo_subset_Icc_self ht)]
  rw [heq_diss]
  exact hf_pos.trans_le hlow_diss

/-- On the smooth bounded 3D Euclidean unit ball `Ω = B(0, 1) ⊂ ℝ³` with `n = 2`, `T = 1`, and
binary diffusion coefficients `D₀₁ = D₁₀ = 1`, there exists a genuine non-constant weak
solution satisfying `IsWeakMaxwellStefanSolution`, nonzero regularized flux `m ≠ 0`, strictly
positive entropy dissipation, and strict Boltzmann entropy decay `H(c(1)) < H(c⁰)`. -/
theorem exists_nondegenerate_weak_solution_3d :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let D : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
    ∃ (c₀ : Fin 2 → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
      (c s : Fin 2 → ℝ → TauCeti.W1p volume Ω 2)
      (m : Fin 2 → ℝ → Lp (EuclideanSpace ℝ (Fin 3)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
      (w : Fin 2 → C(Icc 0 1, Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))),
      IsWeakMaxwellStefanSolution Ω zero_lt_one D c₀ c s m w ∧
      m ≠ 0 ∧
      (0 < (1 / 2 : ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∫ t in Ioo 0 1, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          let u : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
            fun k τ y ↦ if TauCeti.W1p.value (c k τ) y = 0 then 0
              else (Real.sqrt (TauCeti.W1p.value (c k τ) y))⁻¹ • m k τ y
          (TauCeti.W1p.value (c i t) x * TauCeti.W1p.value (c j t) x / D i j) *
            ‖u i t x - u j t x‖ ^ 2) ∧
      boltzmannEntropy Ω (fun i ↦ w i ⟨1, right_mem_Icc.mpr zero_le_one⟩) <
        boltzmannEntropy Ω c₀ := by
  intro Ω D
  have hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 3))) :=
    isSmoothBoundedDomain_ball 0 zero_lt_one
  have := isFiniteMeasure_ball3D
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨u₀, hu₀_bd, hu₀_grad_norm_pos⟩ := witness3d_initial_data Ω rfl hΩ
  obtain ⟨u, u', hsol, _⟩ := exists_linearNeumannParabolic_H1H_C0V (by decide : 1 ≤ 3) hΩ
    zero_lt_one zero_lt_one u₀ (MemLp.zero)
  obtain ⟨hu_contOn, hu_init, _, _, _⟩ := isLinearNeumannParabolicSolution_iff.mp hsol
  have hu_bd := witness3d_u_bounds hΩ hsol hu₀_bd
  obtain ⟨K, hK⟩ := exists_bound_deriv_sqrtBump
  let p : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  let c : Fin 2 → ℝ → TauCeti.W1p volume Ω 2 :=
    ![fun t ↦ u (p t), fun t ↦ TauCeti.W1p.const 1 - u (p t)]
  let s : Fin 2 → ℝ → TauCeti.W1p volume Ω 2 := fun i t ↦
    TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top contDiff_sqrtBump hK sqrtBump_zero (c i t)
  let m : Fin 2 → ℝ → Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ :=
    fun i t ↦ (-2 : ℝ) • TauCeti.W1p.gradient (s i t)
  have hc_cont : ∀ i, Continuous (c i) := fun i ↦ by
    have hu_cont : Continuous (fun t ↦ u (p t)) :=
      hu_contOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (p t).2
    fin_cases i
    · exact hu_cont
    · exact continuous_const.sub hu_cont
  have hs_cont : ∀ i, Continuous (s i) := fun i ↦
    (continuous_w1p_contDiffComp Ω contDiff_sqrtBump hK sqrtBump_zero).comp (hc_cont i)
  have hm_cont : ∀ i, Continuous (m i) := fun i ↦
    (((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp
      (hs_cont i)).congr fun t ↦ TauCeti.W1p.gradientL_apply (s i t)).const_smul (-2 : ℝ)
  have hc1_val : ∀ t, TauCeti.W1p.value (c 1 t) = Lp.const 2 μΩ 1 - TauCeti.W1p.value (c 0 t) :=
    fun t ↦ by
      dsimp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.value_const]
  have hc1_ae : ∀ t, ∀ᵐ x ∂μΩ, TauCeti.W1p.value (c 1 t) x = 1 - TauCeti.W1p.value (c 0 t) x :=
    fun t ↦ by
      filter_upwards [Lp.coeFn_sub (Lp.const 2 μΩ (1 : ℝ)) (TauCeti.W1p.value (c 0 t)),
        Lp.coeFn_const 2 μΩ (1 : ℝ)] with x hsub h1
      rw [hc1_val t, hsub, Pi.sub_apply, h1, Function.const_apply]
  have hc_bd : ∀ (i : Fin 2) (t : ℝ), ∀ᵐ x ∂μΩ,
      1 / 4 ≤ TauCeti.W1p.value (c i t) x ∧ TauCeti.W1p.value (c i t) x ≤ 3 / 4 := fun i t ↦ by
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · exact hu_bd (p t) (p t).2
    · filter_upwards [hu_bd (p t) (p t).2, hc1_ae t] with x hx h1
      rw [h1]
      dsimp only [c, Matrix.cons_val_zero]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hc_sum : ∀ t : ℝ, ∀ᵐ x ∂μΩ, ∑ i : Fin 2, TauCeti.W1p.value (c i t) x = 1 := fun t ↦ by
    filter_upwards [hc1_ae t] with x h1
    rw [Fin.sum_univ_two, h1]
    ring
  have hs_val : ∀ (i : Fin 2) (t : ℝ), ∀ᵐ x ∂μΩ,
      TauCeti.W1p.value (s i t) x = Real.sqrt (TauCeti.W1p.value (c i t) x) := fun i t ↦ by
    filter_upwards [hc_bd i t, TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top
      contDiff_sqrtBump hK sqrtBump_zero (c i t)] with x hcx hsx
    rw [hsx, sqrtBump_eq_sqrt (by linarith [hcx.1]) (by linarith [hcx.2])]
  have hm_sqrt_grad : ∀ (i : Fin 2) (t : ℝ), ∀ᵐ x ∂μΩ,
      Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x = -TauCeti.W1p.gradient (c i t) x :=
    fun i t ↦ by
      filter_upwards [hc_bd i t,
        Lp.coeFn_smul (-2 : ℝ) (TauCeti.W1p.gradient (s i t)),
        TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top contDiff_sqrtBump hK
          sqrtBump_zero (c i t)] with x hcx hsm hgs
      have hpos : 0 < Real.sqrt (TauCeti.W1p.value (c i t) x) :=
        Real.sqrt_pos.mpr (by linarith [hcx.1])
      have hder : deriv sqrtBump (TauCeti.W1p.value (c i t) x) =
          (2 * Real.sqrt (TauCeti.W1p.value (c i t) x))⁻¹ :=
        deriv_sqrtBump_eq (by linarith [hcx.1]) (by linarith [hcx.2])
      dsimp only [m]
      rw [hsm, Pi.smul_apply, hgs, hder, smul_smul, smul_smul,
        show Real.sqrt (TauCeti.W1p.value (c i t) x) * (-2 : ℝ) *
            (2 * Real.sqrt (TauCeti.W1p.value (c i t) x))⁻¹ = -1 by
          field_simp [hpos.ne'], neg_one_smul]
  have hc1_grad : ∀ t : ℝ, ∀ᵐ x ∂μΩ,
      TauCeti.W1p.gradient (c 1 t) x = -TauCeti.W1p.gradient (c 0 t) x := fun t ↦ by
    have hg : TauCeti.W1p.gradient (c 1 t) = -TauCeti.W1p.gradient (c 0 t) := by
      dsimp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradient_const, zero_sub, TauCeti.W1p.gradientL_apply]
    filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient (c 0 t))] with x hneg
    rw [hg, hneg, Pi.neg_apply]
  have hflux : ∀ t : ℝ, ∀ᵐ x ∂μΩ,
      IsMaxwellStefanFlux D (fun i ↦ TauCeti.W1p.value (c i t) x)
        (fun i ↦ TauCeti.W1p.gradient (s i t) x) (fun i ↦ m i t x) := fun t ↦
    witness3d_flux_ae rfl rfl (fun i ↦ rfl) (hc_sum t) (fun i ↦ hc_bd i t)
      (fun i ↦ hs_val i t) (fun i ↦ hm_sqrt_grad i t) (hc1_grad t)
  have hweak : ∀ (i : Fin 2) (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ), ContDiff ℝ 1 φ →
      (∃ a b, 0 < a ∧ a ≤ b ∧ b < 1 ∧ ∀ x t, t ∉ Icc a b → φ (x, t) = 0) →
      (∫ t in Ioo 0 1, ∫ x in ↑Ω,
        TauCeti.W1p.value (c i t) x * deriv (fun τ ↦ φ (x, τ)) t) +
      (∫ t in Ioo 0 1, ∫ x in ↑Ω,
        inner ℝ (Real.sqrt (TauCeti.W1p.value (c i t) x) • m i t x)
          (gradient (fun y ↦ φ (y, t)) x)) = 0 := fun i φ hφ hsupp ↦
    witness3d_weak_eq hΩ hsol (fun _ ↦ rfl) (hc_cont 0) hc1_ae hm_sqrt_grad hc1_grad i φ hφ
      hsupp
  have hpde : IsMaxwellStefanWeakPDE Ω 1 D c s m := by
    refine isMaxwellStefanWeakPDE_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hweak⟩
    · exact (isBinaryDiffusionMatrix_iff D).mpr
        ⟨fun {i j} hij ↦ by simp [D, hij], fun {i j} hij ↦ by simp [D, hij, hij.symm]⟩
    · exact fun i ↦ (hc_cont i).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self 2
    · exact fun i ↦ .of_forall fun t ↦ (hc_bd i t).mono fun x hx ↦ by linarith [hx.1]
    · exact .of_forall hc_sum
    · exact fun i ↦ (hs_cont i).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self 2
    · exact fun i ↦ .of_forall fun t ↦ hs_val i t
    · exact fun i ↦ (hm_cont i).aestronglyMeasurable.restrict
    · exact .of_forall hflux
  obtain ⟨w_sol, hsol_w⟩ := IsWeakMaxwellStefanSolution.exists_of_weakPDE (by decide : 1 ≤ 3)
    hΩ zero_lt_one hpde
  let c₀' : Fin 2 → Lp ℝ 2 μΩ := fun i ↦ w_sol i ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hm00 : m 0 0 = 0 := congrFun (congrFun hm0 0) 0
    have hc00 : c 0 0 = u₀ := by
      dsimp only [c, Matrix.cons_val_zero, p]
      rw [projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)]
      exact hu_init
    have hle_norm : ‖TauCeti.W1p.gradient (c 0 0)‖ ^ 2 ≤ ‖m 0 0‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_mono_ae
        ((Lp.memLp (TauCeti.W1p.gradient (c 0 0))).integrable_norm_pow two_ne_zero)
        ((Lp.memLp (m 0 0)).integrable_norm_pow two_ne_zero) ?_
      filter_upwards [hc_bd 0 0, hm_sqrt_grad 0 0] with x hcx hmx
      have hneg : TauCeti.W1p.gradient (c 0 0) x =
          -(Real.sqrt (TauCeti.W1p.value (c 0 0) x) • m 0 0 x) := by
        rw [hmx, neg_neg]
      rw [hneg, norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsq_le : Real.sqrt (TauCeti.W1p.value (c 0 0) x) ≤ 1 :=
        (Real.sqrt_le_sqrt (by linarith [hcx.2])).trans_eq Real.sqrt_one
      exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) hsq_le) 2
    rw [hc00, hm00, norm_zero, zero_pow two_ne_zero] at hle_norm
    linarith
  have hdiss_pos := witness3d_dissipation_pos hΩ (fun i j hij ↦ by simp [D, hij]) hsol_w
    hu_contOn hu_init hu₀_grad_norm_pos
    (fun t ht ↦ by dsimp only [c, Matrix.cons_val_zero, p]; rw [projIcc_of_mem zero_le_one ht])
    hm_cont hc_bd hc_sum hflux hm_sqrt_grad
  refine ⟨hΩ, c₀', c, s, m, w_sol, hsol_w, hm_ne, hdiss_pos, ?_⟩
  have hid := theorem_2_entropy_identity hΩ.isBounded hsol_w (right_mem_Ioc.mpr zero_lt_one)
  exact (lt_add_of_pos_right _ hdiss_pos).trans_eq hid

end Witness3D

end Papers.arxiv_2407_10134
