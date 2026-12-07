module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Melissa M. Stadt, Lena
   Podina, Mohammad Kohandel, Jun Liu, "Denoising Diffusion Restoration Tackles Forward and
   Inverse Problems for the Laplace Operator", arXiv:2402.08563 (v2),
   https://arxiv.org/abs/2402.08563v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2402_08563.LaplaceEigen

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.ZetaValues

/-!
# Fourier Sine Completeness and Explicit Classical Solution to $\Delta v = 1$ on $[0, 1]^2$

This module establishes full $L^2$ / continuous Fourier sine completeness on $[0, 1]$ and
$[0, 1]^2$, completes the general spectral classification of Dirichlet eigenfunctions of the 2D
Laplace operator without assuming separability, and constructs the explicit classical solution $v$
to $\Delta v = 1$ on $(0, 1)^2$, $v|_{\partial\Omega} = 0$, together with its 2D DST mode formula.

## Formalization notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_08563

open Filter MeasureTheory Set Topology
open scoped Real Interval

/-! ### 1. Fourier sine completeness on $[0, 1]$ and $[0, 1]^2$ -/

/-- Fourier sine completeness on $[0, 1]$: any continuous function $h \in C([0, 1])$ whose
sine projections vanish for all $n \ge 1$ vanishes identically on $[0, 1]$. -/
theorem eqOn_zero_of_forall_dst1D_eq_zero {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Icc (0 : ℝ) 1))
    (h0 : ∀ n : ℕ, 0 < n → (∫ x in (0 : ℝ)..1, h x * eigenfunction1D n x) = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, h x = 0 := by
  have hHp : ContinuousOn (fun x : ℝ ↦ (h x : ℂ)) (Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hh_cont
  have hHn : ContinuousOn (fun x : ℝ ↦ -(h (-x) : ℂ)) (Icc (-1 : ℝ) 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (hh_cont.comp continuous_neg.continuousOn
      fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)).neg
  let H : ℝ → ℂ := fun x ↦ (Icc (0 : ℝ) 1).indicator (fun y ↦ (h y : ℂ)) x +
    (Ico (-1 : ℝ) 0).indicator (fun y ↦ -(h (-y) : ℂ)) x
  have hHi : Integrable H volume := (hHp.integrableOn_Icc.integrable_indicator
    measurableSet_Icc).add ((hHn.integrableOn_Icc.mono_set
      Ico_subset_Icc_self).integrable_indicator measurableSet_Ico)
  have hHop : ∀ x ∈ Ioo (0 : ℝ) 1, H x = (h x : ℂ) := fun x hx ↦ by
    have hn : x ∉ Ico (-1 : ℝ) 0 := fun h' ↦ by linarith [h'.2, hx.1]
    simp [H, Ioo_subset_Icc_self hx, hn]
  have hHon : ∀ x ∈ Ioo (-1 : ℝ) 0, H x = -(h (-x) : ℂ) := fun x hx ↦ by
    have hn : x ∉ Icc (0 : ℝ) 1 := fun h' ↦ by linarith [h'.1, hx.2]
    simp [H, hn, Ioo_subset_Ico_self hx]
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hfc : ∀ n : ℤ, fourierCoeffOn hab H n = 0 := by
    intro n; rw [fourierCoeffOn_eq_integral, show (1 : ℝ) - -1 = 2 by norm_num]
    let e : ℝ → ℂ := fun x ↦ fourier (-n) (x : AddCircle (2 : ℝ))
    have hec : Continuous e :=
      (map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' (2 : ℝ))
    have heH := hHi.bdd_mul hec.aestronglyMeasurable (c := 1)
      (ae_of_all _ fun x ↦ by dsimp only [e]; rw [fourier_apply, Circle.norm_coe])
    have hneg : (∫ x in (-1 : ℝ)..0, e x * H x) = ∫ x in (0 : ℝ)..1, e (-x) * -(h x : ℂ) := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx ↦ by rw [hHon x hx],
        show (∫ x in (-1 : ℝ)..0, e x * -(h (-x) : ℂ)) =
          ∫ x in -(1 : ℝ)..-(0 : ℝ), e (-(-x)) * -(h (-x) : ℂ) from by simp,
        intervalIntegral.integral_comp_neg (f := fun t ↦ e (-t) * -(h t : ℂ))]; simp
    have hpos : (∫ x in (0 : ℝ)..1, e x * H x) = ∫ x in (0 : ℝ)..1, e x * (h x : ℂ) :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx ↦ by rw [hHop x hx]
    have hc1 : ContinuousOn (fun x ↦ e (-x) * -(h x : ℂ)) (Icc (0 : ℝ) 1) := fun x hx ↦
      (hec.comp continuous_neg).continuousAt.continuousWithinAt.mul (hHp x hx).neg
    have hc2 : ContinuousOn (fun x ↦ e x * (h x : ℂ)) (Icc (0 : ℝ) 1) := fun x hx ↦
      hec.continuousAt.continuousWithinAt.mul (hHp x hx)
    have hcomb : (∫ x in (-1 : ℝ)..1, e x • H x) =
        ∫ x in (0 : ℝ)..1, (e x - e (-x)) * (h x : ℂ) := by
      simp_rw [smul_eq_mul]
      rw [← intervalIntegral.integral_add_adjacent_intervals heH.intervalIntegrable
        heH.intervalIntegrable, hneg, hpos, ← intervalIntegral.integral_add
        (hc1.intervalIntegrable_of_Icc (by norm_num)) (hc2.intervalIntegrable_of_Icc (by norm_num))]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    have hsin : ∀ x : ℝ, (e x - e (-x)) * (h x : ℂ) =
        (-2 * Complex.I) * ((h x * Real.sin ((n : ℝ) * Real.pi * x) : ℝ) : ℂ) := fun x ↦ by
      dsimp only [e]; rw [fourier_coe_apply, fourier_coe_apply]
      have h1 := Complex.exp_mul_I (-((n : ℂ) * ↑Real.pi * ↑x))
      rw [neg_mul] at h1
      rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑(2 : ℝ) =
            -((n : ℂ) * ↑Real.pi * ↑x * Complex.I) by push_cast; ring,
          show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-n) * ↑(-x) / ↑(2 : ℝ) =
            ((n : ℂ) * ↑Real.pi * ↑x) * Complex.I by push_cast; ring,
          h1, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    rw [hcomb]; simp_rw [hsin, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
    have hreal : (∫ x in (0 : ℝ)..1, h x * Real.sin ((n : ℝ) * Real.pi * x)) = 0 := by
      rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩ <;> rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simpa [eigenfunction1D_def] using h0 k hk
      · simp
      · rw [show (fun x : ℝ ↦ h x * Real.sin (((-(k : ℤ) : ℤ) : ℝ) * Real.pi * x)) =
            fun x : ℝ ↦ -(h x * eigenfunction1D k x) from funext fun x ↦ by
          rw [eigenfunction1D_def]; push_cast
          rw [show -(k : ℝ) * Real.pi * x = -((k : ℝ) * Real.pi * x) by ring, Real.sin_neg]; ring,
          intervalIntegral.integral_neg, h0 k hk, neg_zero]
    rw [hreal]; simp
  rcases isCompact_Icc.exists_bound_of_continuousOn hh_cont with ⟨M, hM⟩
  have hLp : MemLp H 2 (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    refine MemLp.of_bound hHi.aestronglyMeasurable.restrict (max M 0) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; refine ae_of_all _ fun x hx ↦ ?_
    by_cases hx0 : 0 ≤ x
    · have hn : x ∉ Ico (-1 : ℝ) 0 := fun h' ↦ by linarith [h'.2]
      simpa [H, show x ∈ Icc (0 : ℝ) 1 from ⟨hx0, hx.2⟩, hn] using
        (hM x ⟨hx0, hx.2⟩).trans (le_max_left M 0)
    · have hn : x ∉ Icc (0 : ℝ) 1 := fun h' ↦ hx0 h'.1
      simpa [H, hn, show x ∈ Ico (-1 : ℝ) 0 from ⟨hx.1.le, not_le.mp hx0⟩] using
        (hM (-x) ⟨by linarith, by linarith [hx.1]⟩).trans (le_max_left M 0)
  have hP := tsum_sq_fourierCoeffOn hab hLp
  simp_rw [hfc, norm_zero, sq, mul_zero, tsum_zero] at hP
  have hHz : (∫ x in (-1 : ℝ)..1, ‖H x‖ ^ 2) = 0 := by
    simpa [sq] using (smul_eq_zero.mp hP.symm).resolve_left (by norm_num : ((1 : ℝ) - -1)⁻¹ ≠ 0)
  have hsq : IntegrableOn (fun x ↦ ‖H x‖ ^ 2) (Ioc (-1 : ℝ) 1) volume := hLp.norm.integrable_sq
  have h01n : (∫ x in (0 : ℝ)..1, ‖H x‖ ^ 2) = 0 := by
    have hadd := (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (a := (-1 : ℝ)) (b := 0) (by norm_num)).mpr
        (hsq.mono_set (Ioc_subset_Ioc le_rfl (by norm_num))))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (a := 0) (b := 1) (by norm_num)).mpr
        (hsq.mono_set (Ioc_subset_Ioc (by norm_num) le_rfl)))).trans hHz
    linarith [intervalIntegral.integral_nonneg (μ := volume) (a := (-1 : ℝ)) (b := 0) (by norm_num)
      (fun x _ ↦ sq_nonneg ‖H x‖), intervalIntegral.integral_nonneg (μ := volume) (a := (0 : ℝ))
      (b := 1) (by norm_num) (fun x _ ↦ sq_nonneg ‖H x‖)]
  have h01 : (∫ x in (0 : ℝ)..1, (h x) ^ 2) = 0 := by
    refine (intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx ↦ ?_).trans h01n
    rw [hHop x hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hae : (fun x : ℝ ↦ (h x) ^ 2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    have hiff := intervalIntegral.integral_eq_zero_iff_of_nonneg_ae (μ := volume) (a := (0 : ℝ))
      (b := 1) (f := fun x : ℝ ↦ (h x) ^ 2) (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((hh_cont.pow 2).intervalIntegrable_of_Icc (by norm_num))
    rw [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0), union_empty,
      Measure.restrict_congr_set Ioc_ae_eq_Icc] at hiff
    exact hiff.mp h01
  exact fun x hx ↦ sq_eq_zero_iff.mp (Measure.eqOn_of_ae_eq hae (hh_cont.pow 2)
    continuousOn_const (by rw [interior_Icc, closure_Ioo zero_ne_one]) hx)

private lemma integral_swap_unitSquare_aux {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g unitSquare) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g (x, y)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g (x, y) := by
  have hp : Integrable g
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hg.integrableOn_compact isCompact_unitSquare).mono_set
      (by rw [unitSquare_def]; exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact MeasureTheory.integral_integral_swap hp

/-- Fourier sine completeness on $[0, 1]^2$: any continuous function $u \in C([0, 1]^2)$ whose
2D DST coefficients vanish for all $n, m \ge 1$ vanishes identically on $[0, 1]^2$. -/
theorem eqOn_zero_of_forall_dst2D_eq_zero {u : ℝ × ℝ → ℝ} (hu_cont : ContinuousOn u unitSquare)
    (h0 : ∀ n m : ℕ, 0 < n → 0 < m → dst2D u n m = 0) : ∀ p ∈ unitSquare, u p = 0 := by
  rcases isCompact_unitSquare.exists_bound_of_continuousOn hu_cont with ⟨M, hM⟩
  have hxz : ∀ (n : ℕ) (y : ℝ), 0 < n → y ∈ Icc (0 : ℝ) 1 →
      (∫ x in (0 : ℝ)..1, u (x, y) * eigenfunction1D n x) = 0 := fun n y hn hy ↦ by
    let F : ℝ → ℝ → ℝ := fun y' x ↦ u (x, y') * eigenfunction1D n x
    have hgc : ContinuousOn (fun y' ↦ ∫ x in (0 : ℝ)..1, F y' x) (Icc (0 : ℝ) 1) := fun y₀ hy₀ ↦
      intervalIntegral.continuousWithinAt_of_dominated_interval (F := F) (bound := fun _ ↦ M)
        (by rw [eventually_nhdsWithin_iff]; refine Eventually.of_forall fun y' hy' ↦ ?_
            rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
            exact (((hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
              mem_unitSquare_iff.mpr ⟨hx, hy'⟩).mul
              (contDiff_eigenfunction1D n).continuous.continuousOn).mono
              Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (by rw [eventually_nhdsWithin_iff]; refine Eventually.of_forall fun y' hy' ↦
              ae_of_all _ fun x hx ↦ ?_
            rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
            have hMxy : |u (x, y')| ≤ M := by
              simpa [Real.norm_eq_abs] using
                hM (x, y') (mem_unitSquare_iff.mpr ⟨Ioc_subset_Icc_self hx, hy'⟩)
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, eigenfunction1D_def]
            exact (mul_le_mul hMxy (Real.abs_sin_le_one _) (abs_nonneg _)
              ((abs_nonneg _).trans hMxy)).trans_eq (mul_one M))
        intervalIntegrable_const
        (by refine ae_of_all _ fun x hx ↦ ?_; rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
            exact ((hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' ↦
              mem_unitSquare_iff.mpr ⟨Ioc_subset_Icc_self hx, hy'⟩).mul
              continuousOn_const).continuousWithinAt hy₀)
    refine eqOn_zero_of_forall_dst1D_eq_zero hgc (fun m hm ↦ ?_) y hy
    simp_rw [show ∀ y' : ℝ, (∫ x in (0 : ℝ)..1, F y' x) * eigenfunction1D m y' =
      ∫ x in (0 : ℝ)..1, u (x, y') * eigenfunction2D n m (x, y') from fun y' ↦ by
        rw [← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun x _ ↦ by
          rw [eigenfunction2D_eq_mul_eigenfunction1D]; ring]
    rw [← integral_swap_unitSquare_aux (g := fun p ↦ u p * eigenfunction2D n m p)
      (hu_cont.mul (contDiff_eigenfunction2D n m).continuous.continuousOn), ← dst2D_def]
    exact h0 n m hn hm
  rintro ⟨x, y⟩ hp; have hp' := mem_unitSquare_iff.mp hp
  exact eqOn_zero_of_forall_dst1D_eq_zero (hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
    fun x' hx' ↦ mem_unitSquare_iff.mpr ⟨hx', hp'.2⟩) (fun n hn ↦ hxz n y hn hp'.2) x hp'.1

/-- General spectral discreteness (Proposition 1): any nontrivial $C^2([0, 1]^2)$ Dirichlet
eigenfunction solving $\Delta u = \mu u$ has $\mu = \lambda_{n,m}$ for some $n, m \ge 1$. -/
theorem prop_eigenpow_classification_general {u : ℝ × ℝ → ℝ} {μ : ℝ}
    (hu_cd : ContDiffOn ℝ 2 u unitSquare) (hu_bd : IsDirichletZero u)
    (hlap : ∀ p ∈ unitSquareInterior, laplacian2D u p = μ * u p)
    (hne : ∃ p ∈ unitSquare, u p ≠ 0) : ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ μ = eigenvalue2D n m := by
  by_contra hnone; push Not at hnone
  have hdst0 : ∀ n m : ℕ, 0 < n → 0 < m → dst2D u n m = 0 := fun n m hn hm ↦ by
    by_contra hne_dst
    exact hnone n m hn hm (prop_eigenpow_eigenvalue_of_dst2D_ne_zero hu_cd hu_bd hlap hne_dst)
  rcases hne with ⟨p, hp, hup⟩
  exact hup (eqOn_zero_of_forall_dst2D_eq_zero hu_cd.continuousOn hdst0 p hp)

private lemma continuousOn_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) unitSquare) :
    ContinuousOn (fun p ↦ ∑ i ∈ s, f i p) unitSquare := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma dst2D_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) unitSquare) (n m : ℕ) :
    dst2D (fun p ↦ ∑ i ∈ s, f i p) n m = ∑ i ∈ s, dst2D (f i) n m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_cont : ContinuousOn (f a) unitSquare := hf a (Finset.mem_insert_self a s)
    have hs_cont : ContinuousOn (fun p ↦ ∑ i ∈ s, f i p) unitSquare :=
      continuousOn_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [dst2D_add ha_cont hs_cont, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Finite Fourier sine expansion of $C^2([0, 1]^2)$ Dirichlet eigenfunctions (Proposition 1):
any $u \in C^2([0, 1]^2)$ vanishing on $\partial\Omega$ with $\Delta u = \mu u$ on $(0, 1)^2$
and $-\mu \le \pi^2 N^2$ coincides on $[0, 1]^2$ with its truncated 2D DST expansion over
$1 \le n, m \le N$. -/
theorem eqOn_sum_eigenfunction2D_of_isEigenfunction {u : ℝ × ℝ → ℝ} {μ : ℝ}
    (hu_cd : ContDiffOn ℝ 2 u unitSquare) (hu_bd : IsDirichletZero u)
    (hlap : ∀ p ∈ unitSquareInterior, laplacian2D u p = μ * u p)
    {N : ℕ} (hN : -μ ≤ Real.pi ^ 2 * (N : ℝ) ^ 2) :
    ∀ p ∈ unitSquare,
      u p = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        4 * dst2D u n m * eigenfunction2D n m p := by
  let S : ℝ × ℝ → ℝ := fun p ↦
    ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, 4 * dst2D u n m * eigenfunction2D n m p
  let w : ℝ × ℝ → ℝ := fun p ↦ u p - S p
  have hterm_cont : ∀ n m : ℕ, ContinuousOn (fun p ↦ 4 * dst2D u n m * eigenfunction2D n m p)
      unitSquare := fun n m ↦
    continuousOn_const.mul (contDiff_eigenfunction2D n m).continuous.continuousOn
  have hinner_cont : ∀ n : ℕ, ContinuousOn
      (fun p ↦ ∑ m ∈ Finset.Icc 1 N, 4 * dst2D u n m * eigenfunction2D n m p) unitSquare :=
    fun n ↦ continuousOn_finset_sum_aux (Finset.Icc 1 N) _ fun m _ ↦ hterm_cont n m
  have hS_cont : ContinuousOn S unitSquare :=
    continuousOn_finset_sum_aux (Finset.Icc 1 N) _ fun n _ ↦ hinner_cont n
  have hw_cont : ContinuousOn w unitSquare := hu_cd.continuousOn.sub hS_cont
  have hdst_S : ∀ n' m' : ℕ, dst2D S n' m' =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        4 * dst2D u n m * dst2D (eigenfunction2D n m) n' m' := fun n' m' ↦ by
    dsimp only [S]
    rw [dst2D_finset_sum (Finset.Icc 1 N) _ (fun n _ ↦ hinner_cont n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [dst2D_finset_sum (Finset.Icc 1 N) _ (fun m _ ↦ hterm_cont n m)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (fun p ↦ 4 * dst2D u n m * eigenfunction2D n m p) =
        fun p ↦ (4 * dst2D u n m) * eigenfunction2D n m p from funext fun p ↦ rfl,
      dst2D_const_mul]
  have hw_dst : ∀ n' m' : ℕ, 0 < n' → 0 < m' → dst2D w n' m' = 0 := fun n' m' hn' hm' ↦ by
    dsimp only [w]
    rw [dst2D_sub hu_cd.continuousOn hS_cont, hdst_S]
    by_cases hmem : n' ≤ N ∧ m' ≤ N
    · have hn'_mem : n' ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hn', hmem.1⟩
      have hm'_mem : m' ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm', hmem.2⟩
      have hsum : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          4 * dst2D u n m * dst2D (eigenfunction2D n m) n' m') = dst2D u n' m' := by
        rw [Finset.sum_eq_single n'
          (fun n _ hn_ne ↦ Finset.sum_eq_zero fun m _ ↦ by
            rw [dst2D_eigenfunction2D_of_ne (fun h ↦ hn_ne (congrArg Prod.fst h)), mul_zero])
          (fun h ↦ absurd hn'_mem h),
          Finset.sum_eq_single m'
            (fun m _ hm_ne ↦ by
              rw [dst2D_eigenfunction2D_of_ne (fun h ↦ hm_ne (congrArg Prod.snd h)), mul_zero])
            (fun h ↦ absurd hm'_mem h),
          dst2D_eigenfunction2D_self hn' hm']
        ring
      rw [hsum, sub_self]
    · have hS0 : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          4 * dst2D u n m * dst2D (eigenfunction2D n m) n' m') = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun m hm ↦ ?_
        have hne_pair : (n, m) ≠ (n', m') := fun heq ↦ by
          rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
          exact hmem ⟨(Finset.mem_Icc.mp hn).2, (Finset.mem_Icc.mp hm).2⟩
        rw [dst2D_eigenfunction2D_of_ne hne_pair, mul_zero]
      have hu0 : dst2D u n' m' = 0 := by
        by_contra hdst_ne
        have hμ := prop_eigenpow_eigenvalue_of_dst2D_ne_zero hu_cd hu_bd hlap hdst_ne
        rw [eigenvalue2D_eq_neg_pi_sq_mul] at hμ
        have hlt_sq : (N : ℝ) ^ 2 < (n' : ℝ) ^ 2 + (m' : ℝ) ^ 2 := by
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          rcases not_and_or.mp hmem with hn'_gt | hm'_gt
          · have h1 : (N : ℝ) < (n' : ℝ) := by exact_mod_cast Nat.lt_of_not_le hn'_gt
            nlinarith [sq_nonneg (m' : ℝ)]
          · have h1 : (N : ℝ) < (m' : ℝ) := by exact_mod_cast Nat.lt_of_not_le hm'_gt
            nlinarith [sq_nonneg (n' : ℝ)]
        have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
        have hlt_mul : Real.pi ^ 2 * (N : ℝ) ^ 2 <
            Real.pi ^ 2 * ((n' : ℝ) ^ 2 + (m' : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_left hlt_sq hpi2
        linarith
      rw [hu0, hS0, sub_zero]
  intro p hp
  have hwp := eqOn_zero_of_forall_dst2D_eq_zero hw_cont hw_dst p hp
  exact sub_eq_zero.mp hwp

/-- Full spectral and eigenspace characterization of $C^2([0, 1]^2)$ Dirichlet eigenfunctions
(Proposition 1): any nontrivial $u \in C^2([0, 1]^2)$ solving $\Delta u = \mu u$ on $(0, 1)^2$
with $u|_{\partial\Omega} = 0$ satisfies $\mu = \lambda_{n_0, m_0}$ for some $n_0, m_0 \ge 1$ and
belongs to the finite-dimensional span of $\{u_{n,m} : 1 \le n, m \le n_0 + m_0\}$. -/
theorem exists_eigenmode_repr_of_isEigenfunction {u : ℝ × ℝ → ℝ} {μ : ℝ}
    (hu_cd : ContDiffOn ℝ 2 u unitSquare) (hu_bd : IsDirichletZero u)
    (hlap : ∀ p ∈ unitSquareInterior, laplacian2D u p = μ * u p)
    (hne : ∃ p ∈ unitSquare, u p ≠ 0) :
    ∃ n₀ m₀ : ℕ, 0 < n₀ ∧ 0 < m₀ ∧ μ = eigenvalue2D n₀ m₀ ∧
      ∀ p ∈ unitSquare,
        u p = ∑ n ∈ Finset.Icc 1 (n₀ + m₀), ∑ m ∈ Finset.Icc 1 (n₀ + m₀),
          4 * dst2D u n m * eigenfunction2D n m p := by
  rcases prop_eigenpow_classification_general hu_cd hu_bd hlap hne with ⟨n₀, m₀, hn₀, hm₀, hμ⟩
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg n₀
  have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  have hsq : (n₀ : ℝ) ^ 2 + (m₀ : ℝ) ^ 2 ≤ ((n₀ + m₀ : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hN : -μ ≤ Real.pi ^ 2 * ((n₀ + m₀ : ℕ) : ℝ) ^ 2 := by
    rw [hμ, eigenvalue2D_eq_neg_pi_sq_mul, neg_neg]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg Real.pi)
  exact ⟨n₀, m₀, hn₀, hm₀, hμ,
    eqOn_sum_eigenfunction2D_of_isEigenfunction hu_cd hu_bd hlap hN⟩

/-! ### 2. Fourier sine series of $\frac{1}{2} x(1 - x)$ and explicit solution to $\Delta v = 1$ -/

private lemma eval_bernoulli_three (y : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 3)).eval y =
      y ^ 3 - (3 / 2 : ℝ) * y ^ 2 + (1 / 2 : ℝ) * y := by
  rw [Polynomial.bernoulli_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.map_add,
    Polynomial.map_monomial, Polynomial.eval_add, Polynomial.eval_monomial, eq_ratCast]
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide), bernoulli_zero, bernoulli_one,
    bernoulli_two]
  norm_num; ring

/-- Exact Fourier sine series on $[0, 1]$:
$\sum_{k=0}^\infty \frac{4}{\pi^3 (2k+1)^3} \sin((2k+1)\pi x) = \frac{1}{2} x(1 - x)$. -/
theorem hasSum_sin_odd_cube_eq_half_sub_sq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ (4 / (Real.pi ^ 3 * ((2 * k + 1 : ℕ) : ℝ) ^ 3)) *
      Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x)) ((1 / 2 : ℝ) * x * (1 - x)) := by
  have hadd := (hasSum_one_div_nat_pow_mul_sin (by decide : (1 : ℕ) ≠ 0)
    (⟨by linarith [hx.1], by linarith [hx.2]⟩ : x / 2 ∈ Icc (0 : ℝ) 1)).add
    (hasSum_one_div_nat_pow_mul_sin (by decide : (1 : ℕ) ≠ 0)
      (⟨by linarith [hx.2], by linarith [hx.1]⟩ : (1 - x) / 2 ∈ Icc (0 : ℝ) 1))
  have hrhs : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1 + 1) / 2 /
      ((Nat.factorial (2 * 1 + 1) : ℕ) : ℝ) * ((Polynomial.map (algebraMap ℚ ℝ)
        (Polynomial.bernoulli (2 * 1 + 1))).eval (x / 2) + (Polynomial.map (algebraMap ℚ ℝ)
        (Polynomial.bernoulli (2 * 1 + 1))).eval ((1 - x) / 2)) =
      (Real.pi ^ 3 / 4) * x * (1 - x) := by
    rw [show 2 * 1 + 1 = 3 by decide, eval_bernoulli_three, eval_bernoulli_three]
    norm_num [Nat.factorial]; ring
  rw [← mul_add, hrhs] at hadd
  simp_rw [show ∀ n : ℕ, 1 / (n : ℝ) ^ (2 * 1 + 1) * Real.sin (2 * Real.pi * (n : ℝ) * (x / 2)) +
      1 / (n : ℝ) ^ (2 * 1 + 1) * Real.sin (2 * Real.pi * (n : ℝ) * ((1 - x) / 2)) =
      (1 - (-1 : ℝ) ^ n) / (n : ℝ) ^ 3 * Real.sin ((n : ℝ) * Real.pi * x) from fun n ↦ by
    rw [show 2 * Real.pi * (n : ℝ) * (x / 2) = (n : ℝ) * Real.pi * x by ring,
        show 2 * Real.pi * (n : ℝ) * ((1 - x) / 2) = (n : ℝ) * Real.pi - (n : ℝ) * Real.pi * x
          by ring, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; norm_num; ring] at hadd
  have hodd : HasSum (fun k : ℕ ↦ (2 / ((2 * k + 1 : ℕ) : ℝ) ^ 3) *
      Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x)) ((Real.pi ^ 3 / 4) * x * (1 - x)) := by
    have heven : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1),
        (1 - (-1 : ℝ) ^ n) / (n : ℝ) ^ 3 * Real.sin ((n : ℝ) * Real.pi * x) = 0 := fun n hn ↦ by
      rw [Set.mem_range, not_exists] at hn
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by ring, pow_mul]; norm_num
      · exact False.elim (hn k rfl)
    refine (Function.Injective.hasSum_iff (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
      heven).mpr hadd |>.congr_fun fun k ↦ by
      dsimp only [Function.comp_apply]; rw [pow_add, pow_mul, neg_one_sq]; ring
  rw [show (1 / 2 : ℝ) * x * (1 - x) = (2 / Real.pi ^ 3) * ((Real.pi ^ 3 / 4) * x * (1 - x)) by
    field_simp [Real.pi_pos.ne']; ring]
  exact (hodd.mul_left _).congr_fun fun k ↦ by ring

/-- The $k$-th Fourier sine-hyperbolic mode in the explicit series solution to $\Delta v = 1$. -/
noncomputable def unitForcingPoissonTerm (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  (4 / (Real.pi ^ 3 * ((2 * k + 1 : ℕ) : ℝ) ^ 3)) *
    ((Real.sinh (((2 * k + 1 : ℕ) : ℝ) * Real.pi * p.2) +
        Real.sinh (((2 * k + 1 : ℕ) : ℝ) * Real.pi * (1 - p.2))) /
      Real.sinh (((2 * k + 1 : ℕ) : ℝ) * Real.pi)) *
    Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * p.1)

theorem unitForcingPoissonTerm_def (k : ℕ) (p : ℝ × ℝ) :
    unitForcingPoissonTerm k p = (4 / (Real.pi ^ 3 * ((2 * k + 1 : ℕ) : ℝ) ^ 3)) *
      ((Real.sinh (((2 * k + 1 : ℕ) : ℝ) * Real.pi * p.2) +
          Real.sinh (((2 * k + 1 : ℕ) : ℝ) * Real.pi * (1 - p.2))) /
        Real.sinh (((2 * k + 1 : ℕ) : ℝ) * Real.pi)) *
      Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * p.1) := by rfl

/-- Explicit classical series solution $v(x, y)$ to $\Delta v = 1$ on $(0, 1)^2$ with
$v|_{\partial\Omega} = 0$. -/
noncomputable def unitForcingPoissonSol (p : ℝ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * p.1 * (1 - p.1) + ∑' k : ℕ, unitForcingPoissonTerm k p

theorem unitForcingPoissonSol_def (p : ℝ × ℝ) :
    unitForcingPoissonSol p =
      -(1 / 2 : ℝ) * p.1 * (1 - p.1) + ∑' k : ℕ, unitForcingPoissonTerm k p := by rfl

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  linarith [Real.one_lt_exp_iff.mpr hx, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)]

private lemma contDiff_unitForcingPoissonTerm (k : ℕ) : ContDiff ℝ 2 (unitForcingPoissonTerm k)
    := by
  have hsinh : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 2 (fun p ↦ Real.sinh (f p)) :=
    fun f hf ↦ by
      rw [show (fun p ↦ Real.sinh (f p)) = fun p ↦ (Real.exp (f p) - Real.exp (-f p)) / 2 from
        funext fun p ↦ Real.sinh_eq _]
      exact ((Real.contDiff_exp.comp hf).sub (Real.contDiff_exp.comp hf.neg)).div_const 2
  rw [show unitForcingPoissonTerm k = fun p : ℝ × ℝ ↦
      (4 / (Real.pi ^ 3 * ((2 * k + 1 : ℕ) : ℝ) ^ 3)) *
        ((Real.sinh (((2 * k + 1 : ℕ) : ℝ) * Real.pi * p.2) +
          Real.sinh (((2 * k + 1 : ℕ) : ℝ) * Real.pi * (1 - p.2))) /
          Real.sinh (((2 * k + 1 : ℕ) : ℝ) * Real.pi)) *
        Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * p.1) from
    funext (unitForcingPoissonTerm_def k)]
  exact (contDiff_const.mul (((hsinh _ (contDiff_const.mul contDiff_snd)).add
    (hsinh _ (contDiff_const.mul (contDiff_const.sub contDiff_snd)))).div_const _)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))

private noncomputable def unitForcingMaj (k : ℕ) : ℝ :=
  (8 / Real.pi ^ 3) * (1 / ((k + 1 : ℕ) : ℝ) ^ 3)

private lemma summable_unitForcingMaj : Summable unitForcingMaj :=
  (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))).mul_left
    (8 / Real.pi ^ 3)).congr fun k ↦ by simp only [unitForcingMaj]

private lemma norm_unitForcingPoissonTerm_le_on_unitSquare (k : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) : ‖unitForcingPoissonTerm k p‖ ≤ unitForcingMaj k := by
  have hp' := mem_unitSquare_iff.mp hp; set m : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  have hmπ : 0 < m * Real.pi := mul_pos (by positivity) Real.pi_pos
  have hsp : 0 < Real.sinh (m * Real.pi) := sinh_pos_of_pos hmπ
  have hy_b : |(Real.sinh (m * Real.pi * p.2) + Real.sinh (m * Real.pi * (1 - p.2))) /
      Real.sinh (m * Real.pi)| ≤ 2 := by
    rw [abs_of_nonneg (div_nonneg (add_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hmπ.le hp'.2.1))
      (Real.sinh_nonneg_iff.mpr (mul_nonneg hmπ.le (sub_nonneg.mpr hp'.2.2)))) hsp.le)]
    exact (div_le_iff₀ hsp).mpr ((add_le_add (Real.sinh_le_sinh.mpr (mul_le_of_le_one_right hmπ.le
      hp'.2.2)) (Real.sinh_le_sinh.mpr (mul_le_of_le_one_right hmπ.le
      (by linarith [hp'.2.1])))).trans (le_of_eq (two_mul _).symm))
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ m := by
    dsimp only [m]; exact_mod_cast (by omega : k + 1 ≤ 2 * k + 1)
  have hpi3 : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
  have hk3 : 0 < ((k + 1 : ℕ) : ℝ) ^ 3 := by positivity
  rw [unitForcingPoissonTerm_def, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 4 / (Real.pi ^ 3 * m ^ 3))]
  calc (4 / (Real.pi ^ 3 * m ^ 3)) * _ * |Real.sin (m * Real.pi * p.1)|
      ≤ (4 / (Real.pi ^ 3 * m ^ 3)) * 2 * 1 := by gcongr; exact Real.abs_sin_le_one _
    _ = (8 / Real.pi ^ 3) * (1 / m ^ 3) := by ring
    _ ≤ (8 / Real.pi ^ 3) * (1 / ((k + 1 : ℕ) : ℝ) ^ 3) := by gcongr

private lemma unitForcingPoissonTerm_bdry_y {x y : ℝ} (hy : y = 0 ∨ y = 1) (k : ℕ) :
    unitForcingPoissonTerm k (x, y) = (4 / (Real.pi ^ 3 * ((2 * k + 1 : ℕ) : ℝ) ^ 3)) *
      Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x) := by
  have hne := (sinh_pos_of_pos (mul_pos (Nat.cast_pos.mpr (by omega : 0 < 2 * k + 1))
    Real.pi_pos)).ne'
  rw [unitForcingPoissonTerm_def]; rcases hy with rfl | rfl <;>
    simp only [mul_zero, mul_one, sub_zero, sub_self, Real.sinh_zero, zero_add, add_zero,
      div_self hne]

/-- Continuity of the explicit series solution $v$ on the closed unit square $\Omega = [0, 1]^2$. -/
theorem continuousOn_unitForcingPoissonSol : ContinuousOn unitForcingPoissonSol unitSquare := by
  rw [show unitForcingPoissonSol =
      fun p ↦ -(1 / 2 : ℝ) * p.1 * (1 - p.1) + ∑' k : ℕ, unitForcingPoissonTerm k p from
    funext unitForcingPoissonSol_def]
  exact ContinuousOn.add (by fun_prop)
    (continuousOn_tsum (fun k ↦ (contDiff_unitForcingPoissonTerm k).continuous.continuousOn)
      summable_unitForcingMaj (fun k p hp ↦ norm_unitForcingPoissonTerm_le_on_unitSquare k hp))

/-- The explicit series solution $v$ satisfies the homogeneous Dirichlet boundary condition
$v = 0$ on $\partial\Omega$. -/
theorem unitForcingPoissonSol_isDirichletZero : IsDirichletZero unitForcingPoissonSol := by
  rw [isDirichletZero_iff]; rintro ⟨x, y⟩ hp
  rcases mem_unitSquareBoundary_iff.mp hp with ⟨hsq, hbd⟩; dsimp only at hbd
  rcases hbd with hx0 | hx1 | hy0 | hy1
  · subst hx0
    have h0 : ∀ k, unitForcingPoissonTerm k (0, y) = 0 := fun k ↦ by
      rw [unitForcingPoissonTerm_def, mul_zero, Real.sin_zero, mul_zero]
    simp [unitForcingPoissonSol_def, h0]
  · subst hx1
    have h1 : ∀ k, unitForcingPoissonTerm k (1, y) = 0 := fun k ↦ by
      rw [unitForcingPoissonTerm_def, mul_one, Real.sin_nat_mul_pi, mul_zero]
    simp [unitForcingPoissonSol_def, h1]
  · rw [unitForcingPoissonSol_def]; simp_rw [unitForcingPoissonTerm_bdry_y (Or.inl hy0)]
    rw [(hasSum_sin_odd_cube_eq_half_sub_sq (mem_unitSquare_iff.mp hsq).1).tsum_eq]; ring
  · rw [unitForcingPoissonSol_def]; simp_rw [unitForcingPoissonTerm_bdry_y (Or.inr hy1)]
    rw [(hasSum_sin_odd_cube_eq_half_sub_sq (mem_unitSquare_iff.mp hsq).1).tsum_eq]; ring

/-! ### 3. Interior $C^2$ regularity and $\Delta v = 1$ on $(0, 1)^2$ -/

private noncomputable def modeFreq (k : ℕ) : ℝ := ((2 * k + 1 : ℕ) : ℝ) * Real.pi
private noncomputable def modeCoeff (k : ℕ) : ℝ := 4 / (Real.pi ^ 3 * ((2 * k + 1 : ℕ) : ℝ) ^ 3)
private noncomputable def yKernel (k : ℕ) (y : ℝ) : ℝ :=
  (Real.sinh (modeFreq k * y) + Real.sinh (modeFreq k * (1 - y))) / Real.sinh (modeFreq k)
private noncomputable def yKernel' (k : ℕ) (y : ℝ) : ℝ :=
  modeFreq k * (Real.cosh (modeFreq k * y) - Real.cosh (modeFreq k * (1 - y))) /
    Real.sinh (modeFreq k)

private lemma hasDerivAt_yKernel (k : ℕ) (y : ℝ) : HasDerivAt (yKernel k) (yKernel' k y) y := by
  have h1 := (Real.hasDerivAt_sinh _).comp y
    (by simpa using (hasDerivAt_id y).const_mul (modeFreq k))
  have hlin : HasDerivAt (fun t : ℝ ↦ modeFreq k * (1 - t)) (-modeFreq k) y :=
    (((hasDerivAt_id y).const_sub (1 : ℝ)).const_mul (modeFreq k)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sinh (modeFreq k * (1 - t)))
      (-(modeFreq k * Real.cosh (modeFreq k * (1 - y)))) y :=
    ((Real.hasDerivAt_sinh _).comp y hlin).congr_deriv (by ring)
  exact ((h1.add h2).div_const (Real.sinh (modeFreq k))).congr_deriv
    (by dsimp only [yKernel']; ring)

private lemma hasDerivAt_yKernel' (k : ℕ) (y : ℝ) :
    HasDerivAt (yKernel' k) ((modeFreq k) ^ 2 * yKernel k y) y := by
  have h1 := (Real.hasDerivAt_cosh _).comp y
    (by simpa using (hasDerivAt_id y).const_mul (modeFreq k))
  have hlin : HasDerivAt (fun t : ℝ ↦ modeFreq k * (1 - t)) (-modeFreq k) y :=
    (((hasDerivAt_id y).const_sub (1 : ℝ)).const_mul (modeFreq k)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cosh (modeFreq k * (1 - t)))
      (-(modeFreq k * Real.sinh (modeFreq k * (1 - y)))) y :=
    ((Real.hasDerivAt_cosh _).comp y hlin).congr_deriv (by ring)
  exact (((h1.sub h2).const_mul (modeFreq k)).div_const (Real.sinh (modeFreq k))).congr_deriv
    (by dsimp only [yKernel]; ring)

private lemma abs_yKernel_le (k : ℕ) {δ y : ℝ} (hδ : 0 < δ) (hy : y ∈ Icc δ (1 - δ)) :
    |yKernel k y| ≤ 8 * Real.exp (-modeFreq k * δ) ∧
      |yKernel' k y| ≤ 8 * modeFreq k * Real.exp (-modeFreq k * δ) := by
  have hω : 0 < modeFreq k := mul_pos (by positivity) Real.pi_pos
  have hω2 : 2 ≤ modeFreq k := by
    have h1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
    unfold modeFreq; nlinarith [Real.pi_gt_three]
  have hexp2 : (4 : ℝ) ≤ Real.exp (modeFreq k) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h2 h2 (by norm_num) (Real.exp_pos 1).le
      _ = Real.exp (1 + 1) := (Real.exp_add 1 1).symm
      _ ≤ Real.exp (modeFreq k) := Real.exp_le_exp.mpr (by linarith)
  have hlb : Real.exp (modeFreq k) / 4 ≤ Real.sinh (modeFreq k) := by
    rw [Real.sinh_eq, Real.exp_neg, ← one_div]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hexp2]
  have hsp : 0 < Real.sinh (modeFreq k) := sinh_pos_of_pos hω
  have hcle : ∀ t ∈ Icc δ (1 - δ), Real.cosh (modeFreq k * t) / Real.sinh (modeFreq k) ≤
      4 * Real.exp (-modeFreq k * δ) := fun t ht ↦ by
    have hmt : 0 ≤ modeFreq k * t := mul_nonneg hω.le (le_trans hδ.le ht.1)
    have h1 : Real.cosh (modeFreq k * t) ≤ Real.exp (modeFreq k) * Real.exp (-modeFreq k * δ) := by
      rw [Real.cosh_eq]
      have ha : Real.exp (-(modeFreq k * t)) ≤ Real.exp (modeFreq k * t) :=
        Real.exp_le_exp.mpr (by linarith)
      have hb : Real.exp (modeFreq k * t) ≤ Real.exp (modeFreq k) * Real.exp (-modeFreq k * δ) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
      linarith
    exact (div_le_div₀ (by positivity) h1 (by positivity) hlb).trans_eq
      (by field_simp [(Real.exp_pos (modeFreq k)).ne'])
  have hy' : 1 - y ∈ Icc δ (1 - δ) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hsc : ∀ z : ℝ, |Real.sinh z| ≤ Real.cosh z := fun z ↦ by
    rw [Real.sinh_eq, Real.cosh_eq, abs_le]
    constructor <;> linarith [Real.exp_pos z, Real.exp_pos (-z)]
  refine ⟨?_, ?_⟩
  · rw [yKernel, abs_div, abs_of_pos hsp]
    calc _ ≤ Real.cosh (modeFreq k * y) / Real.sinh (modeFreq k) +
          Real.cosh (modeFreq k * (1 - y)) / Real.sinh (modeFreq k) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
            (add_le_add (hsc _) (hsc _))) hsp.le
      _ ≤ 8 * Real.exp (-modeFreq k * δ) := by linarith [hcle y hy, hcle (1 - y) hy']
  · rw [yKernel', abs_div, abs_mul, abs_of_pos hω, abs_of_pos hsp]
    calc _ ≤ modeFreq k * (Real.cosh (modeFreq k * y) / Real.sinh (modeFreq k) +
          Real.cosh (modeFreq k * (1 - y)) / Real.sinh (modeFreq k)) := by
          rw [← add_div, mul_div_assoc']; gcongr
          exact (abs_sub _ _).trans_eq (by
            rw [abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.cosh_pos _)])
      _ ≤ 8 * modeFreq k * Real.exp (-modeFreq k * δ) := by
          nlinarith [hcle y hy, hcle (1 - y) hy', hω]

private lemma hasFDerivAt_mul_separable {g₁ g₂ : ℝ → ℝ} {g₁' g₂' : ℝ} {p : ℝ × ℝ}
    (hg₁ : HasDerivAt g₁ g₁' p.1) (hg₂ : HasDerivAt g₂ g₂' p.2) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ g₁ q.1 * g₂ q.2) ((g₁' * g₂ p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (g₁ p.1 * g₂') • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  refine ((hg₁.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).mul
    (hg₂.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro x; simp [smul_eq_mul, Function.comp_apply]; ring

private lemma norm_fst_snd_comb_le (a b : ℝ) :
    ‖a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |a| + |b| := by
  have h1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simpa using norm_fst_le p
  have h2 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simpa using norm_snd_le p
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg a) h1)
    (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg b) h2))

private noncomputable def termDf (k : ℕ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (modeCoeff k * (modeFreq k * Real.cos (modeFreq k * p.1)) * yKernel k p.2) •
    ContinuousLinearMap.fst ℝ ℝ ℝ +
    (modeCoeff k * Real.sin (modeFreq k * p.1) * yKernel' k p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

private noncomputable def termD2f (k : ℕ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  let fxx := -(modeFreq k) ^ 2 * unitForcingPoissonTerm k p
  let fxy := modeCoeff k * (modeFreq k * Real.cos (modeFreq k * p.1)) * yKernel' k p.2
  let fyy := (modeFreq k) ^ 2 * unitForcingPoissonTerm k p
  (fxx • ContinuousLinearMap.fst ℝ ℝ ℝ + fxy • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
    (ContinuousLinearMap.fst ℝ ℝ ℝ) + (fxy • ContinuousLinearMap.fst ℝ ℝ ℝ +
    fyy • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_unitForcingPoissonTerm (k : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (unitForcingPoissonTerm k) (termDf k p) p := by
  have h1 : HasDerivAt (fun x : ℝ ↦ modeCoeff k * Real.sin (modeFreq k * x))
      (modeCoeff k * (modeFreq k * Real.cos (modeFreq k * p.1))) p.1 :=
    (((Real.hasDerivAt_sin _).comp p.1
      (by simpa using (hasDerivAt_id p.1).const_mul (modeFreq k))).const_mul
      (modeCoeff k)).congr_deriv (by ring)
  have hfn : unitForcingPoissonTerm k =
      fun q : ℝ × ℝ ↦ (modeCoeff k * Real.sin (modeFreq k * q.1)) * yKernel k q.2 := by
    ext q; rw [unitForcingPoissonTerm_def]; dsimp only [yKernel, modeCoeff, modeFreq]; ring
  rw [hfn]; exact hasFDerivAt_mul_separable h1 (hasDerivAt_yKernel k p.2)

private lemma hasFDerivAt_termDf (k : ℕ) (p : ℝ × ℝ) : HasFDerivAt (termDf k) (termD2f k p) p := by
  have ha1 : HasDerivAt (fun x : ℝ ↦ modeCoeff k * (modeFreq k * Real.cos (modeFreq k * x)))
      (-(modeFreq k) ^ 2 * (modeCoeff k * Real.sin (modeFreq k * p.1))) p.1 :=
    ((((Real.hasDerivAt_cos _).comp p.1
      (by simpa using (hasDerivAt_id p.1).const_mul (modeFreq k))).const_mul
      (modeFreq k)).const_mul (modeCoeff k)).congr_deriv (by ring)
  have hb1 : HasDerivAt (fun x : ℝ ↦ modeCoeff k * Real.sin (modeFreq k * x))
      (modeCoeff k * (modeFreq k * Real.cos (modeFreq k * p.1))) p.1 :=
    (((Real.hasDerivAt_sin _).comp p.1
      (by simpa using (hasDerivAt_id p.1).const_mul (modeFreq k))).const_mul
      (modeCoeff k)).congr_deriv (by ring)
  have ht : modeCoeff k * Real.sin (modeFreq k * p.1) * yKernel k p.2 =
      unitForcingPoissonTerm k p := by
    rw [unitForcingPoissonTerm_def]; dsimp only [yKernel, modeCoeff, modeFreq]; ring
  have ha := hasFDerivAt_mul_separable ha1 (hasDerivAt_yKernel k p.2)
  have hb := hasFDerivAt_mul_separable hb1 (hasDerivAt_yKernel' k p.2)
  rw [show -(modeFreq k) ^ 2 * (modeCoeff k * Real.sin (modeFreq k * p.1)) * yKernel k p.2 =
      -(modeFreq k) ^ 2 * unitForcingPoissonTerm k p by rw [← ht]; ring] at ha
  rw [show modeCoeff k * Real.sin (modeFreq k * p.1) * ((modeFreq k) ^ 2 * yKernel k p.2) =
      (modeFreq k) ^ 2 * unitForcingPoissonTerm k p by rw [← ht]; ring] at hb
  exact (ha.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (hb.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma term_comp_le {k j r : ℕ} (hjr : j + r ≤ 3) {a b E : ℝ} (hE : 0 ≤ E)
    (ha : |a| ≤ (modeFreq k) ^ j) (hb : |b| ≤ 8 * (modeFreq k) ^ r * E) :
    |modeCoeff k * a * b| ≤ (32 / Real.pi ^ (3 - (j + r))) * E := by
  set m : ℕ := 2 * k + 1; have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hpi : 0 < Real.pi := Real.pi_pos; have hm_pos : (0 : ℝ) < m := by positivity
  have hc0 : 0 ≤ modeCoeff k := by unfold modeCoeff; positivity
  have h3 : Real.pi ^ 3 * (m : ℝ) ^ 3 = (Real.pi ^ (j + r) * Real.pi ^ (3 - (j + r))) *
      ((m : ℝ) ^ (j + r) * (m : ℝ) ^ (3 - (j + r))) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hjr]
  have hω0 : 0 ≤ modeFreq k := by unfold modeFreq; positivity
  calc |modeCoeff k * a * b| = modeCoeff k * |a| * |b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc0]
    _ ≤ modeCoeff k * (modeFreq k) ^ j * (8 * (modeFreq k) ^ r * E) := by gcongr
    _ = (4 / (Real.pi ^ 3 * (m : ℝ) ^ 3)) * ((m : ℝ) * Real.pi) ^ (j + r) * (8 * E) := by
        dsimp only [modeCoeff, modeFreq]; rw [pow_add]; ring
    _ = (32 / Real.pi ^ (3 - (j + r))) * E * ((m : ℝ) ^ (3 - (j + r)))⁻¹ := by
        rw [h3, mul_pow]; field_simp [hpi.ne', hm_pos.ne']; ring
    _ ≤ (32 / Real.pi ^ (3 - (j + r))) * E * 1 :=
        mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ hm1)) (by positivity)
    _ = (32 / Real.pi ^ (3 - (j + r))) * E := mul_one _

private lemma term_deriv_bounds {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ (Set.univ : Set ℝ) ×ˢ Ioo δ (1 - δ)) :
    ‖unitForcingPoissonTerm k p‖ ≤ (32 / Real.pi ^ 3) * Real.exp (-modeFreq k * δ) ∧
      ‖termDf k p‖ ≤ (64 / Real.pi ^ 2) * Real.exp (-modeFreq k * δ) ∧
      ‖termD2f k p‖ ≤ (128 / Real.pi) * Real.exp (-modeFreq k * δ) := by
  obtain ⟨hyk, hyk'⟩ := abs_yKernel_le k hδ (Ioo_subset_Icc_self hp.2)
  set E : ℝ := Real.exp (-modeFreq k * δ); have hE : 0 ≤ E := (Real.exp_pos _).le
  have hω0 : 0 ≤ modeFreq k := by unfold modeFreq; positivity
  have hsin : |Real.sin (modeFreq k * p.1)| ≤ (modeFreq k) ^ 0 := by
    simpa using Real.abs_sin_le_one _
  have hcos : |modeFreq k * Real.cos (modeFreq k * p.1)| ≤ (modeFreq k) ^ 1 := by
    rw [abs_mul, abs_of_nonneg hω0, pow_one]
    exact mul_le_of_le_one_right hω0 (Real.abs_cos_le_one _)
  have ht_eq : unitForcingPoissonTerm k p =
      modeCoeff k * Real.sin (modeFreq k * p.1) * yKernel k p.2 := by
    rw [unitForcingPoissonTerm_def]; dsimp only [yKernel, modeCoeff, modeFreq]; ring
  have h0 : |unitForcingPoissonTerm k p| ≤ (32 / Real.pi ^ 3) * E := by
    rw [ht_eq]
    exact term_comp_le (k := k) (j := 0) (r := 0) (by decide) hE hsin (by simpa using hyk)
  have hfx : |modeCoeff k * (modeFreq k * Real.cos (modeFreq k * p.1)) * yKernel k p.2| ≤
      (32 / Real.pi ^ 2) * E :=
    term_comp_le (k := k) (j := 1) (r := 0) (by decide) hE hcos (by simpa using hyk)
  have hfy : |modeCoeff k * Real.sin (modeFreq k * p.1) * yKernel' k p.2| ≤
      (32 / Real.pi ^ 2) * E :=
    term_comp_le (k := k) (j := 0) (r := 1) (by decide) hE hsin (by simpa [mul_assoc] using hyk')
  have hfxx : |-(modeFreq k) ^ 2 * unitForcingPoissonTerm k p| ≤ (32 / Real.pi) * E := by
    rw [ht_eq, show -(modeFreq k) ^ 2 * (modeCoeff k * Real.sin (modeFreq k * p.1) *
        yKernel k p.2) =
      modeCoeff k * (-(modeFreq k) ^ 2 * Real.sin (modeFreq k * p.1)) * yKernel k p.2 by ring]
    have hsin2 : |-(modeFreq k) ^ 2 * Real.sin (modeFreq k * p.1)| ≤ (modeFreq k) ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sin_le_one _)
    simpa using term_comp_le (k := k) (j := 2) (r := 0) (by decide) hE hsin2
      (by simpa using hyk)
  have hfxy : |modeCoeff k * (modeFreq k * Real.cos (modeFreq k * p.1)) * yKernel' k p.2| ≤
      (32 / Real.pi) * E := by
    simpa using term_comp_le (k := k) (j := 1) (r := 1) (by decide) hE hcos
      (by simpa [mul_assoc] using hyk')
  have hfyy : |(modeFreq k) ^ 2 * unitForcingPoissonTerm k p| ≤ (32 / Real.pi) * E := by
    simpa [abs_mul, abs_neg] using hfxx
  have hfst1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by simpa using norm_fst_le q
  have hsnd1 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by simpa using norm_snd_le q
  have hsmul : ∀ (v : (ℝ × ℝ) →L[ℝ] ℝ) (_ : ‖v‖ ≤ 1) (φ : (ℝ × ℝ) →L[ℝ] ℝ),
      ‖φ.smulRight v‖ ≤ ‖φ‖ := fun v hv φ ↦
    (ContinuousLinearMap.norm_smulRight_apply φ v).le.trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)
  refine ⟨by simpa [Real.norm_eq_abs] using h0, ?_, ?_⟩
  · rw [termDf]
    exact (norm_fst_snd_comb_le _ _).trans ((add_le_add hfx hfy).trans_eq (by ring))
  · rw [termD2f]
    exact (norm_add_le _ _).trans ((add_le_add
      ((hsmul _ hfst1 _).trans ((norm_fst_snd_comb_le _ _).trans (add_le_add hfxx hfxy)))
      ((hsmul _ hsnd1 _).trans ((norm_fst_snd_comb_le _ _).trans (add_le_add hfxy hfyy)))).trans_eq
      (by ring))

private lemma summable_exp_decay {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    Summable (fun k : ℕ ↦ C * Real.exp (-modeFreq k * δ)) := by
  have hlt : Real.exp (-2 * Real.pi * δ) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [mul_pos Real.pi_pos hδ])
  rw [show (fun k : ℕ ↦ C * Real.exp (-modeFreq k * δ)) =
      fun k : ℕ ↦ (C * Real.exp (-Real.pi * δ)) * (Real.exp (-2 * Real.pi * δ)) ^ k from funext
    fun k ↦ by
      unfold modeFreq; push_cast
      rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2; ring]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left _

private lemma deriv2_coord_eq_fderiv2 {F : ℝ × ℝ → ℝ} {p v : ℝ × ℝ} (hF : ContDiffAt ℝ 2 F p)
    {γ : ℝ → ℝ × ℝ} {t₀ : ℝ} (hγ0 : γ t₀ = p) (hγ : ∀ t, HasDerivAt γ v t) :
    deriv (deriv (F ∘ γ)) t₀ = fderiv ℝ (fderiv ℝ F) p v v := by
  have hline : Tendsto γ (𝓝 t₀) (𝓝 p) :=
    hγ0 ▸ (continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt).continuousAt.tendsto
  have hderiv_ev : deriv (F ∘ γ) =ᶠ[𝓝 t₀] fun t ↦ fderiv ℝ F (γ t) v := by
    filter_upwards [hline.eventually ((hF.eventually (by decide)).mono fun q hq ↦
      hq.differentiableAt (by decide))] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  rw [hderiv_ev.deriv_eq]
  have hfd := ((hF.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  rw [← hγ0] at hfd
  have hc : (fun t ↦ fderiv ℝ F (γ t) v) = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ F ∘ γ := rfl
  rw [hc, ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t₀
    (hfd.comp_hasDerivAt t₀ (hγ t₀))).deriv]; simp [hγ0]

private lemma partialXX_eq_fderiv2 {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    partialXX F p = fderiv ℝ (fderiv ℝ F) p (1, 0) (1, 0) := by
  simpa [partialXX_def, Function.comp_def] using deriv2_coord_eq_fderiv2 hF (γ := fun t ↦ (t, p.2))
    rfl fun t ↦ HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t p.2)

private lemma partialYY_eq_fderiv2 {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    partialYY F p = fderiv ℝ (fderiv ℝ F) p (0, 1) (0, 1) := by
  simpa [partialYY_def, Function.comp_def] using deriv2_coord_eq_fderiv2 hF (γ := fun t ↦ (p.1, t))
    rfl fun t ↦ HasDerivAt.prodMk (hasDerivAt_const t p.1) (hasDerivAt_id t)

private lemma continuous_termD2f (k : ℕ) : Continuous (termD2f k) := by
  have hfst : Continuous (fun p : ℝ × ℝ ↦ -(modeFreq k) ^ 2 * unitForcingPoissonTerm k p) :=
    continuous_const.mul (contDiff_unitForcingPoissonTerm k).continuous
  have hmix : Continuous (fun p : ℝ × ℝ ↦
      modeCoeff k * (modeFreq k * Real.cos (modeFreq k * p.1)) * yKernel' k p.2) :=
    (continuous_const.mul (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_fst)))).mul
      ((continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_yKernel' k y).continuousAt).comp
        continuous_snd)
  have hsnd : Continuous (fun p : ℝ × ℝ ↦ (modeFreq k) ^ 2 * unitForcingPoissonTerm k p) :=
    continuous_const.mul (contDiff_unitForcingPoissonTerm k).continuous
  have hsmul : ∀ (v : (ℝ × ℝ) →L[ℝ] ℝ) {φ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ},
      Continuous φ → Continuous (fun p ↦ (φ p).smulRight v) := fun v _ hφ ↦
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)).flip v).continuous.comp hφ
  exact (hsmul (ContinuousLinearMap.fst ℝ ℝ ℝ) ((hfst.smul continuous_const).add
    (hmix.smul continuous_const))).add (hsmul (ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((hmix.smul continuous_const).add (hsnd.smul continuous_const)))

private lemma series_contDiffAt_and_laplacian {p : ℝ × ℝ} (hp : p ∈ unitSquareInterior) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ∑' k : ℕ, unitForcingPoissonTerm k q) p ∧
      laplacian2D (fun q : ℝ × ℝ ↦ ∑' k : ℕ, unitForcingPoissonTerm k q) p = 0 := by
  rcases mem_unitSquareInterior_iff.mp hp with ⟨_, hp2_pos, hp2_lt⟩
  set δ : ℝ := min p.2 (1 - p.2) / 2
  have h1p2 : 0 < 1 - p.2 := sub_pos.mpr hp2_lt; have hδ : 0 < δ := by positivity
  let s : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Ioo δ (1 - δ)
  have hs_open : IsOpen s := isOpen_univ.prod isOpen_Ioo
  have hs_pre : IsPreconnected s := isPreconnected_univ.prod isPreconnected_Ioo
  have hδ1 : δ ≤ p.2 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ2 : δ ≤ (1 - p.2) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hp_s : p ∈ s := ⟨trivial, by constructor <;> linarith⟩
  have hs0 : Summable (fun k ↦ unitForcingPoissonTerm k p) :=
    Summable.of_norm_bounded (summable_exp_decay hδ (32 / Real.pi ^ 3))
      fun k ↦ (term_deriv_bounds hδ k hp_s).1
  have hs1 : Summable (fun k ↦ termDf k p) :=
    Summable.of_norm_bounded (summable_exp_decay hδ (64 / Real.pi ^ 2))
      fun k ↦ (term_deriv_bounds hδ k hp_s).2.1
  have hs2 : Summable (fun k ↦ termD2f k p) :=
    Summable.of_norm_bounded (summable_exp_decay hδ (128 / Real.pi))
      fun k ↦ (term_deriv_bounds hδ k hp_s).2.2
  have hF1 : ∀ q ∈ s, HasFDerivAt (fun r ↦ ∑' k, unitForcingPoissonTerm k r) (∑' k, termDf k q) q :=
    fun q hq ↦ hasFDerivAt_tsum_of_isPreconnected (summable_exp_decay hδ (64 / Real.pi ^ 2)) hs_open
      hs_pre (fun k r _ ↦ hasFDerivAt_unitForcingPoissonTerm k r)
      (fun k r hr ↦ (term_deriv_bounds hδ k hr).2.1) hp_s hs0 hq
  have hF2 : ∀ q ∈ s, HasFDerivAt (fun r ↦ ∑' k, termDf k r) (∑' k, termD2f k q) q := fun q hq ↦
    hasFDerivAt_tsum_of_isPreconnected (summable_exp_decay hδ (128 / Real.pi)) hs_open hs_pre
      (fun k r _ ↦ hasFDerivAt_termDf k r) (fun k r hr ↦ (term_deriv_bounds hδ k hr).2.2)
      hp_s hs1 hq
  have hF2c := continuousOn_tsum (fun k ↦ (continuous_termD2f k).continuousOn)
    (summable_exp_decay hδ (128 / Real.pi)) (fun k r hr ↦ (term_deriv_bounds hδ k hr).2.2)
  have hFcd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ∑' k : ℕ, unitForcingPoissonTerm k q) p :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, ⟨s, hs_open.mem_nhds hp_s, hF1⟩,
      contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, ⟨s, hs_open.mem_nhds hp_s, hF2⟩,
        contDiffAt_zero.mpr ⟨s, hs_open.mem_nhds hp_s, hF2c⟩⟩⟩
  refine ⟨hFcd, ?_⟩
  have hfd2 : fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ ∑' k : ℕ, unitForcingPoissonTerm k q)) p =
      ∑' k : ℕ, termD2f k p := by
    have hev : fderiv ℝ (fun q : ℝ × ℝ ↦ ∑' k : ℕ, unitForcingPoissonTerm k q) =ᶠ[𝓝 p]
        fun r ↦ ∑' k : ℕ, termDf k r := by
      filter_upwards [hs_open.mem_nhds hp_s] with q hq; exact (hF1 q hq).fderiv
    rw [hev.fderiv_eq, (hF2 p hp_s).fderiv]
  have happ : ∀ v : ℝ × ℝ,
      fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ ↦ ∑' k : ℕ, unitForcingPoissonTerm k q)) p v v =
        ∑' k : ℕ, termD2f k p v v := fun v ↦ by
    have h1 := (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) v).map_tsum hs2
    have h2 := (ContinuousLinearMap.apply ℝ ℝ v).map_tsum
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) v).summable hs2)
    simpa [ContinuousLinearMap.apply_apply, hfd2] using (congrArg (fun φ ↦ φ v) h1).trans h2
  have hsapp : ∀ v : ℝ × ℝ, Summable (fun k : ℕ ↦ termD2f k p v v) := fun v ↦
    (ContinuousLinearMap.apply ℝ ℝ v).summable
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) v).summable hs2)
  rw [laplacian2D_def, partialXX_eq_fderiv2 hFcd, partialYY_eq_fderiv2 hFcd,
    happ (1, 0), happ (0, 1), ← (hsapp (1, 0)).tsum_add (hsapp (0, 1))]
  simp [termD2f]

private lemma contDiff_quad_x : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ -(1 / 2 : ℝ) * q.1 * (1 - q.1)) :=
  (contDiff_const.mul contDiff_fst).mul (contDiff_const.sub contDiff_fst)

private lemma laplacian2D_quad_x (p : ℝ × ℝ) :
    laplacian2D (fun q : ℝ × ℝ ↦ -(1 / 2 : ℝ) * q.1 * (1 - q.1)) p = 1 := by
  have hx1 : deriv (fun x : ℝ ↦ -(1 / 2 : ℝ) * x * (1 - x)) = fun x : ℝ ↦ x - 1 / 2 := by
    ext x; rw [show (fun t : ℝ ↦ -(1 / 2 : ℝ) * t * (1 - t)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * t by ext t; ring]
    exact ((((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).sub
      (by simpa using (hasDerivAt_id x).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)).deriv
  rw [laplacian2D_def, partialXX_def, partialYY_def, hx1,
    show (fun x : ℝ ↦ x - 1 / 2) = fun x : ℝ ↦ id x - 1 / 2 from rfl,
    ((hasDerivAt_id p.1).sub_const (1 / 2 : ℝ)).deriv]; simp

/-- Interior $C^2$ smoothness of the explicit series solution $v$ on $(0, 1)^2$. -/
theorem contDiffOn_unitForcingPoissonSol :
    ContDiffOn ℝ 2 unitForcingPoissonSol unitSquareInterior := by
  rw [show unitForcingPoissonSol =
      fun p ↦ -(1 / 2 : ℝ) * p.1 * (1 - p.1) + ∑' k : ℕ, unitForcingPoissonTerm k p from
    funext unitForcingPoissonSol_def]
  exact fun p hp ↦ (contDiff_quad_x.contDiffAt.add
    (series_contDiffAt_and_laplacian hp).1).contDiffWithinAt

/-- Pointwise PDE verification: $\Delta v(x, y) = 1$ at every interior point
$(x, y) \in (0, 1)^2$. -/
theorem laplacian2D_unitForcingPoissonSol :
    ∀ p ∈ unitSquareInterior, laplacian2D unitForcingPoissonSol p = 1 := fun p hp ↦ by
  have hs := series_contDiffAt_and_laplacian hp
  rw [show unitForcingPoissonSol =
      fun q ↦ -(1 / 2 : ℝ) * q.1 * (1 - q.1) + ∑' k : ℕ, unitForcingPoissonTerm k q from
    funext unitForcingPoissonSol_def, laplacian2D_add contDiff_quad_x.contDiffAt hs.1,
    laplacian2D_quad_x, hs.2, add_zero]

/-- The explicit series $v$ is a classical solution to $\Delta v = 1$ on $(0, 1)^2$ with
$v|_{\partial\Omega} = 0$. -/
theorem isPoissonSolution_unitForcingPoissonSol :
    IsPoissonSolution unitForcingPoissonSol (fun _ ↦ 1) :=
  isPoissonSolution_iff.mpr ⟨continuousOn_unitForcingPoissonSol, contDiffOn_unitForcingPoissonSol,
    unitForcingPoissonSol_isDirichletZero, laplacian2D_unitForcingPoissonSol⟩

/-! ### 4. Continuous 2D DST coefficients of solutions to $\Delta v = 1$ -/

private lemma integral_deriv2_mul_eigenfunction1D_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (ν : ℕ) : (∫ t in (0 : ℝ)..1, deriv (deriv g) t * eigenfunction1D ν t) =
      (ν : ℝ) * Real.pi * (g 0 - Real.cos ((ν : ℝ) * Real.pi) * g 1) +
        eigenvalue1D ν * ∫ t in (0 : ℝ)..1, g t * eigenfunction1D ν t := by
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hcos : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.cos ((ν : ℝ) * Real.pi * s))
      (-((ν : ℝ) * Real.pi) * eigenfunction1D ν t) t := fun t ↦ by
    rw [eigenfunction1D_def]
    exact ((Real.hasDerivAt_cos _).comp t
      (by simpa using (hasDerivAt_id t).const_mul ((ν : ℝ) * Real.pi))).congr_deriv (by ring)
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ ↦ (hg1.differentiable (by decide) t).hasDerivAt)
    (fun t _ ↦ hasDerivAt_eigenfunction1D ν t)
    ((hg1.continuous_deriv (by decide)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t : ℝ ↦
      (ν : ℝ) * Real.pi * Real.cos ((ν : ℝ) * Real.pi * t)).intervalIntegrable 0 1)
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ ↦ (hg.differentiable (by decide) t).hasDerivAt) (fun t _ ↦ hcos t)
    (hg1.continuous.intervalIntegrable 0 1)
    ((continuous_const.mul (contDiff_eigenfunction1D ν).continuous).intervalIntegrable 0 1)
  simp only [eigenfunction1D_zero, eigenfunction1D_one, mul_zero, sub_zero, zero_sub, mul_one,
    Real.cos_zero] at ibp1 ibp2
  have hm1 : (∫ t in (0 : ℝ)..1,
    deriv g t * ((ν : ℝ) * Real.pi * Real.cos ((ν : ℝ) * Real.pi * t))) =
      ((ν : ℝ) * Real.pi) * ∫ t in (0 : ℝ)..1, deriv g t * Real.cos ((ν : ℝ) * Real.pi * t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hm2 : (∫ t in (0 : ℝ)..1, g t * (-((ν : ℝ) * Real.pi) * eigenfunction1D ν t)) =
      -((ν : ℝ) * Real.pi) * ∫ t in (0 : ℝ)..1, g t * eigenfunction1D ν t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hm1] at ibp1; rw [hm2] at ibp2
  have ibp2' := congrArg ((ν : ℝ) * Real.pi * ·) ibp2
  rw [eigenvalue1D_def]; linarith

private noncomputable def partialSumSol (K : ℕ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * p.1 * (1 - p.1) + ∑ k ∈ Finset.range K, unitForcingPoissonTerm k p

private noncomputable def partialSumBdry (K : ℕ) (x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * x * (1 - x) + ∑ k ∈ Finset.range K,
    (4 / (Real.pi ^ 3 * ((2 * k + 1 : ℕ) : ℝ) ^ 3)) *
      Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x)

private lemma contDiff_partialSumSol (K : ℕ) : ContDiff ℝ 2 (partialSumSol K) :=
  contDiff_quad_x.add (ContDiff.sum fun k _ ↦ contDiff_unitForcingPoissonTerm k)

private lemma laplacian2D_partialSumSol (K : ℕ) (p : ℝ × ℝ) :
    laplacian2D (partialSumSol K) p = 1 := by
  induction K with
  | zero => rw [show partialSumSol 0 = fun q : ℝ × ℝ ↦ -(1 / 2 : ℝ) * q.1 * (1 - q.1) by
      ext q; simp [partialSumSol], laplacian2D_quad_x]
  | succ K ih =>
    have htc := contDiff_unitForcingPoissonTerm K
    have htl : laplacian2D (unitForcingPoissonTerm K) p = 0 := by
      have h2 := htc.contDiffAt (x := p)
      rw [laplacian2D_def, partialXX_eq_fderiv2 h2, partialYY_eq_fderiv2 h2,
        show fderiv ℝ (unitForcingPoissonTerm K) = termDf K from
          funext fun q ↦ (hasFDerivAt_unitForcingPoissonTerm K q).fderiv,
        (hasFDerivAt_termDf K p).fderiv]; simp [termD2f]
    rw [show partialSumSol (K + 1) =
      fun q : ℝ × ℝ ↦ partialSumSol K q + unitForcingPoissonTerm K q by
      ext q; simp [partialSumSol, Finset.sum_range_succ, add_assoc],
      laplacian2D_add (contDiff_partialSumSol K).contDiffAt htc.contDiffAt, ih, htl, add_zero]

private lemma abs_partialSum_le (K : ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (f : ℕ → ℝ)
    (hf : ∀ k, |f k| ≤ unitForcingMaj k) :
    |-(1 / 2 : ℝ) * x * (1 - x) + ∑ k ∈ Finset.range K, f k| ≤ 1 + ∑' k : ℕ, unitForcingMaj k :=
  (abs_add_le _ _).trans (add_le_add (by rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2])
    ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hf k).trans
      (summable_unitForcingMaj.sum_le_tsum (Finset.range K) fun k _ ↦ by
        unfold unitForcingMaj; positivity))))

private lemma dst2D_partialSumSol_identity (K n m : ℕ) :
    dst2D (fun _ ↦ 1) n m = eigenvalue2D n m * dst2D (partialSumSol K) n m +
      (m : ℝ) * Real.pi * (1 - Real.cos ((m : ℝ) * Real.pi)) *
        ∫ x in (0 : ℝ)..1, partialSumBdry K x * eigenfunction1D n x := by
  have hSK := contDiff_partialSumSol K
  have hlap1 : dst2D (fun _ ↦ 1) n m = dst2D (laplacian2D (partialSumSol K)) n m := by
    simp_rw [dst2D_def, laplacian2D_partialSumSol]
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ (partialSumSol K))) :=
    (hSK.fderiv_right (m := 1) (by decide)).continuous_fderiv (by decide)
  have hcoord : ∀ v : ℝ × ℝ, Continuous (fun p ↦ fderiv ℝ (fderiv ℝ (partialSumSol K)) p v v) :=
    fun v ↦ (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) v).continuous.comp hf2)
  have hxx : Continuous (partialXX (partialSumSol K)) := by
    rw [show partialXX (partialSumSol K) = fun p ↦
      fderiv ℝ (fderiv ℝ (partialSumSol K)) p (1, 0) (1, 0)
      from funext fun p ↦ partialXX_eq_fderiv2 hSK.contDiffAt]; exact hcoord (1, 0)
  have hyy : Continuous (partialYY (partialSumSol K)) := by
    rw [show partialYY (partialSumSol K) = fun p ↦
      fderiv ℝ (fderiv ℝ (partialSumSol K)) p (0, 1) (0, 1)
      from funext fun p ↦ partialYY_eq_fderiv2 hSK.contDiffAt]; exact hcoord (0, 1)
  have hadd : dst2D (laplacian2D (partialSumSol K)) n m =
      dst2D (partialXX (partialSumSol K)) n m + dst2D (partialYY (partialSumSol K)) n m := by
    rw [show laplacian2D (partialSumSol K) = fun p ↦ partialXX (partialSumSol K) p +
      partialYY (partialSumSol K) p from funext fun p ↦ laplacian2D_def _ p]
    exact dst2D_add hxx.continuousOn hyy.continuousOn n m
  have hx_term : dst2D (partialXX (partialSumSol K)) n m =
      eigenvalue1D n * dst2D (partialSumSol K) n m := by
    rw [dst2D_def, integral_swap_unitSquare_aux (g := fun p ↦ partialXX (partialSumSol K) p *
      eigenfunction2D n m p)
        (hxx.continuousOn.mul (contDiff_eigenfunction2D n m).continuous.continuousOn)]
    have hin : ∀ y : ℝ, (∫ x in (0 : ℝ)..1, partialXX (partialSumSol K) (x, y) *
        eigenfunction2D n m (x, y)) =
        eigenvalue1D n * ∫ x in (0 : ℝ)..1, partialSumSol K (x, y) * eigenfunction2D n m (x, y) :=
      fun y ↦ by
        have hibp := integral_deriv2_mul_eigenfunction1D_of_contDiff
          (show ContDiff ℝ 2 (fun x : ℝ ↦ partialSumSol K (x, y)) from
            hSK.comp (contDiff_id.prodMk contDiff_const)) n
        have hs0 : partialSumSol K (0, y) = 0 := by simp [partialSumSol, unitForcingPoissonTerm_def]
        have hs1 : partialSumSol K (1, y) = 0 := by
          simp only [partialSumSol, sub_self, mul_zero, zero_add]
          exact Finset.sum_eq_zero fun k _ ↦ by
            rw [unitForcingPoissonTerm_def, mul_one, Real.sin_nat_mul_pi, mul_zero]
        rw [hs0, hs1, mul_zero, sub_zero, mul_zero, zero_add] at hibp
        simp_rw [partialXX_def, eigenfunction2D_eq_mul_eigenfunction1D, ← mul_assoc,
          intervalIntegral.integral_mul_const]; rw [hibp]; ring
    simp_rw [hin, intervalIntegral.integral_const_mul, ← integral_swap_unitSquare_aux
      (g := fun p ↦ partialSumSol K p * eigenfunction2D n m p)
      (hSK.continuous.continuousOn.mul (contDiff_eigenfunction2D n m).continuous.continuousOn),
      ← dst2D_def]
  have hy_term : dst2D (partialYY (partialSumSol K)) n m =
      (m : ℝ) * Real.pi * (1 - Real.cos ((m : ℝ) * Real.pi)) *
          (∫ x in (0 : ℝ)..1, partialSumBdry K x * eigenfunction1D n x) +
        eigenvalue1D m * dst2D (partialSumSol K) n m := by
    rw [dst2D_def]
    have hbd : ∀ x : ℝ, partialSumSol K (x, 0) = partialSumBdry K x ∧
        partialSumSol K (x, 1) = partialSumBdry K x := fun x ↦ by
      constructor
      · simp only [partialSumSol, partialSumBdry]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ unitForcingPoissonTerm_bdry_y (Or.inl rfl) k
      · simp only [partialSumSol, partialSumBdry]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ unitForcingPoissonTerm_bdry_y (Or.inr rfl) k
    have hin : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, partialYY (partialSumSol K) (x, y) *
        eigenfunction2D n m (x, y)) =
        (m : ℝ) * Real.pi * (1 - Real.cos ((m : ℝ) * Real.pi)) *
            (partialSumBdry K x * eigenfunction1D n x) +
          eigenvalue1D m * ∫ y in (0 : ℝ)..1, partialSumSol K (x, y) * eigenfunction2D n m (x, y) :=
      fun x ↦ by
        have hibp := integral_deriv2_mul_eigenfunction1D_of_contDiff
          (show ContDiff ℝ 2 (fun y : ℝ ↦ partialSumSol K (x, y)) from
            hSK.comp (contDiff_const.prodMk contDiff_id)) m
        rw [(hbd x).1, (hbd x).2] at hibp
        simp_rw [partialYY_def, eigenfunction2D_eq_mul_eigenfunction1D,
          show ∀ a b c : ℝ, a * (b * c) = b * (a * c) by intros; ring,
          intervalIntegral.integral_const_mul]
        rw [hibp]; ring
    simp_rw [hin]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ (m : ℝ) * Real.pi * (1 -
      Real.cos ((m : ℝ) * Real.pi)) *
        (partialSumBdry K x * eigenfunction1D n x)) volume 0 1 := by
      have hpb : Continuous (partialSumBdry K) := by unfold partialSumBdry; fun_prop
      exact (continuous_const.mul (hpb.mul
        (contDiff_eigenfunction1D n).continuous)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ eigenvalue1D m *
        ∫ y in (0 : ℝ)..1, partialSumSol K (x, y) * eigenfunction2D n m (x, y)) volume 0 1 :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (hSK.continuous.mul (contDiff_eigenfunction2D n m).continuous)
        continuous_const).intervalIntegrable 0 1 |>.const_mul _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← dst2D_def]
  rw [hlap1, hadd, hx_term, hy_term, eigenvalue2D_eq_add_eigenvalue1D]; ring

/-- Continuous 2D DST mode formula for the explicit solution $v$ to $\Delta v = 1$,
$v|_{\partial\Omega} = 0$. -/
theorem dst2D_unitForcingPoissonSol {n m : ℕ} (h : 0 < n ∨ 0 < m) :
    dst2D unitForcingPoissonSol n m = dst2D (fun _ ↦ 1) n m / eigenvalue2D n m := by
  set C : ℝ := 1 + ∑' k : ℕ, unitForcingMaj k
  have hC0 : 0 ≤ C :=
    add_nonneg zero_le_one (tsum_nonneg fun k ↦ by unfold unitForcingMaj; positivity)
  let μ₂ : Measure (ℝ × ℝ) := volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩; dsimp only [μ₂]
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hdst_eq : ∀ u : ℝ × ℝ → ℝ, ContinuousOn u unitSquare →
      dst2D u n m = ∫ p : ℝ × ℝ, u p * eigenfunction2D n m p ∂μ₂ := fun u hu ↦ by
    have hint : Integrable (fun p ↦ u p * eigenfunction2D n m p) μ₂ :=
      ((hu.mul (contDiff_eigenfunction2D n m).continuous.continuousOn).integrableOn_compact
        isCompact_unitSquare).mono_set
        (by rw [unitSquare_def]; exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hprod : μ₂ = (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [dst2D_def]; simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (MeasureTheory.integral_prod (fun p ↦ u p * eigenfunction2D n m p)
      (hprod ▸ hint)).symm.trans (by rw [← hprod])
  have hlim_sol : Tendsto (fun K : ℕ ↦ dst2D (partialSumSol K) n m) atTop
      (𝓝 (dst2D unitForcingPoissonSol n m)) := by
    simp_rw [hdst_eq _ (contDiff_partialSumSol _).continuous.continuousOn,
      hdst_eq _ continuousOn_unitForcingPoissonSol]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun K ↦ ((contDiff_partialSumSol K).continuous.mul
        (contDiff_eigenfunction2D n m).continuous).aestronglyMeasurable) (integrable_const C)
      (fun K ↦ ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_)
      (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_partialSum_le K hx _ fun k ↦
        norm_unitForcingPoissonTerm_le_on_unitSquare k
          (mem_unitSquare_iff.mpr ⟨Ioc_subset_Icc_self hx, Ioc_subset_Icc_self hy⟩))
        (by rw [eigenfunction2D_def, abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _)
          (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
        (abs_nonneg _) hC0).trans_eq (mul_one C)
    · exact ((Summable.of_norm_bounded summable_unitForcingMaj fun k ↦
        norm_unitForcingPoissonTerm_le_on_unitSquare k (mem_unitSquare_iff.mpr
          ⟨Ioc_subset_Icc_self hx, Ioc_subset_Icc_self hy⟩)).hasSum.tendsto_sum_nat.const_add
        (-(1 / 2 : ℝ) * x * (1 - x))).mul_const _
  have hlim_bdry : Tendsto (fun K : ℕ ↦ ∫ x in (0 : ℝ)..1, partialSumBdry K x * eigenfunction1D n x)
      atTop (𝓝 0) := by
    have hioc : Tendsto (fun K : ℕ ↦ ∫ x in Ioc (0 : ℝ) 1, partialSumBdry K x * eigenfunction1D n x)
        atTop (𝓝 (∫ _ in Ioc (0 : ℝ) 1, (0 : ℝ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun K ↦ ((by unfold partialSumBdry; fun_prop : Continuous (partialSumBdry K)).mul
          (contDiff_eigenfunction1D n).continuous).aestronglyMeasurable) (integrable_const C)
        (fun K ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
      · have htb : ∀ k : ℕ, |(4 / (Real.pi ^ 3 * ((2 * k + 1 : ℕ) : ℝ) ^ 3)) *
            Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * x)| ≤ unitForcingMaj k := fun k ↦ by
          rw [← unitForcingPoissonTerm_bdry_y (Or.inl rfl) k]
          simpa [Real.norm_eq_abs] using norm_unitForcingPoissonTerm_le_on_unitSquare k
            (mem_unitSquare_iff.mpr ⟨Ioc_subset_Icc_self hx, ⟨le_rfl, zero_le_one⟩⟩)
        rw [Real.norm_eq_abs, abs_mul, eigenfunction1D_def]
        exact (mul_le_mul (abs_partialSum_le K hx _ htb) (Real.abs_sin_le_one _)
          (abs_nonneg _) hC0).trans_eq (mul_one C)
      · have hs := (hasSum_sin_odd_cube_eq_half_sub_sq
          (Ioc_subset_Icc_self hx)).tendsto_sum_nat.const_add (-(1 / 2 : ℝ) * x * (1 - x))
        rw [show -(1 / 2 : ℝ) * x * (1 - x) + (1 / 2 : ℝ) * x * (1 - x) = 0 by ring] at hs
        simpa [partialSumBdry] using hs.mul_const (eigenfunction1D n x)
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simpa [integral_zero] using hioc
  have heq : dst2D (fun _ ↦ 1) n m = dst2D unitForcingPoissonSol n m * eigenvalue2D n m := by
    have h1 := tendsto_nhds_unique
      (by simp_rw [← dst2D_partialSumSol_identity]; exact tendsto_const_nhds)
      ((hlim_sol.const_mul (eigenvalue2D n m)).add (hlim_bdry.const_mul
        ((m : ℝ) * Real.pi * (1 - Real.cos ((m : ℝ) * Real.pi)))))
    linarith
  exact (div_eq_of_eq_mul (eigenvalue2D_ne_zero h) heq).symm

/-- Continuous 2D DST mode formula for any classical solution $v$ to $\Delta v = 1$,
$v|_{\partial\Omega} = 0$. -/
theorem dst2D_eq_of_isPoissonSolution_one {v : ℝ × ℝ → ℝ}
    (hv : IsPoissonSolution v (fun _ ↦ 1)) {n m : ℕ} (h : 0 < n ∨ 0 < m) :
    dst2D v n m = dst2D (fun _ ↦ 1) n m / eigenvalue2D n m := by
  have heq := eqOn_of_isPoissonSolution hv isPoissonSolution_unitForcingPoissonSol
  rw [show dst2D v n m = dst2D unitForcingPoissonSol n m from by
    rw [dst2D_def, dst2D_def]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx; rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy; rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    rw [heq (x, y) (mem_unitSquare_iff.mpr ⟨Ioc_subset_Icc_self hx, Ioc_subset_Icc_self hy⟩)],
    dst2D_unitForcingPoissonSol h]

end Papers.arxiv_2402_08563
