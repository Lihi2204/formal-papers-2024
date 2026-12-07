/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renyongkang Zhang, Ge Guo, Zeng-di Zhou,
   "Corrigendum to "Balance of Communication and Convergence: Predefined-time Distributed
   Optimization Based on Zero-Gradient-Sum"", arXiv:2412.16163 (v2),
   https://arxiv.org/abs/2412.16163, DOI: https://doi.org/10.1109/TCYB.2024.3498323. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import Papers.arxiv_2412_16163.TimeInvariantExtensions

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2412_16163.CounterexampleThm2
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Robustness and Time-Base Generator Extensions for Time-Invariant Optimization

Formalization of two further extensions of the time-invariant predefined-time zero-gradient-sum
method in Zhang, Guo, and Zhou (`arXiv:2412.16163v2`), proved under standard Lean axioms:

1. **Sliding-mode disturbance rejection**: Filippov inclusion with coordinatewise `k \mathrm{sgn}`
   rejecting bounded disturbances `d_i(t)` on the sliding manifold.
2. **Time-base generator approximate optimization**: nonnegative scalar gain `tbg(t)` with
   explicit Grönwall Bregman dissipation and predefined-time approximate optimization.
3. **Concrete non-vacuity witnesses**: joint realizations for switching, disturbed, and
   time-base-generator trajectories on `K_2`.

## Source correspondence

* Section IV-A (`bare_jrnl_Final_Revised_SGN.tex`, L876–888):
  `IsHessianL1Bounded`, `linf_fderiv_le_mul_l1`, `IsAlg1DisturbedFilippovSol`,
  `theorem_PT_Algorithm_disturbance_repaired`.
* Section IV-A (L890–902): `linearConsensusCoupling`,
  `IsAlg1TimeBaseGenSol`, `theorem_PT_Algorithm_timeBaseGen_gronwall`,
  `theorem_PT_Algorithm_timeBaseGen_approx`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_16163

local notation "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-! ### 4. Sliding-Mode Disturbance Rejection (`\label{PdT_Algorithm_Disturbance}`, L876–888) -/

/-- Induced `\ell_1` matrix norm bound `‖\nabla^2 f(x)‖_1 \le H_{\max}` on the Jacobian
`fderiv ℝ g x` of a gradient map `g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`. -/
def IsHessianL1Bounded {n : ℕ} (g : Euc n → Euc n) (Hmax : ℝ) : Prop :=
  0 ≤ Hmax ∧ ∀ x : Euc n, ∀ m : Fin n,
    ∑ l : Fin n, |fderiv ℝ g x (EuclideanSpace.single m 1) l| ≤ Hmax

/-- Defining condition of `IsHessianL1Bounded`. -/
theorem isHessianL1Bounded_def {n : ℕ} (g : Euc n → Euc n) (Hmax : ℝ) :
    IsHessianL1Bounded g Hmax = (0 ≤ Hmax ∧ ∀ x : Euc n, ∀ m : Fin n,
      ∑ l : Fin n, |fderiv ℝ g x (EuclideanSpace.single m 1) l| ≤ Hmax) := by rfl

/-- Characterization of `IsHessianL1Bounded`. -/
@[simp]
theorem isHessianL1Bounded_iff {n : ℕ} {g : Euc n → Euc n} {Hmax : ℝ} :
    IsHessianL1Bounded g Hmax ↔ 0 ≤ Hmax ∧ ∀ x : Euc n, ∀ m : Fin n,
      ∑ l : Fin n, |fderiv ℝ g x (EuclideanSpace.single m 1) l| ≤ Hmax := by exact Iff.rfl

/-- Coordinatewise `\ell_\infty` bound on `fderiv ℝ g x d` from the induced `\ell_1` Hessian
bound `IsHessianL1Bounded g Hmax` and `\ell_1` disturbance bound `\sum_m |d_m| \le D_{\max}`. -/
theorem linf_fderiv_le_mul_l1 {n : ℕ} {g : Euc n → Euc n} {Hmax Dmax : ℝ}
    (hH : IsHessianL1Bounded g Hmax) {x d : Euc n} (hd : ∑ m : Fin n, |d m| ≤ Dmax) (l : Fin n) :
    |fderiv ℝ g x d l| ≤ Hmax * Dmax := by
  obtain ⟨hH0, hcol⟩ := isHessianL1Bounded_iff.mp hH
  have hexp : d = ∑ m : Fin n, d m • EuclideanSpace.single m (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hentry : ∀ m : Fin n, |fderiv ℝ g x (EuclideanSpace.single m 1) l| ≤ Hmax := fun m ↦
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)).trans (hcol x m)
  rw [hexp, map_sum, show (∑ m : Fin n, fderiv ℝ g x (d m • EuclideanSpace.single m 1)) l =
      ∑ m : Fin n, d m * fderiv ℝ g x (EuclideanSpace.single m 1) l by simp [map_smul]]
  calc |∑ m : Fin n, d m * fderiv ℝ g x (EuclideanSpace.single m 1) l|
      ≤ ∑ m : Fin n, |d m| * |fderiv ℝ g x (EuclideanSpace.single m 1) l| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ m : Fin n, |d m| * Hmax :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hentry m) (abs_nonneg _)
    _ = Hmax * ∑ m : Fin n, |d m| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ Hmax * Dmax := mul_le_mul_of_nonneg_left hd hH0

/-- Filippov differential-inclusion solution predicate for the disturbed time-invariant
distributed optimization dynamics with discontinuous sliding-mode term `k \mathrm{sgn}(s_i)` and
external velocity disturbance `d_i(t)`. -/
def IsAlg1DisturbedFilippovSol {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Euc n → Euc n) (d : Fin N → ℝ → Euc n)
    (η p Tm c k : ℝ) (x s : Fin N → ℝ → Euc n) : Prop :=
  ∃ ζ : Fin N → ℝ → Euc n,
    (∀ i : Fin N, ∀ t ≥ (0 : ℝ), ∀ l : Fin n, ζ i t l ∈ ODE.setValuedSgn (s i t l)) ∧
    (∀ i : Fin N, ∀ T > (0 : ℝ), AbsolutelyContinuousOnInterval (x i) 0 T) ∧
    (∀ i : Fin N, ∀ T > (0 : ℝ),
      IntervalIntegrable (ζ i) volume 0 T ∧ IntervalIntegrable (d i) volume 0 T) ∧
    (∀ i : Fin N, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) +
      ∫ τ in (0 : ℝ)..t, (2 * c / (p * (1 - η) * Tm)) • alg1Coupling A p (fun j ↦ x j τ) i) ∧
    (∀ i : Fin N, ∀ T > (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      fderiv ℝ (g i) (x i t) (deriv (x i) t - d i t) =
        -(algSlidingTerm η p Tm (s i t) + k • ζ i t +
          (2 * c / (p * (1 - η) * Tm)) • alg1Coupling A p (fun j ↦ x j t) i))

/-- Defining condition of `IsAlg1DisturbedFilippovSol`. -/
theorem isAlg1DisturbedFilippovSol_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Euc n → Euc n) (d : Fin N → ℝ → Euc n)
    (η p Tm c k : ℝ) (x s : Fin N → ℝ → Euc n) :
    IsAlg1DisturbedFilippovSol A g d η p Tm c k x s =
      (∃ ζ : Fin N → ℝ → Euc n,
        (∀ i : Fin N, ∀ t ≥ (0 : ℝ), ∀ l : Fin n, ζ i t l ∈ ODE.setValuedSgn (s i t l)) ∧
        (∀ i : Fin N, ∀ T > (0 : ℝ), AbsolutelyContinuousOnInterval (x i) 0 T) ∧
        (∀ i : Fin N, ∀ T > (0 : ℝ),
          IntervalIntegrable (ζ i) volume 0 T ∧ IntervalIntegrable (d i) volume 0 T) ∧
        (∀ i : Fin N, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) +
          ∫ τ in (0 : ℝ)..t,
            (2 * c / (p * (1 - η) * Tm)) • alg1Coupling A p (fun j ↦ x j τ) i) ∧
        (∀ i : Fin N, ∀ T > (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
          fderiv ℝ (g i) (x i t) (deriv (x i) t - d i t) =
            -(algSlidingTerm η p Tm (s i t) + k • ζ i t +
              (2 * c / (p * (1 - η) * Tm)) • alg1Coupling A p (fun j ↦ x j t) i))) := by rfl

private lemma ac_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr fun t _ ↦ by
        simp [Finset.sum_insert hi]

private lemma ae_diff_euc_restrict_Ioc {n : ℕ} {y : ℝ → Euc n} {a b : ℝ} (hab : a ≤ b)
    (hy : AbsolutelyContinuousOnInterval y a b) :
    ∀ᵐ t ∂(volume.restrict (Ioc a b)), DifferentiableAt ℝ y t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hcoord : ∀ l : Fin n, AbsolutelyContinuousOnInterval (fun t ↦ y t l) a b := fun l ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (u - v) l)
      |>.comp_absolutelyContinuousOnInterval (f := fun z : Euc n ↦ z l) hy
  filter_upwards [ae_all_iff.mpr fun l ↦ (hcoord l).ae_differentiableAt] with t ht hmem
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun l ↦ (ht l (uIcc_of_le hab ▸ Ioc_subset_Icc_self hmem)).hasDerivAt))
    |>.differentiableAt

private lemma continuousOn_Ici_of_ac {n : ℕ} {y : ℝ → Euc n}
    (hy : ∀ T > (0 : ℝ), AbsolutelyContinuousOnInterval y 0 T) : ContinuousOn y (Ici 0) := by
  intro t (ht : 0 ≤ t); have hT : 0 < t + 1 := by linarith
  have hcont := (hy (t + 1) hT).continuousOn; rw [uIcc_of_le hT.le] at hcont
  exact (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio (t + 1), isOpen_Iio, show t < t + 1 by linarith, fun _ hr ↦ ⟨hr.2, le_of_lt hr.1⟩⟩)

/-- Repaired predefined-time convergence with sliding-mode disturbance rejection: if
`Hmax * Dmax ≤ k` and
`kappaFactor (undirectedEdgeCount A) p * (maxParam Ψ / (4 * A.algebraicConnectivity)) ≤ c`,
then every `IsAlg1DisturbedFilippovSol` drives `s_i(t) = 0` by `\eta T_m` and `x_i(t) = x^*` by
`T_m`, completely rejecting the disturbance `d_i(t)` on the sliding manifold. -/
theorem theorem_PT_Algorithm_disturbance_repaired {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {Hmax Dmax : ℝ} (hH : ∀ i : Fin N, IsHessianL1Bounded (g i) Hmax)
    {d : Fin N → ℝ → Euc n} (hD : ∀ i : Fin N, ∀ t ≥ (0 : ℝ), ∑ m : Fin n, |d i t m| ≤ Dmax)
    {xStar : Euc n} (hopt : IsGlobalOptTimeInvariant f xStar)
    {η p Tm c k : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hTm : 0 < Tm) (hk : Hmax * Dmax ≤ k)
    (hc : kappaFactor (undirectedEdgeCount A) p *
      (maxParam Ψ / (4 * A.algebraicConnectivity)) ≤ c)
    {x s : Fin N → ℝ → Euc n} (hsol : IsAlg1DisturbedFilippovSol A g d η p Tm c k x s) :
    (∀ i : Fin N, ∀ t ≥ η * Tm, s i t = 0) ∧ (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar) ∧
      AchievesPredefinedTimeOpt x (fun _ ↦ xStar) Tm := by
  obtain ⟨ζ, hζ_mem, hx_ac, _, hs_eq, hode⟩ := hsol
  have hx_cont : ∀ i : Fin N, ContinuousOn (x i) (Ici 0) :=
    fun i ↦ continuousOn_Ici_of_ac (hx_ac i)
  set K := 2 * c / (p * (1 - η) * Tm)
  let u : Fin N → ℝ → Euc n := fun i τ ↦ K • alg1Coupling A p (fun j ↦ x j τ) i
  have hu_cont : ∀ i : Fin N, ContinuousOn (u i) (Ici 0) := fun i ↦
    (continuousOn_const (c := K)).smul (continuousOn_alg1Coupling_of_fixed A hp0 hp1 hx_cont i)
  have hu_int : ∀ i : Fin N, ∀ T ≥ (0 : ℝ), IntervalIntegrable (u i) volume 0 T := fun i T hT ↦
    ((hu_cont i).mono (uIcc_of_le hT ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hlip_g : ∀ i : Fin N, LipschitzWith (Real.toNNReal (Ψ i)) (g i) := fun i ↦
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      have hsm := (isStronglyConvexSmoothCost_iff.mp (hf i)).2.2.2.2
      simpa [dist_eq_norm, Real.coe_toNNReal _ hsm.nonneg] using hsm.lipschitz y z
  have hs_zero : ∀ i : Fin N, ∀ t ≥ η * Tm, s i t = 0 := fun i ↦ by
    let vs : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖s i t‖ ^ 2
    have hvs_ac : ∀ T > (0 : ℝ), AbsolutelyContinuousOnInterval vs 0 T := fun T hT ↦
      (((hlip_g i).comp_absolutelyContinuousOnInterval (hx_ac i T hT)).add
        ((hu_int i T hT.le).absolutelyContinuousOnInterval_intervalIntegral'
          (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩))).congr
        (fun t ht ↦ (hs_eq i t (uIcc_of_le hT.le ▸ ht).1).symm) |>.comp_of_contDiffAt fun _ _ ↦
        (contDiff_const.mul (contDiff_norm_sq (𝕜 := ℝ) (E := Euc n) (n := 1))).contDiffAt
    have hdecay := predefinedTime_scalar_decay_of_ac
      (isTimeScaleFunc_gammaExp (β := 1) (q := 1 - p) (Real.rpow_pos_of_pos two_pos p) hp0
        (by linarith)) (mul_pos hη0 hTm) hvs_ac (fun _ _ ↦ by dsimp only [vs]; positivity)
      fun T hT ↦ by
        filter_upwards [ae_diff_euc_restrict_Ioc hT.le (hx_ac i T hT), hode i T hT,
          ae_restrict_mem measurableSet_Ioc] with t hdiff hode_t hmem _
        have ht0 := hmem.1
        have hds : HasDerivAt (s i) (-algSlidingTerm η p Tm (s i t) - k • ζ i t +
            fderiv ℝ (g i) (x i t) (d i t)) t := by
          refine (hasDerivAt_sliding_of_integral (hf i) ht0 (hs_eq i) (hu_int i t ht0.le)
            EventuallyEq.rfl ((hu_cont i).mono Ioi_subset_Ici_self)
            hdiff.hasDerivAt).congr_deriv ?_
          rw [map_sub] at hode_t; dsimp only [u, K] at hode_t ⊢
          rw [eq_add_of_sub_eq hode_t]; abel
        rw [(((hds.norm_sq).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv,
          inner_add_right, inner_sub_right, real_inner_smul_right,
          show ⟪s i t, ζ i t⟫ = ∑ l : Fin n, |s i t l| by
            rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun l _ ↦ by
              rw [RCLike.inner_apply, conj_trivial, mul_comm,
                (ODE.mem_setValuedSgn_iff.mp (hζ_mem i t ht0.le l)).2]]
        have hd_in : ⟪s i t, fderiv ℝ (g i) (x i t) (d i t)⟫ ≤ k * ∑ l : Fin n, |s i t l| := by
          rw [PiLp.inner_apply]
          calc ∑ l : Fin n, RCLike.re (inner ℝ (s i t l) (fderiv ℝ (g i) (x i t) (d i t) l))
              ≤ ∑ l : Fin n, |s i t l| * |fderiv ℝ (g i) (x i t) (d i t) l| :=
                Finset.sum_le_sum fun l _ ↦ by simp [mul_comm, ← abs_mul, le_abs_self]
            _ ≤ ∑ l : Fin n, |s i t l| * (Hmax * Dmax) := Finset.sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_left (linf_fderiv_le_mul_l1 (hH i) (hD i t ht0.le) l)
                  (abs_nonneg _)
            _ = (Hmax * Dmax) * ∑ l : Fin n, |s i t l| := by rw [← Finset.sum_mul, mul_comm]
            _ ≤ k * ∑ l : Fin n, |s i t l| :=
                mul_le_mul_of_nonneg_right hk (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        linarith [inner_neg_algSlidingTerm_le hη0 hp0 hp1 hTm (s i t)]
    intro t ht; have hv0 : vs t = 0 := hdecay.2.2 t (by linarith)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by dsimp only [vs] at hv0; linarith))
  have hzgs := sum_grad_eq_zero_of_sliding (mul_pos hη0 hTm).le hs_zero
    (fun i T hT ↦ hu_int i T hT.le) hs_eq fun τ _ ↦ by
      dsimp only [u]; rw [← Finset.smul_sum]; simp only [alg1Coupling_def]
      rw [sum_odd_coupling_eq_zero
        (alg1Coupling_odd (isUndirectedConnectedWeight_iff.mp hA).2.2.1 p _), smul_zero]
  let vx : ℝ → ℝ := fun t ↦ bregmanConsensusLyapunov f g xStar (fun i ↦ x i t)
  have hvx_ac : ∀ T > η * Tm, AbsolutelyContinuousOnInterval vx (η * Tm) T := fun T hT ↦ by
    have hT0 := (mul_pos hη0 hTm).trans hT
    simp only [vx, bregmanConsensusLyapunov_def]
    refine ac_finset_sum Finset.univ fun i _ ↦ ?_
    have hxi := (hx_ac i T hT0).mono (by
      rw [uIcc_of_le hT.le, uIcc_of_le hT0.le]; exact Icc_subset_Icc_left (mul_pos hη0 hTm).le)
    refine ((LipschitzWith.const (f i xStar)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
        (hxi.comp_of_contDiffAt fun _ _ ↦
          ((isStronglyConvexSmoothCost_iff.mp (hf i)).2.2.1.of_le (by norm_num)).contDiffAt)).sub
      ((((hlip_g i).comp_absolutelyContinuousOnInterval hxi).prodMk
        ((LipschitzWith.const xStar).lipschitzOnWith.absolutelyContinuousOnInterval.sub
          hxi)).comp_of_contDiffAt (φ := fun p : Euc n × Euc n ↦ ⟪p.1, p.2⟫)
          fun _ _ ↦ (contDiff_inner (𝕜 := ℝ) (E := Euc n)).contDiffAt)
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨_, hnnA, hsymmA, hconnA⟩ := isUndirectedConnectedWeight_iff.mp hA
  have halg_pos := hsymmA.algebraicConnectivity_pos_of_connected hnnA hconnA
  have hΨ_pos := maxParam_pos (by omega) fun i ↦ (isStronglyConvexSmoothCost_iff.mp (hf i)).2.1
  have hdecay2 := predefinedTime_scalar_decay_of_ac
    (isTimeScaleFunc_repairedExpPow (undirectedEdgeCount_pos hN hA)
      (div_pos (by positivity : 0 < 4 * A.algebraicConnectivity) hΨ_pos) hp0)
    (mul_pos (sub_pos.mpr hη1) hTm) hvx_ac
    (fun t _ ↦ bregmanConsensusLyapunov_nonneg hf xStar (fun i ↦ x i t)) fun T hT ↦ by
      have hT0 := (mul_pos hη0 hTm).trans hT
      filter_upwards [ae_all_iff.mpr fun i ↦ ae_diff_euc_restrict_Ioc hT.le
        ((hx_ac i T hT0).mono (by
          rw [uIcc_of_le hT.le, uIcc_of_le hT0.le]
          exact Icc_subset_Icc_left (mul_pos hη0 hTm).le)),
        ae_restrict_mem measurableSet_Ioc] with t hdiff hmem hv_pos
      have ht_gt := hmem.1; have ht0 := (mul_pos hη0 hTm).trans ht_gt
      have hfd_eq : ∀ i : Fin N, fderiv ℝ (g i) (x i t) (deriv (x i) t) = -u i t := fun i ↦
        eq_neg_of_add_eq_zero_left
          ((hasDerivAt_sliding_of_integral (hf i) ht0 (hs_eq i) (hu_int i t ht0.le)
            EventuallyEq.rfl ((hu_cont i).mono Ioi_subset_Ici_self) (hdiff i).hasDerivAt).unique
            ((hasDerivAt_const t (0 : Euc n)).congr_of_eventuallyEq (by
              filter_upwards [Ici_mem_nhds ht_gt] with τ hτ; exact hs_zero i τ hτ)))
      rw [(hasDerivAt_bregmanConsensusLyapunov hf xStar fun i ↦ (hdiff i).hasDerivAt).deriv,
        show ∑ i : Fin N, ⟪x i t - xStar, fderiv ℝ (g i) (x i t) (deriv (x i) t)⟫ =
          -K * ∑ i : Fin N, ⟪x i t - xStar, alg1Coupling A p (fun j ↦ x j t) i⟫ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [hfd_eq i]; dsimp only [u]; rw [← neg_smul, real_inner_smul_right]]
      exact step2_bregman_decay_rate hN hA halg_pos le_rfl le_rfl hf hopt
        hη1 hp0 hp1 hTm hc (hzgs t ht_gt.le) hv_pos
  have hx_after : ∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar := fun i t ht ↦
    eq_xStar_of_bregmanConsensusLyapunov_eq_zero hf (hdecay2.2.2 t (by linarith)) i
  exact ⟨hs_zero, hx_after, achievesPredefinedTimeOpt_iff.mpr fun i ↦
    ⟨(by simp [hx_after i Tm le_rfl] : ‖x i Tm - xStar‖ = 0) ▸
      (((hx_cont i).continuousAt (Ici_mem_nhds hTm)).sub continuousAt_const).norm.tendsto,
      fun t ht ↦ by simp [hx_after i t ht.le]⟩⟩

/-! ### 5. Time-Base Generator Approximate Optimization -/

/-- Linear weighted consensus coupling `\sum_j a_{ij} (x_i - x_j)` used in the time-base
generator distributed optimization dynamics. -/
def linearConsensusCoupling {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc n) (i : Fin N) : Euc n :=
  ∑ j : Fin N, A i j • (x i - x j)

/-- Defining formula for `linearConsensusCoupling`. -/
theorem linearConsensusCoupling_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc n) (i : Fin N) :
    linearConsensusCoupling A x i = ∑ j : Fin N, A i j • (x i - x j) := by rfl

/-- Solution predicate for the fully distributed time-base generator optimization dynamics with
scalar time-varying gain `tbg : ℝ → ℝ`. -/
def IsAlg1TimeBaseGenSol {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Euc n → Euc n) (tbg : ℝ → ℝ) (η p Tm : ℝ)
    (x s : Fin N → ℝ → Euc n) : Prop :=
  (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
  (∀ i : Fin N, ContinuousOn (s i) (Set.Ici 0)) ∧
  (∀ i : Fin N, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) +
    ∫ τ in (0 : ℝ)..t, tbg τ • linearConsensusCoupling A (fun j ↦ x j τ) i) ∧
  (∀ i : Fin N, ∀ t > (0 : ℝ), ∃ dx : Euc n, HasDerivAt (x i) dx t ∧
    fderiv ℝ (g i) (x i t) dx =
      -(algSlidingTerm η p Tm (s i t) + tbg t • linearConsensusCoupling A (fun j ↦ x j t) i))

/-- Defining condition of `IsAlg1TimeBaseGenSol`. -/
theorem isAlg1TimeBaseGenSol_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → Euc n → Euc n) (tbg : ℝ → ℝ) (η p Tm : ℝ) (x s : Fin N → ℝ → Euc n) :
    IsAlg1TimeBaseGenSol A g tbg η p Tm x s =
      ((∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0)) ∧
      (∀ i : Fin N, ContinuousOn (s i) (Set.Ici 0)) ∧
      (∀ i : Fin N, ∀ t ≥ (0 : ℝ), s i t = g i (x i t) +
        ∫ τ in (0 : ℝ)..t, tbg τ • linearConsensusCoupling A (fun j ↦ x j τ) i) ∧
      (∀ i : Fin N, ∀ t > (0 : ℝ), ∃ dx : Euc n, HasDerivAt (x i) dx t ∧
        fderiv ℝ (g i) (x i t) dx = -(algSlidingTerm η p Tm (s i t) +
          tbg t • linearConsensusCoupling A (fun j ↦ x j t) i))) := by rfl

/-- Exact sliding-manifold attainment, zero-gradient-sum invariance, and Grönwall Bregman
dissipation bound for the time-base generator optimization dynamics. -/
theorem theorem_PT_Algorithm_timeBaseGen_gronwall {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : Euc n} (hopt : IsGlobalOptTimeInvariant f xStar)
    {tbg : ℝ → ℝ} (htbg_cont : ContinuousOn tbg (Set.Ici 0))
    (htbg_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ tbg t)
    {η p Tm : ℝ} (hη0 : 0 < η) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    {x s : Fin N → ℝ → Euc n} (hsol : IsAlg1TimeBaseGenSol A g tbg η p Tm x s) :
    (∀ i : Fin N, ∀ t ≥ η * Tm, s i t = 0) ∧
      (∀ t ≥ η * Tm, ∑ i : Fin N, g i (x i t) = 0) ∧
      ∀ t ≥ η * Tm,
        bregmanConsensusLyapunov f g xStar (fun i ↦ x i t) ≤
          bregmanConsensusLyapunov f g xStar (fun i ↦ x i (η * Tm)) *
            Real.exp (-(2 * A.algebraicConnectivity / maxParam Ψ) *
              ∫ τ in (η * Tm)..t, tbg τ) := by
  obtain ⟨hx_cont, hs_cont, hs_eq, hdx_all⟩ := hsol
  obtain ⟨_, hnnA, hsymmA, _⟩ := isUndirectedConnectedWeight_iff.mp hA
  let u : Fin N → ℝ → Euc n := fun i τ ↦ tbg τ • linearConsensusCoupling A (fun j ↦ x j τ) i
  have hu_cont : ∀ i : Fin N, ContinuousOn (u i) (Ici 0) := fun i ↦ htbg_cont.smul (by
    simp only [linearConsensusCoupling_def]
    exact continuousOn_finsetSum Finset.univ fun j _ ↦
      (continuousOn_const (c := A i j)).smul ((hx_cont i).sub (hx_cont j)))
  have hu_int : ∀ i : Fin N, ∀ T ≥ (0 : ℝ), IntervalIntegrable (u i) volume 0 T := fun i T hT ↦
    ((hu_cont i).mono (uIcc_of_le hT ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hs_zero : ∀ i : Fin N, ∀ t ≥ η * Tm, s i t = 0 := fun i ↦
    sliding_eq_zero_of_piecewise (hf i) (S := ∅) (fun _ _ ↦ by simp) hη0 hp0 hp1 hTm
      (hs_cont i) (fun T hT ↦ hu_int i T hT.le) (hs_eq i) fun t ht0 _ ↦ by
        obtain ⟨dx, hdx, hfd⟩ := hdx_all i t ht0
        exact ⟨dx, u i, hdx, (hu_cont i).mono Ioi_subset_Ici_self, EventuallyEq.rfl, hfd⟩
  have hlin_odd : ∀ y : Fin N → Euc n, ∀ i j : Fin N,
      A j i • (y j - y i) = -(A i j • (y i - y j)) := fun y i j ↦ by
    rw [hsymmA.apply j i, show y j - y i = -(y i - y j) by abel, smul_neg]
  have hzgs := sum_grad_eq_zero_of_sliding (mul_pos hη0 hTm).le hs_zero
    (fun i T hT ↦ hu_int i T hT.le) hs_eq fun τ _ ↦ by
      dsimp only [u]; rw [← Finset.smul_sum]; simp only [linearConsensusCoupling_def]
      rw [sum_odd_coupling_eq_zero (hlin_odd _), smul_zero]
  set t₀ := η * Tm; have ht₀_pos := mul_pos hη0 hTm
  set α := 2 * A.algebraicConnectivity / maxParam Ψ
  have hΨ_pos := maxParam_pos (by omega) fun i ↦ (isStronglyConvexSmoothCost_iff.mp (hf i)).2.1
  let vx : ℝ → ℝ := fun t ↦ bregmanConsensusLyapunov f g xStar (fun i ↦ x i t)
  let G : ℝ → ℝ := fun t ↦ ∫ τ in t₀..t, tbg τ
  have hG_deriv : ∀ t ≥ t₀, HasDerivAt G (tbg t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      ((htbg_cont.mono (uIcc_of_le ht ▸
        (Icc_subset_Icc_left ht₀_pos.le).trans Icc_subset_Ici_self)).intervalIntegrable)
      ((htbg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter
        isOpen_Ioi t (ht₀_pos.trans_le ht))
      ((htbg_cont.mono Ioi_subset_Ici_self).continuousAt
        (isOpen_Ioi.mem_nhds (ht₀_pos.trans_le ht)))
  refine ⟨hs_zero, hzgs, fun b hb ↦ ?_⟩
  let W : ℝ → ℝ := fun t ↦ vx t * Real.exp (α * G t)
  have hW_deriv : ∀ t ∈ Ioo t₀ b, ∃ w', HasDerivAt W w' t ∧ w' ≤ 0 := fun t ht ↦ by
    have ht0 := ht₀_pos.trans ht.1
    have hex_all : ∀ i : Fin N, ∃ dx : Euc n, HasDerivAt (x i) dx t ∧
        fderiv ℝ (g i) (x i t) dx = (-tbg t) • linearConsensusCoupling A (fun j ↦ x j t) i :=
      fun i ↦ by
        obtain ⟨dx, hdx, hfd⟩ := hdx_all i t ht0
        rw [hs_zero i t ht.1.le, algSlidingTerm_zero, zero_add, ← neg_smul] at hfd
        exact ⟨dx, hdx, hfd⟩
    choose dx hdx hfd using hex_all
    refine ⟨_, (hasDerivAt_bregmanConsensusLyapunov hf xStar hdx).fun_mul
      (((hG_deriv t ht.1.le).const_mul α).exp), ?_⟩
    have hsub : ∑ i : Fin N, ⟪x i t - xStar, linearConsensusCoupling A (fun j ↦ x j t) i⟫ =
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, A i j * ‖x i t - x j t‖ ^ 2 := by
      simp only [linearConsensusCoupling_def]
      rw [sum_inner_sub_odd_coupling (hlin_odd (fun j ↦ x j t))]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hsum_in : ∑ i : Fin N, ⟪x i t - xStar, fderiv ℝ (g i) (x i t) (dx i)⟫ =
        -(tbg t * ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, A i j * ‖x i t - x j t‖ ^ 2)) := by
      rw [← hsub, show -(tbg t * ∑ i : Fin N,
          ⟪x i t - xStar, linearConsensusCoupling A (fun j ↦ x j t) i⟫) =
        -tbg t * ∑ i : Fin N, ⟪x i t - xStar, linearConsensusCoupling A (fun j ↦ x j t) i⟫ by
          ring, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hfd i, real_inner_smul_right]
    have hrate : α * vx t ≤ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        A i j * ‖x i t - x j t‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (bregmanConsensusLyapunov_le_centered_sq hf hopt
        (hzgs t ht.1.le)) (div_nonneg (mul_nonneg two_pos.le
        (Matrix.algebraicConnectivity_nonneg hnnA)) hΨ_pos.le)
      have hlhs : (2 * A.algebraicConnectivity / maxParam Ψ) *
          (maxParam Ψ / 2 * ∑ i : Fin N, ‖x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t‖ ^ 2) =
          A.algebraicConnectivity *
            ∑ i : Fin N, ‖x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t‖ ^ 2 := by
        field_simp [hΨ_pos.ne']
      dsimp only [α, vx]
      linarith [sum_weight_norm_sub_sq_ge_two_mul_algConn hnnA (fun i ↦ x i t)]
    have hsum_le : (∑ i : Fin N, ⟪x i t - xStar, fderiv ℝ (g i) (x i t) (dx i)⟫) +
        vx t * (α * tbg t) ≤ 0 := by
      rw [hsum_in]; nlinarith [mul_le_mul_of_nonneg_left hrate (htbg_nonneg t ht0.le)]
    rw [show (∑ i : Fin N, ⟪x i t - xStar, fderiv ℝ (g i) (x i t) (dx i)⟫) *
        Real.exp (α * G t) + vx t * (Real.exp (α * G t) * (α * tbg t)) =
        ((∑ i : Fin N, ⟪x i t - xStar, fderiv ℝ (g i) (x i t) (dx i)⟫) +
          vx t * (α * tbg t)) * Real.exp (α * G t) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hsum_le (Real.exp_pos _).le
  have hW_anti : AntitoneOn W (Icc t₀ b) := antitoneOn_of_deriv_nonpos (convex_Icc t₀ b)
    (((continuousOn_bregmanConsensusLyapunov hf xStar fun i ↦
        (hx_cont i).mono (Ici_subset_Ici.mpr ht₀_pos.le)).mono Icc_subset_Ici_self).mul <|
      Real.continuous_exp.comp_continuousOn <|
        continuousOn_const.mul fun t ht ↦ (hG_deriv t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (hW_deriv t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht; obtain ⟨_, hd, hw'⟩ := hW_deriv t ht; rwa [hd.deriv])
  have hmul := mul_le_mul_of_nonneg_right
    (by simpa [W, G] using hW_anti (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb : W b ≤ vx t₀)
    (Real.exp_pos (-(α * G b))).le
  rwa [show W b * Real.exp (-(α * G b)) = vx b by
      dsimp only [W]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one],
    show -(α * G b) = -α * G b by ring] at hmul

/-- Predefined-time approximate optimization under the time-base generator algorithm: if the
time-base generator gain integral at `Tm` satisfies the tolerance threshold for `0 < ε` and
diverges as `t → ∞`, then every `IsAlg1TimeBaseGenSol` achieves `AchievesPredefinedTimeApproxOpt`
with tolerance `ε` at predefined time `Tm`. -/
theorem theorem_PT_Algorithm_timeBaseGen_approx {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {f : Fin N → Euc n → ℝ} {g : Fin N → Euc n → Euc n} {ψ Ψ : Fin N → ℝ}
    (hf : ∀ i : Fin N, IsStronglyConvexSmoothCost (f i) (g i) (ψ i) (Ψ i))
    {xStar : Euc n} (hopt : IsGlobalOptTimeInvariant f xStar)
    {tbg : ℝ → ℝ} (htbg_cont : ContinuousOn tbg (Set.Ici 0))
    (htbg_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ tbg t)
    {η p Tm ε : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hTm : 0 < Tm) (hε : 0 < ε) {x s : Fin N → ℝ → Euc n}
    (htbg_Tm : bregmanConsensusLyapunov f g xStar (fun i ↦ x i (η * Tm)) *
      Real.exp (-(2 * A.algebraicConnectivity / maxParam Ψ) *
        ∫ τ in (η * Tm)..Tm, tbg τ) ≤ minParam ψ / 2 * ε ^ 2)
    (htbg_div : Tendsto (fun t ↦ ∫ τ in (η * Tm)..t, tbg τ) atTop atTop)
    (hsol : IsAlg1TimeBaseGenSol A g tbg η p Tm x s) :
    (∀ i : Fin N, ∀ t ≥ η * Tm, s i t = 0) ∧
      (∀ t ≥ η * Tm, ∑ i : Fin N, g i (x i t) = 0) ∧
      AchievesPredefinedTimeApproxOpt x (fun _ ↦ xStar) Tm ε := by
  obtain ⟨hs_zero, hzgs, hgron⟩ := theorem_PT_Algorithm_timeBaseGen_gronwall hN hA hf hopt
    htbg_cont htbg_nonneg hη0 hp0 hp1 hTm hsol
  refine ⟨hs_zero, hzgs, achievesPredefinedTimeApproxOpt_iff.mpr fun i ↦ ?_⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨_, hnnA, hsymmA, hconnA⟩ := isUndirectedConnectedWeight_iff.mp hA
  have halg_pos := hsymmA.algebraicConnectivity_pos_of_connected hnnA hconnA
  have hΨ_pos := maxParam_pos (by omega) fun j ↦ (isStronglyConvexSmoothCost_iff.mp (hf j)).2.1
  have hψ_pos : 0 < minParam ψ := by
    obtain ⟨j, hj⟩ := (Set.finite_range ψ).isClosed.csInf_mem
      (Set.range_nonempty ψ) (Set.finite_range ψ).bddBelow
    exact minParam_def ψ ▸ hj ▸ (isStronglyConvexSmoothCost_iff.mp (hf j)).1
  set α := 2 * A.algebraicConnectivity / maxParam Ψ
  set V0 := bregmanConsensusLyapunov f g xStar (fun j ↦ x j (η * Tm))
  have hηTm_lt : η * Tm < Tm := by nlinarith
  have hnorm_sq_le : ∀ t ≥ η * Tm,
      minParam ψ / 2 * ‖x i t - xStar‖ ^ 2 ≤ V0 * Real.exp (-α * ∫ τ in (η * Tm)..t, tbg τ) :=
    fun t ht ↦ ((mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (minParam_le ψ i) two_pos.le) (sq_nonneg _)).trans
      ((Finset.single_le_sum (f := fun j : Fin N ↦ ψ j / 2 * ‖x j t - xStar‖ ^ 2)
        (fun j _ ↦ by have hψj := (isStronglyConvexSmoothCost_iff.mp (hf j)).1; positivity)
        (Finset.mem_univ i)).trans (bregmanConsensusLyapunov_ge_norm_sq hf xStar _))).trans
      (hgron t ht)
  have hle_eps : ∀ t ≥ Tm, ‖x i t - xStar‖ ≤ ε := fun t ht ↦ by
    have hint1 : IntervalIntegrable tbg volume (η * Tm) Tm :=
      (htbg_cont.mono (uIcc_of_le hηTm_lt.le ▸
        (Icc_subset_Icc_left (mul_pos hη0 hTm).le).trans Icc_subset_Ici_self)).intervalIntegrable
    have hint2 : IntervalIntegrable tbg volume Tm t :=
      (htbg_cont.mono (uIcc_of_le ht ▸
        (Icc_subset_Icc_left hTm.le).trans Icc_subset_Ici_self)).intervalIntegrable
    have hint_ge : (∫ τ in (η * Tm)..Tm, tbg τ) ≤ ∫ τ in (η * Tm)..t, tbg τ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      linarith [intervalIntegral.integral_nonneg (μ := volume) ht
        fun τ hτ ↦ htbg_nonneg τ (hTm.le.trans hτ.1)]
    have hexp_le := Real.exp_le_exp.mpr (show -α * ∫ τ in (η * Tm)..t, tbg τ ≤
      -α * ∫ τ in (η * Tm)..Tm, tbg τ by
        nlinarith [div_pos (by positivity : 0 < 2 * A.algebraicConnectivity) hΨ_pos])
    have habs := sq_le_sq.mp (le_of_mul_le_mul_left ((hnorm_sq_le t (hηTm_lt.le.trans ht)).trans
      ((mul_le_mul_of_nonneg_left hexp_le
        (bregmanConsensusLyapunov_nonneg hf xStar _)).trans htbg_Tm)) (half_pos hψ_pos))
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hε.le] at habs
  refine ⟨fun t ht ↦ hle_eps t ht.le, ⟨‖x i Tm - xStar‖, hle_eps Tm le_rfl,
    ((((hsol.1 i).continuousAt (Ici_mem_nhds hTm)).sub continuousAt_const).norm).tendsto.mono_left
      nhdsWithin_le_nhds⟩, ?_⟩
  have hexp0 : Tendsto (fun t ↦ Real.exp (-α * ∫ τ in (η * Tm)..t, tbg τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (by
      simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (div_pos (by positivity) hΨ_pos) htbg_div))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp (by
        simpa using (hexp0.const_mul V0).const_mul (2 / minParam ψ)))
  filter_upwards [eventually_ge_atTop (η * Tm)] with t ht
  have hm := mul_le_mul_of_nonneg_left (hnorm_sq_le t ht) (div_nonneg two_pos.le hψ_pos.le)
  rw [show (2 / minParam ψ) * (minParam ψ / 2 * ‖x i t - xStar‖ ^ 2) = ‖x i t - xStar‖ ^ 2 by
    field_simp [hψ_pos.ne']] at hm
  simpa only [Real.sqrt_sq (norm_nonneg _), neg_mul] using Real.sqrt_le_sqrt hm

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Witnesses

private def witE0 : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private lemma witE0_apply (k : Fin 1) : witE0 k = 1 := rfl

private lemma norm_witE0 : ‖witE0‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [witE0_apply]

private def witCost (i : Fin 2) (z : Euc 1) : ℝ :=
  if i = 0 then (1 / 2 : ℝ) * ‖z - witE0‖ ^ 2 else (1 / 2 : ℝ) * ‖z + witE0‖ ^ 2

private def witGrad (i : Fin 2) (z : Euc 1) : Euc 1 := if i = 0 then z - witE0 else z + witE0

private lemma witCost_isStronglyConvexSmooth (i : Fin 2) :
    IsStronglyConvexSmoothCost (witCost i) (witGrad i) 1 1 := by
  let b := if i = 0 then witE0 else -witE0
  have hfc : witCost i = fun z ↦ (1 / 2 : ℝ) * ‖z - b‖ ^ 2 := by
    ext z; fin_cases i <;> simp [witCost, b, sub_neg_eq_add]
  have hgc : witGrad i = fun z ↦ z - b := by
    ext z; fin_cases i <;> simp [witGrad, b, sub_neg_eq_add]
  rw [hfc, hgc, isStronglyConvexSmoothCost_iff]
  have hnorm1 : ∀ u : Euc 1, ‖u‖ ^ 2 = (u 0) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hlip : TauCeti.HasLipschitzGrad 1
      (fun z : Euc 1 ↦ (1 / 2 : ℝ) * ‖z - b‖ ^ 2) (fun z ↦ z - b) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [sub_sub_sub_cancel_right]⟩
    simpa [Function.comp_def, div_eq_inv_mul, one_div] using
      ((TauCeti.hasLipschitzGrad_half_norm_sq (E := Euc 1)).hasFDerivAt (x - b)).comp x
        ((hasFDerivAt_id x).sub_const b)
  refine ⟨zero_lt_one, zero_lt_one, contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq
    (𝕜 := ℝ)), ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩, hlip⟩
  simp only [smul_eq_mul, hnorm1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  have hc_eq : c = 1 - a := by linarith
  subst hc_eq; nlinarith [sq_nonneg (x 0 - y 0)]

private lemma witGrad_fderiv (i : Fin 2) (z : Euc 1) :
    fderiv ℝ (witGrad i) z = ContinuousLinearMap.id ℝ (Euc 1) := by
  fin_cases i <;> [exact ((hasFDerivAt_id z).sub_const witE0).fderiv;
    exact ((hasFDerivAt_id z).add_const witE0).fderiv]

private lemma witGrad_hessianL1 (i : Fin 2) : IsHessianL1Bounded (witGrad i) 1 := by
  rw [isHessianL1Bounded_iff]; refine ⟨zero_le_one, fun x m ↦ ?_⟩
  fin_cases m; simp [witGrad_fderiv]

private lemma witCost_globalOpt : IsGlobalOptTimeInvariant witCost 0 := by
  rw [isGlobalOptTimeInvariant_iff_sum_grad_eq_zero (by decide) witCost_isStronglyConvexSmooth]
  simp [Fin.sum_univ_two, witGrad]

private lemma ones2_param :
    maxParam (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 ∧ minParam (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 :=
  ⟨le_antisymm (maxParam_le fun _ ↦ le_rfl) (le_maxParam (fun _ : Fin 2 ↦ (1 : ℝ)) 0),
    le_antisymm (minParam_le (fun _ : Fin 2 ↦ (1 : ℝ)) 0) (le_minParam fun _ ↦ le_rfl)⟩

/-- Concrete non-vacuity witness for `theorem_PT_Algorithm_timeBaseGen_approx` on `K_2` with
distinct local minimizers `\pm e_0`, initial state `x_0(0) = e_0 \neq 0 = x^*`, and
strictly positive decaying error `‖x_i(t) - x^*‖ = e^{-4t} > 0`. -/
theorem timeBaseGen_alg1_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → Euc 1 → ℝ) (g : Fin 2 → Euc 1 → Euc 1)
      (x s : Fin 2 → ℝ → Euc 1),
      IsUndirectedConnectedWeight A ∧
      (∀ i : Fin 2, IsStronglyConvexSmoothCost (f i) (g i) 1 1) ∧
      IsGlobalOptTimeInvariant f 0 ∧ x 0 0 ≠ 0 ∧ x 0 1 ≠ 0 ∧
      IsAlg1TimeBaseGenSol A g (fun _ ↦ 2) (1 / 2) (1 / 4) 1 x s ∧
      AchievesPredefinedTimeApproxOpt x (fun _ ↦ 0) 1 (Real.exp (-3)) := by
  let x : Fin 2 → ℝ → Euc 1 := fun i t ↦
    if i = 0 then Real.exp (-(4 * t)) • witE0 else (-Real.exp (-(4 * t))) • witE0
  let s : Fin 2 → ℝ → Euc 1 := fun _ _ ↦ 0
  have hcoup : ∀ i : Fin 2, ∀ τ : ℝ,
      (2 : ℝ) • linearConsensusCoupling complete2Matrix (fun j ↦ x j τ) i =
        if i = 0 then (4 * Real.exp (-(4 * τ))) • witE0
        else (-(4 * Real.exp (-(4 * τ)))) • witE0 := fun i τ ↦ by
    fin_cases i <;> ext k <;> fin_cases k <;>
      simp [linearConsensusCoupling_def, Fin.sum_univ_two, x, witE0_apply] <;> ring
  have hexp_d : ∀ τ : ℝ, HasDerivAt (fun r ↦ Real.exp (-(4 * r)))
      (-(4 * Real.exp (-(4 * τ)))) τ := fun τ ↦
    (HasDerivAt.exp (f := fun r : ℝ ↦ -(4 * r))
      (((hasDerivAt_id' τ).const_mul 4).neg)).congr_deriv (by ring)
  have hexp_c : Continuous (fun r : ℝ ↦ Real.exp (-(4 * r))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hsol : IsAlg1TimeBaseGenSol complete2Matrix witGrad (fun _ ↦ 2) (1 / 2) (1 / 4) 1 x s := by
    refine ⟨fun i ↦ ?_, fun _ ↦ continuousOn_const, fun i t _ ↦ ?_, fun i t _ ↦ ?_⟩
    · fin_cases i <;> [exact (hexp_c.smul continuous_const).continuousOn;
        exact (hexp_c.neg.smul continuous_const).continuousOn]
    · have hce : Continuous
          (fun r ↦ (2 : ℝ) • linearConsensusCoupling complete2Matrix (fun j ↦ x j r) i) :=
        (by fin_cases i <;> [exact (continuous_const.mul hexp_c).smul continuous_const;
          exact (continuous_const.mul hexp_c).neg.smul continuous_const] :
            Continuous (fun r ↦ if i = 0 then (4 * Real.exp (-(4 * r))) • witE0
              else (-(4 * Real.exp (-(4 * r)))) • witE0)).congr fun r ↦ (hcoup i r).symm
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ if i = 0 then
          (1 - Real.exp (-(4 * r))) • witE0 else (Real.exp (-(4 * r)) - 1) • witE0)
        (fun r _ ↦ by
          rw [hcoup i r]; fin_cases i
          · simpa using ((hasDerivAt_const r (1 : ℝ)).sub (hexp_d r)).smul_const witE0
          · simpa using ((hexp_d r).sub_const 1).smul_const witE0) (hce.intervalIntegrable 0 t)]
      fin_cases i <;> ext k <;> fin_cases k <;> simp [s, witGrad, x, witE0_apply]
    · fin_cases i
      · refine ⟨_, (hexp_d t).smul_const witE0, ?_⟩
        rw [witGrad_fderiv, ContinuousLinearMap.id_apply]
        change _ = -(algSlidingTerm (1 / 2) (1 / 4) 1 0 +
          (2 : ℝ) • linearConsensusCoupling complete2Matrix (fun j ↦ x j t) 0)
        rw [hcoup 0 t]; simp [neg_smul]
      · refine ⟨(4 * Real.exp (-(4 * t))) • witE0,
          ((hexp_d t).neg.smul_const witE0).congr_deriv (by simp), ?_⟩
        rw [witGrad_fderiv, ContinuousLinearMap.id_apply]
        change _ = -(algSlidingTerm (1 / 2) (1 / 4) 1 0 +
          (2 : ℝ) • linearConsensusCoupling complete2Matrix (fun j ↦ x j t) 1)
        rw [hcoup 1 t]; simp [neg_smul]
  have htbg_Tm : bregmanConsensusLyapunov witCost witGrad 0 (fun i ↦ x i ((1 / 2 : ℝ) * 1)) *
      Real.exp (-(2 * complete2Matrix.algebraicConnectivity /
        maxParam (fun _ : Fin 2 ↦ (1 : ℝ))) * ∫ _τ in ((1 / 2 : ℝ) * 1)..1, (2 : ℝ)) ≤
      minParam (fun _ : Fin 2 ↦ (1 : ℝ)) / 2 * Real.exp (-3) ^ 2 := by
    have hV_half : bregmanConsensusLyapunov witCost witGrad 0 (fun i ↦ x i ((1 / 2 : ℝ) * 1)) =
        Real.exp (-4) := by
      have hnorm1 : ∀ u : Euc 1, ‖u‖ ^ 2 = (u 0) ^ 2 := fun u ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      rw [bregmanConsensusLyapunov_def, Fin.sum_univ_two]
      simp only [witCost, witGrad, x, Fin.isValue, ↓reduceIte, one_ne_zero, hnorm1,
        PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, witE0_apply]
      have hexp_sq : Real.exp (-(4 * ((1 / 2 : ℝ) * 1))) ^ 2 = Real.exp (-4) := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
      linarith [hexp_sq]
    rw [hV_half, algebraicConnectivity_complete2Matrix, ones2_param.1, ones2_param.2,
      intervalIntegral.integral_const, smul_eq_mul,
      show -(2 * 2 / 1) * ((1 - 1 / 2 * 1) * 2) = (-4 : ℝ) by norm_num,
      ← Real.exp_add, show (-4 : ℝ) + -4 = -8 by norm_num,
      sq, ← Real.exp_add, show (-3 : ℝ) + -3 = -6 by norm_num]
    have hm := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp 2] : (2 : ℝ) ≤ Real.exp 2) (Real.exp_pos (-8)).le
    rw [← Real.exp_add, show (2 : ℝ) + -8 = -6 by norm_num] at hm; linarith
  have htbg_div : Tendsto (fun t ↦ ∫ _τ in ((1 / 2 : ℝ) * 1)..t, (2 : ℝ)) atTop atTop :=
    (show (fun t : ℝ ↦ ∫ _τ in ((1 / 2 : ℝ) * 1)..t, (2 : ℝ)) = fun t ↦ 2 * t + (-1) from
      funext fun t ↦ by rw [intervalIntegral.integral_const, smul_eq_mul]; ring) ▸
      (tendsto_id.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
  exact ⟨complete2Matrix, witCost, witGrad, x, s, isUndirectedConnectedWeight_complete2Matrix,
    witCost_isStronglyConvexSmooth, witCost_globalOpt,
    fun h ↦ by simpa [x, norm_witE0] using congr_arg norm h,
    fun h ↦ by simpa [x, norm_smul, norm_witE0, (Real.exp_pos (-4)).ne'] using congr_arg norm h,
    hsol, (theorem_PT_Algorithm_timeBaseGen_approx (by decide)
      isUndirectedConnectedWeight_complete2Matrix witCost_isStronglyConvexSmooth witCost_globalOpt
      continuousOn_const (fun _ _ ↦ by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) zero_lt_one (Real.exp_pos (-3)) htbg_Tm htbg_div hsol).2.2⟩

/-- Concrete non-vacuity witness for `theorem_PT_Algorithm_disturbance_repaired` and
`theorem_PT_Algorithm_switching_repaired` featuring non-equilibrium initial state
`x_0(0) = e_0 \neq 0 = x^*`, nonzero sinusoidal disturbance `d_0(t) = \sin(t) e_0`, and
piecewise-constant switching graph `A_{\mathrm{sw}}(t)` jumping at `t = 1/2`. -/
theorem disturbed_and_switching_alg1_witness :
    ∃ (A_fixed : Matrix (Fin 2) (Fin 2) ℝ) (A_sw : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (S : Set ℝ)
      (f : Fin 2 → Euc 1 → ℝ) (g : Fin 2 → Euc 1 → Euc 1) (d x s : Fin 2 → ℝ → Euc 1),
      IsUndirectedConnectedWeight A_fixed ∧
      IsSwitchingUndirectedConnectedWeight A_sw S 2 ∧
      (∀ t ≥ (0 : ℝ), undirectedEdgeCount (A_sw t) ≤ 1) ∧
      A_sw 0 ≠ A_sw 1 ∧ d 0 (Real.pi / 2) ≠ 0 ∧ x 0 0 ≠ 0 ∧
      (∀ i : Fin 2, IsStronglyConvexSmoothCost (f i) (g i) 1 1) ∧
      (∀ i : Fin 2, IsHessianL1Bounded (g i) 1) ∧
      (∀ i : Fin 2, ∀ t ≥ (0 : ℝ), ∑ m : Fin 1, |d i t m| ≤ 1) ∧
      IsGlobalOptTimeInvariant f 0 ∧
      IsAlg1DisturbedFilippovSol A_fixed g d (1 / 2) (1 / 4) 1 1 1 x s ∧
      IsAlg1SwitchingSol A_sw S g (1 / 2) (1 / 4) 1 1 x s ∧
      (∀ i : Fin 2, ∀ t ≥ (1 : ℝ), x i t = 0) ∧
      AchievesPredefinedTimeOpt x (fun _ ↦ 0) 1 := by
  let Φ : ℝ → ℝ := gammaExpTimeScale 1 (1 / 4) 1 (3 / 4)
  have hΦ : ODE.IsTimeScaleFunc Φ :=
    isTimeScaleFunc_gammaExp (α := 1) (p := 1 / 4) (β := 1) (q := 3 / 4)
      zero_lt_one (by norm_num) (by norm_num)
  let u := ODE.timeScaleSol Φ (1 / 16) 4 0
  let tStar := (1 / 16 : ℝ) * ODE.timeScaleIntegral Φ 4
  have htStar_eq : (1 / 16 : ℝ) * ODE.timeScaleIntegral Φ |4| = tStar := by
    rw [show |(4 : ℝ)| = 4 by norm_num]
  have htStar_lt : tStar < 1 / 16 :=
    mul_lt_of_lt_one_right (by norm_num) (ODE.timeScaleIntegral_lt_one hΦ (by norm_num))
  let r : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.sqrt (u t)
  let x : Fin 2 → ℝ → Euc 1 := fun i t ↦ if i = 0 then r t • witE0 else (-r t) • witE0
  let s : Fin 2 → ℝ → Euc 1 := fun _ _ ↦ 0
  let d : Fin 2 → ℝ → Euc 1 := fun i t ↦
    if i = 0 then Real.sin t • witE0 else (-Real.sin t) • witE0
  let A_sw : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    if t < 1 / 2 then complete2Matrix else (2 : ℝ) • complete2Matrix
  let S : Set ℝ := {tStar, 1 / 2}
  have hu_nn : ∀ t : ℝ, 0 ≤ u t := fun t ↦ by
    dsimp only [u]
    rw [ODE.timeScaleSol_def, Real.sign_of_pos (by norm_num : (0 : ℝ) < 4), one_mul]
    split_ifs <;> [exact ODE.timeScaleInv_nonneg Φ _; exact le_rfl]
  have hr0 : r 0 = 1 := by
    dsimp only [r, u]; rw [ODE.timeScaleSol_init hΦ (by norm_num) 4 0,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]; norm_num
  have hx_cont : ∀ i : Fin 2, ContinuousOn (x i) (Ici 0) := fun i ↦ by
    have hrc : ContinuousOn r (Ici 0) := continuousOn_const.mul
      (Real.continuous_sqrt.comp_continuousOn (ODE.continuousOn_timeScaleSol hΦ (by norm_num) 4 0))
    fin_cases i <;> [exact hrc.smul continuousOn_const; exact hrc.neg.smul continuousOn_const]
  have hcoup_eq : ∀ i : Fin 2, ∀ t : ℝ,
      (2 * (1 : ℝ) / ((1 / 4) * (1 - 1 / 2) * 1)) •
        alg1Coupling complete2Matrix (1 / 4) (fun j ↦ x j t) i =
      if i = 0 then (16 * Real.exp (u t ^ (1 / 4 : ℝ)) * u t ^ (1 / 4 : ℝ)) • witE0
      else (-(16 * Real.exp (u t ^ (1 / 4 : ℝ)) * u t ^ (1 / 4 : ℝ))) • witE0 := fun i t ↦ by
    have hsub01 : x 0 t - x 1 t = Real.sqrt (u t) • witE0 := by
      ext k; fin_cases k; simp [x, r, witE0_apply]; ring
    have hnorm_sub : ‖Real.sqrt (u t) • witE0‖ ^ 2 = u t := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_witE0, mul_one,
        Real.sq_sqrt (hu_nn t)]
    have hsig : ODE.signedRpow (1 / 2 : ℝ) (Real.sqrt (u t)) = u t ^ (1 / 4 : ℝ) := by
      rcases (hu_nn t).eq_or_lt with h0 | hpos
      · rw [← h0, Real.sqrt_zero, ODE.signedRpow_zero_right, Real.zero_rpow (by norm_num)]
      · rw [ODE.signedRpow_of_pos (Real.sqrt_pos.mpr hpos), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hpos.le]; norm_num
    have hzrp : (0 : ℝ) ^ (1 - 1 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    fin_cases i
    · change (2 * (1 : ℝ) / ((1 / 4) * (1 - 1 / 2) * 1)) •
        alg1Coupling complete2Matrix (1 / 4) (fun j ↦ x j t) 0 =
        (16 * Real.exp (u t ^ (1 / 4 : ℝ)) * u t ^ (1 / 4 : ℝ)) • witE0
      rw [alg1Coupling_def, Fin.sum_univ_two, hsub01]; ext k; fin_cases k
      simp only [complete2Matrix_apply, Fin.isValue, ↓reduceIte, zero_ne_one, hzrp, mul_zero,
        zero_smul, zero_add, one_mul, Real.one_rpow, hnorm_sub, PiLp.smul_apply, sigVec_apply,
        witE0_apply, mul_one, show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num, hsig, smul_eq_mul]
      ring
    · change (2 * (1 : ℝ) / ((1 / 4) * (1 - 1 / 2) * 1)) •
        alg1Coupling complete2Matrix (1 / 4) (fun j ↦ x j t) 1 =
        (-(16 * Real.exp (u t ^ (1 / 4 : ℝ)) * u t ^ (1 / 4 : ℝ))) • witE0
      rw [alg1Coupling_def, Fin.sum_univ_two, show x 1 t - x 0 t = -(Real.sqrt (u t) • witE0) by
        rw [← neg_sub, hsub01]]
      ext k; fin_cases k
      simp only [complete2Matrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero, hzrp, mul_zero,
        zero_smul, add_zero, one_mul, Real.one_rpow, norm_neg, hnorm_sub, sigVec_neg, smul_neg,
        PiLp.smul_apply, PiLp.neg_apply, sigVec_apply, witE0_apply, mul_one,
        show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num, hsig, smul_eq_mul]; ring
  have hr_deriv : ∀ t > (0 : ℝ), t ≠ tStar →
      HasDerivAt r (-(16 * Real.exp (u t ^ (1 / 4 : ℝ)) * u t ^ (1 / 4 : ℝ))) t := by
    intro t ht0 hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ht_lt : t < 0 + (1 / 16 : ℝ) * ODE.timeScaleIntegral Φ |4| := by
        rw [zero_add, htStar_eq]; exact hlt
      have hu_pos : 0 < u t := lt_of_le_of_ne (hu_nn t) (Ne.symm
        (ODE.timeScaleSol_ne_zero_of_lt hΦ (by norm_num : (0 : ℝ) < 1 / 16) ⟨ht0.le, ht_lt⟩))
      have hdu := ODE.hasDerivAt_timeScaleSol_of_lt hΦ (by norm_num : (0 : ℝ) < 1 / 16)
        (x₀ := 4) (t₀ := 0) ⟨ht0, ht_lt⟩
      have hpsi : -(1 / (1 / 16 : ℝ)) * ODE.timeScalePsi Φ (u t) =
          -64 * Real.exp (u t ^ (1 / 4 : ℝ)) * u t ^ (3 / 4 : ℝ) := by
        rw [ODE.timeScalePsi_of_pos hu_pos]; dsimp only [Φ]; rw [gammaExpTimeScale_def,
          show (1 * (3 / 4 : ℝ) - 1) / (1 / 4) = -1 by norm_num,
          show (1 - 1 * (3 / 4 : ℝ)) / (1 / 4) = 1 by norm_num, Real.one_rpow, Real.Gamma_one,
          show (-1 : ℝ) * u t ^ (1 / 4 : ℝ) = -(u t ^ (1 / 4 : ℝ)) by ring, Real.exp_neg,
          show -(1 * (3 / 4 : ℝ)) = -(3 / 4 : ℝ) by ring, Real.rpow_neg hu_pos.le]
        field_simp [(Real.exp_pos _).ne', (Real.rpow_pos_of_pos hu_pos (3 / 4 : ℝ)).ne']; ring
      rw [hpsi] at hdu; refine ((hdu.sqrt hu_pos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
      have hpow : u t ^ (3 / 4 : ℝ) / Real.sqrt (u t) = u t ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hu_pos]; norm_num
      have hsq_ne := (Real.sqrt_pos.mpr hu_pos).ne'
      calc (1 / 2 : ℝ) * ((-64 * Real.exp (u t ^ (1 / 4 : ℝ)) * u t ^ (3 / 4 : ℝ)) /
              (2 * Real.sqrt (u t)))
          = -16 * Real.exp (u t ^ (1 / 4 : ℝ)) * (u t ^ (3 / 4 : ℝ) / Real.sqrt (u t)) := by
            field_simp [hsq_ne]; ring
        _ = -(16 * Real.exp (u t ^ (1 / 4 : ℝ)) * u t ^ (1 / 4 : ℝ)) := by rw [hpow]; ring
    · have hu0 : u t = 0 :=
        ODE.timeScaleSol_eq_zero_of_ge (by rw [zero_add, htStar_eq]; exact hgt.le)
      rw [hu0, Real.zero_rpow (by norm_num), mul_zero, neg_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hgt] with τ hτ
        dsimp only [r, u]; rw [ODE.timeScaleSol_eq_zero_of_ge
          (by rw [zero_add, htStar_eq]; exact hτ.le), Real.sqrt_zero, mul_zero])
  have hx_deriv : ∀ i : Fin 2, ∀ t > (0 : ℝ), t ≠ tStar →
      HasDerivAt (x i) (-((2 * (1 : ℝ) / ((1 / 4) * (1 - 1 / 2) * 1)) •
        alg1Coupling complete2Matrix (1 / 4) (fun j ↦ x j t) i)) t := fun i t ht0 hne ↦ by
    rw [hcoup_eq i t]; fin_cases i
    · exact ((hr_deriv t ht0 hne).smul_const witE0).congr_deriv (by simp [neg_smul])
    · exact ((hr_deriv t ht0 hne).neg.smul_const witE0).congr_deriv (by simp)
  let vRhs : Fin 2 → ℝ → Euc 1 := fun i τ ↦
    -((2 * (1 : ℝ) / ((1 / 4) * (1 - 1 / 2) * 1)) •
      alg1Coupling complete2Matrix (1 / 4) (fun j ↦ x j τ) i)
  have hvRhs_cont : ∀ i : Fin 2, ContinuousOn (vRhs i) (Ici 0) := fun i ↦
    ((continuousOn_const (c := (2 * (1 : ℝ) / ((1 / 4) * (1 - 1 / 2) * 1)))).smul
      (continuousOn_alg1Coupling_of_fixed complete2Matrix
        (by norm_num) (by norm_num) hx_cont i)).neg
  have hx_ac : ∀ i : Fin 2, ∀ T > (0 : ℝ), AbsolutelyContinuousOnInterval (x i) 0 T :=
    fun i T hT ↦ ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      ((hx_cont i).mono (uIcc_of_le hT.le ▸ Icc_subset_Ici_self)) (Set.countable_singleton tStar)
      (fun t ht ↦ hx_deriv i t (by simpa [min_eq_left hT.le] using ht.1.1) ht.2)
      ((hvRhs_cont i).mono (uIcc_of_le hT.le ▸ Icc_subset_Ici_self)).intervalIntegrable
  have hs_rel : ∀ i : Fin 2, ∀ t ≥ (0 : ℝ), s i t = witGrad i (x i t) +
      ∫ τ in (0 : ℝ)..t, (2 * (1 : ℝ) / ((1 / 4) * (1 - 1 / 2) * 1)) •
        alg1Coupling complete2Matrix (1 / 4) (fun j ↦ x j τ) i := fun i t ht ↦ by
    have hint_v := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (x i) (vRhs i) ht
      (Set.countable_singleton tStar) ((hx_cont i).mono Icc_subset_Ici_self)
      (fun τ hτ ↦ hx_deriv i τ hτ.1.1 hτ.2)
      ((hvRhs_cont i).mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
    rw [show (∫ τ in (0 : ℝ)..t, (2 * (1 : ℝ) / ((1 / 4) * (1 - 1 / 2) * 1)) •
        alg1Coupling complete2Matrix (1 / 4) (fun j ↦ x j τ) i) = -(x i t - x i 0) by
      rw [← hint_v, ← intervalIntegral.integral_neg]; simp only [vRhs, neg_neg]]
    fin_cases i <;> simp [s, witGrad, x, hr0]
  have hd_int : ∀ i : Fin 2, ∀ T > (0 : ℝ), IntervalIntegrable (d i) volume 0 T := fun i T _ ↦
    (by fin_cases i <;> [exact Real.continuous_sin.smul continuous_const;
      exact Real.continuous_sin.neg.smul continuous_const] :
        Continuous (d i)).intervalIntegrable 0 T
  have hsol_dist : IsAlg1DisturbedFilippovSol complete2Matrix witGrad d
      (1 / 2) (1 / 4) 1 1 1 x s := by
    refine ⟨d, fun i t _ l ↦ ?_, hx_ac, fun i T hT ↦ ⟨hd_int i T hT, hd_int i T hT⟩,
      hs_rel, fun i T hT ↦ ?_⟩
    · fin_cases l; change d i t 0 ∈ ODE.setValuedSgn 0; rw [ODE.setValuedSgn_zero]
      fin_cases i
      · change Real.sin t * witE0 0 ∈ Icc (-1) 1
        rw [witE0_apply, mul_one]; exact ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩
      · change (-Real.sin t) * witE0 0 ∈ Icc (-1) 1
        rw [witE0_apply, mul_one]
        exact ⟨neg_le_neg (Real.sin_le_one t), neg_le.mp (Real.neg_one_le_sin t)⟩
    · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton tStar)),
        ae_restrict_mem measurableSet_Ioc] with t ht_ne hmem
      rw [(hx_deriv i t hmem.1 ht_ne).deriv, witGrad_fderiv, ContinuousLinearMap.id_apply]
      simp [s, one_smul]; abel
  have hcoup_sw : ∀ i : Fin 2, ∀ t ≥ (0 : ℝ),
      alg1Coupling (A_sw t) (1 / 4) (fun j ↦ x j t) i =
        alg1Coupling complete2Matrix (1 / 4) (fun j ↦ x j t) i := fun i t _ ↦ by
    dsimp only [A_sw]; split_ifs with hlt
    · rfl
    · have hr_z : r t = 0 := by
        dsimp only [r, u]; rw [ODE.timeScaleSol_eq_zero_of_ge (by
          rw [zero_add, htStar_eq]
          exact ((htStar_lt.trans (by norm_num)).trans_le (not_lt.mp hlt)).le),
          Real.sqrt_zero, mul_zero]
      simp [x, hr_z, alg1Coupling_def]
  have hA2_conn : IsUndirectedConnectedWeight ((2 : ℝ) • complete2Matrix) := by
    obtain ⟨_, hnn, _, _⟩ := isUndirectedConnectedWeight_iff.mp
      isUndirectedConnectedWeight_complete2Matrix
    rw [isUndirectedConnectedWeight_iff]
    refine ⟨fun i ↦ by simp [complete2Matrix_apply], fun i j ↦ mul_nonneg two_pos.le (hnn i j),
      by ext i j; simp [Matrix.transpose_apply, complete2Matrix_apply, eq_comm],
      SimpleGraph.Connected.mk fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable <| (Matrix.supportSimpleGraph_adj ..).mpr
        ⟨huv, by simp [complete2Matrix_apply, huv], by simp [complete2Matrix_apply, Ne.symm huv]⟩
  have hsw_assm : IsSwitchingUndirectedConnectedWeight A_sw S 2 := by
    rw [isSwitchingUndirectedConnectedWeight_iff]
    refine ⟨two_pos, fun b _ ↦ ((Set.finite_singleton (1 / 2 : ℝ)).insert tStar).inter_of_left _,
      fun t _ ↦ ?_, ⟨2, two_pos.le, fun t _ i j ↦ ?_⟩, fun t _ htS ↦ ?_⟩
    · dsimp only [A_sw]; split_ifs
      · exact ⟨isUndirectedConnectedWeight_complete2Matrix,
          algebraicConnectivity_complete2Matrix.ge⟩
      · refine ⟨hA2_conn, algebraicConnectivity_complete2Matrix.ge.trans
          (Matrix.algebraicConnectivity_mono
            (isUndirectedConnectedWeight_iff.mp isUndirectedConnectedWeight_complete2Matrix).2.1
            fun i j ↦ ?_)⟩
        simp only [Matrix.smul_apply, smul_eq_mul, complete2Matrix_apply]; split_ifs <;> norm_num
    · dsimp only [A_sw]; split_ifs <;> simp only [Matrix.smul_apply, smul_eq_mul,
        complete2Matrix_apply] <;> split_ifs <;> norm_num
    · rcases lt_or_gt_of_ne (show t ≠ 1 / 2 from fun h ↦ htS (by simp [S, h])) with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt] with τ (hτ : τ < 1 / 2)
        simp only [A_sw, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hτ).elim)]
      · filter_upwards [Ioi_mem_nhds hgt] with τ (hτ : 1 / 2 < τ)
        simp only [A_sw, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hgt.le h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hτ.le h).elim)]
  have hsol_sw : IsAlg1SwitchingSol A_sw S witGrad (1 / 2) (1 / 4) 1 1 x s := by
    rw [isAlg1SwitchingSol_def]
    refine ⟨hx_cont, fun _ ↦ continuousOn_const, fun i T hT ↦ ?_, fun i t ht ↦ ?_,
      fun i t ht0 htS ↦ ?_⟩
    · refine ((hvRhs_cont i).neg.mono (uIcc_of_le hT.le ▸ Icc_subset_Ici_self))
        |>.intervalIntegrable.congr_ae ?_
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
      rw [uIoc_of_le hT.le] at hτ; change -vRhs i τ = _
      simp only [vRhs, neg_neg, hcoup_sw i τ hτ.1.le]
    · rw [hs_rel i t ht]; congr 1
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
      rw [uIoc_of_le ht] at hτ; rw [hcoup_sw i τ hτ.1.le]
    · refine ⟨_, hx_deriv i t ht0 (fun h ↦ htS (by simp [S, h])), ?_⟩
      rw [witGrad_fderiv, ContinuousLinearMap.id_apply, hcoup_sw i t ht0.le]; simp [s]
  have hd_l1 : ∀ i : Fin 2, ∀ t ≥ (0 : ℝ), ∑ m : Fin 1, |d i t m| ≤ 1 := fun i t _ ↦ by
    fin_cases i <;> simp [d, witE0_apply, Real.abs_sin_le_one]
  have hconv := theorem_PT_Algorithm_disturbance_repaired (by decide)
    isUndirectedConnectedWeight_complete2Matrix witCost_isStronglyConvexSmooth witGrad_hessianL1
    hd_l1 witCost_globalOpt (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    (by norm_num) (by
      rw [undirectedEdgeCount_complete2Matrix, kappaFactor_one, ones2_param.1,
        algebraicConnectivity_complete2Matrix]; norm_num) hsol_dist
  exact ⟨complete2Matrix, A_sw, S, witCost, witGrad, d, x, s,
    isUndirectedConnectedWeight_complete2Matrix, hsw_assm,
    fun t _ ↦ (undirectedEdgeCount_le_choose_two (A_sw t)).trans (by norm_num),
    fun h ↦ by
      have h01 := congr_fun (congr_fun h 0) 1
      simp [A_sw, complete2Matrix_apply] at h01; norm_num at h01,
    fun h ↦ by simpa [d, Real.sin_pi_div_two, norm_witE0] using congr_arg norm h,
    fun h ↦ by simpa [x, hr0, norm_witE0] using congr_arg norm h,
    witCost_isStronglyConvexSmooth, witGrad_hessianL1, hd_l1, witCost_globalOpt, hsol_dist,
    hsol_sw, hconv.2.1, hconv.2.2⟩

end Witnesses

end Papers.arxiv_2412_16163
