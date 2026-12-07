module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v2, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2411_03145.CompactCenteredCubeDefs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Regularity on the Centered Hypercube `[-1/2, 1/2]^n` (Theorem 3.7)

Formalizes Theorem 3.7 (`\label{cor:CrAbsContGeneral}`, lines 717–809) of
Philipp J. di Dio, *"Absolutely Continuous Representing Measures of Moment Sequences with an
Emphasis on the Regularity of the Densities"* (`arXiv:2411.03145v2`), under standard Lean axioms,
building on `Papers.arxiv_2411_03145.CompactCenteredCubeDefs`.

## Formalization notes

* **Theorem 3.7 (`\label{cor:CrAbsContGeneral}`, lines 728–765, `arXiv:2411.03145v2`)**:
  Condition (i) omits boundary vanishing on `∂([-1/2, 1/2]^n)`. For `n = 1, r = 0`, `f ≡ 1` is `C^∞`
  with zero interior 2nd derivative yet admits no reflected centered-Bernstein decomposition
  (`crAbsContGeneral_const_one_counterexample`). Requiring `f` to vanish outside `(-1/2, 1/2)^n`
  yields `crAbsContGeneral_iff`.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped NNReal ContDiff Polynomial

/-! ### 3. Truncated Polynomial Kernels and Iterated Antiderivatives -/

section PosKernelAntideriv

private abbrev posM {K : Type*} [MeasurableSpace K] (μ : RadonSignedMeasure K) : Measure K :=
  centeredPosPart μ

private abbrev negM {K : Type*} [MeasurableSpace K] (μ : RadonSignedMeasure K) : Measure K :=
  centeredNegPart μ

private lemma radon_sub {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (μ : RadonSignedMeasure K) {g : K → ℝ} (hg : Continuous g) :
    ∫ᵛ y : K, g y ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] =
      (∫ y : K, g y ∂posM μ) - ∫ y : K, g y ∂negM μ :=
  integral_radonSignedMeasure_sub μ hg

private lemma vectorIntegral_eq_riesz {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : RadonSignedMeasure K) (g : C(K, ℝ)) :
    ∫ᵛ x : K, g x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] =
      signedRieszMarkovEquiv.symm μ g :=
  vectorIntegral_eq_signedRiesz μ g

private def posKernel (m : ℕ) (t y : ℝ) : ℝ :=
  max (t - y) 0 ^ m / (m.factorial : ℝ)

private lemma posKernel_of_le {m : ℕ} {t y : ℝ} (h : y ≤ t) :
    posKernel m t y = (t - y) ^ m / (m.factorial : ℝ) := by
  rw [posKernel, max_eq_left (sub_nonneg.mpr h)]

private lemma posKernel_of_lt {m : ℕ} (hm : 1 ≤ m) {t y : ℝ} (h : t < y) :
    posKernel m t y = 0 := by
  rw [posKernel, max_eq_right (sub_nonpos.mpr h.le), zero_pow (by omega), zero_div]

private lemma continuous_posKernel (m : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ posKernel m p.1 p.2) :=
  (((continuous_fst.sub continuous_snd).max continuous_const).pow m).div_const _

private lemma abs_posKernel_le (m : ℕ) (t y : ℝ) :
    |posKernel m t y| ≤ (|t| + |y|) ^ m / (m.factorial : ℝ) := by
  rw [posKernel, abs_div, Nat.abs_cast, abs_pow]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ m) (Nat.cast_nonneg _)
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [abs_nonneg t, abs_nonneg y, le_abs_self t, neg_le_abs y])
    (by positivity)

private lemma hasDerivAt_posKernel {m : ℕ} (hm : 2 ≤ m) (t y : ℝ) :
    HasDerivAt (fun s ↦ posKernel m s y) (posKernel (m - 1) t y) t := by
  rcases lt_trichotomy y t with hlt | rfl | hgt
  · have hmul : (m : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : m ≠ 0)
    have heq : (m : ℝ) * (t - y) ^ (m - 1) * 1 / (m.factorial : ℝ) = posKernel (m - 1) t y := by
      rw [posKernel_of_le hlt.le, ← hmul, mul_one, mul_div_mul_left _ _ (by positivity)]
    exact heq ▸ ((((hasDerivAt_id t).sub_const y).pow m).div_const
      (m.factorial : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioi.mem_nhds hlt] with s hs using posKernel_of_le hs.le)
  · rw [posKernel_of_le le_rfl, sub_self, zero_pow (by omega : m - 1 ≠ 0), zero_div,
      hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h| ^ (m - 1) / (m.factorial : ℝ)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      rw [posKernel_of_le le_rfl, sub_self, zero_pow (by omega : m ≠ 0), zero_div, sub_zero,
        smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases h0 : 0 ≤ h
      · rw [posKernel_of_le (by linarith), add_sub_cancel_left, abs_div, abs_pow, Nat.abs_cast,
          abs_of_nonneg h0, show h ^ m = h * h ^ (m - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)],
          mul_div_assoc', inv_mul_cancel_left₀ hh]
      · rw [posKernel_of_lt (by omega : 1 ≤ m) (by linarith), abs_zero, mul_zero]
        exact div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
    · simpa [zero_pow (by omega : m - 1 ≠ 0)] using
        (((continuous_abs.pow (m - 1)).div_const (m.factorial : ℝ)).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · refine (posKernel_of_lt (by omega : 1 ≤ m - 1) hgt).symm ▸
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hgt] with s hs using
      posKernel_of_lt (by omega : 1 ≤ m) hs

private def posKernelInt {n k : ℕ} (W : CenteredCube n → ℝ) (u : CenteredCube n → Fin k → ℝ)
    (m : Fin k → ℕ) (ρ : Measure (CenteredCube n)) (x : Fin k → ℝ) : ℝ :=
  ∫ y : CenteredCube n, W y * ∏ j : Fin k, posKernel (m j) (x j) (u y j) ∂ρ

private lemma continuous_posKernelInt {n k : ℕ} {W : CenteredCube n → ℝ} (hW : Continuous W)
    {u : CenteredCube n → Fin k → ℝ} (hu : Continuous u) (hu_bd : ∀ y j, |u y j| ≤ 1 / 2)
    (m : Fin k → ℕ) (ρ : Measure (CenteredCube n)) [IsFiniteMeasure ρ] :
    Continuous (posKernelInt W u m ρ) := by
  let y₀ : CenteredCube n := fun _ ↦ ⟨0, by norm_num, by norm_num⟩
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hW.continuousOn
  have hMw0 : 0 ≤ Mw := (norm_nonneg (W y₀)).trans (hMw y₀ (Set.mem_univ _))
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ continuousAt_of_dominated
    (.of_forall fun x ↦ (hW.mul (continuous_finsetProd _ fun j _ ↦
      (continuous_posKernel _).comp
        (continuous_const.prodMk ((continuous_apply j).comp hu)))).aestronglyMeasurable)
    ?_ (integrable_const (Mw * ∏ j : Fin k, (|x₀ j| + 3 / 2) ^ (m j) / ((m j).factorial : ℝ)))
    (.of_forall fun y ↦ (continuous_const.mul (continuous_finsetProd _ fun j _ ↦
      (continuous_posKernel _).comp ((continuous_apply j).prodMk continuous_const))).continuousAt)
  filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  refine .of_forall fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  refine mul_le_mul (hMw y (Set.mem_univ _)) (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    fun j _ ↦ (abs_posKernel_le _ _ _).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_ _) (Nat.cast_nonneg _)))
    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hMw0
  have h1 : |x j - x₀ j| < 1 := (norm_le_pi_norm (x - x₀) j).trans_lt hx
  linarith [abs_sub_abs_le_abs_sub (x j) (x₀ j), hu_bd y j]

private lemma hasDerivAt_integral_posKernel_meas {n : ℕ} {W v : CenteredCube n → ℝ}
    (hW : Continuous W) (hv : Continuous v) (hv_bd : ∀ y, |v y| ≤ 1 / 2) {M : ℕ} (hM : 2 ≤ M)
    (ρ : Measure (CenteredCube n)) [IsFiniteMeasure ρ] (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ y : CenteredCube n, W y * posKernel M t (v y) ∂ρ)
      (∫ y : CenteredCube n, W y * posKernel (M - 1) t₀ (v y) ∂ρ) t₀ := by
  let y₀ : CenteredCube n := fun _ ↦ ⟨0, by norm_num, by norm_num⟩
  obtain ⟨MW, hMW⟩ := isCompact_univ.exists_bound_of_continuousOn hW.continuousOn
  have hMW0 : 0 ≤ MW := (norm_nonneg (W y₀)).trans (hMW y₀ (Set.mem_univ _))
  have hint m' t : Integrable (fun y ↦ W y * posKernel m' t (v y)) ρ :=
    (hW.mul ((continuous_posKernel m').comp
      (continuous_const.prodMk hv))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ zero_lt_one)
    (.of_forall fun t ↦ (hint M t).aestronglyMeasurable)
    (hint M t₀) (hint (M - 1) t₀).aestronglyMeasurable
    (.of_forall fun y t (ht : |t - t₀| < 1) ↦ ?_)
    (integrable_const (MW * (|t₀| + 3 / 2) ^ (M - 1) / ((M - 1).factorial : ℝ)))
    (.of_forall fun y t _ ↦ (hasDerivAt_posKernel hM t (v y)).const_mul (W y))).2
  rw [Real.norm_eq_abs, abs_mul, mul_div_assoc]
  exact mul_le_mul (hMW y (Set.mem_univ _)) ((abs_posKernel_le _ _ _).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (by linarith [abs_sub_abs_le_abs_sub t t₀, hv_bd y]) _) (Nat.cast_nonneg _)))
    (abs_nonneg _) hMW0

private lemma iteratedDeriv_integral_posKernel_meas {n : ℕ} {W v : CenteredCube n → ℝ}
    (hW : Continuous W) (hv : Continuous v) (hv_bd : ∀ y, |v y| ≤ 1 / 2) {M : ℕ}
    (ρ : Measure (CenteredCube n)) [IsFiniteMeasure ρ] :
    ∀ k : ℕ, k + 1 ≤ M → ∀ t : ℝ,
      iteratedDeriv k (fun s ↦ ∫ y : CenteredCube n, W y * posKernel M s (v y) ∂ρ) t =
        ∫ y : CenteredCube n, W y * posKernel (M - k) t (v y) ∂ρ
  | 0, _, t => by simp
  | k + 1, hk, t => by
    rw [iteratedDeriv_succ,
      funext (iteratedDeriv_integral_posKernel_meas hW hv hv_bd ρ k (by omega))]
    simpa [Nat.sub_sub] using
      (hasDerivAt_integral_posKernel_meas hW hv hv_bd (by omega : 2 ≤ M - k) ρ t).deriv

private lemma iteratedCoordDeriv_posKernelInt {n : ℕ} (ρ : Measure (CenteredCube n))
    [IsFiniteMeasure ρ] :
    ∀ {k : ℕ} {W : CenteredCube n → ℝ} (_ : Continuous W) {u : CenteredCube n → Fin k → ℝ}
      (_ : Continuous u) (_ : ∀ y j, |u y j| ≤ 1 / 2) (m α : Fin k → ℕ) (_ : ∀ j, α j + 1 ≤ m j)
      (x : Fin k → ℝ), iteratedCoordDeriv α (posKernelInt W u m ρ) x = posKernelInt W u (m - α) ρ x
  | 0, _, _, _, _, _, _, _, _, _ => by simp [posKernelInt]
  | k + 1, W, hW, u, hu, hu_bd, m, α, hα, x => by
    rw [iteratedCoordDeriv_succ_dim]
    let u' (y : CenteredCube n) (j : Fin k) : ℝ := u y j.succ
    have hu' : Continuous u' := continuous_pi fun j ↦ (continuous_apply j.succ).comp hu
    have hfn (t : ℝ) : iteratedCoordDeriv (Fin.tail α)
        (fun z ↦ posKernelInt W u m ρ (Fin.cons t z)) (Fin.tail x) =
        ∫ y, (W y * ∏ j : Fin k, posKernel (m j.succ - α j.succ) (x j.succ) (u' y j)) *
          posKernel (m 0) t (u y 0) ∂ρ := by
      let wt y := W y * posKernel (m 0) t (u y 0)
      have hwt : Continuous wt := hW.mul ((continuous_posKernel _).comp
        (continuous_const.prodMk ((continuous_apply 0).comp hu)))
      have hcon z : posKernelInt W u m ρ (Fin.cons t z) = posKernelInt wt u' (Fin.tail m) ρ z := by
        dsimp [posKernelInt, wt, u']; refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only; rw [Fin.prod_univ_succ]; simp [Fin.tail]; ring
      rw [funext hcon, iteratedCoordDeriv_posKernelInt ρ hwt hu' (fun y j ↦ hu_bd y j.succ)
        (Fin.tail m) (Fin.tail α) (fun j ↦ hα j.succ) (Fin.tail x)]
      dsimp [posKernelInt, wt, u']; refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [Fin.tail]; ring
    simp_rw [funext hfn]
    have hW' : Continuous (fun y ↦ W y * ∏ j : Fin k,
        posKernel (m j.succ - α j.succ) (x j.succ) (u' y j)) :=
      hW.mul (continuous_finsetProd _ fun j _ ↦ (continuous_posKernel _).comp
        (continuous_const.prodMk ((continuous_apply j).comp hu')))
    have h_u0 : Continuous (fun y : CenteredCube n ↦ u y 0) := (continuous_apply 0).comp hu
    rw [iteratedDeriv_integral_posKernel_meas hW' h_u0 (fun y ↦ hu_bd y 0) ρ (α 0) (hα 0) (x 0)]
    dsimp [posKernelInt, u']; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [Fin.prod_univ_succ]
    simp only [show m 0 - α 0 = (m - α) 0 from rfl,
      show ∀ j : Fin k, m j.succ - α j.succ = (m - α) j.succ from fun _ ↦ rfl]; ring

private lemma hasCenteredMixedRegularity_posKernelInt {n : ℕ} (r : ℕ)
    (ρ : Measure (CenteredCube n)) [IsFiniteMeasure ρ] :
    HasCenteredMixedRegularity r
      (posKernelInt (fun _ ↦ 1) (fun y j ↦ (y j : ℝ)) (fun _ ↦ r + 1) ρ) := by
  rw [hasCenteredMixedRegularity_iff]
  let u : CenteredCube n → Fin n → ℝ := fun y j ↦ (y j : ℝ)
  have hu : Continuous u := continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)
  have hu_bd y j : |u y j| ≤ 1 / 2 := abs_le.mpr ⟨(y j).2.1, (y j).2.2⟩
  refine ⟨fun α hα ↦ ?_, fun α hα j hj x ↦ ?_⟩
  · rw [funext (iteratedCoordDeriv_posKernelInt ρ continuous_const hu hu_bd (fun _ ↦ r + 1) α
      fun i ↦ by have hi : α i ≤ r := hα i; omega)]
    exact continuous_posKernelInt continuous_const hu hu_bd _ ρ
  · have hfn t : iteratedCoordDeriv α (posKernelInt (fun _ ↦ 1) u (fun _ ↦ r + 1) ρ)
        (Function.update x j t) = posKernelInt (fun _ ↦ 1) u ((fun _ ↦ r + 1) - α) ρ
        (Function.update x j t) :=
      iteratedCoordDeriv_posKernelInt ρ continuous_const hu hu_bd (fun _ ↦ r + 1) α
        (fun i ↦ by have hi : α i ≤ r := hα i; omega) _
    let W' (y : CenteredCube n) : ℝ :=
      ∏ i ∈ Finset.univ.erase j, posKernel (r + 1 - α i) (x i) (u y i)
    have hW' : Continuous W' := continuous_finsetProd _ fun i _ ↦
      (continuous_posKernel _).comp (continuous_const.prodMk ((continuous_apply i).comp hu))
    have hfk t : posKernelInt (fun _ ↦ 1) u ((fun _ ↦ r + 1) - α) ρ (Function.update x j t) =
        ∫ y, W' y * posKernel (r + 1 - α j) t (u y j) ∂ρ := by
      dsimp [posKernelInt, W']; refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
      rw [one_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        Function.update_self, Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)], mul_comm]
    have hres : iteratedCoordDeriv (Function.update α j (α j + 1))
        (posKernelInt (fun _ ↦ 1) u (fun _ ↦ r + 1) ρ) x =
        ∫ y, W' y * posKernel (r + 1 - α j - 1) (x j) (u y j) ∂ρ := by
      rw [iteratedCoordDeriv_posKernelInt ρ continuous_const hu hu_bd (fun _ ↦ r + 1) _
        fun i ↦ by have hi : α i ≤ r := hα i; by_cases h : i = j <;> simp [h] <;> omega]
      dsimp [posKernelInt, W']; refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
      rw [one_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        Function.update_self, show r + 1 - (α j + 1) = r + 1 - α j - 1 by omega,
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)], mul_comm]
    change HasDerivAt (fun t ↦ iteratedCoordDeriv α (posKernelInt (fun _ ↦ 1) u (fun _ ↦ r + 1) ρ)
      (Function.update x j t)) (iteratedCoordDeriv (Function.update α j (α j + 1))
      (posKernelInt (fun _ ↦ 1) u (fun _ ↦ r + 1) ρ) x) (x j)
    simp_rw [funext hfn, funext hfk, hres]
    exact hasDerivAt_integral_posKernel_meas hW' ((continuous_apply j).comp hu)
      (fun y ↦ hu_bd y j) (by have : α j < r := hj; omega) ρ (x j)

private def centeredKernel {n : ℕ} (m : Fin n → ℕ) (μ : RadonSignedMeasure (CenteredCube n))
    (x : Fin n → ℝ) : ℝ :=
  posKernelInt (fun _ ↦ 1) (fun y j ↦ (y j : ℝ)) m (posM μ) x -
    posKernelInt (fun _ ↦ 1) (fun y j ↦ (y j : ℝ)) m (negM μ) x

private lemma centeredKernel_eq_vectorIntegral {n : ℕ} (m : Fin n → ℕ)
    (μ : RadonSignedMeasure (CenteredCube n)) (x : Fin n → ℝ) :
    centeredKernel m μ x = ∫ᵛ y : CenteredCube n, (∏ j : Fin n, posKernel (m j) (x j) (y j : ℝ))
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  have hc : Continuous (fun y : CenteredCube n ↦ ∏ j, posKernel (m j) (x j) (y j : ℝ)) :=
    continuous_finsetProd _ fun j _ ↦ (continuous_posKernel _).comp
      (continuous_const.prodMk (continuous_subtype_val.comp (continuous_apply j)))
  rw [radon_sub μ hc]; simp [centeredKernel, posKernelInt]

private lemma hasCenteredMixedRegularity_centeredKernel {n : ℕ} (r : ℕ)
    (μ : RadonSignedMeasure (CenteredCube n)) :
    HasCenteredMixedRegularity r (centeredKernel (fun _ ↦ r + 1) μ) := by
  have hsub : centeredKernel (fun _ ↦ r + 1) μ =
      posKernelInt (fun _ ↦ 1) (fun y j ↦ (y j : ℝ)) (fun _ ↦ r + 1) (posM μ) +
      fun x ↦ (-1 : ℝ) * posKernelInt (fun _ ↦ 1)
        (fun y j ↦ (y j : ℝ)) (fun _ ↦ r + 1) (negM μ) x :=
    funext fun x ↦ by simp [centeredKernel, sub_eq_add_neg]
  rw [hsub]
  exact (hasCenteredMixedRegularity_posKernelInt r (posM μ)).add
    ((hasCenteredMixedRegularity_posKernelInt r (negM μ)).const_mul (-1))

private lemma integral_zero_of_coord_indep_centered {n r : ℕ}
    {μ : RadonSignedMeasure (CenteredCube n)} {t : (Fin n → ℕ) → ℝ}
    (hμ : ∀ β : Fin n → ℕ, mvMomentDeriv (fun _ ↦ r + 2) t β =
      ∫ᵛ y : CenteredCube n, (∏ j : Fin n, (y j : ℝ) ^ β j)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure])
    (j₀ : Fin n) (k : ℕ) (hk : k ≤ r + 1) (ψ : C(CenteredCube n, ℝ))
    (hψ : ∀ y : CenteredCube n,
      ψ (Function.update y j₀ ⟨0, by norm_num, by norm_num⟩) = ψ y) :
    ∫ᵛ y : CenteredCube n, (y j₀ : ℝ) ^ k * ψ y
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] = 0 := by
  let Λ : StrongDual ℝ C(CenteredCube n, ℝ) := signedRieszMarkovEquiv.symm μ
  let fk : C(CenteredCube n, ℝ) := ⟨fun y ↦ (y j₀ : ℝ) ^ k,
    (continuous_subtype_val.comp (continuous_apply j₀)).pow k⟩
  let π₀ : C(CenteredCube n, CenteredCube n) :=
    ⟨fun y ↦ Function.update y j₀ ⟨0, by norm_num, by norm_num⟩, continuous_pi fun i ↦ by
      by_cases hi : i = j₀
      · subst hi; simpa [Function.update_self] using continuous_const
      · simpa [Function.update_of_ne hi] using
          continuous_apply (A := fun _ : Fin n ↦ CenteredCubePoint) i⟩
  let kill₀ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
    MvPolynomial.aeval (Function.update MvPolynomial.X j₀ 0)
  have hkill_mv (p : MvPolynomial (Fin n) ℝ) :
      mvRieszFunctional (mvMomentDeriv (fun _ ↦ r + 2) t)
        (MvPolynomial.X j₀ ^ k * kill₀ p) = 0 := by
    induction p using MvPolynomial.induction_on' with
    | monomial β c =>
      by_cases hβ0 : β j₀ = 0
      · have hk_eq : kill₀ (MvPolynomial.monomial β c) = MvPolynomial.monomial β c := by
          dsimp only [kill₀]
          rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
          have hprod : (β.prod fun j e ↦
              Function.update (MvPolynomial.X (R := ℝ)) j₀ 0 j ^ e) =
              β.prod fun j e ↦ MvPolynomial.X j ^ e :=
            Finsupp.prod_congr fun j hj ↦ by
              rw [Function.update_of_ne fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hj hβ0]
          rw [hprod, ← MvPolynomial.monomial_eq]
        rw [hk_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
          mvRieszFunctional_monomial, mvMomentDeriv_of_not_le (fun hle ↦ by
            have := hle j₀
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hβ0, add_zero] at this
            omega), mul_zero]
      · have hk0 : kill₀ (MvPolynomial.monomial β c) = 0 := by
          dsimp only [kill₀]
          rw [MvPolynomial.aeval_monomial, Finsupp.prod,
            Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hβ0)
              (by rw [Function.update_self, zero_pow hβ0]), mul_zero]
        rw [hk0, mul_zero, map_zero]
    | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, zero_add]
  have hzero (p : MvPolynomial (Fin n) ℝ) : Λ (fk * (centeredPolyCont p).comp π₀) = 0 := by
    have hcomp : (centeredPolyCont p).comp π₀ = centeredPolyCont (kill₀ p) := by
      ext y; simp only [ContinuousMap.comp_apply, centeredPolyCont_apply,
        ← MvPolynomial.coe_aeval_eq_eval]
      change (MvPolynomial.aeval fun j ↦ (π₀ y j : ℝ)) p =
        ((MvPolynomial.aeval fun j ↦ (y j : ℝ)).comp kill₀) p
      exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by
        by_cases hi : i = j₀ <;> simp [kill₀, π₀, hi]) p
    have heq : fk * (centeredPolyCont p).comp π₀ =
        centeredPolyCont (MvPolynomial.X j₀ ^ k * kill₀ p) := by
      rw [hcomp]; ext y; simp [fk, centeredPolyCont_apply]
    rw [heq, ← vectorIntegral_eq_riesz,
      show (⇑(centeredPolyCont (MvPolynomial.X j₀ ^ k * kill₀ p))) =
        fun y : CenteredCube n ↦ MvPolynomial.eval (fun j ↦ (y j : ℝ))
          (MvPolynomial.X j₀ ^ k * kill₀ p) from funext (centeredPolyCont_apply _),
      ← mvRieszFunctional_eq_integral_radon (fun (y : CenteredCube n) j ↦ (y j : ℝ))
        (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)) hμ _,
      hkill_mv p]
  have heq_fn : (fun g : C(CenteredCube n, ℝ) ↦ Λ (fk * g.comp π₀)) = fun _ ↦ 0 :=
    DenseRange.equalizer (denseRange_centeredPolyCont n)
      (Λ.continuous.comp
        (continuous_const.mul (ContinuousMap.compRightContinuousMap ℝ π₀).continuous))
      continuous_const (funext hzero)
  have h1 := congrFun heq_fn ψ
  have hψ_comp : ψ.comp π₀ = ψ := by ext y; exact hψ y
  rw [hψ_comp, show Λ (fk * ψ) = ∫ᵛ y : CenteredCube n, (fk * ψ) y
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] from
        (vectorIntegral_eq_riesz μ _).symm] at h1
  exact h1

private lemma centeredKernel_vanishes_outside {n r : ℕ}
    {μ : RadonSignedMeasure (CenteredCube n)} {t : (Fin n → ℕ) → ℝ}
    (hμ : ∀ β : Fin n → ℕ, mvMomentDeriv (fun _ ↦ r + 2) t β =
      ∫ᵛ y : CenteredCube n, (∏ j : Fin n, (y j : ℝ) ^ β j)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure])
    {x : Fin n → ℝ} (hx : ∃ j : Fin n, x j ≤ -(1 / 2 : ℝ) ∨ (1 / 2 : ℝ) ≤ x j) :
    centeredKernel (fun _ ↦ r + 1) μ x = 0 := by
  rw [centeredKernel_eq_vectorIntegral]
  obtain ⟨j₀, hj₀ | hj₀⟩ := hx
  · have hz (y : CenteredCube n) : (∏ j : Fin n, posKernel (r + 1) (x j) (y j : ℝ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rcases lt_or_eq_of_le (hj₀.trans (y j₀).2.1) with hlt | heq
      · exact posKernel_of_lt (Nat.succ_pos r) hlt
      · rw [posKernel_of_le heq.ge, heq, sub_self, zero_pow (Nat.succ_ne_zero r), zero_div]
    simp [hz]
  · let ψ : C(CenteredCube n, ℝ) := ⟨fun y ↦ (((r + 1).factorial : ℝ))⁻¹ *
        ∏ j ∈ Finset.univ.erase j₀, posKernel (r + 1) (x j) (y j : ℝ),
      continuous_const.mul (continuous_finsetProd _ fun j _ ↦ (continuous_posKernel _).comp
        (continuous_const.prodMk (continuous_subtype_val.comp (continuous_apply j))))⟩
    have hψ y : ψ (Function.update y j₀ ⟨0, by norm_num, by norm_num⟩) = ψ y := by
      dsimp [ψ]; congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    let Ψ (k : ℕ) : C(CenteredCube n, ℝ) := ⟨fun y ↦ (y j₀ : ℝ) ^ k * ψ y,
      ((continuous_subtype_val.comp (continuous_apply j₀)).pow k).mul ψ.continuous⟩
    let F : C(CenteredCube n, ℝ) := ⟨fun y ↦ ∏ j, posKernel (r + 1) (x j) (y j : ℝ),
      continuous_finsetProd _ fun j _ ↦ (continuous_posKernel _).comp
        (continuous_const.prodMk (continuous_subtype_val.comp (continuous_apply j)))⟩
    have hgtot : F = ∑ k ∈ Finset.range (r + 2),
        ((-1 : ℝ) ^ k * x j₀ ^ (r + 1 - k) * ((r + 1).choose k : ℝ)) • Ψ k := by
      ext y; simp only [F, Ψ, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        posKernel_of_le ((y j₀).2.2.trans hj₀), div_eq_inv_mul, sub_eq_neg_add, add_pow,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_pow]; dsimp [ψ]; ring
    change ∫ᵛ y : CenteredCube n, F y ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] = 0
    rw [vectorIntegral_eq_riesz, hgtot, map_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [map_smul, smul_eq_mul, ← vectorIntegral_eq_riesz]
      change _ * ∫ᵛ y : CenteredCube n, (y j₀ : ℝ) ^ k * ψ y
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] = 0
      rw [integral_zero_of_coord_indep_centered hμ j₀ k
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ψ hψ, mul_zero]

private lemma iteratedDeriv_eq_zero_of_ge : ∀ (k : ℕ) {R : ℝ} {φ : ℝ → ℝ},
    ContDiff ℝ ∞ φ → (∀ t, R ≤ t → φ t = 0) → ∀ t, R ≤ t → iteratedDeriv k φ t = 0
  | 0, _, _, _, hR, t, ht => hR t ht
  | k + 1, R, φ, hφ, hR, t, ht => by
    rw [iteratedDeriv_succ']
    refine iteratedDeriv_eq_zero_of_ge k (contDiff_infty_iff_deriv.mp hφ).2 (fun s hs ↦ ?_) t ht
    have hev u (hu : R < u) : deriv φ u = 0 :=
      ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv using hR v hv.le)).deriv
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact tendsto_nhds_unique
        ((contDiff_infty_iff_deriv.mp hφ).2.continuous.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu
          using (hev u (mem_Ioi.mp hu)).symm))
    · exact hev s hlt

private lemma intervalIntegral_sub_pow_mul_iteratedDeriv_vanish (y R : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hR : ∀ t, R ≤ t → ψ t = 0) : ∀ k a : ℕ, k ≤ a →
    (∫ t in y..R, ((t - y) ^ a / (a.factorial : ℝ)) * iteratedDeriv k ψ t) =
      (-1 : ℝ) ^ k * ∫ t in y..R, ((t - y) ^ (a - k) / ((a - k).factorial : ℝ)) * ψ t
  | 0, a, _ => by simp
  | k + 1, a, hka => by
    have hfac : (a : ℝ) * ((a - 1).factorial : ℝ) = (a.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega)
    have hu t (_ : t ∈ Set.uIcc y R) : HasDerivAt (fun s ↦ (s - y) ^ a / (a.factorial : ℝ))
        ((t - y) ^ (a - 1) / ((a - 1).factorial : ℝ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - y) 1 t := by simpa using (hasDerivAt_id t).sub_const y
      refine ((h1.pow a).div_const (a.factorial : ℝ)).congr_deriv ?_
      rw [mul_one, ← hfac, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega) : (a : ℝ) ≠ 0)]
    have hv t (_ : t ∈ Set.uIcc y R) :
        HasDerivAt (iteratedDeriv k ψ) (iteratedDeriv (k + 1) ψ t) t := by
      rw [show iteratedDeriv (k + 1) ψ t = deriv (iteratedDeriv k ψ) t from
        congrFun iteratedDeriv_succ t]
      exact (hψ.differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) t).hasDerivAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((((continuous_id.sub continuous_const).pow (a - 1)).div_const _).intervalIntegrable y R)
      ((hψ.continuous_iteratedDeriv (k + 1) (by simp)).intervalIntegrable y R)
    rw [hibp, iteratedDeriv_eq_zero_of_ge k hψ hR R le_rfl, mul_zero, sub_self,
      zero_pow (by omega), zero_div, zero_mul, sub_zero, zero_sub,
      intervalIntegral_sub_pow_mul_iteratedDeriv_vanish y R hψ hR k (a - 1) (by omega),
      Nat.sub_sub, show 1 + k = k + 1 by omega, pow_succ]; ring

private lemma intervalIntegral_posKernel_mul_iteratedDeriv_eq {m : ℕ} (hm : 1 ≤ m) {y R : ℝ}
    (hy1 : -(1 / 2 : ℝ) ≤ y) (hyR : y ≤ R) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hR : ∀ t, R ≤ t → φ t = 0) :
    (-1 : ℝ) ^ (m + 1) * ∫ t in (-(1 / 2 : ℝ))..R, posKernel m t y * iteratedDeriv (m + 1) φ t =
      φ y := by
  have hcd_d : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hR_d t (ht : R ≤ t) : deriv φ t = 0 := by
    rw [← iteratedDeriv_one]; exact iteratedDeriv_eq_zero_of_ge 1 hφ hR t ht
  have hint (a b : ℝ) : IntervalIntegrable
      (fun t ↦ posKernel m t y * iteratedDeriv m (deriv φ) t) volume a b :=
    (((continuous_posKernel m).comp (continuous_id.prodMk continuous_const)).mul
      (hcd_d.continuous_iteratedDeriv m (by simp))).intervalIntegrable a b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint (-(1 / 2 : ℝ)) y) (hint y R)
  have hleft : (∫ t in (-(1 / 2 : ℝ))..y, posKernel m t y * iteratedDeriv m (deriv φ) t) = 0 := by
    rw [intervalIntegral.integral_of_le hy1]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · rw [posKernel_of_lt hm hlt, zero_mul]
      · rw [posKernel_of_le le_rfl, sub_self, zero_pow (by omega), zero_div, zero_mul]
  have hright : (∫ t in y..R, posKernel m t y * iteratedDeriv m (deriv φ) t) =
      ∫ t in y..R, ((t - y) ^ m / (m.factorial : ℝ)) * iteratedDeriv m (deriv φ) t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hyR] at ht; rw [posKernel_of_le ht.1]
  simp_rw [iteratedDeriv_succ']
  rw [← hsplit, hleft, zero_add, hright,
    intervalIntegral_sub_pow_mul_iteratedDeriv_vanish y R hcd_d hR_d m m le_rfl]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hφ.differentiable (by simp) t).hasDerivAt)
      (hcd_d.continuous.intervalIntegrable y R), hR R le_rfl, zero_sub,
    ← mul_assoc ((-1 : ℝ) ^ (m + 1)), ← pow_add, show m + 1 + m = 2 * m + 1 by omega,
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_neg]

private lemma integral_box_posKernel_mul_iteratedCoordDeriv_eq {m : ℕ} (hm : 1 ≤ m) {R : ℝ}
    (hR1 : (1 : ℝ) ≤ R) : ∀ {n : ℕ} {φ : (Fin n → ℝ) → ℝ},
      ContDiff ℝ ∞ φ → (∀ x : Fin n → ℝ, (∃ j : Fin n, R ≤ x j) → φ x = 0) →
        ∀ y : CenteredCube n,
          (-1 : ℝ) ^ (n * (m + 1)) *
            ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-(1 / 2 : ℝ)) R),
              (∏ j : Fin n, posKernel m (x j) (y j : ℝ)) *
                iteratedCoordDeriv (fun _ ↦ m + 1) φ x =
            φ (fun j ↦ (y j : ℝ))
  | 0, φ, _, _, y => by
    have hB0 : Set.univ.pi (fun _ : Fin 0 ↦ Set.Icc (-(1 / 2 : ℝ)) R) = Set.univ :=
      Set.eq_univ_of_forall fun _ j ↦ j.elim0
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [Measure.real_def, MeasureTheory.volume_pi, Measure.pi_univ, Fintype.prod_empty,
        ENNReal.toReal_one]
    rw [hB0, Measure.restrict_univ, integral_unique, hvol, one_smul]
    simp only [Nat.zero_mul, pow_zero, one_mul, Fintype.prod_empty, iteratedCoordDeriv_zero_dim]
    exact congrArg φ (Subsingleton.elim _ _)
  | n + 1, φ, hφ, hR, y => by
    let B (k : ℕ) := Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-(1 / 2 : ℝ)) R)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have he_apply (p : ℝ × (Fin n → ℝ)) : e p = Fin.cons p.1 p.2 :=
      funext (Fin.cases (by simp [e]) (fun j ↦ by simp [e]))
    have hpre : e ⁻¹' B (n + 1) = Set.Icc (-(1 / 2 : ℝ)) R ×ˢ B n := by
      ext ⟨t, z⟩; simp only [B, Set.mem_preimage, he_apply, Set.mem_prod, Set.mem_univ_pi]
      exact ⟨fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩, fun ⟨ht, hz⟩ ↦ Fin.cases ht hz⟩
    let K_fn (x : Fin (n + 1) → ℝ) : ℝ :=
      (∏ j : Fin (n + 1), posKernel m (x j) (y j : ℝ)) * iteratedCoordDeriv (fun _ ↦ m + 1) φ x
    have hK_cont : Continuous K_fn := (continuous_finsetProd _ fun j _ ↦
      (continuous_posKernel m).comp ((continuous_apply j).prodMk continuous_const)).mul
      (contDiff_iteratedCoordDeriv (fun _ ↦ m + 1) hφ).continuous
    have hK_int : IntegrableOn (fun q : (Fin n → ℝ) × ℝ ↦ K_fn (e q.swap))
        (B n ×ˢ Set.Icc (-(1 / 2 : ℝ)) R) (volume.prod volume) := by
      rw [show (fun q : (Fin n → ℝ) × ℝ ↦ K_fn (e q.swap)) =
          K_fn ∘ (fun p ↦ Fin.cons p.1 p.2) ∘ Prod.swap from
        funext fun q ↦ congrArg K_fn (he_apply q.swap)]
      exact ((hK_cont.comp ((contDiff_finCons n).continuous.comp
        continuous_swap)).continuousOn).integrableOn_compact
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc)
    have hstep1 : (∫ x in B (n + 1), K_fn x) =
        ∫ z in B n, ∫ t in Set.Icc (-(1 / 2 : ℝ)) R, K_fn (Fin.cons t z) := by
      rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding K_fn (B (n + 1)), hpre,
        Measure.volume_eq_prod ℝ (Fin n → ℝ),
        ← setIntegral_prod_swap (Set.Icc (-(1 / 2 : ℝ)) R) (B n) (fun p ↦ K_fn (e p)),
        setIntegral_prod _ hK_int]
      exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun z _ ↦
        setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by dsimp [Prod.swap]; rw [he_apply]
    have hcons_cd : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℝ ↦
        iteratedCoordDeriv (fun _ ↦ m + 1) (fun w : Fin n → ℝ ↦ φ (Fin.cons q.2 w)) q.1) :=
      (contDiff_iteratedCoordDeriv_param (P := ℝ) (fun _ ↦ m + 1)
        (Φ := fun t w ↦ φ (Fin.cons t w)) (hφ.comp (contDiff_finCons n))).comp
        (contDiff_snd.prodMk contDiff_fst)
    have hinner (z : Fin n → ℝ) :
        (-1 : ℝ) ^ (m + 1) * (∫ t in Set.Icc (-(1 / 2 : ℝ)) R, K_fn (Fin.cons t z)) =
          (∏ j : Fin n, posKernel m (z j) (y j.succ : ℝ)) *
            iteratedCoordDeriv (fun _ ↦ m + 1) (fun w ↦ φ (Fin.cons (y 0 : ℝ) w)) z := by
      let ψ : ℝ → ℝ := fun t ↦ iteratedCoordDeriv (fun _ ↦ m + 1) (fun w ↦ φ (Fin.cons t w)) z
      have hψ_R t (ht : R ≤ t) : ψ t = 0 := by
        have h0 : (fun w : Fin n → ℝ ↦ φ (Fin.cons t w)) = fun _ ↦ (0 : ℝ) * 1 :=
          funext fun w ↦ by rw [zero_mul]; exact hR _ ⟨0, ht⟩
        dsimp [ψ]; rw [h0, iteratedCoordDeriv_const_mul, zero_mul]
      have hψ_cd : ContDiff ℝ ∞ ψ := hcons_cd.comp ((contDiff_const (c := z)).prodMk contDiff_id)
      have hK_eq t : K_fn (Fin.cons t z) = (∏ j : Fin n, posKernel m (z j) (y j.succ : ℝ)) *
          (posKernel m t (y 0 : ℝ) * iteratedDeriv (m + 1) ψ t) := by
        dsimp [K_fn]; rw [Fin.prod_univ_succ, iteratedCoordDeriv_succ_dim]
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, ψ]
        rw [show Fin.tail (fun _ : Fin (n + 1) ↦ m + 1) = fun _ ↦ m + 1 from rfl]; ring
      simp_rw [funext hK_eq]
      rw [MeasureTheory.integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [(y 0).2.1, hR1] : -(1 / 2 : ℝ) ≤ R),
        mul_left_comm]
      exact congrArg _ (intervalIntegral_posKernel_mul_iteratedDeriv_eq hm (y 0).2.1
        ((y 0).2.2.trans (by linarith : (1 / 2 : ℝ) ≤ R)) hψ_cd hψ_R)
    have hφ0_cd : ContDiff ℝ ∞ (fun w : Fin n → ℝ ↦ φ (Fin.cons (y 0 : ℝ) w)) :=
      hφ.comp ((contDiff_finCons n).comp ((contDiff_const (c := (y 0 : ℝ))).prodMk contDiff_id))
    rw [show (n + 1) * (m + 1) = n * (m + 1) + (m + 1) by ring, pow_add, mul_assoc, hstep1,
      ← MeasureTheory.integral_const_mul ((-1 : ℝ) ^ (m + 1)) _, funext hinner]
    change (-1 : ℝ) ^ (n * (m + 1)) * ∫ x in B n,
        (∏ j : Fin n, posKernel m (x j) ((Fin.tail y) j : ℝ)) *
          iteratedCoordDeriv (fun _ ↦ m + 1) (fun w ↦ φ (Fin.cons (y 0 : ℝ) w)) x = _
    rw [integral_box_posKernel_mul_iteratedCoordDeriv_eq hm hR1 hφ0_cd
      (fun w ⟨j, hj⟩ ↦ hR _ ⟨j.succ, hj⟩) (Fin.tail y)]
    congr 1; exact funext (Fin.cases rfl fun _ ↦ rfl)

private lemma hasCenteredGlobalMixedDistDeriv_centeredKernel {n : ℕ} (r : ℕ)
    {μ : RadonSignedMeasure (CenteredCube n)} {t : (Fin n → ℕ) → ℝ}
    (hμ : ∀ β : Fin n → ℕ, mvMomentDeriv (fun _ ↦ r + 2) t β =
      ∫ᵛ y : CenteredCube n, (∏ j : Fin n, (y j : ℝ) ^ β j)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) :
    HasCenteredGlobalMixedDistDeriv (fun _ ↦ r + 2) (centeredKernel (fun _ ↦ r + 1) μ) μ := by
  rw [hasCenteredGlobalMixedDistDeriv_iff]
  let f := centeredKernel (fun _ ↦ r + 1) μ
  refine ⟨(hasCenteredMixedRegularity_centeredKernel r μ).continuous.locallyIntegrable,
    fun φ hφ hφ_comp ↦ ?_⟩
  obtain ⟨M, hM⟩ := hφ_comp.isCompact.bddAbove_image continuous_norm.continuousOn
  let R : ℝ := max (M + 1) 1
  have hR1 : (1 : ℝ) ≤ R := le_max_right _ _
  have hRφ (x : Fin n → ℝ) (hx : ∃ j : Fin n, R ≤ x j) : φ x = 0 := by
    by_contra hne; obtain ⟨j, _⟩ := hx
    have hxM : ‖x‖ ≤ M := hM ⟨x, subset_tsupport φ (Function.mem_support.mpr hne), rfl⟩
    linarith [(le_abs_self (x j)).trans (norm_le_pi_norm x j), le_max_left (M + 1) 1]
  let B := Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-(1 / 2 : ℝ)) R)
  have hf_notB (x : Fin n → ℝ) (hx : x ∉ B) : f x = 0 := centeredKernel_vanishes_outside hμ (by
    by_contra! hall; exact hx fun j _ ↦ ⟨(hall j).1.le, (hall j).2.le.trans (by linarith)⟩)
  have hind : (fun x ↦ f x * iteratedCoordDeriv (fun _ ↦ r + 2) φ x) =
      B.indicator (fun x ↦ f x * iteratedCoordDeriv (fun _ ↦ r + 2) φ x) :=
    funext fun x ↦ by by_cases hx : x ∈ B <;> simp [hx, hf_notB]
  rw [hind, integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  let G : (Fin n → ℝ) × CenteredCube n → ℝ := fun p ↦
    (∏ j : Fin n, posKernel (r + 1) (p.1 j) (p.2 j : ℝ)) *
      iteratedCoordDeriv (fun _ ↦ r + 2) φ p.1
  have hG_cont : Continuous G := by
    dsimp only [G]
    have hc_prod : Continuous fun p : (Fin n → ℝ) × CenteredCube n ↦
        ∏ j : Fin n, posKernel (r + 1) (p.1 j) (p.2 j : ℝ) :=
      continuous_finsetProd Finset.univ fun (j : Fin n) _ ↦
        (continuous_posKernel (r + 1)).comp
          (((continuous_apply (A := fun _ : Fin n ↦ ℝ) j).comp continuous_fst).prodMk
            (continuous_subtype_val.comp
              ((continuous_apply (A := fun _ : Fin n ↦ CenteredCubePoint) j).comp
                continuous_snd)))
    exact hc_prod.mul ((contDiff_iteratedCoordDeriv (n := n) (fun _ ↦ r + 2) hφ).continuous.comp
      (continuous_fst : Continuous fun p : (Fin n → ℝ) × CenteredCube n ↦ p.1))
  have hG_int (ρ : Measure (CenteredCube n)) [IsFiniteMeasure ρ] :
      Integrable G ((volume.restrict B).prod ρ) := by
    have h_on : IntegrableOn G (B ×ˢ Set.univ) (volume.prod ρ) :=
      hG_cont.continuousOn.integrableOn_compact
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_univ)
    rwa [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ] at h_on
  have hpart (ρ : Measure (CenteredCube n)) [IsFiniteMeasure ρ] :
      (∫ x in B, ∫ y : CenteredCube n, G (x, y) ∂ρ) =
        ∫ y : CenteredCube n, (∫ x in B, G (x, y)) ∂ρ := by
    rw [← integral_prod G (hG_int ρ), integral_prod_symm G (hG_int ρ)]
  have hf_sub (x : Fin n → ℝ) : f x * iteratedCoordDeriv (fun _ ↦ r + 2) φ x =
      (∫ y : CenteredCube n, G (x, y) ∂posM μ) - ∫ y : CenteredCube n, G (x, y) ∂negM μ := by
    have hfx : f x = (∫ y : CenteredCube n, ∏ j, posKernel (r + 1) (x j) (y j : ℝ) ∂posM μ) -
        ∫ y : CenteredCube n, ∏ j, posKernel (r + 1) (x j) (y j : ℝ) ∂negM μ := by
      simp only [f, centeredKernel, posKernelInt, one_mul]
    rw [hfx, sub_mul]; dsimp only [G]; rw [← integral_mul_const, ← integral_mul_const]
  rw [integral_congr_ae (.of_forall hf_sub),
    integral_sub (hG_int _).integral_prod_left (hG_int _).integral_prod_left,
    hpart _, hpart _, mul_sub, ← integral_const_mul, ← integral_const_mul]
  have hrhs_fn (y : CenteredCube n) : (-1 : ℝ) ^ (∑ _ : Fin n, (r + 2)) *
      (∫ x in B, G (x, y)) = φ (fun j ↦ (y j : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact integral_box_posKernel_mul_iteratedCoordDeriv_eq (Nat.succ_pos r) hR1 hφ hRφ y
  simp_rw [hrhs_fn]
  exact (radon_sub μ (hφ.continuous.comp (continuous_pi fun j ↦
    continuous_subtype_val.comp (continuous_apply j)))).symm

private lemma distDeriv_separable_eq {n r : ℕ} {f : (Fin n → ℝ) → ℝ}
    {μ : RadonSignedMeasure (CenteredCube n)}
    (hf_van : ∀ x : Fin n → ℝ, x ∉ centeredCubeSet n → f x = 0)
    (hdd : HasCenteredGlobalMixedDistDeriv (fun _ ↦ r + 2) f μ)
    (H : Fin n → ℝ → ℝ) (hH : ∀ j : Fin n, ContDiff ℝ ∞ (H j)) :
    (-1 : ℝ) ^ (∑ _ : Fin n, (r + 2)) * ∫ x in centeredCubeSet n,
        (∏ j : Fin n, iteratedDeriv (r + 2) (H j) (x j)) * f x =
      ∫ᵛ y : CenteredCube n, (∏ j : Fin n, H j (y j : ℝ))
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  let b : ContDiffBump (0 : ℝ) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
  let φ : (Fin n → ℝ) → ℝ := fun x ↦ ∏ j : Fin n, b (x j) * H j (x j)
  have hφ_sm : ContDiff ℝ ∞ φ := contDiff_prod fun j _ ↦
    (b.contDiff.mul (hH j)).comp (contDiff_apply ℝ (fun _ ↦ ℝ) j)
  have hφ_comp : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun _ ↦ b.hasCompactSupport.isCompact) fun x hx j _ ↦
      by_contra fun hnb ↦ hx (Finset.prod_eq_zero (Finset.mem_univ j) (by
        simp [image_eq_zero_of_notMem_tsupport hnb]))
  have hIcc_sub : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆ Metric.ball (0 : ℝ) (3 / 4) := fun u hu ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hdd_test := (hasCenteredGlobalMixedDistDeriv_iff.mp hdd).2 φ hφ_sm hφ_comp
  have hpart (x : Fin n → ℝ) (hx : x ∈ centeredCubeSet n) :
      iteratedCoordDeriv (fun _ ↦ r + 2) φ x =
        ∏ j : Fin n, iteratedDeriv (r + 2) (H j) (x j) := by
    dsimp [φ]; rw [iteratedCoordDeriv_prod (fun _ ↦ r + 2) (fun j t ↦ b t * H j t) x]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h_eqOn : Set.EqOn (fun u ↦ b u * H j u) (H j) (Metric.ball (0 : ℝ) (3 / 4)) :=
      fun u hu ↦ by
        dsimp only; rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hu), one_mul]
    exact h_eqOn.iteratedDeriv_of_isOpen isOpen_ball (r + 2)
      (hIcc_sub (mem_centeredCubeSet_iff.mp hx j))
  have hφ_cube (y : CenteredCube n) : φ (fun j ↦ (y j : ℝ)) = ∏ j : Fin n, H j (y j : ℝ) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall (hIcc_sub (y j).2)), one_mul]
  simp_rw [funext hφ_cube] at hdd_test; rw [← hdd_test]
  have hind : (fun x : Fin n → ℝ ↦ f x * iteratedCoordDeriv (fun _ ↦ r + 2) φ x) =
      (centeredCubeSet n).indicator (fun x ↦ (∏ j, iteratedDeriv (r + 2) (H j) (x j)) * f x) :=
    funext fun x ↦ by
      by_cases hx : x ∈ centeredCubeSet n
      · rw [Set.indicator_of_mem hx, hpart x hx, mul_comm]
      · rw [Set.indicator_of_notMem hx, hf_van x hx, zero_mul]
  rw [hind, centeredCubeSet_def, integral_indicator isClosed_Icc.measurableSet,
    ← centeredCubeSet_def]

private lemma centeredKernel_moments {n r : ℕ} {μ : RadonSignedMeasure (CenteredCube n)}
    {t : (Fin n → ℕ) → ℝ}
    (hμ : ∀ β : Fin n → ℕ, mvMomentDeriv (fun _ ↦ r + 2) t β =
      ∫ᵛ y : CenteredCube n, (∏ j : Fin n, (y j : ℝ) ^ β j)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) (α : Fin n → ℕ) :
    t α = ∫ x in centeredCubeSet n, (∏ j : Fin n, x j ^ α j) *
      centeredKernel (fun _ ↦ r + 1) μ x := by
  let f := centeredKernel (fun _ ↦ r + 1) μ
  have hf_van (x : Fin n → ℝ) (hx : x ∉ centeredCubeSet n) : f x = 0 :=
    centeredKernel_vanishes_outside hμ (by
      by_contra! hall
      exact hx (mem_centeredCubeSet_iff.mpr fun j ↦ ⟨(hall j).1.le, (hall j).2.le⟩))
  have hm := distDeriv_separable_eq hf_van (hasCenteredGlobalMixedDistDeriv_centeredKernel r hμ)
    (fun j u ↦ u ^ (α j + (r + 2))) (fun j ↦ contDiff_id.pow _)
  simp_rw [iteratedDeriv_pow, Nat.add_sub_cancel] at hm
  rw [← hμ (fun j ↦ α j + (r + 2)), mvMomentDeriv_of_le (fun j ↦ Nat.le_add_left (r + 2) (α j)),
    show (fun j : Fin n ↦ α j + (r + 2)) - (fun _ ↦ r + 2) = α from by ext j; simp] at hm
  have hfac j : ((r + 2).factorial * (α j + (r + 2)).choose (r + 2) : ℝ) =
      ((α j + (r + 2)).descFactorial (r + 2) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (α j + (r + 2)) (r + 2)).symm
  have hlhs : (∫ x in centeredCubeSet n, (∏ j, ((α j + (r + 2)).descFactorial (r + 2) : ℝ) *
        x j ^ α j) * f x) = (∏ j, ((α j + (r + 2)).descFactorial (r + 2) : ℝ)) *
      ∫ x in centeredCubeSet n, (∏ j, x j ^ α j) * f x := by
    simp_rw [Finset.prod_mul_distrib, mul_assoc, integral_const_mul]
  rw [hlhs] at hm
  have hne : (-1 : ℝ) ^ (∑ _ : Fin n, (r + 2)) *
      (∏ j : Fin n, ((α j + (r + 2)).descFactorial (r + 2) : ℝ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      have hpos := Nat.descFactorial_pos.mpr (Nat.le_add_left (r + 2) (α j)); positivity)
  simp_rw [← hfac] at hne hm
  exact mul_left_cancel₀ hne (by linarith [hm])

end PosKernelAntideriv

/-! ### 4. Reflection Partition, Sharp Theorem 3.7, and Counterexample Witness -/

section Theorem37

private def reflectCoord {n : ℕ} (σ : Fin n → Bool) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  if σ j then x j else -x j

private lemma reflectCoord_invol {n : ℕ} (σ : Fin n → Bool) (x : Fin n → ℝ) :
    reflectCoord σ (reflectCoord σ x) = x := funext fun j ↦ by
  dsimp [reflectCoord]; cases σ j <;> simp

private lemma reflectCoord_mem_centeredCubeSet {n : ℕ} (σ : Fin n → Bool) {x : Fin n → ℝ} :
    reflectCoord σ x ∈ centeredCubeSet n ↔ x ∈ centeredCubeSet n := by
  simp only [mem_centeredCubeSet_iff, Set.mem_Icc, reflectCoord]
  refine forall_congr' fun j ↦ ?_
  cases hσ : σ j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · simp only [↓reduceIte]

private lemma measurePreserving_reflectCoord {n : ℕ} (σ : Fin n → Bool) :
    MeasurePreserving (reflectCoord σ) volume volume := by
  change MeasurePreserving (fun (x : Fin n → ℝ) (j : Fin n) ↦ if σ j then x j else -x j)
    (Measure.pi fun _ ↦ (volume : Measure ℝ)) (Measure.pi fun _ ↦ (volume : Measure ℝ))
  refine MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun _ ↦ (volume : Measure ℝ)) (f := fun j t ↦ if σ j then t else -t) fun j ↦ ?_
  cases hσ : σ j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Measure.measurePreserving_neg (volume : Measure ℝ)
  · simp only [↓reduceIte]
    exact MeasurePreserving.id (volume : Measure ℝ)

private def reflectHomeo {n : ℕ} (σ : Fin n → Bool) : CenteredCube n ≃ₜ CenteredCube n where
  toFun y j := ⟨reflectCoord σ (fun i ↦ (y i : ℝ)) j,
    (mem_centeredCubeSet_iff.mp ((reflectCoord_mem_centeredCubeSet σ).mpr
      (mem_centeredCubeSet_iff.mpr fun i ↦ (y i).2)) j).1,
    (mem_centeredCubeSet_iff.mp ((reflectCoord_mem_centeredCubeSet σ).mpr
      (mem_centeredCubeSet_iff.mpr fun i ↦ (y i).2)) j).2⟩
  invFun y j := ⟨reflectCoord σ (fun i ↦ (y i : ℝ)) j,
    (mem_centeredCubeSet_iff.mp ((reflectCoord_mem_centeredCubeSet σ).mpr
      (mem_centeredCubeSet_iff.mpr fun i ↦ (y i).2)) j).1,
    (mem_centeredCubeSet_iff.mp ((reflectCoord_mem_centeredCubeSet σ).mpr
      (mem_centeredCubeSet_iff.mpr fun i ↦ (y i).2)) j).2⟩
  left_inv y := funext fun j ↦ Subtype.ext (congrFun (reflectCoord_invol σ (fun i ↦ (y i : ℝ))) j)
  right_inv y := funext fun j ↦ Subtype.ext (congrFun (reflectCoord_invol σ (fun i ↦ (y i : ℝ))) j)
  continuous_toFun := continuous_pi fun j ↦ Continuous.subtype_mk (by
    dsimp [reflectCoord]; cases σ j
    · exact (continuous_subtype_val.comp (continuous_apply j)).neg
    · exact continuous_subtype_val.comp (continuous_apply j)) _
  continuous_invFun := continuous_pi fun j ↦ Continuous.subtype_mk (by
    dsimp [reflectCoord]; cases σ j
    · exact (continuous_subtype_val.comp (continuous_apply j)).neg
    · exact continuous_subtype_val.comp (continuous_apply j)) _

private lemma iteratedCoordDeriv_comp_reflectCoord :
    ∀ {n : ℕ} (σ : Fin n → Bool) (α : Fin n → ℕ) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ),
      iteratedCoordDeriv α (fun y ↦ φ (reflectCoord σ y)) x =
        (-1 : ℝ) ^ (∑ j : Fin n, if σ j then 0 else α j) *
          iteratedCoordDeriv α φ (reflectCoord σ x)
  | 0, _, _, _, _ => by simp
  | n + 1, σ, α, φ, x => by
    rw [iteratedCoordDeriv_succ_dim, iteratedCoordDeriv_succ_dim, Fin.sum_univ_succ]
    have hcons t z : reflectCoord σ (Fin.cons t z) =
        Fin.cons (if σ 0 then t else -t) (reflectCoord (Fin.tail σ) z) :=
      funext (Fin.cases rfl fun _ ↦ rfl)
    have hfn t : iteratedCoordDeriv (Fin.tail α) (fun z ↦ φ (reflectCoord σ (Fin.cons t z)))
        (Fin.tail x) = (-1 : ℝ) ^ (∑ j : Fin n, if σ j.succ then 0 else α j.succ) *
        iteratedCoordDeriv (Fin.tail α) (fun z ↦ φ (Fin.cons (if σ 0 then t else -t) z))
          (Fin.tail (reflectCoord σ x)) := by
      simp_rw [hcons]
      have heq := iteratedCoordDeriv_comp_reflectCoord (Fin.tail σ) (Fin.tail α)
        (fun w ↦ φ (Fin.cons (if σ 0 then t else -t) w)) (Fin.tail x)
      have htail : reflectCoord (Fin.tail σ) (Fin.tail x) = Fin.tail (reflectCoord σ x) :=
        funext fun _ ↦ rfl
      have hsum_eq : (∑ j : Fin n, if Fin.tail σ j then 0 else Fin.tail α j) =
          ∑ j : Fin n, if σ j.succ then 0 else α j.succ := rfl
      rw [hsum_eq, htail] at heq
      exact heq
    simp_rw [funext hfn, iteratedDeriv_const_mul_field]
    cases h0 : σ 0
    · simp only [Bool.false_eq_true, ↓reduceIte, pow_add, mul_comm ((-1 : ℝ) ^ α 0)]
      have hid := iteratedDeriv_comp_neg (α 0)
        (fun s ↦ iteratedCoordDeriv (Fin.tail α) (fun z ↦ φ (Fin.cons s z))
          (Fin.tail (reflectCoord σ x))) (x 0)
      rw [hid, smul_eq_mul]
      have hrc0 : -x 0 = reflectCoord σ x 0 := by simp [reflectCoord, h0]
      rw [hrc0]; ring
    · simp only [↓reduceIte, zero_add]
      have hrc0 : x 0 = reflectCoord σ x 0 := by simp [reflectCoord, h0]
      rw [hrc0]

private lemma hasCenteredMixedRegularity_reflectCoord {n r : ℕ} (σ : Fin n → Bool)
    {g : (Fin n → ℝ) → ℝ} (hg : HasCenteredMixedRegularity r g) :
    HasCenteredMixedRegularity r (fun x ↦ g (reflectCoord σ x)) := by
  rw [hasCenteredMixedRegularity_iff] at hg ⊢
  have hcont_rc : Continuous (reflectCoord σ) := continuous_pi fun j ↦ by
    dsimp [reflectCoord]; cases σ j
    · exact (continuous_apply j).neg
    · exact continuous_apply j
  refine ⟨fun α hα ↦ ?_, fun α hα j hj x ↦ ?_⟩
  · simp_rw [funext (iteratedCoordDeriv_comp_reflectCoord σ α g)]
    exact continuous_const.mul ((hg.1 α hα).comp hcont_rc)
  · have hfn t : iteratedCoordDeriv α (fun y ↦ g (reflectCoord σ y)) (Function.update x j t) =
        (-1 : ℝ) ^ (∑ i : Fin n, if σ i then 0 else α i) * iteratedCoordDeriv α g
          (Function.update (reflectCoord σ x) j (if σ j then t else -t)) := by
      rw [iteratedCoordDeriv_comp_reflectCoord, show reflectCoord σ (Function.update x j t) =
        Function.update (reflectCoord σ x) j (if σ j then t else -t) from
        funext fun i ↦ by by_cases hi : i = j <;> simp [reflectCoord, hi]]
    have hupd : (-1 : ℝ) ^ (∑ i : Fin n, if σ i then 0 else Function.update α j (α j + 1) i) =
        (-1 : ℝ) ^ (∑ i : Fin n, if σ i then 0 else α i) * (if σ j then 1 else -1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ if σ i then 0 else α i) (Finset.mem_univ j),
        pow_add, pow_add, Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)], Function.update_self]
      cases σ j <;> simp [pow_succ]
    simp_rw [funext hfn]; rw [iteratedCoordDeriv_comp_reflectCoord, hupd, mul_assoc]
    cases hσj : σ j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr : -x j = reflectCoord σ x j := by simp [reflectCoord, hσj]
      have hd := ((hr ▸ hg.2 α hα j hj (reflectCoord σ x)).comp (x j)
        (hasDerivAt_neg (x j))).const_mul ((-1 : ℝ) ^ (∑ i : Fin n, if σ i then 0 else α i))
      exact hd.congr_deriv (by ring)
    · simp only [↓reduceIte, one_mul]
      have hd := hg.2 α hα j hj (reflectCoord σ x)
      have hr : x j = reflectCoord σ x j := by simp [reflectCoord, hσj]
      rw [← hr] at hd
      exact hd.const_mul ((-1 : ℝ) ^ (∑ i : Fin n, if σ i then 0 else α i))

private lemma hasCenteredGlobalMixedDistDeriv_reflectCoord {n r : ℕ} (σ : Fin n → Bool)
    {g : (Fin n → ℝ) → ℝ} {μ : RadonSignedMeasure (CenteredCube n)}
    (hg_reg : HasCenteredMixedRegularity r g)
    (hdd : HasCenteredGlobalMixedDistDeriv (fun _ ↦ r + 2) g μ) :
    HasCenteredGlobalMixedDistDeriv (fun _ ↦ r + 2) (fun x ↦ g (reflectCoord σ x))
      (((-1 : ℝ) ^ (∑ j : Fin n, if σ j then 0 else r + 2)) •
        radonMapHomeo (reflectHomeo σ) μ) := by
  rw [hasCenteredGlobalMixedDistDeriv_iff]
  let c : ℝ := (-1 : ℝ) ^ (∑ j : Fin n, if σ j then 0 else r + 2)
  have hc2 : c * c = 1 := by simp [c, ← pow_add, ← two_mul, pow_mul]
  refine ⟨(hasCenteredMixedRegularity_reflectCoord σ hg_reg).continuous.locallyIntegrable,
    fun φ hφ hφ_comp ↦ ?_⟩
  let φ' : (Fin n → ℝ) → ℝ := fun y ↦ φ (reflectCoord σ y)
  have hrc_cd : ContDiff ℝ ∞ (reflectCoord σ) := contDiff_pi.mpr fun j ↦ by
    dsimp [reflectCoord]; cases σ j
    · exact (contDiff_apply ℝ (fun _ ↦ ℝ) j).neg
    · exact contDiff_apply ℝ (fun _ ↦ ℝ) j
  let Rhomeo : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := ⟨⟨reflectCoord σ, reflectCoord σ,
    reflectCoord_invol σ, reflectCoord_invol σ⟩, hrc_cd.continuous, hrc_cd.continuous⟩
  have hφ'_comp : HasCompactSupport φ' := hφ_comp.comp_homeomorph Rhomeo
  have heq_int : (∫ x : Fin n → ℝ, g (reflectCoord σ x) *
        iteratedCoordDeriv (fun _ ↦ r + 2) φ x) =
      c * ∫ y : Fin n → ℝ, g y * iteratedCoordDeriv (fun _ ↦ r + 2) φ' y := by
    rw [← (measurePreserving_reflectCoord σ).integral_comp Rhomeo.measurableEmbedding
        (fun x ↦ g (reflectCoord σ x) * iteratedCoordDeriv (fun _ ↦ r + 2) φ x),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hc0 := iteratedCoordDeriv_comp_reflectCoord σ (fun _ ↦ r + 2) φ y
    have hc_deriv : iteratedCoordDeriv (fun _ ↦ r + 2) φ (reflectCoord σ y) =
        c * iteratedCoordDeriv (fun _ ↦ r + 2) φ' y := by
      calc iteratedCoordDeriv (fun _ ↦ r + 2) φ (reflectCoord σ y)
          = 1 * iteratedCoordDeriv (fun _ ↦ r + 2) φ (reflectCoord σ y) := (one_mul _).symm
        _ = (c * c) * _ := by rw [← hc2]
        _ = c * (c * _) := mul_assoc _ _ _
        _ = c * iteratedCoordDeriv (fun _ ↦ r + 2) φ' y := by
            dsimp only [c, φ']; rw [← hc0]
    change g (reflectCoord σ (reflectCoord σ y)) * _ = _
    rw [reflectCoord_invol, hc_deriv]; ring
  let Φ : C(CenteredCube n, ℝ) := ⟨fun z ↦ φ (fun j ↦ (z j : ℝ)),
    hφ.continuous.comp (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j))⟩
  have hφ'_eq : ∫ᵛ z : CenteredCube n, φ' (fun j ↦ (z j : ℝ))
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] =
      ∫ᵛ z : CenteredCube n, Φ (reflectHomeo σ z)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] :=
    congrArg (fun h ↦ ∫ᵛ z : CenteredCube n, h z ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure])
      (funext fun z ↦ rfl)
  rw [heq_int, mul_left_comm, (hasCenteredGlobalMixedDistDeriv_iff.mp hdd).2 φ' (hφ.comp hrc_cd)
      hφ'_comp, hφ'_eq, ← integral_radonMapHomeo (reflectHomeo σ) μ Φ, vectorIntegral_eq_riesz]
  change c * _ = ∫ᵛ z : CenteredCube n, Φ z ∂[ContinuousLinearMap.mul ℝ ℝ;
    (((-1 : ℝ) ^ (∑ j : Fin n, if σ j then 0 else r + 2)) •
      radonMapHomeo (reflectHomeo σ) μ).toSignedMeasure]
  rw [vectorIntegral_eq_riesz, map_smul, smul_apply, smul_eq_mul]

private lemma hasCenteredGlobalMixedDistDeriv_sum {n : ℕ} {m : Fin n → ℕ}
    {f : (Fin n → Bool) → (Fin n → ℝ) → ℝ}
    {μ : (Fin n → Bool) → RadonSignedMeasure (CenteredCube n)}
    (hf_cont : ∀ σ, Continuous (f σ))
    (hf_van : ∀ σ x, x ∉ centeredCubeSet n → f σ x = 0)
    (hdd : ∀ σ, HasCenteredGlobalMixedDistDeriv m (f σ) (μ σ)) :
    HasCenteredGlobalMixedDistDeriv m (∑ σ : Fin n → Bool, f σ) (∑ σ : Fin n → Bool, μ σ) := by
  rw [hasCenteredGlobalMixedDistDeriv_iff]
  refine ⟨by
    rw [show (∑ σ : Fin n → Bool, f σ) = fun x ↦ ∑ σ : Fin n → Bool, f σ x from by
      ext x; simp]
    exact (continuous_finsetSum _ fun σ _ ↦ hf_cont σ).locallyIntegrable, fun φ hφ hφc ↦ ?_⟩
  have hint σ : Integrable (fun x ↦ f σ x * iteratedCoordDeriv m φ x) volume :=
    ((hf_cont σ).mul (contDiff_iteratedCoordDeriv m hφ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_univ_pi fun _ ↦ isCompact_Icc) fun x hx ↦ by
        dsimp only [Pi.mul_apply]
        rw [hf_van σ x fun hm ↦ hx fun j _ ↦ mem_centeredCubeSet_iff.mp hm j, zero_mul])
  have hsum_fn : (fun x ↦ (∑ σ, f σ) x * iteratedCoordDeriv m φ x) =
      fun x ↦ ∑ σ : Fin n → Bool, (f σ x * iteratedCoordDeriv m φ x) := by
    ext x; simp [Finset.sum_apply, Finset.sum_mul]
  rw [hsum_fn, integral_finsetSum _ fun σ _ ↦ hint σ, Finset.mul_sum]
  simp_rw [fun σ ↦ (hasCenteredGlobalMixedDistDeriv_iff.mp (hdd σ)).2 φ hφ hφc]
  let Φ : C(CenteredCube n, ℝ) := ⟨fun z ↦ φ (fun j ↦ (z j : ℝ)),
    hφ.continuous.comp (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j))⟩
  have hsum : (∑ σ : Fin n → Bool, ∫ᵛ z : CenteredCube n, φ (fun j ↦ (z j : ℝ))
      ∂[ContinuousLinearMap.mul ℝ ℝ; (μ σ).toSignedMeasure]) =
      ∑ σ : Fin n → Bool, signedRieszMarkovEquiv.symm (μ σ) Φ :=
    Finset.sum_congr rfl fun σ _ ↦ vectorIntegral_eq_riesz (μ σ) Φ
  rw [hsum, ← sum_apply, ← map_sum]
  exact (vectorIntegral_eq_riesz (∑ σ, μ σ) Φ).symm

private lemma centeredBernsteinL1Sum_bound_of_distDeriv {n r : ℕ} {s : (Fin n → ℕ) → ℝ}
    {f : (Fin n → ℝ) → ℝ} {μ : RadonSignedMeasure (CenteredCube n)}
    (hf_cont : Continuous f) (hf_van : ∀ x : Fin n → ℝ, x ∉ centeredCubeSet n → f x = 0)
    (hdd : HasCenteredGlobalMixedDistDeriv (fun _ ↦ r + 2) f μ)
    (hs : ∀ α : Fin n → ℕ, s α = ∫ x in centeredCubeSet n, (∏ j : Fin n, x j ^ α j) * f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin n → ℕ,
      centeredBernsteinL1Sum (mvMomentDeriv (fun _ ↦ r + 1) s) d < C ∧
        centeredBernsteinL1Sum (mvMomentDeriv (fun _ ↦ r + 2) s) d < C := by
  let C : ℝ := (posM μ).real Set.univ + (negM μ).real Set.univ + 1
  have hnorm_bound (G : (Fin n → ℕ) → C(CenteredCube n, ℝ)) (d : Fin n → ℕ)
      (hsum : ∀ y : CenteredCube n,
        (∑ k ∈ Fintype.piFinset (fun j ↦ Finset.range (d j + 1)),
          (∏ j, ((d j).choose (k j) : ℝ)) * |G k y|) ≤ 1) :
      (∑ k ∈ Fintype.piFinset (fun j ↦ Finset.range (d j + 1)),
        (∏ j, ((d j).choose (k j) : ℝ)) *
          |∫ᵛ y : CenteredCube n, G k y
            ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]|) < C := by
    let S := Fintype.piFinset fun j : Fin n ↦ Finset.range (d j + 1)
    have hint_k (ρ : Measure (CenteredCube n)) [IsFiniteMeasure ρ] k :
        Integrable (fun y : CenteredCube n ↦ ((∏ j, ((d j).choose (k j) : ℝ)) * |G k y|)) ρ :=
      (continuous_const.mul (G k).continuous.abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hstep1 k :
        |∫ᵛ y : CenteredCube n, G k y ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]| ≤
          (∫ y : CenteredCube n, |G k y| ∂posM μ) + ∫ y : CenteredCube n, |G k y| ∂negM μ := by
      rw [radon_sub μ (G k).continuous]
      exact (abs_sub _ _).trans
        (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs)
    have hρ (ρ : Measure (CenteredCube n)) [IsFiniteMeasure ρ] :
        (∑ k ∈ S, (∏ j, ((d j).choose (k j) : ℝ)) * ∫ y : CenteredCube n, |G k y| ∂ρ) ≤
          ρ.real Set.univ := by
      simp_rw [← integral_const_mul, ← integral_finsetSum _ fun k _ ↦ hint_k ρ k]
      simpa using integral_mono_of_nonneg (.of_forall fun y ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (abs_nonneg _))
        (integrable_const (1 : ℝ)) (.of_forall hsum)
    calc ∑ k ∈ S, (∏ j, ((d j).choose (k j) : ℝ)) *
          |∫ᵛ y : CenteredCube n, G k y ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]|
        ≤ ∑ k ∈ S, ((∏ j, ((d j).choose (k j) : ℝ)) * (∫ y, |G k y| ∂posM μ) +
            (∏ j, ((d j).choose (k j) : ℝ)) * (∫ y, |G k y| ∂negM μ)) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hstep1 k)
              (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      _ = (∑ k ∈ S, _) + (∑ k ∈ S, _) := Finset.sum_add_distrib
      _ ≤ (posM μ).real Set.univ + (negM μ).real Set.univ := add_le_add (hρ _) (hρ _)
      _ < C := by linarith
  have hbinom (m : ℕ) (u : ℝ) : (∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * ((1 / 2 + u) ^ k * (1 / 2 - u) ^ (m - k))) = 1 := by
    calc (∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ) * ((1 / 2 + u) ^ k * (1 / 2 - u) ^ (m - k)))
        = ∑ k ∈ Finset.range (m + 1),
            (1 / 2 + u) ^ k * (1 / 2 - u) ^ (m - k) * (m.choose k : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ((1 / 2 + u) + (1 / 2 - u)) ^ m := (add_pow _ _ _).symm
      _ = 1 := by ring
  refine ⟨C, by positivity, fun d ↦ ⟨?_, ?_⟩⟩ <;> rw [centeredBernsteinL1Sum_def]
  · let P (k : Fin n → ℕ) (j : Fin n) : ℝ[X] :=
      (Polynomial.C (1 / 2 : ℝ) + Polynomial.X) ^ k j *
        (Polynomial.C (1 / 2 : ℝ) - Polynomial.X) ^ (d j - k j)
    have hP_cd k j : ContDiff ℝ ∞ (fun u : ℝ ↦ (P k j).eval u) := by
      simpa only [← Polynomial.coe_aeval_eq_eval] using (P k j).contDiff_aeval (𝕜 := ℝ) ∞
    let Q (k : Fin n → ℕ) (j : Fin n) (t : ℝ) : ℝ := ∫ u in (1 / 2 : ℝ)..t, (P k j).eval u
    have hQ_deriv k j t : HasDerivAt (Q k j) ((P k j).eval t) t :=
      intervalIntegral.integral_hasDerivAt_right ((P k j).continuous.intervalIntegrable _ _)
        (P k j).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
        (P k j).continuous.continuousAt
    have hQ_cd k j : ContDiff ℝ ∞ (Q k j) := contDiff_infty_iff_deriv.mpr
      ⟨fun t ↦ (hQ_deriv k j t).differentiableAt,
        by simpa only [funext fun t ↦ (hQ_deriv k j t).deriv] using hP_cd k j⟩
    let G (k : Fin n → ℕ) : C(CenteredCube n, ℝ) := ⟨fun y ↦ ∏ j, Q k j (y j : ℝ),
      continuous_finsetProd _ fun j _ ↦
        (hQ_cd k j).continuous.comp (continuous_subtype_val.comp (continuous_apply j))⟩
    have heq (k : Fin n → ℕ) : |mvRieszFunctional (mvMomentDeriv (fun _ ↦ r + 1) s)
          (∏ j : Fin n, (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j) ^ k j *
            (MvPolynomial.C (1 / 2 : ℝ) - MvPolynomial.X j) ^ (d j - k j))| =
        |∫ᵛ y : CenteredCube n, G k y ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]| := by
      have hPa j : Polynomial.aeval (MvPolynomial.X j) (P k j) =
          (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j) ^ k j *
            (MvPolynomial.C (1 / 2 : ℝ) - MvPolynomial.X j) ^ (d j - k j) := by simp [P]
      simp_rw [← hPa, funext hs]
      rw [mvRieszFunctional_mvMomentDeriv_separable (fun _ ↦ r + 1) hf_cont.continuousOn (P k)]
      have hd_eq j t : iteratedDeriv (r + 1) (fun u ↦ (P k j).eval u) t =
          iteratedDeriv (r + 2) (Q k j) t := by
        rw [iteratedDeriv_succ' (n := r + 1) (f := Q k j),
          show deriv (Q k j) = fun u ↦ (P k j).eval u from funext fun u ↦ (hQ_deriv k j u).deriv]
      simp_rw [hd_eq]
      have hdist := congrArg abs (distDeriv_separable_eq hf_van hdd (Q k) (hQ_cd k))
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hdist
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hdist
    simp_rw [heq]
    refine hnorm_bound G d fun y ↦ ?_
    have hP_nn kj dj u (hu1 : -(1 / 2 : ℝ) ≤ u) (hu2 : u ≤ 1 / 2) :
        0 ≤ (1 / 2 + u) ^ kj * (1 / 2 - u) ^ (dj - kj) :=
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    have hQ_le (k : Fin n → ℕ) (j : Fin n) : |Q k j (y j : ℝ)| ≤
        ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (P k j).eval u := by
      rw [show Q k j (y j : ℝ) = -∫ u in (y j : ℝ)..(1 / 2 : ℝ), (P k j).eval u from
        intervalIntegral.integral_symm _ _, abs_neg, abs_of_nonneg
        (intervalIntegral.integral_nonneg (y j).2.2 fun u hu ↦ by
          simpa [P] using hP_nn (k j) (d j) u ((y j).2.1.trans hu.1) hu.2)]
      have h0 : 0 ≤ ∫ u in (-(1 / 2 : ℝ))..(y j : ℝ), (P k j).eval u :=
        intervalIntegral.integral_nonneg (y j).2.1 fun u hu ↦ by
          simpa [P] using hP_nn (k j) (d j) u hu.1 (hu.2.trans (y j).2.2)
      linarith [intervalIntegral.integral_add_adjacent_intervals
        ((P k j).continuous.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (y j : ℝ))
        ((P k j).continuous.intervalIntegrable (μ := volume) (y j : ℝ) (1 / 2 : ℝ))]
    calc ∑ k ∈ Fintype.piFinset (fun j ↦ Finset.range (d j + 1)),
          (∏ j, ((d j).choose (k j) : ℝ)) * |G k y|
        = ∑ k ∈ Fintype.piFinset (fun j ↦ Finset.range (d j + 1)),
            ∏ j, ((d j).choose (k j) : ℝ) * |Q k j (y j : ℝ)| :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp [G]; rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
      _ ≤ ∑ k ∈ Fintype.piFinset (fun j ↦ Finset.range (d j + 1)),
            ∏ j, ((d j).choose (k j) : ℝ) * ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (P k j).eval u :=
          Finset.sum_le_sum fun k _ ↦ Finset.prod_le_prod₀
            (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
            (fun j _ ↦ mul_le_mul_of_nonneg_left (hQ_le k j) (Nat.cast_nonneg _))
      _ = ∏ j : Fin n, ∑ kj ∈ Finset.range (d j + 1),
            ((d j).choose kj : ℝ) * ∫ u in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
              (1 / 2 + u) ^ kj * (1 / 2 - u) ^ (d j - kj) := by
          rw [Finset.prod_univ_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact Finset.prod_congr rfl fun j _ ↦ by simp [P]
      _ = ∏ j : Fin n, (1 : ℝ) := Finset.prod_congr rfl fun j _ ↦ by
          simp_rw [intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
            ← integral_const_mul]
          have hint_kj kj : Integrable (fun u : ℝ ↦ ((d j).choose kj : ℝ) *
              ((1 / 2 + u) ^ kj * (1 / 2 - u) ^ (d j - kj)))
              (volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2))) :=
            (continuous_const.mul (((continuous_const.add continuous_id).pow kj).mul
              ((continuous_const.sub continuous_id).pow (d j - kj)))).integrableOn_Ioc
          rw [← integral_finsetSum (Finset.range (d j + 1)) fun kj _ ↦ hint_kj kj]
          simp_rw [hbinom]; rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num)]
          norm_num
      _ = 1 := Finset.prod_const_one
  · let P (k : Fin n → ℕ) (j : Fin n) : ℝ[X] :=
      (Polynomial.C (1 / 2 : ℝ) + Polynomial.X) ^ k j *
        (Polynomial.C (1 / 2 : ℝ) - Polynomial.X) ^ (d j - k j)
    let G (k : Fin n → ℕ) : C(CenteredCube n, ℝ) := ⟨fun y ↦ ∏ j, (P k j).eval (y j : ℝ),
      continuous_finsetProd _ fun j _ ↦
        (P k j).continuous.comp (continuous_subtype_val.comp (continuous_apply j))⟩
    have heq (k : Fin n → ℕ) : |mvRieszFunctional (mvMomentDeriv (fun _ ↦ r + 2) s)
          (∏ j : Fin n, (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j) ^ k j *
            (MvPolynomial.C (1 / 2 : ℝ) - MvPolynomial.X j) ^ (d j - k j))| =
        |∫ᵛ y : CenteredCube n, G k y ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]| := by
      have hPa j : Polynomial.aeval (MvPolynomial.X j) (P k j) =
          (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j) ^ k j *
            (MvPolynomial.C (1 / 2 : ℝ) - MvPolynomial.X j) ^ (d j - k j) := by simp [P]
      simp_rw [← hPa, funext hs]
      rw [mvRieszFunctional_mvMomentDeriv_separable (fun _ ↦ r + 2) hf_cont.continuousOn (P k),
        distDeriv_separable_eq hf_van hdd (fun j ↦ (P k j).eval) (fun j ↦ by
          simpa only [← Polynomial.coe_aeval_eq_eval] using (P k j).contDiff_aeval (𝕜 := ℝ) ∞)]
      rfl
    simp_rw [heq]
    refine hnorm_bound G d fun y ↦ ?_
    have hnn (k : Fin n → ℕ) : 0 ≤ G k y := by
      change 0 ≤ ∏ j, (P k j).eval (y j : ℝ)
      refine Finset.prod_nonneg fun j _ ↦ ?_
      dsimp only [P]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
      exact mul_nonneg (pow_nonneg (by linarith [(y j).2.1]) _)
        (pow_nonneg (by linarith [(y j).2.2]) _)
    simp_rw [fun k ↦ abs_of_nonneg (hnn k)]
    rw [show (∑ k ∈ Fintype.piFinset (fun j ↦ Finset.range (d j + 1)),
          (∏ j, ((d j).choose (k j) : ℝ)) * G k y) =
        ∏ j : Fin n, ∑ kj ∈ Finset.range (d j + 1),
          ((d j).choose kj : ℝ) * ((1 / 2 + (y j : ℝ)) ^ kj * (1 / 2 - (y j : ℝ)) ^ (d j - kj)) by
      rw [Finset.prod_univ_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [G, P]; simp_rw [← Finset.prod_mul_distrib]; simp]
    exact le_of_eq (Finset.prod_eq_one fun j _ ↦ hbinom (d j) (y j : ℝ))

/-- Sharp characterization of `C^r` densities on `[-1/2, 1/2]^n` with Radon `(r + 2)`-nd mixed
distributional derivative and boundary vanishing on `∂([-1/2, 1/2]^n)`. -/
theorem crAbsContGeneral_iff {n : ℕ} (s : (Fin n → ℕ) → ℝ) (r : ℕ) :
    (∃ (f : (Fin n → ℝ) → ℝ) (μ : RadonSignedMeasure (Fin n → Set.Icc (-(1 / 2 : ℝ)) (1 / 2))),
      (∀ x : Fin n → ℝ, (∃ j : Fin n, x j ≤ -(1 / 2 : ℝ) ∨ (1 / 2 : ℝ) ≤ x j) → f x = 0) ∧
        HasCenteredMixedRegularity r f ∧
        HasCenteredGlobalMixedDistDeriv (fun _ ↦ r + 2) f μ ∧
        ∀ α : Fin n → ℕ, s α = ∫ x in centeredCubeSet n, (∏ j : Fin n, x j ^ α j) * f x) ↔
      (∃ (sSig : (Fin n → Bool) → (Fin n → ℕ) → ℝ) (C : ℝ), 0 < C ∧
        (∀ α : Fin n → ℕ, s α = ∑ σ : Fin n → Bool, sSig σ α) ∧
        ∀ (σ : Fin n → Bool) (d : Fin n → ℕ),
          centeredBernsteinL1Sum
            (mvMomentDeriv (fun _ ↦ r + 1) (signedReflectSeq σ (sSig σ))) d < C ∧
          centeredBernsteinL1Sum
            (mvMomentDeriv (fun _ ↦ r + 2) (signedReflectSeq σ (sSig σ))) d < C) := by
  classical
  constructor
  · rintro ⟨f, μ, hf_van, hf_reg, hdd, hs⟩
    have hf_out x (hx : x ∉ centeredCubeSet n) : f x = 0 := hf_van x (by
      by_contra! hall
      exact hx (mem_centeredCubeSet_iff.mpr fun j ↦ ⟨(hall j).1.le, (hall j).2.le⟩))
    obtain ⟨C, hC, hB⟩ := centeredBernsteinL1Sum_bound_of_distDeriv hf_reg.continuous hf_out hdd hs
    refine ⟨fun σ α ↦ if σ = (fun _ ↦ true) then s α else 0, C, hC,
      fun α ↦ (Fintype.sum_ite_eq' (fun _ : Fin n ↦ true) (fun _ ↦ s α)).symm, fun σ d ↦ ?_⟩
    by_cases hσ : σ = fun _ ↦ true
    · subst hσ; simp only [ite_true, signedReflectSeq_true]; exact hB d
    · have hz : signedReflectSeq σ (fun α ↦ if σ = (fun _ ↦ true) then s α else 0) = 0 := by
        ext α; simp [hσ]
      have h0 p : mvRieszFunctional (0 : (Fin n → ℕ) → ℝ) p = 0 := by
        simp [mvRieszFunctional_eq_sum_support]
      rw [hz]; refine ⟨?_, ?_⟩ <;> simp [centeredBernsteinL1Sum_def, mvMomentDeriv_zero_seq, h0, hC]
  · rintro ⟨sSig, C, hC, hsum, hB⟩
    let t σ := signedReflectSeq σ (sSig σ)
    have hν_ex σ : ∃ ν : RadonSignedMeasure (Fin n → unitInterval),
        ∀ β : Fin n → ℕ, shiftUpSeq (mvMomentDeriv (fun _ ↦ r + 2) (t σ)) β =
          ∫ᵛ u : Fin n → unitInterval, (∏ j : Fin n, (u j : ℝ) ^ β j)
            ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure] := by
      have hB' d : mvBernsteinL1Sum (shiftUpSeq (mvMomentDeriv (fun _ ↦ r + 2) (t σ))) d < C := by
        rw [← centeredBernsteinL1Sum_eq_mvBernsteinL1Sum_shiftUp]; exact (hB σ d).2
      obtain ⟨ν, hν, -⟩ := (signed_hausdorff_mv_radonSignedMeasure _).mpr ⟨C, hC, hB'⟩
      exact ⟨ν, hν⟩
    choose ν hν using hν_ex
    let μ₀ σ := radonMapHomeo centeredToUnit.symm (ν σ)
    have hμ₀ σ β : mvMomentDeriv (fun _ ↦ r + 2) (t σ) β =
        ∫ᵛ y : CenteredCube n, (∏ j : Fin n, (y j : ℝ) ^ β j)
          ∂[ContinuousLinearMap.mul ℝ ℝ; (μ₀ σ).toSignedMeasure] :=
      radonMapCentered_of_shiftUp (hν σ) β
    let g σ := centeredKernel (fun _ ↦ r + 1) (μ₀ σ)
    let f σ x := g σ (reflectCoord σ x)
    let μ' σ := ((-1 : ℝ) ^ (∑ j : Fin n, if σ j then 0 else r + 2)) •
      radonMapHomeo (reflectHomeo σ) (μ₀ σ)
    have hf_van σ x (hx : ∃ j, x j ≤ -(1 / 2 : ℝ) ∨ (1 / 2 : ℝ) ≤ x j) : f σ x = 0 :=
      centeredKernel_vanishes_outside (hμ₀ σ) (by
        obtain ⟨j, hj | hj⟩ := hx
        · refine ⟨j, ?_⟩; dsimp [reflectCoord]; cases hσj : σ j
          · simp only [Bool.false_eq_true, ↓reduceIte]; right; linarith
          · simp only [↓reduceIte]; left; linarith
        · refine ⟨j, ?_⟩; dsimp [reflectCoord]; cases hσj : σ j
          · simp only [Bool.false_eq_true, ↓reduceIte]; left; linarith
          · simp only [↓reduceIte]; right; linarith)
    have hf_out σ x (hx : x ∉ centeredCubeSet n) : f σ x = 0 := hf_van σ x (by
      by_contra! hall
      exact hx (mem_centeredCubeSet_iff.mpr fun j ↦ ⟨(hall j).1.le, (hall j).2.le⟩))
    have hf_reg σ : HasCenteredMixedRegularity r (f σ) :=
      hasCenteredMixedRegularity_reflectCoord σ (hasCenteredMixedRegularity_centeredKernel r (μ₀ σ))
    have hf_dd σ : HasCenteredGlobalMixedDistDeriv (fun _ ↦ r + 2) (f σ) (μ' σ) :=
      hasCenteredGlobalMixedDistDeriv_reflectCoord σ
        (hasCenteredMixedRegularity_centeredKernel r (μ₀ σ))
        (hasCenteredGlobalMixedDistDeriv_centeredKernel r (hμ₀ σ))
    refine ⟨∑ σ, f σ, ∑ σ, μ' σ,
      fun x hx ↦ by simp only [Finset.sum_apply, Finset.sum_eq_zero fun σ _ ↦ hf_van σ x hx],
      HasCenteredMixedRegularity.sum Finset.univ fun σ _ ↦ hf_reg σ,
      hasCenteredGlobalMixedDistDeriv_sum (fun σ ↦ (hf_reg σ).continuous) hf_out hf_dd,
      fun α ↦ ?_⟩
    have hmeas : MeasurableSet (centeredCubeSet n) := by
      rw [centeredCubeSet_def]; exact isClosed_Icc.measurableSet
    have hmom_σ σ : (∫ x in centeredCubeSet n, (∏ j, x j ^ α j) * f σ x) = sSig σ α := by
      have hpre : reflectCoord σ ⁻¹' centeredCubeSet n = centeredCubeSet n :=
        Set.ext fun x ↦ reflectCoord_mem_centeredCubeSet σ
      have heq_m : (∫ x in centeredCubeSet n, (∏ j, x j ^ α j) * f σ x) =
          (-1 : ℝ) ^ (∑ j, if σ j then 0 else α j) *
            ∫ y in centeredCubeSet n, (∏ j, y j ^ α j) * g σ y := by
        have hcomp := (measurePreserving_reflectCoord σ).setIntegral_preimage_emb
          (Homeomorph.mk ⟨reflectCoord σ, reflectCoord σ, reflectCoord_invol σ,
            reflectCoord_invol σ⟩ (continuous_pi fun j ↦ by dsimp [reflectCoord]; cases σ j <;>
              [exact (continuous_apply j).neg; exact continuous_apply j])
            (continuous_pi fun j ↦ by dsimp [reflectCoord]; cases σ j <;>
              [exact (continuous_apply j).neg; exact continuous_apply j])).measurableEmbedding
          (fun y ↦ (-1 : ℝ) ^ (∑ j, if σ j then 0 else α j) * ((∏ j, y j ^ α j) * g σ y))
          (centeredCubeSet n)
        calc (∫ x in centeredCubeSet n, (∏ j, x j ^ α j) * f σ x)
            = ∫ x in reflectCoord σ ⁻¹' centeredCubeSet n,
                (-1 : ℝ) ^ (∑ j, if σ j then 0 else α j) *
                  ((∏ j, reflectCoord σ x j ^ α j) * g σ (reflectCoord σ x)) := by
              rw [hpre]; refine setIntegral_congr_fun hmeas fun x _ ↦ ?_
              have hp : (∏ j, (reflectCoord σ x j) ^ α j) =
                  (-1 : ℝ) ^ (∑ j, if σ j then 0 else α j) * ∏ j, x j ^ α j := by
                calc (∏ j, (reflectCoord σ x j) ^ α j)
                    = ∏ j, (if σ j then (1 : ℝ) else -1) ^ α j * x j ^ α j :=
                      Finset.prod_congr rfl fun j _ ↦ by
                        dsimp [reflectCoord]; cases hσ : σ j
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [neg_eq_neg_one_mul, mul_pow]
                        · simp only [↓reduceIte, one_pow, one_mul]
                  _ = (∏ j, (if σ j then (1 : ℝ) else -1) ^ α j) * ∏ j, x j ^ α j :=
                      Finset.prod_mul_distrib
                  _ = (-1 : ℝ) ^ (∑ j, if σ j then 0 else α j) * ∏ j, x j ^ α j := by
                      congr 1; rw [← Finset.prod_pow_eq_pow_sum]
                      exact Finset.prod_congr rfl fun j _ ↦ by cases σ j <;> simp
              have hx2 : ((-1 : ℝ) ^ (∑ j, if σ j then 0 else α j)) *
                  ((-1 : ℝ) ^ (∑ j, if σ j then 0 else α j)) = 1 := by
                simp [← pow_add, ← two_mul, pow_mul]
              dsimp only [f]; rw [hp, ← mul_assoc, ← mul_assoc _ ((-1 : ℝ) ^ _), hx2, one_mul]
          _ = (-1 : ℝ) ^ (∑ j, if σ j then 0 else α j) *
                ∫ y in centeredCubeSet n, (∏ j, y j ^ α j) * g σ y := by
              rw [hcomp, integral_const_mul]
      rw [heq_m, ← centeredKernel_moments (hμ₀ σ) α]
      dsimp only [t]
      rw [← signedReflectSeq_apply, signedReflectSeq_signedReflectSeq]
    have hint σ : IntegrableOn (fun x ↦ (∏ j, x j ^ α j) * f σ x) (centeredCubeSet n) := by
      rw [centeredCubeSet_def]
      exact ((continuous_finsetProd _ fun j _ ↦ (continuous_apply j).pow _).mul
        (hf_reg σ).continuous).continuousOn.integrableOn_Icc
    simp_rw [Finset.sum_apply, Finset.mul_sum, integral_finsetSum _ fun σ _ ↦ hint σ, hmom_σ]
    exact hsum α

/-- Counterexample witness for the printed theorem: `f ≡ 1` on `[-1/2, 1/2]` is `C^∞` with zero 2nd
distributional derivative everywhere, yet has no reflected centered-Bernstein decomposition. -/
theorem crAbsContGeneral_const_one_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 1
    let s : (Fin 1 → ℕ) → ℝ := fun α ↦ ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), x ^ α 0 * f x
    ContDiff ℝ ∞ f ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (-1 : ℝ) ^ 2 * ∫ x : ℝ, f x * iteratedDeriv 2 φ x =
          ∫ᵛ x : CenteredCubePoint, φ (x : ℝ) ∂[ContinuousLinearMap.mul ℝ ℝ;
            (0 : RadonSignedMeasure CenteredCubePoint).toSignedMeasure]) ∧
      ¬ ∃ (sPos sNeg : (Fin 1 → ℕ) → ℝ) (C : ℝ), 0 < C ∧ s = sPos + sNeg ∧
        ∀ d : Fin 1 → ℕ,
          centeredBernsteinL1Sum (mvMomentDeriv (fun _ ↦ 1) sPos) d < C ∧
          centeredBernsteinL1Sum (mvMomentDeriv (fun _ ↦ 2) sPos) d < C ∧
          centeredBernsteinL1Sum (mvMomentDeriv (fun _ ↦ 1)
            (signedReflectSeq (fun _ ↦ false) sNeg)) d < C ∧
          centeredBernsteinL1Sum (mvMomentDeriv (fun _ ↦ 2)
            (signedReflectSeq (fun _ ↦ false) sNeg)) d < C := by
  intro f s
  refine ⟨contDiff_const, fun φ hφ hφc ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hφc.isCompact.bddBelow
    obtain ⟨b, hb⟩ := hφc.isCompact.bddAbove
    let A := a - 1; let B := max b a + 1
    have hAB : A ≤ B := by linarith [le_max_right b a]
    have hdA : deriv φ A = 0 := by
      have hev : φ =ᶠ[𝓝 A] 0 := by
        filter_upwards [isOpen_Iio.mem_nhds (by linarith : A < a)] with t ht
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ (ht.not_ge (ha hmem))
      rw [hev.deriv_eq]; simp
    have hdB : deriv φ B = 0 := by
      have hev : φ =ᶠ[𝓝 B] 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds (by linarith [le_max_left b a] : b < B)] with t ht
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ (ht.not_ge (hb hmem))
      rw [hev.deriv_eq]; simp
    have hind : (fun x : ℝ ↦ f x * iteratedDeriv 2 φ x) =
        (Set.Icc A B).indicator (fun x ↦ deriv (deriv φ) x) := funext fun x ↦ by
      by_cases hx : x ∈ Set.Icc A B
      · rw [Set.indicator_of_mem hx, one_mul, iteratedDeriv_succ, iteratedDeriv_one]
      · rw [Set.indicator_of_notMem hx, one_mul]
        have hev : φ =ᶠ[𝓝 x] 0 := by
          rcases not_and_or.mp hx with hxA | hxB
          · filter_upwards [isOpen_Iio.mem_nhds (by linarith : x < a)] with t ht
            exact image_eq_zero_of_notMem_tsupport fun hm ↦ ht.not_ge (ha hm)
          · filter_upwards [isOpen_Ioi.mem_nhds (by linarith [le_max_left b a] : b < x)] with t ht
            exact image_eq_zero_of_notMem_tsupport fun hm ↦ ht.not_ge (hb hm)
        rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const_zero]
    rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hAB, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ ((contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp) t).hasDerivAt)
        ((contDiff_infty_iff_deriv.mp
          (contDiff_infty_iff_deriv.mp hφ).2).2.continuous.intervalIntegrable A B),
      hdB, hdA, sub_zero, mul_zero]
    let Φ : C(CenteredCubePoint, ℝ) :=
      ⟨fun x ↦ φ (x : ℝ), hφ.continuous.comp continuous_subtype_val⟩
    change 0 = ∫ᵛ x : CenteredCubePoint, Φ x
      ∂[ContinuousLinearMap.mul ℝ ℝ; (0 : RadonSignedMeasure CenteredCubePoint).toSignedMeasure]
    rw [vectorIntegral_eq_riesz 0 Φ, map_zero]; rfl
  · rintro ⟨sPos, sNeg, C, hC, hsum, hbd⟩
    let sSig : (Fin 1 → Bool) → (Fin 1 → ℕ) → ℝ := fun σ ↦ if σ 0 then sPos else sNeg
    have hsum' α : s α = ∑ σ : Fin 1 → Bool, sSig σ α := by
      let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      rw [← Equiv.sum_comp e, Fintype.sum_bool, show sSig (e true) α = sPos α by rfl,
        show sSig (e false) α = sNeg α by rfl, hsum]; rfl
    have hbd' σ d :
        centeredBernsteinL1Sum (mvMomentDeriv (fun _ ↦ 1) (signedReflectSeq σ (sSig σ))) d < C ∧
        centeredBernsteinL1Sum (mvMomentDeriv (fun _ ↦ 2) (signedReflectSeq σ (sSig σ))) d < C := by
      cases hσ : σ 0
      · have hsf : σ = fun _ ↦ false := funext fun j ↦ by rw [Fin.eq_zero j]; exact hσ
        subst hsf; exact ⟨(hbd d).2.2.1, (hbd d).2.2.2⟩
      · have hst : σ = fun _ ↦ true := funext fun j ↦ by rw [Fin.eq_zero j]; exact hσ
        subst hst; simp only [signedReflectSeq_true, sSig, ite_true]; exact ⟨(hbd d).1, (hbd d).2.1⟩
    obtain ⟨g, _, hg_van, hg_reg, _, hgs⟩ :=
      (crAbsContGeneral_iff s 0).mpr ⟨sSig, C, hC, hsum', hbd'⟩
    have h1mom α : s α = ∫ x in centeredCubeSet 1, (∏ j : Fin 1, x j ^ α j) * (1 : ℝ) := by
      have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (-(1 / 2 : ℝ)) (1 / 2) =
          centeredCubeSet 1 := by
        ext x; simp [mem_centeredCubeSet_iff, Fin.forall_fin_one]
      have himg := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
        (fun t : ℝ ↦ t ^ α 0 * 1) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
      have heq_int : (∫ x in centeredCubeSet 1, (∏ j : Fin 1, x j ^ α j) * (1 : ℝ)) =
          ∫ x in (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
            (fun t : ℝ ↦ t ^ α 0 * 1) (MeasurableEquiv.funUnique (Fin 1) ℝ x) := by
        rw [hpre]; refine setIntegral_congr_fun ?_ fun x _ ↦ ?_
        · rw [centeredCubeSet_def]; exact isClosed_Icc.measurableSet
        · simp
      exact (show s α = ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), t ^ α 0 * 1 from rfl).trans
        (himg.symm.trans heq_int.symm)
    have heq := crAbsContGeneral_unique hg_reg.continuous.continuousOn continuousOn_const
      (fun α ↦ by rw [← hgs α, h1mom α])
    have hx0 : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ centeredCubeSet 1 :=
      mem_centeredCubeSet_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
    have h0 := hg_van (fun _ ↦ 1 / 2) ⟨0, Or.inr le_rfl⟩
    have h1 := heq hx0
    linarith

end Theorem37

end Papers.arxiv_2411_03145
