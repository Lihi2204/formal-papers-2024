module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SharpStability.LinearizedKernel
public import Papers.arxiv_2411_07951.LinearOperators

import PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin

/-!
# Blow-Up Asymptotics for Proposition `P.linear` (Steps 2 and 3)

Weak convergence, Hölder tail estimates, linearized Talenti kernel orthogonality criteria, Step 2
uniform `O(δ_β^{1/2})` Lagrange-multiplier bound (`c_n → 0`), and Step 3 rescaled blow-up
convergence `\tilde{ψ}_n ⇀ 0` in `\dot{H}^1(ℝ³)` for Fernández–Medina–Pistoia (*Blowing-up
solutions to competitive critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.tendsto_inner_of_tendsto_toWeakSpace`,
  `fixed_of_tendsto_toWeakSpace`, `mem_Xk_of_tendsto_toWeakSpace`,
  `tendsto_integral_U_pow_four_mul_sq_zero`:
  weak `\dot{H}^1` continuity, symmetry preservation, and bubble-weighted `L²` convergence.
* `isLinearizedTalentiKernel_iff_forall_inner_eq`,
  `eq_zero_of_isLinearizedTalentiKernel_of_orth`:
  characterization and orthogonality uniqueness for the linearized Talenti kernel.
* `step2_L2StarDotH1_norm_le`:
  Step 2 uniform bound `‖L₂* ψ‖ ≤ ‖L₂^{⊥,*} ψ‖ + C √δ_β ‖ψ‖` on `\mathcal{K}_{k,t}^\perp`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Proposition `\ref{P.linear}`, Step 2 (L1000–1048): `step2_L2StarDotH1_norm_le`.

## Formalization Notes

None in this module (uses the repaired projection `\mathcal{K}_{k,t}^\perp`; see
`SymmetryAndProjections.lean` and `Errata.lean`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open Topology
open scoped ENNReal NNReal RealInnerProductSpace
open scoped Papers.arxiv_2411_07951

namespace Papers.arxiv_2411_07951

/-! ### 1. Weak Convergence, Hölder Tail Helpers, and Kernel Symmetries -/

/-- Weak convergence in `WeakSpace ℝ DotH1` implies convergence of `⟪u n, v⟫_ℝ`. -/
theorem tendsto_inner_of_tendsto_toWeakSpace {u : ℕ → DotH1} {u₀ : DotH1}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ DotH1 (u n)) atTop (𝓝 (toWeakSpace ℝ DotH1 u₀)))
    (v : DotH1) : Tendsto (fun n ↦ ⟪u n, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ) := by
  let f' : StrongDual ℝ (WeakSpace ℝ DotH1) :=
    { toLinearMap := ((innerSL ℝ v : DotH1 →L[ℝ] ℝ) : DotH1 →ₗ[ℝ] ℝ).comp
        ((toWeakSpace ℝ DotH1).symm : WeakSpace ℝ DotH1 →ₗ[ℝ] DotH1)
      cont := WeakBilin.eval_continuous (topDualPairing ℝ DotH1).flip (innerSL ℝ v) }
  have hval (z : DotH1) : f' (toWeakSpace ℝ DotH1 z) = ⟪z, v⟫_ℝ := by
    change (innerSL ℝ v) ((toWeakSpace ℝ DotH1).symm (toWeakSpace ℝ DotH1 z)) = ⟪z, v⟫_ℝ
    rw [LinearEquiv.symm_apply_apply, innerSL_apply_apply, real_inner_comm]
  have h := (f'.continuous.tendsto (toWeakSpace ℝ DotH1 u₀)).comp hweak
  rw [Function.comp_def, hval u₀] at h
  exact h.congr fun n ↦ hval (u n)

/-- Fixed points of a linear isometry equivalence `L : DotH1 ≃ₗᵢ[ℝ] DotH1` are preserved by
weak limits. -/
theorem fixed_of_tendsto_toWeakSpace {u : ℕ → DotH1} {u₀ : DotH1}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ DotH1 (u n)) atTop (𝓝 (toWeakSpace ℝ DotH1 u₀)))
    (L : DotH1 ≃ₗᵢ[ℝ] DotH1) (hfix : ∀ n, L (u n) = u n) : L u₀ = u₀ := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have h1 : Tendsto (fun n ↦ ⟪u n, L.symm v⟫_ℝ) atTop (𝓝 ⟪u₀, L.symm v⟫_ℝ) :=
    tendsto_inner_of_tendsto_toWeakSpace hweak (L.symm v)
  have h2 : Tendsto (fun n ↦ ⟪u n, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ) :=
    tendsto_inner_of_tendsto_toWeakSpace hweak v
  have heq : (fun n ↦ ⟪u n, L.symm v⟫_ℝ) = (fun n ↦ ⟪u n, v⟫_ℝ) := funext fun n ↦ by
    calc ⟪u n, L.symm v⟫_ℝ = ⟪L (u n), L (L.symm v)⟫_ℝ := (L.inner_map_map _ _).symm
      _ = ⟪u n, v⟫_ℝ := by rw [hfix n, L.apply_symm_apply]
  rw [heq] at h1
  calc ⟪L u₀, v⟫_ℝ = ⟪L u₀, L (L.symm v)⟫_ℝ := by rw [L.apply_symm_apply]
    _ = ⟪u₀, L.symm v⟫_ℝ := L.inner_map_map u₀ (L.symm v)
    _ = ⟪u₀, v⟫_ℝ := tendsto_nhds_unique h1 h2

/-- Weak limits of sequences in `Xk k` remain in `Xk k`. -/
theorem mem_Xk_of_tendsto_toWeakSpace {k : ℕ} {u : ℕ → DotH1} {u₀ : DotH1}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ DotH1 (u n)) atTop (𝓝 (toWeakSpace ℝ DotH1 u₀)))
    (hu : ∀ n, u n ∈ Xk k) : u₀ ∈ Xk k := by
  rw [mem_Xk_iff]
  exact ⟨fixed_of_tendsto_toWeakSpace hweak _ fun n ↦ (mem_Xk_iff.mp (hu n)).1,
    fixed_of_tendsto_toWeakSpace hweak _ fun n ↦ (mem_Xk_iff.mp (hu n)).2.1,
    fixed_of_tendsto_toWeakSpace hweak _ fun n ↦ (mem_Xk_iff.mp (hu n)).2.2.1,
    fixed_of_tendsto_toWeakSpace hweak _ fun n ↦ (mem_Xk_iff.mp (hu n)).2.2.2⟩

/-- Exterior integral tail `∫_{B(0, N)ᶜ} g` vanishes as `N → ∞` for `g ∈ L¹(ℝ³)`. -/
theorem tendsto_setIntegral_compl_closedBall_zero
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Integrable g volume) :
    Tendsto (fun N : ℕ ↦ ∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ, g x)
      atTop (𝓝 0) := by
  have hm (N : ℕ) : AEStronglyMeasurable
      ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ.indicator g) volume :=
    hg.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet.compl
  have hbd (N : ℕ) : ∀ᵐ x ∂volume,
      ‖(closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ.indicator g x‖ ≤ ‖g x‖ :=
    ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  have hpt : ∀ᵐ x ∂volume, Tendsto
      (fun N : ℕ ↦ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ.indicator g x)
      atTop (𝓝 0) := ae_of_all _ fun x ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    have hx : x ∉ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ := by
      rw [notMem_compl_iff, mem_closedBall_zero_iff]
      exact hN₀.le.trans (Nat.cast_le.mpr hN)
    dsimp only; rw [indicator_of_notMem hx]
  have hint := tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖) hm hg.norm hbd hpt
  simp only [integral_zero] at hint
  exact hint.congr fun N ↦ integral_indicator isClosed_closedBall.measurableSet.compl

/-- `(L^{3/2}, L^3)` Hölder inequality `∫⁻ f g² ≤ (∫⁻ f^{3/2})^{2/3} (∫⁻ g⁶)^{1/3}`. -/
theorem lintegral_ofReal_mul_le_two_thirds_one_third {s : Set (EuclideanSpace ℝ (Fin 3))}
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : AEMeasurable f (volume.restrict s))
    (hg : AEMeasurable g (volume.restrict s)) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫⁻ x in s, ENNReal.ofReal (f x * g x ^ 2) ≤
      (∫⁻ x in s, ENNReal.ofReal (f x ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) *
        (∫⁻ x in s, ENNReal.ofReal (g x ^ (6 : ℝ))) ^ (1 / 3 : ℝ) := by
  have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict s)
    (f := fun x ↦ ENNReal.ofReal (f x ^ (3 / 2 : ℝ)))
    (g := fun x ↦ ENNReal.ofReal (g x ^ (6 : ℝ)))
    ((hf.pow_const _).ennreal_ofReal) ((hg.pow_const _).ennreal_ofReal)
    (p := 2 / 3) (q := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  refine (lintegral_mono fun x ↦ ?_).trans h1
  rw [ENNReal.ofReal_mul (hf0 x),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hf0 x) _) (by norm_num),
    ← Real.rpow_mul (hf0 x), show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hg0 x) _) (by norm_num),
    ← Real.rpow_mul (hg0 x), show (6 : ℝ) * (1 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- Trilinear `(L^{3/2}, L^6, L^6)` Hölder inequality. -/
theorem lintegral_ofReal_three_holder {s : Set (EuclideanSpace ℝ (Fin 3))}
    {f g h : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : AEMeasurable f (volume.restrict s))
    (hg : AEMeasurable g (volume.restrict s)) (hh : AEMeasurable h (volume.restrict s))
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x) :
    ∫⁻ x in s, ENNReal.ofReal (f x * g x * h x) ≤
      (∫⁻ x in s, ENNReal.ofReal (f x ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) *
        ((∫⁻ x in s, ENNReal.ofReal (g x ^ (6 : ℝ))) ^ (1 / 6 : ℝ) *
          (∫⁻ x in s, ENNReal.ofReal (h x ^ (6 : ℝ))) ^ (1 / 6 : ℝ)) := by
  let G : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (g x ^ (6 : ℝ)) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (h x ^ (6 : ℝ)) ^ (1 / 2 : ℝ)
  have hG : AEMeasurable G (volume.restrict s) :=
    (((hg.pow_const _).ennreal_ofReal).pow_const _).mul
      (((hh.pow_const _).ennreal_ofReal).pow_const _)
  have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict s)
    (f := fun x ↦ ENNReal.ofReal (f x ^ (3 / 2 : ℝ))) (g := G)
    ((hf.pow_const _).ennreal_ofReal) hG
    (p := 2 / 3) (q := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have h2 := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict s)
    (f := fun x ↦ ENNReal.ofReal (g x ^ (6 : ℝ)))
    (g := fun x ↦ ENNReal.ofReal (h x ^ (6 : ℝ)))
    ((hg.pow_const _).ennreal_ofReal) ((hh.pow_const _).ennreal_ofReal)
    (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 6 by norm_num] at h3
  have h4 : (∫⁻ x in s, ENNReal.ofReal (f x ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) *
      (∫⁻ x in s, G x) ^ (1 / 3 : ℝ) ≤
      (∫⁻ x in s, ENNReal.ofReal (f x ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) *
        ((∫⁻ x in s, ENNReal.ofReal (g x ^ (6 : ℝ))) ^ (1 / 6 : ℝ) *
          (∫⁻ x in s, ENNReal.ofReal (h x ^ (6 : ℝ))) ^ (1 / 6 : ℝ)) := by
    gcongr
  refine ((lintegral_mono fun x ↦ ?_).trans h1).trans h4
  dsimp only [G]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 6 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hf0 x) _) (by norm_num),
    ← Real.rpow_mul (hf0 x), show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hg0 x) _) (by norm_num),
    ← Real.rpow_mul (hg0 x), show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hh0 x) _) (by norm_num),
    ← Real.rpow_mul (hh0 x), show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one,
    ← ENNReal.ofReal_mul (hg0 x), ← ENNReal.ofReal_mul (hf0 x), ← mul_assoc]

/-- `(L^{6/5}, L^6)` Hölder inequality `∫⁻ f g ≤ (∫⁻ f^{6/5})^{5/6} (∫⁻ g⁶)^{1/6}`. -/
theorem lintegral_ofReal_mul_le_five_sixths_one_sixth {s : Set (EuclideanSpace ℝ (Fin 3))}
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : AEMeasurable f (volume.restrict s))
    (hg : AEMeasurable g (volume.restrict s)) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫⁻ x in s, ENNReal.ofReal (f x * g x) ≤
      (∫⁻ x in s, ENNReal.ofReal (f x ^ (6 / 5 : ℝ))) ^ (5 / 6 : ℝ) *
        (∫⁻ x in s, ENNReal.ofReal (g x ^ (6 : ℝ))) ^ (1 / 6 : ℝ) := by
  have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict s)
    (f := fun x ↦ ENNReal.ofReal (f x ^ (6 / 5 : ℝ)))
    (g := fun x ↦ ENNReal.ofReal (g x ^ (6 : ℝ)))
    ((hf.pow_const _).ennreal_ofReal) ((hg.pow_const _).ennreal_ofReal)
    (p := 5 / 6) (q := 1 / 6) (by norm_num) (by norm_num) (by norm_num)
  refine (lintegral_mono fun x ↦ ?_).trans h1
  rw [ENNReal.ofReal_mul (hf0 x),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hf0 x) _) (by norm_num),
    ← Real.rpow_mul (hf0 x), show (6 / 5 : ℝ) * (5 / 6 : ℝ) = 1 by norm_num, Real.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hg0 x) _) (by norm_num),
    ← Real.rpow_mul (hg0 x), show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]

private lemma integrable_U_pow_four_mul_sq (u : DotH1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ U x ^ 4 * embVal u x ^ 2) volume := by
  have h5 : MemLp (fun x ↦ 5 * U x ^ 4 * embVal u x) (Sobolev.sobolevDualExp 3) volume :=
    memLp_five_U4_embVal u
  have hi := (integrable_mul_embVal h5 u).const_mul (1 / 5 : ℝ)
  refine hi.congr (ae_of_all _ fun x ↦ ?_); dsimp only; ring

/-- Bubble-weighted `L²` convergence: bounded `u n ⇀ 0` implies `∫ U⁴ (embVal (u n))² → 0`. -/
theorem tendsto_integral_U_pow_four_mul_sq_zero {u : ℕ → DotH1} {M : ℝ}
    (hbd : ∀ n, ‖u n‖ ≤ M)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ DotH1 (u n)) atTop (𝓝 (toWeakSpace ℝ DotH1 0))) :
    Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * embVal (u n) x ^ 2)
      atTop (𝓝 0) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    ⟨TauCeti.one_le_of_inv_add_eq_inv inv_sobolevConjugate_three⟩
  have hS : 0 ≤ TauCeti.sharpSobolevConst 3 2 :=
    (TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)).le
  have hloc := (TauCeti.D1p0.exists_subseq_local_lp_and_ae_tendsto (E := EuclideanSpace ℝ (Fin 3))
    (mu := volume) (p := 2) (pstar := ENNReal.ofReal (TauCeti.sobolevConjugate 3 2))
    (by norm_num) ENNReal.ofReal_ne_top inv_sobolevConjugate_three hweak).1
  have hU6_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ U x ^ (6 : ℝ)) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (U_nonneg _)] using
      memLp_U.integrable_norm_rpow (by norm_num) (by norm_num)
  have hU6_tail := tendsto_setIntegral_compl_closedBall_zero hU6_int
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_u : ℝ := (TauCeti.sharpSobolevConst 3 2 * M) ^ 2 + 1
  have hC_u : 0 < C_u := by positivity
  obtain ⟨N, hN_bd⟩ := eventually_atTop.mp (hU6_tail.eventually (Iio_mem_nhds
    (Real.rpow_pos_of_pos (div_pos (half_pos hε) hC_u) (3 / 2 : ℝ))))
  have hN_int : ∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ, U x ^ (6 : ℝ) <
      (ε / 2 / C_u) ^ (3 / 2 : ℝ) := hN_bd N le_rfl
  have hN_nn : 0 ≤ ∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ, U x ^ (6 : ℝ) :=
    setIntegral_nonneg isClosed_closedBall.measurableSet.compl fun x _ ↦
      Real.rpow_nonneg (U_nonneg x) _
  have hN_rpow : (∫ x in (closedBall (0 : EuclideanSpace ℝ (Fin 3)) N)ᶜ, U x ^ (6 : ℝ)) ^
      (2 / 3 : ℝ) < ε / 2 / C_u := by
    have h1 := Real.rpow_lt_rpow hN_nn hN_int (by norm_num : (0 : ℝ) < 2 / 3)
    rwa [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h1
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 N
  have hK_tend : Tendsto (fun n ↦ eLpNorm (embVal (u n)) 2 (volume.restrict K)) atTop (𝓝 0) := by
    refine (hloc K (isCompact_closedBall 0 N)).congr fun n ↦ eLpNorm_congr_ae ?_
    have hz : (TauCeti.D1p0.sobolevEmbeddingL inv_sobolevConjugate_three (0 : DotH1) :
        EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict K] 0 := by
      have h0 : (TauCeti.D1p0.sobolevEmbeddingL inv_sobolevConjugate_three (0 : DotH1) :
          EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume] 0 := by
        simpa only [← emb6_def, ← embVal_def] using embVal_zero_ae
      exact ae_restrict_of_ae h0
    filter_upwards [hz] with x hx
    simp only [Pi.sub_apply, embVal_def, emb6_def]
    rw [hx, Pi.zero_apply, sub_zero]
  have hK_sq : Tendsto
      (fun n ↦ ENNReal.ofReal 3 * eLpNorm (embVal (u n)) 2 (volume.restrict K) ^ (2 : ℝ))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n ↦ eLpNorm (embVal (u n)) 2 (volume.restrict K) ^ (2 : ℝ))
        atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hK_tend
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using hc
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hpow (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hK_sq.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))]
    with n hnK
  have hint_full := integrable_U_pow_four_mul_sq (u n)
  have hU_meas : Measurable U := contDiff_U.continuous.measurable
  have hu_meas (m : ℕ) : AEStronglyMeasurable (embVal (u m)) volume :=
    aestronglyMeasurable_embVal (u m)
  have hK_le : ∫ x in K, U x ^ 4 * embVal (u n) x ^ 2 < ε / 2 := by
    have heq_in : ENNReal.ofReal (∫ x in K, U x ^ 4 * embVal (u n) x ^ 2) =
        ∫⁻ x in K, ENNReal.ofReal (U x ^ 4 * embVal (u n) x ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal hint_full.integrableOn
        (ae_of_all _ fun _ ↦ by positivity)
    have hU4_le : ∀ x, U x ^ 4 ≤ 3 := fun x ↦ by
      have h1 := pow_le_pow_left₀ (U_nonneg x) (U_le x) 4
      have h3 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 3 := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
      exact h1.trans_eq h3
    have h_eLp_eq : ∫⁻ x in K, ENNReal.ofReal (embVal (u n) x ^ 2) =
        eLpNorm (embVal (u n)) 2 (volume.restrict K) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (hu_meas n).restrict, ENNReal.toReal_ofNat,
        ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    have h_lt_enn : ENNReal.ofReal (∫ x in K, U x ^ 4 * embVal (u n) x ^ 2) <
        ENNReal.ofReal (ε / 2) := by
      calc ENNReal.ofReal (∫ x in K, U x ^ 4 * embVal (u n) x ^ 2)
          = ∫⁻ x in K, ENNReal.ofReal (U x ^ 4 * embVal (u n) x ^ 2) := heq_in
        _ ≤ ∫⁻ x in K, ENNReal.ofReal 3 * ENNReal.ofReal (embVal (u n) x ^ 2) :=
            lintegral_mono fun x ↦ by
              rw [← ENNReal.ofReal_mul (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hU4_le x) (sq_nonneg _))
        _ = ENNReal.ofReal 3 * ∫⁻ x in K, ENNReal.ofReal (embVal (u n) x ^ 2) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal 3 * eLpNorm (embVal (u n)) 2 (volume.restrict K) ^ (2 : ℝ) := by
            rw [h_eLp_eq]
        _ < ENNReal.ofReal (ε / 2) := hnK
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp h_lt_enn
  have hKc_le : ∫ x in Kᶜ, U x ^ 4 * embVal (u n) x ^ 2 < ε / 2 := by
    have heq_out : ENNReal.ofReal (∫ x in Kᶜ, U x ^ 4 * embVal (u n) x ^ 2) =
        ∫⁻ x in Kᶜ, ENNReal.ofReal (U x ^ 4 * embVal (u n) x ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal hint_full.integrableOn
        (ae_of_all _ fun _ ↦ by positivity)
    have h_hol := lintegral_ofReal_mul_le_two_thirds_one_third (s := Kᶜ)
      (f := fun x ↦ U x ^ 4) (g := fun x ↦ |embVal (u n) x|)
      (hU_meas.pow_const 4).aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (hu_meas n).restrict.aemeasurable)
      (fun x ↦ pow_nonneg (U_nonneg x) 4) (fun x ↦ abs_nonneg _)
    have heqU : (fun x ↦ ENNReal.ofReal ((U x ^ 4) ^ (3 / 2 : ℝ))) =
        fun x ↦ ENNReal.ofReal (U x ^ (6 : ℝ)) := funext fun x ↦ by
      congr 1; rw [← Real.rpow_natCast (U x) 4, ← Real.rpow_mul (U_nonneg x)]; norm_num
    have h_hol1 : ∫⁻ x in Kᶜ, ENNReal.ofReal (U x ^ 4 * |embVal (u n) x| ^ 2) ≤
        (∫⁻ x in Kᶜ, ENNReal.ofReal (U x ^ (6 : ℝ))) ^ (2 / 3 : ℝ) *
          (∫⁻ x in Kᶜ, ENNReal.ofReal (|embVal (u n) x| ^ (6 : ℝ))) ^ (1 / 3 : ℝ) := by
      simpa only [heqU] using h_hol
    have h_hol' : ∫⁻ x in Kᶜ, ENNReal.ofReal (U x ^ 4 * embVal (u n) x ^ 2) ≤
        (∫⁻ x in Kᶜ, ENNReal.ofReal (U x ^ (6 : ℝ))) ^ (2 / 3 : ℝ) *
          (∫⁻ x in Kᶜ, ENNReal.ofReal (|embVal (u n) x| ^ (6 : ℝ))) ^ (1 / 3 : ℝ) :=
      (lintegral_mono fun x ↦ by rw [sq_abs]).trans h_hol1
    have hU6_out : (∫⁻ x in Kᶜ, ENNReal.ofReal (U x ^ (6 : ℝ))) ^ (2 / 3 : ℝ) =
        ENNReal.ofReal ((∫ x in Kᶜ, U x ^ (6 : ℝ)) ^ (2 / 3 : ℝ)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hU6_int.integrableOn
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (U_nonneg x) _),
        ENNReal.ofReal_rpow_of_nonneg hN_nn (by norm_num)]
    have hu6_out : (∫⁻ x in Kᶜ, ENNReal.ofReal (|embVal (u n) x| ^ (6 : ℝ))) ^ (1 / 3 : ℝ) ≤
        ENNReal.ofReal C_u := by
      have hu_int := integrable_embVal_rpow_six (u n)
      have hu_nn : 0 ≤ ∫ x, |embVal (u n) x| ^ (6 : ℝ) :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hu_bd : (∫ x, |embVal (u n) x| ^ (6 : ℝ)) ^ (1 / 3 : ℝ) ≤ C_u := by
        have h1 := integral_abs_embVal_pow_six_le (u n)
        have h2 : ∫ x, |embVal (u n) x| ^ (6 : ℝ) ≤ (TauCeti.sharpSobolevConst 3 2 * M) ^ (6 : ℝ) :=
          h1.trans (Real.rpow_le_rpow (mul_nonneg hS (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hbd n) hS) (by norm_num))
        have hM_nn : 0 ≤ TauCeti.sharpSobolevConst 3 2 * M :=
          mul_nonneg hS ((norm_nonneg (u n)).trans (hbd n))
        have h3 := Real.rpow_le_rpow hu_nn h2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul hM_nn, show (6 : ℝ) * (1 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast] at h3
        exact h3.trans (by dsimp only [C_u]; linarith)
      calc (∫⁻ x in Kᶜ, ENNReal.ofReal (|embVal (u n) x| ^ (6 : ℝ))) ^ (1 / 3 : ℝ)
          ≤ (∫⁻ x, ENNReal.ofReal (|embVal (u n) x| ^ (6 : ℝ))) ^ (1 / 3 : ℝ) :=
            ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
        _ = ENNReal.ofReal ((∫ x, |embVal (u n) x| ^ (6 : ℝ)) ^ (1 / 3 : ℝ)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hu_int
              (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) _),
              ENNReal.ofReal_rpow_of_nonneg hu_nn (by norm_num)]
        _ ≤ ENNReal.ofReal C_u := ENNReal.ofReal_le_ofReal hu_bd
    have h_lt_enn : ENNReal.ofReal (∫ x in Kᶜ, U x ^ 4 * embVal (u n) x ^ 2) <
        ENNReal.ofReal (ε / 2) := by
      calc ENNReal.ofReal (∫ x in Kᶜ, U x ^ 4 * embVal (u n) x ^ 2)
          = ∫⁻ x in Kᶜ, ENNReal.ofReal (U x ^ 4 * embVal (u n) x ^ 2) := heq_out
        _ ≤ (∫⁻ x in Kᶜ, ENNReal.ofReal (U x ^ (6 : ℝ))) ^ (2 / 3 : ℝ) *
              (∫⁻ x in Kᶜ, ENNReal.ofReal (|embVal (u n) x| ^ (6 : ℝ))) ^ (1 / 3 : ℝ) := h_hol'
        _ ≤ ENNReal.ofReal ((∫ x in Kᶜ, U x ^ (6 : ℝ)) ^ (2 / 3 : ℝ)) * ENNReal.ofReal C_u := by
            rw [hU6_out]; gcongr
        _ = ENNReal.ofReal ((∫ x in Kᶜ, U x ^ (6 : ℝ)) ^ (2 / 3 : ℝ) * C_u) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hN_nn _)).symm
        _ < ENNReal.ofReal (ε / 2) := by
            refine (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr ?_
            exact (lt_div_iff₀ hC_u).mp hN_rpow
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp h_lt_enn
  have hsplit : ∫ x, U x ^ 4 * embVal (u n) x ^ 2 =
      (∫ x in K, U x ^ 4 * embVal (u n) x ^ 2) +
        (∫ x in Kᶜ, U x ^ 4 * embVal (u n) x ^ 2) :=
    (integral_add_compl isClosed_closedBall.measurableSet hint_full).symm
  have hnn : 0 ≤ ∫ x, U x ^ 4 * embVal (u n) x ^ 2 :=
    integral_nonneg fun x ↦ by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, hsplit]
  linarith

/-- Characterization of `Sobolev.IsLinearizedTalentiKernel` in terms of `U` and `embVal`. -/
theorem isLinearizedTalentiKernel_iff_forall_inner_eq (φ : DotH1) :
    Sobolev.IsLinearizedTalentiKernel (by omega : 3 ≤ 3) φ ↔
      ∀ v : DotH1, ⟪φ, v⟫_ℝ = 5 * ∫ x, U x ^ 4 * embVal φ x * embVal v x := by
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)
  have hsc : TauCeti.sobolevConjugate 3 2 = 6 := Sobolev.sobolevConjugate_three_two
  rw [Sobolev.isLinearizedTalentiKernel_def]
  refine forall_congr' fun v ↦ ?_
  have hint : ∫ y : EuclideanSpace ℝ (Fin 3),
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate 3 2 - 2) *
        (TauCeti.D1p0.sobolevEmbeddingL
          (Sobolev.sobolevConjugate_two_inv_add_finrank_inv (by omega)) φ :
          EuclideanSpace ℝ (Fin 3) → ℝ) y *
        (TauCeti.D1p0.sobolevEmbeddingL
          (Sobolev.sobolevConjugate_two_inv_add_finrank_inv (by omega)) v :
          EuclideanSpace ℝ (Fin 3) → ℝ) y =
      TauCeti.sharpSobolevConst 3 2 ^ (2 : ℝ) *
        ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * embVal φ x * embVal v x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hemb (w : DotH1) : (TauCeti.D1p0.sobolevEmbeddingL
        (Sobolev.sobolevConjugate_two_inv_add_finrank_inv (by omega)) w :
        EuclideanSpace ℝ (Fin 3) → ℝ) y = embVal w y := by rw [embVal_def, emb6_def]
    have hT : TauCeti.talentiProfile 2 y = TauCeti.sharpSobolevConst 3 2 ^ (1 / 2 : ℝ) * U y := by
      rw [U_eq_sharpSobolevConst_mul_talentiProfile, ← mul_assoc, ← Real.rpow_add hS,
        add_neg_cancel, Real.rpow_zero, one_mul]
    have hS4 : (TauCeti.sharpSobolevConst 3 2 ^ (1 / 2 : ℝ)) ^ 4 =
        TauCeti.sharpSobolevConst 3 2 ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hS.le]; norm_num
    rw [hemb φ, hemb v, show TauCeti.sobolevConjugate 3 2 - 2 = ((4 : ℕ) : ℝ) by rw [hsc]; norm_num,
      Real.rpow_natCast, hT, mul_pow, hS4]; ring
  have hS_cancel : (TauCeti.sobolevConjugate 3 2 - 1) * TauCeti.sharpSobolevConst 3 2 ^ (-2 : ℝ) *
      (TauCeti.sharpSobolevConst 3 2 ^ (2 : ℝ) *
        ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * embVal φ x * embVal v x) =
      5 * ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * embVal φ x * embVal v x := by
    rw [hsc, show (6 : ℝ) - 1 = 5 by norm_num, mul_assoc (5 : ℝ),
      ← mul_assoc (TauCeti.sharpSobolevConst 3 2 ^ (-2 : ℝ)), ← Real.rpow_add hS, neg_add_cancel,
      Real.rpow_zero, one_mul]
  rw [hint, hS_cancel]

private lemma d1p0Comp_eq_of_emb_ae
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {u w : DotH1} {fu fw : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : embVal u =ᵐ[volume] fu) (hw : embVal w =ᵐ[volume] fw)
    (hpt : ∀ x, fu (T x) = fw x) :
    Sobolev.d1p0CompLinearIsometryEquiv T u = w := by
  apply eq_of_embVal_ae_eq
  have h1 : embVal (Sobolev.d1p0CompLinearIsometryEquiv T u) =ᵐ[volume] fun x ↦ embVal u (T x) := by
    simpa only [embVal_def, emb6_def] using
      Sobolev.sobolevEmbeddingL_d1p0CompLinearIsometryEquiv_ae (n := 3) (by omega) T u
  filter_upwards [h1, T.measurePreserving.quasiMeasurePreserving.ae_eq_comp hu, hw]
    with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx2, hx3, hpt]

private lemma d1p0Comp_reflX2_Ztrans_one :
    Sobolev.d1p0CompLinearIsometryEquiv reflX2 (Ztrans_D1p0 1) = -Ztrans_D1p0 1 := by
  refine d1p0Comp_eq_of_emb_ae reflX2 (embVal_Ztrans_D1p0_ae 1)
    ((embVal_neg_ae (Ztrans_D1p0 1)).trans ((embVal_Ztrans_D1p0_ae 1).mono fun x hx ↦
      congrArg Neg.neg hx)) fun x ↦ ?_
  rw [Ztrans_def, Ztrans_def, reflX2.norm_map, reflX2_apply_one]; ring

private lemma d1p0Comp_reflX3_Ztrans_two :
    Sobolev.d1p0CompLinearIsometryEquiv reflX3 (Ztrans_D1p0 2) = -Ztrans_D1p0 2 := by
  refine d1p0Comp_eq_of_emb_ae reflX3 (embVal_Ztrans_D1p0_ae 2)
    ((embVal_neg_ae (Ztrans_D1p0 2)).trans ((embVal_Ztrans_D1p0_ae 2).mono fun x hx ↦
      congrArg Neg.neg hx)) fun x ↦ ?_
  rw [Ztrans_def, Ztrans_def, reflX3.norm_map, reflX3_apply_two]; ring

/-- Action of `rot θ` on `Ztrans_D1p0 0`. -/
theorem d1p0Comp_rot_Ztrans_zero (θ : ℝ) :
    Sobolev.d1p0CompLinearIsometryEquiv (rot θ) (Ztrans_D1p0 0) =
      Real.cos θ • Ztrans_D1p0 0 - Real.sin θ • Ztrans_D1p0 1 := by
  have hrhs : embVal (Real.cos θ • Ztrans_D1p0 0 - Real.sin θ • Ztrans_D1p0 1) =ᵐ[volume]
      fun x ↦ Real.cos θ * Ztrans 0 x - Real.sin θ * Ztrans 1 x := by
    filter_upwards [embVal_sub_ae _ _, embVal_smul_ae (Real.cos θ) (Ztrans_D1p0 0),
      embVal_smul_ae (Real.sin θ) (Ztrans_D1p0 1), embVal_Ztrans_D1p0_ae 0,
      embVal_Ztrans_D1p0_ae 1] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, hx2, hx3, hx4, hx5]
  refine d1p0Comp_eq_of_emb_ae (rot θ) (embVal_Ztrans_D1p0_ae 0) hrhs fun x ↦ ?_
  rw [Ztrans_def, Ztrans_def, Ztrans_def, (rot θ).norm_map, rot_apply_zero]; ring

/-- Oddness of `Z0_D1p0` under Kelvin inversion. -/
theorem kelvin_Z0_D1p0 :
    Sobolev.kelvinD1p0Equiv 3 (by omega) Z0_D1p0 = -Z0_D1p0 := by
  apply eq_of_embVal_ae_eq
  have h1 : embVal (Sobolev.kelvinD1p0Equiv 3 (by omega) Z0_D1p0) =ᵐ[volume]
      kelvinTransform (embVal Z0_D1p0) := by
    simpa only [embVal_def, emb6_def] using
      Sobolev.sobolevEmbeddingL_kelvinD1p0Equiv_ae 3 (by omega) inv_sobolevConjugate_three Z0_D1p0
  filter_upwards [h1,
    Sobolev.kelvinTransform_ae_eq_of_ae_eq embVal_Z0_D1p0_ae (μ := volume),
    embVal_neg_ae Z0_D1p0, embVal_Z0_D1p0_ae,
    compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))] with
    x hx1 hx2 hx3 hx4 hx0
  have hnorm_inv : ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x‖ = ‖x‖⁻¹ := by
    have hι : EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 3)) 1 x =
        (‖x‖ ^ 2)⁻¹ • x := by
      simp [EuclideanGeometry.inversion, dist_zero_right, inv_pow]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [hι, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    field_simp [hxpos.ne']
  rw [hx1, hx2, hx3, hx4, kelvinTransform_of_ne_zero _ hx0, finrank_euclideanSpace_fin,
    smul_eq_mul, show (2 : ℝ) - (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one, Z0_def, Z0_def,
    hnorm_inv]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h1x : 1 + (‖x‖⁻¹) ^ 2 = (1 + ‖x‖ ^ 2) * (‖x‖ ^ 2)⁻¹ := by field_simp [hxpos.ne']; ring
  have hpow : ((‖x‖ ^ 2)⁻¹) ^ (3 / 2 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
    rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le,
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h1x, Real.mul_rpow (by positivity) (inv_nonneg.mpr (sq_nonneg _)), hpow]
  field_simp [hxpos.ne', (by positivity : (0 : ℝ) < (1 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ)).ne']
  ring

/-- `reflX2`-invariance forces orthogonality to `Ztrans_D1p0 1`. -/
theorem inner_Ztrans_one_eq_zero_of_reflX2 {u : DotH1}
    (h : Sobolev.d1p0CompLinearIsometryEquiv reflX2 u = u) :
    ⟪u, Ztrans_D1p0 1⟫_ℝ = 0 := by
  let L := Sobolev.d1p0CompLinearIsometryEquiv reflX2
  have hsymm : L.symm (Ztrans_D1p0 1) = -Ztrans_D1p0 1 := by
    apply L.injective
    rw [L.apply_symm_apply, map_neg]
    dsimp only [L]
    rw [d1p0Comp_reflX2_Ztrans_one, neg_neg]
  have hsym : ⟪u, Ztrans_D1p0 1⟫_ℝ = -⟪u, Ztrans_D1p0 1⟫_ℝ := by
    calc ⟪u, Ztrans_D1p0 1⟫_ℝ
        = ⟪L u, Ztrans_D1p0 1⟫_ℝ := by rw [h]
      _ = ⟪L u, L (L.symm (Ztrans_D1p0 1))⟫_ℝ := by rw [L.apply_symm_apply]
      _ = ⟪u, L.symm (Ztrans_D1p0 1)⟫_ℝ := L.inner_map_map u (L.symm (Ztrans_D1p0 1))
      _ = ⟪u, -Ztrans_D1p0 1⟫_ℝ := by rw [hsymm]
      _ = -⟪u, Ztrans_D1p0 1⟫_ℝ := inner_neg_right u (Ztrans_D1p0 1)
  linarith

/-- `reflX3`-invariance forces orthogonality to `Ztrans_D1p0 2`. -/
theorem inner_Ztrans_two_eq_zero_of_reflX3 {u : DotH1}
    (h : Sobolev.d1p0CompLinearIsometryEquiv reflX3 u = u) :
    ⟪u, Ztrans_D1p0 2⟫_ℝ = 0 := by
  let L := Sobolev.d1p0CompLinearIsometryEquiv reflX3
  have hsymm : L.symm (Ztrans_D1p0 2) = -Ztrans_D1p0 2 := by
    apply L.injective
    rw [L.apply_symm_apply, map_neg]
    dsimp only [L]
    rw [d1p0Comp_reflX3_Ztrans_two, neg_neg]
  have hsym : ⟪u, Ztrans_D1p0 2⟫_ℝ = -⟪u, Ztrans_D1p0 2⟫_ℝ := by
    calc ⟪u, Ztrans_D1p0 2⟫_ℝ
        = ⟪L u, Ztrans_D1p0 2⟫_ℝ := by rw [h]
      _ = ⟪L u, L (L.symm (Ztrans_D1p0 2))⟫_ℝ := by rw [L.apply_symm_apply]
      _ = ⟪u, L.symm (Ztrans_D1p0 2)⟫_ℝ := L.inner_map_map u (L.symm (Ztrans_D1p0 2))
      _ = ⟪u, -Ztrans_D1p0 2⟫_ℝ := by rw [hsymm]
      _ = -⟪u, Ztrans_D1p0 2⟫_ℝ := inner_neg_right u (Ztrans_D1p0 2)
  linarith

/-- A linearized Talenti kernel element orthogonal to `Z0_D1p0` and `Ztrans_D1p0 i` (`i : Fin 3`)
vanishes. -/
theorem eq_zero_of_isLinearizedTalentiKernel_of_orth {φ : DotH1}
    (hker : Sobolev.IsLinearizedTalentiKernel (by omega : 3 ≤ 3) φ)
    (h0 : ⟪φ, Z0_D1p0⟫_ℝ = 0)
    (ht0 : ⟪φ, Ztrans_D1p0 0⟫_ℝ = 0)
    (ht1 : ⟪φ, Ztrans_D1p0 1⟫_ℝ = 0)
    (ht2 : ⟪φ, Ztrans_D1p0 2⟫_ℝ = 0) : φ = 0 := by
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)
  have hmem := (Sobolev.isLinearizedTalentiKernel_iff_mem_span 3 (by omega) φ).mp hker
  have hdil : ⟪φ, Sobolev.talentiDilModeD1p0 3 (by omega)⟫_ℝ = 0 := by
    have heq : Sobolev.talentiDilModeD1p0 3 (by omega) =
        -(TauCeti.sharpSobolevConst 3 2 ^ (1 / 2 : ℝ)) • Z0_D1p0 := by
      rw [Z0_D1p0_def, smul_smul, neg_mul_neg, ← Real.rpow_add hS,
        add_neg_cancel, Real.rpow_zero, one_smul]
    rw [heq, real_inner_smul_right, h0, mul_zero]
  have htr (i : Fin 3) : ⟪φ, Sobolev.talentiTransModeD1p0 3 (by omega) i⟫_ℝ = 0 := by
    have heq : Sobolev.talentiTransModeD1p0 3 (by omega) i =
        (TauCeti.sharpSobolevConst 3 2 ^ (1 / 2 : ℝ)) • Ztrans_D1p0 i := by
      rw [Ztrans_D1p0_def, smul_smul, ← Real.rpow_add hS, add_neg_cancel, Real.rpow_zero, one_smul]
    rw [heq, real_inner_smul_right]
    fin_cases i <;> simp [ht0, ht1, ht2]
  have horth : ⟪φ, φ⟫_ℝ = 0 := by
    refine Submodule.span_induction (p := fun v _ ↦ ⟪φ, v⟫_ℝ = 0) ?_ (inner_zero_right φ)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hmem
    rintro v (rfl | ⟨i, rfl⟩)
    · exact hdil
    · exact htr i
  exact inner_self_eq_zero.mp horth

/-! ### 2. Step 2: Uniform Lagrange Multiplier Bound (`c_n → 0`) -/

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma pointwise_V4Z_sub_sum_le (k : ℕ) (u z : Fin k → ℝ) (hu : ∀ j, 0 ≤ u j)
    (hz : ∀ j, |z j| ≤ u j) :
    |(∑ j, u j) ^ 4 * (∑ j, z j) - ∑ j, u j ^ 4 * z j| ≤
      16 * (k : ℝ) ^ 6 * ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a, u a ^ 4 * u b := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  set S : ℝ := ∑ j : Fin k, u j
  set S_off : ℝ := ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a, u a ^ 4 * u b
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hu j
  have hSoff_nn : 0 ≤ S_off := Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (pow_nonneg (hu a) 4) (hu b)
  have hrew : S ^ 4 * (∑ j, z j) - ∑ j, u j ^ 4 * z j =
      ∑ l : Fin k, (S ^ 4 - u l ^ 4) * z l := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hS_cube : S ^ 3 ≤ (k : ℝ) ^ 3 * ∑ i : Fin k, u i ^ 3 := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne u
    have hle : ∀ i : Fin k, u i ≤ u i₀ := fun i ↦
      (Finset.le_sup' u (Finset.mem_univ i)).trans_eq hi₀
    have hS_le : S ≤ (k : ℝ) * u i₀ := by
      calc S ≤ ∑ _i : Fin k, u i₀ := Finset.sum_le_sum fun i _ ↦ hle i
        _ = (k : ℝ) * u i₀ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hi0_cube : u i₀ ^ 3 ≤ ∑ i : Fin k, u i ^ 3 :=
      Finset.single_le_sum (fun i _ ↦ pow_nonneg (hu i) 3) (Finset.mem_univ i₀)
    calc S ^ 3 ≤ ((k : ℝ) * u i₀) ^ 3 := pow_le_pow_left₀ hS_nn hS_le 3
      _ = (k : ℝ) ^ 3 * u i₀ ^ 3 := by ring
      _ ≤ (k : ℝ) ^ 3 * ∑ i : Fin k, u i ^ 3 := by gcongr
  have hpair_le (a b : Fin k) (hab : a ≠ b) : u a ^ 4 * u b ≤ S_off := by
    have hsub : u a ^ 4 * u b ≤ ∑ c ∈ Finset.univ.erase a, u a ^ 4 * u c :=
      Finset.single_le_sum (fun c _ ↦ mul_nonneg (pow_nonneg (hu a) 4) (hu c))
        (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
    exact hsub.trans (Finset.single_le_sum (fun c _ ↦
      Finset.sum_nonneg fun d _ ↦ mul_nonneg (pow_nonneg (hu c) 4) (hu d))
      (Finset.mem_univ a))
  have htriple (i j l : Fin k) (hjl : j ≠ l) : u i ^ 3 * u j * u l ≤ 4 * S_off := by
    by_cases hil : i = l
    · subst hil
      calc u i ^ 3 * u j * u i = u i ^ 4 * u j := by ring
        _ ≤ S_off := hpair_le i j hjl.symm
        _ ≤ 4 * S_off := by linarith
    · by_cases hij : i = j
      · subst hij
        calc u i ^ 3 * u i * u l = u i ^ 4 * u l := by ring
          _ ≤ S_off := hpair_le i l hjl
          _ ≤ 4 * S_off := by linarith
      · have hxy {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 3 * y ^ 2 ≤ x ^ 4 * y + y ^ 4 * x := by
          rcases le_total x y with hle | hge
          · have h1 : x ^ 3 * y ^ 2 ≤ y ^ 4 * x := by
              calc x ^ 3 * y ^ 2 = x * x ^ 2 * y ^ 2 := by ring
                _ ≤ x * y ^ 2 * y ^ 2 := by gcongr
                _ = y ^ 4 * x := by ring
            linarith [mul_nonneg (pow_nonneg hx 4) hy]
          · have h1 : x ^ 3 * y ^ 2 ≤ x ^ 4 * y := by
              calc x ^ 3 * y ^ 2 = x ^ 3 * y * y := by ring
                _ ≤ x ^ 3 * y * x := by gcongr
                _ = x ^ 4 * y := by ring
            linarith [mul_nonneg (pow_nonneg hy 4) hx]
        have hjl_sq : u j * u l ≤ u j ^ 2 + u l ^ 2 := by
          nlinarith [sq_nonneg (u j - u l)]
        calc u i ^ 3 * u j * u l = u i ^ 3 * (u j * u l) := by ring
          _ ≤ u i ^ 3 * (u j ^ 2 + u l ^ 2) := by gcongr; exact pow_nonneg (hu i) 3
          _ = u i ^ 3 * u j ^ 2 + u i ^ 3 * u l ^ 2 := by ring
          _ ≤ (u i ^ 4 * u j + u j ^ 4 * u i) + (u i ^ 4 * u l + u l ^ 4 * u i) :=
              add_le_add (hxy (hu i) (hu j)) (hxy (hu i) (hu l))
          _ ≤ (S_off + S_off) + (S_off + S_off) := by
              gcongr
              · exact hpair_le i j hij
              · exact hpair_le j i (Ne.symm hij)
              · exact hpair_le i l hil
              · exact hpair_le l i (Ne.symm hil)
          _ = 4 * S_off := by ring
  have hterm (l : Fin k) : (S ^ 4 - u l ^ 4) * u l ≤ 16 * (k : ℝ) ^ 5 * S_off := by
    have hul_le : u l ≤ S :=
      Finset.single_le_sum (fun i _ ↦ hu i) (Finset.mem_univ l)
    have hS_sub : S - u l = ∑ j ∈ Finset.univ.erase l, u j := by
      have hadd := Finset.add_sum_erase Finset.univ u (Finset.mem_univ l)
      linarith
    have hpoly : S ^ 4 - u l ^ 4 = (S - u l) * (S ^ 3 + S ^ 2 * u l + S * u l ^ 2 + u l ^ 3) := by
      ring
    have hcub : S ^ 3 + S ^ 2 * u l + S * u l ^ 2 + u l ^ 3 ≤ 4 * S ^ 3 := by
      have h1 : S ^ 2 * u l ≤ S ^ 3 := by
        calc S ^ 2 * u l ≤ S ^ 2 * S := mul_le_mul_of_nonneg_left hul_le (sq_nonneg S)
          _ = S ^ 3 := by ring
      have h2 : S * u l ^ 2 ≤ S ^ 3 := by
        calc S * u l ^ 2 ≤ S * S ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu l) hul_le 2) hS_nn
          _ = S ^ 3 := by ring
      have h3 : u l ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (hu l) hul_le 3
      linarith
    have hdiff_nn : 0 ≤ S - u l := by linarith
    have h_alg : (S - u l) * (4 * ((k : ℝ) ^ 3 * ∑ i : Fin k, u i ^ 3)) * u l =
        4 * (k : ℝ) ^ 3 * (∑ j ∈ Finset.univ.erase l, ∑ i : Fin k, u i ^ 3 * u j * u l) := by
      rw [hS_sub]
      calc (∑ j ∈ Finset.univ.erase l, u j) * (4 * ((k : ℝ) ^ 3 * ∑ i : Fin k, u i ^ 3)) * u l
          = 4 * (k : ℝ) ^ 3 *
              ((∑ j ∈ Finset.univ.erase l, u j) * (∑ i : Fin k, u i ^ 3) * u l) := by ring
        _ = 4 * (k : ℝ) ^ 3 *
              (∑ j ∈ Finset.univ.erase l, ∑ i : Fin k, u i ^ 3 * u j * u l) := by
            congr 1
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcard : ((Finset.univ.erase l).card : ℝ) ≤ (k : ℝ) := by
      have h1 := Finset.card_erase_le (s := (Finset.univ : Finset (Fin k))) (a := l)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact_mod_cast h1
    calc (S ^ 4 - u l ^ 4) * u l
        = (S - u l) * (S ^ 3 + S ^ 2 * u l + S * u l ^ 2 + u l ^ 3) * u l := by rw [hpoly]
      _ ≤ (S - u l) * (4 * S ^ 3) * u l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcub hdiff_nn) (hu l)
      _ ≤ (S - u l) * (4 * ((k : ℝ) ^ 3 * ∑ i : Fin k, u i ^ 3)) * u l :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_cube (by norm_num)) hdiff_nn)
            (hu l)
      _ = 4 * (k : ℝ) ^ 3 *
            (∑ j ∈ Finset.univ.erase l, ∑ i : Fin k, u i ^ 3 * u j * u l) := h_alg
      _ ≤ 4 * (k : ℝ) ^ 3 * (∑ _j ∈ Finset.univ.erase l, ∑ _i : Fin k, (4 * S_off)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
            Finset.sum_le_sum fun i _ ↦ htriple i j l (Finset.ne_of_mem_erase hj)) (by positivity)
      _ = 4 * (k : ℝ) ^ 3 * (((Finset.univ.erase l).card : ℝ) * ((k : ℝ) * (4 * S_off))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 4 * (k : ℝ) ^ 3 * ((k : ℝ) * ((k : ℝ) * (4 * S_off))) := by
          gcongr
      _ = 16 * (k : ℝ) ^ 5 * S_off := by ring
  rw [hrew]
  calc |∑ l : Fin k, (S ^ 4 - u l ^ 4) * z l|
      ≤ ∑ l : Fin k, |(S ^ 4 - u l ^ 4) * z l| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin k, (S ^ 4 - u l ^ 4) * |z l| := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hul_le : u l ≤ S := Finset.single_le_sum (fun i _ ↦ hu i) (Finset.mem_univ l)
        have hnn : 0 ≤ S ^ 4 - u l ^ 4 := sub_nonneg.mpr (pow_le_pow_left₀ (hu l) hul_le 4)
        rw [abs_mul, abs_of_nonneg hnn]
    _ ≤ ∑ l : Fin k, (S ^ 4 - u l ^ 4) * u l := by
        gcongr with l _
        · have hul_le : u l ≤ S := Finset.single_le_sum (fun i _ ↦ hu i) (Finset.mem_univ l)
          exact sub_nonneg.mpr (pow_le_pow_left₀ (hu l) hul_le 4)
        · exact hz l
    _ ≤ ∑ _l : Fin k, (16 * (k : ℝ) ^ 5 * S_off) := Finset.sum_le_sum fun l _ ↦ hterm l
    _ = 16 * (k : ℝ) ^ 6 * S_off := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma integrable_Utj_pow_four_mul_Utj_mul_embVal {k : ℕ} {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (a b : Fin k) (ψ : DotH1) :
    Integrable (fun x ↦ Utj k t β a x ^ 4 * Utj k t β b x * |embVal ψ x|) volume := by
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have h5 : MemLp (fun x ↦ Utj k t β a x ^ 4 * Utj k t β b x)
      (Sobolev.sobolevDualExp 3) volume := by
    have hm := memLp_dual_of_five_memLp_six
      ((memLp_bubble htd (xi k t β a)).ae_eq (ae_of_all _ fun _ ↦ rfl))
      ((memLp_bubble htd (xi k t β a)).ae_eq (ae_of_all _ fun _ ↦ rfl))
      ((memLp_bubble htd (xi k t β a)).ae_eq (ae_of_all _ fun _ ↦ rfl))
      ((memLp_bubble htd (xi k t β a)).ae_eq (ae_of_all _ fun _ ↦ rfl))
      ((memLp_bubble htd (xi k t β b)).ae_eq (ae_of_all _ fun _ ↦ rfl))
    exact hm.ae_eq (ae_of_all _ fun _ ↦ by dsimp only; rw [Utj_def, Utj_def]; ring)
  have habs : Integrable (fun x ↦ |Utj k t β a x ^ 4 * Utj k t β b x * embVal ψ x|) volume :=
    (integrable_mul_embVal h5 ψ).abs
  refine habs.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (Utj_nonneg ht.le hβ a x) 4)
    (Utj_nonneg ht.le hβ b x))]

private lemma integral_Utj_pair_embVal_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Icc a b →
      ∀ i j : Fin k, i ≠ j → ∀ ψ : DotH1,
        ∫ x : EuclideanSpace ℝ (Fin 3), Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x| ≤
          C * Real.sqrt (deltaBeta β) * ‖ψ‖ := by
  obtain ⟨Cp, hCp, hp_le⟩ := integral_Utj_pair_le k hk (p := 24 / 5)
    (by norm_num) (by norm_num) ha hab
  have hS_pos : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)
  refine ⟨Cp ^ (5 / 6 : ℝ) * TauCeti.sharpSobolevConst 3 2, by positivity,
    fun {β} hβ {t} ht i j hij ψ ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  have hint : Integrable (fun x ↦ Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x|) volume :=
    integrable_Utj_pow_four_mul_Utj_mul_embVal ht0 hβ i j ψ
  have hnn : ∀ x, 0 ≤ Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x| := fun x ↦
    mul_nonneg (mul_nonneg (pow_nonneg (Utj_nonneg ht0.le hβ i x) 4)
      (Utj_nonneg ht0.le hβ j x)) (abs_nonneg _)
  have hf_meas : AEMeasurable (fun x ↦ Utj k t β i x ^ 4 * Utj k t β j x) (volume.restrict univ) :=
    (((measurable_Utj k t β i).pow_const 4).mul (measurable_Utj k t β j)).aemeasurable
  have hg_meas : AEMeasurable (fun x ↦ |embVal ψ x|) (volume.restrict univ) :=
    (continuous_abs.measurable.comp_aemeasurable
      (aestronglyMeasurable_embVal ψ).aemeasurable).restrict
  have hhol := lintegral_ofReal_mul_le_five_sixths_one_sixth (s := univ)
    hf_meas hg_meas (fun x ↦ mul_nonneg (pow_nonneg (Utj_nonneg ht0.le hβ i x) 4)
      (Utj_nonneg ht0.le hβ j x)) (fun _ ↦ abs_nonneg _)
  simp only [Measure.restrict_univ] at hhol
  have h65_pt (x : EuclideanSpace ℝ (Fin 3)) :
      (Utj k t β i x ^ 4 * Utj k t β j x) ^ (6 / 5 : ℝ) =
        Utj k t β i x ^ (24 / 5 : ℝ) * Utj k t β j x ^ (6 - 24 / 5 : ℝ) := by
    have hi0 := Utj_nonneg ht0.le hβ i x
    have hj0 := Utj_nonneg ht0.le hβ j x
    rw [Real.mul_rpow (pow_nonneg hi0 4) hj0, ← Real.rpow_natCast (Utj k t β i x) 4,
      ← Real.rpow_mul hi0]
    congr 2 <;> norm_num
  have h_pair_nn : 0 ≤ ∫ x, Utj k t β i x ^ (24 / 5 : ℝ) * Utj k t β j x ^ (6 - 24 / 5 : ℝ) :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (Utj_nonneg ht0.le hβ i x) _)
      (Real.rpow_nonneg (Utj_nonneg ht0.le hβ j x) _)
  have h_pair_int : Integrable
      (fun x ↦ (Utj k t β i x ^ 4 * Utj k t β j x) ^ (6 / 5 : ℝ)) volume := by
    have h5 : MemLp (fun x ↦ Utj k t β i x ^ 4 * Utj k t β j x)
        (ENNReal.ofReal (6 / 5 : ℝ)) volume := by
      have htd := mul_pos ht0 hδ
      have hmem := memLp_dual_of_five_memLp_six
        ((memLp_bubble htd (xi k t β i)).ae_eq (ae_of_all _ fun _ ↦ rfl))
        ((memLp_bubble htd (xi k t β i)).ae_eq (ae_of_all _ fun _ ↦ rfl))
        ((memLp_bubble htd (xi k t β i)).ae_eq (ae_of_all _ fun _ ↦ rfl))
        ((memLp_bubble htd (xi k t β i)).ae_eq (ae_of_all _ fun _ ↦ rfl))
        ((memLp_bubble htd (xi k t β j)).ae_eq (ae_of_all _ fun _ ↦ rfl))
      rw [Sobolev.sobolevDualExp_three] at hmem
      exact hmem.ae_eq (ae_of_all _ fun _ ↦ by dsimp only; rw [Utj_def, Utj_def]; ring)
    have hr := h5.integrable_norm_rpow (by norm_num) (by norm_num)
    rw [ENNReal.toReal_ofReal (by norm_num)] at hr
    refine hr.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Utj_nonneg ht0.le hβ i x) 4)
      (Utj_nonneg ht0.le hβ j x))]
  have hf2_eq : f2 (deltaBeta β) k (24 / 5 : ℝ) 0 = deltaBeta β ^ (3 / 5 : ℝ) := by
    rw [f2_def, ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num)]
    congr 1; norm_num
  have h_f_bd : (∫⁻ x, ENNReal.ofReal ((Utj k t β i x ^ 4 * Utj k t β j x) ^ (6 / 5 : ℝ))) ^
      (5 / 6 : ℝ) ≤ ENNReal.ofReal (Cp ^ (5 / 6 : ℝ) * Real.sqrt (deltaBeta β)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h_pair_int
      (ae_of_all _ fun x ↦ Real.rpow_nonneg
        (mul_nonneg (pow_nonneg (Utj_nonneg ht0.le hβ i x) 4) (Utj_nonneg ht0.le hβ j x)) _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg
        (mul_nonneg (pow_nonneg (Utj_nonneg ht0.le hβ i x) 4) (Utj_nonneg ht0.le hβ j x)) _)
        (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h_eq : ∫ x, (Utj k t β i x ^ 4 * Utj k t β j x) ^ (6 / 5 : ℝ) =
        ∫ x, Utj k t β i x ^ (24 / 5 : ℝ) * Utj k t β j x ^ (6 - 24 / 5 : ℝ) :=
      integral_congr_ae (ae_of_all _ h65_pt)
    rw [h_eq]
    have hp1 : ∫ x, Utj k t β i x ^ (24 / 5 : ℝ) * Utj k t β j x ^ (6 - 24 / 5 : ℝ) ≤
        Cp * deltaBeta β ^ (3 / 5 : ℝ) := by
      simpa only [hf2_eq] using hp_le hβ ht i j hij
    have hp2 := Real.rpow_le_rpow h_pair_nn hp1 (by norm_num : (0 : ℝ) ≤ 5 / 6)
    refine hp2.trans_eq ?_
    rw [Real.mul_rpow hCp.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le,
      show (3 / 5 : ℝ) * (5 / 6 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have h_g_bd : (∫⁻ x, ENNReal.ofReal (|embVal ψ x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ) ≤
      ENNReal.ofReal (TauCeti.sharpSobolevConst 3 2 * ‖ψ‖) := by
    have hψ_nn : 0 ≤ ∫ x, |embVal ψ x| ^ (6 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_embVal_rpow_six ψ)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg hψ_nn (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 := integral_abs_embVal_pow_six_le ψ
    have h1 := Real.rpow_le_rpow hψ_nn h6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    refine h1.trans_eq ?_
    rw [← Real.rpow_mul (mul_nonneg hS_pos.le (norm_nonneg ψ)),
      show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
  have h_rhs_nn : 0 ≤
      Cp ^ (5 / 6 : ℝ) * TauCeti.sharpSobolevConst 3 2 * Real.sqrt (deltaBeta β) * ‖ψ‖ := by
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff h_rhs_nn,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  calc ∫⁻ x, ENNReal.ofReal (Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x|)
      ≤ (∫⁻ x, ENNReal.ofReal ((Utj k t β i x ^ 4 * Utj k t β j x) ^ (6 / 5 : ℝ))) ^ (5 / 6 : ℝ) *
          (∫⁻ x, ENNReal.ofReal (|embVal ψ x| ^ (6 : ℝ))) ^ (1 / 6 : ℝ) := hhol
    _ ≤ ENNReal.ofReal (Cp ^ (5 / 6 : ℝ) * Real.sqrt (deltaBeta β)) *
          ENNReal.ofReal (TauCeti.sharpSobolevConst 3 2 * ‖ψ‖) := mul_le_mul' h_f_bd h_g_bd
    _ = ENNReal.ofReal (Cp ^ (5 / 6 : ℝ) * Real.sqrt (deltaBeta β) *
          (TauCeti.sharpSobolevConst 3 2 * ‖ψ‖)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (Cp ^ (5 / 6 : ℝ) * TauCeti.sharpSobolevConst 3 2 *
          Real.sqrt (deltaBeta β) * ‖ψ‖) := by congr 1; ring

private lemma step2_diff_integral_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → ∀ {t : ℝ}, t ∈ Icc a b → ∀ ψ : DotH1,
      5 * |∫ x : EuclideanSpace ℝ (Fin 3),
          ((∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) - V k t β x ^ 4 * Zkt k t β x) *
            embVal ψ x| ≤
        C * Real.sqrt (deltaBeta β) * ‖ψ‖ := by
  obtain ⟨Cp, hCp, hpair⟩ := integral_Utj_pair_embVal_le k hk ha hab
  refine ⟨5 * (16 * (k : ℝ) ^ 8) * Cp + 1, by positivity, fun {β} hβ {t} ht ψ ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have htd := mul_pos ht0 (deltaBeta_pos hβ)
  have hint_in (i : Fin k) : Integrable
      (fun x ↦ ∑ j ∈ Finset.univ.erase i,
        Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x|) volume :=
    integrable_sum_finset _ _ fun j _ ↦ integrable_Utj_pow_four_mul_Utj_mul_embVal ht0 hβ i j ψ
  have hint_sum : Integrable
      (fun x ↦ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x|) volume :=
    integrable_sum_finset _ _ fun i _ ↦ hint_in i
  have hpt (x : EuclideanSpace ℝ (Fin 3)) :
      |((∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) - V k t β x ^ 4 * Zkt k t β x) *
          embVal ψ x| ≤
        (16 * (k : ℝ) ^ 6) *
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
            Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x| := by
    rw [abs_mul, abs_sub_comm, V_def, Zkt_def]
    have hpw := pointwise_V4Z_sub_sum_le k (fun j ↦ Utj k t β j x) (fun j ↦ Z0tj k t β j x)
      (fun j ↦ Utj_nonneg ht0.le hβ j x) (fun j ↦ by
        rw [Z0tj_def, Utj_def]; exact abs_Z0Bubble_le_bubble htd.le _ x)
    calc |(∑ j, Utj k t β j x) ^ 4 * (∑ j, Z0tj k t β j x) -
            ∑ j, Utj k t β j x ^ 4 * Z0tj k t β j x| * |embVal ψ x|
        ≤ (16 * (k : ℝ) ^ 6 *
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, Utj k t β i x ^ 4 * Utj k t β j x) *
            |embVal ψ x| := mul_le_mul_of_nonneg_right hpw (abs_nonneg _)
      _ = (16 * (k : ℝ) ^ 6) *
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x| := by
          rw [mul_assoc, Finset.sum_mul]
          refine congrArg ((16 * (k : ℝ) ^ 6) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [Finset.sum_mul]
  have habs_int := abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (hint_sum.const_mul (16 * (k : ℝ) ^ 6)) (ae_of_all _ hpt))
  rw [integral_const_mul, integral_sum_finset _ _ fun i _ ↦ hint_in i] at habs_int
  have hsum_eq : ∑ i : Fin k, ∫ x, ∑ j ∈ Finset.univ.erase i,
        Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x| =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        ∫ x, Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x| :=
    Finset.sum_congr rfl fun i _ ↦ integral_sum_finset _ _ fun j _ ↦
      integrable_Utj_pow_four_mul_Utj_mul_embVal ht0 hβ i j ψ
  rw [hsum_eq] at habs_int
  have hsum_bd : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      ∫ x, Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x| ≤
      (k : ℝ) ^ 2 * (Cp * Real.sqrt (deltaBeta β) * ‖ψ‖) := by
    calc ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          ∫ x, Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x|
        ≤ ∑ _i : Fin k, ∑ _j ∈ Finset.univ.erase _i, (Cp * Real.sqrt (deltaBeta β) * ‖ψ‖) := by
          gcongr with i _ j hj
          exact hpair hβ ht i j (Finset.ne_of_mem_erase hj).symm ψ
      _ ≤ ∑ _i : Fin k, (k : ℝ) * (Cp * Real.sqrt (deltaBeta β) * ‖ψ‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.erase i).card : ℝ) ≤ k := by
            have h1 := Finset.card_erase_le (s := (Finset.univ : Finset (Fin k))) (a := i)
            rw [Finset.card_univ, Fintype.card_fin] at h1
            exact_mod_cast h1
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (k : ℝ) ^ 2 * (Cp * Real.sqrt (deltaBeta β) * ‖ψ‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hfin : 5 * |∫ x, ((∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) -
      V k t β x ^ 4 * Zkt k t β x) * embVal ψ x| ≤
      5 * (16 * (k : ℝ) ^ 8) * Cp * Real.sqrt (deltaBeta β) * ‖ψ‖ := by
    calc 5 * |∫ x, ((∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) -
            V k t β x ^ 4 * Zkt k t β x) * embVal ψ x|
        ≤ 5 * (16 * (k : ℝ) ^ 6 *
            ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
              ∫ x, Utj k t β i x ^ 4 * Utj k t β j x * |embVal ψ x|) := by gcongr
      _ ≤ 5 * (16 * (k : ℝ) ^ 6 * ((k : ℝ) ^ 2 * (Cp * Real.sqrt (deltaBeta β) * ‖ψ‖))) := by
          gcongr
      _ = _ := by ring
  have hnn_rhs : 0 ≤ Real.sqrt (deltaBeta β) * ‖ψ‖ := by positivity
  linarith

private lemma step2_multiplier_eq {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) (ψ : KktPerp k t β) {c : ℝ}
    (hc : L2StarDotH1 k t β (ψ : DotH1) - (L2PerpStar k hk ht hβ htδ ψ : DotH1) =
      c • (Xk k).starProjection (ZktD1p0 k t β)) :
    c * ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ^ 2 =
      5 * ∫ x : EuclideanSpace ℝ (Fin 3),
        ((∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) - V k t β x ^ 4 * Zkt k t β x) *
          embVal (ψ : DotH1) x := by
  have htd_pos : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hψ_mem := mem_KktPerp_iff.mp ψ.prop
  have hg_mem := mem_KktPerp_iff.mp (L2PerpStar k hk ht hβ htδ ψ).prop
  have hP_proj : ⟪(Xk k).starProjection (ZktD1p0 k t β), ZktD1p0 k t β⟫_ℝ =
      ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ^ 2 := by
    have horth := Submodule.starProjection_inner_eq_zero (ZktD1p0 k t β)
      ((Xk k).starProjection (ZktD1p0 k t β)) (Submodule.starProjection_apply_mem (Xk k) _)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at horth
    linarith
  have h_inner_c : ⟪L2StarDotH1 k t β (ψ : DotH1), ZktD1p0 k t β⟫_ℝ =
      c * ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ^ 2 := by
    have h1 : L2StarDotH1 k t β (ψ : DotH1) =
        (L2PerpStar k hk ht hβ htδ ψ : DotH1) + c • (Xk k).starProjection (ZktD1p0 k t β) :=
      (eq_add_of_sub_eq hc).trans (add_comm _ _)
    rw [h1, inner_add_left, hg_mem.2, zero_add, real_inner_smul_left, hP_proj]
  have hL2 : ⟪L2StarDotH1 k t β (ψ : DotH1), ZktD1p0 k t β⟫_ℝ =
      (-5 : ℝ) * (∫ x, V k t β x ^ 4 * Zkt k t β x * embVal (ψ : DotH1) x) := by
    rw [inner_L2StarDotH1 ht hβ, hψ_mem.2, zero_sub, ← neg_mul]
    congr 1
    exact integral_congr_ae ((embVal_ZktD1p0_ae ht hβ).mono fun x hx ↦ by
      dsimp only; rw [hx]; ring)
  have hint_j (j : Fin k) : Integrable
      (fun x ↦ Utj k t β j x ^ 4 * Z0tj k t β j x * embVal (ψ : DotH1) x) volume := by
    have hm := memLp_dual_of_five_memLp_six
      ((memLp_bubble htd_pos (xi k t β j)).ae_eq (ae_of_all _ fun _ ↦ rfl))
      ((memLp_bubble htd_pos (xi k t β j)).ae_eq (ae_of_all _ fun _ ↦ rfl))
      ((memLp_bubble htd_pos (xi k t β j)).ae_eq (ae_of_all _ fun _ ↦ rfl))
      ((memLp_bubble htd_pos (xi k t β j)).ae_eq (ae_of_all _ fun _ ↦ rfl))
      ((memLp_Z0Bubble htd_pos (xi k t β j)).ae_eq (ae_of_all _ fun _ ↦ rfl))
    exact (integrable_mul_embVal hm (ψ : DotH1)).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [Utj_def, Z0tj_def]; ring)
  have hZ_sum : (0 : ℝ) = (5 : ℝ) * (∫ x,
      (∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) * embVal (ψ : DotH1) x) := by
    have hz0 : ⟪ZktD1p0 k t β, (ψ : DotH1)⟫_ℝ = 0 := by rw [real_inner_comm, hψ_mem.2]
    rw [← hz0, ZktD1p0_def, sum_inner]
    simp_rw [Z0tjD1p0_def, inner_Z0BubbleD1p0 htd_pos, ← Utj_def, ← Z0tj_def]
    rw [← Finset.mul_sum, ← integral_sum_finset _ _ fun j _ ↦ hint_j j]
    refine congrArg ((5 : ℝ) * ·) (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    dsimp only; rw [Finset.sum_mul]
  have hV_int : Integrable (fun x ↦ V k t β x ^ 4 * Zkt k t β x * embVal (ψ : DotH1) x) volume := by
    have hm := memLp_dual_of_five_memLp_six (memLp_V (k := k) ht hβ) (memLp_V (k := k) ht hβ)
      (memLp_V (k := k) ht hβ) (memLp_V (k := k) ht hβ) (memLp_Zkt (k := k) ht hβ)
    exact (integrable_mul_embVal hm (ψ : DotH1)).congr (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hsum_int : Integrable
      (fun x ↦ (∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) * embVal (ψ : DotH1) x)
      volume :=
    (integrable_sum_finset _ _ fun j _ ↦ hint_j j).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [Finset.sum_mul])
  have hsub_eq := integral_sub hsum_int hV_int
  rw [← h_inner_c, hL2]
  calc (-5 : ℝ) * (∫ x, V k t β x ^ 4 * Zkt k t β x * embVal (ψ : DotH1) x)
      = 0 - 5 * (∫ x, V k t β x ^ 4 * Zkt k t β x * embVal (ψ : DotH1) x) := by ring
    _ = 5 * (∫ x, (∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) * embVal (ψ : DotH1) x) -
          5 * (∫ x, V k t β x ^ 4 * Zkt k t β x * embVal (ψ : DotH1) x) := by
        rw [← hZ_sum]
    _ = 5 * ((∫ x, (∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) * embVal (ψ : DotH1) x) -
          (∫ x, V k t β x ^ 4 * Zkt k t β x * embVal (ψ : DotH1) x)) := by ring
    _ = 5 * (∫ x, ((∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) -
          V k t β x ^ 4 * Zkt k t β x) * embVal (ψ : DotH1) x) := by
        rw [← hsub_eq]
        exact congrArg ((5 : ℝ) * ·) (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring))

private lemma norm_starProjection_le_self (S : Submodule ℝ DotH1) [S.HasOrthogonalProjection]
    (z : DotH1) : ‖S.starProjection z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have horth := Submodule.starProjection_inner_eq_zero z (S.starProjection z)
    (Submodule.starProjection_apply_mem S z)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at horth
  have hsub := norm_sub_sq_real z (S.starProjection z)
  rw [real_inner_comm] at hsub
  linarith [sq_nonneg ‖z - S.starProjection z‖]

private lemma norm_ZktD1p0_le_of_bound {k : ℕ} {t β C_z M_z : ℝ}
    (hCz : 0 < C_z) (hδ1 : deltaBeta β ≤ 1)
    (hZ_sub : |‖ZktD1p0 k t β‖ ^ 2 - (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64)| ≤
      C_z * deltaBeta β)
    (hMz : M_z = Real.sqrt ((k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64) + C_z)) :
    ‖ZktD1p0 k t β‖ ≤ M_z := by
  have h1 := (abs_le.mp hZ_sub).2
  have h2 : ‖ZktD1p0 k t β‖ ^ 2 ≤ (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64) + C_z := by
    linarith [mul_le_of_le_one_right hCz.le hδ1]
  rw [hMz]
  exact Real.le_sqrt_of_sq_le h2

private lemma step2_norm_combine {L2ψ g P : DotH1} {c C_d M_proj M_z sδ nψ : ℝ}
    (_hC_d : 0 < C_d) (hM_proj : 0 < M_proj) (_hM_z : 0 < M_z)
    (hsδ : 0 ≤ sδ) (hnψ : 0 ≤ nψ)
    (hsplit : L2ψ - g = c • P)
    (hP_ge : M_proj ≤ ‖P‖ ^ 2)
    (hc_eq : |c * ‖P‖ ^ 2| ≤ C_d * sδ * nψ)
    (hP_le : ‖P‖ ≤ M_z) :
    ‖L2ψ‖ ≤ ‖g‖ + ((C_d / M_proj) * M_z + 1) * sδ * nψ := by
  have hc_abs : |c| * M_proj ≤ C_d * sδ * nψ := by
    calc |c| * M_proj ≤ |c| * ‖P‖ ^ 2 := mul_le_mul_of_nonneg_left hP_ge (abs_nonneg c)
      _ = |c * ‖P‖ ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖P‖)]
      _ ≤ C_d * sδ * nψ := hc_eq
  have hc_le : |c| ≤ (C_d / M_proj) * sδ * nψ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hM_proj]
    exact hc_abs
  have hcP_le : ‖c • P‖ ≤ ((C_d / M_proj) * M_z + 1) * sδ * nψ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |c| * ‖P‖ ≤ ((C_d / M_proj) * sδ * nψ) * M_z :=
          mul_le_mul hc_le hP_le (norm_nonneg _) (by positivity)
      _ = (C_d / M_proj) * M_z * sδ * nψ := by ring
      _ ≤ ((C_d / M_proj) * M_z + 1) * sδ * nψ := by nlinarith
  have hadd : L2ψ = g + c • P := (eq_add_of_sub_eq hsplit).trans (add_comm _ _)
  calc ‖L2ψ‖ = ‖g + c • P‖ := congrArg norm hadd
    _ ≤ ‖g‖ + ‖c • P‖ := norm_add_le g (c • P)
    _ ≤ ‖g‖ + ((C_d / M_proj) * M_z + 1) * sδ * nψ := add_le_add le_rfl hcP_le

private lemma step2_pointwise {k : ℕ} (hk : 2 ≤ k) {a b C_d M_proj M_z β t : ℝ}
    (_ht : t ∈ Icc a b) (htpos : 0 < t) (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1)
    (hCd : 0 < C_d) (hM_proj : 0 < M_proj) (hMz : 0 < M_z)
    (hP_ge : M_proj ≤ ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ^ 2)
    (hP_le : ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ≤ M_z)
    (hdiff : ∀ ψ : DotH1, 5 * |∫ x : EuclideanSpace ℝ (Fin 3),
        ((∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) - V k t β x ^ 4 * Zkt k t β x) *
          embVal ψ x| ≤ C_d * Real.sqrt (deltaBeta β) * ‖ψ‖)
    (ψ : KktPerp k t β) :
    ‖L2StarDotH1 k t β (ψ : DotH1)‖ ≤
      ‖L2PerpStar k hk htpos hβ htδ ψ‖ +
        ((C_d / M_proj) * M_z + 1) * Real.sqrt (deltaBeta β) * ‖ψ‖ := by
  obtain ⟨c, hc⟩ := exists_L2PerpStar_diff_eq_smul hk htpos hβ htδ ψ
  have hc_eq := step2_multiplier_eq hk htpos hβ htδ ψ hc
  have hc_bd : |c * ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ^ 2| ≤
      C_d * Real.sqrt (deltaBeta β) * ‖ψ‖ := by
    rw [hc_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), ← Submodule.norm_coe ψ]
    exact hdiff (ψ : DotH1)
  have hmain := step2_norm_combine hCd hM_proj hMz (Real.sqrt_nonneg _) (norm_nonneg ψ)
    hc hP_ge hc_bd hP_le
  rwa [Submodule.norm_coe] at hmain

private lemma step2_constants (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C_d > 0, ∃ M_proj > 0, ∃ M_z > 0,
      ∀ {β : ℝ}, β ≤ βstar → ∀ {t : ℝ}, t ∈ Icc a b →
        (0 < t) → (β < -Real.sqrt 2) → (t * deltaBeta β ≤ 1) →
        M_proj ≤ ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ^ 2 ∧
        ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ≤ M_z ∧
        ∀ ψ : DotH1, 5 * |∫ x : EuclideanSpace ℝ (Fin 3),
            ((∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) - V k t β x ^ 4 * Zkt k t β x) *
              embVal ψ x| ≤ C_d * Real.sqrt (deltaBeta β) * ‖ψ‖ := by
  have hb : 0 < b := ha.trans hab
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨β_proj, hβ_proj, hproj_ge⟩ := norm_sq_starProjection_Xk_ZktD1p0_ge hk ha hab.le
  obtain ⟨C_z, hCz, hZ_sub⟩ := norm_sq_ZktD1p0_sub_le hk ha hab.le
  obtain ⟨C_d, hCd, hdiff⟩ := step2_diff_integral_le k hk ha hab
  obtain ⟨M_proj, hM_proj, hM_proj_eq⟩ :
      ∃ M > 0, M = (k : ℝ) * 15 * Real.sqrt 3 * Real.pi ^ 2 / 128 := ⟨_, by positivity, rfl⟩
  obtain ⟨M_z, hMz, hMz_eq⟩ :
      ∃ M > 0, M = Real.sqrt ((k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64) + C_z) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨ε₀, hε₀, hε₀_eq⟩ : ∃ e > 0, e = min (1 / (2 * b)) (Real.exp (-2)) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨B_δ, hB_δ⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) ε₀ hε₀)
  refine ⟨min β_proj B_δ, lt_of_le_of_lt (min_le_left _ _) hβ_proj,
    C_d, hCd, M_proj, hM_proj, M_z, hMz, fun {β} hβ_le {t} ht _htpos hβ _htδ ↦ ?_⟩
  have hδ_pos := deltaBeta_pos hβ
  have hδ_lt : deltaBeta β < ε₀ := by
    have := hB_δ β (hβ_le.trans (min_le_right _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at this
  have hbδ : b * deltaBeta β ≤ 1 / 2 := by
    have hlt1 : deltaBeta β ≤ 1 / (2 * b) := hδ_lt.le.trans (hε₀_eq ▸ min_le_left _ _)
    calc b * deltaBeta β ≤ b * (1 / (2 * b)) := mul_le_mul_of_nonneg_left hlt1 hb.le
      _ = 1 / 2 := by field_simp [hb.ne']
  have hδ1 : deltaBeta β ≤ 1 :=
    (hδ_lt.le.trans (hε₀_eq ▸ min_le_right _ _)).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hP_ge : M_proj ≤ ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ^ 2 := by
    rw [hM_proj_eq]
    exact hproj_ge (hβ_le.trans (min_le_left _ _)) t ht
  have hP_le : ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ≤ M_z :=
    (norm_starProjection_le_self (Xk k) (ZktD1p0 k t β)).trans
      (norm_ZktD1p0_le_of_bound hCz hδ1 (hZ_sub hβ hbδ t ht) hMz_eq)
  exact ⟨hP_ge, hP_le, hdiff hβ ht⟩

private lemma step2_pointwise_of_witness {k : ℕ} (hk : 2 ≤ k) {a b βstar C C_d M_proj M_z : ℝ}
    (hCd : 0 < C_d) (hM_proj : 0 < M_proj) (hMz : 0 < M_z)
    (hC_eq : (C_d / M_proj) * M_z + 1 = C)
    (hconst : ∀ {β : ℝ}, β ≤ βstar → ∀ {t : ℝ}, t ∈ Icc a b →
      (0 < t) → (β < -Real.sqrt 2) → (t * deltaBeta β ≤ 1) →
      M_proj ≤ ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ^ 2 ∧
      ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ≤ M_z ∧
      ∀ ψ : DotH1, 5 * |∫ x : EuclideanSpace ℝ (Fin 3),
          ((∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) - V k t β x ^ 4 * Zkt k t β x) *
            embVal ψ x| ≤ C_d * Real.sqrt (deltaBeta β) * ‖ψ‖)
    {β : ℝ} (hβ_le : β ≤ βstar) {t : ℝ} (ht : t ∈ Icc a b)
    (htpos : 0 < t) (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1)
    (ψ : KktPerp k t β) :
    ‖L2StarDotH1 k t β (ψ : DotH1)‖ ≤
      ‖L2PerpStar k hk htpos hβ htδ ψ‖ + C * Real.sqrt (deltaBeta β) * ‖ψ‖ := by
  have hc := hconst hβ_le ht htpos hβ htδ
  rw [← hC_eq]
  exact step2_pointwise hk ht htpos hβ htδ hCd hM_proj hMz hc.1 hc.2.1 hc.2.2 ψ

/-- Step 2 of Proposition `P.linear`: uniform multiplier estimate
`‖L₂* ψ‖ ≤ ‖L₂^{⊥,*} ψ‖ + C √δ_β ‖ψ‖` on `KktPerp k t β` for `t ∈ [a, b]` and `β ≤ βstar`. -/
theorem step2_L2StarDotH1_norm_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∀ {β : ℝ}, β ≤ βstar → ∀ {t : ℝ}, t ∈ Icc a b →
        (ht : 0 < t) → (hβ : β < -Real.sqrt 2) → (htδ : t * deltaBeta β ≤ 1) →
        ∀ ψ : KktPerp k t β,
          ‖L2StarDotH1 k t β (ψ : DotH1)‖ ≤
            ‖L2PerpStar k hk ht hβ htδ ψ‖ + C * Real.sqrt (deltaBeta β) * ‖ψ‖ := by
  have hex := step2_constants k hk ha hab
  let βstar := Classical.choose hex
  have h1 := Classical.choose_spec hex
  let C_d := Classical.choose h1.2
  have h2 := Classical.choose_spec h1.2
  have hCd : 0 < C_d := h2.1
  let M_proj := Classical.choose h2.2
  have h3 := Classical.choose_spec h2.2
  have hMp : 0 < M_proj := h3.1
  let M_z := Classical.choose h3.2
  have h4 := Classical.choose_spec h3.2
  have hMz : 0 < M_z := h4.1
  exact ⟨βstar, h1.1, (C_d / M_proj) * M_z + 1, by positivity,
    fun {β} hβ_le {t} ht htpos hβ htδ ψ ↦
      step2_pointwise_of_witness hk hCd hMp hMz rfl h4.2 hβ_le ht htpos hβ htδ ψ⟩

/-! ### 3. Rescaling Isometry and Step 3 Weak-Limit Helpers -/

private lemma ae_vol_of_top_lb {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (h : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))), P x) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), P x := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma embVal_translate_ae (c : EuclideanSpace ℝ (Fin 3)) (w : DotH1) :
    embVal (TauCeti.D1p0.translate volume 2 c w) =ᵐ[volume] fun x ↦ embVal w (x + c) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    ⟨TauCeti.one_le_of_inv_add_eq_inv inv_sobolevConjugate_three⟩
  rw [embVal_def, emb6_def,
    TauCeti.D1p0.sobolevEmbeddingL_translate ENNReal.ofReal_ne_top inv_sobolevConjugate_three,
    ← emb6_def]
  exact (ae_vol_of_top_lb (Measure.coeFn_translateLp c (emb6 w))).mono fun _ hx ↦ by
    simpa only [Function.comp_apply, ← embVal_apply] using hx

private lemma embVal_dilate_ae {d : ℝ} (hd : 0 < d) (w : DotH1) :
    embVal (TauCeti.D1p0.dilate volume 2 d hd w) =ᵐ[volume]
      fun x ↦ d ^ (-(1 / 2 : ℝ)) * embVal w (d⁻¹ • x) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    ⟨TauCeti.one_le_of_inv_add_eq_inv inv_sobolevConjugate_three⟩
  have hexp : -(↑(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) /
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)).toReal) = -(1 / 2 : ℝ) := by
    rw [finrank_euclideanSpace_fin, Sobolev.sobolevConjugate_three_two,
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [embVal_def, emb6_def,
    TauCeti.D1p0.sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top inv_sobolevConjugate_three hd,
    ← emb6_def]
  refine (ae_vol_of_top_lb (Measure.coeFn_dilateLp hd (emb6 w))).mono fun x hx ↦ ?_
  rw [hx, hexp]; beta_reduce; rw [smul_eq_mul, ← embVal_def]

/-- Rescaling linear isometry `ψ ↦ (y ↦ √d * ψ(ξ + d • y))` on `\dot{H}^1(ℝ³)`. -/
def rescaleD1p0 (d : ℝ) (hd : 0 < d) (ξ : EuclideanSpace ℝ (Fin 3)) : DotH1 ≃ₗᵢ[ℝ] DotH1 :=
  (TauCeti.D1p0.translate volume 2 ξ).trans (TauCeti.D1p0.dilate volume 2 d⁻¹ (inv_pos.mpr hd))

/-- Unfolding lemma for `rescaleD1p0`. -/
theorem rescaleD1p0_def (d : ℝ) (hd : 0 < d) (ξ : EuclideanSpace ℝ (Fin 3)) :
    rescaleD1p0 d hd ξ =
      (TauCeti.D1p0.translate volume 2 ξ).trans
        (TauCeti.D1p0.dilate volume 2 d⁻¹ (inv_pos.mpr hd)) := by
  rw [rescaleD1p0]

/-- `embVal (rescaleD1p0 d hd ξ ψ) =ᵐ fun y ↦ √d * embVal ψ (ξ + d • y)`. -/
theorem embVal_rescaleD1p0_ae {d : ℝ} (hd : 0 < d) (ξ : EuclideanSpace ℝ (Fin 3)) (ψ : DotH1) :
    embVal (rescaleD1p0 d hd ξ ψ) =ᵐ[volume]
      fun y ↦ Real.sqrt d * embVal ψ (ξ + d • y) := by
  filter_upwards [embVal_dilate_ae (inv_pos.mpr hd) (TauCeti.D1p0.translate volume 2 ξ ψ),
    (Measure.quasiMeasurePreserving_smul volume hd.ne').ae_eq_comp
      (embVal_translate_ae ξ ψ)] with y hy1 hy2
  simp only [Function.comp_apply, inv_inv] at hy1 hy2
  rw [rescaleD1p0_def, LinearIsometryEquiv.trans_apply, hy1, hy2,
    Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, neg_neg, ← Real.sqrt_eq_rpow, add_comm (d • y) ξ]

/-- `embVal ((rescaleD1p0 d hd ξ).symm w) =ᵐ fun x ↦ d ^ (-1/2) * embVal w (d⁻¹ • (x - ξ))`. -/
theorem embVal_rescaleD1p0_symm_ae {d : ℝ} (hd : 0 < d) (ξ : EuclideanSpace ℝ (Fin 3)) (w : DotH1) :
    embVal ((rescaleD1p0 d hd ξ).symm w) =ᵐ[volume]
      fun x ↦ d ^ (-(1 / 2 : ℝ)) * embVal w (d⁻¹ • (x - ξ)) := by
  let w' := (rescaleD1p0 d hd ξ).symm w
  have hqmp : QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin 3) ↦ d⁻¹ • (x - ξ))
      volume volume :=
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hd.ne')).comp
      (measurePreserving_sub_right volume ξ).quasiMeasurePreserving
  filter_upwards [hqmp.ae_eq_comp (embVal_rescaleD1p0_ae hd ξ w')] with x hx
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply, w'] at hx
  have hx' :
      embVal w (d⁻¹ • (x - ξ)) = Real.sqrt d * embVal ((rescaleD1p0 d hd ξ).symm w) x := by
    simpa only [smul_inv_smul₀ hd.ne', add_sub_cancel] using hx
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  rw [hx', ← mul_assoc, Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow,
    inv_mul_cancel₀ hsqrt_pos.ne', one_mul]

/-- `rescaleD1p0 d hd ξ (Z0BubbleD1p0 d ξ) = Z0_D1p0`. -/
theorem rescaleD1p0_Z0BubbleD1p0 {d : ℝ} (hd : 0 < d) (ξ : EuclideanSpace ℝ (Fin 3)) :
    rescaleD1p0 d hd ξ (Z0BubbleD1p0 d ξ) = Z0_D1p0 := by
  apply eq_of_embVal_ae_eq
  have hqmp : QuasiMeasurePreserving (fun y : EuclideanSpace ℝ (Fin 3) ↦ ξ + d • y)
      volume volume :=
    (measurePreserving_add_left volume ξ).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hd.ne')
  filter_upwards [embVal_rescaleD1p0_ae hd ξ (Z0BubbleD1p0 d ξ),
    hqmp.ae_eq_comp (embVal_Z0BubbleD1p0_ae hd ξ), embVal_Z0_D1p0_ae] with y hy1 hy2 hy3
  simp only [Function.comp_apply] at hy2
  rw [hy1, hy2, hy3, Z0Bubble_def, add_sub_cancel_left, inv_smul_smul₀ hd.ne',
    ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Orthogonal equivariance of `rescaleD1p0` when `T` fixes `ξ`. -/
theorem d1p0Comp_rescaleD1p0_fix {d : ℝ} (hd : 0 < d) {ξ : EuclideanSpace ℝ (Fin 3)}
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (hξ : T ξ = ξ) {u : DotH1}
    (hu : Sobolev.d1p0CompLinearIsometryEquiv T u = u) :
    Sobolev.d1p0CompLinearIsometryEquiv T (rescaleD1p0 d hd ξ u) = rescaleD1p0 d hd ξ u := by
  apply eq_of_embVal_ae_eq
  have h1 : embVal (Sobolev.d1p0CompLinearIsometryEquiv T (rescaleD1p0 d hd ξ u)) =ᵐ[volume]
      fun y ↦ embVal (rescaleD1p0 d hd ξ u) (T y) := by
    simpa only [embVal_def, emb6_def] using
      Sobolev.sobolevEmbeddingL_d1p0CompLinearIsometryEquiv_ae (n := 3) (by omega) T
        (rescaleD1p0 d hd ξ u)
  have hT_u : (fun z ↦ embVal u (T z)) =ᵐ[volume] embVal u := by
    have he :
        embVal (Sobolev.d1p0CompLinearIsometryEquiv T u) =ᵐ[volume] fun z ↦ embVal u (T z) := by
      simpa only [embVal_def, emb6_def] using
        Sobolev.sobolevEmbeddingL_d1p0CompLinearIsometryEquiv_ae (n := 3) (by omega) T u
    rw [hu] at he
    exact he.symm
  have hqmp : QuasiMeasurePreserving
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ξ + d • y) volume volume :=
    ((measurePreserving_add_left volume ξ).quasiMeasurePreserving).comp
      (Measure.quasiMeasurePreserving_smul volume hd.ne')
  filter_upwards [h1, T.measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (embVal_rescaleD1p0_ae hd ξ u), hqmp.ae_eq_comp hT_u, embVal_rescaleD1p0_ae hd ξ u]
    with y hy1 hy2 hy3 hy4
  simp only [Function.comp_apply] at hy2 hy3
  rw [hy1, hy2, hy4, ← T.map_smul d y, ← hξ, ← T.map_add, hy3, hξ]

/-- Weak linearized Yamabe equation for `Ztrans_D1p0`:
`⟪Ztrans_D1p0 i, v⟫ = 5 ∫ U⁴ Ztrans i embVal v`. -/
theorem inner_Ztrans_D1p0 (i : Fin 3) (v : DotH1) :
    ⟪Ztrans_D1p0 i, v⟫_ℝ =
      5 * ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * Ztrans i x * embVal v x := by
  have hmem : Ztrans_D1p0 i ∈ Submodule.span ℝ
      (Set.insert (Sobolev.talentiDilModeD1p0 3 (by omega))
        (Set.range (Sobolev.talentiTransModeD1p0 3 (by omega)))) := by
    rw [Ztrans_D1p0_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hker :=
    (Sobolev.isLinearizedTalentiKernel_iff_mem_span 3 (by omega) (Ztrans_D1p0 i)).mpr hmem
  rw [(isLinearizedTalentiKernel_iff_forall_inner_eq (Ztrans_D1p0 i)).mp hker v]
  refine congrArg (5 * ·) (integral_congr_ae ((embVal_Ztrans_D1p0_ae i).mono fun x hx ↦ ?_))
  dsimp only; rw [hx]

private lemma abs_integral_U4_mul_le (u v : DotH1) :
    |∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal u y * embVal v y| ≤
      Real.sqrt (∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal u y ^ 2) *
        Real.sqrt (∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal v y ^ 2) := by
  let A : ℝ := ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal u y ^ 2
  let B : ℝ := ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal v y ^ 2
  let C : ℝ := ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal u y * embVal v y
  have hA_nn : 0 ≤ A :=
    integral_nonneg fun y ↦ mul_nonneg (pow_nonneg (U_nonneg y) 4) (sq_nonneg _)
  have hB_nn : 0 ≤ B :=
    integral_nonneg fun y ↦ mul_nonneg (pow_nonneg (U_nonneg y) 4) (sq_nonneg _)
  have hu_int : Integrable (fun y ↦ U y ^ 4 * embVal u y ^ 2) volume :=
    integrable_U_pow_four_mul_sq u
  have hv_int : Integrable (fun y ↦ U y ^ 4 * embVal v y ^ 2) volume :=
    integrable_U_pow_four_mul_sq v
  have huv_int : Integrable (fun y ↦ U y ^ 4 * embVal u y * embVal v y) volume :=
    ((integrable_mul_embVal (memLp_five_U4_embVal u) v).const_mul (1 / 5 : ℝ)).congr
      (ae_of_all _ fun y ↦ by dsimp only; ring)
  have hquad (r : ℝ) : 0 ≤ r ^ 2 * A + 2 * r * C + B := by
    have hnn : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal (r • u + v) y ^ 2 :=
      integral_nonneg fun y ↦ mul_nonneg (pow_nonneg (U_nonneg y) 4) (sq_nonneg _)
    have heq : ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal (r • u + v) y ^ 2 =
        r ^ 2 * A + 2 * r * C + B := by
      have hcongr : ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal (r • u + v) y ^ 2 =
          ∫ y : EuclideanSpace ℝ (Fin 3),
            (r ^ 2 * (U y ^ 4 * embVal u y ^ 2) + 2 * r * (U y ^ 4 * embVal u y * embVal v y)) +
              (U y ^ 4 * embVal v y ^ 2) := by
        refine integral_congr_ae ?_
        filter_upwards [embVal_add_ae (r • u) v, embVal_smul_ae r u] with y hy1 hy2
        rw [hy1, hy2]
        ring
      rw [hcongr, integral_add ((hu_int.const_mul (r ^ 2)).fun_add (huv_int.const_mul (2 * r)))
        hv_int, integral_add (hu_int.const_mul (r ^ 2)) (huv_int.const_mul (2 * r)),
        integral_const_mul, integral_const_mul]
    linarith
  have hC_sq : C ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le hA_nn with hA0 | hApos
    · have hC0 : C = 0 := by
        by_contra hCne
        have hq := hquad (-(B + 1) / (2 * C))
        rw [← hA0, mul_zero, zero_add] at hq
        have hsimp : 2 * (-(B + 1) / (2 * C)) * C + B = -1 := by
          field_simp [hCne]; ring
        linarith
      rw [hC0, ← hA0]; simp
    · have hq := hquad (-C / A)
      have hsimp : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hApos.ne']; ring
      have hmul := mul_nonneg (hsimp ▸ hq) hApos.le
      rw [div_mul_cancel₀ _ hApos.ne'] at hmul
      linarith
  have hsq : |C| ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    exact hC_sq
  exact (sq_le_sq₀ (abs_nonneg C) (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))).mp hsq

/-- Weak convergence `w n ⇀ w₀` with bounded norms implies
`∫ U⁴ embVal (w n) embVal v → ∫ U⁴ embVal w₀ embVal v`. -/
theorem step3_U4_sub_tendsto_zero {w : ℕ → DotH1} {w₀ : DotH1} {M : ℝ}
    (hbd : ∀ n, ‖w n‖ ≤ M)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ DotH1 (w n)) atTop (𝓝 (toWeakSpace ℝ DotH1 w₀)))
    (v : DotH1) :
    Tendsto (fun n ↦ ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal (w n) y * embVal v y)
      atTop (𝓝 (∫ y : EuclideanSpace ℝ (Fin 3), U y ^ 4 * embVal w₀ y * embVal v y)) := by
  let u : ℕ → DotH1 := fun n ↦ w n - w₀
  have hu_bd : ∀ n, ‖u n‖ ≤ M + ‖w₀‖ := fun n ↦ (norm_sub_le (w n) w₀).trans (by linarith [hbd n])
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ DotH1 (u n)) atTop (𝓝 (toWeakSpace ℝ DotH1 0)) := by
    have hsub : (fun n ↦ toWeakSpace ℝ DotH1 (u n)) =
        fun n ↦ toWeakSpace ℝ DotH1 (w n) - toWeakSpace ℝ DotH1 w₀ :=
      funext fun n ↦ map_sub (toWeakSpace ℝ DotH1) (w n) w₀
    have h0 : (0 : WeakSpace ℝ DotH1) = toWeakSpace ℝ DotH1 0 := (map_zero _).symm
    rw [hsub, ← h0]
    simpa only [sub_self] using hweak.sub_const (toWeakSpace ℝ DotH1 w₀)
  have hI_lim := tendsto_integral_U_pow_four_mul_sq_zero hu_bd hu_weak
  have hint (z : DotH1) : Integrable (fun y ↦ U y ^ 4 * embVal z y * embVal v y) volume :=
    ((integrable_mul_embVal (memLp_five_U4_embVal z) v).const_mul (1 / 5 : ℝ)).congr
      (ae_of_all _ fun y ↦ by dsimp only; ring)
  have hsub_eq (n : ℕ) : (∫ y, U y ^ 4 * embVal (w n) y * embVal v y) -
      (∫ y, U y ^ 4 * embVal w₀ y * embVal v y) =
      ∫ y, U y ^ 4 * embVal (u n) y * embVal v y := by
    rw [← integral_sub (hint (w n)) (hint w₀)]
    refine integral_congr_ae ((embVal_sub_ae (w n) w₀).mono fun y hy ↦ ?_)
    dsimp only [u]; rw [hy]; ring
  have hlim_rhs : Tendsto (fun n ↦ Real.sqrt (∫ y, U y ^ 4 * embVal (u n) y ^ 2) *
      Real.sqrt (∫ y, U y ^ 4 * embVal v y ^ 2)) atTop (𝓝 0) := by
    have hsq := hI_lim.sqrt.mul_const (Real.sqrt (∫ y, U y ^ 4 * embVal v y ^ 2))
    simpa only [Real.sqrt_zero, zero_mul] using hsq
  have hlim_sub : Tendsto (fun n ↦ (∫ y, U y ^ 4 * embVal (w n) y * embVal v y) -
      ∫ y, U y ^ 4 * embVal w₀ y * embVal v y) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by
      rw [hsub_eq n, Real.norm_eq_abs]; exact abs_integral_U4_mul_le (u n) v) hlim_rhs
  have hlim_add := (hlim_sub.add_const (∫ y, U y ^ 4 * embVal w₀ y * embVal v y)).congr
    fun n ↦ sub_add_cancel _ _
  rwa [zero_add] at hlim_add

end Papers.arxiv_2411_07951
