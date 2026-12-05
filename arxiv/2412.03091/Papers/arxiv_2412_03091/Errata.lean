module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charão, Ryo Ikehata, "Fast
   energy decay for damped wave equations with a potential and rotational inertia terms",
   arXiv:2412.03091, https://arxiv.org/abs/2412.03091, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129939. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03091.SlowDecay

import PaperLib.Analysis.PseudoParabolic.FluxIdentity1D
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Compiled-Source Discrepancy Counterexamples for `arXiv:2412.03091`

Explicit Lean-verified counterexamples on genuine `W^{k,2}(ℝ)` and `BC²(ℝ)` carriers satisfying
every standing and local hypothesis of `main.tex` (`(V.1)`,
`α² ‖V‖_∞ < 1`, and `WeightedL2Condition`), demonstrating the four compiled-source discrepancies
repaired by `SlowDecay.lean`, `EnergyConstants.lean`, `Existence.lean`, and `FastDecay.lean`:
1. `lemma21_missing_half_counterexample`: the unhalved `‖u(t)‖² + ∫₀ᵗ ‖u(s)‖² ds ≤ J₀²` in
   Lemma 2.1 (`main.tex:191, 217`) fails even at `t = 0`.
2. `I0_negative_witness` and `C0_negative_witness`: the initial quantities `I₀` (`main.tex:250`,
   written under `·^{1/2}`) and `C₀` (`main.tex:601`, asserted `> 0`) can be strictly negative.
3. `estimate_2_11_and_lemma31_product_counterexample`: the product term `(K₀² / (1 - ε‖V'‖_∞)) K₁²`
   in `(2.11)` (`main.tex:314`) and Lemma 3.1 (`main.tex:355`) fails for small initial data, where
   both sides require the sum `K₂² + K₁²`.
4. `appendix_LV_sign_counterexample`: the generator perturbation `L_V(u, v) = (0, J(V u))` in
   `main.tex:773` has the wrong sign on `J(V u)` relative to `(1.1)` (`main.tex:84`).

## Main declarations

* `norm_grad_gaussianScaledWkp_sq`: exact `L²` gradient identity `‖∇g_R‖² = R⁻² ‖g_R‖²` for
  `g_R(x) = exp (-(x / R)²)`.
* `lemma21_missing_half_counterexample`.
* `I0_negative_witness`, `C0_negative_witness`.
* `estimate_2_11_and_lemma31_product_counterexample`.
* `appendix_LV_sign_counterexample`.

## Source correspondence

* Section 2 (`main.tex:187–220, 250, 314`): Lemma 2.1, `I₀`, and `(2.11)`.
* Section 3 (`main.tex:348–355, 601–603`): Lemma 3.1 and `C₀`.
* Section 4 Appendix (`main.tex:762–783`): operator perturbation `L_V`.

## Formalization notes

* Every counterexample corresponds to a statement discrepancy repaired in `EnergyConstants.lean`,
  `Existence.lean`, `SlowDecay.lean`, and `FastDecay.lean`.
-/

public section
noncomputable section
namespace Papers.arxiv_2412_03091

open Filter MeasureTheory Set TauCeti TauCeti.Semigroups
open scoped InnerProductSpace Real

/-! ### 1. Exact Gradient Norm Identity for Scaled Gaussians -/

private lemma integral_sq_lp_err (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, (f x) ^ 2 = ‖f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs])

private lemma integrable_sq_lp_err (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ (f x) ^ 2) volume := by
  simpa [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private lemma realSupNorm_const_one : realSupNorm (fun _ : ℝ ↦ (1 : ℝ)) = 1 := by
  have hbd : ∀ x : ℝ, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  refine le_antisymm (realSupNorm_le hbd) ?_
  exact (abs_one (α := ℝ)).symm.trans_le
    (MeasureTheory.abs_le_realSupNorm (bddAbove_range_abs_of_forall_le hbd) 0)

private lemma weightedL2Condition_const_one {k : ℕ} (hk : 2 ≤ k)
    (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 k) :
    WeightedL2Condition (fun _ : ℝ ↦ (1 : ℝ)) hk u₀ u₁ := by
  rw [weightedL2Condition_iff]
  refine ⟨fun _ ↦ zero_lt_one, ?_⟩
  let L : Lp ℝ 2 volume := wkpValue1D k u₀ + wkpValue1D k u₁ - wkpIterDeriv1D 2 k hk u₁
  refine (Lp.memLp L).ae_eq ?_
  filter_upwards [Lp.coeFn_sub (wkpValue1D k u₀ + wkpValue1D k u₁) (wkpIterDeriv1D 2 k hk u₁),
    Lp.coeFn_add (wkpValue1D k u₀) (wkpValue1D k u₁)] with x hs ha
  simp only [Real.sqrt_one, div_one, L]
  rw [hs, Pi.sub_apply, ha, Pi.add_apply]

private lemma deriv_gaussianScaled_fun (R : ℝ) :
    deriv (fun x : ℝ ↦ Real.exp (-(x / R) ^ 2)) =
      fun x : ℝ ↦ (-2 / R ^ 2) * x * Real.exp (-(x / R) ^ 2) := by
  ext x
  have heq : (fun t : ℝ ↦ Real.exp (-(t / R) ^ 2)) =
      fun t : ℝ ↦ Real.exp (-(R⁻¹ ^ 2) * t ^ 2) := by
    ext t; rw [show -(t / R) ^ 2 = -(R⁻¹ ^ 2) * t ^ 2 by ring]
  rw [heq, (hasDerivAt_gaussian (R⁻¹ ^ 2) x).deriv,
    show -(R⁻¹ ^ 2) * x ^ 2 = -(x / R) ^ 2 by ring]
  ring

/-- Exact `L²` gradient identity `‖∇g_R‖² = R⁻² ‖g_R‖²` for `g_R(x) = exp (-(x / R)²)` in
`W^{k,2}(ℝ)` (`k ≥ 1`, `R > 0`). -/
theorem norm_grad_gaussianScaledWkp_sq (R : ℝ) (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) :
    ‖wkpIterDeriv1D 1 k hk (gaussianScaledWkp R hR k)‖ ^ 2 =
      (1 / R ^ 2) * ‖wkpValue1D k (gaussianScaledWkp R hR k)‖ ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-(x / R) ^ 2)
  let vfun : ℝ → ℝ := fun x ↦ x * Real.exp (-(x / R) ^ 2)
  have hveq : vfun = fun x ↦ (Polynomial.X).eval x * Real.exp (-(R⁻¹ ^ 2) * x ^ 2) := by
    ext x
    dsimp only [vfun]
    rw [Polynomial.eval_X, show -(x / R) ^ 2 = -(R⁻¹ ^ 2) * x ^ 2 by ring]
  have hd_vfun : deriv vfun =
      fun x ↦ (1 - 2 / R ^ 2 * x ^ 2) * Real.exp (-(x / R) ^ 2) := by
    ext x
    have hgauss : HasDerivAt (fun t : ℝ ↦ Real.exp (-(R⁻¹ ^ 2) * t ^ 2))
        (-2 * (R⁻¹ ^ 2) * x * Real.exp (-(R⁻¹ ^ 2) * x ^ 2)) x :=
      hasDerivAt_gaussian (R⁻¹ ^ 2) x
    have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-(R⁻¹ ^ 2) * t ^ 2))
        (1 * Real.exp (-(R⁻¹ ^ 2) * x ^ 2) +
          x * (-2 * (R⁻¹ ^ 2) * x * Real.exp (-(R⁻¹ ^ 2) * x ^ 2))) x :=
      (hasDerivAt_id x).mul hgauss
    have hfun : (fun t : ℝ ↦ t * Real.exp (-(R⁻¹ ^ 2) * t ^ 2)) = vfun := by
      ext t; dsimp only [vfun]; rw [show -(R⁻¹ ^ 2) * t ^ 2 = -(t / R) ^ 2 by ring]
    rw [hfun] at hmul
    rw [hmul.deriv, show -(R⁻¹ ^ 2) * x ^ 2 = -(x / R) ^ 2 by ring]
    ring
  have hv_mem : ∀ j ≤ 1, MemLp (iteratedDeriv j vfun) 2 (volume : Measure ℝ) := by
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [iteratedDeriv_zero, hveq]
      exact memLp_poly_mul_exp_neg_mul (by positivity : 0 < R⁻¹ ^ 2) Polynomial.X
    · rw [iteratedDeriv_one, hd_vfun]
      have hP : (fun x : ℝ ↦ (1 - 2 / R ^ 2 * x ^ 2) * Real.exp (-(x / R) ^ 2)) =
          fun x : ℝ ↦ (1 - Polynomial.C (2 / R ^ 2) * Polynomial.X ^ 2).eval x *
            Real.exp (-(R⁻¹ ^ 2) * x ^ 2) := by
        ext x
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [show -(x / R) ^ 2 = -(R⁻¹ ^ 2) * x ^ 2 by ring]
      rw [hP]
      exact memLp_poly_mul_exp_neg_mul (by positivity : 0 < R⁻¹ ^ 2) _
  let v : Wkp (volume : Measure ℝ) ⊤ 2 1 := wkpOfContDiff1D 1 (by fun_prop) hv_mem
  let u1 : Wkp (volume : Measure ℝ) ⊤ 2 1 :=
    wkpLowerOrder1D 1 k hk (gaussianScaledWkp R hR k)
  have hibp := integral_wkpValue1D_mul_wkpIterDeriv1D_eq_neg u1 v
  have hu1_val : (wkpValue1D 1 u1 : ℝ → ℝ) =ᵐ[volume] f := by
    dsimp only [u1]
    rw [wkpValue1D_wkpLowerOrder1D]
    exact wkpValue1D_gaussianScaledWkp_ae R hR k
  have hu1_grad : (wkpIterDeriv1D 1 1 le_rfl u1 : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (-2 / R ^ 2) * x * f x := by
    have h1 := wkpIterDeriv1D_gaussianScaledWkp_ae R hR 1 k hk
    rw [← wkpIterDeriv1D_wkpLowerOrder1D (j := 1) (m := 1) (k := k) le_rfl hk] at h1
    filter_upwards [h1] with x hx
    rw [hx, iteratedDeriv_one, deriv_gaussianScaled_fun]
  have hv_val : (wkpValue1D 1 v : ℝ → ℝ) =ᵐ[volume] fun x ↦ x * f x :=
    wkpValue1D_wkpOfContDiff1D_ae 1 (by fun_prop) hv_mem
  have hv_grad : (wkpIterDeriv1D 1 1 le_rfl v : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (1 - 2 / R ^ 2 * x ^ 2) * f x := by
    filter_upwards [wkpIterDeriv1D_wkpOfContDiff1D_ae 1 1 le_rfl (by fun_prop) hv_mem] with x hx
    rw [hx, iteratedDeriv_one, hd_vfun]
  have hf_sq : ∫ x : ℝ, (f x) ^ 2 = ‖wkpValue1D k (gaussianScaledWkp R hR k)‖ ^ 2 := by
    rw [← integral_sq_lp_err]
    refine integral_congr_ae ?_
    filter_upwards [(wkpValue1D_gaussianScaledWkp_ae R hR k).symm] with x hx
    dsimp only [f]; rw [← hx]
  have hf'_sq : ∫ x : ℝ, ((-2 / R ^ 2) * x * f x) ^ 2 =
      ‖wkpIterDeriv1D 1 k hk (gaussianScaledWkp R hR k)‖ ^ 2 := by
    rw [← integral_sq_lp_err]
    refine integral_congr_ae ?_
    filter_upwards [wkpIterDeriv1D_gaussianScaledWkp_ae R hR 1 k hk] with x hx
    rw [hx, iteratedDeriv_one, deriv_gaussianScaled_fun]
  have hint_f : Integrable (fun x : ℝ ↦ (f x) ^ 2) volume := by
    refine (integrable_sq_lp_err (wkpValue1D k (gaussianScaledWkp R hR k))).congr ?_
    filter_upwards [wkpValue1D_gaussianScaledWkp_ae R hR k] with x hx
    rw [hx]
  have hint_f' : Integrable (fun x : ℝ ↦ (R ^ 2 / 2) * ((-2 / R ^ 2) * x * f x) ^ 2) volume := by
    refine ((integrable_sq_lp_err
      (wkpIterDeriv1D 1 k hk (gaussianScaledWkp R hR k))).const_mul (R ^ 2 / 2)).congr ?_
    filter_upwards [wkpIterDeriv1D_gaussianScaledWkp_ae R hR 1 k hk] with x hx
    rw [hx, iteratedDeriv_one, deriv_gaussianScaled_fun]
  have hLHS : ∫ x : ℝ, wkpValue1D 1 u1 x * wkpIterDeriv1D 1 1 le_rfl v x =
      ‖wkpValue1D k (gaussianScaledWkp R hR k)‖ ^ 2 -
        (R ^ 2 / 2) * ‖wkpIterDeriv1D 1 k hk (gaussianScaledWkp R hR k)‖ ^ 2 := by
    have hcongr : ∫ x : ℝ, wkpValue1D 1 u1 x * wkpIterDeriv1D 1 1 le_rfl v x =
        ∫ x : ℝ, ((f x) ^ 2 - (R ^ 2 / 2) * ((-2 / R ^ 2) * x * f x) ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [hu1_val, hv_grad] with x hx1 hx2
      rw [hx1, hx2]
      field_simp [hR.ne']
    rw [hcongr, integral_sub hint_f hint_f', integral_const_mul, hf_sq, hf'_sq]
  have hRHS : -∫ x : ℝ, wkpIterDeriv1D 1 1 le_rfl u1 x * wkpValue1D 1 v x =
      (R ^ 2 / 2) * ‖wkpIterDeriv1D 1 k hk (gaussianScaledWkp R hR k)‖ ^ 2 := by
    have hcongr : ∫ x : ℝ, wkpIterDeriv1D 1 1 le_rfl u1 x * wkpValue1D 1 v x =
        ∫ x : ℝ, -((R ^ 2 / 2) * ((-2 / R ^ 2) * x * f x) ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [hu1_grad, hv_val] with x hx1 hx2
      rw [hx1, hx2]
      field_simp [hR.ne']
    rw [hcongr, integral_neg, neg_neg, integral_const_mul, hf'_sq]
  rw [hLHS, hRHS] at hibp
  have hmul : R ^ 2 * ‖wkpIterDeriv1D 1 k hk (gaussianScaledWkp R hR k)‖ ^ 2 =
      ‖wkpValue1D k (gaussianScaledWkp R hR k)‖ ^ 2 := by linarith
  rw [← hmul]
  field_simp [hR.ne']

/-! ### 2. Lemma 2.1 Missing `1/2` Factor Counterexample -/

/-- Counterexample to Lemma 2.1 (`main.tex:191, 217`): the unhalved bound
`‖u(t)‖² + ∫₀ᵗ ‖u(s)‖² ds ≤ J₀²` fails at `t = 0` for `V ≡ 1`, `α = 1/2`,
`u₀(x) = exp (-(x / 2)²)`, and `u₁ = -(1 - Δ)⁻¹ u₀`, satisfying all standing assumptions
including `(V.1)`, `α² ‖V‖_∞ < 1`, and `WeightedL2Condition`. -/
theorem lemma21_missing_half_counterexample :
    ∃ (V : ℝ → ℝ) (α : ℝ) (hV : SatisfiesV1 V α) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
      (t : ℝ), α ^ 2 * realSupNorm V < 1 ∧ WeightedL2Condition V (by omega) u₀ u₁ ∧ 0 ≤ t ∧
      J0Sq V (by omega) u₀ u₁ <
        ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ t)‖ ^ 2 +
          ∫ s in (0 : ℝ)..t, ‖wkpValue1D 2 (waveSol 0 (mulWkp0L V hV.isBC) u₀ u₁ s)‖ ^ 2 := by
  let V : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hV : SatisfiesV1 V (1 / 2 : ℝ) := satisfiesV1_const zero_lt_one (by norm_num)
  let u₀ : Wkp (volume : Measure ℝ) ⊤ 2 2 := gaussianScaledWkp 2 (by norm_num) 2
  let u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2 :=
    helmholtzResolvent1D 1 one_pos 0 (wkpZeroEquivLp1D.symm (-wkpValue1D 2 u₀))
  have hzero_lp : wkpValue1D 2 u₀ + wkpValue1D 2 u₁ - wkpIterDeriv1D 2 2 le_rfl u₁ = 0 := by
    have hop := congrArg (wkpValue1D 0) (helmholtzOp1D_helmholtzResolvent1D 1 one_pos 0
      (wkpZeroEquivLp1D.symm (-wkpValue1D 2 u₀)))
    have hd2 : wkpValue1D 0 (wkpDeriv1D 0 (wkpDeriv1D 1 u₁)) = wkpIterDeriv1D 2 2 le_rfl u₁ := by
      rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]
    have heqv : wkpValue1D 0 (wkpZeroEquivLp1D.symm (-wkpValue1D 2 u₀)) = -wkpValue1D 2 u₀ := by
      rw [← wkpZeroEquivLp1D_apply, wkpZeroEquivLp1D.apply_symm_apply]
    change wkpValue1D 0 (helmholtzOp1D 1 0 u₁) = _ at hop
    rw [helmholtzOp1D_apply, map_sub, one_smul, wkpValue1D_lowerOrder, wkpValue1D_lowerOrder,
      hd2, heqv] at hop
    rw [add_sub_assoc, hop, add_neg_cancel]
  have hae_zero : (fun x : ℝ ↦ (wkpValue1D 2 u₀ x + wkpValue1D 2 u₁ x -
      wkpIterDeriv1D 2 2 le_rfl u₁ x) / Real.sqrt (V x)) =ᵐ[volume] (0 : ℝ → ℝ) := by
    have h0 := congrArg (fun z : Lp ℝ 2 volume ↦ (z : ℝ → ℝ)) hzero_lp
    filter_upwards [EventuallyEq.of_eq h0,
      Lp.coeFn_sub (wkpValue1D 2 u₀ + wkpValue1D 2 u₁) (wkpIterDeriv1D 2 2 le_rfl u₁),
      Lp.coeFn_add (wkpValue1D 2 u₀) (wkpValue1D 2 u₁),
      Lp.coeFn_zero ℝ 2 volume] with x hx hsub hadd hz
    rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hz, Pi.zero_apply] at hx
    simp only [V, Real.sqrt_one, div_one]
    exact hx
  have hw : WeightedL2Condition V (by omega) u₀ u₁ :=
    weightedL2Condition_const_one (by omega) u₀ u₁
  have hw_sq : weightedL2NormSq V (by omega) u₀ u₁ = 0 := by
    rw [weightedL2NormSq_def]
    have hsq_zero : ∫ x : ℝ, ((wkpValue1D 2 u₀ x + wkpValue1D 2 u₁ x -
        wkpIterDeriv1D 2 2 le_rfl u₁ x) / Real.sqrt (V x)) ^ 2 = ∫ _ : ℝ, (0 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_zero] with x hx
      rw [hx]; norm_num
    rw [hsq_zero, integral_zero]
  have hgrad : ‖wkpIterDeriv1D 1 2 (by omega) u₀‖ ^ 2 = (1 / 4 : ℝ) * ‖wkpValue1D 2 u₀‖ ^ 2 := by
    dsimp only [u₀]
    rw [norm_grad_gaussianScaledWkp_sq 2 (by norm_num) (by omega : 1 ≤ 2)]
    norm_num
  have hu0_pos : 0 < ‖wkpValue1D 2 u₀‖ ^ 2 := by
    have hne : wkpValue1D 2 u₀ ≠ 0 := fun h ↦ gaussianScaledWkp_ne_zero 2 (by norm_num) 2
      (wkpValue1D_injective 2 (by rw [map_zero]; exact h))
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  refine ⟨V, 1 / 2, hV, u₀, u₁, 0, ?_, hw, le_rfl, ?_⟩
  · rw [realSupNorm_const_one]; norm_num
  · rw [J0Sq_def, hw_sq, hgrad, waveSol_zero, intervalIntegral.integral_same, add_zero]
    linarith

/-! ### 3. Negative Witnesses for Signed Initial Quantities `I₀` and `C₀` -/

/-- Counterexample to the implicit nonnegativity `I₀² ≥ 0` in `main.tex:250`
(`I₀ := ((u₀, u₁) + (∇u₀, ∇u₁) + 1/2 ‖u₀‖²)^{1/2}`): for `V ≡ 1`, `α = 1/2`, `u₀(x) = exp (-x²)`,
and `u₁ = -2 u₀`, `I0Signed` is strictly negative while `WeightedL2Condition` holds. -/
theorem I0_negative_witness :
    ∃ (V : ℝ → ℝ) (α : ℝ) (hV : SatisfiesV1 V α) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3),
      α ^ 2 * realSupNorm V < 1 ∧ WeightedL2Condition V (by omega) u₀ u₁ ∧
        I0Signed (by omega) u₀ u₁ < 0 := by
  let V : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hV : SatisfiesV1 V (1 / 2 : ℝ) := satisfiesV1_const zero_lt_one (by norm_num)
  let u₀ : Wkp (volume : Measure ℝ) ⊤ 2 3 := gaussianScaledWkp 1 zero_lt_one 3
  let u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3 := (-2 : ℝ) • u₀
  have hw : WeightedL2Condition V (by omega) u₀ u₁ :=
    weightedL2Condition_const_one (by omega) u₀ u₁
  refine ⟨V, 1 / 2, hV, u₀, u₁, ?_, hw, ?_⟩
  · rw [realSupNorm_const_one]; norm_num
  · rw [I0Signed_def]
    dsimp only [u₁]
    rw [map_smul, map_smul, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖wkpValue1D 3 u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
      gaussianScaledWkp_ne_zero 1 zero_lt_one 3
        (wkpValue1D_injective 3 (by rw [map_zero]; exact h)))
    have hnn : 0 ≤ ‖wkpIterDeriv1D 1 3 (by omega) u₀‖ ^ 2 := sq_nonneg _
    linarith

/-- Counterexample to the positivity claim `C₀ > 0` in `main.tex:601–603`: for `V ≡ 1`, `α = 1/2`,
`u₀(x) = exp (-x²)`, and `u₁ = -2 u₀`, `C0Signed` is strictly negative while `WeightedL2Condition`
holds. -/
theorem C0_negative_witness :
    ∃ (V : ℝ → ℝ) (α : ℝ) (hV : SatisfiesV1 V α) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3),
      α ^ 2 * realSupNorm V < 1 ∧ WeightedL2Condition V (by omega) u₀ u₁ ∧
        C0Signed (by omega) u₀ u₁ < 0 := by
  let V : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hV : SatisfiesV1 V (1 / 2 : ℝ) := satisfiesV1_const zero_lt_one (by norm_num)
  let u₀ : Wkp (volume : Measure ℝ) ⊤ 2 3 := gaussianScaledWkp 1 zero_lt_one 3
  let u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3 := (-2 : ℝ) • u₀
  have hw : WeightedL2Condition V (by omega) u₀ u₁ :=
    weightedL2Condition_const_one (by omega) u₀ u₁
  have hgrad : ‖wkpIterDeriv1D 1 3 (by omega) u₀‖ ^ 2 = ‖wkpValue1D 3 u₀‖ ^ 2 := by
    dsimp only [u₀]
    rw [norm_grad_gaussianScaledWkp_sq 1 zero_lt_one (by omega : 1 ≤ 3)]
    norm_num
  have hpos : 0 < ‖wkpIterDeriv1D 1 3 (by omega) u₀‖ ^ 2 := by
    rw [hgrad]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
      gaussianScaledWkp_ne_zero 1 zero_lt_one 3
        (wkpValue1D_injective 3 (by rw [map_zero]; exact h)))
  refine ⟨V, 1 / 2, hV, u₀, u₁, ?_, hw, ?_⟩
  · rw [realSupNorm_const_one]; norm_num
  · rw [C0Signed_def]
    dsimp only [u₁]
    rw [map_smul, map_smul, inner_smul_left, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hnn : 0 ≤ ‖wkpIterDeriv1D 2 3 (by omega) u₀‖ ^ 2 := sq_nonneg _
    linarith

/-! ### 4. Product Error in `(2.11)` and Lemma 3.1 -/

private lemma mulWkp0L_const_one_eq_id :
    mulWkp0L (fun _ : ℝ ↦ (1 : ℝ)) (isBC2_const 1).isBC = ContinuousLinearMap.id ℝ _ := by
  ext1 w
  apply wkpValue1D_injective 0
  rw [ContinuousLinearMap.id_apply, wkpValue1D_mulWkp0L]
  apply Lp.ext
  filter_upwards [mulLp0L_ae (fun _ : ℝ ↦ (1 : ℝ)) (isBC2_const 1).isBC (wkpValue1D 0 w)]
    with x hx
  rw [hx, one_mul]

private lemma waveSol_const_one_dt_norm_sq_le (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖wkpValue1D 2 (waveSolDt 0 (mulWkp0L (fun _ : ℝ ↦ (1 : ℝ)) (isBC2_const 1).isBC)
        u₀ u₁ s)‖ ^ 2 ≤
      ‖wkpValue1D 2 u₀‖ ^ 2 + ‖wkpValue1D 2 u₁‖ ^ 2 := by
  let P := mulWkp0L (fun _ : ℝ ↦ (1 : ℝ)) (isBC2_const 1).isBC
  let u := waveSol 0 P u₀ u₁
  let u_t := waveSolDt 0 P u₀ u₁
  let u_tt := waveSolDtt 0 P u₀ u₁
  let R1 : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Wkp (volume : Measure ℝ) ⊤ 2 2 :=
    (helmholtzResolvent1D 1 one_pos 0).comp (wkpLowerOrder1D 0 2 (by omega))
  let z : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2 := fun r ↦ R1 (u_t r)
  have hpde_z (r : ℝ) : u_tt r + u r = -z r := by
    have h0 := helmholtzOp1D_waveSolDtt 0 P u₀ u₁ r
    have hP_id : P (wkpLowerOrder1D 0 2 (by omega) (u r)) =
        wkpLowerOrder1D 0 2 (by omega) (u r) := by
      dsimp only [P, u]
      rw [mulWkp0L_const_one_eq_id, ContinuousLinearMap.id_apply]
    rw [hP_id] at h0
    have hhelm : helmholtzOp1D 1 0 (u_tt r + u r) = -wkpLowerOrder1D 0 2 (by omega) (u_t r) := by
      have h1 : helmholtzOp1D 1 0 (u r) = wkpLowerOrder1D 0 2 (by omega) (u r) -
          wkpDeriv1D 0 (wkpDeriv1D 1 (u r)) := by
        rw [helmholtzOp1D_apply, one_smul]
        congr 1
        exact wkpValue1D_injective 0 (by
          rw [wkpValue1D_lowerOrder, wkpValue1D_lowerOrder, wkpValue1D_wkpLowerOrder1D])
      rw [map_add, h1]
      have hsum : (helmholtzOp1D 1 0 (u_tt r) +
            (wkpLowerOrder1D 0 2 (by omega) (u r) - wkpDeriv1D 0 (wkpDeriv1D 1 (u r)))) +
          wkpLowerOrder1D 0 2 (by omega) (u_t r) = 0 := by
        calc _ = helmholtzOp1D 1 0 (u_tt r) - wkpDeriv1D 0 (wkpDeriv1D 1 (u r)) +
              wkpLowerOrder1D 0 2 (by omega) (u r) +
              wkpLowerOrder1D 0 2 (by omega) (u_t r) := by abel
          _ = 0 := h0
      exact eq_neg_of_add_eq_zero_left hsum
    have hres := congrArg (helmholtzResolvent1D 1 one_pos 0) hhelm
    rwa [helmholtzResolvent1D_helmholtzOp1D, map_neg] at hres
  have hz_inner (r : ℝ) : ⟪wkpValue1D 2 (u_t r), wkpValue1D 2 (z r)⟫_ℝ =
      ‖wkpValue1D 2 (z r)‖ ^ 2 + ‖wkpIterDeriv1D 1 2 (by omega) (z r)‖ ^ 2 := by
    have hop : helmholtzOp1D 1 0 (z r) = wkpLowerOrder1D 0 2 (by omega) (u_t r) :=
      helmholtzOp1D_helmholtzResolvent1D 1 one_pos 0 _
    have hval := congrArg (wkpValue1D 0) hop
    have hd2 : wkpValue1D 0 (wkpDeriv1D 0 (wkpDeriv1D 1 (z r))) =
        wkpIterDeriv1D 2 2 le_rfl (z r) := by
      rw [wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_succ_apply, wkpIterDeriv1D_zero]
    rw [helmholtzOp1D_apply, map_sub, one_smul, wkpValue1D_lowerOrder, wkpValue1D_lowerOrder, hd2,
      wkpValue1D_wkpLowerOrder1D] at hval
    change wkpValue1D 2 (z r) - wkpIterDeriv1D 2 2 le_rfl (z r) = wkpValue1D 2 (u_t r) at hval
    rw [← hval, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm (wkpValue1D 2 (z r)) (wkpIterDeriv1D 2 2 le_rfl (z r)),
      inner_val_d2_eq_neg_d1, real_inner_self_eq_norm_sq, sub_neg_eq_add]
  let Φ : ℝ → ℝ := fun r ↦
    (1 / 2 : ℝ) * ‖wkpValue1D 2 (u r)‖ ^ 2 + (1 / 2 : ℝ) * ‖wkpValue1D 2 (u_t r)‖ ^ 2
  let D : ℝ → ℝ := fun r ↦
    -(‖wkpValue1D 2 (z r)‖ ^ 2 + ‖wkpIterDeriv1D 1 2 (by omega) (z r)‖ ^ 2)
  have hdu : ∀ r, 0 ≤ r → HasDerivWithinAt u (u_t r) (Set.Ici 0) r :=
    fun r hr ↦ hasDerivWithinAt_waveSol 0 P u₀ u₁ hr
  have hdut : ∀ r, 0 ≤ r → HasDerivWithinAt u_t (u_tt r) (Set.Ici 0) r :=
    fun r hr ↦ hasDerivWithinAt_waveSolDt 0 P u₀ u₁ hr
  have hder : ∀ r, 0 ≤ r → HasDerivWithinAt Φ (D r) (Set.Ici 0) r := fun r hr ↦ by
    have h1 := hasDerivWithinAt_half_norm_sq_comp (wkpValue1D 2) hdu hr
    have h2 := hasDerivWithinAt_half_norm_sq_comp (wkpValue1D 2) hdut hr
    have hsum := h1.add h2
    have heq_r : ⟪wkpValue1D 2 (u r), wkpValue1D 2 (u_t r)⟫_ℝ +
        ⟪wkpValue1D 2 (u_t r), wkpValue1D 2 (u_tt r)⟫_ℝ = D r := by
      have hp := congrArg (fun w ↦ ⟪wkpValue1D 2 (u_t r), wkpValue1D 2 w⟫_ℝ) (hpde_z r)
      rw [map_add, map_neg, inner_add_right, inner_neg_right, hz_inner r] at hp
      have hcomm := real_inner_comm (wkpValue1D 2 (u r)) (wkpValue1D 2 (u_t r))
      dsimp only [D]; linarith
    rwa [heq_r] at hsum
  have hu_c : ContinuousOn u (Set.Icc 0 s) :=
    (continuousOn_waveSol 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hut_c : ContinuousOn u_t (Set.Icc 0 s) :=
    (continuousOn_waveSolDt 0 P u₀ u₁).mono Set.Icc_subset_Ici_self
  have hz_c : ContinuousOn z (Set.Icc 0 s) := R1.continuous.comp_continuousOn hut_c
  have hΦ_c : ContinuousOn Φ (Set.Icc 0 s) :=
    (continuousOn_const.mul (((wkpValue1D 2).continuous.comp_continuousOn hu_c).norm.pow 2)).add
      (continuousOn_const.mul (((wkpValue1D 2).continuous.comp_continuousOn hut_c).norm.pow 2))
  have hD_c : ContinuousOn D (Set.Icc 0 s) :=
    ((((wkpValue1D 2).continuous.comp_continuousOn hz_c).norm.pow 2).add
      (((wkpIterDeriv1D 1 2 (by omega)).continuous.comp_continuousOn hz_c).norm.pow 2)).neg
  have hftc := integral_sub_of_hasDerivWithinAt_Ici hs hΦ_c hD_c hder
  have hint_np : ∫ r in (0 : ℝ)..s, D r ≤ 0 := by
    have hmono : ∫ r in (0 : ℝ)..s, D r ≤ ∫ _r in (0 : ℝ)..s, (0 : ℝ) :=
      intervalIntegral.integral_mono_on hs (hD_c.intervalIntegrable_of_Icc hs)
        intervalIntegrable_const fun r _ ↦ by
          dsimp only [D]
          linarith [sq_nonneg ‖wkpValue1D 2 (z r)‖, sq_nonneg ‖wkpIterDeriv1D 1 2 (by omega) (z r)‖]
    exact hmono.trans_eq intervalIntegral.integral_zero
  have hΦ0 : Φ 0 = (1 / 2 : ℝ) * ‖wkpValue1D 2 u₀‖ ^ 2 + (1 / 2 : ℝ) * ‖wkpValue1D 2 u₁‖ ^ 2 := by
    dsimp only [Φ, u, u_t, P]; rw [waveSol_zero, waveSolDt_zero]
  have hu_nn : 0 ≤ ‖wkpValue1D 2 (u s)‖ ^ 2 := sq_nonneg _
  dsimp only [Φ, u, u_t, P] at hftc hΦ0 hu_nn
  linarith

/-- Counterexample to the product term `(K₀² / (1 - ε ‖V'‖_∞)) K₁²` in `(2.11)` (`main.tex:314`)
and Lemma 3.1 (`main.tex:355`): for `V ≡ 1`, `α = 1/2`, `u₀ = c · exp(-(10 x)²)`, and `u₁ = 0`
with small `c > 0`, the paper's product expression is strictly smaller than `(1 + t) E_u(t)` at
`t = 4` and strictly smaller than `∫₀^T (1 + s) ‖u_s‖² ds` at large `T`, for every `ε : ℝ`. -/
theorem estimate_2_11_and_lemma31_product_counterexample :
    ∃ (V : ℝ → ℝ) (α : ℝ) (hV : SatisfiesV1 V α) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3)
      (t T : ℝ), α ^ 2 * realSupNorm V < 1 ∧ WeightedL2Condition V (by omega) u₀ u₁ ∧
      0 ≤ t ∧ 0 ≤ T ∧
      ∀ ε : ℝ,
        2 * totalEnergy V (by omega) u₀ u₁ + realSupNorm V * J0Sq V (by omega) u₀ u₁ +
          (K0Sq V (by omega) u₀ u₁ / (1 - ε * realSupNorm (deriv V))) *
            K1Sq V (by omega) u₀ u₁ <
          (1 + t) * totalEnergy V (by omega)
            (waveSol 1 (mulWkp1L V hV.isBC1) u₀ u₁ t)
            (waveSolDt 1 (mulWkp1L V hV.isBC1) u₀ u₁ t) ∧
        2 * totalEnergy V (by omega) u₀ u₁ + realSupNorm V * J0Sq V (by omega) u₀ u₁ +
          (K0Sq V (by omega) u₀ u₁ / (1 - ε * realSupNorm (deriv V))) *
            K1Sq V (by omega) u₀ u₁ <
          ∫ s in (0 : ℝ)..T, (1 + s) *
            ‖wkpValue1D 3 (waveSolDt 1 (mulWkp1L V hV.isBC1) u₀ u₁ s)‖ ^ 2 := by
  let V : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hV : SatisfiesV1 V (1 / 2 : ℝ) := satisfiesV1_const zero_lt_one (by norm_num)
  let g : Wkp (volume : Measure ℝ) ⊤ 2 3 := gaussianScaledWkp (1 / 10 : ℝ) (by norm_num) 3
  let m : ℝ := ‖wkpValue1D 3 g‖ ^ 2
  have hm_pos : 0 < m := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ by
    dsimp only [g] at h
    exact gaussianScaledWkp_ne_zero (1 / 10) (by norm_num) 3
      (wkpValue1D_injective 3 (by rw [map_zero]; exact h)))
  let K0g : ℝ := K0Sq V (by omega) g 0
  let K1g : ℝ := K1Sq V (by omega) g 0
  have hK0g_nn : 0 ≤ K0g := K0Sq_nonneg hV.nonneg (by omega) g 0
  have hK1g_nn : 0 ≤ K1g := K1Sq_nonneg hV.nonneg (by omega) g 0
  let c : ℝ := Real.sqrt (m / (2 * (K0g * K1g + 1)))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = m / (2 * (K0g * K1g + 1)) := Real.sq_sqrt (by positivity)
  have hcm_pos : 0 < c ^ 2 * m := mul_pos (sq_pos_of_pos hc_pos) hm_pos
  let u₀ : Wkp (volume : Measure ℝ) ⊤ 2 3 := c • g
  let u₁ : Wkp (volume : Measure ℝ) ⊤ 2 3 := 0
  have hw : WeightedL2Condition V (by omega) u₀ u₁ :=
    weightedL2Condition_const_one (by omega) u₀ u₁
  let u₀2 : Wkp (volume : Measure ℝ) ⊤ 2 2 := wkpLowerOrder1D 2 3 (by omega) u₀
  let u₁2 : Wkp (volume : Measure ℝ) ⊤ 2 2 := wkpLowerOrder1D 2 3 (by omega) u₁
  have hw2 : WeightedL2Condition V (by omega) u₀2 u₁2 :=
    weightedL2Condition_const_one (by omega) u₀2 u₁2
  have hV1_sup : realSupNorm V = 1 := realSupNorm_const_one
  have hVd_sup : realSupNorm (deriv V) = 0 := by
    rw [show deriv V = fun _ ↦ (0 : ℝ) from funext fun _ ↦ deriv_const _ (1 : ℝ)]
    exact realSupNorm_zero
  have hu0_val : ‖wkpValue1D 3 u₀‖ ^ 2 = c ^ 2 * m := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
  have hu0_grad : ‖wkpIterDeriv1D 1 3 (by omega) u₀‖ ^ 2 = 100 * (c ^ 2 * m) := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow,
      norm_grad_gaussianScaledWkp_sq (1 / 10) (by norm_num) (by omega : 1 ≤ 3)]
    norm_num [m]; ring
  have hw_u0 : weightedL2NormSq V (by omega) u₀ u₁ = c ^ 2 * m := by
    rw [weightedL2NormSq_def]
    have hcongr : ∫ x : ℝ, ((wkpValue1D 3 u₀ x + wkpValue1D 3 u₁ x -
          wkpIterDeriv1D 2 3 (by omega) u₁ x) / Real.sqrt (V x)) ^ 2 =
        ∫ x : ℝ, (wkpValue1D 3 u₀ x) ^ 2 := by
      refine integral_congr_ae ?_
      have h0a : wkpValue1D 3 u₁ = 0 := by simp only [u₁, map_zero]
      have h0b : wkpIterDeriv1D 2 3 (by omega) u₁ = 0 := by simp only [u₁, map_zero]
      rw [h0a, h0b]
      filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hz
      simp only [V, Real.sqrt_one, div_one]
      rw [hz, Pi.zero_apply, add_zero, sub_zero]
    rw [hcongr, integral_sq_lp_err, hu0_val]
  have hV_u0 : ∫ x : ℝ, V x * (wkpValue1D 3 u₀ x) ^ 2 = c ^ 2 * m := by
    simp only [V, one_mul]; rw [integral_sq_lp_err, hu0_val]
  have hE0 : totalEnergy V (by omega) u₀ u₁ = (50.5 : ℝ) * (c ^ 2 * m) := by
    rw [totalEnergy_def]
    simp only [u₁, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_add]
    rw [hu0_grad, hV_u0]; norm_num; ring
  have hJ0 : J0Sq V (by omega) u₀ u₁ = (51 : ℝ) * (c ^ 2 * m) := by
    rw [J0Sq_def, hu0_val, hu0_grad, hw_u0]; ring
  have h_val_smul : ‖wkpValue1D 3 u₀‖ ^ 2 = c ^ 2 * ‖wkpValue1D 3 g‖ ^ 2 := hu0_val
  have h_smul_sq (j : ℕ) (hj : j ≤ 3) :
      ‖wkpIterDeriv1D j 3 hj u₀‖ ^ 2 = c ^ 2 * ‖wkpIterDeriv1D j 3 hj g‖ ^ 2 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
  have h_Vint_smul :
      ∫ x : ℝ, V x * (wkpIterDeriv1D 1 3 (by omega) u₀ x) ^ 2 =
        c ^ 2 * ∫ x : ℝ, V x * (wkpIterDeriv1D 1 3 (by omega) g x) ^ 2 := by
    simp only [V, one_mul, integral_sq_lp_err, h_smul_sq 1 (by omega)]
  have h_Vint_val_smul :
      ∫ x : ℝ, V x * (wkpValue1D 3 u₀ x) ^ 2 =
        c ^ 2 * ∫ x : ℝ, V x * (wkpValue1D 3 g x) ^ 2 := by
    simp only [V, one_mul, integral_sq_lp_err, h_val_smul]
  have hK0_scale : K0Sq V (by omega) u₀ u₁ = c ^ 2 * K0g := by
    dsimp only [K0g]
    rw [K0Sq_def, K0Sq_def, hVd_sup, mul_zero, zero_mul, zero_mul, add_zero, add_zero, I1Sq_def,
      I1Sq_def]
    simp only [u₁, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, h_smul_sq 2 (by omega), h_Vint_smul]
    ring
  have hK1_scale : K1Sq V (by omega) u₀ u₁ = c ^ 2 * K1g := by
    dsimp only [K1g]
    rw [K1Sq_def, K1Sq_def, hVd_sup, mul_zero, sub_zero, inv_one, one_mul, one_mul, mul_zero,
      zero_div, zero_mul, zero_mul, add_zero, add_zero, I0Signed_def, I0Signed_def,
      totalEnergy_def, totalEnergy_def, I1Sq_def, I1Sq_def]
    simp only [u₁, map_zero, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, zero_add, mul_zero, h_val_smul,
      h_smul_sq 1 (by omega), h_smul_sq 2 (by omega), h_Vint_val_smul, h_Vint_smul]
    ring
  have hprod_lt : (K0Sq V (by omega) u₀ u₁) * (K1Sq V (by omega) u₀ u₁) < c ^ 2 * m := by
    rw [hK0_scale, hK1_scale]
    have hc4 : c ^ 2 * (K0g * K1g) < m := by
      rw [hc_sq]
      have hden : 0 < 2 * (K0g * K1g + 1) := by positivity
      rw [mul_comm, ← mul_div_assoc, div_lt_iff₀ hden]
      nlinarith [mul_nonneg hK0g_nn hK1g_nn]
    nlinarith [sq_pos_of_pos hc_pos]
  let P1 := mulWkp1L V hV.isBC1
  let P0 := mulWkp0L V hV.isBC
  have hsol_E (r : ℝ) (hr : 0 ≤ r) :
      totalEnergy V (by omega) (waveSol 1 P1 u₀ u₁ r) (waveSolDt 1 P1 u₀ u₁ r) =
        totalEnergy V (by omega) (waveSol 0 P0 u₀2 u₁2 r) (waveSolDt 0 P0 u₀2 u₁2 r) := by
    obtain ⟨h1, h2⟩ := waveSol_three_lowerOrder_two V hV.isBC1 u₀ u₁ hr
    have hv1 : wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 r) =
        wkpValue1D (1 + 2) (waveSolDt 1 P1 u₀ u₁ r) := by
      rw [← h2]; exact wkpValue1D_wkpLowerOrder1D (m := 2) (k := 3) (by omega) _
    have hv2 : wkpIterDeriv1D 1 2 (by omega) (waveSolDt 0 P0 u₀2 u₁2 r) =
        wkpIterDeriv1D 1 (1 + 2) (by omega) (waveSolDt 1 P1 u₀ u₁ r) := by
      rw [← h2]; exact wkpIterDeriv1D_wkpLowerOrder1D (j := 1) (m := 2) (k := 3) (by omega) _ _
    have hv3 : wkpIterDeriv1D 1 2 (by omega) (waveSol 0 P0 u₀2 u₁2 r) =
        wkpIterDeriv1D 1 (1 + 2) (by omega) (waveSol 1 P1 u₀ u₁ r) := by
      rw [← h1]; exact wkpIterDeriv1D_wkpLowerOrder1D (j := 1) (m := 2) (k := 3) (by omega) _ _
    have hv4 : wkpValue1D 2 (waveSol 0 P0 u₀2 u₁2 r) =
        wkpValue1D (1 + 2) (waveSol 1 P1 u₀ u₁ r) := by
      rw [← h1]; exact wkpValue1D_wkpLowerOrder1D (m := 2) (k := 3) (by omega) _
    rw [totalEnergy_def, totalEnergy_def, hv1, hv2, hv3, hv4]
  have hsol_dt (r : ℝ) (hr : 0 ≤ r) :
      ‖wkpValue1D 3 (waveSolDt 1 P1 u₀ u₁ r)‖ ^ 2 =
        ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 r)‖ ^ 2 := by
    obtain ⟨_, h2⟩ := waveSol_three_lowerOrder_two V hV.isBC1 u₀ u₁ hr
    rw [← wkpValue1D_wkpLowerOrder1D (m := 2) (k := 3) (by omega), h2]
  have hdt_bd : ∀ s : ℝ, 0 ≤ s →
      ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2 ≤ c ^ 2 * m := fun s hs ↦ by
    have hb := waveSol_const_one_dt_norm_sq_le u₀2 u₁2 hs
    have hu02 : ‖wkpValue1D 2 u₀2‖ ^ 2 = c ^ 2 * m := by
      dsimp only [u₀2]; rw [wkpValue1D_wkpLowerOrder1D, hu0_val]
    have hu12 : ‖wkpValue1D 2 u₁2‖ ^ 2 = 0 := by
      dsimp only [u₁2, u₁]; rw [map_zero, map_zero, norm_zero, zero_pow two_ne_zero]
    linarith
  have hE4 : (46.5 : ℝ) * (c ^ 2 * m) ≤
      totalEnergy V (by omega) (waveSol 0 P0 u₀2 u₁2 4) (waveSolDt 0 P0 u₀2 u₁2 4) := by
    have hid4 := totalEnergy_identity V hV.isBC u₀2 u₁2 (by norm_num : (0 : ℝ) ≤ 4)
    have hu_c : ContinuousOn (fun s ↦ ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2)
        (Set.Icc 0 4) :=
      (((wkpValue1D 2).continuous.comp_continuousOn
        (continuousOn_waveSolDt 0 P0 u₀2 u₁2)).norm.pow 2).mono Set.Icc_subset_Ici_self
    have hint4 : ∫ s in (0 : ℝ)..4, ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2 ≤
        4 * (c ^ 2 * m) := by
      calc ∫ s in (0 : ℝ)..4, ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2
          ≤ ∫ _s in (0 : ℝ)..4, c ^ 2 * m :=
            intervalIntegral.integral_mono_on (by norm_num) (hu_c.intervalIntegrable_of_Icc
              (by norm_num)) intervalIntegrable_const fun s hs ↦ hdt_bd s hs.1
        _ = 4 * (c ^ 2 * m) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hv0 : wkpValue1D 2 u₀2 = wkpValue1D 3 u₀ := wkpValue1D_wkpLowerOrder1D (by omega) u₀
    have hv1 : wkpValue1D 2 u₁2 = wkpValue1D 3 u₁ := wkpValue1D_wkpLowerOrder1D (by omega) u₁
    have hd0 : wkpIterDeriv1D 1 2 (by omega) u₀2 = wkpIterDeriv1D 1 3 (by omega) u₀ :=
      wkpIterDeriv1D_wkpLowerOrder1D (by omega) (by omega) u₀
    have hd1 : wkpIterDeriv1D 1 2 (by omega) u₁2 = wkpIterDeriv1D 1 3 (by omega) u₁ :=
      wkpIterDeriv1D_wkpLowerOrder1D (by omega) (by omega) u₁
    have hE0_2 : totalEnergy V (by omega) u₀2 u₁2 = (50.5 : ℝ) * (c ^ 2 * m) := by
      rw [← hE0, totalEnergy_def, totalEnergy_def, hv0, hv1, hd0, hd1]
    linarith
  let T : ℝ := max 4 (2 * C1SqRep V (by omega) u₀2 u₁2 / (c ^ 2 * m))
  have hT4 : 4 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := by linarith
  have hET : totalEnergy V (by omega) (waveSol 0 P0 u₀2 u₁2 T) (waveSolDt 0 P0 u₀2 u₁2 T) ≤
      (0.5 : ℝ) * (c ^ 2 * m) := by
    have h11 := repaired_estimate_2_11 V hV.isBC1 u₀2 u₁2 hw2 hT0
    have hC1_le : C1SqRep V (by omega) u₀2 u₁2 ≤ T * ((0.5 : ℝ) * (c ^ 2 * m)) := by
      have hmax : 2 * C1SqRep V (by omega) u₀2 u₁2 / (c ^ 2 * m) ≤ T := le_max_right _ _
      rw [div_le_iff₀ hcm_pos] at hmax
      linarith
    have hEt_nn := totalEnergy_nonneg hV.nonneg (by omega : 1 ≤ 2)
      (waveSol 0 P0 u₀2 u₁2 T) (waveSolDt 0 P0 u₀2 u₁2 T)
    nlinarith
  have hLem31_lhs : (230 : ℝ) * (c ^ 2 * m) ≤
      ∫ s in (0 : ℝ)..T, (1 + s) * ‖wkpValue1D 3 (waveSolDt 1 P1 u₀ u₁ s)‖ ^ 2 := by
    have hcongr_T : ∫ s in (0 : ℝ)..T, (1 + s) * ‖wkpValue1D 3 (waveSolDt 1 P1 u₀ u₁ s)‖ ^ 2 =
        ∫ s in (0 : ℝ)..T, (1 + s) * ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hT0] at hs; rw [hsol_dt s hs.1]
    rw [hcongr_T]
    have hc_fn : ContinuousOn (fun s ↦ ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2)
        (Set.Ici 0) :=
      ((wkpValue1D 2).continuous.comp_continuousOn
        (continuousOn_waveSolDt 0 P0 u₀2 u₁2)).norm.pow 2
    have hlin : ContinuousOn (fun s : ℝ ↦ 1 + s) (Set.Ici 0) :=
      continuousOn_const.add continuousOn_id
    have i04 : IntervalIntegrable
        (fun s ↦ (1 + s) * ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2) volume 0 4 :=
      ((hlin.mul hc_fn).mono fun _ (h : _ ∈ Set.Icc 0 4) ↦ h.1).intervalIntegrable_of_Icc
        (by norm_num)
    have i4T : IntervalIntegrable
        (fun s ↦ (1 + s) * ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2) volume 4 T :=
      ((hlin.mul hc_fn).mono fun _ (h : _ ∈ Set.Icc 4 T) ↦
        (by norm_num : (0 : ℝ) ≤ 4).trans h.1).intervalIntegrable_of_Icc hT4
    have j4T : IntervalIntegrable
        (fun s ↦ 5 * ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2) volume 4 T :=
      ((continuousOn_const.mul hc_fn).mono fun _ (h : _ ∈ Set.Icc 4 T) ↦
        (by norm_num : (0 : ℝ) ≤ 4).trans h.1).intervalIntegrable_of_Icc hT4
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals i04 i4T).symm
    have h04_nn : 0 ≤ ∫ s in (0 : ℝ)..4,
        (1 + s) * ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
        mul_nonneg (by linarith [hs.1]) (sq_nonneg _)
    have h4T_mono : ∫ s in (4 : ℝ)..T,
          5 * ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2 ≤
        ∫ s in (4 : ℝ)..T, (1 + s) * ‖wkpValue1D 2 (waveSolDt 0 P0 u₀2 u₁2 s)‖ ^ 2 :=
      intervalIntegral.integral_mono_on hT4 j4T i4T fun s hs ↦
        mul_le_mul_of_nonneg_right (by linarith [hs.1]) (sq_nonneg _)
    have h4T_id := totalEnergy_identity_Icc V hV.isBC u₀2 u₁2 (by norm_num : (0 : ℝ) ≤ 4) hT4
    rw [intervalIntegral.integral_const_mul] at h4T_mono
    linarith
  refine ⟨V, 1 / 2, hV, u₀, u₁, 4, T, ?_, hw, by norm_num, hT0, fun ε ↦ ?_⟩
  · rw [hV1_sup]; norm_num
  · rw [hVd_sup, mul_zero, sub_zero, div_one, hV1_sup, one_mul, hE0, hJ0]
    refine ⟨?_, ?_⟩
    · rw [hsol_E 4 (by norm_num)]
      linarith [hprod_lt, hE4, hcm_pos]
    · linarith [hprod_lt, hLem31_lhs, hcm_pos]

/-! ### 5. Appendix Perturbation `L_V` Sign Counterexample -/

/-- Counterexample to the sign of `L_V(u, v) = (0, J(V u))` in the Appendix (`main.tex:773`):
under the generator `A + L_V + F = waveSkewOp 2 - wavePotOp 0 (mulWkp0L V hV) + waveDampOp 0`
at `V ≡ 1`, `u₀ = gaussianWkp 2`, `u₁ = 0`, the second time derivative `u_{tt}(0)` violates the
wave PDE `(1 - Δ) u_{tt}(0) - Δu₀ + V u₀ + u₁ = 0` (`main.tex:84`). -/
theorem appendix_LV_sign_counterexample :
    ∃ (V : ℝ → ℝ) (α : ℝ) (hV : SatisfiesV1 V α) (u₀ u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2),
      α ^ 2 * realSupNorm V < 1 ∧ WeightedL2Condition V (by omega) u₀ u₁ ∧
      let paperOp := waveSkewOp 2 - wavePotOp 0 (mulWkp0L V hV.isBC) + waveDampOp 0
      let u_tt0 := (paperOp (WithLp.toLp 2 (u₀, u₁))).snd
      helmholtzOp1D 1 0 u_tt0 - wkpDeriv1D 0 (wkpDeriv1D 1 u₀) +
        mulWkp0L V hV.isBC (wkpLowerOrder1D 0 2 (by omega) u₀) +
        wkpLowerOrder1D 0 2 (by omega) u₁ ≠ 0 := by
  let V : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hV : SatisfiesV1 V (1 / 2 : ℝ) := satisfiesV1_const zero_lt_one (by norm_num)
  let u₀ : Wkp (volume : Measure ℝ) ⊤ 2 2 := gaussianWkp 2
  let u₁ : Wkp (volume : Measure ℝ) ⊤ 2 2 := 0
  have hw : WeightedL2Condition V (by omega) u₀ u₁ :=
    weightedL2Condition_const_one (by omega) u₀ u₁
  refine ⟨V, 1 / 2, hV, u₀, u₁, ?_, hw, ?_⟩
  · rw [realSupNorm_const_one]; norm_num
  · dsimp only
    intro hzero
    have hu_tt0 : ((waveSkewOp 2 - wavePotOp 0 (mulWkp0L V hV.isBC) + waveDampOp 0)
        (WithLp.toLp 2 (u₀, u₁))).snd =
        -u₀ + helmholtzResolvent1D 1 one_pos 0
          (mulWkp0L V hV.isBC (wkpLowerOrder1D 0 2 (by omega) u₀)) -
        helmholtzResolvent1D 1 one_pos 0 (wkpLowerOrder1D 0 2 (by omega) (u₁ - u₀)) := by
      change (waveSkewOp 2 (WithLp.toLp 2 (u₀, u₁)) -
          wavePotOp 0 (mulWkp0L V hV.isBC) (WithLp.toLp 2 (u₀, u₁)) +
          waveDampOp 0 (WithLp.toLp 2 (u₀, u₁))).snd = _
      rw [WithLp.add_snd, WithLp.sub_snd, waveSkewOp_snd, wavePotOp_snd, waveDampOp_snd,
        WithLp.toLp_fst, WithLp.toLp_snd]
      module
    rw [hu_tt0, map_sub, map_add, map_neg, helmholtzOp1D_helmholtzResolvent1D,
      helmholtzOp1D_helmholtzResolvent1D, helmholtzOp1D_apply, one_smul] at hzero
    have hL : Wkp.lowerOrder 0 (Wkp.lowerOrder 1 u₀) = wkpLowerOrder1D 0 2 (by omega) u₀ :=
      wkpValue1D_injective 0 (by
        rw [wkpValue1D_lowerOrder, wkpValue1D_lowerOrder, wkpValue1D_wkpLowerOrder1D])
    have hV_id : mulWkp0L V hV.isBC (wkpLowerOrder1D 0 2 (by omega) u₀) =
        wkpLowerOrder1D 0 2 (by omega) u₀ := by
      rw [mulWkp0L_const_one_eq_id, ContinuousLinearMap.id_apply]
    rw [hV_id, hL] at hzero
    have hsimp : (2 : ℝ) • wkpLowerOrder1D 0 2 (by omega) u₀ = 0 := by
      rw [two_smul]
      simp only [u₁, zero_sub, map_neg, sub_neg_eq_add, map_zero, add_zero] at hzero
      abel_nf at hzero ⊢
      exact hzero
    have hval := congrArg (wkpValue1D 0) hsimp
    rw [map_smul, wkpValue1D_wkpLowerOrder1D, map_zero, smul_eq_zero] at hval
    rcases hval with h2 | h0
    · norm_num at h2
    · exact gaussianWkp_ne_zero 2 (wkpValue1D_injective 2 (by rw [map_zero]; exact h0))

end Papers.arxiv_2412_03091
