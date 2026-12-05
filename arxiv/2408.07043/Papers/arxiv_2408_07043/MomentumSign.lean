/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hong, "On local energy decay for
   solutions to the b-family of peakon equations", arXiv:2408.07043v1,
   https://arxiv.org/abs/2408.07043v1, DOI: https://doi.org/10.1016/j.na.2024.113739. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07043.MomentumMollifier

import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.ODE.Gronwall

/-!
# Sign Preservation of Momentum for `H²(ℝ)` Solutions of the `b`-Family

This file proves under standard Lean axioms that any global `H²(ℝ)` weak solution
`u ∈ C([0, ∞); H²(ℝ))` of the `b`-family equation `\eqref{bfam}` preserves initial nonnegativity
(`0 ≤ᵐ m(0) ⟹ 0 ≤ᵐ m(t)`) and initial nonpositivity (`m(0) ≤ᵐ 0 ⟹ m(t) ≤ᵐ 0`) of the momentum
`m = u - u''` for all `t ≥ 0`.

The proof controls the spatial Friedrichs commutator using the Morrey `C^{0,1/2}` regularity of `u'`
and the vanishing `L²(ℝ)` norm `‖kernelK n ⋆ m‖_{L²} → 0` proved in `MomentumMollifier`, then
differentiates `‖min (m_n s) 0‖_{L²}²` and closes by `TauCeti.le_mul_exp_of_le_add_mul_integral`.
The dual nonpositive result follows by spatial-value reflection `reflectH2` and
`isWeakBFamilySolution_reflectH1`.

## Main declarations

* `Papers.«arxiv-2408.07043».h2Momentum_ae_nonneg_of_initial`
* `Papers.«arxiv-2408.07043».h2Momentum_ae_nonpos_of_initial`

## Source correspondence

* `preprint.tex`: Section 1 (`\eqref{cons-bfam}`, lines 236–240),
  Section 4 (`TH1`), and Section 5 (`TH4`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric RealLineHelmholtz Set TauCeti
open scoped Convolution ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2408_07043

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

private lemma finrank_real_lt_two : (Module.finrank ℝ ℝ : ℝ≥0) < (2 : ℝ≥0) := by simp

/-! ### Friedrichs commutator and `L²(ℝ)` vanishing -/

private def commLp (b : ℝ) (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  mollifyMomentumTimeDerivLp b n v +
    (lpInftyMulL2 (h2ToLInftyL v)
        (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume (h2Momentum v)) +
      b • lpInftyMulL2 (h2DerivToLInftyL v) (mollifyMomentumLp n v))

private lemma continuous_commLp (b : ℝ) (n : ℕ) : Continuous (commLp b n) := by
  have h1 : Continuous fun v : Wkp (volume : Measure ℝ) ⊤ 2 2 ↦
      lpInftyMulL2 (h2ToLInftyL v)
        (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume (h2Momentum v)) :=
    lpInftyMulL2.continuous₂.comp
      (h2ToLInftyL.continuous.prodMk
        ((convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume).continuous.comp
          continuous_h2Momentum))
  have h2 : Continuous fun v : Wkp (volume : Measure ℝ) ⊤ 2 2 ↦
      b • lpInftyMulL2 (h2DerivToLInftyL v) (mollifyMomentumLp n v) :=
    Continuous.const_smul
      (lpInftyMulL2.continuous₂.comp
        (h2DerivToLInftyL.continuous.prodMk (continuous_mollifyMomentumLp n))) b
  exact (continuous_mollifyMomentumTimeDerivLp b n).add (h1.add h2)

private lemma convolution_eq_integral_sub' {k f : ℝ → ℝ} (x : ℝ) :
    (k ⋆[lsmul ℝ ℝ, volume] f) x = ∫ y : ℝ, k (x - y) * f y := by
  rw [convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun z ↦ k z * f (x - z)) volume x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [sub_sub_cancel]

private lemma ae_eq_morreyRepresentative_h2ToH1L (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two =ᵐ[volume]
      (h2ToLInftyL v : ℝ → ℝ) := by
  have h1 := W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
    (h2ToH1L v) finrank_real_lt_two
  have h2 : (h2ValueL v : ℝ → ℝ) =ᵐ[volume]
      W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two := by
    refine h1.mono fun y hy ↦ ?_
    change (W1p.value (h2ToH1L v) : ℝ → ℝ) y = _ at hy
    rwa [← coeFn_h1ValueL (h2ToH1L v) y, ← h2ValueL_apply v] at hy
  exact h2.symm.trans (h2ToLInftyL_ae_eq v).symm

private lemma ae_eq_morreyRepresentative_h2DerivToH1L (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two =ᵐ[volume]
      (h2DerivToLInftyL v : ℝ → ℝ) := by
  have h1 := W1p.value_ae_eq_morreyRepresentative (mu := (volume : Measure ℝ)) (p := (2 : ℝ≥0))
    (h2DerivToH1L v) finrank_real_lt_two
  have h2 : (h2DerivL v : ℝ → ℝ) =ᵐ[volume]
      W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two := by
    refine h1.mono fun y hy ↦ ?_
    change (W1p.value (h2DerivToH1L v) : ℝ → ℝ) y = _ at hy
    rwa [← coeFn_h1ValueL (h2DerivToH1L v) y, h1ValueL_h2DerivToH1L] at hy
  exact h2.symm.trans (h2DerivToLInftyL_ae_eq v).symm

private def k1 (n : ℕ) (z : ℝ) : ℝ := |z| * |deriv (rho n) z|

private lemma continuous_k1 (n : ℕ) : Continuous (k1 n) :=
  continuous_abs.mul (continuous_deriv_rho n).abs

private lemma hasCompactSupport_k1 (n : ℕ) : HasCompactSupport (k1 n) :=
  (hasCompactSupport_deriv_rho n).abs.mul_left

private lemma integrable_k1 (n : ℕ) : Integrable (k1 n) volume :=
  (continuous_k1 n).integrable_of_hasCompactSupport (hasCompactSupport_k1 n)

private lemma eLpNorm_k1_one (n : ℕ) :
    eLpNorm (k1 n) 1 volume = ENNReal.ofReal (∫ w : ℝ, k1 0 w) := by
  have hnn : ∀ z : ℝ, 0 ≤ k1 n z := fun z ↦ mul_nonneg (abs_nonneg z) (abs_nonneg _)
  have heq : ∫ z : ℝ, ‖k1 n z‖ = ∫ w : ℝ, k1 0 w := by
    set S : ℝ := (n : ℝ) + 1
    have hS : 0 < S := by positivity
    have hsc : ∀ z : ℝ, ‖k1 n z‖ = S * k1 0 (S * z) := fun z ↦ by
      rw [Real.norm_of_nonneg (hnn z), k1, k1, deriv_rho_scaling n z, abs_mul,
        abs_of_pos (sq_pos_of_pos hS)]
      have hab : S * |z| = |S * z| := by rw [abs_mul, abs_of_pos hS]
      calc |z| * (S ^ 2 * |deriv (rho 0) (S * z)|)
          = S * ((S * |z|) * |deriv (rho 0) (S * z)|) := by ring
        _ = S * (|S * z| * |deriv (rho 0) (S * z)|) := by rw [hab]
    simp_rw [hsc]
    rw [integral_const_mul]
    have hm := Measure.integral_comp_smul_of_nonneg (μ := volume) (k1 0) S (hR := hS.le)
    simp only [Module.finrank_self, pow_one, smul_eq_mul] at hm
    rw [hm, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul]
  have h1 : (fun z : ℝ ↦ ‖k1 n z‖ₑ) = fun z ↦ ENNReal.ofReal ‖k1 n z‖ := funext fun z ↦ by
    rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  rw [eLpNorm_one_eq_lintegral_eNorm (continuous_k1 n).aestronglyMeasurable, h1,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_k1 n).norm (.of_forall fun _ ↦ norm_nonneg _),
    heq]

private def R1_fn (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) : ℝ :=
  let uRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two
  let vRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  let m : ℝ → ℝ := (h2Momentum v : ℝ → ℝ)
  uRep x * (deriv (rho n) ⋆[lsmul ℝ ℝ, volume] m) x -
    (deriv (rho n) ⋆[lsmul ℝ ℝ, volume] (fun y ↦ uRep y * m y)) x -
    vRep x * ((fun z : ℝ ↦ z * deriv (rho n) z) ⋆[lsmul ℝ ℝ, volume] m) x

private def R2_fn (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) (x : ℝ) : ℝ :=
  let vRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  let m : ℝ → ℝ := (h2Momentum v : ℝ → ℝ)
  (rho n ⋆[lsmul ℝ ℝ, volume] (fun y ↦ vRep y * m y)) x -
    vRep x * (rho n ⋆[lsmul ℝ ℝ, volume] m) x

private lemma continuous_R1_fn (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Continuous (R1_fn n v) := by
  let uRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two
  let vRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  have hu_c := W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two
  have hv_c :=
    W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  have hm_loc : LocallyIntegrable (h2Momentum v : ℝ → ℝ) volume :=
    (Lp.memLp (h2Momentum v)).locallyIntegrable one_le_two
  have hum_loc : LocallyIntegrable (fun y : ℝ ↦ uRep y * h2Momentum v y) volume :=
    ((Lp.memLp (lpInftyMulL2 (h2ToLInftyL v) (h2Momentum v))).ae_eq
      ((lpInftyMulL2_ae (h2ToLInftyL v) (h2Momentum v)).trans
        ((ae_eq_morreyRepresentative_h2ToH1L v).symm.mul .rfl))).locallyIntegrable one_le_two
  have hc1 := (hasCompactSupport_deriv_rho n).continuous_convolution_left (lsmul ℝ ℝ)
    (continuous_deriv_rho n) hm_loc
  have hc2 := (hasCompactSupport_deriv_rho n).continuous_convolution_left (lsmul ℝ ℝ)
    (continuous_deriv_rho n) hum_loc
  have hc3 := ((hasCompactSupport_deriv_rho n).mul_left).continuous_convolution_left (lsmul ℝ ℝ)
    (continuous_id.mul (continuous_deriv_rho n)) hm_loc
  exact ((hu_c.mul hc1).sub hc2).sub (hv_c.mul hc3)

private lemma continuous_R2_fn (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    Continuous (R2_fn n v) := by
  let vRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  have hv_c :=
    W1p.continuous_morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  have hm_loc : LocallyIntegrable (h2Momentum v : ℝ → ℝ) volume :=
    (Lp.memLp (h2Momentum v)).locallyIntegrable one_le_two
  have hvm_loc : LocallyIntegrable (fun y : ℝ ↦ vRep y * h2Momentum v y) volume :=
    ((Lp.memLp (lpInftyMulL2 (h2DerivToLInftyL v) (h2Momentum v))).ae_eq
      ((lpInftyMulL2_ae (h2DerivToLInftyL v) (h2Momentum v)).trans
        ((ae_eq_morreyRepresentative_h2DerivToH1L v).symm.mul .rfl))).locallyIntegrable
      one_le_two
  have hc1 := (hasCompactSupport_rho n).continuous_convolution_left (lsmul ℝ ℝ)
    (continuous_rho n) hvm_loc
  have hc2 := (hasCompactSupport_rho n).continuous_convolution_left (lsmul ℝ ℝ)
    (continuous_rho n) hm_loc
  exact hc1.sub (hv_c.mul hc2)

private lemma commLp_sub_T3_ae (b : ℝ) (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    ((commLp b n v - lpInftyMulL2 (h2DerivToLInftyL v)
        (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume (h2Momentum v)) :
      Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume] fun x ↦ R1_fn n v x - (b - 1) * R2_fn n v x := by
  let f1 := lpInftyMulL2 (h2ToLInftyL v) (h2Momentum v)
  let f2 := lpInftyMulL2 (h2DerivToLInftyL v) (h2Momentum v)
  let D_m := convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume (h2Momentum v)
  let M_m := mollifyMomentumLp n v
  let K_m := convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume (h2Momentum v)
  let T3 := lpInftyMulL2 (h2DerivToLInftyL v) K_m
  let uRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two
  let vRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  let m : ℝ → ℝ := (h2Momentum v : ℝ → ℝ)
  have hconv_ae (k : ℝ → ℝ) (hk : Integrable k volume) (g : Lp ℝ 2 (volume : Measure ℝ)) :
      (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) k volume g : ℝ → ℝ) =ᵐ[volume]
        k ⋆[lsmul ℝ ℝ, volume] (g : ℝ → ℝ) := by
    have hcon : convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) k volume g =
        convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) k volume ((Lp.memLp g).toLp (g : ℝ → ℝ)) := by
      rw [Lp.toLp_coeFn]
    rw [hcon]
    exact convolutionLp_ae_eq_convolution (by norm_num) hk (Lp.memLp g)
  have hf1_eq : (deriv (rho n) ⋆[lsmul ℝ ℝ, volume] (f1 : ℝ → ℝ)) =
      deriv (rho n) ⋆[lsmul ℝ ℝ, volume] (fun y ↦ uRep y * m y) := by
    ext x; rw [convolution_eq_integral_sub' x, convolution_eq_integral_sub' x]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (h2ToLInftyL v) (h2Momentum v),
      ae_eq_morreyRepresentative_h2ToH1L v] with y hf1 hu
    dsimp only [f1, m, uRep]; rw [hf1, ← hu]
  have hf2_eq : (rho n ⋆[lsmul ℝ ℝ, volume] (f2 : ℝ → ℝ)) =
      rho n ⋆[lsmul ℝ ℝ, volume] (fun y ↦ vRep y * m y) := by
    ext x; rw [convolution_eq_integral_sub' x, convolution_eq_integral_sub' x]
    refine integral_congr_ae ?_
    filter_upwards [lpInftyMulL2_ae (h2DerivToLInftyL v) (h2Momentum v),
      ae_eq_morreyRepresentative_h2DerivToH1L v] with y hf2 hv
    dsimp only [f2, m, vRep]; rw [hf2, ← hv]
  have hKm_split : ∀ x : ℝ, (kernelK n ⋆[lsmul ℝ ℝ, volume] m) x =
      (rho n ⋆[lsmul ℝ ℝ, volume] m) x +
        ((fun z : ℝ ↦ z * deriv (rho n) z) ⋆[lsmul ℝ ℝ, volume] m) x := by
    intro x
    rw [convolution_eq_integral_sub' x, convolution_eq_integral_sub' x,
      convolution_eq_integral_sub' x]
    have hi1 : Integrable (fun y : ℝ ↦ rho n (x - y) * m y) volume :=
      (((continuous_rho n).memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞))
        (hasCompactSupport_rho n)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul (Lp.memLp (h2Momentum v))
    have hi2 : Integrable (fun y : ℝ ↦ ((x - y) * deriv (rho n) (x - y)) * m y) volume :=
      (((continuous_id.mul (continuous_deriv_rho n)).memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞))
        ((hasCompactSupport_deriv_rho n).mul_left)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul (Lp.memLp (h2Momentum v))
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [kernelK_def]; ring
  filter_upwards [Lp.coeFn_sub (commLp b n v) T3,
    Lp.coeFn_add (mollifyMomentumTimeDerivLp b n v)
      (lpInftyMulL2 (h2ToLInftyL v) D_m + b • lpInftyMulL2 (h2DerivToLInftyL v) M_m),
    Lp.coeFn_sub (-(convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume f1))
      ((b - 1) • convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume f2),
    Lp.coeFn_neg (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume f1),
    Lp.coeFn_smul (b - 1) (convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (rho n) volume f2),
    Lp.coeFn_add (lpInftyMulL2 (h2ToLInftyL v) D_m) (b • lpInftyMulL2 (h2DerivToLInftyL v) M_m),
    Lp.coeFn_smul b (lpInftyMulL2 (h2DerivToLInftyL v) M_m),
    lpInftyMulL2_ae (h2ToLInftyL v) D_m,
    lpInftyMulL2_ae (h2DerivToLInftyL v) M_m,
    lpInftyMulL2_ae (h2DerivToLInftyL v) K_m,
    ae_eq_morreyRepresentative_h2ToH1L v,
    ae_eq_morreyRepresentative_h2DerivToH1L v,
    hconv_ae (deriv (rho n)) (integrable_deriv_rho n) f1,
    hconv_ae (rho n) (integrable_rho n) f2,
    hconv_ae (deriv (rho n)) (integrable_deriv_rho n) (h2Momentum v),
    mollifyMomentumLp_ae_convolution n v,
    hconv_ae (kernelK n) (integrable_kernelK n) (h2Momentum v)] with
    x hsub hadd1 hm_sub hm_neg hm_sm hadd2 hsm_b huD hvM hvK hu_ae hv_ae
    hcf1 hcf2 hcDm hcMm hcKm
  have hsub' : ((commLp b n v - T3 : Lp ℝ 2 volume) : ℝ → ℝ) x =
      (commLp b n v : ℝ → ℝ) x - T3 x := by rw [hsub, Pi.sub_apply]
  have hcomm : (commLp b n v : ℝ → ℝ) x = mollifyMomentumTimeDerivLp b n v x +
      (lpInftyMulL2 (h2ToLInftyL v) D_m x + b * lpInftyMulL2 (h2DerivToLInftyL v) M_m x) := by
    unfold commLp
    rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hsm_b, Pi.smul_apply, smul_eq_mul]
  change ((commLp b n v - T3 : Lp ℝ 2 volume) : ℝ → ℝ) x = _
  rw [hsub', hcomm, mollifyMomentumTimeDerivLp_def, hm_sub, Pi.sub_apply, hm_neg, Pi.neg_apply,
    hm_sm, Pi.smul_apply, smul_eq_mul, huD, hvM, hvK, ← hu_ae, ← hv_ae, hcf1, hcf2, hcDm,
    hcMm, hcKm, hf1_eq, hf2_eq, hKm_split x]
  dsimp only [R1_fn, R2_fn, uRep, vRep, m]
  ring

private lemma exists_const_norm_commLp_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : ℝ) (n : ℕ) (v : Wkp (volume : Measure ℝ) ⊤ 2 2),
      ‖commLp b n v‖ ≤
        C * (1 + |b - 1|) * ‖h2SecondDerivL v‖ * ‖h2Momentum v‖ *
            ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
          ‖h2DerivToLInftyL v‖ *
            ‖convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume (h2Momentum v)‖ := by
  obtain ⟨Ct, hCt0, hCt⟩ := exists_const_morreyRepresentative_h2ToH1L_taylor_le
  obtain ⟨Cs, hCs0, hCs⟩ := exists_const_morreyRepresentative_h2DerivToH1L_sub_le
  let K1_int : ℝ := ∫ w : ℝ, k1 0 w
  have hK1_nn : 0 ≤ K1_int := integral_nonneg fun w ↦ mul_nonneg (abs_nonneg w) (abs_nonneg _)
  refine ⟨max (Ct * K1_int) Cs, le_max_of_le_right hCs0, fun b n v ↦ ?_⟩
  let uRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2ToH1L v) finrank_real_lt_two
  let vRep := W1p.morreyRepresentative (p := (2 : ℝ≥0)) (h2DerivToH1L v) finrank_real_lt_two
  let m : ℝ → ℝ := (h2Momentum v : ℝ → ℝ)
  let K_m := convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume (h2Momentum v)
  let T3 := lpInftyMulL2 (h2DerivToLInftyL v) K_m
  have hT3_norm : ‖T3‖ ≤ ‖h2DerivToLInftyL v‖ * ‖K_m‖ := norm_lpInftyMulL2_le _ _
  have hlsmul_le : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_one.mpr <| opNorm_le_bound _ zero_le_one fun a ↦ ?_
    simpa only [one_mul] using opNorm_le_bound _ (norm_nonneg a) fun c ↦ by simp
  have hm_norm_eLp : eLpNorm (fun y : ℝ ↦ ‖m y‖) 2 volume = ‖h2Momentum v‖ₑ := by
    rw [eLpNorm_norm m (Lp.aestronglyMeasurable (h2Momentum v)), ← Lp.eNorm_def]
  have hR1_pt : ∀ x : ℝ, |R1_fn n v x| ≤
      Ct * ‖h2SecondDerivL v‖ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
        (k1 n ⋆[lsmul ℝ ℝ, volume] fun y : ℝ ↦ ‖m y‖) x := by
    intro x
    have hi1 : Integrable (fun y : ℝ ↦ uRep x * (deriv (rho n) (x - y) * m y)) volume :=
      (((continuous_deriv_rho n).memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞))
        (hasCompactSupport_deriv_rho n)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul (Lp.memLp (h2Momentum v))
        |>.const_mul _
    have hi2 : Integrable (fun y : ℝ ↦ deriv (rho n) (x - y) * (uRep y * m y)) volume := by
      have hm2 : MemLp (fun y : ℝ ↦ uRep y * m y) 2 volume :=
        (Lp.memLp (lpInftyMulL2 (h2ToLInftyL v) (h2Momentum v))).ae_eq
          ((lpInftyMulL2_ae (h2ToLInftyL v) (h2Momentum v)).trans
            ((ae_eq_morreyRepresentative_h2ToH1L v).symm.mul .rfl))
      exact (((continuous_deriv_rho n).memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞))
        (hasCompactSupport_deriv_rho n)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul hm2
    have hi3 : Integrable (fun y : ℝ ↦ vRep x * (((x - y) * deriv (rho n) (x - y)) * m y)) volume :=
      (((continuous_id.mul (continuous_deriv_rho n)).memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞))
        ((hasCompactSupport_deriv_rho n).mul_left)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul (Lp.memLp (h2Momentum v))
        |>.const_mul _
    have hi_k1 : Integrable (fun y : ℝ ↦ k1 n (x - y) * ‖m y‖) volume :=
      (((continuous_k1 n).memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞))
        (hasCompactSupport_k1 n)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul (Lp.memLp (h2Momentum v)).norm
    have hR1_eq : R1_fn n v x = ∫ y : ℝ,
        deriv (rho n) (x - y) * (uRep x - uRep y - vRep x * (x - y)) * m y := by
      dsimp only [R1_fn]
      rw [convolution_eq_integral_sub' x, convolution_eq_integral_sub' x,
        convolution_eq_integral_sub' x, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub hi1 hi2]
      have hsub12 : (fun y : ℝ ↦ uRep x * (deriv (rho n) (x - y) * m y)) -
          (fun y : ℝ ↦ deriv (rho n) (x - y) * (uRep y * m y)) =
          fun y : ℝ ↦ uRep x * (deriv (rho n) (x - y) * m y) -
            deriv (rho n) (x - y) * (uRep y * m y) := rfl
      rw [← hsub12, ← integral_sub (hi1.sub hi2) hi3]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [Pi.sub_apply]; ring
    rw [hR1_eq, convolution_eq_integral_sub' x, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun y ↦ by rw [Pi.zero_apply]; dsimp only; exact norm_nonneg (_ : ℝ))
      (hi_k1.const_mul _) (.of_forall fun y ↦ ?_))
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases h0 : deriv (rho n) (x - y) = 0
    · simp only [h0, abs_zero, zero_mul, k1, mul_zero]; positivity
    · have hdist : |x - y| ≤ ((n : ℝ) + 1)⁻¹ := abs_le_of_deriv_rho_ne_zero h0
      have hrpow_half : |x - y| ^ (1 / 2 : ℝ) ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1), ← Real.inv_rpow (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) hdist (by norm_num)
      have h32 : |x - y| ^ (3 / 2 : ℝ) = |x - y| * |x - y| ^ (1 / 2 : ℝ) := by
        rcases eq_or_ne |x - y| 0 with hz | hnz
        · simp [hz]
        · have hpos : 0 < |x - y| := lt_of_le_of_ne (abs_nonneg _) hnz.symm
          have hadd : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
          rw [hadd, Real.rpow_add hpos, Real.rpow_one]
      have htay := (hCt v x y).trans (by rw [h32])
      calc |deriv (rho n) (x - y)| * |uRep x - uRep y - vRep x * (x - y)| * |m y|
          ≤ |deriv (rho n) (x - y)| *
              (Ct * ‖h2SecondDerivL v‖ * (|x - y| * |x - y| ^ (1 / 2 : ℝ))) * |m y| := by
            gcongr
        _ ≤ |deriv (rho n) (x - y)| *
              (Ct * ‖h2SecondDerivL v‖ * (|x - y| * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) * |m y| := by
            gcongr
        _ = Ct * ‖h2SecondDerivL v‖ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (k1 n (x - y) * ‖m y‖) := by
            rw [k1, Real.norm_eq_abs]; ring
  have hR2_pt : ∀ x : ℝ, |R2_fn n v x| ≤
      Cs * ‖h2SecondDerivL v‖ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
        (rho n ⋆[lsmul ℝ ℝ, volume] fun y : ℝ ↦ ‖m y‖) x := by
    intro x
    have hi1 : Integrable (fun y : ℝ ↦ rho n (x - y) * (vRep y * m y)) volume := by
      have hm2 : MemLp (fun y : ℝ ↦ vRep y * m y) 2 volume :=
        (Lp.memLp (lpInftyMulL2 (h2DerivToLInftyL v) (h2Momentum v))).ae_eq
          ((lpInftyMulL2_ae (h2DerivToLInftyL v) (h2Momentum v)).trans
            ((ae_eq_morreyRepresentative_h2DerivToH1L v).symm.mul .rfl))
      exact (((continuous_rho n).memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞))
        (hasCompactSupport_rho n)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul hm2
    have hi2 : Integrable (fun y : ℝ ↦ vRep x * (rho n (x - y) * m y)) volume :=
      (((continuous_rho n).memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞))
        (hasCompactSupport_rho n)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul (Lp.memLp (h2Momentum v))
        |>.const_mul _
    have hi_rho : Integrable (fun y : ℝ ↦ rho n (x - y) * ‖m y‖) volume :=
      (((continuous_rho n).memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞))
        (hasCompactSupport_rho n)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)).integrable_mul (Lp.memLp (h2Momentum v)).norm
    have hR2_eq : R2_fn n v x = ∫ y : ℝ, rho n (x - y) * (vRep y - vRep x) * m y := by
      dsimp only [R2_fn]
      rw [convolution_eq_integral_sub' x, convolution_eq_integral_sub' x, ← integral_const_mul,
        ← integral_sub hi1 hi2]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; ring
    rw [hR2_eq, convolution_eq_integral_sub' x, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun y ↦ by rw [Pi.zero_apply]; dsimp only; exact norm_nonneg (_ : ℝ))
      (hi_rho.const_mul _) (.of_forall fun y ↦ ?_))
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases h0 : rho n (x - y) = 0
    · simp only [h0, abs_zero, zero_mul]; positivity
    · have hdist : |x - y| ≤ ((n : ℝ) + 1)⁻¹ := by
        by_contra! hgt
        exact h0 (rho_eq_zero_of_le_abs hgt.le)
      have hrpow_half : |y - x| ^ (1 / 2 : ℝ) ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        rw [abs_sub_comm y x, Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1),
          ← Real.inv_rpow (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) hdist (by norm_num)
      have hsub : |vRep y - vRep x| ≤
          Cs * ‖h2SecondDerivL v‖ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
        (hCs v y x).trans (by gcongr)
      have hnn_rho : 0 ≤ rho n (x - y) := nonneg_rho n (x - y)
      calc |rho n (x - y)| * |vRep y - vRep x| * |m y|
          ≤ rho n (x - y) * (Cs * ‖h2SecondDerivL v‖ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) *
              |m y| := by
            rw [abs_of_nonneg hnn_rho]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hnn_rho) (abs_nonneg _)
        _ = Cs * ‖h2SecondDerivL v‖ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
              (rho n (x - y) * ‖m y‖) := by
            rw [Real.norm_eq_abs]; ring
  have hR1_eLp : eLpNorm (R1_fn n v) 2 volume ≤
      ENNReal.ofReal (Ct * K1_int * ‖h2SecondDerivL v‖ * ‖h2Momentum v‖ *
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
    let c1 := Ct * ‖h2SecondDerivL v‖ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
    have hc1 : 0 ≤ c1 := by positivity
    have hy := eLpNorm_convolution_le (lsmul ℝ ℝ) (μ := volume)
      (continuous_k1 n).aestronglyMeasurable (Lp.aestronglyMeasurable (h2Momentum v)).norm
      (p := 2) one_le_two
    have he1 : eLpNorm (R1_fn n v) 2 volume ≤
        ENNReal.ofReal c1 * eLpNorm (k1 n ⋆[lsmul ℝ ℝ, volume] fun y : ℝ ↦ ‖m y‖) 2 volume := by
      have hconst := eLpNorm_const_smul_le (c := c1)
        (f := k1 n ⋆[lsmul ℝ ℝ, volume] fun y : ℝ ↦ ‖m y‖) (p := 2) (μ := volume)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc1] at hconst
      refine (eLpNorm_mono_real (continuous_R1_fn n v).aestronglyMeasurable fun x ↦ ?_).trans hconst
      have hnn : 0 ≤ (k1 n ⋆[lsmul ℝ ℝ, volume] fun y : ℝ ↦ ‖m y‖) x := by
        rw [convolution_def]
        exact integral_nonneg fun z ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (norm_nonneg _)
      simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc1,
        abs_of_nonneg hnn] using hR1_pt x
    calc eLpNorm (R1_fn n v) 2 volume
        ≤ ENNReal.ofReal c1 * (‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ * eLpNorm (k1 n) 1 volume *
            eLpNorm (fun y : ℝ ↦ ‖m y‖) 2 volume) := he1.trans (mul_le_mul_right hy _)
      _ ≤ ENNReal.ofReal c1 * (1 * ENNReal.ofReal K1_int * ‖h2Momentum v‖ₑ) := by
          rw [eLpNorm_k1_one n, hm_norm_eLp]
          gcongr
      _ = ENNReal.ofReal (Ct * K1_int * ‖h2SecondDerivL v‖ * ‖h2Momentum v‖ *
            ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
          rw [one_mul, ← ofReal_norm, ← ENNReal.ofReal_mul hK1_nn, ← ENNReal.ofReal_mul hc1]
          congr 1; dsimp only [c1]; ring
  have hR2_eLp : eLpNorm (R2_fn n v) 2 volume ≤
      ENNReal.ofReal (Cs * ‖h2SecondDerivL v‖ * ‖h2Momentum v‖ *
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
    let c2 := Cs * ‖h2SecondDerivL v‖ * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))
    have hc2 : 0 ≤ c2 := by positivity
    have hrho_eLp : eLpNorm (rho n) 1 volume = 1 := by
      have h1 : (fun z : ℝ ↦ ‖rho n z‖ₑ) = fun z ↦ ENNReal.ofReal (rho n z) := funext fun z ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (nonneg_rho n z)]
      rw [eLpNorm_one_eq_lintegral_eNorm (continuous_rho n).aestronglyMeasurable, h1,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_rho n) (.of_forall (nonneg_rho n)),
        integral_rho n, ENNReal.ofReal_one]
    have hy := eLpNorm_convolution_le (lsmul ℝ ℝ) (μ := volume)
      (continuous_rho n).aestronglyMeasurable (Lp.aestronglyMeasurable (h2Momentum v)).norm
      (p := 2) one_le_two
    have he2 : eLpNorm (R2_fn n v) 2 volume ≤
        ENNReal.ofReal c2 * eLpNorm (rho n ⋆[lsmul ℝ ℝ, volume] fun y : ℝ ↦ ‖m y‖) 2 volume := by
      have hconst := eLpNorm_const_smul_le (c := c2)
        (f := rho n ⋆[lsmul ℝ ℝ, volume] fun y : ℝ ↦ ‖m y‖) (p := 2) (μ := volume)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc2] at hconst
      refine (eLpNorm_mono_real (continuous_R2_fn n v).aestronglyMeasurable fun x ↦ ?_).trans hconst
      have hnn : 0 ≤ (rho n ⋆[lsmul ℝ ℝ, volume] fun y : ℝ ↦ ‖m y‖) x := by
        rw [convolution_def]
        exact integral_nonneg fun z ↦ mul_nonneg (nonneg_rho n z) (norm_nonneg _)
      simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc2,
        abs_of_nonneg hnn] using hR2_pt x
    calc eLpNorm (R2_fn n v) 2 volume
        ≤ ENNReal.ofReal c2 * (‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ * eLpNorm (rho n) 1 volume *
            eLpNorm (fun y : ℝ ↦ ‖m y‖) 2 volume) := he2.trans (mul_le_mul_right hy _)
      _ ≤ ENNReal.ofReal c2 * (1 * 1 * ‖h2Momentum v‖ₑ) := by
          rw [hrho_eLp, hm_norm_eLp]; gcongr
      _ = ENNReal.ofReal (Cs * ‖h2SecondDerivL v‖ * ‖h2Momentum v‖ *
            ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
          rw [one_mul, one_mul, ← ofReal_norm, ← ENNReal.ofReal_mul hc2]
          congr 1; dsimp only [c2]; ring
  have hsub_norm : ‖commLp b n v - T3‖ ≤
      max (Ct * K1_int) Cs * (1 + |b - 1|) * ‖h2SecondDerivL v‖ * ‖h2Momentum v‖ *
        ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    have heLp : ‖commLp b n v - T3‖ₑ ≤
        eLpNorm (R1_fn n v) 2 volume + ‖b - 1‖ₑ * eLpNorm (R2_fn n v) 2 volume := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae (commLp_sub_T3_ae b n v)]
      have hsub := eLpNorm_sub_le (f := R1_fn n v) (g := fun x ↦ (b - 1) * R2_fn n v x)
        (p := 2) (μ := volume) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      exact hsub.trans (add_le_add le_rfl
        (eLpNorm_const_smul_le (c := b - 1) (f := R2_fn n v) (p := 2) (μ := volume)))
    have heLp2 : ‖commLp b n v - T3‖ₑ ≤
        ENNReal.ofReal ((Ct * K1_int + |b - 1| * Cs) * ‖h2SecondDerivL v‖ * ‖h2Momentum v‖ *
          ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
      calc ‖commLp b n v - T3‖ₑ
          ≤ ENNReal.ofReal (Ct * K1_int * ‖h2SecondDerivL v‖ * ‖h2Momentum v‖ *
              ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) +
            ENNReal.ofReal |b - 1| * ENNReal.ofReal (Cs * ‖h2SecondDerivL v‖ * ‖h2Momentum v‖ *
              ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
            rw [Real.eNorm_eq_ofReal_abs] at heLp
            exact heLp.trans (add_le_add hR1_eLp (mul_le_mul_right hR2_eLp _))
        _ = ENNReal.ofReal ((Ct * K1_int + |b - 1| * Cs) * ‖h2SecondDerivL v‖ * ‖h2Momentum v‖ *
              ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
            rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
            congr 1; ring
    have htr := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne heLp2
    rw [toReal_eNorm, ENNReal.toReal_ofReal (by positivity)] at htr
    have hmax : Ct * K1_int + |b - 1| * Cs ≤ max (Ct * K1_int) Cs * (1 + |b - 1|) := by
      have h1 : Ct * K1_int ≤ max (Ct * K1_int) Cs := le_max_left _ _
      have h2 : Cs ≤ max (Ct * K1_int) Cs := le_max_right _ _
      nlinarith [abs_nonneg (b - 1)]
    exact htr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmax (norm_nonneg _)) (norm_nonneg _)) (by positivity))
  calc ‖commLp b n v‖
      = ‖(commLp b n v - T3) + T3‖ := by rw [sub_add_cancel]
    _ ≤ ‖commLp b n v - T3‖ + ‖T3‖ := norm_add_le _ _
    _ ≤ max (Ct * K1_int) Cs * (1 + |b - 1|) * ‖h2SecondDerivL v‖ * ‖h2Momentum v‖ *
          ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) + ‖h2DerivToLInftyL v‖ * ‖K_m‖ :=
        add_le_add hsub_norm hT3_norm

private lemma tendsto_integral_norm_commLp_sq {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2} (hu : ContinuousOn u (Ici 0))
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..T, ‖commLp b n (u s)‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_const_norm_commLp_le
  have hsub : Icc 0 T ⊆ Ici 0 := fun _ hx ↦ hx.1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h2SecondDerivL.continuous.comp_continuousOn hu).mono hsub).norm
  obtain ⟨Mm, hMm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_h2Momentum.comp_continuousOn hu).mono hsub).norm
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h2DerivToLInftyL.continuous.comp_continuousOn hu).mono hsub).norm
  let K_bd := ∫ z : ℝ, |kernelK 0 z|
  have hK_nn : 0 ≤ K_bd := integral_nonneg fun z ↦ abs_nonneg _
  let B_unif : ℝ := C * (1 + |b - 1|) * max M₂ 0 * max Mm 0 + max M₁ 0 * (K_bd * max Mm 0)
  have hB_nn : 0 ≤ B_unif := by positivity
  have hpt_bd : ∀ (n : ℕ) (s : ℝ), s ∈ Icc 0 T → ‖commLp b n (u s)‖ ≤ B_unif := by
    intro n s hs
    have hM₂_s : ‖h2SecondDerivL (u s)‖ ≤ M₂ := by
      simpa only [Function.comp_def, Real.norm_eq_abs, abs_norm] using hM₂ s hs
    have hMm_s : ‖h2Momentum (u s)‖ ≤ Mm := by
      simpa only [Function.comp_def, Real.norm_eq_abs, abs_norm] using hMm s hs
    have hM₁_s : ‖h2DerivToLInftyL (u s)‖ ≤ M₁ := by
      simpa only [Function.comp_def, Real.norm_eq_abs, abs_norm] using hM₁ s hs
    have h1 : ‖h2SecondDerivL (u s)‖ ≤ max M₂ 0 := hM₂_s.trans (le_max_left _ _)
    have h2 : ‖h2Momentum (u s)‖ ≤ max Mm 0 := hMm_s.trans (le_max_left _ _)
    have h3 : ‖h2DerivToLInftyL (u s)‖ ≤ max M₁ 0 := hM₁_s.trans (le_max_left _ _)
    have h4 : ‖convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume
        (h2Momentum (u s))‖ ≤ K_bd * max Mm 0 :=
      (norm_convolutionLp_kernelK_le n (h2Momentum (u s))).trans
        (mul_le_mul_of_nonneg_left h2 hK_nn)
    have hinv : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1), ← Real.inv_rpow (by positivity)]
      exact Real.rpow_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num)
    calc ‖commLp b n (u s)‖
        ≤ C * (1 + |b - 1|) * ‖h2SecondDerivL (u s)‖ * ‖h2Momentum (u s)‖ *
            ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
          ‖h2DerivToLInftyL (u s)‖ *
            ‖convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume
              (h2Momentum (u s))‖ := hC b n (u s)
      _ ≤ C * (1 + |b - 1|) * max M₂ 0 * max Mm 0 * 1 +
            max M₁ 0 * (K_bd * max Mm 0) := by
          have hC1 : 0 ≤ C * (1 + |b - 1|) := mul_nonneg hC0 (by positivity)
          gcongr
      _ = B_unif := by ring
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ s in Ioc 0 T, ‖commLp b n (u s)‖ ^ 2)
      atTop (𝓝 (∫ _ in Ioc 0 T, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ B_unif ^ 2) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      exact (((continuous_commLp b n).comp_continuousOn hu).mono hsub).norm.pow 2
        |>.aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [norm_nonneg (commLp b n (u s))])
        (hpt_bd n s (Ioc_subset_Icc_self hs))
    · refine .of_forall fun s ↦ ?_
      have ht1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa only [Function.comp_def, neg_neg] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnat
      have ht2 : Tendsto (fun n : ℕ ↦
          C * (1 + |b - 1|) * ‖h2SecondDerivL (u s)‖ * ‖h2Momentum (u s)‖ *
            ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
          ‖h2DerivToLInftyL (u s)‖ *
            ‖convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (kernelK n) volume
              (h2Momentum (u s))‖) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          (ht1.const_mul _).add
            ((tendsto_norm_convolutionLp_kernelK (h2Momentum (u s))).const_mul _)
      have hsq : Tendsto (fun n : ℕ ↦ ‖commLp b n (u s)‖) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hC b n (u s)) ht2
      simpa only [sq, mul_zero] using hsq.mul hsq
  simp only [integral_zero] at hlim_int
  simpa only [intervalIntegral.integral_of_le hT] using hlim_int

/-! ### Sign preservation theorems -/

/-- **Nonnegativity preservation of momentum**: if `u ∈ C([0, ∞); H²(ℝ))` solves the weak
`b`-family equation and `m(0) ≥ 0` a.e., then `m(t) ≥ 0` a.e. for all `t ≥ 0`. -/
theorem h2Momentum_ae_nonneg_of_initial {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0 : 0 ≤ᵐ[volume] (h2Momentum (u 0) : ℝ → ℝ)) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ᵐ[volume] (h2Momentum (u t) : ℝ → ℝ) := by
  intro T hT
  have hsub : Icc 0 T ⊆ Ici 0 := fun _ hx ↦ hx.1
  obtain ⟨L₁, hL₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((h2DerivToLInftyL.continuous.comp_continuousOn hu).mono hsub).norm
  let K : ℝ := (1 + 2 * |b|) * max L₁ 0 + 1
  have hK : 0 ≤ K := by positivity
  have hgronwall (n : ℕ) : ‖lpMinZero (mollifyMomentumLp n (u T))‖ ^ 2 ≤
      (∫ s in (0 : ℝ)..T, ‖commLp b n (u s)‖ ^ 2) * Real.exp (K * T) := by
    let φ : ℝ → ℝ := fun s ↦ ‖lpMinZero (mollifyMomentumLp n (u s))‖ ^ 2
    have hφ_cont : ContinuousOn φ (Icc 0 T) :=
      (((continuous_lpMinZero.comp (continuous_mollifyMomentumLp n)).norm.pow 2).comp_continuousOn
        hu).mono hsub
    have hφ0 : φ 0 = 0 := by
      have hm_nn : 0 ≤ᵐ[volume] (mollifyMomentumLp n (u 0) : ℝ → ℝ) := by
        filter_upwards [mollifyMomentumLp_ae_convolution n (u 0)] with x hx
        rw [hx, convolution_eq_integral_sub' x]
        exact integral_nonneg_of_ae (hm0.mono fun y hy ↦ mul_nonneg (nonneg_rho n (x - y)) hy)
      have hlz : lpMinZero (mollifyMomentumLp n (u 0)) = 0 := by
        apply Lp.ext
        filter_upwards [lpMinZero_ae (mollifyMomentumLp n (u 0)), hm_nn,
          Lp.coeFn_zero ℝ 2 volume] with x h1 h2 h3
        simp only [Pi.zero_apply] at h2 h3
        rw [h1, min_eq_right h2, h3]
      dsimp only [φ]; rw [hlz, norm_zero, sq, mul_zero]
    have hφ_deriv (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivWithinAt φ (2 * inner ℝ (lpMinZero (mollifyMomentumLp n (u s)))
          (mollifyMomentumTimeDerivLp b n (u s))) (Ici 0) s := by
      have hf := (hasFDerivAt_norm_sq_lpMinZero (mollifyMomentumLp n (u s))).comp_hasDerivWithinAt s
        (hasDerivWithinAt_mollifyMomentumLp hw n hs.1)
      refine hf.congr_deriv ?_
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hφ'_bd (s : ℝ) (hs : s ∈ Icc 0 T) :
        2 * inner ℝ (lpMinZero (mollifyMomentumLp n (u s)))
          (mollifyMomentumTimeDerivLp b n (u s)) ≤
          K * φ s + ‖commLp b n (u s)‖ ^ 2 := by
      let D_m := convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (deriv (rho n)) volume
        (h2Momentum (u s))
      let M_m := mollifyMomentumLp n (u s)
      have hdecomp : mollifyMomentumTimeDerivLp b n (u s) =
          -lpInftyMulL2 (h2ToLInftyL (u s)) D_m -
            b • lpInftyMulL2 (h2DerivToLInftyL (u s)) M_m + commLp b n (u s) := by
        unfold commLp; abel
      have hL1_s0 : ‖h2DerivToLInftyL (u s)‖ ≤ L₁ := by
        simpa only [Function.comp_def, Real.norm_eq_abs, abs_norm] using hL₁ s hs
      have hL1_s : ‖h2DerivToLInftyL (u s)‖ ≤ max L₁ 0 := hL1_s0.trans (le_max_left _ _)
      have ht1 : 2 * inner ℝ (lpMinZero M_m) (-lpInftyMulL2 (h2ToLInftyL (u s)) D_m) ≤
          max L₁ 0 * φ s := by
        rw [two_mul_inner_lpMinZero_transport n (u s)]
        calc inner ℝ (lpMinZero M_m) (lpInftyMulL2 (h2DerivToLInftyL (u s)) (lpMinZero M_m))
            ≤ ‖lpMinZero M_m‖ * ‖lpInftyMulL2 (h2DerivToLInftyL (u s)) (lpMinZero M_m)‖ :=
              real_inner_le_norm _ _
          _ ≤ ‖lpMinZero M_m‖ * (‖h2DerivToLInftyL (u s)‖ * ‖lpMinZero M_m‖) :=
              mul_le_mul_of_nonneg_left (norm_lpInftyMulL2_le _ _) (norm_nonneg _)
          _ = ‖h2DerivToLInftyL (u s)‖ * φ s := by dsimp only [φ, M_m]; ring
          _ ≤ max L₁ 0 * φ s := mul_le_mul_of_nonneg_right hL1_s (sq_nonneg _)
      have ht2_eq : inner ℝ (lpMinZero M_m) (lpInftyMulL2 (h2DerivToLInftyL (u s)) M_m) =
          inner ℝ (lpMinZero M_m) (lpInftyMulL2 (h2DerivToLInftyL (u s)) (lpMinZero M_m)) := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [lpMinZero_ae M_m,
          lpInftyMulL2_ae (h2DerivToLInftyL (u s)) M_m,
          lpInftyMulL2_ae (h2DerivToLInftyL (u s)) (lpMinZero M_m)] with x hmin h1 h2
        simp only [RCLike.inner_apply, conj_trivial]
        rw [h1, h2, hmin]
        rcases le_total (M_m x) 0 with hle | hge
        · rw [min_eq_left hle]
        · rw [min_eq_right hge]; ring
      have ht2 : -(2 * b * inner ℝ (lpMinZero M_m) (lpInftyMulL2 (h2DerivToLInftyL (u s)) M_m)) ≤
          2 * |b| * max L₁ 0 * φ s := by
        rw [ht2_eq]
        have hab : |inner ℝ (lpMinZero M_m)
            (lpInftyMulL2 (h2DerivToLInftyL (u s)) (lpMinZero M_m))| ≤ max L₁ 0 * φ s := by
          calc |inner ℝ (lpMinZero M_m)
                (lpInftyMulL2 (h2DerivToLInftyL (u s)) (lpMinZero M_m))|
              ≤ ‖lpMinZero M_m‖ * ‖lpInftyMulL2 (h2DerivToLInftyL (u s)) (lpMinZero M_m)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ ‖lpMinZero M_m‖ * (‖h2DerivToLInftyL (u s)‖ * ‖lpMinZero M_m‖) :=
                mul_le_mul_of_nonneg_left (norm_lpInftyMulL2_le _ _) (norm_nonneg _)
            _ = ‖h2DerivToLInftyL (u s)‖ * φ s := by dsimp only [φ, M_m]; ring
            _ ≤ max L₁ 0 * φ s := mul_le_mul_of_nonneg_right hL1_s (sq_nonneg _)
        calc -(2 * b * inner ℝ (lpMinZero M_m)
              (lpInftyMulL2 (h2DerivToLInftyL (u s)) (lpMinZero M_m)))
            ≤ |2 * b * inner ℝ (lpMinZero M_m)
              (lpInftyMulL2 (h2DerivToLInftyL (u s)) (lpMinZero M_m))| := neg_le_abs _
          _ = 2 * |b| * |inner ℝ (lpMinZero M_m)
              (lpInftyMulL2 (h2DerivToLInftyL (u s)) (lpMinZero M_m))| := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * |b| * (max L₁ 0 * φ s) := mul_le_mul_of_nonneg_left hab (by positivity)
          _ = 2 * |b| * max L₁ 0 * φ s := by ring
      have ht3 : 2 * inner ℝ (lpMinZero M_m) (commLp b n (u s)) ≤
          φ s + ‖commLp b n (u s)‖ ^ 2 := by
        have hcs : 2 * inner ℝ (lpMinZero M_m) (commLp b n (u s)) ≤
            2 * ‖lpMinZero M_m‖ * ‖commLp b n (u s)‖ := by
          linarith [real_inner_le_norm (lpMinZero M_m) (commLp b n (u s))]
        have hsq : 0 ≤ (‖lpMinZero M_m‖ - ‖commLp b n (u s)‖) ^ 2 := sq_nonneg _
        dsimp only [φ, M_m] at hcs ⊢; linarith
      rw [hdecomp, inner_add_right, inner_sub_right, inner_smul_right]
      linarith
    have hgr_hyp : ∀ r ∈ Icc 0 T,
        φ r ≤ (∫ s in (0 : ℝ)..T, ‖commLp b n (u s)‖ ^ 2) + K * ∫ s in (0 : ℝ)..r, φ s := by
      intro r hr
      let φ' : ℝ → ℝ := fun s ↦ 2 * inner ℝ (lpMinZero (mollifyMomentumLp n (u s)))
        (mollifyMomentumTimeDerivLp b n (u s))
      have hφ'_cont : ContinuousOn φ' (Icc 0 T) := by
        have h1 := (continuous_lpMinZero.comp (continuous_mollifyMomentumLp n)).comp_continuousOn
          (hu.mono hsub)
        have h2 := (continuous_mollifyMomentumTimeDerivLp b n).comp_continuousOn (hu.mono hsub)
        exact continuousOn_const.mul (h1.inner h2)
      have hftc : φ r - φ 0 = ∫ s in (0 : ℝ)..r, φ' s := by
        have hsub_r : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
        have hI : IntervalIntegrable φ' volume 0 r := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
          exact (hφ'_cont.mono hsub_r).integrableOn_Icc
        exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hr.1
          (hφ_cont.mono hsub_r) (fun s hs ↦ (hφ_deriv s (hsub_r (Ioo_subset_Icc_self hs))).mono
            (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hs.1.le))) hI).symm
      have hInt_bd : ∫ s in (0 : ℝ)..r, φ' s ≤
          ∫ s in (0 : ℝ)..r, (K * φ s + ‖commLp b n (u s)‖ ^ 2) := by
        have hsub_r : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
        have hI1 : IntervalIntegrable φ' volume 0 r := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
          exact (hφ'_cont.mono hsub_r).integrableOn_Icc
        have hIc : ContinuousOn (fun s ↦ ‖commLp b n (u s)‖ ^ 2) (Icc 0 T) :=
          (((continuous_commLp b n).comp_continuousOn (hu.mono hsub)).norm.pow 2)
        have hI2 : IntervalIntegrable (fun s ↦ K * φ s + ‖commLp b n (u s)‖ ^ 2) volume 0 r := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
          exact ((continuousOn_const.mul (hφ_cont.mono hsub_r)).add
            (hIc.mono hsub_r)).integrableOn_Icc
        exact intervalIntegral.integral_mono_on hr.1 hI1 hI2 fun s hs ↦ hφ'_bd s (hsub_r hs)
      have hcomm_split : ∫ s in (0 : ℝ)..r, (K * φ s + ‖commLp b n (u s)‖ ^ 2) =
          K * (∫ s in (0 : ℝ)..r, φ s) + ∫ s in (0 : ℝ)..r, ‖commLp b n (u s)‖ ^ 2 := by
        have hsub_r : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
        have hIφ : IntervalIntegrable (fun s ↦ K * φ s) volume 0 r := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
          exact (continuousOn_const.mul (hφ_cont.mono hsub_r)).integrableOn_Icc
        have hIc : IntervalIntegrable (fun s ↦ ‖commLp b n (u s)‖ ^ 2) volume 0 r := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
          exact ((((continuous_commLp b n).comp_continuousOn (hu.mono hsub)).norm.pow 2).mono
            hsub_r).integrableOn_Icc
        rw [intervalIntegral.integral_add hIφ hIc, intervalIntegral.integral_const_mul]
      have hcomm_mono : ∫ s in (0 : ℝ)..r, ‖commLp b n (u s)‖ ^ 2 ≤
          ∫ s in (0 : ℝ)..T, ‖commLp b n (u s)‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hT]
        have hIc_T : IntegrableOn (fun s ↦ ‖commLp b n (u s)‖ ^ 2) (Ioc 0 T) :=
          (((((continuous_commLp b n).comp_continuousOn
            (hu.mono hsub)).norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        exact setIntegral_mono_set hIc_T (.of_forall fun _ ↦ sq_nonneg _)
          (.of_forall fun _ h ↦ Ioc_subset_Ioc_right hr.2 h)
      linarith [hφ0, hftc, hInt_bd, hcomm_split, hcomm_mono]
    simpa only [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK hgr_hyp T
      ⟨hT, le_rfl⟩
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ (∫ s in (0 : ℝ)..T, ‖commLp b n (u s)‖ ^ 2) * Real.exp (K * T)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_integral_norm_commLp_sq hu hT).mul_const (Real.exp (K * T))
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ‖lpMinZero (mollifyMomentumLp n (u T))‖ ^ 2)
      atTop (𝓝 (‖lpMinZero (h2Momentum (u T))‖ ^ 2)) :=
    ((continuous_lpMinZero.tendsto _).comp (tendsto_mollifyMomentumLp (u T))).norm.pow 2
  have hzero : ‖lpMinZero (h2Momentum (u T))‖ ^ 2 = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hgronwall) (sq_nonneg _)
  have hnorm0 : lpMinZero (h2Momentum (u T)) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  filter_upwards [lpMinZero_ae (h2Momentum (u T)),
    (hnorm0 ▸ Lp.coeFn_zero ℝ 2 volume : (lpMinZero (h2Momentum (u T)) : ℝ → ℝ) =ᵐ[volume] 0)] with
    x hmin h0
  have hle : min (h2Momentum (u T) x) 0 = 0 := by
    rw [← hmin]; exact h0
  exact min_eq_right_iff.mp hle

/-- **Nonpositivity preservation of momentum**: if `u ∈ C([0, ∞); H²(ℝ))` solves the weak
`b`-family equation and `m(0) ≤ 0` a.e., then `m(t) ≤ 0` a.e. for all `t ≥ 0`. -/
theorem h2Momentum_ae_nonpos_of_initial {b : ℝ}
    {u : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2}
    (hu : ContinuousOn u (Ici 0))
    (hw : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (u t)))
    (hm0 : (h2Momentum (u 0) : ℝ → ℝ) ≤ᵐ[volume] 0) :
    ∀ t : ℝ, 0 ≤ t → (h2Momentum (u t) : ℝ → ℝ) ≤ᵐ[volume] 0 := by
  let v : ℝ → Wkp (volume : Measure ℝ) ⊤ 2 2 := fun t ↦ reflectH2 (u t)
  have hv_cont : ContinuousOn v (Ici 0) := reflectH2.continuous.comp_continuousOn hu
  have hv_sol : IsWeakBFamilySolution b (fun t ↦ h2ToH1L (v t)) := by
    have heq : (fun t ↦ h2ToH1L (v t)) = fun t ↦ reflectH1 (h2ToH1L (u t)) :=
      funext fun t ↦ h2ToH1L_reflectH2 (u t)
    rw [heq]
    exact isWeakBFamilySolution_reflectH1 hw
  have hv0 : 0 ≤ᵐ[volume] (h2Momentum (v 0) : ℝ → ℝ) := by
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hm0
    filter_upwards [h2Momentum_reflectH2_ae (u 0), hneg] with x hx hmx
    change 0 ≤ h2Momentum (v 0) x
    dsimp only [v]
    rw [hx]
    exact neg_nonneg.mpr hmx
  have hpos := h2Momentum_ae_nonneg_of_initial hv_cont hv_sol hv0
  intro t ht
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (hpos t ht)
  have hrev := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (h2Momentum_reflectH2_ae (u t))
  filter_upwards [hneg, hrev] with x hx hr
  have hx' : 0 ≤ h2Momentum (v t) (-x) := hx
  dsimp only [v] at hx'
  rw [hr, neg_neg] at hx'
  exact neg_nonneg.mp hx'

end Papers.arxiv_2408_07043
