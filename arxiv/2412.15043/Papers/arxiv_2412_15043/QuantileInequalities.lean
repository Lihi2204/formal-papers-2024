/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Grama, Michael Nussbaum, "A functional
   Hungarian construction for sums of independent random variables", arXiv:2412.15043,
   https://arxiv.org/abs/2412.15043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_15043/README.md.
-/

public import Papers.arxiv_2412_15043.MainConstructionProps
public import Papers.arxiv_2412_15043.QuantileWrappers
public import PaperLib.Probability.SakhanenkoQuantile.CramerTilt
public import PaperLib.Probability.SakhanenkoQuantile.Quantile

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Dyadic Block Smoothness and Quantile Inequalities

Formalization of Section 5.4 of Grama and Nussbaum: Sakhanenko membership and
level-`1 ≤ m` smoothness (`Papers.arxiv_2412_15043.lemma_L_B3`), a counterexample showing
smoothness fails at `m = 0` (`Papers.arxiv_2412_15043.lemma_L_B3_m0_counterexample`), and the
root and conditional block quantile inequalities (`Papers.arxiv_2412_15043.lemma_L_B4`,
`Papers.arxiv_2412_15043.lemma_L_B5`).

## Main declarations

* `Papers.arxiv_2412_15043.dyadicBlockIdx_eq_Icc`,
  `Papers.arxiv_2412_15043.card_le_three_mul_filter_even`,
  `Papers.arxiv_2412_15043.blockSourceMeasure_secondMoment`: interval structure, even-index
  density bound (`#S ≤ 3 * #(S.filter Even)`), and second-moment match for block source laws.
* `Papers.arxiv_2412_15043.lemma_L_B3_sakhanenko`, `Papers.arxiv_2412_15043.lemma_L_B3_smooth`,
  `Papers.arxiv_2412_15043.lemma_L_B3`: Sakhanenko sum membership (`m ≤ M`) and smooth
  Sakhanenko sum membership (`1 ≤ m ≤ M`) for `Y_{k, j}^m`.
* `Papers.arxiv_2412_15043.lemma_L_B3_m0_counterexample`: concrete Rademacher counterexample
  showing `IsSmoothSakhanenkoSum` fails at `m = 0` (`J_0^2 = ∅`).
* `Papers.arxiv_2412_15043.lemma_L_B4`, `Papers.arxiv_2412_15043.lemma_L_B5`: root and
  conditional block quantile deviation inequalities.

## Source correspondence

* `main.tex`: Section 5.4, Lemma `\label{L B3}`,
  Lemma `\label{L B4}`, and Lemma `\label{L B5}`.

## Formalization Notes

* In Lemma `\label{L B3}`, the statement lists `m = 0, ..., M`, whereas `J_0^2 = ∅` means that
  at `m = 0` all block summands are the original variables (e.g. Rademacher `±1` variables), so
  the characteristic-function integrability condition `\eqref{Q.3}` (`IsSmoothSakhanenkoSum`)
  genuinely requires `1 ≤ m` (`lemma_L_B3_m0_counterexample`). Both `lemma_L_B4` and `lemma_L_B5`
  remain unaffected: at `m = 0`, `B_{0, 1}^0 ≤ 2 n_min Cmax`, so `c₃ ≤ B_{0, 1}^0` excludes
  `m = 0` in `lemma_L_B4`, while `lemma_L_B5` assumes `k < m` (`1 ≤ m`).
-/

public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Interval Structure, Even-Index Cardinality, and Second Moments -/

section BlockStructure

private lemma dyadicInterval_order_convex' {k j : ℕ} {x y z : ℝ}
    (hx : x ∈ dyadicInterval k j) (hz : z ∈ dyadicInterval k j) (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ dyadicInterval k j := by
  rw [dyadicInterval_def] at hx hz ⊢
  split_ifs at hx hz ⊢ <;> [exact ⟨hx.1.trans hxy, hyz.trans hz.2⟩;
    exact ⟨hx.1.trans_le hxy, hyz.trans hz.2⟩]

/-- Every nonempty dyadic block `I_{k, j}^m` is a contiguous `Finset.Icc` interval `[a, b]`. -/
theorem dyadicBlockIdx_eq_Icc {n M m k j : ℕ} {Cmin r : ℝ} {v : ℕ → ℝ}
    (hnm : 2 ^ (M - m) ≤ n) (hCmin : 0 < Cmin) (hr : 0 < r)
    (hvl : ∀ i ∈ blockIndices n M m, r ^ 2 * Cmin ≤ v (i * 2 ^ (M - m)))
    (hS : (dyadicBlockIdx n M m k j v).Nonempty) :
    dyadicBlockIdx n M m k j v =
      Finset.Icc ((dyadicBlockIdx n M m k j v).min' hS)
        ((dyadicBlockIdx n M m k j v).max' hS) := by
  let S := dyadicBlockIdx n M m k j v
  let a := S.min' hS; let b := S.max' hS
  have ha_J := (mem_dyadicBlockIdx_iff.mp (S.min'_mem hS)).1
  have hb_J := (mem_dyadicBlockIdx_iff.mp (S.max'_mem hS)).1
  have ha1 := (mem_blockIndices_iff.mp ha_J).1
  have hb_nm := (mem_blockIndices_iff.mp hb_J).2
  ext i; rw [Finset.mem_Icc]
  refine ⟨fun hi ↦ ⟨S.min'_le i hi, S.le_max' i hi⟩, fun ⟨hai, hib⟩ ↦ ?_⟩
  have hi_J : i ∈ blockIndices n M m := mem_blockIndices_iff.mpr ⟨ha1.trans hai, hib.trans hb_nm⟩
  have hmono := (blockTimeScale_strictMonoOn hnm hCmin hr hvl).monotoneOn
  exact mem_dyadicBlockIdx_iff.mpr ⟨hi_J, dyadicInterval_order_convex'
    (mem_dyadicBlockIdx_iff.mp (S.min'_mem hS)).2 (mem_dyadicBlockIdx_iff.mp (S.max'_mem hS)).2
    (hmono (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp ha_J).2)
      (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hi_J).2) (blockDesignPoint_mono hai))
    (hmono (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hi_J).2)
      (blockDesignPoint_mem_Icc (mem_blockIndices_iff.mp hb_J).2) (blockDesignPoint_mono hib))⟩

/-- Any integer interval `S = Finset.Icc a b` with `#S ≥ 2` satisfies
`#S ≤ 3 * #(S.filter Even)`. -/
lemma card_le_three_mul_filter_even {S : Finset ℕ} {a b : ℕ}
    (hS : S = Finset.Icc a b) (hcard : 2 ≤ S.card) :
    S.card ≤ 3 * (S.filter Even).card := by
  subst hS
  rw [Nat.card_Icc] at hcard ⊢
  let T := Finset.Icc ((a + 1) / 2) (b / 2)
  have hsub : T.image (fun q ↦ 2 * q) ⊆ (Finset.Icc a b).filter Even := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨q, hq, rfl⟩
    rw [Finset.mem_Icc] at hq
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨q, two_mul q⟩⟩
  have hinj : Function.Injective (fun q : ℕ ↦ 2 * q) := fun _ _ h ↦ by dsimp at h; omega
  have hT_le : T.card ≤ ((Finset.Icc a b).filter Even).card :=
    (Finset.card_image_of_injective T hinj).symm.trans_le (Finset.card_le_card hsub)
  have hT_card : T.card = b / 2 + 1 - (a + 1) / 2 := Nat.card_Icc _ _
  omega

/-- Coordinate and sum second moments of the block smoothed source measure tuple `μ_blk`. -/
theorem blockSourceMeasure_secondMoment
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {Cmin Cmax r lam : ℝ} {n nMin M m k j : ℕ}
    {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hlam : 0 < lam)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hm : m ≤ M) (hk : k ≤ m) (hj : j < 2 ^ k)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hv_eq : ∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P')
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hX_sak : ∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam)
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P) :
    let S := dyadicBlockIdx n M m k j v
    let e := S.orderIsoOfFin rfl
    let μ_blk : Fin S.card → Measure ℝ :=
      fun s ↦ (P'.prod P).map (mainSmoothedElem P' P n M v X N m (e s).1)
    (∀ s : Fin S.card, ∫ x, x ^ 2 ∂(μ_blk s) = v ((e s).1 * 2 ^ (M - m))) ∧
      ∫ x, x ^ 2 ∂(finsetSumLaw μ_blk) = blockVarSum n M m k j v := by
  intro S e μ_blk
  have hvl' i (hi : i ∈ blockIndices n M m) := hvl _ (mem_Icc_of_mem_blockIndices hi)
  have hvu' i (hi : i ∈ blockIndices n M m) := hvu _ (mem_Icc_of_mem_blockIndices hi)
  have hS_pos : 0 < S.card := lt_of_lt_of_le (by norm_num)
    (prop_IMKJ hCmin hC hr hnMin hn hM hm hk hj hvl' hvu')
  let lam₀ : ℝ := min lam (1 / (8 * Real.sqrt (r ^ 2 * Cmax)))
  have hCmax_pos : 0 < Cmax := hCmin.trans_le hC
  have hlam₀_pos : 0 < lam₀ := lt_min hlam (by positivity)
  have hs_coord : ∀ s : Fin S.card,
      HasSakhanenkoCond (μ_blk s) lam₀ ∧ ∫ x, x ^ 2 ∂(μ_blk s) = v ((e s).1 * 2 ^ (M - m)) := by
    intro s
    have hi_J : (e s).1 ∈ blockIndices n M m :=
      dyadicBlockIdx_subset_blockIndices n M m k j v (e s).2
    have hi_Icc : (e s).1 * 2 ^ (M - m) ∈ Finset.Icc 1 n := mem_Icc_of_mem_blockIndices hi_J
    have hmap := map_mainSmoothedElem_eq hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
      hN_indep hN_meas hN_law hm hi_J
    dsimp only [μ_blk]
    rw [hmap]
    by_cases hodd : (e s).1 ∈ blockOddIndices n M m
    · simp only [hodd, ↓reduceIte]
      refine ⟨(hX_sak _ hi_Icc).mono hlam₀_pos (min_le_left _ _), ?_⟩
      rw [integral_map (hX_meas _ hi_Icc).aemeasurable (continuous_pow 2).aestronglyMeasurable,
        ← hv_eq _ hi_Icc]
    · simp only [hodd, ↓reduceIte]
      have hv_pos : 0 < v ((e s).1 * 2 ^ (M - m)) :=
        (by positivity : 0 < r ^ 2 * Cmin).trans_le (hvl _ hi_Icc)
      have hv_ub : v ((e s).1 * 2 ^ (M - m)) ≤ r ^ 2 * Cmax := hvu _ hi_Icc
      have hbd : lam₀ * Real.sqrt ((v ((e s).1 * 2 ^ (M - m))).toNNReal : ℝ) ≤ 1 / 8 := by
        rw [Real.coe_toNNReal _ hv_pos.le]
        have hsq : Real.sqrt (v ((e s).1 * 2 ^ (M - m))) ≤ Real.sqrt (r ^ 2 * Cmax) :=
          Real.sqrt_le_sqrt hv_ub
        calc lam₀ * Real.sqrt (v ((e s).1 * 2 ^ (M - m)))
            ≤ (1 / (8 * Real.sqrt (r ^ 2 * Cmax))) * Real.sqrt (r ^ 2 * Cmax) :=
              mul_le_mul (min_le_right _ _) hsq (Real.sqrt_nonneg _) (by positivity)
          _ = 1 / 8 := by field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < r ^ 2 * Cmax)).ne']
      refine ⟨hasSakhanenkoCond_gaussianReal (Real.toNNReal_pos.mpr hv_pos) hlam₀_pos hbd, ?_⟩
      have hsq :=
        TauCeti.Probability.integral_sq_gaussianReal 0 (v ((e s).1 * 2 ^ (M - m))).toNNReal
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.coe_toNNReal _ hv_pos.le] using hsq
  have hmom : ∀ s : Fin S.card, ∫ x, x ^ 2 ∂(μ_blk s) = v ((e s).1 * 2 ^ (M - m)) :=
    fun s ↦ (hs_coord s).2
  refine ⟨hmom, ?_⟩
  have hsakh : IsSakhanenkoSum μ_blk lam₀ :=
    (isSakhanenkoSum_def _ _).mpr ⟨hlam₀_pos, hS_pos, fun s ↦ (hs_coord s).1⟩
  rw [hsakh.integral_sq_finsetSumLaw]
  simp_rw [hmom]
  rw [blockVarSum_def]
  exact (Fintype.sum_equiv e.toEquiv (fun s ↦ v ((e s).1 * 2 ^ (M - m)))
    (fun i : S ↦ v (i.1 * 2 ^ (M - m))) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort S fun i ↦ v (i * 2 ^ (M - m)))

end BlockStructure

/-! ### Lemma `L B3`: Sakhanenko Membership and Characteristic-Function Smoothness -/

section SmoothnessLemma

private lemma charFun_finsetSumLaw {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (t : ℝ) :
    charFun (finsetSumLaw ν) t = ∏ i : Fin n, charFun (ν i) t := by
  have hcf_e : Continuous (fun u : ℝ ↦ Complex.exp (↑t * ↑u * Complex.I)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  rw [charFun_apply_real, finsetSumLaw_def,
    integral_map (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).aemeasurable
      hcf_e.measurable.aestronglyMeasurable]
  have hprod : (fun x : Fin n → ℝ ↦ Complex.exp (↑t * ↑(∑ i : Fin n, x i) * Complex.I)) =
      fun x ↦ ∏ i : Fin n, Complex.exp (↑t * ↑(x i) * Complex.I) := by
    ext x; push_cast; rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hprod]
  have hind : iIndepFun (fun i (x : Fin n → ℝ) ↦ Complex.exp (↑t * ↑(x i) * Complex.I))
      (Measure.pi ν) :=
    iIndepFun_pi fun i ↦ hcf_e.measurable.aemeasurable
  rw [hind.integral_fun_prod_eq_prod_integral fun i ↦
    (hcf_e.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmp : MeasurePreserving (fun x : Fin n → ℝ ↦ x i) (Measure.pi ν) (ν i) :=
    measurePreserving_eval ν i
  rw [charFun_apply_real, ← hmp.map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hcf_e.measurable.aestronglyMeasurable]

private lemma norm_charFun_tilted_gaussianReal (v₀ : ℝ≥0) (h t : ℝ) :
    ‖charFun ((gaussianReal 0 v₀).tilted (h * ·)) t‖ = Real.exp (-((v₀ : ℝ) * t ^ 2 / 2)) := by
  rw [charFun_apply_real, integral_tilted]
  set Z : ℝ := ∫ x, Real.exp (h * x) ∂gaussianReal 0 v₀
  have hZ : Z = Real.exp ((v₀ : ℝ) * h ^ 2 / 2) := by
    have hm := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := v₀)) h
    simpa only [mgf, id_eq, zero_mul, zero_add] using hm
  have hintegrand : (fun x : ℝ ↦ (Real.exp (h * x) / Z) • Complex.exp (↑t * ↑x * Complex.I)) =
      fun x : ℝ ↦ (Z : ℂ)⁻¹ * Complex.exp ((↑h + ↑t * Complex.I) * (x : ℂ)) := by
    ext x
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul,
      div_eq_mul_inv, mul_comm _ (Z : ℂ)⁻¹, mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [hintegrand, integral_const_mul]
  have hcmgf : (∫ x : ℝ, Complex.exp ((↑h + ↑t * Complex.I) * ↑x) ∂gaussianReal 0 v₀) =
      Complex.exp (↑↑v₀ * (↑h + ↑t * Complex.I) ^ 2 / 2) := by
    have h1 := complexMGF_id_gaussianReal (μ := (0 : ℝ)) (v := v₀) (↑h + ↑t * Complex.I)
    simpa only [complexMGF, id_eq, Complex.ofReal_zero, mul_zero, zero_add] using h1
  rw [hcmgf, hZ, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  have hre : ((↑↑v₀ * (↑h + ↑t * Complex.I) ^ 2 / 2 : ℂ)).re =
      (v₀ : ℝ) * (h ^ 2 - t ^ 2) / 2 := by simp [sq]
  rw [hre]; ring

private lemma lintegral_ofReal_exp_tail {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∫⁻ t in {t : ℝ | ε < |t|}, ENNReal.ofReal (Real.exp (-a * t ^ 2)) ∂volume ≤
      ENNReal.ofReal (1 / (ε * a)) := by
  have hunion : {t : ℝ | ε < |t|} = Ioi ε ∪ Iio (-ε) := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Ioi ε) (Iio (-ε)) := by
    rw [Set.disjoint_left]; intro t ht1 ht2; linarith [ht1.out, ht2.out]
  have hmap_vol : Measure.map (fun t : ℝ ↦ -t) volume = volume := by
    have hneg : (fun t : ℝ ↦ -t) = fun t : ℝ ↦ (-1 : ℝ) * t := by ext t; ring
    rw [hneg, Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]; simp
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioi ε = Iio (-ε) := by
    ext t; simp only [mem_preimage, mem_Ioi, mem_Iio, lt_neg]
  have hsymm : ∫⁻ t in Iio (-ε), ENNReal.ofReal (Real.exp (-a * t ^ 2)) ∂volume =
      ∫⁻ t in Ioi ε, ENNReal.ofReal (Real.exp (-a * t ^ 2)) ∂volume := by
    have h1 := setLIntegral_map (μ := volume)
      (f := fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-a * u ^ 2)))
      (measurableSet_Ioi (a := ε)) (by fun_prop) measurable_neg
    rw [hmap_vol, hpre] at h1
    simpa only [neg_sq] using h1.symm
  rw [hunion, lintegral_union measurableSet_Iio hdisj, hsymm, ← two_mul]
  let g : ℝ → ℝ := fun t ↦ -(1 / (2 * ε * a)) * Real.exp (-a * t ^ 2)
  let g' : ℝ → ℝ := fun t ↦ (t / ε) * Real.exp (-a * t ^ 2)
  have hderiv : ∀ x ∈ Ici ε, HasDerivAt g (g' x) x := fun x _ ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-2 * a * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (-a) using 1; ring
    have hexp := harg.exp
    convert hexp.const_mul (-(1 / (2 * ε * a))) using 1
    dsimp only [g']; field_simp [hε.ne', ha.ne']
  have hg'_nn : ∀ x ∈ Ioi ε, 0 ≤ g' x := fun x hx ↦
    mul_nonneg (div_nonneg (hε.trans hx).le hε.le) (Real.exp_pos _).le
  have htend : Tendsto g atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hmul : Tendsto (fun t : ℝ ↦ (-a) * t ^ 2) atTop atBot :=
      hsq.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa only [g, mul_zero] using hexp.const_mul (-(1 / (2 * ε * a)))
  have hg'_int : IntegrableOn g' (Ioi ε) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nn htend
  have hg'_val : ∫ t in Ioi ε, g' t = 0 - g ε :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htend
  have hpt : ∀ t ∈ Ioi ε, ENNReal.ofReal (Real.exp (-a * t ^ 2)) ≤ ENNReal.ofReal (g' t) :=
    fun t ht ↦ ENNReal.ofReal_le_ofReal <| le_mul_of_one_le_left (Real.exp_pos _).le
      ((one_le_div hε).mpr (mem_Ioi.mp ht).le)
  have hmono : ∫⁻ t in Ioi ε, ENNReal.ofReal (Real.exp (-a * t ^ 2)) ∂volume ≤
      ∫⁻ t in Ioi ε, ENNReal.ofReal (g' t) ∂volume := setLIntegral_mono' measurableSet_Ioi hpt
  have hnn_ae : ∀ᵐ t ∂volume.restrict (Ioi ε), 0 ≤ g' t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hg'_nn t ht
  rw [← ofReal_integral_eq_lintegral_ofReal hg'_int hnn_ae, hg'_val] at hmono
  have hval_le : 0 - g ε ≤ 1 / (2 * ε * a) := by
    dsimp only [g]
    rw [zero_sub, neg_mul, neg_neg]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
        (sq_nonneg ε)))
  have hhalf : ∫⁻ t in Ioi ε, ENNReal.ofReal (Real.exp (-a * t ^ 2)) ∂volume ≤
      ENNReal.ofReal (1 / (2 * ε * a)) := hmono.trans (ENNReal.ofReal_le_ofReal hval_le)
  calc 2 * ∫⁻ t in Ioi ε, ENNReal.ofReal (Real.exp (-a * t ^ 2)) ∂volume
      ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (1 / (2 * ε * a)) := by gcongr
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (1 / (2 * ε * a)) := by rw [ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (1 / (ε * a)) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-- Part 1 of **Lemma B3**: for every `m ≤ M`, `k ≤ m`, `j < 2 ^ k`, the block
source measure tuple belongs to `IsSakhanenkoSum _ lam'`, where
`lam' = min lam (1 / (8 * Real.sqrt Cmax))` is independent of `n, r, m, k, j`. -/
theorem lemma_L_B3_sakhanenko
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {Cmin Cmax r lam : ℝ} {n nMin M m k j : ℕ}
    {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hr1 : r ≤ 1) (hlam : 0 < lam)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hm : m ≤ M) (hk : k ≤ m) (hj : j < 2 ^ k)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hX_sak : ∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam)
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P) :
    let lam' := min lam (1 / (8 * Real.sqrt Cmax))
    let S := dyadicBlockIdx n M m k j v
    let e := S.orderIsoOfFin rfl
    let μ_blk : Fin S.card → Measure ℝ :=
      fun s ↦ (P'.prod P).map (mainSmoothedElem P' P n M v X N m (e s).1)
    IsSakhanenkoSum μ_blk lam' := by
  intro lam' S e μ_blk
  have hvl' i (hi : i ∈ blockIndices n M m) := hvl _ (mem_Icc_of_mem_blockIndices hi)
  have hvu' i (hi : i ∈ blockIndices n M m) := hvu _ (mem_Icc_of_mem_blockIndices hi)
  have hS_pos : 0 < S.card := lt_of_lt_of_le (by norm_num)
    (prop_IMKJ hCmin hC hr hnMin hn hM hm hk hj hvl' hvu')
  have hCmax_pos : 0 < Cmax := hCmin.trans_le hC
  have hlam'_pos : 0 < lam' := lt_min hlam (by positivity)
  refine (isSakhanenkoSum_def _ _).mpr ⟨hlam'_pos, hS_pos, fun s ↦ ?_⟩
  have hi_J : (e s).1 ∈ blockIndices n M m :=
    dyadicBlockIdx_subset_blockIndices n M m k j v (e s).2
  have hi_Icc : (e s).1 * 2 ^ (M - m) ∈ Finset.Icc 1 n := mem_Icc_of_mem_blockIndices hi_J
  have hmap := map_mainSmoothedElem_eq hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
    hN_indep hN_meas hN_law hm hi_J
  dsimp only [μ_blk]
  rw [hmap]
  by_cases hodd : (e s).1 ∈ blockOddIndices n M m
  · simp only [hodd, ↓reduceIte]
    exact (hX_sak _ hi_Icc).mono hlam'_pos (min_le_left _ _)
  · simp only [hodd, ↓reduceIte]
    have hv_pos : 0 < v ((e s).1 * 2 ^ (M - m)) :=
      (by positivity : 0 < r ^ 2 * Cmin).trans_le (hvl _ hi_Icc)
    have hv_ub : v ((e s).1 * 2 ^ (M - m)) ≤ Cmax := by
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      exact (hvu _ hi_Icc).trans (by nlinarith)
    have hbd : lam' * Real.sqrt ((v ((e s).1 * 2 ^ (M - m))).toNNReal : ℝ) ≤ 1 / 8 := by
      rw [Real.coe_toNNReal _ hv_pos.le]
      calc lam' * Real.sqrt (v ((e s).1 * 2 ^ (M - m)))
          ≤ (1 / (8 * Real.sqrt Cmax)) * Real.sqrt Cmax :=
            mul_le_mul (min_le_right _ _) (Real.sqrt_le_sqrt hv_ub)
              (Real.sqrt_nonneg _) (by positivity)
        _ = 1 / 8 := by field_simp [(Real.sqrt_pos.mpr hCmax_pos).ne']
    exact hasSakhanenkoCond_gaussianReal (Real.toNNReal_pos.mpr hv_pos) hlam'_pos hbd

/-- Part 2 of **Lemma B3**: for `1 ≤ m ≤ M`, `k ≤ m`, `j < 2 ^ k`, the block
source measure tuple belongs to `IsSmoothSakhanenkoSum _ lam' mu`, where
`lam' = min lam (1 / (8 * Real.sqrt Cmax))` and `mu = 6 * Cmax / Cmin` are independent of
`n, r, m, k, j`. -/
theorem lemma_L_B3_smooth
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {Cmin Cmax r lam : ℝ} {n nMin M m k j : ℕ}
    {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hr1 : r ≤ 1) (hlam : 0 < lam)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hm1 : 1 ≤ m) (hm : m ≤ M) (hk : k ≤ m) (hj : j < 2 ^ k)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hv_eq : ∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P')
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hX_sak : ∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam)
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P) :
    let lam' := min lam (1 / (8 * Real.sqrt Cmax))
    let mu := 6 * Cmax / Cmin
    let S := dyadicBlockIdx n M m k j v
    let e := S.orderIsoOfFin rfl
    let μ_blk : Fin S.card → Measure ℝ :=
      fun s ↦ (P'.prod P).map (mainSmoothedElem P' P n M v X N m (e s).1)
    IsSmoothSakhanenkoSum μ_blk lam' mu := by
  intro lam' mu S e μ_blk
  have hCmax_pos : 0 < Cmax := hCmin.trans_le hC
  have hmu_pos : 0 < mu := by dsimp only [mu]; positivity
  have hsakh : IsSakhanenkoSum μ_blk lam' := lemma_L_B3_sakhanenko hCmin hC hr hr1 hlam hnMin hn
    hM hm hk hj hvl hvu hX_indep hX_meas hX_sak hN_indep hN_meas hN_law
  have _ : ∀ s, IsProbabilityMeasure (μ_blk s) := hsakh.isProbabilityMeasure_coord
  have hnm : 2 ^ (M - m) ≤ n := two_pow_sub_le_of_hyp hCmin hC hnMin hn hM
  have hvl' i (hi : i ∈ blockIndices n M m) := hvl _ (mem_Icc_of_mem_blockIndices hi)
  have hvu' i (hi : i ∈ blockIndices n M m) := hvu _ (mem_Icc_of_mem_blockIndices hi)
  have hS_ge2 : 2 ≤ S.card := prop_IMKJ hCmin hC hr hnMin hn hM hm hk hj hvl' hvu'
  have hS_ne : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) hS_ge2)
  have hS_icc : S = Finset.Icc (S.min' hS_ne) (S.max' hS_ne) :=
    dyadicBlockIdx_eq_Icc hnm hCmin hr hvl' hS_ne
  have hcard_even : S.card ≤ 3 * (S.filter Even).card :=
    card_le_three_mul_filter_even hS_icc hS_ge2
  let S_even : Finset (Fin S.card) := Finset.univ.filter (fun s ↦ Even (e s).1)
  have hSev_card : S_even.card = (S.filter Even).card := by
    refine Finset.card_bij (fun s _ ↦ (e s).1) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun i hi ↦ ?_)
    · rw [Finset.mem_filter] at hs ⊢; exact ⟨(e s).2, hs.2⟩
    · rw [Finset.mem_filter] at hi
      exact ⟨e.symm ⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi.2⟩,
        by simp⟩
  have hBsq_eq : ∫ x, x ^ 2 ∂finsetSumLaw μ_blk = blockVarSum n M m k j v :=
    (blockSourceMeasure_secondMoment hCmin hC hr hlam hnMin hn hM hm hk hj hvl hvu hv_eq
      hX_indep hX_meas hX_sak hN_indep hN_meas hN_law).2
  have hBsq_pos : 0 < ∫ x, x ^ 2 ∂finsetSumLaw μ_blk := hsakh.integral_sq_finsetSumLaw_pos
  let v_even : ℝ := ∑ s ∈ S_even, v ((e s).1 * 2 ^ (M - m))
  have hv_even_lb : (S_even.card : ℝ) * (r ^ 2 * Cmin) ≤ v_even := by
    calc (S_even.card : ℝ) * (r ^ 2 * Cmin) = ∑ _ ∈ S_even, (r ^ 2 * Cmin) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ S_even, v ((e s).1 * 2 ^ (M - m)) := Finset.sum_le_sum fun s _ ↦
          hvl' _ (dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _ (e s).2)
  have hBsq_ub : blockVarSum n M m k j v ≤ (S.card : ℝ) * (r ^ 2 * Cmax) := by
    calc blockVarSum n M m k j v = ∑ i ∈ S, v (i * 2 ^ (M - m)) := blockVarSum_def _ _ _ _ _ _
      _ ≤ ∑ _ ∈ S, (r ^ 2 * Cmax) := Finset.sum_le_sum fun i hi ↦
          hvu' _ (dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _ hi)
      _ = (S.card : ℝ) * (r ^ 2 * Cmax) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_r : (S.card : ℝ) ≤ 3 * (S_even.card : ℝ) := by
    exact_mod_cast hSev_card ▸ hcard_even
  have ha_le : (∫ x, x ^ 2 ∂finsetSumLaw μ_blk) / mu ≤ v_even / 2 := by
    have hmul : blockVarSum n M m k j v * Cmin ≤ 3 * Cmax * v_even := by
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      calc blockVarSum n M m k j v * Cmin
          ≤ ((S.card : ℝ) * (r ^ 2 * Cmax)) * Cmin :=
            mul_le_mul_of_nonneg_right hBsq_ub hCmin.le
        _ ≤ ((3 * (S_even.card : ℝ)) * (r ^ 2 * Cmax)) * Cmin := by
            gcongr
        _ = 3 * Cmax * ((S_even.card : ℝ) * (r ^ 2 * Cmin)) := by ring
        _ ≤ 3 * Cmax * v_even := mul_le_mul_of_nonneg_left hv_even_lb (by positivity)
    rw [hBsq_eq]
    dsimp only [mu]
    rw [div_le_div_iff₀ hmu_pos (by norm_num)]
    calc blockVarSum n M m k j v * 2
        = 2 * (blockVarSum n M m k j v * Cmin) / Cmin := by field_simp [hCmin.ne']
      _ ≤ 2 * (3 * Cmax * v_even) / Cmin := by
          gcongr
      _ = v_even * (6 * Cmax / Cmin) := by ring
  let a : ℝ := (∫ x, x ^ 2 ∂finsetSumLaw μ_blk) / mu
  have ha_pos : 0 < a := div_pos hBsq_pos hmu_pos
  refine IsSmoothSakhanenkoSum.of_charFun_bound_all hsakh hmu_pos fun ε hε h hh ↦ ?_
  have hcf_tilt : ∀ t : ℝ, ‖charFun ((finsetSumLaw μ_blk).tilted (h * ·)) t‖ ≤
      Real.exp (-a * t ^ 2) := fun t ↦ by
    have hprob_t (s : Fin S.card) : IsProbabilityMeasure ((μ_blk s).tilted (h * ·)) :=
      isProbabilityMeasure_tilted ((hsakh.cond s).integrable_exp_mul hh)
    rw [tilted_finsetSumLaw hsakh hh, charFun_finsetSumLaw, norm_prod]
    have hfac_even : ∀ s ∈ S_even, ‖charFun ((μ_blk s).tilted (h * ·)) t‖ =
        Real.exp (-(v ((e s).1 * 2 ^ (M - m)) * t ^ 2 / 2)) := fun s hs ↦ by
      have hi_J : (e s).1 ∈ blockIndices n M m :=
        dyadicBlockIdx_subset_blockIndices n M m k j v (e s).2
      have hnot_odd : (e s).1 ∉ blockOddIndices n M m := by
        intro hmem
        rcases mem_blockOddIndices_iff.mp hmem with ⟨_, hm0 | hodd⟩
        · omega
        · exact (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hs).2) hodd
      have hmap := map_mainSmoothedElem_eq hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
        hN_indep hN_meas hN_law hm hi_J
      have hmu_eq : μ_blk s = gaussianReal 0 (v ((e s).1 * 2 ^ (M - m))).toNNReal := by
        dsimp only [μ_blk]; rw [hmap, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_odd)]
      have hv_nn : 0 ≤ v ((e s).1 * 2 ^ (M - m)) :=
        (by positivity : 0 < r ^ 2 * Cmin).le.trans (hvl' _ hi_J)
      rw [hmu_eq, norm_charFun_tilted_gaussianReal, Real.coe_toNNReal _ hv_nn]
    have hsplit : ∏ s : Fin S.card, ‖charFun ((μ_blk s).tilted (h * ·)) t‖ =
        (∏ s ∈ S_even, ‖charFun ((μ_blk s).tilted (h * ·)) t‖) *
          ∏ s ∈ Finset.univ.filter (fun s ↦ ¬ Even (e s).1),
            ‖charFun ((μ_blk s).tilted (h * ·)) t‖ :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s ↦ Even (e s).1) _).symm
    rw [hsplit]
    have hodd_le : ∏ s ∈ Finset.univ.filter (fun s ↦ ¬ Even (e s).1),
        ‖charFun ((μ_blk s).tilted (h * ·)) t‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ norm_charFun_le_one _
    have heven_eq : ∏ s ∈ S_even, ‖charFun ((μ_blk s).tilted (h * ·)) t‖ =
        Real.exp (-(v_even * t ^ 2 / 2)) := by
      rw [Finset.prod_congr rfl hfac_even, ← Real.exp_sum]
      congr 1
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    calc (∏ s ∈ S_even, ‖charFun ((μ_blk s).tilted (h * ·)) t‖) *
            ∏ s ∈ Finset.univ.filter (fun s ↦ ¬ Even (e s).1),
              ‖charFun ((μ_blk s).tilted (h * ·)) t‖
        ≤ (∏ s ∈ S_even, ‖charFun ((μ_blk s).tilted (h * ·)) t‖) * 1 :=
          mul_le_mul_of_nonneg_left hodd_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = Real.exp (-(v_even * t ^ 2 / 2)) := by rw [mul_one, heven_eq]
      _ ≤ Real.exp (-a * t ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          rw [show -(v_even * t ^ 2 / 2) = -(v_even / 2) * t ^ 2 by ring]
          nlinarith [sq_nonneg t]
  have hmeas_set : MeasurableSet {t : ℝ | ε < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hmono_int : ∫⁻ t in {t : ℝ | ε < |t|},
        ‖charFun ((finsetSumLaw μ_blk).tilted (h * ·)) t‖ₑ ∂volume ≤
      ∫⁻ t in {t : ℝ | ε < |t|}, ENNReal.ofReal (Real.exp (-a * t ^ 2)) ∂volume :=
    setLIntegral_mono' hmeas_set fun t _ ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hcf_tilt t)
  refine hmono_int.trans ((lintegral_ofReal_exp_tail ha_pos hε).trans_eq ?_)
  congr 1; dsimp only [a]; field_simp [hmu_pos.ne', hε.ne', hBsq_pos.ne']

/-- **Lemma B3**: for `m ≤ M`, `k ≤ m`, `j < 2 ^ k`, the block source tuple
belongs to `IsSakhanenkoSum _ lam'`, and whenever `1 ≤ m` (`J_m^2 ≠ ∅`), it also belongs to
`IsSmoothSakhanenkoSum _ lam' mu`, with `lam' = min lam (1 / (8 * Real.sqrt Cmax))` and
`mu = 6 * Cmax / Cmin` independent of `n, r, m, k, j`. -/
theorem lemma_L_B3
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {Cmin Cmax r lam : ℝ} {n nMin M m k j : ℕ}
    {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hr1 : r ≤ 1) (hlam : 0 < lam)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hm : m ≤ M) (hk : k ≤ m) (hj : j < 2 ^ k)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hv_eq : ∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P')
    (hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P')
    (hX_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hX_sak : ∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam)
    (hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P)
    (hN_meas : ∀ i ∈ Finset.Icc 1 n, Measurable (N i))
    (hN_law : ∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P) :
    let lam' := min lam (1 / (8 * Real.sqrt Cmax))
    let mu := 6 * Cmax / Cmin
    let S := dyadicBlockIdx n M m k j v
    let e := S.orderIsoOfFin rfl
    let μ_blk : Fin S.card → Measure ℝ :=
      fun s ↦ (P'.prod P).map (mainSmoothedElem P' P n M v X N m (e s).1)
    IsSakhanenkoSum μ_blk lam' ∧ (1 ≤ m → IsSmoothSakhanenkoSum μ_blk lam' mu) :=
  ⟨lemma_L_B3_sakhanenko hCmin hC hr hr1 hlam hnMin hn hM hm hk hj hvl hvu hX_indep hX_meas
      hX_sak hN_indep hN_meas hN_law,
    fun hm1 ↦ lemma_L_B3_smooth hCmin hC hr hr1 hlam hnMin hn hM hm1 hm hk hj hvl hvu hv_eq
      hX_indep hX_meas hX_sak hN_indep hN_meas hN_law⟩

end SmoothnessLemma

/-! ### Counterexample to Smoothness at `m = 0` (`J_0^2 = ∅`) -/

section CounterexampleM0

private lemma integral_rademacher_bool (f : Bool → ℝ) :
    let ν : Measure Bool :=
      (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false
    ∫ b : Bool, f b ∂ν = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  intro ν
  have h1 : Integrable f ((1 / 2 : ℝ≥0) • Measure.dirac true) := by
    rw [← Measure.coe_nnreal_smul]
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  have h2 : Integrable f ((1 / 2 : ℝ≥0) • Measure.dirac false) := by
    rw [← Measure.coe_nnreal_smul]
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  dsimp only [ν]
  rw [integral_add_measure h1 h2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac, NNReal.smul_def, NNReal.smul_def]
  norm_num

/-- Concrete counterexample showing `IsSmoothSakhanenkoSum` fails at `m = 0` (`J_0^2 = ∅`):
10 i.i.d. symmetric Rademacher `±1` variables satisfy all Section 2/5.1 hypotheses (`Cmin = 1/2`,
`Cmax = 2`, `r = 1`, `lam = 1/4`, `nMin = 9`, `n = 10`, `M = 0`), yet at `m = 0` the block law has
an atom at `10` of mass `(1 / 2) ^ 10 > 0`, refuting `IsSmoothSakhanenkoSum` for all `lam₀, mu₀`. -/
theorem lemma_L_B3_m0_counterexample :
    let ν_bool : Measure Bool :=
      (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false
    let P' : Measure (Fin 10 → Bool) := Measure.pi fun _ ↦ ν_bool
    let P : Measure (Fin 10 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let v : ℕ → ℝ := fun _ ↦ 1
    let X : ℕ → (Fin 10 → Bool) → ℝ := fun k ω' ↦
      if h : 1 ≤ k ∧ k ≤ 10 then (if ω' ⟨k - 1, by omega⟩ then 1 else -1) else 0
    let N : ℕ → (Fin 10 → ℝ) → ℝ := fun k ω ↦
      if h : 1 ≤ k ∧ k ≤ 10 then ω ⟨k - 1, by omega⟩ else 0
    let S := dyadicBlockIdx 10 0 0 0 0 v
    let e := S.orderIsoOfFin rfl
    let μ_blk : Fin S.card → Measure ℝ :=
      fun s ↦ (P'.prod P).map (mainSmoothedElem P' P 10 0 v X N 0 (e s).1)
    IsProbabilityMeasure P' ∧ IsProbabilityMeasure P ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 4 ∧
      2 * (2 : ℝ) / (1 / 2) < (9 : ℝ) ∧ (9 : ℕ) < 10 ∧ 0 = blockMaxLevel 10 9 ∧
      (∀ i ∈ Finset.Icc 1 10, (1 : ℝ) ^ 2 * (1 / 2) ≤ v i) ∧
      (∀ i ∈ Finset.Icc 1 10, v i ≤ (1 : ℝ) ^ 2 * 2) ∧
      (∀ i ∈ Finset.Icc 1 10, v i = ∫ ω', X i ω' ^ 2 ∂P') ∧
      iIndepFun (fun i : ↥(Finset.Icc 1 10) ↦ X i.1) P' ∧
      (∀ i ∈ Finset.Icc 1 10, Measurable (X i)) ∧
      (∀ i ∈ Finset.Icc 1 10, HasSakhanenkoCond (P'.map (X i)) (1 / 4)) ∧
      iIndepFun (fun i : ↥(Finset.Icc 1 10) ↦ N i.1) P ∧
      (∀ i ∈ Finset.Icc 1 10, Measurable (N i)) ∧
      (∀ i ∈ Finset.Icc 1 10, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P) ∧
      ((1 / 2 : ℝ≥0∞) ^ 10 ≤
          (P'.prod P).map (mainSourceBlock P' P 10 0 v X N 0 0 0) {(10 : ℝ)} ∧
        ∀ lam₀ mu₀ : ℝ, ¬ IsSmoothSakhanenkoSum μ_blk lam₀ mu₀) := by
  intro ν_bool P' P v X N S e μ_blk
  have hν_bool_univ : ν_bool Set.univ = 1 := by
    dsimp only [ν_bool]
    rw [add_apply, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, ← ENNReal.coe_add]
    norm_num
  have _ : IsProbabilityMeasure ν_bool := ⟨hν_bool_univ⟩
  have _ : IsProbabilityMeasure P' := inferInstance
  have _ : IsProbabilityMeasure P := inferInstance
  have hM : (0 : ℕ) = blockMaxLevel 10 9 := by rw [blockMaxLevel_def]; decide
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hrad_m : Measurable rad := Measurable.of_discrete
  have hX_meas : ∀ i ∈ Finset.Icc 1 10, Measurable (X i) := fun i hi ↦ by
    have hi' := Finset.mem_Icc.mp hi
    rw [show X i = rad ∘ fun ω' : Fin 10 → Bool ↦ ω' ⟨i - 1, by omega⟩ from
      funext fun ω' ↦ by dsimp only [X, Function.comp_apply, rad]; simp [hi']]
    exact hrad_m.comp (measurable_pi_apply _)
  have hN_meas : ∀ i ∈ Finset.Icc 1 10, Measurable (N i) := fun i hi ↦ by
    have hi' := Finset.mem_Icc.mp hi
    rw [show N i = fun ω : Fin 10 → ℝ ↦ ω ⟨i - 1, by omega⟩ from
      funext fun ω ↦ by dsimp only [N]; simp [hi']]
    exact measurable_pi_apply _
  have hX_map (i : ℕ) (hi : i ∈ Finset.Icc 1 10) : P'.map (X i) = ν_bool.map rad := by
    have hi' := Finset.mem_Icc.mp hi
    rw [show X i = rad ∘ fun ω' : Fin 10 → Bool ↦ ω' ⟨i - 1, by omega⟩ from
      funext fun ω' ↦ by dsimp only [X, Function.comp_apply, rad]; simp [hi'],
      ← Measure.map_map hrad_m (measurable_pi_apply _),
      (measurePreserving_eval (fun _ : Fin 10 ↦ ν_bool) ⟨i - 1, by omega⟩).map_eq]
  have hX_indep : iIndepFun (fun i : ↥(Finset.Icc 1 10) ↦ X i.1) P' := by
    let g : ↥(Finset.Icc 1 10) → Fin 10 :=
      fun i ↦ ⟨i.1 - 1, by have := Finset.mem_Icc.mp i.2; omega⟩
    have hginj : Function.Injective g := fun i₁ i₂ h ↦ by
      have h1 := Finset.mem_Icc.mp i₁.2; have h2 := Finset.mem_Icc.mp i₂.2
      exact Subtype.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
    have hbase := ((iIndepFun_pi (μ := fun _ : Fin 10 ↦ ν_bool) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id).precomp hginj).comp (fun _ ↦ rad) (fun _ ↦ hrad_m)
    simpa only [Function.comp_def, id_eq, show (fun i : ↥(Finset.Icc 1 10) ↦ fun ω' ↦
        rad (ω' (g i))) = fun i ↦ X i.1 from funext₂ fun i ω' ↦ by
      have hi' := Finset.mem_Icc.mp i.2; dsimp [X, g, rad]; simp [hi']] using hbase
  have hN_indep : iIndepFun (fun i : ↥(Finset.Icc 1 10) ↦ N i.1) P := by
    let g : ↥(Finset.Icc 1 10) → Fin 10 :=
      fun i ↦ ⟨i.1 - 1, by have := Finset.mem_Icc.mp i.2; omega⟩
    have hginj : Function.Injective g := fun i₁ i₂ h ↦ by
      have h1 := Finset.mem_Icc.mp i₁.2; have h2 := Finset.mem_Icc.mp i₂.2
      exact Subtype.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
    have hbase := (iIndepFun_pi (μ := fun _ : Fin 10 ↦ gaussianReal 0 1) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id).precomp hginj
    simpa only [Function.comp_def, id_eq, show (fun i : ↥(Finset.Icc 1 10) ↦ fun ω ↦
        ω (g i)) = fun i ↦ N i.1 from funext₂ fun i ω ↦ by
      have hi' := Finset.mem_Icc.mp i.2; dsimp [N, g]; simp [hi']] using hbase
  have hN_law : ∀ i ∈ Finset.Icc 1 10, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    rw [show N i = fun ω : Fin 10 → ℝ ↦ ω ⟨i - 1, by omega⟩ from
      funext fun ω ↦ by dsimp only [N]; simp [hi'],
      show (v i).toNNReal = 1 by dsimp [v]; norm_num]
    exact (measurePreserving_eval (fun _ : Fin 10 ↦ gaussianReal 0 1) ⟨i - 1, by omega⟩).hasLaw
  have hm_sq {ν : Measure ℝ} : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) ν :=
    (continuous_pow 2).aestronglyMeasurable
  have hv_eq : ∀ i ∈ Finset.Icc 1 10, v i = ∫ ω', X i ω' ^ 2 ∂P' := by
    intro i hi
    rw [show ∫ ω', X i ω' ^ 2 ∂P' = ∫ x, x ^ 2 ∂(P'.map (X i)) from
      (integral_map (hX_meas i hi).aemeasurable hm_sq).symm, hX_map i hi,
      integral_map hrad_m.aemeasurable hm_sq, integral_rademacher_bool]
    dsimp [v, rad]; norm_num
  have hX_sak : ∀ i ∈ Finset.Icc 1 10, HasSakhanenkoCond (P'.map (X i)) (1 / 4) := by
    intro i hi
    rw [hX_map i hi]
    have hprob_rad : IsProbabilityMeasure (ν_bool.map rad) :=
      (Measure.isProbabilityMeasure_map_iff hrad_m.aemeasurable).mpr inferInstance
    have hm_id : AEStronglyMeasurable (fun x : ℝ ↦ x) (ν_bool.map rad) :=
      continuous_id.aestronglyMeasurable
    have hmean : ∫ x, x ∂(ν_bool.map rad) = 0 := by
      rw [integral_map hrad_m.aemeasurable hm_id, integral_rademacher_bool]
      dsimp [rad]; norm_num
    have hsq : ∫ x, x ^ 2 ∂(ν_bool.map rad) = 1 := by
      rw [integral_map hrad_m.aemeasurable hm_sq, integral_rademacher_bool]
      dsimp [rad]; norm_num
    have hm3 : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ 3 * Real.exp ((1 / 4 : ℝ) * |x|))
        (ν_bool.map rad) :=
      ((continuous_abs.pow 3).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
    have hint : Integrable (fun x : ℝ ↦ |x| ^ 3 * Real.exp ((1 / 4 : ℝ) * |x|))
        (ν_bool.map rad) :=
      (integrable_map_measure hm3 hrad_m.aemeasurable).mpr Integrable.of_finite
    have hmom_val : ∫ x, |x| ^ 3 * Real.exp ((1 / 4 : ℝ) * |x|) ∂(ν_bool.map rad) =
        Real.exp (1 / 4 : ℝ) := by
      rw [integral_map hrad_m.aemeasurable hm3, integral_rademacher_bool]
      simp only [rad, ↓reduceIte, Bool.false_eq_true, abs_one, abs_neg, one_pow, one_mul, mul_one]
      ring
    have hexp_le : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have hneg : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      rw [Real.exp_neg] at hneg
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hneg
      rw [inv_inv] at hinv; linarith
    refine (hasSakhanenkoCond_def _ _).mpr
      ⟨by norm_num, hprob_rad, hmean, by rw [hsq]; norm_num, hint, ?_⟩
    rw [hmom_val, hsq]; linarith
  have hS_eq : S = Finset.Icc 1 10 := by
    dsimp only [S]
    rw [dyadicBlockIdx_zero (by norm_num) (fun _ _ ↦ by dsimp [v]; norm_num), blockIndices_def]
    norm_num
  have hmass : (1 / 2 : ℝ≥0∞) ^ 10 ≤
      (P'.prod P).map (mainSourceBlock P' P 10 0 v X N 0 0 0) {(10 : ℝ)} := by
    let ω'₀ : Fin 10 → Bool := fun _ ↦ true
    have hsub : ({ω'₀} ×ˢ Set.univ) ⊆
        (mainSourceBlock P' P 10 0 v X N 0 0 0) ⁻¹' {(10 : ℝ)} := by
      intro ⟨ω', ω⟩ ⟨hω', _⟩
      rw [Set.mem_singleton_iff] at hω'; subst hω'
      rw [Set.mem_preimage, Set.mem_singleton_iff, mainSourceBlock_def, mainSourceBlockSum_def,
        show dyadicBlockIdx 10 0 0 0 0 v = Finset.Icc 1 10 from hS_eq]
      have hsum : ∑ i ∈ Finset.Icc 1 10, mainSourceElem 10 0 0 X (mainGaussElem P' P 10 0 v X N 0)
          i (ω'₀, ω) = ∑ _ ∈ Finset.Icc 1 10, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_odd : i ∈ blockOddIndices 10 0 0 := by
          rw [blockOddIndices_zero, blockIndices_def]; simpa using hi
        have hi' := Finset.mem_Icc.mp hi
        rw [mainSourceElem_of_mem_odd hi_odd]
        dsimp only [X, ω'₀]; simp [hi']
      rw [hsum, Finset.sum_const, Nat.card_Icc]; norm_num
    have hpi_eq : ({ω'₀} : Set (Fin 10 → Bool)) = Set.univ.pi fun _ ↦ {true} := by
      ext f; simp [ω'₀, funext_iff]
    have hP'_pt : P' {ω'₀} = (1 / 2 : ℝ≥0∞) ^ 10 := by
      dsimp only [P']
      rw [hpi_eq, Measure.pi_pi]
      have hpt : ν_bool {true} = (1 / 2 : ℝ≥0∞) := by
        dsimp only [ν_bool]
        rw [add_apply, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, smul_apply,
          smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
          Measure.dirac_apply, Set.indicator_of_notMem (by decide), mul_one, mul_zero, add_zero]
        simp
      simp [hpt]
    have hmeas_ms : Measurable (mainSourceBlock P' P 10 0 v X N 0 0 0) := by
      rw [show mainSourceBlock P' P 10 0 v X N 0 0 0 =
          mainSourceBlockSum 10 0 0 X (mainGaussElem P' P 10 0 v X N 0) v 0 0 from
        funext fun ω'' ↦ mainSourceBlock_def P' P 10 0 v X N 0 0 0 ω'']
      exact measurable_mainSourceBlockSum (fun i hi ↦ hX_meas _ (mem_Icc_of_mem_blockIndices
        (mem_blockOddIndices_iff.mp hi).1)) fun i hi ↦ by simp at hi
    rw [Measure.map_apply hmeas_ms (measurableSet_singleton 10)]
    calc (1 / 2 : ℝ≥0∞) ^ 10 = P' {ω'₀} * P Set.univ := by rw [hP'_pt, measure_univ, mul_one]
      _ = (P'.prod P) ({ω'₀} ×ˢ Set.univ) := (Measure.prod_prod _ _).symm
      _ ≤ (P'.prod P) (mainSourceBlock P' P 10 0 v X N 0 0 0 ⁻¹' {(10 : ℝ)}) := measure_mono hsub
  have hnot_sm : ∀ lam₀ mu₀ : ℝ, ¬ IsSmoothSakhanenkoSum μ_blk lam₀ mu₀ := by
    intro lam₀ mu₀ hsm
    have hlaw := (mainSourceBlock_hasLaw_finsetSumLaw (Cmin := 1 / 2) (Cmax := 2) (r := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM (le_rfl : 0 ≤ 0)
      (fun _ _ ↦ by dsimp [v]; norm_num) (fun _ _ ↦ by dsimp [v]; norm_num)
      hX_indep hX_meas hN_indep hN_meas hN_law 0 0).map_eq
    have hnull := hsm.nullSingletonClass_finsetSumLaw.measure_singleton (10 : ℝ)
    change (finsetSumLaw μ_blk) {(10 : ℝ)} = 0 at hnull
    dsimp only [μ_blk, e, S] at hnull
    rw [hlaw, hnull] at hmass
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ 10 := ENNReal.pow_pos (by simp) 10
    exact absurd (lt_of_lt_of_le hpos hmass) (lt_irrefl 0)
  refine ⟨‹_›, ‹_›, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hM, fun _ _ ↦ by dsimp [v]; norm_num, fun _ _ ↦ by dsimp [v]; norm_num, hv_eq,
    hX_indep, hX_meas, hX_sak, hN_indep, hN_meas, hN_law, hmass, hnot_sm⟩

end CounterexampleM0

/-! ### Lemmas `L B4` and `L B5`: Root and Conditional Block Quantile Inequalities -/

section BlockQuantileInequalities

private lemma mainSourceBlock_eq_dyadic' {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M m k j : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ)
    (hk : k ≤ m) (hj : j < 2 ^ k) :
    mainSourceBlock P' P n M v X N m k j = dyadicSourceSum m
      (mainLeafSource n M m X (mainGaussElem P' P n M v X N m) v) k j :=
  funext fun _ ↦ by
    rw [mainSourceBlock_def, mainSourceBlockSum_def,
      sum_dyadicBlockIdx_eq_dyadicSourceSum v _ hk hj]; simp_rw [← mainLeafSource_def]

private lemma mainGaussBlock_eq_dyadic' {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M m k j : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ)
    (hk : k ≤ m) (hj : j < 2 ^ k) :
    mainGaussBlock P' P n M v X N m k j = dyadicGaussSum m
      (mainLeafGauss n M m (mainGaussElem P' P n M v X N m) v) k j :=
  funext fun _ ↦ by
    rw [mainGaussBlock_def, mainGaussBlockSum_def,
      sum_dyadicBlockIdx_eq_dyadicSourceSum v _ hk hj]; simp_rw [← mainLeafGauss_def]; rfl

private lemma blockVarSum_eq_dyadicBlockVar' {n M m k j : ℕ} (v : ℕ → ℝ)
    (hk : k ≤ m) (hj : j < 2 ^ k) :
    blockVarSum n M m k j v = dyadicBlockVar m (mainLeafVar n M m v) k j :=
  (blockVarSum_eq_dyadicBlockVar v hk hj).trans
    (congrArg (dyadicBlockVar m · k j) (funext fun q ↦ (mainLeafVar_def n M m v q).symm))

/-- **Lemma B4**: 1D quantile-coupling error bound at the dyadic root `(0, 0)`
for every level `m ≤ M` on the moderate-deviation window `|Ỹ_{0, 1}^m| ≤ c₂ B_{0, 1}^m`,
`c₃ ≤ B_{0, 1}^m`. -/
theorem lemma_L_B4 :
    ∀ {Cmin Cmax lam : ℝ}, 0 < Cmin → Cmin ≤ Cmax → 0 < lam →
      ∀ {nMin : ℕ}, 2 * Cmax / Cmin < (nMin : ℝ) →
      ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
        ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
          {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
          {n M : ℕ} {r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
          0 < r → r ≤ 1 → nMin ≤ n → M = blockMaxLevel n nMin →
          (∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i) →
          (∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax) →
          (∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P') →
          iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P' →
          (∀ i ∈ Finset.Icc 1 n, Measurable (X i)) →
          (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
          iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P →
          (∀ i ∈ Finset.Icc 1 n, Measurable (N i)) →
          (∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P) →
          ∀ {m : ℕ}, m ≤ M → ∀ ω : Ω,
            let Y0 := mainCoupledBlock P' P n M v X N m 0 0 ω
            let W0 := mainGaussBlock P' P n M v X N m 0 0 ω
            let Bsq := blockVarSum n M m 0 0 v
            |Y0| ≤ c₂ * Bsq → c₃ ≤ Bsq → |Y0 - W0| ≤ c₁ * (1 + Y0 ^ 2 / Bsq) := by
  intro Cmin Cmax lam hCmin hC hlam nMin hnMin
  obtain ⟨c₁', c₂', c₃', hc₁', hc₂', hc₃', hQ1⟩ := lemma_L_Q1
  have hCmax_pos : 0 < Cmax := hCmin.trans_le hC
  let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
  have hlam'_pos : 0 < lam' := lt_min hlam (by positivity)
  refine ⟨c₁' / lam', c₂' * lam', max ((c₃' / lam') ^ 2) (2 * (nMin : ℝ) * Cmax + 1),
    div_pos hc₁' hlam'_pos, mul_pos hc₂' hlam'_pos,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro Ω Ω' _ _ P' _ P _ n M r v X N hr hr1 hn hM hvl hvu hv_eq hX_indep hX_meas hX_sak
    hN_indep hN_meas hN_law m hm ω Y0 W0 Bsq hY0_bd hc₃_bd
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · exfalso
    have h3 : 3 ≤ nMin := Nat.succ_le_of_lt (by
      exact_mod_cast ((le_div_iff₀ hCmin).mpr (by linarith) : (2 : ℝ) ≤ _).trans_lt hnMin :
        2 < nMin)
    have hbounds := hM ▸ blockMaxLevel_bounds (by omega : 0 < nMin) hn
    have hcard : (blockIndices n M 0).card ≤ 2 * nMin :=
      (blockIndices_zero_card_bounds hbounds.1 hbounds.2).2
    have hsub : dyadicBlockIdx n M 0 0 0 v ⊆ blockIndices n M 0 :=
      dyadicBlockIdx_subset_blockIndices n M 0 0 0 v
    have hv_ub_i : ∀ i ∈ dyadicBlockIdx n M 0 0 0 v, v (i * 2 ^ (M - 0)) ≤ Cmax := fun i hi ↦ by
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      exact (hvu _ (mem_Icc_of_mem_blockIndices (hsub hi))).trans (by nlinarith)
    have hBsq_le : Bsq ≤ 2 * (nMin : ℝ) * Cmax := by
      calc Bsq = ∑ i ∈ dyadicBlockIdx n M 0 0 0 v, v (i * 2 ^ (M - 0)) :=
            blockVarSum_def _ _ _ _ _ _
        _ ≤ ∑ _ ∈ dyadicBlockIdx n M 0 0 0 v, Cmax := Finset.sum_le_sum hv_ub_i
        _ = ((dyadicBlockIdx n M 0 0 0 v).card : ℝ) * Cmax := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((blockIndices n M 0).card : ℝ) * Cmax :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hCmax_pos.le
        _ ≤ (2 * (nMin : ℝ)) * Cmax :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hCmax_pos.le
        _ = 2 * (nMin : ℝ) * Cmax := by ring
    linarith [le_max_right ((c₃' / lam') ^ 2) (2 * (nMin : ℝ) * Cmax + 1)]
  · have hsm := lemma_L_B3_smooth hCmin hC hr hr1 hlam hnMin hn hM hm1 hm (k := 0) (j := 0)
      (Nat.zero_le m) (by simp) hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas hN_law
    dsimp only at hsm
    have hlaw_src := mainSourceBlock_hasLaw_finsetSumLaw hCmin hC hr hnMin hn hM hm hvl hvu
      hX_indep hX_meas hN_indep hN_meas hN_law 0 0
    have hBsq_src : ∫ ω'', mainSourceBlock P' P n M v X N m 0 0 ω'' ^ 2 ∂(P'.prod P) = Bsq := by
      rw [integral_sq_eq_finsetSumLaw hlaw_src]
      exact (blockSourceMeasure_secondMoment hCmin hC hr hlam hnMin hn hM hm (Nat.zero_le m)
        (by simp) hvl hvu hv_eq hX_indep hX_meas hX_sak hN_indep hN_meas hN_law).2
    have hc₃_lam : c₃' ≤ lam' * Real.sqrt Bsq := by
      have hsq : (c₃' / lam') ^ 2 ≤ Bsq := (le_max_left _ _).trans hc₃_bd
      have hsqrt : c₃' / lam' ≤ Real.sqrt Bsq := by
        calc c₃' / lam' = Real.sqrt ((c₃' / lam') ^ 2) :=
              (Real.sqrt_sq (div_pos hc₃' hlam'_pos).le).symm
          _ ≤ Real.sqrt Bsq := Real.sqrt_le_sqrt hsq
      exact (div_le_iff₀' hlam'_pos).mp hsqrt
    have hY0_q : Y0 = quantileCoupling (P'.prod P) (mainSourceBlock P' P n M v X N m 0 0)
        (mainGaussBlock P' P n M v X N m 0 0) Bsq ω := by
      dsimp only [Y0]
      rw [mainCoupledBlock_zero, quantileCoupling_def,
        mainSourceBlock_eq_dyadic' P' P n M m 0 0 v X N (Nat.zero_le m) (by simp),
        ← blockVarSum_eq_dyadicBlockVar' v (k := 0) (j := 0) (Nat.zero_le m) (by simp),
        mainGaussBlock_eq_dyadic' P' P n M m 0 0 v X N (Nat.zero_le m) (by simp)]
    have hres := hQ1 hsm hlaw_src (mainGaussBlock P' P n M v X N m 0 0)
    dsimp only at hres
    rw [hBsq_src] at hres
    have hresω := hres hc₃_lam ω
    rw [← hY0_q] at hresω
    exact hresω (by linarith)

private lemma lemma_L_B5_algebra {c₁' c₂' c₃' lam' B1 B2 Y0 Y1 Y2 T V : ℝ}
    (hc₁' : 0 < c₁') (hc₂' : 0 < c₂') (hc₃' : 0 < c₃') (hlam' : 0 < lam')
    (hB1 : 0 < B1) (hB2 : 0 < B2) (hrat1 : 1 / 3 ≤ B1 / B2) (hrat2 : B1 / B2 ≤ 3)
    (hY0_eq : Y0 = Y1 + Y2)
    (hT_eq : T = Real.sqrt (B2 / B1) * Y1 - Real.sqrt (B1 / B2) * Y2)
    (hY1 : |Y1| ≤ (1 / 8 : ℝ) * c₂' * lam' * B1)
    (hY2 : |Y2| ≤ (1 / 8 : ℝ) * c₂' * lam' * B2)
    (hc1 : 4 * (c₃' / lam') ^ 2 ≤ B1) (hc2 : 4 * (c₃' / lam') ^ 2 ≤ B2)
    (hdev : c₃' ≤ lam' * Real.sqrt (B1 * B2 / (B1 + B2)) →
      |Y0| ≤ c₂' * lam' * (B1 * B2 / (B1 + B2)) →
      |T| ≤ c₂' * lam' * (B1 * B2 / (B1 + B2)) →
      |T - V| ≤ c₁' / lam' * (Real.sqrt (B1 + B2) / Real.sqrt (B1 * B2 / (B1 + B2))) *
        (1 + T ^ 2 / (B1 * B2 / (B1 + B2)) + Y0 ^ 2 / (B1 * B2 / (B1 + B2)))) :
    |T - V| ≤ (24 * c₁' / lam') * (1 + Y1 ^ 2 / B1 + Y2 ^ 2 / B2) := by
  set B0 := B1 + B2
  set Bsq := B1 * B2 / B0
  have hB0 : 0 < B0 := add_pos hB1 hB2
  have hBsq : 0 < Bsq := div_pos (mul_pos hB1 hB2) hB0
  have hB1_le : B1 ≤ 3 * B2 := (div_le_iff₀ hB2).mp hrat2
  have hB2_le : B2 ≤ 3 * B1 := by have := (le_div_iff₀ hB2).mp hrat1; linarith
  have hB0_le_8B : B0 ≤ 8 * Bsq := by
    dsimp only [Bsq]
    rw [← mul_div_assoc, le_div_iff₀ hB0]
    have h1 : B1 ^ 2 ≤ 3 * (B1 * B2) := by nlinarith
    have h2 : B2 ^ 2 ≤ 3 * (B1 * B2) := by nlinarith
    dsimp only [B0]; nlinarith
  have hc₃_le : c₃' ≤ lam' * Real.sqrt Bsq := by
    have h1 : (c₃' / lam') ^ 2 ≤ Bsq := by
      have ha : 4 * ((c₃' / lam') ^ 2 * B2) ≤ B1 * B2 := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc1 hB2.le
      have hb : 4 * ((c₃' / lam') ^ 2 * B1) ≤ B1 * B2 := by
        simpa only [mul_assoc, mul_comm B2 B1] using mul_le_mul_of_nonneg_right hc2 hB1.le
      dsimp only [Bsq]; rw [le_div_iff₀ hB0]; dsimp only [B0]; rw [mul_add]
      linarith [mul_pos hB1 hB2]
    have hsqrt : c₃' / lam' ≤ Real.sqrt Bsq := by
      calc c₃' / lam' = Real.sqrt ((c₃' / lam') ^ 2) :=
            (Real.sqrt_sq (div_pos hc₃' hlam').le).symm
        _ ≤ Real.sqrt Bsq := Real.sqrt_le_sqrt h1
    exact (div_le_iff₀' hlam').mp hsqrt
  have hY0_bd : |Y0| ≤ c₂' * lam' * Bsq := by
    rw [hY0_eq]
    calc |Y1 + Y2| ≤ |Y1| + |Y2| := abs_add_le _ _
      _ ≤ (1 / 8 : ℝ) * c₂' * lam' * B1 + (1 / 8 : ℝ) * c₂' * lam' * B2 := add_le_add hY1 hY2
      _ = (1 / 8 : ℝ) * c₂' * lam' * B0 := by dsimp only [B0]; ring
      _ ≤ (1 / 8 : ℝ) * c₂' * lam' * (8 * Bsq) :=
          mul_le_mul_of_nonneg_left hB0_le_8B (by positivity)
      _ = c₂' * lam' * Bsq := by ring
  have hprod_le : Real.sqrt (B1 * B2) ≤ 3 * Bsq := by
    have h1 : B1 * B2 ≤ 9 * Bsq ^ 2 := by
      have heq : B1 * B2 = Bsq * B0 := by dsimp only [Bsq]; field_simp [hB0.ne']
      rw [heq]; nlinarith [hBsq]
    have hsqrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq hBsq.le] at hsqrt
  have hT_bd : |T| ≤ c₂' * lam' * Bsq := by
    have hα₂_B1 : Real.sqrt (B2 / B1) * B1 = Real.sqrt (B1 * B2) := by
      calc Real.sqrt (B2 / B1) * B1
          = (Real.sqrt B2 / Real.sqrt B1) * (Real.sqrt B1 * Real.sqrt B1) := by
            rw [Real.sqrt_div hB2.le, Real.mul_self_sqrt hB1.le]
        _ = Real.sqrt B1 * Real.sqrt B2 := by
            rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hB1).ne', mul_comm]
        _ = Real.sqrt (B1 * B2) := (Real.sqrt_mul hB1.le B2).symm
    have hα₁_B2 : Real.sqrt (B1 / B2) * B2 = Real.sqrt (B1 * B2) := by
      calc Real.sqrt (B1 / B2) * B2
          = (Real.sqrt B1 / Real.sqrt B2) * (Real.sqrt B2 * Real.sqrt B2) := by
            rw [Real.sqrt_div hB1.le, Real.mul_self_sqrt hB2.le]
        _ = Real.sqrt B1 * Real.sqrt B2 := by
            rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hB2).ne']
        _ = Real.sqrt (B1 * B2) := (Real.sqrt_mul hB1.le B2).symm
    rw [hT_eq]
    calc |Real.sqrt (B2 / B1) * Y1 - Real.sqrt (B1 / B2) * Y2|
        ≤ |Real.sqrt (B2 / B1) * Y1| + |Real.sqrt (B1 / B2) * Y2| := abs_sub _ _
      _ = Real.sqrt (B2 / B1) * |Y1| + Real.sqrt (B1 / B2) * |Y2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt (B2 / B1) * ((1 / 8 : ℝ) * c₂' * lam' * B1) +
            Real.sqrt (B1 / B2) * ((1 / 8 : ℝ) * c₂' * lam' * B2) := by gcongr
      _ = (1 / 8 : ℝ) * c₂' * lam' *
            (Real.sqrt (B2 / B1) * B1 + Real.sqrt (B1 / B2) * B2) := by ring
      _ = (1 / 4 : ℝ) * c₂' * lam' * Real.sqrt (B1 * B2) := by rw [hα₂_B1, hα₁_B2]; ring
      _ ≤ (1 / 4 : ℝ) * c₂' * lam' * (3 * Bsq) := by gcongr
      _ ≤ c₂' * lam' * Bsq := by nlinarith [mul_pos hc₂' hlam', hBsq]
  have hdev_app := hdev hc₃_le hY0_bd hT_bd
  have hB0_div_B : Real.sqrt B0 / Real.sqrt Bsq ≤ 3 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hBsq),
      show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hquad : (T ^ 2 + Y0 ^ 2) / Bsq ≤ 8 * (Y1 ^ 2 / B1 + Y2 ^ 2 / B2) := by
    have hα₂_sq : Real.sqrt (B2 / B1) ^ 2 = B2 / B1 := Real.sq_sqrt (div_nonneg hB2.le hB1.le)
    have hα₁_sq : Real.sqrt (B1 / B2) ^ 2 = B1 / B2 := Real.sq_sqrt (div_nonneg hB1.le hB2.le)
    have hα_prod : Real.sqrt (B2 / B1) * Real.sqrt (B1 / B2) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hB2.le hB1.le), div_mul_div_cancel₀ hB1.ne',
        div_self hB2.ne', Real.sqrt_one]
    have hsum_sq : T ^ 2 + Y0 ^ 2 = (B0 / B1) * Y1 ^ 2 + (B0 / B2) * Y2 ^ 2 := by
      rw [hT_eq, hY0_eq]
      calc (Real.sqrt (B2 / B1) * Y1 - Real.sqrt (B1 / B2) * Y2) ^ 2 + (Y1 + Y2) ^ 2
          = (Real.sqrt (B2 / B1) ^ 2 + 1) * Y1 ^ 2 +
              2 * (1 - Real.sqrt (B2 / B1) * Real.sqrt (B1 / B2)) * (Y1 * Y2) +
              (Real.sqrt (B1 / B2) ^ 2 + 1) * Y2 ^ 2 := by ring
        _ = (B0 / B1) * Y1 ^ 2 + (B0 / B2) * Y2 ^ 2 := by
            rw [hα₂_sq, hα₁_sq, hα_prod]; dsimp only [B0]; field_simp [hB1.ne', hB2.ne']; ring
    have hrat_eq : ((B0 / B1) * Y1 ^ 2 + (B0 / B2) * Y2 ^ 2) / Bsq =
        (B0 / Bsq) * (Y1 ^ 2 / B1 + Y2 ^ 2 / B2) := by
      dsimp only [Bsq]; field_simp [hB1.ne', hB2.ne', hB0.ne']
    rw [hsum_sq, hrat_eq]
    have hB0_rat : B0 / Bsq ≤ 8 := (div_le_iff₀ hBsq).mpr hB0_le_8B
    exact mul_le_mul_of_nonneg_right hB0_rat (add_nonneg (div_nonneg (sq_nonneg _) hB1.le)
      (div_nonneg (sq_nonneg _) hB2.le))
  calc |T - V|
      ≤ c₁' / lam' * (Real.sqrt B0 / Real.sqrt Bsq) * (1 + (T ^ 2 + Y0 ^ 2) / Bsq) := by
        simpa only [add_div, add_assoc] using hdev_app
    _ ≤ c₁' / lam' * 3 * (1 + 8 * (Y1 ^ 2 / B1 + Y2 ^ 2 / B2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hB0_div_B (div_pos hc₁' hlam').le)
          (by linarith) (by positivity) (by positivity)
    _ ≤ (24 * c₁' / lam') * (1 + Y1 ^ 2 / B1 + Y2 ^ 2 / B2) := by
        have hpos : 0 ≤ Y1 ^ 2 / B1 + Y2 ^ 2 / B2 :=
          add_nonneg (div_nonneg (sq_nonneg _) hB1.le) (div_nonneg (sq_nonneg _) hB2.le)
        calc c₁' / lam' * 3 * (1 + 8 * (Y1 ^ 2 / B1 + Y2 ^ 2 / B2))
            = 3 * (c₁' / lam') + 24 * (c₁' / lam') * (Y1 ^ 2 / B1 + Y2 ^ 2 / B2) := by ring
          _ ≤ 24 * (c₁' / lam') + 24 * (c₁' / lam') * (Y1 ^ 2 / B1 + Y2 ^ 2 / B2) := by
              gcongr; linarith [div_pos hc₁' hlam']
          _ = (24 * c₁' / lam') * (1 + Y1 ^ 2 / B1 + Y2 ^ 2 / B2) := by ring

/-- **Lemma B5**: conditional quantile-coupling error bound for `m ≤ M`, `k < m`,
`j < 2 ^ k` on the moderate-deviation window `|Ỹ_{k+1, 2j-1}^m| ≤ c₂ B_{k+1, 2j-1}^m`,
`|Ỹ_{k+1, 2j}^m| ≤ c₂ B_{k+1, 2j}^m`, `c₃ ≤ B_{k+1, 2j-1}^m`, `c₃ ≤ B_{k+1, 2j}^m`. -/
theorem lemma_L_B5 :
    ∀ {Cmin Cmax lam : ℝ}, 0 < Cmin → Cmin ≤ Cmax → 0 < lam →
      ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
        ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
          {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
          {n nMin M : ℕ} {r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
          0 < r → r ≤ 1 → 2 * Cmax / Cmin < (nMin : ℝ) → nMin ≤ n →
          M = blockMaxLevel n nMin →
          (∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i) →
          (∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax) →
          (∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P') →
          iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ X i.1) P' →
          (∀ i ∈ Finset.Icc 1 n, Measurable (X i)) →
          (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
          iIndepFun (fun i : ↥(Finset.Icc 1 n) ↦ N i.1) P →
          (∀ i ∈ Finset.Icc 1 n, Measurable (N i)) →
          (∀ i ∈ Finset.Icc 1 n, HasLaw (N i) (gaussianReal 0 (v i).toNNReal) P) →
          ∀ {m k j : ℕ}, m ≤ M → k < m → j < 2 ^ k →
            ∀ᵐ ω ∂P,
              let B1sq := blockVarSum n M m (k + 1) (2 * j) v
              let B2sq := blockVarSum n M m (k + 1) (2 * j + 1) v
              let Y1 := mainCoupledBlock P' P n M v X N m (k + 1) (2 * j) ω
              let Y2 := mainCoupledBlock P' P n M v X N m (k + 1) (2 * j + 1) ω
              let T := mainCoupledDiff P' P n M v X N m k j ω
              let V := mainGaussDiff P' P n M v X N m k j ω
              |Y1| ≤ c₂ * B1sq → |Y2| ≤ c₂ * B2sq → c₃ ≤ B1sq → c₃ ≤ B2sq →
                |T - V| ≤ c₁ * (1 + Y1 ^ 2 / B1sq + Y2 ^ 2 / B2sq) := by
  intro Cmin Cmax lam hCmin hC hlam
  have hCmax_pos : 0 < Cmax := hCmin.trans_le hC
  let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
  let mu : ℝ := 6 * Cmax / Cmin
  have hlam'_pos : 0 < lam' := lt_min hlam (by positivity)
  have hmu_pos : 0 < mu := by dsimp only [mu]; positivity
  obtain ⟨c₁', c₂', c₃', hc₁', hc₂', hc₃', hQ2⟩ := lemma_L_Q2 hmu_pos
  refine ⟨24 * c₁' / lam', (1 / 8 : ℝ) * c₂' * lam', 4 * (c₃' / lam') ^ 2,
    by positivity, by positivity, by positivity, ?_⟩
  intro Ω Ω' _ _ P' _ P _ n nMin M r v X N hr hr1 hnMin hn hM hvl hvu hv_eq
    hX_indep hX_meas hX_sak hN_indep hN_meas hN_law m k j hm hk hj
  have hm1 : 1 ≤ m := by omega
  have hjL : 2 * j < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hjR : 2 * j + 1 < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hsm₁ := lemma_L_B3_smooth hCmin hC hr hr1 hlam hnMin hn hM hm1 hm hk hjL hvl hvu hv_eq
    hX_indep hX_meas hX_sak hN_indep hN_meas hN_law
  have hsm₂ := lemma_L_B3_smooth hCmin hC hr hr1 hlam hnMin hn hM hm1 hm hk hjR hvl hvu hv_eq
    hX_indep hX_meas hX_sak hN_indep hN_meas hN_law
  dsimp only at hsm₁ hsm₂
  let X₁ := mainSourceBlock P' P n M v X N m (k + 1) (2 * j)
  let X₂ := mainSourceBlock P' P n M v X N m (k + 1) (2 * j + 1)
  have hX₁_law : HasLaw X₁ (finsetSumLaw _) (P'.prod P) :=
    mainSourceBlock_hasLaw_finsetSumLaw hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas
      hN_indep hN_meas hN_law (k + 1) (2 * j)
  have hX₂_law : HasLaw X₂ (finsetSumLaw _) (P'.prod P) :=
    mainSourceBlock_hasLaw_finsetSumLaw hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas
      hN_indep hN_meas hN_law (k + 1) (2 * j + 1)
  have hW := lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm
  have hindX : IndepFun X₁ X₂ (P'.prod P) := by
    rw [show X₁ = dyadicSourceSum m (mainLeafSource n M m X (mainGaussElem P' P n M v X N m) v)
          (k + 1) (2 * j) from
        mainSourceBlock_eq_dyadic' P' P n M m (k + 1) (2 * j) v X N hk hjL,
      show X₂ = dyadicSourceSum m (mainLeafSource n M m X (mainGaussElem P' P n M v X N m) v)
          (k + 1) (2 * j + 1) from
        mainSourceBlock_eq_dyadic' P' P n M m (k + 1) (2 * j + 1) v X N hk hjR]
    exact dyadicSourceSum_children_indepFun
      (mainLeafSource_iIndepFun v hX_indep hX_meas hW.1.2.1 hW.1.1)
      (measurable_mainLeafSource v hX_meas hW.1.1) k j
  have hX₀_eq : (fun ω'' ↦ X₁ ω'' + X₂ ω'') = mainSourceBlock P' P n M v X N m k j := by
    ext ω''
    dsimp only [X₁, X₂]
    rw [mainSourceBlock_def, mainSourceBlock_def, mainSourceBlock_def,
      mainSourceBlockSum_def, mainSourceBlockSum_def, mainSourceBlockSum_def,
      dyadicBlockIdx_split n M m k j v,
      Finset.sum_union (disjoint_dyadicBlockIdx_children n M m k j v)]
  have hY₀_law : HasLaw (mainCoupledBlock P' P n M v X N m k j)
      ((P'.prod P).map (fun ω'' ↦ X₁ ω'' + X₂ ω'')) P := by
    rw [hX₀_eq]
    exact mainCoupledBlock_hasLaw hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas hN_indep
      hN_meas hN_law hk.le hj
  have hB₁_eq : ∫ ω'', X₁ ω'' ^ 2 ∂(P'.prod P) = blockVarSum n M m (k + 1) (2 * j) v := by
    rw [integral_sq_eq_finsetSumLaw hX₁_law]
    exact (blockSourceMeasure_secondMoment hCmin hC hr hlam hnMin hn hM hm hk hjL hvl hvu hv_eq
      hX_indep hX_meas hX_sak hN_indep hN_meas hN_law).2
  have hB₂_eq : ∫ ω'', X₂ ω'' ^ 2 ∂(P'.prod P) = blockVarSum n M m (k + 1) (2 * j + 1) v := by
    rw [integral_sq_eq_finsetSumLaw hX₂_law]
    exact (blockSourceMeasure_secondMoment hCmin hC hr hlam hnMin hn hM hm hk hjR hvl hvu hv_eq
      hX_indep hX_meas hX_sak hN_indep hN_meas hN_law).2
  have hcf₁ : Integrable (charFun ((P'.prod P).map X₁)) volume := by
    rw [hX₁_law.map_eq]; exact hsm₁.integrable_charFun_finsetSumLaw
  have hcf₂ : Integrable (charFun ((P'.prod P).map X₂)) volume := by
    rw [hX₂_law.map_eq]; exact hsm₂.integrable_charFun_finsetSumLaw
  have hae_T := mainCoupledDiff_ae_eq_smoothCondKernel_map hCmin hC hr hnMin hn hM hm hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law hk hj hcf₁ hcf₂
  have hq2 := hQ2 hsm₁ hsm₂ hX₁_law hX₂_law hindX (mainGaussDiff P' P n M v X N m k j) hY₀_law
  dsimp only at hq2
  rw [hB₁_eq, hB₂_eq] at hq2
  set B₁ := blockVarSum n M m (k + 1) (2 * j) v
  set B₂ := blockVarSum n M m (k + 1) (2 * j + 1) v
  have hB0_eq : blockVarSum n M m k j v = B₁ + B₂ := blockVarSum_split n M m k j v
  have hα₁_eq : dyadicAlphaLeft m (mainLeafVar n M m v) k j = Real.sqrt (B₁ / B₂) := by
    rw [dyadicAlphaLeft_def, ← blockVarSum_eq_dyadicBlockVar' v hk hjL,
      ← blockVarSum_eq_dyadicBlockVar' v hk hjR]
  have hα₂_eq : dyadicAlphaRight m (mainLeafVar n M m v) k j = Real.sqrt (B₂ / B₁) := by
    rw [dyadicAlphaRight_def, ← blockVarSum_eq_dyadicBlockVar' v hk hjL,
      ← blockVarSum_eq_dyadicBlockVar' v hk hjR]
  have hB_pos := blockVarSum_children_pos hCmin hC hr hnMin hn hM hm hk hj
    (fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi))
    (fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi))
  have hB1_pos : 0 < B₁ := hB_pos.1
  have hB2_pos : 0 < B₂ := hB_pos.2
  have hα_pos : 0 < Real.sqrt (B₁ / B₂) + Real.sqrt (B₂ / B₁) :=
    add_pos (Real.sqrt_pos.mpr (div_pos hB1_pos hB2_pos))
      (Real.sqrt_pos.mpr (div_pos hB2_pos hB1_pos))
  have hae_cond := condQuantileMap_condDistrib_ae_eq_smoothCondKernel hX₁_law hX₂_law hindX
    hsm₁.integrable_charFun_finsetSumLaw hsm₂.integrable_charFun_finsetSumLaw hα_pos hY₀_law
    (B₁ + B₂).toNNReal (mainGaussDiff P' P n M v X N m k j)
  have hv_leaf : ∀ q : Fin (2 ^ m), 0 < mainLeafVar n M m v q :=
    mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu
  have hrat := prop_P_B2 hCmin hC hr hnMin hn hM hm hk hj
    (fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi))
    (fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi))
  filter_upwards [hae_T, hq2, hae_cond] with ω hT_eq hdev_ω hcond_ω
  intro B1sq B2sq Y1 Y2 T V hY1_bd hY2_bd hc₃_1 hc₃_2
  have hT_is_q : T = condQuantileMap (condDistrib (fun ω'' ↦ Real.sqrt (B₂ / B₁) * X₁ ω'' -
        Real.sqrt (B₁ / B₂) * X₂ ω'') (fun ω'' ↦ X₁ ω'' + X₂ ω'') (P'.prod P))
      (B₁ + B₂).toNNReal (mainCoupledBlock P' P n M v X N m k j ω) V := by
    dsimp only [T, V]
    rw [hT_eq, hα₁_eq, hα₂_eq, hB0_eq, hX₁_law.map_eq, hX₂_law.map_eq]
    exact hcond_ω.symm
  have hY0_eq : mainCoupledBlock P' P n M v X N m k j ω = Y1 + Y2 :=
    (mainCoupledBlock_children_add P' P hv_leaf X N hk hj ω).symm
  have hT_wt : T = Real.sqrt (B2sq / B1sq) * Y1 - Real.sqrt (B1sq / B2sq) * Y2 := by
    dsimp only [T, Y1, Y2]
    rw [← mainCoupledBlock_children_weightedDiff P' P hv_leaf X N hk hj ω, hα₁_eq, hα₂_eq]
  have hdev_app :
      c₃' ≤ lam' * Real.sqrt (B1sq * B2sq / (B1sq + B2sq)) →
      |mainCoupledBlock P' P n M v X N m k j ω| ≤ c₂' * lam' * (B1sq * B2sq / (B1sq + B2sq)) →
      |T| ≤ c₂' * lam' * (B1sq * B2sq / (B1sq + B2sq)) →
      |T - V| ≤ c₁' / lam' * (Real.sqrt (B1sq + B2sq) / Real.sqrt (B1sq * B2sq / (B1sq + B2sq))) *
        (1 + T ^ 2 / (B1sq * B2sq / (B1sq + B2sq)) +
          mainCoupledBlock P' P n M v X N m k j ω ^ 2 / (B1sq * B2sq / (B1sq + B2sq))) := by
    intro hc hY hT
    have hres := hdev_ω hc hY (by rwa [← hT_is_q])
    rw [← hT_is_q] at hres
    exact hres
  exact lemma_L_B5_algebra hc₁' hc₂' hc₃' hlam'_pos hB1_pos hB2_pos hrat.1 hrat.2
    hY0_eq hT_wt hY1_bd hY2_bd hc₃_1 hc₃_2 hdev_app

end BlockQuantileInequalities

end Papers.arxiv_2412_15043
