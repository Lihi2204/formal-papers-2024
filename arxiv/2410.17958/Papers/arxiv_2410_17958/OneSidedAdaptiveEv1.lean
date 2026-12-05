module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.OneSidedAdaptive

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4 (Part 2b): Lemma 15 (`lem:ev1`) and Constant-$q$ Counterexample

This module proves `counterexample_lem_ev1_q_eq_one` and **Lemma 15 (`lem:ev1`,
`one-sided-adaptive-2.tex:483-488, 719-751`)** (`oneSided_lem_ev1`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Case-1 note at $q = 1$ and Lemma 15 (`lem:ev1`, `one-sided-adaptive-2.tex:483-488`) -/

private theorem oneSided_default_params {n N : ℕ} (hn : 90000 ≤ n)
    (hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ)) :
    (300 : ℝ) ≤ √(n : ℝ) ∧ (72 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) ∧ 2 ≤ N ∧
      (1 / 4 : ℝ) ≤ oneSidedC1 N ∧ oneSidedC1 N ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn_ge300 : (300 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have : (90000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2_ge72 : (72 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) := by
    calc (72 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ √(n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hN2 : 2 ≤ N := by
    have : (72 : ℝ) ≤ N := h2_ge72.trans hceil_lb
    exact_mod_cast (by linarith : (2 : ℝ) ≤ N)
  obtain ⟨hc1_lb, hc1_ub⟩ := oneSidedC1_bounds hN2
  have hc1_le1 : oneSidedC1 N ≤ 1 := by
    have : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp two_pos]
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
    linarith
  exact ⟨hsn_ge300, h2_ge72, hN2, hc1_lb, hc1_le1⟩

private theorem oneSided_defaultN_bounds {n : ℕ} (hn : 90000 ≤ n) :
    let N := nazarovDefaultN n
    (N : ℝ) ≤ 2 * (2 : ℝ) ^ √(n : ℝ) ∧ (2 : ℝ) ^ (-√(n : ℝ)) ≤ oneSidedC1 N := by
  have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (nazarovDefaultN n : ℝ) := Nat.le_ceil _
  obtain ⟨_, h2_ge72, _, hc1_lb, _⟩ := oneSided_default_params hn hceil_lb
  refine ⟨?_, ?_⟩
  · have hlt : (nazarovDefaultN n : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ))).le
    linarith [h2_ge72]
  · have : (2 : ℝ) ^ (-√(n : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg two_pos.le, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [h2_ge72])
    linarith

private theorem mills_z0_le_two_div_N {n N : ℕ} (hn : 90000 ≤ n)
    (hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ)) :
    let z₀ := oneSidedRadius n N / √(n : ℝ)
    2 < z₀ ∧ (√(2 * π))⁻¹ * (1 / z₀) * Real.exp (-z₀ ^ 2 / 2) ≤ 2 / (N : ℝ) := by
  obtain ⟨_, h2_ge72, _, hc1_lb, hc1_le1⟩ := oneSided_default_params hn hceil_lb
  set z₀ := oneSidedRadius n N / √(n : ℝ)
  have hz₀_gt2 : 2 < z₀ :=
    two_lt_nazarovRadius_div_sqrt (by omega) (by linarith) (by linarith [h2_ge72.trans hceil_lb])
  refine ⟨hz₀_gt2, ?_⟩
  have hlow0 := gaussian_tail_lower (r := z₀) (by linarith)
  have hstd : stdPhi z₀ = 1 - oneSidedC1 N / (N : ℝ) :=
    stdPhi_nazarovRadius (by omega) (by linarith) (by linarith [h2_ge72.trans hceil_lb])
  rw [hstd, show 1 - (1 - oneSidedC1 N / (N : ℝ)) = oneSidedC1 N / (N : ℝ) by ring] at hlow0
  have h34 : (3 / 4 : ℝ) * (1 / z₀) ≤ 1 / z₀ - 1 / z₀ ^ 3 := by
    have : 1 / z₀ - 1 / z₀ ^ 3 = z₀⁻¹ * (1 - z₀⁻¹ ^ 2) := by field_simp
    have hinv : z₀⁻¹ ^ 2 < 1 / 4 := by
      rw [inv_pow, one_div, inv_lt_inv₀ (by positivity) (by norm_num)]; nlinarith
    rw [this, one_div]; nlinarith [show 0 < z₀⁻¹ by positivity]
  have hm1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h34 (by positivity : 0 ≤ 1 / √(2 * π)))
    (Real.exp_pos (-z₀ ^ 2 / 2)).le
  have hm2 := hm1.trans hlow0
  have hc_le : oneSidedC1 N / (N : ℝ) ≤ 1 / (N : ℝ) :=
    div_le_div_of_nonneg_right hc1_le1 (Nat.cast_nonneg N)
  have hrew : 1 / √(2 * π) * (3 / 4 * (1 / z₀)) * Real.exp (-z₀ ^ 2 / 2) =
      (3 / 4) * ((√(2 * π))⁻¹ * (1 / z₀) * Real.exp (-z₀ ^ 2 / 2)) := by
    rw [one_div (√(2 * π))]; ring
  have h2N : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
  linarith [hm2.trans hc_le, hrew, h2N, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private theorem measurable_projControl_const {n : ℕ} (w : Euc (2 * n)) :
    Measurable fun U : OrthogonalGroup (2 * n) ↦ projControl U w :=
  (continuous_projControl_uncurry n).measurable.comp (measurable_id.prodMk measurable_const)

private theorem counterexample_goodU_prob {n : ℕ} (hn : 90000 ≤ n) :
    let R₀ : ℝ := √(2 * (n : ℝ) - 3 * √(n : ℝ))
    let x₀ : Euc (2 * n) := R₀ • EuclideanSpace.single ⟨0, by omega⟩ 1
    (Real.exp (-20) / (144 * 10368)) ^ 2 ≤ (haarOrthogonal (2 * n)).real
      {U | (n : ℝ) - 2 * √(n : ℝ) ≤ ‖projControl U x₀‖ ^ 2 ∧ ‖projControl U x₀‖ ^ 2 ≤ (n : ℝ)} := by
  intro R₀ x₀
  set c_sh : ℝ := Real.exp (-20) / (144 * 10368)
  have hn1 : 1 ≤ n := by omega
  have h2n1 : 1 ≤ 2 * n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hsn_ge300 : (300 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have : (90000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hR₀_sq_pos : 0 < 2 * (n : ℝ) - 3 * √(n : ℝ) := by
    have : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.2 hR₀_sq_pos
  let i0 : Fin (2 * n) := ⟨0, h2n1⟩
  let GoodU : Set (OrthogonalGroup (2 * n)) :=
    {U | (n : ℝ) - 2 * √(n : ℝ) ≤ ‖projControl U x₀‖ ^ 2 ∧ ‖projControl U x₀‖ ^ 2 ≤ (n : ℝ)}
  let GoodU' : Set (OrthogonalGroup (2 * n)) :=
    {V | (n : ℝ) - 2 * √(n : ℝ) ≤
      ‖projFirstLM (Nat.le_mul_of_pos_left n two_pos) (orthAct V x₀)‖ ^ 2 ∧
      ‖projFirstLM (Nat.le_mul_of_pos_left n two_pos) (orthAct V x₀)‖ ^ 2 ≤ (n : ℝ)}
  have hGoodU'm : MeasurableSet GoodU' := by
    have hfn_m : Measurable fun V : OrthogonalGroup (2 * n) ↦
        ‖projFirstLM (Nat.le_mul_of_pos_left n two_pos) (orthAct V x₀)‖ ^ 2 :=
      ((continuous_norm.comp
        ((projFirstLM (Nat.le_mul_of_pos_left n two_pos)).continuous_of_finiteDimensional.comp
          ((continuous_orthAct_uncurry (2 * n)).comp
            (continuous_id.prodMk continuous_const)))).pow 2).measurable
    exact (measurableSet_le measurable_const hfn_m).inter (measurableSet_le hfn_m measurable_const)
  have hinv_eq : (haarOrthogonal (2 * n)).real GoodU = (haarOrthogonal (2 * n)).real GoodU' := by
    have hpre : Inv.inv ⁻¹' GoodU' = GoodU := by
      ext U; simp [GoodU, GoodU', projControl_apply, projFirstLM_apply, orthAct_symm]
    rw [← hpre, ← map_measureReal_apply measurable_inv hGoodU'm, Measure.map_inv_eq_self]
  change c_sh ^ 2 ≤ (haarOrthogonal (2 * n)).real GoodU
  rw [hinv_eq]
  let v₀ : sphere (0 : Euc (2 * n)) 1 := ⟨EuclideanSpace.single i0 1, by simp⟩
  have hx₀_eq : x₀ = R₀ • (v₀ : Euc (2 * n)) := rfl
  let S_sph : Set (sphere (0 : Euc (2 * n)) 1) :=
    {u | ((n : ℝ) - 2 * √(n : ℝ)) / R₀ ^ 2 ≤
        ‖projFirstLM (Nat.le_mul_of_pos_left n two_pos) (u : Euc (2 * n))‖ ^ 2 ∧
      ‖projFirstLM (Nat.le_mul_of_pos_left n two_pos) (u : Euc (2 * n))‖ ^ 2 ≤ (n : ℝ) / R₀ ^ 2}
  have hproj_sph_m : Measurable fun u : sphere (0 : Euc (2 * n)) 1 ↦
      ‖projFirstLM (Nat.le_mul_of_pos_left n two_pos) (u : Euc (2 * n))‖ ^ 2 :=
    ((continuous_norm.comp
      ((projFirstLM (Nat.le_mul_of_pos_left n two_pos)).continuous_of_finiteDimensional.comp
        continuous_subtype_val)).pow 2).measurable
  have hSm : MeasurableSet S_sph :=
    (measurableSet_le measurable_const hproj_sph_m).inter
      (measurableSet_le hproj_sph_m measurable_const)
  have hred1 : (haarOrthogonal (2 * n)).real GoodU' =
      (TauCeti.Probability.uniformSphereMeasure (Euc (2 * n))).real S_sph := by
    have hm_act : Measurable fun V : OrthogonalGroup (2 * n) ↦
        (⟨orthAct V (v₀ : Euc (2 * n)), by simp⟩ : sphere (0 : Euc (2 * n)) 1) :=
      (((continuous_orthAct_uncurry (2 * n)).comp
        (continuous_id.prodMk continuous_const)).subtype_mk _).measurable
    rw [← haarOrthogonal_map_unit h2n1 v₀, map_measureReal_apply hm_act hSm]
    congr 1; ext V
    simp only [GoodU', S_sph, mem_ofPred_eq, Set.mem_preimage, hx₀_eq, map_smul, norm_smul,
      Real.norm_of_nonneg hR₀_pos.le, mul_pow, div_le_iff₀ (sq_pos_of_pos hR₀_pos),
      le_div_iff₀ (sq_pos_of_pos hR₀_pos), mul_comm (R₀ ^ 2)]
  rw [hred1, ← TauCeti.Probability.stdGaussian_map_sphereDirection v₀,
    map_measureReal_apply (TauCeti.measurable_sphereDirection v₀) hSm]
  let EC : Set (Euc n) := {w | (n : ℝ) - √(n : ℝ) ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (n : ℝ)}
  let EA : Set (Euc n) :=
    {w | (n : ℝ) - 3 * √(n : ℝ) ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ (n : ℝ) - 2 * √(n : ℝ)}
  have hECm : MeasurableSet EC :=
    (measurableSet_le measurable_const (measurable_norm.pow_const 2)).inter
      (measurableSet_le (measurable_norm.pow_const 2) measurable_const)
  have hEAm : MeasurableSet EA :=
    (measurableSet_le measurable_const (measurable_norm.pow_const 2)).inter
      (measurableSet_le (measurable_norm.pow_const 2) measurable_const)
  have hsub : (fun z : Euc (2 * n) ↦ (projControl 1 z, projAction 1 z)) ⁻¹' (EC ×ˢ EA) ⊆
      TauCeti.sphereDirection v₀ ⁻¹' S_sph := by
    intro z ⟨hzC, hzA⟩
    have hz_sq := norm_sq_eq_projControl_add_projAction 1 z
    have hz_pos_sq : 0 < ‖z‖ ^ 2 := by
      have : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith [hzC.1, hzA.1]
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_pos_sq
    have hproj1 : projControl 1 z = projFirstLM (Nat.le_mul_of_pos_left n two_pos) z := by
      simp [projControl_apply, projFirstLM_apply]
    have hdir : ‖projFirstLM (Nat.le_mul_of_pos_left n two_pos)
        (TauCeti.sphereDirection v₀ z : Euc (2 * n))‖ ^ 2 = ‖projControl 1 z‖ ^ 2 / ‖z‖ ^ 2 := by
      rw [TauCeti.coe_sphereDirection_of_ne_zero v₀ hz_ne, hproj1]
      have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz_ne
      have hnx : ‖projFirstLM (Nat.le_mul_of_pos_left n two_pos) z‖ =
          ‖z‖ * ‖projFirstLM (Nat.le_mul_of_pos_left n two_pos) (NormedSpace.normalize z)‖ := by
        conv_lhs => rw [← NormedSpace.norm_smul_normalize z]
        rw [map_smul, norm_smul, Real.norm_of_nonneg hnz.le]
      rw [hnx, mul_pow, mul_div_cancel_left₀ _ hz_pos_sq.ne']
    change _ ∈ S_sph
    simp only [S_sph, mem_ofPred_eq, hdir]
    have hR₀2 : R₀ ^ 2 = 2 * (n : ℝ) - 3 * √(n : ℝ) := Real.sq_sqrt hR₀_sq_pos.le
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ (sq_pos_of_pos hR₀_pos) hz_pos_sq, hR₀2, hz_sq]
      have : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith [hzC.1, hzA.2]
    · rw [div_le_div_iff₀ hz_pos_sq (sq_pos_of_pos hR₀_pos), hR₀2, hz_sq]
      nlinarith [hzC.2, hzA.1]
  refine le_trans ?_ (measureReal_mono hsub)
  have hmp := measurePreserving_projControl_prod_projAction (n := n) 1
  rw [show stdGaussian (Euc (2 * n)) = gaussianMeasure (2 * n) from rfl,
    hmp.measureReal_preimage (hECm.prod hEAm).nullMeasurableSet, measureReal_prod_prod, sq]
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hlaw : (gaussianMeasure n).map (fun w : Euc n ↦ ‖w‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure n := by
    rw [gaussianMeasure_eq_stdGaussian, TauCeti.Probability.stdGaussian_map_norm_sq,
      finrank_euclideanSpace_fin]
  have hEC_lb : c_sh ≤ (gaussianMeasure n).real EC := by
    have hpre : EC = (fun w : Euc n ↦ ‖w‖ ^ 2) ⁻¹' Icc ((n : ℝ) - √(n : ℝ)) (n : ℝ) := rfl
    rw [hpre, ← map_measureReal_apply (measurable_norm.pow_const 2) measurableSet_Icc, hlaw]
    have hsub := chiSquared_subinterval_prob_ge (k := n) (a := (n : ℝ) - √(n : ℝ)) (b := (n : ℝ))
      (by omega) (by linarith) (by linarith) le_rfl
    simpa [c_sh, sub_sub_cancel, div_self hsn_pos.ne'] using hsub
  have hEA_lb : c_sh ≤ (gaussianMeasure n).real EA := by
    have hpre : EA = (fun w : Euc n ↦ ‖w‖ ^ 2) ⁻¹'
        Icc ((n : ℝ) - 3 * √(n : ℝ)) ((n : ℝ) - 2 * √(n : ℝ)) := rfl
    rw [hpre, ← map_measureReal_apply (measurable_norm.pow_const 2) measurableSet_Icc, hlaw]
    have hd : ((n : ℝ) - 2 * √(n : ℝ)) - ((n : ℝ) - 3 * √(n : ℝ)) = √(n : ℝ) := by ring
    have hsub := chiSquared_subinterval_prob_ge (k := n) (a := (n : ℝ) - 3 * √(n : ℝ))
      (b := (n : ℝ) - 2 * √(n : ℝ)) (by omega) (by linarith) (by linarith) (by linarith)
    simpa [c_sh, hd, div_self hsn_pos.ne'] using hsub
  exact mul_le_mul hEC_lb hEA_lb (by positivity) measureReal_nonneg

private theorem counterexample_highDeg_prob {n : ℕ} (hn : 90000 ≤ n) {y : Euc n}
    (hy1 : (n : ℝ) - 2 * √(n : ℝ) ≤ ‖y‖ ^ 2) (hy2 : ‖y‖ ^ 2 ≤ (n : ℝ)) :
    ((3 / 32 : ℝ) * Real.exp (-2000)) ^ 2 / 24 ≤
      (nazarovDraw n (nazarovDefaultN n)).real
        {g | y ∈ nazarovHighDegreeFlaps (oneSidedRadius n (nazarovDefaultN n)) g 2} := by
  set κ : ℝ := (3 / 32 : ℝ) * Real.exp (-2000)
  set N := nazarovDefaultN n
  set r := oneSidedRadius n N
  have hκ_pos : 0 < κ := by positivity
  have hκ_le1 : κ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.exp 2000 := le_of_lt (Real.one_lt_exp_iff.2 (by norm_num))
    have h2 : Real.exp (-2000) ≤ 1 := by rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ h1
    dsimp [κ]; linarith
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  obtain ⟨hsn_ge300, h2_ge72, hN2, hc1_lb, _⟩ := oneSided_default_params hn hceil_lb
  obtain ⟨hceil_ub, h2_inv_le⟩ := oneSided_defaultN_bounds hn
  have hy_pos_sq : 0 < ‖y‖ ^ 2 := by
    have : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith [hy1]
  have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_pos_sq
  have hy_ub : ‖y‖ ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le hy2
  have hprob_sum : (nazarovDraw n N).real {g | y ∈ nazarovBody r g} +
      (nazarovDraw n N).real {g | y ∈ nazarovUniqueUnion r g} +
      (nazarovDraw n N).real {g | y ∈ nazarovHighDegreeFlaps r g 2} = 1 := by
    let SB : Set (Fin N → Euc n) := {g | y ∈ nazarovBody r g}
    let SU : Set (Fin N → Euc n) := {g | y ∈ nazarovUniqueUnion r g}
    let SD : Set (Fin N → Euc n) := {g | y ∈ nazarovHighDegreeFlaps r g 2}
    have hSB_eq : SB = ⋂ i ∈ (univ : Finset (Fin N)), {g : Fin N → Euc n | ⟪y, g i⟫ ≤ r} := by
      ext g; simp [SB, mem_nazarovBody_iff, hy_ub]
    have hSBm : MeasurableSet SB := by
      rw [hSB_eq]
      exact Finset.measurableSet_biInter univ fun i _ ↦
        measurableSet_le
          ((Continuous.inner (f := fun _ : Euc n ↦ y) continuous_const
            continuous_id).measurable.comp (measurable_pi_apply i)) measurable_const
    have hSUm : MeasurableSet SU := by
      have hpre : (fun g : Fin N → Euc n ↦ (g, y)) ⁻¹'
          {q : (Fin N → Euc n) × Euc n | q.2 ∈ nazarovUniqueUnion r q.1} = SU := by ext g; rfl
      rw [← hpre]
      exact (measurableSet_uncurry_nazarovUniqueUnion n N r).preimage
        (measurable_id.prodMk measurable_const)
    have hSDm : MeasurableSet SD := by
      have hpre : (fun g : Fin N → Euc n ↦ (g, y)) ⁻¹'
          {q : (Fin N → Euc n) × Euc n | q.2 ∈ nazarovHighDegreeFlaps r q.1 2} = SD := by
        ext g; rfl
      rw [← hpre]
      exact (measurableSet_uncurry_nazarovHighDegreeFlaps n N r 2).preimage
        (measurable_id.prodMk measurable_const)
    have huniv : SB ∪ (SU ∪ SD) = univ := by
      ext g
      simp only [mem_union, mem_univ, iff_true, SB, SU, SD, mem_ofPred_eq]
      by_cases hB : y ∈ nazarovBody r g
      · exact Or.inl hB
      · right
        have hyb : y ∈ closedBall (0 : Euc n) √(n : ℝ) := by simpa using hy_ub
        have hmem : y ∈ closedBall 0 √(n : ℝ) \ nazarovBody r g := ⟨hyb, hB⟩
        rwa [(ball_diff_nazarovBody_eq_unique_union_highDegree r g).1] at hmem
    have hd1 : Disjoint SB (SU ∪ SD) := Set.disjoint_left.2 fun g hgB hgUD ↦ by
      have hmem : y ∈ nazarovUniqueUnion r g ∪ nazarovHighDegreeFlaps r g 2 := hgUD
      rw [← (ball_diff_nazarovBody_eq_unique_union_highDegree r g).1] at hmem
      exact hmem.2 hgB
    have hd2 : Disjoint SU SD := Set.disjoint_left.2 fun g hgU hgD ↦
      Set.disjoint_left.1 (ball_diff_nazarovBody_eq_unique_union_highDegree r g).2 hgU hgD
    have htr := congrArg (nazarovDraw n N).real huniv
    have hun1 : (nazarovDraw n N).real (SB ∪ (SU ∪ SD)) =
        (nazarovDraw n N).real SB + (nazarovDraw n N).real (SU ∪ SD) := by
      simp only [measureReal_def, measure_union hd1 (hSUm.union hSDm),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hun2 : (nazarovDraw n N).real (SU ∪ SD) =
        (nazarovDraw n N).real SU + (nazarovDraw n N).real SD := by
      simp only [measureReal_def, measure_union hd2 hSDm,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [probReal_univ, hun1, hun2, ← add_assoc] at htr
    exact htr
  set u := 1 - stdPhi (r / ‖y‖)
  have hu_nonneg : 0 ≤ u := sub_nonneg.2 (cdf_le_one _ _)
  have hu_le1 : u ≤ 1 := by dsimp [u]; linarith [cdf_nonneg (gaussianReal 0 1) (r / ‖y‖)]
  have hu_lb : κ / (N : ℝ) ≤ u := by
    have hr_pos : 0 < r :=
      nazarovRadius_pos hn1 (by linarith) (by linarith [h2_ge72.trans hceil_lb])
    have hr_sq_ub := nazarovRadius_sq_le_six_mul_sqrt hn (by linarith) h2_inv_le hceil_ub
      (by linarith [h2_ge72.trans hceil_lb])
    have hz2 : 2 < r / √(n : ℝ) :=
      two_lt_nazarovRadius_div_sqrt hn1 (by linarith) (by linarith [h2_ge72.trans hceil_lb])
    have hny_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
    have hzy_ge : r / √(n : ℝ) ≤ r / ‖y‖ := div_le_div_of_nonneg_left hr_pos.le hny_pos hy_ub
    have hlow_y := gaussian_tail_lower (r := r / ‖y‖) (by linarith)
    have hub_n := gaussian_tail_le_mills (r := r / √(n : ℝ)) (by linarith)
    dsimp only [r] at hub_n; rw [oneSidedRadius_eq_nazarovRadius] at hub_n
    rw [stdPhi_nazarovRadius hn1 (by linarith) (by linarith [h2_ge72.trans hceil_lb]),
      show 1 - (1 - oneSidedC1 N / (N : ℝ)) = oneSidedC1 N / (N : ℝ) by ring] at hub_n
    have hcoef : (3 / 8) * (√(n : ℝ) / r) ≤ 1 / (r / ‖y‖) - 1 / (r / ‖y‖) ^ 3 := by
      have hpos_z : 0 < r / ‖y‖ := by linarith only [hz2, hzy_ge]
      have hinv_sq : (r / ‖y‖)⁻¹ ^ 2 < 1 / 4 := by
        rw [inv_pow, one_div, inv_lt_inv₀ (sq_pos_of_pos hpos_z) (by norm_num)]
        nlinarith only [hz2, hzy_ge]
      have h1 : (3 / 4) * (1 / (r / ‖y‖)) ≤ 1 / (r / ‖y‖) - 1 / (r / ‖y‖) ^ 3 := by
        have : 1 / (r / ‖y‖) - 1 / (r / ‖y‖) ^ 3 = (r / ‖y‖)⁻¹ * (1 - (r / ‖y‖)⁻¹ ^ 2) := by
          field_simp
        rw [this, one_div]; nlinarith only [hinv_sq, inv_pos.2 hpos_z]
      have hny_half : √(n : ℝ) / 2 ≤ ‖y‖ := by
        rw [div_le_iff₀ two_pos]
        refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 ?_
        rw [Real.sq_sqrt hn_pos.le]
        have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        nlinarith only [hy1, hsn2, hsn_ge300]
      have h2 : (3 / 8) * (√(n : ℝ) / r) ≤ (3 / 4) * (1 / (r / ‖y‖)) := by
        rw [one_div_div]
        have hdiv := div_le_div_of_nonneg_right hny_half hr_pos.le
        linarith only [hdiv, show (√(n : ℝ) / 2) / r = (1 / 2) * (√(n : ℝ) / r) by ring]
      exact h2.trans h1
    have hexp_gap : -(r / √(n : ℝ)) ^ 2 / 2 - 2000 ≤ -(r / ‖y‖) ^ 2 / 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hn_pos.le, neg_div, neg_div, div_div, div_div,
        mul_comm (n : ℝ) 2, mul_comm (‖y‖ ^ 2) 2]
      suffices hdiff : r ^ 2 / (2 * ‖y‖ ^ 2) - r ^ 2 / (2 * (n : ℝ)) ≤ 2000 by linarith only [hdiff]
      have hsub : r ^ 2 / (2 * ‖y‖ ^ 2) - r ^ 2 / (2 * (n : ℝ)) =
          r ^ 2 * ((n : ℝ) - ‖y‖ ^ 2) / (2 * (n : ℝ) * ‖y‖ ^ 2) := by field_simp
      rw [hsub, div_le_iff₀ (by positivity)]
      have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hy_half : (n : ℝ) / 2 ≤ ‖y‖ ^ 2 := by nlinarith only [hy1, hsn2, hsn_ge300]
      have hnum : r ^ 2 * ((n : ℝ) - ‖y‖ ^ 2) ≤ 6 * (n : ℝ) * √(n : ℝ) * (2 * √(n : ℝ)) :=
        mul_le_mul hr_sq_ub (by linarith only [hy1] : (n : ℝ) - ‖y‖ ^ 2 ≤ 2 * √(n : ℝ))
          (by linarith only [hy2]) (by positivity)
      have hr2_ub : 6 * (n : ℝ) * √(n : ℝ) * (2 * √(n : ℝ)) = 12 * (n : ℝ) * (n : ℝ) := by
        nlinarith only [hsn2]
      nlinarith only [hnum, hr2_ub, hy_half, hn_pos]
    calc κ / (N : ℝ)
        = (3 / 8) * Real.exp (-2000) * ((1 / 4 : ℝ) / (N : ℝ)) := by dsimp [κ]; ring
      _ ≤ (3 / 8) * Real.exp (-2000) * (oneSidedC1 N / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc1_lb (Nat.cast_nonneg N))
            (by positivity)
      _ ≤ (3 / 8) * Real.exp (-2000) *
            ((√(2 * π))⁻¹ * (1 / (r / √(n : ℝ))) * Real.exp (-(r / √(n : ℝ)) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hub_n (by positivity)
      _ = 1 / √(2 * π) * ((3 / 8) * (√(n : ℝ) / r)) *
            Real.exp (-(r / √(n : ℝ)) ^ 2 / 2 - 2000) := by
          rw [one_div_div, sub_eq_add_neg, Real.exp_add]; field_simp
      _ ≤ 1 / √(2 * π) * (1 / (r / ‖y‖) - 1 / (r / ‖y‖) ^ 3) *
            Real.exp (-(r / ‖y‖) ^ 2 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcoef (by positivity))
            (Real.exp_le_exp.2 hexp_gap) (Real.exp_pos _).le
            (mul_nonneg (by positivity) ((by positivity : 0 ≤
              (3 / 8) * (√(n : ℝ) / r)).trans hcoef))
      _ ≤ u := hlow_y
  set m : ℕ := N - 1
  have hm1 : 1 ≤ m := by omega
  have hN_eq : N = m + 1 := by omega
  let g_poly : ℝ → ℝ := fun z ↦ (1 - z) ^ m * (1 + (m : ℝ) * z)
  have hanti : AntitoneOn g_poly (Icc 0 1) := by
    have hd : ∀ z : ℝ, HasDerivAt g_poly
        (-(m : ℝ) * ((m : ℝ) + 1) * z * (1 - z) ^ (m - 1)) z := fun z ↦ by
      have hm_eq : m = (m - 1) + 1 := by omega
      have hd1 : HasDerivAt (fun w : ℝ ↦ (1 - w) ^ m) (-(m : ℝ) * (1 - z) ^ (m - 1)) z := by
        have h := ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).pow m
        exact h.congr_deriv (by dsimp; ring)
      have hd2 : HasDerivAt (fun w : ℝ ↦ 1 + (m : ℝ) * w) (m : ℝ) z := by
        have h := (hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_id z).const_mul (m : ℝ))
        exact h.congr_deriv (by ring)
      refine (hd1.mul hd2).congr_deriv ?_
      have hpow : (1 - z) ^ m = (1 - z) ^ (m - 1) * (1 - z) := by
        conv_lhs => rw [hm_eq, pow_succ]
      rw [hpow]; ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun z _ ↦ (hd z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
    rw [interior_Icc] at hz
    rw [(hd z).deriv]
    have hpos : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) * z * (1 - z) ^ (m - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (by positivity)) hz.1.le)
        (pow_nonneg (by linarith [hz.2]) _)
    linarith
  have hval_u : (nazarovDraw n N).real {g | y ∈ nazarovBody r g} +
      (nazarovDraw n N).real {g | y ∈ nazarovUniqueUnion r g} = g_poly u := by
    rw [prob_mem_nazarovBody hy_ne r, prob_mem_nazarovUniqueUnion hy_ne r]
    simp only [hy_ub, ↓reduceIte]
    have hp : stdPhi (r / ‖y‖) = 1 - u := by dsimp [u]; ring
    rw [hp, show N - 1 = m from rfl, hN_eq, pow_succ, Nat.cast_add, Nat.cast_one]
    dsimp [g_poly]; ring
  have hv_mem : κ / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one (by exact_mod_cast (by omega : 0 < N)) |>.2
      (hκ_le1.trans (by exact_mod_cast (by omega : 1 ≤ N)))⟩
  have hg_le : g_poly u ≤ g_poly (κ / (N : ℝ)) := hanti hv_mem ⟨hu_nonneg, hu_le1⟩ hu_lb
  set t : ℝ := (m : ℝ) * (κ / (N : ℝ))
  have ht_lb : κ / 2 ≤ t := by
    dsimp [t]
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [div_le_iff₀ two_pos]
    have hm_ge : (N : ℝ) ≤ 2 * (m : ℝ) := by
      rw [hN_eq, Nat.cast_add, Nat.cast_one]; exact_mod_cast (by omega : m + 1 ≤ 2 * m)
    calc κ = (N : ℝ) * (κ / (N : ℝ)) := (mul_div_cancel₀ κ hN_pos.ne').symm
      _ ≤ (2 * (m : ℝ)) * (κ / (N : ℝ)) := mul_le_mul_of_nonneg_right hm_ge (by positivity)
      _ = t * 2 := by dsimp [t]; ring
  have ht_ub : t ≤ 1 := by
    dsimp [t]
    calc (m : ℝ) * (κ / (N : ℝ)) ≤ (N : ℝ) * (κ / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (by positivity)
      _ = κ := mul_div_cancel₀ _ (by exact_mod_cast (by omega : N ≠ 0))
      _ ≤ 1 := hκ_le1
  have hg_exp : g_poly (κ / (N : ℝ)) ≤ Real.exp (-t) * (1 + t) := by
    dsimp [g_poly]
    have h1 : 1 - κ / (N : ℝ) ≤ Real.exp (-(κ / (N : ℝ))) := by
      linarith [Real.add_one_le_exp (-(κ / (N : ℝ)))]
    have hpow : (1 - κ / (N : ℝ)) ^ m ≤ Real.exp (-t) := by
      calc (1 - κ / (N : ℝ)) ^ m ≤ (Real.exp (-(κ / (N : ℝ)))) ^ m :=
            pow_le_pow_left₀ (by linarith [hv_mem.2]) h1 m
        _ = Real.exp (-t) := by rw [← Real.exp_nat_mul]; dsimp [t]; congr 1; ring
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hexp_t2 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t) 3
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  have hprod_ub : Real.exp (-t) * (1 + t) ≤ 1 - κ ^ 2 / 24 := by
    have h1 : (1 + t) ≤ (1 - κ ^ 2 / 24) * (1 + t + t ^ 2 / 2) := by
      have ht2 : κ ^ 2 / 4 ≤ t ^ 2 := by
        have := mul_self_le_mul_self (by positivity) ht_lb
        linarith [show (κ / 2) * (κ / 2) = κ ^ 2 / 4 by ring, sq t]
      have ht2_ub : t ^ 2 ≤ 1 := by
        calc t ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) ht_ub 2
          _ = 1 := one_pow 2
      have hkt : κ ^ 2 * t ≤ κ ^ 2 := mul_le_of_le_one_right (sq_nonneg κ) ht_ub
      have hkt2 : κ ^ 2 * t ^ 2 ≤ κ ^ 2 := mul_le_of_le_one_right (sq_nonneg κ) ht2_ub
      linarith [sq_nonneg κ]
    have h2 := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left hexp_t2 (by nlinarith [hκ_le1])))
      (Real.exp_pos (-t)).le
    rwa [← mul_assoc, mul_comm (Real.exp (-t)) (1 - κ ^ 2 / 24), mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one] at h2
  linarith [hprob_sum, hval_u, hg_le, hg_exp, hprod_ub]

/-- **Case-1 counterexample for literal constant-$q$ reading of Lemma 15 (`lem:ev1`,
`one-sided-adaptive-2.tex:483-488, 723`)**:
at fixed $q = 1$, there exists a deterministic zero-error one-sided $1$-query algorithm on
$\mathbb{R}^{2n}$ whose query lands in $\bigcup_{|T| \ge 2} F_T$ (violating `eventE1 1`) with
probability bounded away from $0$ uniformly for all $n \ge 90000$ (confirming that Lemma 15's
union bound $(2 c_1)^q / q! = o(1)$ in `one-sided-adaptive-2.tex:723` requires $q(n) \to \infty$,
which holds at the theorem's invocation $q(n) = \lfloor n^{0.05} \rfloor$). -/
theorem counterexample_lem_ev1_q_eq_one :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ≥ 90000,
      ∃ T : DetAdaptiveAlg (2 * n), T.depth ≤ 1 ∧ IsDetOneSided T ∧
        δ ≤ (oneSidedMeasure n (nazarovDefaultN n)).real
          {ω | ¬ eventE1 1 (oneSidedRadius n (nazarovDefaultN n)) T ω} := by
  set c_sh : ℝ := Real.exp (-20) / (144 * 10368)
  set κ : ℝ := (3 / 32 : ℝ) * Real.exp (-2000)
  refine ⟨c_sh ^ 2 * (κ ^ 2 / 24), by positivity, fun n hn ↦ ?_⟩
  set N := nazarovDefaultN n
  set r := oneSidedRadius n N
  let R₀ : ℝ := √(2 * (n : ℝ) - 3 * √(n : ℝ))
  let x₀ : Euc (2 * n) := R₀ • EuclideanSpace.single ⟨0, by omega⟩ 1
  let T : DetAdaptiveAlg (2 * n) := .node x₀ (.leaf true) (.leaf true)
  refine ⟨T, by simp [T], fun L _ ↦ by
    simp only [T, evalSet_node, evalSet_leaf]
    cases @decide (x₀ ∈ L) (Classical.propDecidable _) <;> rfl, ?_⟩
  let GoodU : Set (OrthogonalGroup (2 * n)) :=
    {U | (n : ℝ) - 2 * √(n : ℝ) ≤ ‖projControl U x₀‖ ^ 2 ∧ ‖projControl U x₀‖ ^ 2 ≤ (n : ℝ)}
  have hGoodUm : MeasurableSet GoodU :=
    (measurableSet_le measurable_const
      ((measurable_norm.comp (measurable_projControl_const x₀)).pow_const 2)).inter
      (measurableSet_le
        ((measurable_norm.comp (measurable_projControl_const x₀)).pow_const 2) measurable_const)
  have hGoodU_prob : c_sh ^ 2 ≤ (haarOrthogonal (2 * n)).real GoodU :=
    counterexample_goodU_prob hn
  let ProdEvent : Set (OneSidedSample n N) :=
    {ω | ω.1 ∈ GoodU ∧ projControl ω.1 x₀ ∈ nazarovHighDegreeFlaps r ω.2.1 2}
  have hsub_fail : ProdEvent ⊆ {ω | ¬ eventE1 1 r T ω} := fun ω ⟨hU, hdog⟩ hE1 ↦ by
    have hx₀_tilde : x₀ ∈ tildeQueries T r ω := by
      rw [mem_tildeQueries_iff]
      refine ⟨?_, Real.le_sqrt_of_sq_le hU.2⟩
      exact mem_queriesSet_node.2 (Or.inl rfl)
    have hle1 := hE1.1 x₀ hx₀_tilde
    have hge2 := mem_nazarovHighDegreeFlaps_iff_flapCount.1 hdog
    omega
  refine le_trans ?_ (measureReal_mono hsub_fail)
  have hPm : MeasurableSet ProdEvent :=
    MeasurableSet.inter (hGoodUm.preimage measurable_fst)
      ((measurableSet_uncurry_nazarovHighDegreeFlaps n N r 2).preimage
        ((measurable_fst.comp measurable_snd).prodMk
          ((continuous_projControl_uncurry n).measurable.comp
            (measurable_fst.prodMk measurable_const))))
  rw [measureReal_def, oneSidedMeasure_eq_prod, Measure.prod_apply hPm]
  have hinner : ∀ U : OrthogonalGroup (2 * n),
      GoodU.indicator (fun _ ↦ ENNReal.ofReal (κ ^ 2 / 24)) U ≤
        ((nazarovDraw n N).prod (nazarovDraw n N)) {gv | (U, gv) ∈ ProdEvent} := fun U ↦ by
    by_cases hU : U ∈ GoodU
    · rw [indicator_of_mem hU]
      have heq_set : {gv : (Fin N → Euc n) × (Fin N → Euc n) | (U, gv) ∈ ProdEvent} =
          {g | projControl U x₀ ∈ nazarovHighDegreeFlaps r g 2} ×ˢ Set.univ := by
        ext gv; simp [ProdEvent, hU]
      rw [heq_set, Measure.prod_prod, measure_univ, mul_one, ENNReal.ofReal_le_iff_le_toReal
        (measure_ne_top _ _)]
      exact counterexample_highDeg_prob hn hU.1 hU.2
    · simp [hU]
  have hlint : ENNReal.ofReal (κ ^ 2 / 24) * haarOrthogonal (2 * n) GoodU ≤
      ∫⁻ U, ((nazarovDraw n N).prod (nazarovDraw n N)) {gv | (U, gv) ∈ ProdEvent}
        ∂haarOrthogonal (2 * n) := by
    calc ENNReal.ofReal (κ ^ 2 / 24) * haarOrthogonal (2 * n) GoodU
        = ∫⁻ _ in GoodU, ENNReal.ofReal (κ ^ 2 / 24) ∂haarOrthogonal (2 * n) :=
          (setLIntegral_const GoodU _).symm
      _ = ∫⁻ U, GoodU.indicator (fun _ ↦ ENNReal.ofReal (κ ^ 2 / 24)) U
            ∂haarOrthogonal (2 * n) := (lintegral_indicator hGoodUm _).symm
      _ ≤ _ := lintegral_mono hinner
  have hfin : (∫⁻ U, ((nazarovDraw n N).prod (nazarovDraw n N)) {gv | (U, gv) ∈ ProdEvent}
      ∂haarOrthogonal (2 * n)) ≠ ⊤ := by
    have hpa := Measure.prod_apply (μ := haarOrthogonal (2 * n))
      (ν := (nazarovDraw n N).prod (nazarovDraw n N)) hPm
    change (∫⁻ x, ((nazarovDraw n N).prod (nazarovDraw n N)) (Prod.mk x ⁻¹' ProdEvent)
      ∂haarOrthogonal (2 * n)) ≠ ⊤
    rw [← hpa]
    exact measure_ne_top (oneSidedMeasure n N) ProdEvent
  have htr := ENNReal.toReal_mono hfin hlint
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at htr
  calc c_sh ^ 2 * (κ ^ 2 / 24)
      = (κ ^ 2 / 24) * c_sh ^ 2 := mul_comm _ _
    _ ≤ (κ ^ 2 / 24) * (haarOrthogonal (2 * n)).real GoodU :=
        mul_le_mul_of_nonneg_left hGoodU_prob (by positivity)
    _ ≤ _ := htr

private theorem oneSided_Ug_bound {n N : ℕ}
    {E : OrthogonalGroup (2 * n) → Set (Fin N → Euc n)} {B : ℝ} (hB : 0 ≤ B)
    (hEm : MeasurableSet {p : OrthogonalGroup (2 * n) × (Fin N → Euc n) | p.2 ∈ E p.1})
    (hub : ∀ U, (nazarovDraw n N).real (E U) ≤ B) :
    (oneSidedMeasure n N).real {ω | ω.2.1 ∈ E ω.1} ≤ B := by
  have hpre : MeasurableSet {ω : OneSidedSample n N | ω.2.1 ∈ E ω.1} :=
    hEm.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  rw [measureReal_def, oneSidedMeasure_eq_prod, Measure.prod_apply hpre]
  have h1 : ∀ U : OrthogonalGroup (2 * n),
      ((nazarovDraw n N).prod (nazarovDraw n N)) {gv | gv.1 ∈ E U} ≤ ENNReal.ofReal B := fun U ↦ by
    have hprod : {gv : (Fin N → Euc n) × (Fin N → Euc n) | gv.1 ∈ E U} = E U ×ˢ Set.univ := by
      ext ⟨g, v⟩; simp
    rw [hprod, Measure.prod_prod, measure_univ, mul_one]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hB).2 (hub U)
  have hlint : ∫⁻ U, ((nazarovDraw n N).prod (nazarovDraw n N)) {gv | gv.1 ∈ E U}
      ∂haarOrthogonal (2 * n) ≤ ENNReal.ofReal B :=
    (lintegral_mono h1).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  exact ENNReal.toReal_le_of_le_ofReal hB hlint

private theorem measurableSet_projControl_mem_flap_pair {n N : ℕ} (r : ℝ) (i : Fin N)
    (x : Euc (2 * n)) :
    MeasurableSet {p : OrthogonalGroup (2 * n) × (Fin N → Euc n) |
      projControl p.1 x ∈ nazarovFlap r (p.2 i)} := by
  have hc : Measurable fun p : OrthogonalGroup (2 * n) × (Fin N → Euc n) ↦ projControl p.1 x :=
    (measurable_projControl_const x).comp measurable_fst
  have hgi : Measurable fun p : OrthogonalGroup (2 * n) × (Fin N → Euc n) ↦ p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have heq : {p : OrthogonalGroup (2 * n) × (Fin N → Euc n) |
      projControl p.1 x ∈ nazarovFlap r (p.2 i)} =
      {p | ‖projControl p.1 x‖ ≤ √(n : ℝ)} ∩ {p | ¬ ⟪projControl p.1 x, p.2 i⟫ ≤ r} := by
    ext p; simp [mem_nazarovFlap_iff]
  rw [heq]
  exact (measurableSet_le (measurable_norm.comp hc) measurable_const).inter
    (measurableSet_le ((@continuous_inner ℝ (Euc n) _ _ _).measurable.comp (hc.prodMk hgi))
      measurable_const).compl

private theorem measurableSet_E1_query {n N qn : ℕ} (r : ℝ) (x : Euc (2 * n)) :
    MeasurableSet ({p : OrthogonalGroup (2 * n) × (Fin N → Euc n) |
      ‖projControl p.1 x‖ ≤ √(n : ℝ)} ∩
      {p | projControl p.1 x ∈ nazarovHighDegreeFlaps r p.2 qn}) := by
  have hc : Measurable fun p : OrthogonalGroup (2 * n) × (Fin N → Euc n) ↦ projControl p.1 x :=
    (measurable_projControl_const x).comp measurable_fst
  have hpre : (fun p : OrthogonalGroup (2 * n) × (Fin N → Euc n) ↦ (p.2, projControl p.1 x)) ⁻¹'
      {q : (Fin N → Euc n) × Euc n | q.2 ∈ nazarovHighDegreeFlaps r q.1 qn} =
      {p | projControl p.1 x ∈ nazarovHighDegreeFlaps r p.2 qn} := by ext p; rfl
  refine (measurableSet_le (measurable_norm.comp hc) measurable_const).inter ?_
  rw [← hpre]
  exact (measurableSet_uncurry_nazarovHighDegreeFlaps n N r qn).preimage (measurable_snd.prodMk hc)

private theorem measurableSet_E2_query {n N qn : ℕ} (r : ℝ) (x : Euc (2 * n)) :
    MeasurableSet ({p : OrthogonalGroup (2 * n) × (Fin N → Euc n) |
      ‖projControl p.1 x‖ < √(n : ℝ) - 100 * (qn : ℝ)} ∩
      ⋃ i : Fin N, {p | projControl p.1 x ∈ nazarovFlap r (p.2 i)}) := by
  have hc : Measurable fun p : OrthogonalGroup (2 * n) × (Fin N → Euc n) ↦ projControl p.1 x :=
    (measurable_projControl_const x).comp measurable_fst
  exact (measurableSet_lt (measurable_norm.comp hc) measurable_const).inter
    (MeasurableSet.iUnion fun i ↦ measurableSet_projControl_mem_flap_pair r i x)

private theorem sum_fin_two_div_exp10 {N qn : ℕ} (hN : N ≠ 0) {f : Fin N → ℝ}
    (hf : ∀ i, f i ≤ (2 / (N : ℝ)) * Real.exp (-10 * (qn : ℝ))) :
    ∑ i ∈ (univ : Finset (Fin N)), f i ≤ 2 * Real.exp (-10 * (qn : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  calc ∑ i ∈ (univ : Finset (Fin N)), f i
      ≤ ∑ _ ∈ (univ : Finset (Fin N)), (2 / (N : ℝ)) * Real.exp (-10 * (qn : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hf i
    _ = 2 * Real.exp (-10 * (qn : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

private theorem sum_Qall_exp10 {α : Type*} {Qall : Finset α} {qn : ℕ}
    (hQcard : Qall.card ≤ 2 ^ qn) {g : α → ℝ}
    (hg : ∀ x ∈ Qall, g x ≤ 2 * Real.exp (-10 * (qn : ℝ))) :
    ∑ x ∈ Qall, g x ≤ 2 * ((2 / Real.exp 10) ^ qn) := by
  calc ∑ x ∈ Qall, g x ≤ ∑ _ ∈ Qall, 2 * Real.exp (-10 * (qn : ℝ)) := Finset.sum_le_sum hg
    _ = (Qall.card : ℝ) * (2 * Real.exp (-10 * (qn : ℝ))) := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ qn * (2 * Real.exp (-10 * (qn : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQcard) (by positivity)
    _ = 2 * ((2 / Real.exp 10) ^ qn) := by
        rw [div_pow, ← Real.exp_nat_mul, show (-10 : ℝ) * qn = -((qn : ℝ) * 10) by ring,
          Real.exp_neg, div_eq_mul_inv]; ring

private theorem measurableSet_E3_query {n N qn : ℕ} (r : ℝ) (x : Euc (2 * n)) :
    MeasurableSet ({p : OrthogonalGroup (2 * n) × (Fin N →
      Euc n) | ‖projControl p.1 x‖ ≤ √(n : ℝ)} ∩
      ⋃ i : Fin N,
        {p | r + 100 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ⟪p.2 i, projControl p.1 x⟫}) := by
  have hc : Measurable fun p : OrthogonalGroup (2 * n) × (Fin N → Euc n) ↦ projControl p.1 x :=
    (measurable_projControl_const x).comp measurable_fst
  exact (measurableSet_le (measurable_norm.comp hc) measurable_const).inter
    (MeasurableSet.iUnion fun i ↦
      measurableSet_le measurable_const
        ((@continuous_inner ℝ (Euc n) _ _ _).measurable.comp
          (((measurable_pi_apply i).comp measurable_snd).prodMk hc)))

private theorem measurableSet_E4_query {n N qn : ℕ} (r : ℝ) (x z : Euc (2 * n)) :
    MeasurableSet ({p : OrthogonalGroup (2 * n) × (Fin N → Euc n) |
      ‖projControl p.1 x‖ ≤ √(n : ℝ) ∧ ‖projControl p.1 z‖ ≤ √(n : ℝ) ∧
        projControl p.1 x ≠ 0 ∧ orthUnitPart (projControl p.1 x) (projControl p.1 z) ≠ 0} ∩
      ⋃ i : Fin N,
        {p | projControl p.1 x ∈ nazarovFlap r (p.2 i) ∧
          100 * √(qn : ℝ) ≤
            |⟪orthUnitPart (projControl p.1 x) (projControl p.1 z), p.2 i⟫|}) := by
  have hxC_m : Measurable fun p : OrthogonalGroup (2 * n) × (Fin N → Euc n) ↦ projControl p.1 x :=
    (measurable_projControl_const x).comp measurable_fst
  have hzC_m : Measurable fun p : OrthogonalGroup (2 * n) × (Fin N → Euc n) ↦ projControl p.1 z :=
    (measurable_projControl_const z).comp measurable_fst
  have hw_m : Measurable fun p : OrthogonalGroup (2 * n) × (Fin N → Euc n) ↦
      projControl p.1 z - (⟪projControl p.1 x, projControl p.1 z⟫ / ‖projControl p.1 x‖ ^ 2) •
        projControl p.1 x :=
    hzC_m.sub ((((@continuous_inner ℝ (Euc n) _ _ _).measurable.comp
      (hxC_m.prodMk hzC_m)).div ((measurable_norm.comp hxC_m).pow_const 2)).smul hxC_m)
  have hy_m : Measurable fun p : OrthogonalGroup (2 * n) × (Fin N → Euc n) ↦
      orthUnitPart (projControl p.1 x) (projControl p.1 z) :=
    ((measurable_norm.comp hw_m).inv).smul hw_m
  have hcond_m : MeasurableSet
      {p : OrthogonalGroup (2 * n) × (Fin N → Euc n) |
        ‖projControl p.1 x‖ ≤ √(n : ℝ) ∧ ‖projControl p.1 z‖ ≤ √(n : ℝ) ∧
          projControl p.1 x ≠ 0 ∧ orthUnitPart (projControl p.1 x) (projControl p.1 z) ≠ 0} :=
    MeasurableSet.inter
      (measurableSet_le (measurable_norm.comp hxC_m) measurable_const)
      (MeasurableSet.inter
        (measurableSet_le (measurable_norm.comp hzC_m) measurable_const)
        (MeasurableSet.inter
          ((measurableSet_singleton 0).compl.preimage hxC_m)
          ((measurableSet_singleton 0).compl.preimage hy_m)))
  refine hcond_m.inter (MeasurableSet.iUnion fun i ↦ ?_)
  have hgi : Measurable fun p : OrthogonalGroup (2 * n) × (Fin N → Euc n) ↦ p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  exact MeasurableSet.inter (measurableSet_projControl_mem_flap_pair r i x)
    (measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((@continuous_inner ℝ (Euc n) _ _ _).measurable.comp (hy_m.prodMk hgi))))

private theorem prob_not_eventE11_le {n N qn : ℕ} (hn : 90000 ≤ n)
    (hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ)) {T : DetAdaptiveAlg (2 * n)} (hT : T.depth ≤ qn) :
    (oneSidedMeasure n N).real {ω | ¬ eventE11 qn (oneSidedRadius n N) T ω} ≤
      (2 : ℝ) ^ qn / ((qn)! : ℝ) := by
  set r := oneSidedRadius n N
  set Qall := allTreeQueries T
  have hQcard : Qall.card ≤ 2 ^ qn := card_allTreeQueries_le T hT
  obtain ⟨_, h2_ge72, _, hc1_lb, hc1_le1⟩ := oneSided_default_params hn hceil_lb
  let E1 : OrthogonalGroup (2 * n) → Set (Fin N → Euc n) := fun U ↦
    ⋃ x ∈ Qall, if ‖projControl U x‖ ≤ √(n : ℝ) then
      {g | projControl U x ∈ nazarovHighDegreeFlaps r g qn} else ∅
  have hF1_eq : {ω : OneSidedSample n N | ¬ eventE11 qn r T ω} = {ω | ω.2.1 ∈ E1 ω.1} := by
    ext ω; simp only [eventE11_iff, E1, mem_ofPred_eq, not_forall, mem_iUnion, Classical.not_not]
    constructor
    · rintro ⟨x, hx, hle, hmem⟩
      exact ⟨x, hx, by simp [hle, hmem]⟩
    · rintro ⟨x, hx, hmem⟩
      by_cases hle : ‖projControl ω.1 x‖ ≤ √(n : ℝ)
      · simp only [hle, ↓reduceIte, mem_ofPred_eq] at hmem
        exact ⟨x, hx, hle, hmem⟩
      · simp [hle] at hmem
  rw [hF1_eq]
  refine oneSided_Ug_bound (by positivity) ?_ fun U ↦ ?_
  · have heq : {p : OrthogonalGroup (2 * n) × (Fin N → Euc n) | p.2 ∈ E1 p.1} =
        ⋃ x ∈ Qall, ({p | ‖projControl p.1 x‖ ≤ √(n : ℝ)} ∩
          {p | projControl p.1 x ∈ nazarovHighDegreeFlaps r p.2 qn}) := by
      ext p; simp only [E1, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact exists_congr fun x ↦ exists_congr fun _ ↦ by
        by_cases h : ‖projControl p.1 x‖ ≤ √(n : ℝ) <;> simp [h]
    rw [heq]
    exact Finset.measurableSet_biUnion Qall fun x _ ↦ measurableSet_E1_query (qn := qn) r x
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ x ∈ Qall, (nazarovDraw n N).real
        (if ‖projControl U x‖ ≤ √(n : ℝ) then
          {g | projControl U x ∈ nazarovHighDegreeFlaps r g qn} else ∅) ≤ 1 / ((qn)! : ℝ) := by
      intro x _
      split_ifs with hle
      · refine (prob_mem_nazarovHighDegreeFlaps_le (by omega) (by linarith)
          (by linarith [h2_ge72.trans hceil_lb]) hle qn).trans ?_
        exact div_le_div_of_nonneg_right
          (pow_le_one₀ (by linarith) hc1_le1) (Nat.cast_nonneg _)
      · rw [measureReal_empty]; positivity
    calc ∑ x ∈ Qall, _ ≤ ∑ _ ∈ Qall, (1 / ((qn)! : ℝ)) := Finset.sum_le_sum hterm
      _ = (Qall.card : ℝ) * (1 / ((qn)! : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ qn / ((qn)! : ℝ) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right
            (by exact_mod_cast hQcard) (Nat.cast_nonneg _)

private theorem prob_not_eventE12_le {n N qn : ℕ} (hn : 90000 ≤ n)
    (h480 : 480000 * (qn : ℝ) ≤ √(n : ℝ)) (hr_lb : (n : ℝ) ^ (3 / 4 : ℝ) ≤ oneSidedRadius n N)
    (hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ)) {T : DetAdaptiveAlg (2 * n)} (hT : T.depth ≤ qn) :
    (oneSidedMeasure n N).real {ω | ¬ eventE12 qn (oneSidedRadius n N) T ω} ≤
      2 * ((2 / Real.exp 10) ^ qn) := by
  set r := oneSidedRadius n N
  set Qall := allTreeQueries T
  have hQcard : Qall.card ≤ 2 ^ qn := card_allTreeQueries_le T hT
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  obtain ⟨_, _, hN2, _, _⟩ := oneSided_default_params hn hceil_lb
  obtain ⟨hz₀_gt2, hexp_z₀⟩ := mills_z0_le_two_div_N hn hceil_lb
  let E2 : OrthogonalGroup (2 * n) → Set (Fin N → Euc n) := fun U ↦
    ⋃ x ∈ Qall, if ‖projControl U x‖ < √(n : ℝ) - 100 * (qn : ℝ) then
      ⋃ i ∈ (univ : Finset (Fin N)), {g | projControl U x ∈ nazarovFlap r (g i)} else ∅
  have hF2_eq : {ω : OneSidedSample n N | ¬ eventE12 qn r T ω} = {ω | ω.2.1 ∈ E2 ω.1} := by
    ext ω; simp only [eventE12_iff, E2, mem_ofPred_eq, not_forall, mem_iUnion, Classical.not_not]
    constructor
    · rintro ⟨x, hx, hlt, i, hmem⟩
      refine ⟨x, hx, ?_⟩
      simp only [hlt, ↓reduceIte]
      exact Set.mem_biUnion (Finset.mem_univ i) hmem
    · rintro ⟨x, hx, hmem⟩
      by_cases hlt : ‖projControl ω.1 x‖ < √(n : ℝ) - 100 * (qn : ℝ)
      · simp only [hlt, ↓reduceIte] at hmem
        obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.1 hmem
        exact ⟨x, hx, hlt, i, hi⟩
      · simp [hlt] at hmem
  rw [hF2_eq]
  refine oneSided_Ug_bound (by positivity) ?_ fun U ↦ ?_
  · have heq : {p : OrthogonalGroup (2 * n) × (Fin N → Euc n) | p.2 ∈ E2 p.1} =
        ⋃ x ∈ Qall, ({p | ‖projControl p.1 x‖ < √(n : ℝ) - 100 * (qn : ℝ)} ∩
          ⋃ i : Fin N, {p | projControl p.1 x ∈ nazarovFlap r (p.2 i)}) := by
      ext p; simp only [E2, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact exists_congr fun x ↦ exists_congr fun _ ↦ by
        by_cases h : ‖projControl p.1 x‖ < √(n : ℝ) - 100 * (qn : ℝ) <;> simp [h]
    rw [heq]
    exact Finset.measurableSet_biUnion Qall fun x _ ↦ measurableSet_E2_query (qn := qn) r x
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ x ∈ Qall, (nazarovDraw n N).real
        (if ‖projControl U x‖ < √(n : ℝ) - 100 * (qn : ℝ) then
          ⋃ i ∈ (univ : Finset (Fin N)), {g | projControl U x ∈ nazarovFlap r (g i)} else ∅) ≤
        2 * Real.exp (-10 * (qn : ℝ)) := fun x _ ↦ by
      split_ifs with hlt
      · refine (measureReal_biUnion_finset_le _ _).trans ?_
        set y := projControl U x
        have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_lb
        rcases eq_or_ne y 0 with hy0 | hy_ne
        · have hemp : ∀ i : Fin N, {g : Fin N → Euc n | y ∈ nazarovFlap r (g i)} = ∅ := fun i ↦ by
            ext g; simp [hy0, mem_nazarovFlap_iff, hr_pos.le]
          simp only [hemp, measureReal_empty, Finset.sum_const_zero]; positivity
        have hny : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
        have hsub_len : 0 < √(n : ℝ) - 100 * (qn : ℝ) := by linarith
        have hz_lb : (r / √(n : ℝ)) * (1 + 100 * (qn : ℝ) / √(n : ℝ)) ≤ r / ‖y‖ := by
          have h1 : r / (√(n : ℝ) - 100 * (qn : ℝ)) ≤ r / ‖y‖ :=
            div_le_div_of_nonneg_left hr_pos.le hny hlt.le
          refine le_trans ?_ h1
          rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hsub_len]
          have : (1 + 100 * (qn : ℝ) / √(n : ℝ)) * (√(n : ℝ) - 100 * (qn : ℝ)) =
              √(n : ℝ) - (100 * (qn : ℝ)) ^ 2 / √(n : ℝ) := by field_simp; ring
          have hquot_nn : 0 ≤ (100 * (qn : ℝ)) ^ 2 / √(n : ℝ) := by positivity
          nlinarith [this, hquot_nn, hr_pos]
        have hi_ub : ∀ i : Fin N, (nazarovDraw n N).real {g | y ∈ nazarovFlap r (g i)} ≤
            (2 / (N : ℝ)) * Real.exp (-10 * (qn : ℝ)) := fun i ↦ by
          have h1 : {g : Fin N → Euc n | y ∈ nazarovFlap r (g i)} ⊆
              Function.eval i ⁻¹' {v | y ∉ nazarovHalfspace r v} := fun g hg ↦ hg.2
          refine (measureReal_mono h1).trans ?_
          have hmh : MeasurableSet {v : Euc n | y ∉ nazarovHalfspace r v} :=
            (measurableSet_le (f := fun v : Euc n ↦ ⟪y, v⟫) (g := fun _ ↦ r)
              (Continuous.inner continuous_const continuous_id).measurable measurable_const).compl
          rw [nazarovDraw_eq_pi,
            (measurePreserving_eval (fun _ : Fin N ↦ gaussianMeasure n) i).measureReal_preimage
              hmh.nullMeasurableSet,
            prob_notMem_nazarovHalfspace hy_ne r]
          have hmono := (monotone_cdf (gaussianReal 0 1)) hz_lb
          set z₀ := r / √(n : ℝ)
          have hmills := gaussian_tail_le_mills (r := z₀ * (1 + 100 * (qn : ℝ) / √(n : ℝ)))
            (by positivity)
          have hexp_split : -((z₀ * (1 + 100 * (qn : ℝ) / √(n : ℝ))) ^ 2) / 2 ≤
              -z₀ ^ 2 / 2 - 10 * (qn : ℝ) := by
            have hz₀2_ge : √(n : ℝ) ≤ z₀ ^ 2 := by
              dsimp [z₀]
              rw [div_pow, Real.sq_sqrt hn_pos.le, le_div_iff₀ hn_pos]
              have hr2 : (n : ℝ) * √(n : ℝ) ≤ r ^ 2 := by
                have hsq := mul_self_le_mul_self (by positivity) hr_lb
                calc (n : ℝ) * √(n : ℝ)
                    = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
                      rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow,
                        show (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 + 1 / 2 : ℝ) by
                          rw [Real.rpow_add hn_pos, Real.rpow_one]]
                      norm_num
                  _ ≤ r ^ 2 := by simpa [sq] using hsq
              linarith
            have hu_pos : 0 ≤ 100 * (qn : ℝ) / √(n : ℝ) := by positivity
            have hsq_exp : z₀ ^ 2 + 2 * z₀ ^ 2 * (100 * (qn : ℝ) / √(n : ℝ)) ≤
                (z₀ * (1 + 100 * (qn : ℝ) / √(n : ℝ))) ^ 2 := by
              nlinarith [sq_nonneg (z₀ * (100 * (qn : ℝ) / √(n : ℝ)))]
            have hprod : 100 * (qn : ℝ) ≤ z₀ ^ 2 * (100 * (qn : ℝ) / √(n : ℝ)) := by
              calc 100 * (qn : ℝ) = √(n : ℝ) * (100 * (qn : ℝ) / √(n : ℝ)) := by field_simp
                _ ≤ z₀ ^ 2 * (100 * (qn : ℝ) / √(n : ℝ)) :=
                    mul_le_mul_of_nonneg_right hz₀2_ge hu_pos
            linarith
          have hdiv_le : 1 / (z₀ * (1 + 100 * (qn : ℝ) / √(n : ℝ))) ≤ 1 / z₀ :=
            one_div_le_one_div_of_le (by positivity)
              (le_mul_of_one_le_right (by positivity)
                (by linarith [show (0 : ℝ) ≤ 100 * (qn : ℝ) / √(n : ℝ) by positivity]))
          calc 1 - stdPhi (r / ‖y‖)
              ≤ 1 - stdPhi (z₀ * (1 + 100 * (qn : ℝ) / √(n : ℝ))) := by linarith
            _ ≤ (√(2 * π))⁻¹ * (1 / z₀) * Real.exp (-z₀ ^ 2 / 2 - 10 * (qn : ℝ)) :=
                hmills.trans (mul_le_mul
                  (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
                  (Real.exp_le_exp.2 hexp_split) (Real.exp_pos _).le (by positivity))
            _ = ((√(2 * π))⁻¹ * (1 / z₀) * Real.exp (-z₀ ^ 2 / 2)) *
                  Real.exp (-10 * (qn : ℝ)) := by
                rw [sub_eq_add_neg, Real.exp_add, show -(10 * (qn : ℝ)) = -10 * (qn : ℝ) by ring]
                ring
            _ ≤ (2 / (N : ℝ)) * Real.exp (-10 * (qn : ℝ)) :=
                mul_le_mul_of_nonneg_right hexp_z₀ (Real.exp_pos _).le
        exact sum_fin_two_div_exp10 (by omega) hi_ub
      · rw [measureReal_empty]; positivity
    exact sum_Qall_exp10 hQcard hterm

private theorem prob_not_eventE13_le {n N qn : ℕ} (hn : 90000 ≤ n) (hq1 : 1 ≤ qn)
    (hr_lb : (n : ℝ) ^ (3 / 4 : ℝ) ≤ oneSidedRadius n N)
    (hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ)) {T : DetAdaptiveAlg (2 * n)} (hT : T.depth ≤ qn) :
    (oneSidedMeasure n N).real {ω | ¬ eventE13 qn (oneSidedRadius n N) T ω} ≤
      2 * ((2 / Real.exp 10) ^ qn) := by
  set r := oneSidedRadius n N
  set Qall := allTreeQueries T
  have hQcard : Qall.card ≤ 2 ^ qn := card_allTreeQueries_le T hT
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨_, _, hN2, _, _⟩ := oneSided_default_params hn hceil_lb
  obtain ⟨hz₀_gt2, hexp_z₀⟩ := mills_z0_le_two_div_N hn hceil_lb
  let E3 : OrthogonalGroup (2 * n) → Set (Fin N → Euc n) := fun U ↦
    ⋃ x ∈ Qall, if ‖projControl U x‖ ≤ √(n : ℝ) then
      ⋃ i ∈ (univ : Finset (Fin N)),
        {g | r + 100 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ⟪g i, projControl U x⟫} else ∅
  have hF3_eq : {ω : OneSidedSample n N | ¬ eventE13 qn r T ω} = {ω | ω.2.1 ∈ E3 ω.1} := by
    ext ω; simp only [eventE13_iff, E3, mem_ofPred_eq, not_forall, not_lt, mem_iUnion]
    constructor
    · rintro ⟨x, hx, hle, i, hge⟩
      refine ⟨x, hx, ?_⟩
      simp only [hle, ↓reduceIte]
      exact Set.mem_biUnion (Finset.mem_univ i) hge
    · rintro ⟨x, hx, hmem⟩
      by_cases hle : ‖projControl ω.1 x‖ ≤ √(n : ℝ)
      · simp only [hle, ↓reduceIte] at hmem
        obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.1 hmem
        exact ⟨x, hx, hle, i, hi⟩
      · simp [hle] at hmem
  rw [hF3_eq]
  refine oneSided_Ug_bound (by positivity) ?_ fun U ↦ ?_
  · have heq : {p : OrthogonalGroup (2 * n) × (Fin N → Euc n) | p.2 ∈ E3 p.1} =
        ⋃ x ∈ Qall, ({p | ‖projControl p.1 x‖ ≤ √(n : ℝ)} ∩
          ⋃ i : Fin N,
            {p | r + 100 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ⟪p.2 i, projControl p.1 x⟫}) := by
      ext p; simp only [E3, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact exists_congr fun x ↦ exists_congr fun _ ↦ by
        by_cases h : ‖projControl p.1 x‖ ≤ √(n : ℝ) <;> simp [h]
    rw [heq]
    exact Finset.measurableSet_biUnion Qall fun x _ ↦ measurableSet_E3_query (qn := qn) r x
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ x ∈ Qall, (nazarovDraw n N).real
        (if ‖projControl U x‖ ≤ √(n : ℝ) then
          ⋃ i ∈ (univ : Finset (Fin N)),
            {g | r + 100 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ⟪g i, projControl U x⟫} else ∅) ≤
        2 * Real.exp (-10 * (qn : ℝ)) := fun x _ ↦ by
      split_ifs with hle
      · refine (measureReal_biUnion_finset_le _ _).trans ?_
        set y := projControl U x
        set R' := r + 50 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
        have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_lb
        have hR'_lt : R' < r + 100 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
          dsimp [R']
          have : 0 < (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_pos (Nat.cast_pos.2 hq1) (Real.rpow_pos_of_pos hn_pos _)
          linarith
        rcases eq_or_ne y 0 with hy0 | hy_ne
        · have hemp : ∀ i : Fin N, {g : Fin N → Euc n |
              r + 100 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ⟪g i, y⟫} = ∅ := fun i ↦ by
            ext g; simp only [hy0, inner_zero_right, mem_ofPred_eq, mem_empty_iff_false,
              iff_false, not_le]
            linarith
          simp only [hemp, measureReal_empty, Finset.sum_const_zero]; positivity
        have hny : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
        have hi_ub : ∀ i : Fin N, (nazarovDraw n N).real
            {g | r + 100 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ⟪g i, y⟫} ≤
            (2 / (N : ℝ)) * Real.exp (-10 * (qn : ℝ)) := fun i ↦ by
          have hsub_i : {g : Fin N → Euc n |
              r + 100 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ⟪g i, y⟫} ⊆
              Function.eval i ⁻¹' {v | y ∉ nazarovHalfspace R' v} := fun g hg hv ↦ by
            change r + 100 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ⟪g i, y⟫ at hg
            change ⟪y, g i⟫ ≤ R' at hv
            rw [real_inner_comm] at hv
            linarith
          refine (measureReal_mono hsub_i).trans ?_
          have hmh : MeasurableSet {v : Euc n | y ∉ nazarovHalfspace R' v} :=
            (measurableSet_le (f := fun v : Euc n ↦ ⟪y, v⟫) (g := fun _ ↦ R')
              (Continuous.inner continuous_const continuous_id).measurable measurable_const).compl
          rw [nazarovDraw_eq_pi,
            (measurePreserving_eval (fun _ : Fin N ↦ gaussianMeasure n) i).measureReal_preimage
              hmh.nullMeasurableSet,
            prob_notMem_nazarovHalfspace hy_ne R']
          set z₀ := r / √(n : ℝ)
          set z₁ := R' / √(n : ℝ)
          have hz₁_le : z₁ ≤ R' / ‖y‖ := div_le_div_of_nonneg_left (by positivity) hny hle
          have hmono := (monotone_cdf (gaussianReal 0 1)) hz₁_le
          have hmills := gaussian_tail_le_mills (r := z₁) (by positivity)
          have hexp_split : -z₁ ^ 2 / 2 ≤ -z₀ ^ 2 / 2 - 10 * (qn : ℝ) := by
            have hdiff_z : z₁ - z₀ = 50 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / √(n : ℝ) := by
              dsimp [z₁, z₀, R']; ring
            have hr_prod : √(n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ r := by
              calc √(n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
                    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
                _ ≤ r := hr_lb
            have hprod : 50 * (qn : ℝ) ≤ z₀ * (z₁ - z₀) := by
              rw [hdiff_z]; dsimp [z₀]
              have hsn2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
              have h14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
              have hm := mul_le_mul_of_nonneg_right hr_prod
                (by positivity : 0 ≤ 50 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ))
              have hL : √(n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) *
                  (50 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ)) = 50 * (qn : ℝ) := by
                have h14_2 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = √(n : ℝ) := by
                  rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
                field_simp; nlinarith [hsn2, h14_2]
              have hR : (r / √(n : ℝ)) *
                  (50 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / √(n : ℝ)) =
                  r * (50 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ)) := by
                field_simp; nlinarith [hsn2]
              linarith
            have hsq : z₀ ^ 2 + 2 * z₀ * (z₁ - z₀) ≤ z₁ ^ 2 := by nlinarith [sq_nonneg (z₁ - z₀)]
            have : 0 ≤ (qn : ℝ) := Nat.cast_nonneg qn
            linarith
          have hdiv_le : 1 / z₁ ≤ 1 / z₀ :=
            one_div_le_one_div_of_le (by positivity)
              (div_le_div_of_nonneg_right
                (by
                  have hnn : 0 ≤ 50 * (qn : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
                  dsimp [R']; linarith)
                (Real.sqrt_nonneg _))
          calc 1 - stdPhi (R' / ‖y‖)
              ≤ 1 - stdPhi z₁ := by linarith
            _ ≤ (√(2 * π))⁻¹ * (1 / z₀) * Real.exp (-z₀ ^ 2 / 2 - 10 * (qn : ℝ)) :=
                hmills.trans (mul_le_mul
                  (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
                  (Real.exp_le_exp.2 hexp_split) (Real.exp_pos _).le (by positivity))
            _ = ((√(2 * π))⁻¹ * (1 / z₀) * Real.exp (-z₀ ^ 2 / 2)) *
                  Real.exp (-10 * (qn : ℝ)) := by
                rw [sub_eq_add_neg, Real.exp_add, show -(10 * (qn : ℝ)) = -10 * (qn : ℝ) by ring]
                ring
            _ ≤ (2 / (N : ℝ)) * Real.exp (-10 * (qn : ℝ)) :=
                mul_le_mul_of_nonneg_right hexp_z₀ (Real.exp_pos _).le
        exact sum_fin_two_div_exp10 (by omega) hi_ub
      · rw [measureReal_empty]; positivity
    exact sum_Qall_exp10 hQcard hterm

private theorem prob_not_eventE14_le {n N qn : ℕ} (hn : 90000 ≤ n) (hq1 : 1 ≤ qn)
    (hr_lb : (n : ℝ) ^ (3 / 4 : ℝ) ≤ oneSidedRadius n N)
    (hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ)) {T : DetAdaptiveAlg (2 * n)} (hT : T.depth ≤ qn) :
    (oneSidedMeasure n N).real {ω | ¬ eventE14 qn (oneSidedRadius n N) T ω} ≤
      2 * ((4 / Real.exp 100) ^ qn) := by
  set r := oneSidedRadius n N
  set Qall := allTreeQueries T
  have hQcard : Qall.card ≤ 2 ^ qn := card_allTreeQueries_le T hT
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨_, h2_ge72, hN2, hc1_lb, hc1_le1⟩ := oneSided_default_params hn hceil_lb
  let E4 : OrthogonalGroup (2 * n) → Set (Fin N → Euc n) := fun U ↦
    ⋃ x ∈ Qall, ⋃ z ∈ Qall,
      if ‖projControl U x‖ ≤ √(n : ℝ) ∧ ‖projControl U z‖ ≤ √(n : ℝ) ∧
          projControl U x ≠ 0 ∧ orthUnitPart (projControl U x) (projControl U z) ≠ 0 then
        ⋃ i ∈ (univ : Finset (Fin N)),
          {g | projControl U x ∈ nazarovFlap r (g i) ∧
            100 * √(qn : ℝ) ≤ |⟪orthUnitPart (projControl U x) (projControl U z), g i⟫|}
      else ∅
  have hF4_eq : {ω : OneSidedSample n N | ¬ eventE14 qn r T ω} = {ω | ω.2.1 ∈ E4 ω.1} := by
    ext ω; simp only [eventE14_iff, E4, mem_ofPred_eq, not_forall, not_lt, mem_iUnion]
    constructor
    · rintro ⟨i, x, hx, z, hz, hxC, hzC, hne1, hne2, hfl, hge⟩
      refine ⟨x, hx, z, hz, ?_⟩
      have hc : ‖projControl ω.1 x‖ ≤ √(n : ℝ) ∧ ‖projControl ω.1 z‖ ≤ √(n : ℝ) ∧
          projControl ω.1 x ≠ 0 ∧ orthUnitPart (projControl ω.1 x) (projControl ω.1 z) ≠ 0 :=
        ⟨hxC, hzC, hne1, hne2⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      exact Set.mem_biUnion (Finset.mem_univ i) ⟨hfl, hge⟩
    · rintro ⟨x, hx, z, hz, hmem⟩
      by_cases hc : ‖projControl ω.1 x‖ ≤ √(n : ℝ) ∧ ‖projControl ω.1 z‖ ≤ √(n : ℝ) ∧
          projControl ω.1 x ≠ 0 ∧ orthUnitPart (projControl ω.1 x) (projControl ω.1 z) ≠ 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hmem
        obtain ⟨i, -, hfl, hge⟩ := Set.mem_iUnion₂.1 hmem
        exact ⟨i, x, hx, z, hz, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hfl, hge⟩
      · simp [hc] at hmem
  rw [hF4_eq]
  refine oneSided_Ug_bound (by positivity) ?_ fun U ↦ ?_
  · have heq : {p : OrthogonalGroup (2 * n) × (Fin N → Euc n) | p.2 ∈ E4 p.1} =
        ⋃ x ∈ Qall, ⋃ z ∈ Qall,
          ({p | ‖projControl p.1 x‖ ≤ √(n : ℝ) ∧ ‖projControl p.1 z‖ ≤ √(n : ℝ) ∧
              projControl p.1 x ≠ 0 ∧
              orthUnitPart (projControl p.1 x) (projControl p.1 z) ≠ 0} ∩
            ⋃ i : Fin N,
              {p | projControl p.1 x ∈ nazarovFlap r (p.2 i) ∧
                100 * √(qn : ℝ) ≤
                  |⟪orthUnitPart (projControl p.1 x) (projControl p.1 z), p.2 i⟫|}) := by
      ext p; simp only [E4, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact exists_congr fun x ↦ exists_congr fun _ ↦ exists_congr fun z ↦ exists_congr fun _ ↦ by
        by_cases hc : ‖projControl p.1 x‖ ≤ √(n : ℝ) ∧ ‖projControl p.1 z‖ ≤ √(n : ℝ) ∧
            projControl p.1 x ≠ 0 ∧ orthUnitPart (projControl p.1 x) (projControl p.1 z) ≠ 0 <;>
          simp [hc]
    rw [heq]
    exact Finset.measurableSet_biUnion Qall fun x _ ↦
      Finset.measurableSet_biUnion Qall fun z _ ↦ measurableSet_E4_query (qn := qn) r x z
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hpair : ∀ x ∈ Qall, (nazarovDraw n N).real
        (⋃ z ∈ Qall, if ‖projControl U x‖ ≤ √(n : ℝ) ∧ ‖projControl U z‖ ≤ √(n : ℝ) ∧
            projControl U x ≠ 0 ∧ orthUnitPart (projControl U x) (projControl U z) ≠ 0 then
          ⋃ i ∈ (univ : Finset (Fin N)),
            {g | projControl U x ∈ nazarovFlap r (g i) ∧
              100 * √(qn : ℝ) ≤ |⟪orthUnitPart (projControl U x) (projControl U z), g i⟫|}
          else ∅) ≤ (2 : ℝ) ^ qn * (2 * Real.exp (-100 * (qn : ℝ))) := fun x _ ↦ by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      have hsingle : ∀ z ∈ Qall, (nazarovDraw n N).real
          (if ‖projControl U x‖ ≤ √(n : ℝ) ∧ ‖projControl U z‖ ≤ √(n : ℝ) ∧
              projControl U x ≠ 0 ∧ orthUnitPart (projControl U x) (projControl U z) ≠ 0 then
            ⋃ i ∈ (univ : Finset (Fin N)),
              {g | projControl U x ∈ nazarovFlap r (g i) ∧
                100 * √(qn : ℝ) ≤ |⟪orthUnitPart (projControl U x) (projControl U z), g i⟫|}
            else ∅) ≤ 2 * Real.exp (-100 * (qn : ℝ)) := fun z _ ↦ by
        split_ifs with hc
        · refine (measureReal_biUnion_finset_le _ _).trans ?_
          set xC := projControl U x
          set zC := projControl U z
          set y := orthUnitPart xC zC
          have hnx : 0 < ‖xC‖ := norm_pos_iff.2 hc.2.2.1
          let u : Euc n := ‖xC‖⁻¹ • xC
          have hu : ‖u‖ = 1 := by simp [u, norm_smul, hnx.ne']
          have hy_props : ‖y‖ = 1 ∧ ⟪u, y⟫ = 0 := by
            rcases orthUnitPart_decomp hc.2.2.1 zC with ⟨hw0, _⟩ | ⟨_, hyn, horth, _⟩
            · exfalso
              have : y = 0 := by
                dsimp [y]; rw [orthUnitPart_eq]
                have heq : zC - (⟪xC, zC⟫ / ‖xC‖ ^ 2) • xC = 0 := by
                  convert hw0 using 2; ring_nf
                simp [heq]
              exact hc.2.2.2 this
            · exact ⟨hyn, by rw [real_inner_smul_left, horth, mul_zero]⟩
          have hi_ub : ∀ i : Fin N, (nazarovDraw n N).real
              {g | xC ∈ nazarovFlap r (g i) ∧ 100 * √(qn : ℝ) ≤ |⟪y, g i⟫|} ≤
              (2 / (N : ℝ)) * Real.exp (-100 * (qn : ℝ)) := fun i ↦ by
            have hsub_i : {g : Fin N → Euc n |
                xC ∈ nazarovFlap r (g i) ∧ 100 * √(qn : ℝ) ≤ |⟪y, g i⟫|} ⊆
                (fun g ↦ (⟪u, g i⟫, ⟪y, g i⟫)) ⁻¹'
                  (Ioi (r / ‖xC‖) ×ˢ {t : ℝ | 100 * √(qn : ℝ) ≤ |t|}) := by
              intro g ⟨hfl, hy_ge⟩
              refine ⟨?_, hy_ge⟩
              have hgt : r < ⟪xC, g i⟫ := not_le.1 hfl.2
              change r / ‖xC‖ < ⟪u, g i⟫
              rw [div_lt_iff₀ hnx]
              dsimp [u]
              rw [real_inner_smul_left]
              calc r < ⟪xC, g i⟫ := hgt
                _ = (‖xC‖⁻¹ * ⟪xC, g i⟫) * ‖xC‖ := by field_simp
            refine (measureReal_mono hsub_i).trans ?_
            have hprod_m : MeasurableSet
                (Ioi (r / ‖xC‖) ×ˢ {t : ℝ | 100 * √(qn : ℝ) ≤ |t|}) :=
              measurableSet_Ioi.prod (measurableSet_le measurable_const continuous_abs.measurable)
            have hm_uv : Measurable fun w : Euc n ↦ (⟪u, w⟫, ⟪y, w⟫) :=
              ((Continuous.inner (f := fun _ : Euc n ↦ u) continuous_const continuous_id).prodMk
                (Continuous.inner (f := fun _ : Euc n ↦ y) continuous_const
                  continuous_id)).measurable
            have hlaw_pair : (nazarovDraw n N).map (fun g ↦ (⟪u, g i⟫, ⟪y, g i⟫)) =
                (gaussianReal 0 1).prod (gaussianReal 0 1) := by
              have hcomp : (fun g : Fin N → Euc n ↦ (⟪u, g i⟫, ⟪y, g i⟫)) =
                  (fun w : Euc n ↦ (⟪u, w⟫, ⟪y, w⟫)) ∘ Function.eval i := rfl
              rw [hcomp, ← Measure.map_map hm_uv (measurable_pi_apply i), nazarovDraw_eq_pi,
                (measurePreserving_eval (fun _ : Fin N ↦ gaussianMeasure n) i).map_eq,
                gaussianMeasure_eq_stdGaussian,
                stdGaussian_map_inner_prod_eq_correlatedGaussian hu hy_props.1,
                hy_props.2, correlatedGaussian_zero]
            have hm_g : Measurable fun g : Fin N → Euc n ↦ (⟪u, g i⟫, ⟪y, g i⟫) :=
              hm_uv.comp (measurable_pi_apply i)
            rw [← map_measureReal_apply hm_g hprod_m, hlaw_pair, measureReal_prod_prod]
            have hf1 : (gaussianReal 0 1).real (Ioi (r / ‖xC‖)) ≤ 1 / (N : ℝ) := by
              have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_lb
              rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
              have hmono := (monotone_cdf (gaussianReal 0 1))
                (div_le_div_of_nonneg_left hr_pos.le hnx hc.1)
              have hstd := stdPhi_nazarovRadius (n := n) (N := N) (c₁ := oneSidedC1 N)
                (by omega) (by linarith) (by linarith [h2_ge72.trans hceil_lb])
              rw [stdPhi_eq_cdf] at hstd; dsimp only [r] at hmono ⊢
              rw [oneSidedRadius_eq_nazarovRadius] at hmono ⊢
              have : oneSidedC1 N / (N : ℝ) ≤ 1 / (N : ℝ) :=
                div_le_div_of_nonneg_right hc1_le1 (Nat.cast_nonneg N)
              linarith [hstd, hmono]
            have hf2 : (gaussianReal 0 1).real {t : ℝ | 100 * √(qn : ℝ) ≤ |t|} ≤
                2 * Real.exp (-100 * (qn : ℝ)) := by
              set τ := 100 * √(qn : ℝ)
              have hτ50 : 50 ≤ τ / 2 := by
                dsimp [τ]
                have : 1 ≤ √(qn : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hq1)
                linarith
              have hsub_abs : {t : ℝ | τ ≤ |t|} ⊆ Ioi (τ / 2) ∪ Iio (-(τ / 2)) := fun t ht ↦ by
                rcases le_abs.1 (show τ ≤ |t| from ht) with h1 | h2
                · exact Or.inl (show τ / 2 < t by linarith)
                · exact Or.inr (show t < -(τ / 2) by linarith)
              have hub1 : (gaussianReal 0 1).real (Ioi (τ / 2)) ≤
                  Real.exp (-(τ / 2) ^ 2 / 2) := by
                rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
                have hm := gaussian_tail_le_mills (r := τ / 2) (by linarith)
                have hpi : 1 ≤ √(2 * π) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
                have hc1 : (√(2 * π))⁻¹ * (1 / (τ / 2)) ≤ 1 :=
                  (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hpi)).trans
                    (div_le_one_of_le₀ (by linarith) (by positivity))
                exact hm.trans (by simpa using mul_le_mul_of_nonneg_right hc1 (Real.exp_pos _).le)
              have hub2 : (gaussianReal 0 1).real (Iio (-(τ / 2))) ≤
                  Real.exp (-(τ / 2) ^ 2 / 2) := by
                have hpre : Iio (-(τ / 2)) = Neg.neg ⁻¹' Ioi (τ / 2) := by ext t; simp [lt_neg]
                rw [hpre, ← map_measureReal_apply measurable_neg measurableSet_Ioi,
                  gaussianReal_zero_map_neg]
                exact hub1
              have hexp_le : Real.exp (-(τ / 2) ^ 2 / 2) ≤ Real.exp (-100 * (qn : ℝ)) := by
                apply Real.exp_le_exp.2
                have hτ2 : (τ / 2) ^ 2 = 2500 * (qn : ℝ) := by
                  dsimp [τ]
                  rw [mul_div_assoc, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg qn)]
                  ring
                rw [hτ2]
                have : (1 : ℝ) ≤ qn := by exact_mod_cast hq1
                linarith
              calc (gaussianReal 0 1).real {t : ℝ | τ ≤ |t|}
                  ≤ (gaussianReal 0 1).real (Ioi (τ / 2) ∪ Iio (-(τ / 2))) :=
                    measureReal_mono hsub_abs
                _ ≤ (gaussianReal 0 1).real (Ioi (τ / 2)) +
                      (gaussianReal 0 1).real (Iio (-(τ / 2))) := measureReal_union_le _ _
                _ ≤ Real.exp (-100 * (qn : ℝ)) + Real.exp (-100 * (qn : ℝ)) :=
                    add_le_add (hub1.trans hexp_le) (hub2.trans hexp_le)
                _ = 2 * Real.exp (-100 * (qn : ℝ)) := by ring
            calc _ ≤ (1 / (N : ℝ)) * (2 * Real.exp (-100 * (qn : ℝ))) :=
                  mul_le_mul hf1 hf2 measureReal_nonneg (by positivity)
              _ = (2 / (N : ℝ)) * Real.exp (-100 * (qn : ℝ)) := by ring
          calc ∑ i ∈ (univ : Finset (Fin N)), _
              ≤ ∑ _ ∈ (univ : Finset (Fin N)), (2 / (N : ℝ)) * Real.exp (-100 * (qn : ℝ)) :=
                Finset.sum_le_sum fun i _ ↦ hi_ub i
            _ = 2 * Real.exp (-100 * (qn : ℝ)) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
                field_simp
        · rw [measureReal_empty]; positivity
      calc ∑ z ∈ Qall, _ ≤ ∑ _ ∈ Qall, 2 * Real.exp (-100 * (qn : ℝ)) :=
            Finset.sum_le_sum hsingle
        _ = (Qall.card : ℝ) * (2 * Real.exp (-100 * (qn : ℝ))) := by simp [nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ qn * (2 * Real.exp (-100 * (qn : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hQcard) (by positivity)
    calc ∑ x ∈ Qall, _ ≤ ∑ _ ∈ Qall, (2 : ℝ) ^ qn * (2 * Real.exp (-100 * (qn : ℝ))) :=
          Finset.sum_le_sum hpair
      _ = (Qall.card : ℝ) * ((2 : ℝ) ^ qn * (2 * Real.exp (-100 * (qn : ℝ)))) := by
          simp [nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ qn * ((2 : ℝ) ^ qn * (2 * Real.exp (-100 * (qn : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hQcard) (by positivity)
      _ = 2 * ((4 / Real.exp 100) ^ qn) := by
          rw [div_pow, show (4 : ℝ) ^ qn = (2 : ℝ) ^ qn * (2 : ℝ) ^ qn by
            rw [← mul_pow]; norm_num, ← Real.exp_nat_mul,
            show (-100 : ℝ) * qn = -((qn : ℝ) * 100) by ring, Real.exp_neg, div_eq_mul_inv]
          ring

private theorem prob_not_eventE15_le {n N qn : ℕ} (hn : 90000 ≤ n)
    (h480 : 480000 * (qn : ℝ) ≤ √(n : ℝ)) {T : DetAdaptiveAlg (2 * n)} (hT : T.depth ≤ qn) :
    (oneSidedMeasure n N).real {ω | ¬ eventE15 T ω} ≤ 2 * Real.exp (-(n : ℝ) / 500) := by
  set Qall := allTreeQueries T
  have hQcard : Qall.card ≤ 2 ^ qn := card_allTreeQueries_le T hT
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let U5 : Set (OrthogonalGroup (2 * n)) :=
    ⋃ x ∈ Qall, ⋃ y ∈ Qall, {U | 2 * ‖projControl U (x - y)‖ < ‖x - y‖}
  have hF5_eq : {ω : OneSidedSample n N | ¬ eventE15 T ω} = U5 ×ˢ Set.univ := by
    ext ⟨U, gv⟩
    simp only [eventE15_iff, U5, Qall, mem_prod, mem_univ, and_true, mem_ofPred_eq,
      mem_iUnion, not_forall, not_le, exists_prop]
  rw [hF5_eq, oneSidedMeasure_eq_prod, measureReal_prod_prod, probReal_univ, mul_one]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  set t : ℝ := (n : ℝ) / 200
  have ht_pos : 0 < t := by positivity
  have hpair5 : ∀ (x y : Euc (2 * n)),
      (haarOrthogonal (2 * n)).real {U | 2 * ‖projControl U (x - y)‖ < ‖x - y‖} ≤
        2 * Real.exp (-t) := fun x y ↦ by
    set z := x - y
    let S_inv : Set (OrthogonalGroup (2 * n)) :=
      {V | 2 * ‖projFirst (Nat.le_mul_of_pos_left n two_pos) (orthAct V z)‖ < ‖z‖}
    have hSinvm : MeasurableSet S_inv :=
      measurableSet_lt
        (((continuous_norm.comp
          ((continuous_projFirst (Nat.le_mul_of_pos_left n two_pos)).comp
            ((continuous_orthAct_uncurry (2 * n)).comp
              (continuous_id.prodMk continuous_const)))).const_mul 2).measurable)
        measurable_const
    have hinv : (haarOrthogonal (2 * n)).real {U | 2 * ‖projControl U z‖ < ‖z‖} =
        (haarOrthogonal (2 * n)).real S_inv := by
      have hpre : Inv.inv ⁻¹' S_inv = {U | 2 * ‖projControl U z‖ < ‖z‖} := by
        ext U; simp [S_inv, projControl_apply]
      rw [← hpre, ← map_measureReal_apply measurable_inv hSinvm, Measure.map_inv_eq_self]
    rw [hinv]
    have hconc := haarOrthogonal_proj_concentration (by omega : 1 ≤ n)
      (Nat.le_mul_of_pos_left n two_pos) z ht_pos
    refine (measureReal_mono fun V hV ↦ ?_).trans hconc
    change 2 * ‖projFirst _ (orthAct V z)‖ < ‖z‖ at hV
    have hsq : 4 * ‖projFirst (Nat.le_mul_of_pos_left n two_pos)
      (orthAct V z)‖ ^ 2 < ‖z‖ ^ 2 := by
      have := mul_self_lt_mul_self (by positivity) hV
      linarith [sq ‖projFirst (Nat.le_mul_of_pos_left n two_pos) (orthAct V z)‖, sq ‖z‖]
    have hrat : (1 / 4 : ℝ) ≤
        ((n : ℝ) - 2 * √((n : ℝ) * t)) /
          ((2 * n : ℕ) + 2 * √((2 * n : ℕ) * t) + 2 * t) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ (by norm_num) (by positivity)]
      dsimp [t]
      have h1 : √((n : ℝ) * ((n : ℝ) / 200)) ≤ (n : ℝ) / 10 := by
        rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; nlinarith
      have h2 : √(2 * (n : ℝ) * ((n : ℝ) / 200)) = (n : ℝ) / 10 := by
        rw [show 2 * (n : ℝ) * ((n : ℝ) / 200) = ((n : ℝ) / 10) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      linarith
    change ‖projFirst _ (orthAct V z)‖ ^ 2 < _ * ‖z‖ ^ 2
    have hmul := mul_le_mul_of_nonneg_right hrat (sq_nonneg ‖z‖)
    linarith
  have hinner_sum : ∀ x ∈ Qall, (haarOrthogonal (2 * n)).real
      (⋃ y ∈ Qall, {U | 2 * ‖projControl U (x - y)‖ < ‖x - y‖}) ≤
      (2 : ℝ) ^ qn * (2 * Real.exp (-t)) := fun x _ ↦ by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ y ∈ Qall, _ ≤ ∑ _ ∈ Qall, 2 * Real.exp (-t) := Finset.sum_le_sum fun y _ ↦ hpair5 x y
      _ = (Qall.card : ℝ) * (2 * Real.exp (-t)) := by simp [nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ qn * (2 * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hQcard) (by positivity)
  have htot5 : ∑ x ∈ Qall, (haarOrthogonal (2 * n)).real
      (⋃ y ∈ Qall, {U | 2 * ‖projControl U (x - y)‖ < ‖x - y‖}) ≤
      (2 : ℝ) ^ (2 * qn) * (2 * Real.exp (-t)) := by
    calc ∑ x ∈ Qall, _ ≤ ∑ _ ∈ Qall, (2 : ℝ) ^ qn * (2 * Real.exp (-t)) :=
          Finset.sum_le_sum hinner_sum
      _ = (Qall.card : ℝ) * ((2 : ℝ) ^ qn * (2 * Real.exp (-t))) := by simp [nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ qn * ((2 : ℝ) ^ qn * (2 * Real.exp (-t))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hQcard) (by positivity)
      _ = (2 : ℝ) ^ (2 * qn) * (2 * Real.exp (-t)) := by rw [← mul_assoc, ← pow_add, ← two_mul]
  refine htot5.trans ?_
  have h2pow_exp : (2 : ℝ) ^ (2 * qn) ≤ Real.exp (2 * (qn : ℝ)) := by
    have hln2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp two_pos]
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, Nat.cast_mul, Nat.cast_ofNat]
    exact Real.exp_le_exp.2 (mul_le_of_le_one_left (by positivity) hln2.le)
  have hqn_le_n : (qn : ℝ) ≤ (n : ℝ) / 2000 := by
    have hsn_le_n : √(n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]; refine ⟨hn_pos.le, ?_⟩
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    linarith
  calc (2 : ℝ) ^ (2 * qn) * (2 * Real.exp (-t))
      ≤ Real.exp (2 * (qn : ℝ)) * (2 * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_right h2pow_exp (by positivity)
    _ = 2 * Real.exp (2 * (qn : ℝ) - t) := by rw [mul_left_comm, ← Real.exp_add, ← sub_eq_add_neg]
    _ ≤ 2 * Real.exp (-(n : ℝ) / 500) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
        dsimp [t]; linarith

private theorem eventE1_fail_prob_le {n N qn : ℕ} (hn : 90000 ≤ n) (hq1 : 1 ≤ qn)
    (h480 : 480000 * (qn : ℝ) ≤ √(n : ℝ))
    (hr_lb : (n : ℝ) ^ (3 / 4 : ℝ) ≤ oneSidedRadius n N)
    (hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ))
    {T : DetAdaptiveAlg (2 * n)} (hT : T.depth ≤ qn) :
    (oneSidedMeasure n N).real {ω | ¬ eventE1 qn (oneSidedRadius n N) T ω} ≤
      (2 : ℝ) ^ qn / ((qn)! : ℝ) + 2 * ((2 / Real.exp 10) ^ qn) +
        2 * ((2 / Real.exp 10) ^ qn) + 2 * ((4 / Real.exp 100) ^ qn) +
        2 * Real.exp (-(n : ℝ) / 500) := by
  set r := oneSidedRadius n N
  let F1 : Set (OneSidedSample n N) := {ω | ¬ eventE11 qn r T ω}
  let F2 : Set (OneSidedSample n N) := {ω | ¬ eventE12 qn r T ω}
  let F3 : Set (OneSidedSample n N) := {ω | ¬ eventE13 qn r T ω}
  let F4 : Set (OneSidedSample n N) := {ω | ¬ eventE14 qn r T ω}
  let F5 : Set (OneSidedSample n N) := {ω | ¬ eventE15 T ω}
  have hsub_tot : {ω | ¬ eventE1 qn r T ω} ⊆ F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 := fun ω hnot ↦ by
    by_contra hall
    simp only [Set.mem_union, not_or, F1, F2, F3, F4, F5, mem_ofPred_eq, Classical.not_not] at hall
    exact hnot (events_E11_to_E15_imp_eventE1 hq1 h480 hr_lb
      hall.1.1.1.1 hall.1.1.1.2 hall.1.1.2 hall.1.2 hall.2)
  calc (oneSidedMeasure n N).real {ω | ¬ eventE1 qn r T ω}
      ≤ (oneSidedMeasure n N).real (F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5) := measureReal_mono hsub_tot
    _ ≤ (oneSidedMeasure n N).real F1 + (oneSidedMeasure n N).real F2 +
          (oneSidedMeasure n N).real F3 + (oneSidedMeasure n N).real F4 +
          (oneSidedMeasure n N).real F5 := by
        linarith [measureReal_union_le (μ := oneSidedMeasure n N) (F1 ∪ F2 ∪ F3 ∪ F4) F5,
          measureReal_union_le (μ := oneSidedMeasure n N) (F1 ∪ F2 ∪ F3) F4,
          measureReal_union_le (μ := oneSidedMeasure n N) (F1 ∪ F2) F3,
          measureReal_union_le (μ := oneSidedMeasure n N) F1 F2]
    _ ≤ _ := add_le_add
        (add_le_add (add_le_add (add_le_add (prob_not_eventE11_le hn hceil_lb hT)
          (prob_not_eventE12_le hn h480 hr_lb hceil_lb hT))
          (prob_not_eventE13_le hn hq1 hr_lb hceil_lb hT))
          (prob_not_eventE14_le hn hq1 hr_lb hceil_lb hT))
        (prob_not_eventE15_le hn h480 hT)

/-- **Lemma 15 (`lem:ev1`, `one-sided-adaptive-2.tex:483-488, 719-751`)**:
for any query schedule $q : \mathbb{N} \to \mathbb{N}$ with $q(n) \to \infty$ and eventually
$q(n) \le n^{0.05}$, and any family of $q(n)$-query deterministic adaptive trees `T n`,
$\Pr_{\omega \sim \mathcal{D}_{\mathrm{no}}}[\mathcal{E}_1(\omega)] \to 1$ as $n \to \infty$. -/
theorem oneSided_lem_ev1 {q : ℕ → ℕ} (hq_top : Tendsto q atTop atTop)
    (hq_ub : ∀ᶠ n in atTop, (q n : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ))
    (T : ∀ n, DetAdaptiveAlg (2 * n)) (hT : ∀ n, (T n).depth ≤ q n) :
    Tendsto (fun n : ℕ ↦
      (oneSidedMeasure n (nazarovDefaultN n)).real
        {ω | eventE1 (q n) (oneSidedRadius n (nazarovDefaultN n)) (T n) ω})
      atTop (𝓝 1) := by
  suffices hfail : Tendsto (fun n : ℕ ↦
      (oneSidedMeasure n (nazarovDefaultN n)).real
        {ω | ¬ eventE1 (q n) (oneSidedRadius n (nazarovDefaultN n)) (T n) ω})
      atTop (𝓝 0) by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hfail
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hm := measurableSet_eventE1 (N := nazarovDefaultN n)
      (oneSidedRadius n (nazarovDefaultN n)) (hT n)
    have hcompl : {ω : OneSidedSample n (nazarovDefaultN n) |
        ¬ eventE1 (q n) (oneSidedRadius n (nazarovDefaultN n)) (T n) ω} =
        ({ω | eventE1 (q n) (oneSidedRadius n (nazarovDefaultN n)) (T n) ω})ᶜ := rfl
    rw [hcompl, probReal_compl_eq_one_sub hm]; ring
  have hb1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ q n / ((q n)! : ℝ)) atTop (𝓝 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (2 : ℝ)).comp hq_top
  have hb2 : Tendsto (fun n : ℕ ↦ 2 * ((2 / Real.exp 10) ^ q n)) atTop (𝓝 0) := by
    have hlt1 : 2 / Real.exp 10 < 1 := by
      rw [div_lt_one (Real.exp_pos 10)]
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact h1.trans (Real.exp_lt_exp.2 (by norm_num))
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).comp hq_top
      |>.const_mul 2
  have hb3 : Tendsto (fun n : ℕ ↦ 2 * ((2 / Real.exp 10) ^ q n)) atTop (𝓝 0) := hb2
  have hb4 : Tendsto (fun n : ℕ ↦ 2 * ((4 / Real.exp 100) ^ q n)) atTop (𝓝 0) := by
    have hlt1 : 4 / Real.exp 100 < 1 := by
      rw [div_lt_one (Real.exp_pos 100)]
      have he2 : (4 : ℝ) < Real.exp 2 := by
        have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have := mul_lt_mul'' h1 h1 two_pos.le two_pos.le
        rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) * 2 =
          4 by norm_num] at this
      exact he2.trans (Real.exp_lt_exp.2 (by norm_num))
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).comp hq_top
      |>.const_mul 2
  have hb5 : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(n : ℝ) / 500)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun n : ℕ ↦ -(n : ℝ) / 500) atTop atBot :=
      (tendsto_natCast_atTop_atTop.atTop_mul_neg (by norm_num : (-1 / 500 : ℝ) < 0)
        tendsto_const_nhds).congr fun n ↦ by ring
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (((((hb1.add hb2).add hb3).add hb4).add hb5).congr (fun _ ↦ rfl) |>.trans (by norm_num))
  have hev_q1 : ∀ᶠ n : ℕ in atTop, 1 ≤ q n := hq_top.eventually (eventually_ge_atTop 1)
  have hev_480 : ∀ᶠ n : ℕ in atTop, 480000 * (q n : ℝ) ≤ √(n : ℝ) := by
    have ht_920 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (9 / 20 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, hq_ub,
      ht_920.eventually (eventually_ge_atTop 480000)] with n hn1 hqu h920
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    calc 480000 * (q n : ℝ)
        ≤ (n : ℝ) ^ (9 / 20 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) :=
          mul_le_mul h920 hqu (Nat.cast_nonneg _) (by positivity)
      _ = √(n : ℝ) := by rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
  have hev_r_lb : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (3 / 4 : ℝ) ≤ oneSidedRadius n (nazarovDefaultN n) := by
    have hln_sn : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / √(n : ℝ)) atTop (𝓝 0) := by
      have hsn := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      refine squeeze_zero' ?_ ?_ (by
        simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hsn)).const_mul 4)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.sqrt_nonneg _)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
        have hsq1 := mul_self_le_mul_self (Real.sqrt_nonneg _)
          (by linarith [Real.add_one_le_exp (√(√(n : ℝ)))] : √(√(n : ℝ)) ≤ Real.exp (√(√(n : ℝ))))
        rw [Real.mul_self_sqrt (Real.sqrt_nonneg _), ← Real.exp_add, ← two_mul] at hsq1
        have hsq2 := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq1
        rw [Real.mul_self_sqrt hn_pos.le, ← Real.exp_add,
          show 2 * √(√(n : ℝ)) + 2 * √(√(n : ℝ)) = 4 * √(√(n : ℝ)) by ring] at hsq2
        have hlog_le := Real.log_le_log hn_pos hsq2; rw [Real.log_exp] at hlog_le
        refine (div_le_div_of_nonneg_right hlog_le hsn_pos.le).trans_eq ?_
        have hss_pos : 0 < √(√(n : ℝ)) := Real.sqrt_pos.2 hsn_pos
        rw [eq_mul_inv_iff_mul_eq₀ hss_pos.ne', div_mul_eq_mul_div, mul_assoc,
          Real.mul_self_sqrt hsn_pos.le, mul_div_cancel_right₀ _ hsn_pos.ne']
    filter_upwards [eventually_ge_atTop 90000,
      hln_sn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 40))] with n hn hln
    set N := nazarovDefaultN n
    set r := oneSidedRadius n N
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hceil_lb : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
    obtain ⟨hsn_ge300, h2_ge72, hN2, hc1_lb, hc1_le1⟩ := oneSided_default_params hn hceil_lb
    obtain ⟨hceil_ub, h2_inv⟩ := oneSided_defaultN_bounds hn
    have hr_pos : 0 < r :=
      nazarovRadius_pos (by omega) (by linarith) (by linarith [h2_ge72.trans hceil_lb])
    have hr_sq_ub := nazarovRadius_sq_le_six_mul_sqrt hn (by linarith) h2_inv hceil_ub
      (by linarith [h2_ge72.trans hceil_lb])
    have hlow := nazarovRadius_sq_lower (n := n) (N := N) (by omega)
      (by linarith : 0 < oneSidedC1 N) (by linarith [h2_ge72.trans hceil_lb])
    have harg_ge : (2 : ℝ) ^ √(n : ℝ) ≤
        (3 / 4) * ((N : ℝ) / oneSidedC1 N) * √((n : ℝ) / (2 * π)) := by
      have hsq_ge2 : 2 ≤ √((n : ℝ) / (2 * π)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
        have : (90000 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [Real.pi_lt_four]
      have hdiv_ge : (2 : ℝ) ^ √(n : ℝ) ≤ (N : ℝ) / oneSidedC1 N := by
        rw [le_div_iff₀ (by linarith)]
        calc (2 : ℝ) ^ √(n : ℝ) * oneSidedC1 N ≤ (2 : ℝ) ^ √(n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hc1_le1 (by positivity)
          _ ≤ (N : ℝ) := by linarith
      nlinarith
    have hlog_arg : √(n : ℝ) * Real.log 2 ≤
        Real.log ((3 / 4) * ((N : ℝ) / oneSidedC1 N) * √((n : ℝ) / (2 * π))) := by
      have := Real.log_le_log (by positivity) harg_ge
      rwa [Real.rpow_def_of_pos two_pos, Real.log_exp, mul_comm (Real.log 2)] at this
    have hr_le_6n2 : r ≤ 6 * (n : ℝ) ^ 2 := by
      refine (sq_le_sq₀ hr_pos.le (by positivity)).1 ?_
      have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hsn_le_n : √(n : ℝ) ≤ n := Real.sqrt_le_iff.2 ⟨hn_pos.le, by nlinarith⟩
      have hr2_ub' : r ^ 2 ≤ 6 * (n : ℝ) ^ 2 := by
        dsimp [r]; rw [oneSidedRadius_eq_nazarovRadius]
        have := mul_le_mul_of_nonneg_left hsn_le_n (by positivity : 0 ≤ 6 * (n : ℝ))
        linarith [hr_sq_ub, sq (n : ℝ)]
      refine hr2_ub'.trans ?_
      nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 1), pow_le_pow_left₀ zero_le_one hn1_r 2]
    have hlog_r_ub : Real.log r ≤ (1 / 10 : ℝ) * √(n : ℝ) := by
      have hl1 := Real.log_le_log hr_pos hr_le_6n2
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl1
      have hln_lt : Real.log (n : ℝ) < (1 / 40) * √(n : ℝ) := (div_lt_iff₀ (by positivity)).1 hln
      have hl6 : Real.log 6 < 3 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        calc (6 : ℝ) < 2 ^ 3 := by norm_num
          _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) two_pos.le
              (by norm_num)
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      push_cast at hl1; linarith
    have hln2_gt : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hr2_ge : (n : ℝ) * √(n : ℝ) ≤ r ^ 2 := by
      change _ ≤ (nazarovRadius n N (oneSidedC1 N)) ^ 2
      have hprod_ln : (3 / 5 : ℝ) * √(n : ℝ) ≤ √(n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hln2_gt (Real.sqrt_nonneg _)
        |>.trans_eq (mul_comm _ _)
      have h1 : (1 / 2 : ℝ) * √(n : ℝ) ≤
          (nazarovRadius n N (oneSidedC1 N)) ^ 2 / (2 * (n : ℝ)) := by
        dsimp [r] at hlog_r_ub; rw [oneSidedRadius_eq_nazarovRadius] at hlog_r_ub
        linarith
      have := (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).1 h1
      linarith
    refine (sq_le_sq₀ (by positivity) hr_pos.le).1 ?_
    calc ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2
        = (n : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      _ = (n : ℝ) * √(n : ℝ) := by
          rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hn_pos, Real.rpow_one]
      _ ≤ r ^ 2 := hr2_ge
  filter_upwards [eventually_ge_atTop 90000, hev_q1, hev_480, hev_r_lb]
    with n hn hq1 h480 hr_lb
  exact eventE1_fail_prob_le hn hq1 h480 hr_lb (Nat.le_ceil _) (hT n)

end Papers.arxiv_2410_17958
