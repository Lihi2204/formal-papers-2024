module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat-Minh Le-Phan, Phuoc Doan Nguyen,
   Hyo-Sung Ahn, Minh Hoang Trinh, "Bearing-Only Solution for Fermat-Weber Location Problem:
   Generalized Algorithms", arXiv:2410.18470 (v1), https://arxiv.org/abs/2410.18470v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18470.MovingBeacons

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Unguarded Safe-Ball Claims in Theorem 2

Refutes the unguarded safe-ball claims of Theorem 2 (`autosam.tex:363-384`) on the 4-beacon
square `sqConfig` when `hsmall` or `hΛ_lt : Λ < 1` is omitted.
-/

public section

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2410_18470

/-- Four beacon positions forming the square `(1, 1), (-1, 1), (-1, -1), (1, -1)`. -/
@[expose] noncomputable def sqPos : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 1] | 1 => WithLp.toLp 2 ![-1, 1]
  | 2 => WithLp.toLp 2 ![-1, -1] | 3 => WithLp.toLp 2 ![1, -1]

@[simp] theorem sqPos_0 : sqPos 0 = WithLp.toLp 2 ![1, 1] := rfl
@[simp] theorem sqPos_1 : sqPos 1 = WithLp.toLp 2 ![-1, 1] := rfl
@[simp] theorem sqPos_2 : sqPos 2 = WithLp.toLp 2 ![-1, -1] := rfl
@[simp] theorem sqPos_3 : sqPos 3 = WithLp.toLp 2 ![1, -1] := rfl

/-- Canonical 2D 4-beacon unit-square `BeaconConfig 2 4` with unit weights `ω_i = 1`. -/
@[expose] noncomputable def sqConfig : BeaconConfig 2 4 where
  three_le_n := by omega
  pos := sqPos
  pos_injective := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl |
      (have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 0, x.ofLp 1)) h
       simp [sqPos] at this; norm_num at this)
  weight := fun _ ↦ 1; weight_pos := fun _ ↦ zero_lt_one
  not_collinear := fun hcol ↦ by
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := sqPos 0) (Set.mem_range_self 0)).mp hcol
    obtain ⟨r₁, hr₁⟩ := hv (sqPos 1) (Set.mem_range_self 1)
    obtain ⟨r₃, hr₃⟩ := hv (sqPos 3) (Set.mem_range_self 3)
    have h₁₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hr₁
    have h₁₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hr₁
    have h₃₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) hr₃
    simp only [sqPos_0, sqPos_1, sqPos_3, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁₀ h₁₁ h₃₁
    have hv₁ : v.ofLp 1 = 0 := (mul_eq_zero.mp (by linarith : r₁ * v.ofLp 1 = 0)).resolve_left
      fun h0 ↦ by rw [h0, zero_mul] at h₁₀; linarith
    rw [hv₁, mul_zero] at h₃₁; linarith

@[simp] theorem sqConfig_pos (i : Fin 4) : sqConfig.pos i = sqPos i := rfl
@[simp] theorem sqConfig_weight (i : Fin 4) : sqConfig.weight i = 1 := rfl
private lemma sqPos_norm (i : Fin 4) : ‖sqPos i‖ = Real.sqrt 2 := by
  have hsq : ‖sqPos i‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]; fin_cases i <;> simp [Fin.sum_univ_two, sqPos] <;> norm_num
  nlinarith [norm_nonneg (sqPos i), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
theorem sqConfig_ne_zero (i : Fin 4) : (0 : EuclideanSpace ℝ (Fin 2)) ≠ sqConfig.pos i := fun h ↦ by
  have hn : ‖sqPos i‖ = 0 := by rw [← sqConfig_pos, ← h, norm_zero]
  rw [sqPos_norm i] at hn; exact (Real.sqrt_pos.mpr (by norm_num)).ne' hn
theorem sum_weight_bearing_sqConfig_zero :
    ∑ i : Fin 4, sqConfig.weight i • sqConfig.bearing 0 i = 0 := by
  have hopp : ∀ i j : Fin 4, sqPos j = -sqPos i → sqConfig.bearing 0 j = -sqConfig.bearing 0 i :=
    fun i j hij ↦ by simp only [BeaconConfig.bearing_def, BeaconConfig.distTo_def,
      BeaconConfig.disp_def, sub_zero, sqConfig_pos, hij, norm_neg, smul_neg]
  rw [Fin.sum_univ_four]; simp only [sqConfig_weight, one_smul,
    hopp 0 2 (by ext k; fin_cases k <;> simp [sqPos]),
    hopp 1 3 (by ext k; fin_cases k <;> simp [sqPos])]; abel
theorem sqConfig_subgradientCondition : sqConfig.SubgradientCondition :=
  sqConfig.subgradientCondition_of_ne_of_eq sqConfig_ne_zero sum_weight_bearing_sqConfig_zero
@[simp] theorem sqConfig_fermatWeberPoint_eq_zero :
    sqConfig.fermatWeberPoint sqConfig_subgradientCondition = 0 :=
  (sqConfig.eq_fermatWeberPoint_of_isMinOn sqConfig_subgradientCondition
    (sqConfig.isMinOn_of_sum_bearing_eq_zero sum_weight_bearing_sqConfig_zero)).symm
theorem sqConfig_minEqDist_zero : sqConfig.minEqDist 0 = Real.sqrt 2 := by
  have hd : ∀ i : Fin 4, sqConfig.distTo 0 i = Real.sqrt 2 := fun i ↦ by
    rw [BeaconConfig.distTo_def, sub_zero, sqConfig_pos, sqPos_norm]
  rw [BeaconConfig.minEqDist_def]; exact le_antisymm ((Finset.inf'_le _
    (Finset.mem_univ 0)).trans_eq (hd 0)) (Finset.le_inf' _ _ fun i _ ↦ (hd i).symm.le)
theorem sqConfig_cost_zero : sqConfig.cost 0 = 4 * Real.sqrt 2 := by
  rw [BeaconConfig.cost_def]; simp_rw [show ∀ i : Fin 4, sqConfig.weight i *
    ‖(0 : EuclideanSpace ℝ (Fin 2)) - sqConfig.pos i‖ = Real.sqrt 2 from fun i ↦ by
      rw [sqConfig_weight, one_mul, zero_sub, norm_neg, sqConfig_pos, sqPos_norm]]
  simp [Finset.sum_const, nsmul_eq_mul]
theorem sqConfig_safeRadius : sqConfig.safeRadius 0 (Real.sqrt 2 - 1 / 4) = 1 / 4 := by
  rw [BeaconConfig.safeRadius_def, sqConfig_minEqDist_zero]; ring
private lemma eps_mem_Ioo : Real.sqrt 2 - 1 / 4 ∈ Set.Ioo 0 (sqConfig.minEqDist 0) :=
  have := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  by rw [sqConfig_minEqDist_zero]; exact ⟨by linarith, by linarith⟩

/-- Uniform Hessian lower bound `1 / 5 ≤ λ_min(H(q))` for `q ∈ safeBall 0 (√2 - 1 / 4)`. -/
theorem sqConfig_hessianMatrix_minEigenvalue_ge :
    ∀ q ∈ sqConfig.safeBall 0 (Real.sqrt 2 - 1 / 4),
      (1 / 5 : ℝ) ≤ (sqConfig.hessianMatrix_isHermitian q).minEigenvalue := by
  intro q hq; rw [BeaconConfig.safeBall_def, Metric.mem_ball, dist_zero_right,
    sqConfig_safeRadius] at hq
  have hm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
      (1 / 5 : ℝ) ≤ v.ofLp ⬝ᵥ (sqConfig.hessianMatrix q *ᵥ v.ofLp) := fun v hv ↦ by
    rw [sqConfig.dotProduct_hessianMatrix_mulVec q v, hv, one_pow]
    have hdist : ∀ i : Fin 4, 1 < sqConfig.distTo q i ∧ sqConfig.distTo q i < 2 := fun i ↦ by
      have hlow : Real.sqrt 2 - ‖q‖ ≤ sqConfig.distTo q i := by
        simpa [sqPos_norm i, BeaconConfig.distTo_def] using norm_sub_norm_le (sqPos i) q
      have hhi : sqConfig.distTo q i ≤ Real.sqrt 2 + ‖q‖ := by
        simpa [sqPos_norm i, BeaconConfig.distTo_def] using norm_sub_le (sqPos i) q
      have := Real.lt_sqrt_of_sq_lt (by norm_num : (5 / 4 : ℝ) ^ 2 < 2)
      have := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (7 / 4) ^ 2)
      exact ⟨by linarith, by linarith⟩
    have hunit_sub : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 → 0 ≤ 1 - ⟪u, v⟫_ℝ ^ 2 := fun u hu ↦ by
      have hcs := (abs_real_inner_le_norm u v).trans (mul_le_of_le_one_left (norm_nonneg v) hu)
      rw [hv] at hcs; nlinarith [abs_nonneg ⟪u, v⟫_ℝ, abs_le.mp hcs]
    have hsum_drop : (1 / sqConfig.distTo q 0) * (1 - ⟪sqConfig.bearing q 0, v⟫_ℝ ^ 2) +
        (1 / sqConfig.distTo q 1) * (1 - ⟪sqConfig.bearing q 1, v⟫_ℝ ^ 2) ≤
        ∑ i : Fin 4, (sqConfig.weight i / sqConfig.distTo q i) *
          (1 - ⟪sqConfig.bearing q i, v⟫_ℝ ^ 2) := by
      have ht (i) : 0 ≤ (1 / sqConfig.distTo q i) * (1 - ⟪sqConfig.bearing q i, v⟫_ℝ ^ 2) :=
        mul_nonneg (div_nonneg zero_le_one (sqConfig.distTo_nonneg q i))
          (hunit_sub _ (sqConfig.norm_bearing_le_one q i))
      rw [Fin.sum_univ_four]; simp only [sqConfig_weight]; linarith [ht 2, ht 3]
    let g₀ := sqConfig.bearing q 0; let g₁ := sqConfig.bearing q 1; let c := ⟪g₀, g₁⟫_ℝ
    have hg₀ := sqConfig.norm_bearing_of_ne (sqConfig.distTo_pos_iff.mp (by linarith [(hdist 0).1]))
    have hg₁ := sqConfig.norm_bearing_of_ne (sqConfig.distTo_pos_iff.mp (by linarith [(hdist 1).1]))
    have hc_abs : |c| ≤ 9 / 16 := by
      have hsq : q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2 = ‖q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hdisp_in : ⟪sqPos 0 - q, sqPos 1 - q⟫_ℝ = ‖q‖ ^ 2 - 2 * q.ofLp 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial,
          PiLp.sub_apply, sqPos_0, sqPos_1, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      have hprod_in : ⟪sqPos 0 - q, sqPos 1 - q⟫_ℝ =
          (sqConfig.distTo q 0 * sqConfig.distTo q 1) * c := by
        change ⟪sqConfig.disp q 0, sqConfig.disp q 1⟫_ℝ = _
        rw [← sqConfig.distTo_smul_bearing q 0, ← sqConfig.distTo_smul_bearing q 1,
          real_inner_smul_left, real_inner_smul_right]; dsimp only [c, g₀, g₁]; ring
      have hq₁ := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q 1) hq
      have hdisp_abs : |⟪sqPos 0 - q, sqPos 1 - q⟫_ℝ| ≤ 9 / 16 := by
        have h1 := (abs_sub (‖q‖ ^ 2) (2 * q.ofLp 1)).trans_eq (by
          rw [abs_of_nonneg (sq_nonneg ‖q‖), abs_mul, abs_of_pos zero_lt_two])
        rw [hdisp_in]; nlinarith [norm_nonneg q]
      have hd_prod : 1 ≤ sqConfig.distTo q 0 * sqConfig.distTo q 1 :=
        by nlinarith [(hdist 0).1, (hdist 1).1]
      rw [hprod_in, abs_mul, abs_of_pos (by linarith)] at hdisp_abs; nlinarith [abs_nonneg c]
    have hc₁ : 0 < 2 + 2 * c := by linarith [(abs_le.mp hc_abs).1]
    have hc₂ : 0 < 2 - 2 * c := by linarith [(abs_le.mp hc_abs).2]
    let w₁ := g₀ + g₁; let w₂ := g₀ - g₁
    have hw₁ : ‖w₁‖ ^ 2 = 2 + 2 * c := by rw [norm_add_sq_real, hg₀, hg₁]; dsimp [c]; ring
    have hw₂ : ‖w₂‖ ^ 2 = 2 - 2 * c := by rw [norm_sub_sq_real, hg₀, hg₁]; dsimp [c]; ring
    have hw₁₂ : ⟪w₁, w₂⟫_ℝ = 0 := by
      dsimp [w₁, w₂]; rw [inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hg₀, hg₁, real_inner_comm g₁ g₀]
      ring
    have hbessel : ⟪w₁, v⟫_ℝ ^ 2 / (2 + 2 * c) + ⟪w₂, v⟫_ℝ ^ 2 / (2 - 2 * c) ≤ 1 := by
      let a := ⟪w₁, v⟫_ℝ / (2 + 2 * c); let b := ⟪w₂, v⟫_ℝ / (2 - 2 * c)
      have h1 : ‖v - a • w₁‖ ^ 2 = 1 - 2 * a * ⟪w₁, v⟫_ℝ + a ^ 2 * (2 + 2 * c) := by
        rw [norm_sub_sq_real, hv, one_pow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw₁,
          real_inner_smul_right, real_inner_comm v w₁]; ring
      have h2 : ⟪v - a • w₁, b • w₂⟫_ℝ = b * ⟪w₂, v⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          hw₁₂, mul_zero, mul_zero, sub_zero, real_inner_comm v w₂]
      have h3 : ‖v - a • w₁ - b • w₂‖ ^ 2 =
        1 - (⟪w₁, v⟫_ℝ ^ 2 / (2 + 2 * c) + ⟪w₂, v⟫_ℝ ^ 2 / (2 - 2 * c)) := by
        rw [norm_sub_sq_real, h1, h2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw₂]
        dsimp only [a, b]; field_simp [hc₁.ne', hc₂.ne']; ring
      linarith [sq_nonneg ‖v - a • w₁ - b • w₂‖]
    have hsum_sq : ⟪g₀, v⟫_ℝ ^ 2 + ⟪g₁, v⟫_ℝ ^ 2 ≤ 25 / 16 := by
      have h1 : ⟪w₁, v⟫_ℝ ^ 2 / (2 + 2 * |c|) ≤ ⟪w₁, v⟫_ℝ ^ 2 / (2 + 2 * c) :=
        div_le_div_of_nonneg_left (sq_nonneg ⟪w₁, v⟫_ℝ) hc₁ (by linarith [le_abs_self c])
      have h2 : ⟪w₂, v⟫_ℝ ^ 2 / (2 + 2 * |c|) ≤ ⟪w₂, v⟫_ℝ ^ 2 / (2 - 2 * c) :=
        div_le_div_of_nonneg_left (sq_nonneg ⟪w₂, v⟫_ℝ) hc₂ (by linarith [neg_le_abs c])
      have hb' : (2 * (⟪g₀, v⟫_ℝ ^ 2 + ⟪g₁, v⟫_ℝ ^ 2)) / (2 + 2 * |c|) ≤ 1 := by
        rw [← (by dsimp [w₁, w₂]; rw [inner_add_left, inner_sub_left]; ring :
          ⟪w₁, v⟫_ℝ ^ 2 + ⟪w₂, v⟫_ℝ ^ 2 = 2 * (⟪g₀, v⟫_ℝ ^ 2 + ⟪g₁, v⟫_ℝ ^ 2)), add_div]; linarith
      linarith [(div_le_one (by positivity : 0 < 2 + 2 * |c|)).mp hb']
    have hd₀ := one_div_le_one_div_of_le (by linarith [(hdist 0).1]) (hdist 0).2.le
    have hd₁ := one_div_le_one_div_of_le (by linarith [(hdist 1).1]) (hdist 1).2.le
    nlinarith [hunit_sub g₀ hg₀.le, hunit_sub g₁ hg₁.le]
  let hA := sqConfig.hessianMatrix_isHermitian q
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  have hv1 := hA.eigenvectorBasis.norm_eq_one i
  have hdot1 : (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
    have h1 : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hv1, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  have hle := hm _ hv1
  rwa [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hdot1, mul_one, hi] at hle
private lemma trap_lower_Icc_of_deriv {F : ℝ → ℝ} {a y₀ T : ℝ} (ha : a ≤ y₀) (hFa : 0 < F a)
    {y : ℝ → ℝ} (h0 : y 0 = y₀) (hcont : ContinuousOn y (Set.Icc 0 T))
    (hd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt y (F (y s)) (Set.Ici s) s) :
    ∀ t ∈ Set.Icc 0 T, a ≤ y t := by
  intro t ht; by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t | a ≤ y s}; have hS_bdd : BddAbove S := ⟨t, fun _ h ↦ h.1.2⟩
  let s₀ := sSup S
  have hs₀ : s₀ ∈ S := ((hcont.mono (Set.Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici).csSup_mem ⟨0, ⟨le_rfl, ht.1⟩, show a ≤ y 0 from h0 ▸ ha⟩ hS_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀.1.2 fun hEq ↦ by linarith [hEq ▸ hs₀.2]
  have hlt : ∀ u ∈ Set.Ioo s₀ t, y u < a := fun u hu ↦ by
    by_contra hge; push Not at hge
    linarith [le_csSup hS_bdd (show u ∈ S from ⟨⟨hs₀.1.1.trans hu.1.le, hu.2.le⟩, hge⟩), hu.1]
  have : (𝓝[Set.Ioo s₀ t] s₀).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hs₀_lt]; infer_instance
  have hys₀ : y s₀ = a := le_antisymm (le_of_tendsto ((hcont s₀ ⟨hs₀.1.1, hs₀.1.2.trans ht.2⟩)
    |>.mono_left (nhdsWithin_mono s₀ fun _ (hu : _ ∈ Set.Ioo s₀ t) ↦ ⟨hs₀.1.1.trans hu.1.le,
      hu.2.le.trans ht.2⟩)) (eventually_nhdsWithin_of_forall fun u hu ↦ (hlt u hu).le)) hs₀.2
  have hderiv := hd s₀ ⟨hs₀.1.1, hs₀_lt.trans_le ht.2⟩
  rw [hys₀, hasDerivWithinAt_iff_tendsto_slope, ← (show Set.Ioi s₀ = Set.Ici s₀ \ {s₀} by
    ext u; simp [lt_iff_le_and_ne, eq_comm])] at hderiv
  obtain ⟨u, hu_pos, hu_mem⟩ :=
    (((tendsto_order.1 hderiv).1 0 hFa).and (Ioo_mem_nhdsGT hs₀_lt)).exists
  rw [slope_def_module, smul_eq_mul, hys₀] at hu_pos
  linarith [mul_neg_of_pos_of_neg (inv_pos.mpr (sub_pos.mpr hu_mem.1)) (sub_neg.mpr (hlt u hu_mem))]
private lemma trap_upper_Icc_of_deriv {F : ℝ → ℝ} {b y₀ T : ℝ} (hb : y₀ ≤ b) (hFb : F b < 0)
    {y : ℝ → ℝ} (h0 : y 0 = y₀) (hcont : ContinuousOn y (Set.Icc 0 T))
    (hd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt y (F (y s)) (Set.Ici s) s) :
    ∀ t ∈ Set.Icc 0 T, y t ≤ b := fun t ht ↦ by
  have h := trap_lower_Icc_of_deriv (F := fun z ↦ -F (-z)) (a := -b) (y₀ := -y₀) (by linarith)
    (by simpa using neg_pos.mpr hFb) (y := -y) (by simp [h0]) hcont.neg
    (fun s hs ↦ ((hd s hs).neg).congr_deriv (by simp [neg_neg])) t ht
  change -b ≤ -y t at h; linarith
private abbrev yPt (y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y]
private noncomputable def paramRot (c s : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![c, -s; s, c] | 1 => !![c, s; -s, c] | 2 => !![c, s; -s, c] | 3 => !![c, -s; s, c]
private lemma paramRot_transpose_mul_self {c s : ℝ} (hcs : s ^ 2 = 1 - c ^ 2) (i : Fin 4) :
    (paramRot c s i)ᵀ * paramRot c s i = 1 := by
  have h1 : s * s + c * c = 1 := by nlinarith
  have h2 : c * c + s * s = 1 := by nlinarith
  have h3 : -(c * s) + s * c = 0 := by ring
  have h4 : -(s * c) + c * s = 0 := by ring
  have h5 : c * s + -(s * c) = 0 := by ring
  have h6 : s * c + -(c * s) = 0 := by ring
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [paramRot, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4, h5, h6]
private noncomputable def paramFlow (c s y : ℝ) : ℝ := 2 * ((s + (1 - y) * c) /
  Real.sqrt (1 + (1 - y) ^ 2) + (s - (1 + y) * c) / Real.sqrt (1 + (1 + y) ^ 2))
private lemma sqConfig_noisyGradControl_param_yAxis (c s y : ℝ) :
    sqConfig.noisyGradControl (paramRot c s) (yPt y) = yPt (paramFlow c s y) := by
  have hd : ∀ i : Fin 4, sqConfig.distTo (yPt y) i = if i = 0 ∨ i = 1 then
      Real.sqrt (1 + (1 - y) ^ 2) else Real.sqrt (1 + (1 + y) ^ 2) := fun i ↦ by
    rw [BeaconConfig.distTo_def, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    fin_cases i <;> simp [Fin.sum_univ_two, sqPos] <;> congr 1 <;> ring
  ext k; rw [BeaconConfig.noisyGradControl_def, Fin.sum_univ_four]; simp only [sqConfig_weight,
    one_smul, PiLp.add_apply, BeaconConfig.bearing_def, BeaconConfig.disp_def, sqConfig_pos, hd]
  fin_cases k
  · simp [sqPos, paramRot, Matrix.mulVec]; ring
  · simp [sqPos, paramRot, paramFlow, Matrix.mulVec]; ring
private lemma distTo_yAxis_ge_one (y : ℝ) (i : Fin 4) : 1 ≤ sqConfig.distTo (yPt y) i := by
  have h0 : |(sqPos i - yPt y).ofLp 0| = 1 := by fin_cases i <;> simp [sqPos]
  rw [BeaconConfig.distTo_def, sqConfig_pos]
  exact h0.symm.trans_le (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (sqPos i - yPt y) 0)
private lemma norm_yPt (y : ℝ) : ‖yPt y‖ = |y| := by
  have hsq : ‖yPt y‖ ^ 2 = |y| ^ 2 :=
    by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (yPt y), abs_nonneg y]
private lemma lipschitz_paramFlow {c s : ℝ} (hcs : s ^ 2 = 1 - c ^ 2) :
    LipschitzWith 8 (paramFlow c s) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_; rw [Real.dist_eq, NNReal.coe_ofNat]
  have hcomp : |paramFlow c s y₁ - paramFlow c s y₂| ≤ ‖sqConfig.noisyGradControl (paramRot c s)
      (yPt y₁) - sqConfig.noisyGradControl (paramRot c s) (yPt y₂)‖ := by
    simpa [sqConfig_noisyGradControl_param_yAxis, Real.norm_eq_abs] using
      PiLp.norm_apply_le (sqConfig.noisyGradControl (paramRot c s) (yPt y₁) -
        sqConfig.noisyGradControl (paramRot c s) (yPt y₂)) 1
  have hnorm_sub : ‖yPt y₁ - yPt y₂‖ = |y₁ - y₂| := by
    convert norm_yPt (y₁ - y₂) using 2; ext k; fin_cases k <;> simp
  let T : ℝ → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun y i ↦
    WithLp.toLp 2 (paramRot c s i *ᵥ (sqConfig.bearing (yPt y) i).ofLp)
  refine hcomp.trans ?_; rw [BeaconConfig.noisyGradControl_def, BeaconConfig.noisyGradControl_def,
    ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin 4, (sqConfig.weight i • T y₁ i - sqConfig.weight i • T y₂ i)‖
      ≤ ∑ i : Fin 4, ‖sqConfig.weight i • T y₁ i - sqConfig.weight i • T y₂ i‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, ‖sqConfig.bearing (yPt y₁) i - sqConfig.bearing (yPt y₂) i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hlin : T y₁ i - T y₂ i = WithLp.toLp 2 (paramRot c s i *ᵥ
              (sqConfig.bearing (yPt y₁) i - sqConfig.bearing (yPt y₂) i).ofLp) := by
            ext k; simp [T, Matrix.mulVec_sub]
          rw [sqConfig_weight, one_smul, one_smul, hlin,
            norm_toLp_mulVec_eq_of_transpose_mul_self (paramRot_transpose_mul_self hcs i)]
    _ ≤ ∑ _i : Fin 4, 2 * |y₁ - y₂| := Finset.sum_le_sum fun i _ ↦ by
        simpa [hnorm_sub] using sqConfig.norm_bearing_sub_bearing_le_of_dist_ge
          zero_lt_one (distTo_yAxis_ge_one y₁) (distTo_yAxis_ge_one y₂) i
    _ = 8 * |y₁ - y₂| := by simp [Finset.sum_const]; ring
private lemma exists_yAxis_traj {c s y₀ : ℝ} (hcs : s ^ 2 = 1 - c ^ 2) {K : Set ℝ}
    (hK : IsCompact K) (hy₀ : y₀ ∈ K) (htrap : ∀ T ≥ 0, ∀ y : ℝ → ℝ,
      ODE.IsLocalForwardODESol (paramFlow c s) Set.univ y₀ T y → ∀ t ∈ Set.Icc 0 T, y t ∈ K) :
    ∃ yExt : ℝ → ℝ, yExt 0 = y₀ ∧ (∀ t ≥ 0, yExt t ∈ K) ∧
      (∀ t ≥ 0, HasDerivAt yExt (paramFlow c s (yExt t)) t) ∧ (∀ t ≥ 0,
        HasDerivAt (fun u ↦ yPt (yExt u))
          (sqConfig.noisyGradControl (paramRot c s) (yPt (yExt t))) t) := by
  obtain ⟨y, hy_sol, hy_K⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ
    (lipschitz_paramFlow hcs).locallyLipschitz.locallyLipschitzOn hK (Set.subset_univ K) hy₀ htrap
  let yExt : ℝ → ℝ := fun t ↦ if 0 ≤ t then y t else y₀ + t * paramFlow c s y₀
  have hnn : ∀ {t : ℝ}, 0 ≤ t → yExt t = y t := fun ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hyExt_deriv : ∀ t ≥ 0, HasDerivAt yExt (paramFlow c s (yExt t)) t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hright : HasDerivWithinAt yExt (paramFlow c s y₀) (Set.Ici 0) 0 := by
        have hd0 := hy_sol.hasDerivWithinAt le_rfl; rw [hy_sol.apply_zero] at hd0
        exact hd0.congr (fun _ hs ↦ hnn hs) (by rw [hnn le_rfl, hy_sol.apply_zero])
      have hleft : HasDerivWithinAt yExt (paramFlow c s y₀) (Set.Iic 0) 0 :=
        (((hasDerivAt_const 0 y₀).add ((hasDerivAt_id' 0).mul_const (paramFlow c s y₀)))
          |>.congr_deriv (by ring)).hasDerivWithinAt.congr (fun u hu ↦ by
            rcases hu.eq_or_lt with rfl | hu_lt
            · simp [hnn le_rfl, hy_sol.apply_zero]
            · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu_lt))
          (by simp [hnn le_rfl, hy_sol.apply_zero])
      rw [hnn le_rfl, hy_sol.apply_zero]
      exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici]; exact hleft.union hright)
    · rw [hnn ht]; exact (hy_sol.hasDerivAt ht_pos).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds ht_pos) fun u (hu : 0 < u) ↦ hnn hu.le)
  refine ⟨yExt, by rw [hnn le_rfl, hy_sol.apply_zero], fun t ht ↦ by rw [hnn ht]; exact hy_K t ht,
    hyExt_deriv, fun t ht ↦ ?_⟩
  rw [sqConfig_noisyGradControl_param_yAxis, show (fun u ↦ yPt (yExt u)) =
      fun u ↦ yExt u • yPt 1 from by ext u k; fin_cases k <;> simp, show yPt (paramFlow c s
        (yExt t)) = paramFlow c s (yExt t) • yPt 1 from by ext k; fin_cases k <;> simp]
  exact (hyExt_deriv t ht).smul_const (yPt 1)
private noncomputable def cRot : ℝ := 1 / 1000
private noncomputable def sRot : ℝ := Real.sqrt (1 - cRot ^ 2)
private lemma sRot_bounds : 999 / 1000 < sRot ∧ sRot < 1 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num [cRot]),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [cRot])⟩
private lemma two_mul_cRot_le_minEigenvalue (i : Fin 4) :
    2 * (1 / 1000 : ℝ) ≤ (isHermitian_add_transpose (paramRot cRot sRot i)).minEigenvalue := by
  change 2 * cRot ≤ _; rw [two_mul_le_minEigenvalue_add_transpose_iff]; intro x
  have hadd : paramRot cRot sRot i + (paramRot cRot sRot i)ᵀ =
      (2 * cRot) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [paramRot] <;> ring
  have hquad := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ x ⬝ᵥ (M *ᵥ x)) hadd
  rw [dotProduct_add_transpose_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul] at hquad; linarith
private lemma yAxisFlow_ge_of_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc 0 900) :
    (1 / 3000 : ℝ) ≤ paramFlow cRot sRot y := by
  dsimp only [paramFlow, cRot]; have hs := sRot_bounds.1
  have hr1 := (div_le_div_of_nonneg_right (by linarith [hy.1, hy.2] :
      (1 / 10 : ℝ) ≤ sRot + (1 - y) * (1 / 1000)) (by norm_num)).trans
    (div_le_div_of_nonneg_left (by linarith [hy.1, hy.2]) (Real.sqrt_pos.mpr (by positivity))
      ((Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [hy.1, hy.2]⟩ :
        Real.sqrt (1 + (1 - y) ^ 2) ≤ 900))
  have hr2 := (div_le_div_of_nonneg_right (by linarith [hy.1, hy.2] :
      (98 / 1000 : ℝ) ≤ sRot - (1 + y) * (1 / 1000)) (by norm_num)).trans
    (div_le_div_of_nonneg_left (by linarith [hy.1, hy.2]) (Real.sqrt_pos.mpr (by positivity))
      ((Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [hy.1, hy.2]⟩ :
        Real.sqrt (1 + (1 + y) ^ 2) ≤ 902))
  linarith
private lemma exists_yAxis_counterexample_traj :
    ∃ p : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t ≥ 0, HasDerivAt p (sqConfig.noisyGradControl (paramRot cRot sRot) (p t)) t) ∧
      p 0 = 0 ∧ (∀ t ≥ 0, ∀ i, p t ≠ sqConfig.pos i) ∧ ∃ T₀ ≥ 0, ∀ t ≥ T₀, 900 ≤ ‖p t‖ := by
  have hsRot_sq : sRot ^ 2 = 1 - cRot ^ 2 := Real.sq_sqrt (by dsimp [cRot]; norm_num)
  have hF0 : 0 < paramFlow cRot sRot 0 := by
    dsimp only [paramFlow, cRot]; have hs := sRot_bounds.1
    rw [show (sRot + (1 - 0) * (1 / 1000)) / Real.sqrt (1 + (1 - 0) ^ 2) + (sRot - (1 + 0) *
      (1 / 1000)) / Real.sqrt (1 + (1 + 0) ^ 2) = 2 * sRot / Real.sqrt 2 from by norm_num; ring]
    positivity
  have hF1010 : paramFlow cRot sRot 1010 < 0 := by
    dsimp only [paramFlow, cRot]; have hs := sRot_bounds.2
    have h1 := div_neg_of_neg_of_pos (by linarith : sRot + (1 - 1010) * (1 / 1000) < 0)
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + (1 - 1010) ^ 2))
    have h2 := div_neg_of_neg_of_pos (by linarith : sRot - (1 + 1010) * (1 / 1000) < 0)
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + (1 + 1010) ^ 2))
    linarith
  obtain ⟨yExt, hy0, hy_K, hyExt_deriv, hp_deriv⟩ := exists_yAxis_traj hsRot_sq isCompact_Icc
    (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1010) fun T _ y hy t ht ↦
      ⟨trap_lower_Icc_of_deriv le_rfl hF0 hy.apply_zero hy.continuousOn
          (fun s hs ↦ hy.hasDerivWithinAt_Ici hs) t ht,
        trap_upper_Icc_of_deriv (by norm_num) hF1010 hy.apply_zero hy.continuousOn
          (fun s hs ↦ hy.hasDerivWithinAt_Ici hs) t ht⟩
  let T₀ : ℝ := 900 * 3000 + 1; have hT₀_pos : 0 < T₀ := by norm_num [T₀]
  have hex_ge : ∃ t₀ ∈ Set.Icc 0 T₀, 900 ≤ yExt t₀ := by
    by_contra hnot; push Not at hnot
    have hint : IntervalIntegrable (fun s ↦ paramFlow cRot sRot (yExt s)) volume 0 T₀ :=
      ((lipschitz_paramFlow hsRot_sq).continuous.continuousOn.comp
        (fun s (hs : s ∈ Set.Icc 0 T₀) ↦ (hyExt_deriv s hs.1).continuousAt.continuousWithinAt)
        (fun _ _ ↦ Set.mem_univ _)).intervalIntegrable_of_Icc hT₀_pos.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hyExt_deriv s (Set.uIcc_of_le hT₀_pos.le ▸ hs).1) hint
    have hmono := intervalIntegral.integral_mono_on hT₀_pos.le intervalIntegrable_const hint
      fun s hs ↦ yAxisFlow_ge_of_mem_Icc ⟨(hy_K s hs.1).1, (hnot s hs).le⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hftc, hy0, sub_zero,
      show T₀ * (1 / 3000) = 900 + 1 / 3000 from by dsimp only [T₀]; norm_num] at hmono
    exact absurd (hnot T₀ ⟨hT₀_pos.le, le_rfl⟩) (not_lt.mpr (le_trans (by norm_num) hmono))
  obtain ⟨t₀, ht₀, hy_t₀⟩ := hex_ge
  have hstay : ∀ t ≥ t₀, 900 ≤ yExt t := fun t ht ↦ by
    have hF900 : 0 < paramFlow cRot sRot 900 :=
      lt_of_lt_of_le (by norm_num) (yAxisFlow_ge_of_mem_Icc ⟨by norm_num, le_rfl⟩)
    have hd_shift : ∀ s ∈ Set.Icc 0 (t - t₀),
        HasDerivAt (fun u ↦ yExt (t₀ + u)) (paramFlow cRot sRot (yExt (t₀ + s))) s := fun s hs ↦
      ((hyExt_deriv (t₀ + s) (by linarith [ht₀.1, hs.1])).comp s
        ((hasDerivAt_id' s).const_add t₀)).congr_deriv (by ring)
    simpa [add_sub_cancel] using trap_lower_Icc_of_deriv (a := 900) (y₀ := yExt t₀) (T := t - t₀)
      hy_t₀ hF900 (by simp) (fun s hs ↦ (hd_shift s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd_shift s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (t - t₀) ⟨sub_nonneg.mpr ht, le_rfl⟩
  refine ⟨fun t ↦ yPt (yExt t), hp_deriv, by ext k; fin_cases k <;> simp [hy0], fun t _ i h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
      fin_cases i <;> simp [sqPos] at h0, T₀, hT₀_pos.le, fun t ht ↦ ?_⟩
  rw [norm_yPt, abs_of_nonneg (by linarith [hstay t (ht₀.2.trans ht)])]
  exact hstay t (ht₀.2.trans ht)
private lemma exists_sq_without_small_bundle :
    let pStar := sqConfig.fermatWeberPoint sqConfig_subgradientCondition
    let ε : ℝ := Real.sqrt 2 - 1 / 4; let m : ℝ := 1 / 5
    0 < ε ∧ ε < sqConfig.minEqDist pStar ∧ 0 < m ∧
      (∀ q ∈ sqConfig.safeBall pStar ε, m ≤ (sqConfig.hessianMatrix_isHermitian q).minEigenvalue) ∧
      ∃ R : Fin 4 → ℝ → Matrix (Fin 2) (Fin 2) ℝ, (∀ i t, (R i t)ᵀ * R i t = 1) ∧
      ∃ Λᵢ : Fin 4 → ℝ, (∀ i t, 2 * Λᵢ i ≤ (isHermitian_add_transpose (R i t)).minEigenvalue) ∧
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ Λᵢ = 1 / 1000 ∧
      ∃ p : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ t ≥ 0, HasDerivAt p (sqConfig.noisyGradControl (fun i ↦ R i t) (p t)) t) ∧
        p 0 ∈ sqConfig.safeBall pStar ε ∧ (∀ t ≥ 0, ∀ i, p t ≠ sqConfig.pos i) ∧
        ∃ T₀ ≥ 0, ∀ t ≥ T₀, 900 ≤ ‖p t‖ := by
  intro pStar ε m; have hpStar : pStar = 0 := sqConfig_fermatWeberPoint_eq_zero
  obtain ⟨p, hp_deriv, hp0, hp_ne, T₀, hT₀, hnorm_ge⟩ := exists_yAxis_counterexample_traj
  refine ⟨eps_mem_Ioo.1, by rw [hpStar]; exact eps_mem_Ioo.2, by norm_num,
    by rw [hpStar]; exact sqConfig_hessianMatrix_minEigenvalue_ge,
    fun i _ ↦ paramRot cRot sRot i,
    fun i _ ↦ paramRot_transpose_mul_self (Real.sq_sqrt (by dsimp [cRot]; norm_num)) i,
    fun _ ↦ 1 / 1000, fun i _ ↦ two_mul_cRot_le_minEigenvalue i,
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun _ _ ↦ le_rfl),
    p, hp_deriv, by rw [hpStar, BeaconConfig.safeBall_def, Metric.mem_ball, dist_zero_right,
      sqConfig_safeRadius]; simp [hp0], hp_ne, T₀, hT₀, hnorm_ge⟩

/-- **Counterexample to unguarded Theorem 2 safe-ball exponential bound** (`autosam.tex:363-384`):
without `hsmall`, on `sqConfig` with `ε = √2 - 1/4`, `m = 1/5`, `Λ = 1/1000`, `p(0) = 0`, and
zero beacon collisions, the trajectory leaves `safeBall 0 ε` and violates the exponential bound. -/
theorem not_safeBall_exp_bound_of_noisyGradControl_without_small_error :
    let pStar := sqConfig.fermatWeberPoint sqConfig_subgradientCondition
    ¬ ∀ {ε m : ℝ}, 0 < ε → ε < sqConfig.minEqDist pStar → 0 < m →
      (∀ q ∈ sqConfig.safeBall pStar ε, m ≤ (sqConfig.hessianMatrix_isHermitian q).minEigenvalue) →
      ∀ {R : Fin 4 → ℝ → Matrix (Fin 2) (Fin 2) ℝ},
        (∀ i t, (R i t)ᵀ * R i t = 1) →
        ∀ {Λᵢ : Fin 4 → ℝ},
          (∀ i t, 2 * Λᵢ i ≤ (isHermitian_add_transpose (R i t)).minEigenvalue) →
          0 < Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ Λᵢ →
          ∀ {p : ℝ → EuclideanSpace ℝ (Fin 2)},
            (∀ t ≥ 0, HasDerivAt p (sqConfig.noisyGradControl (fun i ↦ R i t) (p t)) t) →
            p 0 ∈ sqConfig.safeBall pStar ε →
            (∀ t ≥ 0, ∀ i, p t ≠ sqConfig.pos i) →
            let Λ := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ Λᵢ
            (∀ t ≥ 0, p t ∈ sqConfig.safeBall pStar ε) ∧
              ∀ t ≥ 0, (1 / 2 : ℝ) * ‖p t - pStar‖ ^ 2 ≤
                (1 / 2 : ℝ) * ‖p 0 - pStar‖ ^ 2 * Real.exp (-(m * Λ) * t) +
                  (1 - Λ) * sqConfig.cost pStar / (m * Λ) := by
  intro pStar hall
  obtain ⟨hε₀, hε₁, hm₀, hm, R, hR, Λᵢ, hΛ, hΛ_inf, p, hp, hp0, hp_ne, T₀, hT₀, hnorm⟩ :=
    exists_sq_without_small_bundle
  obtain ⟨hsafe, _⟩ := hall hε₀ hε₁ hm₀ hm hR hΛ (by rw [hΛ_inf]; norm_num) hp hp0 hp_ne
  have hT₀_mem := hsafe T₀ hT₀; dsimp only [pStar] at hT₀_mem
  rw [sqConfig_fermatWeberPoint_eq_zero, BeaconConfig.safeBall_def, Metric.mem_ball,
    dist_zero_right, sqConfig_safeRadius] at hT₀_mem; linarith [hnorm T₀ le_rfl]

/-- **Counterexample to unguarded Theorem 2 safe-ball UUB** (`autosam.tex:363-384`): without
`hsmall`, even with `0 < Λ < 1`, `p(0) = 0 ∈ safeBall 0 ε`, and zero beacon collisions, the
trajectory stays at distance `≥ 900` from `p*`, exceeding the UUB radius `< 900` for `μ = 1/4`. -/
theorem not_safeBall_uub_of_noisyGradControl_without_small_error :
    let pStar := sqConfig.fermatWeberPoint sqConfig_subgradientCondition
    ¬ ∀ {ε m μ : ℝ}, 0 < ε → ε < sqConfig.minEqDist pStar → 0 < m → μ ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ q ∈ sqConfig.safeBall pStar ε,
        m ≤ (sqConfig.hessianMatrix_isHermitian q).minEigenvalue) →
      ∀ {R : Fin 4 → ℝ → Matrix (Fin 2) (Fin 2) ℝ}, (∀ i t, (R i t)ᵀ * R i t = 1) →
      ∀ {Λᵢ : Fin 4 → ℝ},
        (∀ i t, 2 * Λᵢ i ≤ (isHermitian_add_transpose (R i t)).minEigenvalue) →
        0 < Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ Λᵢ →
        Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ Λᵢ < 1 →
        ∀ {p : ℝ → EuclideanSpace ℝ (Fin 2)},
          (∀ t ≥ 0, HasDerivAt p (sqConfig.noisyGradControl (fun i ↦ R i t) (p t)) t) →
          p 0 ∈ sqConfig.safeBall pStar ε → (∀ t ≥ 0, ∀ i, p t ≠ sqConfig.pos i) →
          let Λ := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ Λᵢ
          ∃ T ≥ 0, ∀ t ≥ T,
            ‖p t - pStar‖ ≤ Real.sqrt (2 * (1 - Λ) * sqConfig.cost pStar / ((1 - μ) * m * Λ)) := by
  intro pStar hall
  obtain ⟨hε₀, hε₁, hm₀, hm, R, hR, Λᵢ, hΛ, hΛ_inf, p, hp, hp0, hp_ne, T₀, _, hnorm⟩ :=
    exists_sq_without_small_bundle
  obtain ⟨T, _, hBT⟩ := hall (μ := 1 / 4) hε₀ hε₁ hm₀ ⟨by norm_num, by norm_num⟩ hm hR hΛ
    (by rw [hΛ_inf]; norm_num) (by rw [hΛ_inf]; norm_num) hp hp0 hp_ne
  let t := max T T₀; have hnorm_t := hnorm t (le_max_right T T₀)
  have hle_t := hBT t (le_max_left T T₀); dsimp only [pStar] at hle_t
  rw [sqConfig_fermatWeberPoint_eq_zero, sub_zero, sqConfig_cost_zero, hΛ_inf] at hle_t
  have h4sqrt2 : 4 * Real.sqrt 2 < 6 := by
    have := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (3 / 2) ^ 2); linarith
  have hrad_lt : Real.sqrt (2 * (1 - 1 / 1000) * (4 * Real.sqrt 2) / ((1 - 1 / 4) * (1 / 5) *
      (1 / 1000))) < 900 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by rw [div_lt_iff₀ (by norm_num)]; linarith)
  linarith
private lemma exp_eight_mono_Icc {y : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hcont : ContinuousOn y
    (Set.Icc 0 T)) (hd : ∀ s ∈ Set.Ioo 0 T, HasDerivAt y (paramFlow 1 0 (y s)) s)
    (hnn : ∀ s ∈ Set.Ioo 0 T, 0 ≤ y s) : y 0 ≤ y T * Real.exp (8 * T) := by
  let φ : ℝ → ℝ := fun s ↦ y s * Real.exp (8 * s)
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 T,
      HasDerivAt φ ((paramFlow 1 0 (y s) + 8 * y s) * Real.exp (8 * s)) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (8 * u)) (8 * Real.exp (8 * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id' s).const_mul 8).exp
    convert (hd s hs).mul hexp using 1; ring
  have hmono := monotoneOn_of_deriv_nonneg (f := φ) (convex_Icc 0 T)
    (hcont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    (fun s hs ↦ (hφ_deriv s (by simpa [interior_Icc] using hs)).differentiableAt
      |>.differentiableWithinAt)
    (fun s hs ↦ by
      have hs' : s ∈ Set.Ioo 0 T := by simpa [interior_Icc] using hs
      have h0 : paramFlow 1 0 0 = 0 := by simp [paramFlow]; ring
      have hsub := (lipschitz_paramFlow (c := 1) (s := 0) (by norm_num)).dist_le_mul (y s) 0
      rw [Real.dist_eq, Real.dist_eq, h0, sub_zero, sub_zero, NNReal.coe_ofNat,
        abs_of_nonneg (hnn s hs')] at hsub
      rw [(hφ_deriv s hs').deriv]
      exact mul_nonneg (by linarith [(abs_le.mp hsub).1]) (Real.exp_pos _).le)
    ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  simpa [φ] using hmono
private lemma nonneg_Icc_of_paramFlow_one_zero {y : ℝ → ℝ} {T : ℝ} (hy0 : 0 < y 0)
    (hcont : ContinuousOn y (Set.Icc 0 T)) (hd : ∀ s ∈ Set.Ioo 0 T,
      HasDerivAt y (paramFlow 1 0 (y s)) s) : ∀ t ∈ Set.Icc 0 T, 0 ≤ y t := fun t ht ↦ by
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {s ∈ Set.Icc 0 t | y s ≤ 0}; have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let s₀ := sInf S
  have hs₀ : s₀ ∈ S := ((hcont.mono (Set.Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic).csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hlt.le⟩ hS_bdd
  have hs₀_pos : 0 < s₀ :=
    lt_of_le_of_ne hs₀.1.1 fun hEq ↦ (by have : y 0 ≤ 0 := hEq ▸ hs₀.2; linarith)
  have hpos : ∀ s ∈ Set.Ico 0 s₀, 0 < y s := fun s hs ↦ by
    by_contra hle; push Not at hle
    linarith [csInf_le hS_bdd (show s ∈ S from ⟨⟨hs.1, hs.2.le.trans hs₀.1.2⟩, hle⟩), hs.2]
  have : (𝓝[Set.Ico 0 s₀] s₀).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hs₀_pos]; infer_instance
  have hge_s₀ : 0 ≤ y s₀ := ge_of_tendsto ((hcont s₀ ⟨hs₀.1.1, hs₀.1.2.trans ht.2⟩).mono_left
    (nhdsWithin_mono s₀ fun _ (hs : _ ∈ Set.Ico 0 s₀) ↦ ⟨hs.1, hs.2.le.trans (hs₀.1.2.trans ht.2)⟩))
    (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Set.Ico 0 s₀) ↦ (hpos s hs).le)
  have hexp := exp_eight_mono_Icc hs₀_pos (hcont.mono (Set.Icc_subset_Icc_right (hs₀.1.2.trans
    ht.2))) (fun s hs ↦ hd s ⟨hs.1, hs.2.trans_le (hs₀.1.2.trans ht.2)⟩)
    (fun s hs ↦ (hpos s ⟨hs.1.le, hs.2⟩).le)
  rw [le_antisymm hs₀.2 hge_s₀, zero_mul] at hexp; linarith

/-- **Counterexample to unguarded Theorem 2 safe-ball UUB at `Λ = 1`** (`autosam.tex:381-383`):
with `R_i(t) = I₂` and `Λ_i = 1`, `hsmall` holds (`0 < (1/4)²`) yet the solution from
`(0, 1/8) ∈ safeBall 0 (√2 - 1/4)` satisfies `‖p(t) - p*‖ ≥ (1/8) exp (-8 t) > 0` for `t ≥ 0`. -/
theorem not_safeBall_uub_of_noisyGradControl_at_one :
    let pStar := sqConfig.fermatWeberPoint sqConfig_subgradientCondition
    ¬ ∀ {ε m μ : ℝ}, 0 < ε → ε < sqConfig.minEqDist pStar → 0 < m →
      μ ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ q ∈ sqConfig.safeBall pStar ε, m ≤ (sqConfig.hessianMatrix_isHermitian q).minEigenvalue) →
      ∀ {R : Fin 4 → ℝ → Matrix (Fin 2) (Fin 2) ℝ},
        (∀ i t, (R i t)ᵀ * R i t = 1) →
        ∀ {Λᵢ : Fin 4 → ℝ}, (∀ i t,
          2 * Λᵢ i ≤ (isHermitian_add_transpose (R i t)).minEigenvalue) →
          0 < Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ Λᵢ →
          (2 * (1 - Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ Λᵢ) * sqConfig.cost pStar /
            (m * Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ Λᵢ) <
            (sqConfig.safeRadius pStar ε) ^ 2) →
          ∀ {p : ℝ → EuclideanSpace ℝ (Fin 2)}, (∀ t ≥ 0,
            HasDerivAt p (sqConfig.noisyGradControl (fun i ↦ R i t) (p t)) t) →
            p 0 ∈ sqConfig.safeBall pStar ε →
            (∀ t ≥ 0, ∀ i, p t ≠ sqConfig.pos i) →
            let Λ := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ Λᵢ
            ∃ T ≥ 0, ∀ t ≥ T, ‖p t - pStar‖ ≤
              Real.sqrt (2 * (1 - Λ) * sqConfig.cost pStar / ((1 - μ) * m * Λ)) := by
  intro pStar hall; have hpStar : pStar = 0 := sqConfig_fermatWeberPoint_eq_zero
  have hF_neg : paramFlow 1 0 (1 / 8) < 0 := by
    dsimp only [paramFlow]
    have h1 := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + (1 - 1 / 8) ^ 2)
    have h2 := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + (1 + 1 / 8) ^ 2)
    have hlt : (0 + (1 - (1 / 8 : ℝ)) * 1) / Real.sqrt (1 + (1 - 1 / 8) ^ 2) <
        -((0 - (1 + (1 / 8 : ℝ)) * 1) / Real.sqrt (1 + (1 + 1 / 8) ^ 2)) := by
      rw [zero_add, mul_one, zero_sub, mul_one, neg_div, neg_neg, div_lt_div_iff₀ h1 h2,
        ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; norm_num
    linarith
  obtain ⟨yExt, hy0, hy_K, hyExt_deriv, hp_deriv_rot⟩ := exists_yAxis_traj (c := 1) (s := 0)
    (y₀ := 1 / 8) (by norm_num) isCompact_Icc (by norm_num : (1 / 8 : ℝ) ∈ Set.Icc 0 (1 / 8))
    fun T _ y hy t ht ↦ ⟨nonneg_Icc_of_paramFlow_one_zero (by linarith [hy.apply_zero])
      hy.continuousOn (fun s hs ↦ (hy.hasDerivWithinAt ⟨hs.1.le, hs.2.le⟩).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)) t ht, trap_upper_Icc_of_deriv le_rfl hF_neg hy.apply_zero
      hy.continuousOn (fun s hs ↦ hy.hasDerivWithinAt_Ici hs) t ht⟩
  have hp_deriv : ∀ t ≥ 0, HasDerivAt (fun u ↦ yPt (yExt u))
      (sqConfig.noisyGradControl (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (yPt (yExt t))) t := by
    have h1 : paramRot 1 0 = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      funext i; fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [paramRot]
    intro t ht; simpa [h1] using hp_deriv_rot t ht
  have hΛ_inf : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun _ : Fin 4 ↦ (1 : ℝ)) = 1 :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  obtain ⟨T, _, hBT⟩ := hall (ε := Real.sqrt 2 - 1 / 4) (m := 1 / 5) (μ := 1 / 4) eps_mem_Ioo.1
    (by rw [hpStar]; exact eps_mem_Ioo.2) (by norm_num) ⟨by norm_num, by norm_num⟩
    (by rw [hpStar]; exact sqConfig_hessianMatrix_minEigenvalue_ge) (R := fun _ _ ↦ 1)
    (fun _ _ ↦ by simp) (Λᵢ := fun _ ↦ 1) (fun _ _ ↦
      (two_mul_le_minEigenvalue_add_transpose_iff 1 1).mpr fun x ↦ by simp)
    (by rw [hΛ_inf]; norm_num) (by rw [hΛ_inf, hpStar, sqConfig_safeRadius]; norm_num) hp_deriv
    (by rw [hpStar, BeaconConfig.safeBall_def, Metric.mem_ball, dist_zero_right,
      sqConfig_safeRadius, norm_yPt, hy0]; norm_num) fun _ _ i h ↦ by
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
        fin_cases i <;> simp [sqPos] at h0
  let t := max T 0; have hle_t := hBT t (le_max_left T 0); rw [hpStar, sub_zero, hΛ_inf, show
    Real.sqrt (2 * (1 - 1) * sqConfig.cost 0 / ((1 - 1 / 4) * (1 / 5) * 1)) = 0 by simp] at hle_t
  have hy_ge : 1 / 8 ≤ yExt t * Real.exp (8 * t) := by
    rcases (le_max_right T 0).eq_or_lt with h0 | ht_pos
    · rw [show t = 0 from h0.symm, hy0]; norm_num
    · simpa [hy0] using exp_eight_mono_Icc ht_pos (fun s hs ↦
        (hyExt_deriv s hs.1).continuousAt.continuousWithinAt) (fun s hs ↦ hyExt_deriv s hs.1.le)
        (fun s hs ↦ (hy_K s hs.1.le).1)
  have hy_pos : 0 < yExt t := by have hm := mul_lt_mul_of_pos_right ((by norm_num :
    (0 : ℝ) < 1 / 8).trans_le hy_ge) (Real.exp_pos (-(8 * t))); rwa [zero_mul, mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
  rw [norm_yPt, abs_of_pos hy_pos] at hle_t; linarith
end Papers.arxiv_2410_18470
