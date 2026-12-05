module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.FixedPoints

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2402_07114.ScalarDecay
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Asymptotic Balance Inequalities and Repaired Fixed-Point Bounds

Formalization of the EMA limit convergence, asymptotic balance inequalities (`eq:87-oct6`,
`eq:99-oct14`), and repaired Bullets 1–2 of `thm-fixed-pt` in Section 4.2 and Appendix H
(`pf-thm-fixed-pt`) of Rudrajit Das, Naman Agarwal, Sujay Sanghavi, and Inderjit S. Dhillon,
*Towards Quantifying the Preconditioning Effect of Adam* (`arXiv:2402.07114v1`, 2024).

## Main declarations

- `Papers.«arxiv-2402.07114».tendsto_ema_of_tendsto`: EMA convergence lemma.
- `Papers.«arxiv-2402.07114».adamNoMomIter_limit_balance_ineq`: asymptotic balance inequalities
  `eq:87-oct6` and `eq:99-oct14`.
- `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet1_repaired`: sharp repaired Bullet 1 with
  support-cardinality factor `#{i | gBarLim i ≠ 0}` under coordinatewise limit existence.
- `Papers.«arxiv-2402.07114».thm_fixed_pt_bullet2_of_limit`: repaired Bullet 2 under
  coordinatewise gradient-magnitude convergence.

## Source correspondence

- `sec-fixed-pt`, `pf-thm-fixed-pt` (`main-adam.tex`, lines 430–442, 1309–1388):
  `tendsto_ema_of_tendsto`, `adamNoMomIter_limit_balance_ineq`, `thm_fixed_pt_bullet1_repaired`,
  `thm_fixed_pt_bullet2_of_limit`.

-/

public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### EMA limit, asymptotic balance inequalities (`eq:87-oct6`, `eq:99-oct14`), and Bullets 1–2 -/

section AsymptoticBalance

/-- **EMA limit lemma**: for `β ∈ [0, 1)`, if `a_k → L`, then
`∑_{l=0}^k β^{k-l} a_l → L / (1 - β)`. -/
theorem tendsto_ema_of_tendsto {β L : ℝ} (hβ : β ∈ Set.Ico 0 1) {a : ℕ → ℝ}
    (ha : Filter.Tendsto a Filter.atTop (nhds L)) :
    Filter.Tendsto (fun k ↦ ∑ l ∈ Finset.range (k + 1), β ^ (k - l) * a l)
      Filter.atTop (nhds (L / (1 - β))) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hc_lim : Filter.Tendsto (fun l ↦ a l - L) Filter.atTop (nhds 0) := by
    simpa using ha.sub (tendsto_const_nhds (x := L))
  have hrem_lim : Filter.Tendsto
      (fun k ↦ ∑ l ∈ Finset.range (k + 1), β ^ (k - l) * (a l - L))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hc_lim ((1 - β) * ε / 2) (by positivity)
    set C0 : ℝ := ∑ l ∈ Finset.range N0, |a l - L|
    have hpow0 : Filter.Tendsto (fun k ↦ β ^ (k - N0) * C0) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun k : ℕ ↦ k - N0) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + N0, fun n hn ↦ by omega⟩
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1 hβ.2).comp hsub).mul_const C0
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hpow0 (ε / 2) (by positivity)
    refine ⟨max N0 N1, fun k hk ↦ ?_⟩
    have hk0 : N0 ≤ k := le_trans (le_max_left _ _) hk
    have hk1 : N1 ≤ k := le_trans (le_max_right _ _) hk
    rw [Real.dist_eq, sub_zero,
      ← Finset.sum_range_add_sum_Ico (fun l ↦ β ^ (k - l) * (a l - L)) (by omega : N0 ≤ k + 1)]
    have hhead : |∑ l ∈ Finset.range N0, β ^ (k - l) * (a l - L)| ≤ β ^ (k - N0) * C0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun l hl ↦ by
        have hlN : l < N0 := Finset.mem_range.mp hl
        rw [abs_mul, abs_of_nonneg (pow_nonneg hβ.1 _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hβ.1 hβ.2.le (by omega))
          (abs_nonneg _)).trans_eq (Finset.mul_sum _ _ _).symm
    have hgeom : ∑ l ∈ Finset.Ico N0 (k + 1), β ^ (k - l) ≤ 1 / (1 - β) :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
        (fun l hl1 hl2 ↦ pow_nonneg hβ.1 _)).trans (geom_sum_pow_le_inv_one_sub hβ.1 hβ.2 k)
    have htail : |∑ l ∈ Finset.Ico N0 (k + 1), β ^ (k - l) * (a l - L)| ≤ ε / 2 := by
      have h1 : |∑ l ∈ Finset.Ico N0 (k + 1), β ^ (k - l) * (a l - L)| ≤
          ((1 - β) * ε / 2) * ∑ l ∈ Finset.Ico N0 (k + 1), β ^ (k - l) := by
        calc
          |∑ l ∈ Finset.Ico N0 (k + 1), β ^ (k - l) * (a l - L)|
            ≤ ∑ l ∈ Finset.Ico N0 (k + 1), |β ^ (k - l) * (a l - L)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l ∈ Finset.Ico N0 (k + 1), β ^ (k - l) * ((1 - β) * ε / 2) := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              rw [abs_mul, abs_of_nonneg (pow_nonneg hβ.1 _)]
              have hd := hN0 l (Finset.mem_Ico.mp hl).1
              rw [Real.dist_eq, sub_zero] at hd
              exact mul_le_mul_of_nonneg_left hd.le (pow_nonneg hβ.1 _)
          _ = ((1 - β) * ε / 2) * ∑ l ∈ Finset.Ico N0 (k + 1), β ^ (k - l) := by
              rw [← Finset.sum_mul, mul_comm]
      calc _ ≤ ((1 - β) * ε / 2) * (1 / (1 - β)) :=
              h1.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
        _ = ε / 2 := by field_simp [h1β.ne']
    have hhead_lt : β ^ (k - N0) * C0 < ε / 2 := by
      have hN1_k := hN1 k hk1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hβ.1 _)
        (Finset.sum_nonneg fun l _ ↦ abs_nonneg _))] at hN1_k
      exact hN1_k
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hgeom_lim : Filter.Tendsto (fun k ↦ (∑ l ∈ Finset.range (k + 1), β ^ (k - l)) * L)
      Filter.atTop (nhds (L / (1 - β))) := by
    have hrefl : ∀ k : ℕ, ∑ l ∈ Finset.range (k + 1), β ^ (k - l) =
        (1 - β ^ (k + 1)) / (1 - β) := fun k ↦ by
      have hr : ∑ l ∈ Finset.range (k + 1), β ^ (k - l) = ∑ j ∈ Finset.range (k + 1), β ^ j := by
        simpa using Finset.sum_range_reflect (fun l ↦ β ^ l) (k + 1)
      rw [hr, geom_sum_eq hβ.2.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    simp_rw [hrefl]
    have hpow : Filter.Tendsto (fun k ↦ β ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1 hβ.2).comp (Filter.tendsto_add_atTop_nat 1)
    have ht : Filter.Tendsto (fun k ↦ (1 - β ^ (k + 1)) / (1 - β) * L) Filter.atTop
        (nhds ((1 - (0 : ℝ)) / (1 - β) * L)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (1 - β)).mul_const L
    rwa [sub_zero, one_div, inv_mul_eq_div] at ht
  have hsum_eq : ∀ k : ℕ, ∑ l ∈ Finset.range (k + 1), β ^ (k - l) * a l =
      (∑ l ∈ Finset.range (k + 1), β ^ (k - l) * (a l - L)) +
        (∑ l ∈ Finset.range (k + 1), β ^ (k - l)) * L := fun k ↦ by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l hl ↦ by ring
  simp_rw [hsum_eq]; simpa using hrem_lim.add hgeom_lim

private lemma continuous_sqrt_tendsto {f : ℕ → ℝ} {L : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds L)) :
    Filter.Tendsto (fun k ↦ Real.sqrt (f k)) Filter.atTop (nhds (Real.sqrt L)) :=
  Real.continuous_sqrt.continuousAt.tendsto.comp hf

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Asymptotic balance inequalities (`eq:87-oct6`, `eq:99-oct14`)**: under `Q.PosDef`,
`0 < α`, `β₂ ∈ [0, 1)`, `0 ≤ φ`, `δ_k → δ`, a fixed point `xBar`, and coordinatewise limits
`|g_k^(i)| → gBarLim i`, the limiting denominator squares
`D i := (gBarLim i)^2 / (1 - β₂) + max(|g_0^(i)|, φ)^2 δ^2` satisfy both `eq:87-oct6` and
`eq:99-oct14`. -/
theorem adamNoMomIter_limit_balance_ineq {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {xStar xBar : EuclideanSpace ℝ (Fin d)}
    {alpha beta2 phi δ : ℝ} {delta : ℕ → ℝ} {x0 : EuclideanSpace ℝ (Fin d)}
    {gBarLim : Fin d → ℝ}
    (halpha : 0 < alpha) (hbeta2 : beta2 ∈ Set.Ico 0 1) (hphi : 0 ≤ phi)
    (hdelta_lim : Filter.Tendsto delta Filter.atTop (nhds δ))
    (hfix : IsFixedPoint Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0) xBar)
    (hglim : ∀ i : Fin d, Filter.Tendsto
      (fun k ↦ |quadGrad Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k) i|)
      Filter.atTop (nhds (gBarLim i))) :
    let r : Fin d → ℝ := fun i ↦ max |quadGrad Q xStar x0 i| phi
    let D : Fin d → ℝ := fun i ↦ (gBarLim i) ^ 2 / (1 - beta2) + (r i) ^ 2 * δ ^ 2
    (eigMin hQ * alpha / 2) * ∑ i : Fin d, (gBarLim i) ^ 2 / D i ≤
        ∑ i : Fin d, (gBarLim i) ^ 2 / Real.sqrt (D i) ∧
      ∑ i : Fin d, (gBarLim i) ^ 2 / Real.sqrt (D i) ≤
        (eigMax hQ * alpha / 2) * ∑ i : Fin d, (gBarLim i) ^ 2 / D i := by
  intro r D; classical
  set x := adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0
  set u := adamNoMomStepVec Q xStar alpha beta2 phi delta x0
  set den := adamNoMomDenom Q xStar alpha beta2 phi delta x0
  have h1β : 0 < 1 - beta2 := sub_pos.mpr hbeta2.2
  have hD_nn : ∀ i : Fin d, 0 ≤ D i := fun i ↦
    add_nonneg (div_nonneg (sq_nonneg _) h1β.le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hgsq_lim : ∀ i : Fin d, Filter.Tendsto (fun k ↦ (quadGrad Q xStar (x k) i) ^ 2)
      Filter.atTop (nhds ((gBarLim i) ^ 2)) := fun i ↦ by
    simpa only [sq_abs] using (hglim i).pow 2
  have hden_sq_lim : ∀ i : Fin d,
      Filter.Tendsto (fun k ↦ (den k i) ^ 2) Filter.atTop (nhds (D i)) := fun i ↦ by
    have hv_lim : Filter.Tendsto
        (fun k ↦ adamPaperV (quadGrad Q xStar) alpha 0 beta2 phi delta x0 k i)
        Filter.atTop (nhds ((gBarLim i) ^ 2 / (1 - beta2))) :=
      Filter.Tendsto.congr (fun k ↦ by rw [adamPaperV_eq_sum])
        (tendsto_ema_of_tendsto hbeta2 (hgsq_lim i))
    have hdel_lim : Filter.Tendsto
        (fun k ↦ max ((quadGrad Q xStar x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2)
        Filter.atTop (nhds ((r i) ^ 2 * δ ^ 2)) := by
      rw [show (r i) ^ 2 = max ((quadGrad Q xStar x0 i) ^ 2) (phi ^ 2) from
        (max_sq_eq_of_nonneg (abs_nonneg _) hphi).trans (by rw [sq_abs])]
      exact (hdelta_lim.pow 2).const_mul _
    refine Filter.Tendsto.congr (fun k ↦ ?_) (hv_lim.add hdel_lim)
    dsimp [den]; rw [adamNoMomDenom_def, Real.sq_sqrt (add_nonneg
      (adamPaperV_nonneg _ _ _ _ _ _ _ hbeta2.1 _ _)
      (mul_nonneg (le_max_of_le_left (sq_nonneg _)) (sq_nonneg _)))]
  have hden_lim : ∀ i : Fin d,
      Filter.Tendsto (fun k ↦ den k i) Filter.atTop (nhds (Real.sqrt (D i))) := fun i ↦
    Filter.Tendsto.congr
      (fun k ↦ Real.sqrt_sq (adamNoMomDenom_nonneg Q xStar alpha beta2 phi delta x0 k i))
      (continuous_sqrt_tendsto (hden_sq_lim i))
  have hg_of_D0 : ∀ i : Fin d, D i = 0 → gBarLim i = 0 := fun i hDi ↦ by
    have hsq0 : (gBarLim i) ^ 2 / (1 - beta2) ≤ 0 := by
      have : 0 ≤ (r i) ^ 2 * δ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      dsimp [D] at hDi; linarith
    exact sq_eq_zero_iff.mp (le_antisymm
      (by simpa [h1β.ne'] using (mul_le_mul_of_nonneg_right hsq0 h1β.le)) (sq_nonneg _))
  have hlhs_sum : Filter.Tendsto (fun k ↦ ∑ i : Fin d, (u k i) ^ 2 * den k i)
      Filter.atTop (nhds (∑ i : Fin d, (gBarLim i) ^ 2 / Real.sqrt (D i))) := by
    refine tendsto_sum_atTop Finset.univ fun i _ ↦ ?_
    by_cases hDi : D i = 0
    · have hg0 := hg_of_D0 i hDi
      rw [hDi, Real.sqrt_zero, div_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg0 ▸ hglim i)
        (fun k ↦ mul_nonneg (sq_nonneg _) (adamNoMomDenom_nonneg _ _ _ _ _ _ _ k i))
        (fun k ↦ ?_)
      have hrew : (u k i) ^ 2 * den k i = quadGrad Q xStar (x k) i * u k i := by
        dsimp only [u, den]
        rw [adamNoMomStepVec_apply]
        by_cases hd0 : adamNoMomDenom Q xStar alpha beta2 phi delta x0 k i = 0
        · simp [hd0]
        · dsimp only [x]; field_simp [hd0]
      rw [hrew]
      calc quadGrad Q xStar (x k) i * u k i
          ≤ |quadGrad Q xStar (x k) i * u k i| := le_abs_self _
        _ = |quadGrad Q xStar (x k) i| * |u k i| := abs_mul _ _
        _ ≤ |quadGrad Q xStar (x k) i| * 1 :=
            mul_le_mul_of_nonneg_left (abs_adamNoMomStepVec_le_one hbeta2.1 k i) (abs_nonneg _)
        _ = |quadGrad Q xStar (x k) i| := mul_one _
    · have hsqrt_ne : Real.sqrt (D i) ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (hD_nn i) (Ne.symm hDi))).ne'
      exact Filter.Tendsto.congr
        (fun k ↦ by
          by_cases hd : den k i = 0
          · simp [hd]
          · change (quadGrad Q xStar (x k) i) ^ 2 / den k i = (u k i) ^ 2 * den k i
            dsimp only [u, den, x] at hd ⊢
            rw [adamNoMomStepVec_apply]
            field_simp [hd])
        ((hgsq_lim i).div (hden_lim i) hsqrt_ne)
  set T : Finset (Fin d) := Finset.univ.filter fun i ↦ D i ≠ 0
  have hT_lim : Filter.Tendsto (fun k ↦ ∑ i ∈ T, (u k i) ^ 2) Filter.atTop
      (nhds (∑ i : Fin d, (gBarLim i) ^ 2 / D i)) := by
    have hT_sum_eq : ∑ i ∈ T, (gBarLim i) ^ 2 / D i = ∑ i : Fin d, (gBarLim i) ^ 2 / D i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ D i ≠ 0)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ D i ≠ 0), (gBarLim i) ^ 2 / D i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
      dsimp [T]; rw [hz, add_zero]
    rw [← hT_sum_eq]
    exact tendsto_sum_atTop T fun i hi ↦ Filter.Tendsto.congr
      (fun k ↦ by dsimp [u, den]; exact (div_pow _ _ 2).symm)
      ((hgsq_lim i).div (hden_sq_lim i) (Finset.mem_filter.mp hi).2)
  have hbal_lim : Filter.Tendsto
      (fun k ↦ ∑ i : Fin d, (u k i) ^ 2 * den k i - (alpha / 2) * ⟪u k, Q.toEuclideanLin (u k)⟫)
      Filter.atTop (nhds 0) := by
    rw [isFixedPoint_iff] at hfix
    have hdiff : Filter.Tendsto (fun k ↦ (1 / alpha) *
        (quadObj Q xStar (x k) - quadObj Q xStar (x (k + 1)))) Filter.atTop (nhds 0) := by
      simpa [sub_self] using (hfix.sub ((Filter.tendsto_add_atTop_iff_nat 1).mpr hfix)).const_mul
        (1 / alpha)
    refine Filter.Tendsto.congr (fun k ↦ ?_) hdiff
    have hid := quadObj_adamNoMomIter_sub_succ_eq_normalized hQ.isHermitian
      xStar alpha beta2 phi delta x0 k
    dsimp only at hid; change quadObj Q xStar (x k) - quadObj Q xStar (x (k + 1)) = _ at hid
    rw [hid]; dsimp only [u, den]; field_simp [halpha.ne']
  have h87 : (eigMin hQ * alpha / 2) * ∑ i : Fin d, (gBarLim i) ^ 2 / D i ≤
      ∑ i : Fin d, (gBarLim i) ^ 2 / Real.sqrt (D i) := by
    refine le_of_tendsto_of_tendsto (hT_lim.const_mul _)
      (by simpa only [sub_zero] using hlhs_sum.sub hbal_lim)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hnorm_u : ∑ i ∈ T, (u k i) ^ 2 ≤ ‖u k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi1 hi2 ↦ sq_nonneg _)).trans_eq (Finset.sum_congr rfl fun i hi ↦ by
        rw [Real.norm_eq_abs, sq_abs])
    have heigMin_nn : 0 ≤ eigMin hQ := (eigMin_pos hQ).le
    have hray := eigMin_mul_norm_sq_le_inner_toEuclideanLin hQ (u k)
    have hmul : (eigMin hQ * alpha / 2) * ∑ i ∈ T, (u k i) ^ 2 ≤
        (alpha / 2) * ⟪u k, Q.toEuclideanLin (u k)⟫ := by
      calc _ ≤ (eigMin hQ * alpha / 2) * ‖u k‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hnorm_u (by positivity)
        _ = (alpha / 2) * (eigMin hQ * ‖u k‖ ^ 2) := by ring
        _ ≤ (alpha / 2) * ⟪u k, Q.toEuclideanLin (u k)⟫ :=
            mul_le_mul_of_nonneg_left hray (by positivity)
    linarith
  let uS : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ if D i = 0 then u k i else 0
  let uT : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ if D i = 0 then 0 else u k i
  have hQ_uS_lim :
      Filter.Tendsto (fun k ↦ ⟪uS k, Q.toEuclideanLin (u k)⟫) Filter.atTop (nhds 0) := by
    have hprod : ∀ i : Fin d,
        Filter.Tendsto (fun k ↦ uS k i * (Q.toEuclideanLin (u k)) i) Filter.atTop (nhds 0) := by
      intro i
      by_cases hDi : D i = 0
      · have hg_zero : Filter.Tendsto (fun k ↦ quadGrad Q xStar (x k) i) Filter.atTop (nhds 0) :=
          (tendsto_zero_iff_abs_tendsto_zero _).mpr (hg_of_D0 i hDi ▸ hglim i)
        have hq_lim :
            Filter.Tendsto (fun k ↦ (Q.toEuclideanLin (u k)) i) Filter.atTop (nhds 0) := by
          have hdz : Filter.Tendsto (fun k ↦ -(quadGrad Q xStar (x (k + 1)) i -
              quadGrad Q xStar (x k) i) / alpha) Filter.atTop (nhds 0) := by
            have hsub := ((Filter.tendsto_add_atTop_iff_nat 1).mpr hg_zero).sub hg_zero
            simpa using hsub.neg.div_const alpha
          refine Filter.Tendsto.congr (fun k ↦ ?_) hdz
          have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
            (quadGrad_adamNoMomIter_succ_sub Q xStar alpha beta2 phi delta x0 k)
          change quadGrad Q xStar (x (k + 1)) i - quadGrad Q xStar (x k) i =
            -(alpha * (Q.toEuclideanLin (u k)) i) at hi
          rw [hi]; field_simp [halpha.ne']
        have hq_abs := (tendsto_zero_iff_abs_tendsto_zero _).mp hq_lim
        refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq_abs
            (fun k ↦ abs_nonneg _) fun k ↦ ?_)
        have huS_le : |uS k i| ≤ 1 := by
          dsimp [uS]; simp only [hDi, ↓reduceIte]; exact abs_adamNoMomStepVec_le_one hbeta2.1 k i
        change |uS k i * (Q.toEuclideanLin (u k)) i| ≤ |(Q.toEuclideanLin (u k)) i|
        rw [abs_mul]; calc _ ≤ 1 * |(Q.toEuclideanLin (u k)) i| :=
            mul_le_mul_of_nonneg_right huS_le (abs_nonneg _)
          _ = _ := one_mul _
      · have hz : ∀ k, uS k i * (Q.toEuclideanLin (u k)) i = 0 := fun k ↦ by
          dsimp [uS]; simp only [hDi, ↓reduceIte, zero_mul]
        simp_rw [hz]; exact tendsto_const_nhds
    refine Filter.Tendsto.congr (fun k ↦ ?_) (by
      simpa using tendsto_sum_atTop Finset.univ fun i _ ↦ hprod i)
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl
  have h99 : ∑ i : Fin d, (gBarLim i) ^ 2 / Real.sqrt (D i) ≤
      (eigMax hQ * alpha / 2) * ∑ i : Fin d, (gBarLim i) ^ 2 / D i := by
    refine le_of_tendsto_of_tendsto (by simpa only [sub_zero] using hlhs_sum.sub hbal_lim)
      (by
        simpa only [mul_zero, zero_add] using
          (hQ_uS_lim.const_mul alpha).add (hT_lim.const_mul (eigMax hQ * alpha / 2)))
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hu_split : u k = uS k + uT k := by
      apply WithLp.ofLp_injective 2; ext i; rw [PiLp.add_apply]; dsimp [uS, uT]; split_ifs <;> ring
    have hsym : ⟪uT k, Q.toEuclideanLin (uS k)⟫ = ⟪uS k, Q.toEuclideanLin (uT k)⟫ :=
      (real_inner_comm _ _).trans
        ((isSymmetric_toEuclideanLin_iff.mpr hQ.isHermitian) (uS k) (uT k))
    have hquad_split : ⟪u k, Q.toEuclideanLin (u k)⟫ =
        2 * ⟪uS k, Q.toEuclideanLin (u k)⟫ - ⟪uS k, Q.toEuclideanLin (uS k)⟫ +
          ⟪uT k, Q.toEuclideanLin (uT k)⟫ := by
      have h1 : ⟪u k, Q.toEuclideanLin (u k)⟫ = ⟪uS k, Q.toEuclideanLin (uS k)⟫ +
          2 * ⟪uS k, Q.toEuclideanLin (uT k)⟫ + ⟪uT k, Q.toEuclideanLin (uT k)⟫ := by
        rw [hu_split, map_add, inner_add_left, inner_add_right, inner_add_right, hsym]; ring
      have h2 : ⟪uS k, Q.toEuclideanLin (u k)⟫ =
          ⟪uS k, Q.toEuclideanLin (uS k)⟫ + ⟪uS k, Q.toEuclideanLin (uT k)⟫ := by
        rw [hu_split, map_add, inner_add_right]
      linarith
    have hpsd : 0 ≤ ⟪uS k, Q.toEuclideanLin (uS k)⟫ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply] using
        hQ.posSemidef.dotProduct_mulVec_nonneg (uS k).ofLp
    have hnormT : ‖uT k‖ ^ 2 = ∑ i ∈ T, (u k i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i hi ↦ by
        dsimp [uT]; by_cases hDi : D i = 0 <;> simp [hDi, sq_abs]
    have hrayT := inner_toEuclideanLin_le_eigMax_mul_norm_sq hQ (uT k)
    rw [hnormT] at hrayT
    nlinarith [hquad_split, hpsd, hrayT, halpha]
  exact ⟨h87, h99⟩

private lemma exists_fixedPoint_of_abs_grad_tendsto {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {xStar xBar : EuclideanSpace ℝ (Fin d)}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {gBarLim : Fin d → ℝ}
    (hfix : IsFixedPoint Q xStar x xBar)
    (hglim : ∀ i : Fin d,
      Filter.Tendsto (fun k ↦ |quadGrad Q xStar (x k) i|) Filter.atTop (nhds (gBarLim i))) :
    (xBar ≠ xStar ↔ gBarLim ≠ 0) ∧
      ∃ xBar' : EuclideanSpace ℝ (Fin d),
        IsFixedPoint Q xStar x xBar' ∧
        quadObj Q xStar xBar' = quadObj Q xStar xBar ∧
        (∀ i : Fin d, |quadGrad Q xStar xBar' i| = gBarLim i) ∧
        (xBar ≠ xStar → xBar' ≠ xStar ∧ quadGrad Q xStar xBar' ≠ 0) := by
  classical
  have hg_nn : ∀ i : Fin d, 0 ≤ gBarLim i := fun i ↦
    ge_of_tendsto (hglim i) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  let sgn : ℕ → (Fin d → Bool) := fun k i ↦ decide (0 ≤ quadGrad Q xStar (x k) i)
  have hinf : ∃ σ : Fin d → Bool, ∀ N : ℕ, ∃ k ≥ N, sgn k = σ := by
    by_contra hno; push Not at hno; choose Nfn hNfn using hno
    exact hNfn (sgn (Finset.univ.sup Nfn)) (Finset.univ.sup Nfn)
      (Finset.le_sup (Finset.mem_univ _)) rfl
  obtain ⟨σ, hσ⟩ := hinf
  let step : ℕ → ℕ := fun N ↦ Classical.choose (hσ N)
  have hstep_ge : ∀ N, N ≤ step N := fun N ↦ (Classical.choose_spec (hσ N)).1
  have hstep_sgn : ∀ N, sgn (step N) = σ := fun N ↦ (Classical.choose_spec (hσ N)).2
  let φ : ℕ → ℕ := fun m ↦ Nat.rec (step 0) (fun _ prev ↦ step (prev + 1)) m
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (hstep_ge (φ m + 1))
  have hφ_sgn : ∀ m, sgn (φ m) = σ := fun m ↦ by cases m <;> exact hstep_sgn _
  let gInf : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ if σ i then gBarLim i else -(gBarLim i)
  let xBar' : EuclideanSpace ℝ (Fin d) := xStar + Q⁻¹.toEuclideanLin gInf
  have hQunit : IsUnit Q.det := (Q.isUnit_iff_isUnit_det).mp hQ.isUnit
  have hgrad_xBar' : quadGrad Q xStar xBar' = gInf := by
    rw [quadGrad_def, add_sub_cancel_left, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.mul_nonsing_inv Q hQunit, toLpLin_one, LinearMap.id_apply]
  have habs_xBar' : ∀ i : Fin d, |quadGrad Q xStar xBar' i| = gBarLim i := fun i ↦ by
    rw [hgrad_xBar']
    change |if σ i then gBarLim i else -(gBarLim i)| = gBarLim i
    cases σ i <;> simp [abs_of_nonneg (hg_nn i)]
  have hg_sub_pi : Filter.Tendsto (fun m ↦ (quadGrad Q xStar (x (φ m))).ofLp)
      Filter.atTop (nhds gInf.ofLp) :=
    tendsto_pi_nhds.mpr fun i ↦ by
      have hmag : Filter.Tendsto (fun m ↦ |quadGrad Q xStar (x (φ m)) i|)
          Filter.atTop (nhds (gBarLim i)) := (hglim i).comp hφ_strict.tendsto_atTop
      have heq : (fun m ↦ quadGrad Q xStar (x (φ m)) i) = fun m ↦
          if σ i then |quadGrad Q xStar (x (φ m)) i| else -|quadGrad Q xStar (x (φ m)) i| :=
        funext fun m ↦ by
          have hm := congr_fun (hφ_sgn m) i; dsimp only [sgn] at hm
          by_cases hnn : 0 ≤ quadGrad Q xStar (x (φ m)) i
          · simp [hnn] at hm; simp [← hm, abs_of_nonneg hnn]
          · simp [hnn] at hm; simp [← hm, abs_of_neg (lt_of_not_ge hnn)]
      change Filter.Tendsto (fun m ↦ quadGrad Q xStar (x (φ m)) i) Filter.atTop
        (nhds (if σ i then gBarLim i else -(gBarLim i)))
      rw [heq]; cases σ i
      · exact hmag.neg
      · exact hmag
  have hg_sub : Filter.Tendsto (fun m ↦ quadGrad Q xStar (x (φ m))) Filter.atTop (nhds gInf) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.tendsto.comp hg_sub_pi
  have hu_eq : ∀ u : EuclideanSpace ℝ (Fin d),
      xStar + (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q⁻¹) (quadGrad Q xStar u) = u := fun u ↦ by
    rw [toEuclideanCLM_apply, quadGrad_def, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.nonsing_inv_mul Q hQunit, toLpLin_one, LinearMap.id_apply, add_sub_cancel]
  have hclm_cont : Continuous (fun g : EuclideanSpace ℝ (Fin d) ↦
      xStar + (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q⁻¹) g) :=
    continuous_const.add (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q⁻¹).continuous
  have hx_sub : Filter.Tendsto (fun m ↦ x (φ m)) Filter.atTop (nhds xBar') := by
    have hc : Filter.Tendsto (fun m ↦ xStar + (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q⁻¹)
        (quadGrad Q xStar (x (φ m)))) Filter.atTop
        (nhds (xStar + (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q⁻¹) gInf)) :=
      hclm_cont.continuousAt.tendsto.comp hg_sub
    have hxBar'_eq : xStar + (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q⁻¹) gInf = xBar' := by
      rw [toEuclideanCLM_apply]
    rw [hxBar'_eq] at hc; exact hc.congr fun m ↦ hu_eq (x (φ m))
  have hobj_sub : Filter.Tendsto (fun m ↦ quadObj Q xStar (x (φ m)))
      Filter.atTop (nhds (quadObj Q xStar xBar')) :=
    (continuous_quadObj Q xStar).continuousAt.tendsto.comp hx_sub
  have hobj_eq : quadObj Q xStar xBar' = quadObj Q xStar xBar :=
    tendsto_nhds_unique hobj_sub (hfix.comp hφ_strict.tendsto_atTop)
  have hfix' : IsFixedPoint Q xStar x xBar' := by rwa [isFixedPoint_iff, hobj_eq]
  have hzero_iff : xBar = xStar ↔ gBarLim = 0 := by
    rw [← quadObj_eq_zero_iff hQ, ← hobj_eq, quadObj_eq_zero_iff hQ, ← quadGrad_eq_zero_iff hQ]
    refine ⟨fun hg0 ↦ funext fun i ↦ by rw [← habs_xBar' i, hg0]; simp, fun hlim0 ↦ ?_⟩
    apply WithLp.ofLp_injective 2; ext i; exact abs_eq_zero.mp (by rw [habs_xBar' i, hlim0]; rfl)
  refine ⟨not_congr hzero_iff, xBar', hfix', hobj_eq, habs_xBar', fun hne ↦ ?_⟩
  have hne' : xBar' ≠ xStar := fun h0 ↦ hne ((quadObj_eq_zero_iff hQ _ _).mp
    (hobj_eq ▸ (quadObj_eq_zero_iff hQ _ _).mpr h0))
  exact ⟨hne', fun hg0 ↦ hne' ((quadGrad_eq_zero_iff hQ _ _).mp hg0)⟩

/-- **Repaired Bullet 1 of `thm-fixed-pt`**: when `δ_k → 0` and coordinatewise limits
`|g_k^(i)| → gBarLim i` exist along a trajectory admitting a non-trivial fixed point `xBar ≠ xStar`,
there exists a fixed point `xBar' ≠ xStar` with gradient `ḡ' = Q(xBar' - xStar) ≠ 0` satisfying
`|ḡ'^(i)| = gBarLim i` and `∑ i, |ḡ'^(i)| ≥ α λ_min(Q) #{i | ḡ'^(i) ≠ 0} √(1 - β₂) / 2`
(giving `α d √(1 - β₂) / 2` when `λ_min(Q) = 1` and all coordinates are nonzero). -/
theorem thm_fixed_pt_bullet1_repaired {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {xStar xBar : EuclideanSpace ℝ (Fin d)}
    {alpha beta2 phi : ℝ} {delta : ℕ → ℝ} {x0 : EuclideanSpace ℝ (Fin d)}
    {gBarLim : Fin d → ℝ}
    (halpha : 0 < alpha) (hbeta2 : beta2 ∈ Set.Ico 0 1) (hphi : 0 ≤ phi)
    (hdelta_lim : Filter.Tendsto delta Filter.atTop (nhds 0))
    (hfix : IsFixedPoint Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0) xBar)
    (hne : xBar ≠ xStar)
    (hglim : ∀ i : Fin d, Filter.Tendsto
      (fun k ↦ |quadGrad Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k) i|)
      Filter.atTop (nhds (gBarLim i))) :
    let x := adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0
    let supp := Finset.univ.filter fun i ↦ gBarLim i ≠ 0
    gBarLim ≠ 0 ∧ 1 ≤ supp.card ∧
      alpha * eigMin hQ * ((supp.card : ℝ) * Real.sqrt (1 - beta2)) / 2 ≤ ∑ i : Fin d, gBarLim i ∧
      alpha * eigMin hQ * Real.sqrt (1 - beta2) / 2 ≤ ∑ i : Fin d, gBarLim i ∧
      (eigMin hQ = 1 → (∀ i : Fin d, gBarLim i ≠ 0) →
        alpha * (d : ℝ) * Real.sqrt (1 - beta2) / 2 ≤ ∑ i : Fin d, gBarLim i) ∧
      ∃ xBar' : EuclideanSpace ℝ (Fin d),
        xBar' ≠ xStar ∧ IsFixedPoint Q xStar x xBar' ∧ quadGrad Q xStar xBar' ≠ 0 ∧
        (∀ i : Fin d, |quadGrad Q xStar xBar' i| = gBarLim i) ∧
        alpha * eigMin hQ *
            (((Finset.univ.filter fun i ↦ quadGrad Q xStar xBar' i ≠ 0).card : ℝ) *
              Real.sqrt (1 - beta2)) / 2 ≤
          ∑ i : Fin d, |quadGrad Q xStar xBar' i| ∧
        (eigMin hQ = 1 → (∀ i : Fin d, quadGrad Q xStar xBar' i ≠ 0) →
          alpha * (d : ℝ) * Real.sqrt (1 - beta2) / 2 ≤
            ∑ i : Fin d, |quadGrad Q xStar xBar' i|) := by
  intro x supp
  obtain ⟨hne_iff, xBar', hfix', _, habs', hne_pair⟩ :=
    exists_fixedPoint_of_abs_grad_tendsto hQ hfix hglim
  have hg_ne : gBarLim ≠ 0 := hne_iff.mp hne
  obtain ⟨hxBar'_ne, hg'_ne⟩ := hne_pair hne
  have h1β : 0 < 1 - beta2 := sub_pos.mpr hbeta2.2
  have hs_pos : 0 < Real.sqrt (1 - beta2) := Real.sqrt_pos.mpr h1β
  have hg_nn : ∀ i : Fin d, 0 ≤ gBarLim i := fun i ↦
    ge_of_tendsto (hglim i) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hbal := (adamNoMomIter_limit_balance_ineq hQ halpha hbeta2 hphi hdelta_lim hfix hglim).1
  dsimp only at hbal
  have hlhs_eq : ∑ i : Fin d, (gBarLim i) ^ 2 / Real.sqrt ((gBarLim i) ^ 2 / (1 - beta2) +
        (max |quadGrad Q xStar x0 i| phi) ^ 2 * (0 : ℝ) ^ 2) =
      Real.sqrt (1 - beta2) * ∑ i : Fin d, gBarLim i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hgi : gBarLim i = 0
    · simp [hgi]
    · have hgp : 0 < gBarLim i := lt_of_le_of_ne (hg_nn i) (Ne.symm hgi)
      rw [sq (0 : ℝ), mul_zero, mul_zero, add_zero, Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq hgp.le]
      field_simp [hgp.ne', hs_pos.ne']
  have hrhs_eq : ∑ i : Fin d, (gBarLim i) ^ 2 / ((gBarLim i) ^ 2 / (1 - beta2) +
        (max |quadGrad Q xStar x0 i| phi) ^ 2 * (0 : ℝ) ^ 2) = (supp.card : ℝ) * (1 - beta2) := by
    have hterm : ∀ i : Fin d, (gBarLim i) ^ 2 / ((gBarLim i) ^ 2 / (1 - beta2) +
          (max |quadGrad Q xStar x0 i| phi) ^ 2 * (0 : ℝ) ^ 2) =
        if gBarLim i ≠ 0 then 1 - beta2 else 0 := fun i ↦ by
      by_cases hgi : gBarLim i = 0
      · simp [hgi]
      · simp only [ne_eq, hgi, not_false_eq_true, ↓reduceIte, sq (0 : ℝ), mul_zero, add_zero]
        field_simp [hgi, h1β.ne']
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [hlhs_eq, hrhs_eq] at hbal
  have hmain : alpha * eigMin hQ * ((supp.card : ℝ) * Real.sqrt (1 - beta2)) / 2 ≤
      ∑ i : Fin d, gBarLim i := (mul_le_mul_iff_right₀ hs_pos).mp <|
    calc Real.sqrt (1 - beta2) *
          (alpha * eigMin hQ * ((supp.card : ℝ) * Real.sqrt (1 - beta2)) / 2)
        = (eigMin hQ * alpha / 2) * ((supp.card : ℝ) *
            (Real.sqrt (1 - beta2) * Real.sqrt (1 - beta2))) := by ring
      _ = (eigMin hQ * alpha / 2) * ((supp.card : ℝ) * (1 - beta2)) := by
          rw [Real.mul_self_sqrt h1β.le]
      _ ≤ Real.sqrt (1 - beta2) * ∑ i : Fin d, gBarLim i := hbal
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hg_ne
  have hcard : 1 ≤ supp.card :=
    Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
  have hcard_r : (1 : ℝ) ≤ supp.card := by exact_mod_cast hcard
  have heig_pos : 0 < eigMin hQ := eigMin_pos hQ
  have hone_le : alpha * eigMin hQ * Real.sqrt (1 - beta2) / 2 ≤ ∑ i : Fin d, gBarLim i :=
    (calc alpha * eigMin hQ * Real.sqrt (1 - beta2) / 2
        = alpha * eigMin hQ * (1 * Real.sqrt (1 - beta2)) / 2 := by ring
      _ ≤ alpha * eigMin hQ * ((supp.card : ℝ) * Real.sqrt (1 - beta2)) / 2 := by gcongr).trans
      hmain
  have hfull : eigMin hQ = 1 → (∀ i : Fin d, gBarLim i ≠ 0) →
      alpha * (d : ℝ) * Real.sqrt (1 - beta2) / 2 ≤ ∑ i : Fin d, gBarLim i := fun heig hall ↦ by
    have hcd : supp.card = d := by
      dsimp [supp]
      rw [Finset.filter_true_of_mem fun i _ ↦ hall i, Finset.card_univ, Fintype.card_fin]
    simpa [hcd, heig, mul_assoc] using hmain
  have hsupp_eq : (Finset.univ.filter fun i ↦ quadGrad Q xStar xBar' i ≠ 0) = supp := by
    ext i; simp [supp, ← habs' i]
  have hsum_eq : ∑ i : Fin d, |quadGrad Q xStar xBar' i| = ∑ i : Fin d, gBarLim i :=
    Finset.sum_congr rfl fun i _ ↦ habs' i
  refine ⟨hg_ne, hcard, hmain, hone_le, hfull, xBar', hxBar'_ne, hfix', hg'_ne, habs',
    by rwa [hsupp_eq, hsum_eq], fun heig hall' ↦ ?_⟩
  rw [hsum_eq]; exact hfull heig fun i ↦ by rw [← habs' i]; exact abs_ne_zero.mpr (hall' i)

/-- **Bullet 2 of `thm-fixed-pt` under limit existence**: if coordinatewise limits
`|g_k^(i)| → gBarLim i` exist along a trajectory admitting a non-trivial fixed point `xBar ≠ xStar`,
`δ_k ≥ 0` with `δ_k → δ`, and `δ < α λ_min(Q) / (2 R̄)` where `R̄ := max_j max(|g_0^(j)|, φ)`, then
there exists a fixed point `xBar' ≠ xStar` with gradient `ḡ' = Q(xBar' - xStar) ≠ 0` satisfying
`‖ḡ'‖_∞ = max_j gBarLim j ≥ √((1 - β₂) ((α λ_min(Q))² / 4 - R̄² δ²)) > 0`. -/
theorem thm_fixed_pt_bullet2_of_limit {d : ℕ} [NeZero d] {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) {xStar xBar : EuclideanSpace ℝ (Fin d)}
    {alpha beta2 phi δ : ℝ} {delta : ℕ → ℝ} {x0 : EuclideanSpace ℝ (Fin d)}
    {gBarLim : Fin d → ℝ}
    (halpha : 0 < alpha) (hbeta2 : beta2 ∈ Set.Ico 0 1) (hphi : 0 ≤ phi)
    (hdelta_nonneg : ∀ k, 0 ≤ delta k)
    (hdelta_lim : Filter.Tendsto delta Filter.atTop (nhds δ))
    (hfix : IsFixedPoint Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0) xBar)
    (hne : xBar ≠ xStar)
    (hglim : ∀ i : Fin d, Filter.Tendsto
      (fun k ↦ |quadGrad Q xStar (adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0 k) i|)
      Filter.atTop (nhds (gBarLim i)))
    (hδ_lt : δ < alpha * eigMin hQ /
      (2 * Finset.univ.sup' Finset.univ_nonempty fun j ↦ max |quadGrad Q xStar x0 j| phi)) :
    let x := adamNoMomIter (quadGrad Q xStar) alpha beta2 phi delta x0
    let RBar : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ max |quadGrad Q xStar x0 j| phi
    let Bnd : ℝ := Real.sqrt ((1 - beta2) * ((alpha * eigMin hQ) ^ 2 / 4 - RBar ^ 2 * δ ^ 2))
    gBarLim ≠ 0 ∧ 0 < Bnd ∧ Bnd ≤ Finset.univ.sup' Finset.univ_nonempty gBarLim ∧
      ∃ xBar' : EuclideanSpace ℝ (Fin d),
        xBar' ≠ xStar ∧ IsFixedPoint Q xStar x xBar' ∧ quadGrad Q xStar xBar' ≠ 0 ∧
        (∀ i : Fin d, |quadGrad Q xStar xBar' i| = gBarLim i) ∧
        Bnd ≤ infNorm (quadGrad Q xStar xBar') := by
  intro x RBar Bnd
  obtain ⟨hne_iff, xBar', hfix', _, habs', hne_pair⟩ :=
    exists_fixedPoint_of_abs_grad_tendsto hQ hfix hglim
  have hg_ne : gBarLim ≠ 0 := hne_iff.mp hne
  obtain ⟨hxBar'_ne, hg'_ne⟩ := hne_pair hne
  have h1β : 0 < 1 - beta2 := sub_pos.mpr hbeta2.2
  have hδ_nn : 0 ≤ δ := ge_of_tendsto hdelta_lim (Filter.Eventually.of_forall hdelta_nonneg)
  have hR_nn : 0 ≤ RBar := (le_max_of_le_left (abs_nonneg _)).trans
    (Finset.le_sup' (fun j ↦ max |quadGrad Q xStar x0 j| phi)
      (Finset.mem_univ ⟨0, Nat.pos_of_neZero d⟩))
  have hR_pos : 0 < RBar := by
    rcases hR_nn.eq_or_lt with h0 | hpos
    · dsimp [RBar] at h0; rw [← h0, mul_zero, div_zero] at hδ_lt; linarith
    · exact hpos
  have hRδ_lt : RBar * δ < alpha * eigMin hQ / 2 := by
    have hmul : δ * (2 * RBar) < alpha * eigMin hQ := (lt_div_iff₀ (by positivity)).mp hδ_lt
    linarith
  have hinside_pos : 0 < (alpha * eigMin hQ) ^ 2 / 4 - RBar ^ 2 * δ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hRδ_lt (mul_nonneg hR_nn hδ_nn) two_ne_zero; linarith
  have hBnd_pos : 0 < Bnd := Real.sqrt_pos.mpr (mul_pos h1β hinside_pos)
  have hg_nn : ∀ i : Fin d, 0 ≤ gBarLim i := fun i ↦
    ge_of_tendsto (hglim i) (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  set r : Fin d → ℝ := fun i ↦ max |quadGrad Q xStar x0 i| phi
  set D : Fin d → ℝ := fun i ↦ (gBarLim i) ^ 2 / (1 - beta2) + (r i) ^ 2 * δ ^ 2
  have hD_nn : ∀ i : Fin d, 0 ≤ D i := fun i ↦
    add_nonneg (div_nonneg (sq_nonneg _) h1β.le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hbal := (adamNoMomIter_limit_balance_ineq hQ halpha hbeta2 hphi hdelta_lim hfix hglim).1
  dsimp only at hbal
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hg_ne
  have hD_pos_i0 : 0 < D i0 := by
    have hg_sq : 0 < (gBarLim i0) ^ 2 / (1 - beta2) := div_pos (sq_pos_of_ne_zero hi0) h1β
    have hr_nn : 0 ≤ (r i0) ^ 2 * δ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    dsimp [D]; linarith
  have hsum_pos : 0 < ∑ i : Fin d, (gBarLim i) ^ 2 / D i :=
    lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hi0) hD_pos_i0)
      (Finset.single_le_sum (fun i _ ↦ div_nonneg (sq_nonneg _) (hD_nn i)) (Finset.mem_univ i0))
  have hlhs_le : ∑ i : Fin d, (gBarLim i) ^ 2 / Real.sqrt (D i) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.sqrt (D j)) *
        ∑ i : Fin d, (gBarLim i) ^ 2 / D i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hDi : D i = 0
    · simp [hDi]
    · have hD_pos_i : 0 < D i := lt_of_le_of_ne (hD_nn i) (Ne.symm hDi)
      have hsn : Real.sqrt (D i) ≠ 0 := (Real.sqrt_pos.mpr hD_pos_i).ne'
      have hrew : (gBarLim i) ^ 2 / Real.sqrt (D i) =
          Real.sqrt (D i) * ((gBarLim i) ^ 2 / D i) := by
        calc (gBarLim i) ^ 2 / Real.sqrt (D i)
            = Real.sqrt (D i) * ((gBarLim i) ^ 2 / (Real.sqrt (D i)) ^ 2) := by field_simp [hsn]
          _ = Real.sqrt (D i) * ((gBarLim i) ^ 2 / D i) := by rw [Real.sq_sqrt hD_pos_i.le]
      rw [hrew]; exact mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun j ↦ Real.sqrt (D j)) (Finset.mem_univ i))
        (div_nonneg (sq_nonneg _) (hD_nn i))
  have hsup_ge : eigMin hQ * alpha / 2 ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Real.sqrt (D j)) :=
    (mul_le_mul_iff_left₀ hsum_pos).mp (hbal.trans hlhs_le)
  obtain ⟨j0, _, hj0_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ Real.sqrt (D j))
  rw [hj0_eq] at hsup_ge
  have heig_pos : 0 < eigMin hQ * alpha / 2 :=
    div_pos (mul_pos (eigMin_pos hQ) halpha) (by norm_num)
  have hsq_ge : (alpha * eigMin hQ) ^ 2 / 4 ≤ D j0 := by
    have hpow := pow_le_pow_left₀ heig_pos.le hsup_ge 2
    rw [Real.sq_sqrt (hD_nn j0)] at hpow; linarith
  have hrj0_le : (r j0) ^ 2 ≤ RBar ^ 2 := pow_le_pow_left₀
    (le_max_of_le_left (abs_nonneg _)) (Finset.le_sup' r (Finset.mem_univ j0)) 2
  have hstep : (alpha * eigMin hQ) ^ 2 / 4 - RBar ^ 2 * δ ^ 2 ≤ (gBarLim j0) ^ 2 / (1 - beta2) := by
    have hmul : (r j0) ^ 2 * δ ^ 2 ≤ RBar ^ 2 * δ ^ 2 :=
      mul_le_mul_of_nonneg_right hrj0_le (sq_nonneg _)
    dsimp [D] at hsq_ge; linarith
  have hgj0_sq :
      (1 - beta2) * ((alpha * eigMin hQ) ^ 2 / 4 - RBar ^ 2 * δ ^ 2) ≤ (gBarLim j0) ^ 2 := by
    simpa [mul_div_cancel₀ _ h1β.ne'] using mul_le_mul_of_nonneg_left hstep h1β.le
  have hsqrt_le : Bnd ≤ gBarLim j0 := by
    rw [← Real.sqrt_sq (hg_nn j0)]; exact Real.sqrt_le_sqrt hgj0_sq
  exact ⟨hg_ne, hBnd_pos, hsqrt_le.trans (Finset.le_sup' gBarLim (Finset.mem_univ j0)),
    xBar', hxBar'_ne, hfix', hg'_ne, habs',
    hsqrt_le.trans ((habs' j0).symm.trans_le (abs_apply_le_infNorm _ j0))⟩

end AsymptoticBalance

end Papers.arxiv_2402_07114
