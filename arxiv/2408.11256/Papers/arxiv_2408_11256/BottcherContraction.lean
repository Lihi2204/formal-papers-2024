module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.Prelims

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Weighted $C^1$ Contraction for the Böttcher Conjugacy Equation

Constructs the exterior Böttcher radius $R_{K,c} > \max\{\|c\|, 2, 4\}$ and solves the weighted
$C^1$ fixed-point equation
$$g(z) = S_{K,\theta}^{-1}\!\left(\frac{c + g(H_{K,\theta,c}(z)) -
  (S_{K,\theta}(g(z)))^2}{2\,S_{K,\theta}(z)}\right)$$
on $\{z \in \mathbb{C} : R_{K,c}/2 \le \|z\|\}$ via the Banach contraction principle
(`ContractingWith.exists_fixedPoint'`), supporting Theorem 2.5 (`\label{thm:bottcher}`) of
Broderius and Fletcher (`arXiv:2408.11256`).
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology

/-! ### 1. Exterior Böttcher Radius and Growth Estimates -/

/-- Explicit exterior radius $R_{K,c} > \max\{\|c\|, 2, 4\}$ on which the weighted $C^1$ Böttcher
operator contracts and yields bi-Lipschitz and quasiconformal bounds. -/
noncomputable def bottcherRadius (K : ℝ) (c : ℂ) : ℝ :=
  2 * (4 + ‖c‖ + 8 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2)

private lemma bottcherRadius_def (K : ℝ) (c : ℂ) :
    bottcherRadius K c = 2 * (4 + ‖c‖ + 8 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2) := rfl

private noncomputable def innerRadius (K : ℝ) (c : ℂ) : ℝ := bottcherRadius K c / 2

private lemma innerRadius_eq (K : ℝ) (c : ℂ) :
    innerRadius K c = 4 + ‖c‖ + 8 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 := by
  unfold innerRadius; rw [bottcherRadius_def]; ring

private lemma innerRadius_gt_four {K : ℝ} (hK : 1 < K) (c : ℂ) : 4 < innerRadius K c := by
  rw [innerRadius_eq]
  have : 0 < 8 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 := by positivity [norm_nonneg c]
  linarith [norm_nonneg c]

private lemma max_le_innerRadius {K : ℝ} (hK : 1 < K) (c : ℂ) :
    max (max ‖c‖ 2) 4 ≤ innerRadius K c := by
  have h4 := innerRadius_gt_four hK c
  have hc : ‖c‖ < innerRadius K c := by
    rw [innerRadius_eq]
    have : 0 < 8 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 := by positivity
    linarith
  exact max_le (max_le hc.le (by linarith)) h4.le

lemma bottcherRadius_pos {K : ℝ} (hK : 1 < K) (c : ℂ) : 0 < bottcherRadius K c := by
  have h := innerRadius_gt_four hK c; unfold innerRadius at h; linarith

lemma four_lt_half_bottcherRadius {K : ℝ} (hK : 1 < K) (c : ℂ) :
    4 < bottcherRadius K c / 2 :=
  innerRadius_gt_four hK c

lemma max_le_half_bottcherRadius {K : ℝ} (hK : 1 < K) (c : ℂ) :
    max (max ‖c‖ 2) 4 ≤ bottcherRadius K c / 2 :=
  max_le_innerRadius hK c

lemma half_bottcherRadius_bounds {K : ℝ} (hK : 1 < K) (c : ℂ) :
    ‖c‖ + 1 ≤ bottcherRadius K c / 2 ∧
    4 * (K + 1) * (‖c‖ + 1) ≤ (bottcherRadius K c / 2) ^ 2 := by
  change ‖c‖ + 1 ≤ innerRadius K c ∧ 4 * (K + 1) * (‖c‖ + 1) ≤ (innerRadius K c) ^ 2
  set R₀ := innerRadius K c
  have hR₀ : R₀ = 4 + ‖c‖ + 8 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 := innerRadius_eq K c
  have hc : 0 ≤ ‖c‖ := norm_nonneg c; have hR4 : 4 < R₀ := innerRadius_gt_four hK c
  have h1 : ‖c‖ + 1 ≤ R₀ := by
    have : 0 < 8 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 := by positivity
    linarith
  have hdom : 32 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 ≤ R₀ ^ 2 := by
    have : 8 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 ≤ R₀ := by rw [hR₀]; linarith
    nlinarith
  have hK1 : 1 ≤ K + 1 := by linarith
  have hK1sq : (K + 1) ^ 2 ≤ (K + 1) ^ 3 := by nlinarith
  have hB1 : ‖c‖ + 1 ≤ ‖c‖ + 2 := by linarith
  have hBsq : (‖c‖ + 1) ^ 2 ≤ (‖c‖ + 2) ^ 2 := by nlinarith
  exact ⟨h1, by nlinarith⟩

lemma norm_qrQuad_ge_two_mul_of_ge_half_radius {K : ℝ} (hK : 1 < K) (θ : ℝ) {c z : ℂ}
    (hz : bottcherRadius K c / 2 ≤ ‖z‖) : 2 * ‖z‖ ≤ ‖qrQuad K θ c z‖ := by
  change innerRadius K c ≤ ‖z‖ at hz
  have h4 : 4 < ‖z‖ := (innerRadius_gt_four hK c).trans_le hz
  have hlow := (le_div_iff₀ (sq_pos_of_pos (by linarith))).mp
    (growth_near_infty hK θ c z ((le_max_left _ _).trans ((max_le_innerRadius hK c).trans hz))).1
  nlinarith

/-! ### 2. Complete Weighted $C^1$ Space on Exterior Disks -/

private abbrev ExteriorSet (R : ℝ) : Set ℂ := {z : ℂ | R ≤ ‖z‖}
private abbrev ExteriorOpen (R : ℝ) : Set ℂ := {z : ℂ | R < ‖z‖}

private noncomputable def extendExterior (R : ℝ) (g : ExteriorSet R → ℂ) (z : ℂ) : ℂ :=
  if hz : R ≤ ‖z‖ then g ⟨z, hz⟩ else 0

private noncomputable def extendDeriv (R : ℝ) (Dg : ExteriorSet R → (ℂ →L[ℝ] ℂ)) (z : ℂ) :
    ℂ →L[ℝ] ℂ :=
  if hz : R ≤ ‖z‖ then Dg ⟨z, hz⟩ else 0

private lemma extendExterior_of_mem {R : ℝ} (g : ExteriorSet R → ℂ) {z : ℂ} (hz : R ≤ ‖z‖) :
    extendExterior R g z = g ⟨z, hz⟩ := by
  unfold extendExterior; split_ifs; rfl

private lemma extendDeriv_of_mem {R : ℝ} (Dg : ExteriorSet R → (ℂ →L[ℝ] ℂ)) {z : ℂ}
    (hz : R ≤ ‖z‖) : extendDeriv R Dg z = Dg ⟨z, hz⟩ := by
  unfold extendDeriv; split_ifs; rfl

private structure WeightedC1 (K R : ℝ) where
  val : ExteriorSet R → ℂ
  deriv : ExteriorSet R → (ℂ →L[ℝ] ℂ)
  bound_val : ∃ C : ℝ, ∀ z : ExteriorSet R, ‖z.1‖ * ‖val z‖ ≤ C
  bound_deriv : ∃ C : ℝ, ∀ z : ExteriorSet R, (K + 1)⁻¹ * (‖z.1‖ ^ 2 * ‖deriv z‖) ≤ C
  hasFDerivAt_open : ∀ z : ℂ, (hz : R < ‖z‖) →
    HasFDerivAt (extendExterior R val) (deriv ⟨z, hz.le⟩) z
  continuousOn_deriv : ContinuousOn (extendDeriv R deriv) (ExteriorOpen R)

private lemma weightedC1_ext {K R : ℝ} {x y : WeightedC1 K R} (hv : ∀ z, x.val z = y.val z)
    (hd : ∀ z, x.deriv z = y.deriv z) : x = y := by
  cases x; cases y; simp only [WeightedC1.mk.injEq]; exact ⟨funext hv, funext hd⟩

private noncomputable def zeroWeightedC1 (K R : ℝ) : WeightedC1 K R where
  val := 0; deriv := 0
  bound_val := ⟨0, fun _ ↦ by simp⟩; bound_deriv := ⟨0, fun _ ↦ by simp⟩
  hasFDerivAt_open z _ := by
    have h : extendExterior R (0 : ExteriorSet R → ℂ) = fun _ ↦ 0 := by
      ext w; by_cases hw : R ≤ ‖w‖ <;> simp [extendExterior, hw]
    rw [h]; exact hasFDerivAt_const 0 z
  continuousOn_deriv := by
    have h : extendDeriv R (0 : ExteriorSet R → (ℂ →L[ℝ] ℂ)) = fun _ ↦ 0 := by
      ext w; by_cases hw : R ≤ ‖w‖ <;> simp [extendDeriv, hw]
    rw [h]; exact continuousOn_const

private noncomputable def ptDist (K R : ℝ) (x y : WeightedC1 K R) (z : ExteriorSet R) : ℝ :=
  max (‖z.1‖ * ‖x.val z - y.val z‖) ((K + 1)⁻¹ * (‖z.1‖ ^ 2 * ‖x.deriv z - y.deriv z‖))

private lemma bddAbove_range_ptDist {K R : ℝ} [hK : Fact (1 < K)] (x y : WeightedC1 K R) :
    BddAbove (Set.range (ptDist K R x y)) := by
  obtain ⟨Cx₁, hCx₁⟩ := x.bound_val; obtain ⟨Cy₁, hCy₁⟩ := y.bound_val
  obtain ⟨Cx₂, hCx₂⟩ := x.bound_deriv; obtain ⟨Cy₂, hCy₂⟩ := y.bound_deriv
  have hK0 : 0 ≤ (K + 1)⁻¹ := by have := hK.out; positivity
  refine ⟨max (Cx₁ + Cy₁) (Cx₂ + Cy₂), ?_⟩; rintro _ ⟨z, rfl⟩
  refine max_le ((le_trans ?_ (add_le_add (hCx₁ z) (hCy₁ z))).trans (le_max_left _ _))
    ((le_trans ?_ (add_le_add (hCx₂ z) (hCy₂ z))).trans (le_max_right _ _))
  · have := norm_sub_le (x.val z) (y.val z); nlinarith [norm_nonneg z.1]
  · have := norm_sub_le (x.deriv z) (y.deriv z)
    have : 0 ≤ (K + 1)⁻¹ * ‖z.1‖ ^ 2 := mul_nonneg hK0 (sq_nonneg _)
    nlinarith

private lemma mem_exteriorSet_ofReal {R : ℝ} (hR : 0 ≤ R) : (R : ℂ) ∈ ExteriorSet R := by
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]

private noncomputable instance instMetricSpaceWeightedC1 {K R : ℝ} [hK : Fact (1 < K)]
    [hR : Fact (0 < R)] : MetricSpace (WeightedC1 K R) where
  dist x y := sSup (Set.range (ptDist K R x y))
  dist_self x := by
    have h0 : Set.range (ptDist K R x x) = {0} := by
      ext r; simp only [Set.mem_range, ptDist, sub_self, norm_zero, mul_zero, max_self,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨(R : ℂ), mem_exteriorSet_ofReal hR.out.le⟩, h.symm⟩⟩
    rw [h0, csSup_singleton]
  dist_comm x y := by congr 1; ext r; simp only [Set.mem_range, ptDist, norm_sub_rev]
  dist_triangle x y z := by
    have hK0 : 0 ≤ (K + 1)⁻¹ := by have := hK.out; positivity
    refine csSup_le ⟨ptDist K R x z ⟨(R : ℂ), mem_exteriorSet_ofReal hR.out.le⟩, ⟨_, rfl⟩⟩ ?_
    rintro _ ⟨w, rfl⟩
    have hxy := le_csSup (bddAbove_range_ptDist x y) ⟨w, rfl⟩
    have hyz := le_csSup (bddAbove_range_ptDist y z) ⟨w, rfl⟩
    simp only [ptDist, max_le_iff] at hxy hyz ⊢
    refine ⟨?_, ?_⟩
    · have := norm_sub_le_norm_sub_add_norm_sub (x.val w) (y.val w) (z.val w)
      nlinarith [norm_nonneg w.1, hxy.1, hyz.1]
    · have := norm_sub_le_norm_sub_add_norm_sub (x.deriv w) (y.deriv w) (z.deriv w)
      have : 0 ≤ (K + 1)⁻¹ * ‖w.1‖ ^ 2 := mul_nonneg hK0 (sq_nonneg _)
      nlinarith [hxy.2, hyz.2]
  eq_of_dist_eq_zero {x y} h := by
    have hKpos : 0 < (K + 1)⁻¹ := by have := hK.out; positivity
    have hpt : ∀ z : ExteriorSet R, ptDist K R x y z ≤ 0 := fun z ↦
      h ▸ le_csSup (bddAbove_range_ptDist x y) ⟨z, rfl⟩
    refine weightedC1_ext (fun z ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
        (nonpos_of_mul_nonpos_right (max_le_iff.mp (hpt z)).1 (hR.out.trans_le z.2))))
      (fun z ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right
        (nonpos_of_mul_nonpos_right (max_le_iff.mp (hpt z)).2 hKpos)
        (sq_pos_of_pos (hR.out.trans_le z.2)))))

private lemma dist_weightedC1_le_iff {K R : ℝ} [Fact (1 < K)] [hR : Fact (0 < R)]
    {x y : WeightedC1 K R} {C : ℝ} :
    dist x y ≤ C ↔ ∀ z : ExteriorSet R,
      ‖z.1‖ * ‖x.val z - y.val z‖ ≤ C ∧
      (K + 1)⁻¹ * (‖z.1‖ ^ 2 * ‖x.deriv z - y.deriv z‖) ≤ C := by
  change sSup (Set.range (ptDist K R x y)) ≤ C ↔ _
  rw [csSup_le_iff (bddAbove_range_ptDist x y)
    ⟨ptDist K R x y ⟨(R : ℂ), mem_exteriorSet_ofReal hR.out.le⟩, ⟨_, rfl⟩⟩]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, ptDist, max_le_iff]

private lemma dist_val_le {K R : ℝ} [Fact (1 < K)] [Fact (0 < R)] (x y : WeightedC1 K R)
    (z : ExteriorSet R) : ‖z.1‖ * ‖x.val z - y.val z‖ ≤ dist x y :=
  (dist_weightedC1_le_iff.mp le_rfl z).1

private lemma dist_deriv_le {K R : ℝ} [Fact (1 < K)] [Fact (0 < R)] (x y : WeightedC1 K R)
    (z : ExteriorSet R) : (K + 1)⁻¹ * (‖z.1‖ ^ 2 * ‖x.deriv z - y.deriv z‖) ≤ dist x y :=
  (dist_weightedC1_le_iff.mp le_rfl z).2

private instance instCompleteSpaceWeightedC1 {K R : ℝ} [hK : Fact (1 < K)] [hR : Fact (0 < R)] :
    CompleteSpace (WeightedC1 K R) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hKpos : 0 < (K + 1)⁻¹ := by have := hK.out; positivity
  have hRpos : 0 < R := hR.out
  have hval_cauchy : ∀ z : ExteriorSet R, CauchySeq (fun n ↦ (u n).val z) := fun z ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hu (ε * R) (mul_pos hε hRpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left (((mul_le_mul_of_nonneg_right z.2 (norm_nonneg _)).trans
      (dist_val_le (u m) (u n) z)).trans_lt (by simpa [mul_comm] using hN m hm n hn)) hRpos.le
  have hderiv_cauchy : ∀ z : ExteriorSet R, CauchySeq (fun n ↦ (u n).deriv z) := fun z ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hu ((K + 1)⁻¹ * R ^ 2 * ε) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hzsq : R ^ 2 ≤ ‖z.1‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hRpos, abs_of_nonneg (norm_nonneg _)]; exact z.2)
    have h1 : (K + 1)⁻¹ * R ^ 2 * ‖(u m).deriv z - (u n).deriv z‖ ≤
        (K + 1)⁻¹ * (‖z.1‖ ^ 2 * ‖(u m).deriv z - (u n).deriv z‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzsq (norm_nonneg _)) hKpos.le
    exact lt_of_mul_lt_mul_left ((h1.trans (dist_deriv_le (u m) (u n) z)).trans_lt
      (hN m hm n hn)) (by positivity)
  let g : ExteriorSet R → ℂ := fun z ↦ limUnder atTop (fun n ↦ (u n).val z)
  let Dg : ExteriorSet R → (ℂ →L[ℝ] ℂ) := fun z ↦ limUnder atTop (fun n ↦ (u n).deriv z)
  have hg_tendsto : ∀ z : ExteriorSet R, Tendsto (fun n ↦ (u n).val z) atTop (𝓝 (g z)) :=
    fun z ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hval_cauchy z))
  have hDg_tendsto : ∀ z : ExteriorSet R, Tendsto (fun n ↦ (u n).deriv z) atTop (𝓝 (Dg z)) :=
    fun z ↦ tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hderiv_cauchy z))
  have htail : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : ExteriorSet R,
      ‖z.1‖ * ‖g z - (u n).val z‖ ≤ ε ∧
      (K + 1)⁻¹ * (‖z.1‖ ^ 2 * ‖Dg z - (u n).deriv z‖) ≤ ε := by
    intro ε hε; obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn z ↦ ⟨?_, ?_⟩⟩
    · exact le_of_tendsto (tendsto_const_nhds.mul ((hg_tendsto z).sub tendsto_const_nhds).norm)
        (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦
          (dist_val_le (u m) (u n) z).trans (hN m hm n hn).le⟩)
    · exact le_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.mul
          ((hDg_tendsto z).sub tendsto_const_nhds).norm))
        (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦
          (dist_deriv_le (u m) (u n) z).trans (hN m hm n hn).le⟩)
  obtain ⟨N₀, hN₀⟩ := htail 1 zero_lt_one
  have hg_bdd : ∃ C : ℝ, ∀ z : ExteriorSet R, ‖z.1‖ * ‖g z‖ ≤ C := by
    obtain ⟨C₁, hC₁⟩ := (u N₀).bound_val; refine ⟨C₁ + 1, fun z ↦ ?_⟩
    have := norm_add_le (g z - (u N₀).val z) ((u N₀).val z)
    rw [sub_add_cancel] at this; nlinarith [norm_nonneg z.1, (hN₀ N₀ le_rfl z).1, hC₁ z]
  have hDg_bdd : ∃ C : ℝ, ∀ z : ExteriorSet R, (K + 1)⁻¹ * (‖z.1‖ ^ 2 * ‖Dg z‖) ≤ C := by
    obtain ⟨C₂, hC₂⟩ := (u N₀).bound_deriv; refine ⟨C₂ + 1, fun z ↦ ?_⟩
    have := norm_add_le (Dg z - (u N₀).deriv z) ((u N₀).deriv z)
    rw [sub_add_cancel] at this
    have : 0 ≤ (K + 1)⁻¹ * ‖z.1‖ ^ 2 := mul_nonneg hKpos.le (sq_nonneg _)
    nlinarith [(hN₀ N₀ le_rfl z).2, hC₂ z]
  have hg_unif : TendstoUniformlyOn (fun n ↦ extendExterior R (u n).val)
      (extendExterior R g) atTop (ExteriorOpen R) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := htail (R * (ε / 2)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
    rw [extendExterior_of_mem _ hz.le, extendExterior_of_mem _ hz.le, dist_eq_norm]
    exact lt_of_mul_lt_mul_left (((mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)).trans
      (hN n hn ⟨z, hz.le⟩).1).trans_lt (mul_lt_mul_of_pos_left (half_lt_self hε) hRpos)) hRpos.le
  have hDg_unif : TendstoUniformlyOn (fun n ↦ extendDeriv R (u n).deriv)
      (extendDeriv R Dg) atTop (ExteriorOpen R) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := htail ((K + 1)⁻¹ * R ^ 2 * (ε / 2)) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
    rw [extendDeriv_of_mem _ hz.le, extendDeriv_of_mem _ hz.le, dist_eq_norm]
    have hzsq : R ^ 2 ≤ ‖z‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hRpos, abs_of_nonneg (norm_nonneg _)]; exact hz.le)
    have h1 : (K + 1)⁻¹ * R ^ 2 * ‖Dg ⟨z, hz.le⟩ - (u n).deriv ⟨z, hz.le⟩‖ ≤
        (K + 1)⁻¹ * (‖z‖ ^ 2 * ‖Dg ⟨z, hz.le⟩ - (u n).deriv ⟨z, hz.le⟩‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzsq (norm_nonneg _)) hKpos.le
    exact lt_of_mul_lt_mul_left ((h1.trans (hN n hn ⟨z, hz.le⟩).2).trans_lt
      (mul_lt_mul_of_pos_left (half_lt_self hε) (by positivity))) (by positivity)
  let limObj : WeightedC1 K R :=
    { val := g, deriv := Dg, bound_val := hg_bdd, bound_deriv := hDg_bdd
      hasFDerivAt_open := fun z hz ↦ by
        have hfd := hasFDerivAt_of_tendstoLocallyUniformlyOn
          (isOpen_lt continuous_const continuous_norm) hDg_unif.tendstoLocallyUniformlyOn
          (fun n w hw ↦ by rw [extendDeriv_of_mem _ hw.le]; exact (u n).hasFDerivAt_open w hw)
          (fun w hw ↦ hg_unif.tendsto_at hw) hz
        rwa [extendDeriv_of_mem _ hz.le] at hfd
      continuousOn_deriv :=
        hDg_unif.continuousOn (Eventually.of_forall fun n ↦ (u n).continuousOn_deriv).frequently }
  refine ⟨limObj, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn ↦ (dist_weightedC1_le_iff.mpr fun z ↦ by
    simpa only [norm_sub_rev] using hN n hn z).trans_lt (half_lt_self hε)⟩

/-! ### 3. Böttcher Contraction Operator and Fixed-Point Existence -/

private noncomputable def stretchCLM (K θ : ℝ) : ℂ →L[ℝ] ℂ :=
  (((K + 1) / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) +
    (Complex.exp (2 * Complex.I * (θ : ℂ)) * (((K - 1) / 2 : ℝ) : ℂ)) •
      Complex.conjCLE.toContinuousLinearMap

private lemma stretchCLM_apply (K θ : ℝ) (z : ℂ) : stretchCLM K θ z = stretchMap K θ z := by
  simp [stretchCLM, stretchMap_apply, Complex.real_smul, mul_assoc]

private lemma norm_stretchMap_inv_le {K : ℝ} (hK : 1 < K) (θ : ℝ) (v : ℂ) :
    ‖stretchMap K⁻¹ θ v‖ ≤ ‖v‖ := by
  have h := norm_le_norm_stretchMap hK.le θ (stretchMap K⁻¹ θ v)
  rwa [stretchMap_stretchMap_inv (zero_lt_one.trans hK).ne' θ v] at h

private lemma norm_stretchCLM_le {K : ℝ} (hK : 1 < K) (θ : ℝ) : ‖stretchCLM K θ‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    rw [stretchCLM_apply]; exact norm_stretchMap_le hK.le θ v

private lemma norm_stretchCLM_inv_le {K : ℝ} (hK : 1 < K) (θ : ℝ) : ‖stretchCLM K⁻¹ θ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [stretchCLM_apply]; simpa using norm_stretchMap_inv_le hK θ v

private lemma norm_two_stretch_comp_le {K : ℝ} (hK : 1 < K) (θ : ℝ) (u : ℂ) (L : ℂ →L[ℝ] ℂ) :
    ‖((2 * stretchMap K θ u) • stretchCLM K θ).comp L‖ ≤ 2 * K ^ 2 * ‖u‖ * ‖L‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [norm_smul, norm_mul, Complex.norm_ofNat]
  have := mul_le_mul (mul_le_mul_of_nonneg_left (norm_stretchMap_le hK.le θ u) zero_le_two)
    (norm_stretchCLM_le hK θ) (norm_nonneg _) (by positivity)
  linarith [show 2 * (K * ‖u‖) * K = 2 * K ^ 2 * ‖u‖ by ring]

private lemma norm_comp_two_stretch_le {K : ℝ} (hK : 1 < K) (θ : ℝ) (u : ℂ) (L : ℂ →L[ℝ] ℂ) :
    ‖L.comp ((2 * stretchMap K θ u) • stretchCLM K θ)‖ ≤ 2 * K ^ 2 * ‖u‖ * ‖L‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [norm_smul, norm_mul, Complex.norm_ofNat]
  have := mul_le_mul (mul_le_mul_of_nonneg_left (norm_stretchMap_le hK.le θ u) zero_le_two)
    (norm_stretchCLM_le hK θ) (norm_nonneg _) (by positivity)
  linarith [show 2 * (K * ‖u‖) * K = 2 * K ^ 2 * ‖u‖ by ring]

private lemma hasFDerivAt_qrQuad (K θ : ℝ) (c z : ℂ) :
    HasFDerivAt (qrQuad K θ c) ((2 * stretchMap K θ z) • stretchCLM K θ) z := by
  have h1 : qrQuad K θ c = fun w : ℂ ↦ (stretchCLM K θ w) ^ 2 + c := by
    ext w; simp [qrQuad_apply, quadPoly_apply, stretchCLM_apply]
  rw [h1]; simpa [stretchCLM_apply, pow_one, mul_assoc, mul_add] using
    (((stretchCLM K θ).hasFDerivAt (x := z)).pow 2).add_const c

private lemma qrQuad_mem_exteriorSet {K : ℝ} (hK : 1 < K) (θ : ℝ) {c z : ℂ}
    (hz : innerRadius K c ≤ ‖z‖) : innerRadius K c ≤ ‖qrQuad K θ c z‖ := by
  have h2 := norm_qrQuad_ge_two_mul_of_ge_half_radius hK θ hz
  have := innerRadius_gt_four hK c; linarith

private lemma qrQuad_mem_exteriorOpen {K : ℝ} (hK : 1 < K) (θ : ℝ) {c z : ℂ}
    (hz : innerRadius K c < ‖z‖) : innerRadius K c < ‖qrQuad K θ c z‖ := by
  have h2 := norm_qrQuad_ge_two_mul_of_ge_half_radius hK θ hz.le
  have := innerRadius_gt_four hK c; linarith

private noncomputable def bottcherOpNum (K θ : ℝ) (c : ℂ) (x : WeightedC1 K (innerRadius K c))
    (w : ℂ) : ℂ :=
  c + extendExterior (innerRadius K c) x.val (qrQuad K θ c w) -
    (stretchMap K θ (extendExterior (innerRadius K c) x.val w)) ^ 2

private noncomputable def bottcherOpDenom (K θ : ℝ) (w : ℂ) : ℂ := 2 * stretchMap K θ w

private noncomputable def bottcherOpDNum {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    (x : WeightedC1 K (innerRadius K c)) (z : ExteriorSet (innerRadius K c)) : ℂ →L[ℝ] ℂ :=
  (x.deriv ⟨qrQuad K θ c z.1, qrQuad_mem_exteriorSet hK θ z.2⟩).comp
    ((2 * stretchMap K θ z.1) • stretchCLM K θ) -
    ((2 * stretchMap K θ (x.val z)) • stretchCLM K θ).comp (x.deriv z)

private noncomputable def bottcherOpDQuot {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    (x : WeightedC1 K (innerRadius K c)) (z : ExteriorSet (innerRadius K c)) : ℂ →L[ℝ] ℂ :=
  (bottcherOpDenom K θ z.1 ^ 2)⁻¹ •
    (bottcherOpDenom K θ z.1 • bottcherOpDNum hK θ c x z -
      bottcherOpNum K θ c x z.1 • ((2 : ℂ) • stretchCLM K θ))

private lemma norm_dQuot_weighted_le {K : ℝ} (hK : 1 < K) (θ : ℝ) {z : ℂ}
    {R : ℝ} (hR : 4 < R) (hz : R ≤ ‖z‖) {N : ℂ} {DN : ℂ →L[ℝ] ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : ‖N‖ ≤ B) (hDN : ‖DN‖ ≤ (K + 1) * A / ‖z‖ ^ 3) :
    (K + 1)⁻¹ * (‖z‖ ^ 2 * ‖(stretchCLM K⁻¹ θ).comp ((bottcherOpDenom K θ z ^ 2)⁻¹ •
      (bottcherOpDenom K θ z • DN - N • ((2 : ℂ) • stretchCLM K θ)))‖) ≤
      A / (2 * R ^ 2) + K * B / (2 * (K + 1)) := by
  have hzpos : 0 < ‖z‖ := by linarith
  have hK1 : 0 < K + 1 := by linarith
  have hden_lo : 2 * ‖z‖ ≤ ‖bottcherOpDenom K θ z‖ := by
    rw [bottcherOpDenom, norm_mul, Complex.norm_ofNat]; linarith [norm_le_norm_stretchMap hK.le θ z]
  have hinner : ‖bottcherOpDenom K θ z • DN - N • ((2 : ℂ) • stretchCLM K θ)‖ ≤
      ‖bottcherOpDenom K θ z‖ * ((K + 1) * A / ‖z‖ ^ 3) + B * (2 * K) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_left hDN (norm_nonneg _)
    · rw [norm_smul, norm_smul, Complex.norm_ofNat]
      exact mul_le_mul hN (mul_le_mul_of_nonneg_left (norm_stretchCLM_le hK θ) zero_le_two)
        (by positivity) hB
  have hdQ : ‖(bottcherOpDenom K θ z ^ 2)⁻¹ •
      (bottcherOpDenom K θ z • DN - N • ((2 : ℂ) • stretchCLM K θ))‖ ≤
      (K + 1) * A / (2 * ‖z‖ ^ 4) + B * (2 * K) / (4 * ‖z‖ ^ 2) := by
    rw [norm_smul, norm_inv, norm_pow]
    calc (‖bottcherOpDenom K θ z‖ ^ 2)⁻¹ *
          ‖bottcherOpDenom K θ z • DN - N • ((2 : ℂ) • stretchCLM K θ)‖
        ≤ (‖bottcherOpDenom K θ z‖ ^ 2)⁻¹ *
            (‖bottcherOpDenom K θ z‖ * ((K + 1) * A / ‖z‖ ^ 3) + B * (2 * K)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ‖bottcherOpDenom K θ z‖⁻¹ * ((K + 1) * A / ‖z‖ ^ 3) +
            B * (2 * K) / ‖bottcherOpDenom K θ z‖ ^ 2 := by
          have hd0 : ‖bottcherOpDenom K θ z‖ ≠ 0 := by linarith
          field_simp [hd0]
      _ ≤ (2 * ‖z‖)⁻¹ * ((K + 1) * A / ‖z‖ ^ 3) + B * (2 * K) / (2 * ‖z‖) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right
              ((inv_le_inv₀ (by linarith) (by positivity)).mpr hden_lo) (by positivity))
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) hden_lo 2))
      _ = _ := by field_simp [hzpos.ne']; ring
  have hop : ‖(stretchCLM K⁻¹ θ).comp ((bottcherOpDenom K θ z ^ 2)⁻¹ •
      (bottcherOpDenom K θ z • DN - N • ((2 : ℂ) • stretchCLM K θ)))‖ ≤
      ‖(bottcherOpDenom K θ z ^ 2)⁻¹ •
        (bottcherOpDenom K θ z • DN - N • ((2 : ℂ) • stretchCLM K θ))‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_stretchCLM_inv_le hK θ) (norm_nonneg _))
  have hrew : (K + 1)⁻¹ * (‖z‖ ^ 2 *
      ((K + 1) * A / (2 * ‖z‖ ^ 4) + B * (2 * K) / (4 * ‖z‖ ^ 2))) =
      A / (2 * ‖z‖ ^ 2) + K * B / (2 * (K + 1)) := by field_simp [hK1.ne', hzpos.ne']; ring
  have hdiv : A / (2 * ‖z‖ ^ 2) ≤ A / (2 * R ^ 2) :=
    div_le_div_of_nonneg_left hA (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hz 2) zero_le_two)
  calc (K + 1)⁻¹ * (‖z‖ ^ 2 * ‖(stretchCLM K⁻¹ θ).comp ((bottcherOpDenom K θ z ^ 2)⁻¹ •
          (bottcherOpDenom K θ z • DN - N • ((2 : ℂ) • stretchCLM K θ)))‖)
      ≤ (K + 1)⁻¹ * (‖z‖ ^ 2 *
          ((K + 1) * A / (2 * ‖z‖ ^ 4) + B * (2 * K) / (4 * ‖z‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hop.trans hdQ) (sq_nonneg _))
          (by positivity)
    _ = A / (2 * ‖z‖ ^ 2) + K * B / (2 * (K + 1)) := hrew
    _ ≤ A / (2 * R ^ 2) + K * B / (2 * (K + 1)) := by gcongr

private lemma bottcherOp_val_pt_bound {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    (x : WeightedC1 K (innerRadius K c)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z : ExteriorSet (innerRadius K c), ‖z.1‖ * ‖x.val z‖ ≤ M)
    (z : ExteriorSet (innerRadius K c)) :
    ‖z.1‖ * ‖stretchMap K⁻¹ θ (bottcherOpNum K θ c x z.1 / bottcherOpDenom K θ z.1)‖ ≤
      (‖c‖ + (2 * M + K ^ 2 * M ^ 2) / (innerRadius K c) ^ 2) / 2 := by
  let R₀ := innerRadius K c
  have hR₀ : 4 < R₀ := innerRadius_gt_four hK c
  have hz : R₀ ≤ ‖z.1‖ := z.2; have hzpos : 0 < ‖z.1‖ := by linarith
  have hgx : ‖x.val z‖ ≤ M / ‖z.1‖ := (le_div_iff₀' hzpos).mpr (hM z)
  have hzH : R₀ ≤ ‖qrQuad K θ c z.1‖ := qrQuad_mem_exteriorSet hK θ hz
  have hHlow : R₀ ^ 2 / 2 ≤ ‖qrQuad K θ c z.1‖ := by
    have hlow := (le_div_iff₀ (sq_pos_of_pos hzpos)).mp
      (growth_near_infty hK θ c z.1
        ((le_max_left _ _).trans ((max_le_innerRadius hK c).trans hz))).1
    nlinarith
  have hnum : ‖bottcherOpNum K θ c x z.1‖ ≤ ‖c‖ + (2 * M + K ^ 2 * M ^ 2) / R₀ ^ 2 := by
    rw [bottcherOpNum, extendExterior_of_mem _ hzH, extendExterior_of_mem _ hz]
    have h1 : ‖x.val ⟨qrQuad K θ c z.1, hzH⟩‖ ≤ 2 * M / R₀ ^ 2 := by
      calc _ ≤ M / ‖qrQuad K θ c z.1‖ :=
            (le_div_iff₀' (by linarith)).mpr (hM ⟨qrQuad K θ c z.1, hzH⟩)
        _ ≤ M / (R₀ ^ 2 / 2) := div_le_div_of_nonneg_left hM0 (by positivity) hHlow
        _ = 2 * M / R₀ ^ 2 := by ring
    have h2 : ‖(stretchMap K θ (x.val z)) ^ 2‖ ≤ K ^ 2 * M ^ 2 / R₀ ^ 2 := by
      rw [norm_pow]
      have hmul : K * (M / ‖z.1‖) ≤ K * M / R₀ := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) hM0) (by linarith) hz
      have hs : ‖stretchMap K θ (x.val z)‖ ≤ K * M / R₀ :=
        (norm_stretchMap_le hK.le θ _).trans
          ((mul_le_mul_of_nonneg_left hgx (by positivity)).trans hmul)
      calc _ ≤ (K * M / R₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
        _ = K ^ 2 * M ^ 2 / R₀ ^ 2 := by ring
    have htri := (norm_sub_le (c + x.val ⟨qrQuad K θ c z.1, hzH⟩)
      ((stretchMap K θ (x.val z)) ^ 2)).trans (add_le_add_left (norm_add_le _ _) _)
    linarith [show (2 * M + K ^ 2 * M ^ 2) / R₀ ^ 2 =
      2 * M / R₀ ^ 2 + K ^ 2 * M ^ 2 / R₀ ^ 2 by ring]
  have hden : 2 * ‖z.1‖ ≤ ‖bottcherOpDenom K θ z.1‖ := by
    rw [bottcherOpDenom, norm_mul, Complex.norm_ofNat]
    linarith [norm_le_norm_stretchMap hK.le θ z.1]
  have hval : ‖stretchMap K⁻¹ θ (bottcherOpNum K θ c x z.1 / bottcherOpDenom K θ z.1)‖ ≤
      ‖bottcherOpNum K θ c x z.1‖ / (2 * ‖z.1‖) :=
    (norm_stretchMap_inv_le hK θ _).trans (by
      rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden)
  have hprod : ‖z.1‖ * (‖bottcherOpNum K θ c x z.1‖ / (2 * ‖z.1‖)) =
      ‖bottcherOpNum K θ c x z.1‖ / 2 := by field_simp [hzpos.ne']
  dsimp only [R₀] at hnum
  nlinarith [mul_le_mul_of_nonneg_left hval hzpos.le]

private lemma bottcherOp_deriv_pt_bound {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    (x : WeightedC1 K (innerRadius K c)) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h1 : ∀ z : ExteriorSet (innerRadius K c), ‖z.1‖ * ‖x.val z‖ ≤ M₁)
    (h2 : ∀ z : ExteriorSet (innerRadius K c), (K + 1)⁻¹ * (‖z.1‖ ^ 2 * ‖x.deriv z‖) ≤ M₂)
    (z : ExteriorSet (innerRadius K c)) :
    (K + 1)⁻¹ * (‖z.1‖ ^ 2 * ‖(stretchCLM K⁻¹ θ).comp (bottcherOpDQuot hK θ c x z)‖) ≤
      (8 * K ^ 2 * M₂ + 2 * K ^ 2 * M₁ * M₂) / (2 * (innerRadius K c) ^ 2) +
      K * (‖c‖ + M₁ + K ^ 2 * (M₁ / innerRadius K c) ^ 2) / (2 * (K + 1)) := by
  let R₀ := innerRadius K c
  have hR₀ : 4 < R₀ := innerRadius_gt_four hK c; have hK1 : 0 < K + 1 := by linarith
  have hz : R₀ ≤ ‖z.1‖ := z.2; have hzpos : 0 < ‖z.1‖ := by linarith
  have hzH : R₀ ≤ ‖qrQuad K θ c z.1‖ := qrQuad_mem_exteriorSet hK θ hz
  have hgx : ‖x.val z‖ ≤ M₁ / ‖z.1‖ := (le_div_iff₀' hzpos).mpr (h1 z)
  have hDx : ‖x.deriv z‖ ≤ (K + 1) * M₂ / ‖z.1‖ ^ 2 := by
    have h := h2 z; rw [inv_mul_le_iff₀ hK1] at h; exact (le_div_iff₀' (sq_pos_of_pos hzpos)).mpr h
  have hDH : ‖x.deriv ⟨qrQuad K θ c z.1, hzH⟩‖ ≤ (K + 1) * M₂ / ‖qrQuad K θ c z.1‖ ^ 2 := by
    have h := h2 ⟨qrQuad K θ c z.1, hzH⟩; rw [inv_mul_le_iff₀ hK1] at h
    exact (le_div_iff₀' (sq_pos_of_pos (by linarith))).mpr h
  have hHsq : ‖z.1‖ ^ 4 / 4 ≤ ‖qrQuad K θ c z.1‖ ^ 2 := by
    have hlow := (le_div_iff₀ (sq_pos_of_pos hzpos)).mp
      (growth_near_infty hK θ c z.1
        ((le_max_left _ _).trans ((max_le_innerRadius hK c).trans hz))).1
    nlinarith [sq_nonneg ‖z.1‖]
  have hdN : ‖bottcherOpDNum hK θ c x z‖ ≤
      (K + 1) * (8 * K ^ 2 * M₂ + 2 * K ^ 2 * M₁ * M₂) / ‖z.1‖ ^ 3 := by
    rw [bottcherOpDNum]
    have ht1 : ‖(x.deriv ⟨qrQuad K θ c z.1, hzH⟩).comp
        ((2 * stretchMap K θ z.1) • stretchCLM K θ)‖ ≤ 8 * K ^ 2 * (K + 1) * M₂ / ‖z.1‖ ^ 3 := by
      calc _ ≤ 2 * K ^ 2 * ‖z.1‖ * ‖x.deriv ⟨qrQuad K θ c z.1, hzH⟩‖ :=
            norm_comp_two_stretch_le hK θ z.1 _
        _ ≤ 2 * K ^ 2 * ‖z.1‖ * ((K + 1) * M₂ / (‖z.1‖ ^ 4 / 4)) :=
            mul_le_mul_of_nonneg_left (hDH.trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hHsq)) (by positivity)
        _ = 8 * K ^ 2 * (K + 1) * M₂ / ‖z.1‖ ^ 3 := by field_simp [hzpos.ne']; ring
    have ht2 : ‖((2 * stretchMap K θ (x.val z)) • stretchCLM K θ).comp (x.deriv z)‖ ≤
        2 * K ^ 2 * (K + 1) * M₁ * M₂ / ‖z.1‖ ^ 3 := by
      calc _ ≤ 2 * K ^ 2 * ‖x.val z‖ * ‖x.deriv z‖ := norm_two_stretch_comp_le hK θ (x.val z) _
        _ ≤ 2 * K ^ 2 * (M₁ / ‖z.1‖) * ((K + 1) * M₂ / ‖z.1‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hgx (by positivity)) hDx
              (norm_nonneg _) (by positivity)
        _ = 2 * K ^ 2 * (K + 1) * M₁ * M₂ / ‖z.1‖ ^ 3 := by field_simp [hzpos.ne']
    exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hnum_crud : ‖bottcherOpNum K θ c x z.1‖ ≤ ‖c‖ + M₁ + K ^ 2 * (M₁ / R₀) ^ 2 := by
    rw [bottcherOpNum, extendExterior_of_mem _ hzH, extendExterior_of_mem _ hz]
    have ha : ‖x.val ⟨qrQuad K θ c z.1, hzH⟩‖ ≤ M₁ := by
      have h1a := h1 ⟨qrQuad K θ c z.1, hzH⟩; have : 1 ≤ ‖qrQuad K θ c z.1‖ := by linarith
      nlinarith [norm_nonneg (x.val ⟨qrQuad K θ c z.1, hzH⟩)]
    have hb : ‖(stretchMap K θ (x.val z)) ^ 2‖ ≤ K ^ 2 * (M₁ / R₀) ^ 2 := by
      rw [norm_pow]
      have h3 : ‖x.val z‖ ≤ M₁ / R₀ := (le_div_iff₀' (by positivity)).mpr
        ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans (h1 z))
      calc _ ≤ (K * (M₁ / R₀)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
            ((norm_stretchMap_le hK.le θ _).trans (mul_le_mul_of_nonneg_left h3 (by positivity))) 2
        _ = K ^ 2 * (M₁ / R₀) ^ 2 := by ring
    have htri := (norm_sub_le (c + x.val ⟨qrQuad K θ c z.1, hzH⟩)
      ((stretchMap K θ (x.val z)) ^ 2)).trans (add_le_add_left (norm_add_le _ _) _)
    linarith
  rw [bottcherOpDQuot]
  exact norm_dQuot_weighted_le hK θ hR₀ hz (by positivity) (by positivity [norm_nonneg c])
    hnum_crud hdN

private noncomputable def bottcherOp {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    (x : WeightedC1 K (innerRadius K c)) : WeightedC1 K (innerRadius K c) where
  val z := stretchMap K⁻¹ θ (bottcherOpNum K θ c x z.1 / bottcherOpDenom K θ z.1)
  deriv z := (stretchCLM K⁻¹ θ).comp (bottcherOpDQuot hK θ c x z)
  bound_val := by
    obtain ⟨C₁, hC₁⟩ := x.bound_val
    exact ⟨_, bottcherOp_val_pt_bound hK θ c x (le_max_right C₁ 0)
      fun z ↦ (hC₁ z).trans (le_max_left _ _)⟩
  bound_deriv := by
    obtain ⟨C₁, hC₁⟩ := x.bound_val; obtain ⟨C₂, hC₂⟩ := x.bound_deriv
    exact ⟨_, bottcherOp_deriv_pt_bound hK θ c x (le_max_right C₁ 0) (le_max_right C₂ 0)
      (fun z ↦ (hC₁ z).trans (le_max_left _ _)) (fun z ↦ (hC₂ z).trans (le_max_left _ _))⟩
  hasFDerivAt_open z hz := by
    let R₀ := innerRadius K c
    have hzH : R₀ < ‖qrQuad K θ c z‖ := qrQuad_mem_exteriorOpen hK θ hz
    have hev : extendExterior R₀
        (fun w : ExteriorSet R₀ ↦
          stretchMap K⁻¹ θ (bottcherOpNum K θ c x w.1 / bottcherOpDenom K θ w.1)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ stretchMap K⁻¹ θ (bottcherOpNum K θ c x w / bottcherOpDenom K θ w) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      exact extendExterior_of_mem _ hw.le
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    have hgH := (x.hasFDerivAt_open (qrQuad K θ c z) hzH).comp z (hasFDerivAt_qrQuad K θ c z)
    have hsq : HasFDerivAt (fun w : ℂ ↦ (stretchMap K θ (extendExterior R₀ x.val w)) ^ 2)
        (((2 * stretchMap K θ (x.val ⟨z, hz.le⟩)) • stretchCLM K θ).comp
          (x.deriv ⟨z, hz.le⟩)) z := by
      have h1 : (fun w : ℂ ↦ (stretchMap K θ (extendExterior R₀ x.val w)) ^ 2) =
          fun w : ℂ ↦ (stretchCLM K θ (extendExterior R₀ x.val w)) ^ 2 := by
        ext w; simp [stretchCLM_apply]
      dsimp only [R₀]
      rw [h1]; simpa [stretchCLM_apply, extendExterior_of_mem _ hz.le, pow_one, mul_assoc,
        mul_add] using
        (((stretchCLM K θ).hasFDerivAt.comp z (x.hasFDerivAt_open z hz)).pow 2 (x := z))
    have hden : HasFDerivAt (bottcherOpDenom K θ) ((2 : ℂ) • stretchCLM K θ) z := by
      have h1 : bottcherOpDenom K θ = ⇑((2 : ℂ) • stretchCLM K θ) := by
        ext w; simp [bottcherOpDenom, stretchCLM_apply]
      rw [h1]; exact ((2 : ℂ) • stretchCLM K θ).hasFDerivAt
    have hden0 : bottcherOpDenom K θ z ≠ 0 := by
      rw [bottcherOpDenom]; refine mul_ne_zero two_ne_zero fun h0 ↦ ?_
      have hle := norm_le_norm_stretchMap hK.le θ z
      have h4 : 4 < ‖z‖ := (innerRadius_gt_four hK c).trans hz
      rw [h0, norm_zero] at hle; linarith
    have houter : (fun w : ℂ ↦ stretchMap K⁻¹ θ (bottcherOpNum K θ c x w / bottcherOpDenom K θ w)) =
        (stretchCLM K⁻¹ θ) ∘ fun w : ℂ ↦ bottcherOpNum K θ c x w * (bottcherOpDenom K θ w)⁻¹ := by
      ext w; simp [stretchCLM_apply, div_eq_mul_inv]
    rw [houter]
    have hquot_fd : HasFDerivAt (fun w : ℂ ↦ bottcherOpNum K θ c x w * (bottcherOpDenom K θ w)⁻¹)
        ((bottcherOpDenom K θ z ^ 2)⁻¹ •
          (bottcherOpDenom K θ z •
            (x.deriv ⟨qrQuad K θ c z, hzH.le⟩ ∘SL ((2 * stretchMap K θ z) • stretchCLM K θ) -
              ((2 * stretchMap K θ (x.val ⟨z, hz.le⟩)) • stretchCLM K θ) ∘SL x.deriv ⟨z, hz.le⟩) -
            bottcherOpNum K θ c x z • ((2 : ℂ) • stretchCLM K θ))) z := by
      refine (((hgH.const_add c).sub hsq).mul
        (((hasDerivAt_inv hden0).hasFDerivAt.restrictScalars ℝ).comp z hden)).congr_fderiv ?_
      ext v
      simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        Pi.sub_apply, Function.comp_apply, bottcherOpNum, smul_eq_mul]
      field_simp [hden0]; ring
    exact (stretchCLM K⁻¹ θ).hasFDerivAt.comp z hquot_fd
  continuousOn_deriv := by
    let R₀ := innerRadius K c
    have hcont_val : ContinuousOn (extendExterior R₀ x.val) (ExteriorOpen R₀) := fun z hz ↦
      (x.hasFDerivAt_open z hz).differentiableAt.continuousAt.continuousWithinAt
    have hmaps : MapsTo (qrQuad K θ c) (ExteriorOpen R₀) (ExteriorOpen R₀) := fun z hz ↦
      qrQuad_mem_exteriorOpen hK θ hz
    have hcont_H := continuous_qrQuad K θ c; have hcont_s := continuous_stretchMap K θ
    have hcont_num : ContinuousOn (bottcherOpNum K θ c x) (ExteriorOpen R₀) :=
      (continuousOn_const.add (hcont_val.comp hcont_H.continuousOn hmaps)).sub
        ((hcont_s.continuousOn.comp hcont_val (mapsTo_univ _ _)).pow 2)
    have hcont_den : Continuous (bottcherOpDenom K θ) := continuous_const.mul hcont_s
    have hden_ne : ∀ z ∈ ExteriorOpen R₀, bottcherOpDenom K θ z ≠ 0 := fun z hz ↦ by
      rw [bottcherOpDenom]; refine mul_ne_zero two_ne_zero fun h0 ↦ ?_
      have hle := norm_le_norm_stretchMap hK.le θ z
      have h4 : 4 < ‖z‖ := (innerRadius_gt_four hK c).trans hz
      rw [h0, norm_zero] at hle; linarith
    have hcompL := (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ (stretchCLM K⁻¹ θ)).continuous
    have hcompR := (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).isBoundedBilinearMap.continuous
    have hc1 : ContinuousOn (fun w ↦ (extendDeriv R₀ x.deriv (qrQuad K θ c w)).comp
        ((2 * stretchMap K θ w) • stretchCLM K θ)) (ExteriorOpen R₀) :=
      hcompR.continuousOn.comp ((x.continuousOn_deriv.comp hcont_H.continuousOn hmaps).prodMk
        (((continuous_const.mul hcont_s).continuousOn).smul continuousOn_const))
        (mapsTo_univ _ _)
    have hc2 : ContinuousOn (fun w ↦ ((2 * stretchMap K θ (extendExterior R₀ x.val w)) •
        stretchCLM K θ).comp (extendDeriv R₀ x.deriv w)) (ExteriorOpen R₀) :=
      hcompR.continuousOn.comp
        (((continuousOn_const.mul (hcont_s.continuousOn.comp hcont_val (mapsTo_univ _ _))).smul
          continuousOn_const).prodMk x.continuousOn_deriv) (mapsTo_univ _ _)
    have hc3 : ContinuousOn (fun w ↦ (stretchCLM K⁻¹ θ).comp
        ((bottcherOpDenom K θ w ^ 2)⁻¹ •
          (bottcherOpDenom K θ w •
            ((extendDeriv R₀ x.deriv (qrQuad K θ c w)).comp
              ((2 * stretchMap K θ w) • stretchCLM K θ) -
              ((2 * stretchMap K θ (extendExterior R₀ x.val w)) • stretchCLM K θ).comp
                (extendDeriv R₀ x.deriv w)) -
            bottcherOpNum K θ c x w • ((2 : ℂ) • stretchCLM K θ)))) (ExteriorOpen R₀) :=
      hcompL.continuousOn.comp (((hcont_den.continuousOn.pow 2).inv₀
        (fun z hz ↦ pow_ne_zero 2 (hden_ne z hz))).smul
        ((hcont_den.continuousOn.smul (hc1.sub hc2)).sub
          (hcont_num.smul continuousOn_const))) (mapsTo_univ _ _)
    dsimp only [R₀] at hc3
    refine hc3.congr fun w hw ↦ ?_
    simp only [extendDeriv_of_mem _ hw.le,
      extendDeriv_of_mem _ (qrQuad_mem_exteriorOpen hK θ hw).le,
      extendExterior_of_mem _ hw.le, bottcherOpDQuot, bottcherOpDNum]

private lemma innerRadius_sq_bounds {K : ℝ} (hK : 1 < K) (c : ℂ) :
    let R₀ := innerRadius K c; let B := ‖c‖ + 1
    2 * B + K ^ 2 * B ^ 2 ≤ R₀ ^ 2 ∧
    4 * K ^ 2 * B + K ^ 2 * B ^ 2 ≤ R₀ ^ 2 / 2 ∧
    2 * (1 + K ^ 2 * B) ≤ R₀ ^ 2 ∧
    2 * (2 * K ^ 2 * (2 + B) + K * (1 + K ^ 2 * B)) ≤ R₀ ^ 2 := by
  dsimp only; set R₀ := innerRadius K c
  have hR₀ : R₀ = 4 + ‖c‖ + 8 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 := innerRadius_eq K c
  have hc : 0 ≤ ‖c‖ := norm_nonneg c; have hR4 : 4 < R₀ := innerRadius_gt_four hK c
  have hRsq : 4 * R₀ ≤ R₀ ^ 2 := by nlinarith
  have hdom : 32 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 ≤ R₀ ^ 2 := by
    have : 8 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 ≤ R₀ := by rw [hR₀]; linarith
    linarith
  have hK1 : 1 ≤ K + 1 := by linarith
  have hKsq : K ^ 2 ≤ (K + 1) ^ 3 := by nlinarith
  have hK1sq : (K + 1) ^ 2 ≤ (K + 1) ^ 3 := by nlinarith
  have hB1 : ‖c‖ + 1 ≤ ‖c‖ + 2 := by linarith
  have hBsq : (‖c‖ + 1) ^ 2 ≤ (‖c‖ + 2) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma mapsTo_bottcherOp_closedBall {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    let _ : Fact (1 < K) := ⟨hK⟩
    let _ : Fact (0 < innerRadius K c) := ⟨by linarith [innerRadius_gt_four hK c]⟩
    MapsTo (bottcherOp hK θ c)
      (Metric.closedBall (zeroWeightedC1 K (innerRadius K c)) (‖c‖ + 1))
      (Metric.closedBall (zeroWeightedC1 K (innerRadius K c)) (‖c‖ + 1)) := by
  let _ : Fact (1 < K) := ⟨hK⟩
  let _ : Fact (0 < innerRadius K c) := ⟨by linarith [innerRadius_gt_four hK c]⟩
  dsimp only
  set R₀ := innerRadius K c; set B := ‖c‖ + 1
  have hBpos : 0 < B := by positivity [norm_nonneg c]
  have hR₀ : 4 < R₀ := innerRadius_gt_four hK c
  obtain ⟨hb1, hb2, _, _⟩ := innerRadius_sq_bounds hK c
  intro x hx; rw [Metric.mem_closedBall, dist_comm] at hx ⊢
  have hx' : ∀ z : ExteriorSet R₀, ‖z.1‖ * ‖x.val z‖ ≤ B ∧
      (K + 1)⁻¹ * (‖z.1‖ ^ 2 * ‖x.deriv z‖) ≤ B := fun z ↦ by
    simpa [zeroWeightedC1] using dist_weightedC1_le_iff.mp hx z
  refine dist_weightedC1_le_iff.mpr fun z ↦ ?_
  simp only [zeroWeightedC1, Pi.zero_apply, zero_sub, norm_neg, bottcherOp]
  refine ⟨?_, ?_⟩
  · have h := bottcherOp_val_pt_bound hK θ c x hBpos.le (fun w ↦ (hx' w).1) z
    have hdiv : (2 * B + K ^ 2 * B ^ 2) / R₀ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hb1
    have hcB : ‖c‖ = B - 1 := by simp [B]
    linarith
  · have h := bottcherOp_deriv_pt_bound hK θ c x hBpos.le hBpos.le
      (fun w ↦ (hx' w).1) (fun w ↦ (hx' w).2) z
    have hdiv1 : (8 * K ^ 2 * B + 2 * K ^ 2 * B ^ 2) / (2 * R₀ ^ 2) ≤ 1 / (2 * (K + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdom : 8 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 ≤ R₀ := by
        dsimp only [R₀]; rw [innerRadius_eq]; linarith [norm_nonneg c]
      have hR4 : 4 < R₀ := hR₀
      have hRsq : 32 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 ≤ R₀ ^ 2 := by nlinarith
      have hKsq : K ^ 2 ≤ (K + 1) ^ 2 := by nlinarith
      have hB1 : B ≤ ‖c‖ + 2 := by simp [B]
      have hBsq : B ^ 2 ≤ (‖c‖ + 2) ^ 2 := by nlinarith [show 0 ≤ B by positivity]
      have hB2 : B ≤ (‖c‖ + 2) ^ 2 := by nlinarith [norm_nonneg c]
      have hnum_le : 8 * K ^ 2 * B + 2 * K ^ 2 * B ^ 2 ≤
          10 * (K + 1) ^ 2 * (‖c‖ + 2) ^ 2 := by
        calc 8 * K ^ 2 * B + 2 * K ^ 2 * B ^ 2
            ≤ 8 * (K + 1) ^ 2 * (‖c‖ + 2) ^ 2 + 2 * (K + 1) ^ 2 * (‖c‖ + 2) ^ 2 := by gcongr
          _ = 10 * (K + 1) ^ 2 * (‖c‖ + 2) ^ 2 := by ring
      calc (8 * K ^ 2 * B + 2 * K ^ 2 * B ^ 2) * (2 * (K + 1))
          ≤ (10 * (K + 1) ^ 2 * (‖c‖ + 2) ^ 2) * (2 * (K + 1)) :=
            mul_le_mul_of_nonneg_right hnum_le (by positivity)
        _ = 20 * (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 := by ring
        _ ≤ 1 * (2 * R₀ ^ 2) := by
            linarith [show 0 ≤ (K + 1) ^ 3 * (‖c‖ + 2) ^ 2 by positivity]
    have hdiv2 : K * (‖c‖ + B + K ^ 2 * (B / R₀) ^ 2) / (2 * (K + 1)) ≤
        B - 1 / (2 * (K + 1)) := by
      have hK1 : 0 < 2 * (K + 1) := by linarith
      have hB1 : 1 ≤ B := by simp [B, norm_nonneg c]
      have hsq1 : K ^ 2 * (B / R₀) ^ 2 ≤ 1 / 2 := by
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have : 4 * K ^ 2 * B + K ^ 2 * B ^ 2 ≤ R₀ ^ 2 / 2 := hb2
        nlinarith [show 0 ≤ 4 * K ^ 2 * B by positivity]
      have h1 : ‖c‖ + B + K ^ 2 * (B / R₀) ^ 2 ≤ 2 * B - 1 / 2 := by
        have hcB : ‖c‖ = B - 1 := by simp [B]
        linarith
      have hnum : K * (‖c‖ + B + K ^ 2 * (B / R₀) ^ 2) ≤ 2 * (K + 1) * B - 1 := by
        nlinarith [show 0 ≤ 2 * B - 1 / 2 by linarith]
      calc K * (‖c‖ + B + K ^ 2 * (B / R₀) ^ 2) / (2 * (K + 1))
          ≤ (2 * (K + 1) * B - 1) / (2 * (K + 1)) := div_le_div_of_nonneg_right hnum hK1.le
        _ = B - 1 / (2 * (K + 1)) := by field_simp [hK1.ne']
    dsimp only [R₀] at hdiv1 hdiv2
    rw [show 2 * K ^ 2 * B * B = 2 * K ^ 2 * B ^ 2 by ring] at h
    exact (h.trans (add_le_add hdiv1 hdiv2)).trans_eq (add_sub_cancel _ _)

private lemma contractingWith_bottcherOp {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    let _ : Fact (1 < K) := ⟨hK⟩
    let _ : Fact (0 < innerRadius K c) := ⟨by linarith [innerRadius_gt_four hK c]⟩
    ContractingWith (1 / 2 : NNReal)
      ((mapsTo_bottcherOp_closedBall hK θ c).restrict (bottcherOp hK θ c)
        (Metric.closedBall (zeroWeightedC1 K (innerRadius K c)) (‖c‖ + 1))
        (Metric.closedBall (zeroWeightedC1 K (innerRadius K c)) (‖c‖ + 1))) := by
  let _ : Fact (1 < K) := ⟨hK⟩
  let _ : Fact (0 < innerRadius K c) := ⟨by linarith [innerRadius_gt_four hK c]⟩
  dsimp only
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  let R₀ := innerRadius K c; let B := ‖c‖ + 1
  have hBpos : 0 < B := by positivity [norm_nonneg c]
  have hR₀ : 4 < R₀ := innerRadius_gt_four hK c; have hK1 : 0 < K + 1 := by linarith
  obtain ⟨_, _, hb3, hb4⟩ := innerRadius_sq_bounds hK c
  have hxB : ∀ x ∈ Metric.closedBall (zeroWeightedC1 K R₀) B, ∀ z : ExteriorSet R₀,
      ‖z.1‖ * ‖x.val z‖ ≤ B ∧ (K + 1)⁻¹ * (‖z.1‖ ^ 2 * ‖x.deriv z‖) ≤ B := by
    intro x hx z; rw [Metric.mem_closedBall, dist_comm] at hx
    simpa [zeroWeightedC1] using dist_weightedC1_le_iff.mp hx z
  change dist (bottcherOp hK θ c x₁.1) (bottcherOp hK θ c x₂.1) ≤
    (1 / 2 : NNReal) * dist x₁.1 x₂.1
  set d := dist x₁.1 x₂.1; have hd0 : 0 ≤ d := dist_nonneg
  refine dist_weightedC1_le_iff.mpr fun z ↦ ?_
  have hz : R₀ ≤ ‖z.1‖ := z.2; have hzpos : 0 < ‖z.1‖ := by linarith
  have hzH : R₀ ≤ ‖qrQuad K θ c z.1‖ := qrQuad_mem_exteriorSet hK θ hz
  have hd_val : ∀ w : ExteriorSet R₀, ‖x₁.1.val w - x₂.1.val w‖ ≤ d / ‖w.1‖ := fun w ↦
    (le_div_iff₀' (lt_of_lt_of_le (by linarith : (0 : ℝ) < R₀) w.2)).mpr (dist_val_le x₁.1 x₂.1 w)
  have hd_der : ∀ w : ExteriorSet R₀, ‖x₁.1.deriv w - x₂.1.deriv w‖ ≤ (K + 1) * d / ‖w.1‖ ^ 2 :=
    fun w ↦ by
      have h := dist_deriv_le x₁.1 x₂.1 w; rw [inv_mul_le_iff₀ hK1] at h
      exact (le_div_iff₀' (sq_pos_of_pos (lt_of_lt_of_le (by linarith : (0 : ℝ) < R₀) w.2))).mpr h
  have hdN_val : ‖bottcherOpNum K θ c x₁.1 z.1 - bottcherOpNum K θ c x₂.1 z.1‖ ≤
      2 * (1 + K ^ 2 * B) * d / ‖z.1‖ ^ 2 := by
    rw [bottcherOpNum, bottcherOpNum, extendExterior_of_mem _ hzH, extendExterior_of_mem _ hz,
      extendExterior_of_mem _ hzH, extendExterior_of_mem _ hz]
    have hrew : (c + x₁.1.val ⟨qrQuad K θ c z.1, hzH⟩ - (stretchMap K θ (x₁.1.val z)) ^ 2) -
        (c + x₂.1.val ⟨qrQuad K θ c z.1, hzH⟩ - (stretchMap K θ (x₂.1.val z)) ^ 2) =
        (x₁.1.val ⟨qrQuad K θ c z.1, hzH⟩ - x₂.1.val ⟨qrQuad K θ c z.1, hzH⟩) -
        (stretchMap K θ (x₁.1.val z) + stretchMap K θ (x₂.1.val z)) *
          stretchMap K θ (x₁.1.val z - x₂.1.val z) := by
      have hs : stretchMap K θ (x₁.1.val z) - stretchMap K θ (x₂.1.val z) =
          stretchMap K θ (x₁.1.val z - x₂.1.val z) := by simp only [← stretchCLM_apply, map_sub]
      linear_combination -(stretchMap K θ (x₁.1.val z) + stretchMap K θ (x₂.1.val z)) * hs
    rw [hrew]
    have h1 : ‖x₁.1.val ⟨qrQuad K θ c z.1, hzH⟩ - x₂.1.val ⟨qrQuad K θ c z.1, hzH⟩‖ ≤
        2 * d / ‖z.1‖ ^ 2 := by
      have hlow := (le_div_iff₀ (sq_pos_of_pos hzpos)).mp
        (growth_near_infty hK θ c z.1
          ((le_max_left _ _).trans ((max_le_innerRadius hK c).trans hz))).1
      calc _ ≤ d / ‖qrQuad K θ c z.1‖ := hd_val ⟨qrQuad K θ c z.1, hzH⟩
        _ ≤ d / (‖z.1‖ ^ 2 / 2) := div_le_div_of_nonneg_left hd0 (by positivity) (by linarith)
        _ = 2 * d / ‖z.1‖ ^ 2 := by ring
    have h2 : ‖(stretchMap K θ (x₁.1.val z) + stretchMap K θ (x₂.1.val z)) *
        stretchMap K θ (x₁.1.val z - x₂.1.val z)‖ ≤ 2 * K ^ 2 * B * d / ‖z.1‖ ^ 2 := by
      rw [norm_mul]
      have ha : ‖stretchMap K θ (x₁.1.val z) + stretchMap K θ (x₂.1.val z)‖ ≤
          2 * K * B / ‖z.1‖ := by
        have hb1 := (le_div_iff₀' hzpos).mpr (hxB x₁.1 x₁.2 z).1
        have hb2 := (le_div_iff₀' hzpos).mpr (hxB x₂.1 x₂.2 z).1
        calc _ ≤ ‖stretchMap K θ (x₁.1.val z)‖ + ‖stretchMap K θ (x₂.1.val z)‖ := norm_add_le _ _
          _ ≤ K * (B / ‖z.1‖) + K * (B / ‖z.1‖) := add_le_add
              ((norm_stretchMap_le hK.le θ _).trans (mul_le_mul_of_nonneg_left hb1 (by positivity)))
              ((norm_stretchMap_le hK.le θ _).trans (mul_le_mul_of_nonneg_left hb2 (by positivity)))
          _ = 2 * K * B / ‖z.1‖ := by ring
      have hb : ‖stretchMap K θ (x₁.1.val z - x₂.1.val z)‖ ≤ K * d / ‖z.1‖ :=
        (norm_stretchMap_le hK.le θ _).trans
          ((mul_le_mul_of_nonneg_left (hd_val z) (by positivity)).trans_eq (by ring))
      calc _ ≤ (2 * K * B / ‖z.1‖) * (K * d / ‖z.1‖) :=
            mul_le_mul ha hb (norm_nonneg _) (by positivity)
        _ = 2 * K ^ 2 * B * d / ‖z.1‖ ^ 2 := by ring
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hden_lo : 2 * ‖z.1‖ ≤ ‖bottcherOpDenom K θ z.1‖ := by
    rw [bottcherOpDenom, norm_mul, Complex.norm_ofNat]
    linarith [norm_le_norm_stretchMap hK.le θ z.1]
  refine ⟨?_, ?_⟩
  · have hsub : (bottcherOp hK θ c x₁.1).val z - (bottcherOp hK θ c x₂.1).val z =
        stretchMap K⁻¹ θ ((bottcherOpNum K θ c x₁.1 z.1 - bottcherOpNum K θ c x₂.1 z.1) /
          bottcherOpDenom K θ z.1) := by
      simp only [bottcherOp, ← stretchCLM_apply, ← map_sub, sub_div]
    rw [hsub]
    have hval : ‖stretchMap K⁻¹ θ ((bottcherOpNum K θ c x₁.1 z.1 - bottcherOpNum K θ c x₂.1 z.1) /
        bottcherOpDenom K θ z.1)‖ ≤
        ‖bottcherOpNum K θ c x₁.1 z.1 - bottcherOpNum K θ c x₂.1 z.1‖ / (2 * ‖z.1‖) :=
      (norm_stretchMap_inv_le hK θ _).trans (by
        rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden_lo)
    have h1 : ‖z.1‖ * ‖stretchMap K⁻¹ θ
        ((bottcherOpNum K θ c x₁.1 z.1 - bottcherOpNum K θ c x₂.1 z.1) /
          bottcherOpDenom K θ z.1)‖ ≤ ((1 + K ^ 2 * B) / R₀ ^ 2) * d := by
      calc _ ≤ ‖z.1‖ * (‖bottcherOpNum K θ c x₁.1 z.1 - bottcherOpNum K θ c x₂.1 z.1‖ /
            (2 * ‖z.1‖)) := mul_le_mul_of_nonneg_left hval hzpos.le
        _ = ‖bottcherOpNum K θ c x₁.1 z.1 - bottcherOpNum K θ c x₂.1 z.1‖ / 2 := by
            field_simp [hzpos.ne']
        _ ≤ (2 * (1 + K ^ 2 * B) * d / ‖z.1‖ ^ 2) / 2 :=
            div_le_div_of_nonneg_right hdN_val zero_le_two
        _ = (1 + K ^ 2 * B) * d / ‖z.1‖ ^ 2 := by ring
        _ ≤ (1 + K ^ 2 * B) * d / R₀ ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by linarith) hz 2)
        _ = ((1 + K ^ 2 * B) / R₀ ^ 2) * d := by ring
    have h2 : (1 + K ^ 2 * B) / R₀ ^ 2 ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hd0)
  · have hHsq : ‖z.1‖ ^ 4 / 4 ≤ ‖qrQuad K θ c z.1‖ ^ 2 := by
      have hlow := (le_div_iff₀ (sq_pos_of_pos hzpos)).mp
        (growth_near_infty hK θ c z.1
          ((le_max_left _ _).trans ((max_le_innerRadius hK c).trans hz))).1
      nlinarith [sq_nonneg ‖z.1‖]
    have hdDN : ‖bottcherOpDNum hK θ c x₁.1 z - bottcherOpDNum hK θ c x₂.1 z‖ ≤
        (K + 1) * (8 * K ^ 2 * d + 4 * K ^ 2 * B * d) / ‖z.1‖ ^ 3 := by
      have hrew : bottcherOpDNum hK θ c x₁.1 z - bottcherOpDNum hK θ c x₂.1 z =
          (x₁.1.deriv ⟨qrQuad K θ c z.1, hzH⟩ - x₂.1.deriv ⟨qrQuad K θ c z.1, hzH⟩).comp
            ((2 * stretchMap K θ z.1) • stretchCLM K θ) -
          (((2 * stretchMap K θ (x₁.1.val z - x₂.1.val z)) • stretchCLM K θ).comp (x₁.1.deriv z) +
           ((2 * stretchMap K θ (x₂.1.val z)) • stretchCLM K θ).comp
             (x₁.1.deriv z - x₂.1.deriv z)) := by
        ext v
        have hs : stretchMap K θ (x₁.1.val z) - stretchMap K θ (x₂.1.val z) =
            stretchMap K θ (x₁.1.val z - x₂.1.val z) := by simp only [← stretchCLM_apply, map_sub]
        have hL : stretchCLM K θ (x₁.1.deriv z v - x₂.1.deriv z v) =
            stretchCLM K θ (x₁.1.deriv z v) - stretchCLM K θ (x₂.1.deriv z v) := map_sub _ _ _
        simp only [bottcherOpDNum, sub_apply, ContinuousLinearMap.comp_apply,
          smul_apply, add_apply, smul_eq_mul]
        linear_combination -(2 * stretchCLM K θ (x₁.1.deriv z v)) * hs +
          (2 * stretchMap K θ (x₂.1.val z)) * hL
      rw [hrew]
      have ht1 : ‖(x₁.1.deriv ⟨qrQuad K θ c z.1, hzH⟩ - x₂.1.deriv ⟨qrQuad K θ c z.1, hzH⟩).comp
          ((2 * stretchMap K θ z.1) • stretchCLM K θ)‖ ≤ 8 * K ^ 2 * (K + 1) * d / ‖z.1‖ ^ 3 := by
        calc _ ≤ 2 * K ^ 2 * ‖z.1‖ *
              ‖x₁.1.deriv ⟨qrQuad K θ c z.1, hzH⟩ - x₂.1.deriv ⟨qrQuad K θ c z.1, hzH⟩‖ :=
            norm_comp_two_stretch_le hK θ z.1 _
          _ ≤ 2 * K ^ 2 * ‖z.1‖ * ((K + 1) * d / (‖z.1‖ ^ 4 / 4)) :=
            mul_le_mul_of_nonneg_left ((hd_der ⟨qrQuad K θ c z.1, hzH⟩).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hHsq)) (by positivity)
          _ = 8 * K ^ 2 * (K + 1) * d / ‖z.1‖ ^ 3 := by field_simp [hzpos.ne']; ring
      have ht2 : ‖((2 * stretchMap K θ (x₁.1.val z - x₂.1.val z)) • stretchCLM K θ).comp
          (x₁.1.deriv z)‖ ≤ 2 * K ^ 2 * (K + 1) * B * d / ‖z.1‖ ^ 3 := by
        have hDx1 : ‖x₁.1.deriv z‖ ≤ (K + 1) * B / ‖z.1‖ ^ 2 := by
          have h := (hxB x₁.1 x₁.2 z).2; rw [inv_mul_le_iff₀ hK1] at h
          exact (le_div_iff₀' (sq_pos_of_pos hzpos)).mpr h
        calc _ ≤ 2 * K ^ 2 * ‖x₁.1.val z - x₂.1.val z‖ * ‖x₁.1.deriv z‖ :=
            norm_two_stretch_comp_le hK θ _ _
          _ ≤ 2 * K ^ 2 * (d / ‖z.1‖) * ((K + 1) * B / ‖z.1‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hd_val z) (by positivity)) hDx1
              (norm_nonneg _) (by positivity)
          _ = 2 * K ^ 2 * (K + 1) * B * d / ‖z.1‖ ^ 3 := by field_simp [hzpos.ne']
      have ht3 : ‖((2 * stretchMap K θ (x₂.1.val z)) • stretchCLM K θ).comp
          (x₁.1.deriv z - x₂.1.deriv z)‖ ≤ 2 * K ^ 2 * (K + 1) * B * d / ‖z.1‖ ^ 3 := by
        have hgx2 : ‖x₂.1.val z‖ ≤ B / ‖z.1‖ := (le_div_iff₀' hzpos).mpr (hxB x₂.1 x₂.2 z).1
        calc _ ≤ 2 * K ^ 2 * ‖x₂.1.val z‖ * ‖x₁.1.deriv z - x₂.1.deriv z‖ :=
            norm_two_stretch_comp_le hK θ _ _
          _ ≤ 2 * K ^ 2 * (B / ‖z.1‖) * ((K + 1) * d / ‖z.1‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hgx2 (by positivity)) (hd_der z)
              (norm_nonneg _) (by positivity)
          _ = 2 * K ^ 2 * (K + 1) * B * d / ‖z.1‖ ^ 3 := by field_simp [hzpos.ne']
      exact (norm_sub_le _ _).trans ((add_le_add ht1 ((norm_add_le _ _).trans
        (add_le_add ht2 ht3))).trans_eq (by ring))
    have hcomp : (bottcherOp hK θ c x₁.1).deriv z - (bottcherOp hK θ c x₂.1).deriv z =
        (stretchCLM K⁻¹ θ).comp ((bottcherOpDenom K θ z.1 ^ 2)⁻¹ •
          (bottcherOpDenom K θ z.1 • (bottcherOpDNum hK θ c x₁.1 z - bottcherOpDNum hK θ c x₂.1 z) -
            (bottcherOpNum K θ c x₁.1 z.1 - bottcherOpNum K θ c x₂.1 z.1) •
              ((2 : ℂ) • stretchCLM K θ))) := by
      ext v; simp only [bottcherOp, bottcherOpDQuot, sub_apply,
        ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ← map_sub]; congr 1; ring
    rw [hcomp]
    have h1 := norm_dQuot_weighted_le hK θ hR₀ hz (by positivity) (by positivity)
      (hdN_val.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hz 2))) hdDN
    have h2 : (8 * K ^ 2 * d + 4 * K ^ 2 * B * d) / (2 * R₀ ^ 2) +
        K * (2 * (1 + K ^ 2 * B) * d / R₀ ^ 2) / (2 * (K + 1)) ≤ (1 / 2 : ℝ) * d := by
      have hK_le : K / (K + 1) ≤ 1 := (div_le_one hK1).mpr (by linarith)
      have hterm2 : K * (2 * (1 + K ^ 2 * B) * d / R₀ ^ 2) / (2 * (K + 1)) ≤
          K * (1 + K ^ 2 * B) * d / R₀ ^ 2 := by
        have hrew : K * (2 * (1 + K ^ 2 * B) * d / R₀ ^ 2) / (2 * (K + 1)) =
            (K / (K + 1)) * ((1 + K ^ 2 * B) * d / R₀ ^ 2) := by field_simp [hK1.ne', hR₀.ne']
        have hle1 : (K / (K + 1)) * ((1 + K ^ 2 * B) * d / R₀ ^ 2) ≤
            (1 + K ^ 2 * B) * d / R₀ ^ 2 := by
          simpa using mul_le_of_le_one_left (by positivity) hK_le
        have hle2 : (1 + K ^ 2 * B) * d / R₀ ^ 2 ≤ K * (1 + K ^ 2 * B) * d / R₀ ^ 2 := by
          have : 0 ≤ (1 + K ^ 2 * B) * d / R₀ ^ 2 := by positivity
          have : (1 + K ^ 2 * B) * d / R₀ ^ 2 ≤ K * ((1 + K ^ 2 * B) * d / R₀ ^ 2) :=
            le_mul_of_one_le_left this hK.le
          linarith [show K * ((1 + K ^ 2 * B) * d / R₀ ^ 2) =
            K * (1 + K ^ 2 * B) * d / R₀ ^ 2 by ring]
        linarith
      have hterm1 : (8 * K ^ 2 * d + 4 * K ^ 2 * B * d) / (2 * R₀ ^ 2) ≤
          2 * K ^ 2 * (2 + B) * d / R₀ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hsum : (2 * K ^ 2 * (2 + B) + K * (1 + K ^ 2 * B)) * d / R₀ ^ 2 ≤ (1 / 2 : ℝ) * d := by
        have hquot : (2 * K ^ 2 * (2 + B) + K * (1 + K ^ 2 * B)) / R₀ ^ 2 ≤ 1 / 2 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        have hrew : (2 * K ^ 2 * (2 + B) + K * (1 + K ^ 2 * B)) * d / R₀ ^ 2 =
            ((2 * K ^ 2 * (2 + B) + K * (1 + K ^ 2 * B)) / R₀ ^ 2) * d := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right hquot hd0
      linarith [show 2 * K ^ 2 * (2 + B) * d / R₀ ^ 2 + K * (1 + K ^ 2 * B) * d / R₀ ^ 2 =
        (2 * K ^ 2 * (2 + B) + K * (1 + K ^ 2 * B)) * d / R₀ ^ 2 by ring]
    norm_num; linarith

/-- Existence of a $C^1$ displacement $g : \mathbb{C} \to \mathbb{C}$ solving the Böttcher
functional equation on $\{z \in \mathbb{C} : R_{K,c}/2 \le \|z\|\}$ with $O(\|z\|^{-1})$ decay
and $O(\|z\|^{-2})$ derivative bound. -/
theorem exists_bottcherDisp {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    ∃ g : ℂ → ℂ,
      (∀ z : ℂ, bottcherRadius K c / 2 ≤ ‖z‖ →
        g z = stretchMap K⁻¹ θ
          ((c + g (qrQuad K θ c z) - (stretchMap K θ (g z)) ^ 2) / (2 * stretchMap K θ z))) ∧
      (∀ z : ℂ, bottcherRadius K c / 2 ≤ ‖z‖ → ‖z‖ * ‖g z‖ ≤ ‖c‖ + 1) ∧
      (∀ z : ℂ, bottcherRadius K c / 2 < ‖z‖ →
        ‖fderiv ℝ g z‖ ≤ (K + 1) * (‖c‖ + 1) / ‖z‖ ^ 2) ∧
      ContDiffOn ℝ 1 g {z : ℂ | bottcherRadius K c / 2 < ‖z‖} := by
  let _ : Fact (1 < K) := ⟨hK⟩
  let _ : Fact (0 < innerRadius K c) := ⟨by linarith [innerRadius_gt_four hK c]⟩
  set R₀ := innerRadius K c; set B := ‖c‖ + 1
  have hBpos : 0 < B := by positivity [norm_nonneg c]
  obtain ⟨xFix, hxFix_mem, hxFix_fp, _, _⟩ :=
    (contractingWith_bottcherOp hK θ c).exists_fixedPoint' Metric.isClosed_closedBall.isComplete
      (mapsTo_bottcherOp_closedBall hK θ c) (Metric.mem_closedBall_self hBpos.le) (edist_ne_top _ _)
  refine ⟨extendExterior R₀ xFix.val, ?_, ?_, ?_, ?_⟩
  · intro z hz; change R₀ ≤ ‖z‖ at hz
    have hzH : R₀ ≤ ‖qrQuad K θ c z‖ := qrQuad_mem_exteriorSet hK θ hz
    have hval : xFix.val ⟨z, hz⟩ = (bottcherOp hK θ c xFix).val ⟨z, hz⟩ :=
      congrFun (congrArg WeightedC1.val hxFix_fp.symm) ⟨z, hz⟩
    conv_lhs => rw [extendExterior_of_mem _ hz, hval]
    simp only [bottcherOp, bottcherOpNum, bottcherOpDenom]
    rw [extendExterior_of_mem _ hzH, extendExterior_of_mem _ hz]
  · intro z hz; change R₀ ≤ ‖z‖ at hz
    rw [extendExterior_of_mem _ hz]; rw [Metric.mem_closedBall, dist_comm] at hxFix_mem
    simpa [zeroWeightedC1] using (dist_weightedC1_le_iff.mp hxFix_mem ⟨z, hz⟩).1
  · intro z hz; have hzR₀ : R₀ < ‖z‖ := hz
    have hzpos : 0 < ‖z‖ := lt_trans (by linarith [innerRadius_gt_four hK c]) hzR₀
    rw [(xFix.hasFDerivAt_open z hzR₀).fderiv]
    rw [Metric.mem_closedBall, dist_comm] at hxFix_mem
    have hd : (K + 1)⁻¹ * (‖z‖ ^ 2 * ‖xFix.deriv ⟨z, hzR₀.le⟩‖) ≤ B := by
      simpa [zeroWeightedC1] using (dist_weightedC1_le_iff.mp hxFix_mem ⟨z, hzR₀.le⟩).2
    rw [inv_mul_le_iff₀ (by linarith : 0 < K + 1)] at hd
    exact (le_div_iff₀' (sq_pos_of_pos hzpos)).mpr hd
  · change ContDiffOn ℝ (0 + 1) (extendExterior R₀ xFix.val) (ExteriorOpen R₀)
    rw [contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_lt continuous_const continuous_norm)]
    refine ⟨fun z hz ↦ (xFix.hasFDerivAt_open z hz).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr (xFix.continuousOn_deriv.congr fun z hz ↦ ?_)⟩
    rw [extendDeriv_of_mem _ hz.le, (xFix.hasFDerivAt_open z hz).fderiv]

end Papers.arxiv_2408_11256
