module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoxi Liu, Mattia Magnabosco, Yicheng Xia,
   "On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$",
   arXiv:2410.22576 (v1), https://arxiv.org/abs/2410.22576v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22576.PartitionExample

/-!
# Remark 5.3: Partition Cylinder-Like Proof and Non-Vacuity Witnesses

This module completes the formalization of the $\mathbb{R}^3$ example of Remark 5.3 in
`arXiv:2410.22576v1` (`main.tex` lines 678–692) and verifies joint non-vacuity of the main
existence theorems on non-degenerate branching norms.

## Main declarations

- **`isPartitionCylinderLike_of_compl_strictConvexitySet`**: reduction showing that
  `IsPartitionCylinderLike A g` only needs to be checked on `(strictConvexitySet g)ᶜ`.
- **`normK2` cone-face classification**: explicit characterization of the linear functionals
  attaining `normK2 w`, showing that every pair `(u, v)` with midpoint equality lies in a common
  closed face-cone `Q_2`, `Q_4`, `coneSecPos k`, or `coneSecNeg k`.
- **`isPartitionCylinderLike_partitionExampleNorm`**: proof that `partitionExampleNorm` satisfies
  `IsPartitionCylinderLike partitionSets partitionExampleNorm` despite not being cylinder-like
  (`not_isCylinderLike_partitionExampleNorm`).
- **Non-vacuity witnesses**: `nonvacuity_partitionExample_remark_5_3`,
  `nonvacuity_cylinderSeminormR3_theorem_5_1_and_corollary_5_2`,
  `nonvacuity_normSeminorm_corollary_2_4_and_2_5`, and `nonvacuity_crystallineSeminorm_example_3_7`.

## Source correspondence

- **Section 3 (`main.tex` lines 335–351, Remark 3.3)**: partition analog
  `isPartitionCylinderLike_of_compl_strictConvexitySet`.
- **Section 5 (`main.tex` lines 678–692, Remark 5.3)**:
  `isPartitionCylinderLike_partitionExampleNorm` and `nonvacuity_partitionExample_remark_5_3`.
- **Sections 2, 3, 5 (`main.tex` lines 290–310, 525–539, 582–675)**: joint non-vacuity witnesses for
  Corollaries 2.4–2.5, Examples 3.6–3.7, Theorem 5.1, and Corollary 5.2.

## Formalization Notes

- None (`nonvacuity_cylinderSeminormR3_theorem_5_1_and_corollary_5_2` uses compactly supported
  ball marginals with finite second moments, satisfying the repaired hypotheses of Section 5).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22576

/-! ### 1. Remark 3.3 Reduction for `IsPartitionCylinderLike` -/

/-- Partition-relative reduction to $(H_g)^c$: to prove `IsPartitionCylinderLike A g`, it suffices
to verify the partition-relative local directional inequalities at pairs
$(\bar{x}, \bar{y}) \in H_g^c$. -/
theorem isPartitionCylinderLike_of_compl_strictConvexitySet {N : ℕ}
    {A : ℕ → Set (Euclid N)} {g : Euclid N → ℝ}
    (hcvx : ConvexOn ℝ univ g) (hnn : ∀ x, 0 ≤ g x)
    (hmeas : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Function.onFun Disjoint A))
    (hiUnion : (⋃ i, A i) = univ)
    (hcompl : ∀ (i j : ℕ) (xbar : Euclid N), xbar ∈ A i →
      ∀ (ybar : Euclid N), ybar ∈ A j → xbar ≠ ybar → g xbar = g ybar →
      (xbar, ybar) ∈ (strictConvexitySet g)ᶜ →
      ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        (∀ x ∈ Metric.ball xbar δ ∩ A i, g (x - ε • (xbar - ybar)) ≤ g x) ∧
        (∀ y ∈ Metric.ball ybar δ ∩ A j, g (y + ε • (xbar - ybar)) ≤ g y)) :
    IsPartitionCylinderLike A g where
  convexOn := hcvx
  nonneg := hnn
  measurableSet_piece := hmeas
  pairwise_disjoint := hdisj
  iUnion_eq_univ := hiUnion
  exists_eps_delta i j xbar hxbar ybar hybar hne heq := by
    by_cases hH : (xbar, ybar) ∈ strictConvexitySet g
    · have hcont : Continuous g := continuous_of_convexOn_univ hcvx
      let ε : ℝ := 1 / 2
      have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hx_lt : g (xbar - ε • (xbar - ybar)) < g xbar := by
        have h1 := (mk_mem_strictConvexitySet_iff.mp hH) (1 - ε)
          ⟨by linarith [hε.2], by linarith [hε.1]⟩
        have hcomb : (1 - ε) • xbar + (1 - (1 - ε)) • ybar = xbar - ε • (xbar - ybar) := by
          rw [sub_sub_cancel, sub_smul, smul_sub, one_smul]; abel
        rw [hcomb, heq] at h1
        linarith
      have hy_lt : g (ybar + ε • (xbar - ybar)) < g ybar := by
        have h2 := (mk_mem_strictConvexitySet_iff.mp hH) ε hε
        have hcomb : ε • xbar + (1 - ε) • ybar = ybar + ε • (xbar - ybar) := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [hcomb, heq] at h2
        linarith
      have hopen_x : IsOpen {z : Euclid N | g (z - ε • (xbar - ybar)) < g z} :=
        isOpen_lt (hcont.comp (continuous_id.sub continuous_const)) hcont
      have hopen_y : IsOpen {z : Euclid N | g (z + ε • (xbar - ybar)) < g z} :=
        isOpen_lt (hcont.comp (continuous_id.add continuous_const)) hcont
      obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.isOpen_iff.mp hopen_x xbar hx_lt
      obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.isOpen_iff.mp hopen_y ybar hy_lt
      refine ⟨ε, hε.1, min δ₁ δ₂, lt_min hδ₁0 hδ₂0, ?_, ?_⟩
      · exact fun x hx ↦ (hδ₁ (Metric.ball_subset_ball (min_le_left _ _) hx.1)).le
      · exact fun y hy ↦ (hδ₂ (Metric.ball_subset_ball (min_le_right _ _) hy.1)).le
    · exact hcompl i j xbar hxbar ybar hybar hne heq hH

/-! ### 2. Face Structure of `normK2` -/

private lemma uVecR2_ofLp_zero_bounds (k : ℕ) :
    0 < (uVecR2 k).ofLp 0 ∧ (uVecR2 k).ofLp 0 < 1 := by
  have hc0 : 0 < Real.cos (partAlpha k) := by
    rw [partAlpha_eq_three_partBeta]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [partBeta_pos k, Real.pi_pos],
      by linarith [partBeta_le_pi_div_eight k, Real.pi_pos]⟩
  have hlt : Real.cos (partAlpha k) < Real.cos (partBeta k) := by
    rw [partAlpha_eq_three_partBeta]
    exact Real.strictAntiOn_cos
      ⟨(partBeta_pos k).le, by linarith [partBeta_le_pi_div_eight k, Real.pi_pos]⟩
      ⟨by linarith [partBeta_pos k], by linarith [partBeta_le_pi_div_eight k, Real.pi_pos]⟩
      (by linarith [partBeta_pos k])
  have hcos_pos := cos_partBeta_pos k
  have hu0 : (uVecR2 k).ofLp 0 = Real.cos (partAlpha k) / Real.cos (partBeta k) := by
    rw [uVecR2_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]; rfl
  rw [hu0]
  exact ⟨div_pos hc0 hcos_pos, (div_lt_one hcos_pos).mpr hlt⟩

private lemma uVecR2_ofLp_one_bounds (k : ℕ) :
    0 < (uVecR2 k).ofLp 1 ∧ (uVecR2 k).ofLp 1 ≤ 1 := by
  have hs0 : 0 < Real.sin (partAlpha k) := by
    rw [partAlpha_eq_three_partBeta]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity [partBeta_pos k])
      (by linarith [partBeta_le_pi_div_eight k, Real.pi_pos])
  have hle_pi_div_two : Real.pi / 2 - partBeta k ≤ Real.pi / 2 := by
    linarith [partBeta_pos k]
  have halpha_le : partAlpha k ≤ Real.pi / 2 - partBeta k := by
    rw [partAlpha_eq_three_partBeta]
    linarith [partBeta_le_pi_div_eight k]
  have hle : Real.sin (partAlpha k) ≤ Real.cos (partBeta k) := by
    have hsin := Real.strictMonoOn_sin.monotoneOn
      ⟨by rw [partAlpha_eq_three_partBeta]; linarith [partBeta_pos k, Real.pi_pos],
        halpha_le.trans hle_pi_div_two⟩
      ⟨by linarith [partBeta_le_pi_div_eight k, Real.pi_pos], hle_pi_div_two⟩ halpha_le
    rwa [Real.sin_pi_div_two_sub] at hsin
  have hcos_pos := cos_partBeta_pos k
  have hu1 : (uVecR2 k).ofLp 1 = Real.sin (partAlpha k) / Real.cos (partBeta k) := by
    rw [uVecR2_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]; rfl
  rw [hu1]
  exact ⟨div_pos hs0 hcos_pos, (div_le_one hcos_pos).mpr hle⟩

private lemma uVecR2_zero_ofLp_one : (uVecR2 0).ofLp 1 = 1 := by
  have ha : partAlpha 0 = Real.pi / 2 - partBeta 0 := by
    rw [partAlpha_def, partBeta_def]; ring
  rw [uVecR2_def, PiLp.smul_apply, smul_eq_mul]
  change (Real.cos (partBeta 0))⁻¹ * Real.sin (partAlpha 0) = 1
  rw [ha, Real.sin_pi_div_two_sub, inv_mul_cancel₀ (cos_partBeta_pos 0).ne']

private lemma abs_ofLp_zero_le_normK2 (w : Euclid 2) : |w.ofLp 0| ≤ normK2 w := by
  have hlim_u : Tendsto uVecR2 atTop (𝓝 (WithLp.toLp 2 ![1, 0])) := by
    have hβ : Tendsto partBeta atTop (𝓝 0) := by
      have heq : partBeta = fun k : ℕ ↦ (Real.pi / 2 ^ (k + 1)) / 4 := by
        ext k; rw [partBeta_def, show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
      rw [heq]
      simpa using tendsto_pi_div_two_pow.div_const 4
    have hα : Tendsto partAlpha atTop (𝓝 0) := by
      have heq : partAlpha = fun k : ℕ ↦ 3 * partBeta k := funext partAlpha_eq_three_partBeta
      rw [heq]; simpa using tendsto_const_nhds.mul hβ
    have hcβ : Tendsto (fun k : ℕ ↦ (Real.cos (partBeta k))⁻¹) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.cos_zero] using
        ((Real.continuous_cos.tendsto 0).comp hβ).inv₀ (by simp [Real.cos_zero])
    have hcα : Tendsto (fun k : ℕ ↦ Real.cos (partAlpha k)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hα
    have hsα : Tendsto (fun k : ℕ ↦ Real.sin (partAlpha k)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sin_zero] using (Real.continuous_sin.tendsto 0).comp hα
    have hpi : Tendsto (fun k : ℕ ↦ ![Real.cos (partAlpha k), Real.sin (partAlpha k)]) atTop
        (𝓝 ![1, 0]) := tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> simpa using ‹_›
    have hvec : Tendsto (fun k : ℕ ↦
        (WithLp.toLp 2 ![Real.cos (partAlpha k), Real.sin (partAlpha k)] : Euclid 2)) atTop
        (𝓝 (WithLp.toLp 2 ![1, 0])) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hpi
    have hsm := hcβ.smul hvec
    simpa only [one_smul] using hsm.congr fun k ↦ (uVecR2_def k).symm
  have hlim_in : Tendsto (fun k : ℕ ↦ |⟪uVecR2 k, w⟫|) atTop
      (𝓝 |⟪(WithLp.toLp 2 ![1, 0] : Euclid 2), w⟫|) :=
    ((continuous_id.inner continuous_const).abs.tendsto _).comp hlim_u
  have hin_eq : ⟪(WithLp.toLp 2 ![1, 0] : Euclid 2), w⟫ = w.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  rw [hin_eq] at hlim_in
  exact le_of_tendsto hlim_in (Eventually.of_forall fun k ↦ abs_inner_uVecR2_le_normK2 k w)

private lemma normK2_eq_neg_add_of_Q2 {w : Euclid 2}
    (hw0 : w.ofLp 0 ≤ 0) (hw1 : 0 ≤ w.ofLp 1) :
    normK2 w = -w.ofLp 0 + w.ofLp 1 := by
  refine le_antisymm ?_ ?_
  · rw [normK2_apply]
    refine max_le ?_ (ciSup_le fun k ↦ ?_)
    · rw [abs_le]; constructor <;> linarith
    · obtain ⟨hu0a, hu0b⟩ := uVecR2_ofLp_zero_bounds k
      obtain ⟨hu1a, hu1b⟩ := uVecR2_ofLp_one_bounds k
      have hin : ⟪uVecR2 k, w⟫ = (uVecR2 k).ofLp 0 * w.ofLp 0 + (uVecR2 k).ofLp 1 * w.ofLp 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
      rw [hin, abs_le]
      constructor <;> nlinarith
  · calc -w.ofLp 0 + w.ofLp 1 = |w.ofLp 0 - w.ofLp 1| := by
          rw [abs_of_nonpos (by linarith)]; ring
      _ ≤ normK2 w := abs_sub_le_normK2 w

private lemma normK2_eq_sub_of_Q4 {w : Euclid 2}
    (hw0 : 0 ≤ w.ofLp 0) (hw1 : w.ofLp 1 ≤ 0) :
    normK2 w = w.ofLp 0 - w.ofLp 1 := by
  have h := normK2_eq_neg_add_of_Q2 (w := -w) (by simpa using hw0) (by simpa using hw1)
  rw [map_neg_eq_map] at h
  simp only [PiLp.neg_apply, neg_neg] at h
  linarith

private lemma normK2_eq_neg_add_iff (w : Euclid 2) :
    -w.ofLp 0 + w.ofLp 1 = normK2 w ↔ w.ofLp 0 ≤ 0 ∧ 0 ≤ w.ofLp 1 := by
  refine ⟨fun heq ↦ ?_, fun ⟨h0, h1⟩ ↦ (normK2_eq_neg_add_of_Q2 h0 h1).symm⟩
  have hnn : 0 ≤ normK2 w := apply_nonneg normK2 w
  have hw0 : w.ofLp 0 ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hw1_pos : 0 < w.ofLp 1 := by linarith
    have hin : ⟪uVecR2 0, w⟫ = (uVecR2 0).ofLp 0 * w.ofLp 0 + w.ofLp 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [uVecR2_zero_ofLp_one]; ring
    have hle : ⟪uVecR2 0, w⟫ ≤ normK2 w :=
      (le_abs_self _).trans (abs_inner_uVecR2_le_normK2 0 w)
    have hgt : 0 < (uVecR2 0).ofLp 0 * w.ofLp 0 :=
      mul_pos (uVecR2_ofLp_zero_bounds 0).1 hpos
    linarith
  have hw1 : 0 ≤ w.ofLp 1 := by
    by_contra hneg; push Not at hneg
    have h0 : -w.ofLp 0 ≤ normK2 w := (neg_le_abs _).trans (abs_ofLp_zero_le_normK2 w)
    linarith
  exact ⟨hw0, hw1⟩

private lemma normK2_eq_sub_iff (w : Euclid 2) :
    w.ofLp 0 - w.ofLp 1 = normK2 w ↔ 0 ≤ w.ofLp 0 ∧ w.ofLp 1 ≤ 0 := by
  have h := normK2_eq_neg_add_iff (-w)
  rw [map_neg_eq_map] at h
  simp only [PiLp.neg_apply, neg_neg, Left.neg_nonpos_iff, Left.nonneg_neg_iff] at h
  rwa [← sub_eq_add_neg] at h

private lemma normK2_eq_ofLp_zero_iff (w : Euclid 2) :
    w.ofLp 0 = normK2 w ↔ 0 ≤ w.ofLp 0 ∧ w.ofLp 1 = 0 := by
  refine ⟨fun heq ↦ ?_, fun ⟨h0, h1⟩ ↦ by
    have := normK2_eq_sub_of_Q4 h0 h1.le; linarith⟩
  have hw0 : 0 ≤ w.ofLp 0 := by linarith [apply_nonneg normK2 w]
  refine ⟨hw0, ?_⟩
  rcases lt_trichotomy (w.ofLp 1) 0 with h1 | h1 | h1
  · have := abs_sub_le_normK2 w
    have habs : w.ofLp 0 - w.ofLp 1 ≤ |w.ofLp 0 - w.ofLp 1| := le_abs_self _
    linarith
  · exact h1
  · exfalso
    have hβ : Tendsto partBeta atTop (𝓝 0) := by
      have heq' : partBeta = fun k : ℕ ↦ (Real.pi / 2 ^ (k + 1)) / 4 := by
        ext k; rw [partBeta_def, show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
      rw [heq']; simpa using tendsto_pi_div_two_pow.div_const 4
    have hs : Tendsto (fun k : ℕ ↦ 2 * Real.sin (partBeta k) * w.ofLp 0) atTop (𝓝 0) := by
      have hs0 := (Real.continuous_sin.tendsto 0).comp hβ
      simpa [Real.sin_zero] using (tendsto_const_nhds.mul hs0).mul tendsto_const_nhds
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hs.eventually (gt_mem_nhds h1))
    have hlt := hk k le_rfl
    have hsin_le : Real.sin (2 * partBeta k) ≤ Real.sin (3 * partBeta k) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [partBeta_pos k, Real.pi_pos],
          by linarith [partBeta_le_pi_div_eight k, Real.pi_pos]⟩
        ⟨by linarith [partBeta_pos k, Real.pi_pos],
          by linarith [partBeta_le_pi_div_eight k, Real.pi_pos]⟩
        (by linarith [partBeta_pos k])
    have hsin3_pos : 0 < Real.sin (3 * partBeta k) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity [partBeta_pos k])
        (by linarith [partBeta_le_pi_div_eight k, Real.pi_pos])
    have hsin_pos : 0 < Real.sin (partBeta k) :=
      Real.sin_pos_of_pos_of_lt_pi (partBeta_pos k)
        (by linarith [partBeta_le_pi_div_eight k, Real.pi_pos])
    have hcos_sub : Real.cos (partBeta k) - Real.cos (3 * partBeta k) =
        2 * Real.sin (2 * partBeta k) * Real.sin (partBeta k) := by
      have h := Real.cos_sub_cos (partBeta k) (3 * partBeta k)
      have ha1 : (partBeta k + 3 * partBeta k) / 2 = 2 * partBeta k := by ring
      have ha2 : (partBeta k - 3 * partBeta k) / 2 = -partBeta k := by ring
      rw [ha1, ha2, Real.sin_neg] at h; linarith
    have hdiff_lt : (Real.cos (partBeta k) - Real.cos (3 * partBeta k)) * w.ofLp 0 <
        Real.sin (3 * partBeta k) * w.ofLp 1 := by
      have h1' : 2 * Real.sin (2 * partBeta k) * Real.sin (partBeta k) * w.ofLp 0 ≤
          Real.sin (3 * partBeta k) * (2 * Real.sin (partBeta k) * w.ofLp 0) := by
        have hmul := mul_le_mul_of_nonneg_right hsin_le (mul_nonneg hsin_pos.le hw0)
        linarith
      have h2' : Real.sin (3 * partBeta k) * (2 * Real.sin (partBeta k) * w.ofLp 0) <
          Real.sin (3 * partBeta k) * w.ofLp 1 := mul_lt_mul_of_pos_left hlt hsin3_pos
      rw [hcos_sub]; linarith
    have hin : w.ofLp 0 < ⟪uVecR2 k, w⟫ := by
      have hu0 : (uVecR2 k).ofLp 0 = Real.cos (3 * partBeta k) / Real.cos (partBeta k) := by
        rw [uVecR2_def, PiLp.smul_apply, smul_eq_mul, partAlpha_eq_three_partBeta, div_eq_inv_mul]
        rfl
      have hu1 : (uVecR2 k).ofLp 1 = Real.sin (3 * partBeta k) / Real.cos (partBeta k) := by
        rw [uVecR2_def, PiLp.smul_apply, smul_eq_mul, partAlpha_eq_three_partBeta, div_eq_inv_mul]
        rfl
      have hprod : ⟪uVecR2 k, w⟫ = (uVecR2 k).ofLp 0 * w.ofLp 0 + (uVecR2 k).ofLp 1 * w.ofLp 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
      rw [hprod, hu0, hu1, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        lt_div_iff₀ (cos_partBeta_pos k)]
      linarith
    have hle := (le_abs_self _).trans (abs_inner_uVecR2_le_normK2 k w)
    linarith

private lemma normK2_eq_neg_ofLp_zero_iff (w : Euclid 2) :
    -w.ofLp 0 = normK2 w ↔ w.ofLp 0 ≤ 0 ∧ w.ofLp 1 = 0 := by
  have h := normK2_eq_ofLp_zero_iff (-w)
  rw [map_neg_eq_map] at h
  simpa using h

/-- Closed $k$-th positive sector cone $C_{S_k^+} = \overline{S_k^+}$. -/
private def coneSecPos (k : ℕ) : Set (Euclid 2) :=
  {w : Euclid 2 | 0 ≤ det2 w (genVecR2 k) ∧ 0 ≤ det2 (genVecR2 (k + 1)) w}

/-- Closed $k$-th negative sector cone $C_{S_k^-} = -C_{S_k^+}$. -/
private def coneSecNeg (k : ℕ) : Set (Euclid 2) :=
  {w : Euclid 2 | 0 ≤ det2 (genVecR2 k) w ∧ 0 ≤ det2 w (genVecR2 (k + 1))}

private lemma mem_coneSecNeg_iff (k : ℕ) (w : Euclid 2) :
    w ∈ coneSecNeg k ↔ -w ∈ coneSecPos k := by
  simp only [coneSecNeg, coneSecPos, mem_ofPred_eq, det2_apply, PiLp.neg_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma zero_mem_coneSecPos (k : ℕ) : (0 : Euclid 2) ∈ coneSecPos k := by
  simp [coneSecPos]

private lemma det2_smul_left (c : ℝ) (u v : Euclid 2) :
    det2 (c • u) v = c * det2 u v := by
  simp [det2_apply]; ring

private lemma det2_smul_right (c : ℝ) (u v : Euclid 2) :
    det2 u (c • v) = c * det2 u v := by
  simp [det2_apply]; ring

private lemma det2_self (u : Euclid 2) : det2 u u = 0 := by
  simp [det2_apply]; ring

private lemma normK2_eq_inner_of_mem_coneSecPos {k : ℕ} {w : Euclid 2}
    (hw : w ∈ coneSecPos k) : normK2 w = ⟪uVecR2 k, w⟫ := by
  let D : ℝ := det2 (genVecR2 (k + 1)) (genVecR2 k)
  have hD : 0 < D := det2_genVecR2_succ_self k
  let a : ℝ := det2 w (genVecR2 k) / D
  let b : ℝ := det2 (genVecR2 (k + 1)) w / D
  have ha : 0 ≤ a := div_nonneg hw.1 hD.le
  have hb : 0 ≤ b := div_nonneg hw.2 hD.le
  have hdec : w = a • genVecR2 (k + 1) + b • genVecR2 k := det2_decomp k w
  have hin : ⟪uVecR2 k, w⟫ = a + b := by
    conv_lhs => rw [hdec]
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      inner_uVecR2_genVecR2_succ k, inner_uVecR2_genVecR2_self k]
    ring
  have hle : normK2 w ≤ a + b := by
    calc normK2 w = normK2 (a • genVecR2 (k + 1) + b • genVecR2 k) := by rw [← hdec]
      _ ≤ normK2 (a • genVecR2 (k + 1)) + normK2 (b • genVecR2 k) := map_add_le_add normK2 _ _
      _ = a * normK2 (genVecR2 (k + 1)) + b * normK2 (genVecR2 k) := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a + b := by rw [normK2_genVecR2, normK2_genVecR2]; ring
  exact le_antisymm (hle.trans_eq hin.symm) ((le_abs_self _).trans (abs_inner_uVecR2_le_normK2 k w))

private lemma normK2_eq_neg_inner_of_mem_coneSecNeg {k : ℕ} {w : Euclid 2}
    (hw : w ∈ coneSecNeg k) : normK2 w = -⟪uVecR2 k, w⟫ := by
  have h := normK2_eq_inner_of_mem_coneSecPos ((mem_coneSecNeg_iff k w).mp hw)
  rwa [map_neg_eq_map, inner_neg_right] at h

private lemma normK2_eq_inner_iff (k : ℕ) (w : Euclid 2) :
    ⟪uVecR2 k, w⟫ = normK2 w ↔ w ∈ coneSecPos k := by
  refine ⟨fun heq ↦ ?_, fun hw ↦ (normK2_eq_inner_of_mem_coneSecPos hw).symm⟩
  by_cases hw0 : w = 0
  · rw [hw0]; exact zero_mem_coneSecPos k
  have huniv := iUnion_pieceR2_eq_univ ▸ mem_univ w
  obtain ⟨p, hp⟩ := mem_iUnion.mp huniv
  obtain ⟨hu0a, hu0b⟩ := uVecR2_ofLp_zero_bounds k
  obtain ⟨hu1a, hu1b⟩ := uVecR2_ofLp_one_bounds k
  have hin : ⟪uVecR2 k, w⟫ = (uVecR2 k).ofLp 0 * w.ofLp 0 + (uVecR2 k).ofLp 1 * w.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
  rcases pieceR2_mem_bounds hp with
      ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ |
      ⟨rfl, ha0, ha1⟩ | ⟨ha0, ha1, j, rfl | rfl⟩ | ⟨ha0, ha1, _⟩
  · exfalso; exact hw0 (by ext i; fin_cases i <;> assumption)
  · exfalso; have hnorm := normK2_eq_neg_add_of_Q2 ha0.le ha1.le; nlinarith
  · exfalso; have hnorm := normK2_eq_sub_of_Q4 ha0.le ha1.le; nlinarith
  · exfalso; have hnorm := normK2_eq_sub_of_Q4 ha0.le ha1.le; nlinarith
  · exfalso; have hnn := apply_nonneg normK2 w; nlinarith
  · obtain ⟨hsm, hr⟩ := mem_pieceR2_rayPos_eq_smul hp
    have hin1 : ⟪uVecR2 k, genVecR2 j⟫ = 1 := by
      have h1 : ⟪uVecR2 k, w⟫ = ⟪genVecR2 j, w⟫ * ⟪uVecR2 k, genVecR2 j⟫ := by
        conv_lhs => rw [hsm]; rw [inner_smul_right]
      have h2 : normK2 w = ⟪genVecR2 j, w⟫ := by
        conv_lhs => rw [hsm]
        rw [map_smul_eq_mul, Real.norm_of_nonneg hr.le, normK2_genVecR2, mul_one]
      nlinarith
    have hj : j = k ∨ j = k + 1 := by
      by_contra hnot; push Not at hnot
      linarith [inner_uVecR2_genVecR2_lt_one hnot.1 hnot.2]
    rcases hj with rfl | rfl
    · rw [hsm]
      exact ⟨by rw [det2_smul_left, det2_self, mul_zero],
        by rw [det2_smul_right]; exact mul_nonneg hr.le (det2_genVecR2_succ_self j).le⟩
    · rw [hsm]
      exact ⟨by rw [det2_smul_left]; exact mul_nonneg hr.le (det2_genVecR2_succ_self k).le,
        by rw [det2_smul_right, det2_self, mul_zero]⟩
  · have hsec := hp
    rw [pieceR2_secPos] at hsec
    let D : ℝ := det2 (genVecR2 (j + 1)) (genVecR2 j)
    have hD : 0 < D := det2_genVecR2_succ_self j
    let a : ℝ := det2 w (genVecR2 j) / D
    let b : ℝ := det2 (genVecR2 (j + 1)) w / D
    have ha : 0 < a := div_pos hsec.1 hD
    have hb : 0 < b := div_pos hsec.2 hD
    have hdec : w = a • genVecR2 (j + 1) + b • genVecR2 j := det2_decomp j w
    have hmem_j : w ∈ coneSecPos j := ⟨hsec.1.le, hsec.2.le⟩
    have hnorm : normK2 w = a + b := by
      rw [normK2_eq_inner_of_mem_coneSecPos hmem_j]
      conv_lhs => rw [hdec]
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        inner_uVecR2_genVecR2_succ j, inner_uVecR2_genVecR2_self j]
      ring
    have hle_j : ⟪uVecR2 k, genVecR2 j⟫ ≤ 1 := by
      have h1 := (le_abs_self _).trans (abs_inner_uVecR2_le_normK2 k (genVecR2 j))
      rwa [normK2_genVecR2] at h1
    have hle_j1 : ⟪uVecR2 k, genVecR2 (j + 1)⟫ ≤ 1 := by
      have h1 := (le_abs_self _).trans (abs_inner_uVecR2_le_normK2 k (genVecR2 (j + 1)))
      rwa [normK2_genVecR2] at h1
    have hin_k : ⟪uVecR2 k, w⟫ =
        a * ⟪uVecR2 k, genVecR2 (j + 1)⟫ + b * ⟪uVecR2 k, genVecR2 j⟫ := by
      conv_lhs => rw [hdec]; rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hjk : j = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt1 := inner_uVecR2_genVecR2_lt_one (k := k) (j := j) (by omega) (by omega)
        nlinarith
      · have hlt2 := inner_uVecR2_genVecR2_lt_one (k := k) (j := j + 1) (by omega) (by omega)
        nlinarith
    subst hjk
    exact hmem_j
  · exfalso
    have hnn := apply_nonneg normK2 w
    have hneg_lt : ⟪uVecR2 k, w⟫ < 0 := by nlinarith
    linarith

private lemma normK2_eq_neg_inner_iff (k : ℕ) (w : Euclid 2) :
    -⟪uVecR2 k, w⟫ = normK2 w ↔ w ∈ coneSecNeg k := by
  have h := normK2_eq_inner_iff k (-w)
  rw [inner_neg_right, map_neg_eq_map, ← mem_coneSecNeg_iff] at h
  exact h

/-- Any pair `(u, v)` with midpoint equality for `normK2` lies in a common closed face-cone of
`Q_2`, `Q_4`, `coneSecPos k`, or `coneSecNeg k`. -/
private lemma common_cone_of_midpoint_normK2 {u v : Euclid 2}
    (heq : normK2 ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
      (1 / 2 : ℝ) * normK2 u + (1 / 2 : ℝ) * normK2 v) :
    (u.ofLp 0 ≤ 0 ∧ 0 ≤ u.ofLp 1 ∧ v.ofLp 0 ≤ 0 ∧ 0 ≤ v.ofLp 1) ∨
    (0 ≤ u.ofLp 0 ∧ u.ofLp 1 ≤ 0 ∧ 0 ≤ v.ofLp 0 ∧ v.ofLp 1 ≤ 0) ∨
    (∃ k : ℕ, u ∈ coneSecPos k ∧ v ∈ coneSecPos k) ∨
    (∃ k : ℕ, u ∈ coneSecNeg k ∧ v ∈ coneSecNeg k) := by
  let m : Euclid 2 := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have hm_lin : ∀ ℓ : Euclid 2 →L[ℝ] ℝ, (∀ w, ℓ w ≤ normK2 w) → ℓ m = normK2 m →
      ℓ u = normK2 u ∧ ℓ v = normK2 v := by
    intro ℓ hle hmeq
    have hu := hle u; have hv := hle v
    have hmap : ℓ m = (1 / 2 : ℝ) * ℓ u + (1 / 2 : ℝ) * ℓ v := by
      dsimp [m]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [heq, hmap] at hmeq
    exact ⟨by linarith, by linarith⟩
  have hdiff_le : ∀ w : Euclid 2, ⟪diffVecR2, w⟫ ≤ normK2 w := fun w ↦
    (le_abs_self _).trans (by rw [inner_diffVecR2]; exact abs_sub_le_normK2 w)
  have hneg_diff_le : ∀ w : Euclid 2, -⟪diffVecR2, w⟫ ≤ normK2 w := fun w ↦
    (neg_le_abs _).trans (by rw [inner_diffVecR2]; exact abs_sub_le_normK2 w)
  have hu_le (k : ℕ) : ∀ w : Euclid 2, ⟪uVecR2 k, w⟫ ≤ normK2 w := fun w ↦
    (le_abs_self _).trans (abs_inner_uVecR2_le_normK2 k w)
  have hneg_u_le (k : ℕ) : ∀ w : Euclid 2, -⟪uVecR2 k, w⟫ ≤ normK2 w := fun w ↦
    (neg_le_abs _).trans (abs_inner_uVecR2_le_normK2 k w)
  have huniv := iUnion_pieceR2_eq_univ ▸ mem_univ m
  obtain ⟨p, hp⟩ := mem_iUnion.mp huniv
  rcases pieceR2_mem_bounds hp with
      ⟨rfl, hm0, hm1⟩ | ⟨rfl, hm0, hm1⟩ | ⟨rfl, hm0, hm1⟩ | ⟨rfl, hm0, hm1⟩ |
      ⟨rfl, hm0, hm1⟩ | ⟨hm0, hm1, k, rfl | rfl⟩ | ⟨hm0, hm1, k, rfl | rfl⟩
  · have hmz : m = 0 := by ext i; fin_cases i <;> assumption
    change normK2 m = (1 / 2 : ℝ) * normK2 u + (1 / 2 : ℝ) * normK2 v at heq
    rw [hmz, map_zero] at heq
    have hu0 : normK2 u = 0 := le_antisymm (by linarith [apply_nonneg normK2 v]) (apply_nonneg _ _)
    have hv0 : normK2 v = 0 := le_antisymm (by linarith [apply_nonneg normK2 u]) (apply_nonneg _ _)
    have huz := (isNormSeminorm_iff.mp isNormSeminorm_normK2) u hu0
    have hvz := (isNormSeminorm_iff.mp isNormSeminorm_normK2) v hv0
    exact Or.inl (by simp [huz, hvz])
  · have hmeq : (-innerSL ℝ diffVecR2) m = normK2 m := by
      change -⟪diffVecR2, m⟫ = normK2 m
      rw [inner_diffVecR2, normK2_eq_neg_add_of_Q2 hm0.le hm1.le]; ring
    have hpair := hm_lin (-innerSL ℝ diffVecR2)
      (fun w ↦ by change -⟪diffVecR2, w⟫ ≤ normK2 w; exact hneg_diff_le w) hmeq
    change -⟪diffVecR2, u⟫ = normK2 u ∧ -⟪diffVecR2, v⟫ = normK2 v at hpair
    rw [inner_diffVecR2, inner_diffVecR2] at hpair
    have huQ2 := (normK2_eq_neg_add_iff u).mp (by linarith [hpair.1])
    have hvQ2 := (normK2_eq_neg_add_iff v).mp (by linarith [hpair.2])
    exact Or.inl ⟨huQ2.1, huQ2.2, hvQ2.1, hvQ2.2⟩
  · have hmeq : (innerSL ℝ diffVecR2) m = normK2 m := by
      change ⟪diffVecR2, m⟫ = normK2 m
      rw [inner_diffVecR2, normK2_eq_sub_of_Q4 hm0.le hm1.le]
    have hpair := hm_lin (innerSL ℝ diffVecR2)
      (fun w ↦ by change ⟪diffVecR2, w⟫ ≤ normK2 w; exact hdiff_le w) hmeq
    change ⟪diffVecR2, u⟫ = normK2 u ∧ ⟪diffVecR2, v⟫ = normK2 v at hpair
    rw [inner_diffVecR2, inner_diffVecR2] at hpair
    have huQ4 := (normK2_eq_sub_iff u).mp hpair.1
    have hvQ4 := (normK2_eq_sub_iff v).mp hpair.2
    exact Or.inr (Or.inl ⟨huQ4.1, huQ4.2, hvQ4.1, hvQ4.2⟩)
  · have hm_eq : m.ofLp 0 = normK2 m := by linarith [normK2_eq_sub_of_Q4 hm0.le hm1.le]
    have he0_le : ∀ w : Euclid 2, w.ofLp 0 ≤ normK2 w := fun w ↦
      (le_abs_self _).trans (abs_ofLp_zero_le_normK2 w)
    have hmap : m.ofLp 0 = (1 / 2 : ℝ) * u.ofLp 0 + (1 / 2 : ℝ) * v.ofLp 0 := by
      dsimp [m]
    have hu_eq : u.ofLp 0 = normK2 u := by linarith [he0_le u, he0_le v]
    have hv_eq : v.ofLp 0 = normK2 v := by linarith [he0_le u, he0_le v]
    have huH := (normK2_eq_ofLp_zero_iff u).mp hu_eq
    have hvH := (normK2_eq_ofLp_zero_iff v).mp hv_eq
    exact Or.inr (Or.inl ⟨huH.1, huH.2.le, hvH.1, hvH.2.le⟩)
  · have hm_eq : -m.ofLp 0 = normK2 m := by linarith [normK2_eq_neg_add_of_Q2 hm0.le hm1.ge]
    have he0_le : ∀ w : Euclid 2, -w.ofLp 0 ≤ normK2 w := fun w ↦
      (neg_le_abs _).trans (abs_ofLp_zero_le_normK2 w)
    have hmap : -m.ofLp 0 = (1 / 2 : ℝ) * (-u.ofLp 0) + (1 / 2 : ℝ) * (-v.ofLp 0) := by
      dsimp [m]; simp; ring
    have hu_eq : -u.ofLp 0 = normK2 u := by linarith [he0_le u, he0_le v]
    have hv_eq : -v.ofLp 0 = normK2 v := by linarith [he0_le u, he0_le v]
    have huH := (normK2_eq_neg_ofLp_zero_iff u).mp hu_eq
    have hvH := (normK2_eq_neg_ofLp_zero_iff v).mp hv_eq
    exact Or.inl ⟨huH.1, huH.2.symm.le, hvH.1, hvH.2.symm.le⟩
  · obtain ⟨hm_sm, hr⟩ := mem_pieceR2_rayPos_eq_smul hp
    have hm_cone : m ∈ coneSecPos k := by
      rw [hm_sm]
      exact ⟨by rw [det2_smul_left, det2_self, mul_zero],
        by rw [det2_smul_right]; exact mul_nonneg hr.le (det2_genVecR2_succ_self k).le⟩
    have hpair := hm_lin (innerSL ℝ (uVecR2 k))
      (fun w ↦ by change ⟪uVecR2 k, w⟫ ≤ normK2 w; exact hu_le k w)
      (by change ⟪uVecR2 k, m⟫ = normK2 m; exact (normK2_eq_inner_of_mem_coneSecPos hm_cone).symm)
    exact Or.inr (Or.inr (Or.inl ⟨k, (normK2_eq_inner_iff k u).mp hpair.1,
      (normK2_eq_inner_iff k v).mp hpair.2⟩))
  · have hm_cone : m ∈ coneSecPos k := by rw [pieceR2_secPos] at hp; exact ⟨hp.1.le, hp.2.le⟩
    have hpair := hm_lin (innerSL ℝ (uVecR2 k))
      (fun w ↦ by change ⟪uVecR2 k, w⟫ ≤ normK2 w; exact hu_le k w)
      (by change ⟪uVecR2 k, m⟫ = normK2 m; exact (normK2_eq_inner_of_mem_coneSecPos hm_cone).symm)
    exact Or.inr (Or.inr (Or.inl ⟨k, (normK2_eq_inner_iff k u).mp hpair.1,
      (normK2_eq_inner_iff k v).mp hpair.2⟩))
  · have hp' := mem_pieceR2_rayNeg_iff.mp hp
    obtain ⟨hm_sm, hr⟩ := mem_pieceR2_rayPos_eq_smul hp'
    have hm_cone : m ∈ coneSecNeg k := by
      rw [mem_coneSecNeg_iff, hm_sm]
      exact ⟨by rw [det2_smul_left, det2_self, mul_zero],
        by rw [det2_smul_right]; exact mul_nonneg hr.le (det2_genVecR2_succ_self k).le⟩
    have hmeq_neg : -⟪uVecR2 k, m⟫ = normK2 m :=
      (normK2_eq_neg_inner_iff k m).mpr hm_cone
    have hpair := hm_lin (-innerSL ℝ (uVecR2 k))
      (fun w ↦ by change -⟪uVecR2 k, w⟫ ≤ normK2 w; exact hneg_u_le k w)
      (by change -⟪uVecR2 k, m⟫ = normK2 m; exact hmeq_neg)
    exact Or.inr (Or.inr (Or.inr ⟨k, (normK2_eq_neg_inner_iff k u).mp hpair.1,
      (normK2_eq_neg_inner_iff k v).mp hpair.2⟩))
  · have hp' := mem_pieceR2_secNeg_iff.mp hp
    have hm_cone : m ∈ coneSecNeg k := by
      rw [mem_coneSecNeg_iff]; rw [pieceR2_secPos] at hp'; exact ⟨hp'.1.le, hp'.2.le⟩
    have hmeq_neg : -⟪uVecR2 k, m⟫ = normK2 m :=
      (normK2_eq_neg_inner_iff k m).mpr hm_cone
    have hpair := hm_lin (-innerSL ℝ (uVecR2 k))
      (fun w ↦ by change -⟪uVecR2 k, w⟫ ≤ normK2 w; exact hneg_u_le k w)
      (by change -⟪uVecR2 k, m⟫ = normK2 m; exact hmeq_neg)
    exact Or.inr (Or.inr (Or.inr ⟨k, (normK2_eq_neg_inner_iff k u).mp hpair.1,
      (normK2_eq_neg_inner_iff k v).mp hpair.2⟩))

/-! ### 3. Piece Stability and `isPartitionCylinderLike_partitionExampleNorm` -/

/-- Uniform linear-functional nonnegativity preservation under `- ε • (ubar - vbar)` when a
piece `P` forces `ℓ w = 0` everywhere on `P` whenever `ℓ ubar = 0`. -/
private lemma eventually_nonneg_sub_smul_on_piece {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ) {P : Set E} {ubar vbar : E}
    (hubar_nn : 0 ≤ ℓ ubar) (hvbar_nn : 0 ≤ ℓ vbar)
    (hzero : ℓ ubar = 0 → ∀ w ∈ P, ℓ w = 0) :
    ∃ ε₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ w ∈ Metric.ball ubar δ₀ ∩ P,
        0 ≤ ℓ (w - ε • (ubar - vbar)) := by
  rcases eq_or_lt_of_le hubar_nn with h0 | hpos
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun ε hε w hw ↦ ?_⟩
    rw [map_sub, map_smul, map_sub, hzero h0.symm w hw.2, h0.symm, zero_sub, zero_sub,
      smul_neg, neg_neg, smul_eq_mul]
    exact mul_nonneg hε.1.le hvbar_nn
  · have hopen : IsOpen {w : E | ℓ ubar / 2 < ℓ w} := isOpen_lt continuous_const ℓ.continuous
    obtain ⟨δ₀, hδ₀0, hδ₀⟩ := Metric.isOpen_iff.mp hopen ubar (show ℓ ubar / 2 < ℓ ubar by linarith)
    let M : ℝ := |ℓ (ubar - vbar)| + 1
    have hM : 0 < M := by dsimp [M]; positivity
    let ε₀ : ℝ := (ℓ ubar / 2) / M
    have hε₀0 : 0 < ε₀ := div_pos (half_pos hpos) hM
    refine ⟨ε₀, hε₀0, δ₀, hδ₀0, fun ε hε w hw ↦ ?_⟩
    have hw_gt : ℓ ubar / 2 < ℓ w := hδ₀ hw.1
    have hbound : ε * |ℓ (ubar - vbar)| ≤ ℓ ubar / 2 := by
      have h1 : ε * |ℓ (ubar - vbar)| ≤ ε * M :=
        mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hε.1.le
      have h2 : ε * M ≤ ε₀ * M := mul_le_mul_of_nonneg_right hε.2 hM.le
      have h3 : ε₀ * M = ℓ ubar / 2 := div_mul_cancel₀ _ hM.ne'
      linarith
    have hle : ε * ℓ (ubar - vbar) ≤ ε * |ℓ (ubar - vbar)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hε.1.le
    rw [map_sub, map_smul, smul_eq_mul]
    linarith

private lemma pieceR2_Q2_subset_and_zeros {p : ℕ} {ubar : Euclid 2}
    (hp : ubar ∈ pieceR2 p) (h0 : ubar.ofLp 0 ≤ 0) (h1 : 0 ≤ ubar.ofLp 1) :
    (∀ w ∈ pieceR2 p, w.ofLp 0 ≤ 0 ∧ 0 ≤ w.ofLp 1) ∧
    (ubar.ofLp 0 = 0 → ∀ w ∈ pieceR2 p, w.ofLp 0 = 0) ∧
    (ubar.ofLp 1 = 0 → ∀ w ∈ pieceR2 p, w.ofLp 1 = 0) := by
  rcases pieceR2_mem_bounds hp with
      ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ |
      ⟨rfl, ha0, ha1⟩ | ⟨ha0, ha1, k, rfl | rfl⟩ | ⟨ha0, ha1, _⟩
  · refine ⟨fun w hw ↦ ?_, fun _ w hw ↦ ?_, fun _ w hw ↦ ?_⟩ <;>
      rw [pieceR2_zero, mem_singleton_iff] at hw <;> simp [hw]
  · refine ⟨fun w hw ↦ ?_, fun h _ _ ↦ by linarith, fun h _ _ ↦ by linarith⟩
    rw [pieceR2_one] at hw; exact ⟨hw.1.le, hw.2.le⟩
  · exfalso; linarith
  · exfalso; linarith
  · refine ⟨fun w hw ↦ ?_, fun h _ _ ↦ by linarith, fun _ w hw ↦ ?_⟩
    · rw [pieceR2_four] at hw; exact ⟨hw.1.le, hw.2.symm.le⟩
    · rw [pieceR2_four] at hw; exact hw.2
  · have hk : k = 0 := by
      by_contra hne
      have := (det2_rayPos_signs hp).2.2.1 0 (Nat.pos_of_ne_zero hne)
      have h0' : (genVecR2 0).ofLp 0 = 0 := by rw [genVecR2_ofLp_zero, partTheta_def]; simp
      have h1' : (genVecR2 0).ofLp 1 = 1 := by rw [genVecR2_ofLp_one, partTheta_def]; simp
      rw [det2_apply, h0', h1'] at this
      linarith
    subst hk
    refine ⟨fun w hw ↦ ?_, fun _ w hw ↦ ?_, fun h _ _ ↦ by linarith⟩
    · obtain ⟨hsm, hr⟩ := mem_pieceR2_rayPos_eq_smul hw
      have h0' : (genVecR2 0).ofLp 0 = 0 := by rw [genVecR2_ofLp_zero, partTheta_def]; simp
      have h1' : (genVecR2 0).ofLp 1 = 1 := by rw [genVecR2_ofLp_one, partTheta_def]; simp
      rw [hsm]; exact ⟨by simp [h0'], by simp [h1', hr.le]⟩
    · obtain ⟨hsm, _⟩ := mem_pieceR2_rayPos_eq_smul hw
      have h0' : (genVecR2 0).ofLp 0 = 0 := by rw [genVecR2_ofLp_zero, partTheta_def]; simp
      rw [hsm]; simp [h0']
  · exfalso; linarith [(mem_pieceR2_secPos_signs hp).1]
  · exfalso; linarith

private lemma pieceR2_Q4_subset_and_zeros {p : ℕ} {ubar : Euclid 2}
    (hp : ubar ∈ pieceR2 p) (h0 : 0 ≤ ubar.ofLp 0) (h1 : ubar.ofLp 1 ≤ 0) :
    (∀ w ∈ pieceR2 p, 0 ≤ w.ofLp 0 ∧ w.ofLp 1 ≤ 0) ∧
    (ubar.ofLp 0 = 0 → ∀ w ∈ pieceR2 p, w.ofLp 0 = 0) ∧
    (ubar.ofLp 1 = 0 → ∀ w ∈ pieceR2 p, w.ofLp 1 = 0) := by
  rcases pieceR2_mem_bounds hp with
      ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ |
      ⟨rfl, ha0, ha1⟩ | ⟨ha0, ha1, _⟩ | ⟨ha0, ha1, k, rfl | rfl⟩
  · refine ⟨fun w hw ↦ ?_, fun _ w hw ↦ ?_, fun _ w hw ↦ ?_⟩ <;>
      rw [pieceR2_zero, mem_singleton_iff] at hw <;> simp [hw]
  · exfalso; linarith
  · refine ⟨fun w hw ↦ ?_, fun h _ _ ↦ by linarith, fun h _ _ ↦ by linarith⟩
    rw [pieceR2_two] at hw; exact ⟨hw.1.le, hw.2.le⟩
  · refine ⟨fun w hw ↦ ?_, fun h _ _ ↦ by linarith, fun _ w hw ↦ ?_⟩
    · rw [pieceR2_three] at hw; exact ⟨hw.1.le, hw.2.le⟩
    · rw [pieceR2_three] at hw; exact hw.2
  · exfalso; linarith
  · exfalso; linarith
  · have hk : k = 0 := by
      by_contra hne
      have hp' := mem_pieceR2_rayNeg_iff.mp hp
      have := (det2_rayPos_signs hp').2.2.1 0 (Nat.pos_of_ne_zero hne)
      have h0' : (genVecR2 0).ofLp 0 = 0 := by rw [genVecR2_ofLp_zero, partTheta_def]; simp
      have h1' : (genVecR2 0).ofLp 1 = 1 := by rw [genVecR2_ofLp_one, partTheta_def]; simp
      rw [det2_apply, h0', h1'] at this
      simp only [PiLp.neg_apply, zero_mul, one_mul, zero_sub] at this
      linarith
    subst hk
    refine ⟨fun w hw ↦ ?_, fun _ w hw ↦ ?_, fun h _ _ ↦ by linarith⟩
    · obtain ⟨hsm, hr⟩ := mem_pieceR2_rayPos_eq_smul ((mem_pieceR2_rayNeg_iff (k := 0)).mp hw)
      have hw' : w = -⟪genVecR2 0, -w⟫ • genVecR2 0 := by
        simpa [neg_eq_iff_eq_neg] using congrArg Neg.neg hsm
      have h0' : (genVecR2 0).ofLp 0 = 0 := by rw [genVecR2_ofLp_zero, partTheta_def]; simp
      have h1' : (genVecR2 0).ofLp 1 = 1 := by rw [genVecR2_ofLp_one, partTheta_def]; simp
      rw [hw']; exact ⟨by simp [h0'], by rw [PiLp.smul_apply, smul_eq_mul, h1', mul_one]; linarith⟩
    · obtain ⟨hsm, _⟩ := mem_pieceR2_rayPos_eq_smul ((mem_pieceR2_rayNeg_iff (k := 0)).mp hw)
      have hw' : w = -⟪genVecR2 0, -w⟫ • genVecR2 0 := by
        simpa [neg_eq_iff_eq_neg] using congrArg Neg.neg hsm
      have h0' : (genVecR2 0).ofLp 0 = 0 := by rw [genVecR2_ofLp_zero, partTheta_def]; simp
      rw [hw']; simp [h0']
  · exfalso
    have hp' := mem_pieceR2_secNeg_iff.mp hp
    have hneg0 : 0 < (-ubar).ofLp 0 := (mem_pieceR2_secPos_signs hp').1
    rw [PiLp.neg_apply] at hneg0
    linarith

private lemma pieceR2_coneSecPos_subset_and_zeros {p k : ℕ} {ubar : Euclid 2}
    (hp : ubar ∈ pieceR2 p) (hcone : ubar ∈ coneSecPos k) :
    (∀ w ∈ pieceR2 p, w ∈ coneSecPos k) ∧
    (det2 ubar (genVecR2 k) = 0 → ∀ w ∈ pieceR2 p, det2 w (genVecR2 k) = 0) ∧
    (det2 (genVecR2 (k + 1)) ubar = 0 → ∀ w ∈ pieceR2 p, det2 (genVecR2 (k + 1)) w = 0) := by
  have h01 : 0 ≤ ubar.ofLp 0 ∧ 0 ≤ ubar.ofLp 1 := by
    let D := det2 (genVecR2 (k + 1)) (genVecR2 k)
    have hD : 0 < D := det2_genVecR2_succ_self k
    have ha : 0 ≤ det2 ubar (genVecR2 k) / D := div_nonneg hcone.1 hD.le
    have hb : 0 ≤ det2 (genVecR2 (k + 1)) ubar / D := div_nonneg hcone.2 hD.le
    have hdec := det2_decomp k ubar
    have hc0 : 0 ≤ (genVecR2 (k + 1)).ofLp 0 := cos_partTheta_nonneg (k + 1)
    have hc1 : 0 ≤ (genVecR2 k).ofLp 0 := cos_partTheta_nonneg k
    have hs0 : 0 ≤ (genVecR2 (k + 1)).ofLp 1 := (sin_partTheta_pos (k + 1)).le
    have hs1 : 0 ≤ (genVecR2 k).ofLp 1 := (sin_partTheta_pos k).le
    rw [hdec]
    exact ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith,
      by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩
  rcases pieceR2_mem_bounds hp with
      ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ | ⟨rfl, ha0, ha1⟩ |
      ⟨rfl, ha0, ha1⟩ | ⟨ha0, ha1, j, rfl | rfl⟩ | ⟨ha0, ha1, _⟩
  · refine ⟨fun w hw ↦ ?_, fun _ w hw ↦ ?_, fun _ w hw ↦ ?_⟩ <;>
      rw [pieceR2_zero, mem_singleton_iff] at hw <;> simp [hw, zero_mem_coneSecPos]
  · exfalso; linarith
  · exfalso; linarith
  · exfalso
    have hpos := hcone.2
    rw [det2_apply, ha1, mul_zero, zero_sub] at hpos
    have := sin_partTheta_pos (k + 1)
    nlinarith
  · exfalso; linarith
  · have hj : j = k ∨ j = k + 1 := by
      have hsign := det2_rayPos_signs hp
      by_contra hnot; push Not at hnot
      rcases lt_or_gt_of_ne hnot.1 with hjk | hjk
      · have hkgt := hsign.2.2.2.2 k hjk
        have hneg := hcone.1
        rw [det2_apply] at hkgt hneg
        linarith
      · have hkj : k + 1 < j := by omega
        have hklt := hsign.2.2.1 (k + 1) hkj
        have hnonneg := hcone.2
        linarith
    rcases hj with rfl | rfl
    · refine ⟨fun w hw ↦ ?_, fun _ w hw ↦ ?_, fun h _ _ ↦ ?_⟩
      · obtain ⟨hsm, hr⟩ := mem_pieceR2_rayPos_eq_smul hw
        rw [hsm]
        exact ⟨by rw [det2_smul_left, det2_self, mul_zero],
          by rw [det2_smul_right]; exact mul_nonneg hr.le (det2_genVecR2_succ_self j).le⟩
      · obtain ⟨hsm, _⟩ := mem_pieceR2_rayPos_eq_smul hw
        rw [hsm, det2_smul_left, det2_self, mul_zero]
      · exfalso
        have := (det2_rayPos_signs hp).2.2.2.2 (j + 1) (Nat.lt_succ_self j)
        linarith
    · refine ⟨fun w hw ↦ ?_, fun h _ _ ↦ ?_, fun _ w hw ↦ ?_⟩
      · obtain ⟨hsm, hr⟩ := mem_pieceR2_rayPos_eq_smul hw
        rw [hsm]
        exact ⟨by rw [det2_smul_left]; exact mul_nonneg hr.le (det2_genVecR2_succ_self k).le,
          by rw [det2_smul_right, det2_self, mul_zero]⟩
      · exfalso
        have hlt := (det2_rayPos_signs hp).2.2.1 k (Nat.lt_succ_self k)
        rw [det2_apply] at h hlt
        linarith
      · obtain ⟨hsm, _⟩ := mem_pieceR2_rayPos_eq_smul hw
        rw [hsm, det2_smul_right, det2_self, mul_zero]
  · have hjk : j = k := by
      have hsign := mem_pieceR2_secPos_signs hp
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hsign.2.2.2 k (by omega)
        have h2 := hcone.1
        rw [det2_apply] at h1 h2; linarith
      · have h1 := hsign.2.2.1 (k + 1) (by omega)
        have h2 := hcone.2
        linarith
    subst hjk
    refine ⟨fun w hw ↦ ?_, fun h _ _ ↦ ?_, fun h _ _ ↦ ?_⟩
    · rw [pieceR2_secPos] at hw; exact ⟨hw.1.le, hw.2.le⟩
    · exfalso; rw [pieceR2_secPos] at hp; exact absurd h hp.1.ne'
    · exfalso; rw [pieceR2_secPos] at hp; exact absurd h hp.2.ne'
  · exfalso; linarith

private lemma pieceR2_coneSecNeg_subset_and_zeros {p k : ℕ} {ubar : Euclid 2}
    (hp : ubar ∈ pieceR2 p) (hcone : ubar ∈ coneSecNeg k) :
    (∀ w ∈ pieceR2 p, w ∈ coneSecNeg k) ∧
    (det2 (genVecR2 k) ubar = 0 → ∀ w ∈ pieceR2 p, det2 (genVecR2 k) w = 0) ∧
    (det2 ubar (genVecR2 (k + 1)) = 0 → ∀ w ∈ pieceR2 p, det2 w (genVecR2 (k + 1)) = 0) := by
  have hQneg := (mem_coneSecNeg_iff k ubar).mp hcone
  have h01 : ubar.ofLp 0 ≤ 0 ∧ ubar.ofLp 1 ≤ 0 := by
    let D := det2 (genVecR2 (k + 1)) (genVecR2 k)
    have hD : 0 < D := det2_genVecR2_succ_self k
    have ha : 0 ≤ det2 (-ubar) (genVecR2 k) / D := div_nonneg hQneg.1 hD.le
    have hb : 0 ≤ det2 (genVecR2 (k + 1)) (-ubar) / D := div_nonneg hQneg.2 hD.le
    have hdec := det2_decomp k (-ubar)
    have hc0 : 0 ≤ (genVecR2 (k + 1)).ofLp 0 := cos_partTheta_nonneg (k + 1)
    have hc1 : 0 ≤ (genVecR2 k).ofLp 0 := cos_partTheta_nonneg k
    have hs0 : 0 ≤ (genVecR2 (k + 1)).ofLp 1 := (sin_partTheta_pos (k + 1)).le
    have hs1 : 0 ≤ (genVecR2 k).ofLp 1 := (sin_partTheta_pos k).le
    have h0 : 0 ≤ (-ubar).ofLp 0 := by
      rw [hdec]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
    have h1 : 0 ≤ (-ubar).ofLp 1 := by
      rw [hdec]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
    exact ⟨by simpa using h0, by simpa using h1⟩
  have hq : ∃ q : ℕ, ∀ w : Euclid 2, w ∈ pieceR2 p ↔ -w ∈ pieceR2 q := by
    rcases pieceR2_mem_bounds hp with
        ⟨rfl, _, _⟩ | ⟨rfl, _, ha1⟩ | ⟨rfl, ha0, _⟩ | ⟨rfl, ha0, _⟩ |
        ⟨rfl, ha0, ha1⟩ | ⟨_, ha1, _⟩ | ⟨_, _, j, rfl | rfl⟩
    · exact ⟨0, fun w ↦ by simp⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso
      have hpos := hcone.2
      rw [det2_apply, ha1, zero_mul, sub_zero] at hpos
      have := sin_partTheta_pos (k + 1)
      nlinarith
    · exfalso; linarith
    · exact ⟨5 + 4 * j, fun w ↦ mem_pieceR2_rayNeg_iff⟩
    · exact ⟨5 + 4 * j + 2, fun w ↦ mem_pieceR2_secNeg_iff⟩
  obtain ⟨q, hq_iff⟩ := hq
  obtain ⟨hsub, hz1, hz2⟩ := pieceR2_coneSecPos_subset_and_zeros ((hq_iff ubar).mp hp) hQneg
  refine ⟨fun w hw ↦ (mem_coneSecNeg_iff k w).mpr (hsub (-w) ((hq_iff w).mp hw)),
    fun h0 w hw ↦ ?_, fun h0 w hw ↦ ?_⟩
  · have h0' : det2 (-ubar) (genVecR2 k) = 0 := by
      rw [det2_apply] at h0 ⊢; simp only [PiLp.neg_apply]; linarith
    have hw' := hz1 h0' (-w) ((hq_iff w).mp hw)
    rw [det2_apply] at hw' ⊢; simp only [PiLp.neg_apply] at hw'; linarith
  · have h0' : det2 (genVecR2 (k + 1)) (-ubar) = 0 := by
      rw [det2_apply] at h0 ⊢; simp only [PiLp.neg_apply]; linarith
    have hw' := hz2 h0' (-w) ((hq_iff w).mp hw)
    rw [det2_apply] at hw' ⊢; simp only [PiLp.neg_apply] at hw'; linarith

private noncomputable def coord0CLM : Euclid 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) 0).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private noncomputable def coord1CLM : Euclid 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) 1).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private noncomputable def det2LeftCLM (v : Euclid 2) : Euclid 2 →L[ℝ] ℝ :=
  (v.ofLp 1) • coord0CLM - (v.ofLp 0) • coord1CLM

private noncomputable def det2RightCLM (u : Euclid 2) : Euclid 2 →L[ℝ] ℝ :=
  (u.ofLp 0) • coord1CLM - (u.ofLp 1) • coord0CLM

@[simp]
private lemma coord0CLM_apply (w : Euclid 2) : coord0CLM w = w.ofLp 0 := rfl

@[simp]
private lemma coord1CLM_apply (w : Euclid 2) : coord1CLM w = w.ofLp 1 := rfl

@[simp]
private lemma det2LeftCLM_apply (v w : Euclid 2) : det2LeftCLM v w = det2 w v := by
  simp [det2LeftCLM, det2_apply]; ring

@[simp]
private lemma det2RightCLM_apply (u w : Euclid 2) : det2RightCLM u w = det2 u w := by
  simp [det2RightCLM, det2_apply]

/-- On any piece `pieceR2 p` and any pair `(ubar, vbar)` with `ubar ∈ pieceR2 p` satisfying
midpoint equality for `normK2`, small directional shifts `-ε • (ubar - vbar)` give the exact
linear expansion `normK2 (w - ε • (ubar - vbar)) = normK2 w - ε * (normK2 ubar - normK2 vbar)`. -/
private lemma normK2_sub_smul_eq_on_piece {p : ℕ} {ubar vbar : Euclid 2}
    (hp : ubar ∈ pieceR2 p)
    (heq : normK2 ((1 / 2 : ℝ) • ubar + (1 / 2 : ℝ) • vbar) =
      (1 / 2 : ℝ) * normK2 ubar + (1 / 2 : ℝ) * normK2 vbar) :
    ∃ ε₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ w ∈ Metric.ball ubar δ₀ ∩ pieceR2 p,
        normK2 (w - ε • (ubar - vbar)) = normK2 w - ε * (normK2 ubar - normK2 vbar) := by
  have hcombine : ∀ (ℓ ℓ₁ ℓ₂ : Euclid 2 →L[ℝ] ℝ),
      (∀ w, 0 ≤ ℓ₁ w → 0 ≤ ℓ₂ w → normK2 w = ℓ w) →
      (0 ≤ ℓ₁ vbar ∧ 0 ≤ ℓ₂ vbar) →
      ((∀ w ∈ pieceR2 p, 0 ≤ ℓ₁ w ∧ 0 ≤ ℓ₂ w) ∧
        (ℓ₁ ubar = 0 → ∀ w ∈ pieceR2 p, ℓ₁ w = 0) ∧
        (ℓ₂ ubar = 0 → ∀ w ∈ pieceR2 p, ℓ₂ w = 0)) →
      ∃ ε₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
        ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ w ∈ Metric.ball ubar δ₀ ∩ pieceR2 p,
          normK2 (w - ε • (ubar - vbar)) = normK2 w - ε * (normK2 ubar - normK2 vbar) := by
    intro ℓ ℓ₁ ℓ₂ hval ⟨hv1, hv2⟩ ⟨hsub, hz1, hz2⟩
    have hu12 := hsub ubar hp
    obtain ⟨ε₁, hε₁0, δ₁, hδ₁0, h1⟩ :=
      eventually_nonneg_sub_smul_on_piece ℓ₁ hu12.1 hv1 hz1
    obtain ⟨ε₂, hε₂0, δ₂, hδ₂0, h2⟩ :=
      eventually_nonneg_sub_smul_on_piece ℓ₂ hu12.2 hv2 hz2
    refine ⟨min ε₁ ε₂, lt_min hε₁0 hε₂0, min δ₁ δ₂, lt_min hδ₁0 hδ₂0, fun ε hε w hw ↦ ?_⟩
    have hw_sub := hsub w hw.2
    have hshift1 := h1 ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ w
      ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
    have hshift2 := h2 ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ w
      ⟨Metric.ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩
    rw [hval _ hshift1 hshift2, hval w hw_sub.1 hw_sub.2,
      hval ubar hu12.1 hu12.2, hval vbar hv1 hv2, map_sub, map_smul, map_sub, smul_eq_mul]
  rcases common_cone_of_midpoint_normK2 heq with
      ⟨hu0, hu1, hv0, hv1⟩ | ⟨hu0, hu1, hv0, hv1⟩ | ⟨k, huk, hvk⟩ | ⟨k, huk, hvk⟩
  · refine hcombine (coord1CLM - coord0CLM) (-coord0CLM) coord1CLM
      (fun w h1 h2 ↦ by
        rw [normK2_eq_neg_add_of_Q2 (by simpa using h1) (by simpa using h2)]
        change -w.ofLp 0 + w.ofLp 1 = coord1CLM w - coord0CLM w
        rw [coord1CLM_apply, coord0CLM_apply]; ring)
      ⟨by simpa using hv0, by simpa using hv1⟩ ?_
    obtain ⟨hs, hz0, hz1⟩ := pieceR2_Q2_subset_and_zeros hp hu0 hu1
    exact ⟨fun w hw ↦ ⟨by simpa using (hs w hw).1, by simpa using (hs w hw).2⟩,
      fun h0 w hw ↦ by simpa using hz0 (by simpa using h0) w hw,
      fun h1 w hw ↦ by simpa using hz1 (by simpa using h1) w hw⟩
  · refine hcombine (coord0CLM - coord1CLM) coord0CLM (-coord1CLM)
      (fun w h1 h2 ↦ by simpa using normK2_eq_sub_of_Q4 (by simpa using h1) (by simpa using h2))
      ⟨by simpa using hv0, by simpa using hv1⟩ ?_
    obtain ⟨hs, hz0, hz1⟩ := pieceR2_Q4_subset_and_zeros hp hu0 hu1
    exact ⟨fun w hw ↦ ⟨by simpa using (hs w hw).1, by simpa using (hs w hw).2⟩,
      fun h0 w hw ↦ by simpa using hz0 (by simpa using h0) w hw,
      fun h1 w hw ↦ by simpa using hz1 (by simpa using h1) w hw⟩
  · refine hcombine (innerSL ℝ (uVecR2 k)) (det2LeftCLM (genVecR2 k))
      (det2RightCLM (genVecR2 (k + 1)))
      (fun w h1 h2 ↦ normK2_eq_inner_of_mem_coneSecPos ⟨by simpa using h1, by simpa using h2⟩)
      ⟨by simpa using hvk.1, by simpa using hvk.2⟩ ?_
    simpa [coneSecPos] using pieceR2_coneSecPos_subset_and_zeros hp huk
  · refine hcombine (-innerSL ℝ (uVecR2 k)) (det2RightCLM (genVecR2 k))
      (det2LeftCLM (genVecR2 (k + 1)))
      (fun w h1 h2 ↦ normK2_eq_neg_inner_of_mem_coneSecNeg ⟨by simpa using h1, by simpa using h2⟩)
      ⟨by simpa using hvk.1, by simpa using hvk.2⟩ ?_
    simpa [coneSecNeg] using pieceR2_coneSecNeg_subset_and_zeros hp huk

private lemma zStratum_sub_smul_eq {s : Fin 3} {zx zy : ℝ}
    (hzx : zx ∈ zStratum s) (heq : |(1 / 2 : ℝ) * zx + (1 / 2 : ℝ) * zy| =
      (1 / 2 : ℝ) * |zx| + (1 / 2 : ℝ) * |zy|) :
    ∃ ε₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ z ∈ Metric.ball zx δ₀ ∩ zStratum s,
        |z - ε * (zx - zy)| = |z| - ε * (|zx| - |zy|) := by
  rcases eq_or_ne zx 0 with rfl | hzx0
  · have hs1 : s = 1 := by
      fin_cases s
      · simp at hzx
      · rfl
      · simp at hzx
    subst hs1
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun ε hε z hz ↦ ?_⟩
    have hz0 : z = 0 := by simpa using hz.2
    rw [hz0]; simp [abs_mul, abs_of_pos hε.1]
  have hsgn : (0 ≤ zx ∧ 0 ≤ zy) ∨ (zx ≤ 0 ∧ zy ≤ 0) := by
    rcases lt_or_gt_of_ne hzx0 with hx | hx
    · rcases le_or_gt zy 0 with hy | hy
      · exact Or.inr ⟨hx.le, hy⟩
      · exfalso; rw [abs_of_neg hx, abs_of_pos hy] at heq
        rcases le_or_gt ((1 / 2 : ℝ) * zx + (1 / 2 : ℝ) * zy) 0 with hm | hm <;>
          [rw [abs_of_nonpos hm] at heq; rw [abs_of_pos hm] at heq] <;> linarith
    · rcases lt_or_ge zy 0 with hy | hy
      · exfalso; rw [abs_of_pos hx, abs_of_neg hy] at heq
        rcases le_or_gt ((1 / 2 : ℝ) * zx + (1 / 2 : ℝ) * zy) 0 with hm | hm <;>
          [rw [abs_of_nonpos hm] at heq; rw [abs_of_pos hm] at heq] <;> linarith
      · exact Or.inl ⟨hx.le, hy⟩
  have hcombine : ∀ ℓ : ℝ →L[ℝ] ℝ, (∀ z, 0 ≤ ℓ z → |z| = ℓ z) → 0 ≤ ℓ zy →
      ((∀ z ∈ zStratum s, 0 ≤ ℓ z) ∧ (ℓ zx = 0 → ∀ z ∈ zStratum s, ℓ z = 0)) →
      ∃ ε₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
        ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ z ∈ Metric.ball zx δ₀ ∩ zStratum s,
          |z - ε * (zx - zy)| = |z| - ε * (|zx| - |zy|) := by
    intro ℓ hval hvy ⟨hsub, hz0⟩
    obtain ⟨ε₀, hε₀, δ₀, hδ₀, hnonneg⟩ :=
      eventually_nonneg_sub_smul_on_piece ℓ (hsub zx hzx) hvy hz0
    refine ⟨ε₀, hε₀, δ₀, hδ₀, fun ε hε z hz ↦ ?_⟩
    have h1 := hnonneg ε hε z hz
    rw [smul_eq_mul] at h1
    rw [hval _ h1, hval z (hsub z hz.2), hval zx (hsub zx hzx), hval zy hvy,
      map_sub, ← smul_eq_mul ε (zx - zy), map_smul, map_sub, smul_eq_mul]
  rcases hsgn with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine hcombine (ContinuousLinearMap.id ℝ ℝ) (fun _ hz ↦ abs_of_nonneg hz) hy ⟨?_, ?_⟩
    · intro z hz; fin_cases s <;> simp at hzx hz ⊢ <;> linarith
    · intro hx0; change zx = 0 at hx0; exact absurd hx0 hzx0
  · refine hcombine (-ContinuousLinearMap.id ℝ ℝ)
      (fun _ hz ↦ abs_of_nonpos (by simpa using hz)) (by simpa using hy) ⟨?_, ?_⟩
    · intro z hz; fin_cases s <;> simp at hzx hz ⊢ <;> linarith
    · intro hx0; change -zx = 0 at hx0; exact absurd (neg_eq_zero.mp hx0) hzx0

private lemma partitionExampleNorm_sub_smul_eq {i : ℕ} {xbar ybar : Euclid 3}
    (hxbar : xbar ∈ partitionSets i)
    (hcompl : (xbar, ybar) ∈ (strictConvexitySet partitionExampleNorm)ᶜ) :
    ∃ ε₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ x ∈ Metric.ball xbar δ₀ ∩ partitionSets i,
        partitionExampleNorm (x - ε • (xbar - ybar)) =
          partitionExampleNorm x - ε * (partitionExampleNorm xbar - partitionExampleNorm ybar) := by
  let u : Euclid 2 := coordProj Fin.castSuccEmb xbar
  let v : Euclid 2 := coordProj Fin.castSuccEmb ybar
  have hmid := (mem_compl_strictConvexitySet_iff convexOn_partitionExampleNorm).mp hcompl (1 / 2)
    ⟨by norm_num, by norm_num⟩
  simp only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, partitionExampleNorm_apply] at hmid
  have hcoord : coordProj Fin.castSuccEmb ((1 / 2 : ℝ) • xbar + (1 / 2 : ℝ) • ybar) =
      (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by simp [u, v]
  have hz_mid : ((1 / 2 : ℝ) • xbar + (1 / 2 : ℝ) • ybar).ofLp 2 =
      (1 / 2 : ℝ) * xbar.ofLp 2 + (1 / 2 : ℝ) * ybar.ofLp 2 := by simp
  rw [hcoord, hz_mid] at hmid
  have hle_k2 : normK2 ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ≤
      (1 / 2 : ℝ) * normK2 u + (1 / 2 : ℝ) * normK2 v := by
    calc normK2 ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)
        ≤ normK2 ((1 / 2 : ℝ) • u) + normK2 ((1 / 2 : ℝ) • v) := map_add_le_add normK2 _ _
      _ = (1 / 2 : ℝ) * normK2 u + (1 / 2 : ℝ) * normK2 v := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num)]
  have hle_z : |(1 / 2 : ℝ) * xbar.ofLp 2 + (1 / 2 : ℝ) * ybar.ofLp 2| ≤
      (1 / 2 : ℝ) * |xbar.ofLp 2| + (1 / 2 : ℝ) * |ybar.ofLp 2| := by
    calc |(1 / 2 : ℝ) * xbar.ofLp 2 + (1 / 2 : ℝ) * ybar.ofLp 2|
        ≤ |(1 / 2 : ℝ) * xbar.ofLp 2| + |(1 / 2 : ℝ) * ybar.ofLp 2| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |xbar.ofLp 2| + (1 / 2 : ℝ) * |ybar.ofLp 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
  have heq_k2 : normK2 ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) =
      (1 / 2 : ℝ) * normK2 u + (1 / 2 : ℝ) * normK2 v := by linarith
  have heq_z : |(1 / 2 : ℝ) * xbar.ofLp 2 + (1 / 2 : ℝ) * ybar.ofLp 2| =
      (1 / 2 : ℝ) * |xbar.ofLp 2| + (1 / 2 : ℝ) * |ybar.ofLp 2| := by linarith
  obtain ⟨hx_p, hx_z⟩ := mem_partitionSets_iff.mp hxbar
  obtain ⟨ε₁, hε₁0, δ₁, hδ₁0, hk2⟩ := normK2_sub_smul_eq_on_piece hx_p heq_k2
  obtain ⟨ε₂, hε₂0, δ₂, hδ₂0, hz⟩ := zStratum_sub_smul_eq hx_z heq_z
  refine ⟨min ε₁ ε₂, lt_min hε₁0 hε₂0, min δ₁ δ₂, lt_min hδ₁0 hδ₂0, fun ε hε x hx ↦ ?_⟩
  obtain ⟨hx_ball, hx_set⟩ := hx
  obtain ⟨hx_p', hx_z'⟩ := mem_partitionSets_iff.mp hx_set
  have hx_u : coordProj Fin.castSuccEmb x ∈ Metric.ball u δ₁ := by
    rw [Metric.mem_ball]
    exact (dist_coordProj_le Fin.castSuccEmb x xbar).trans_lt
      (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _) hx_ball))
  have hx_zv : x.ofLp 2 ∈ Metric.ball (xbar.ofLp 2) δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hle := PiLp.norm_apply_le (x - xbar) (2 : Fin 3)
    have hdist : ‖x - xbar‖ < δ₂ := by
      simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hx_ball
    exact hle.trans_lt hdist
  have hk2_eq := hk2 ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ _ ⟨hx_u, hx_p'⟩
  have hz_eq := hz ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ _ ⟨hx_zv, hx_z'⟩
  rw [partitionExampleNorm_apply, coordProj_sub, coordProj_smul, coordProj_sub, hk2_eq]
  have h2 : (x - ε • (xbar - ybar)).ofLp 2 = x.ofLp 2 - ε * (xbar.ofLp 2 - ybar.ofLp 2) := by
    simp
  rw [h2, hz_eq, partitionExampleNorm_apply, partitionExampleNorm_apply,
    partitionExampleNorm_apply]
  dsimp [u, v]; ring

/-- The $\mathbb{R}^3$ norm `partitionExampleNorm` satisfies `IsPartitionCylinderLike` relative to
the countable Borel partition `partitionSets`. -/
theorem isPartitionCylinderLike_partitionExampleNorm :
    IsPartitionCylinderLike partitionSets partitionExampleNorm := by
  refine isPartitionCylinderLike_of_compl_strictConvexitySet
    convexOn_partitionExampleNorm
    (fun x ↦ partitionExampleSeminorm_apply x ▸ apply_nonneg partitionExampleSeminorm x)
    measurableSet_partitionSets pairwise_disjoint_partitionSets iUnion_partitionSets_eq_univ
    fun i j xbar hxbar ybar hybar _ heq hcompl ↦ ?_
  obtain ⟨ε₁, hε₁0, δ₁, hδ₁0, hx⟩ := partitionExampleNorm_sub_smul_eq hxbar hcompl
  have hcompl' : (ybar, xbar) ∈ (strictConvexitySet partitionExampleNorm)ᶜ :=
    fun h ↦ hcompl (strictConvexitySet_swap h)
  obtain ⟨ε₂, hε₂0, δ₂, hδ₂0, hy⟩ := partitionExampleNorm_sub_smul_eq hybar hcompl'
  let ε : ℝ := min ε₁ ε₂
  let δ : ℝ := min δ₁ δ₂
  have hε0 : 0 < ε := lt_min hε₁0 hε₂0
  have hδ0 : 0 < δ := lt_min hδ₁0 hδ₂0
  refine ⟨ε, hε0, δ, hδ0, fun x hx' ↦ ?_, fun y hy' ↦ ?_⟩
  · have hx_sub := hx ε ⟨hε0, min_le_left _ _⟩ x
      ⟨Metric.ball_subset_ball (min_le_left _ _) hx'.1, hx'.2⟩
    rw [heq, sub_self, mul_zero, sub_zero] at hx_sub
    exact hx_sub.le
  · have hy_sub := hy ε ⟨hε0, min_le_right _ _⟩ y
      ⟨Metric.ball_subset_ball (min_le_right _ _) hy'.1, hy'.2⟩
    have hshift : y + ε • (xbar - ybar) = y - ε • (ybar - xbar) := by
      rw [smul_sub, smul_sub]; abel
    rw [hshift, hy_sub, heq, sub_self, mul_zero, sub_zero]

/-! ### 4. Joint Non-Vacuity Witnesses -/

/-- Normalized Lebesgue probability measure on the unit closed Euclidean ball centered at `c`
in $\mathbb{R}^3$. -/
def ballProbMeasure3 (c : Euclid 3) : Measure (Euclid 3) :=
  (volume (Metric.closedBall c 1))⁻¹ • volume.restrict (Metric.closedBall c 1)

private lemma volume_closedBall3_ne_zero (c : Euclid 3) :
    volume (Metric.closedBall c 1) ≠ 0 :=
  ((Metric.measure_ball_pos volume c one_pos).trans_le
    (measure_mono Metric.ball_subset_closedBall)).ne'

private lemma volume_closedBall3_ne_top (c : Euclid 3) :
    volume (Metric.closedBall c 1) ≠ ∞ :=
  measure_closedBall_lt_top.ne

private lemma isProbabilityMeasure_ballProbMeasure3 (c : Euclid 3) :
    IsProbabilityMeasure (ballProbMeasure3 c) :=
  ⟨by simp [ballProbMeasure3, Measure.restrict_apply MeasurableSet.univ,
      ENNReal.inv_mul_cancel (volume_closedBall3_ne_zero c) (volume_closedBall3_ne_top c)]⟩

private lemma ballProbMeasure3_absolutelyContinuous (c : Euclid 3) :
    ballProbMeasure3 c ≪ (volume : Measure (Euclid 3)) :=
  (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

private lemma isCompact_support_ballProbMeasure3 (c : Euclid 3) :
    IsCompact (ballProbMeasure3 c).support := by
  have hcompl : (ballProbMeasure3 c) (Metric.closedBall c 1)ᶜ = 0 := by
    rw [ballProbMeasure3, smul_apply,
      Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self, measure_empty,
      smul_zero]
  exact (isCompact_closedBall c 1).of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed Metric.isClosed_closedBall (ae_iff.mpr hcompl))

private lemma transportCost_ne_top_of_isCompact_support {N : ℕ}
    {c : Euclid N × Euclid N → ℝ} (hc : Continuous c)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμK : IsCompact μ.support) (hνK : IsCompact ν.support) :
    TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≠ ∞ := by
  let K : Set (Euclid N × Euclid N) := μ.support ×ˢ ν.support
  obtain ⟨M, hM⟩ := ((hμK.prod hνK).image hc).bddAbove
  have hcoup : TauCeti.IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod μ ν
  have hK_ae : ∀ᵐ z ∂(μ.prod ν), z ∈ K := by
    rw [ae_iff]
    have hsub : Kᶜ ⊆ (μ.supportᶜ ×ˢ univ) ∪ (univ ×ˢ ν.supportᶜ) := by
      rintro ⟨x, y⟩ hxy
      simp only [K, mem_compl_iff, mem_prod, not_and_or] at hxy
      rcases hxy with hx | hy
      · exact Or.inl ⟨hx, trivial⟩
      · exact Or.inr ⟨trivial, hy⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [hcoup.measure_prod_univ μ.isClosed_support.isOpen_compl.measurableSet,
        μ.measure_compl_support]
    · rw [hcoup.measure_univ_prod ν.isClosed_support.isOpen_compl.measurableSet,
        ν.measure_compl_support]
  have hle : ∫⁻ z, ENNReal.ofReal (c z) ∂(μ.prod ν) ≤ ENNReal.ofReal M := by
    calc ∫⁻ z, ENNReal.ofReal (c z) ∂(μ.prod ν)
        ≤ ∫⁻ _, ENNReal.ofReal M ∂(μ.prod ν) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hK_ae] with z hz
          exact ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem c hz))
      _ = ENNReal.ofReal M := by simp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((TauCeti.transportCost_le_lintegral hcoup _).trans hle)

private lemma ballProbMeasure3_hasFiniteMoment (c : Euclid 3) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p (ballProbMeasure3 c) := by
  have : IsProbabilityMeasure (ballProbMeasure3 c) := isProbabilityMeasure_ballProbMeasure3 c
  exact hasFiniteMoment_of_isCompact_support p (isCompact_support_ballProbMeasure3 c)

private lemma strictConvexOn_sq_Ici : StrictConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x - y) ^ 2 := by ring
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  simpa only [smul_eq_mul] using sub_pos.mp (hdiff ▸ hpos)

/-- **Joint Non-Vacuity Witness for `partitionExampleNorm`**:
On $\mathbb{R}^3$, `partitionExampleNorm` is a norm that is not cylinder-like, yet satisfies
`IsPartitionCylinderLike partitionSets partitionExampleNorm`; for $f(t) = t^2$ and compactly
supported 3D normalized Lebesgue ball marginals $\mu, \nu \ll \mathscr{L}^3$, the partition
cylinder-like hypotheses hold jointly and yield a unique secondary optimal plan induced by a
map. -/
theorem nonvacuity_partitionExample_remark_5_3 :
    let μ := ballProbMeasure3 0
    let ν := ballProbMeasure3 (WithLp.toLp 2 ![2, 0, 0])
    let c := fun z : Euclid 3 × Euclid 3 ↦ ENNReal.ofReal (partitionExampleNorm (z.2 - z.1) ^ 2)
    IsNormSeminorm partitionExampleSeminorm ∧
      ¬ IsCylinderLike partitionExampleNorm ∧
      IsPartitionCylinderLike partitionSets partitionExampleNorm ∧
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧
      μ ≪ (volume : Measure (Euclid 3)) ∧
      TauCeti.transportCost c μ ν ≠ ∞ ∧
      (∃! π, π ∈ secondaryOptimalPlans c μ ν) ∧
      ∀ π ∈ secondaryOptimalPlans c μ ν, IsInducedByMap μ π := by
  intro μ ν c
  have hμP : IsProbabilityMeasure μ := isProbabilityMeasure_ballProbMeasure3 0
  have hνP : IsProbabilityMeasure ν :=
    isProbabilityMeasure_ballProbMeasure3 (WithLp.toLp 2 ![2, 0, 0])
  have hμ : μ ≪ (volume : Measure (Euclid 3)) := ballProbMeasure3_absolutelyContinuous 0
  have hc_cont : Continuous (fun z : Euclid 3 × Euclid 3 ↦
      partitionExampleNorm (z.2 - z.1) ^ 2) :=
    (continuous_partitionExampleNorm.comp (continuous_snd.sub continuous_fst)).pow 2
  have hfin : TauCeti.transportCost c μ ν ≠ ∞ :=
    transportCost_ne_top_of_isCompact_support hc_cont
      (isCompact_support_ballProbMeasure3 0)
      (isCompact_support_ballProbMeasure3 (WithLp.toLp 2 ![2, 0, 0]))
  have hc_top : Continuous c := ENNReal.continuous_ofReal.comp hc_cont
  obtain ⟨σ, hσ⟩ := optimalPlans_nonempty_of_continuous μ ν hc_top
  have hsq : ∫⁻ z, euclideanSqCost z ∂σ ≠ ∞ :=
    lintegral_euclideanSqCost_ne_top_of_hasFiniteMoment
      (ballProbMeasure3_hasFiniteMoment 0 2)
      (ballProbMeasure3_hasFiniteMoment (WithLp.toLp 2 ![2, 0, 0]) 2)
      (mem_optimalPlans_iff.mp hσ).toIsCoupling
  have hres := existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isPartitionCylinderLike
    (f := fun t : ℝ ↦ t ^ 2) (fun t _ ↦ sq_nonneg t)
    (fun a ha b hb hab ↦ sq_le_sq.mpr (by rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact hab))
    strictConvexOn_sq_Ici
    isPartitionCylinderLike_partitionExampleNorm hμ hfin ⟨σ, hσ, hsq⟩
  exact ⟨isNormSeminorm_partitionExampleSeminorm, not_isCylinderLike_partitionExampleNorm,
    isPartitionCylinderLike_partitionExampleNorm, hμP, hνP,
    hμ, hfin, hres.1, hres.2⟩

/-- **Joint Non-Vacuity Witness for `cylinderSeminormR3`**:
On $\mathbb{R}^3$ equipped with the non-strictly-convex branching cylinder norm
`cylinderSeminormR3`, exponent $p = 3 / 2 \in (1, 2)$, and compactly supported 3D normalized
Lebesgue ball marginals $\mu, \nu \ll \mathscr{L}^3$, the cylinder-like optimal transport
hypotheses (with finite second moments) hold jointly and produce a unique secondary optimal plan
induced by a Borel Monge optimal transport map. -/
theorem nonvacuity_cylinderSeminormR3_theorem_5_1_and_corollary_5_2 :
    let μ := ballProbMeasure3 0
    let ν := ballProbMeasure3 (WithLp.toLp 2 ![2, 0, 0])
    let c := fun z : Euclid 3 × Euclid 3 ↦
      ENNReal.ofReal (cylinderSeminormR3 (z.2 - z.1) ^ (3 / 2 : ℝ))
    IsCylinderLikeNorm cylinderSeminormR3 ∧
      ¬ IsStrictlyConvexNorm cylinderSeminormR3 ∧
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧
      μ ≪ (volume : Measure (Euclid 3)) ∧
      TauCeti.transportCost c μ ν ≠ ∞ ∧
      (∃! π, π ∈ secondaryOptimalPlans c μ ν) ∧
      (∀ π ∈ secondaryOptimalPlans c μ ν, IsInducedByMap μ π) ∧
      (∃ T : Euclid 3 → Euclid 3, Measurable T ∧
        TauCeti.IsKantorovichOptimalTransportMap c μ ν T) := by
  intro μ ν c
  have hμP : IsProbabilityMeasure μ := isProbabilityMeasure_ballProbMeasure3 0
  have hνP : IsProbabilityMeasure ν :=
    isProbabilityMeasure_ballProbMeasure3 (WithLp.toLp 2 ![2, 0, 0])
  have hμ : μ ≪ (volume : Measure (Euclid 3)) := ballProbMeasure3_absolutelyContinuous 0
  have hnot_strict : ¬ IsStrictlyConvexNorm cylinderSeminormR3 := by
    intro hs
    let x : Euclid 3 := WithLp.toLp 2 ![1, 0, 0]
    let y : Euclid 3 := WithLp.toLp 2 ![1, 0, 1]
    have hne : x ≠ y := fun h ↦ by
      have h2 := congrArg (fun z : Euclid 3 ↦ z.ofLp 2) h
      dsimp [x, y] at h2; norm_num at h2
    have hx : cylinderSeminormR3 x = 1 := by simp [cylinderSeminormR3_apply, x]
    have hy : cylinderSeminormR3 y = 1 := by simp [cylinderSeminormR3_apply, y]
    have hlt := hs.strict_combo x y hne (hx.trans hy.symm) (1 / 2) ⟨by norm_num, by norm_num⟩
    have hmid : cylinderSeminormR3 ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y) = 1 := by
      simp [cylinderSeminormR3_apply, x, y]; norm_num
    linarith
  have hcor := existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLikeNorm_rpow
    isCylinderLikeNorm_cylinderSeminormR3 (p := 3 / 2) (by norm_num) hμ
    (ballProbMeasure3_hasFiniteMoment 0 _)
    (ballProbMeasure3_hasFiniteMoment (WithLp.toLp 2 ![2, 0, 0]) _)
    (ballProbMeasure3_hasFiniteMoment 0 2)
    (ballProbMeasure3_hasFiniteMoment (WithLp.toLp 2 ![2, 0, 0]) 2)
  obtain ⟨T, hTm, hTopt⟩ := exists_isKantorovichOptimalTransportMap_of_isCylinderLikeNorm_rpow
    isCylinderLikeNorm_cylinderSeminormR3 (p := 3 / 2) (by norm_num) hμ
    (ballProbMeasure3_hasFiniteMoment 0 _)
    (ballProbMeasure3_hasFiniteMoment (WithLp.toLp 2 ![2, 0, 0]) _)
    (ballProbMeasure3_hasFiniteMoment 0 2)
    (ballProbMeasure3_hasFiniteMoment (WithLp.toLp 2 ![2, 0, 0]) 2)
  exact ⟨isCylinderLikeNorm_cylinderSeminormR3, hnot_strict, hμP, hνP,
    hμ, hcor.1, hcor.2.1, hcor.2.2, ⟨T, hTm, hTopt⟩⟩

/-- **Joint Non-Vacuity Witness for `normSeminorm`**:
On $\mathbb{R}^3$ equipped with the Euclidean norm `normSeminorm ℝ (Euclid 3)`, exponent
$p = 3 / 2 \in (1, \infty)$, and compactly supported 3D normalized Lebesgue ball marginals
$\mu, \nu \ll \mathscr{L}^3$, the strictly convex power-cost optimal transport hypotheses hold
jointly and produce a unique optimal plan induced by a Borel Monge optimal transport map. -/
theorem nonvacuity_normSeminorm_corollary_2_4_and_2_5 :
    let μ := ballProbMeasure3 0
    let ν := ballProbMeasure3 (WithLp.toLp 2 ![2, 0, 0])
    let p_norm : Seminorm ℝ (Euclid 3) := normSeminorm ℝ (Euclid 3)
    let c := fun z : Euclid 3 × Euclid 3 ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ (3 / 2 : ℝ))
    IsStrictlyConvexNorm p_norm ∧
      StrictConvexOn ℝ univ (fun x : Euclid 3 ↦ p_norm x ^ (3 / 2 : ℝ)) ∧
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧
      μ ≪ (volume : Measure (Euclid 3)) ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal (3 / 2)) μ ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal (3 / 2)) ν ∧
      TauCeti.transportCost c μ ν ≠ ∞ ∧
      (∃! π, π ∈ optimalPlans c μ ν) ∧
      (∀ π ∈ optimalPlans c μ ν, IsInducedByMap μ π) ∧
      (∃ T : Euclid 3 → Euclid 3, Measurable T ∧
        TauCeti.IsKantorovichOptimalTransportMap c μ ν T) := by
  intro μ ν p_norm c
  have hμP : IsProbabilityMeasure μ := isProbabilityMeasure_ballProbMeasure3 0
  have hνP : IsProbabilityMeasure ν :=
    isProbabilityMeasure_ballProbMeasure3 (WithLp.toLp 2 ![2, 0, 0])
  have hμ : μ ≪ (volume : Measure (Euclid 3)) := ballProbMeasure3_absolutelyContinuous 0
  have hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal (3 / 2)) μ :=
    ballProbMeasure3_hasFiniteMoment 0 _
  have hν_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal (3 / 2)) ν :=
    ballProbMeasure3_hasFiniteMoment (WithLp.toLp 2 ![2, 0, 0]) _
  have hfin : TauCeti.transportCost c μ ν ≠ ∞ :=
    transportCost_seminorm_rpow_ne_top_of_hasFiniteMoment p_norm (by norm_num) hμ_mom hν_mom
  have hcor := existsUnique_optimalPlans_and_isInducedByMap_of_isStrictlyConvexNorm_rpow
    isStrictlyConvexNorm_normSeminorm (p := 3 / 2) (by norm_num) hμ hμ_mom hν_mom
  obtain ⟨T, hTm, hTopt⟩ := exists_isKantorovichOptimalTransportMap_of_isStrictlyConvexNorm_rpow
    isStrictlyConvexNorm_normSeminorm (p := 3 / 2) (by norm_num) hμ hμ_mom hν_mom
  exact ⟨isStrictlyConvexNorm_normSeminorm,
    strictConvexOn_univ_seminorm_rpow isStrictlyConvexNorm_normSeminorm (by norm_num),
    hμP, hνP, hμ, hμ_mom, hν_mom, hfin, hcor.1, hcor.2, ⟨T, hTm, hTopt⟩⟩

/-- **Joint Non-Vacuity Witness for `crystallineSeminorm`**:
On $\mathbb{R}^3$, the crystalline norm `crystallineSeminorm V` generated by the standard basis
vectors $V = \{e_0, e_1, e_2\}$ is a non-strictly-convex cylinder-like norm, and for $p = 2$ with
3D normalized Lebesgue ball marginals $\mu, \nu \ll \mathscr{L}^3$, the cylinder-like quadratic
transport theorem yields a unique secondary optimal plan induced by a Borel Monge optimal
transport map. -/
theorem nonvacuity_crystallineSeminorm_example_3_7 :
    let V : Finset (Euclid 3) :=
      {WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]}
    let p_norm := crystallineSeminorm V
    let μ := ballProbMeasure3 0
    let ν := ballProbMeasure3 (WithLp.toLp 2 ![2, 0, 0])
    let c := fun z : Euclid 3 × Euclid 3 ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ (2 : ℝ))
    IsCylinderLikeNorm p_norm ∧
      ¬ IsStrictlyConvexNorm p_norm ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ≪ (volume : Measure (Euclid 3)) ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal 2) ν ∧
      TauCeti.transportCost c μ ν ≠ ∞ ∧
      (∃! π, π ∈ secondaryOptimalPlans c μ ν) ∧
      (∀ π ∈ secondaryOptimalPlans c μ ν, IsInducedByMap μ π) ∧
      (∃ T : Euclid 3 → Euclid 3, Measurable T ∧
        TauCeti.IsKantorovichOptimalTransportMap c μ ν T) := by
  intro V p_norm μ ν c
  have hμP : IsProbabilityMeasure μ := isProbabilityMeasure_ballProbMeasure3 0
  have hνP : IsProbabilityMeasure ν :=
    isProbabilityMeasure_ballProbMeasure3 (WithLp.toLp 2 ![2, 0, 0])
  have hμ : μ ≪ (volume : Measure (Euclid 3)) := ballProbMeasure3_absolutelyContinuous 0
  have hspan : Submodule.span ℝ (V : Set (Euclid 3)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_eq : x = x.ofLp 0 • WithLp.toLp 2 ![1, 0, 0] +
        x.ofLp 1 • WithLp.toLp 2 ![0, 1, 0] +
        x.ofLp 2 • WithLp.toLp 2 ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [V]))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [V]))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [V]))
  have hcl : IsCylinderLikeNorm p_norm := isCylinderLikeNorm_crystallineSeminorm hspan
  have hnot_strict : ¬ IsStrictlyConvexNorm p_norm := by
    intro hs
    let x : Euclid 3 := WithLp.toLp 2 ![1, 0, 0]
    let y : Euclid 3 := WithLp.toLp 2 ![1, 1, 0]
    have hne : x ≠ y := fun h ↦ by
      have h1 := congrArg (fun z : Euclid 3 ↦ z.ofLp 1) h
      simp [x, y] at h1
    have hval (z : Euclid 3) : p_norm z = max |z.ofLp 0| (max |z.ofLp 1| |z.ofLp 2|) := by
      simp only [p_norm, V, crystallineSeminorm_insert, crystallineSeminorm_singleton,
        Seminorm.sup_apply, absInnerSeminorm_apply, PiLp.inner_apply, Fin.sum_univ_three,
        RCLike.inner_apply, conj_trivial]
      simp
    have hx : p_norm x = 1 := by rw [hval]; simp [x]
    have hy : p_norm y = 1 := by rw [hval]; simp [y]
    have hlt := hs.strict_combo x y hne (hx.trans hy.symm) (1 / 2) ⟨by norm_num, by norm_num⟩
    have hmid : p_norm ((1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • y) = 1 := by
      rw [hval]; simp [x, y]; norm_num
    linarith
  have hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ :=
    ballProbMeasure3_hasFiniteMoment 0 (ENNReal.ofReal 2)
  have hν_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) ν :=
    ballProbMeasure3_hasFiniteMoment (WithLp.toLp 2 ![2, 0, 0]) (ENNReal.ofReal 2)
  have hcor :=
    existsUnique_secondaryOptimalPlans_and_isInducedByMap_of_isCylinderLikeNorm_rpow_of_two_le
      hcl (p := 2) le_rfl hμ hμ_mom hν_mom
  obtain ⟨T, hTm, hTopt⟩ :=
    exists_isKantorovichOptimalTransportMap_of_isCylinderLikeNorm_rpow_of_two_le
      hcl (p := 2) le_rfl hμ hμ_mom hν_mom
  exact ⟨hcl, hnot_strict, hμP, hνP, hμ, hμ_mom, hν_mom, hcor.1, hcor.2.1, hcor.2.2,
    ⟨T, hTm, hTopt⟩⟩

end Papers.arxiv_2410_22576
