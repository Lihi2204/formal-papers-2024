module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yi C. Huang and Ze Yang, "Refined Diameter Bounds under Curvature Dimension Conditions",
arXiv:2405.11174, https://arxiv.org/abs/2405.11174. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2405_11174.HeatSemigroup

/-!
# $\ell^2_m$ Gradient Embeddings and Completeness Integration by Parts (`arXiv:2405.11174`)

This module develops the $\ell^2_m(V)$ gradient embeddings
`Papers.arxiv_2405_11174.beGammaBilinL2` and `Papers.arxiv_2405_11174.beGammaL2` for functions
in the domain $D(L)$ of the Friedrichs Laplacian, shows that
$D(L) \subseteq \mathrm{InCurvatureDomain}$, and proves the completeness integration-by-parts
inequality `Papers.arxiv_2405_11174.inner_friedrichsNegLaplacian_beGammaL2_le` used in the proof
of Lemma 2.1.

## Main declarations

- **$\ell^2_m$ gradient embeddings and curvature domain**:
  `Papers.arxiv_2405_11174.beGammaBilinL2`, `Papers.arxiv_2405_11174.beGammaL2`,
  `Papers.arxiv_2405_11174.norm_beGammaBilinL2_sq_le`,
  `Papers.arxiv_2405_11174.beGammaL2_sub_eq`,
  `Papers.arxiv_2405_11174.inCurvatureDomain_of_mem_domain`.
- **Completeness integration-by-parts inequality**:
  `Papers.arxiv_2405_11174.inner_friedrichsNegLaplacian_beGammaL2_le`.

## Source correspondence

- `main.tex` (Section 2, lines 184–191):
  analytic energy-form and completeness integration-by-parts infrastructure for Lemma 2.1.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2405_11174

open WeightedGraph

/-! ### Dominated Convergence and $\ell^2_m$ Gradient Estimates -/

section L2Gradient

variable {V : Type*}

lemma tendsto_tsum_of_dominated {ι : Type*} {f : ℕ → ι → ℝ} {l : ι → ℝ}
    {g : ι → ℝ} (hg : Summable g) (hf_le : ∀ n i, |f n i| ≤ g i)
    (hl_le : ∀ i, |l i| ≤ g i) (hpt : ∀ i, Tendsto (fun n ↦ f n i) atTop (nhds (l i))) :
    Tendsto (fun n ↦ ∑' i, f n i) atTop (nhds (∑' i, l i)) := by
  classical
  have hg_nn : ∀ i, 0 ≤ g i := fun i ↦ (abs_nonneg (l i)).trans (hl_le i)
  have hf_sum : ∀ n, Summable (f n) := fun n ↦
    Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hf_le n) hg)
  have hl_sum : Summable l :=
    Summable.of_abs (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hl_le hg)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhead_tend_all :
      ∀ s : Finset ι, Tendsto (fun n ↦ ∑ i ∈ s, |f n i - l i|) atTop (nhds 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_tend : Tendsto (fun n ↦ |f n a - l a|) atTop (nhds 0) := by
        simpa [sub_self] using ((hpt a).sub_const (l a)).abs
      simpa using ha_tend.add ih
  have hhas : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, g i) atTop (nhds (∑' i, g i)) := hg.hasSum
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp hhas) (ε / 4) (by linarith)
  have htail_g : ∑' i, (if i ∈ F then 0 else g i) < ε / 4 := by
    have hsplit : (∑ i ∈ F, g i) + ∑' i, (if i ∈ F then 0 else g i) = ∑' i, g i := by
      have hs1 : Summable (fun i ↦ if i ∈ F then g i else 0) :=
        summable_of_ne_finset_zero (s := F) fun i hi ↦ by simp [hi]
      have hs2 : Summable (fun i ↦ if i ∈ F then 0 else g i) :=
        Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> simp [hg_nn i])
          (fun i ↦ by split_ifs <;> simp [hg_nn i]) hg
      have hadd := hs1.tsum_add hs2
      have hcongr : (∑' i, ((if i ∈ F then g i else 0) + if i ∈ F then 0 else g i)) =
          ∑' i, g i := tsum_congr fun i ↦ by split_ifs <;> ring
      have hfin : (∑' i, if i ∈ F then g i else 0) = ∑ i ∈ F, g i := by
        rw [tsum_eq_sum (s := F)]
        · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        · intro i hi; simp [hi]
      rw [hcongr, hfin] at hadd
      exact hadd.symm
    have hdist := hF F le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdist
    linarith [(abs_lt.mp hdist).2]
  have hhead_tend : Tendsto (fun n ↦ ∑ i ∈ F, |f n i - l i|) atTop (nhds 0) :=
    hhead_tend_all F
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hhead_tend) (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsplit_diff : (∑' i, f n i) - ∑' i, l i =
      (∑ i ∈ F, (f n i - l i)) + ∑' i, (if i ∈ F then 0 else f n i - l i) := by
    have hs1 : Summable (fun i ↦ if i ∈ F then f n i - l i else 0) :=
      summable_of_ne_finset_zero (s := F) fun i hi ↦ by simp [hi]
    have hs2 : Summable (fun i ↦ if i ∈ F then 0 else f n i - l i) := by
      refine Summable.of_abs ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) (hg.mul_left 2)
      split_ifs
      · simp only [abs_zero]; exact mul_nonneg zero_le_two (hg_nn i)
      · exact (abs_sub _ _).trans (by linarith [hf_le n i, hl_le i])
    have hadd := hs1.tsum_add hs2
    have hcongr : (∑' i, ((if i ∈ F then f n i - l i else 0) +
        if i ∈ F then 0 else f n i - l i)) = ∑' i, (f n i - l i) :=
      tsum_congr fun i ↦ by split_ifs <;> ring
    have hfin : (∑' i, if i ∈ F then f n i - l i else 0) = ∑ i ∈ F, (f n i - l i) := by
      rw [tsum_eq_sum (s := F)]
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      · intro i hi; simp [hi]
    rw [← (hf_sum n).tsum_sub hl_sum, ← hcongr, hadd, hfin]
  have hhead_le : |∑ i ∈ F, (f n i - l i)| < ε / 2 := by
    have h1 : |∑ i ∈ F, (f n i - l i)| ≤ ∑ i ∈ F, |f n i - l i| := Finset.abs_sum_le_sum_abs _ _
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h2
    exact h1.trans_lt h2
  have htail_le : |∑' i, (if i ∈ F then 0 else f n i - l i)| < ε / 2 := by
    have hs2 : Summable (fun i ↦ if i ∈ F then 0 else f n i - l i) := by
      refine Summable.of_abs ?_
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) (hg.mul_left 2)
      split_ifs
      · simp only [abs_zero]; exact mul_nonneg zero_le_two (hg_nn i)
      · exact (abs_sub _ _).trans (by linarith [hf_le n i, hl_le i])
    have hs_g2 : Summable (fun i ↦ if i ∈ F then 0 else 2 * g i) :=
      Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> simp [hg_nn i])
        (fun i ↦ by split_ifs <;> simp [hg_nn i]) (hg.mul_left 2)
    have h1 : |∑' i, (if i ∈ F then 0 else f n i - l i)| ≤
        ∑' i, |if i ∈ F then 0 else f n i - l i| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs2.norm
    have h2 : ∑' i, |if i ∈ F then 0 else f n i - l i| ≤
        ∑' i, (if i ∈ F then 0 else 2 * g i) := by
      refine hs2.abs.tsum_le_tsum (fun i ↦ ?_) hs_g2
      split_ifs
      · simp
      · exact (abs_sub _ _).trans (by linarith [hf_le n i, hl_le i])
    have h3 : ∑' i, (if i ∈ F then 0 else 2 * g i) =
        2 * ∑' i, (if i ∈ F then 0 else g i) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun i ↦ by split_ifs <;> ring
    rw [h3] at h2
    linarith
  rw [Real.dist_eq, hsplit_diff]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- For any two functions `u, v ∈ D(L)`, `beGammaBilin w m u v` belongs to $\ell^2_m(V)$ and its
squared norm is controlled by `‖u‖`, `‖L u‖`, `‖v‖`, `‖L v‖`. -/
theorem summable_measure_mul_beGammaBilin_sq {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (u v : (friedrichsNegLaplacian hw hm).domain) :
    Summable (fun x : V ↦
      (sqrtMeasure m x) ^ 2 *
        (beGammaBilin w m (u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm))
          (v : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) x) ^ 2) := by
  let uf : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) := u
  let vf : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) := v
  obtain ⟨c, hc, hcm⟩ := hm.exists_pos_le
  obtain ⟨hsumm_v, _⟩ := summable_measure_mul_beGamma_of_mem_domain hw hm v
  have hfin_u : HasFiniteGamma w uf := hasFiniteGamma_weightedL2 hw hm uf
  have hfin_v : HasFiniteGamma w vf := hasFiniteGamma_weightedL2 hw hm vf
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    (hsumm_v.mul_left (c⁻¹ * ⟪uf, friedrichsNegLaplacian hw hm u⟫_ℝ))
  rw [sqrtMeasure_sq hm x]
  have hcs := beGammaBilin_sq_le hw (hm.pos x).le hfin_u hfin_v (x := x)
  have hbu := beGamma_le_of_mem_friedrichsNegLaplacian_domain hw hm u hc hcm x
  have hmv : 0 ≤ m x * beGamma w m vf x :=
    mul_nonneg (hm.pos x).le (beGamma_nonneg hw (hm.pos x).le vf)
  calc m x * (beGammaBilin w m uf vf x) ^ 2
      ≤ m x * (beGamma w m uf x * beGamma w m vf x) :=
        mul_le_mul_of_nonneg_left hcs (hm.pos x).le
    _ = beGamma w m uf x * (m x * beGamma w m vf x) := by ring
    _ ≤ (c⁻¹ * ⟪uf, friedrichsNegLaplacian hw hm u⟫_ℝ) * (m x * beGamma w m vf x) :=
        mul_le_mul_of_nonneg_right hbu hmv

/-- The $\ell^2_m(V)$ realization of `beGammaBilin w m u v` for `u, v ∈ D(L)`. -/
noncomputable def beGammaBilinL2 {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (u v : (friedrichsNegLaplacian hw hm).domain) :
    SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) :=
  SimpleGraph.weightedL2OfFun (sqrtMeasure m) (sqrtMeasure_pos hm)
    (beGammaBilin w m u v) (summable_measure_mul_beGammaBilin_sq hw hm u v)

@[simp] lemma beGammaBilinL2_apply {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (u v : (friedrichsNegLaplacian hw hm).domain) (x : V) :
    beGammaBilinL2 hw hm u v x = beGammaBilin w m u v x :=
  SimpleGraph.weightedL2OfFun_apply _ _ _ _ x

/-- Quantitative $\ell^2_m$ norm bound for `beGammaBilinL2`:
`‖beGammaBilinL2 hw hm u v‖^2 ≤ c⁻¹ * ‖u‖ * ‖L u‖ * ‖v‖ * ‖L v‖` when `c ≤ m`. -/
theorem norm_beGammaBilinL2_sq_le {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {c : ℝ} (hc : 0 < c) (hcm : ∀ y, c ≤ m y)
    (u v : (friedrichsNegLaplacian hw hm).domain) :
    ‖beGammaBilinL2 hw hm u v‖ ^ 2 ≤
      c⁻¹ * ‖(u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm))‖ *
        ‖friedrichsNegLaplacian hw hm u‖ *
        ‖(v : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm))‖ *
        ‖friedrichsNegLaplacian hw hm v‖ := by
  let uf : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) := u
  let vf : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) := v
  obtain ⟨hsumm_v, hv_le⟩ := summable_measure_mul_beGamma_of_mem_domain hw hm v
  have hfin_u : HasFiniteGamma w uf := hasFiniteGamma_weightedL2 hw hm uf
  have hfin_v : HasFiniteGamma w vf := hasFiniteGamma_weightedL2 hw hm vf
  have h1 : ‖beGammaBilinL2 hw hm u v‖ ^ 2 ≤
      (c⁻¹ * ⟪uf, friedrichsNegLaplacian hw hm u⟫_ℝ) * (∑' x, m x * beGamma w m vf x) := by
    rw [SimpleGraph.weightedL2_norm_sq_eq_tsum, ← tsum_mul_left]
    refine (SimpleGraph.weightedL2_summable_sq_mul_sq _).tsum_le_tsum (fun x ↦ ?_)
      (hsumm_v.mul_left _)
    rw [sqrtMeasure_sq hm x, beGammaBilinL2_apply]
    have hcs := beGammaBilin_sq_le hw (hm.pos x).le hfin_u hfin_v (x := x)
    have hbu := beGamma_le_of_mem_friedrichsNegLaplacian_domain hw hm u hc hcm x
    have hmv : 0 ≤ m x * beGamma w m vf x :=
      mul_nonneg (hm.pos x).le (beGamma_nonneg hw (hm.pos x).le vf)
    calc m x * (beGammaBilin w m uf vf x) ^ 2
        ≤ m x * (beGamma w m uf x * beGamma w m vf x) :=
          mul_le_mul_of_nonneg_left hcs (hm.pos x).le
      _ = beGamma w m uf x * (m x * beGamma w m vf x) := by ring
      _ ≤ (c⁻¹ * ⟪uf, friedrichsNegLaplacian hw hm u⟫_ℝ) * (m x * beGamma w m vf x) :=
          mul_le_mul_of_nonneg_right hbu hmv
  have h2 : (c⁻¹ * ⟪uf, friedrichsNegLaplacian hw hm u⟫_ℝ) * (∑' x, m x * beGamma w m vf x) ≤
      (c⁻¹ * (‖uf‖ * ‖friedrichsNegLaplacian hw hm u‖)) *
        (‖vf‖ * ‖friedrichsNegLaplacian hw hm v‖) := by
    have hcu : ⟪uf, friedrichsNegLaplacian hw hm u⟫_ℝ ≤ ‖uf‖ * ‖friedrichsNegLaplacian hw hm u‖ :=
      real_inner_le_norm _ _
    have hcv : ⟪vf, friedrichsNegLaplacian hw hm v⟫_ℝ ≤ ‖vf‖ * ‖friedrichsNegLaplacian hw hm v‖ :=
      real_inner_le_norm _ _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcu (inv_nonneg.mpr hc.le)) (hv_le.trans hcv)
      (tsum_nonneg fun x ↦ mul_nonneg (hm.pos x).le (beGamma_nonneg hw (hm.pos x).le vf))
      (mul_nonneg (inv_nonneg.mpr hc.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  linarith

/-- The $\ell^2_m(V)$ realization of `beGamma w m u` for `u ∈ D(L)`. -/
noncomputable def beGammaL2 {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (u : (friedrichsNegLaplacian hw hm).domain) :
    SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) :=
  beGammaBilinL2 hw hm u u

@[simp] lemma beGammaL2_apply {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (u : (friedrichsNegLaplacian hw hm).domain) (x : V) :
    beGammaL2 hw hm u x = beGamma w m u x :=
  beGammaBilinL2_apply hw hm u u x

lemma beGamma_sub_sub_smul_eq {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    {a b c : V → ℝ} (ha : HasFiniteGamma w a) (hb : HasFiniteGamma w b)
    (hc : HasFiniteGamma w c) (h : ℝ) (x : V) :
    beGamma w m a x - beGamma w m b x - h * (-2 * beGammaBilin w m b c x) =
      beGammaBilin w m (a - b) (a - b) x + 2 * beGammaBilin w m (a - b + h • c) b x := by
  have h1 : Summable (fun y ↦ w x y * (a y - a x) ^ 2) := ha x
  have h2 : Summable (fun y ↦ w x y * (b y - b x) ^ 2) := hb x
  have h3 : Summable (fun y ↦ w x y * (b y - b x) * (c y - c x)) := hb.summable_bilin hw hc x
  have h4 : Summable (fun y ↦ w x y * ((a - b) y - (a - b) x) * ((a - b) y - (a - b) x)) :=
    (ha.add hw (hb.smul (-1))).summable_bilin hw (ha.add hw (hb.smul (-1))) x |>.congr fun y ↦ by
      simp [sub_eq_add_neg, Pi.sub_apply, Pi.add_apply]
  have h5 : Summable (fun y ↦ w x y * ((a - b + h • c) y - (a - b + h • c) x) * (b y - b x)) :=
    ((ha.add hw (hb.smul (-1))).add hw (hc.smul h)).summable_bilin hw hb x |>.congr fun y ↦ by
      simp [sub_eq_add_neg, Pi.add_apply, Pi.smul_apply]
  rw [beGamma_eq_tsum, beGamma_eq_tsum, beGammaBilin_def, beGammaBilin_def, beGammaBilin_def]
  have hL : (1 / 2 : ℝ) * (m x)⁻¹ * (∑' y, w x y * (a y - a x) ^ 2) -
      (1 / 2 : ℝ) * (m x)⁻¹ * (∑' y, w x y * (b y - b x) ^ 2) -
      h * (-2 * ((1 / 2 : ℝ) * (m x)⁻¹ * (∑' y, w x y * (b y - b x) * (c y - c x)))) =
      (1 / 2 : ℝ) * (m x)⁻¹ *
        ∑' y, (w x y * (a y - a x) ^ 2 - w x y * (b y - b x) ^ 2 +
          2 * h * (w x y * (b y - b x) * (c y - c x))) := by
    rw [(h1.sub h2).tsum_add (h3.mul_left (2 * h)), h1.tsum_sub h2, tsum_mul_left]
    ring
  have hR : (1 / 2 : ℝ) * (m x)⁻¹ *
        (∑' y, w x y * ((a - b) y - (a - b) x) * ((a - b) y - (a - b) x)) +
      2 * ((1 / 2 : ℝ) * (m x)⁻¹ *
        (∑' y, w x y * ((a - b + h • c) y - (a - b + h • c) x) * (b y - b x))) =
      (1 / 2 : ℝ) * (m x)⁻¹ *
        ∑' y, (w x y * ((a - b) y - (a - b) x) * ((a - b) y - (a - b) x) +
          2 * (w x y * ((a - b + h • c) y - (a - b + h • c) x) * (b y - b x))) := by
    rw [h4.tsum_add (h5.mul_left 2), tsum_mul_left]
    ring
  rw [hL, hR]
  congr 1
  refine tsum_congr fun y ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma beGammaL2_sub_eq {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (u v : (friedrichsNegLaplacian hw hm).domain) :
    beGammaL2 hw hm u - beGammaL2 hw hm v = beGammaBilinL2 hw hm (u - v) (u + v) := by
  refine SimpleGraph.weightedL2_ext fun x ↦ ?_
  rw [SimpleGraph.weightedL2_apply_sub, beGammaL2_apply, beGammaL2_apply, beGammaBilinL2_apply,
    beGamma_eq_tsum, beGamma_eq_tsum, beGammaBilin_def]
  have hfu := hasFiniteGamma_weightedL2 hw hm
    (u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) x
  have hfv := hasFiniteGamma_weightedL2 hw hm
    (v : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) x
  rw [← mul_sub, ← hfu.tsum_sub hfv]
  congr 1
  refine tsum_congr fun y ↦ ?_
  change w x y * ((u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) y -
        (u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) x) ^ 2 -
      w x y * ((v : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) y -
        (v : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) x) ^ 2 =
    w x y * ((u - v : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) y -
      (u - v : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) x) *
      ((u + v : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) y -
        (u + v : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) x)
  rw [SimpleGraph.weightedL2_apply_sub, SimpleGraph.weightedL2_apply_sub,
    SimpleGraph.weightedL2_apply_add, SimpleGraph.weightedL2_apply_add]
  ring

/-- Every function in the domain `D(L)` of the Friedrichs Laplacian lies in `InCurvatureDomain`. -/
theorem inCurvatureDomain_of_mem_domain {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (u : (friedrichsNegLaplacian hw hm).domain) :
    InCurvatureDomain w m
      (u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) := by
  obtain ⟨c, hc, hcm⟩ := hm.exists_pos_le
  obtain ⟨Cf, _, hCf⟩ := exists_abs_weightedL2_bound hm
    (u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm))
  obtain ⟨CL, _, hCL⟩ := exists_abs_weightedL2_bound hm (friedrichsNegLaplacian hw hm u)
  have hΔ : ∀ x, |measureLaplacian w m
      (u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) x| ≤ CL := fun x ↦ by
    have heq := friedrichsNegLaplacian_apply hw hm u x
    have hneg : measureLaplacian w m
        (u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) x =
        -((friedrichsNegLaplacian hw hm u) x) := by linarith
    rw [hneg, abs_neg]
    exact hCL x
  let CΓ := c⁻¹ * ⟪(u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)),
    friedrichsNegLaplacian hw hm u⟫_ℝ
  have hΓ : ∀ x, |beGamma w m
      (u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) x| ≤ CΓ := fun x ↦ by
    rw [abs_of_nonneg (beGamma_nonneg hw (hm.pos x).le _)]
    exact beGamma_le_of_mem_friedrichsNegLaplacian_domain hw hm u hc hcm x
  exact inCurvatureDomain_of_bdd hw m hCf hΔ hΓ

end L2Gradient

/-! ### Completeness Integration-by-Parts Inequality -/

section CompletenessIBP

variable {V : Type*}

/-- Pointwise multiplication `y ↦ φ y * f y` of a finitely supported function `φ` by a general
function `f`, preserving finite support. -/
noncomputable def finsuppMulFun (φ : V →₀ ℝ) (f : V → ℝ) : V →₀ ℝ := by
  classical
  exact Finsupp.onFinset φ.support (fun y ↦ φ y * f y) fun y hy ↦ by
    by_contra hmem
    rw [Finsupp.notMem_support_iff.mp hmem, zero_mul] at hy
    exact hy rfl

@[simp] lemma finsuppMulFun_apply (φ : V →₀ ℝ) (f : V → ℝ) (x : V) :
    finsuppMulFun φ f x = φ x * f x := rfl

private lemma summable_pair_mul_abs_sub_le {a b : V → ℝ} {w : V → V → ℝ} (hw : IsGraphWeight w)
    (ha : Summable (fun p : V × V ↦ w p.1 p.2 * (a p.1 - a p.2) ^ 2))
    (hb : Summable (fun p : V × V ↦ w p.1 p.2 * (b p.1 - b p.2) ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun p : V × V ↦ w p.1 p.2 * |a p.1 - a p.2| * |b p.1 - b p.2|) ∧
      ∑' p : V × V, w p.1 p.2 * |a p.1 - a p.2| * |b p.1 - b p.2| ≤
        (ε / 2) * (∑' p : V × V, w p.1 p.2 * (a p.1 - a p.2) ^ 2) +
          (2 * ε)⁻¹ * (∑' p : V × V, w p.1 p.2 * (b p.1 - b p.2) ^ 2) := by
  have hpt : ∀ p : V × V, w p.1 p.2 * |a p.1 - a p.2| * |b p.1 - b p.2| ≤
      (ε / 2) * (w p.1 p.2 * (a p.1 - a p.2) ^ 2) +
        (2 * ε)⁻¹ * (w p.1 p.2 * (b p.1 - b p.2) ^ 2) := fun p ↦ by
    have hsq : 0 ≤ (Real.sqrt ε * |a p.1 - a p.2| - (Real.sqrt ε)⁻¹ * |b p.1 - b p.2|) ^ 2 :=
      sq_nonneg _
    have hs1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hmul : |a p.1 - a p.2| * |b p.1 - b p.2| ≤
        (ε / 2) * (a p.1 - a p.2) ^ 2 + (2 * ε)⁻¹ * (b p.1 - b p.2) ^ 2 := by
      have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
      have hexp : 2 * |a p.1 - a p.2| * |b p.1 - b p.2| ≤
          ε * (a p.1 - a p.2) ^ 2 + ε⁻¹ * (b p.1 - b p.2) ^ 2 := by
        have h2 : (Real.sqrt ε * |a p.1 - a p.2| - (Real.sqrt ε)⁻¹ * |b p.1 - b p.2|) ^ 2 =
            ε * (a p.1 - a p.2) ^ 2 - 2 * |a p.1 - a p.2| * |b p.1 - b p.2| +
              ε⁻¹ * (b p.1 - b p.2) ^ 2 := by
          rw [sub_sq, mul_pow, mul_pow, hs1, inv_pow, hs1, sq_abs, sq_abs]
          have hcan : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 := mul_inv_cancel₀ hne
          linear_combination -2 * |a p.1 - a p.2| * |b p.1 - b p.2| * hcan
        linarith
      rw [← inv_mul_eq_div]
      have hinv : (2 * ε)⁻¹ = 2⁻¹ * ε⁻¹ := by rw [mul_inv_rev, mul_comm]
      rw [hinv]
      linarith
    calc w p.1 p.2 * |a p.1 - a p.2| * |b p.1 - b p.2|
        = w p.1 p.2 * (|a p.1 - a p.2| * |b p.1 - b p.2|) := by ring
      _ ≤ w p.1 p.2 * ((ε / 2) * (a p.1 - a p.2) ^ 2 + (2 * ε)⁻¹ * (b p.1 - b p.2) ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (hw.nonneg p.1 p.2)
      _ = (ε / 2) * (w p.1 p.2 * (a p.1 - a p.2) ^ 2) +
            (2 * ε)⁻¹ * (w p.1 p.2 * (b p.1 - b p.2) ^ 2) := by ring
  have hdom : Summable (fun p : V × V ↦
      (ε / 2) * (w p.1 p.2 * (a p.1 - a p.2) ^ 2) +
        (2 * ε)⁻¹ * (w p.1 p.2 * (b p.1 - b p.2) ^ 2)) :=
    (ha.mul_left _).add (hb.mul_left _)
  have hs : Summable (fun p : V × V ↦ w p.1 p.2 * |a p.1 - a p.2| * |b p.1 - b p.2|) :=
    Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (mul_nonneg (hw.nonneg p.1 p.2) (abs_nonneg _)) (abs_nonneg _))
      hpt hdom
  refine ⟨hs, ?_⟩
  calc ∑' p : V × V, w p.1 p.2 * |a p.1 - a p.2| * |b p.1 - b p.2|
      ≤ ∑' p : V × V, ((ε / 2) * (w p.1 p.2 * (a p.1 - a p.2) ^ 2) +
          (2 * ε)⁻¹ * (w p.1 p.2 * (b p.1 - b p.2) ^ 2)) := hs.tsum_le_tsum hpt hdom
    _ = (ε / 2) * (∑' p : V × V, w p.1 p.2 * (a p.1 - a p.2) ^ 2) +
          (2 * ε)⁻¹ * (∑' p : V × V, w p.1 p.2 * (b p.1 - b p.2) ^ 2) := by
        rw [(ha.mul_left _).tsum_add (hb.mul_left _), tsum_mul_left, tsum_mul_left]

private lemma summable_pair_sq_cutoff_sub_tendsto_zero {w : V → V → ℝ} (hw : IsGraphWeight w)
    {m : V → ℝ} (hm : IsNonDegenerateMeasure m) {η : ℕ → V →₀ ℝ}
    (hη01 : ∀ k x, 0 ≤ η k x ∧ η k x ≤ 1) (hη_lim : ∀ x, Tendsto (fun k ↦ η k x) atTop (nhds 1))
    (hη_gam : ∀ k x, beGamma w m (η k) x ≤ 1 / ((k : ℝ) + 1))
    {f : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)}
    (hf_en : Summable (fun p : V × V ↦ w p.1 p.2 * (f p.1 - f p.2) ^ 2)) :
    (∀ k, Summable (fun p : V × V ↦
        w p.1 p.2 * ((η k p.1 * f p.1 - η k p.2 * f p.2) - (f p.1 - f p.2)) ^ 2)) ∧
      Tendsto (fun k ↦ ∑' p : V × V,
        w p.1 p.2 * ((η k p.1 * f p.1 - η k p.2 * f p.2) - (f p.1 - f p.2)) ^ 2)
        atTop (nhds 0) := by
  have h1 : ∀ k, Summable (fun p : V × V ↦
      2 * (w p.1 p.2 * (1 - η k p.1) ^ 2 * (f p.1 - f p.2) ^ 2)) := fun k ↦ by
    refine Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)) (sq_nonneg _)))
      (fun p ↦ ?_) (hf_en.mul_left 2)
    have hsq : (1 - η k p.1) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 1 - η k p.1 := sub_nonneg.mpr (hη01 k p.1).2
      have hle : 1 - η k p.1 ≤ 1 := by linarith [(hη01 k p.1).1]
      nlinarith
    calc 2 * (w p.1 p.2 * (1 - η k p.1) ^ 2 * (f p.1 - f p.2) ^ 2)
        = (1 - η k p.1) ^ 2 * (2 * (w p.1 p.2 * (f p.1 - f p.2) ^ 2)) := by ring
      _ ≤ 1 * (2 * (w p.1 p.2 * (f p.1 - f p.2) ^ 2)) :=
          mul_le_mul_of_nonneg_right hsq
            (mul_nonneg zero_le_two (mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)))
      _ = 2 * (w p.1 p.2 * (f p.1 - f p.2) ^ 2) := one_mul _
  have h2 : ∀ k, Summable (fun p : V × V ↦
      2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.2) ^ 2)) := fun k ↦ by
    have hrow : ∀ y : V, Summable (fun x : V ↦
        w y x * (η k y - η k x) ^ 2 * (f y) ^ 2) := fun y ↦ by
      have hgam := HasFiniteGamma.of_bdd hw (C := 1) (fun x ↦ by
        rw [abs_of_nonneg (hη01 k x).1]; exact (hη01 k x).2) y
      exact ((hgam.congr fun x ↦ by ring) :
        Summable (fun x ↦ w y x * (η k y - η k x) ^ 2)).mul_right ((f y) ^ 2)
    have hprod_swap : Summable (fun p : V × V ↦
        w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.1) ^ 2) := by
      refine (summable_prod_of_nonneg fun p ↦
        mul_nonneg (mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)) (sq_nonneg _)).mpr ⟨hrow, ?_⟩
      refine Summable.of_nonneg_of_le (fun y ↦ tsum_nonneg fun x ↦
        mul_nonneg (mul_nonneg (hw.nonneg y x) (sq_nonneg _)) (sq_nonneg _)) (fun y ↦ ?_)
        ((SimpleGraph.weightedL2_summable_sq_mul_sq f).mul_left (2 / ((k : ℝ) + 1)))
      have hgam_eq : ∑' x, w y x * (η k y - η k x) ^ 2 * (f y) ^ 2 =
          2 * (m y * beGamma w m (η k) y) * (f y) ^ 2 := by
        rw [tsum_mul_right, beGamma_eq_tsum]
        have hts : ∑' x, w y x * (η k y - η k x) ^ 2 = ∑' x, w y x * (η k x - η k y) ^ 2 :=
          tsum_congr fun x ↦ by ring
        rw [hts]
        have hmy : m y ≠ 0 := (hm.pos y).ne'
        field_simp [hmy]
      rw [hgam_eq, sqrtMeasure_sq hm y]
      have hmn : 0 ≤ m y * (f y) ^ 2 := mul_nonneg (hm.pos y).le (sq_nonneg _)
      calc 2 * (m y * beGamma w m (η k) y) * (f y) ^ 2
          = 2 * beGamma w m (η k) y * (m y * (f y) ^ 2) := by ring
        _ ≤ 2 * (1 / ((k : ℝ) + 1)) * (m y * (f y) ^ 2) := by
            gcongr; exact hη_gam k y
        _ = (2 / ((k : ℝ) + 1)) * (m y * (f y) ^ 2) := by ring
    refine ((hprod_swap.comp_injective (Equiv.prodComm V V).injective).mul_left 2).congr fun p ↦ ?_
    change 2 * (w p.2 p.1 * (η k p.2 - η k p.1) ^ 2 * (f p.2) ^ 2) =
      2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.2) ^ 2)
    rw [hw.symm p.2 p.1]; ring
  have hpt_le : ∀ k (p : V × V),
      w p.1 p.2 * ((η k p.1 * f p.1 - η k p.2 * f p.2) - (f p.1 - f p.2)) ^ 2 ≤
        2 * (w p.1 p.2 * (1 - η k p.1) ^ 2 * (f p.1 - f p.2) ^ 2) +
          2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.2) ^ 2) := fun k p ↦ by
    have hid : (η k p.1 * f p.1 - η k p.2 * f p.2) - (f p.1 - f p.2) =
        -((1 - η k p.1) * (f p.1 - f p.2)) + (η k p.1 - η k p.2) * f p.2 := by ring
    have hsq : ((η k p.1 * f p.1 - η k p.2 * f p.2) - (f p.1 - f p.2)) ^ 2 ≤
        2 * ((1 - η k p.1) ^ 2 * (f p.1 - f p.2) ^ 2) +
          2 * ((η k p.1 - η k p.2) ^ 2 * (f p.2) ^ 2) := by
      rw [hid]
      nlinarith [sq_nonneg ((1 - η k p.1) * (f p.1 - f p.2) + (η k p.1 - η k p.2) * f p.2)]
    calc w p.1 p.2 * ((η k p.1 * f p.1 - η k p.2 * f p.2) - (f p.1 - f p.2)) ^ 2
        ≤ w p.1 p.2 * (2 * ((1 - η k p.1) ^ 2 * (f p.1 - f p.2) ^ 2) +
            2 * ((η k p.1 - η k p.2) ^ 2 * (f p.2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (hw.nonneg p.1 p.2)
      _ = 2 * (w p.1 p.2 * (1 - η k p.1) ^ 2 * (f p.1 - f p.2) ^ 2) +
            2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.2) ^ 2) := by ring
  have hs_diff : ∀ k, Summable (fun p : V × V ↦
      w p.1 p.2 * ((η k p.1 * f p.1 - η k p.2 * f p.2) - (f p.1 - f p.2)) ^ 2) := fun k ↦
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _))
      (hpt_le k) ((h1 k).add (h2 k))
  refine ⟨hs_diff, ?_⟩
  have ht1 : Tendsto (fun k ↦ ∑' p : V × V,
      2 * (w p.1 p.2 * (1 - η k p.1) ^ 2 * (f p.1 - f p.2) ^ 2)) atTop (nhds 0) := by
    have hlim0 : ∑' (_ : V × V), (0 : ℝ) = 0 := tsum_zero
    rw [← hlim0]
    refine tendsto_tsum_of_dominated (hf_en.mul_left 2) (fun k p ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_)
    · rw [abs_of_nonneg (mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)) (sq_nonneg _)))]
      have hsq : (1 - η k p.1) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ 1 - η k p.1 := sub_nonneg.mpr (hη01 k p.1).2
        have hle : 1 - η k p.1 ≤ 1 := by linarith [(hη01 k p.1).1]
        nlinarith
      calc 2 * (w p.1 p.2 * (1 - η k p.1) ^ 2 * (f p.1 - f p.2) ^ 2)
          ≤ 2 * (w p.1 p.2 * 1 * (f p.1 - f p.2) ^ 2) := by
            gcongr; exact hw.nonneg p.1 p.2
        _ = 2 * (w p.1 p.2 * (f p.1 - f p.2) ^ 2) := by ring
    · rw [abs_zero]
      exact mul_nonneg zero_le_two (mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _))
    · have hsub : Tendsto (fun k ↦ 1 - η k p.1) atTop (nhds (1 - 1)) :=
        tendsto_const_nhds.sub (hη_lim p.1)
      simpa using
        ((hsub.pow 2).const_mul (w p.1 p.2) |>.mul_const ((f p.1 - f p.2) ^ 2)).const_mul 2
  have ht2_le : ∀ k, ∑' p : V × V,
      2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.2) ^ 2) ≤
        (4 / ((k : ℝ) + 1)) * ‖f‖ ^ 2 := fun k ↦ by
    have hswap : (∑' p : V × V, 2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.2) ^ 2)) =
        ∑' p : V × V, 2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.1) ^ 2) := by
      rw [← (Equiv.prodComm V V).tsum_eq]
      refine tsum_congr fun p ↦ ?_
      change 2 * (w p.2 p.1 * (η k p.2 - η k p.1) ^ 2 * (f p.1) ^ 2) =
        2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.1) ^ 2)
      rw [hw.symm p.2 p.1]; ring
    have hs_swap : Summable (fun p : V × V ↦
        2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.1) ^ 2)) := by
      refine ((h2 k).comp_injective (Equiv.prodComm V V).injective).congr fun p ↦ ?_
      change 2 * (w p.2 p.1 * (η k p.2 - η k p.1) ^ 2 * (f p.1) ^ 2) =
        2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.1) ^ 2)
      rw [hw.symm p.2 p.1]; ring
    rw [hswap, hs_swap.tsum_prod]
    have hrow_eq : ∀ y : V, (∑' x : V, 2 * (w y x * (η k y - η k x) ^ 2 * (f y) ^ 2)) ≤
        (4 / ((k : ℝ) + 1)) * (m y * (f y) ^ 2) := fun y ↦ by
      rw [tsum_mul_left, tsum_mul_right]
      have hts : ∑' x, w y x * (η k y - η k x) ^ 2 = ∑' x, w y x * (η k x - η k y) ^ 2 :=
        tsum_congr fun x ↦ by ring
      rw [hts]
      have hmy : m y ≠ 0 := (hm.pos y).ne'
      have heq : 2 * ((∑' x, w y x * (η k x - η k y) ^ 2) * (f y) ^ 2) =
          4 * beGamma w m (η k) y * (m y * (f y) ^ 2) := by
        rw [beGamma_eq_tsum]
        field_simp [hmy]
        ring
      rw [heq]
      have hmn : 0 ≤ m y * (f y) ^ 2 := mul_nonneg (hm.pos y).le (sq_nonneg _)
      calc 4 * beGamma w m (η k) y * (m y * (f y) ^ 2)
          ≤ 4 * (1 / ((k : ℝ) + 1)) * (m y * (f y) ^ 2) := by gcongr; exact hη_gam k y
        _ = (4 / ((k : ℝ) + 1)) * (m y * (f y) ^ 2) := by ring
    have hs_lhs : Summable (fun y : V ↦
        ∑' x : V, 2 * (w y x * (η k y - η k x) ^ 2 * (f y) ^ 2)) :=
      (summable_prod_of_nonneg fun p ↦
        mul_nonneg zero_le_two
          (mul_nonneg (mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)) (sq_nonneg _))).mp
        hs_swap |>.2
    have hs_rhs : Summable (fun y : V ↦ (4 / ((k : ℝ) + 1)) * (m y * (f y) ^ 2)) :=
      ((SimpleGraph.weightedL2_summable_sq_mul_sq f).congr fun y ↦ by
        rw [sqrtMeasure_sq hm y]).mul_left _
    calc ∑' y : V, ∑' x : V, 2 * (w y x * (η k y - η k x) ^ 2 * (f y) ^ 2)
        ≤ ∑' y : V, (4 / ((k : ℝ) + 1)) * (m y * (f y) ^ 2) :=
          hs_lhs.tsum_le_tsum hrow_eq hs_rhs
      _ = (4 / ((k : ℝ) + 1)) * ‖f‖ ^ 2 := by
          rw [tsum_mul_left, SimpleGraph.weightedL2_norm_sq_eq_tsum]
          congr 1
          exact tsum_congr fun y ↦ by rw [sqrtMeasure_sq hm y]
  have ht2 : Tendsto (fun k ↦ ∑' p : V × V,
      2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.2) ^ 2)) atTop (nhds 0) := by
    have h4 : Tendsto (fun k : ℕ ↦ (4 / ((k : ℝ) + 1)) * ‖f‖ ^ 2) atTop (nhds 0) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (4 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hdiv.mul_const (‖f‖ ^ 2)
    refine squeeze_zero (fun k ↦ tsum_nonneg fun p ↦
      mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)) (sq_nonneg _))) ht2_le h4
  refine squeeze_zero
    (fun k ↦ tsum_nonneg fun p ↦ mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)) (fun k ↦ ?_)
    (by simpa using ht1.add ht2)
  calc ∑' p : V × V, w p.1 p.2 * ((η k p.1 * f p.1 - η k p.2 * f p.2) - (f p.1 - f p.2)) ^ 2
      ≤ ∑' p : V × V, (2 * (w p.1 p.2 * (1 - η k p.1) ^ 2 * (f p.1 - f p.2) ^ 2) +
          2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.2) ^ 2)) :=
        (hs_diff k).tsum_le_tsum (hpt_le k) ((h1 k).add (h2 k))
    _ = (∑' p : V × V, 2 * (w p.1 p.2 * (1 - η k p.1) ^ 2 * (f p.1 - f p.2) ^ 2)) +
          ∑' p : V × V, 2 * (w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (f p.2) ^ 2) :=
        (h1 k).tsum_add (h2 k)

private lemma summable_pair_sq_of_extSchrodingerForm_lt_top {w : V → V → ℝ} (hw : IsGraphWeight w)
    {f : V → ℝ} (hf : extSchrodingerForm w 0 f < ⊤) :
    Summable (fun p : V × V ↦ w p.1 p.2 * (f p.1 - f p.2) ^ 2) := by
  rw [extSchrodingerForm_def] at hf
  simp only [Pi.zero_apply, zero_mul, ENNReal.ofReal_zero, tsum_zero, add_zero] at hf
  have hts_ne : (∑' p : V × V, ENNReal.ofReal (w p.1 p.2 * (f p.1 - f p.2) ^ 2)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by norm_num)] at hf
    exact lt_irrefl ⊤ hf
  have hnn : Summable (fun p : V × V ↦ Real.toNNReal (w p.1 p.2 * (f p.1 - f p.2) ^ 2)) := by
    refine ENNReal.tsum_coe_ne_top_iff_summable.mp ?_
    refine ne_top_of_le_ne_top hts_ne (tsum_le_tsum fun p ↦ ?_)
    simp [Real.toNNReal_of_nonneg (mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)),
      ENNReal.coe_nnreal_eq]
  exact (NNReal.summable_coe.mpr hnn).congr fun p ↦
    Real.coe_toNNReal _ (mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _))

/-- Completeness integration-by-parts inequality for `h = beGammaL2 hw hm u`: if
`-Δ h ≤ g₀` pointwise with `∑_y m(y) |g₀(y)| < ∞`, then for every nonnegative `ψ ∈ D(L)`,
`⟪L ψ, h⟫_m ≤ ∑_y m(y) ψ(y) g₀(y)`. -/
theorem inner_friedrichsNegLaplacian_beGammaL2_le {w : V → V → ℝ} (hw : IsGraphWeight w)
    {m : V → ℝ} (hm : IsNonDegenerateMeasure m) (hcomp : IsCompleteGraph w m)
    (u : (friedrichsNegLaplacian hw hm).domain) {g₀ : V → ℝ}
    (hg₀_le : ∀ y, -measureLaplacian w m (beGammaL2 hw hm u) y ≤ g₀ y)
    (hg₀_sum : Summable (fun y ↦ m y * |g₀ y|))
    (ψ : (friedrichsNegLaplacian hw hm).domain)
    (hψ_nn : ∀ y, 0 ≤ (ψ : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) y) :
    ⟪friedrichsNegLaplacian hw hm ψ, beGammaL2 hw hm u⟫_ℝ ≤
      ∑' y, m y * (ψ : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) y * g₀ y := by
  let H := SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
  let L := friedrichsNegLaplacian hw hm
  let h : H := beGammaL2 hw hm u
  let ψf : H := ψ
  obtain ⟨η, hη01, _, hη_lim, hη_gam⟩ := hcomp
  obtain ⟨c, hc, hcm⟩ := hm.exists_pos_le
  obtain ⟨hsumm_mh, _⟩ := summable_measure_mul_beGamma_of_mem_domain hw hm u
  have hh_nn : ∀ y, 0 ≤ h y := fun y ↦ by
    rw [beGammaL2_apply]; exact beGamma_nonneg hw (hm.pos y).le _
  let Ch : ℝ := c⁻¹ * ⟪(u : H), L u⟫_ℝ
  have hCh : ∀ y, h y ≤ Ch := fun y ↦ by
    rw [beGammaL2_apply]
    exact beGamma_le_of_mem_friedrichsNegLaplacian_domain hw hm u hc hcm y
  have hCh_nn : 0 ≤ Ch :=
    mul_nonneg (inv_nonneg.mpr hc.le) (by simpa using hasLowerBound_friedrichsNegLaplacian hw hm u)
  have hh_inf : InFormalDomain w h := inFormalDomain_weightedL2 hw hm h
  have hψ_inf : InFormalDomain w ψf := inFormalDomain_weightedL2 hw hm ψf
  let hk : ℕ → V →₀ ℝ := fun k ↦ finsuppMulFun (η k) h
  let hk2 : ℕ → V →₀ ℝ := fun k ↦ finsuppMulFun (η k) (fun y ↦ η k y * h y)
  have h_ext_cut : ∀ k, extSchrodingerForm w 0 (hk k) ≤
      ENNReal.ofReal (Ch * (∑' y, m y * |g₀ y|) + Ch * (∑' y, m y * beGamma w m u y)) := fun k ↦ by
    rw [extSchrodingerForm_coe_finsupp hw (q := 0) (fun _ ↦ le_rfl) (hk k),
      schrodingerForm_eq]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit_id : ∀ p : V × V,
        w p.1 p.2 * (hk k p.1 - hk k p.2) ^ 2 =
          w p.1 p.2 * (hk2 k p.1 - hk2 k p.2) * (h p.1 - h p.2) +
            w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * h p.1 * h p.2 := fun p ↦ by
      simp only [hk, hk2, finsuppMulFun_apply]
      ring
    have hs1 : Summable (fun p : V × V ↦ w p.1 p.2 * (hk2 k p.1 - hk2 k p.2) * (h p.1 - h p.2)) :=
      summable_prod_edge_diff hw hh_inf (hk2 k) |>.congr fun _ ↦ by ring
    have hdom : Summable (fun p : V × V ↦ w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (Ch * h p.1)) := by
      refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (mul_nonneg (hw.nonneg p.1 p.2)
        (sq_nonneg _)) (mul_nonneg hCh_nn (hh_nn p.1))).mpr ⟨fun x ↦ ?_, ?_⟩
      · have hgam := HasFiniteGamma.of_bdd hw (C := 1) (fun z ↦ by
          rw [abs_of_nonneg (hη01 k z).1]; exact (hη01 k z).2) x
        exact ((hgam.congr fun y ↦ by ring) :
          Summable (fun y ↦ w x y * (η k x - η k y) ^ 2)).mul_right (Ch * h x)
      · refine Summable.of_nonneg_of_le
          (fun x ↦ tsum_nonneg fun y ↦ mul_nonneg (mul_nonneg (hw.nonneg x y) (sq_nonneg _))
            (mul_nonneg hCh_nn (hh_nn x)))
          (fun x ↦ ?_)
          ((hsumm_mh.congr fun y ↦ by rw [← beGammaL2_apply hw hm u y]).mul_left (2 * Ch))
        have hrow : ∑' y, w x y * (η k x - η k y) ^ 2 * (Ch * h x) =
            2 * Ch * beGamma w m (η k) x * (m x * h x) := by
          rw [tsum_mul_right, beGamma_eq_tsum]
          have hts : ∑' y, w x y * (η k x - η k y) ^ 2 = ∑' y, w x y * (η k y - η k x) ^ 2 :=
            tsum_congr fun y ↦ by ring
          rw [hts]
          have hmx : m x ≠ 0 := (hm.pos x).ne'
          field_simp [hmx]
        rw [hrow]
        have hgam1 : beGamma w m (η k) x ≤ 1 :=
          (hη_gam k x).trans (div_le_one_of_le₀ (by linarith) (by positivity))
        have hmh_nn : 0 ≤ m x * h x := mul_nonneg (hm.pos x).le (hh_nn x)
        calc 2 * Ch * beGamma w m (η k) x * (m x * h x)
            ≤ 2 * Ch * 1 * (m x * h x) := by gcongr
          _ = 2 * Ch * (m x * h x) := by ring
    have hs2 : Summable (fun p : V × V ↦ w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * h p.1 * h p.2) := by
      refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (hw.nonneg p.1 p.2) (sq_nonneg _)) (hh_nn p.1)) (hh_nn p.2)) (fun p ↦ ?_) hdom
      calc w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * h p.1 * h p.2
          = w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (h p.2 * h p.1) := by ring
        _ ≤ w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (Ch * h p.1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCh p.2) (hh_nn p.1))
              (mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _))
    have hsum_split : (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (hk k p.1 - hk k p.2) ^ 2 =
        (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (hk2 k p.1 - hk2 k p.2) * (h p.1 - h p.2) +
          (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * h p.1 * h p.2 := by
      rw [← mul_add, ← hs1.tsum_add hs2]
      congr 1
      exact tsum_congr hsplit_id
    have hpart1 : (1 / 2 : ℝ) *
        ∑' p : V × V, w p.1 p.2 * (hk2 k p.1 - hk2 k p.2) * (h p.1 - h p.2) ≤
        Ch * ∑' y, m y * |g₀ y| := by
      rw [← tsum_measure_mul_neg_laplacian_eq_half hw hm.pos (hk2 k) hh_inf,
        tsum_measure_mul_neg_laplacian_eq_green hw hm.pos (hk2 k) hh_inf]
      have hterm : ∀ y ∈ (hk2 k).support,
          m y * hk2 k y * (-measureLaplacian w m h y) ≤ m y * Ch * |g₀ y| := fun y _ ↦ by
        have hcoeff : 0 ≤ m y * hk2 k y := by
          simp only [hk2, finsuppMulFun_apply]
          exact mul_nonneg (hm.pos y).le
            (mul_nonneg (hη01 k y).1 (mul_nonneg (hη01 k y).1 (hh_nn y)))
        have hcoeff_le : m y * hk2 k y ≤ m y * Ch := by
          simp only [hk2, finsuppMulFun_apply]
          refine mul_le_mul_of_nonneg_left ?_ (hm.pos y).le
          calc η k y * (η k y * h y)
              ≤ 1 * (1 * h y) := mul_le_mul (hη01 k y).2
                  (mul_le_mul_of_nonneg_right (hη01 k y).2 (hh_nn y))
                  (mul_nonneg (hη01 k y).1 (hh_nn y)) zero_le_one
            _ = h y := by ring
            _ ≤ Ch := hCh y
        calc m y * hk2 k y * (-measureLaplacian w m h y)
            ≤ m y * hk2 k y * g₀ y := mul_le_mul_of_nonneg_left (hg₀_le y) hcoeff
          _ ≤ m y * hk2 k y * |g₀ y| := mul_le_mul_of_nonneg_left (le_abs_self _) hcoeff
          _ ≤ m y * Ch * |g₀ y| := mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
      calc ∑ y ∈ (hk2 k).support, m y * hk2 k y * (-measureLaplacian w m h y)
          ≤ ∑ y ∈ (hk2 k).support, m y * Ch * |g₀ y| := Finset.sum_le_sum hterm
        _ ≤ ∑' y, m y * Ch * |g₀ y| :=
            (hg₀_sum.mul_left Ch |>.congr fun _ ↦ by ring).sum_le_tsum _
              fun y _ ↦ mul_nonneg (mul_nonneg (hm.pos y).le hCh_nn) (abs_nonneg _)
        _ = Ch * ∑' y, m y * |g₀ y| := by
            rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
    have hpart2 : (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * h p.1 * h p.2 ≤
        Ch * ∑' y, m y * beGamma w m u y := by
      have hle_dom : (1 / 2 : ℝ) *
          ∑' p : V × V, w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * h p.1 * h p.2 ≤
          (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (Ch * h p.1) := by
        refine mul_le_mul_of_nonneg_left (hs2.tsum_le_tsum (fun p ↦ ?_) hdom) (by norm_num)
        calc w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * h p.1 * h p.2
            = w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (h p.2 * h p.1) := by ring
          _ ≤ w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (Ch * h p.1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCh p.2) (hh_nn p.1))
                (mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _))
      have hprod_eq : (1 / 2 : ℝ) *
          ∑' p : V × V, w p.1 p.2 * (η k p.1 - η k p.2) ^ 2 * (Ch * h p.1) =
          Ch * ∑' x, m x * beGamma w m (η k) x * h x := by
        rw [hdom.tsum_prod, ← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun x ↦ ?_
        dsimp only
        rw [tsum_mul_right, beGamma_eq_tsum]
        have hts : ∑' y, w x y * (η k x - η k y) ^ 2 = ∑' y, w x y * (η k y - η k x) ^ 2 :=
          tsum_congr fun y ↦ by ring
        rw [hts]
        have hmx : m x ≠ 0 := (hm.pos x).ne'
        field_simp [hmx]
      have hsum_le : ∑' x, m x * beGamma w m (η k) x * h x ≤ ∑' y, m y * beGamma w m u y := by
        have hs_rhs : Summable (fun x ↦ m x * h x) := hsumm_mh.congr fun x ↦ by rw [beGammaL2_apply]
        have hs_lhs : Summable (fun x ↦ m x * beGamma w m (η k) x * h x) := by
          refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (mul_nonneg (hm.pos x).le
            (beGamma_nonneg hw (hm.pos x).le _)) (hh_nn x)) (fun x ↦ ?_) hs_rhs
          have hgam1 : beGamma w m (η k) x ≤ 1 :=
            (hη_gam k x).trans (div_le_one_of_le₀ (by linarith) (by positivity))
          calc m x * beGamma w m (η k) x * h x
              = beGamma w m (η k) x * (m x * h x) := by ring
            _ ≤ 1 * (m x * h x) := mul_le_mul_of_nonneg_right hgam1
                (mul_nonneg (hm.pos x).le (hh_nn x))
            _ = m x * h x := one_mul _
        have hle1 : ∑' x, m x * beGamma w m (η k) x * h x ≤ ∑' x, m x * h x := by
          refine hs_lhs.tsum_le_tsum (fun x ↦ ?_) hs_rhs
          have hgam1 : beGamma w m (η k) x ≤ 1 :=
            (hη_gam k x).trans (div_le_one_of_le₀ (by linarith) (by positivity))
          calc m x * beGamma w m (η k) x * h x
              = beGamma w m (η k) x * (m x * h x) := by ring
            _ ≤ 1 * (m x * h x) := mul_le_mul_of_nonneg_right hgam1
                (mul_nonneg (hm.pos x).le (hh_nn x))
            _ = m x * h x := one_mul _
        exact hle1.trans_eq (tsum_congr fun x ↦ by rw [beGammaL2_apply])
      have hmul_le := mul_le_mul_of_nonneg_left hsum_le hCh_nn
      linarith
    linarith
  have hh_ext_lt : extSchrodingerForm w 0 h < ⊤ := by
    have hpt_h : ∀ y, Tendsto (fun k ↦ (hk k : V → ℝ) y) atTop (nhds (h y)) := fun y ↦ by
      simpa [hk] using (hη_lim y).mul_const (h y)
    have hfat := extSchrodingerForm_le_liminf (b := w) (q := 0) hpt_h
    have hlim_le : Filter.liminf (fun k ↦ extSchrodingerForm w 0 (hk k)) atTop ≤
        ENNReal.ofReal (Ch * (∑' y, m y * |g₀ y|) + Ch * (∑' y, m y * beGamma w m u y)) := by
      rw [Filter.liminf_eq_iSup_iInf]
      exact iSup₂_le fun S hS ↦ by
        obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hS
        exact iInf₂_le_of_le N (hN N le_rfl) (h_ext_cut N)
    exact (hfat.trans hlim_le).trans_lt ENNReal.ofReal_lt_top
  have hh_en : Summable (fun p : V × V ↦ w p.1 p.2 * (h p.1 - h p.2) ^ 2) :=
    summable_pair_sq_of_extSchrodingerForm_lt_top hw hh_ext_lt
  have hψ_ext_lt : extSchrodingerForm w 0 ψf < ⊤ :=
    (extSchrodingerForm_le_inner_friedrichsNegLaplacian hw hm ψ).trans_lt ENNReal.ofReal_lt_top
  have hψ_en : Summable (fun p : V × V ↦ w p.1 p.2 * (ψf p.1 - ψf p.2) ^ 2) :=
    summable_pair_sq_of_extSchrodingerForm_lt_top hw hψ_ext_lt
  have h_hψ_sum : Summable (fun p : V × V ↦ w p.1 p.2 * (h p.1 - h p.2) * (ψf p.1 - ψf p.2)) :=
    Summable.of_abs ((summable_pair_mul_abs_sub_le hw hh_en hψ_en zero_lt_one).1.congr fun p ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (hw.nonneg p.1 p.2)])
  have h_lim_h : Tendsto (fun k ↦
      (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (hk k p.1 - hk k p.2) * (ψf p.1 - ψf p.2))
      atTop
      (nhds ((1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (h p.1 - h p.2) * (ψf p.1 - ψf p.2))) := by
    have ⟨hs_diff, h_diff_tend⟩ :=
      summable_pair_sq_cutoff_sub_tendsto_zero hw hm hη01 hη_lim hη_gam hh_en
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Eψ : ℝ := ∑' p : V × V, w p.1 p.2 * (ψf p.1 - ψf p.2) ^ 2
    have hEψ_nn : 0 ≤ Eψ := tsum_nonneg fun p ↦ mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)
    let δ : ℝ := ε / (Eψ + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h_diff_tend) (2 * δ * ε) (by positivity)
    refine ⟨K, fun k hk_ge ↦ ?_⟩
    have hs_k : Summable (fun p : V × V ↦
        w p.1 p.2 * (hk k p.1 - hk k p.2) * (ψf p.1 - ψf p.2)) :=
      (summable_prod_edge_diff hw hψ_inf (hk k)).congr fun _ ↦ by ring
    have hsub_eq :
        (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (hk k p.1 - hk k p.2) * (ψf p.1 - ψf p.2) -
        (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (h p.1 - h p.2) * (ψf p.1 - ψf p.2) =
        (1 / 2 : ℝ) * ∑' p : V × V,
          w p.1 p.2 * ((hk k p.1 - hk k p.2) - (h p.1 - h p.2)) * (ψf p.1 - ψf p.2) := by
      rw [← mul_sub, ← hs_k.tsum_sub h_hψ_sum]
      congr 1; exact tsum_congr fun _ ↦ by ring
    have hcs := summable_pair_mul_abs_sub_le hw
      (a := ψf) (b := fun x ↦ hk k x - h x)
      hψ_en ((hs_diff k).congr fun p ↦ by simp only [hk, finsuppMulFun_apply]; ring) hδ
    have habs_sub : |∑' p : V × V,
        w p.1 p.2 * ((hk k p.1 - hk k p.2) - (h p.1 - h p.2)) * (ψf p.1 - ψf p.2)| ≤
        ∑' p : V × V,
          w p.1 p.2 * |ψf p.1 - ψf p.2| * |(hk k p.1 - h p.1) - (hk k p.2 - h p.2)| := by
      have hs_sub := hs_k.sub h_hψ_sum
      have h1 : |∑' p : V × V, w p.1 p.2 * ((hk k p.1 - hk k p.2) - (h p.1 - h p.2)) *
          (ψf p.1 - ψf p.2)| ≤
          ∑' p : V × V, |w p.1 p.2 * ((hk k p.1 - hk k p.2) - (h p.1 - h p.2)) *
            (ψf p.1 - ψf p.2)| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (hs_sub.congr fun _ ↦ by ring).norm
      refine h1.trans_eq (tsum_congr fun p ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hw.nonneg p.1 p.2), mul_assoc,
        mul_comm |(hk k p.1 - hk k p.2) - (h p.1 - h p.2)| |ψf p.1 - ψf p.2|, ← mul_assoc]
      congr 1; congr 1; ring_nf
    have hk_bd : ∑' p : V × V, w p.1 p.2 * ((hk k p.1 - h p.1) - (hk k p.2 - h p.2)) ^ 2 <
        2 * δ * ε := by
      have hk_dist := hK k hk_ge
      have hnn : 0 ≤ ∑' p : V × V,
          w p.1 p.2 * ((η k p.1 * h p.1 - η k p.2 * h p.2) - (h p.1 - h p.2)) ^ 2 :=
        tsum_nonneg fun p ↦ mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk_dist
      refine lt_of_eq_of_lt (tsum_congr fun p ↦ ?_) hk_dist
      simp only [hk, finsuppMulFun_apply]; ring_nf
    have hbound1 : (2 * δ)⁻¹ * (∑' p : V × V,
        w p.1 p.2 * ((hk k p.1 - h p.1) - (hk k p.2 - h p.2)) ^ 2) < ε := by
      rw [inv_mul_lt_iff₀ (by positivity)]
      exact hk_bd
    have hbound2 : (δ / 2) * Eψ < ε / 2 := by
      have hlt : Eψ / (Eψ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc (δ / 2) * Eψ = (ε / 2) * (Eψ / (Eψ + 1)) := by dsimp only [δ]; ring
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt (by linarith)
        _ = ε / 2 := mul_one _
    rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑' p : V × V,
            w p.1 p.2 * ((hk k p.1 - hk k p.2) - (h p.1 - h p.2)) * (ψf p.1 - ψf p.2)|
        ≤ (1 / 2 : ℝ) * ((δ / 2) * Eψ + (2 * δ)⁻¹ * ∑' p : V × V,
            w p.1 p.2 * ((hk k p.1 - h p.1) - (hk k p.2 - h p.2)) ^ 2) :=
          mul_le_mul_of_nonneg_left (habs_sub.trans hcs.2) (by norm_num)
      _ < (1 / 2 : ℝ) * (ε / 2 + ε) :=
          mul_lt_mul_of_pos_left (add_lt_add hbound2 hbound1) (by norm_num)
      _ < ε := by linarith
  have h_inner_hk_tend : Tendsto (fun k ↦
      ⟪L ψ, SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) (hk k)⟫_ℝ)
      atTop (nhds ⟪L ψ, h⟫_ℝ) := by
    have h_l2_tend : Tendsto (fun k ↦
        SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) (hk k))
        atTop (nhds h) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_tend : Tendsto (fun k ↦
          ‖SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) (hk k) - h‖ ^ 2)
          atTop (nhds 0) := by
        have hlim0 : ∑' (_ : V), (0 : ℝ) = 0 := tsum_zero
        have heq_sum : ∀ k,
            ‖SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) (hk k) - h‖ ^ 2 =
              ∑' y : V, m y * (1 - η k y) ^ 2 * (h y) ^ 2 := fun k ↦ by
          rw [SimpleGraph.weightedL2_norm_sq_eq_tsum]
          refine tsum_congr fun y ↦ ?_
          rw [sqrtMeasure_sq hm y, SimpleGraph.weightedL2_apply_sub,
            SimpleGraph.finsuppToWeightedL2_apply]
          simp only [hk, finsuppMulFun_apply]
          ring
        simp_rw [heq_sum]
        rw [← hlim0]
        refine tendsto_tsum_of_dominated
          ((SimpleGraph.weightedL2_summable_sq_mul_sq h).congr fun y ↦ by
            rw [sqrtMeasure_sq hm y])
          (fun k y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
        · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hm.pos y).le (sq_nonneg _)) (sq_nonneg _))]
          have hsq : (1 - η k y) ^ 2 ≤ 1 := by
            have h0 : 0 ≤ 1 - η k y := sub_nonneg.mpr (hη01 k y).2
            have hle : 1 - η k y ≤ 1 := by linarith [(hη01 k y).1]
            nlinarith
          calc m y * (1 - η k y) ^ 2 * (h y) ^ 2
              = (1 - η k y) ^ 2 * (m y * (h y) ^ 2) := by ring
            _ ≤ 1 * (m y * (h y) ^ 2) :=
                mul_le_mul_of_nonneg_right hsq (mul_nonneg (hm.pos y).le (sq_nonneg _))
            _ = m y * (h y) ^ 2 := one_mul _
        · rw [abs_zero]
          exact mul_nonneg (hm.pos y).le (sq_nonneg _)
        · have hsub : Tendsto (fun k ↦ 1 - η k y) atTop (nhds (1 - 1)) :=
            tendsto_const_nhds.sub (hη_lim y)
          simpa using ((hsub.pow 2).const_mul (m y)).mul_const ((h y) ^ 2)
      have hsqrt : Tendsto (fun k ↦ Real.sqrt
          (‖SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) (hk k) - h‖ ^ 2))
          atTop (nhds (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
    exact tendsto_const_nhds.inner h_l2_tend
  have h_inner_hk_eq : ∀ k,
      ⟪L ψ, SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) (hk k)⟫_ℝ =
        (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (hk k p.1 - hk k p.2) * (ψf p.1 - ψf p.2) := by
    intro k
    let vk : L.domain :=
      ⟨SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) (hk k),
        finsupp_mem_friedrichsNegLaplacian_domain hw hm (hk k)⟩
    have hfa := (isSelfAdjoint_friedrichsNegLaplacian hw hm).isFormalAdjoint ψ vk
    have hcore : L vk = negLaplacianCore hw hm ⟨vk.1, ⟨hk k, rfl⟩⟩ :=
      ((le_friedrichsNegLaplacian hw hm).2 rfl).symm
    change ⟪(friedrichsNegLaplacian hw hm ψ : H), (vk : H)⟫_ℝ = _
    rw [hfa, show (friedrichsNegLaplacian hw hm vk : H) = L vk from rfl,
      hcore, SimpleGraph.weightedL2_inner_eq_tsum]
    have hts : ∑' y : V, (sqrtMeasure m y) ^ 2 * ψf y *
        (negLaplacianCore hw hm ⟨vk.1, ⟨hk k, rfl⟩⟩ y) =
        ∑' y : V, m y * (-measureLaplacian w m (hk k) y) * ψf y :=
      tsum_congr fun y ↦ by
        rw [sqrtMeasure_sq hm y, negLaplacianCore_apply_finsupp]
        ring
    rw [hts, tsum_measure_mul_neg_laplacian_eq_half hw hm.pos (hk k) hψ_inf]
  have h_lhs_eq : ⟪L ψ, h⟫_ℝ =
      (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (h p.1 - h p.2) * (ψf p.1 - ψf p.2) :=
    tendsto_nhds_unique (h_inner_hk_tend.congr fun k ↦ h_inner_hk_eq k) h_lim_h
  let ψk : ℕ → V →₀ ℝ := fun j ↦ finsuppMulFun (η j) ψf
  have h_lim_ψ : Tendsto (fun j ↦
      (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (h p.1 - h p.2) * (ψk j p.1 - ψk j p.2))
      atTop
      (nhds ((1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (h p.1 - h p.2) * (ψf p.1 - ψf p.2))) := by
    have ⟨hs_diff, h_diff_tend⟩ :=
      summable_pair_sq_cutoff_sub_tendsto_zero hw hm hη01 hη_lim hη_gam hψ_en
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Eh : ℝ := ∑' p : V × V, w p.1 p.2 * (h p.1 - h p.2) ^ 2
    have hEh_nn : 0 ≤ Eh := tsum_nonneg fun p ↦ mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)
    let δ : ℝ := ε / (Eh + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp h_diff_tend) (2 * δ * ε) (by positivity)
    refine ⟨J, fun j hj_ge ↦ ?_⟩
    have hs_j : Summable (fun p : V × V ↦
        w p.1 p.2 * (h p.1 - h p.2) * (ψk j p.1 - ψk j p.2)) := by
      refine ((summable_prod_edge_diff hw hh_inf (ψk j)).congr fun p ↦ by ring)
    have hsub_eq : (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (h p.1 - h p.2) * (ψk j p.1 - ψk j p.2) -
        (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (h p.1 - h p.2) * (ψf p.1 - ψf p.2) =
        (1 / 2 : ℝ) * ∑' p : V × V,
          w p.1 p.2 * (h p.1 - h p.2) * ((ψk j p.1 - ψk j p.2) - (ψf p.1 - ψf p.2)) := by
      rw [← mul_sub, ← hs_j.tsum_sub h_hψ_sum]
      congr 1; exact tsum_congr fun _ ↦ by ring
    have hcs := summable_pair_mul_abs_sub_le hw
      (a := h) (b := fun x ↦ ψk j x - ψf x)
      hh_en ((hs_diff j).congr fun p ↦ by simp only [ψk, finsuppMulFun_apply]; ring) hδ
    have habs_sub : |∑' p : V × V,
        w p.1 p.2 * (h p.1 - h p.2) * ((ψk j p.1 - ψk j p.2) - (ψf p.1 - ψf p.2))| ≤
        ∑' p : V × V,
          w p.1 p.2 * |h p.1 - h p.2| * |(ψk j p.1 - ψf p.1) - (ψk j p.2 - ψf p.2)| := by
      have hs_sub := hs_j.sub h_hψ_sum
      have h1 : |∑' p : V × V, w p.1 p.2 * (h p.1 - h p.2) *
          ((ψk j p.1 - ψk j p.2) - (ψf p.1 - ψf p.2))| ≤
          ∑' p : V × V, |w p.1 p.2 * (h p.1 - h p.2) *
            ((ψk j p.1 - ψk j p.2) - (ψf p.1 - ψf p.2))| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (hs_sub.congr fun _ ↦ by ring).norm
      refine h1.trans_eq (tsum_congr fun p ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hw.nonneg p.1 p.2)]
      congr 1; ring_nf
    have hj_bd : ∑' p : V × V, w p.1 p.2 * ((ψk j p.1 - ψf p.1) - (ψk j p.2 - ψf p.2)) ^ 2 <
        2 * δ * ε := by
      have hj_dist := hJ j hj_ge
      have hnn : 0 ≤ ∑' p : V × V,
          w p.1 p.2 * ((η j p.1 * ψf p.1 - η j p.2 * ψf p.2) - (ψf p.1 - ψf p.2)) ^ 2 :=
        tsum_nonneg fun p ↦ mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hj_dist
      refine lt_of_eq_of_lt (tsum_congr fun p ↦ ?_) hj_dist
      simp only [ψk, finsuppMulFun_apply]; ring_nf
    have hbound1 : (2 * δ)⁻¹ * (∑' p : V × V,
        w p.1 p.2 * ((ψk j p.1 - ψf p.1) - (ψk j p.2 - ψf p.2)) ^ 2) < ε := by
      rw [inv_mul_lt_iff₀ (by positivity)]
      exact hj_bd
    have hbound2 : (δ / 2) * Eh < ε / 2 := by
      have hlt : Eh / (Eh + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc (δ / 2) * Eh = (ε / 2) * (Eh / (Eh + 1)) := by dsimp only [δ]; ring
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt (by linarith)
        _ = ε / 2 := mul_one _
    rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑' p : V × V,
            w p.1 p.2 * (h p.1 - h p.2) * ((ψk j p.1 - ψk j p.2) - (ψf p.1 - ψf p.2))|
        ≤ (1 / 2 : ℝ) * ((δ / 2) * Eh + (2 * δ)⁻¹ * ∑' p : V × V,
            w p.1 p.2 * ((ψk j p.1 - ψf p.1) - (ψk j p.2 - ψf p.2)) ^ 2) :=
          mul_le_mul_of_nonneg_left (habs_sub.trans hcs.2) (by norm_num)
      _ < (1 / 2 : ℝ) * (ε / 2 + ε) :=
          mul_lt_mul_of_pos_left (add_lt_add hbound2 hbound1) (by norm_num)
      _ < ε := by linarith
  have h_step_j : ∀ j,
      (1 / 2 : ℝ) * ∑' p : V × V, w p.1 p.2 * (h p.1 - h p.2) * (ψk j p.1 - ψk j p.2) ≤
        ∑' y : V, m y * η j y * ψf y * g₀ y := fun j ↦ by
    have hswap : (∑' p : V × V, w p.1 p.2 * (h p.1 - h p.2) * (ψk j p.1 - ψk j p.2)) =
        ∑' p : V × V, w p.1 p.2 * (ψk j p.1 - ψk j p.2) * (h p.1 - h p.2) :=
      tsum_congr fun _ ↦ by ring
    rw [hswap, ← tsum_measure_mul_neg_laplacian_eq_half hw hm.pos (ψk j) hh_inf,
      tsum_measure_mul_neg_laplacian_eq_green hw hm.pos (ψk j) hh_inf]
    have hterm : ∀ y ∈ (ψk j).support,
        m y * ψk j y * (-measureLaplacian w m h y) ≤ m y * η j y * ψf y * g₀ y := fun y _ ↦ by
      have hcoeff : 0 ≤ m y * ψk j y := by
        simp only [ψk, finsuppMulFun_apply]
        exact mul_nonneg (hm.pos y).le (mul_nonneg (hη01 j y).1 (hψ_nn y))
      calc m y * ψk j y * (-measureLaplacian w m h y)
          ≤ m y * ψk j y * g₀ y := mul_le_mul_of_nonneg_left (hg₀_le y) hcoeff
        _ = m y * η j y * ψf y * g₀ y := by simp only [ψk, finsuppMulFun_apply]; ring
    have hsum_eq : ∑ y ∈ (ψk j).support, m y * η j y * ψf y * g₀ y =
        ∑' y : V, m y * η j y * ψf y * g₀ y := by
      refine (tsum_eq_sum (s := (ψk j).support) fun y hy ↦ ?_).symm
      have h0 := Finsupp.notMem_support_iff.mp hy
      simp only [ψk, finsuppMulFun_apply] at h0
      have heq : m y * η j y * ψf y * g₀ y = m y * (η j y * ψf y) * g₀ y := by ring
      rw [heq, h0, mul_zero, zero_mul]
    rw [← hsum_eq]
    exact Finset.sum_le_sum hterm
  obtain ⟨Cψ, _, hCψ⟩ := exists_abs_weightedL2_bound hm ψf
  have h_rhs_tend : Tendsto (fun j ↦ ∑' y : V, m y * η j y * ψf y * g₀ y) atTop
      (nhds (∑' y : V, m y * ψf y * g₀ y)) := by
    refine tendsto_tsum_of_dominated
      ((hg₀_sum.mul_left Cψ |>.congr fun y ↦ by ring) :
        Summable (fun y ↦ Cψ * (m y * |g₀ y|)))
      (fun j y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hm.pos y).le, abs_of_nonneg (hη01 j y).1]
      calc m y * η j y * |ψf y| * |g₀ y|
          ≤ m y * 1 * Cψ * |g₀ y| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left (hη01 j y).2 (hm.pos y).le) (hCψ y)
                (abs_nonneg _) (mul_nonneg (hm.pos y).le zero_le_one))
              (abs_nonneg _)
        _ = Cψ * (m y * |g₀ y|) := by ring
    · rw [abs_mul, abs_mul, abs_of_nonneg (hm.pos y).le]
      calc m y * |ψf y| * |g₀ y|
          ≤ m y * Cψ * |g₀ y| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCψ y) (hm.pos y).le)
              (abs_nonneg _)
        _ = Cψ * (m y * |g₀ y|) := by ring
    · have h1 := (hη_lim y).const_mul (m y) |>.mul_const (ψf y) |>.mul_const (g₀ y)
      simpa using h1
  rw [h_lhs_eq]
  exact le_of_tendsto_of_tendsto h_lim_ψ h_rhs_tend (Eventually.of_forall h_step_j)

end CompletenessIBP

end Papers.arxiv_2405_11174
