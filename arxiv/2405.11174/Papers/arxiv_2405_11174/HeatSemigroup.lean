module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yi C. Huang and Ze Yang, "Refined Diameter Bounds under Curvature Dimension Conditions",
arXiv:2405.11174, https://arxiv.org/abs/2405.11174. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2405_11174.FriedrichsLaplacian

import PaperLib.Analysis.Semigroups.Approximation

/-!
# Sub-Markovian Heat Kernel and $\ell^\infty$ Heat Semigroup (`arXiv:2405.11174`)

This module establishes the sub-Markovian property of `Papers.arxiv_2405_11174.heatL2Semigroup`
on $\ell^2_m(V)$ via variational truncation on the Friedrichs resolvent, and extracts the
symmetric sub-probability heat kernel $p_t(x, y)$ together with the $\ell^\infty$ heat
semigroup $P_t f(x) = \sum_{y \in V} p_t(x, y) f(y)$.

## Main declarations

- **Sub-Markovianity and order properties**:
  `Papers.arxiv_2405_11174.heatL2Semigroup_subMarkovian`,
  `Papers.arxiv_2405_11174.heatL2Semigroup_nonneg`,
  `Papers.arxiv_2405_11174.heatL2Semigroup_mono`,
  `Papers.arxiv_2405_11174.heatL2Semigroup_abs_le`.
- **Heat kernel**: `Papers.arxiv_2405_11174.heatKernel`,
  `Papers.arxiv_2405_11174.heatKernel_nonneg`, `Papers.arxiv_2405_11174.heatKernel_zero`,
  `Papers.arxiv_2405_11174.heatKernel_symm`,
  `Papers.arxiv_2405_11174.heatKernel_sum_le_one`,
  `Papers.arxiv_2405_11174.summable_heatKernel`,
  `Papers.arxiv_2405_11174.tsum_heatKernel_le_one`,
  `Papers.arxiv_2405_11174.tendsto_heatKernel_self_zero`,
  `Papers.arxiv_2405_11174.heatKernel_add_time`.
- **$\ell^\infty$ heat semigroup**: `Papers.arxiv_2405_11174.heatSemigroup`,
  `Papers.arxiv_2405_11174.heatSemigroup_zero_time`,
  `Papers.arxiv_2405_11174.heatSemigroup_nonneg`,
  `Papers.arxiv_2405_11174.heatSemigroup_le_of_le`,
  `Papers.arxiv_2405_11174.abs_heatSemigroup_le`,
  `Papers.arxiv_2405_11174.heatSemigroup_eq_heatL2Semigroup`,
  `Papers.arxiv_2405_11174.heatSemigroup_add_time`,
  `Papers.arxiv_2405_11174.sq_heatSemigroup_le`,
  `Papers.arxiv_2405_11174.tendsto_heatSemigroup_of_bdd`.

## Source correspondence

- `main.tex` (Section 2, line 190): heat semigroup $P_t$
  associated to $\Delta$ used in `\label{lem 2.1}` and `\label{them 1.8}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2405_11174

open WeightedGraph

/-! ### Sub-Markovianity of `heatL2Semigroup` -/

section SubMarkovian

variable {V : Type*}

private lemma min_one_max_zero_lipschitz (a b : ℝ) :
    |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  have hmax : |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  have hmin : |min (1 : ℝ) (max 0 a) - min 1 (max 0 b)| ≤ |max 0 a - max 0 b| := by
    rcases le_total (max (0 : ℝ) a) 1 with ha | ha <;>
      rcases le_total (max (0 : ℝ) b) 1 with hb | hb
    · rw [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  exact hmin.trans hmax

/-- Sub-Markovianity of `heatL2Semigroup`: if `0 ≤ u x ≤ 1` everywhere, then `0 ≤ S(t) u x ≤ 1`
everywhere for all `t ≥ 0`. -/
theorem heatL2Semigroup_subMarkovian {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (_ht : 0 ≤ t)
    {u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)}
    (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (x : V) :
    0 ≤ (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t u x ∧
      (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t u x ≤ 1 := by
  let H := SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
  let S := (heatL2Semigroup hw hm).toStronglyContinuousSemigroup
  let L := friedrichsNegLaplacian hw hm
  let C : Set H := {v : H | ∀ y, 0 ≤ v y ∧ v y ≤ 1}
  have hC_closed : _root_.IsClosed C := by
    have hCeq : C = ⋂ y : V, (fun v : H ↦ v y) ⁻¹' Set.Icc 0 1 := by
      ext v
      simp [C, Set.mem_iInter, Set.mem_Icc]
    rw [hCeq]
    exact isClosed_iInter fun y ↦ isClosed_Icc.preimage (continuous_weightedL2_eval hm y)
  have hC_conv : Convex ℝ C := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab y
    dsimp only [C] at hv₁ hv₂ ⊢
    rw [SimpleGraph.weightedL2_apply_add, SimpleGraph.weightedL2_apply_smul,
      SimpleGraph.weightedL2_apply_smul]
    exact ⟨by nlinarith [(hv₁ y).1, (hv₂ y).1], by nlinarith [(hv₁ y).2, (hv₂ y).2, hab]⟩
  have hb := (heatL2Semigroup hw hm).hasGrowthBound
  have hmaps : ∀ t' : ℝ≥0, MapsTo (S t') C C :=
    (S.mapsTo_closed_convex_iff_mapsTo_smul_resolvent hb hC_closed hC_conv).mpr fun μ hμ v hv ↦ by
      have hμ_pos : 0 < μ := by simpa using hμ
      have hres := S.mem_resolventSet_generator hb hμ_pos
      let w0 : H := (μ • LinearPMap.resolvent S.generator μ) v
      have hw0_gen : w0 ∈ S.generator.domain :=
        Submodule.smul_mem _ μ (LinearPMap.resolvent_mem_domain hres v)
      have hw0_L : w0 ∈ L.domain := by
        rw [S.generator_domain, mem_heatL2Semigroup_domain_iff hw hm] at hw0_gen
        exact hw0_gen
      have heq_res : L ⟨w0, hw0_L⟩ + μ • w0 = μ • v := by
        have happ := LinearPMap.apply_resolvent hres v
        have hgen_w0 : S.generator ⟨w0, hw0_gen⟩ =
            μ • S.generator ⟨LinearPMap.resolvent S.generator μ v,
              LinearPMap.resolvent_mem_domain hres v⟩ := by
          change S.generator (μ • ⟨LinearPMap.resolvent S.generator μ v,
            LinearPMap.resolvent_mem_domain hres v⟩) = _
          exact S.generator.map_smul μ _
        have hL_eq := heatL2Semigroup_generator_apply hw hm ⟨w0, hw0_L⟩
        have hmul := congrArg (μ • ·) happ
        rw [smul_sub, ← hgen_w0] at hmul
        change S.generator ⟨w0, _⟩ = μ • w0 - μ • v at hmul
        rw [hL_eq] at hmul
        calc L ⟨w0, hw0_L⟩ + μ • w0
            = -(-(L ⟨w0, hw0_L⟩)) + μ • w0 := by rw [neg_neg]
          _ = -(μ • w0 - μ • v) + μ • w0 := by rw [hmul]
          _ = μ • v := by abel
      obtain ⟨φ, hφ_lim, hφ_en, _⟩ := LinearPMap.exists_seq_tendsto_energy_friedrichsExtension
        (negLaplacianCore hw hm) (dense_negLaplacianCore_domain hw hm)
        (isFormalAdjoint_negLaplacianCore hw hm) (hasLowerBound_zero_negLaplacianCore hw hm)
        ⟨w0, hw0_L⟩
      let e := LinearEquiv.ofInjective
        (SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm))
        (SimpleGraph.finsuppToWeightedL2_injective (sqrtMeasure m) (sqrtMeasure_pos hm))
      let ψ : ℕ → V →₀ ℝ := fun k ↦ e.symm ⟨(φ k : H), (φ k).2⟩
      have hφ_eq : ∀ k, (φ k : H) =
          SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) (ψ k) := fun k ↦
        congrArg Subtype.val (e.apply_symm_apply ⟨(φ k : H), (φ k).2⟩).symm
      let F : ℝ → ℝ := fun r ↦ min 1 (max 0 r)
      have hF0 : F 0 = 0 := by norm_num [F]
      let χ : ℕ → V →₀ ℝ := fun k ↦ (ψ k).mapRange F hF0
      let wk : ℕ → H := fun k ↦
        SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) (χ k)
      have hwk_mem_C : ∀ k, wk k ∈ C := fun k y ↦ by
        dsimp only [C, wk, χ, F]
        rw [SimpleGraph.finsuppToWeightedL2_apply, Finsupp.mapRange_apply]
        exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left _ _⟩
      have hwk_mem_L : ∀ k, wk k ∈ L.domain := fun k ↦
        finsupp_mem_friedrichsNegLaplacian_domain hw hm (χ k)
      have hwk_en_le : ∀ k,
          ⟪wk k, L ⟨wk k, hwk_mem_L k⟩⟫_ℝ ≤
            ⟪(φ k : H), negLaplacianCore hw hm (φ k)⟫_ℝ := fun k ↦ by
        have h1 : ⟪wk k, L ⟨wk k, hwk_mem_L k⟩⟫_ℝ = schrodingerForm w 0 (χ k) := by
          have hcore : L ⟨wk k, hwk_mem_L k⟩ =
              negLaplacianCore hw hm ⟨wk k, ⟨χ k, rfl⟩⟩ :=
            ((le_friedrichsNegLaplacian hw hm).2 rfl).symm
          rw [hcore]
          simpa [wk] using inner_negLaplacianCore_eq_schrodingerForm hw hm (χ k)
        have h2 : ⟪(φ k : H), negLaplacianCore hw hm (φ k)⟫_ℝ =
            schrodingerForm w 0 (ψ k) := by
          have hsub : φ k = ⟨SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
              (ψ k), ⟨ψ k, rfl⟩⟩ := Subtype.ext (hφ_eq k)
          rw [hsub]
          exact inner_negLaplacianCore_eq_schrodingerForm hw hm (ψ k)
        rw [h1, h2]
        exact schrodingerForm_mapRange_le hw hF0 min_one_max_zero_lipschitz (ψ k)
      have hwk_dist_le : ∀ k, ‖wk k - v‖ ^ 2 ≤ ‖(φ k : H) - v‖ ^ 2 := fun k ↦ by
        rw [SimpleGraph.weightedL2_norm_sq_eq_tsum, SimpleGraph.weightedL2_norm_sq_eq_tsum]
        refine (SimpleGraph.weightedL2_summable_sq_mul_sq (wk k - v)).tsum_le_tsum (fun y ↦ ?_)
          (SimpleGraph.weightedL2_summable_sq_mul_sq ((φ k : H) - v))
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [SimpleGraph.weightedL2_apply_sub, SimpleGraph.weightedL2_apply_sub, hφ_eq k,
          SimpleGraph.finsuppToWeightedL2_apply, SimpleGraph.finsuppToWeightedL2_apply,
          Finsupp.mapRange_apply]
        have hFvy : F (v y) = v y := by
          dsimp only [F]
          rw [max_eq_right (hv y).1, min_eq_right (hv y).2]
        have hlip : |F (ψ k y) - v y| ≤ |ψ k y - v y| := by
          calc |F (ψ k y) - v y| = |F (ψ k y) - F (v y)| := by rw [hFvy]
            _ ≤ |ψ k y - v y| := min_one_max_zero_lipschitz _ _
        rw [← sq_abs (F (ψ k y) - v y), ← sq_abs (ψ k y - v y)]
        exact sq_le_sq' (by linarith [abs_nonneg (F (ψ k y) - v y), hlip]) hlip
      have hJ_diff : ∀ (z : L.domain),
          μ * ‖(z : H) - w0‖ ^ 2 ≤
            (⟪(z : H), L z⟫_ℝ + μ * ‖(z : H) - v‖ ^ 2) -
              (⟪w0, L ⟨w0, hw0_L⟩⟫_ℝ + μ * ‖w0 - v‖ ^ 2) := fun z ↦ by
        let δ : L.domain := z - ⟨w0, hw0_L⟩
        have hδ_val : (δ : H) = (z : H) - w0 := rfl
        have hLz : L z = L ⟨w0, hw0_L⟩ + L δ := by
          have hz_eq : z = ⟨w0, hw0_L⟩ + δ := by ext1; simp [δ]
          rw [hz_eq, L.map_add]
        have hsym : ⟪(δ : H), L ⟨w0, hw0_L⟩⟫_ℝ = ⟪w0, L δ⟫_ℝ := by
          have hfa :=
            ((isSelfAdjoint_friedrichsNegLaplacian hw hm).isFormalAdjoint δ ⟨w0, hw0_L⟩).symm
          simpa [L, real_inner_comm] using hfa
        have hL_nn : 0 ≤ ⟪(δ : H), L δ⟫_ℝ := by
          have hlb := hasLowerBound_friedrichsNegLaplacian hw hm δ
          simp only [zero_mul, RCLike.re_to_real] at hlb
          exact hlb
        have hquad_L : ⟪(z : H), L z⟫_ℝ - ⟪w0, L ⟨w0, hw0_L⟩⟫_ℝ =
            ⟪(δ : H), L δ⟫_ℝ + 2 * ⟪(δ : H), L ⟨w0, hw0_L⟩⟫_ℝ := by
          have hz_eq : (z : H) = w0 + (δ : H) := by simp [δ]
          rw [hz_eq, hLz, inner_add_left, inner_add_right, inner_add_right, hsym]
          ring
        have hquad_v : ‖(z : H) - v‖ ^ 2 - ‖w0 - v‖ ^ 2 =
            ‖(δ : H)‖ ^ 2 + 2 * ⟪(δ : H), w0 - v⟫_ℝ := by
          have hzv : (z : H) - v = (w0 - v) + (δ : H) := by simp [δ]
          rw [hzv, norm_add_sq_real, real_inner_comm (w0 - v) (δ : H)]
          ring
        have horth : ⟪(δ : H), L ⟨w0, hw0_L⟩⟫_ℝ + μ * ⟪(δ : H), w0 - v⟫_ℝ = 0 := by
          have heq0 : L ⟨w0, hw0_L⟩ + μ • (w0 - v) = 0 := by
            rw [smul_sub, ← add_sub_assoc, heq_res, sub_self]
          calc ⟪(δ : H), L ⟨w0, hw0_L⟩⟫_ℝ + μ * ⟪(δ : H), w0 - v⟫_ℝ
              = ⟪(δ : H), L ⟨w0, hw0_L⟩ + μ • (w0 - v)⟫_ℝ := by
                rw [inner_add_right, inner_smul_right]
            _ = 0 := by rw [heq0, inner_zero_right]
        rw [← hδ_val]
        calc μ * ‖(δ : H)‖ ^ 2
            ≤ ⟪(δ : H), L δ⟫_ℝ + μ * ‖(δ : H)‖ ^ 2 := le_add_of_nonneg_left hL_nn
          _ = ⟪(δ : H), L δ⟫_ℝ + μ * ‖(δ : H)‖ ^ 2 +
                2 * (⟪(δ : H), L ⟨w0, hw0_L⟩⟫_ℝ + μ * ⟪(δ : H), w0 - v⟫_ℝ) := by
              rw [horth, mul_zero, add_zero]
          _ = (⟪(δ : H), L δ⟫_ℝ + 2 * ⟪(δ : H), L ⟨w0, hw0_L⟩⟫_ℝ) +
                μ * (‖(δ : H)‖ ^ 2 + 2 * ⟪(δ : H), w0 - v⟫_ℝ) := by ring
          _ = (⟪(z : H), L z⟫_ℝ - ⟪w0, L ⟨w0, hw0_L⟩⟫_ℝ) +
                μ * (‖(z : H) - v‖ ^ 2 - ‖w0 - v‖ ^ 2) := by rw [← hquad_L, ← hquad_v]
          _ = (⟪(z : H), L z⟫_ℝ + μ * ‖(z : H) - v‖ ^ 2) -
                (⟪w0, L ⟨w0, hw0_L⟩⟫_ℝ + μ * ‖w0 - v‖ ^ 2) := by ring
      have hJ_tend : Tendsto (fun k ↦
          (⟪(φ k : H), negLaplacianCore hw hm (φ k)⟫_ℝ + μ * ‖(φ k : H) - v‖ ^ 2) -
            (⟪w0, L ⟨w0, hw0_L⟩⟫_ℝ + μ * ‖w0 - v‖ ^ 2)) atTop (nhds 0) := by
        have h1 : Tendsto (fun k ↦ ⟪(φ k : H), negLaplacianCore hw hm (φ k)⟫_ℝ) atTop
            (nhds ⟪w0, L ⟨w0, hw0_L⟩⟫_ℝ) := hφ_en
        have h2 : Tendsto (fun k ↦ μ * ‖(φ k : H) - v‖ ^ 2) atTop (nhds (μ * ‖w0 - v‖ ^ 2)) :=
          tendsto_const_nhds.mul (((hφ_lim.sub_const v).norm).pow 2)
        have h3 := (h1.add h2).sub_const (⟪w0, L ⟨w0, hw0_L⟩⟫_ℝ + μ * ‖w0 - v‖ ^ 2)
        simpa [sub_self] using h3
      have hnorm_sq_tend : Tendsto (fun k ↦ ‖wk k - w0‖ ^ 2) atTop (nhds 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
          (by simpa using hJ_tend.const_mul μ⁻¹)
        have hk := hJ_diff ⟨wk k, hwk_mem_L k⟩
        have hle1 : ⟪wk k, L ⟨wk k, hwk_mem_L k⟩⟫_ℝ + μ * ‖wk k - v‖ ^ 2 ≤
            ⟪(φ k : H), negLaplacianCore hw hm (φ k)⟫_ℝ + μ * ‖(φ k : H) - v‖ ^ 2 :=
          add_le_add (hwk_en_le k) (mul_le_mul_of_nonneg_left (hwk_dist_le k) hμ_pos.le)
        have hmul_le : μ * ‖wk k - w0‖ ^ 2 ≤
            (⟪(φ k : H), negLaplacianCore hw hm (φ k)⟫_ℝ + μ * ‖(φ k : H) - v‖ ^ 2) -
              (⟪w0, L ⟨w0, hw0_L⟩⟫_ℝ + μ * ‖w0 - v‖ ^ 2) := hk.trans (sub_le_sub_right hle1 _)
        rwa [← le_inv_mul_iff₀ hμ_pos] at hmul_le
      have hwk_tend : Tendsto wk atTop (nhds w0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have h0 : Tendsto (fun k ↦ Real.sqrt (‖wk k - w0‖ ^ 2)) atTop (nhds (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq_tend
        simpa [Real.sqrt_sq (norm_nonneg _)] using h0
      exact hC_closed.mem_of_tendsto hwk_tend (Eventually.of_forall hwk_mem_C)
  have hmem_t : S.realOperator t u ∈ C := by
    rw [S.realOperator_def]
    exact hmaps t.toNNReal hu
  exact hmem_t x

/-- Positivity preservation of `heatL2Semigroup`: `0 ≤ u` everywhere implies `0 ≤ S(t) u`
everywhere for all `t ≥ 0`. -/
theorem heatL2Semigroup_nonneg {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t)
    {u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)}
    (hu : ∀ x, 0 ≤ u x) (x : V) :
    0 ≤ (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t u x := by
  obtain ⟨C, _, hCbdd⟩ := exists_abs_weightedL2_bound hm u
  let M : ℝ := C + 1
  have hM : 0 < M := by linarith [abs_nonneg (u x), hCbdd x]
  have h01 : ∀ y, 0 ≤ (M⁻¹ • u) y ∧ (M⁻¹ • u) y ≤ 1 := fun y ↦ by
    rw [SimpleGraph.weightedL2_apply_smul]
    refine ⟨mul_nonneg (inv_nonneg.mpr hM.le) (hu y), ?_⟩
    rw [inv_mul_le_iff₀ hM, mul_one]
    exact (le_abs_self _).trans ((hCbdd y).trans (by linarith))
  have hsub := (heatL2Semigroup_subMarkovian hw hm ht h01 x).1
  rw [map_smul, SimpleGraph.weightedL2_apply_smul] at hsub
  exact nonneg_of_mul_nonneg_right hsub (inv_pos.mpr hM)

/-- Monotonicity of `heatL2Semigroup`: `u ≤ v` pointwise implies `S(t) u ≤ S(t) v` pointwise. -/
theorem heatL2Semigroup_mono {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t)
    {u v : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)}
    (huv : ∀ x, u x ≤ v x) (x : V) :
    (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t u x ≤
      (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t v x := by
  have hdiff : 0 ≤ (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t (v - u) x :=
    heatL2Semigroup_nonneg hw hm ht (fun y ↦ by
      rw [SimpleGraph.weightedL2_apply_sub]
      exact sub_nonneg.mpr (huv y)) x
  rw [map_sub, SimpleGraph.weightedL2_apply_sub] at hdiff
  linarith

/-- $L^\infty$-contraction of `heatL2Semigroup`: `|u| ≤ C` everywhere implies `|S(t) u| ≤ C`
everywhere for `t ≥ 0`. -/
theorem heatL2Semigroup_abs_le {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t)
    {u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)}
    {C : ℝ} (hu : ∀ x, |u x| ≤ C) (x : V) :
    |(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t u x| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hu x)
  rcases hC0.eq_or_lt with rfl | hCpos
  · have h0 : u = 0 := SimpleGraph.weightedL2_ext fun y ↦ by
      rw [SimpleGraph.weightedL2_apply_zero]
      exact abs_nonpos_iff.mp (hu y)
    simp [h0]
  · have hsum_pos : Summable (fun y ↦ (sqrtMeasure m y) ^ 2 * (max 0 (u y)) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun y ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rcases le_total 0 (u y) with hy | hy
        · rw [max_eq_right hy]
        · rw [max_eq_left hy, zero_pow two_ne_zero]; exact sq_nonneg _)
        (SimpleGraph.weightedL2_summable_sq_mul_sq u)
    have hsum_neg : Summable (fun y ↦ (sqrtMeasure m y) ^ 2 * (max 0 (-u y)) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun y ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rcases le_total 0 (-u y) with hy | hy
        · rw [max_eq_right hy, neg_sq]
        · rw [max_eq_left hy, zero_pow two_ne_zero]; exact sq_nonneg _)
        (SimpleGraph.weightedL2_summable_sq_mul_sq u)
    let uPlus := SimpleGraph.weightedL2OfFun (sqrtMeasure m) (sqrtMeasure_pos hm)
      (fun y ↦ max 0 (u y)) hsum_pos
    let uMinus := SimpleGraph.weightedL2OfFun (sqrtMeasure m) (sqrtMeasure_pos hm)
      (fun y ↦ max 0 (-u y)) hsum_neg
    have hu_eq : u = uPlus - uMinus := SimpleGraph.weightedL2_ext fun y ↦ by
      rw [SimpleGraph.weightedL2_apply_sub]
      simp only [uPlus, uMinus, SimpleGraph.weightedL2OfFun_apply]
      rcases le_total 0 (u y) with hy | hy
      · rw [max_eq_right hy, max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left hy, max_eq_right (by linarith), zero_sub, neg_neg]
    have hplus_01 : ∀ y, 0 ≤ (C⁻¹ • uPlus) y ∧ (C⁻¹ • uPlus) y ≤ 1 := fun y ↦ by
      rw [SimpleGraph.weightedL2_apply_smul, SimpleGraph.weightedL2OfFun_apply]
      refine ⟨mul_nonneg (inv_nonneg.mpr hCpos.le) (le_max_left _ _), ?_⟩
      rw [inv_mul_le_iff₀ hCpos, mul_one]
      exact max_le hCpos.le (le_trans (le_abs_self _) (hu y))
    have hminus_01 : ∀ y, 0 ≤ (C⁻¹ • uMinus) y ∧ (C⁻¹ • uMinus) y ≤ 1 := fun y ↦ by
      rw [SimpleGraph.weightedL2_apply_smul, SimpleGraph.weightedL2OfFun_apply]
      refine ⟨mul_nonneg (inv_nonneg.mpr hCpos.le) (le_max_left _ _), ?_⟩
      rw [inv_mul_le_iff₀ hCpos, mul_one]
      exact max_le hCpos.le (le_trans (neg_le_abs _) (hu y))
    have hsp := heatL2Semigroup_subMarkovian hw hm ht hplus_01 x
    have hsm := heatL2Semigroup_subMarkovian hw hm ht hminus_01 x
    rw [map_smul, SimpleGraph.weightedL2_apply_smul] at hsp hsm
    have hp_0 :
        0 ≤ (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t uPlus x :=
      nonneg_of_mul_nonneg_right hsp.1 (inv_pos.mpr hCpos)
    have hp_C :
        (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t uPlus x ≤ C := by
      have h := hsp.2
      rwa [inv_mul_le_iff₀ hCpos, mul_one] at h
    have hm_0 :
        0 ≤ (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t uMinus x :=
      nonneg_of_mul_nonneg_right hsm.1 (inv_pos.mpr hCpos)
    have hm_C : (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t uMinus x ≤
        C := by
      have h := hsm.2
      rwa [inv_mul_le_iff₀ hCpos, mul_one] at h
    rw [hu_eq, map_sub, SimpleGraph.weightedL2_apply_sub, abs_le]
    constructor <;> linarith

end SubMarkovian

/-! ### Sub-Probability Heat Kernel and $\ell^\infty$ Heat Semigroup -/

section HeatKernelAndSemigroup

variable {V : Type*}

/-- The heat kernel $p_t(x, y) = (S(t) \mathbf{1}_{\{y\}})(x)$ associated to the Friedrichs
Laplacian on `(V, w, m)`. -/
noncomputable def heatKernel {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (t : ℝ) (x y : V) : ℝ := by
  classical
  exact (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t
    (SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
      (Finsupp.single y 1)) x

lemma heatKernel_def {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (t : ℝ) (x y : V) :
    heatKernel hw hm t x y = by
      classical
      exact (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t
        (SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
          (Finsupp.single y 1)) x := rfl

lemma heatKernel_nonneg {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t) (x y : V) :
    0 ≤ heatKernel hw hm t x y := by
  classical
  rw [heatKernel_def]
  refine heatL2Semigroup_nonneg hw hm ht (fun z ↦ ?_) x
  rw [SimpleGraph.finsuppToWeightedL2_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

@[simp] lemma heatKernel_zero {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (x y : V) [DecidableEq V] :
    heatKernel hw hm 0 x y = if y = x then 1 else 0 := by
  classical
  rw [heatKernel_def,
    (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator_zero_apply,
    SimpleGraph.finsuppToWeightedL2_apply, Finsupp.single_apply]

/-- Measure-weighted symmetry $m(x) p_t(x, y) = m(y) p_t(y, x)$ of the heat kernel. -/
theorem heatKernel_symm {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t) (x y : V) :
    m x * heatKernel hw hm t x y = m y * heatKernel hw hm t y x := by
  classical
  let ex := SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
    (Finsupp.single x 1)
  let ey := SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
    (Finsupp.single y 1)
  have hL : ⟪(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t ey, ex⟫_ℝ =
      m x * heatKernel hw hm t x y := by
    rw [SimpleGraph.inner_weightedL2_finsupp_eq_sum, Finsupp.support_single x one_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, sqrtMeasure_sq hm x, mul_one]
    rfl
  have hR : ⟪ey, (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t ex⟫_ℝ =
      m y * heatKernel hw hm t y x := by
    rw [SimpleGraph.inner_finsuppToWeightedL2_eq_sum, Finsupp.support_single y one_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, sqrtMeasure_sq hm y, mul_one]
    rfl
  rw [← hL, ← hR]
  exact heatL2Semigroup_selfAdjoint hw hm ht ey ex

/-- Every finite sum of heat-kernel values $\sum_{y \in F} p_t(x, y)$ is at most `1`. -/
theorem heatKernel_sum_le_one {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t) (x : V) (F : Finset V) :
    ∑ y ∈ F, heatKernel hw hm t x y ≤ 1 := by
  classical
  have hsum_eq : (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t
      (SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
        (∑ y ∈ F, Finsupp.single y 1)) x =
      ∑ y ∈ F, heatKernel hw hm t x y := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, map_add, map_add, SimpleGraph.weightedL2_apply_add, ih,
        Finset.sum_insert has]
      rfl
  let χ : V →₀ ℝ := ∑ y ∈ F, Finsupp.single y 1
  have hχ_eval : ∀ z : V, χ z = if z ∈ F then 1 else 0 := fun z ↦ by
    dsimp only [χ]
    clear hsum_eq
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ih]
      split_ifs with ha hs hmem <;> simp_all
  have hχ_01 : ∀ z, 0 ≤ SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) χ z ∧
      SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm) χ z ≤ 1 := fun z ↦ by
    rw [SimpleGraph.finsuppToWeightedL2_apply, hχ_eval]
    split_ifs <;> norm_num
  have hsub := (heatL2Semigroup_subMarkovian hw hm ht hχ_01 x).2
  change _ ≤ 1 at hsub
  linarith [hsum_eq]

/-- Summability of the heat kernel $y \mapsto p_t(x, y)$ for all $t \ge 0$ and $x \in V$. -/
theorem summable_heatKernel {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t) (x : V) :
    Summable (fun y ↦ heatKernel hw hm t x y) :=
  summable_of_sum_le (heatKernel_nonneg hw hm ht x) (heatKernel_sum_le_one hw hm ht x)

/-- Sub-probability property $\sum_{y \in V} p_t(x, y) \le 1$ of the heat kernel for $t \ge 0$. -/
theorem tsum_heatKernel_le_one {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t) (x : V) :
    ∑' y : V, heatKernel hw hm t x y ≤ 1 :=
  (summable_heatKernel hw hm ht x).tsum_le_of_sum_le (heatKernel_sum_le_one hw hm ht x)

/-- Diagonal continuity of the heat kernel at `t = 0`: `p_t(x, x) → 1` as `t → 0`. -/
theorem tendsto_heatKernel_self_zero {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (x : V) :
    Tendsto (fun t : ℝ ↦ heatKernel hw hm t x x) (nhds 0) (nhds 1) := by
  classical
  let ex := SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
    (Finsupp.single x 1)
  have h1 : ex x = 1 := by
    rw [SimpleGraph.finsuppToWeightedL2_apply, Finsupp.single_eq_same]
  have hcont := (continuous_weightedL2_eval hm x).continuousAt.tendsto.comp
    ((heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator_continuousAt_zero
      ex).tendsto
  simpa [heatKernel_def, Function.comp_def, ex, h1,
    (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator_zero_apply] using hcont

/-- The heat semigroup $P_t f(x) = \sum_{y \in V} p_t(x, y) f(y)$ acting on functions
`f : V → ℝ`. -/
noncomputable def heatSemigroup {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (t : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑' y : V, heatKernel hw hm t x y * f y

lemma heatSemigroup_def {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (t : ℝ) (f : V → ℝ) (x : V) :
    heatSemigroup hw hm t f x = ∑' y : V, heatKernel hw hm t x y * f y := rfl

lemma summable_heatKernel_mul_of_bdd {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} {C : ℝ}
    (hf : ∀ y, |f y| ≤ C) (x : V) :
    Summable (fun y ↦ heatKernel hw hm t x y * f y) := by
  refine Summable.of_abs ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_)
    ((summable_heatKernel hw hm ht x).mul_right C)
  rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm ht x y)]
  exact mul_le_mul_of_nonneg_left (hf y) (heatKernel_nonneg hw hm ht x y)

@[simp] lemma heatSemigroup_zero_time {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (f : V → ℝ) (x : V) :
    heatSemigroup hw hm 0 f x = f x := by
  classical
  rw [heatSemigroup_def, tsum_eq_single x]
  · simp [heatKernel_zero]
  · intro y hy
    simp [heatKernel_zero, hy]

@[simp] lemma heatSemigroup_zero_fun {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (t : ℝ) (x : V) :
    heatSemigroup hw hm t 0 x = 0 := by
  simp [heatSemigroup_def]

lemma heatSemigroup_nonneg {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} (hf : ∀ y, 0 ≤ f y)
    (x : V) : 0 ≤ heatSemigroup hw hm t f x :=
  tsum_nonneg fun y ↦ mul_nonneg (heatKernel_nonneg hw hm ht x y) (hf y)

lemma heatSemigroup_le_of_le {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t) {f g : V → ℝ}
    (hfg : ∀ y, f y ≤ g y) (hf : ∃ C, ∀ y, |f y| ≤ C) (hg : ∃ C, ∀ y, |g y| ≤ C) (x : V) :
    heatSemigroup hw hm t f x ≤ heatSemigroup hw hm t g x := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  refine (summable_heatKernel_mul_of_bdd hw hm ht hCf x).tsum_le_tsum (fun y ↦ ?_)
    (summable_heatKernel_mul_of_bdd hw hm ht hCg x)
  exact mul_le_mul_of_nonneg_left (hfg y) (heatKernel_nonneg hw hm ht x y)

lemma abs_heatSemigroup_le {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t) {f : V → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ y, |f y| ≤ C) (x : V) :
    |heatSemigroup hw hm t f x| ≤ C := by
  have hs := summable_heatKernel_mul_of_bdd hw hm ht hf x
  have h1 : |∑' y, heatKernel hw hm t x y * f y| ≤
      ∑' y, |heatKernel hw hm t x y * f y| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
  have h2 : ∑' y, |heatKernel hw hm t x y * f y| ≤ ∑' y, heatKernel hw hm t x y * C := by
    refine hs.abs.tsum_le_tsum (fun y ↦ ?_) ((summable_heatKernel hw hm ht x).mul_right C)
    rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm ht x y)]
    exact mul_le_mul_of_nonneg_left (hf y) (heatKernel_nonneg hw hm ht x y)
  have h3 : ∑' y, heatKernel hw hm t x y * C ≤ C := by
    rw [tsum_mul_right]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (tsum_heatKernel_le_one hw hm ht x) hC
  exact h1.trans (h2.trans h3)

lemma heatSemigroup_add {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t) {f g : V → ℝ}
    (hf : ∃ C, ∀ y, |f y| ≤ C) (hg : ∃ C, ∀ y, |g y| ≤ C) (x : V) :
    heatSemigroup hw hm t (f + g) x = heatSemigroup hw hm t f x + heatSemigroup hw hm t g x := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  have hs1 := summable_heatKernel_mul_of_bdd hw hm ht hCf x
  have hs2 := summable_heatKernel_mul_of_bdd hw hm ht hCg x
  rw [heatSemigroup_def, heatSemigroup_def, heatSemigroup_def, ← hs1.tsum_add hs2]
  exact tsum_congr fun y ↦ by simp only [Pi.add_apply]; ring

lemma heatSemigroup_sub {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t) {f g : V → ℝ}
    (hf : ∃ C, ∀ y, |f y| ≤ C) (hg : ∃ C, ∀ y, |g y| ≤ C) (x : V) :
    heatSemigroup hw hm t (f - g) x = heatSemigroup hw hm t f x - heatSemigroup hw hm t g x := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  have hs1 := summable_heatKernel_mul_of_bdd hw hm ht hCf x
  have hs2 := summable_heatKernel_mul_of_bdd hw hm ht hCg x
  rw [heatSemigroup_def, heatSemigroup_def, heatSemigroup_def, ← hs1.tsum_sub hs2]
  exact tsum_congr fun y ↦ by simp only [Pi.sub_apply]; ring

lemma heatSemigroup_smul {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) (t : ℝ) (c : ℝ) (f : V → ℝ) (x : V) :
    heatSemigroup hw hm t (c • f) x = c * heatSemigroup hw hm t f x := by
  rw [heatSemigroup_def, heatSemigroup_def, ← tsum_mul_left]
  exact tsum_congr fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- On $\ell^2_m(V)$, `heatSemigroup` coincides pointwise with `heatL2Semigroup`. -/
theorem heatSemigroup_eq_heatL2Semigroup {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t)
    (u : SimpleGraph.WeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)) (x : V) :
    heatSemigroup hw hm t u x =
      (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t u x := by
  classical
  let ex := SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
    (Finsupp.single x 1)
  have h1 : ⟪(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t u, ex⟫_ℝ =
      m x * (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t u x := by
    rw [SimpleGraph.inner_weightedL2_finsupp_eq_sum, Finsupp.support_single x one_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, sqrtMeasure_sq hm x, mul_one]
  have h2 : ⟪u, (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t ex⟫_ℝ =
      m x * heatSemigroup hw hm t u x := by
    rw [SimpleGraph.weightedL2_inner_eq_tsum, heatSemigroup_def, ← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    have hsy : m y *
        ((heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t ex y) =
        m x * heatKernel hw hm t x y := by
      change m y * heatKernel hw hm t y x = m x * heatKernel hw hm t x y
      exact (heatKernel_symm hw hm ht x y).symm
    rw [sqrtMeasure_sq hm y]
    calc m y * u y *
          ((heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t ex y)
        = (m y * ((heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t ex y)) *
            u y := by ring
      _ = (m x * heatKernel hw hm t x y) * u y := by rw [hsy]
      _ = m x * (heatKernel hw hm t x y * u y) := by ring
  have hmul : m x * heatSemigroup hw hm t u x =
      m x * (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t u x := by
    rw [← h2, ← h1]
    exact (heatL2Semigroup_selfAdjoint hw hm ht u ex).symm
  exact mul_left_cancel₀ (hm.pos x).ne' hmul

/-- Chapman–Kolmogorov identity for `heatKernel`:
$p_{s + t}(x, z) = \sum_{y \in V} p_s(x, y) p_t(y, z)$ for $s, t \ge 0$. -/
theorem heatKernel_add_time {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x z : V) :
    heatKernel hw hm (s + t) x z =
      ∑' y : V, heatKernel hw hm s x y * heatKernel hw hm t y z := by
  classical
  let ez := SimpleGraph.finsuppToWeightedL2 (sqrtMeasure m) (sqrtMeasure_pos hm)
    (Finsupp.single z 1)
  have hadd : (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator (s + t) ez x =
      (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator s
        ((heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator t ez) x := by
    rw [(heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator_add_apply s t hs ht]
  change (heatL2Semigroup hw hm).toStronglyContinuousSemigroup.realOperator (s + t) ez x = _
  rw [hadd, ← heatSemigroup_eq_heatL2Semigroup hw hm hs _ x]
  rfl

/-- Semigroup property for `heatSemigroup` on uniformly bounded functions:
$P_{s + t} f = P_s (P_t f)$ for $s, t \ge 0$. -/
theorem heatSemigroup_add_time {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : V → ℝ} {C : ℝ} (hf : ∀ y, |f y| ≤ C) (x : V) :
    heatSemigroup hw hm (s + t) f x =
      heatSemigroup hw hm s (heatSemigroup hw hm t f) x := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf x)
  have hsumm_prod : Summable (fun p : V × V ↦
      heatKernel hw hm s x p.1 * heatKernel hw hm t p.1 p.2 * f p.2) := by
    have hnn : Summable (fun p : V × V ↦
        heatKernel hw hm s x p.1 * heatKernel hw hm t p.1 p.2 * C) := by
      refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (mul_nonneg
        (heatKernel_nonneg hw hm hs x p.1) (heatKernel_nonneg hw hm ht p.1 p.2)) hC).mpr ⟨?_, ?_⟩
      · intro y
        exact ((summable_heatKernel hw hm ht y).mul_left (heatKernel hw hm s x y)).mul_right C
      · refine Summable.of_nonneg_of_le (fun y ↦ ?_) (fun y ↦ ?_)
          ((summable_heatKernel hw hm hs x).mul_right C)
        · exact tsum_nonneg fun z ↦ mul_nonneg (mul_nonneg (heatKernel_nonneg hw hm hs x y)
            (heatKernel_nonneg hw hm ht y z)) hC
        · have hts : (∑' z, heatKernel hw hm s x y * heatKernel hw hm t y z * C) =
              heatKernel hw hm s x y * (∑' z, heatKernel hw hm t y z) * C := by
            rw [tsum_mul_right, tsum_mul_left]
          rw [hts]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (tsum_heatKernel_le_one hw hm ht y)
              (heatKernel_nonneg hw hm hs x y) |>.trans_eq (mul_one _)) hC
    refine Summable.of_abs ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_) hnn
    rw [abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm hs x p.1),
      abs_of_nonneg (heatKernel_nonneg hw hm ht p.1 p.2)]
    exact mul_le_mul_of_nonneg_left (hf p.2)
      (mul_nonneg (heatKernel_nonneg hw hm hs x p.1) (heatKernel_nonneg hw hm ht p.1 p.2))
  rw [heatSemigroup_def, heatSemigroup_def]
  have hswap : (∑' z : V, heatKernel hw hm (s + t) x z * f z) =
      ∑' z : V, ∑' y : V, heatKernel hw hm s x y * heatKernel hw hm t y z * f z := by
    refine tsum_congr fun z ↦ ?_
    rw [heatKernel_add_time hw hm hs ht x z, ← tsum_mul_right]
  have hprod_swap : (∑' z : V, ∑' y : V, heatKernel hw hm s x y * heatKernel hw hm t y z * f z) =
      ∑' y : V, ∑' z : V, heatKernel hw hm s x y * heatKernel hw hm t y z * f z := by
    have h1 := hsumm_prod.prod_symm.tsum_prod
    dsimp only [Prod.swap] at h1
    have h2 := (Equiv.prodComm V V).tsum_eq
      (fun p : V × V ↦ heatKernel hw hm s x p.1 * heatKernel hw hm t p.1 p.2 * f p.2)
    dsimp only [Equiv.prodComm, Equiv.coe_fn_mk, Prod.swap] at h2
    rw [← h1, h2]
    exact hsumm_prod.tsum_prod
  rw [hswap, hprod_swap]
  refine tsum_congr fun y ↦ ?_
  rw [heatSemigroup_def, ← tsum_mul_left]
  exact tsum_congr fun z ↦ by ring

/-- Jensen inequality for the sub-Markovian heat semigroup:
$(P_t f(x))^2 \le P_t (f^2)(x)$ for every $t \ge 0$ and every uniformly bounded `f`. -/
theorem sq_heatSemigroup_le {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {t : ℝ} (ht : 0 ≤ t)
    {f : V → ℝ} {C : ℝ} (hf : ∀ y, |f y| ≤ C) (x : V) :
    (heatSemigroup hw hm t f x) ^ 2 ≤ heatSemigroup hw hm t (fun y ↦ (f y) ^ 2) x := by
  let c : ℝ := heatSemigroup hw hm t f x
  have h1 : Summable (fun y ↦ heatKernel hw hm t x y * (f y) ^ 2) :=
    summable_heatKernel_mul_of_bdd hw hm ht (C := C ^ 2) (fun y ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (f y)]
      exact sq_le_sq' (by linarith [abs_nonneg (f y), hf y]) (hf y)) x
  have h2 : Summable (fun y ↦ heatKernel hw hm t x y * (2 * c * f y)) :=
    (summable_heatKernel_mul_of_bdd hw hm ht hf x).mul_left (2 * c) |>.congr fun y ↦ by ring
  have h3 : Summable (fun y ↦ heatKernel hw hm t x y * c ^ 2) :=
    (summable_heatKernel hw hm ht x).mul_right (c ^ 2)
  have hquad : 0 ≤ ∑' y : V, heatKernel hw hm t x y * (f y - c) ^ 2 :=
    tsum_nonneg fun y ↦ mul_nonneg (heatKernel_nonneg hw hm ht x y) (sq_nonneg _)
  have hexp : (∑' y : V, heatKernel hw hm t x y * (f y - c) ^ 2) =
      (∑' y : V, heatKernel hw hm t x y * (f y) ^ 2) -
        (∑' y : V, heatKernel hw hm t x y * (2 * c * f y)) +
        ∑' y : V, heatKernel hw hm t x y * c ^ 2 := by
    rw [← h1.tsum_sub h2, ← (h1.sub h2).tsum_add h3]
    exact tsum_congr fun y ↦ by ring
  rw [hexp] at hquad
  have hmid : ∑' y : V, heatKernel hw hm t x y * (2 * c * f y) = 2 * c ^ 2 := by
    have heq : (fun y ↦ heatKernel hw hm t x y * (2 * c * f y)) =
        fun y ↦ (2 * c) * (heatKernel hw hm t x y * f y) := funext fun y ↦ by ring
    rw [heq, tsum_mul_left]
    change 2 * c * c = 2 * c ^ 2
    ring
  have hlast : ∑' y : V, heatKernel hw hm t x y * c ^ 2 ≤ c ^ 2 := by
    rw [tsum_mul_right]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (tsum_heatKernel_le_one hw hm ht x)
      (sq_nonneg c)
  rw [hmid] at hquad
  change c ^ 2 ≤ ∑' y : V, heatKernel hw hm t x y * (f y) ^ 2
  linarith

/-- Pointwise convergence as $t \to 0^+$: for every uniformly bounded `f : V → ℝ`,
`P_t f(x) → f(x)` as `t → 0` within `[0, ∞)`. -/
theorem tendsto_heatSemigroup_of_bdd {w : V → V → ℝ} (hw : IsGraphWeight w) {m : V → ℝ}
    (hm : IsNonDegenerateMeasure m) {f : V → ℝ} {C : ℝ} (hf : ∀ y, |f y| ≤ C) (x : V) :
    Tendsto (fun t : ℝ ↦ heatSemigroup hw hm t f x) (nhdsWithin 0 (Set.Ici 0)) (nhds (f x)) := by
  classical
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf x)
  have hbound : ∀ t ∈ Set.Ici (0 : ℝ),
      |heatSemigroup hw hm t f x - f x| ≤ 2 * C * (1 - heatKernel hw hm t x x) := by
    intro t ht
    have hsplit : heatSemigroup hw hm t f x =
        heatKernel hw hm t x x * f x +
          ∑' y : V, if y = x then 0 else heatKernel hw hm t x y * f y := by
      have hs := summable_heatKernel_mul_of_bdd hw hm ht hf x
      rw [heatSemigroup_def, ← hs.tsum_eq_add_tsum_ite x]
    have hker_split : ∑' y : V, (if y = x then 0 else heatKernel hw hm t x y) ≤
        1 - heatKernel hw hm t x x := by
      have hs := summable_heatKernel hw hm ht x
      have hsum_add : heatKernel hw hm t x x +
          ∑' y : V, (if y = x then 0 else heatKernel hw hm t x y) =
          ∑' y : V, heatKernel hw hm t x y := by
        rw [← hs.tsum_eq_add_tsum_ite x]
      linarith [tsum_heatKernel_le_one hw hm ht x]
    have htail : |∑' y : V, if y = x then 0 else heatKernel hw hm t x y * f y| ≤
        C * (1 - heatKernel hw hm t x x) := by
      have hs_tail : Summable (fun y : V ↦ if y = x then 0 else heatKernel hw hm t x y * f y) := by
        refine Summable.of_abs ?_
        refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun y ↦ ?_)
          ((summable_heatKernel hw hm ht x).mul_right C)
        split_ifs
        · simp only [abs_zero]
          exact mul_nonneg (heatKernel_nonneg hw hm ht x y) hC
        · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm ht x y)]
          exact mul_le_mul_of_nonneg_left (hf y) (heatKernel_nonneg hw hm ht x y)
      have hs_ker : Summable (fun y : V ↦ if y = x then 0 else heatKernel hw hm t x y) := by
        refine Summable.of_nonneg_of_le (fun y ↦ by
            split_ifs
            · exact le_rfl
            · exact heatKernel_nonneg hw hm ht x y)
          (fun y ↦ by
            split_ifs
            · exact heatKernel_nonneg hw hm ht x y
            · exact le_rfl)
          (summable_heatKernel hw hm ht x)
      calc |∑' y : V, if y = x then 0 else heatKernel hw hm t x y * f y|
          ≤ ∑' y : V, |if y = x then 0 else heatKernel hw hm t x y * f y| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_tail.norm
        _ ≤ ∑' y : V, (if y = x then 0 else heatKernel hw hm t x y) * C := by
            refine hs_tail.abs.tsum_le_tsum (fun y ↦ ?_) (hs_ker.mul_right C)
            split_ifs
            · simp
            · rw [abs_mul, abs_of_nonneg (heatKernel_nonneg hw hm ht x y)]
              exact mul_le_mul_of_nonneg_left (hf y) (heatKernel_nonneg hw hm ht x y)
        _ = (∑' y : V, if y = x then 0 else heatKernel hw hm t x y) * C := tsum_mul_right
        _ ≤ (1 - heatKernel hw hm t x x) * C := mul_le_mul_of_nonneg_right hker_split hC
        _ = C * (1 - heatKernel hw hm t x x) := mul_comm _ _
    have hdiag : |(heatKernel hw hm t x x - 1) * f x| ≤ C * (1 - heatKernel hw hm t x x) := by
      have hle1 : heatKernel hw hm t x x ≤ 1 := by
        simpa using heatKernel_sum_le_one hw hm ht x {x}
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      calc (1 - heatKernel hw hm t x x) * |f x|
          ≤ (1 - heatKernel hw hm t x x) * C := mul_le_mul_of_nonneg_left (hf x) (by linarith)
        _ = C * (1 - heatKernel hw hm t x x) := mul_comm _ _
    rw [hsplit]
    calc |heatKernel hw hm t x x * f x +
          (∑' y : V, if y = x then 0 else heatKernel hw hm t x y * f y) - f x|
        = |(heatKernel hw hm t x x - 1) * f x +
            ∑' y : V, if y = x then 0 else heatKernel hw hm t x y * f y| := by ring_nf
      _ ≤ |(heatKernel hw hm t x x - 1) * f x| +
            |∑' y : V, if y = x then 0 else heatKernel hw hm t x y * f y| := abs_add_le _ _
      _ ≤ C * (1 - heatKernel hw hm t x x) + C * (1 - heatKernel hw hm t x x) :=
          add_le_add hdiag htail
      _ = 2 * C * (1 - heatKernel hw hm t x x) := by ring
  have hzero : Tendsto (fun t : ℝ ↦ 2 * C * (1 - heatKernel hw hm t x x))
      (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_heatKernel_self_zero hw hm x).mono_left
        (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ))))).const_mul (2 * C)
    simpa using h1
  have hbound' : ∀ t ∈ Set.Ici (0 : ℝ),
      ‖heatSemigroup hw hm t f x - f x‖ ≤ 2 * C * (1 - heatKernel hw hm t x x) := fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using hbound t ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.mono self_mem_nhdsWithin hbound') hzero)

end HeatKernelAndSemigroup

end Papers.arxiv_2405_11174
