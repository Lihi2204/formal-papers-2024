module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v3),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05673.CurvatureConcentration
public import Papers.arxiv_2412_05673.SpikeSlabLowerBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Strong Variable Selection Consistency for the Spike-and-Slab SPH Posterior

Strong variable selection consistency (Theorem 3) for the
high-dimensional spike-and-slab scaled pseudo-Huber posterior under serially correlated Gaussian
predictors and $m$-dependent or summably $\alpha$-mixing errors (`arXiv:2412.05673v3`).

## Main declarations

* `Papers.arxiv_2412_05673.eventually_mem_realisticPatterns_of_isLittleO`
* `Papers.arxiv_2412_05673.spikeSlab_strong_selection_consistency`
* `Papers.arxiv_2412_05673.spikeSlab_strong_selection_consistency_tendsto_one`
* `Papers.arxiv_2412_05673.spikeSlab_strong_selection_consistency_posterior`
* `Papers.arxiv_2412_05673.spikeSlab_strong_selection_consistency_of_isLittleO`
* `Papers.arxiv_2412_05673.spikeSlab_strong_selection_consistency_prefixProcess`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v3`): Section 3.2 Theorem
  `\label{thm:high-dim-consistency}` (lines 553–557) and Supplement Section S.3 (lines 1847–2339).

## Formalization Notes

* See `README.md#formalization-notes` for formalization notes on triangular-array uniform
  curvature non-degeneracy (`ErrorUniformNonDegenerate`, automatic for single stationary error
  processes) and the realistic sparsity pattern membership condition (`hs₀_real`, implied by
  $(\log p_n)^{1 + \delta} = o(n)$ via `eventually_mem_realisticPatterns_of_isLittleO`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

/-! ### 1. Support bounds, realistic pattern membership, and `AssumptionB1` rates -/

private lemma card_trueSupport_embedTrueCoeffs_le (β₀_seq : ℕ → ℝ) {N₀ : ℕ}
    (hsupp : ∀ j, N₀ ≤ j → β₀_seq j = 0) (p : ℕ) :
    (trueSupport (embedTrueCoeffs β₀_seq p)).card ≤ N₀ := by
  classical
  have hmaps : Set.MapsTo (fun j : Fin p ↦ j.1)
      ↑(trueSupport (embedTrueCoeffs β₀_seq p)) ↑(Finset.range N₀) := fun j hj ↦ by
    rw [Finset.mem_coe, mem_trueSupport_iff, embedTrueCoeffs_apply] at hj
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_not_ge fun hge ↦ hj (hsupp j.1 hge)))
  exact (Finset.card_le_card_of_injOn _ hmaps fun _ _ _ _ h ↦ Fin.ext h).trans_eq
    (Finset.card_range N₀)

private lemma norm_embedTrueCoeffs_le (β₀_seq : ℕ → ℝ) {N₀ : ℕ}
    (hsupp : ∀ j, N₀ ≤ j → β₀_seq j = 0) (p : ℕ) :
    ‖embedTrueCoeffs β₀_seq p‖ ≤ ‖embedTrueCoeffs β₀_seq N₀‖ := by
  have hsq : ‖embedTrueCoeffs β₀_seq p‖ ^ 2 ≤ ‖embedTrueCoeffs β₀_seq N₀‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, embedTrueCoeffs_apply]
    have h1 : ∑ j : Fin p, β₀_seq j.1 ^ 2 = ∑ j ∈ Finset.range p, β₀_seq j ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
    have h2 : ∑ j : Fin N₀, β₀_seq j.1 ^ 2 = ∑ j ∈ Finset.range N₀, β₀_seq j ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
    rw [h1, h2]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_union_left (s₂ := Finset.range N₀)) fun _ _ _ ↦ sq_nonneg _).trans_eq ?_
    exact (Finset.sum_subset (Finset.subset_union_right (s₁ := Finset.range p))
      fun j _ hjN ↦ by rw [Finset.mem_range, not_lt] at hjN; simp [hsupp j hjN]).symm
  have h1 := Real.sqrt_sq (norm_nonneg (embedTrueCoeffs β₀_seq p))
  have h2 := Real.sqrt_sq (norm_nonneg (embedTrueCoeffs β₀_seq N₀))
  rw [← h1, ← h2]; exact Real.sqrt_le_sqrt hsq

private lemma exists_min_abs_nonzero_embedTrueCoeffs (β₀_seq : ℕ → ℝ) {N₀ : ℕ}
    (hsupp : ∀ j, N₀ ≤ j → β₀_seq j = 0) :
    ∃ S_min > 0, S_min ≤ 1 ∧ ∀ p : ℕ, ∀ j ∈ trueSupport (embedTrueCoeffs β₀_seq p),
      S_min ≤ |embedTrueCoeffs β₀_seq p j| := by
  classical
  set S_nat := (Finset.range N₀).filter fun j ↦ β₀_seq j ≠ 0
  set S₀ : ℝ := if h : S_nat.Nonempty then S_nat.inf' h (fun j ↦ |β₀_seq j|) else 1
  have hS₀_pos : 0 < S₀ := by
    by_cases h : S_nat.Nonempty
    · simp only [S₀, h, ↓reduceDIte]
      exact (Finset.lt_inf'_iff h).mpr fun j hj ↦ abs_pos.mpr (Finset.mem_filter.mp hj).2
    · simp [S₀, h]
  refine ⟨min S₀ 1, lt_min hS₀_pos one_pos, min_le_right _ _, fun p j hj ↦ ?_⟩
  rw [mem_trueSupport_iff, embedTrueCoeffs_apply] at hj
  have hjS : j.1 ∈ S_nat := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_not_ge fun h ↦ hj (hsupp j.1 h)), hj⟩
  have hle : S₀ ≤ |β₀_seq j.1| := by
    have hne : S_nat.Nonempty := ⟨j.1, hjS⟩
    simp only [S₀, hne, ↓reduceDIte]; exact Finset.inf'_le (fun k ↦ |β₀_seq k|) hjS
  exact (min_le_left _ _).trans (hle.trans_eq (by simp))

/-- Under $(\log p_n)^{1 + \delta} = o(n)$, any finitely supported true coefficient profile
eventually lies in `realisticPatterns n (p n) δ`. -/
theorem eventually_mem_realisticPatterns_of_isLittleO
    {p : ℕ → ℕ} {β₀_seq : ℕ → ℝ} {δ : ℝ} (N₀ : ℕ) (hsupp : ∀ j, N₀ ≤ j → β₀_seq j = 0)
    (hlog : (fun n : ℕ ↦ (Real.log (p n : ℝ)) ^ (1 + δ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      trueSupport (embedTrueCoeffs β₀_seq (p n)) ∈ realisticPatterns n (p n) δ := by
  have hlog_n : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 + δ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    ((isLittleO_log_rpow_rpow_atTop (1 + δ) one_pos).comp_tendsto
      tendsto_natCast_atTop_atTop).congr_right fun n ↦ by simp
  filter_upwards [eventually_ge_atTop 2,
    (hlog_n.add hlog).bound (by positivity : (0 : ℝ) < ((N₀ : ℝ) + 1)⁻¹)] with n hn2 hbd
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmax_ge2 : (2 : ℝ) ≤ max (n : ℝ) (p n : ℝ) :=
    (by exact_mod_cast hn2 : (2 : ℝ) ≤ n).trans (le_max_left _ _)
  have hpow_le : (Real.log (max (n : ℝ) (p n : ℝ))) ^ (1 + δ) ≤
      |(Real.log (n : ℝ)) ^ (1 + δ) + (Real.log (p n : ℝ)) ^ (1 + δ)| := by
    have hnn1 : 0 ≤ (Real.log (n : ℝ)) ^ (1 + δ) :=
      rpow_nonneg (log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) _
    have hnn2 : 0 ≤ (Real.log (p n : ℝ)) ^ (1 + δ) := by
      rcases eq_or_ne (p n) 0 with hp0 | hp0
      · rw [hp0, Nat.cast_zero, Real.log_zero]; exact rpow_nonneg le_rfl _
      · exact rpow_nonneg (log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hp0)) _
    refine le_trans ?_ (le_abs_self _)
    rcases le_total (n : ℝ) (p n : ℝ) with hnp | hpn
    · rw [max_eq_right hnp]; linarith
    · rw [max_eq_left hpn]; linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hn_pos.le] at hbd
  have hN_le : (N₀ : ℝ) * (Real.log (max (n : ℝ) (p n : ℝ))) ^ (1 + δ) ≤ (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (hpow_le.trans hbd) (Nat.cast_nonneg N₀)
    have h2 : (N₀ : ℝ) * ((N₀ : ℝ) + 1)⁻¹ ≤ 1 :=
      mul_inv_le_one_of_le₀ (by linarith) (by positivity)
    exact h1.trans ((by ring : (N₀ : ℝ) * (((N₀ : ℝ) + 1)⁻¹ * (n : ℝ)) =
      (N₀ : ℝ) * ((N₀ : ℝ) + 1)⁻¹ * (n : ℝ)) ▸ mul_le_of_le_one_left hn_pos.le h2)
  rw [mem_realisticPatterns_iff]
  exact (Nat.cast_le.mpr (card_trueSupport_embedTrueCoeffs_le β₀_seq hsupp (p n))).trans
    ((le_div_iff₀ (rpow_pos_of_pos (log_pos (by linarith)) _)).mpr hN_le)

private lemma assumptionB1_rates {p : ℕ → ℕ} {α : ℕ → ℝ} {δ : ℝ} (hB1 : AssumptionB1 p α δ)
    (N₀ : ℕ) :
    let m_both := fun n : ℕ ↦
      Nat.floor ((n : ℝ) / (Real.log (max (n : ℝ) (p n : ℝ))) ^ (1 + δ)) + 2 * N₀
    ((fun n : ℕ ↦ Real.log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
      ((fun n : ℕ ↦ (m_both n : ℝ) * Real.log (max (n : ℝ) (p n : ℝ))) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ))) ∧
      ((fun n : ℕ ↦ (m_both n : ℝ) * Real.log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
      ((fun n : ℕ ↦ ((max N₀ 1 : ℕ) : ℝ) * Real.log (p n : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ))) := by
  intro m_both
  rcases (assumptionB1_def p α δ).mp hB1 with ⟨hδ, hp, hα, hα_log⟩
  have hlog_p : (fun n : ℕ ↦ Real.log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [hp.eventually_ge_atTop 1, hα.eventually_ge_atTop 1, hα_log.bound hc] with
      n hp1 hα1 hbd
    have hlog_nn : 0 ≤ Real.log (p n : ℝ) := log_nonneg (by exact_mod_cast hp1)
    rw [Real.norm_of_nonneg hlog_nn]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hlog_nn)] at hbd
    exact (le_mul_of_one_le_left hlog_nn (Real.one_le_rpow hα1 (by positivity))).trans hbd
  have hlog_n : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    refine ((isLittleO_log_rpow_rpow_atTop 1 one_pos).comp_tendsto
      tendsto_natCast_atTop_atTop).congr (fun _ ↦ ?_) (fun _ ↦ ?_) <;> simp
  have hlog_max : (fun n : ℕ ↦ Real.log (max (n : ℝ) (p n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 1,
      (hlog_n.add hlog_p).bound hc] with n hn1 hp1 hbd
    have hnn1 : 0 ≤ Real.log (n : ℝ) := log_nonneg (by exact_mod_cast hn1)
    have hnn2 : 0 ≤ Real.log (p n : ℝ) := log_nonneg (by exact_mod_cast hp1)
    rw [Real.norm_of_nonneg (log_nonneg ((by exact_mod_cast hn1 : (1 : ℝ) ≤ n).trans
      (le_max_left _ _)))]
    rw [Real.norm_of_nonneg (add_nonneg hnn1 hnn2)] at hbd
    rcases le_total (n : ℝ) (p n : ℝ) with hnp | hpn
    · rw [max_eq_right hnp]; exact (le_add_of_nonneg_left hnn1).trans hbd
    · rw [max_eq_left hpn]; exact (le_add_of_nonneg_right hnn2).trans hbd
  have hm_pat_o : (fun n : ℕ ↦
      (Nat.floor ((n : ℝ) / (Real.log (max (n : ℝ) (p n : ℝ))) ^ (1 + δ)) : ℝ) *
        Real.log (max (n : ℝ) (p n : ℝ))) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hlim : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 3, hp.eventually_ge_atTop 1,
      hlim.eventually (ge_mem_nhds hc)] with n hn3 _ hlim_le
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_n1 : 1 ≤ Real.log (n : ℝ) :=
      (le_log_iff_exp_le hn_pos).mpr (exp_one_lt_three.le.trans (by exact_mod_cast hn3))
    set L := Real.log (max (n : ℝ) (p n : ℝ))
    have hLn_le : Real.log (n : ℝ) ≤ L := log_le_log hn_pos (le_max_left _ _)
    have hL_pos : 0 < L := lt_of_lt_of_le one_pos (hlog_n1.trans hLn_le)
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hL_pos.le),
      Real.norm_of_nonneg hn_pos.le]
    have hprod_eq : (n : ℝ) / L ^ (1 + δ) * L = (n : ℝ) * L ^ (-δ) := by
      rw [rpow_add hL_pos, rpow_one, rpow_neg hL_pos.le]; field_simp [hL_pos.ne']
    have hpow_le : L ^ (-δ) ≤ c :=
      (rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos hlog_n1) hLn_le
        (neg_nonpos.mpr hδ.le)).trans hlim_le
    exact (mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg hn_pos.le (rpow_nonneg hL_pos.le _))) hL_pos.le).trans
      (hprod_eq.le.trans (mul_le_mul_of_nonneg_left hpow_le hn_pos.le |>.trans_eq (mul_comm _ _)))
  have hm_both_max : (fun n : ℕ ↦ (m_both n : ℝ) * Real.log (max (n : ℝ) (p n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) :=
    (hm_pat_o.add (hlog_max.const_mul_left ((2 * N₀ : ℕ) : ℝ))).congr'
      (Eventually.of_forall fun n ↦ by dsimp [m_both]; push_cast; ring) EventuallyEq.rfl
  have hm_both_p : (fun n : ℕ ↦ (m_both n : ℝ) * Real.log (p n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 1, hm_both_max.bound hc] with
      n hn1 hp1 hbd
    have hlogp_nn : 0 ≤ Real.log (p n : ℝ) := log_nonneg (by exact_mod_cast hp1)
    have hlog_le : Real.log (p n : ℝ) ≤ Real.log (max (n : ℝ) (p n : ℝ)) :=
      log_le_log (by exact_mod_cast (by omega : 0 < p n)) (le_max_right _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogp_nn),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg
      ((by exact_mod_cast hp1 : (1 : ℝ) ≤ p n).trans (le_max_right _ _)))),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbd
    exact (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)).trans hbd
  exact ⟨hlog_p, hm_both_max, hm_both_p, hlog_p.const_mul_left ((max N₀ 1 : ℕ) : ℝ)⟩

/-! ### 2. Measurability of spike-and-slab probabilities and restricted covariance bound -/

private lemma measurable_realisticSpikeSlabProb {Ω : Type*} [MeasurableSpace Ω]
    {n p : ℕ} (α τ q δ : ℝ) {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (β₀ : EuclideanSpace ℝ (Fin p)) {ε : Fin n → Ω → ℝ}
    (hX : ∀ i : Fin n, Measurable (X i)) (hε : ∀ i : Fin n, Measurable (ε i))
    (s : Finset (Fin p)) :
    Measurable fun ω ↦ realisticSpikeSlabProb α τ q δ (fun i ↦ X i ω)
      (fun i ↦ linearModelResponse X β₀ ε i ω) s := by
  have hw_meas (s' : Finset (Fin p)) : Measurable fun ω ↦ spikeSlabPatternWeight α τ q
      (fun i ↦ X i ω) (fun i ↦ linearModelResponse X β₀ ε i ω) s' := by
    let F : Ω × EuclideanSpace ℝ s' → ℝ := fun pωb ↦
      exp (-(n : ℝ) * α * restrictedRidgeObjective α (τ ^ 2) (fun i ↦ X i pωb.1)
        (fun i ↦ linearModelResponse X β₀ ε i pωb.1) s' pωb.2)
    have hcont_fill : Continuous (fillVec s') := by
      rw [show fillVec s' = fun b ↦
          WithLp.toLp 2 (fun j : Fin p ↦ if hj : j ∈ s' then b ⟨j, hj⟩ else 0) from
        funext (fillVec_def s')]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
        by_cases hj : j ∈ s'
        · simp only [hj, ↓reduceDIte]
          exact (continuous_apply (⟨j, hj⟩ : s')).comp (PiLp.continuous_ofLp 2 _)
        · simp only [hj, ↓reduceDIte]; exact continuous_const)
    have hF_meas : Measurable F := by
      have hloss : ∀ i : Fin n, Measurable (fun pωb : Ω × EuclideanSpace ℝ s' ↦
          sphLoss α (linearModelResponse X β₀ ε i pωb.1 - ⟪X i pωb.1, fillVec s' pωb.2⟫)) :=
        fun i ↦ by
          simp_rw [sphLoss_def, linearModelResponse_def]
          have hX_m : Measurable (fun pωb : Ω × EuclideanSpace ℝ s' ↦ X i pωb.1) :=
            (hX i).comp measurable_fst
          have hε_m : Measurable (fun pωb : Ω × EuclideanSpace ℝ s' ↦ ε i pωb.1) :=
            (hε i).comp measurable_fst
          have hfill_m : Measurable (fun pωb : Ω × EuclideanSpace ℝ s' ↦ fillVec s' pωb.2) :=
            hcont_fill.measurable.comp measurable_snd
          have hres := ((continuous_inner.measurable.comp
            (hX_m.prodMk (measurable_const (a := β₀)))).add hε_m).sub
            (continuous_inner.measurable.comp (hX_m.prodMk hfill_m))
          exact measurable_const.mul ((continuous_sqrt.measurable.comp
            (measurable_const.add ((hres.div_const α).pow_const 2))).sub measurable_const)
      have hQ : Measurable (fun pωb : Ω × EuclideanSpace ℝ s' ↦
          restrictedRidgeObjective α (τ ^ 2) (fun i ↦ X i pωb.1)
            (fun i ↦ linearModelResponse X β₀ ε i pωb.1) s' pωb.2) := by
        simp_rw [restrictedRidgeObjective_def, ridgeObjective_def, sphEmpiricalLoss_def]
        exact (measurable_const.mul (measurable_const.mul
          (Finset.measurable_sum _ fun i _ ↦ hloss i))).add
          (measurable_const.mul ((continuous_norm.pow 2).measurable.comp
            (hcont_fill.measurable.comp measurable_snd)))
      exact continuous_exp.measurable.comp (measurable_const.mul hQ)
    simp_rw [spikeSlabPatternWeight_def]
    exact measurable_const.mul
      (hF_meas.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  simp_rw [realisticSpikeSlabProb_def, spikeSlabProbOn_def]
  split_ifs
  · exact (hw_meas s).div (Finset.measurable_sum _ fun s' _ ↦ hw_meas s')
  · exact measurable_const

private lemma inner_subMatrix_toEuclideanLin_local {p : ℕ} (s : Finset (Fin p))
    (A : Matrix (Fin p) (Fin p) ℝ) (u : EuclideanSpace ℝ s) :
    ⟪u, (subMatrix s A).toEuclideanLin u⟫ = ⟪fillVec s u, A.toEuclideanLin (fillVec s u)⟫ := by
  classical
  have hsub : subVec s (A.toEuclideanLin (fillVec s u)) = (subMatrix s A).toEuclideanLin u := by
    ext j
    have h1 := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2) A (fillVec s u)) j.1
    have h2 := congr_fun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (subMatrix s A) u) j
    change (subVec s (A.toEuclideanLin (fillVec s u))).ofLp j =
      ((subMatrix s A).toEuclideanLin u).ofLp j
    rw [subVec_apply, h1, h2]; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      subMatrix_apply]
    rw [← Finset.sum_add_sum_compl s (fun k ↦ A j.1 k * fillVec s u k),
      Finset.sum_eq_zero (s := sᶜ) (fun k hk ↦ by simp [Finset.mem_compl.mp hk]), add_zero,
      ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
  rw [← hsub, real_inner_comm, inner_subVec_eq_inner_fillVec, real_inner_comm]

private lemma subVec_mean_inner_sq_le_of_empCov_sub {n p : ℕ} (hn : 1 ≤ n) {κ₁ : ℝ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) {Γ₀ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : ∀ u : EuclideanSpace ℝ (Fin p), u ≠ 0 → ⟪u, Γ₀.toEuclideanLin u⟫ < κ₁⁻¹ * ‖u‖ ^ 2)
    (s₀ : Finset (Fin p))
    (hcov : s₀.Nonempty → ‖subMatrix s₀ (empCov X - Γ₀)‖ ≤ κ₁⁻¹)
    (v : EuclideanSpace ℝ s₀) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪subVec s₀ (X i), v⟫ ^ 2 ≤ (2 * κ₁⁻¹) * ‖v‖ ^ 2 := by
  by_cases hs₀ : s₀.Nonempty
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hcov' := hcov hs₀
    have hquad_emp : ⟪v, (subMatrix s₀ (empCov X)).toEuclideanLin v⟫ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪subVec s₀ (X i), v⟫ ^ 2 := by
      rw [inner_subMatrix_toEuclideanLin_local]
      have h1 : ⟪fillVec s₀ v, (empCov X).toEuclideanLin (fillVec s₀ v)⟫ =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, fillVec s₀ v⟫ ^ 2 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Matrix.ofLp_toLpLin (p := 2) (q := 2) (empCov X) (fillVec s₀ v)]
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, empCov_apply, sq]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        symm; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_subVec_eq_inner_fillVec]
    have hΓ_le : ⟪v, (subMatrix s₀ Γ₀).toEuclideanLin v⟫ ≤ κ₁⁻¹ * ‖v‖ ^ 2 := by
      rw [inner_subMatrix_toEuclideanLin_local]
      by_cases hv : v = 0
      · simp [hv]
      · have hfv : fillVec s₀ v ≠ 0 := by
          intro h0; apply hv; have := norm_fillVec_eq s₀ v; rw [h0, norm_zero] at this
          exact norm_eq_zero.mp this.symm
        simpa only [norm_fillVec_eq] using (hΓ (fillVec s₀ v) hfv).le
    have hsub_mat : subMatrix s₀ (empCov X - Γ₀) = subMatrix s₀ (empCov X) - subMatrix s₀ Γ₀ := by
      ext j k; simp [subMatrix_apply]
    have hop_le : |⟪v, (subMatrix s₀ (empCov X - Γ₀)).toEuclideanLin v⟫| ≤ κ₁⁻¹ * ‖v‖ ^ 2 := by
      have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (subMatrix s₀ (empCov X - Γ₀))).le_opNorm v
      rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] at hop
      exact (abs_real_inner_le_norm v _).trans
        ((mul_le_mul_of_nonneg_left hop (norm_nonneg v)).trans
          (by nlinarith [mul_le_mul_of_nonneg_right hcov' (sq_nonneg ‖v‖)]))
    rw [← hquad_emp, show ⟪v, (subMatrix s₀ (empCov X)).toEuclideanLin v⟫ =
      ⟪v, (subMatrix s₀ Γ₀).toEuclideanLin v⟫ +
        ⟪v, (subMatrix s₀ (empCov X - Γ₀)).toEuclideanLin v⟫ by
      rw [hsub_mat, map_sub, LinearMap.sub_apply, inner_sub_right]; ring]
    linarith [(le_abs_self _).trans hop_le]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs₀
    have hv0 : v = 0 := by ext ⟨j, hj⟩; simp [hs₀] at hj
    simp [hv0]

/-! ### 3. Deterministic event-wise bound combining Cases I/III and Cases II/IV -/

private lemma spikeSlab_one_sub_prob_le_of_good {n p : ℕ} {α τ q δ : ℝ}
    {κ₁ K₁ c_curv S_min B₀_norm : ℝ} {N₀ m_both : ℕ}
    (hn : 1 ≤ n) (hα : Real.sqrt 2 ≤ α) (hτ : 0 < τ) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hκ₁ : 0 < κ₁) (hK₁ : 0 < K₁) (hc_pos : 0 < c_curv) (hS_pos : 0 < S_min) (hS_le : S_min ≤ 1)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (β₀ : EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (hβ₀_norm : ‖β₀‖ ≤ B₀_norm) (hβ₀_card : (trueSupport β₀).card ≤ N₀)
    (hβ₀_min : ∀ j ∈ trueSupport β₀, S_min ≤ |β₀ j|)
    (hs₀_real : trueSupport β₀ ∈ realisticPatterns n p δ)
    (hm_real : ∀ s ∈ realisticPatterns n p δ, s.card + (trueSupport β₀).card ≤ m_both)
    (h2N_le : 2 * (trueSupport β₀).card ≤ m_both)
    (hquad : ∀ v : EuclideanSpace ℝ ↥(trueSupport β₀),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪subVec (trueSupport β₀) (X i), v⟫ ^ 2 ≤ (2 * κ₁⁻¹) * ‖v‖ ^ 2)
    (hcurv : ∀ s : Finset (Fin p), s.Nonempty → s.card ≤ m_both →
      ∀ u : EuclideanSpace ℝ s, ‖u‖ = 1 →
        c_curv ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          (1 + 2 * (ε i) ^ 2 + 2 * ⟪subVec s (X i), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) *
            ⟪subVec s (X i), u⟫ ^ 2)
    (hscore : ∀ s : Finset (Fin p), s.Nonempty →
      ∀ u : EuclideanSpace ℝ s, ‖u‖ = 1 →
        |(1 / ((n : ℝ) * α * Real.sqrt (1 + α⁻¹ ^ 2))) *
          ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec s (X i), u⟫| ≤
            K₁ * Real.sqrt ((s.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)))
    (hp2 : 2 ≤ p) (hq_def : q = (p : ℝ) ^ (-α ^ (2 + δ)))
    (hlin_gt : 2 * K₁ * Real.sqrt ((m_both : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
      2 * τ ^ 2 / ((n : ℝ) * α) * B₀_norm ≤ c_curv / 8)
    (hlin_le : α * (2 * K₁ * Real.sqrt (((2 * N₀ : ℕ) : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
      2 * τ ^ 2 / ((n : ℝ) * α) * B₀_norm) ≤ (c_curv / 4) * S_min)
    (hτ_n : τ / Real.sqrt ((c_curv / 4) * (n : ℝ)) ≤ Real.sqrt 2)
    (hexp_n : (Real.sqrt 2 * Real.sqrt ((n : ℝ) * (2 * κ₁⁻¹) + τ ^ 2) / τ) ^
      (trueSupport β₀).card * Real.exp (-(c_curv / 16) * (n : ℝ) * α ^ 2) ≤ 1)
    (hpen_n : 8 * τ ^ 4 * B₀_norm ^ 2 / (c_curv * (n : ℝ)) ≤ 1)
    (hα_score : (8 * K₁ ^ 2 / c_curv) * (1 + 2 * (N₀ : ℝ)) * 2 ≤ α ^ δ)
    (hq_half : 2 * q ^ (1 / 2 : ℝ) ≤ 1)
    (hcov_le_dec : (max (Real.sqrt 2 * Real.sqrt ((n : ℝ) * (2 * κ₁⁻¹) + τ ^ 2) / τ) 1) ^ N₀ *
      Real.exp (-((c_curv / 4) * S_min ^ 2 / 4) * (n : ℝ)) ≤ 1)
    (hq_le_dec : q⁻¹ ^ N₀ * Real.exp (-((c_curv / 4) * S_min ^ 2 / 4) * (n : ℝ)) ≤ 1)
    (hpf_half : (p : ℝ) * max ((2 * q ^ (1 / 2 : ℝ)) ^ (1 / (1 + 2 * (N₀ : ℝ))))
      (Real.exp (-((c_curv / 4) * S_min ^ 2 / (4 * (max N₀ 1 : ℝ))) * (n : ℝ))) ≤ 1 / 2) :
    1 - realisticSpikeSlabProb α τ q δ X (fun i ↦ ⟪X i, β₀⟫ + ε i) (trueSupport β₀) ≤
      2 * max (((max (Real.sqrt ((2 * κ₁⁻¹ + τ ^ 2) / (c_curv / 4))) 1) ^ N₀ + 1) * Real.exp 1)
        1 * ((p : ℝ) * max ((2 * q ^ (1 / 2 : ℝ)) ^ (1 / (1 + 2 * (N₀ : ℝ))))
          (Real.exp (-((c_curv / 4) * S_min ^ 2 / (4 * (max N₀ 1 : ℝ))) * (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hα1 : 1 ≤ α := (Real.one_le_sqrt.mpr (by norm_num)).trans hα
  have hα_pos : 0 < α := lt_of_lt_of_le one_pos hα1
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq1 (by norm_num)
  have hsqrt2_bd : Real.sqrt (1 + α⁻¹ ^ 2) ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [inv_le_one_of_one_le₀ hα1, inv_nonneg.mpr hα_pos.le]⟩
  have hscore_no_sqrt : ∀ s : Finset (Fin p), s.Nonempty → ∀ u : EuclideanSpace ℝ s, ‖u‖ = 1 →
      |(1 / ((n : ℝ) * α)) * ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec s (X i), u⟫| ≤
        2 * K₁ * Real.sqrt ((s.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
    intro s hs u hu
    have hns : (0 : ℝ) < Real.sqrt (1 + α⁻¹ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have heq : |(1 / ((n : ℝ) * α)) * ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec s (X i), u⟫| =
        Real.sqrt (1 + α⁻¹ ^ 2) * |(1 / ((n : ℝ) * α * Real.sqrt (1 + α⁻¹ ^ 2))) *
          ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec s (X i), u⟫| := by
      rw [← abs_of_pos hns, ← abs_mul]; congr 1
      field_simp [hn_pos.ne', hα_pos.ne', hns.ne']; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [heq]
    exact (mul_le_mul hsqrt2_bd (hscore s hs u hu) (abs_nonneg _) zero_le_two).trans_eq (by ring)
  set s₀ := trueSupport β₀
  set Y : Fin n → ℝ := fun i ↦ ⟪X i, β₀⟫ + ε i
  set M_cov : ℝ := 2 * κ₁⁻¹
  set M_deg : ℝ := 1 + 2 * (N₀ : ℝ)
  set f₁ : ℝ := (2 * q ^ (1 / 2 : ℝ)) ^ (1 / M_deg)
  set c_dec : ℝ := (c_curv / 4) * S_min ^ 2
  set f₂ : ℝ := Real.exp (-(c_dec / (4 * (max N₀ 1 : ℝ))) * (n : ℝ))
  set f_c : ℝ := max f₁ f₂
  set C_pre : ℝ := (max (Real.sqrt ((M_cov + τ ^ 2) / (c_curv / 4))) 1) ^ N₀ + 1
  set C_tot : ℝ := max (C_pre * Real.exp 1) 1
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hf₁_nn : 0 ≤ f₁ := rpow_nonneg (by positivity) _
  have hf_c_nn : 0 ≤ f_c := le_trans hf₁_nn (le_max_left _ _)
  have hw_bd : ∀ s ∈ (realisticPatterns n p δ).erase s₀,
      spikeSlabPatternWeight α τ q X Y s / spikeSlabPatternWeight α τ q X Y s₀ ≤
        C_tot * f_c ^ patternDisagreement s s₀ := by
    intro s hs_mem
    have hs_ne : s ≠ s₀ := (Finset.mem_erase.mp hs_mem).1
    have hs_real : s ∈ realisticPatterns n p δ := (Finset.mem_erase.mp hs_mem).2
    rcases lt_or_ge s₀.card s.card with hgt | hle
    · set s_tilde := s ∪ s₀
      have hst_ne : s_tilde.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro heq
        have : s.card = 0 := by
          rw [Finset.card_eq_zero]; exact Finset.subset_empty.mp (heq ▸ Finset.subset_union_left)
        omega
      have hst_card : s_tilde.card ≤ m_both :=
        (Finset.card_union_le s s₀).trans (hm_real s hs_real)
      set η := 2 * K₁ * Real.sqrt ((s_tilde.card : ℝ) * Real.log (p : ℝ) / (n : ℝ))
      have hη_le : η ≤ 2 * K₁ * Real.sqrt ((m_both : ℝ) * Real.log (p : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hst_card) hlogp_nn) hn_pos.le))
          (by positivity)
      have hτ_le : 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖ ≤ 2 * τ ^ 2 / ((n : ℝ) * α) * B₀_norm :=
        mul_le_mul_of_nonneg_left hβ₀_norm (by positivity)
      have hlin_s : η + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖ ≤ c_curv / 8 :=
        (add_le_add hη_le hτ_le).trans hlin_gt
      have hdiv := spikeSlabPatternWeight_div_le_of_card_gt
        hn hα1 hτ hq0 hq1 (by positivity) hc_pos (by positivity) X Y β₀ ε Subset.rfl hgt
        (fun _ ↦ rfl) hquad (fun u hu ↦ hcurv s_tilde hst_ne hst_card u hu)
        (fun u hu ↦ hscore_no_sqrt s_tilde hst_ne u hu) hlin_s hτ_n hexp_n
      have hpre_le : (Real.sqrt ((M_cov + τ ^ 2) / (c_curv / 4))) ^ s₀.card + 1 ≤ C_pre := by
        have h1 : Real.sqrt ((M_cov + τ ^ 2) / (c_curv / 4)) ≤
            max (Real.sqrt ((M_cov + τ ^ 2) / (c_curv / 4))) 1 := le_max_left _ 1
        have h2 := (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 s₀.card).trans
          (pow_le_pow_right₀ (le_max_right _ 1) hβ₀_card)
        dsimp only [C_pre]; exact add_le_add h2 le_rfl
      have hL_sq : (η + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) ^ 2 ≤
          2 * η ^ 2 + 2 * (2 * τ ^ 2 / ((n : ℝ) * α) * B₀_norm) ^ 2 := by
        have h1 : (η + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) ^ 2 ≤
            2 * η ^ 2 + 2 * (2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) ^ 2 := by
          nlinarith only [sq_nonneg (η - 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖)]
        have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity : 0 ≤ 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) hτ_le 2) zero_le_two
        exact h1.trans (add_le_add le_rfl h2)
      have hη_sq : η ^ 2 = 4 * K₁ ^ 2 * ((s_tilde.card : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
        dsimp only [η]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hB_le : (n : ℝ) * α ^ 2 * (η + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) ^ 2 / c_curv ≤
          (1 / 2 : ℝ) * (s.card - s₀.card : ℕ) * (α ^ (2 + δ) * Real.log (p : ℝ)) + 1 := by
        have hmul1 : (n : ℝ) * α ^ 2 * (2 * η ^ 2) / c_curv =
            (8 * K₁ ^ 2 / c_curv) * (s_tilde.card : ℝ) * (α ^ 2 * Real.log (p : ℝ)) := by
          rw [hη_sq]; field_simp [hn_pos.ne', hc_pos.ne']; ring
        have hmul2 : (n : ℝ) * α ^ 2 * (2 * (2 * τ ^ 2 / ((n : ℝ) * α) * B₀_norm) ^ 2) / c_curv =
            8 * τ ^ 4 * B₀_norm ^ 2 / (c_curv * (n : ℝ)) := by
          field_simp [hn_pos.ne', hα_pos.ne', hc_pos.ne']; ring
        have hst_mul : (s_tilde.card : ℝ) ≤ M_deg * ((s.card - s₀.card : ℕ) : ℝ) := by
          dsimp only [s_tilde, M_deg]
          have h2 : (1 + 2 * s₀.card) * (s.card - s₀.card) ≤ (1 + 2 * N₀) * (s.card - s₀.card) :=
            Nat.mul_le_mul_right _ (by omega)
          exact_mod_cast (card_union_le_mul_card_sub hgt).trans h2
        have h_term1 : (8 * K₁ ^ 2 / c_curv) * (s_tilde.card : ℝ) * (α ^ 2 * Real.log (p : ℝ)) ≤
            (1 / 2 : ℝ) * ((s.card - s₀.card : ℕ) : ℝ) * (α ^ (2 + δ) * Real.log (p : ℝ)) := by
          have hA_le : (8 * K₁ ^ 2 / c_curv) * M_deg ≤ (1 / 2 : ℝ) * α ^ δ := by
            dsimp only [M_deg]; linarith only [hα_score]
          calc (8 * K₁ ^ 2 / c_curv) * (s_tilde.card : ℝ) * (α ^ 2 * Real.log (p : ℝ))
              ≤ (8 * K₁ ^ 2 / c_curv) * M_deg * ((s.card - s₀.card : ℕ) : ℝ) *
                  (α ^ 2 * Real.log (p : ℝ)) := by
                rw [mul_assoc ((8 * K₁ ^ 2 / c_curv) : ℝ) M_deg]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hst_mul (by positivity)) (by positivity)
            _ ≤ ((1 / 2 : ℝ) * α ^ δ) * ((s.card - s₀.card : ℕ) : ℝ) *
                  (α ^ 2 * Real.log (p : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_le
                  (Nat.cast_nonneg _)) (by positivity)
            _ = (1 / 2 : ℝ) * ((s.card - s₀.card : ℕ) : ℝ) *
                  (α ^ (2 + δ) * Real.log (p : ℝ)) := by
                rw [Real.rpow_add hα_pos, Real.rpow_two]; ring
        have hsplit : (n : ℝ) * α ^ 2 * (η + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) ^ 2 / c_curv ≤
            (n : ℝ) * α ^ 2 * (2 * η ^ 2) / c_curv +
              (n : ℝ) * α ^ 2 * (2 * (2 * τ ^ 2 / ((n : ℝ) * α) * B₀_norm) ^ 2) / c_curv := by
          have := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL_sq (by positivity : 0 ≤ (n : ℝ) * α ^ 2)) hc_pos.le
          exact this.trans_eq (by ring)
        calc (n : ℝ) * α ^ 2 * (η + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) ^ 2 / c_curv
            ≤ (n : ℝ) * α ^ 2 * (2 * η ^ 2) / c_curv +
                (n : ℝ) * α ^ 2 * (2 * (2 * τ ^ 2 / ((n : ℝ) * α) * B₀_norm) ^ 2) / c_curv :=
              hsplit
          _ ≤ (1 / 2 : ℝ) * (s.card - s₀.card : ℕ) * (α ^ (2 + δ) * Real.log (p : ℝ)) + 1 := by
              rw [hmul1, hmul2]; exact add_le_add h_term1 hpen_n
      have hq_exp : q ^ (-(1 / 2 : ℝ)) =
          Real.exp ((1 / 2 : ℝ) * (α ^ (2 + δ) * Real.log (p : ℝ))) := by
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        rw [hq_def, ← Real.rpow_mul hp_pos.le, Real.rpow_def_of_pos hp_pos]; congr 1; ring
      have hexp_split :
          Real.exp ((n : ℝ) * α ^ 2 * (η + 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) ^ 2 / c_curv) ≤
            Real.exp 1 * (q ^ (-(1 / 2 : ℝ))) ^ (s.card - s₀.card) := by
        refine (Real.exp_le_exp.mpr hB_le).trans_eq ?_
        rw [Real.exp_add, mul_comm (Real.exp _) (Real.exp 1), hq_exp, ← Real.exp_nat_mul]
        congr 2; ring
      have hq_pow : (2 * q) ^ (s.card - s₀.card) * (q ^ (-(1 / 2 : ℝ))) ^ (s.card - s₀.card) =
          (2 * q ^ (1 / 2 : ℝ)) ^ (s.card - s₀.card) := by
        rw [← mul_pow]; congr 1
        rw [mul_assoc, ← Real.rpow_one_add' hq0.le (by norm_num : (1 : ℝ) + -(1 / 2 : ℝ) ≠ 0)]
        congr 2; norm_num
      have hdis_bd :
          (2 * q ^ (1 / 2 : ℝ)) ^ (s.card - s₀.card) ≤ f_c ^ patternDisagreement s s₀ := by
        have hdis_le : (patternDisagreement s s₀ : ℝ) / M_deg ≤ ((s.card - s₀.card : ℕ) : ℝ) := by
          have h1 : patternDisagreement s s₀ ≤ (1 + 2 * N₀) * (s.card - s₀.card) :=
            (patternDisagreement_le_mul_card_sub hgt).trans (Nat.mul_le_mul_right _ (by omega))
          rw [div_le_iff₀ (by dsimp [M_deg]; positivity)]
          dsimp only [M_deg]; exact_mod_cast h1.trans_eq (Nat.mul_comm _ _)
        have hu_pos : 0 < 2 * q ^ (1 / 2 : ℝ) := by positivity
        have hpow_r :
            (2 * q ^ (1 / 2 : ℝ)) ^ (s.card - s₀.card) ≤ f₁ ^ patternDisagreement s s₀ := by
          rw [← Real.rpow_natCast (2 * q ^ (1 / 2 : ℝ)), ← Real.rpow_natCast f₁]
          dsimp only [f₁]
          rw [← Real.rpow_mul hu_pos.le, show (1 / M_deg) * (patternDisagreement s s₀ : ℝ) =
            (patternDisagreement s s₀ : ℝ) / M_deg by ring]
          exact Real.rpow_le_rpow_of_exponent_ge hu_pos hq_half hdis_le
        exact hpow_r.trans (pow_le_pow_left₀ hf₁_nn (le_max_left f₁ f₂) _)
      have hdiv' : spikeSlabPatternWeight α τ q X Y s / spikeSlabPatternWeight α τ q X Y s₀ ≤
          C_pre * (2 * q) ^ (s.card - s₀.card) *
            (Real.exp 1 * (q ^ (-(1 / 2 : ℝ))) ^ (s.card - s₀.card)) :=
        hdiv.trans (mul_le_mul (mul_le_mul_of_nonneg_right hpre_le (by positivity))
          hexp_split (by positivity) (by positivity))
      calc spikeSlabPatternWeight α τ q X Y s / spikeSlabPatternWeight α τ q X Y s₀
          ≤ C_pre * (2 * q) ^ (s.card - s₀.card) *
              (Real.exp 1 * (q ^ (-(1 / 2 : ℝ))) ^ (s.card - s₀.card)) := hdiv'
        _ = (C_pre * Real.exp 1) * (2 * q ^ (1 / 2 : ℝ)) ^ (s.card - s₀.card) := by
            rw [← hq_pow]; ring
        _ ≤ C_tot * f_c ^ patternDisagreement s s₀ :=
            mul_le_mul (le_max_left (C_pre * Real.exp 1) 1) hdis_bd (by positivity) (by positivity)
    · have hs₀_ne : s₀.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hs0 : s = ∅ := Finset.card_eq_zero.mp (by rw [hemp, Finset.card_empty] at hle; omega)
        exact hs_ne (hs0.trans hemp.symm)
      have hst_ne : (s ∪ s₀).Nonempty := hs₀_ne.mono Finset.subset_union_right
      have hst_card : (s ∪ s₀).card ≤ m_both :=
        ((Finset.card_union_le s s₀).trans (by omega)).trans h2N_le
      have hst_2N : (s ∪ s₀).card ≤ 2 * N₀ :=
        ((Finset.card_union_le s s₀).trans (Nat.add_le_add (hle.trans hβ₀_card)
          hβ₀_card)).trans_eq (two_mul N₀).symm
      have hsc_le : ∀ u : EuclideanSpace ℝ ↥(s ∪ s₀), ‖u‖ = 1 →
          |(1 / ((n : ℝ) * α)) * ∑ i : Fin n, sphLossDeriv α (ε i) * ⟪subVec (s ∪ s₀) (X i), u⟫| ≤
            2 * K₁ * Real.sqrt (((2 * N₀ : ℕ) : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := fun u hu ↦
        (hscore_no_sqrt (s ∪ s₀) hst_ne u hu).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hst_2N)
            hlogp_nn) hn_pos.le)) (by positivity))
      have hlin_s : α * (2 * K₁ * Real.sqrt (((2 * N₀ : ℕ) : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
          2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖) ≤ (c_curv / 4) * S_min := by
        have h1 : 2 * τ ^ 2 / ((n : ℝ) * α) * ‖β₀‖ ≤ 2 * τ ^ 2 / ((n : ℝ) * α) * B₀_norm :=
          mul_le_mul_of_nonneg_left hβ₀_norm (by positivity)
        exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hα_pos.le).trans hlin_le
      have hdiv := spikeSlabPatternWeight_div_le_of_card_le
        hn hα hτ hq0 hq1 (by positivity) hc_pos hS_pos hS_le X Y β₀ ε Subset.rfl hs_ne hle
        hβ₀_min (fun _ ↦ rfl) hquad (fun u hu ↦ hcurv (s ∪ s₀) hst_ne hst_card u hu) hsc_le hlin_s
      have hdiv' : spikeSlabPatternWeight α τ q X Y s / spikeSlabPatternWeight α τ q X Y s₀ ≤
          (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / (q * τ)) ^ s₀.card *
            Real.exp (-c_dec * (n : ℝ)) := by
        refine hdiv.trans_eq ?_; dsimp only [c_dec]; congr 3; ring
      have hpre_le : (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / (q * τ)) ^ s₀.card ≤
          (max (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) 1) ^ N₀ * q⁻¹ ^ N₀ := by
        have hq_ge1 : 1 ≤ q⁻¹ := one_le_inv₀ hq0 |>.mpr (hq1.trans (by norm_num))
        have h1 : Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / (q * τ) ≤
            max (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) 1 * q⁻¹ := by
          rw [show Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / (q * τ) =
            (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) * q⁻¹ by ring]
          exact mul_le_mul_of_nonneg_right (le_max_left _ 1) (inv_nonneg.mpr hq0.le)
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) h1 s₀.card).trans
          (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (le_max_right _ 1) hq_ge1) hβ₀_card)
      have hexp_dec : (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / (q * τ)) ^ s₀.card *
            Real.exp (-c_dec * (n : ℝ)) ≤ Real.exp (-(c_dec / 2) * (n : ℝ)) := by
        have hsplit_e : Real.exp (-c_dec * (n : ℝ)) = Real.exp (-(c_dec / 4) * (n : ℝ)) *
            Real.exp (-(c_dec / 4) * (n : ℝ)) * Real.exp (-(c_dec / 2) * (n : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / (q * τ)) ^ s₀.card *
              Real.exp (-c_dec * (n : ℝ))
            ≤ ((max (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) 1) ^ N₀ *
                q⁻¹ ^ N₀) * Real.exp (-c_dec * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hpre_le (Real.exp_nonneg _)
          _ = ((max (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) 1) ^ N₀ *
                Real.exp (-(c_dec / 4) * (n : ℝ))) *
                (q⁻¹ ^ N₀ * Real.exp (-(c_dec / 4) * (n : ℝ))) *
                Real.exp (-(c_dec / 2) * (n : ℝ)) := by
              rw [hsplit_e]; ring
          _ ≤ 1 * 1 * Real.exp (-(c_dec / 2) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hcov_le_dec hq_le_dec (by positivity) zero_le_one)
                (Real.exp_nonneg _)
          _ = Real.exp (-(c_dec / 2) * (n : ℝ)) := by ring
      have hdis_le2 : Real.exp (-(c_dec / 2) * (n : ℝ)) ≤ f_c ^ patternDisagreement s s₀ := by
        have hd_le : patternDisagreement s s₀ ≤ 2 * max N₀ 1 :=
          (patternDisagreement_le_two_mul_card hle).trans (by omega)
        have hpow_r : Real.exp (-(c_dec / 2) * (n : ℝ)) ≤ f₂ ^ patternDisagreement s s₀ := by
          have heq : Real.exp (-(c_dec / 2) * (n : ℝ)) = f₂ ^ (2 * max N₀ 1) := by
            dsimp only [f₂]; rw [← Real.exp_nat_mul]; congr 1
            have hM0 : ((max N₀ 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp [hM0]; ring
          rw [heq]
          refine pow_le_pow_of_le_one (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr ?_) hd_le
          rw [neg_mul, neg_nonpos]; dsimp only [c_dec]; positivity
        exact hpow_r.trans (pow_le_pow_left₀ (Real.exp_nonneg _) (le_max_right f₁ f₂) _)
      have hone_C : f_c ^ patternDisagreement s s₀ ≤ C_tot * f_c ^ patternDisagreement s s₀ :=
        le_mul_of_one_le_left (pow_nonneg hf_c_nn _) (le_max_right (C_pre * Real.exp 1) 1)
      exact hdiv'.trans (hexp_dec.trans (hdis_le2.trans hone_C))
  have hsum1 := one_sub_spikeSlabProbOn_le_sum_div hn hα_pos hτ hq0 hq_lt1 X Y hs₀_real
  rw [← realisticSpikeSlabProb_def] at hsum1
  have hsum2 : ∑ s ∈ (realisticPatterns n p δ).erase s₀,
      spikeSlabPatternWeight α τ q X Y s / spikeSlabPatternWeight α τ q X Y s₀ ≤
      C_tot * ∑ s ∈ (realisticPatterns n p δ).erase s₀, f_c ^ patternDisagreement s s₀ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hw_bd
  have hsum3 := sum_pow_patternDisagreement_le (realisticPatterns n p δ) s₀ hf_c_nn hpf_half
  have hC_nn : 0 ≤ C_tot := by positivity
  calc 1 - realisticSpikeSlabProb α τ q δ X Y s₀
      ≤ ∑ s ∈ (realisticPatterns n p δ).erase s₀,
          spikeSlabPatternWeight α τ q X Y s / spikeSlabPatternWeight α τ q X Y s₀ := hsum1
    _ ≤ C_tot * ∑ s ∈ (realisticPatterns n p δ).erase s₀, f_c ^ patternDisagreement s s₀ := hsum2
    _ ≤ C_tot * (2 * ((p : ℝ) * f_c)) := mul_le_mul_of_nonneg_left hsum3 hC_nn
    _ = 2 * C_tot * ((p : ℝ) * f_c) := by ring

/-! ### 4. Main strong selection consistency theorems -/

/-- Theorem 3: Under Assumptions B1–B4, uniform curvature
non-degeneracy (`ErrorUniformNonDegenerate`), finitely supported true parameter `β₀_seq`, and
eventual realistic sparsity pattern membership (`hs₀_real`), the spike-and-slab SPH posterior
probability assigned to the true support `trueSupport (embedTrueCoeffs β₀_seq (p n))` converges
in $P_0$-probability to $1$. -/
theorem spikeSlab_strong_selection_consistency {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α : ℕ → ℝ} {δ : ℝ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))}
    {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    {q : ℕ → ℝ} {τ : ℝ} (β₀_seq : ℕ → ℝ)
    (hB1 : AssumptionB1 p α δ) (hB2 : AssumptionB2 P₀ X ε Γ κ₁ κ₂)
    (hB3 : AssumptionB3 P₀ ε) (hnd : ErrorUniformNonDegenerate P₀ ε κ₁)
    (hB4 : AssumptionB4 p α δ q τ) (N₀ : ℕ) (hsupp : ∀ j, N₀ ≤ j → β₀_seq j = 0)
    (hs₀_real : ∀ᶠ n : ℕ in atTop,
      trueSupport (embedTrueCoeffs β₀_seq (p n)) ∈ realisticPatterns n (p n) δ)
    {ε_tol : ℝ} (hε_tol : 0 < ε_tol) :
    Tendsto (fun n : ℕ ↦ P₀.real {ω |
        realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
          (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)
          (trueSupport (embedTrueCoeffs β₀_seq (p n))) ≤ 1 - ε_tol})
      atTop (𝓝 0) := by
  have hA2 : AssumptionA2 P₀ X ε Γ κ₁ κ₂ :=
    (assumptionB2_iff_assumptionA2 P₀ X ε Γ κ₁ κ₂).mp hB2
  rcases (assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2 with ⟨hκ₁, _, _, _, _, _, _, hΓ0_eig, _⟩
  rcases (assumptionB1_def p α δ).mp hB1 with ⟨hδ, hp, hα, hα_log⟩
  rcases (assumptionB4_def p α δ q τ).mp hB4 with ⟨hτ, hq_def⟩
  rcases assumptionB3_implies_assumptionA3 hκ₁ hB3 with ⟨K_ε, _, hA3⟩
  rcases assumptionB1_rates hB1 N₀ with ⟨hlog_p, hm_both_max, hm_both_p, hm_const_p⟩
  set m_both : ℕ → ℕ := fun n ↦
    Nat.floor ((n : ℝ) / (Real.log (max (n : ℝ) (p n : ℝ))) ^ (1 + δ)) + 2 * N₀
  rcases uniform_sparse_scaled_curvature_lower_bound hA2 hA3 hnd hp hm_both_max
    (a_sc := 2) (b_sc := 2) (by norm_num) (by norm_num) with ⟨c_curv, hc_pos, hCurv_lim⟩
  rcases uniform_sparse_score_bound hA2 hp (hα.eventually_gt_atTop 0) with ⟨K₁, hK₁, hScore_lim⟩
  rcases uniform_sparse_empCov_concentration hA2 hp hm_const_p with ⟨C_cov, hC_cov, hCov_lim⟩
  rcases exists_min_abs_nonzero_embedTrueCoeffs β₀_seq hsupp with ⟨S_min, hS_pos, hS_le, hβ₀_min⟩
  set B₀_norm : ℝ := ‖embedTrueCoeffs β₀_seq N₀‖
  set M_cov : ℝ := 2 * κ₁⁻¹
  set M_deg : ℝ := 1 + 2 * (N₀ : ℝ)
  set c_dec : ℝ := (c_curv / 4) * S_min ^ 2
  set C_pre : ℝ := (max (Real.sqrt ((M_cov + τ ^ 2) / (c_curv / 4))) 1) ^ N₀ + 1
  set C_tot : ℝ := max (C_pre * Real.exp 1) 1
  set f₁ : ℕ → ℝ := fun n ↦ (2 * (q n) ^ (1 / 2 : ℝ)) ^ (1 / M_deg)
  set f₂ : ℕ → ℝ := fun n ↦ Real.exp (-(c_dec / (4 * (max N₀ 1 : ℝ))) * (n : ℝ))
  set f_c : ℕ → ℝ := fun n ↦ max (f₁ n) (f₂ n)
  set BadCurv : ℕ → Set Ω := fun n ↦ {ω | ∃ s : Finset (Fin (p n)),
    s.Nonempty ∧ s.card ≤ m_both n ∧ ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, (1 + 2 * (ε n i ω) ^ 2 +
        2 * ⟪subVec s (X n i ω), u⟫ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪subVec s (X n i ω), u⟫ ^ 2 < c_curv}
  set BadScore : ℕ → Set Ω := fun n ↦ {ω | ∃ s : Finset (Fin (p n)),
    s.Nonempty ∧ ∃ u : EuclideanSpace ℝ s, ‖u‖ = 1 ∧
      K₁ * Real.sqrt ((s.card : ℝ) * Real.log (p n : ℝ) / (n : ℝ)) <
        |(1 / ((n : ℝ) * α n * Real.sqrt (1 + (α n)⁻¹ ^ 2))) *
          ∑ i : Fin n, sphLossDeriv (α n) (ε n i ω) * ⟪subVec s (X n i ω), u⟫|}
  set BadCov : ℕ → Set Ω := fun n ↦ {ω | ∃ s : Finset (Fin (p n)),
    s.Nonempty ∧ s.card ≤ max N₀ 1 ∧
      C_cov * Real.sqrt ((s.card : ℝ) * Real.log (p n : ℝ) / (n : ℝ)) <
        ‖subMatrix s (empCov (fun i ↦ X n i ω) - Γ n 0)‖}
  have hBad_lim : Tendsto (fun n : ℕ ↦
      P₀.real (BadCov n) + P₀.real (BadCurv n) + P₀.real (BadScore n)) atTop (𝓝 0) := by
    simpa only [add_zero] using (hCov_lim.add hCurv_lim).add hScore_lim
  refine squeeze_zero_norm' ?_ hBad_lim
  have hf₁_lim : Tendsto (fun n : ℕ ↦ (p n : ℝ) * f₁ n) atTop (𝓝 0) := by
    have h_inv : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (1 / M_deg) * (p n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ) ^ (1 / M_deg))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp))
    refine squeeze_zero_norm' ?_ h_inv
    filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 1,
      ((tendsto_rpow_atTop (by positivity : 0 < 2 + δ)).comp hα).eventually_ge_atTop
        (4 * M_deg)] with n hn hp1 hα4
    dsimp only [Function.comp_def] at hα4
    have hp_pos : (0 : ℝ) < p n := by exact_mod_cast hp1
    have hp_ge1 : (1 : ℝ) ≤ p n := by exact_mod_cast hp1
    have hq_nn : 0 ≤ q n := by rw [hq_def n hn]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (by positivity) _))]
    have hq_le : q n ≤ (p n : ℝ) ^ (-(4 * M_deg)) := by
      rw [hq_def n hn]; exact rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
    have hq_rpow : (q n) ^ (1 / (2 * M_deg)) ≤ (p n : ℝ) ^ (-2 : ℝ) := by
      refine (rpow_le_rpow hq_nn hq_le (by positivity)).trans_eq ?_
      rw [← Real.rpow_mul hp_pos.le]; congr 1; field_simp [show M_deg ≠ 0 by positivity]; ring
    have hf₁_eq : f₁ n = (2 : ℝ) ^ (1 / M_deg) * (q n) ^ (1 / (2 * M_deg)) := by
      dsimp only [f₁]
      rw [mul_rpow zero_le_two (rpow_nonneg hq_nn _), ← Real.rpow_mul hq_nn, div_mul_div_comm,
        one_mul]
    change (p n : ℝ) * f₁ n ≤ _
    rw [hf₁_eq, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_rpow (Nat.cast_nonneg _))
      (by positivity)).trans_eq ?_
    rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hp_pos,
      Real.rpow_neg_one, ← mul_assoc (p n : ℝ), mul_inv_cancel₀ hp_pos.ne', one_mul]
  have hf₂_lim : Tendsto (fun n : ℕ ↦ (p n : ℝ) * f₂ n) atTop (𝓝 0) := by
    set c₂ : ℝ := c_dec / (4 * (max N₀ 1 : ℝ))
    have hc₂ : 0 < c₂ := by positivity
    have h_exp : Tendsto (fun n : ℕ ↦ Real.exp (-(c₂ / 2) * (n : ℝ))) atTop (𝓝 0) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp ((Tendsto.const_mul_atTop (half_pos hc₂)
        tendsto_natCast_atTop_atTop))).congr fun _ ↦ by simp [neg_mul]
    refine squeeze_zero_norm' ?_ h_exp
    filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 1,
      hlog_p.bound (half_pos hc₂)] with n _ hp1 hbd
    have hp_pos : (0 : ℝ) < p n := by exact_mod_cast hp1
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))]
    rw [Real.norm_of_nonneg (log_nonneg (by exact_mod_cast hp1)),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbd
    calc (p n : ℝ) * f₂ n = Real.exp (Real.log (p n : ℝ) - c₂ * (n : ℝ)) := by
          dsimp only [f₂, c₂]; rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hp_pos, neg_mul]
      _ ≤ Real.exp (-(c₂ / 2) * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hf_lim : Tendsto (fun n : ℕ ↦ (p n : ℝ) * f_c n) atTop (𝓝 0) := by
    simpa only [max_self] using (hf₁_lim.max hf₂_lim).congr fun n ↦
      (mul_max_of_nonneg (f₁ n) (f₂ n) (Nat.cast_nonneg (p n))).symm
  have hcov_t : ∀ᶠ n : ℕ in atTop,
      C_cov * Real.sqrt ((max N₀ 1 : ℝ) * Real.log (p n : ℝ) / (n : ℝ)) ≤ κ₁⁻¹ := by
    have hlim : Tendsto (fun n : ℕ ↦ C_cov *
        Real.sqrt (((max N₀ 1 : ℕ) : ℝ) * Real.log (p n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        ((hm_const_p.tendsto_div_nhds_zero).sqrt.congr fun n ↦ by simp [mul_div_assoc])
    filter_upwards [hlim.eventually (ge_mem_nhds (inv_pos.mpr hκ₁))] with n h; simpa using h
  have hlin_gt_t : ∀ᶠ n : ℕ in atTop,
      2 * K₁ * Real.sqrt ((m_both n : ℝ) * Real.log (p n : ℝ) / (n : ℝ)) +
        2 * τ ^ 2 / ((n : ℝ) * α n) * B₀_norm ≤ c_curv / 8 := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * K₁ *
        Real.sqrt ((m_both n : ℝ) * Real.log (p n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul (hm_both_p.tendsto_div_nhds_zero).sqrt
    have h2 : Tendsto (fun n : ℕ ↦ 2 * τ ^ 2 / ((n : ℝ) * α n) * B₀_norm) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * α n) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hα
      simpa [mul_zero, zero_mul] using (tendsto_const_nhds.div_atTop ht).mul_const B₀_norm
    have h12 : Tendsto (fun n : ℕ ↦
        2 * K₁ * Real.sqrt ((m_both n : ℝ) * Real.log (p n : ℝ) / (n : ℝ)) +
          2 * τ ^ 2 / ((n : ℝ) * α n) * B₀_norm) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    exact h12.eventually (ge_mem_nhds (by positivity : 0 < c_curv / 8))
  have hlin_le_t : ∀ᶠ n : ℕ in atTop,
      α n * (2 * K₁ * Real.sqrt (((2 * N₀ : ℕ) : ℝ) * Real.log (p n : ℝ) / (n : ℝ)) +
        2 * τ ^ 2 / ((n : ℝ) * α n) * B₀_norm) ≤ c_curv / 4 * S_min := by
    have hα_o : (fun n : ℕ ↦ ((2 * N₀ : ℕ) : ℝ) * (α n) ^ 2 * Real.log (p n : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (n : ℝ)) := by
      have hsq :
          (fun n : ℕ ↦ (α n) ^ 2 * Real.log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
        rw [Asymptotics.isLittleO_iff]; intro c hc
        filter_upwards [hp.eventually_ge_atTop 1, hα.eventually_ge_atTop 1, hα_log.bound hc] with
          n hp1 hα1 hbd
        have hle : (α n) ^ 2 ≤ (α n) ^ (2 + δ) := by
          rw [Real.rpow_add (lt_of_lt_of_le one_pos hα1), Real.rpow_two]
          exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hα1 hδ.le)
        have hln : 0 ≤ Real.log (p n : ℝ) := log_nonneg (by exact_mod_cast hp1)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hln)]
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hln)] at hbd
        exact (mul_le_mul_of_nonneg_right hle hln).trans hbd
      exact (hsq.const_mul_left ((2 * N₀ : ℕ) : ℝ)).congr'
        (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
    have h1 : Tendsto (fun n : ℕ ↦ 2 * K₁ *
        Real.sqrt (((2 * N₀ : ℕ) : ℝ) * (α n) ^ 2 * Real.log (p n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul (hα_o.tendsto_div_nhds_zero).sqrt
    have h2 : Tendsto (fun n : ℕ ↦ 2 * τ ^ 2 * B₀_norm / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h12 : Tendsto (fun n : ℕ ↦ 2 * K₁ *
        Real.sqrt (((2 * N₀ : ℕ) : ℝ) * (α n) ^ 2 * Real.log (p n : ℝ) / (n : ℝ)) +
        2 * τ ^ 2 * B₀_norm / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    filter_upwards [eventually_ge_atTop 1, hα.eventually_gt_atTop 0,
      h12.eventually (ge_mem_nhds (by positivity : 0 < c_curv / 4 * S_min))] with
      n hn hαn hbd
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have heq1 : α n * (2 * K₁ * Real.sqrt (((2 * N₀ : ℕ) : ℝ) * Real.log (p n : ℝ) / (n : ℝ))) =
        2 * K₁ * Real.sqrt (((2 * N₀ : ℕ) : ℝ) * (α n) ^ 2 * Real.log (p n : ℝ) / (n : ℝ)) := by
      rw [show ((2 * N₀ : ℕ) : ℝ) * (α n) ^ 2 * Real.log (p n : ℝ) / (n : ℝ) =
        (α n) ^ 2 * (((2 * N₀ : ℕ) : ℝ) * Real.log (p n : ℝ) / (n : ℝ)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hαn.le]; ring
    have heq2 : α n * (2 * τ ^ 2 / ((n : ℝ) * α n) * B₀_norm) =
        2 * τ ^ 2 * B₀_norm / (n : ℝ) := by
      field_simp [hn_pos.ne', hαn.ne']
    rw [mul_add, heq1, heq2]; exact hbd
  have hτ_n_t : ∀ᶠ n : ℕ in atTop, τ / Real.sqrt ((c_curv / 4) * (n : ℝ)) ≤ Real.sqrt 2 :=
    (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))).eventually
      (ge_mem_nhds (Real.sqrt_pos.mpr zero_lt_two))
  have hpoly_exp {c_e : ℝ} (hc_e : 0 < c_e) :
      ∀ᶠ n : ℕ in atTop,
        (max (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) 1) ^ N₀ *
          Real.exp (-c_e * (n : ℝ)) ≤ 1 := by
    set C₁ : ℝ := max (Real.sqrt 2 * Real.sqrt (M_cov + τ ^ 2) / τ) 1
    have hlim : Tendsto (fun n : ℕ ↦ C₁ ^ N₀ * ((n : ℝ) ^ ((N₀ : ℝ) / 2) *
        Real.exp (-c_e * (n : ℝ)))) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((N₀ : ℝ) / 2) c_e hc_e).comp
          tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (ge_mem_nhds one_pos)] with n hn hbd
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn_sq : 1 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hbase : max (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) 1 ≤
        C₁ * (n : ℝ) ^ (1 / 2 : ℝ) := by
      refine max_le ?_ (one_le_mul_of_one_le_of_one_le (le_max_right _ 1) hn_sq)
      have hsq : Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) ≤
          Real.sqrt (M_cov + τ ^ 2) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity : 0 ≤ M_cov + τ ^ 2), mul_comm]
        exact Real.sqrt_le_sqrt (by nlinarith [show 0 ≤ τ ^ 2 by positivity])
      calc Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ
          ≤ (Real.sqrt 2 * Real.sqrt (M_cov + τ ^ 2) / τ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            have := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg 2)) hτ.le
            exact this.trans_eq (by ring)
        _ ≤ C₁ * (n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ 1) (by positivity)
    have hpow : (max (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) 1) ^ N₀ ≤
        C₁ ^ N₀ * (n : ℝ) ^ ((N₀ : ℝ) / 2) := by
      refine (pow_le_pow_left₀ (by positivity) hbase N₀).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by positivity)]
      congr 2; ring
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans
      (by simpa [mul_assoc] using hbd)
  have hexp_n_t : ∀ᶠ n : ℕ in atTop,
      (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) ^
        (trueSupport (embedTrueCoeffs β₀_seq (p n))).card *
        Real.exp (-(c_curv / 16) * (n : ℝ) * (α n) ^ 2) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1, hα.eventually_ge_atTop 1,
      hpoly_exp (by positivity : 0 < c_curv / 16)] with n _ hα1 hbd
    have hbase : (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) ^
        (trueSupport (embedTrueCoeffs β₀_seq (p n))).card ≤
        (max (Real.sqrt 2 * Real.sqrt ((n : ℝ) * M_cov + τ ^ 2) / τ) 1) ^ N₀ :=
      (pow_le_pow_left₀ (by positivity) (le_max_left _ 1) _).trans
        (pow_le_pow_right₀ (le_max_right _ 1)
          (card_trueSupport_embedTrueCoeffs_le β₀_seq hsupp _))
    have hexp_le : Real.exp (-(c_curv / 16) * (n : ℝ) * (α n) ^ 2) ≤
        Real.exp (-(c_curv / 16) * (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hα_sq : 1 ≤ (α n) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ c_curv / 16 by positivity) (Nat.cast_nonneg (α := ℝ) n)]
    exact (mul_le_mul hbase hexp_le (Real.exp_nonneg _) (by positivity)).trans hbd
  have hpen_t : ∀ᶠ n : ℕ in atTop, 8 * τ ^ 4 * B₀_norm ^ 2 / (c_curv * (n : ℝ)) ≤ 1 :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc_pos)).eventually (ge_mem_nhds one_pos)
  have hα_score_t : ∀ᶠ n : ℕ in atTop, (8 * K₁ ^ 2 / c_curv) * M_deg * 2 ≤ (α n) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp hα).eventually_ge_atTop _
  have hq_half_t : ∀ᶠ n : ℕ in atTop, 2 * (q n) ^ (1 / 2 : ℝ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 2,
      ((tendsto_rpow_atTop (by positivity : 0 < 2 + δ)).comp hα).eventually_ge_atTop 2] with
      n hn hp2 hα2
    dsimp only [Function.comp_def] at hα2
    have hp_ge2 : (2 : ℝ) ≤ p n := by exact_mod_cast hp2
    have hp_pos : (0 : ℝ) < p n := by linarith
    have hq_le : q n ≤ (p n : ℝ) ^ (-2 : ℝ) := by
      rw [hq_def n hn]; exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hq_r : (q n) ^ (1 / 2 : ℝ) ≤ (p n : ℝ)⁻¹ := by
      refine (rpow_le_rpow (by rw [hq_def n hn]; positivity) hq_le (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hp_pos.le, show (-2 : ℝ) * (1 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    have hp_inv : (p n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]; exact one_div_le_one_div_of_le zero_lt_two hp_ge2
    linarith
  have hq_dec_t : ∀ᶠ n : ℕ in atTop,
      (q n)⁻¹ ^ N₀ * Real.exp (-(c_dec / 4) * (n : ℝ)) ≤ 1 := by
    rcases eq_or_ne N₀ 0 with rfl | hN0
    · filter_upwards with n; simp only [pow_zero, one_mul, Real.exp_le_one_iff]
      nlinarith [show 0 ≤ c_dec / 4 by positivity, Nat.cast_nonneg (α := ℝ) n]
    · have hN_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 1, hα.eventually_ge_atTop 0,
        hα_log.bound (div_pos (by positivity : 0 < c_dec / 4) hN_pos)] with n hn hp1 hα0 hbd
      have hp_pos : (0 : ℝ) < p n := by exact_mod_cast hp1
      have hlog_nn : 0 ≤ Real.log (p n : ℝ) := log_nonneg (by exact_mod_cast hp1)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hα0 _) hlog_nn),
        Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbd
      have hq_inv : (q n)⁻¹ ^ N₀ =
          Real.exp ((N₀ : ℝ) * ((α n) ^ (2 + δ) * Real.log (p n : ℝ))) := by
        rw [hq_def n hn, ← Real.rpow_neg hp_pos.le, neg_neg, Real.rpow_def_of_pos hp_pos,
          ← Real.exp_nat_mul]; congr 1; ring
      rw [hq_inv, ← Real.exp_add, Real.exp_le_one_iff]
      have hmul := mul_le_mul_of_nonneg_left hbd hN_pos.le
      rw [show (N₀ : ℝ) * (c_dec / 4 / (N₀ : ℝ) * (n : ℝ)) = (c_dec / 4) * (n : ℝ) by
        field_simp [hN_pos.ne']] at hmul
      linarith
  have hq12_t : ∀ᶠ n : ℕ in atTop, 0 < q n ∧ q n ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 2,
      ((tendsto_rpow_atTop (by positivity : 0 < 2 + δ)).comp hα).eventually_ge_atTop 1] with
      n hn hp2 hα1
    dsimp only [Function.comp_def] at hα1
    have hp_ge2 : (2 : ℝ) ≤ p n := by exact_mod_cast hp2
    refine ⟨by rw [hq_def n hn]; positivity, ?_⟩
    have hq_le : q n ≤ (p n : ℝ) ^ (-1 : ℝ) := by
      rw [hq_def n hn]; exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    refine hq_le.trans ?_
    rw [Real.rpow_neg_one, ← one_div]; exact one_div_le_one_div_of_le zero_lt_two hp_ge2
  filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 2,
    hα.eventually_ge_atTop (Real.sqrt 2), hs₀_real, hcov_t, hlin_gt_t, hlin_le_t, hτ_n_t,
    hexp_n_t, hpen_t, hα_score_t, hq_half_t, hpoly_exp (by positivity : 0 < c_dec / 4),
    hq_dec_t, hq12_t,
    hf_lim.eventually (gt_mem_nhds (by positivity : 0 < min (ε_tol / (2 * C_tot)) (1 / 2)))] with
    n hn hp2 hα2 hs₀_r hcov_n hlin_gt_n hlin_le_n hτ_n h_exp_n hpen_n hα_sc hq_h hcov_dec hq_dec
    hq12 hf_small
  rw [Real.norm_of_nonneg measureReal_nonneg]
  set β₀ := embedTrueCoeffs β₀_seq (p n)
  set s₀ := trueSupport β₀
  have hsub : {ω | realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
        (fun i ↦ linearModelResponse (X n) β₀ (ε n) i ω) s₀ ≤ 1 - ε_tol} ⊆
      BadCov n ∪ BadCurv n ∪ BadScore n := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hCov, hCurv⟩, hScore⟩
    simp only [BadCov, mem_ofPred_eq, not_exists, not_and, not_lt] at hCov
    simp only [BadCurv, mem_ofPred_eq, not_exists, not_and, not_lt] at hCurv
    simp only [BadScore, mem_ofPred_eq, not_exists, not_and, not_lt] at hScore
    have hquad_ω := subVec_mean_inner_sq_le_of_empCov_sub hn (fun i ↦ X n i ω)
      (fun u hu ↦ (hΓ0_eig n hn u hu).2) s₀ fun hs₀_ne ↦ by
        have hsc : s₀.card ≤ max N₀ 1 :=
          (card_trueSupport_embedTrueCoeffs_le β₀_seq hsupp (p n)).trans (le_max_left _ _)
        have hsc_le : C_cov * Real.sqrt ((s₀.card : ℝ) * Real.log (p n : ℝ) / (n : ℝ)) ≤
            C_cov * Real.sqrt ((max N₀ 1 : ℝ) * Real.log (p n : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hsc)
              (log_nonneg (by exact_mod_cast (by omega : 1 ≤ p n)))) (by positivity))) hC_cov.le
        exact (hCov s₀ hs₀_ne hsc).trans (hsc_le.trans hcov_n)
    have hm_real : ∀ s ∈ realisticPatterns n (p n) δ, s.card + s₀.card ≤ m_both n := by
      intro s hs
      have hfl : s.card ≤ Nat.floor ((n : ℝ) / (Real.log (max (n : ℝ) (p n : ℝ))) ^ (1 + δ)) :=
        Nat.le_floor (mem_realisticPatterns_iff.mp hs)
      have hc : s₀.card ≤ N₀ := card_trueSupport_embedTrueCoeffs_le β₀_seq hsupp (p n)
      dsimp only [m_both]; omega
    have h2N : 2 * s₀.card ≤ m_both n := by
      have hc : s₀.card ≤ N₀ := card_trueSupport_embedTrueCoeffs_le β₀_seq hsupp (p n)
      dsimp only [m_both]; omega
    have h1_sub := spikeSlab_one_sub_prob_le_of_good (κ₁ := κ₁) (K₁ := K₁) (c_curv := c_curv)
      (S_min := S_min) (B₀_norm := B₀_norm) (N₀ := N₀) (m_both := m_both n)
      hn hα2 hτ hq12.1 hq12.2 hκ₁ hK₁ hc_pos hS_pos hS_le (fun i ↦ X n i ω) β₀ (fun i ↦ ε n i ω)
      (norm_embedTrueCoeffs_le β₀_seq hsupp (p n))
      (card_trueSupport_embedTrueCoeffs_le β₀_seq hsupp _)
      (hβ₀_min (p n)) hs₀_r hm_real h2N hquad_ω hCurv hScore hp2 (hq_def n hn)
      hlin_gt_n hlin_le_n hτ_n h_exp_n hpen_n hα_sc hq_h hcov_dec hq_dec
      (hf_small.le.trans (min_le_right _ _))
    have hlt_eps : 2 * C_tot * ((p n : ℝ) * f_c n) < ε_tol := by
      have h1 : (p n : ℝ) * f_c n < ε_tol / (2 * C_tot) :=
        lt_of_lt_of_le hf_small (min_le_left _ _)
      exact (lt_div_iff₀' (by positivity : 0 < 2 * C_tot)).mp h1
    change 1 - realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
      (fun i ↦ ⟪X n i ω, β₀⟫ + ε n i ω) s₀ ≤ 2 * C_tot * ((p n : ℝ) * f_c n) at h1_sub
    simp only [linearModelResponse_def] at hω
    have : 1 - ε_tol < realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
        (fun i ↦ ⟪X n i ω, β₀⟫ + ε n i ω) s₀ := by linarith
    exact absurd (mem_ofPred.mp hω) (not_le.mpr this)
  exact (measureReal_mono_fin hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))

/-- Complementary convergence-in-probability form for Theorem 3:
$P_0(\Pi_{\mathrm{SS}}(s_0 \mid Y) > 1 - \varepsilon_{\mathrm{tol}}) \to 1$. -/
theorem spikeSlab_strong_selection_consistency_tendsto_one {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α : ℕ → ℝ} {δ : ℝ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))}
    {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    {q : ℕ → ℝ} {τ : ℝ} (β₀_seq : ℕ → ℝ)
    (hB1 : AssumptionB1 p α δ) (hB2 : AssumptionB2 P₀ X ε Γ κ₁ κ₂)
    (hB3 : AssumptionB3 P₀ ε) (hnd : ErrorUniformNonDegenerate P₀ ε κ₁)
    (hB4 : AssumptionB4 p α δ q τ) (N₀ : ℕ) (hsupp : ∀ j, N₀ ≤ j → β₀_seq j = 0)
    (hs₀_real : ∀ᶠ n : ℕ in atTop,
      trueSupport (embedTrueCoeffs β₀_seq (p n)) ∈ realisticPatterns n (p n) δ)
    {ε_tol : ℝ} (hε_tol : 0 < ε_tol) :
    Tendsto (fun n : ℕ ↦ P₀.real {ω | 1 - ε_tol <
        realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
          (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)
          (trueSupport (embedTrueCoeffs β₀_seq (p n)))})
      atTop (𝓝 1) := by
  have hA2 := (assumptionB2_iff_assumptionA2 P₀ X ε Γ κ₁ κ₂).mp hB2
  rcases (assumptionA2_def P₀ X ε Γ κ₁ κ₂).mp hA2 with ⟨_, _, hX_m, hε_m, _⟩
  have hlim0 := spikeSlab_strong_selection_consistency β₀_seq hB1 hB2 hB3 hnd hB4 N₀ hsupp
    hs₀_real hε_tol
  have hsub : Tendsto (fun n : ℕ ↦ 1 - P₀.real {ω |
      realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
        (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)
        (trueSupport (embedTrueCoeffs β₀_seq (p n))) ≤ 1 - ε_tol}) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim0
  refine hsub.congr' ?_
  filter_upwards with n
  have hm : MeasurableSet {ω | realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
      (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)
      (trueSupport (embedTrueCoeffs β₀_seq (p n))) ≤ 1 - ε_tol} :=
    measurableSet_le (measurable_realisticSpikeSlabProb _ _ _ _ _ (hX_m n) (hε_m n) _)
      measurable_const
  have hcomp : {ω | 1 - ε_tol < realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
      (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)
      (trueSupport (embedTrueCoeffs β₀_seq (p n)))} =
      {ω | realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
        (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)
        (trueSupport (embedTrueCoeffs β₀_seq (p n))) ≤ 1 - ε_tol}ᶜ := by
    ext ω; simp [not_le]
  rw [hcomp, measureReal_compl hm, probReal_univ]

/-- Posterior-measure form of Theorem 3:
$P_0(|\Pi_{\mathrm{SS}}(\{s_0\} \mid Y) - 1| > \varepsilon_{\mathrm{tol}}) \to 0$. -/
theorem spikeSlab_strong_selection_consistency_posterior {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α : ℕ → ℝ} {δ : ℝ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))}
    {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    {q : ℕ → ℝ} {τ : ℝ} (β₀_seq : ℕ → ℝ)
    (hB1 : AssumptionB1 p α δ) (hB2 : AssumptionB2 P₀ X ε Γ κ₁ κ₂)
    (hB3 : AssumptionB3 P₀ ε) (hnd : ErrorUniformNonDegenerate P₀ ε κ₁)
    (hB4 : AssumptionB4 p α δ q τ) (N₀ : ℕ) (hsupp : ∀ j, N₀ ≤ j → β₀_seq j = 0)
    (hs₀_real : ∀ᶠ n : ℕ in atTop,
      trueSupport (embedTrueCoeffs β₀_seq (p n)) ∈ realisticPatterns n (p n) δ)
    {ε_tol : ℝ} (hε_tol : 0 < ε_tol) :
    Tendsto (fun n : ℕ ↦ P₀.real {ω | ε_tol <
        |(realisticSpikeSlabPosterior (α n) τ (q n) δ (fun i ↦ X n i ω)
          (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)).real
          {trueSupport (embedTrueCoeffs β₀_seq (p n))} - 1|})
      atTop (𝓝 0) := by
  rcases (assumptionB1_def p α δ).mp hB1 with ⟨hδ, hp, hα, _⟩
  rcases (assumptionB4_def p α δ q τ).mp hB4 with ⟨hτ, hq_def⟩
  have hlim := spikeSlab_strong_selection_consistency β₀_seq hB1 hB2 hB3 hnd hB4 N₀ hsupp
    hs₀_real hε_tol
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1, hp.eventually_ge_atTop 2,
    hα.eventually_gt_atTop 0] with n hn hp2 hαn
  have hp_ge2 : (2 : ℝ) ≤ p n := by exact_mod_cast hp2
  have hq0 : 0 < q n := by rw [hq_def n hn]; positivity
  have hq1 : q n < 1 := by
    rw [hq_def n hn]
    exact rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr (rpow_pos_of_pos hαn _))
  rw [Real.norm_of_nonneg measureReal_nonneg]
  refine measureReal_mono_fin fun ω hω ↦ ?_
  have heq : (realisticSpikeSlabPosterior (α n) τ (q n) δ (fun i ↦ X n i ω)
      (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)).real
      {trueSupport (embedTrueCoeffs β₀_seq (p n))} =
      realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
        (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)
        (trueSupport (embedTrueCoeffs β₀_seq (p n))) := by
    rw [realisticSpikeSlabPosterior_def, realisticSpikeSlabProb_def]
    exact spikeSlabPosteriorOn_real_singleton (realisticPatterns n (p n) δ)
      hn hαn hτ hq0 hq1 _ _ _
  have hle1 : realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
      (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)
      (trueSupport (embedTrueCoeffs β₀_seq (p n))) ≤ 1 := by
    rw [realisticSpikeSlabProb_def]
    exact spikeSlabProbOn_le_one (realisticPatterns n (p n) δ) hn hαn hτ hq0 hq1 _ _ _
  change ε_tol < |(realisticSpikeSlabPosterior (α n) τ (q n) δ (fun i ↦ X n i ω)
    (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)).real
    {trueSupport (embedTrueCoeffs β₀_seq (p n))} - 1| at hω
  rw [heq, abs_of_nonpos (sub_nonpos.mpr hle1)] at hω
  change _ ≤ _; linarith

/-- Theorem 3 under $(\log p_n)^{1 + \delta} = o(n)$,
discharging `hs₀_real` automatically via `eventually_mem_realisticPatterns_of_isLittleO`. -/
theorem spikeSlab_strong_selection_consistency_of_isLittleO {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α : ℕ → ℝ} {δ : ℝ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))}
    {ε : ∀ n : ℕ, Fin n → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    {q : ℕ → ℝ} {τ : ℝ} (β₀_seq : ℕ → ℝ)
    (hB1 : AssumptionB1 p α δ) (hB2 : AssumptionB2 P₀ X ε Γ κ₁ κ₂)
    (hB3 : AssumptionB3 P₀ ε) (hnd : ErrorUniformNonDegenerate P₀ ε κ₁)
    (hB4 : AssumptionB4 p α δ q τ) (N₀ : ℕ) (hsupp : ∀ j, N₀ ≤ j → β₀_seq j = 0)
    (hlog : (fun n : ℕ ↦ (Real.log (p n : ℝ)) ^ (1 + δ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)))
    {ε_tol : ℝ} (hε_tol : 0 < ε_tol) :
    Tendsto (fun n : ℕ ↦ P₀.real {ω |
        realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
          (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)
          (trueSupport (embedTrueCoeffs β₀_seq (p n))) ≤ 1 - ε_tol})
      atTop (𝓝 0) :=
  spikeSlab_strong_selection_consistency β₀_seq hB1 hB2 hB3 hnd hB4 N₀ hsupp
    (eventually_mem_realisticPatterns_of_isLittleO N₀ hsupp hlog) hε_tol

/-- Theorem 3 for prefix projections `prefixProcess ε₀` of a
single stationary error sequence, discharging `ErrorUniformNonDegenerate` automatically via
`errorUniformNonDegenerate_of_prefixProcess`. -/
theorem spikeSlab_strong_selection_consistency_prefixProcess {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {p : ℕ → ℕ} {α : ℕ → ℝ} {δ : ℝ}
    {X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n))} {ε₀ : ℕ → Ω → ℝ}
    {Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ} {κ₁ κ₂ : ℝ}
    {q : ℕ → ℝ} {τ : ℝ} (β₀_seq : ℕ → ℝ)
    (hB1 : AssumptionB1 p α δ) (hB2 : AssumptionB2 P₀ X (prefixProcess ε₀) Γ κ₁ κ₂)
    (hB3 : AssumptionB3 P₀ (prefixProcess ε₀)) (hB4 : AssumptionB4 p α δ q τ)
    (N₀ : ℕ) (hsupp : ∀ j, N₀ ≤ j → β₀_seq j = 0)
    (hs₀_real : ∀ᶠ n : ℕ in atTop,
      trueSupport (embedTrueCoeffs β₀_seq (p n)) ∈ realisticPatterns n (p n) δ)
    {ε_tol : ℝ} (hε_tol : 0 < ε_tol) :
    Tendsto (fun n : ℕ ↦ P₀.real {ω |
        realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
          (fun i ↦
            linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (prefixProcess ε₀ n) i ω)
          (trueSupport (embedTrueCoeffs β₀_seq (p n))) ≤ 1 - ε_tol})
      atTop (𝓝 0) := by
  have hA2 := (assumptionB2_iff_assumptionA2 P₀ X (prefixProcess ε₀) Γ κ₁ κ₂).mp hB2
  rcases (assumptionA2_def P₀ X (prefixProcess ε₀) Γ κ₁ κ₂).mp hA2 with ⟨hκ₁, _, _, hε_m, _⟩
  have hε0_m : Measurable (ε₀ 0) := by
    rw [show ε₀ 0 = prefixProcess ε₀ 1 ⟨0, Nat.one_pos⟩ from
      (funext (prefixProcess_apply ε₀ 1 ⟨0, Nat.one_pos⟩)).symm]
    exact hε_m 1 ⟨0, Nat.one_pos⟩
  exact spikeSlab_strong_selection_consistency β₀_seq hB1 hB2 hB3
    (errorUniformNonDegenerate_of_prefixProcess hκ₁ hε0_m)
    hB4 N₀ hsupp hs₀_real hε_tol

end Papers.arxiv_2412_05673
