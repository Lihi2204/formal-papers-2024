module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Fasoulakis, Konstantinos Varsos,
   Apostolos Traganitis, "Revisit the Arimoto-Blahut algorithm: New Analysis with
   Approximation", arXiv:2407.06013 (v1), https://arxiv.org/abs/2407.06013v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06013.Defs

/-!
# Approximation Analysis of the Arimoto–Blahut Algorithm

Formalization of Section 3 of `arXiv:2407.06013v1`
(*Revisit the Arimoto-Blahut algorithm: New Analysis with Approximation*):

- Continuity of `abError W` at every capacity-achieving input distribution
  `p_star ∈ optimalInputSet W` (`abError_le_of_pmfL1Dist_le`), established via an extended
  coordinate functional `abErrorExt W` omitting zero channel entries.
- Existence of nonempty $\ell_1$-interior neighborhoods of `ε`-optimal distributions around any
  optimal input distribution (`lemma1_approx_interior_ball`).
- Consecutive Kullback–Leibler telescoping identity along Arimoto–Blahut iterates
  (`discreteKLDiv_seq_sub_eq_sum_log_ratio`, `lemma2_kl_diff_general`, `lemma2_kl_diff_uniform`),
  with full-support invariance and alternating-capacity identification along the sequence.
- Strict KL descent by at least `ε` outside the `ε`-optimal set (`abError_le_discreteKLDiv_sub`,
  `thm4_strict_kl_drop`, `thm4_strict_kl_drop_uniform`) and the `O(log |X| / ε)` prefix
  iteration bound (`thm4_prefix_iteration_bound`).
- Channel-independent inverse-exponential pre-approximation convergence rate `O(log |X| / c^t)`
  with `c = log |X| / (log |X| - ε) > 1` (`thm5_subsingleton_zero`,
  `thm5_approx_inverse_exponential_rate`), including the logarithmic `O(log_c (log |X| / ε))`
  hitting-time guarantee.

## Source correspondence

In `main.tex` (`main.tex:187-356`):
- `abError_le_of_pmfL1Dist_le`, `lemma1_approx_interior_ball`: Lemma 1 (`main.tex:191-197`).
- `discreteKLDiv_seq_sub_eq_sum_log_ratio`, `arimotoBlahutSeq_uniform_mem_interiorSimplex`,
  `arimotoBlahutIterCap_arimotoBlahutSeq_eq_auxCap`, `lemma2_kl_diff_general`,
  `lemma2_kl_diff_uniform`: Lemma 2 (`\label{lemma:Difference of KL- f}`, `main.tex:211-274`).
- `abError_le_discreteKLDiv_sub`, `thm4_strict_kl_drop`, `thm4_strict_kl_drop_uniform`,
  `thm4_prefix_iteration_bound`: Theorem 4 (`\label{Difference of KL}`, `main.tex:276-308`).
- `thm5_subsingleton_zero`, `thm5_approx_inverse_exponential_rate`: Theorem 5
  (`\label{thm:rate of convergence}`, `main.tex:311-349`).

## Formalization notes

None in this module (see `Papers/arxiv_2407_06013/README.md`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_06013

/-! ### Continuity of `abError` at optimal input distributions and interior $\varepsilon$-balls -/

section ContinuityAndLemma1

variable {X Y : Type*}

private lemma mix_toReal_apply {α : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α)
    (x : α) :
    (p.mix hab q x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal := by
  rw [PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- Real-coordinate extension of `abError W` to `X → ℝ` that explicitly sets zero channel
entries `W x y = 0` to `0`, avoiding singularities on unreachable output symbols. -/
private def abErrorExt [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) (v : X → ℝ) : ℝ :=
  Real.log 2 * infoCapacity W -
    Real.log (∑ x : X, v x * Real.exp (∑ y : Y,
      if W x y = 0 then 0 else
        (W x y).toReal * Real.log ((W x y).toReal / ∑ x' : X, v x' * (W x' y).toReal)))

private lemma abErrorExt_eq_abError [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (p : PMF X) : abErrorExt W (fun x ↦ (p x).toReal) = abError W p := by
  classical
  rw [abError_def, arimotoBlahutGap_def, arimotoBlahutAuxCap_def]
  dsimp only [abErrorExt]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [arimotoBlahutWeight_def]
  congr 2
  rw [discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hW : W x y = 0
  · simp [hW]
  · simp only [hW, ↓reduceIte, toReal_channelOutputPMF_apply]

private lemma continuousAt_sum_univ {α ι : Type*} [Fintype ι] [TopologicalSpace α]
    {f : ι → α → ℝ} {a : α} (hf : ∀ i : ι, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i : ι, f i x) a := by
  classical
  have h : ∀ s : Finset ι, ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuousAt_const]
    | insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      exact (hf i).add ih
  exact h Finset.univ

private lemma continuousAt_abErrorExt [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) :
    ContinuousAt (abErrorExt W) (fun x ↦ (p_star x).toReal) := by
  classical
  set v_star : X → ℝ := fun x ↦ (p_star x).toReal
  have hterm : ∀ x : X, ∀ y : Y,
      ContinuousAt (fun v : X → ℝ ↦
        if W x y = 0 then (0 : ℝ) else
          (W x y).toReal * Real.log ((W x y).toReal / ∑ x' : X, v x' * (W x' y).toReal))
        v_star := fun x y ↦ by
    by_cases hW : W x y = 0
    · simp only [hW, ↓reduceIte]
      exact continuousAt_const
    · simp only [hW, ↓reduceIte]
      let denom : (X → ℝ) → ℝ := fun v ↦ ∑ x' : X, v x' * (W x' y).toReal
      have hdenom_cont : Continuous denom := by
        dsimp only [denom]
        fun_prop
      have hdenom_pos : 0 < denom v_star := by
        dsimp only [denom, v_star]
        rw [← toReal_channelOutputPMF_apply]
        exact toReal_channelOutputPMF_pos_of_mem_optimalInputSet hp_opt hW
      have hw_pos : 0 < (W x y).toReal := ENNReal.toReal_pos hW ((W x).apply_ne_top y)
      have hdiv_ne : (W x y).toReal / denom v_star ≠ 0 := (div_pos hw_pos hdenom_pos).ne'
      exact continuousAt_const.mul
        ((continuousAt_const.div hdenom_cont.continuousAt hdenom_pos.ne').log hdiv_ne)
  have hkl_cont : ∀ x : X,
      ContinuousAt (fun v : X → ℝ ↦ ∑ y : Y,
        if W x y = 0 then (0 : ℝ) else
          (W x y).toReal * Real.log ((W x y).toReal / ∑ x' : X, v x' * (W x' y).toReal))
        v_star := fun x ↦
    continuousAt_sum_univ fun y ↦ hterm x y
  let Z_ext : (X → ℝ) → ℝ := fun v ↦
    ∑ x : X, v x * Real.exp (∑ y : Y,
      if W x y = 0 then (0 : ℝ) else
        (W x y).toReal * Real.log ((W x y).toReal / ∑ x' : X, v x' * (W x' y).toReal))
  have hZ_cont : ContinuousAt Z_ext v_star :=
    continuousAt_sum_univ fun x ↦
      (continuous_apply x).continuousAt.mul (Real.continuous_exp.continuousAt.comp (hkl_cont x))
  have hZ_eq : Z_ext v_star = ∑ x : X, arimotoBlahutWeight W p_star x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [arimotoBlahutWeight_def]
    congr 2
    rw [discreteKLDiv_eq_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hW : W x y = 0
    · simp [hW]
    · simp only [hW, ↓reduceIte, v_star, toReal_channelOutputPMF_apply]
  have hZ_ne : Z_ext v_star ≠ 0 :=
    hZ_eq ▸ (sum_arimotoBlahutWeight_pos W p_star).ne'
  exact continuousAt_const.sub (hZ_cont.log hZ_ne)

/-- Continuity of `abError W` in $\ell_1$-distance at any capacity-achieving input distribution
`p_star ∈ optimalInputSet W`: for every `ε > 0`, there exists `δ > 0` such that
`pmfL1Dist p_star p ≤ δ` implies `abError W p ≤ ε`. -/
theorem abError_le_of_pmfL1Dist_le [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : PMF X, pmfL1Dist p_star p ≤ δ → abError W p ≤ ε := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.1 (continuousAt_abErrorExt hp_opt) ε hε
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun p hp ↦ ?_⟩
  have hdist : dist (fun x ↦ (p x).toReal) (fun x ↦ (p_star x).toReal) < δ₀ := by
    rw [dist_pi_lt_iff hδ₀_pos]
    intro x
    have hcoord : dist (p x).toReal (p_star x).toReal ≤ pmfL1Dist p_star p := by
      rw [Real.dist_eq, abs_sub_comm, pmfL1Dist_def]
      exact Finset.single_le_sum (f := fun x' : X ↦ |(p_star x').toReal - (p x').toReal|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
    linarith
  have hlt : dist (abErrorExt W (fun x ↦ (p x).toReal))
      (abErrorExt W (fun x ↦ (p_star x).toReal)) < ε := hδ₀ hdist
  rw [abErrorExt_eq_abError, abErrorExt_eq_abError,
    abError_eq_zero_of_mem_optimalInputSet hp_opt, Real.dist_eq, sub_zero,
    abs_of_nonneg (abError_nonneg W p)] at hlt
  exact hlt.le

/-- Around any capacity-achieving input distribution `p_star ∈ optimalInputSet W` and for any
`ε > 0`, there exist `δ > 0` and a nonempty subset `S` of full-support distributions contained in
`simplexBall p_star δ` such that every `p ∈ S` is `ε`-optimal (`IsApproxOptimal W ε p`). -/
theorem lemma1_approx_interior_ball [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ S : Set (PMF X),
      S.Nonempty ∧ S ⊆ interiorSimplex X ∧ S ⊆ simplexBall p_star δ ∧
        ∀ p ∈ S, IsApproxOptimal W ε p := by
  obtain ⟨δ, hδ_pos, hδ⟩ := abError_le_of_pmfL1Dist_le hp_opt hε
  refine ⟨δ, hδ_pos, interiorSimplex X ∩ simplexBall p_star δ, ?_,
    Set.inter_subset_left, Set.inter_subset_right, fun p hp ↦ ?_⟩
  · obtain ⟨x₀, _⟩ := p_star.support_nonempty
    have : Nonempty X := ⟨x₀⟩
    set b_r : ℝ := min (1 / 2 : ℝ) (δ / 4)
    have hb_pos : 0 < b_r := lt_min (by norm_num) (by linarith)
    have hb_lt : b_r < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set b : ℝ≥0 := ⟨b_r, hb_pos.le⟩
    set a : ℝ≥0 := 1 - b
    have hab : a + b = 1 := tsub_add_cancel_of_le hb_lt.le
    let q : PMF X := p_star.mix hab (PMF.uniformFintype X)
    refine ⟨q, ?_, ?_⟩
    · rw [mem_interiorSimplex_iff_pos]
      intro x
      change 0 < (p_star.mix hab (PMF.uniformFintype X) x).toReal
      rw [mix_toReal_apply hab]
      have h1 : 0 ≤ (a : ℝ) * (p_star x).toReal := mul_nonneg a.coe_nonneg ENNReal.toReal_nonneg
      have h2 : 0 < (b : ℝ) * (PMF.uniformFintype X x).toReal := by
        refine mul_pos hb_pos ?_
        simp [PMF.uniformFintype_apply, Fintype.card_pos]
      linarith
    · rw [mem_simplexBall_iff, pmfL1Dist_def]
      have ha_r : (a : ℝ) = 1 - b_r := by
        rw [show (a : ℝ) = ((1 - b : ℝ≥0) : ℝ) from rfl, NNReal.coe_sub hb_lt.le]
        rfl
      have hb_r : (b : ℝ) = b_r := rfl
      have hdiff : ∀ x : X,
          |(p_star x).toReal - (q x).toReal| =
            b_r * |(p_star x).toReal - (PMF.uniformFintype X x).toReal| := fun x ↦ by
        change |(p_star x).toReal - (p_star.mix hab (PMF.uniformFintype X) x).toReal| = _
        rw [mix_toReal_apply hab, ha_r, hb_r]
        have heq : (p_star x).toReal -
            ((1 - b_r) * (p_star x).toReal + b_r * (PMF.uniformFintype X x).toReal) =
            b_r * ((p_star x).toReal - (PMF.uniformFintype X x).toReal) := by ring
        rw [heq, abs_mul, abs_of_nonneg hb_pos.le]
      simp_rw [hdiff, ← Finset.mul_sum, ← pmfL1Dist_def]
      calc b_r * pmfL1Dist p_star (PMF.uniformFintype X)
          ≤ b_r * 2 := mul_le_mul_of_nonneg_left (pmfL1Dist_le_two _ _) hb_pos.le
        _ ≤ (δ / 4) * 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
        _ ≤ δ := by linarith
  · rw [isApproxOptimal_iff]
    exact hδ p (mem_simplexBall_iff.1 hp.2)

end ContinuityAndLemma1

/-! ### Consecutive KL divergence difference along Arimoto–Blahut iterates -/

section KLDifference

variable {X Y : Type*}

/-- Difference of KL divergences `D_KL(p_star ‖ p^{t+1}) - D_KL(p_star ‖ p^t)` expressed as
`∑ x, p_star x * log (p^t x / p^{t+1} x)` whenever `p_star.support ⊆ p₀.support`. -/
theorem discreteKLDiv_seq_sub_eq_sum_log_ratio [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {p_star p₀ : PMF X} (hsub : p_star.support ⊆ p₀.support)
    (t : ℕ) :
    discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ (t + 1) x).toReal) -
      discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) =
      ∑ x : X, (p_star x).toReal *
        Real.log ((arimotoBlahutSeq W p₀ t x).toReal /
          (arimotoBlahutSeq W p₀ (t + 1) x).toReal) := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p_star x = 0
  · simp [hx]
  · have hpx_star : 0 < (p_star x).toReal := ENNReal.toReal_pos hx (p_star.apply_ne_top x)
    have hpt_ne : arimotoBlahutSeq W p₀ t x ≠ 0 := by
      have hx0 : x ∈ p₀.support := hsub ((p_star.mem_support_iff x).2 hx)
      rw [← support_arimotoBlahutSeq W p₀ t] at hx0
      exact (PMF.mem_support_iff _ x).1 hx0
    have hpt1_ne : arimotoBlahutSeq W p₀ (t + 1) x ≠ 0 := by
      rw [arimotoBlahutSeq_succ]
      exact (arimotoBlahutStep_ne_zero_iff W _ x).2 hpt_ne
    have hpt_pos : 0 < (arimotoBlahutSeq W p₀ t x).toReal :=
      ENNReal.toReal_pos hpt_ne ((arimotoBlahutSeq W p₀ t).apply_ne_top x)
    have hpt1_pos : 0 < (arimotoBlahutSeq W p₀ (t + 1) x).toReal :=
      ENNReal.toReal_pos hpt1_ne ((arimotoBlahutSeq W p₀ (t + 1)).apply_ne_top x)
    rw [Real.log_div hpx_star.ne' hpt1_pos.ne', Real.log_div hpx_star.ne' hpt_pos.ne',
      Real.log_div hpt_pos.ne' hpt1_pos.ne']
    ring

/-- Every iterate `arimotoBlahutSeq W (PMF.uniformFintype X) t` remains in the relative interior
`interiorSimplex X` of the probability simplex. -/
theorem arimotoBlahutSeq_uniform_mem_interiorSimplex [Fintype X] [Fintype Y] [Nonempty X]
    (W : DiscreteChannel X Y) (t : ℕ) :
    arimotoBlahutSeq W (PMF.uniformFintype X) t ∈ interiorSimplex X :=
  (arimotoBlahutSeq_mem_interiorSimplex_iff W (PMF.uniformFintype X) t).2
    uniformFintype_mem_interiorSimplex

/-- Along any full-support initialization `p₀ ∈ interiorSimplex X`, the alternating-iteration
capacity `arimotoBlahutIterCap W (p^t)` coincides with `arimotoBlahutAuxCap W (p^t)`. -/
theorem arimotoBlahutIterCap_arimotoBlahutSeq_eq_auxCap [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {p₀ : PMF X} (hp₀ : p₀ ∈ interiorSimplex X) (t : ℕ) :
    arimotoBlahutIterCap W (arimotoBlahutSeq W p₀ t) =
      arimotoBlahutAuxCap W (arimotoBlahutSeq W p₀ t) :=
  arimotoBlahutIterCap_eq_arimotoBlahutAuxCap W _
    (support_arimotoBlahutSeq_eq_univ W p₀ (mem_interiorSimplex_iff.1 hp₀) t)

/-- Along any full-support initialization `p₀ ∈ interiorSimplex X`,
`abError W (p^t) = infoCapacityNat W - arimotoBlahutIterCap W (p^t)`. -/
theorem abError_arimotoBlahutSeq_eq_sub_iterCap [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {p₀ : PMF X} (hp₀ : p₀ ∈ interiorSimplex X) (t : ℕ) :
    abError W (arimotoBlahutSeq W p₀ t) =
      infoCapacityNat W - arimotoBlahutIterCap W (arimotoBlahutSeq W p₀ t) :=
  abError_eq_sub_iterCap W _
    (support_arimotoBlahutSeq_eq_univ W p₀ (mem_interiorSimplex_iff.1 hp₀) t)

/-- Exact consecutive KL divergence difference along any Arimoto–Blahut sequence satisfying
`p_star.support ⊆ p₀.support`:
`D_KL(p_star ‖ p^{t+1}) - D_KL(p_star ‖ p^t) = -abError W (p^t) - D_KL(p_star W ‖ p^t W)`. -/
theorem lemma2_kl_diff_general [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) {p₀ : PMF X}
    (hsub : p_star.support ⊆ p₀.support) (t : ℕ) :
    discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ (t + 1) x).toReal) -
      discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) =
      -abError W (arimotoBlahutSeq W p₀ t) -
        discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF (arimotoBlahutSeq W p₀ t) W y).toReal) := by
  have hsub_t : p_star.support ⊆ (arimotoBlahutSeq W p₀ t).support :=
    hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset
  rw [arimotoBlahutSeq_succ, abError_def]
  exact discreteKLDiv_arimotoBlahutStep_sub hp_opt hsub_t

/-- Consecutive KL divergence difference for the Arimoto–Blahut sequence initialized at the
uniform distribution `PMF.uniformFintype X`. -/
theorem lemma2_kl_diff_uniform [Fintype X] [Fintype Y] [Nonempty X] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) (t : ℕ) :
    discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W (PMF.uniformFintype X) (t + 1) x).toReal) -
      discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W (PMF.uniformFintype X) t x).toReal) =
      -abError W (arimotoBlahutSeq W (PMF.uniformFintype X) t) -
        discreteKLDiv (fun y ↦ (channelOutputPMF p_star W y).toReal)
          (fun y ↦ (channelOutputPMF
            (arimotoBlahutSeq W (PMF.uniformFintype X) t) W y).toReal) :=
  lemma2_kl_diff_general hp_opt (by simp) t

end KLDifference

/-! ### Strict KL descent and pre-approximation iteration bounds -/

section StrictKLDrop

variable {X Y : Type*}

/-- One-step KL descent upper bound for `abError`:
`abError W (p^t) ≤ D_KL(p_star ‖ p^t) - D_KL(p_star ‖ p^{t+1})`. -/
theorem abError_le_discreteKLDiv_sub [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) {p₀ : PMF X}
    (hsub : p_star.support ⊆ p₀.support) (t : ℕ) :
    abError W (arimotoBlahutSeq W p₀ t) ≤
      discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) -
        discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (arimotoBlahutSeq W p₀ (t + 1) x).toReal) := by
  have hsub_t : p_star.support ⊆ (arimotoBlahutSeq W p₀ t).support :=
    hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset
  have hstep := discreteKLDiv_arimotoBlahutStep_le_sub hp_opt hsub_t
  rw [← arimotoBlahutSeq_succ, ← abError_def] at hstep
  linarith

/-- Strict KL drop by at least `ε` at every non-`ε`-optimal iterate starting from any
full-support initial distribution `p₀ ∈ interiorSimplex X`. -/
theorem thm4_strict_kl_drop [Fintype X] [Fintype Y] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W) {p₀ : PMF X}
    (hp₀ : p₀ ∈ interiorSimplex X) {ε : ℝ} {t : ℕ}
    (hnot : ¬ IsApproxOptimal W ε (arimotoBlahutSeq W p₀ t)) :
    discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ (t + 1) x).toReal) <
      discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) - ε := by
  have hsub : p_star.support ⊆ p₀.support := by
    rw [mem_interiorSimplex_iff.1 hp₀]
    exact Set.subset_univ _
  have hε : ε < abError W (arimotoBlahutSeq W p₀ t) :=
    lt_of_not_ge (by simpa [isApproxOptimal_iff] using hnot)
  linarith [abError_le_discreteKLDiv_sub hp_opt hsub t]

/-- Strict KL drop by at least `ε` at every non-`ε`-optimal iterate starting from
`PMF.uniformFintype X`. -/
theorem thm4_strict_kl_drop_uniform [Fintype X] [Fintype Y] [Nonempty X]
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W)
    {ε : ℝ} {t : ℕ}
    (hnot : ¬ IsApproxOptimal W ε (arimotoBlahutSeq W (PMF.uniformFintype X) t)) :
    discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W (PMF.uniformFintype X) (t + 1) x).toReal) <
      discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W (PMF.uniformFintype X) t x).toReal) - ε :=
  thm4_strict_kl_drop hp_opt uniformFintype_mem_interiorSimplex hnot

/-- Telescoping prefix iteration bound from strict KL drops: if `0 < ε` and no iterate
`s ≤ t` from `PMF.uniformFintype X` is `ε`-optimal, then
`((t + 1 : ℕ) : ℝ) * ε < D_KL(p_star ‖ uniform) - D_KL(p_star ‖ p^{t+1})`, hence
`(t : ℝ) < D_KL(p_star ‖ uniform) / ε` and `(t : ℝ) < Real.log (Fintype.card X) / ε`. -/
theorem thm4_prefix_iteration_bound [Fintype X] [Fintype Y] [Nonempty X]
    {W : DiscreteChannel X Y} {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (hpre : ∀ s ≤ t, ¬ IsApproxOptimal W ε (arimotoBlahutSeq W (PMF.uniformFintype X) s)) :
    ((t + 1 : ℕ) : ℝ) * ε <
        discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (PMF.uniformFintype X x).toReal) -
          discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (arimotoBlahutSeq W (PMF.uniformFintype X) (t + 1) x).toReal) ∧
      (t : ℝ) <
        discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (PMF.uniformFintype X x).toReal) / ε ∧
      (t : ℝ) < Real.log (Fintype.card X) / ε := by
  let p₀ : PMF X := PMF.uniformFintype X
  let d : ℕ → ℝ := fun s ↦
    discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ s x).toReal)
  have hdrop : ∀ s ∈ Finset.range (t + 1), ε < d s - d (s + 1) := fun s hs ↦ by
    have hs_le : s ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    linarith [thm4_strict_kl_drop_uniform hp_opt (hpre s hs_le)]
  have hne : (Finset.range (t + 1)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos t)⟩
  have hsum_lt :
      ∑ _s ∈ Finset.range (t + 1), ε < ∑ s ∈ Finset.range (t + 1), (d s - d (s + 1)) :=
    Finset.sum_lt_sum_of_nonempty hne hdrop
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub' d (t + 1)]
    at hsum_lt
  have hd0 : d 0 = discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) := by
    simp [d, arimotoBlahutSeq_zero]
  rw [hd0] at hsum_lt
  have hsub_t1 : p_star.support ⊆ (arimotoBlahutSeq W p₀ (t + 1)).support := by simp [p₀]
  have hd_nn : 0 ≤ d (t + 1) := discreteKLDiv_input_nonneg hsub_t1
  have ht_lt : (t : ℝ) * ε < ((t + 1 : ℕ) : ℝ) * ε := by
    have hnat : (t : ℝ) < ((t + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact mul_lt_mul_of_pos_right hnat hε
  have hmul_lt :
      (t : ℝ) * ε < discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) := by
    dsimp only [d] at hd_nn
    linarith
  have hdiv1 :
      (t : ℝ) < discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) / ε :=
    (lt_div_iff₀ hε).2 hmul_lt
  have hdiv2 : (t : ℝ) < Real.log (Fintype.card X) / ε :=
    hdiv1.trans_le
      (div_le_div_of_nonneg_right (discreteKLDiv_uniformFintype_right_le p_star) hε.le)
  exact ⟨hsum_lt, hdiv1, hdiv2⟩

end StrictKLDrop

/-! ### Channel-independent inverse-exponential pre-approximation rate -/

section InverseExponentialRate

variable {X Y : Type*}

/-- Degenerate one-symbol alphabet case: when `[Subsingleton X]` and `[Nonempty X]`, the initial
uniform distribution `PMF.uniformFintype X` is immediately `ε`-optimal at `t = 0` for every
`0 ≤ ε`. -/
theorem thm5_subsingleton_zero [Fintype X] [Fintype Y] [Nonempty X] [Subsingleton X]
    (W : DiscreteChannel X Y) {ε : ℝ} (hε : 0 ≤ ε) :
    IsApproxOptimal W ε (arimotoBlahutSeq W (PMF.uniformFintype X) 0) := by
  rw [isApproxOptimal_iff, arimotoBlahutSeq_zero]
  have hu_opt : PMF.uniformFintype X ∈ optimalInputSet W := by
    rw [mem_optimalInputSet_iff]
    have hmi0 : channelMutualInfo (PMF.uniformFintype X) W = 0 :=
      channelMutualInfo_eq_zero_of_subsingleton_left _ W
    have hcard : Fintype.card X = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.2 inferInstance) Fintype.card_pos
    have hcap_le : infoCapacity W ≤ 0 := by
      simpa [hcard] using infoCapacity_le_logb_card_left W
    have hcap_eq : infoCapacity W = 0 := le_antisymm hcap_le (infoCapacity_nonneg W)
    rw [hmi0, hcap_eq]
  rw [abError_eq_zero_of_mem_optimalInputSet hu_opt]
  exact hε

/-- **Channel-independent inverse-exponential pre-approximation rate**: for any discrete channel
`W` on a nontrivial finite input alphabet `X` and `0 < ε < Real.log (Fintype.card X)`, let
`p₀ := PMF.uniformFintype X` and
`c := Real.log (Fintype.card X) / (Real.log (Fintype.card X) - ε)`. Then:
- `1 < c`;
- at every step `t` prior to hitting an `ε`-optimal iterate,
  `abError W (arimotoBlahutSeq W p₀ t) ≤ Real.log (Fintype.card X) / c ^ t`;
- the pre-hitting error sequence has an inverse-exponential convergence rate to `0`;
- for every `t ≥ Nat.floor (Real.log (Real.log (Fintype.card X) / ε) / Real.log c) + 1`,
  `arimotoBlahutSeq W p₀ t` is `ε`-optimal. -/
theorem thm5_approx_inverse_exponential_rate [Fintype X] [Fintype Y] [Nontrivial X]
    (W : DiscreteChannel X Y) {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < Real.log (Fintype.card X)) :
    let p₀ : PMF X := PMF.uniformFintype X
    let c : ℝ := Real.log (Fintype.card X) / (Real.log (Fintype.card X) - ε)
    1 < c ∧
      (∀ t : ℕ, (∀ s < t, ¬ IsApproxOptimal W ε (arimotoBlahutSeq W p₀ s)) →
        abError W (arimotoBlahutSeq W p₀ t) ≤ Real.log (Fintype.card X) / c ^ t) ∧
      HasInverseExponentialRate
        (fun t ↦ @ite ℝ (∀ s < t, ¬ IsApproxOptimal W ε (arimotoBlahutSeq W p₀ s))
          (Classical.propDecidable _) (abError W (arimotoBlahutSeq W p₀ t)) 0) 0 ∧
      ∀ t : ℕ,
        Nat.floor (Real.log (Real.log (Fintype.card X) / ε) / Real.log c) + 1 ≤ t →
        IsApproxOptimal W ε (arimotoBlahutSeq W p₀ t) := by
  intro p₀ c
  have hlog_pos : 0 < Real.log (Fintype.card X) :=
    Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
  have hden_pos : 0 < Real.log (Fintype.card X) - ε := sub_pos.mpr hε_lt
  have hc_gt : 1 < c := (one_lt_div hden_pos).mpr (by linarith)
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  have hpre_bound : ∀ t : ℕ,
      (∀ s < t, ¬ IsApproxOptimal W ε (arimotoBlahutSeq W p₀ s)) →
      abError W (arimotoBlahutSeq W p₀ t) ≤ Real.log (Fintype.card X) / c ^ t := by
    intro t hpre
    rw [abError_def]
    exact arimotoBlahutGap_uniform_le_geometric W hε_pos hε_lt t
      (fun s hs ↦ le_of_lt (lt_of_not_ge
        (by simpa [isApproxOptimal_iff, abError_def] using hpre s hs)))
  refine ⟨hc_gt, hpre_bound, ?_, ?_⟩
  · refine hasInverseExponentialRate_zero_of_le_mul_pow
      (u := fun t ↦ @ite ℝ (∀ s < t, ¬ IsApproxOptimal W ε (arimotoBlahutSeq W p₀ s))
        (Classical.propDecidable _) (abError W (arimotoBlahutSeq W p₀ t)) 0)
      (C := Real.log (Fintype.card X)) (θ := c⁻¹) (N := 0) ?_ hlog_pos.le
      (inv_nonneg.mpr hc_pos.le) (inv_lt_one_of_one_lt₀ hc_gt) ?_
    · intro t
      split_ifs
      · exact abError_nonneg W _
      · exact le_rfl
    · intro t _
      split_ifs with hpre
      · calc abError W (arimotoBlahutSeq W p₀ t)
            ≤ Real.log (Fintype.card X) / c ^ t := hpre_bound t hpre
          _ = Real.log (Fintype.card X) * (c⁻¹) ^ t := by rw [div_eq_mul_inv, inv_pow]
      · positivity
  · intro t ht
    by_contra hnot
    have hε_lt_t : ε < abError W (arimotoBlahutSeq W p₀ t) :=
      lt_of_not_ge (by simpa [isApproxOptimal_iff] using hnot)
    have hpre : ∀ s < t, ¬ IsApproxOptimal W ε (arimotoBlahutSeq W p₀ s) := by
      intro s hs
      rw [isApproxOptimal_iff, not_le]
      exact hε_lt_t.trans_le (abError_antitone W p₀ hs.le)
    have hle_geo := hpre_bound t hpre
    have hlog_c_pos : 0 < Real.log c := Real.log_pos hc_gt
    have hlt_floor :
        Real.log (Real.log (Fintype.card X) / ε) / Real.log c <
          (Nat.floor (Real.log (Real.log (Fintype.card X) / ε) / Real.log c) + 1 : ℕ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have hlt_t : Real.log (Real.log (Fintype.card X) / ε) / Real.log c < (t : ℝ) :=
      hlt_floor.trans_le (by exact_mod_cast ht)
    have hmul_lt : Real.log (Real.log (Fintype.card X) / ε) < (t : ℝ) * Real.log c :=
      (div_lt_iff₀ hlog_c_pos).1 hlt_t
    have hexp_lt : Real.log (Fintype.card X) / ε < c ^ t := by
      have h1 := Real.exp_lt_exp.2 hmul_lt
      rw [Real.exp_log (div_pos hlog_pos hε_pos), ← Real.log_pow,
        Real.exp_log (pow_pos hc_pos t)] at h1
      exact h1
    have hgeo_lt : Real.log (Fintype.card X) / c ^ t < ε := by
      rw [div_lt_iff₀ (pow_pos hc_pos t), mul_comm]
      exact (div_lt_iff₀ hε_pos).1 hexp_lt
    linarith

end InverseExponentialRate

end Papers.arxiv_2407_06013

end
