module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Javad Lavaei, "Prevailing
   against Adversarial Noncentral Disturbances: Exact Recovery of Linear Systems with the
   $l_1$-norm Estimator", arXiv:2410.03218 (v1), https://arxiv.org/abs/2410.03218, DOI:
   https://doi.org/10.23919/ACC63710.2025.11107807. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03218.ErrataModel

/-!
# Refutations of `p`-Independent Excitation and `O(1 / p)` Recovery Thresholds

Using the two-dimensional heavy-corner disturbance family constructed in `ErrataModel.lean`
(`σ_w = 2`, `λ = √2`, `τ = √2`), this module proves formal counterexamples showing why `p` enters
the zero-attack excitation constant and why `log(1 / p)` enters the finite-time recovery horizon as
`p → 0^+`.

## Main declarations

* `Papers.arxiv_2410_03218.errataCounterexample2d_zero_attack_sum_small`: small-`p` violation of
  any `p`-independent linear zero-attack excitation lower bound.
* `Papers.arxiv_2410_03218.not_unconditional_zero_attack_linear_lower_bound`: formal negation of
  Lemma 3 (`as245`, `eq. (12)`).
* `Papers.arxiv_2410_03218.errataCounterexample2d_nonunique_at_inv_p`: non-uniqueness of the
  `l₁`-estimator at any `O(1 / p)` horizon with probability at least `3 / 4`.
* `Papers.arxiv_2410_03218.not_inv_p_directional_margin_bound`: formal negation of the
  `log(1 / p)`-free `O(1 / p)` directional positivity threshold in Lemma 4 (`eq. (13)`).
* `Papers.arxiv_2410_03218.not_inv_p_signRestricted_exactRecovery`: formal negation of the
  `log(1 / p)`-free `O(1 / p)` recovery threshold in Theorem 2 (`eq. (16)`).
* `Papers.arxiv_2410_03218.not_inv_p_arbitrary_exactRecovery`: formal negation of the
  `log(1 / p)`-free `O(1 / p)` recovery threshold in Theorem 3 (`eq. (18)`).

## Source correspondence

* Lemma 3 (`as245`, `eq. (12)`), Lemma 4 (`fixedy`, `eq. (13)`), Theorem 2 (`time`, `eq. (16)`),
  and Theorem 3 (`pless5`, `eq. (18)`) in Sections IV–V of
  `ACC.tex` (arXiv:2410.03218v1).

## Formalization Notes

* Formalizes counterexamples on the canonical `Model.lean` carriers to the `p`-independent
  excitation bound in `eq. (12)` and the `log(1 / p)`-free `O(1 / p)` thresholds in
  `eqs. (13), (16), (18)`; see `README.md#formalization-notes` and the repaired bounds in
  `FixedDirectionTail.lean`,
  `SignedSumBound.lean`, `CoveringRecovery.lean`, and `ArbitraryDisturbances.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_03218

section ErrataCounterexample

private lemma exp_B_sq_bounds {B : ℝ} (hB10 : 10 ≤ B) :
    let p := (2 * Real.exp (B ^ 2))⁻¹
    0 < p ∧ p ≤ 1 / 200 ∧ Real.log (1 / (2 * p)) = B ^ 2 ∧
      Real.sqrt (Real.log (1 / (2 * p))) = B := by
  intro p
  have hp_pos : 0 < p := by positivity
  have hB2 : 100 ≤ B ^ 2 := by nlinarith
  have hexp8 : (256 : ℝ) ≤ Real.exp 8 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    exact (by norm_num : (256 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_left₀ zero_le_two h2e 8)
  have hexpB2 : 100 ≤ Real.exp (B ^ 2) :=
    (by norm_num : (100 : ℝ) ≤ 256).trans
      (hexp8.trans (Real.exp_le_exp.mpr (by linarith)))
  have hp_ub : p ≤ 1 / 200 := by
    dsimp only [p]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have h12p : 1 / (2 * p) = Real.exp (B ^ 2) := by
    dsimp only [p]
    have hne : Real.exp (B ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]
  have hL : Real.log (1 / (2 * p)) = B ^ 2 := by rw [h12p, Real.log_exp]
  refine ⟨hp_pos, hp_ub, hL, ?_⟩
  rw [hL, Real.sqrt_sq (by linarith)]

private lemma step_perp_abs_mean_le {c B : ℝ} (hc : 0 < c) (hB10 : 10 ≤ B)
    (hBc : 2 ^ 12 / c ≤ B) (k : ℕ) :
    let p := (2 * Real.exp (B ^ 2))⁻¹
    Integrable (fun ω ↦ |inner ℝ perpUnitVec2d (errataCounterexampleAttack2d p k ω)|)
        uniformSeqMeasure ∧
      ∫ ω, |inner ℝ perpUnitVec2d (errataCounterexampleAttack2d p k ω)| ∂uniformSeqMeasure ≤
        c * p / 2 ^ 11 := by
  intro p
  have hB_pos : 0 < B := by linarith
  obtain ⟨hp0, hp_ub, hL_eq, hM_eq⟩ := exp_B_sq_bounds hB10
  let Fabs : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ |inner ℝ perpUnitVec2d z|
  obtain ⟨hmF, hiF, hintF⟩ := integral_comp_errataStep2d hp0 hp_ub Fabs
  have hmap_k : uniformSeqMeasure.map (fun u : UniformSeqSpace ↦ u k) = stepUniformMeasure :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stepUniformMeasure) k).map_eq
  have hi_prod : Integrable (fun ω : UniformSeqSpace ↦ Fabs (errataCounterexampleStep2d p (ω k)))
      uniformSeqMeasure :=
    (hmap_k ▸ hiF).comp_measurable (measurable_pi_apply k)
  refine ⟨hi_prod, ?_⟩
  have hint_eq : ∫ ω, Fabs (errataCounterexampleStep2d p (ω k)) ∂uniformSeqMeasure =
      ∫ v, Fabs (errataCounterexampleStep2d p v) ∂stepUniformMeasure := by
    rw [← hmap_k, integral_map (measurable_pi_apply k).aemeasurable hmF.aestronglyMeasurable]
  change ∫ ω, Fabs (errataCounterexampleStep2d p (ω k)) ∂uniformSeqMeasure ≤ c * p / 2 ^ 11
  rw [hint_eq]
  dsimp only at hintF
  rw [hintF]
  have hdiag_zero : ∀ a : ℝ, Fabs (WithLp.toLp 2 ![a, a]) = 0 := by
    intro a
    dsimp only [Fabs]
    rw [inner_perpUnitVec2d_of_coord_eq rfl, abs_zero]
  have hanti : ∀ a : ℝ, 0 ≤ a →
      Fabs (WithLp.toLp 2 ![a, -a]) = Real.sqrt 2 * a ∧
      Fabs (WithLp.toLp 2 ![-a, a]) = Real.sqrt 2 * a := fun _ ha ↦
    abs_inner_perpUnitVec2d_antiDiag ha
  rw [hM_eq, hL_eq, hdiag_zero B,
    (show WithLp.toLp 2 ![-B, -B] = WithLp.toLp 2 ![(-B), (-B)] from rfl),
    hdiag_zero (-B), (hanti B hB_pos.le).1, (hanti B hB_pos.le).2,
    hdiag_zero 1,
    (show WithLp.toLp 2 ![-1, -1] = WithLp.toLp 2 ![(-1 : ℝ), (-1 : ℝ)] from rfl),
    hdiag_zero (-1), (show Fabs 0 = 0 by simp [Fabs])]
  have hsimp : (2 * p / B ^ 2 / 4) * 0 + (2 * p / B ^ 2 / 4) * 0 +
      (2 * p / B ^ 2 / 4) * (Real.sqrt 2 * B) +
      (2 * p / B ^ 2 / 4) * (Real.sqrt 2 * B) +
      ((p - 2 * p / B ^ 2) / 2) * 0 + ((p - 2 * p / B ^ 2) / 2) * 0 + (1 - p) * 0 =
      Real.sqrt 2 * p / B := by
    field_simp [hB_pos.ne']; ring
  rw [hsimp]
  have hrt2_le : Real.sqrt 2 ≤ 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h4]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcB : 2 ^ 12 ≤ B * c := (div_le_iff₀ hc).mp hBc
  rw [div_le_div_iff₀ hB_pos (by norm_num)]
  calc
    Real.sqrt 2 * p * 2 ^ 11 ≤ 2 * p * 2 ^ 11 := by nlinarith
    _ = p * 2 ^ 12 := by ring
    _ ≤ p * (B * c) := mul_le_mul_of_nonneg_left hcB hp0.le
    _ = c * p * B := by ring

private lemma attackThenIdleCount_real_measurable (p : ℝ) (N : ℕ) :
    Measurable (fun ω ↦ (attackThenIdleCount (errataCounterexampleAttack2d p) N ω : ℝ)) := by
  let hw := errataCounterexampleAttack2d_measurable p
  have heq : (fun ω ↦ (attackThenIdleCount (errataCounterexampleAttack2d p) N ω : ℝ)) =
      fun ω ↦ ∑ t ∈ Finset.Ico 1 N,
        {ω' : UniformSeqSpace |
          errataCounterexampleAttack2d p t ω' = 0 ∧
          errataCounterexampleAttack2d p (t - 1) ω' ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    rw [attackThenIdleCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : errataCounterexampleAttack2d p t ω = 0 ∧
        errataCounterexampleAttack2d p (t - 1) ω ≠ 0
    · rw [Set.indicator_of_mem h]
      split_ifs
      exact Nat.cast_one
    · rw [Set.indicator_of_notMem h]
      split_ifs
      exact Nat.cast_zero
  rw [heq]
  exact Finset.measurable_sum (Finset.Ico 1 N) fun t _ ↦
    measurable_const.indicator (((measurableSet_singleton 0).preimage (hw t)).inter
      ((measurableSet_singleton 0).compl.preimage (hw (t - 1))))

/-- Constructive small-`p` violation of a `p`-independent linear excitation constant: for every
`c > 0`, there exist `p ∈ (0, 1 / 200]` and `T₀ ≥ 4` such that for every `T ≥ T₀`, with
probability at least `5 / 8`, `attackThenIdleCount` exceeds `p (1 - p) T / 8` while
`∑_{t < T, w_t^0 = 0} |⟪perpUnitVec2d, x_t⟫| < c λ^5 N_T / σ_w^4` (for `σ_w = 2`, `λ = √2`). -/
theorem errataCounterexample2d_zero_attack_sum_small {c : ℝ} (hc : 0 < c) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 / 200 ∧
      ∃ T₀ : ℕ, 4 ≤ T₀ ∧
        ∀ T : ℕ, T₀ ≤ T →
          5 / 8 ≤ uniformSeqMeasure.real {ω |
            p * (1 - p) * (T : ℝ) / 8 <
              (attackThenIdleCount (errataCounterexampleAttack2d p) T ω : ℝ) ∧
            ∑ t ∈ (Finset.range T).filter
                (fun t ↦ errataCounterexampleAttack2d p t ω 0 = 0),
              |inner ℝ perpUnitVec2d
                (stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) t ω)| <
              c * (Real.sqrt 2) ^ 5 *
                (attackThenIdleCount (errataCounterexampleAttack2d p) T ω : ℝ) / 2 ^ 4} := by
  set B : ℝ := max 10 (2 ^ 12 / c)
  have hB10 : 10 ≤ B := le_max_left _ _
  have hBc : 2 ^ 12 / c ≤ B := le_max_right _ _
  let p : ℝ := (2 * Real.exp (B ^ 2))⁻¹
  obtain ⟨hp0, hp_ub, _, _⟩ := exp_B_sq_bounds hB10
  let x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hx0 : Measurable x0 := measurable_const
  let w := errataCounterexampleAttack2d p
  have hw := errataCounterexampleAttack2d_measurable p
  obtain ⟨_, _, hp_att, _, _⟩ := errataCounterexample2d_assumptions hp0 hp_ub
  set T₀ : ℕ := ⌊256 / p ^ 2⌋₊ + 4
  refine ⟨p, hp0, hp_ub, T₀, by omega, fun T hT ↦ ?_⟩
  have hT4 : 4 ≤ T := by omega
  have hT_p2 : 256 / p ^ 2 ≤ (T : ℝ) := by
    have h1 : 256 / p ^ 2 < (⌊256 / p ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (256 / p ^ 2)
    have h2 : (⌊256 / p ^ 2⌋₊ + 4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hw_adapt : ∀ t, Measurable[(canonicalFiltration hx0 hw) (t + 1)] (w t) := fun t ↦
    (comap_measurable (w t)).mono
      (le_sup_of_le_right (le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl)) le_rfl
  let E_cnt_bad : Set UniformSeqSpace :=
    {ω | (attackThenIdleCount w T ω : ℝ) ≤ p * (1 - p) * (T : ℝ) / 8}
  have hcnt_bad_le : uniformSeqMeasure.real E_cnt_bad ≤ 1 / 8 := by
    refine (attack_then_idle_count_tail hw hw_adapt hp_att hT4).trans ?_
    have hexp_ge : 4 ≤ p ^ 2 * (1 - p) ^ 2 * (T : ℝ) / 16 := by
      have h1p_sq : (1 / 4 : ℝ) ≤ (1 - p) ^ 2 := by nlinarith
      have hp2T : 256 ≤ (T : ℝ) * p ^ 2 := (div_le_iff₀ (by positivity)).mp hT_p2
      have hprod : 64 ≤ p ^ 2 * (1 - p) ^ 2 * (T : ℝ) := by
        calc
          (64 : ℝ) = 256 * (1 / 4) := by norm_num
          _ ≤ ((T : ℝ) * p ^ 2) * (1 - p) ^ 2 :=
            mul_le_mul hp2T h1p_sq (by norm_num) (by positivity)
          _ = p ^ 2 * (1 - p) ^ 2 * (T : ℝ) := by ring
      linarith
    have hexp_neg4 : Real.exp (-4 : ℝ) ≤ 1 / 8 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (16 : ℝ) ≤ Real.exp 4 := by
        have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he4]
        exact (by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ zero_le_two h2e 4)
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) h4).trans (by norm_num)
    exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_neg4
  let S_perp : UniformSeqSpace → ℝ := fun ω ↦
    ∑ t ∈ Finset.range T, |inner ℝ perpUnitVec2d (stateSeq 0 x0 w t ω)|
  have hS_int : Integrable S_perp uniformSeqMeasure ∧
      ∫ ω, S_perp ω ∂uniformSeqMeasure ≤ (T : ℝ) * (c * p / 2 ^ 11) := by
    have hind : ∀ N : ℕ,
        Integrable (fun ω ↦ ∑ t ∈ Finset.range N,
          |inner ℝ perpUnitVec2d (stateSeq 0 x0 w t ω)|) uniformSeqMeasure ∧
        ∫ ω, (∑ t ∈ Finset.range N,
          |inner ℝ perpUnitVec2d (stateSeq 0 x0 w t ω)|) ∂uniformSeqMeasure ≤
          (N : ℝ) * (c * p / 2 ^ 11) := by
      intro N
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
        exact ⟨integrable_const 0, by rw [integral_const, smul_zero]⟩
      | succ k ih =>
        have hlast : Integrable (fun ω ↦
            |inner ℝ perpUnitVec2d (stateSeq 0 x0 w k ω)|) uniformSeqMeasure ∧
            ∫ ω, |inner ℝ perpUnitVec2d (stateSeq 0 x0 w k ω)| ∂uniformSeqMeasure ≤
              c * p / 2 ^ 11 := by
          cases k with
          | zero =>
            simp only [stateSeq_zero, x0, inner_zero_right, abs_zero]
            exact ⟨integrable_const 0, by rw [integral_const, smul_zero]; positivity⟩
          | succ m =>
            have hst : (fun ω ↦ stateSeq (0 : Matrix (Fin 2) (Fin 2) ℝ) x0 w (m + 1) ω) = w m := by
              ext ω i; simp [stateSeq_succ]
            simpa only [hst] using step_perp_abs_mean_le hc hB10 hBc m
        simp_rw [Finset.sum_range_succ]
        refine ⟨ih.1.add hlast.1, ?_⟩
        rw [integral_add ih.1 hlast.1, Nat.cast_succ]
        linarith [ih.2, hlast.2]
    exact hind T
  let E_sum_bad : Set UniformSeqSpace := {ω | (c * p / 2 ^ 9) * (T : ℝ) ≤ S_perp ω}
  have hsum_bad_le : uniformSeqMeasure.real E_sum_bad ≤ 1 / 4 := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      hS_int.1 ((c * p / 2 ^ 9) * (T : ℝ))
    have hT_pos : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hthr_pos : 0 < (c * p / 2 ^ 9) * (T : ℝ) := by positivity
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have h4 := mul_le_mul_of_nonneg_left (hmarkov.trans hS_int.2) (by norm_num : (0 : ℝ) ≤ 4)
    have hrew_l : 4 * (((c * p / 2 ^ 9) * (T : ℝ)) * uniformSeqMeasure.real E_sum_bad) =
        ((c * p / 2 ^ 9) * (T : ℝ)) * (uniformSeqMeasure.real E_sum_bad * 4) := by ring
    have hrew_r : 4 * ((T : ℝ) * (c * p / 2 ^ 11)) =
        ((c * p / 2 ^ 9) * (T : ℝ)) * 1 := by ring
    rw [hrew_l, hrew_r] at h4
    exact le_of_mul_le_mul_left h4 hthr_pos
  have hE_cnt_m : MeasurableSet E_cnt_bad := by
    have hpre : E_cnt_bad =
        (fun ω ↦ (attackThenIdleCount w T ω : ℝ)) ⁻¹' Set.Iic (p * (1 - p) * (T : ℝ) / 8) := by
      ext ω; simp [E_cnt_bad]
    rw [hpre]
    exact measurableSet_Iic.preimage (attackThenIdleCount_real_measurable p T)
  have hE_sum_m : MeasurableSet E_sum_bad := by
    have hpre : E_sum_bad = S_perp ⁻¹' Set.Ici ((c * p / 2 ^ 9) * (T : ℝ)) := by
      ext ω; simp [E_sum_bad]
    rw [hpre]
    refine measurableSet_Ici.preimage (Finset.measurable_sum (Finset.range T) fun t _ ↦ ?_)
    exact continuous_abs.measurable.comp
      (((continuous_const (y := perpUnitVec2d)).inner continuous_id).measurable.comp
        ((stateSeq_measurable 0 hx0 hw t).mono ((canonicalFiltration hx0 hw).le t) le_rfl))
  have hbad_union : uniformSeqMeasure.real (E_cnt_bad ∪ E_sum_bad) ≤ 3 / 8 := by
    calc
      uniformSeqMeasure.real (E_cnt_bad ∪ E_sum_bad)
        ≤ uniformSeqMeasure.real E_cnt_bad + uniformSeqMeasure.real E_sum_bad :=
          measureReal_union_le _ _
      _ ≤ 1 / 8 + 1 / 4 := add_le_add hcnt_bad_le hsum_bad_le
      _ = 3 / 8 := by norm_num
  have hgood_sub : (E_cnt_bad ∪ E_sum_bad)ᶜ ⊆ {ω |
      p * (1 - p) * (T : ℝ) / 8 < (attackThenIdleCount w T ω : ℝ) ∧
      ∑ t ∈ (Finset.range T).filter (fun t ↦ w t ω 0 = 0),
        |inner ℝ perpUnitVec2d (stateSeq 0 x0 w t ω)| <
        c * (Real.sqrt 2) ^ 5 * (attackThenIdleCount w T ω : ℝ) / 2 ^ 4} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, E_cnt_bad, E_sum_bad,
      Set.mem_ofPred_eq, not_le] at hω
    obtain ⟨hcnt, hsum⟩ := hω
    refine ⟨hcnt, ?_⟩
    have hfilt_le : ∑ t ∈ (Finset.range T).filter (fun t ↦ w t ω 0 = 0),
        |inner ℝ perpUnitVec2d (stateSeq 0 x0 w t ω)| ≤ S_perp ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
    have hrt5 : 4 ≤ (Real.sqrt 2) ^ 5 := by
      have hrt1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
      have hpow4 : (Real.sqrt 2) ^ 4 = 4 := by
        calc
          (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
          _ = 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]
          _ = 4 := by norm_num
      calc
        (4 : ℝ) = 4 * 1 := (mul_one 4).symm
        _ ≤ (Real.sqrt 2) ^ 4 * Real.sqrt 2 := by
            rw [hpow4]; exact mul_le_mul_of_nonneg_left hrt1 (by norm_num)
        _ = (Real.sqrt 2) ^ 5 := by ring
    have hNT_ge : p * (T : ℝ) / 16 < (attackThenIdleCount w T ω : ℝ) := by
      have h1p : 1 / 2 ≤ 1 - p := by linarith [show p ≤ 1 / 200 from hp_ub]
      have hpT_nn : 0 ≤ p * (T : ℝ) := by positivity
      have h1 : p * (T : ℝ) / 16 ≤ p * (1 - p) * (T : ℝ) / 8 := by nlinarith
      linarith
    have hcpt : 0 ≤ c * p * (T : ℝ) := by positivity
    calc
      ∑ t ∈ (Finset.range T).filter (fun t ↦ w t ω 0 = 0),
          |inner ℝ perpUnitVec2d (stateSeq 0 x0 w t ω)|
        ≤ S_perp ω := hfilt_le
      _ < (c * p / 2 ^ 9) * (T : ℝ) := hsum
      _ ≤ c * 4 * (p * (T : ℝ) / 16) / 2 ^ 4 := by
          have heq1 : (c * p / 2 ^ 9) * (T : ℝ) = (c * p * (T : ℝ)) / 512 := by ring
          have heq2 : c * 4 * (p * (T : ℝ) / 16) / 2 ^ 4 = (c * p * (T : ℝ)) / 64 := by ring
          rw [heq1, heq2]; linarith
      _ ≤ c * 4 * (attackThenIdleCount w T ω : ℝ) / 2 ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNT_ge.le (by positivity))
            (by positivity)
      _ ≤ c * (Real.sqrt 2) ^ 5 * (attackThenIdleCount w T ω : ℝ) / 2 ^ 4 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt5 hc.le)
              (Nat.cast_nonneg _))
            (by positivity)
  have hcompl :=
    measureReal_add_measureReal_compl (μ := uniformSeqMeasure) (hE_cnt_m.union hE_sum_m)
  rw [probReal_univ] at hcompl
  have hmono := measureReal_mono (μ := uniformSeqMeasure) hgood_sub
  linarith

/-- Formal refutation of a `p`-independent linear zero-attack excitation lower bound under
Assumptions 2, 3, and 4: there are no universal constants `c, c₁ > 0` for which
`∑_{t < T, w_t^i = 0} |⟪y, x_t⟫| ≥ c λ^5 N_T / σ_w^4` holds with probability at least
`1 - exp(-c₁ λ^4 p (1 - p) T / σ_w^4)`. -/
theorem not_unconditional_zero_attack_linear_lower_bound :
    ¬ ∃ c > (0 : ℝ), ∃ c₁ > (0 : ℝ),
      ∀ (x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2)) (hx0 : Measurable x0)
        (w : ℕ → UniformSeqSpace → EuclideanSpace ℝ (Fin 2)) (hw : ∀ t, Measurable (w t))
        (A_star : Matrix (Fin 2) (Fin 2) ℝ) (p σ_w lam : ℝ),
        HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w uniformSeqMeasure →
        HasProbabilisticAttack (canonicalFiltration hx0 hw) w p uniformSeqMeasure →
        IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam uniformSeqMeasure →
        ∀ (y : EuclideanSpace ℝ (Fin 2)),
          y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          ∀ (i : Fin 2) (T : ℕ), 4 ≤ T →
            1 - Real.exp (-c₁ * lam ^ 4 * (p * (1 - p) * (T : ℝ)) / σ_w ^ 4) ≤
              uniformSeqMeasure.real {ω |
                c * lam ^ 5 * (attackThenIdleCount w T ω : ℝ) / σ_w ^ 4 ≤
                  ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i = 0,
                    |inner ℝ y (stateSeq A_star x0 w t ω)|} := by
  rintro ⟨c, hc, c₁, hc₁, hall⟩
  obtain ⟨p, hp0, hp_ub, T₀, hT₀, hsmall⟩ := errataCounterexample2d_zero_attack_sum_small hc
  obtain ⟨_, hpsi2, hp_att, hnd, _⟩ := errataCounterexample2d_assumptions hp0 hp_ub
  set T₁ : ℕ := max T₀ (⌊16 / (c₁ * p)⌋₊ + 4)
  have hT₁_ge_T₀ : T₀ ≤ T₁ := le_max_left _ _
  have hT₁_4 : 4 ≤ T₁ := le_trans hT₀ hT₁_ge_T₀
  have hprob_good := hsmall T₁ hT₁_ge_T₀
  have hclaim := hall (fun _ ↦ 0) measurable_const
    (errataCounterexampleAttack2d p) (errataCounterexampleAttack2d_measurable p)
    0 p 2 (Real.sqrt 2) hpsi2 hp_att hnd perpUnitVec2d perpUnitVec2d_mem_sphere 0 T₁ hT₁_4
  let A_ev : Set UniformSeqSpace := {ω |
    c * (Real.sqrt 2) ^ 5 * (attackThenIdleCount (errataCounterexampleAttack2d p) T₁ ω : ℝ) /
        2 ^ 4 ≤
      ∑ t ∈ (Finset.range T₁).filter (fun t ↦ errataCounterexampleAttack2d p t ω 0 = 0),
        |inner ℝ perpUnitVec2d (stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) t ω)|}
  let B_ev : Set UniformSeqSpace := {ω |
    p * (1 - p) * (T₁ : ℝ) / 8 <
      (attackThenIdleCount (errataCounterexampleAttack2d p) T₁ ω : ℝ) ∧
    ∑ t ∈ (Finset.range T₁).filter (fun t ↦ errataCounterexampleAttack2d p t ω 0 = 0),
        |inner ℝ perpUnitVec2d (stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) t ω)| <
      c * (Real.sqrt 2) ^ 5 * (attackThenIdleCount (errataCounterexampleAttack2d p) T₁ ω : ℝ) /
        2 ^ 4}
  have hsub_compl : B_ev ⊆ A_evᶜ := fun _ hω hA ↦ not_le_of_gt hω.2 hA
  have hA_meas : MeasurableSet A_ev := by
    let hw := errataCounterexampleAttack2d_measurable p
    have hcnt_m : Measurable (fun ω ↦
        (attackThenIdleCount (errataCounterexampleAttack2d p) T₁ ω : ℝ)) :=
      attackThenIdleCount_real_measurable p T₁
    have hsum_m : Measurable (fun ω ↦
        ∑ t ∈ (Finset.range T₁).filter (fun t ↦ errataCounterexampleAttack2d p t ω 0 = 0),
          |inner ℝ perpUnitVec2d
            (stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) t ω)|) := by
      have hrew : (fun ω ↦
          ∑ t ∈ (Finset.range T₁).filter (fun t ↦ errataCounterexampleAttack2d p t ω 0 = 0),
            |inner ℝ perpUnitVec2d
              (stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) t ω)|) =
          fun ω ↦ ∑ t ∈ Finset.range T₁,
            if errataCounterexampleAttack2d p t ω 0 = 0 then
              |inner ℝ perpUnitVec2d
                (stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) t ω)|
            else 0 := by
        ext ω; rw [Finset.sum_filter]
      rw [hrew]
      refine Finset.measurable_sum (Finset.range T₁) fun t _ ↦ ?_
      have hw0 : Measurable (fun ω ↦ errataCounterexampleAttack2d p t ω 0) :=
        ((EuclideanSpace.proj 0).continuous.measurable).comp (hw t)
      have hxt : Measurable (fun ω ↦
          |inner ℝ perpUnitVec2d
            (stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) t ω)|) :=
        continuous_abs.measurable.comp
          (((continuous_const (y := perpUnitVec2d)).inner continuous_id).measurable.comp
            ((stateSeq_measurable 0 measurable_const hw t).mono
              ((canonicalFiltration measurable_const hw).le t) le_rfl))
      exact Measurable.ite ((measurableSet_singleton 0).preimage hw0) hxt measurable_const
    have hA_eq : A_ev =
        (fun ω ↦ ∑ t ∈ (Finset.range T₁).filter
              (fun t ↦ errataCounterexampleAttack2d p t ω 0 = 0),
            |inner ℝ perpUnitVec2d
              (stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) t ω)| -
          c * (Real.sqrt 2) ^ 5 *
            (attackThenIdleCount (errataCounterexampleAttack2d p) T₁ ω : ℝ) / 2 ^ 4) ⁻¹'
          Set.Ici 0 := by
      ext ω; simp [A_ev, sub_nonneg]
    rw [hA_eq]
    exact measurableSet_Ici.preimage (hsum_m.sub ((measurable_const.mul hcnt_m).div_const _))
  have hsum_prob := measureReal_add_measureReal_compl (μ := uniformSeqMeasure) hA_meas
  rw [probReal_univ] at hsum_prob
  have hB_le_compl : uniformSeqMeasure.real B_ev ≤ uniformSeqMeasure.real A_evᶜ :=
    measureReal_mono hsub_compl
  change 5 / 8 ≤ uniformSeqMeasure.real B_ev at hprob_good
  have hA_le : uniformSeqMeasure.real A_ev ≤ 3 / 8 := by linarith
  have hexp_small : Real.exp (-c₁ * (Real.sqrt 2) ^ 4 * (p * (1 - p) * (T₁ : ℝ)) / 2 ^ 4) ≤
      1 / 2 := by
    have hpow4 : (Real.sqrt 2) ^ 4 = 4 := by
      calc
        (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]
        _ = 4 := by norm_num
    have hT₁_ge : 16 / (c₁ * p) ≤ (T₁ : ℝ) := by
      have h1 : 16 / (c₁ * p) < (⌊16 / (c₁ * p)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (16 / (c₁ * p))
      have h2 : ⌊16 / (c₁ * p)⌋₊ + 4 ≤ T₁ := le_max_right _ _
      have h3 : (⌊16 / (c₁ * p)⌋₊ + 4 : ℝ) ≤ (T₁ : ℝ) := by exact_mod_cast h2
      linarith
    have hc₁pT : 16 ≤ (T₁ : ℝ) * (c₁ * p) := (div_le_iff₀ (by positivity)).mp hT₁_ge
    have h1p : 1 / 2 ≤ 1 - p := by linarith
    have hexp_arg : -c₁ * (Real.sqrt 2) ^ 4 * (p * (1 - p) * (T₁ : ℝ)) / 2 ^ 4 ≤ -2 := by
      rw [hpow4]
      have hprod : 8 ≤ c₁ * p * (T₁ : ℝ) * (1 - p) := by
        calc
          (8 : ℝ) = 16 * (1 / 2) := by norm_num
          _ ≤ ((T₁ : ℝ) * (c₁ * p)) * (1 - p) :=
            mul_le_mul hc₁pT h1p (by norm_num) (by positivity)
          _ = c₁ * p * (T₁ : ℝ) * (1 - p) := by ring
      linarith
    have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [Real.exp_neg]
      exact (inv_anti₀ zero_lt_two h2).trans (by norm_num)
    exact (Real.exp_le_exp.mpr hexp_arg).trans hexp_neg2
  change 1 - Real.exp (-c₁ * (Real.sqrt 2) ^ 4 * (p * (1 - p) * (T₁ : ℝ)) / 2 ^ 4) ≤
    uniformSeqMeasure.real A_ev at hclaim
  linarith

/-- At any `O(1 / p)` horizon `T = ⌊C₀ / p⌋₊ + 1`, as `p → 0^+` the counterexample family
satisfies Assumptions 1–5 with `(σ_w = 2, λ = √2)` while, on a measurable event of probability at
least `3 / 4`, `∑_{t < T} z_t^0(perpUnitVec2d) = 0`, every perturbation `α • perpRankOneMatrix2d`
achieves the exact same `l₁`-estimator objective as `0`, and `0` is uniquely recovered with
probability at most `1 / 4`. -/
theorem errataCounterexample2d_nonunique_at_inv_p {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 / 200 ∧
      ∃ T : ℕ, C₀ / p ≤ (T : ℝ) ∧
        3 / 4 ≤ uniformSeqMeasure.real {ω |
          ∑ t ∈ Finset.range T,
              zVar (fun s ↦ stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) s ω)
                (fun s ↦ errataCounterexampleAttack2d p s ω) t 0 perpUnitVec2d = 0 ∧
          (∀ α : ℝ,
            l1EstimatorObj (fun s ↦ stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) s ω)
              T (α • perpRankOneMatrix2d) =
            l1EstimatorObj (fun s ↦ stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) s ω)
              T 0) ∧
          l1EstimatorSolutions
            (fun s ↦ stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) s ω) T ≠ {0}} ∧
        uniformSeqMeasure.real {ω |
          l1EstimatorSolutions
            (fun s ↦ stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) s ω) T = {0}} ≤
          1 / 4 := by
  set B : ℝ := max 10 (8 * (C₀ + 1))
  have hB10 : 10 ≤ B := le_max_left _ _
  have hBC : 8 * (C₀ + 1) ≤ B := le_max_right _ _
  have hB_pos : 0 < B := by linarith
  let p : ℝ := (2 * Real.exp (B ^ 2))⁻¹
  obtain ⟨hp0, hp_ub, hL_eq, _⟩ := exp_B_sq_bounds hB10
  set T : ℕ := ⌊C₀ / p⌋₊ + 1
  have hT_ge : C₀ / p ≤ (T : ℝ) := by
    have h1 : C₀ / p < (⌊C₀ / p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (C₀ / p)
    have hT_cast : (T : ℝ) = (⌊C₀ / p⌋₊ : ℝ) + 1 := by simp [T]
    linarith
  have hT_le : (T : ℝ) ≤ (C₀ + 1) / p := by
    have hfl : (⌊C₀ / p⌋₊ : ℝ) ≤ C₀ / p := Nat.floor_le (by positivity)
    have h1p : 1 ≤ 1 / p := (one_le_div hp0).mpr (by linarith)
    have hT_cast : (T : ℝ) = (⌊C₀ / p⌋₊ : ℝ) + 1 := by simp [T]
    have hdiv_add : C₀ / p + 1 / p = (C₀ + 1) / p := (add_div C₀ 1 p).symm
    linarith
  set q : ℝ := 2 * p / B ^ 2
  have hq_pos : 0 < q := by positivity
  have hq_le_one : q ≤ 1 := by
    have hB2 : 100 ≤ B ^ 2 := by nlinarith
    dsimp only [q]
    rw [div_le_one (by positivity)]
    linarith
  let E_corner : ℕ → Set UniformSeqSpace := fun k ↦ {ω | ω k 0 ≤ q}
  have hE_corner_m : ∀ k, MeasurableSet (E_corner k) := fun k ↦ by
    have hpre : E_corner k = (fun ω : UniformSeqSpace ↦ ω k 0) ⁻¹' Set.Iic q := by
      ext ω; simp [E_corner]
    rw [hpre]
    exact measurableSet_Iic.preimage ((measurable_pi_apply 0).comp (measurable_pi_apply k))
  have hE_corner_prob : ∀ k, uniformSeqMeasure.real (E_corner k) = q := by
    intro k
    have hmap_k : uniformSeqMeasure.map (fun u : UniformSeqSpace ↦ u k) = stepUniformMeasure :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stepUniformMeasure) k).map_eq
    have hpre : E_corner k = (fun u : UniformSeqSpace ↦ u k) ⁻¹' {v : StepUniformSpace | v 0 ≤ q} :=
      rfl
    have hm_S : MeasurableSet {v : StepUniformSpace | v 0 ≤ q} := by
      change MeasurableSet ((fun v : StepUniformSpace ↦ v 0) ⁻¹' Set.Iic q)
      exact measurableSet_Iic.preimage (measurable_pi_apply 0)
    rw [hpre, Measure.real,
      ← Measure.map_apply (measurable_pi_apply k) hm_S,
      hmap_k]
    exact stepUniformMeasure_coord_real_Iic 0 hq_pos.le hq_le_one
  let E_any : Set UniformSeqSpace := ⋃ k ∈ Finset.range T, E_corner k
  have hE_any_m : MeasurableSet E_any :=
    Finset.measurableSet_biUnion (Finset.range T) fun k _ ↦ hE_corner_m k
  have hE_any_le : uniformSeqMeasure.real E_any ≤ 1 / 4 := by
    calc
      uniformSeqMeasure.real E_any
        ≤ ∑ k ∈ Finset.range T, uniformSeqMeasure.real (E_corner k) :=
          measureReal_biUnion_finset_le (Finset.range T) E_corner
      _ = (T : ℝ) * q := by simp [hE_corner_prob, nsmul_eq_mul]
      _ ≤ ((C₀ + 1) / p) * (2 * p / B ^ 2) :=
          mul_le_mul_of_nonneg_right hT_le hq_pos.le
      _ = 2 * (C₀ + 1) / B ^ 2 := by
          have hp_ne : p ≠ 0 := hp0.ne'
          field_simp [hp_ne, hB_pos.ne']
      _ ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
  let w := errataCounterexampleAttack2d p
  let x := stateSeq (0 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0) w
  have hgood_sub : E_anyᶜ ⊆ {ω |
      ∑ t ∈ Finset.range T, zVar (fun s ↦ x s ω) (fun s ↦ w s ω) t 0 perpUnitVec2d = 0 ∧
      (∀ α : ℝ, l1EstimatorObj (fun s ↦ x s ω) T (α • perpRankOneMatrix2d) =
        l1EstimatorObj (fun s ↦ x s ω) T 0) ∧
      l1EstimatorSolutions (fun s ↦ x s ω) T ≠ {0}} := by
    intro ω hω
    simp only [E_any, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range, exists_prop,
      not_exists, not_and, E_corner, Set.mem_ofPred_eq, not_le] at hω
    have hw_diag : ∀ k < T, w k ω 0 = w k ω 1 := by
      intro k hk
      have hqk : 2 * p / Real.log (1 / (2 * p)) < ω k 0 := by
        rw [hL_eq]
        exact hω k hk
      exact errataCounterexampleAttack2d_coord_eq_of_gt hp0 hp_ub hqk
    have hx_diag : ∀ t ≤ T, x t ω 0 = x t ω 1 := by
      intro t ht
      cases t with
      | zero => rfl
      | succ k =>
        have hk : k < T := by omega
        have hst : x (k + 1) ω = w k ω := by ext i; simp [x, stateSeq_succ]
        rw [hst]; exact hw_diag k hk
    have hinner_zero : ∀ t ∈ Finset.range T, inner ℝ perpUnitVec2d (x t ω) = 0 := by
      intro t ht
      rw [Finset.mem_range] at ht
      exact inner_perpUnitVec2d_of_coord_eq (hx_diag t ht.le)
    have hz_zero : ∑ t ∈ Finset.range T,
        zVar (fun s ↦ x s ω) (fun s ↦ w s ω) t 0 perpUnitVec2d = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      by_cases hw0 : w t ω 0 = 0
      · rw [zVar_of_eq_zero hw0, hinner_zero t ht, abs_zero]
      · rw [zVar_of_ne_zero hw0, hinner_zero t ht, zero_mul]
    have hobj_eq : ∀ α : ℝ,
        l1EstimatorObj (fun s ↦ x s ω) T (α • perpRankOneMatrix2d) =
          l1EstimatorObj (fun s ↦ x s ω) T 0 := by
      intro α
      change (∑ t ∈ Finset.range T,
          l1VecNorm (x (t + 1) ω - Matrix.toEuclideanLin (α • perpRankOneMatrix2d) (x t ω))) =
        ∑ t ∈ Finset.range T,
          l1VecNorm (x (t + 1) ω - Matrix.toEuclideanLin (0 : Matrix (Fin 2) (Fin 2) ℝ) (x t ω))
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      have h0 := toEuclideanLin_smul_perpRankOneMatrix2d_of_eq 0 (hx_diag t ht.le)
      rw [zero_smul] at h0
      rw [toEuclideanLin_smul_perpRankOneMatrix2d_of_eq α (hx_diag t ht.le), h0]
    refine ⟨hz_zero, hobj_eq, fun hsol ↦ ?_⟩
    have h0_mem : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ l1EstimatorSolutions (fun s ↦ x s ω) T := by
      rw [hsol]; exact Set.mem_singleton 0
    have h1_mem : perpRankOneMatrix2d ∈ l1EstimatorSolutions (fun s ↦ x s ω) T := by
      intro B_mat
      have heq1 := hobj_eq 1
      rw [one_smul] at heq1
      rw [heq1]; exact h0_mem B_mat
    rw [hsol, Set.mem_singleton_iff] at h1_mem
    exact perpRankOneMatrix2d_ne_zero h1_mem
  have hsol_sub : {ω | l1EstimatorSolutions (fun s ↦ x s ω) T = {0}} ⊆ E_any := by
    intro ω hsol
    by_contra hnot
    exact (hgood_sub hnot).2.2 hsol
  have hcompl := measureReal_add_measureReal_compl (μ := uniformSeqMeasure) hE_any_m
  rw [probReal_univ] at hcompl
  have hmono := measureReal_mono (μ := uniformSeqMeasure) hgood_sub
  refine ⟨p, hp0, hp_ub, T, hT_ge, by linarith, ?_⟩
  exact (measureReal_mono hsol_sub (measure_ne_top uniformSeqMeasure E_any)).trans hE_any_le

/-- Formal refutation of the `log(1 / p)`-free `O(1 / p)` fixed-direction positivity threshold:
there is no universal constant `C > 0` such that
`T ≥ C max(1, τ^{10}) / (p (1 - p)^2 (1 - ‖A^*‖)^2) · log(1 / δ)` suffices for
`∑_{t < T} z_t^i(y) > 0` with probability at least `1 - δ` across all `p ∈ (0, 1)`. -/
theorem not_inv_p_directional_margin_bound :
    ¬ ∃ C > (0 : ℝ),
      ∀ (x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2)) (hx0 : Measurable x0)
        (w α β : ℕ → UniformSeqSpace → EuclideanSpace ℝ (Fin 2)) (hw : ∀ t, Measurable (w t))
        (A_star : Matrix (Fin 2) (Fin 2) ℝ) (p σ_w lam δ : ℝ),
        IsStableMatrix A_star →
        HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w uniformSeqMeasure →
        HasProbabilisticAttack (canonicalFiltration hx0 hw) w p uniformSeqMeasure →
        IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam uniformSeqMeasure →
        IsSignRestrictedAttack (canonicalFiltration hx0 hw) w α β uniformSeqMeasure →
        0 < δ → δ ≤ 1 →
        ∀ (y : EuclideanSpace ℝ (Fin 2)),
          y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          ∀ (i : Fin 2) (T : ℕ),
            C * (max 1 ((σ_w / lam) ^ 10) /
              (p * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) * Real.log (1 / δ) ≤ (T : ℝ) →
            1 - δ ≤ uniformSeqMeasure.real {ω |
              0 < ∑ t ∈ Finset.range T,
                zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y} := by
  rintro ⟨C, hC, hall⟩
  set C₀ : ℝ := C * 2 ^ 10
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨p, hp0, hp_ub, T, hT_ge, hprob_zero, _⟩ := errataCounterexample2d_nonunique_at_inv_p hC₀
  obtain ⟨hA, hpsi2, hp_att, hnd, hsign⟩ := errataCounterexample2d_assumptions hp0 hp_ub
  have hthr : C * (max 1 ((2 / Real.sqrt 2) ^ 10) /
      (p * (1 - p) ^ 2 * (1 - ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖) ^ 2)) *
      Real.log (1 / (1 / 2 : ℝ)) ≤ (T : ℝ) := by
    have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      have h2 : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
      rw [h2, ← Real.log_exp 1]
      exact Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hlog2_nn : 0 ≤ Real.log (1 / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
    have hrt_pow : max 1 ((2 / Real.sqrt 2) ^ 10) ≤ 32 := by
      have hdiv : 2 / Real.sqrt 2 = Real.sqrt 2 := by
        have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
        field_simp [hpos.ne']; rw [Real.sq_sqrt zero_le_two]
      have hp10 : (Real.sqrt 2) ^ 10 = 32 := by
        calc
          (Real.sqrt 2) ^ 10 = ((Real.sqrt 2) ^ 2) ^ 5 := by ring
          _ = 2 ^ 5 := by rw [Real.sq_sqrt zero_le_two]
          _ = 32 := by norm_num
      rw [hdiv, hp10]; norm_num
    have h1p_sq : (1 / 2 : ℝ) ≤ (1 - p) ^ 2 := by nlinarith
    rw [norm_zero, sub_zero, one_pow, mul_one]
    have hfrac : max 1 ((2 / Real.sqrt 2) ^ 10) / (p * (1 - p) ^ 2) ≤ 2 ^ 10 / p := by
      rw [div_le_div_iff₀ (by positivity) hp0]
      nlinarith
    calc
      C * (max 1 ((2 / Real.sqrt 2) ^ 10) / (p * (1 - p) ^ 2)) * Real.log (1 / (1 / 2 : ℝ))
        ≤ C * (2 ^ 10 / p) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfrac hC.le) hlog2 hlog2_nn (by positivity)
      _ = C₀ / p := by simp only [C₀]; ring
      _ ≤ (T : ℝ) := hT_ge
  have hclaim := hall (fun _ ↦ 0) measurable_const
    (errataCounterexampleAttack2d p) (errataCounterexampleAttack2d p)
    (fun _ _ ↦ WithLp.toLp 2 ![1, 1]) (errataCounterexampleAttack2d_measurable p)
    0 p 2 (Real.sqrt 2) (1 / 2) hA hpsi2 hp_att hnd hsign (by norm_num) (by norm_num)
    perpUnitVec2d perpUnitVec2d_mem_sphere 0 T hthr
  let Pos_ev : Set UniformSeqSpace := {ω |
    0 < ∑ t ∈ Finset.range T,
      zVar (fun s ↦ stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) s ω)
        (fun s ↦ errataCounterexampleAttack2d p s ω) t 0 perpUnitVec2d}
  have hPos_m : MeasurableSet Pos_ev := by
    let hw := errataCounterexampleAttack2d_measurable p
    have hpre : Pos_ev =
        (fun ω ↦ ∑ t ∈ Finset.range T,
          zVar (fun s ↦ stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) s ω)
            (fun s ↦ errataCounterexampleAttack2d p s ω) t 0 perpUnitVec2d) ⁻¹' Set.Ioi 0 := by
      ext ω; simp [Pos_ev]
    rw [hpre]
    refine measurableSet_Ioi.preimage (Finset.measurable_sum (Finset.range T) fun t _ ↦ ?_)
    have hxt : Measurable (fun ω ↦
        stateSeq (0 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 0)
          (errataCounterexampleAttack2d p) t ω) :=
      (stateSeq_measurable 0 measurable_const hw t).mono
        ((canonicalFiltration measurable_const hw).le t) le_rfl
    have hw0 : Measurable (fun ω ↦ errataCounterexampleAttack2d p t ω 0) :=
      ((EuclideanSpace.proj 0).continuous.measurable).comp (hw t)
    have hin : Measurable (fun ω ↦
        inner ℝ perpUnitVec2d
          (stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) t ω)) :=
      ((continuous_const (y := perpUnitVec2d)).inner continuous_id).measurable.comp hxt
    have hsgn : Measurable (fun ω ↦ Real.sign (errataCounterexampleAttack2d p t ω 0)) := by
      have heq : (fun ω ↦ Real.sign (errataCounterexampleAttack2d p t ω 0)) =
          fun ω ↦ if 0 < errataCounterexampleAttack2d p t ω 0 then (1 : ℝ)
            else if errataCounterexampleAttack2d p t ω 0 < 0 then -1 else 0 := by
        ext ω; split_ifs with h1 h2
        · exact Real.sign_of_pos h1
        · exact Real.sign_of_neg h2
        · rw [show errataCounterexampleAttack2d p t ω 0 = 0 by linarith, Real.sign_zero]
      rw [heq]
      exact Measurable.ite (measurableSet_Ioi.preimage hw0) measurable_const
        (Measurable.ite (measurableSet_Iio.preimage hw0) measurable_const measurable_const)
    exact Measurable.ite ((measurableSet_singleton 0).preimage hw0)
      (continuous_abs.measurable.comp hin) (hin.mul hsgn)
  have hsub_compl : {ω |
      ∑ t ∈ Finset.range T,
        zVar (fun s ↦ stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) s ω)
          (fun s ↦ errataCounterexampleAttack2d p s ω) t 0 perpUnitVec2d = 0 ∧
      (∀ α : ℝ,
        l1EstimatorObj (fun s ↦ stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) s ω)
          T (α • perpRankOneMatrix2d) =
        l1EstimatorObj (fun s ↦ stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) s ω)
          T 0) ∧
      l1EstimatorSolutions
        (fun s ↦ stateSeq 0 (fun _ ↦ 0) (errataCounterexampleAttack2d p) s ω) T ≠ {0}} ⊆
      Pos_evᶜ := fun _ hω hpos ↦ by simp only [Pos_ev, Set.mem_ofPred_eq] at hpos; linarith [hω.1]
  have hcompl := measureReal_add_measureReal_compl (μ := uniformSeqMeasure) hPos_m
  rw [probReal_univ] at hcompl
  have hle_compl := hprob_zero.trans (measureReal_mono hsub_compl)
  change 1 - (1 / 2 : ℝ) ≤ uniformSeqMeasure.real Pos_ev at hclaim
  linarith

/-- Formal refutation of the `log(1 / p)`-free `O(1 / p)` exact-recovery threshold under
sign-restricted disturbances: there is no universal constant `C > 0` such that
`T ≥ C d max(1, τ^{10}) / (p (1 - p)^2 (1 - ‖A^*‖)^2) · max(1, log(d τ / (δ (1 - p) (1 - ‖A^*‖))))`
suffices for unique `l₁`-recovery with probability at least `1 - δ` across all `p ∈ (0, 1)`. -/
theorem not_inv_p_signRestricted_exactRecovery :
    ¬ ∃ C > (0 : ℝ),
      ∀ (x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2)) (hx0 : Measurable x0)
        (w α β : ℕ → UniformSeqSpace → EuclideanSpace ℝ (Fin 2)) (hw : ∀ t, Measurable (w t))
        (A_star : Matrix (Fin 2) (Fin 2) ℝ) (p σ_w lam δ : ℝ),
        IsStableMatrix A_star →
        HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w uniformSeqMeasure →
        HasProbabilisticAttack (canonicalFiltration hx0 hw) w p uniformSeqMeasure →
        IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam uniformSeqMeasure →
        IsSignRestrictedAttack (canonicalFiltration hx0 hw) w α β uniformSeqMeasure →
        0 < δ → δ ≤ 1 →
        ∀ T : ℕ,
          C * ((2 : ℝ) * max 1 ((σ_w / lam) ^ 10) /
            (p * (1 - p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
            max 1 (Real.log ((2 : ℝ) * (σ_w / lam) /
              (δ * (1 - p) * (1 - ‖A_star‖)))) ≤ (T : ℝ) →
          1 - δ ≤ uniformSeqMeasure.real
            {ω | l1EstimatorSolutions (fun s ↦ stateSeq A_star x0 w s ω) T = {A_star}} := by
  rintro ⟨C, hC, hall⟩
  set C₀ : ℝ := C * 2 ^ 12
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨p, hp0, hp_ub, T, hT_ge, _, hsol_le⟩ := errataCounterexample2d_nonunique_at_inv_p hC₀
  obtain ⟨hA, hpsi2, hp_att, hnd, hsign⟩ := errataCounterexample2d_assumptions hp0 hp_ub
  have hthr : C * ((2 : ℝ) * max 1 ((2 / Real.sqrt 2) ^ 10) /
      (p * (1 - p) ^ 2 * (1 - ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖) ^ 2)) *
      max 1 (Real.log ((2 : ℝ) * (2 / Real.sqrt 2) /
        ((1 / 2 : ℝ) * (1 - p) * (1 - ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖)))) ≤ (T : ℝ) := by
    rw [norm_zero, sub_zero, one_pow, mul_one, mul_one]
    have htau : 2 / Real.sqrt 2 = Real.sqrt 2 := by
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      field_simp [hpos.ne']; rw [Real.sq_sqrt zero_le_two]
    rw [htau]
    have hp10 : max 1 ((Real.sqrt 2) ^ 10) ≤ 32 := by
      have hsq5 : (Real.sqrt 2) ^ 10 = 32 := by
        calc
          (Real.sqrt 2) ^ 10 = ((Real.sqrt 2) ^ 2) ^ 5 := by ring
          _ = 2 ^ 5 := by rw [Real.sq_sqrt zero_le_two]
          _ = 32 := by norm_num
      rw [hsq5]; norm_num
    have h1p : 1 / 2 ≤ 1 - p := by linarith
    have h1p_sq : 1 / 4 ≤ (1 - p) ^ 2 := by nlinarith
    have hrt2_le : Real.sqrt 2 ≤ 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h4]; exact Real.sqrt_le_sqrt (by norm_num)
    have hlog_le : max 1 (Real.log ((2 : ℝ) * Real.sqrt 2 / ((1 / 2 : ℝ) * (1 - p)))) ≤ 4 := by
      refine max_le (by norm_num) ?_
      have harg_le : (2 : ℝ) * Real.sqrt 2 / ((1 / 2 : ℝ) * (1 - p)) ≤ 16 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he4]
        exact (by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ zero_le_two h2e 4)
      rw [← Real.log_exp 4]
      exact Real.log_le_log (by positivity) (harg_le.trans hexp4)
    have hfrac : (2 : ℝ) * max 1 ((Real.sqrt 2) ^ 10) / (p * (1 - p) ^ 2) ≤ 2 ^ 10 / p := by
      rw [div_le_div_iff₀ (by positivity) hp0]; nlinarith
    calc
      C * ((2 : ℝ) * max 1 ((Real.sqrt 2) ^ 10) / (p * (1 - p) ^ 2)) *
          max 1 (Real.log ((2 : ℝ) * Real.sqrt 2 / ((1 / 2 : ℝ) * (1 - p))))
        ≤ C * (2 ^ 10 / p) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfrac hC.le) hlog_le
            (zero_le_one.trans (le_max_left 1 _)) (by positivity)
      _ = C₀ / p := by simp only [C₀]; ring
      _ ≤ (T : ℝ) := hT_ge
  have hclaim := hall (fun _ ↦ 0) measurable_const
    (errataCounterexampleAttack2d p) (errataCounterexampleAttack2d p)
    (fun _ _ ↦ WithLp.toLp 2 ![1, 1]) (errataCounterexampleAttack2d_measurable p)
    0 p 2 (Real.sqrt 2) (1 / 2) hA hpsi2 hp_att hnd hsign (by norm_num) (by norm_num) T hthr
  linarith

/-- Formal refutation of the `log(1 / p)`-free `O(1 / p)` exact-recovery threshold under arbitrary
noncentral disturbances with `0 < p < 1 / 2`: there is no universal constant `C > 0` such that
`T ≥ C d max(1, τ^{10}) / (p (1 - 2 p)^2 (1 - ‖A^*‖)^2) ·`
`max(1, log(d τ / (δ (1 - 2 p) (1 - ‖A^*‖))))`
suffices for unique `l₁`-recovery with probability at least `1 - δ` across all `p ∈ (0, 1 / 2)`. -/
theorem not_inv_p_arbitrary_exactRecovery :
    ¬ ∃ C > (0 : ℝ),
      ∀ (x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2)) (hx0 : Measurable x0)
        (w : ℕ → UniformSeqSpace → EuclideanSpace ℝ (Fin 2)) (hw : ∀ t, Measurable (w t))
        (A_star : Matrix (Fin 2) (Fin 2) ℝ) (p σ_w lam δ : ℝ),
        IsStableMatrix A_star →
        HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w uniformSeqMeasure →
        HasProbabilisticAttack (canonicalFiltration hx0 hw) w p uniformSeqMeasure →
        IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam uniformSeqMeasure →
        p < 1 / 2 →
        0 < δ → δ ≤ 1 →
        ∀ T : ℕ,
          C * ((2 : ℝ) * max 1 ((σ_w / lam) ^ 10) /
            (p * (1 - 2 * p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
            max 1 (Real.log ((2 : ℝ) * (σ_w / lam) /
              (δ * (1 - 2 * p) * (1 - ‖A_star‖)))) ≤ (T : ℝ) →
          1 - δ ≤ uniformSeqMeasure.real
            {ω | l1EstimatorSolutions (fun s ↦ stateSeq A_star x0 w s ω) T = {A_star}} := by
  rintro ⟨C, hC, hall⟩
  set C₀ : ℝ := C * 2 ^ 12
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨p, hp0, hp_ub, T, hT_ge, _, hsol_le⟩ := errataCounterexample2d_nonunique_at_inv_p hC₀
  obtain ⟨hA, hpsi2, hp_att, hnd, _⟩ := errataCounterexample2d_assumptions hp0 hp_ub
  have hthr : C * ((2 : ℝ) * max 1 ((2 / Real.sqrt 2) ^ 10) /
      (p * (1 - 2 * p) ^ 2 * (1 - ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖) ^ 2)) *
      max 1 (Real.log ((2 : ℝ) * (2 / Real.sqrt 2) /
        ((1 / 2 : ℝ) * (1 - 2 * p) * (1 - ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖)))) ≤ (T : ℝ) := by
    rw [norm_zero, sub_zero, one_pow, mul_one, mul_one]
    have htau : 2 / Real.sqrt 2 = Real.sqrt 2 := by
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      field_simp [hpos.ne']; rw [Real.sq_sqrt zero_le_two]
    rw [htau]
    have hp10 : max 1 ((Real.sqrt 2) ^ 10) ≤ 32 := by
      have hsq5 : (Real.sqrt 2) ^ 10 = 32 := by
        calc
          (Real.sqrt 2) ^ 10 = ((Real.sqrt 2) ^ 2) ^ 5 := by ring
          _ = 2 ^ 5 := by rw [Real.sq_sqrt zero_le_two]
          _ = 32 := by norm_num
      rw [hsq5]; norm_num
    have h12p : 1 / 2 ≤ 1 - 2 * p := by linarith
    have h12p_sq : 1 / 4 ≤ (1 - 2 * p) ^ 2 := by nlinarith
    have hrt2_le : Real.sqrt 2 ≤ 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h4]; exact Real.sqrt_le_sqrt (by norm_num)
    have hlog_le : max 1 (Real.log ((2 : ℝ) * Real.sqrt 2 / ((1 / 2 : ℝ) * (1 - 2 * p)))) ≤ 4 := by
      refine max_le (by norm_num) ?_
      have harg_le : (2 : ℝ) * Real.sqrt 2 / ((1 / 2 : ℝ) * (1 - 2 * p)) ≤ 16 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [he4]
        exact (by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ zero_le_two h2e 4)
      rw [← Real.log_exp 4]
      exact Real.log_le_log (by positivity) (harg_le.trans hexp4)
    have hfrac : (2 : ℝ) * max 1 ((Real.sqrt 2) ^ 10) / (p * (1 - 2 * p) ^ 2) ≤ 2 ^ 10 / p := by
      rw [div_le_div_iff₀ (by positivity) hp0]; nlinarith
    calc
      C * ((2 : ℝ) * max 1 ((Real.sqrt 2) ^ 10) / (p * (1 - 2 * p) ^ 2)) *
          max 1 (Real.log ((2 : ℝ) * Real.sqrt 2 / ((1 / 2 : ℝ) * (1 - 2 * p))))
        ≤ C * (2 ^ 10 / p) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfrac hC.le) hlog_le
            (zero_le_one.trans (le_max_left 1 _)) (by positivity)
      _ = C₀ / p := by simp only [C₀]; ring
      _ ≤ (T : ℝ) := hT_ge
  have hclaim := hall (fun _ ↦ 0) measurable_const
    (errataCounterexampleAttack2d p) (errataCounterexampleAttack2d_measurable p)
    0 p 2 (Real.sqrt 2) (1 / 2) hA hpsi2 hp_att hnd (by linarith)
    (by norm_num) (by norm_num) T hthr
  linarith

end ErrataCounterexample

end Papers.arxiv_2410_03218
