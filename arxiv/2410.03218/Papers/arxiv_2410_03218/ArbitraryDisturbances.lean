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

public import Papers.arxiv_2410_03218.SymmAssumptions

/-!
# Exact Recovery under Arbitrary Adversarial Noncentral Disturbances (`Theorem 3`)

This module completes the proof of `Theorem 3` (`pless5`, `eq. timeeq3`) of Kim and Lavaei (2025):
without requiring sign symmetry (`Assumption 5`), whenever the conditional attack probability
satisfies `0 < p < 1/2`, the `l₁`-norm estimator achieves finite-time exact recovery of `A^*`
with probability at least `1 - δ` after `T` steps, matching `Theorem 2` with `1 - p` replaced by
`1 - 2p`.

The proof passes to the vanishing-perturbation limit `ε_k = σ_w / (√d · (k + 1)) → 0^+` on the
symmetrized coupling `w_t^{(ε_k)}`, showing that the directional margin `∑_{t=0}^{T-1} z_t^i(y)`
remains strictly positive uniformly on the unit sphere `𝕊^{d-1}` (`eq. finafafaf`).

## Main declarations

* `Papers.arxiv_2410_03218.forall_sphere_zVar_sum_ge_of_arbitrary`: uniform directional lower
  bound (`eq. finafafaf`) obtained in the `ε_k → 0^+` limit.
* `Papers.arxiv_2410_03218.exactRecovery_arbitrary`: `Theorem 3` (`pless5`, `eq. timeeq3`).
* `Papers.arxiv_2410_03218.achievesFiniteTimeExactRecovery_arbitrary`: finite-time exact
  recovery (`Definition 4`) under arbitrary noncentral disturbances with `0 < p < 1/2`.

## Source correspondence

* Section V-C (`Theorem 3` / `pless5`, `eq. timeeq3`, `eq. finafafaf`) in
  `ACC.tex` (arXiv:2410.03218v1).

## Formalization notes

* `exactRecovery_arbitrary` incorporates explicit `p`-dependence alongside linear scaling in `d`
  and `log(1 / δ)` (`not_inv_p_arbitrary_exactRecovery` in `ErrataCounterexample.lean`;
  `README.md#formalization-notes` §2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_03218

section VanishingCouplingLimit

variable {d : ℕ}

/-- Trajectory perturbation bound for a stable matrix `‖A^*‖ < 1`: if `‖v₁ s - v₂ s‖ ≤ η` for
all `s < t`, then `‖detStateSeq A_star x0 v₁ t - detStateSeq A_star x0 v₂ t‖ ≤ t * η`. -/
private lemma norm_detStateSeq_sub_le (A_star : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsStableMatrix A_star) (x0 : EuclideanSpace ℝ (Fin d))
    (v₁ v₂ : ℕ → EuclideanSpace ℝ (Fin d)) {η : ℝ}
    (hv : ∀ s, ‖v₁ s - v₂ s‖ ≤ η) (t : ℕ) :
    ‖detStateSeq A_star x0 v₁ t - detStateSeq A_star x0 v₂ t‖ ≤ (t : ℝ) * η := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [detStateSeq_succ, detStateSeq_succ]
    have hrew : (Matrix.toEuclideanLin A_star (detStateSeq A_star x0 v₁ t) + v₁ t) -
        (Matrix.toEuclideanLin A_star (detStateSeq A_star x0 v₂ t) + v₂ t) =
        Matrix.toEuclideanLin A_star (detStateSeq A_star x0 v₁ t - detStateSeq A_star x0 v₂ t) +
          (v₁ t - v₂ t) := by
      rw [map_sub]
      abel
    rw [hrew]
    have hlin : ‖Matrix.toEuclideanLin A_star
        (detStateSeq A_star x0 v₁ t - detStateSeq A_star x0 v₂ t)‖ ≤
        ‖A_star‖ * ‖detStateSeq A_star x0 v₁ t - detStateSeq A_star x0 v₂ t‖ :=
      ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanLin A_star).toContinuousLinearMap
        (detStateSeq A_star x0 v₁ t - detStateSeq A_star x0 v₂ t)
    have hmul : ‖A_star‖ * ‖detStateSeq A_star x0 v₁ t - detStateSeq A_star x0 v₂ t‖ ≤
        1 * ((t : ℝ) * η) :=
      mul_le_mul hA.le ih (norm_nonneg _) zero_le_one
    calc
      ‖Matrix.toEuclideanLin A_star (detStateSeq A_star x0 v₁ t - detStateSeq A_star x0 v₂ t) +
          (v₁ t - v₂ t)‖
        ≤ ‖Matrix.toEuclideanLin A_star
            (detStateSeq A_star x0 v₁ t - detStateSeq A_star x0 v₂ t)‖ + ‖v₁ t - v₂ t‖ :=
          norm_add_le _ _
      _ ≤ 1 * ((t : ℝ) * η) + η := add_le_add (hlin.trans hmul) (hv t)
      _ = ((t + 1 : ℕ) : ℝ) * η := by push_cast; ring

/-- Stepwise directional margin lower bound (`eq. finafafaf`): if `w' t` agrees with `w t`
whenever `w t ≠ 0` and `‖x' t - x t‖ ≤ δ_x`, then for any unit vector `y` (`‖y‖ = 1`),
`zVar x w t i y ≥ zVar x' w' t i y - δ_x`. -/
private lemma zVar_ge_of_support_agree {x x' w w' : ℕ → EuclideanSpace ℝ (Fin d)}
    {t : ℕ} {i : Fin d} {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ = 1)
    {δ_x : ℝ} (hx_diff : ‖x' t - x t‖ ≤ δ_x)
    (hagree : w t ≠ 0 → w' t = w t) :
    zVar x' w' t i y - δ_x ≤ zVar x w t i y := by
  have hinner_diff : |inner ℝ y (x' t) - inner ℝ y (x t)| ≤ δ_x := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm y (x' t - x t)).trans
      (by rw [hy, one_mul]; exact hx_diff)
  by_cases hwi : w t i = 0
  · rw [zVar_of_eq_zero hwi]
    have hz'_le : zVar x' w' t i y ≤ |inner ℝ y (x' t)| := by
      by_cases hwi' : w' t i = 0
      · rw [zVar_of_eq_zero hwi']
      · rw [zVar_of_ne_zero hwi']
        have hs : |Real.sign (w' t i)| ≤ 1 := by
          rcases lt_trichotomy (w' t i) 0 with hn | hz | hp
          · rw [Real.sign_of_neg hn]; norm_num
          · exact False.elim (hwi' hz)
          · rw [Real.sign_of_pos hp]; norm_num
        calc
          inner ℝ y (x' t) * Real.sign (w' t i)
            ≤ |inner ℝ y (x' t) * Real.sign (w' t i)| := le_abs_self _
          _ = |inner ℝ y (x' t)| * |Real.sign (w' t i)| := abs_mul _ _
          _ ≤ |inner ℝ y (x' t)| * 1 :=
              mul_le_mul_of_nonneg_left hs (abs_nonneg _)
          _ = |inner ℝ y (x' t)| := mul_one _
    have habs_sub : |inner ℝ y (x' t)| - |inner ℝ y (x t)| ≤ δ_x :=
      (abs_sub_abs_le_abs_sub _ _).trans hinner_diff
    linarith
  · have hwt_ne : w t ≠ 0 := fun hz ↦ hwi (by simp [hz])
    have hw'_eq : w' t = w t := hagree hwt_ne
    have hwi' : w' t i ≠ 0 := by rw [hw'_eq]; exact hwi
    rw [zVar_of_ne_zero hwi, zVar_of_ne_zero hwi', hw'_eq]
    have hs : |Real.sign (w t i)| ≤ 1 := by
      rcases lt_trichotomy (w t i) 0 with hn | hz | hp
      · rw [Real.sign_of_neg hn]; norm_num
      · exact False.elim (hwi hz)
      · rw [Real.sign_of_pos hp]; norm_num
    have hprod : |(inner ℝ y (x' t) - inner ℝ y (x t)) * Real.sign (w t i)| ≤ δ_x := by
      rw [abs_mul]
      calc
        |inner ℝ y (x' t) - inner ℝ y (x t)| * |Real.sign (w t i)|
          ≤ δ_x * 1 := mul_le_mul hinner_diff hs (abs_nonneg _)
            ((norm_nonneg _).trans hx_diff)
        _ = δ_x := mul_one _
    have hsub_le : (inner ℝ y (x' t) - inner ℝ y (x t)) * Real.sign (w t i) ≤ δ_x :=
      (le_abs_self _).trans hprod
    linarith [sub_mul (inner ℝ y (x' t)) (inner ℝ y (x t)) (Real.sign (w t i))]

/-- Continuity of `y ↦ ∑_{t < T} zVar x w t i y` on `EuclideanSpace ℝ (Fin d)`. -/
private lemma continuous_sum_zVar (x w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (i : Fin d) :
    Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ t ∈ Finset.range T, zVar x w t i y := by
  induction T with
  | zero =>
    simp [continuous_const]
  | succ T ih =>
    simp only [Finset.sum_range_succ]
    refine ih.add ?_
    by_cases hwi : w T i = 0
    · have heq : zVar x w T i = fun y ↦ |inner ℝ y (x T)| := by
        ext y; exact zVar_of_eq_zero hwi y
      rw [heq]
      exact continuous_abs.comp (continuous_id.inner (continuous_const (y := x T)))
    · have heq : zVar x w T i = fun y ↦ inner ℝ y (x T) * Real.sign (w T i) := by
        ext y; exact zVar_of_ne_zero hwi y
      rw [heq]
      exact (continuous_id.inner (continuous_const (y := x T))).mul continuous_const

/-- On the unit sphere `S`, the set `{z : S | c ≤ ∑_{t < T} zVar x w t i z.1}` is closed. -/
private lemma isClosed_sphere_sum_zVar_ge (x w : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (i : Fin d) (c : ℝ) :
    IsClosed {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      c ≤ ∑ t ∈ Finset.range T, zVar x w t i z.1} :=
  isClosed_Ici.preimage ((continuous_sum_zVar x w T i).comp continuous_subtype_val)

/-- Uniform directional margin lower bound (`eq. finafafaf`) under arbitrary adversarial
noncentral disturbances with `0 < p < 1/2`. -/
theorem forall_sphere_zVar_sum_ge_of_arbitrary {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [NeZero d] (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {p σ_w lam : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : IsStableMatrix A_star)
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam μ)
    (hp_half : p < 1 / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {T : ℕ}
    (hT_ge : 2 ^ 85 * (d : ℝ) *
      (max 1 (((2 * σ_w) / (lam / Real.sqrt 2)) ^ 12) /
        ((2 * p) ^ 14 * (1 - 2 * p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
      max 1 (Real.log ((d : ℝ) * max 1 ((2 * σ_w) / (lam / Real.sqrt 2)) /
        (δ * (2 * p) * (1 - 2 * p) * (1 - ‖A_star‖)))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      (2 * p) ^ 4 * (1 - 2 * p) * (lam / Real.sqrt 2) ^ 4 /
        (2 * 2240000 * (2 * σ_w) ^ 3) * (T : ℝ) ≤
        ∑ t ∈ Finset.range T,
          zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y} := by
  have hp0 : 0 < p := hp.1
  have hσ0 : 0 < σ_w := hpsi2.1
  have hlam0 : 0 < lam := hnd.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (NeZero.pos d)
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  let μ' : Measure (Ω × UniformSeqSpace) := μ.prod uniformSeqMeasure
  let x0' : Ω × UniformSeqSpace → EuclideanSpace ℝ (Fin d) := fun ωu ↦ x0 ωu.1
  have hx0' : Measurable x0' := hx0.comp measurable_fst
  let ε : ℕ → ℝ := fun k ↦ σ_w / (Real.sqrt (d : ℝ) * ((k : ℝ) + 1))
  have hε0 : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_ub : ∀ k, Real.sqrt (d : ℝ) * ε k ≤ σ_w := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have heq : Real.sqrt (d : ℝ) * ε k = σ_w / ((k : ℝ) + 1) := by
      dsimp [ε]
      field_simp [hsqrt_d_pos.ne']
    rw [heq]
    exact div_le_self hσ0.le hk1
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  let c₀ : ℝ := (2 * p) ^ 4 * (1 - 2 * p) * (lam / Real.sqrt 2) ^ 4 /
    (2 * 2240000 * (2 * σ_w) ^ 3) * (T : ℝ)
  let M : ℕ → Set (Ω × UniformSeqSpace) := fun k ↦
    {ωu | ∀ (i : Fin d), ∀ y ∈ D,
      c₀ ≤ ∑ t ∈ Finset.range T,
        zVar (fun s ↦ stateSeq A_star x0' (symmAttackVec hx0 hw p μ (ε k)) s ωu)
          (fun s ↦ symmAttackVec hx0 hw p μ (ε k) s ωu) t i y.1}
  have hM_meas : ∀ k, MeasurableSet (M k) := by
    intro k
    let wk := symmAttackVec hx0 hw p μ (ε k)
    have hwk_m := symmAttackVec_measurable hx0 hw p μ (ε k)
    have hM_eq : M k = ⋂ (i : Fin d) (y ∈ D),
        {ωu | c₀ ≤ ∑ t ∈ Finset.range T,
          zVar (fun s ↦ stateSeq A_star x0' wk s ωu) (fun s ↦ wk s ωu) t i y.1} := by
      ext ωu
      simp [M, wk]
    rw [hM_eq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.biInter hD_count fun y _ ↦ ?_
    refine measurableSet_Ici.preimage
      (Finset.measurable_fun_sum (s := Finset.range T)
        (f := fun t ωu ↦ zVar (fun s ↦ stateSeq A_star x0' wk s ωu) (fun s ↦ wk s ωu) t i y.1)
        fun t _ ↦ ?_)
    have hxt : Measurable (fun ωu ↦ stateSeq A_star x0' wk t ωu) :=
      (stateSeq_measurable A_star hx0' hwk_m t).mono
        ((canonicalFiltration hx0' hwk_m).le t) le_rfl
    have hwi : Measurable (fun ωu ↦ wk t ωu i) :=
      ((EuclideanSpace.proj i).continuous.measurable).comp (hwk_m t)
    have hinner_m : Measurable (fun ωu ↦ inner ℝ y.1 (stateSeq A_star x0' wk t ωu)) :=
      ((continuous_const (y := y.1)).inner continuous_id).measurable.comp hxt
    have hsign_m : Measurable (fun ωu ↦ Real.sign (wk t ωu i)) := by
      have heq : (fun ωu ↦ Real.sign (wk t ωu i)) =
          fun ωu ↦ if 0 < wk t ωu i then (1 : ℝ) else if wk t ωu i < 0 then -1 else 0 := by
        ext ωu
        split_ifs with h1 h2
        · exact Real.sign_of_pos h1
        · exact Real.sign_of_neg h2
        · have h0 : wk t ωu i = 0 := by linarith
          rw [h0, Real.sign_zero]
      rw [heq]
      exact Measurable.ite (measurableSet_Ioi.preimage hwi) measurable_const
        (Measurable.ite (measurableSet_Iio.preimage hwi) measurable_const measurable_const)
    exact Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage hwi)
      (continuous_abs.measurable.comp hinner_m) (hinner_m.mul hsign_m)
  have hM_prob : ∀ k, 1 - δ ≤ μ'.real (M k) := by
    intro k
    let wk := symmAttackVec hx0 hw p μ (ε k)
    have hwk_m := symmAttackVec_measurable hx0 hw p μ (ε k)
    have hwk_adapt : ∀ t, Measurable[(canonicalFiltration hx0' hwk_m) (t + 1)] (wk t) := fun t ↦
      (comap_measurable (wk t)).mono
        (le_sup_of_le_right (le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl)) le_rfl
    obtain ⟨hpsi2_k, hp_k, hnd_k, hsign_k⟩ :=
      symmAttackVec_assumptions hx0 hw hpsi2 hp hnd hp_half (hε0 k) (hε_ub k)
    have hrec_k := forall_sphere_zVar_sum_ge_of_signRestricted A_star hx0' hwk_m hwk_adapt
      hA hpsi2_k hp_k hnd_k hsign_k hδ0 hδ1 hT_ge
    refine hrec_k.trans (measureReal_mono fun ωu hωu i y _ ↦ ?_)
    exact (hωu i y.1 y.property).le
  let H : ℕ → Set (Ω × UniformSeqSpace) := fun n ↦ ⋃ k ≥ n, M k
  have hH_meas : ∀ n, MeasurableSet (H n) := fun n ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hM_meas k
  have hH_anti : Antitone H := by
    intro m n hmn
    refine Set.iUnion₂_mono' fun k hk ↦ ⟨k, le_trans hmn hk, Set.Subset.rfl⟩
  have hH_prob : ∀ n, 1 - δ ≤ μ'.real (H n) := fun n ↦
    (hM_prob n).trans (measureReal_mono (Set.subset_iUnion₂_of_subset n le_rfl Set.Subset.rfl))
  have hlim_prob : 1 - δ ≤ μ'.real (⋂ n, H n) := by
    have htend : Tendsto (fun n ↦ μ' (H n)) atTop (nhds (μ' (⋂ n, H n))) :=
      tendsto_measure_iInter_atTop (fun n ↦ (hH_meas n).nullMeasurableSet) hH_anti
        ⟨0, measure_ne_top μ' _⟩
    have htend_real : Tendsto (fun n ↦ μ'.real (H n)) atTop (nhds (μ'.real (⋂ n, H n))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ' _)).tendsto.comp htend
    exact ge_of_tendsto' htend_real hH_prob
  let G_base : Set Ω := {ω | ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
    y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
    c₀ ≤ ∑ t ∈ Finset.range T,
      zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y}
  have hsub_base : (⋂ n, H n) ⊆ G_base.preimage Prod.fst := by
    intro ωu hωu i y hy
    have hD_ge : ∀ z ∈ D, c₀ ≤ ∑ t ∈ Finset.range T,
        zVar (fun s ↦ stateSeq A_star x0 w s ωu.1) (fun s ↦ w s ωu.1) t i z.1 := by
      intro z hzD
      have hz_norm : ‖z.1‖ = 1 := by
        have hz_prop := z.property
        rw [Metric.mem_sphere, dist_zero_right] at hz_prop
        exact hz_prop
      have hterm_ge : ∀ k : ℕ,
          ∑ t ∈ Finset.range T,
            zVar (fun s ↦ stateSeq A_star x0' (symmAttackVec hx0 hw p μ (ε k)) s ωu)
              (fun s ↦ symmAttackVec hx0 hw p μ (ε k) s ωu) t i z.1 -
            (T : ℝ) * ((T : ℝ) * (σ_w / ((k : ℝ) + 1))) ≤
          ∑ t ∈ Finset.range T,
            zVar (fun s ↦ stateSeq A_star x0 w s ωu.1) (fun s ↦ w s ωu.1) t i z.1 := by
        intro k
        have hw_diff : ∀ s, ‖symmAttackVec hx0 hw p μ (ε k) s ωu - w s ωu.1‖ ≤
            σ_w / ((k : ℝ) + 1) := by
          intro s
          have h1 := norm_symmAttackVec_sub_le hx0 hw p μ (hε0 k) s ωu
          have h2 : Real.sqrt (d : ℝ) * ε k = σ_w / ((k : ℝ) + 1) := by
            dsimp [ε]
            field_simp [hsqrt_d_pos.ne']
          linarith
        have hx_diff : ∀ t, ‖stateSeq A_star x0' (symmAttackVec hx0 hw p μ (ε k)) t ωu -
            stateSeq A_star x0 w t ωu.1‖ ≤ (t : ℝ) * (σ_w / ((k : ℝ) + 1)) := fun t ↦
          norm_detStateSeq_sub_le A_star hA (x0 ωu.1)
            (fun s ↦ symmAttackVec hx0 hw p μ (ε k) s ωu) (fun s ↦ w s ωu.1)
            hw_diff t
        have hstep_ge : ∀ t ∈ Finset.range T,
            zVar (fun s ↦ stateSeq A_star x0' (symmAttackVec hx0 hw p μ (ε k)) s ωu)
              (fun s ↦ symmAttackVec hx0 hw p μ (ε k) s ωu) t i z.1 -
              (T : ℝ) * (σ_w / ((k : ℝ) + 1)) ≤
            zVar (fun s ↦ stateSeq A_star x0 w s ωu.1) (fun s ↦ w s ωu.1) t i z.1 := by
          intro t ht
          rw [Finset.mem_range] at ht
          have ht_le : (t : ℝ) * (σ_w / ((k : ℝ) + 1)) ≤ (T : ℝ) * (σ_w / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le) (by positivity)
          exact zVar_ge_of_support_agree
            (w := fun s ↦ w s ωu.1)
            (w' := fun s ↦ symmAttackVec hx0 hw p μ (ε k) s ωu)
            hz_norm ((hx_diff t).trans ht_le)
            (fun hne ↦ symmAttackVec_of_ne_zero hx0 hw p μ (ε k) t (ωu := ωu) hne)
        calc
          ∑ t ∈ Finset.range T,
              zVar (fun s ↦ stateSeq A_star x0' (symmAttackVec hx0 hw p μ (ε k)) s ωu)
                (fun s ↦ symmAttackVec hx0 hw p μ (ε k) s ωu) t i z.1 -
              (T : ℝ) * ((T : ℝ) * (σ_w / ((k : ℝ) + 1)))
            = ∑ t ∈ Finset.range T,
                (zVar (fun s ↦ stateSeq A_star x0' (symmAttackVec hx0 hw p μ (ε k)) s ωu)
                  (fun s ↦ symmAttackVec hx0 hw p μ (ε k) s ωu) t i z.1 -
                  (T : ℝ) * (σ_w / ((k : ℝ) + 1))) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ t ∈ Finset.range T,
                zVar (fun s ↦ stateSeq A_star x0 w s ωu.1) (fun s ↦ w s ωu.1) t i z.1 :=
              Finset.sum_le_sum hstep_ge
      have hfreq : ∃ᶠ k : ℕ in atTop,
          c₀ - (T : ℝ) * ((T : ℝ) * (σ_w / ((k : ℝ) + 1))) ≤
            ∑ t ∈ Finset.range T,
              zVar (fun s ↦ stateSeq A_star x0 w s ωu.1) (fun s ↦ w s ωu.1) t i z.1 := by
        rw [Filter.frequently_atTop]
        intro (n : ℕ)
        have hn_mem := Set.mem_iInter.mp hωu n
        simp only [H, Set.mem_iUnion, exists_prop] at hn_mem
        obtain ⟨k, hkn, hkM⟩ := hn_mem
        refine ⟨k, hkn, ?_⟩
        have hck := hkM i z hzD
        linarith [hterm_ge k]
      have htend_rhs : Tendsto (fun k : ℕ ↦ c₀ - (T : ℝ) * ((T : ℝ) * (σ_w / ((k : ℝ) + 1))))
          atTop (nhds c₀) := by
        have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h2 : Tendsto (fun k : ℕ ↦ σ_w / ((k : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop h1
        have h3 : Tendsto (fun k : ℕ ↦ (T : ℝ) * ((T : ℝ) * (σ_w / ((k : ℝ) + 1))))
            atTop (nhds 0) := by
          simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul h2)
        simpa using tendsto_const_nhds.sub h3
      exact le_of_tendsto_of_frequently htend_rhs hfreq
    have hclosed := isClosed_sphere_sum_zVar_ge
      (fun s ↦ stateSeq A_star x0 w s ωu.1) (fun s ↦ w s ωu.1) T i c₀
    have hsubD : D ⊆ {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        c₀ ≤ ∑ t ∈ Finset.range T,
          zVar (fun s ↦ stateSeq A_star x0 w s ωu.1) (fun s ↦ w s ωu.1) t i z.1} :=
      fun z hz ↦ hD_ge z hz
    have hmem : (⟨y, hy⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈
        {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          c₀ ≤ ∑ t ∈ Finset.range T,
            zVar (fun s ↦ stateSeq A_star x0 w s ωu.1) (fun s ↦ w s ωu.1) t i z.1} :=
      hclosed.closure_subset_iff.mpr hsubD (hD_dense ⟨y, hy⟩)
    simpa only [Set.mem_ofPred_eq] using hmem
  have hmap_fst : μ'.map (Prod.fst : Ω × UniformSeqSpace → Ω) = μ := by
    simp [μ', Measure.map_fst_prod]
  have hG_base_meas : MeasurableSet G_base := by
    have hG_eq : G_base = ⋂ (i : Fin d) (y ∈ D),
        {ω | c₀ ≤ ∑ t ∈ Finset.range T,
          zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y.1} := by
      ext ω
      simp only [G_base, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h i y _
        exact h i y.1 y.property
      · intro h i y hy
        have hclosed := isClosed_sphere_sum_zVar_ge
          (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) T i c₀
        have hsubD : D ⊆ {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            c₀ ≤ ∑ t ∈ Finset.range T,
              zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i z.1} :=
          fun z hz ↦ h i z hz
        have hmem : (⟨y, hy⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈
            {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
              c₀ ≤ ∑ t ∈ Finset.range T,
                zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i z.1} :=
          hclosed.closure_subset_iff.mpr hsubD (hD_dense ⟨y, hy⟩)
        simpa only [Set.mem_ofPred_eq] using hmem
    rw [hG_eq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.biInter hD_count fun y _ ↦ ?_
    refine measurableSet_Ici.preimage
      (Finset.measurable_fun_sum (s := Finset.range T)
        (f := fun t ω ↦ zVar (fun s ↦ stateSeq A_star x0 w s ω) (fun s ↦ w s ω) t i y.1)
        fun t _ ↦ ?_)
    have hxt : Measurable (fun ω ↦ stateSeq A_star x0 w t ω) :=
      (stateSeq_measurable A_star hx0 hw t).mono ((canonicalFiltration hx0 hw).le t) le_rfl
    have hwi : Measurable (fun ω ↦ w t ω i) :=
      ((EuclideanSpace.proj i).continuous.measurable).comp (hw t)
    have hinner_m : Measurable (fun ω ↦ inner ℝ y.1 (stateSeq A_star x0 w t ω)) :=
      ((continuous_const (y := y.1)).inner continuous_id).measurable.comp hxt
    have hsign_m : Measurable (fun ω ↦ Real.sign (w t ω i)) := by
      have heq : (fun ω ↦ Real.sign (w t ω i)) =
          fun ω ↦ if 0 < w t ω i then (1 : ℝ) else if w t ω i < 0 then -1 else 0 := by
        ext ω
        split_ifs with h1 h2
        · exact Real.sign_of_pos h1
        · exact Real.sign_of_neg h2
        · have h0 : w t ω i = 0 := by linarith
          rw [h0, Real.sign_zero]
      rw [heq]
      exact Measurable.ite (measurableSet_Ioi.preimage hwi) measurable_const
        (Measurable.ite (measurableSet_Iio.preimage hwi) measurable_const measurable_const)
    exact Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage hwi)
      (continuous_abs.measurable.comp hinner_m) (hinner_m.mul hsign_m)
  have hpre_eq : μ'.real (G_base.preimage Prod.fst) = μ.real G_base := by
    rw [← hmap_fst, Measure.real, Measure.real,
      Measure.map_apply measurable_fst hG_base_meas]
  exact hlim_prob.trans ((measureReal_mono hsub_base).trans_eq hpre_eq)

/-- **Theorem 3** (`pless5`, `eq. timeeq3`): under Assumptions 1, 2, 4, and Assumption 3 with
`0 < p < 1/2` (without requiring the sign-symmetry `Assumption 5`), the `l₁`-norm estimator
recovers `A*` uniquely at time `T` with probability at least `1 - δ`. -/
theorem exactRecovery_arbitrary {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [NeZero d] (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {p σ_w lam : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : IsStableMatrix A_star)
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam μ)
    (hp_half : p < 1 / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {T : ℕ}
    (hT_ge : 2 ^ 85 * (d : ℝ) *
      (max 1 (((2 * σ_w) / (lam / Real.sqrt 2)) ^ 12) /
        ((2 * p) ^ 14 * (1 - 2 * p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
      max 1 (Real.log ((d : ℝ) * max 1 ((2 * σ_w) / (lam / Real.sqrt 2)) /
        (δ * (2 * p) * (1 - 2 * p) * (1 - ‖A_star‖)))) ≤ (T : ℝ)) :
    1 - δ ≤ μ.real {ω | l1EstimatorSolutions (fun t ↦ stateSeq A_star x0 w t ω) T = {A_star}} := by
  have hp0 : 0 < p := hp.1
  have hσ : 0 < σ_w := hpsi2.1
  have hlam : 0 < lam := hnd.1
  have h1A : 0 < 1 - ‖A_star‖ := sub_pos.mpr hA
  have hT_pos : 0 < (T : ℝ) := by
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (NeZero.pos d)
    have hτ_ge : 1 ≤ max 1 (((2 * σ_w) / (lam / Real.sqrt 2)) ^ 12) := le_max_left _ _
    have h1A_le : 1 - ‖A_star‖ ≤ 1 := by linarith [norm_nonneg A_star]
    have hp14_pos : 0 < (2 * p) ^ 14 * (1 - 2 * p) ^ 2 * (1 - ‖A_star‖) ^ 2 :=
      mul_pos (mul_pos (pow_pos (by positivity) 14) (sq_pos_of_pos (by linarith)))
        (sq_pos_of_pos h1A)
    have hp14_le : (2 * p) ^ 14 * (1 - 2 * p) ^ 2 * (1 - ‖A_star‖) ^ 2 ≤ 1 := by
      have h1 : (2 * p) ^ 14 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      have h2 : (1 - 2 * p) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h3 : (1 - ‖A_star‖) ^ 2 ≤ 1 := pow_le_one₀ h1A.le h1A_le
      calc
        (2 * p) ^ 14 * (1 - 2 * p) ^ 2 * (1 - ‖A_star‖) ^ 2
          ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) zero_le_one) h3 (sq_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hdiv_ge : (1 : ℝ) ≤ max 1 (((2 * σ_w) / (lam / Real.sqrt 2)) ^ 12) /
        ((2 * p) ^ 14 * (1 - 2 * p) ^ 2 * (1 - ‖A_star‖) ^ 2) :=
      (one_le_div hp14_pos).mpr (hp14_le.trans hτ_ge)
    have h85 : (2 : ℝ) ^ 85 ≤ (T : ℝ) := by
      calc
        (2 : ℝ) ^ 85 = 2 ^ 85 * 1 * 1 * 1 := by ring
        _ ≤ 2 ^ 85 * (d : ℝ) *
              (max 1 (((2 * σ_w) / (lam / Real.sqrt 2)) ^ 12) /
                ((2 * p) ^ 14 * (1 - 2 * p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
              max 1 (Real.log ((d : ℝ) * max 1 ((2 * σ_w) / (lam / Real.sqrt 2)) /
                (δ * (2 * p) * (1 - 2 * p) * (1 - ‖A_star‖)))) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
              hd_ge (by positivity))
              hdiv_ge
              (by positivity) (by positivity))
              (le_max_left _ _) zero_le_one (by positivity)
        _ ≤ (T : ℝ) := hT_ge
    linarith [show (0 : ℝ) < 2 ^ 85 by norm_num]
  have hc_pos : 0 < (2 * p) ^ 4 * (1 - 2 * p) * (lam / Real.sqrt 2) ^ 4 /
      (2 * 2240000 * (2 * σ_w) ^ 3) * (T : ℝ) :=
    mul_pos (div_pos (mul_pos (mul_pos (pow_pos (by positivity) 4) (by linarith))
      (pow_pos (by positivity) 4)) (by positivity)) hT_pos
  refine (forall_sphere_zVar_sum_ge_of_arbitrary A_star hx0 hw hA hpsi2 hp hnd hp_half
    hδ0 hδ1 hT_ge).trans (measureReal_mono fun ω hω ↦ ?_)
  exact exactRecovery_of_forall_sphere_pos A_star (fun t ↦ stateSeq A_star x0 w t ω)
    (fun t ↦ w t ω) T (fun t _ ↦ stateSeq_succ A_star x0 w t ω) fun i y hy ↦
    lt_of_lt_of_le hc_pos (hω i y hy)

/-- Finite-time exact recovery (`Definition 4`, `fer`) under arbitrary adversarial noncentral
disturbances with `0 < p < 1/2` (`Theorem 3`). -/
theorem achievesFiniteTimeExactRecovery_arbitrary {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [NeZero d] (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    {p σ_w lam : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : IsStableMatrix A_star)
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam μ)
    (hp_half : p < 1 / 2) :
    AchievesFiniteTimeExactRecovery A_star (stateSeq A_star x0 w) μ := by
  intro δ hδ0 _
  set δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ0 zero_lt_one
  have hδ₀_le : δ₀ ≤ 1 := min_le_right _ _
  set B : ℝ := 2 ^ 85 * (d : ℝ) *
    (max 1 (((2 * σ_w) / (lam / Real.sqrt 2)) ^ 12) /
      ((2 * p) ^ 14 * (1 - 2 * p) ^ 2 * (1 - ‖A_star‖) ^ 2)) *
    max 1 (Real.log ((d : ℝ) * max 1 ((2 * σ_w) / (lam / Real.sqrt 2)) /
      (δ₀ * (2 * p) * (1 - 2 * p) * (1 - ‖A_star‖))))
  refine ⟨⌊B⌋₊ + 1, Nat.succ_pos _, fun T hT ↦ ?_⟩
  have hT_ge : B ≤ (T : ℝ) := by
    have h1 : B < (⌊B⌋₊ + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one B
    have h2 : (⌊B⌋₊ + 1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hrec := exactRecovery_arbitrary A_star hx0 hw hA hpsi2 hp hnd hp_half
    hδ₀_pos hδ₀_le hT_ge
  have hδ₀_le_δ : δ₀ ≤ δ := min_le_left _ _
  linarith

end VanishingCouplingLimit

end Papers.arxiv_2410_03218
