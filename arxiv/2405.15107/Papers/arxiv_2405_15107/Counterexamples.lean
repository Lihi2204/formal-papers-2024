module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_15107.BinomialCalibration
public import Papers.arxiv_2405_15107.BinomialPower
public import Papers.arxiv_2405_15107.BinomialTest
public import Papers.arxiv_2405_15107.BlackBoxModels
public import Papers.arxiv_2405_15107.Defs
public import Papers.arxiv_2405_15107.ModelPerturbation
public import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Intended-domain joint non-vacuity witnesses (`n = 2`, non-trivial empirical-mean regression) in
both continuous infinite-space and finite categorical regimes, together with compiling
counterexamples documenting every compiled-source discrepancy in Yuetian Luo and Rina Foygel
Barber, *Is Algorithmic Stability Testable? A Unified Framework under Computational Constraints*
(`arXiv:2405.15107v1`):
1. `sampleMeanAlg`, `unitRealMeasure`, `P_cont`, and `exists_continuous_stability_test_witness`:
   empirical-mean regression on `ℝ × ℝ` at `n = 2` with strictly positive instability
   probability, $(\epsilon, \delta)$-stability, atomless joint law, and strictly non-trivial
   binomial test power above $\alpha$.
2. `fin12Uniform`, `P_fin`, `finSampleMeanAlg`, and `exists_finite_stability_test_witness`:
   finite categorical witness on `Fin 12 × Fin 12` satisfying all budget-to-cardinality ratio
   bounds, atom bound $< 1 / 5$, non-degenerate stability, and binomial test power strictly above
   $\alpha$.
3. `errata_thm_deter_comp_when_delta_add_inv_n_ge_one`, `paperKappa`,
   `errata_kappa_exceeds_budget_and_pool`, `orderSeedAlg`,
   `errata_seedRegionAlg_not_couplingSymmetric`, and `errata_multinom_induction_step`: compiling
   counterexamples under all standing assumptions for each item recorded in
   `README.md#formalization-notes`.

## Main declarations

- `sampleMeanAlg`, `sampleMeanAlg_isSymmetric`, `sampleMeanAlg_isDeterministic`,
  `sampleMeanAlg_predDiff_two`.
- `unitRealMeasure`, `P_cont`, `P_cont_real_singleton`, `iSup_P_cont_real_singleton_lt`,
  `exists_continuous_stability_test_witness`.
- `fin12Uniform`, `P_fin`, `finSampleMeanAlg`, `exists_finite_stability_test_witness`.
- `errata_thm_deter_comp_when_delta_add_inv_n_ge_one`, `paperKappa`,
  `errata_kappa_exceeds_budget_and_pool`, `orderSeedAlg`, `orderSeedAlg_isCouplingSymmetric`,
  `errata_seedRegionAlg_not_couplingSymmetric`, `errata_multinom_induction_step`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Section 2–3 (`\label{def:stability}`, `\eqref{eqn:validity}`):
  intended-domain witnesses `sampleMeanAlg`, `exists_continuous_stability_test_witness`, and
  `exists_finite_stability_test_witness`.

## Formalization Notes

- Section 3 (`\label{thm:deter-comp}`, `\eqref{ineq:power-bound-comp-deter}`, lines 339–348):
  when $\delta + 1 / n \ge 1$ and $B_{\mathrm{train}} / n$ is an odd integer, the unguarded base
  $(1 - \delta^*_\epsilon) / (1 - \delta - 1 / n)$ is nonpositive while valid tests achieve
  positive power (`errata_thm_deter_comp_when_delta_add_inv_n_ge_one`).
- Section 2.2 (`\eqref{def:kappa}`, line 299) and Section 3 (`\label{prop:test-power}`,
  lines 403–408): unadjusted $\kappa = \min\{B_{\mathrm{train}}/n, N_\ell/n, (N_\ell + N_u)/n\}$
  can exceed the training budget $B_{\mathrm{train}}$, index out-of-bounds test features beyond
  $N_\ell + N_u$, and violate the universal evaluation bound (`paperKappa`,
  `errata_kappa_exceeds_budget_and_pool`).
- Section 2 (lines 195–196) vs. Appendix D (`\label{lem:Btrain}`, lines 750–766): `seedRegionAlg`
  need not preserve `Algorithm.IsCouplingSymmetric` (`orderSeedAlg`,
  `errata_seedRegionAlg_not_couplingSymmetric`).
- Appendix H (`\label{lem:multinom}`, line 998): the intermediate induction step with denominator
  $\sqrt{n p q}$ in place of $\sqrt{(i_{M-1} + i_M) p q}$ fails at $i_{M-1} + i_M = 1, n = 25$
  (`errata_multinom_induction_step`), whereas the multinomial bound itself holds unconditionally.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_15107

/-! ### 1. Empirical-Mean Regression and Shared Stability Helpers -/

section SampleMean

private noncomputable def responseMeanAlg (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    (g : Y → ℝ) (hg : Measurable g) : Algorithm X Y where
  run m D _ _ := if m = 0 then 0 else (∑ i : Fin m, g (D i).2) / (m : ℝ)
  measurable_run m := by
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]; exact measurable_const
    · simp only [hm, ↓reduceIte]
      exact (Finset.measurable_sum Finset.univ fun i _ ↦
        hg.comp (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).div_const _

private theorem responseMeanAlg_isSymmetric {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (g : Y → ℝ) (hg : Measurable g) : (responseMeanAlg X Y g hg).IsSymmetric := by
  intro m D σ ξ; funext x; dsimp only [responseMeanAlg, Function.comp_apply]
  split_ifs; · rfl
  exact congrArg (· / (m : ℝ)) (Equiv.sum_comp σ fun i ↦ g (D i).2)

private theorem responseMeanAlg_predDiff_two {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (g : Y → ℝ) (hg : Measurable g) (ω : (Fin 3 → X × Y) × Set.Icc (0 : ℝ) 1) :
    predDiff (responseMeanAlg X Y g hg) (by decide : 1 ≤ 2) ω =
      |g (ω.1 1).2 - g (ω.1 0).2| / 2 := by
  rw [predDiff_def]
  change |(if (2 : ℕ) = 0 then 0 else (∑ i : Fin 2, g (trainPrefixN 2 ω.1 i).2) / ((2 : ℕ) : ℝ)) -
    (if (1 : ℕ) = 0 then 0 else
      (∑ i : Fin 1, g (trainPrefixPred (by decide : 1 ≤ 2) ω.1 i).2) / ((1 : ℕ) : ℝ))| = _
  simp only [OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceIte, Fin.sum_univ_two, Fin.sum_univ_one,
    trainPrefixN_def, trainPrefixPred_def, Fin.castSucc_zero, Fin.castSucc_one, Fin.val_zero,
    Fin.zero_eta, Nat.cast_ofNat, Nat.cast_one, div_one]
  rw [show (g (ω.1 0).2 + g (ω.1 1).2) / 2 - g (ω.1 0).2 =
    (g (ω.1 1).2 - g (ω.1 0).2) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem stabMeasure_two_rect_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] (S₀ S₁ : Set (X × Y)) :
    (stabMeasure P 2).real
        ((Set.univ.pi fun i : Fin 3 ↦ if i = 0 then S₀ else if i = 1 then S₁ else Set.univ) ×ˢ
          (Set.univ : Set (Set.Icc (0 : ℝ) 1))) = P.real S₀ * P.real S₁ := by
  rw [Measure.real_def, stabMeasure_def, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_three]
  simp [Measure.real_def, ENNReal.toReal_mul]

private theorem stabMeasure_two_eval_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] (j : Fin 3) {S : Set (X × Y)} (hS : P S = 0) :
    (stabMeasure P 2).real ({D : Fin 3 → X × Y | D j ∈ S} ×ˢ
      (Set.univ : Set (Set.Icc (0 : ℝ) 1))) = 0 := by
  have heq : {D : Fin 3 → X × Y | D j ∈ S} =
      Set.univ.pi (Function.update (fun _ : Fin 3 ↦ Set.univ) j S) := by
    ext D; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h i ↦ ?_, fun h ↦ by simpa using h j⟩
    by_cases hij : i = j; · subst hij; simpa using h
    · simp [hij]
  rw [Measure.real_def, stabMeasure_def, Measure.prod_prod, heq, Measure.pi_pi,
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hS]), zero_mul, ENNReal.toReal_zero]

private theorem responseMeanAlg_instabilityProb_bounds {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure (X × Y)) [IsProbabilityMeasure P] (g : Y → ℝ)
    (hg : Measurable g) (hsupp : P {z : X × Y | ¬ (0 ≤ g z.2 ∧ g z.2 ≤ 1)} = 0)
    (hlo_pos : 0 < P.real {z : X × Y | g z.2 ≤ 1 / 12})
    (hhi_pos : 0 < P.real {z : X × Y | 11 / 12 ≤ g z.2})
    (hlo_le : P.real {z : X × Y | g z.2 ≤ 1 / 4} ≤ 1 / 4)
    (hhi_le : P.real {z : X × Y | 3 / 4 ≤ g z.2} ≤ 1 / 4) :
    0 < instabilityProb (responseMeanAlg X Y g hg) P (by decide : 1 ≤ 2) (3 / 8) ∧
      instabilityProb (responseMeanAlg X Y g hg) P (by decide : 1 ≤ 2) (3 / 8) ≤ 1 / 8 := by
  let A := responseMeanAlg X Y g hg
  let hn : 1 ≤ 2 := by decide
  refine ⟨?_, ?_⟩
  · let S₀ : Set (X × Y) := {z | g z.2 ≤ 1 / 12}; let S₁ : Set (X × Y) := {z | 11 / 12 ≤ g z.2}
    let C := (Set.univ.pi fun i : Fin 3 ↦ if i = 0 then S₀ else if i = 1 then S₁ else Set.univ) ×ˢ
      (Set.univ : Set (Set.Icc (0 : ℝ) 1))
    have hsub : C ⊆ {ω | (3 / 8 : ℝ) < predDiff A hn ω} := by
      rintro ⟨D, ξ⟩ ⟨hD, _⟩
      have h0 : g (D 0).2 ≤ 1 / 12 := by simpa [S₀] using hD 0 trivial
      have h1 : 11 / 12 ≤ g (D 1).2 := by simpa [S₁] using hD 1 trivial
      rw [Set.mem_ofPred_eq, responseMeanAlg_predDiff_two]
      linarith [le_trans (by linarith : (5 / 6 : ℝ) ≤ g (D 1).2 - g (D 0).2) (le_abs_self _)]
    calc 0 < P.real S₀ * P.real S₁ := mul_pos hlo_pos hhi_pos
      _ = (stabMeasure P 2).real C := (stabMeasure_two_rect_real P S₀ S₁).symm
      _ ≤ instabilityProb A P hn (3 / 8) := by
          rw [instabilityProb_def]; exact measureReal_mono hsub
  · let Bad : Set (X × Y) := {z | ¬ (0 ≤ g z.2 ∧ g z.2 ≤ 1)}
    let L : Set (X × Y) := {z | g z.2 ≤ 1 / 4}; let U : Set (X × Y) := {z | 3 / 4 ≤ g z.2}
    let R₁ := (Set.univ.pi fun i : Fin 3 ↦ if i = 0 then L else if i = 1 then U else Set.univ) ×ˢ
      (Set.univ : Set (Set.Icc (0 : ℝ) 1))
    let R₂ := (Set.univ.pi fun i : Fin 3 ↦ if i = 0 then U else if i = 1 then L else Set.univ) ×ˢ
      (Set.univ : Set (Set.Icc (0 : ℝ) 1))
    let B₀ := ({D : Fin 3 → X × Y | D 0 ∈ Bad} ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1)))
    let B₁ := ({D : Fin 3 → X × Y | D 1 ∈ Bad} ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1)))
    have hsub : {ω | (3 / 8 : ℝ) < predDiff A hn ω} ⊆ (R₁ ∪ R₂) ∪ (B₀ ∪ B₁) := by
      rintro ⟨D, ξ⟩ hω; rw [Set.mem_ofPred_eq, responseMeanAlg_predDiff_two] at hω
      by_cases hb0 : D 0 ∈ Bad; · exact Or.inr (Or.inl ⟨hb0, trivial⟩)
      by_cases hb1 : D 1 ∈ Bad; · exact Or.inr (Or.inr ⟨hb1, trivial⟩)
      simp only [Bad, Set.mem_ofPred_eq, not_not] at hb0 hb1
      rcases lt_abs.mp (by linarith : (3 / 4 : ℝ) < |g (D 1).2 - g (D 0).2|) with hpos | hneg
      · refine Or.inl (Or.inl ⟨fun i _ ↦ ?_, trivial⟩); rcases i with ⟨_ | _ | _ | k, hk⟩
        · change g (D 0).2 ≤ 1 / 4; linarith [hb1.2]
        · change 3 / 4 ≤ g (D 1).2; linarith [hb0.1]
        · exact trivial
        · omega
      · refine Or.inl (Or.inr ⟨fun i _ ↦ ?_, trivial⟩); rcases i with ⟨_ | _ | _ | k, hk⟩
        · change 3 / 4 ≤ g (D 0).2; linarith [hb1.1]
        · change g (D 1).2 ≤ 1 / 4; linarith [hb0.2]
        · exact trivial
        · omega
    have hmR₁ : (stabMeasure P 2).real R₁ ≤ 1 / 16 := by
      rw [stabMeasure_two_rect_real P L U]
      nlinarith [(measureReal_nonneg : 0 ≤ P.real L), (measureReal_nonneg : 0 ≤ P.real U)]
    have hmR₂ : (stabMeasure P 2).real R₂ ≤ 1 / 16 := by
      rw [stabMeasure_two_rect_real P U L]
      nlinarith [(measureReal_nonneg : 0 ≤ P.real L), (measureReal_nonneg : 0 ≤ P.real U)]
    calc instabilityProb A P hn (3 / 8)
        ≤ (stabMeasure P 2).real ((R₁ ∪ R₂) ∪ (B₀ ∪ B₁)) := by
            rw [instabilityProb_def]; exact measureReal_mono hsub
      _ ≤ (stabMeasure P 2).real (R₁ ∪ R₂) + (stabMeasure P 2).real (B₀ ∪ B₁) :=
            measureReal_union_le _ _
      _ ≤ ((stabMeasure P 2).real R₁ + (stabMeasure P 2).real R₂) +
            ((stabMeasure P 2).real B₀ + (stabMeasure P 2).real B₁) :=
            add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
      _ ≤ 1 / 8 := by
            linarith [stabMeasure_two_eval_null P 0 hsupp, stabMeasure_two_eval_null P 1 hsupp]

private theorem binomTest_power_gt_half_of_le_one_eighth {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (A : Algorithm X Y) (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (hle : instabilityProb A P (by decide : 1 ≤ 2) (3 / 8) ≤ 1 / 8) :
    (1 / 2 : ℝ) < testPower
      (binomBlackBoxTest 2 (by decide : 1 ≤ 2) 6 (by norm_num) (3 / 8) (1 / 4) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)) A P 4 2 := by
  have hK : splitCount 2 6 4 2 = 2 := by rw [splitCount_def, kappaEff_def]; norm_num
  have hsqrt_lt : (1 / 2 : ℝ) ^ (1 / (2 : ℝ)) < 3 / 4 := by
    let r : ℝ := (1 / 2 : ℝ) ^ (1 / (2 : ℝ))
    have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hr_sq : r ^ 2 = 1 / 2 := by
      dsimp only [r]; rw [one_div]
      exact Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by decide : (2 : ℕ) ≠ 0)
    nlinarith
  have hδ_lt : (1 / 4 : ℝ) < 1 - (1 / 2 : ℝ) ^ (1 / (splitCount 2 6 4 2 : ℝ)) := by
    rw [hK]; push_cast; linarith
  have hpow := prop_test_power 2 (by decide : 1 ≤ 2) 6 (by norm_num) (3 / 8) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) A P 4 2 (by omega) hδ_lt
  rw [hpow, hK, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
  have hq : (7 / 6 : ℝ) ≤ (1 - instabilityProb A P (by decide : 1 ≤ 2) (3 / 8)) / (3 / 4) := by
    linarith
  nlinarith [hq]

/-- Empirical-mean regression algorithm on `X × ℝ` returning `0` on an empty training dataset
and the arithmetic mean `(∑ i : Fin m, (D i).2) / m` of training responses whenever `1 ≤ m`. -/
noncomputable def sampleMeanAlg (X : Type*) [MeasurableSpace X] : Algorithm X ℝ :=
  responseMeanAlg X ℝ id measurable_id

/-- On an empty training dataset (`m = 0`), `sampleMeanAlg` predicts `0`. -/
@[simp] theorem sampleMeanAlg_run_zero {X : Type*} [MeasurableSpace X]
    (D : Fin 0 → X × ℝ) (ξ : Set.Icc (0 : ℝ) 1) (x : X) : (sampleMeanAlg X).run 0 D ξ x = 0 := by
  rfl

/-- On any nonempty training dataset (`1 ≤ m`), `sampleMeanAlg` returns the sample mean of the
training responses. -/
theorem sampleMeanAlg_run_of_one_le {X : Type*} [MeasurableSpace X] {m : ℕ} (hm : 1 ≤ m)
    (D : Fin m → X × ℝ) (ξ : Set.Icc (0 : ℝ) 1) (x : X) :
    (sampleMeanAlg X).run m D ξ x = (∑ i : Fin m, (D i).2) / (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  change (if m = 0 then 0 else (∑ i : Fin m, (D i).2) / (m : ℝ)) = _; simp [hm0]

/-- `sampleMeanAlg` is invariant under permutations of the training dataset. -/
theorem sampleMeanAlg_isSymmetric (X : Type*) [MeasurableSpace X] :
    (sampleMeanAlg X).IsSymmetric := responseMeanAlg_isSymmetric id measurable_id

/-- `sampleMeanAlg` is deterministic (independent of the random seed `ξ`). -/
theorem sampleMeanAlg_isDeterministic (X : Type*) [MeasurableSpace X] :
    (sampleMeanAlg X).IsDeterministic := fun _ _ _ _ ↦ rfl

/-- At sample size `n = 2`, the leave-one-out prediction perturbation of `sampleMeanAlg` equals
`|(D 1).2 - (D 0).2| / 2`. -/
theorem sampleMeanAlg_predDiff_two {X : Type*} [MeasurableSpace X]
    (ω : (Fin 3 → X × ℝ) × Set.Icc (0 : ℝ) 1) :
    predDiff (sampleMeanAlg X) (by decide : 1 ≤ 2) ω = |(ω.1 1).2 - (ω.1 0).2| / 2 :=
  responseMeanAlg_predDiff_two id measurable_id ω

end SampleMean

/-! ### 2. Continuous Intended-Domain Non-Vacuity Witness (`X = ℝ`, `Y = ℝ`, `n = 2`) -/

section ContinuousWitness

/-- Uniform probability measure on `ℝ` supported on `[0, 1]`, obtained as the pushforward of
`unitUniform` under subtype coercion. -/
noncomputable def unitRealMeasure : Measure ℝ := unitUniform.map Subtype.val
/-- Definitional characterization of `unitRealMeasure`. -/
theorem unitRealMeasure_def : unitRealMeasure = unitUniform.map Subtype.val := by rfl

instance instIsProbabilityMeasureUnitRealMeasure : IsProbabilityMeasure unitRealMeasure where
  measure_univ := by
    rw [unitRealMeasure_def, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

private theorem unitRealMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    unitRealMeasure s = MeasureTheory.volume (s ∩ Set.Icc (0 : ℝ) 1) := by
  rw [unitRealMeasure_def, Measure.map_apply measurable_subtype_coe hs,
    unitUniform_apply (hs.preimage measurable_subtype_coe)]
  congr 1; ext x; simp [and_comm]

/-- Product uniform probability distribution on `[0, 1]² ⊆ ℝ × ℝ`. -/
noncomputable def P_cont : Measure (ℝ × ℝ) := unitRealMeasure.prod unitRealMeasure
/-- Definitional characterization of `P_cont`. -/
theorem P_cont_def : P_cont = unitRealMeasure.prod unitRealMeasure := by rfl

instance instIsProbabilityMeasurePCont : IsProbabilityMeasure P_cont :=
  inferInstanceAs (IsProbabilityMeasure (unitRealMeasure.prod unitRealMeasure))

/-- Every singleton in `ℝ × ℝ` has mass `0` under the continuous distribution `P_cont`. -/
theorem P_cont_real_singleton (z : ℝ × ℝ) : P_cont.real {z} = 0 := by
  have hz : ({z} : Set (ℝ × ℝ)) = {z.1} ×ˢ {z.2} := by
    ext p; cases p; cases z; simp [Prod.mk.injEq]
  have hx : unitRealMeasure {z.1} = 0 := by
    rw [unitRealMeasure_apply (measurableSet_singleton z.1)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [Measure.real_def, P_cont_def, hz, Measure.prod_prod, hx, zero_mul, ENNReal.toReal_zero]

/-- The supremum of singleton point masses of `P_cont` is `0 < 1 / 5`. -/
theorem iSup_P_cont_real_singleton_lt : (⨆ z : ℝ × ℝ, P_cont.real {z}) < 1 / 5 := by
  simp_rw [P_cont_real_singleton, ciSup_const]; norm_num

private theorem P_cont_real_snd_Iic {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P_cont.real {z : ℝ × ℝ | z.2 ≤ a} = a := by
  have hinter : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 a := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans ha1⟩⟩
  rw [show {z : ℝ × ℝ | z.2 ≤ a} = Set.univ ×ˢ Set.Iic a by ext z; simp, Measure.real_def,
    P_cont_def, Measure.prod_prod, measure_univ, one_mul, unitRealMeasure_apply measurableSet_Iic,
    hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ha0]

private theorem P_cont_real_snd_Ici {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P_cont.real {z : ℝ × ℝ | a ≤ z.2} = 1 - a := by
  have hinter : Set.Ici a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ha0.trans h1, h2⟩⟩
  rw [show {z : ℝ × ℝ | a ≤ z.2} = Set.univ ×ˢ Set.Ici a by ext z; simp, Measure.real_def,
    P_cont_def, Measure.prod_prod, measure_univ, one_mul, unitRealMeasure_apply measurableSet_Ici,
    hinter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ha1)]

/-- Joint non-vacuity witness on the continuous infinite space `ℝ × ℝ` at `n = 2`,
`ε = 3 / 8`, `δ = 1 / 4`, `α = 1 / 2`, `B_train = 6`, `N_ℓ = 4`, `N_u = 2`: `sampleMeanAlg ℝ` is
symmetric, deterministic, non-degenerately `(3 / 8, 1 / 4)`-stable on `P_cont` with strictly
positive instability probability, `P_cont` is atomless, and `binomBlackBoxTest` is assumption-free
valid at level `1 / 2` with rejection power strictly exceeding `1 / 2`. -/
theorem exists_continuous_stability_test_witness :
    let hn : 1 ≤ 2 := by decide
    let T := binomBlackBoxTest (X := ℝ) (Y := ℝ) 2 hn 6 (by norm_num) (3 / 8) (1 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((sampleMeanAlg ℝ).IsSymmetric ∧ (sampleMeanAlg ℝ).IsDeterministic) ∧
      0 < instabilityProb (sampleMeanAlg ℝ) P_cont hn (3 / 8) ∧
      IsAlgStable (sampleMeanAlg ℝ) P_cont hn (3 / 8) (1 / 4) ∧
      (1 / 4 : ℝ) + 1 / (2 : ℝ) < 1 ∧ (⨆ z : ℝ × ℝ, P_cont.real {z}) < 1 / 5 ∧
      splitCount 2 6 4 2 = 2 ∧ IsAssumpFreeValid T 2 hn (3 / 8) (1 / 4) (1 / 2) ∧
      (1 / 2 : ℝ) < testPower T (sampleMeanAlg ℝ) P_cont 4 2 := by
  obtain ⟨hpos, hle8⟩ :
      0 < instabilityProb (sampleMeanAlg ℝ) P_cont (by decide : 1 ≤ 2) (3 / 8) ∧
        instabilityProb (sampleMeanAlg ℝ) P_cont (by decide : 1 ≤ 2) (3 / 8) ≤ 1 / 8 := by
    refine responseMeanAlg_instabilityProb_bounds P_cont id measurable_id ?_ ?_ ?_ ?_ ?_
    · dsimp only [id_eq]
      rw [show {z : ℝ × ℝ | ¬ (0 ≤ z.2 ∧ z.2 ≤ 1)} = Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ by
          ext z; simp [Set.mem_Icc], P_cont_def, Measure.prod_prod,
        unitRealMeasure_apply measurableSet_Icc.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
    · dsimp only [id_eq]; rw [P_cont_real_snd_Iic (by norm_num) (by norm_num)]; norm_num
    · dsimp only [id_eq]; rw [P_cont_real_snd_Ici (by norm_num) (by norm_num)]; norm_num
    · dsimp only [id_eq]; rw [P_cont_real_snd_Iic (by norm_num) (by norm_num)]
    · dsimp only [id_eq]; rw [P_cont_real_snd_Ici (by norm_num) (by norm_num)]; norm_num
  refine ⟨⟨sampleMeanAlg_isSymmetric ℝ, sampleMeanAlg_isDeterministic ℝ⟩, hpos,
    ⟨sampleMeanAlg_isSymmetric ℝ, by linarith⟩, by norm_num, iSup_P_cont_real_singleton_lt,
    by rw [splitCount_def, kappaEff_def]; norm_num,
    binomBlackBoxTest_isAssumpFreeValid 2 (by decide) 6 (by norm_num) (3 / 8) (1 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    binomTest_power_gt_half_of_le_one_eighth (sampleMeanAlg ℝ) P_cont hle8⟩

end ContinuousWitness

/-! ### 3. Finite Categorical Non-Vacuity Witness (`X = Fin 12`, `Y = Fin 12`, `n = 2`) -/

section FiniteWitness

/-- Uniform probability measure on `Fin 12` assigning mass `1 / 12` to each category. -/
noncomputable def fin12Uniform : Measure (Fin 12) :=
  (12 : ℝ≥0∞)⁻¹ • Measure.sum (fun x : Fin 12 ↦ Measure.dirac x)
/-- Definitional characterization of `fin12Uniform`. -/
theorem fin12Uniform_def :
    fin12Uniform = (12 : ℝ≥0∞)⁻¹ • Measure.sum (fun x : Fin 12 ↦ Measure.dirac x) := by rfl

private theorem fin12Uniform_apply (s : Set (Fin 12)) [DecidablePred (· ∈ s)] :
    fin12Uniform s = (12 : ℝ≥0∞)⁻¹ * ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) := by
  rw [fin12Uniform_def, smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.of_discrete,
    tsum_fintype]
  congr 1
  have hdirac : (∑ x : Fin 12, Measure.dirac x s) =
      ∑ x : Fin 12, if x ∈ s then (1 : ℝ≥0∞) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.dirac_apply' x MeasurableSet.of_discrete]; by_cases hx : x ∈ s <;> simp [hx]
  rw [hdirac, Finset.sum_boole]

instance instIsProbabilityMeasureFin12Uniform : IsProbabilityMeasure fin12Uniform where
  measure_univ := by
    rw [fin12Uniform_apply Set.univ,
      show (Finset.univ.filter (· ∈ (Set.univ : Set (Fin 12)))).card = 12 by decide,
      Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (a := (12 : ℝ≥0∞)) (by norm_num) (by norm_num)

private theorem fin12Uniform_real_pred (p : Fin 12 → Prop) [DecidablePred p] :
    fin12Uniform.real {y : Fin 12 | p y} = ((Finset.univ.filter p).card : ℝ) / 12 := by
  rw [Measure.real_def, fin12Uniform_apply {y : Fin 12 | p y}, ENNReal.toReal_mul,
    show ((12 : ℝ≥0∞)⁻¹).toReal = (12 : ℝ)⁻¹ by rw [ENNReal.toReal_inv]; norm_num,
    show Finset.univ.filter (· ∈ {y : Fin 12 | p y}) = Finset.univ.filter p from rfl,
    ENNReal.toReal_natCast, div_eq_inv_mul]

/-- Uniform product probability measure on `Fin 12 × Fin 12`. -/
noncomputable def P_fin : Measure (Fin 12 × Fin 12) := fin12Uniform.prod fin12Uniform
/-- Definitional characterization of `P_fin`. -/
theorem P_fin_def : P_fin = fin12Uniform.prod fin12Uniform := by rfl

instance instIsProbabilityMeasurePFin : IsProbabilityMeasure P_fin :=
  inferInstanceAs (IsProbabilityMeasure (fin12Uniform.prod fin12Uniform))

/-- Normalized empirical-mean regression algorithm on `Fin 12 × Fin 12`, averaging
`(y.1 : ℝ) / 11` over nonempty training samples and returning `0` when `m = 0`. -/
noncomputable def finSampleMeanAlg : Algorithm (Fin 12) (Fin 12) :=
  responseMeanAlg (Fin 12) (Fin 12) (fun y : Fin 12 ↦ (y.1 : ℝ) / 11) Measurable.of_discrete

private theorem P_fin_real_singleton (z : Fin 12 × Fin 12) : P_fin.real {z} = 1 / 144 := by
  have hz : ({z} : Set (Fin 12 × Fin 12)) = {y | y = z.1} ×ˢ {y | y = z.2} := by
    ext p; cases p; cases z; simp [Prod.mk.injEq]
  have h1 (a : Fin 12) : fin12Uniform.real {y : Fin 12 | y = a} = 1 / 12 := by
    rw [fin12Uniform_real_pred (fun y ↦ y = a),
      show (Finset.univ.filter (fun y : Fin 12 ↦ y = a)).card = 1 by revert a; decide]; norm_num
  rw [hz, Measure.real_def, P_fin_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
    ← Measure.real_def, h1 z.1, h1 z.2]; norm_num

/-- Joint non-vacuity witness on the finite categorical space `Fin 12 × Fin 12` at `n = 2`,
`ε = 3 / 8`, `δ = 1 / 4`, `α = 1 / 2`, `B_train = 6`, `B_eval = 4`, `N_ℓ = 4`, `N_u = 2`,
establishing atom bound `< 1 / 5`, strict budget-to-cardinality bounds `< 1`, non-degenerate
`(3 / 8, 1 / 4)`-stability, and binomial test power strictly above `1 / 2`. -/
theorem exists_finite_stability_test_witness :
    let hn : 1 ≤ 2 := by decide
    let T := binomBlackBoxTest (X := Fin 12) (Y := Fin 12) 2 hn 6 (by norm_num) (3 / 8) (1 / 4)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (finSampleMeanAlg.IsSymmetric ∧ finSampleMeanAlg.IsDeterministic) ∧
      0 < instabilityProb finSampleMeanAlg P_fin hn (3 / 8) ∧
      IsAlgStable finSampleMeanAlg P_fin hn (3 / 8) (1 / 4) ∧
      (⨆ z : Fin 12 × Fin 12, P_fin.real {z}) < 1 / 5 ∧
      cardRatio 6 (Fin 12) < 1 ∧ cardRatio (6 + 4) (Fin 12) < 1 ∧
      IsAssumpFreeValid T 2 hn (3 / 8) (1 / 4) (1 / 2) ∧
      (1 / 2 : ℝ) < testPower T finSampleMeanAlg P_fin 4 2 := by
  have hiSup : (⨆ z : Fin 12 × Fin 12, P_fin.real {z}) < 1 / 5 := by
    simp_rw [P_fin_real_singleton, ciSup_const]; norm_num
  have hcard6 : cardRatio 6 (Fin 12) < 1 := by
    rw [cardRatio_of_finite, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  have hcard10 : cardRatio (6 + 4) (Fin 12) < 1 := by
    rw [cardRatio_of_finite, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num
  have hsnd_real (p : Fin 12 → Prop) [DecidablePred p] :
      P_fin.real {z : Fin 12 × Fin 12 | p z.2} = ((Finset.univ.filter p).card : ℝ) / 12 := by
    rw [show {z : Fin 12 × Fin 12 | p z.2} = Set.univ ×ˢ {y : Fin 12 | p y} by ext z; simp,
      Measure.real_def, P_fin_def, Measure.prod_prod, measure_univ, one_mul, ← Measure.real_def,
      fin12Uniform_real_pred]
  obtain ⟨hpos, hle8⟩ :
      0 < instabilityProb finSampleMeanAlg P_fin (by decide : 1 ≤ 2) (3 / 8) ∧
        instabilityProb finSampleMeanAlg P_fin (by decide : 1 ≤ 2) (3 / 8) ≤ 1 / 8 := by
    refine responseMeanAlg_instabilityProb_bounds P_fin (fun y : Fin 12 ↦ (y.1 : ℝ) / 11)
      Measurable.of_discrete ?_ ?_ ?_ ?_ ?_
    · rw [show {z : Fin 12 × Fin 12 | ¬ (0 ≤ (z.2.1 : ℝ) / 11 ∧ (z.2.1 : ℝ) / 11 ≤ 1)} = ∅ by
        ext ⟨x, y⟩; fin_cases y <;> norm_num, measure_empty]
    · rw [show {z : Fin 12 × Fin 12 | (z.2.1 : ℝ) / 11 ≤ 1 / 12} = {z | z.2.1 ≤ 0} by
        ext ⟨x, y⟩; fin_cases y <;> norm_num, hsnd_real (fun y : Fin 12 ↦ y.1 ≤ 0),
        show (Finset.univ.filter (fun y : Fin 12 ↦ y.1 ≤ 0)).card = 1 by decide]; norm_num
    · rw [show {z : Fin 12 × Fin 12 | (11 / 12 : ℝ) ≤ (z.2.1 : ℝ) / 11} = {z | 11 ≤ z.2.1} by
        ext ⟨x, y⟩; fin_cases y <;> norm_num, hsnd_real (fun y : Fin 12 ↦ 11 ≤ y.1),
        show (Finset.univ.filter (fun y : Fin 12 ↦ 11 ≤ y.1)).card = 1 by decide]; norm_num
    · rw [show {z : Fin 12 × Fin 12 | (z.2.1 : ℝ) / 11 ≤ 1 / 4} = {z | z.2.1 ≤ 2} by
        ext ⟨x, y⟩; fin_cases y <;> norm_num, hsnd_real (fun y : Fin 12 ↦ y.1 ≤ 2),
        show (Finset.univ.filter (fun y : Fin 12 ↦ y.1 ≤ 2)).card = 3 by decide]; norm_num
    · rw [show {z : Fin 12 × Fin 12 | (3 / 4 : ℝ) ≤ (z.2.1 : ℝ) / 11} = {z | 9 ≤ z.2.1} by
        ext ⟨x, y⟩; fin_cases y <;> norm_num, hsnd_real (fun y : Fin 12 ↦ 9 ≤ y.1),
        show (Finset.univ.filter (fun y : Fin 12 ↦ 9 ≤ y.1)).card = 3 by decide]; norm_num
  refine ⟨⟨responseMeanAlg_isSymmetric _ _, fun _ _ _ _ ↦ rfl⟩, hpos,
    ⟨responseMeanAlg_isSymmetric _ _, by linarith⟩, hiSup, hcard6, hcard10,
    binomBlackBoxTest_isAssumpFreeValid 2 (by decide) 6 (by norm_num) (3 / 8) (1 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    binomTest_power_gt_half_of_le_one_eighth finSampleMeanAlg P_fin hle8⟩

end FiniteWitness

/-! ### 4. Compiling Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

private def zeroAlg : Algorithm ℝ ℝ where run _ _ _ _ := 0; measurable_run _ := measurable_const

private theorem zeroAlg_instabilityProb_zero :
    instabilityProb zeroAlg P_cont (by decide : 1 ≤ 2) 0 = 0 := by
  rw [instabilityProb_def, show {ω : (Fin 3 → ℝ × ℝ) × Set.Icc (0 : ℝ) 1 |
        (0 : ℝ) < predDiff zeroAlg (by decide : 1 ≤ 2) ω} = ∅ by
      ext ω; simp [predDiff_def, zeroAlg], measureReal_empty]

/-- When `δ + 1 / n ≥ 1` (`n = 2`, `δ = 3 / 4`, `B_train = 2`, integer ratio `B_train / n = 1`),
there exist a symmetric deterministic `(0, 3 / 4)`-stable algorithm `A` on the atomless law
`P_cont` and an assumption-free valid `BlackBoxTest` `T` at level `α = 1 / 2` whose rejection
probability `1 / 2` strictly exceeds `(α + C / n) * ((1 - δ*) / (1 - δ - 1 / n)) ^ (B_train / n)`
for every constant `C > 0`. -/
theorem errata_thm_deter_comp_when_delta_add_inv_n_ge_one :
    let hn : 1 ≤ 2 := by decide
    ∃ (A : Algorithm ℝ ℝ) (T : BlackBoxTest ℝ ℝ 2),
      IsProbabilityMeasure P_cont ∧ (⨆ z : ℝ × ℝ, P_cont.real {z}) < 1 / 5 ∧
      A.IsSymmetric ∧ A.IsDeterministic ∧ IsAlgStable A P_cont hn 0 (3 / 4) ∧
      IsAssumpFreeValid T 2 hn 0 (3 / 4) (1 / 2) ∧ testPower T A P_cont 2 2 = 1 / 2 ∧
      ∀ C : ℝ, 0 < C →
        ((1 / 2 : ℝ) + C / (2 : ℝ)) *
          ((1 - instabilityProb A P_cont hn 0) /
            (1 - (3 / 4 : ℝ) - 1 / (2 : ℝ))) ^ ((2 : ℝ) / (2 : ℝ)) <
          testPower T A P_cont 2 2 := by
  let hn : 1 ≤ 2 := by decide
  let T := binomBlackBoxTest (X := ℝ) (Y := ℝ) 2 hn 2 (by norm_num) 0 (3 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK0 : splitCount 2 2 2 2 = 0 := by
    rw [splitCount_def, kappaEff_def]; exact Nat.floor_eq_zero.mpr (by norm_num)
  have hzero : ({j : ℕ | j < 0} : Set ℕ) = ∅ := by ext j; simp
  have hcut : binomCutoffK 0 (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) = 0 ∧ binomCutoffA 0 (3 / 4) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) = 1 / 2 := by
    refine binomCutoff_unique 0 (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num, ?_⟩
    rw [hzero, measureReal_empty, zero_add, ProbabilityTheory.binomial_real_zero]; norm_num
  have hpow : testPower T zeroAlg P_cont 2 2 = 1 / 2 := by
    rw [binomBlackBoxTest_testPower_eq, hK0, hcut.1, hcut.2, hzero, measureReal_empty, zero_add,
      ProbabilityTheory.binomial_real_zero]; norm_num
  refine ⟨zeroAlg, T, inferInstance, iSup_P_cont_real_singleton_lt,
    fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    ⟨fun _ _ _ _ ↦ rfl, by rw [zeroAlg_instabilityProb_zero]; norm_num⟩,
    binomBlackBoxTest_isAssumpFreeValid 2 hn 2 (by norm_num) 0 (3 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), hpow, fun C hC ↦ ?_⟩
  rw [hpow, zeroAlg_instabilityProb_zero, show ((2 : ℝ) / (2 : ℝ)) = 1 by norm_num,
    show ((1 - (0 : ℝ)) / (1 - (3 / 4 : ℝ) - 1 / (2 : ℝ))) = -4 by norm_num, Real.rpow_one]
  linarith

/-- Unadjusted sample-splitting quantity
$\min\{B_{\mathrm{train}}/n, N_\ell/n, (N_\ell + N_u)/n\}$ before accounting for the size-$(n-1)$
leave-one-out training call and the $(n + 1)$-st test feature per fold. -/
noncomputable def paperKappa (n : ℕ) (B_train : ℝ) (N_ℓ N_u : ℕ) : ℝ :=
  min (B_train / (n : ℝ)) (min ((N_ℓ : ℝ) / (n : ℝ)) (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)))
/-- Definitional characterization of `paperKappa`. -/
theorem paperKappa_def (n : ℕ) (B_train : ℝ) (N_ℓ N_u : ℕ) :
    paperKappa n B_train N_ℓ N_u =
      min (B_train / (n : ℝ)) (min ((N_ℓ : ℝ) / (n : ℝ)) (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ))) := by
  rfl

/-- Concrete witnesses showing that the unadjusted fold count `⌊paperKappa n B_train N_ℓ N_u⌋₊`
(1) exceeds the training budget `B_train` (`3 > 2` at `n = 2, B_train = 2, N_ℓ = 10, N_u = 10`),
(2) indexes a test point beyond the `N_ℓ + N_u` feature pool (`3 > 2` at `n = 2, B_train = 10,
N_ℓ = 2, N_u = 0`), and (3) produces an exponent strictly exceeding the universal evaluation power
upper bound `(N_ℓ + N_u) / (n + 1)` on infinite feature spaces. -/
theorem errata_kappa_exceeds_budget_and_pool :
    (Nat.floor (paperKappa 2 2 10 10) = 1 ∧ 2 < Nat.floor (paperKappa 2 2 10 10) * (2 * 2 - 1)) ∧
    (Nat.floor (paperKappa 2 10 2 0) = 1 ∧ 2 + 0 < Nat.floor (paperKappa 2 10 2 0) * 2 + 1) ∧
    (1 / 4 : ℝ) * ((1 - (0 : ℝ)) / (1 - (1 / 2 : ℝ))) ^ (((2 + 0 : ℕ) : ℝ) / ((2 : ℝ) + 1)) <
      (1 / 4 : ℝ) * ((1 - (0 : ℝ)) / (1 - (1 / 2 : ℝ))) ^ (Nat.floor (paperKappa 2 10 2 0)) := by
  have hk1 : Nat.floor (paperKappa 2 2 10 10) = 1 := by rw [paperKappa_def]; norm_num
  have hk2 : Nat.floor (paperKappa 2 10 2 0) = 1 := by rw [paperKappa_def]; norm_num
  refine ⟨⟨hk1, by rw [hk1]; decide⟩, ⟨hk2, by rw [hk2]; decide⟩, ?_⟩
  rw [hk2, pow_one, show (1 - (0 : ℝ)) / (1 - (1 / 2 : ℝ)) = 2 by norm_num]
  have hrpow : (2 : ℝ) ^ (((2 + 0 : ℕ) : ℝ) / ((2 : ℝ) + 1)) < (2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  rw [Real.rpow_one] at hrpow; linarith

/-- Randomized algorithm on `ℝ × ℝ` whose size-`2` output compares `(D 0).1` and `(D 1).1` and
flips the seed threshold at `1 / 2` under transposition of the two inputs. -/
noncomputable def orderSeedAlg : Algorithm ℝ ℝ where
  run m D ξ _ :=
    if h : m = 2 then
      let D' : Fin 2 → ℝ × ℝ := h ▸ D
      if (D' 0).1 = (D' 1).1 then 0
      else if (D' 0).1 < (D' 1).1 then (if (ξ : ℝ) < 1 / 2 then 0 else 1)
      else (if (1 / 2 : ℝ) < (ξ : ℝ) then 0 else 1)
    else 0
  measurable_run m := by
    by_cases hm : m = 2
    · subst hm; simp only [↓reduceDIte]
      let Ω := (Fin 2 → ℝ × ℝ) × Set.Icc (0 : ℝ) 1 × ℝ
      have hx0 : Measurable (fun p : Ω ↦ (p.1 0).1) :=
        measurable_fst.comp ((measurable_pi_apply (0 : Fin 2)).comp measurable_fst)
      have hx1 : Measurable (fun p : Ω ↦ (p.1 1).1) :=
        measurable_fst.comp ((measurable_pi_apply (1 : Fin 2)).comp measurable_fst)
      have hξ : Measurable (fun p : Ω ↦ (p.2.1 : ℝ)) :=
        measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
      have h1 : Measurable fun p : Ω ↦ if (p.2.1 : ℝ) < 1 / 2 then (0 : ℝ) else 1 :=
        Measurable.ite (measurableSet_lt hξ measurable_const) measurable_const measurable_const
      have h2 : Measurable fun p : Ω ↦ if (1 / 2 : ℝ) < (p.2.1 : ℝ) then (0 : ℝ) else 1 :=
        Measurable.ite (measurableSet_lt measurable_const hξ) measurable_const measurable_const
      exact Measurable.ite (measurableSet_eq_fun hx0 hx1) measurable_const
        (Measurable.ite (measurableSet_lt hx0 hx1) h1 h2)
    · simp only [hm, ↓reduceDIte]; exact measurable_const

private def flipIcc (ξ : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 - (ξ : ℝ), ⟨by linarith [ξ.2.2], by linarith [ξ.2.1]⟩⟩

private theorem unitUniform_map_flipIcc : unitUniform.map flipIcc = unitUniform := by
  have hm : Measurable flipIcc := (measurable_const.sub measurable_subtype_coe).subtype_mk
  ext s hs
  rw [Measure.map_apply hm hs, unitUniform_apply (hs.preimage hm), unitUniform_apply hs]
  have himg : Subtype.val '' (flipIcc ⁻¹' s) = (fun x : ℝ ↦ 1 - x) ⁻¹' (Subtype.val '' s) := by
    ext x; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    refine ⟨fun ⟨a, ha, hfa, hax⟩ ↦
        ⟨1 - a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, hfa, by linarith⟩, ?_⟩
    rintro ⟨b, hb, hbs, hbx⟩
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hb.2, hbx], by linarith [hb.1, hbx]⟩
    have hfb : flipIcc ⟨x, hx⟩ = ⟨b, hb⟩ := Subtype.ext (by dsimp [flipIcc]; linarith)
    exact ⟨x, hx, hfb.symm ▸ hbs, rfl⟩
  have hsub : (fun x : ℝ ↦ 1 - x) ⁻¹' (Subtype.val '' s) =
      ((-1 : ℝ) * ·) ⁻¹' ((1 + ·) ⁻¹' (Subtype.val '' s)) := by ext x; simp [sub_eq_add_neg]
  rw [himg, hsub, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add]; norm_num

private theorem exists_selfCoupling_of_map
    (g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (hg : Measurable g)
    (hmap : unitUniform.map g = unitUniform) {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (heq : ∀ (D : Fin m → ℝ × ℝ) ξ,
      orderSeedAlg.run m (D ∘ σ) ξ 0 = orderSeedAlg.run m D (g ξ) 0) :
    ∃ μ : Measure (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1),
      μ.map Prod.fst = unitUniform ∧ μ.map Prod.snd = unitUniform ∧
      ∀ D : Fin m → ℝ × ℝ, ∀ᵐ p ∂μ,
        orderSeedAlg.run m (D ∘ σ) p.1 = orderSeedAlg.run m D p.2 := by
  let pair : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 := fun ξ ↦ (ξ, g ξ)
  have hpair : Measurable pair := measurable_id.prodMk hg
  refine ⟨unitUniform.map pair,
    by rw [Measure.map_map measurable_fst hpair]; exact Measure.map_id,
    by rw [Measure.map_map measurable_snd hpair]; exact hmap, fun D ↦ ?_⟩
  have hf1 : Measurable (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      orderSeedAlg.run m (D ∘ σ) p.1 0) :=
    (orderSeedAlg.measurable_run m).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_const))
  have hf2 : Measurable (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      orderSeedAlg.run m D p.2 0) :=
    (orderSeedAlg.measurable_run m).comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_const))
  have hset : {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
      ¬ orderSeedAlg.run m (D ∘ σ) p.1 = orderSeedAlg.run m D p.2} =
      ({p | orderSeedAlg.run m (D ∘ σ) p.1 0 = orderSeedAlg.run m D p.2 0})ᶜ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_iff_not]
    exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  rw [ae_iff, hset, Measure.map_apply hpair (measurableSet_eq_fun hf1 hf2).compl,
    show pair ⁻¹' ({p | orderSeedAlg.run m (D ∘ σ) p.1 0 = orderSeedAlg.run m D p.2 0})ᶜ = ∅ by
      ext ξ; simp [pair, heq], measure_empty]

/-- `orderSeedAlg` is coupling-symmetric: permuting its two training inputs is compensated by the
measure-preserving reflection `ξ ↦ 1 - ξ` on `[0, 1]`. -/
theorem orderSeedAlg_isCouplingSymmetric : orderSeedAlg.IsCouplingSymmetric := by
  rw [Algorithm.isCouplingSymmetric_iff]; intro m σ
  by_cases hm : m = 2
  · subst hm
    by_cases hσ : σ = 1
    · subst hσ; exact exists_selfCoupling_of_map id measurable_id Measure.map_id fun _ _ ↦ rfl
    · obtain ⟨hσ0, hσ1⟩ : σ 0 = 1 ∧ σ 1 = 0 := by revert σ hσ; decide
      refine exists_selfCoupling_of_map flipIcc
        (measurable_const.sub measurable_subtype_coe).subtype_mk unitUniform_map_flipIcc
        fun D ξ ↦ ?_
      change (if ((D ∘ σ) 0).1 = ((D ∘ σ) 1).1 then (0 : ℝ)
          else if ((D ∘ σ) 0).1 < ((D ∘ σ) 1).1 then (if (ξ : ℝ) < 1 / 2 then 0 else 1)
          else (if (1 / 2 : ℝ) < (ξ : ℝ) then 0 else 1)) =
        (if (D 0).1 = (D 1).1 then 0
          else if (D 0).1 < (D 1).1 then (if 1 - (ξ : ℝ) < 1 / 2 then 0 else 1)
          else (if (1 / 2 : ℝ) < 1 - (ξ : ℝ) then 0 else 1))
      simp only [Function.comp_apply, hσ0, hσ1]
      rcases lt_trichotomy (D 0).1 (D 1).1 with h | h | h
      · simp only [ne_of_gt h, ne_of_lt h, not_lt_of_gt h, h, ↓reduceIte]
        split_ifs <;> first | rfl | linarith
      · simp [h]
      · simp only [ne_of_lt h, ne_of_gt h, not_lt_of_gt h, h, ↓reduceIte]
        split_ifs <;> first | rfl | linarith
  · exact exists_selfCoupling_of_map id measurable_id Measure.map_id fun D ξ ↦ by
      simp [orderSeedAlg, hm]

/-- For `R = {ξ ∈ [0, 1] | ξ ≤ 1 / 2}`, `orderSeedAlg` satisfies `Algorithm.IsCouplingSymmetric`
yet the seed-region override `seedRegionAlg orderSeedAlg 0 2 hR` violates
`Algorithm.IsCouplingSymmetric`. -/
theorem errata_seedRegionAlg_not_couplingSymmetric :
    let R : Set (Set.Icc (0 : ℝ) 1) := {ξ | (ξ : ℝ) ≤ 1 / 2}
    have hR : MeasurableSet R := measurableSet_Iic.preimage measurable_subtype_coe
    orderSeedAlg.IsCouplingSymmetric ∧
      ¬ (seedRegionAlg orderSeedAlg 0 2 hR).IsCouplingSymmetric := by
  let R : Set (Set.Icc (0 : ℝ) 1) := {ξ | (ξ : ℝ) ≤ 1 / 2}
  have hR : MeasurableSet R := measurableSet_Iic.preimage measurable_subtype_coe
  refine ⟨orderSeedAlg_isCouplingSymmetric, fun hcs ↦ ?_⟩
  obtain ⟨μ, hfst, _, hae⟩ := (Algorithm.isCouplingSymmetric_iff _).mp hcs 2 (Equiv.swap 0 1)
  let D : Fin 2 → ℝ × ℝ := fun i ↦ if i = 0 then (0, 0) else (1, 0)
  have hpos (D' : Fin 2 → ℝ × ℝ) {ξ : Set.Icc (0 : ℝ) 1} (hξ : ξ ∈ R) :
      (seedRegionAlg orderSeedAlg 0 2 hR).run 2 D' ξ 0 =
        (adversarialBaseAlg orderSeedAlg 0).run 2 D' ξ 0 := by
    change (overrideAlg orderSeedAlg (adversarialBaseAlg orderSeedAlg 0) _ _).run 2 D' ξ 0 = _
    exact overrideAlg_run_of_pos orderSeedAlg (adversarialBaseAlg orderSeedAlg 0) _ _ ⟨rfl, hξ⟩
  have hneg (D' : Fin 2 → ℝ × ℝ) {ξ : Set.Icc (0 : ℝ) 1} (hξ : ξ ∉ R) :
      (seedRegionAlg orderSeedAlg 0 2 hR).run 2 D' ξ 0 = orderSeedAlg.run 2 D' ξ 0 := by
    change (overrideAlg orderSeedAlg (adversarialBaseAlg orderSeedAlg 0) _ _).run 2 D' ξ 0 = _
    exact overrideAlg_run_of_neg _ _ _ _ fun h ↦ hξ h.2
  have hD_one : ∀ ξ : Set.Icc (0 : ℝ) 1, (seedRegionAlg orderSeedAlg 0 2 hR).run 2 D ξ 0 = 1 := by
    intro ξ; by_cases hξ : ξ ∈ R
    · rw [hpos D hξ, adversarialBaseAlg_run_succ,
        show (fun τ : Equiv.Perm (Fin 2) ↦
          orderSeedAlg.run 1 (fun i ↦ D (τ i.castSucc)) ξ 0) = fun _ ↦ 0 by
          funext τ; simp [orderSeedAlg], Finset.sup'_const]; norm_num
    · have hgt : 1 / 2 < (ξ : ℝ) := by simpa only [R, Set.mem_ofPred_eq, not_le] using hξ
      rw [hneg D hξ]
      change (if (D 0).1 = (D 1).1 then 0 else if (D 0).1 < (D 1).1 then
        (if (ξ : ℝ) < 1 / 2 then 0 else 1) else (if 1 / 2 < (ξ : ℝ) then 0 else 1)) = 1
      rw [show (D 0).1 = 0 from rfl, show (D 1).1 = 1 from rfl]; norm_num; linarith
  have hDswap_zero : ∀ ξ ∈ Rᶜ,
      (seedRegionAlg orderSeedAlg 0 2 hR).run 2 (D ∘ Equiv.swap 0 1) ξ 0 = 0 := by
    intro ξ hξ
    have hgt : 1 / 2 < (ξ : ℝ) := by
      simpa only [R, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] using hξ
    rw [hneg (D ∘ Equiv.swap 0 1) hξ]
    change (if ((D ∘ Equiv.swap 0 1) 0).1 = ((D ∘ Equiv.swap 0 1) 1).1 then 0
      else if ((D ∘ Equiv.swap 0 1) 0).1 < ((D ∘ Equiv.swap 0 1) 1).1 then
        (if (ξ : ℝ) < 1 / 2 then 0 else 1) else (if 1 / 2 < (ξ : ℝ) then 0 else 1)) = 0
    rw [show ((D ∘ Equiv.swap 0 1) 0).1 = 1 from rfl,
      show ((D ∘ Equiv.swap 0 1) 1).1 = 0 from rfl]; norm_num; exact hgt
  have hsub : Prod.fst ⁻¹' Rᶜ ⊆ {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
      ¬ (seedRegionAlg orderSeedAlg 0 2 hR).run 2 (D ∘ Equiv.swap 0 1) p.1 =
        (seedRegionAlg orderSeedAlg 0 2 hR).run 2 D p.2} :=
    fun p hp heq ↦ by linarith [hDswap_zero p.1 hp, hD_one p.2, congrFun heq 0]
  have hu0 : unitUniform Rᶜ = 0 := by
    rw [← hfst, Measure.map_apply measurable_fst hR.compl,
      measure_mono_null hsub (ae_iff.mp (hae D))]
  have hreal0 : unitUniform.real Rᶜ = 0 := by rw [Measure.real_def, hu0, ENNReal.toReal_zero]
  have hreal_half : unitUniform.real Rᶜ = 1 / 2 := by
    rw [probReal_compl_eq_one_sub hR,
      show unitUniform.real R = 1 / 2 from unitUniform_real_Iic_coe (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- At `n = 25` and `p = 1 / 2`, a single Bernoulli trial (`i_{M-1} + i_M = 1`) has point mass
`Bin(1, 1 / 2) {1} = 1 / 2 = 0.5`, which strictly exceeds `1.12 / √(25 · (1 / 2) · (1 / 2)) =
0.448`. -/
theorem errata_multinom_induction_step :
    let p_bin : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (ProbabilityTheory.binomial 1 p_bin).real {1} = 1 / 2 ∧
      (1.12 : ℝ) / Real.sqrt ((25 : ℝ) * (1 / 2) * (1 / 2)) <
        (ProbabilityTheory.binomial 1 p_bin).real {1} := by
  dsimp only
  have hbin : (ProbabilityTheory.binomial 1 ⟨1 / 2, by norm_num, by norm_num⟩).real {1} =
      1 / 2 := by rw [ProbabilityTheory.binomial_real_singleton]; norm_num
  refine ⟨hbin, ?_⟩
  rw [hbin, show (25 : ℝ) * (1 / 2) * (1 / 2) = (5 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2405_15107
