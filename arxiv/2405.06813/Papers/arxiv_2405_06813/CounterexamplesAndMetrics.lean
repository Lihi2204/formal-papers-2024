module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyang Zhang, "A note on distance
   variance for categorical variables", arXiv:2405.06813 (v1), https://arxiv.org/abs/2405.06813.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06813.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Counterexamples, Multi-Category Failure of (A3), and Valid $p = 1$ Spread Metrics

This module formalizes the concrete evaluations, counterexamples, axiom validations, and errata
witnesses in Sections 1–4 of Qingyang Zhang, *"A note on distance variance for categorical
variables"* (`arXiv:2405.06813v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Binary vs. multi-category distance variance (`manuscript.tex:229-243`, Figures 2 & 3)**:
   - Binary identity `distanceVariance_fin2_eq` ($\mathcal{V}(\pi) = 2\sqrt{2}\pi_0\pi_1 =
     \sqrt{2} G(\pi)$) and full validity `distanceVariance_fin2_isValidSpreadMeasure` for $K = 2$.
   - Uniform distribution formulas `distanceVarianceSq_uniform`, `distanceVariance_uniform`,
     Figure 2 exact values `distanceVariance_uniform_values_fig2` ($K = 1, 2, 3, 4$), strict
     decrease `distanceVariance_uniform_strictAnti_of_two_le` for $K \ge 2$, and asymptotic limit
     `tendsto_distanceVariance_uniform_zero` ($\mathcal{V}(1/K, \dots, 1/K) \to 0$).
   - Universal violation of Axiom (A3) `distanceVariance_not_satisfiesAxiomA3_of_three_le` for
     every $K \ge 3$ and the explicit $K = 6$ Figure 3 counterexample
     `figure3_counterexample_fin6`.
2. **Valid $p = 1$ spread measures (`manuscript.tex:245-249`)**:
   - Strict Schur-concavity from strict univariate concavity via Marshall–Olkin sorted Robin Hood
     chains (`TauCeti.exists_monotone_robinHood_chain_of_majorizedBy`), establishing
     `sinSpread_isValidSpreadMeasure`, `expSpread_satisfiesAxiomA2_and_A3`, and
     `shiftedExpSpread_isValidSpreadMeasure` for all $K \ge 1$.
3. **Section 4 Lin (1998) dissimilarity and compiling `README.md#formalization-notes`
   counterexamples
   (`manuscript.tex:88, 133-141, 194, 247, 257`)**:
   - Symmetry, bounds, and uniform simplex non-vacuity checks `linSimilarity_symm`,
     `linSimilarity_pos`, `linSimilarity_le_one`, `linSimilarity_uniform_eq`, and
     `linSimilarity_uniform_bounds`.
   - Compiling counterexamples `erratum1_printed_estimator_counterexample`,
     `erratum2_geomSpread_special_cases_counterexample`, `erratum3_example1_rhs_not_probDist`, and
     `erratum4_expSpread_vertex_nonzero` verifying four of the five discrepancies recorded in
     `README.md#formalization-notes` (with the fifth, `erratum_remark1_secondOrder_not_necessary`,
     proved in
     `AxiomsAndSchur.lean`).

## Main declarations

* `Papers.arxiv_2405_06813.distanceVariance_fin2_eq`,
  `Papers.arxiv_2405_06813.distanceVariance_fin2_isValidSpreadMeasure`
* `Papers.arxiv_2405_06813.distanceVarianceSq_uniform`,
  `Papers.arxiv_2405_06813.distanceVariance_uniform`,
  `Papers.arxiv_2405_06813.distanceVariance_uniform_values_fig2`,
  `Papers.arxiv_2405_06813.distanceVariance_uniform_strictAnti_of_two_le`,
  `Papers.arxiv_2405_06813.tendsto_distanceVariance_uniform_zero`,
  `Papers.arxiv_2405_06813.distanceVariance_not_satisfiesAxiomA3_of_three_le`,
  `Papers.arxiv_2405_06813.figure3_counterexample_fin6`
* `Papers.arxiv_2405_06813.sinSpread_isValidSpreadMeasure`,
  `Papers.arxiv_2405_06813.expSpread_satisfiesAxiomA2_and_A3`,
  `Papers.arxiv_2405_06813.shiftedExpSpread_isValidSpreadMeasure`
* `Papers.arxiv_2405_06813.linSimilarity_symm`,
  `Papers.arxiv_2405_06813.linSimilarity_pos`,
  `Papers.arxiv_2405_06813.linSimilarity_le_one`,
  `Papers.arxiv_2405_06813.linSimilarity_uniform_eq`,
  `Papers.arxiv_2405_06813.linSimilarity_uniform_bounds`
* `Papers.arxiv_2405_06813.erratum1_printed_estimator_counterexample`,
  `Papers.arxiv_2405_06813.erratum2_geomSpread_special_cases_counterexample`,
  `Papers.arxiv_2405_06813.erratum3_example1_rhs_not_probDist`,
  `Papers.arxiv_2405_06813.erratum4_expSpread_vertex_nonzero`

## Source correspondence

Read against `manuscript.tex` (`arXiv:2405.06813v1`):

* Section 3 (`manuscript.tex:229-243`) & Figures 2–3: `distanceVariance_fin2_eq`,
  `distanceVariance_fin2_isValidSpreadMeasure`, `distanceVarianceSq_uniform`,
  `distanceVariance_uniform`, `distanceVariance_uniform_values_fig2`,
  `distanceVariance_uniform_strictAnti_of_two_le`, `tendsto_distanceVariance_uniform_zero`,
  `distanceVariance_not_satisfiesAxiomA3_of_three_le`, `figure3_counterexample_fin6`.
* Section 3 (`manuscript.tex:245-249`): `sinSpread_isValidSpreadMeasure`,
  `expSpread_satisfiesAxiomA2_and_A3`, `shiftedExpSpread_isValidSpreadMeasure`.
* Section 4 (`manuscript.tex:257`): `linSimilarity_symm`, `linSimilarity_pos`,
  `linSimilarity_le_one`, `linSimilarity_uniform_eq`, `linSimilarity_uniform_bounds`.
* Errata witnesses (`manuscript.tex:88, 133-141, 194, 247`):
  `erratum1_printed_estimator_counterexample`, `erratum2_geomSpread_special_cases_counterexample`,
  `erratum3_example1_rhs_not_probDist`, `erratum4_expSpread_vertex_nonzero`.

## Formalization Notes

See `README.md#formalization-notes` for full details on the four compiled source
discrepancies formalized in Section 3 of this file.
-/

public section

open Finset Function Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2405_06813

/-! ### 1. Binary vs. multi-category distance variance (Figures 2 & 3) -/

section BinaryAndUniform

private lemma distanceVarianceSq_fin2_expand (π : Fin 2 → ℝ) :
    distanceVarianceSq π =
      2 * ((π 0) ^ 2 * (π 0 - 1) ^ 2 + (π 1) ^ 2 * (π 1 - 1) ^ 2 +
        2 * (π 0) ^ 2 * (π 1) ^ 2) := by
  rw [distanceVarianceSq_def, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

private lemma distanceVarianceSq_fin2_of_sum_one {π : Fin 2 → ℝ} (hsum : π 0 + π 1 = 1) :
    distanceVarianceSq π = (2 * Real.sqrt 2 * π 0 * π 1) ^ 2 := by
  rw [distanceVarianceSq_fin2_expand]
  have h0 : π 0 - 1 = -π 1 := by linarith
  have h1 : π 1 - 1 = -π 0 := by linarith
  rw [h0, h1]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    2 * ((π 0) ^ 2 * (-π 1) ^ 2 + (π 1) ^ 2 * (-π 0) ^ 2 + 2 * (π 0) ^ 2 * (π 1) ^ 2)
        = 4 * (2 * (π 0) ^ 2 * (π 1) ^ 2) := by ring
    _ = 4 * (Real.sqrt 2 ^ 2 * (π 0) ^ 2 * (π 1) ^ 2) := by rw [hsq2]
    _ = (2 * Real.sqrt 2 * π 0 * π 1) ^ 2 := by ring

/-- For a binary categorical variable ($K = 2$) with probability distribution `π : Fin 2 → ℝ`,
the Euclidean distance variance equals $2\sqrt{2}\pi_0 \pi_1$. -/
theorem distanceVariance_fin2_eq {π : Fin 2 → ℝ} (hπ : ProbabilityTheory.IsProbDist π) :
    distanceVariance π = 2 * Real.sqrt 2 * π 0 * π 1 := by
  have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one
  rw [distanceVariance_def, distanceVarianceSq_fin2_of_sum_one hsum]
  exact Real.sqrt_sq (by positivity [hπ.nonneg 0, hπ.nonneg 1])

/-- For a binary categorical variable ($K = 2$) with probability distribution `π : Fin 2 → ℝ`,
the Euclidean distance variance equals $\sqrt{2} G(\pi)$ where $G(\pi) = 1 - \pi_0^2 - \pi_1^2$
is the Gini index. -/
theorem distanceVariance_fin2_eq_sqrt_two_mul_giniIndex {π : Fin 2 → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    distanceVariance π = Real.sqrt 2 * giniIndex π := by
  rw [distanceVariance_fin2_eq hπ, giniIndex_def, Fin.sum_univ_two]
  have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one
  have hgini : 1 - ((π 0) ^ 2 + (π 1) ^ 2) = 2 * π 0 * π 1 := by
    linear_combination -(π 0 + π 1 + 1) * hsum
  rw [hgini]
  ring

private lemma distanceVariance_fin2_satisfiesAxiomA1 :
    SatisfiesAxiomA1 (distanceVariance (K := 2)) := by
  rw [satisfiesAxiomA1_def]
  intro π hπ
  rw [distanceVariance_fin2_eq hπ]
  have h0 : 0 ≤ π 0 := hπ.nonneg 0
  have h1 : 0 ≤ π 1 := hπ.nonneg 1
  have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one
  refine ⟨by positivity, ?_⟩
  have hc : (2 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  constructor
  · intro heq
    have hprod : π 0 * π 1 = 0 := by
      have : (2 * Real.sqrt 2) * (π 0 * π 1) = 0 := by linear_combination heq
      exact (mul_eq_zero.mp this).resolve_left hc
    rcases mul_eq_zero.mp hprod with hp0 | hp1
    · exact ⟨1, by linarith⟩
    · exact ⟨0, by linarith⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · dsimp at hk
      have hp1 : π 1 = 0 := by linarith
      simp [hp1]
    · dsimp at hk
      have hp0 : π 0 = 0 := by linarith
      simp [hp0]

private lemma distanceVariance_fin2_satisfiesAxiomA2 :
    SatisfiesAxiomA2 (distanceVariance (K := 2)) := by
  rw [satisfiesAxiomA2_def]
  have heq : (distanceVariance (K := 2)) = fun π ↦ Real.sqrt (distanceVarianceSq π) := by
    ext π; exact distanceVariance_def π
  rw [heq]
  have hsmooth : ContDiff ℝ 1 (distanceVarianceSq (K := 2)) := by
    have heq' : (distanceVarianceSq (K := 2)) = fun π : Fin 2 → ℝ ↦
        2 * ((π 0) ^ 2 * (π 0 - 1) ^ 2 + (π 1) ^ 2 * (π 1 - 1) ^ 2 +
          2 * (π 0) ^ 2 * (π 1) ^ 2) := by
      ext π; exact distanceVarianceSq_fin2_expand π
    rw [heq']
    have h0 : ContDiff ℝ 1 (fun π : Fin 2 → ℝ ↦ π 0) := contDiff_pi.mp contDiff_id 0
    have h1 : ContDiff ℝ 1 (fun π : Fin 2 → ℝ ↦ π 1) := contDiff_pi.mp contDiff_id 1
    fun_prop
  refine hsmooth.contDiffOn.sqrt fun π hπ ↦ ?_
  rw [distanceVarianceSq_fin2_expand]
  have h0 : 0 < π 0 := hπ.2 0
  have h1 : 0 < π 1 := hπ.2 1
  have ha : 0 ≤ (π 0) ^ 2 * (π 0 - 1) ^ 2 := by positivity
  have hb : 0 ≤ (π 1) ^ 2 * (π 1 - 1) ^ 2 := by positivity
  have hab : 0 < 2 * (π 0) ^ 2 * (π 1) ^ 2 := by positivity
  linarith

private lemma distanceVariance_fin2_satisfiesAxiomA3 :
    SatisfiesAxiomA3 (distanceVariance (K := 2)) := by
  rw [satisfiesAxiomA3_def]
  intro π π' hπ hπ' hstrict
  rw [strictMajorizedBy_iff] at hstrict
  obtain ⟨hmaj0, hnotmaj0⟩ := hstrict
  rw [distanceVariance_fin2_eq hπ, distanceVariance_fin2_eq hπ']
  have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one
  have hsum' : π' 0 + π' 1 = 1 := by simpa [Fin.sum_univ_two] using hπ'.sum_eq_one
  have hvec : π = ![π 0, π 1] := by ext i; fin_cases i <;> rfl
  have hvec' : π' = ![π' 0, π' 1] := by ext i; fin_cases i <;> rfl
  have hmaj : TauCeti.MajorizedBy ![π 0, π 1] ![π' 0, π' 1] := by
    simpa only [← hvec, ← hvec'] using hmaj0
  obtain ⟨hlo, hhi, _⟩ := TauCeti.majorizedBy_fin2_iff_between.mp hmaj
  have hne : π 0 ≠ π' 0 ∧ π 0 ≠ π' 1 := by
    refine ⟨fun h0 ↦ hnotmaj0 ?_, fun h1 ↦ hnotmaj0 ?_⟩
    · have hπeq : π' = π := by
        ext i; fin_cases i
        · exact h0.symm
        · dsimp; linarith
      rw [hπeq]
      exact TauCeti.MajorizedBy.refl π
    · have hπeq : π' = π ∘ Equiv.swap 0 1 := by
        ext i; fin_cases i
        · simp [Function.comp_apply]; linarith
        · simp [Function.comp_apply, h1]
      rw [hπeq]
      exact (TauCeti.MajorizedBy.refl π).comp_perm_left (Equiv.swap 0 1)
  have hlt_prod : π' 0 * π' 1 < π 0 * π 1 := by
    rcases le_total (π' 0) (π' 1) with hle | hle
    · rw [min_eq_left hle] at hlo
      rw [max_eq_right hle] at hhi
      have hlt0 : π' 0 < π 0 := lt_of_le_of_ne hlo (Ne.symm hne.1)
      have hlt1 : π 0 < π' 1 := lt_of_le_of_ne hhi hne.2
      have hsub : π 1 = 1 - π 0 := by linarith
      have hsub' : π' 1 = 1 - π' 0 := by linarith
      rw [hsub, hsub']
      nlinarith
    · rw [min_eq_right hle] at hlo
      rw [max_eq_left hle] at hhi
      have hlt0 : π' 1 < π 0 := lt_of_le_of_ne hlo (Ne.symm hne.2)
      have hlt1 : π 0 < π' 0 := lt_of_le_of_ne hhi hne.1
      have hsub : π 1 = 1 - π 0 := by linarith
      have hsub' : π' 1 = 1 - π' 0 := by linarith
      rw [hsub, hsub']
      nlinarith
  have hc : 0 < (2 * Real.sqrt 2 : ℝ) := by positivity
  calc
    2 * Real.sqrt 2 * π' 0 * π' 1 = (2 * Real.sqrt 2) * (π' 0 * π' 1) := by ring
    _ < (2 * Real.sqrt 2) * (π 0 * π 1) := mul_lt_mul_of_pos_left hlt_prod hc
    _ = 2 * Real.sqrt 2 * π 0 * π 1 := by ring

/-- For binary categorical variables ($K = 2$), Euclidean distance variance satisfies all three
spread axioms (A1)–(A3) and is therefore a valid spread measure. -/
theorem distanceVariance_fin2_isValidSpreadMeasure :
    IsValidSpreadMeasure (distanceVariance (K := 2)) := by
  rw [isValidSpreadMeasure_def]
  exact ⟨distanceVariance_fin2_satisfiesAxiomA1,
    distanceVariance_fin2_satisfiesAxiomA2,
    distanceVariance_fin2_satisfiesAxiomA3⟩

/-- Squared Euclidean distance variance of the uniform distribution $\pi_k = 1/K$ on $K \ge 1$
categories equals $\frac{2(K - 1)}{K^2}$. -/
theorem distanceVarianceSq_uniform {K : ℕ} (hK : 1 ≤ K) :
    distanceVarianceSq (fun _ : Fin K ↦ (1 : ℝ) / K) = 2 * ((K : ℝ) - 1) / (K : ℝ) ^ 2 := by
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [distanceVarianceSq_def]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Euclidean distance variance of the uniform distribution $\pi_k = 1/K$ on $K \ge 1$ categories
equals $\frac{\sqrt{2(K - 1)}}{K}$. -/
theorem distanceVariance_uniform {K : ℕ} (hK : 1 ≤ K) :
    distanceVariance (fun _ : Fin K ↦ (1 : ℝ) / K) = Real.sqrt (2 * ((K : ℝ) - 1)) / (K : ℝ) := by
  have hK_nonneg : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hnum_nonneg : 0 ≤ 2 * ((K : ℝ) - 1) := by
    have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
    linarith
  rw [distanceVariance_def, distanceVarianceSq_uniform hK, Real.sqrt_div hnum_nonneg,
    Real.sqrt_sq hK_nonneg]

/-- Exact Euclidean distance variance values of the uniform distributions on $K = 1, 2, 3, 4$
categories: $0$, $\sqrt{2}/2$, $2/3$, and $\sqrt{6}/4$. -/
theorem distanceVariance_uniform_values_fig2 :
    distanceVariance (fun _ : Fin 1 ↦ (1 : ℝ) / 1) = 0 ∧
    distanceVariance (fun _ : Fin 2 ↦ (1 : ℝ) / 2) = Real.sqrt 2 / 2 ∧
    distanceVariance (fun _ : Fin 3 ↦ (1 : ℝ) / 3) = 2 / 3 ∧
    distanceVariance (fun _ : Fin 4 ↦ (1 : ℝ) / 4) = Real.sqrt 6 / 4 := by
  have h1 := distanceVariance_uniform (K := 1) (by omega)
  have h2 := distanceVariance_uniform (K := 2) (by omega)
  have h3 := distanceVariance_uniform (K := 3) (by omega)
  have h4 := distanceVariance_uniform (K := 4) (by omega)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]
    have hsqrt4 : Real.sqrt (2 * ((3 : ℝ) - 1)) = 2 := by
      have : (2 : ℝ) * (3 - 1) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]
  · rw [h4]; norm_num

/-- For $K \ge 2$, the Euclidean distance variance of the uniform distribution on $K$ categories
strictly decreases as $K$ increases. -/
theorem distanceVariance_uniform_strictAnti_of_two_le {K : ℕ} (hK : 2 ≤ K) :
    distanceVariance (fun _ : Fin (K + 1) ↦ (1 : ℝ) / (K + 1)) <
      distanceVariance (fun _ : Fin K ↦ (1 : ℝ) / K) := by
  have hsq_succ := distanceVarianceSq_uniform (K := K + 1) (by omega)
  have hsq_cur := distanceVarianceSq_uniform (K := K) (by omega)
  push_cast at hsq_succ
  rw [distanceVariance_def, distanceVariance_def, hsq_succ, hsq_cur]
  have hKr : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  refine Real.sqrt_lt_sqrt ?_ ?_
  · simp only [add_sub_cancel_right]
    positivity
  · have hpos1 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
    have hpos2 : (0 : ℝ) < ((K : ℝ) + 1) ^ 2 := by positivity
    rw [div_lt_div_iff₀ hpos2 hpos1]
    nlinarith

/-- As the number of categories $K \to \infty$, the Euclidean distance variance of the uniform
distribution converges to $0$. -/
theorem tendsto_distanceVariance_uniform_zero :
    Filter.Tendsto (fun K : ℕ ↦ distanceVariance (fun _ : Fin K ↦ (1 : ℝ) / K))
      Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun K : ℕ ↦ distanceVarianceSq (fun _ : Fin K ↦ (1 : ℝ) / K))
      Filter.atTop (nhds 0) := by
    have hev : ∀ᶠ K : ℕ in Filter.atTop,
        distanceVarianceSq (fun _ : Fin K ↦ (1 : ℝ) / K) =
          2 * (1 / (K : ℝ)) - 2 * (1 / (K : ℝ)) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      rw [distanceVarianceSq_uniform hK]
      have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [Filter.tendsto_congr' hev]
    have h1 : Filter.Tendsto (fun K : ℕ ↦ (1 : ℝ) / (K : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using (h1.const_mul 2).sub ((h1.pow 2).const_mul 2)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Function.comp_def, distanceVariance_def] using hsqrt

/-- For every $K \ge 3$, Euclidean distance variance violates Axiom (A3) (strict
Schur-concavity), witnessed by $(1/K, \dots, 1/K) \prec_s (0, 1/(K-1), \dots, 1/(K-1))$. -/
theorem distanceVariance_not_satisfiesAxiomA3_of_three_le {K : ℕ} (hK : 3 ≤ K) :
    ¬SatisfiesAxiomA3 (distanceVariance (K := K)) := by
  rw [satisfiesAxiomA3_def]
  intro hA3
  let i0 : Fin K := ⟨0, by omega⟩
  let π : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
  let π' : Fin K → ℝ := fun i ↦ if i = i0 then 0 else (1 : ℝ) / ((K : ℝ) - 1)
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKr_ge3 : (3 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hKm1 : ((K : ℝ) - 1) ≠ 0 := hKm1_pos.ne'
  have hπ_prob : ProbabilityTheory.IsProbDist π := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [π, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hKr
  have hrest_sum : ∑ i ∈ univ.erase i0, π' i = 1 := by
    have hcongr : ∑ i ∈ univ.erase i0, π' i =
        ∑ _i ∈ univ.erase i0, (1 : ℝ) / ((K : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [π', (Finset.mem_erase.mp hi).1]
    rw [hcongr, sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    exact mul_one_div_cancel hKm1
  have hπ'_sum : ∑ i : Fin K, π' i = 1 := by
    rw [← Finset.add_sum_erase univ π' (Finset.mem_univ i0), hrest_sum]
    simp [π']
  have hπ'_prob : ProbabilityTheory.IsProbDist π' := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun i ↦ ?_, hπ'_sum⟩
    dsimp [π']
    split_ifs
    · exact le_rfl
    · positivity
  have hπ_mono : Monotone π := fun _ _ _ ↦ le_rfl
  have hπ'_mono : Monotone π' := by
    intro a b hab
    dsimp [π']
    split_ifs with ha hb hb
    · exact le_rfl
    · positivity
    · exfalso
      have hb0 : (b : ℕ) = 0 := congrArg Fin.val hb
      have ha0 : (a : ℕ) ≠ 0 := fun h ↦ ha (Fin.ext h)
      have : (a : ℕ) ≤ (b : ℕ) := hab
      omega
    · exact le_rfl
  have hmaj : TauCeti.MajorizedBy π π' := by
    rw [TauCeti.majorizedBy_iff]
    refine ⟨fun k ↦ ?_, hπ_prob.sum_eq_one.trans hπ'_sum.symm⟩
    rw [TauCeti.incSort_eq_self_of_monotone hπ_mono,
      TauCeti.incSort_eq_self_of_monotone hπ'_mono]
    have hprefix_π : ∀ j : ℕ, j ≤ K → TauCeti.prefixSum j π = (j : ℝ) / (K : ℝ) := by
      intro j
      induction j with
      | zero => intro _; rw [TauCeti.prefixSum_zero]; simp
      | succ j ih =>
        intro hj
        rw [TauCeti.prefixSum_succ (by omega : j < K), ih (by omega)]
        push_cast
        simp only [π]
        ring
    have hprefix_π' : ∀ j : ℕ, 1 ≤ j → j ≤ K →
        TauCeti.prefixSum j π' = ((j : ℝ) - 1) / ((K : ℝ) - 1) := by
      intro j hj1
      induction j, hj1 using Nat.le_induction with
      | base =>
        intro _
        rw [show (1 : ℕ) = 0 + 1 from rfl, TauCeti.prefixSum_succ (by omega : 0 < K),
          TauCeti.prefixSum_zero]
        have hzero_idx : (⟨0, by omega⟩ : Fin K) = i0 := rfl
        simp [hzero_idx, π']
      | succ j hj1 ih =>
        intro hjK
        rw [TauCeti.prefixSum_succ (by omega : j < K), ih (by omega)]
        have hne : (⟨j, by omega⟩ : Fin K) ≠ i0 := by
          intro h
          have : j = 0 := congrArg Fin.val h
          omega
        simp only [π', hne, ↓reduceIte]
        push_cast
        ring
    have hk_cases : k = 0 ∨ (1 ≤ k ∧ k ≤ K) ∨ K < k := by omega
    rcases hk_cases with rfl | ⟨hk1, hkK⟩ | hgt
    · rw [TauCeti.prefixSum_zero, TauCeti.prefixSum_zero]
    · rw [hprefix_π k hkK, hprefix_π' k hk1 hkK]
      have hKpos : (0 : ℝ) < K := by linarith
      have hkr : (k : ℝ) ≤ K := Nat.cast_le.mpr hkK
      rw [div_le_div_iff₀ hKm1_pos hKpos]
      nlinarith
    · rw [TauCeti.prefixSum_of_le (by omega : K ≤ k), TauCeti.prefixSum_of_le (by omega : K ≤ k),
        hπ_prob.sum_eq_one, hπ'_sum]
  have hnot_maj : ¬TauCeti.MajorizedBy π' π := by
    intro hrev
    have h1 := (TauCeti.majorizedBy_iff.mp hrev).1 1
    rw [TauCeti.incSort_eq_self_of_monotone hπ_mono,
      TauCeti.incSort_eq_self_of_monotone hπ'_mono,
      show (1 : ℕ) = 0 + 1 from rfl,
      TauCeti.prefixSum_succ (by omega : 0 < K),
      TauCeti.prefixSum_succ (by omega : 0 < K),
      TauCeti.prefixSum_zero, TauCeti.prefixSum_zero] at h1
    have hzero_idx : (⟨0, by omega⟩ : Fin K) = i0 := rfl
    simp only [hzero_idx, π, π', ↓reduceIte, zero_add] at h1
    have : (0 : ℝ) < 1 / (K : ℝ) := by positivity
    linarith
  have hstrict : StrictMajorizedBy π π' := by
    rw [strictMajorizedBy_iff]
    exact ⟨hmaj, hnot_maj⟩
  have hlt := hA3 π π' hπ_prob hπ'_prob hstrict
  have hsq_unif_m1 := distanceVarianceSq_uniform (K := K - 1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at hsq_unif_m1
  have hsq_π' : distanceVarianceSq π' =
      distanceVarianceSq (fun _ : Fin (K - 1) ↦ (1 : ℝ) / (K - 1)) := by
    rw [hsq_unif_m1, distanceVarianceSq_def]
    have hs2 : ∑ i : Fin K, (π' i) ^ 2 = 1 / ((K : ℝ) - 1) := by
      rw [← Finset.add_sum_erase univ (fun i ↦ (π' i) ^ 2) (Finset.mem_univ i0)]
      have hcongr : ∑ i ∈ univ.erase i0, (π' i) ^ 2 =
          ∑ _i ∈ univ.erase i0, ((1 : ℝ) / ((K : ℝ) - 1)) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [π', (Finset.mem_erase.mp hi).1]
      rw [hcongr, sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      simp only [π', ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      field_simp
    have hs3 : ∑ i : Fin K, (π' i) ^ 3 = 1 / ((K : ℝ) - 1) ^ 2 := by
      rw [← Finset.add_sum_erase univ (fun i ↦ (π' i) ^ 3) (Finset.mem_univ i0)]
      have hcongr : ∑ i ∈ univ.erase i0, (π' i) ^ 3 =
          ∑ _i ∈ univ.erase i0, ((1 : ℝ) / ((K : ℝ) - 1)) ^ 3 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [π', (Finset.mem_erase.mp hi).1]
      rw [hcongr, sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      simp only [π', ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      field_simp
    rw [hs2, hs3]
    field_simp
    ring
  have hdv_π' : distanceVariance π' =
      distanceVariance (fun _ : Fin (K - 1) ↦ (1 : ℝ) / (K - 1)) := by
    rw [distanceVariance_def, hsq_π', ← distanceVariance_def]
  have hanti := distanceVariance_uniform_strictAnti_of_two_le (K := K - 1) (by omega)
  have h1 := distanceVariance_uniform (K := K) (by omega)
  have h2 := distanceVariance_uniform (K := K - 1) (by omega)
  have h3 := distanceVariance_uniform (K := (K - 1) + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at h3
  rw [h3, h2] at hanti
  have hcast2 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    ring
  rw [hcast2] at hanti
  rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at h2 hanti
  rw [hdv_π', h1, h2] at hlt
  linarith

/-- On $K = 6$ categories, the uniform distribution $\pi_2 = (1/6, \dots, 1/6)$ strictly majorizes
the concentrated distribution $\pi_1 = (1/2, 1/4, 1/8, 1/16, 1/32, 1/32)$ ($\pi_2 \prec_s \pi_1$),
yet $\mathcal{V}(\pi_2) = \sqrt{5/18} < \sqrt{41881/131072} = \mathcal{V}(\pi_1)$, violating
Axiom (A3). -/
theorem figure3_counterexample_fin6 :
    let π₁ : Fin 6 → ℝ := ![1 / 2, 1 / 4, 1 / 8, 1 / 16, 1 / 32, 1 / 32]
    let π₂ : Fin 6 → ℝ := fun _ ↦ 1 / 6
    ProbabilityTheory.IsProbDist π₁ ∧
    ProbabilityTheory.IsProbDist π₂ ∧
    StrictMajorizedBy π₂ π₁ ∧
    distanceVarianceSq π₁ = 41881 / 131072 ∧
    distanceVarianceSq π₂ = 5 / 18 ∧
    distanceVariance π₂ < distanceVariance π₁ := by
  intro π₁ π₂
  have hπ₁_prob : ProbabilityTheory.IsProbDist π₁ := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [π₁]
    · simp [Fin.sum_univ_six, π₁]; norm_num
  have hπ₂_prob : ProbabilityTheory.IsProbDist π₂ := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by norm_num [π₂], ?_⟩
    simp [π₂]
  have hrev_mono : Monotone (π₁ ∘ Fin.rev) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;> simp [π₁, Fin.rev] <;> norm_num
  have hsort₁ : TauCeti.incSort π₁ = π₁ ∘ Fin.rev := by
    rw [← TauCeti.incSort_comp_perm π₁ Fin.revPerm]
    exact TauCeti.incSort_eq_self_of_monotone hrev_mono
  have hsort₂ : TauCeti.incSort π₂ = π₂ :=
    TauCeti.incSort_eq_self_of_monotone (fun _ _ _ ↦ le_rfl)
  have hmaj : TauCeti.MajorizedBy π₂ π₁ := by
    rw [TauCeti.majorizedBy_iff]
    refine ⟨fun k ↦ ?_, hπ₂_prob.sum_eq_one.trans hπ₁_prob.sum_eq_one.symm⟩
    rw [hsort₁, hsort₂]
    by_cases hk : k ≤ 6
    · interval_cases k
      · simp [TauCeti.prefixSum_zero]
      · simp [TauCeti.prefixSum_succ, TauCeti.prefixSum_zero, π₁, π₂, Fin.rev]; norm_num
      · simp [TauCeti.prefixSum_succ, TauCeti.prefixSum_zero, π₁, π₂, Fin.rev]; norm_num
      · simp [TauCeti.prefixSum_succ, TauCeti.prefixSum_zero, π₁, π₂, Fin.rev]; norm_num
      · simp [TauCeti.prefixSum_succ, TauCeti.prefixSum_zero, π₁, π₂, Fin.rev]; norm_num
      · simp [TauCeti.prefixSum_succ, TauCeti.prefixSum_zero, π₁, π₂, Fin.rev]; norm_num
      · simp [TauCeti.prefixSum_succ, TauCeti.prefixSum_zero, π₁, π₂, Fin.rev]; norm_num
    · rw [TauCeti.prefixSum_of_le (by omega : 6 ≤ k), TauCeti.prefixSum_of_le (by omega : 6 ≤ k)]
      have hsum_rev : ∑ i : Fin 6, (π₁ ∘ Fin.rev) i = ∑ i : Fin 6, π₁ i :=
        Equiv.sum_comp Fin.revPerm π₁
      rw [hsum_rev, hπ₁_prob.sum_eq_one, hπ₂_prob.sum_eq_one]
  have hnot_maj : ¬TauCeti.MajorizedBy π₁ π₂ := by
    intro hrev
    have h1 := (TauCeti.majorizedBy_iff.mp hrev).1 1
    rw [hsort₁, hsort₂, show (1 : ℕ) = 0 + 1 from rfl,
      TauCeti.prefixSum_succ (by omega : 0 < 6),
      TauCeti.prefixSum_succ (by omega : 0 < 6),
      TauCeti.prefixSum_zero, TauCeti.prefixSum_zero] at h1
    simp [π₁, π₂, Fin.rev] at h1
    norm_num at h1
  have hsq₁ : distanceVarianceSq π₁ = 41881 / 131072 := by
    rw [distanceVarianceSq_def]
    simp [Fin.sum_univ_six, π₁]; norm_num
  have hsq₂ : distanceVarianceSq π₂ = 5 / 18 := by
    have h6 := distanceVarianceSq_uniform (K := 6) (by omega)
    norm_num at h6
    exact h6
  have hlt : distanceVariance π₂ < distanceVariance π₁ := by
    rw [distanceVariance_def, distanceVariance_def, hsq₁, hsq₂]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hstrict : StrictMajorizedBy π₂ π₁ := by
    rw [strictMajorizedBy_iff]
    exact ⟨hmaj, hnot_maj⟩
  exact ⟨hπ₁_prob, hπ₂_prob, hstrict, hsq₁, hsq₂, hlt⟩

end BinaryAndUniform

/-! ### 2. Valid $p = 1$ spread measures via strict Schur-concavity -/

section ValidP1Metrics

private lemma robinHood_eq_swap_of_eq_sub {K : ℕ} (u : Fin K → ℝ) {i j : Fin K} (hij : i ≠ j) :
    TauCeti.robinHood u j i (u j - u i) = u ∘ Equiv.swap i j := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    rw [TauCeti.robinHood_apply_left u hij.symm, Function.comp_apply, Equiv.swap_apply_right]
    ring
  · by_cases hki : k = i
    · subst hki
      rw [TauCeti.robinHood_apply_right u hij.symm, Function.comp_apply, Equiv.swap_apply_left]
      ring
    · rw [TauCeti.robinHood_apply_of_ne u hkj hki, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hki hkj]

private lemma sum_comp_robinHood_step {K : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ I f) {u v : Fin K → ℝ}
    (hu : ∀ k, u k ∈ I) (hstep : TauCeti.IsMonotoneRobinHoodStep u v) :
    ∑ k, f (u k) ≤ ∑ k, f (v k) ∧
      (TauCeti.incSort v ≠ TauCeti.incSort u → ∑ k, f (u k) < ∑ k, f (v k)) := by
  obtain ⟨_, _, i, j, δ, hij, hδ0, hδle, rfl⟩ :=
    TauCeti.isMonotoneRobinHoodStep_iff.mp hstep
  have hij_ne : i ≠ j := hij.ne
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · have hzero : TauCeti.robinHood u j i 0 = u := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [TauCeti.robinHood_apply_left u hij_ne.symm]
      · by_cases hki : k = i
        · subst hki; simp [TauCeti.robinHood_apply_right u hij_ne.symm]
        · rw [TauCeti.robinHood_apply_of_ne u hkj hki]
    rw [hzero]
    exact ⟨le_rfl, fun hne ↦ False.elim (hne rfl)⟩
  rcases eq_or_lt_of_le hδle with hδ_eq | hδ_lt
  · rw [hδ_eq, robinHood_eq_swap_of_eq_sub u hij_ne]
    refine ⟨(Equiv.sum_comp (Equiv.swap i j) (fun k ↦ f (u k))).ge, fun hne ↦ ?_⟩
    exact False.elim (hne (TauCeti.incSort_comp_perm u (Equiv.swap i j)))
  · have hab : u i < u j := by linarith
    let t : ℝ := δ / (u j - u i)
    have hden : 0 < u j - u i := sub_pos.mpr hab
    have ht0 : 0 < t := div_pos hδ_pos hden
    have ht1 : t < 1 := (div_lt_one hden).mpr hδ_lt
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hsum_t : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hsum_t' : t + (1 - t) = 1 := add_sub_cancel t 1
    have hvi : TauCeti.robinHood u j i δ i = (1 - t) * u i + t * u j := by
      rw [TauCeti.robinHood_apply_right u hij_ne.symm]
      dsimp [t]
      field_simp
      ring
    have hvj : TauCeti.robinHood u j i δ j = t * u i + (1 - t) * u j := by
      rw [TauCeti.robinHood_apply_left u hij_ne.symm]
      dsimp [t]
      field_simp
      ring
    have h1 := hf.2 (hu i) (hu j) hab.ne h1t ht0 hsum_t
    have h2 := hf.2 (hu i) (hu j) hab.ne ht0 h1t hsum_t'
    simp only [smul_eq_mul] at h1 h2
    rw [← hvi] at h1
    rw [← hvj] at h2
    have hpair : f (u i) + f (u j) <
        f (TauCeti.robinHood u j i δ i) + f (TauCeti.robinHood u j i δ j) := by
      linarith
    have hsplit_u : ∑ k, f (u k) =
        f (u i) + f (u j) + ∑ k ∈ (univ.erase i).erase j, f (u k) := by
      rw [← Finset.add_sum_erase univ (fun k ↦ f (u k)) (mem_univ i),
        ← Finset.add_sum_erase (univ.erase i) (fun k ↦ f (u k))
          (mem_erase.mpr ⟨hij_ne.symm, mem_univ j⟩)]
      ring
    have hsplit_v : ∑ k, f (TauCeti.robinHood u j i δ k) =
        f (TauCeti.robinHood u j i δ i) + f (TauCeti.robinHood u j i δ j) +
          ∑ k ∈ (univ.erase i).erase j, f (TauCeti.robinHood u j i δ k) := by
      rw [← Finset.add_sum_erase univ (fun k ↦ f (TauCeti.robinHood u j i δ k)) (mem_univ i),
        ← Finset.add_sum_erase (univ.erase i) (fun k ↦ f (TauCeti.robinHood u j i δ k))
          (mem_erase.mpr ⟨hij_ne.symm, mem_univ j⟩)]
      ring
    have hrest : ∑ k ∈ (univ.erase i).erase j, f (TauCeti.robinHood u j i δ k) =
        ∑ k ∈ (univ.erase i).erase j, f (u k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      rw [TauCeti.robinHood_apply_of_ne u hkj hki]
    have hlt : ∑ k, f (u k) < ∑ k, f (TauCeti.robinHood u j i δ k) := by
      linarith [hsplit_u, hsplit_v, hrest, hpair]
    exact ⟨hlt.le, fun _ ↦ hlt⟩

private lemma strict_sum_comp_of_strictConcaveOn {K : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ I f) {π π' : Fin K → ℝ}
    (hπ : ∀ k, π k ∈ I) (hπ' : ∀ k, π' k ∈ I)
    (hstrict : StrictMajorizedBy π π') :
    ∑ k, f (π' k) < ∑ k, f (π k) := by
  rw [strictMajorizedBy_iff] at hstrict
  obtain ⟨hmaj0, hnotmaj0⟩ := hstrict
  obtain ⟨σ₁, hσ₁⟩ := TauCeti.exists_perm_incSort π
  obtain ⟨σ₂, hσ₂⟩ := TauCeti.exists_perm_incSort π'
  let x := TauCeti.incSort π
  let y := TauCeti.incSort π'
  have hx_mem : ∀ k, x k ∈ I := fun k ↦ by
    change TauCeti.incSort π k ∈ I; rw [hσ₁]; exact hπ (σ₁ k)
  have hy_mem : ∀ k, y k ∈ I := fun k ↦ by
    change TauCeti.incSort π' k ∈ I; rw [hσ₂]; exact hπ' (σ₂ k)
  have hsum_x : ∑ k, f (x k) = ∑ k, f (π k) := by
    change ∑ k, f (TauCeti.incSort π k) = _; rw [hσ₁]; exact Equiv.sum_comp σ₁ (fun k ↦ f (π k))
  have hsum_y : ∑ k, f (y k) = ∑ k, f (π' k) := by
    change ∑ k, f (TauCeti.incSort π' k) = _; rw [hσ₂]; exact Equiv.sum_comp σ₂ (fun k ↦ f (π' k))
  have hmaj_xy : TauCeti.MajorizedBy x y := by
    change TauCeti.MajorizedBy (TauCeti.incSort π) (TauCeti.incSort π')
    rw [hσ₁, hσ₂]
    exact (hmaj0.comp_perm_left σ₁).comp_perm_right σ₂
  have hne_xy : x ≠ y := by
    intro heq
    obtain ⟨σ, hσ⟩ := TauCeti.incSort_eq_iff_exists_perm.mp heq.symm
    exact hnotmaj0 (hσ ▸ (TauCeti.MajorizedBy.refl π).comp_perm_left σ)
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_monotone_robinHood_chain_of_majorizedBy
      (TauCeti.incSort_monotone π) (TauCeti.incSort_monotone π') hmaj_xy
  have hu_mem : ∀ (t : Fin (m + 1)) (k : Fin K), u t k ∈ I := by
    intro t
    refine Fin.induction ?_ (fun t ih k ↦ ?_) t
    · rw [hu0]; exact hy_mem
    · exact ((hustep t).majorizedBy).mem_of_convex hf.1 ih k
  have hex_strict : ∃ t : Fin m, TauCeti.incSort (u t.succ) ≠ TauCeti.incSort (u t.castSucc) := by
    by_contra hall
    push Not at hall
    have hconst : ∀ t : Fin (m + 1), TauCeti.incSort (u t) = y := by
      refine Fin.induction ?_ (fun t ih ↦ ?_)
      · rw [hu0]; exact TauCeti.incSort_eq_self_of_monotone (TauCeti.incSort_monotone π')
      · rw [hall t, ih]
    have hlast := hconst (Fin.last m)
    rw [hulast, TauCeti.incSort_eq_self_of_monotone (TauCeti.incSort_monotone π)] at hlast
    exact hne_xy hlast
  obtain ⟨t₀, ht₀⟩ := hex_strict
  have hchain : ∀ (r : ℕ) (hr : r ≤ m),
      ∑ k, f (u 0 k) ≤ ∑ k, f (u ⟨r, Nat.lt_succ_of_le hr⟩ k) ∧
      ((t₀ : ℕ) < r → ∑ k, f (u 0 k) < ∑ k, f (u ⟨r, Nat.lt_succ_of_le hr⟩ k)) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨le_rfl, fun h ↦ by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨hle_prev, hlt_prev⟩ := ih (Nat.le_of_succ_le hr)
      let t : Fin m := ⟨r, Nat.lt_of_succ_le hr⟩
      have hcast_eq : t.castSucc = ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ := rfl
      have hsucc_eq : t.succ = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := rfl
      obtain ⟨hle_step, hlt_step⟩ := sum_comp_robinHood_step hf (hu_mem t.castSucc) (hustep t)
      rw [hcast_eq, hsucc_eq] at hle_step hlt_step
      refine ⟨hle_prev.trans hle_step, fun hlt_r ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt_r with hlt' | heq'
      · exact (hlt_prev hlt').trans_le hle_step
      · have ht_eq : t = t₀ := Fin.ext heq'.symm
        have ht_step : TauCeti.incSort (u ⟨r + 1, Nat.lt_succ_of_le hr⟩) ≠
            TauCeti.incSort (u ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩) := by
          rw [← hsucc_eq, ← hcast_eq, ht_eq]
          exact ht₀
        exact hle_prev.trans_lt (hlt_step ht_step)
  obtain ⟨_, hlt_end⟩ := hchain m le_rfl
  have hlast_idx : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  have hlt_m := hlt_end t₀.isLt
  rw [hu0, hlast_idx, hulast, hsum_y, hsum_x] at hlt_m
  exact hlt_m

private lemma strictConcaveOn_sin_mul_one_sub :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ Real.sin x * (1 - x)) := by
  let f : ℝ → ℝ := fun x ↦ Real.sin x * (1 - x)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by fun_prop
  have hderiv1 : deriv f = fun x ↦ Real.cos x * (1 - x) - Real.sin x := by
    ext x
    have h1 : HasDerivAt (fun t ↦ Real.sin t * (1 - t))
        (Real.cos x * (1 - x) + Real.sin x * (-1)) x :=
      (Real.hasDerivAt_sin x).mul ((hasDerivAt_id x).const_sub 1)
    simpa [f, sub_eq_add_neg] using h1.deriv
  have hderiv2 : ∀ x, deriv^[2] f x = -(1 - x) * Real.sin x - 2 * Real.cos x := by
    intro x
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
      Function.comp_apply, hderiv1]
    have h2 : HasDerivAt (fun t ↦ Real.cos t * (1 - t) - Real.sin t)
        ((-Real.sin x) * (1 - x) + Real.cos x * (-1) - Real.cos x) x :=
      ((Real.hasDerivAt_cos x).mul ((hasDerivAt_id x).const_sub 1)).sub (Real.hasDerivAt_sin x)
    convert h2.deriv using 1
    ring
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) hf_cont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [hderiv2]
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hx_pos : 0 < x := hx.1
  have hx_lt1 : x < 1 := hx.2
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith)
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hterm1 : 0 ≤ (1 - x) * Real.sin x := by nlinarith
  linarith

private lemma strictConcaveOn_exp_mul_one_sub :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ Real.exp x * (1 - x)) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp x * (1 - x)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by fun_prop
  have hderiv1 : deriv f = fun x ↦ -x * Real.exp x := by
    ext x
    have h1 : HasDerivAt (fun t ↦ Real.exp t * (1 - t))
        (Real.exp x * (1 - x) + Real.exp x * (-1)) x :=
      (Real.hasDerivAt_exp x).mul ((hasDerivAt_id x).const_sub 1)
    convert h1.deriv using 1
    ring
  have hderiv2 : ∀ x, deriv^[2] f x = -(1 + x) * Real.exp x := by
    intro x
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
      Function.comp_apply, hderiv1]
    have h2 : HasDerivAt (fun t ↦ -t * Real.exp t) ((-1) * Real.exp x + (-x) * Real.exp x) x :=
      ((hasDerivAt_id x).neg).mul (Real.hasDerivAt_exp x)
    convert h2.deriv using 1
    ring
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) hf_cont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [hderiv2]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  nlinarith

/-- For every $K \in \mathbb{N}$, the trigonometric $p = 1$ spread measure
$\Delta_{\sin}(\pi) = \sum_{k=1}^K \sin(\pi_k)(1 - \pi_k)$ satisfies Axioms (A1)–(A3) and is
therefore a valid spread measure. -/
theorem sinSpread_isValidSpreadMeasure {K : ℕ} :
    IsValidSpreadMeasure (sinSpread (K := K)) := by
  rw [isValidSpreadMeasure_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesAxiomA1_def]
    intro π hπ
    rw [sinSpread_def]
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    have hterm_nonneg : ∀ k ∈ (univ : Finset (Fin K)), 0 ≤ Real.sin (π k) * (1 - π k) := by
      intro k _
      have hk := hπ.mem_Icc k
      have hsin : 0 ≤ Real.sin (π k) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hk.1 (by linarith [hk.2])
      exact mul_nonneg hsin (sub_nonneg.mpr hk.2)
    refine ⟨Finset.sum_nonneg hterm_nonneg, ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg]
    constructor
    · intro hall
      by_contra hno1
      push Not at hno1
      have hzero : ∀ k : Fin K, π k = 0 := by
        intro k
        have hk := hπ.mem_Icc k
        have hmul0 := hall k (mem_univ k)
        rcases mul_eq_zero.mp hmul0 with hsin0 | hsub0
        · by_contra hne0
          have hpos : 0 < π k := lt_of_le_of_ne hk.1 (Ne.symm hne0)
          have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hk.2])
          linarith
        · exact False.elim (hno1 k (by linarith))
      have hsum := hπ.sum_eq_one
      simp [hzero] at hsum
    · rintro ⟨k₀, hk₀⟩ k _
      by_cases hkk₀ : k = k₀
      · subst hkk₀; simp [hk₀]
      · have hk_zero : π k = 0 := by
          have hle : π k + π k₀ ≤ ∑ i : Fin K, π i := by
            have hsub : ({k, k₀} : Finset (Fin K)) ⊆ univ := subset_univ _
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ hπ.nonneg i)
            rwa [Finset.sum_pair hkk₀] at hsum_le
          linarith [hπ.nonneg k, hπ.sum_eq_one]
        simp [hk_zero]
  · rw [satisfiesAxiomA2_def]
    have heq : (sinSpread (K := K)) =
        fun π : Fin K → ℝ ↦ ∑ k : Fin K, Real.sin (π k) * (1 - π k) := by
      ext π; exact sinSpread_def π
    rw [heq]
    have hsmooth : ContDiff ℝ 1 (fun π : Fin K → ℝ ↦ ∑ k : Fin K, Real.sin (π k) * (1 - π k)) := by
      refine ContDiff.sum fun k _ ↦ ?_
      have hk : ContDiff ℝ 1 (fun π : Fin K → ℝ ↦ π k) := contDiff_pi.mp contDiff_id k
      exact (Real.contDiff_sin.of_le le_top).comp hk |>.mul (contDiff_const.sub hk)
    exact hsmooth.contDiffOn
  · rw [satisfiesAxiomA3_def]
    intro π π' hπ hπ' hstrict
    rw [sinSpread_def, sinSpread_def]
    exact strict_sum_comp_of_strictConcaveOn strictConcaveOn_sin_mul_one_sub
      (fun k ↦ hπ.mem_Icc k) (fun k ↦ hπ'.mem_Icc k) hstrict

/-- For every $K \in \mathbb{N}$, the unshifted exponential $p = 1$ functional
$\Delta_{\exp}(\pi) = \sum_{k=1}^K \exp(\pi_k)(1 - \pi_k)$ satisfies Axioms (A2) and (A3). -/
theorem expSpread_satisfiesAxiomA2_and_A3 {K : ℕ} :
    SatisfiesAxiomA2 (expSpread (K := K)) ∧ SatisfiesAxiomA3 (expSpread (K := K)) := by
  refine ⟨?_, ?_⟩
  · rw [satisfiesAxiomA2_def]
    have heq : (expSpread (K := K)) =
        fun π : Fin K → ℝ ↦ ∑ k : Fin K, Real.exp (π k) * (1 - π k) := by
      ext π; exact expSpread_def π
    rw [heq]
    have hsmooth : ContDiff ℝ 1 (fun π : Fin K → ℝ ↦ ∑ k : Fin K, Real.exp (π k) * (1 - π k)) := by
      refine ContDiff.sum fun k _ ↦ ?_
      have hk : ContDiff ℝ 1 (fun π : Fin K → ℝ ↦ π k) := contDiff_pi.mp contDiff_id k
      exact (Real.contDiff_exp.of_le le_top).comp hk |>.mul (contDiff_const.sub hk)
    exact hsmooth.contDiffOn
  · rw [satisfiesAxiomA3_def]
    intro π π' hπ hπ' hstrict
    rw [expSpread_def, expSpread_def]
    exact strict_sum_comp_of_strictConcaveOn strictConcaveOn_exp_mul_one_sub
      (fun k ↦ hπ.mem_Icc k) (fun k ↦ hπ'.mem_Icc k) hstrict

/-- For every $K \in \mathbb{N}$, the zero-vertex-normalized exponential $p = 1$ spread measure
$\widetilde{\Delta}_{\exp}(\pi) = \sum_{k=1}^K (\exp(\pi_k) - 1)(1 - \pi_k)$ satisfies
Axioms (A1)–(A3) and is therefore a valid spread measure. -/
theorem shiftedExpSpread_isValidSpreadMeasure {K : ℕ} :
    IsValidSpreadMeasure (shiftedExpSpread (K := K)) := by
  rw [isValidSpreadMeasure_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesAxiomA1_def]
    intro π hπ
    rw [shiftedExpSpread_def]
    have hterm_nonneg : ∀ k ∈ (univ : Finset (Fin K)), 0 ≤ (Real.exp (π k) - 1) * (1 - π k) := by
      intro k _
      have hk := hπ.mem_Icc k
      have hexp : 0 ≤ Real.exp (π k) - 1 := sub_nonneg.mpr (Real.one_le_exp hk.1)
      exact mul_nonneg hexp (sub_nonneg.mpr hk.2)
    refine ⟨Finset.sum_nonneg hterm_nonneg, ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg]
    constructor
    · intro hall
      by_contra hno1
      push Not at hno1
      have hzero : ∀ k : Fin K, π k = 0 := by
        intro k
        have hmul0 := hall k (mem_univ k)
        rcases mul_eq_zero.mp hmul0 with hexp0 | hsub0
        · rw [sub_eq_zero, Real.exp_eq_one_iff] at hexp0
          exact hexp0
        · exact False.elim (hno1 k (by linarith))
      have hsum := hπ.sum_eq_one
      simp [hzero] at hsum
    · rintro ⟨k₀, hk₀⟩ k _
      by_cases hkk₀ : k = k₀
      · subst hkk₀; simp [hk₀]
      · have hk_zero : π k = 0 := by
          have hle : π k + π k₀ ≤ ∑ i : Fin K, π i := by
            have hsub : ({k, k₀} : Finset (Fin K)) ⊆ univ := subset_univ _
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ hπ.nonneg i)
            rwa [Finset.sum_pair hkk₀] at hsum_le
          linarith [hπ.nonneg k, hπ.sum_eq_one]
        simp [hk_zero]
  · rw [satisfiesAxiomA2_def]
    have heq : (shiftedExpSpread (K := K)) =
        fun π : Fin K → ℝ ↦ ∑ k : Fin K, (Real.exp (π k) - 1) * (1 - π k) := by
      ext π; exact shiftedExpSpread_def π
    rw [heq]
    have hsmooth : ContDiff ℝ 1
        (fun π : Fin K → ℝ ↦ ∑ k : Fin K, (Real.exp (π k) - 1) * (1 - π k)) := by
      refine ContDiff.sum fun k _ ↦ ?_
      have hk : ContDiff ℝ 1 (fun π : Fin K → ℝ ↦ π k) := contDiff_pi.mp contDiff_id k
      exact (((Real.contDiff_exp.of_le le_top).comp hk).sub contDiff_const).mul
        (contDiff_const.sub hk)
    exact hsmooth.contDiffOn
  · rw [satisfiesAxiomA3_def]
    intro π π' hπ hπ' hstrict
    have hrel : ∀ p : Fin K → ℝ, ProbabilityTheory.IsProbDist p →
        shiftedExpSpread p = expSpread p - ((K : ℝ) - 1) := by
      intro p hp
      rw [shiftedExpSpread_def, expSpread_def]
      have hsub : ∑ k : Fin K, (Real.exp (p k) - 1) * (1 - p k) =
          (∑ k : Fin K, Real.exp (p k) * (1 - p k)) - ∑ k : Fin K, (1 - p k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsum1 : ∑ k : Fin K, (1 - p k) = (K : ℝ) - 1 := by
        rw [Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          hp.sum_eq_one]
      rw [hsub, hsum1]
    have hA3 := (expSpread_satisfiesAxiomA2_and_A3 (K := K)).2
    rw [satisfiesAxiomA3_def] at hA3
    rw [hrel π hπ, hrel π' hπ']
    linarith [hA3 π π' hπ hπ' hstrict]

end ValidP1Metrics

/-! ### 3. Section 4 Lin (1998) dissimilarity and `README.md#formalization-notes` counterexamples -/

section LinAndErrata

/-- Lin's (1998) information-theoretic categorical measure is symmetric in its category
arguments: $d_{\mathrm{Lin}}(\pi; k, k') = d_{\mathrm{Lin}}(\pi; k', k)$. -/
theorem linSimilarity_symm {K : ℕ} (π : Fin K → ℝ) (k k' : Fin K) :
    linSimilarity π k k' = linSimilarity π k' k := by
  simp [linSimilarity_def, add_comm]

/-- When $0 < \pi_k$, $0 < \pi_{k'}$, and $\pi_k + \pi_{k'} < 1$, Lin's (1998) categorical
dissimilarity $d_{\mathrm{Lin}}(\pi; k, k')$ is strictly positive. -/
theorem linSimilarity_pos {K : ℕ} {π : Fin K → ℝ} {k k' : Fin K}
    (hk : 0 < π k) (hk' : 0 < π k') (hsum : π k + π k' < 1) :
    0 < linSimilarity π k k' := by
  rw [linSimilarity_def]
  have hlog_k : Real.log (π k) < Real.log (π k + π k') :=
    Real.log_lt_log hk (by linarith)
  have hlog_k' : Real.log (π k') < Real.log (π k + π k') :=
    Real.log_lt_log hk' (by linarith)
  have hlog_sum : Real.log (π k + π k') < 0 :=
    Real.log_neg (by linarith) hsum
  exact div_pos_of_neg_of_neg (by linarith) (by linarith)

/-- When $0 < \pi_k$, $0 < \pi_{k'}$, $\pi_k + \pi_{k'} < 1$, and
$(\pi_k + \pi_{k'})^4 \le \pi_k \pi_{k'}$ (in particular for equal probabilities
$\pi_k = \pi_{k'} \le 1/4$), Lin's (1998) categorical dissimilarity satisfies
$d_{\mathrm{Lin}}(\pi; k, k') \le 1$. -/
theorem linSimilarity_le_one {K : ℕ} {π : Fin K → ℝ} {k k' : Fin K}
    (hk : 0 < π k) (hk' : 0 < π k') (hsum : π k + π k' < 1)
    (hbal : (π k + π k') ^ 4 ≤ π k * π k') :
    linSimilarity π k k' ≤ 1 := by
  rw [linSimilarity_def]
  have hden : 2 * Real.log (π k + π k') < 0 := by
    have := Real.log_neg (by linarith : 0 < π k + π k') hsum
    linarith
  rw [div_le_one_of_neg hden]
  have hlog_le : Real.log ((π k + π k') ^ 4) ≤ Real.log (π k * π k') :=
    Real.log_le_log (by positivity) hbal
  rw [Real.log_pow, Real.log_mul hk.ne' hk'.ne'] at hlog_le
  push_cast at hlog_le
  linarith

/-- On the uniform probability distribution $\pi_k = 1/K$ over $K \ge 3$ categories, Lin's (1998)
categorical dissimilarity between any pair of categories $(k, k')$ equals
$\frac{\log 2}{\log K - \log 2}$. -/
theorem linSimilarity_uniform_eq {K : ℕ} (hK : 3 ≤ K) (k k' : Fin K) :
    linSimilarity (fun _ : Fin K ↦ (1 : ℝ) / K) k k' =
      Real.log 2 / (Real.log K - Real.log 2) := by
  rw [linSimilarity_def]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hadd : (1 : ℝ) / K + (1 : ℝ) / K = 2 / K := by ring
  have hlt : Real.log 2 < Real.log (K : ℝ) :=
    Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < K))
  have hden1 : Real.log 2 - Real.log (K : ℝ) ≠ 0 := by linarith
  have hden2 : Real.log (K : ℝ) - Real.log 2 ≠ 0 := by linarith
  rw [hadd, one_div, Real.log_inv, Real.log_div (by norm_num) hKne]
  field_simp
  ring

/-- For $K \ge 4$, the uniform distribution $\pi_k = 1/K$ is a genuine probability distribution on
`Fin K` satisfying all hypotheses of `linSimilarity_pos` and `linSimilarity_le_one`, yielding
$0 < d_{\mathrm{Lin}}(\pi; k, k') \le 1$ for every $k, k' \in \mathrm{Fin}\,K$. -/
theorem linSimilarity_uniform_bounds {K : ℕ} (hK : 4 ≤ K) (k k' : Fin K) :
    let π : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    ProbabilityTheory.IsProbDist π ∧
    0 < linSimilarity π k k' ∧
    linSimilarity π k k' ≤ 1 := by
  intro π
  have hKr : (4 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hprob : ProbabilityTheory.IsProbDist π := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [π, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hKpos.ne'
  have hk : 0 < π k := by dsimp [π]; positivity
  have hk' : 0 < π k' := by dsimp [π]; positivity
  have hsum : π k + π k' < 1 := by
    dsimp [π]
    rw [← add_div, div_lt_one hKpos]
    linarith
  have hbal : (π k + π k') ^ 4 ≤ π k * π k' := by
    dsimp [π]
    have hK4_pos : (0 : ℝ) < (K : ℝ) ^ 4 := by positivity
    have h16 : (16 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    calc
      ((1 : ℝ) / K + 1 / K) ^ 4 = 16 / (K : ℝ) ^ 4 := by ring
      _ ≤ (K : ℝ) ^ 2 / (K : ℝ) ^ 4 := div_le_div_of_nonneg_right h16 hK4_pos.le
      _ = 1 / K * (1 / K) := by field_simp
  exact ⟨hprob, linSimilarity_pos hk hk' hsum, linSimilarity_le_one hk hk' hsum hbal⟩

/-- For sample size $n = 4$ and the degenerate $K = 1$ distribution $\pi = (1)$, the true
squared distance variance and `unbiasedDistanceVarianceSqEstimator 4 π` both vanish, whereas
`paperPrintedEstimator 4 π` evaluates to $-24$. -/
theorem erratum1_printed_estimator_counterexample :
    let π : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    ProbabilityTheory.IsProbDist π ∧
    distanceVarianceSq π = 0 ∧
    unbiasedDistanceVarianceSqEstimator 4 π = 0 ∧
    paperPrintedEstimator 4 π = -24 := by
  intro π
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ProbabilityTheory.isProbDist_iff]
    exact ⟨fun _ ↦ by norm_num [π], by simp [π]⟩
  · simp [distanceVarianceSq_def, π]; norm_num
  · simp only [unbiasedDistanceVarianceSqEstimator_def, Finset.univ_unique, Fin.default_eq_zero,
      sum_singleton, π, Nat.cast_ofNat]
    norm_num
  · simp only [paperPrintedEstimator_def, Finset.univ_unique, Fin.default_eq_zero,
      sum_singleton, π, Nat.cast_ofNat]
    norm_num

/-- For $K = 2$ and $\pi = (1/2, 1/2)$, the $p = l = 1$ geometric spread $\Delta_g(\pi, w, 1, 1)$
with $w(t) = t$ equals $2 G(\pi) = 1 \neq 1/2$; with $w(t) = 1 + t$ it equals $3$; with
$w(t) = (1 + t)/(2 - 1)$ it equals $3 \neq H_2(\pi)$; and with $w(t) = -\log(1 - t)$ it equals
$2 J(\pi)$. -/
theorem erratum2_geomSpread_special_cases_counterexample :
    let π : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    ProbabilityTheory.IsProbDist π ∧
    geomSpread (fun t ↦ t) 1 1 π = 2 * giniIndex π ∧
    geomSpread (fun t ↦ t) 1 1 π ≠ giniIndex π ∧
    geomSpread (fun t ↦ 1 + t) 1 1 π = 3 ∧
    geomSpread (fun t ↦ (1 + t) / (2 - 1)) 1 1 π = 3 ∧
    geomSpread (fun t ↦ (1 + t) / (2 - 1)) 1 1 π ≠ tsallisEntropyInt 2 π ∧
    geomSpread (fun t ↦ -Real.log (1 - t)) 1 1 π = 2 * finiteExtropy π := by
  intro π
  have hgeom : ∀ w : ℝ → ℝ, geomSpread w 1 1 π = 2 * w (1 / 2) := by
    intro w
    rw [geomSpread_def, Fin.sum_univ_two]
    have h0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [h0, h1, sum_singleton, sum_singleton]
    simp only [π, Real.rpow_one]
    norm_num
    ring
  have hgini : giniIndex π = 1 / 2 := by
    rw [giniIndex_def, Fin.sum_univ_two]
    simp only [π]
    norm_num
  have htsallis : tsallisEntropyInt 2 π = 1 / 2 := by
    rw [tsallisEntropyInt_def, Fin.sum_univ_two]
    simp only [π, Nat.cast_ofNat]
    norm_num
  have hextropy : finiteExtropy π = -Real.log (1 / 2) := by
    rw [finiteExtropy_def, Fin.sum_univ_two]
    simp only [π]
    norm_num
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by norm_num [π], ?_⟩
    simp [π]
  · rw [hgeom, hgini]
  · rw [hgeom, hgini]; norm_num
  · rw [hgeom]; norm_num
  · rw [hgeom]; norm_num
  · rw [hgeom, htsallis]; norm_num
  · rw [hgeom, hextropy]; norm_num

/-- The vector $(1/2, 1/2, 1/4)$ sums to $5/4 \neq 1$, so it is not a probability distribution
and does not majorize $(1/3, 1/3, 1/3)$ in the sense of `TauCeti.MajorizedBy`. -/
theorem erratum3_example1_rhs_not_probDist :
    ¬ProbabilityTheory.IsProbDist ![(1 / 2 : ℝ), 1 / 2, 1 / 4] ∧
    ¬TauCeti.MajorizedBy ![(1 / 3 : ℝ), 1 / 3, 1 / 3] ![(1 / 2 : ℝ), 1 / 2, 1 / 4] := by
  refine ⟨fun hprob ↦ ?_, fun hmaj ↦ ?_⟩
  · have hsum := hprob.sum_eq_one
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hsum
    norm_num at hsum
  · have hsum := hmaj.sum_eq
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hsum
    norm_num at hsum

/-- For $K \ge 2$ and a vertex distribution $\pi = \mathbf{e}_0$ with $\pi_0 = 1$, the unshifted
exponential functional evaluates to $\Delta_{\exp}(\mathbf{e}_0) = K - 1 \neq 0$ (violating
Axiom (A1)), whereas the shifted variant satisfies
$\widetilde{\Delta}_{\exp}(\mathbf{e}_0) = 0$. -/
theorem erratum4_expSpread_vertex_nonzero {K : ℕ} (hK : 2 ≤ K) :
    let π : Fin K → ℝ := Pi.single (⟨0, by omega⟩ : Fin K) (1 : ℝ)
    ProbabilityTheory.IsProbDist π ∧
    expSpread π = (K : ℝ) - 1 ∧
    expSpread π ≠ 0 ∧
    shiftedExpSpread π = 0 := by
  intro π
  let i0 : Fin K := ⟨0, by omega⟩
  have hexp : expSpread π = (K : ℝ) - 1 := by
    rw [expSpread_def, ← Finset.add_sum_erase univ (fun k ↦ Real.exp (π k) * (1 - π k))
      (Finset.mem_univ i0)]
    have hrest : ∑ k ∈ univ.erase i0, Real.exp (π k) * (1 - π k) = (K : ℝ) - 1 := by
      have hcongr : ∑ k ∈ univ.erase i0, Real.exp (π k) * (1 - π k) =
          ∑ _k ∈ univ.erase i0, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [π, i0, Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1]
      rw [hcongr, sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    simp only [π, i0, Pi.single_eq_same, sub_self, mul_zero, zero_add, hrest]
  have hshifted : shiftedExpSpread π = 0 := by
    rw [shiftedExpSpread_def, ← Finset.add_sum_erase univ
      (fun k ↦ (Real.exp (π k) - 1) * (1 - π k)) (Finset.mem_univ i0)]
    have hrest : ∑ k ∈ univ.erase i0, (Real.exp (π k) - 1) * (1 - π k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [π, i0, Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1]
    simp only [π, i0, Pi.single_eq_same, sub_self, mul_zero, zero_add, hrest]
  refine ⟨ProbabilityTheory.isProbDist_pi_single i0, hexp, ?_, hshifted⟩
  rw [hexp]
  have : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  linarith

end LinAndErrata

end Papers.arxiv_2405_06813
