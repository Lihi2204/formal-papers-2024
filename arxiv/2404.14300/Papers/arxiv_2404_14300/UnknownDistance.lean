module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Dmitry Ivanov, Evangelos
   Kranakis, Danny Krizanc, Oscar Morales-Ponce, "Linear Search for an Escaping Target with
   Unknown Speed", arXiv:2404.14300, https://arxiv.org/abs/2404.14300. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14300.Defs
public import Papers.arxiv_2404_14300.LowerBound
public import Papers.arxiv_2404_14300.UpperBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unknown Speed and Unknown Starting Distance (Section 3)

This module formalizes Section 3 of
J. Coleman, D. Ivanov, E. Kranakis, D. Krizanc, and O. Morales-Ponce,
*Linear Search for an Escaping Target with Unknown Speed* (`arXiv:2404.14300`).

## Main definitions

- `alg2Strategy`: Algorithm 2 (`alg:no_knowledge`, `main.tex:852-857`), executing Algorithm 1
  assuming initial distance `d = 1`.

## Main results

- `catchTime_le_mul_one` and `competitiveRatio_le_mul_one`: Lemma 11 (`lem:d1_worstcase`),
  `T^σ_A(u, d) ≤ T^σ_A(u * d, 1)` and `CR_A(u, d) ≤ CR_A(u * d, 1)` for all strategies `A`,
  `u ≥ 1`, and `d ≥ 1`.
- `alg2Strategy_isSuccessful`: Algorithm 2 catches every target with `u ≥ 1` and `d ≥ 1`.
- `alg2_competitiveRatio_le_early`, `alg2_competitiveRatio_le_late`, and
  `theorem_noknow_upbound`: Theorem 3 (`thm:noknow_upbound_cr2param`), proving
  `CR_{A_2}(u, d) ≤ 1 + 8 / d` for `u * d ≤ 4` and
  `CR_{A_2}(u, d) ≤ 1 + (1 / d) * (56.18 * (u * d)^{4 - (log_2 log_2 (u * d))^{-2}} - 1)`
  for `u * d > 4`.
- `not_isBigO_competitiveRatio_unknown_dist`: the unknown-distance lower bound corollary
  (`main.tex:224, 883`).
- `intended_domain_nonvacuity`: concrete non-degenerate joint-hypothesis inhabitation witness.
-/

public section

namespace Papers.arxiv_2404_14300

open Filter
open scoped NNReal

/-! ### Lemma 11 (`lem:d1_worstcase`) -/

/-- If strategy `A` catches `(σ, u * d, 1)` (with `u ≥ 1`, `d ≥ 1`), then it also catches
`(σ, u, d)` at or before the same time (`main.tex:838-844`). -/
theorem Strategy.Catches.of_mul_one {A : Strategy} {σ : Fin 2} {u d : ℝ}
    (hu : 1 ≤ u) (hd : 1 ≤ d) (h : A.Catches σ (u * d) 1) :
    A.Catches σ u d := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hud_ge : 1 ≤ u * d := by nlinarith
  let t : ℝ≥0 := ⟨catchTime A σ (u * d) 1, catchTime_nonneg h⟩
  have ht_ge : u * d ≤ (t : ℝ) := by
    have hopt := optTime_le_catchTime hud_ge h
    rw [optTime_eq, mul_one] at hopt
    exact hopt
  have ht_pos : (-1 : ℝ) ^ (σ : ℕ) * A t = 1 + (1 - 1 / (u * d)) * (t : ℝ) := by
    have hEq := catchTime_eq_targetPos h
    change A t = targetPos σ (u * d) 1 (t : ℝ) at hEq
    rw [hEq, sign_mul_targetPos]
  have hdom : d + (1 - 1 / u) * (t : ℝ) ≤ 1 + (1 - 1 / (u * d)) * (t : ℝ) := by
    have hdiff : (1 + (1 - 1 / (u * d)) * (t : ℝ)) - (d + (1 - 1 / u) * (t : ℝ)) =
        (d - 1) * ((t : ℝ) - u * d) / (u * d) := by
      field_simp [ne_of_gt hu_pos, ne_of_gt hd_pos]
      ring
    have hnn : 0 ≤ (d - 1) * ((t : ℝ) - u * d) / (u * d) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have hge : d + (1 - 1 / u) * (t : ℝ) ≤ (-1 : ℝ) ^ (σ : ℕ) * A t := by
    rw [ht_pos]
    exact hdom
  obtain ⟨s, _, hsEq⟩ := exists_catch_le_of_ge (le_of_lt hd_pos) hge
  exact Strategy.catches_iff.mpr ⟨s, hsEq⟩

/-- **Lemma 11, Part 1** (`lem:d1_worstcase`, `main.tex:834-849`):
for any strategy `A` catching `(σ, u * d, 1)` with `u ≥ 1` and `d ≥ 1`,
`T^σ_A(u, d) ≤ T^σ_A(u * d, 1)`. -/
theorem catchTime_le_mul_one {A : Strategy} {σ : Fin 2} {u d : ℝ}
    (hu : 1 ≤ u) (hd : 1 ≤ d) (h : A.Catches σ (u * d) 1) :
    catchTime A σ u d ≤ catchTime A σ (u * d) 1 := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hud_ge : 1 ≤ u * d := by nlinarith
  let t : ℝ≥0 := ⟨catchTime A σ (u * d) 1, catchTime_nonneg h⟩
  have ht_ge : u * d ≤ (t : ℝ) := by
    have hopt := optTime_le_catchTime hud_ge h
    rw [optTime_eq, mul_one] at hopt
    exact hopt
  have ht_pos : (-1 : ℝ) ^ (σ : ℕ) * A t = 1 + (1 - 1 / (u * d)) * (t : ℝ) := by
    have hEq := catchTime_eq_targetPos h
    change A t = targetPos σ (u * d) 1 (t : ℝ) at hEq
    rw [hEq, sign_mul_targetPos]
  have hdom : d + (1 - 1 / u) * (t : ℝ) ≤ 1 + (1 - 1 / (u * d)) * (t : ℝ) := by
    have hdiff : (1 + (1 - 1 / (u * d)) * (t : ℝ)) - (d + (1 - 1 / u) * (t : ℝ)) =
        (d - 1) * ((t : ℝ) - u * d) / (u * d) := by
      field_simp [ne_of_gt hu_pos, ne_of_gt hd_pos]
      ring
    have hnn : 0 ≤ (d - 1) * ((t : ℝ) - u * d) / (u * d) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have hge : d + (1 - 1 / u) * (t : ℝ) ≤ (-1 : ℝ) ^ (σ : ℕ) * A t := by
    rw [ht_pos]
    exact hdom
  obtain ⟨s, hs_le, hsEq⟩ := exists_catch_le_of_ge (le_of_lt hd_pos) hge
  exact le_trans (catchTime_le hsEq) hs_le

/-- **Lemma 11, Part 2** (`lem:d1_worstcase`, `main.tex:834-849`):
for any strategy `A` catching `(u * d, 1)` on both sides with `u ≥ 1` and `d ≥ 1`,
`CR_A(u, d) ≤ CR_A(u * d, 1)`. -/
theorem competitiveRatio_le_mul_one {A : Strategy} {u d : ℝ}
    (hu : 1 ≤ u) (hd : 1 ≤ d) (h0 : A.Catches 0 (u * d) 1) (h1 : A.Catches 1 (u * d) 1) :
    competitiveRatio A u d ≤ competitiveRatio A (u * d) 1 := by
  have hud_pos : 0 < u * d :=
    mul_pos (lt_of_lt_of_le zero_lt_one hu) (lt_of_lt_of_le zero_lt_one hd)
  refine competitiveRatio_le_competitiveRatio_of_sides fun σ ↦ ?_
  rw [competitiveRatioSide_eq_div, competitiveRatioSide_eq_div, mul_one]
  have hσ : A.Catches σ (u * d) 1 := by fin_cases σ <;> assumption
  exact div_le_div_of_nonneg_right (catchTime_le_mul_one hu hd hσ) (le_of_lt hud_pos)

/-- Successful-strategy form of **Lemma 11** (`lem:d1_worstcase`, `main.tex:834-849`). -/
theorem Strategy.IsSuccessful.le_mul_one {A : Strategy} (hA : A.IsSuccessful)
    {u d : ℝ} (hu : 1 ≤ u) (hd : 1 ≤ d) :
    (∀ σ : Fin 2, catchTime A σ u d ≤ catchTime A σ (u * d) 1) ∧
    competitiveRatio A u d ≤ competitiveRatio A (u * d) 1 := by
  have hud : 1 ≤ u * d := by nlinarith
  exact ⟨fun σ ↦ catchTime_le_mul_one hu hd (hA.catches σ hud le_rfl),
    competitiveRatio_le_mul_one hu hd (hA.catches 0 hud le_rfl) (hA.catches 1 hud le_rfl)⟩

/-! ### Algorithm 2 (`alg:no_knowledge`) and Theorem 3 (`thm:noknow_upbound_cr2param`) -/

/-- **Algorithm 2** (`alg:no_knowledge`, `main.tex:852-857`): execute Algorithm 1 as though the
target's initial distance were `d = 1`. -/
noncomputable def alg2Strategy : Strategy :=
  alg1Strategy 1 zero_lt_one

/-- Algorithm 2 is successful for every target with `u ≥ 1` and `d ≥ 1`. -/
theorem alg2Strategy_isSuccessful : alg2Strategy.IsSuccessful := by
  rw [Strategy.isSuccessful_iff]
  intro σ u d hu hd
  have hud : 1 ≤ u * d := by nlinarith
  exact ((alg1Strategy_isSuccessfulForDist 1 zero_lt_one).catches σ hud).of_mul_one hu hd

/-- Core distance-scaling inequality for any zigzag strategy designed for `d = 1`
(`main.tex:872-878`): `CR_Z(u, d) ≤ 1 + (1 / d) * (CR_Z(u * d, 1) - 1)` for `u ≥ 1, d ≥ 1`. -/
theorem ZigzagStrategy.competitiveRatio_le_one_add_div (Z : ZigzagStrategy) (hZd : Z.d = 1)
    {u d : ℝ} (hu : 1 ≤ u) (hd : 1 ≤ d) :
    competitiveRatio Z.toStrategy u d ≤
      1 + (1 / d) * (competitiveRatio Z.toStrategy (u * d) 1 - 1) := by
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hud : 1 ≤ u * d := by nlinarith
  refine competitiveRatio_le_of_sides fun σ ↦ ?_
  have h2 : Z.toStrategy.Catches σ (u * d) 1 := by
    rw [← hZd]
    exact Z.toStrategy_isSuccessfulForDist.catches σ hud
  have h1 : Z.toStrategy.Catches σ u d := h2.of_mul_one hu hd
  set k₁ := Z.catchRoundAt σ u d
  set k₂ := Z.catchRoundAt σ (u * d) 1
  have hT_le : catchTime Z.toStrategy σ u d ≤ catchTime Z.toStrategy σ (u * d) 1 :=
    catchTime_le_mul_one hu hd h2
  have hT1 : catchTime Z.toStrategy σ u d = u * (d + 2 * Z.cumDist k₁) :=
    Z.catchTime_eq_at hu hd_pos h1
  have hT2 : catchTime Z.toStrategy σ (u * d) 1 = (u * d) * (1 + 2 * Z.cumDist k₂) :=
    Z.catchTime_eq_at hud zero_lt_one h2
  have hex2 : ∃ k, Z.CanCatchOnRound σ (u * d) 1 k :=
    Z.exists_canCatchOnRound_of_catches hud zero_lt_one h2
  have hk2_spec := (Z.canCatchOnRound_iff σ (u * d) 1 k₂).mp (Z.catchRoundAt_spec hex2)
  have hlo1 : 2 * Z.cumDist k₁ ≤ catchTime Z.toStrategy σ u d := by
    rw [hT1]
    nlinarith [Z.cumDist_nonneg k₁]
  have hhi2 : catchTime Z.toStrategy σ (u * d) 1 < 2 * Z.cumDist (k₂ + 1) := by
    rw [hT2, Z.cumDist_succ_eq_add]
    have hspec : (u * d) * (1 + 2 * Z.cumDist k₂) ≤ 2 * Z.cumDist k₂ + Z.roundDist k₂ := hk2_spec.2
    linarith [Z.roundDist_pos k₂]
  have hk1_lt : Z.cumDist k₁ < Z.cumDist (k₂ + 1) := by linarith
  have hk1_le_k2 : k₁ ≤ k₂ := by
    have hlt : k₁ < k₂ + 1 := Z.cumDist_strictMono.lt_iff_lt.mp hk1_lt
    omega
  have hs_le : Z.cumDist k₁ ≤ Z.cumDist k₂ := Z.cumDist_mono hk1_le_k2
  have hcr1 : competitiveRatioSide Z.toStrategy σ u d = 1 + 2 / d * Z.cumDist k₁ :=
    Z.competitiveRatioSide_eq_at hu hd_pos h1
  have hcr2 : competitiveRatioSide Z.toStrategy σ (u * d) 1 = 1 + 2 * Z.cumDist k₂ := by
    have h := Z.competitiveRatioSide_eq_at hud zero_lt_one h2
    simpa using h
  have hside_le : competitiveRatioSide Z.toStrategy σ (u * d) 1 ≤
      competitiveRatio Z.toStrategy (u * d) 1 :=
    competitiveRatioSide_le_competitiveRatio Z.toStrategy σ (u * d) 1
  have hstep1 : competitiveRatioSide Z.toStrategy σ u d ≤
      1 + (1 / d) * (competitiveRatioSide Z.toStrategy σ (u * d) 1 - 1) := by
    rw [hcr1, hcr2]
    have hmul : 2 / d * Z.cumDist k₁ ≤ 2 / d * Z.cumDist k₂ :=
      mul_le_mul_of_nonneg_left hs_le (by positivity)
    have hEq : (1 / d) * ((1 + 2 * Z.cumDist k₂) - 1) = 2 / d * Z.cumDist k₂ := by ring
    linarith
  have hstep2 : 1 + (1 / d) * (competitiveRatioSide Z.toStrategy σ (u * d) 1 - 1) ≤
      1 + (1 / d) * (competitiveRatio Z.toStrategy (u * d) 1 - 1) := by
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hside_le 1)
      (by positivity : (0 : ℝ) ≤ 1 / d)
    linarith
  exact le_trans hstep1 hstep2

/-- **Theorem 3, Part 1** (`thm:noknow_upbound_cr2param`, `main.tex:865`):
when both `d ≥ 1` and `v` are unknown and `u * d ≤ 4`, Algorithm 2 satisfies
`CR_{A_2}(u, d) ≤ 1 + 8 / d`. -/
theorem alg2_competitiveRatio_le_early {u d : ℝ} (hu : 1 ≤ u) (hd : 1 ≤ d) (hud : u * d ≤ 4) :
    competitiveRatio alg2Strategy u d ≤ 1 + 8 / d := by
  have hud1 : 1 ≤ u * d := by nlinarith
  have hscale :=
    (alg1Zigzag 1 zero_lt_one).competitiveRatio_le_one_add_div (alg1Zigzag_d 1 zero_lt_one) hu hd
  have h9 : competitiveRatio (alg1Strategy 1 zero_lt_one) (u * d) 1 = 9 :=
    alg1_competitiveRatio_eq_nine zero_lt_one hud1 hud
  change competitiveRatio (alg1Strategy 1 zero_lt_one) u d ≤ 1 + 8 / d
  rw [alg1Strategy_eq_toStrategy] at h9 ⊢
  rw [h9] at hscale
  have hEq : 1 + 1 / d * (9 - 1) = 1 + 8 / d := by ring
  linarith

/-- **Theorem 3, Part 2** (`thm:noknow_upbound_cr2param`, `main.tex:866`):
when both `d ≥ 1` and `v` are unknown and `u * d > 4`, Algorithm 2 satisfies
`CR_{A_2}(u, d) ≤ 1 + (1 / d) * (56.18 * (u * d)^{4 - (log_2 log_2 (u * d))^{-2}} - 1)`. -/
theorem alg2_competitiveRatio_le_late {u d : ℝ} (hu : 1 ≤ u) (hd : 1 ≤ d) (hud : 4 < u * d) :
    competitiveRatio alg2Strategy u d ≤
      1 + (1 / d) *
        ((56.18 : ℝ) * (u * d) ^ (4 - (Real.logb 2 (Real.logb 2 (u * d))) ^ (-2 : ℤ)) - 1) := by
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hscale :=
    (alg1Zigzag 1 zero_lt_one).competitiveRatio_le_one_add_div (alg1Zigzag_d 1 zero_lt_one) hu hd
  have hub := alg1_competitiveRatio_le zero_lt_one hud
  change competitiveRatio (alg1Strategy 1 zero_lt_one) u d ≤
    1 + (1 / d) *
      ((56.18 : ℝ) * (u * d) ^ (4 - (Real.logb 2 (Real.logb 2 (u * d))) ^ (-2 : ℤ)) - 1)
  rw [alg1Strategy_eq_toStrategy] at hub ⊢
  have hmul : (1 / d) * (competitiveRatio (alg1Zigzag 1 zero_lt_one).toStrategy (u * d) 1 - 1) ≤
      (1 / d) *
        ((56.18 : ℝ) * (u * d) ^ (4 - (Real.logb 2 (Real.logb 2 (u * d))) ^ (-2 : ℤ)) - 1) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hub 1) (by positivity)
  linarith

/-- **Theorem 3** (`thm:noknow_upbound_cr2param`, `main.tex:859-870`): combined unknown-speed
and unknown-distance upper bound for Algorithm 2. -/
theorem theorem_noknow_upbound {u d : ℝ} (hu : 1 ≤ u) (hd : 1 ≤ d) :
    (u * d ≤ 4 → competitiveRatio alg2Strategy u d ≤ 1 + 8 / d) ∧
    (4 < u * d →
      competitiveRatio alg2Strategy u d ≤
        1 + (1 / d) *
          ((56.18 : ℝ) * (u * d) ^ (4 - (Real.logb 2 (Real.logb 2 (u * d))) ^ (-2 : ℤ)) - 1)) :=
  ⟨alg2_competitiveRatio_le_early hu hd, alg2_competitiveRatio_le_late hu hd⟩

/-- **Unknown-Distance Lower Bound Corollary** (`main.tex:224, 883`):
no successful strategy `A` (for unknown starting distance `d ≥ 1` and unknown speed) can
satisfy `CR_A(u, d) ∈ O(u^{4 - ε})` for any `d ≥ 1` and any constant `ε > 0`. -/
theorem not_isBigO_competitiveRatio_unknown_dist {A : Strategy} (hA : A.IsSuccessful)
    {d : ℝ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ¬ (fun u : ℝ ↦ competitiveRatio A u d) =O[atTop] (fun u : ℝ ↦ u ^ (4 - ε)) :=
  not_isBigO_competitiveRatio (lt_of_lt_of_le zero_lt_one hd) (hA.isSuccessfulForDist hd) hε

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

/-- Concrete non-degenerate intended-domain witness confirming that the hypotheses of
Definitions 1–2 and Theorems 1–3 are jointly inhabited (`d = 2`, `u = 5`, `ε = 1/2`,
`alg2Strategy`, and `alg1Zigzag 2`). -/
theorem intended_domain_nonvacuity :
    ∃ (A : Strategy) (Z : ZigzagStrategy) (d u ε : ℝ),
      1 < d ∧ 4 < u ∧ 0 < ε ∧
      A.IsSuccessful ∧
      Z.d = d ∧
      StrictMono Z.evas ∧
      competitiveRatio A u d ≤
        1 + (1 / d) *
          ((56.18 : ℝ) * (u * d) ^ (4 - (Real.logb 2 (Real.logb 2 (u * d))) ^ (-2 : ℤ)) - 1) ∧
      ¬ (fun x : ℝ ↦ competitiveRatio A x d) =O[atTop] (fun x : ℝ ↦ x ^ (4 - ε)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hstrict : StrictMono (alg1Zigzag 2 h2).evas := fun _ _ h ↦ by
    rw [alg1Zigzag_evas, alg1Zigzag_evas]
    exact alg1Evas_strictMono h
  refine ⟨alg2Strategy, alg1Zigzag 2 h2, 2, 5, 1 / 2,
    by norm_num, by norm_num, by norm_num, alg2Strategy_isSuccessful, alg1Zigzag_d 2 h2,
    hstrict,
    alg2_competitiveRatio_le_late (by norm_num) (by norm_num) (by norm_num),
    not_isBigO_competitiveRatio_unknown_dist alg2Strategy_isSuccessful (by norm_num) (by norm_num)⟩

end Papers.arxiv_2404_14300
