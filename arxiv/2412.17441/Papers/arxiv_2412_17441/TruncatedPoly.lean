module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Špale, Petr Stehlík, "Traveling waves
   in Bistable Reaction-Diffusion Cellular Automata", arXiv:2412.17441 (v1),
   https://arxiv.org/abs/2412.17441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17441.MovingWaves

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Truncated Polynomial Bistable Reaction Functions and Traveling Wave Thresholds

This module formalizes the one-parameter family of truncated polynomial bistable reaction
functions on discrete states, establishes monotonicity and exact bistability (`0 < λ`), proves
traveling-wave invariance across extensions above the carrying capacity `K`, and derives sharp
existence and nonexistence thresholds for moving traveling waves together with counterexamples to
unguarded boundary regimes and the four qualitative parameter-space conclusions.

## Main declarations

* `Papers.arxiv_2412_17441.truncatedPolyInt`, `Papers.arxiv_2412_17441.truncatedPolyReaction`: the
  integer-valued truncated polynomial formula on `[0, K]` and its `ℕ`-valued bistable extension.
* `Papers.arxiv_2412_17441.monotone_truncatedPolyReaction`,
  `Papers.arxiv_2412_17441.isBistableReaction_truncatedPolyReaction_iff`: monotonicity for `0 ≤ λ`
  and exact bistability equivalence `IsBistableReaction a K (truncatedPolyReaction a K λ) ↔ 0 < λ`.
* `Papers.arxiv_2412_17441.rdcaMap_truncatedPolyReaction_congr`,
  `Papers.arxiv_2412_17441.isMovingTravelingWave_truncatedPolyReaction_congr`: traveling-wave
  invariance for any reaction agreeing with `(truncatedPolyInt a K λ p).toNat` on `[0, K]`.
* `Papers.arxiv_2412_17441.truncatedPoly_no_moving_of_small_lambda`,
  `Papers.arxiv_2412_17441.counterexample_truncatedPoly_part1_neg_lambda`: repaired small-`λ`
  nonexistence theorem on `0 ≤ λ < λLo` and explicit counterexample (`a = 6`, `K = 8`, `λ = -1/8`,
  `δ = 4`) when negative `λ` is permitted.
* `Papers.arxiv_2412_17441.truncatedPoly_exists_moving_of_large_lambda`,
  `Papers.arxiv_2412_17441.no_movingTravelingWave_of_middle`,
  `Papers.arxiv_2412_17441.truncatedPoly_no_moving_of_odd_middle`,
  `Papers.arxiv_2412_17441.counterexample_truncatedPoly_part2_odd_K`: repaired large-`λ` existence
  theorem away from the middle integers `K / 2` and `(K + 1) / 2`, general nonexistence at middle
  thresholds, and explicit odd-`K` counterexample (`K = 5`, `a = 2`).
* `Papers.arxiv_2412_17441.no_movingTravelingWave_of_delta_le_two`,
  `Papers.arxiv_2412_17441.truncatedPoly_no_moving_of_delta_le_two`,
  `Papers.arxiv_2412_17441.truncatedPoly_uniform_large_lambda_exists_moving`,
  `Papers.arxiv_2412_17441.truncatedPoly_intermediate_lambda_gap`,
  `Papers.arxiv_2412_17441.truncatedPoly_uniform_small_lambda_no_moving`: the four qualitative
  conclusions distinguishing discrete bistable RDCAs from continuous Nagumo models.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.17441v1`), Section 6
(`\label{s:examples:TW}`, lines 1083–1165):

- Equation `\eqref{e:truncated:f}` (lines 1085–1090): `Papers.arxiv_2412_17441.truncatedPolyInt`,
  `Papers.arxiv_2412_17441.truncatedPolyReaction`,
  `Papers.arxiv_2412_17441.monotone_truncatedPolyReaction`,
  `Papers.arxiv_2412_17441.isBistableReaction_truncatedPolyReaction_iff`,
  `Papers.arxiv_2412_17441.rdcaMap_truncatedPolyReaction_congr`,
  `Papers.arxiv_2412_17441.isMovingTravelingWave_truncatedPolyReaction_congr`.
- Theorem 6.1 (`\label{t:truncated:f}`, lines 1107–1130), Part 1:
  `Papers.arxiv_2412_17441.truncatedPoly_no_moving_of_small_lambda` and
  `Papers.arxiv_2412_17441.counterexample_truncatedPoly_part1_neg_lambda`.
- Theorem 6.1 (`\label{t:truncated:f}`, lines 1107–1130), Part 2:
  `Papers.arxiv_2412_17441.truncatedPoly_exists_moving_of_large_lambda`,
  `Papers.arxiv_2412_17441.no_movingTravelingWave_of_middle`,
  `Papers.arxiv_2412_17441.truncatedPoly_no_moving_of_odd_middle`, and
  `Papers.arxiv_2412_17441.counterexample_truncatedPoly_part2_odd_K`.
- Qualitative conclusions (lines 1144–1153):
  - First conclusion (small `δ`): `Papers.arxiv_2412_17441.no_movingTravelingWave_of_delta_le_two`,
    `Papers.arxiv_2412_17441.truncatedPoly_no_moving_of_delta_le_two`.
  - Second conclusion (large `λ`, fixed `K`):
    `Papers.arxiv_2412_17441.truncatedPoly_uniform_large_lambda_exists_moving`.
  - Third conclusion (intermediate `λ`, Fig. 7(c)):
    `Papers.arxiv_2412_17441.truncatedPoly_intermediate_lambda_gap`.
  - Fourth conclusion (small `λ`, uniform across `a`):
    `Papers.arxiv_2412_17441.truncatedPoly_uniform_small_lambda_no_moving`.
-/

@[expose] public section

namespace Papers.arxiv_2412_17441

/-! ### Truncated polynomial reaction function -/

section TruncatedPolyDef

/-- Integer-valued truncated cubic polynomial reaction formula on `ℕ`:
`min K ⌈p + lam * p * (K - p) * (p - a)⌉` for `a < p` and
`max 0 ⌊p + lam * p * (K - p) * (p - a)⌋` for `p ≤ a`. -/
noncomputable def truncatedPolyInt (a K : ℕ) (lam : ℝ) (p : ℕ) : ℤ :=
  let val : ℝ := (p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ))
  if a < p then min (K : ℤ) ⌈val⌉ else max 0 ⌊val⌋

/-- Definitional expansion of `truncatedPolyInt`. -/
theorem truncatedPolyInt_def (a K : ℕ) (lam : ℝ) (p : ℕ) :
    truncatedPolyInt a K lam p =
      let val : ℝ := (p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ))
      if a < p then min (K : ℤ) ⌈val⌉ else max 0 ⌊val⌋ :=
  rfl

/-- Evaluation of `truncatedPolyInt a K lam p` when `a < p`. -/
theorem truncatedPolyInt_of_gt_a {a K : ℕ} {lam : ℝ} {p : ℕ} (h : a < p) :
    truncatedPolyInt a K lam p =
      min (K : ℤ) ⌈(p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ))⌉ := by
  dsimp only [truncatedPolyInt]
  exact ite_eq_left h

/-- Evaluation of `truncatedPolyInt a K lam p` when `p ≤ a`. -/
theorem truncatedPolyInt_of_le_a {a K : ℕ} {lam : ℝ} {p : ℕ} (h : p ≤ a) :
    truncatedPolyInt a K lam p =
      max 0 ⌊(p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ))⌋ := by
  dsimp only [truncatedPolyInt]
  exact ite_eq_right (not_lt.mpr h)

/-- Natural-valued truncated polynomial bistable reaction function agreeing with
`(truncatedPolyInt a K lam p).toNat` on `p ≤ K` and extended constantly by `K` for `p > K`. -/
noncomputable def truncatedPolyReaction (a K : ℕ) (lam : ℝ) (p : ℕ) : ℕ :=
  if p ≤ K then (truncatedPolyInt a K lam p).toNat else K

/-- Definitional expansion of `truncatedPolyReaction`. -/
theorem truncatedPolyReaction_def (a K : ℕ) (lam : ℝ) (p : ℕ) :
    truncatedPolyReaction a K lam p =
      if p ≤ K then (truncatedPolyInt a K lam p).toNat else K :=
  rfl

/-- Evaluation of `truncatedPolyReaction a K lam p` for `p ≤ K`. -/
theorem truncatedPolyReaction_of_le {a K : ℕ} {lam : ℝ} {p : ℕ} (h : p ≤ K) :
    truncatedPolyReaction a K lam p = (truncatedPolyInt a K lam p).toNat :=
  ite_eq_left h

/-- Evaluation of `truncatedPolyReaction a K lam p` for `K < p`. -/
theorem truncatedPolyReaction_of_gt {a K : ℕ} {lam : ℝ} {p : ℕ} (h : K < p) :
    truncatedPolyReaction a K lam p = K :=
  ite_eq_right (not_le.mpr h)

/-- For `0 ≤ lam` and `p ≤ K`, `truncatedPolyInt a K lam p` is nonnegative. -/
theorem truncatedPolyInt_nonneg_of_nonneg {a K : ℕ} {lam : ℝ} {p : ℕ}
    (hlam : 0 ≤ lam) (hpK : p ≤ K) : 0 ≤ truncatedPolyInt a K lam p := by
  by_cases h : a < p
  · rw [truncatedPolyInt_of_gt_a h]
    refine le_min (Nat.cast_nonneg K) (Int.ceil_nonneg ?_)
    have h1 : (0 : ℝ) ≤ (K : ℝ) - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hpK)
    have h2 : (0 : ℝ) ≤ (p : ℝ) - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast le_of_lt h)
    positivity
  · rw [truncatedPolyInt_of_le_a (not_lt.mp h)]
    exact le_max_left 0 _

/-- For `0 ≤ lam` and `p ≤ K`, `truncatedPolyInt a K lam p ≤ K`. -/
theorem truncatedPolyInt_le_K_of_nonneg {a K : ℕ} {lam : ℝ} {p : ℕ}
    (hlam : 0 ≤ lam) (hpK : p ≤ K) : truncatedPolyInt a K lam p ≤ (K : ℤ) := by
  by_cases h : a < p
  · rw [truncatedPolyInt_of_gt_a h]
    exact min_le_left _ _
  · rw [truncatedPolyInt_of_le_a (not_lt.mp h)]
    refine max_le (Nat.cast_nonneg K) ?_
    have h1 : (0 : ℝ) ≤ (K : ℝ) - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hpK)
    have h2 : (p : ℝ) - (a : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast not_lt.mp h)
    have hnn : 0 ≤ lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) := by positivity
    have hval : (p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ)) ≤
        ((K : ℤ) : ℝ) := by
      have hpK' : (p : ℝ) ≤ (K : ℝ) := by exact_mod_cast hpK
      push_cast; nlinarith
    exact (Int.floor_mono hval).trans_eq (Int.floor_intCast (K : ℤ))

/-- Integer-cast evaluation of `truncatedPolyReaction a K lam p` for `0 ≤ lam` and `p ≤ K`. -/
theorem coe_truncatedPolyReaction_of_le {a K : ℕ} {lam : ℝ} {p : ℕ}
    (hlam : 0 ≤ lam) (hpK : p ≤ K) :
    (truncatedPolyReaction a K lam p : ℤ) = truncatedPolyInt a K lam p := by
  rw [truncatedPolyReaction_of_le hpK]
  exact Int.toNat_of_nonneg (truncatedPolyInt_nonneg_of_nonneg hlam hpK)

/-- Extinction equilibrium: `truncatedPolyReaction a K lam 0 = 0` for all `a`, `K`, `lam`. -/
@[simp, grind =]
theorem truncatedPolyReaction_zero (a K : ℕ) (lam : ℝ) :
    truncatedPolyReaction a K lam 0 = 0 := by
  rw [truncatedPolyReaction_of_le (Nat.zero_le K), truncatedPolyInt_of_le_a (Nat.zero_le a)]; simp

/-- Viability threshold equilibrium: `truncatedPolyReaction a K lam a = a` whenever `a ≤ K`. -/
theorem truncatedPolyReaction_a {a K : ℕ} (haK : a ≤ K) (lam : ℝ) :
    truncatedPolyReaction a K lam a = a := by
  rw [truncatedPolyReaction_of_le haK, truncatedPolyInt_of_le_a le_rfl]; simp

/-- Carrying-capacity equilibrium: `truncatedPolyReaction a K lam K = K` for all `a`, `K`, `lam`. -/
@[simp, grind =]
theorem truncatedPolyReaction_K (a K : ℕ) (lam : ℝ) :
    truncatedPolyReaction a K lam K = K := by
  rw [truncatedPolyReaction_of_le le_rfl]
  by_cases h : a < K
  · rw [truncatedPolyInt_of_gt_a h]; simp
  · rw [truncatedPolyInt_of_le_a (not_lt.mp h)]; simp

/-- Upper bound `truncatedPolyReaction a K lam p ≤ K` for all `p : ℕ` whenever `0 ≤ lam`. -/
theorem truncatedPolyReaction_le_K {a K : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (p : ℕ) :
    truncatedPolyReaction a K lam p ≤ K := by
  by_cases hpK : p ≤ K
  · have := coe_truncatedPolyReaction_of_le (a := a) (K := K) hlam hpK
    have := truncatedPolyInt_le_K_of_nonneg (a := a) (K := K) hlam hpK; omega
  · rw [truncatedPolyReaction_of_gt (not_le.mp hpK)]

private lemma truncatedPolyReaction_le_self_of_le_a {a K : ℕ} {lam : ℝ} {p : ℕ}
    (hlam : 0 ≤ lam) (hpa : p ≤ a) (hpK : p ≤ K) :
    truncatedPolyReaction a K lam p ≤ p := by
  have hcoe := coe_truncatedPolyReaction_of_le (a := a) (K := K) hlam hpK
  rw [truncatedPolyInt_of_le_a hpa] at hcoe
  have : (0 : ℝ) ≤ (K : ℝ) - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hpK)
  have : (p : ℝ) - (a : ℝ) ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hpa)
  have : 0 ≤ lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) := by positivity
  have hval : (p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ)) ≤
      ((p : ℤ) : ℝ) := by push_cast; nlinarith
  have := max_le (Nat.cast_nonneg p) ((Int.floor_mono hval).trans_eq (Int.floor_intCast _)); omega

private lemma self_le_truncatedPolyReaction_of_gt_a {a K : ℕ} {lam : ℝ} {p : ℕ}
    (hlam : 0 ≤ lam) (hap : a < p) (hpK : p ≤ K) :
    p ≤ truncatedPolyReaction a K lam p := by
  have hcoe := coe_truncatedPolyReaction_of_le (a := a) (K := K) hlam hpK
  rw [truncatedPolyInt_of_gt_a hap] at hcoe
  have : (0 : ℝ) ≤ (K : ℝ) - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hpK)
  have : (0 : ℝ) ≤ (p : ℝ) - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast le_of_lt hap)
  have : 0 ≤ lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ)) := by positivity
  have hval : ((p : ℤ) : ℝ) ≤
      (p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ)) := by push_cast; linarith
  have := le_min (by exact_mod_cast hpK : (p : ℤ) ≤ (K : ℤ))
    ((Int.ceil_intCast (p : ℤ)).symm.le.trans (Int.ceil_mono hval)); omega

private lemma truncatedPolyReaction_step_below_a {a K : ℕ} {lam : ℝ} {p : ℕ}
    (hlam : 0 ≤ lam) (haK : a ≤ K) (hp1 : 1 ≤ p) (hpa : p + 1 < a) :
    truncatedPolyReaction a K lam p ≤ truncatedPolyReaction a K lam (p + 1) := by
  set m := truncatedPolyReaction a K lam p
  by_cases hm0 : m = 0
  · exact hm0 ▸ Nat.zero_le _
  · have hm_le_p : m ≤ p := truncatedPolyReaction_le_self_of_le_a hlam (by omega) (by omega)
    have hcoe_p := coe_truncatedPolyReaction_of_le (a := a) (K := K) hlam (p := p) (by omega)
    rw [truncatedPolyInt_of_le_a (by omega)] at hcoe_p
    have hcoe_p1 := coe_truncatedPolyReaction_of_le (a := a) (K := K) hlam (p := p + 1) (by omega)
    rw [truncatedPolyInt_of_le_a (by omega)] at hcoe_p1
    set v1 : ℝ := (p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ))
    set v2 : ℝ := ((p + 1 : ℕ) : ℝ) + lam * ((p + 1 : ℕ) : ℝ) *
      ((K : ℝ) - ((p + 1 : ℕ) : ℝ)) * (((p + 1 : ℕ) : ℝ) - (a : ℝ))
    set d1 : ℝ := (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((a : ℝ) - (p : ℝ))
    set d2 : ℝ := ((p + 1 : ℕ) : ℝ) * ((K : ℝ) - ((p + 1 : ℕ) : ℝ)) *
      ((a : ℝ) - ((p + 1 : ℕ) : ℝ))
    have hv1 : v1 = (p : ℝ) - lam * d1 := by dsimp only [v1, d1]; ring
    have hv2 : v2 = ((p + 1 : ℕ) : ℝ) - lam * d2 := by dsimp only [v2, d2]; ring
    have hfl_p : (m : ℤ) ≤ ⌊v1⌋ := by have : (m : ℤ) = max 0 ⌊v1⌋ := hcoe_p; omega
    have hlam_d1 : lam * d1 ≤ (p : ℝ) - (m : ℝ) := by
      have hm_le : ((m : ℤ) : ℝ) ≤ (⌊v1⌋ : ℝ) := by exact_mod_cast hfl_p
      rw [Int.cast_natCast] at hm_le; linarith [Int.floor_le v1]
    have hK1 : (0 : ℝ) < (K : ℝ) - ((p + 1 : ℕ) : ℝ) :=
      sub_pos.mpr (by exact_mod_cast (by omega : p + 1 < K))
    have ha1 : (0 : ℝ) < (a : ℝ) - ((p + 1 : ℕ) : ℝ) := sub_pos.mpr (by exact_mod_cast hpa)
    have hKp : (0 : ℝ) < (K : ℝ) - (p : ℝ) := sub_pos.mpr (by exact_mod_cast (by omega : p < K))
    have hd1_pos : 0 < d1 := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      have : (0 : ℝ) < (a : ℝ) - (p : ℝ) := sub_pos.mpr (by exact_mod_cast (by omega : p < a))
      positivity
    have hd2_pos : 0 < d2 := by positivity
    have hfac1 : ((p : ℝ) - (m : ℝ)) * ((p + 1 : ℕ) : ℝ) ≤
        (((p + 1 : ℕ) : ℝ) - (m : ℝ)) * (p : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      push_cast; linarith
    have hfac2 : ((K : ℝ) - ((p + 1 : ℕ) : ℝ)) * ((a : ℝ) - ((p + 1 : ℕ) : ℝ)) ≤
        ((K : ℝ) - (p : ℝ)) * ((a : ℝ) - (p : ℝ)) :=
      mul_le_mul (by push_cast; linarith) (by push_cast; linarith) (le_of_lt ha1) (le_of_lt hKp)
    have hcross : ((p : ℝ) - (m : ℝ)) * d2 ≤ (((p + 1 : ℕ) : ℝ) - (m : ℝ)) * d1 := by
      have : (0 : ℝ) ≤ (p : ℝ) - (m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hm_le_p)
      have := mul_le_mul hfac1 hfac2 (by positivity) (le_trans (by positivity) hfac1)
      dsimp only [d1, d2]; linarith
    have hlam_d2 : lam * d2 ≤ ((p + 1 : ℕ) : ℝ) - (m : ℝ) :=
      le_of_mul_le_mul_right
        (by nlinarith [mul_le_mul_of_nonneg_right hlam_d1 (le_of_lt hd2_pos)] :
          lam * d2 * d1 ≤ (((p + 1 : ℕ) : ℝ) - (m : ℝ)) * d1) hd1_pos
    have hmax_p1 : (m : ℤ) ≤ max 0 ⌊v2⌋ :=
      le_trans (Int.le_floor.mpr (by rw [hv2, Int.cast_natCast]; linarith)) (le_max_right 0 _)
    omega

private lemma truncatedPolyReaction_step_above_a {a K : ℕ} {lam : ℝ} {p : ℕ}
    (hlam : 0 ≤ lam) (hap : a < p) (hpK : p < K) :
    truncatedPolyReaction a K lam p ≤ truncatedPolyReaction a K lam (p + 1) := by
  set m := truncatedPolyReaction a K lam (p + 1)
  by_cases hmK : m = K
  · exact hmK ▸ truncatedPolyReaction_le_K hlam p
  · have hm_lt_K : m < K := lt_of_le_of_ne (truncatedPolyReaction_le_K hlam (p + 1)) hmK
    have hp1_le_m : p + 1 ≤ m := self_le_truncatedPolyReaction_of_gt_a hlam (by omega) (by omega)
    have hcoe_p := coe_truncatedPolyReaction_of_le (a := a) (K := K) hlam (p := p) (by omega)
    rw [truncatedPolyInt_of_gt_a hap] at hcoe_p
    have hcoe_p1 := coe_truncatedPolyReaction_of_le (a := a) (K := K) hlam (p := p + 1) (by omega)
    rw [truncatedPolyInt_of_gt_a (by omega)] at hcoe_p1
    set v1 : ℝ := (p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ))
    set v2 : ℝ := ((p + 1 : ℕ) : ℝ) + lam * ((p + 1 : ℕ) : ℝ) *
      ((K : ℝ) - ((p + 1 : ℕ) : ℝ)) * (((p + 1 : ℕ) : ℝ) - (a : ℝ))
    set d1 : ℝ := (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ))
    set d2 : ℝ := ((p + 1 : ℕ) : ℝ) * ((K : ℝ) - ((p + 1 : ℕ) : ℝ)) *
      (((p + 1 : ℕ) : ℝ) - (a : ℝ))
    have hv1 : v1 = (p : ℝ) + lam * d1 := by dsimp only [v1, d1]; ring
    have hv2 : v2 = ((p + 1 : ℕ) : ℝ) + lam * d2 := by dsimp only [v2, d2]; ring
    have hce_p1 : ⌈v2⌉ ≤ (m : ℤ) := by have : (m : ℤ) = min (K : ℤ) ⌈v2⌉ := hcoe_p1; omega
    have hlam_d2 : lam * d2 ≤ (m : ℝ) - ((p + 1 : ℕ) : ℝ) := by
      have hm_ge : (⌈v2⌉ : ℝ) ≤ ((m : ℤ) : ℝ) := by exact_mod_cast hce_p1
      rw [Int.cast_natCast] at hm_ge; linarith [Int.le_ceil v2]
    have hpa_pos : (0 : ℝ) < (p : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hap)
    have hKp_pos : (0 : ℝ) < (K : ℝ) - (p : ℝ) := sub_pos.mpr (by exact_mod_cast hpK)
    have hd1_pos : 0 < d1 := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      positivity
    have hd2_pos : 0 < d2 := by
      have : (0 : ℝ) < (K : ℝ) - ((p + 1 : ℕ) : ℝ) :=
        sub_pos.mpr (by exact_mod_cast (by omega : p + 1 < K))
      have : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) - (a : ℝ) :=
        sub_pos.mpr (by exact_mod_cast (by omega : a < p + 1))
      positivity
    have hfac1 : ((m : ℝ) - ((p + 1 : ℕ) : ℝ)) * ((K : ℝ) - (p : ℝ)) ≤
        ((m : ℝ) - (p : ℝ)) * ((K : ℝ) - ((p + 1 : ℕ) : ℝ)) := by
      have : (m : ℝ) < (K : ℝ) := by exact_mod_cast hm_lt_K
      push_cast; linarith
    have hfac2 : (p : ℝ) * ((p : ℝ) - (a : ℝ)) ≤
        ((p + 1 : ℕ) : ℝ) * (((p + 1 : ℕ) : ℝ) - (a : ℝ)) :=
      mul_le_mul (by push_cast; linarith) (by push_cast; linarith)
        (le_of_lt hpa_pos) (by positivity)
    have hcross : ((m : ℝ) - ((p + 1 : ℕ) : ℝ)) * d1 ≤ ((m : ℝ) - (p : ℝ)) * d2 := by
      have : (0 : ℝ) ≤ (m : ℝ) - ((p + 1 : ℕ) : ℝ) := sub_nonneg.mpr (by exact_mod_cast hp1_le_m)
      have := mul_le_mul hfac1 hfac2 (by positivity) (le_trans (by positivity) hfac1)
      dsimp only [d1, d2]; linarith
    have hlam_d1 : lam * d1 ≤ (m : ℝ) - (p : ℝ) :=
      le_of_mul_le_mul_right
        (by nlinarith [mul_le_mul_of_nonneg_right hlam_d2 (le_of_lt hd1_pos)] :
          lam * d1 * d2 ≤ ((m : ℝ) - (p : ℝ)) * d2) hd2_pos
    have hmin_p : min (K : ℤ) ⌈v1⌉ ≤ (m : ℤ) :=
      le_trans (min_le_right _ _) (Int.ceil_le.mpr (by rw [hv1, Int.cast_natCast]; linarith))
    omega

/-- Monotonicity of `truncatedPolyReaction a K lam` whenever `0 ≤ lam` and `a ≤ K`. -/
theorem monotone_truncatedPolyReaction {a K : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (haK : a ≤ K) :
    Monotone (truncatedPolyReaction a K lam) := by
  refine monotone_nat_of_le_succ fun p ↦ ?_
  by_cases hp0 : p = 0
  · subst hp0; rw [truncatedPolyReaction_zero]; exact Nat.zero_le _
  · by_cases hpK : K ≤ p
    · rw [truncatedPolyReaction_of_gt (p := p + 1) (by omega)]
      exact truncatedPolyReaction_le_K hlam p
    · have hp_lt_K : p < K := not_le.mp hpK
      by_cases hpa1 : p + 1 < a
      · exact truncatedPolyReaction_step_below_a hlam haK (by omega) hpa1
      · by_cases hpa_eq : p + 1 = a
        · rw [hpa_eq, truncatedPolyReaction_a haK lam]
          exact (truncatedPolyReaction_le_self_of_le_a hlam (by omega) (by omega)).trans (by omega)
        · by_cases hp_eq : p = a
          · rw [hp_eq, truncatedPolyReaction_a haK lam]
            exact le_trans (by omega)
              (self_le_truncatedPolyReaction_of_gt_a hlam (by omega) (by omega))
          · exact truncatedPolyReaction_step_above_a hlam (by omega) hp_lt_K

/-- Exact bistability characterization for `2 ≤ a` and `a + 2 ≤ K`:
`truncatedPolyReaction a K lam` is a bistable reaction if and only if `0 < lam`. -/
theorem isBistableReaction_truncatedPolyReaction_iff {a K : ℕ} {lam : ℝ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) :
    IsBistableReaction a K (truncatedPolyReaction a K lam) ↔ 0 < lam := by
  constructor
  · intro hf
    have hlt1 := hf.lt_of_lt_a 1 (by omega) (by omega)
    have hzero : truncatedPolyReaction a K lam 1 = 0 := by omega
    rw [truncatedPolyReaction_of_le (by omega), truncatedPolyInt_of_le_a (by omega)] at hzero
    have hle0 := Int.toNat_eq_zero.mp hzero; rw [Nat.cast_one] at hle0
    have hlt := Int.floor_le_iff.mp (le_trans (le_max_right 0 _) hle0)
    have hK1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
    have ha1 : (0 : ℝ) < (a : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < a))
    have hneg : 0 < lam * (((K : ℝ) - 1) * ((a : ℝ) - 1)) := by push_cast at hlt; linarith
    exact pos_of_mul_pos_left hneg (le_of_lt (mul_pos hK1 ha1))
  · intro hlam
    refine ⟨monotone_truncatedPolyReaction (le_of_lt hlam) (by omega),
      truncatedPolyReaction_zero a K lam, truncatedPolyReaction_a (by omega) lam,
      truncatedPolyReaction_K a K lam, ?_, ?_, ?_⟩
    · intro u hu0 hua
      have hcoe := coe_truncatedPolyReaction_of_le (a := a) (K := K) (le_of_lt hlam)
        (p := u) (by omega)
      rw [truncatedPolyInt_of_le_a (le_of_lt hua)] at hcoe
      have : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu0
      have : (0 : ℝ) < (K : ℝ) - (u : ℝ) := sub_pos.mpr (by exact_mod_cast (by omega : u < K))
      have : (0 : ℝ) < (a : ℝ) - (u : ℝ) := sub_pos.mpr (by exact_mod_cast hua)
      have : 0 < lam * (u : ℝ) * ((K : ℝ) - (u : ℝ)) * ((a : ℝ) - (u : ℝ)) := by positivity
      have hval : (u : ℝ) + lam * (u : ℝ) * ((K : ℝ) - (u : ℝ)) * ((u : ℝ) - (a : ℝ)) <
          ((u : ℤ) : ℝ) := by push_cast; linarith
      have := max_lt (by exact_mod_cast hu0 : (0 : ℤ) < (u : ℤ)) (Int.floor_lt.mpr hval); omega
    · intro u hau huK
      have hcoe := coe_truncatedPolyReaction_of_le (a := a) (K := K) (le_of_lt hlam) (le_of_lt huK)
      rw [truncatedPolyInt_of_gt_a hau] at hcoe
      have : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
      have : (0 : ℝ) < (K : ℝ) - (u : ℝ) := sub_pos.mpr (by exact_mod_cast huK)
      have : (0 : ℝ) < (u : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hau)
      have : 0 < lam * (u : ℝ) * ((K : ℝ) - (u : ℝ)) * ((u : ℝ) - (a : ℝ)) := by positivity
      have hval : ((u : ℤ) : ℝ) < (u : ℝ) +
          lam * (u : ℝ) * ((K : ℝ) - (u : ℝ)) * ((u : ℝ) - (a : ℝ)) := by push_cast; linarith
      have := lt_min (by exact_mod_cast huK : (u : ℤ) < (K : ℤ)) (Int.lt_ceil.mpr hval)
      exact ⟨by omega, truncatedPolyReaction_le_K (le_of_lt hlam) u⟩
    · intro u huK; rw [truncatedPolyReaction_of_gt huK]; exact ⟨le_rfl, huK⟩

/-- Any reaction `f : ℕ → ℕ` agreeing with `(truncatedPolyInt a K lam p).toNat` on `[0, K]`
produces the same `rdcaMap` update on configurations bounded above by `K`. -/
theorem rdcaMap_eq_truncatedPolyReaction_of_le {δ a K : ℕ} {lam : ℝ} {f : ℕ → ℕ} {u : ℤ → ℕ}
    (hf : ∀ p ≤ K, f p = (truncatedPolyInt a K lam p).toNat) (hu : ∀ j : ℤ, u j ≤ K) :
    rdcaMap δ f u = rdcaMap δ (truncatedPolyReaction a K lam) u := by
  funext i
  have heq : ∀ p ≤ K, f p = truncatedPolyReaction a K lam p := fun p hp ↦ by
    rw [hf p hp, truncatedPolyReaction_of_le hp]
  rw [rdcaMap_apply, rdcaMap_apply, heq _ (hu (i - 1)), heq _ (hu i), heq _ (hu (i + 1))]

/-- Traveling-wave invariance under extensions above `K`: any reaction `f : ℕ → ℕ` agreeing with
`(truncatedPolyInt a K lam p).toNat` on `[0, K]` has the same traveling waves as
`truncatedPolyReaction a K lam`. -/
theorem rdcaMap_truncatedPolyReaction_congr {δ a K N : ℕ} {lam : ℝ} {f : ℕ → ℕ}
    {c : ℤ} {w : ℤ → ℕ}
    (hf : ∀ p ≤ K, f p = (truncatedPolyInt a K lam p).toNat) :
    IsTravelingWave δ K N f c w ↔
      IsTravelingWave δ K N (truncatedPolyReaction a K lam) c w := by
  simp only [isTravelingWave_iff, isWaveEquation_def]
  constructor <;> rintro ⟨hw, hwave⟩ <;> refine ⟨hw, fun n ↦ ?_⟩
  · rw [← congrFun (rdcaMap_eq_truncatedPolyReaction_of_le (δ := δ) hf hw.le_K) n, hwave n]
  · rw [congrFun (rdcaMap_eq_truncatedPolyReaction_of_le (δ := δ) hf hw.le_K) n, hwave n]

/-- Moving traveling-wave invariance under extensions above `K`: any reaction `f : ℕ → ℕ` agreeing
with `(truncatedPolyInt a K lam p).toNat` on `[0, K]` has the same moving traveling waves as
`truncatedPolyReaction a K lam`. -/
theorem isMovingTravelingWave_truncatedPolyReaction_congr {δ a K N : ℕ} {lam : ℝ} {f : ℕ → ℕ}
    {c : ℤ} {w : ℤ → ℕ}
    (hf : ∀ p ≤ K, f p = (truncatedPolyInt a K lam p).toNat) :
    IsMovingTravelingWave δ K N f c w ↔
      IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w := by
  simp only [isMovingTravelingWave_iff, rdcaMap_truncatedPolyReaction_congr hf]

end TruncatedPolyDef

/-! ### Threshold theorems and sharpness counterexamples -/

section ThresholdTheorems

private lemma truncatedPolyReaction_zero_lam {a K p : ℕ} (hpK : p ≤ K) :
    truncatedPolyReaction a K 0 p = p := by
  have hcoe := coe_truncatedPolyReaction_of_le (a := a) (K := K) (lam := 0) le_rfl hpK
  by_cases h : a < p
  · rw [truncatedPolyInt_of_gt_a h] at hcoe
    simp only [zero_mul, add_zero, Int.ceil_natCast] at hcoe
    have : min (K : ℤ) (p : ℤ) = (p : ℤ) := min_eq_right (by exact_mod_cast hpK); omega
  · rw [truncatedPolyInt_of_le_a (not_lt.mp h)] at hcoe
    simp only [zero_mul, add_zero, Int.floor_natCast] at hcoe
    have : max (0 : ℤ) (p : ℤ) = (p : ℤ) := max_eq_right (Nat.cast_nonneg p); omega

private lemma no_fast_left_of_map_zero {δ K N : ℕ} {f : ℕ → ℕ} {c : ℤ} {w : ℤ → ℕ}
    (hK : 0 < K) (hf0 : f 0 = 0) (hw : IsTravelingWave δ K N f c w) (hc : c ≤ -2) : False := by
  rw [isTravelingWave_iff] at hw
  have hall : ∀ k : ℕ, ∀ m : ℤ, m ≤ (k : ℤ) → w m = 0 := by
    intro k
    induction k with
    | zero => exact hw.1.eq_zero_of_le_zero
    | succ k ih =>
      intro m hm
      by_cases hmk : m ≤ (k : ℤ)
      · exact ih m hmk
      · have hcoe := coe_rdcaMap_apply δ f w ((k : ℤ) - 1)
        rw [(isWaveEquation_def δ f c w).mp hw.2 _, ih ((k : ℤ) - 1 - 1) (by omega),
          ih ((k : ℤ) - 1) (by omega), ih ((k : ℤ) - 1 + 1) (by omega), hf0, diffFlux_self] at hcoe
        have := hw.1.mono (show m ≤ (k : ℤ) - 1 - c by omega); omega
  have := hall N (N : ℤ) le_rfl; rw [hw.1.map_N] at this; omega

private lemma no_fast_right_of_map_K {δ K N : ℕ} {f : ℕ → ℕ} {c : ℤ} {w : ℤ → ℕ}
    (hK : 0 < K) (hfK : f K = K) (hw : IsTravelingWave δ K N f c w) (hc : 2 ≤ c) : False := by
  rw [isTravelingWave_iff] at hw
  have hall : ∀ k : ℕ, ∀ m : ℤ, (N : ℤ) - (k : ℤ) ≤ m → w m = K := by
    intro k
    induction k with
    | zero => intro m hm; exact hw.1.eq_K_of_ge_N m (by omega)
    | succ k ih =>
      intro m hm
      by_cases hmk : (N : ℤ) - (k : ℤ) ≤ m
      · exact ih m hmk
      · have hcoe := coe_rdcaMap_apply δ f w ((N : ℤ) - (k : ℤ) + 1)
        rw [(isWaveEquation_def δ f c w).mp hw.2 _,
          ih ((N : ℤ) - (k : ℤ) + 1 - 1) (by omega), ih ((N : ℤ) - (k : ℤ) + 1) (by omega),
          ih ((N : ℤ) - (k : ℤ) + 1 + 1) (by omega), hfK, diffFlux_self] at hcoe
        have := hw.1.mono (show (N : ℤ) - (k : ℤ) + 1 - c ≤ m by omega)
        have := hw.1.le_K m; omega
  have := hall N 0 (by omega); rw [hw.1.map_zero] at this; omega

private lemma truncatedPoly_no_moving_of_zero_lam {a K δ N : ℕ} {c : ℤ} {w : ℤ → ℕ}
    (hK : 0 < K) (hmov : IsMovingTravelingWave δ K N (truncatedPolyReaction a K 0) c w) :
    False := by
  rw [isMovingTravelingWave_iff] at hmov
  rcases hmov with ⟨hw, hc_ne⟩
  by_cases hle2 : c ≤ -2
  · exact no_fast_left_of_map_zero hK (truncatedPolyReaction_zero a K 0) hw hle2
  · by_cases hge2 : 2 ≤ c
    · exact no_fast_right_of_map_K hK (truncatedPolyReaction_K a K 0) hw hge2
    · rw [isTravelingWave_iff] at hw
      rcases show c = -1 ∨ c = 1 by omega with rfl | rfl
      · have hcoe := coe_rdcaMap_apply δ (truncatedPolyReaction a K 0) w 0
        rw [(isWaveEquation_def _ _ _ _).mp hw.2 0, show (0 : ℤ) - 1 = -1 from rfl,
          show (0 : ℤ) + 1 = 1 from rfl, show (0 : ℤ) - (-1) = 1 from rfl,
          hw.1.eq_zero_of_le_zero (-1) (by omega), hw.1.map_zero, truncatedPolyReaction_zero,
          truncatedPolyReaction_zero_lam (hw.1.le_K 1), diffFlux_self] at hcoe
        have := two_mul_diffFlux_zero_right_le δ (w 1)
        by_cases hN1 : N = 1
        · have := hw.1.eq_K_of_ge_N 1 (by omega); omega
        · have := hw.1.core_pos (n := 1) (by omega) (by have := hw.1.pos_len; omega); omega
      · have hcoe := coe_rdcaMap_apply δ (truncatedPolyReaction a K 0) w (N : ℤ)
        have hleK := hw.1.le_K ((N : ℤ) - 1)
        rw [(isWaveEquation_def _ _ _ _).mp hw.2 (N : ℤ), hw.1.map_N,
          hw.1.eq_K_of_ge_N ((N : ℤ) + 1) (by omega), truncatedPolyReaction_K,
          truncatedPolyReaction_zero_lam hleK, diffFlux_self,
          diffFlux_antisymm δ K (w ((N : ℤ) - 1))] at hcoe
        have := two_mul_diffFlux_le (δ := δ) hleK
        have hwN_eq : w ((N : ℤ) - 1) = K := by omega
        by_cases hN1 : N = 1
        · rw [show ((N : ℤ) - 1) = 0 by omega, hw.1.map_zero] at hwN_eq; omega
        · have := hw.1.core_lt_K (n := (N : ℤ) - 1) (by have := hw.1.pos_len; omega) (by omega)
          omega

private lemma lam_prod_lt_one {K p : ℕ} {lam q : ℝ} (hK : 0 < K) (hlam0 : 0 < lam)
    (hlam : lam < 1 / (K : ℝ) ^ 3) (hp : p ≤ K) (hq0 : 0 ≤ q) (hqK : q ≤ (K : ℝ)) :
    lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * q < 1 := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcube : (0 : ℝ) < (K : ℝ) ^ 3 := by positivity
  have hlamK3 : lam * (K : ℝ) ^ 3 < 1 := by
    have h := mul_lt_mul_of_pos_right hlam hcube
    rwa [one_div_mul_cancel (ne_of_gt hcube)] at h
  have hp' : (p : ℝ) ≤ (K : ℝ) := by exact_mod_cast hp
  have h12 := mul_le_mul hp' (by linarith [Nat.cast_nonneg (α := ℝ) p] : (K : ℝ) - p ≤ K)
    (sub_nonneg.mpr hp') (Nat.cast_nonneg K)
  have h123 : (p : ℝ) * ((K : ℝ) - (p : ℝ)) * q ≤ (K : ℝ) ^ 3 := by
    have := mul_le_mul h12 hqK hq0 (by positivity)
    linarith [show (K : ℝ) * (K : ℝ) * (K : ℝ) = (K : ℝ) ^ 3 by ring]
  have := mul_le_mul_of_nonneg_left h123 (le_of_lt hlam0)
  linarith [show lam * ((p : ℝ) * ((K : ℝ) - (p : ℝ)) * q) =
    lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * q by ring]

private lemma truncatedPoly_no_moving_of_lt_inv_cube {a K : ℕ} {lam : ℝ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hlam0 : 0 ≤ lam) (hlam : lam < 1 / (K : ℝ) ^ 3) :
    ∀ δ N c w, ¬ IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w := by
  intro δ N c w hmov
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · exact truncatedPoly_no_moving_of_zero_lam (by omega) hmov
  · have hf := (isBistableReaction_truncatedPolyReaction_iff ha haK).mpr hlam_pos
    have hK_pos : 0 < K := by omega
    have hex : ∃ N' w' c', IsMovingTravelingWave δ K N' (truncatedPolyReaction a K lam) c' w' :=
      ⟨N, w, c, hmov⟩
    rw [exists_movingTravelingWave_iff hK_pos hf, exists_leftTravelingWave_iff hK_pos hf,
      exists_rightTravelingWave_iff hK_pos hf] at hex
    rcases hex with ⟨_, p, hap, hpK, _, hfp⟩ | ⟨_, p, hKp, hpa, _, hfp⟩
    · have hp_lt_K : p < K := by omega
      have hcoe := coe_truncatedPolyReaction_of_le (a := a) (K := K) (le_of_lt hlam_pos)
        (le_of_lt hp_lt_K)
      rw [truncatedPolyInt_of_gt_a hap] at hcoe
      have hdelta_lt := lam_prod_lt_one hK_pos hlam_pos hlam (le_of_lt hp_lt_K)
        (sub_nonneg.mpr (by exact_mod_cast le_of_lt hap : (a : ℝ) ≤ (p : ℝ)))
        (by have : (p : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt hp_lt_K
            linarith [Nat.cast_nonneg (α := ℝ) a])
      have hmin := le_trans (min_le_right (K : ℤ) _)
        (Int.ceil_le.mpr (by push_cast; linarith :
          (p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ)) ≤
            (((p : ℤ) + 1 : ℤ) : ℝ)))
      omega
    · have hp_lt_K : p < K := by omega
      have hcoe := coe_truncatedPolyReaction_of_le (a := a) (K := K) (le_of_lt hlam_pos)
        (le_of_lt hp_lt_K)
      rw [truncatedPolyInt_of_le_a (le_of_lt hpa)] at hcoe
      have hdelta_lt := lam_prod_lt_one hK_pos hlam_pos hlam (le_of_lt hp_lt_K)
        (sub_nonneg.mpr (by exact_mod_cast le_of_lt hpa : (p : ℝ) ≤ (a : ℝ)))
        (by have : (a : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : a ≤ K)
            linarith [Nat.cast_nonneg (α := ℝ) p])
      have hfl : (p : ℤ) - 1 ≤
          ⌊(p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ))⌋ :=
        Int.le_floor.mpr (by
          have : (p : ℝ) + lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((p : ℝ) - (a : ℝ)) =
              (p : ℝ) - lam * (p : ℝ) * ((K : ℝ) - (p : ℝ)) * ((a : ℝ) - (p : ℝ)) := by ring
          push_cast; linarith)
      have := le_trans hfl (le_max_right 0 _); omega

/-- Small-steepness nonexistence threshold for `truncatedPolyReaction a K lam`: whenever `2 ≤ a`
and `a + 2 ≤ K`, there exists `lamLo > 0` such that no moving traveling wave exists for any
`0 ≤ lam < lamLo` and any diffusion parameter `δ : ℕ`. -/
theorem truncatedPoly_no_moving_of_small_lambda {a K : ℕ} (ha : 2 ≤ a) (haK : a + 2 ≤ K) :
    ∃ lamLo : ℝ, 0 < lamLo ∧ ∀ lam : ℝ, 0 ≤ lam → lam < lamLo →
      ∀ δ N c w, ¬ IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨1 / (K : ℝ) ^ 3, by positivity, fun lam hlam0 hlam ↦
    truncatedPoly_no_moving_of_lt_inv_cube ha haK hlam0 hlam⟩

/-- Counterexample showing that the nonnegativity restriction `0 ≤ lam` cannot be dropped from the
small-`lam` nonexistence threshold: for `a = 6`, `K = 8`, `lam = -1 / 8`, and `δ = 4`, every value
of `truncatedPolyInt 6 8 (-1 / 8)` on `[0, 8]` lies in `[0, 8]`, yet `mkCoreProfile 8 [4, 4]` is a
left moving traveling wave of speed `-1`. -/
theorem counterexample_truncatedPoly_part1_neg_lambda :
    2 ≤ 6 ∧ 6 + 2 ≤ 8 ∧ 0 < (4 : ℕ) ∧
      (∀ p ≤ 8, 0 ≤ truncatedPolyInt 6 8 (-1 / 8) p ∧ truncatedPolyInt 6 8 (-1 / 8) p ≤ 8) ∧
      (∀ lamLo : ℝ, 0 < lamLo → (-1 / 8 : ℝ) < lamLo) ∧
      IsMovingTravelingWave 4 8 3 (truncatedPolyReaction 6 8 (-1 / 8)) (-1)
        (mkCoreProfile 8 [4, 4]) ∧
      ¬ ∃ lamLo : ℝ, 0 < lamLo ∧ ∀ lam : ℝ, lam < lamLo → ∀ δ : ℕ, 0 < δ → ∀ N c w,
        ¬ IsMovingTravelingWave δ 8 N (truncatedPolyReaction 6 8 lam) c w := by
  have hbounds : ∀ p ≤ 8,
      0 ≤ truncatedPolyInt 6 8 (-1 / 8) p ∧ truncatedPolyInt 6 8 (-1 / 8) p ≤ 8 := by
    intro p hp
    by_cases hp6 : p ≤ 6
    · rw [truncatedPolyInt_of_le_a hp6]
      refine ⟨le_max_left 0 _, max_le (by omega) (Int.floor_le_iff.mpr ?_)⟩
      interval_cases p <;> norm_num
    · rw [truncatedPolyInt_of_gt_a (by omega)]
      refine ⟨le_min (by omega) (Int.ceil_nonneg ?_), min_le_left _ _⟩
      interval_cases p <;> norm_num
  have hf4 : truncatedPolyReaction 6 8 (-1 / 8) 4 = 8 := by
    rw [truncatedPolyReaction_of_le (by omega), truncatedPolyInt_of_le_a (by omega)]
    have hfl : ⌊(4 : ℝ) + (-1 / 8 : ℝ) * 4 * (8 - 4) * (4 - 6)⌋ = 8 := by
      rw [Int.floor_eq_iff]; norm_num
    simp [hfl]
  have hprof : IsWaveProfile 8 3 (mkCoreProfile 8 [4, 4]) :=
    isWaveProfile_mkCoreProfile (K := 8) (core := [4, 4]) (by decide) (by decide)
  have hw1 : mkCoreProfile 8 [4, 4] 1 = 4 := mkCoreProfile_core_succ (i := 0) (by decide)
  have hw2 : mkCoreProfile 8 [4, 4] 2 = 4 := mkCoreProfile_core_succ (i := 1) (by decide)
  have hfw : ∀ n : ℤ,
      truncatedPolyReaction 6 8 (-1 / 8) (mkCoreProfile 8 [4, 4] n) = if n ≤ 0 then 0 else 8 := by
    intro n
    by_cases hn0 : n ≤ 0
    · rw [ite_eq_left hn0, mkCoreProfile_of_le_zero hn0, truncatedPolyReaction_zero]
    · rw [ite_eq_right hn0]
      by_cases hn1 : n = 1
      · subst hn1; rw [hw1, hf4]
      · by_cases hn2 : n = 2
        · subst hn2; rw [hw2, hf4]
        · rw [mkCoreProfile_of_gt (by simp; omega), truncatedPolyReaction_K]
  have hmov : IsMovingTravelingWave 4 8 3 (truncatedPolyReaction 6 8 (-1 / 8)) (-1)
      (mkCoreProfile 8 [4, 4]) := by
    rw [isMovingTravelingWave_iff]
    refine ⟨⟨hprof, fun n ↦ ?_⟩, by omega⟩
    rw [rdcaMap_apply, hfw (n - 1), hfw n, hfw (n + 1), show n - (-1) = n + 1 by omega]
    by_cases hneg : n ≤ -1
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        localDiffusion_const, mkCoreProfile_of_le_zero (by omega)]
    · by_cases h0 : n = 0
      · subst h0
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
          show (0 : ℤ) + 1 = 1 by rfl, hw1]
        decide
      · by_cases h1 : n = 1
        · subst h1
          rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            show (1 : ℤ) + 1 = 2 by rfl, hw2]
          decide
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            localDiffusion_const, mkCoreProfile_of_gt (by simp; omega)]
  refine ⟨by omega, by omega, by omega, hbounds, fun lamLo hpos ↦ by linarith, hmov, ?_⟩
  rintro ⟨lamLo, hpos, hno⟩
  exact hno (-1 / 8) (by linarith) 4 (by omega) 3 (-1) (mkCoreProfile 8 [4, 4]) hmov

private lemma truncatedPoly_exists_left_of_large {a K δ : ℕ} {lam : ℝ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hleft : 2 * a + 2 ≤ K)
    (hlam : 1 / ((K - a - 1 : ℕ) : ℝ) < lam) (hδ : a < δ) :
    ∃ N c w, IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w := by
  have hden_pos : (0 : ℝ) < ((K - a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K - a - 1)
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam
  have hf := (isBistableReaction_truncatedPolyReaction_iff ha haK).mpr hlam_pos
  have hK_pos : 0 < K := by omega
  have hex : ∃ N w c, IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w := by
    rw [exists_movingTravelingWave_iff hK_pos hf]
    left
    rw [exists_leftTravelingWave_iff hK_pos hf]
    refine ⟨by omega, a + 1, by omega, by omega, by omega, ?_⟩
    have hcoe := coe_truncatedPolyReaction_of_le (a := a) (K := K) (le_of_lt hlam_pos)
      (p := a + 1) (by omega)
    rw [truncatedPolyInt_of_gt_a (by omega)] at hcoe
    have hprod_gt : 1 < lam * ((K - a - 1 : ℕ) : ℝ) := by
      have h := mul_lt_mul_of_pos_right hlam hden_pos
      rwa [one_div_mul_cancel (ne_of_gt hden_pos)] at h
    have hcast : (K : ℝ) - ((a + 1 : ℕ) : ℝ) = ((K - a - 1 : ℕ) : ℝ) := by
      have : ((K - a - 1 : ℕ) : ℝ) + ((a + 1 : ℕ) : ℝ) = (K : ℝ) := by
        exact_mod_cast (by omega : K - a - 1 + (a + 1) = K)
      linarith
    have hval_gt : ((2 * (a + 1) : ℤ) : ℝ) < ((a + 1 : ℕ) : ℝ) +
        lam * ((a + 1 : ℕ) : ℝ) * ((K : ℝ) - ((a + 1 : ℕ) : ℝ)) *
          (((a + 1 : ℕ) : ℝ) - (a : ℝ)) := by
      have : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
      rw [hcast, show ((a + 1 : ℕ) : ℝ) - (a : ℝ) = 1 by push_cast; ring, mul_one]
      have : ((2 * (a + 1) : ℤ) : ℝ) = 2 * ((a + 1 : ℕ) : ℝ) := by push_cast; ring
      nlinarith
    have hmin := le_min (by exact_mod_cast hleft : (2 * (a + 1) : ℤ) ≤ (K : ℤ))
      (le_of_lt (Int.lt_ceil.mpr hval_gt))
    omega
  rcases hex with ⟨N, w, c, hw⟩; exact ⟨N, c, w, hw⟩

private lemma truncatedPoly_exists_right_of_large {a K δ : ℕ} {lam : ℝ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hright : K + 2 ≤ 2 * a)
    (hlam : 1 / ((a - 1 : ℕ) : ℝ) < lam) (hδ : K - a < δ) :
    ∃ N c w, IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w := by
  have hden_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam
  have hf := (isBistableReaction_truncatedPolyReaction_iff ha haK).mpr hlam_pos
  have hK_pos : 0 < K := by omega
  have hex : ∃ N w c, IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w := by
    rw [exists_movingTravelingWave_iff hK_pos hf]
    right
    rw [exists_rightTravelingWave_iff hK_pos hf]
    refine ⟨by omega, a - 1, by omega, by omega, by omega, ?_⟩
    have hcoe := coe_truncatedPolyReaction_of_le (a := a) (K := K) (le_of_lt hlam_pos)
      (p := a - 1) (by omega)
    rw [truncatedPolyInt_of_le_a (by omega)] at hcoe
    have hprod_gt : 1 < lam * ((a - 1 : ℕ) : ℝ) := by
      have h := mul_lt_mul_of_pos_right hlam hden_pos
      rwa [one_div_mul_cancel (ne_of_gt hden_pos)] at h
    have hsub_a : ((a - 1 : ℕ) : ℝ) - (a : ℝ) = -1 := by
      have : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast (by omega : (a - 1) + 1 = a)
      linarith
    have hKp_pos : (0 : ℝ) < (K : ℝ) - ((a - 1 : ℕ) : ℝ) :=
      sub_pos.mpr (by exact_mod_cast (by omega : a - 1 < K))
    have hval_le : ((a - 1 : ℕ) : ℝ) +
        lam * ((a - 1 : ℕ) : ℝ) * ((K : ℝ) - ((a - 1 : ℕ) : ℝ)) *
          (((a - 1 : ℕ) : ℝ) - (a : ℝ)) ≤
            ((2 * ((a - 1 : ℕ) : ℤ) - (K : ℤ) : ℤ) : ℝ) := by
      rw [hsub_a, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
      nlinarith
    have hfl := (Int.floor_mono hval_le).trans_eq (Int.floor_intCast _)
    have hmax := max_le (by omega : (0 : ℤ) ≤ 2 * ((a - 1 : ℕ) : ℤ) - (K : ℤ)) hfl
    omega
  rcases hex with ⟨N, w, c, hw⟩; exact ⟨N, c, w, hw⟩

/-- Large-steepness and strong-diffusion existence threshold for `truncatedPolyReaction a K lam`:
whenever `2 ≤ a`, `a + 2 ≤ K`, and `a` is neither `K / 2` nor `(K + 1) / 2`, there exist
`lamHi > 0` and `deltaHi > 0` such that a moving traveling wave exists for all `lam > lamHi` and
all `δ > deltaHi`. -/
theorem truncatedPoly_exists_moving_of_large_lambda {a K : ℕ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hmid : a ≠ K / 2 ∧ a ≠ (K + 1) / 2) :
    ∃ lamHi : ℝ, 0 < lamHi ∧ ∃ deltaHi : ℕ, 0 < deltaHi ∧
      ∀ lam : ℝ, lamHi < lam → ∀ δ : ℕ, deltaHi < δ →
        ∃ N c w, IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w := by
  rcases show 2 * a + 2 ≤ K ∨ K + 2 ≤ 2 * a by omega with hleft | hright
  · have hden_pos : (0 : ℝ) < ((K - a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K - a - 1)
    refine ⟨1 / ((K - a - 1 : ℕ) : ℝ), by positivity, a, by omega,
      fun lam hlam δ hδ ↦ truncatedPoly_exists_left_of_large ha haK hleft hlam hδ⟩
  · have hden_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
    refine ⟨1 / ((a - 1 : ℕ) : ℝ), by positivity, K - a, by omega,
      fun lam hlam δ hδ ↦ truncatedPoly_exists_right_of_large ha haK hright hlam hδ⟩

/-- General nonexistence of moving traveling waves for any bistable reaction whose threshold `a`
equals `K / 2` or `(K + 1) / 2`. -/
theorem no_movingTravelingWave_of_middle {δ a K : ℕ} {f : ℕ → ℕ}
    (hK : 0 < K) (hmid : a = K / 2 ∨ a = (K + 1) / 2) (hf : IsBistableReaction a K f) :
    ∀ N c w, ¬ IsMovingTravelingWave δ K N f c w := by
  intro N c w hmov
  have hex : ∃ N' w' c', IsMovingTravelingWave δ K N' f c' w' := ⟨N, w, c, hmov⟩
  rw [exists_movingTravelingWave_iff hK hf, exists_leftTravelingWave_iff hK hf,
    exists_rightTravelingWave_iff hK hf] at hex
  rcases hex with ⟨_, p, hap, hpK, _, _⟩ | ⟨_, p, hKp, hpa, _, _⟩ <;> omega

/-- For `truncatedPolyReaction a K lam` with `2 ≤ a`, `a + 2 ≤ K`, `0 < lam`, and
`a = K / 2 ∨ a = (K + 1) / 2`, no moving traveling wave exists for any `δ : ℕ`. -/
theorem truncatedPoly_no_moving_of_odd_middle {a K : ℕ} {lam : ℝ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hmid : a = K / 2 ∨ a = (K + 1) / 2) (hlam : 0 < lam) :
    ∀ δ N c w, ¬ IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w :=
  fun δ ↦ no_movingTravelingWave_of_middle (δ := δ) (by omega) hmid
    ((isBistableReaction_truncatedPolyReaction_iff ha haK).mpr hlam)

/-- Counterexample showing that `a ≠ K / 2` in `ℝ` does not suffice for odd `K`: at `K = 5` and
`a = 2`, we have `(2 : ℝ) ≠ 5 / 2`, yet `truncatedPolyReaction 2 5 lam` admits no moving traveling
wave for any `lam > 0` and any `δ : ℕ`. -/
theorem counterexample_truncatedPoly_part2_odd_K :
    2 ≤ 2 ∧ 2 + 2 ≤ 5 ∧ (2 : ℝ) ≠ (5 : ℝ) / 2 ∧
      (∀ lam : ℝ, 0 < lam →
        ∀ δ N c w, ¬ IsMovingTravelingWave δ 5 N (truncatedPolyReaction 2 5 lam) c w) ∧
      ¬ ∃ lamHi : ℝ, 0 < lamHi ∧ ∃ deltaHi : ℕ, 0 < deltaHi ∧
        ∀ lam : ℝ, lamHi < lam → ∀ δ : ℕ, deltaHi < δ →
          ∃ N c w, IsMovingTravelingWave δ 5 N (truncatedPolyReaction 2 5 lam) c w := by
  have hno : ∀ lam : ℝ, 0 < lam →
      ∀ δ N c w, ¬ IsMovingTravelingWave δ 5 N (truncatedPolyReaction 2 5 lam) c w :=
    fun lam hlam ↦ truncatedPoly_no_moving_of_odd_middle (a := 2) (K := 5)
      (by omega) (by omega) (Or.inl rfl) hlam
  refine ⟨by omega, by omega, by norm_num, hno, ?_⟩
  rintro ⟨lamHi, hlamHi, deltaHi, _, hex⟩
  obtain ⟨N, c, w, hmov⟩ := hex (lamHi + 1) (by linarith) (deltaHi + 1) (by omega)
  exact hno (lamHi + 1) (by linarith) (deltaHi + 1) N c w hmov

end ThresholdTheorems

/-! ### Four qualitative conclusions -/

section QualitativeConclusions

/-- First qualitative conclusion (small diffusion): for any bistable reaction with `2 ≤ a` and
`a + 2 ≤ K`, no moving traveling wave exists whenever `δ ≤ 2`. -/
theorem no_movingTravelingWave_of_delta_le_two {a K δ : ℕ} {f : ℕ → ℕ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hδ : δ ≤ 2) (hf : IsBistableReaction a K f) :
    ∀ N c w, ¬ IsMovingTravelingWave δ K N f c w := by
  intro N c w hmov
  have hK : 0 < K := by omega
  have hex : ∃ N' w' c', IsMovingTravelingWave δ K N' f c' w' := ⟨N, w, c, hmov⟩
  rw [exists_movingTravelingWave_iff hK hf, exists_leftTravelingWave_iff hK hf,
    exists_rightTravelingWave_iff hK hf] at hex
  rcases hex with ⟨_, p, hap, _, hpδ, _⟩ | ⟨_, p, _, hpa, hpδ, _⟩ <;> omega

/-- Specialization of small-diffusion nonexistence to `truncatedPolyReaction a K lam` with
`0 < lam` and `δ ≤ 2`. -/
theorem truncatedPoly_no_moving_of_delta_le_two {a K δ : ℕ} {lam : ℝ}
    (ha : 2 ≤ a) (haK : a + 2 ≤ K) (hδ : δ ≤ 2) (hlam : 0 < lam) :
    ∀ N c w, ¬ IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w :=
  no_movingTravelingWave_of_delta_le_two ha haK hδ
    ((isBistableReaction_truncatedPolyReaction_iff ha haK).mpr hlam)

/-- Second qualitative conclusion (large steepness, fixed `K ≥ 6`): there exist uniform thresholds
`lamHi > 0` and `deltaHi > 0` such that a moving traveling wave exists for every non-middle
threshold `a` with `2 ≤ a`, `a + 2 ≤ K`, `a ≠ K / 2`, `a ≠ (K + 1) / 2`, every `lam > lamHi`, and
every `δ > deltaHi`. -/
theorem truncatedPoly_uniform_large_lambda_exists_moving {K : ℕ} (hK : 6 ≤ K) :
    ∃ lamHi : ℝ, 0 < lamHi ∧ ∃ deltaHi : ℕ, 0 < deltaHi ∧
      ∀ a : ℕ, 2 ≤ a → a + 2 ≤ K → a ≠ K / 2 → a ≠ (K + 1) / 2 →
        ∀ lam : ℝ, lamHi < lam → ∀ δ : ℕ, deltaHi < δ →
          ∃ N c w, IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w := by
  refine ⟨1, by norm_num, K, by omega, fun a ha haK hmid1 hmid2 lam hlam δ hδ ↦ ?_⟩
  rcases show 2 * a + 2 ≤ K ∨ K + 2 ≤ 2 * a by omega with hleft | hright
  · have hinv : 1 / ((K - a - 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K - a - 1)) (Nat.cast_nonneg _)
    exact truncatedPoly_exists_left_of_large ha haK hleft (lt_of_le_of_lt hinv hlam) (by omega)
  · have hinv : 1 / ((a - 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ a - 1)) (Nat.cast_nonneg _)
    exact truncatedPoly_exists_right_of_large ha haK hright (lt_of_le_of_lt hinv hlam) (by omega)

/-- Third qualitative conclusion (intermediate steepness `K = 20`, `lam = 1 / 50`): at `a = 9`
(close to `K / 2 = 10`) no moving traveling wave exists for any `δ`, whereas at `a = 2` (far from
`K / 2 = 10`) a moving traveling wave exists for every `δ ≥ 5`. -/
theorem truncatedPoly_intermediate_lambda_gap :
    (∀ δ N c w, ¬ IsMovingTravelingWave δ 20 N (truncatedPolyReaction 9 20 (1 / 50)) c w) ∧
      (∀ δ : ℕ, 5 ≤ δ →
        ∃ N c w, IsMovingTravelingWave δ 20 N (truncatedPolyReaction 2 20 (1 / 50)) c w) := by
  constructor
  · intro δ N c w hmov
    have hf := (isBistableReaction_truncatedPolyReaction_iff (a := 9) (K := 20) (lam := 1 / 50)
      (by omega) (by omega)).mpr (by norm_num)
    have hex : ∃ N' w' c',
        IsMovingTravelingWave δ 20 N' (truncatedPolyReaction 9 20 (1 / 50)) c' w' := ⟨N, w, c, hmov⟩
    rw [exists_movingTravelingWave_iff (by omega) hf, exists_leftTravelingWave_iff (by omega) hf,
      exists_rightTravelingWave_iff (by omega) hf] at hex
    rcases hex with ⟨_, p, hap, hpK, _, hfp⟩ | ⟨hK_lt, _⟩
    · have hp10 : p = 10 := by omega
      subst hp10
      have hcoe := coe_truncatedPolyReaction_of_le (a := 9) (K := 20) (lam := 1 / 50)
        (by norm_num) (p := 10) (by omega)
      rw [truncatedPolyInt_of_gt_a (by omega)] at hcoe
      have hce : ⌈(10 : ℝ) + (1 / 50 : ℝ) * 10 * (20 - 10) * (10 - 9)⌉ = 12 := by
        rw [Int.ceil_eq_iff]; norm_num
      simp only [Nat.cast_ofNat, hce] at hcoe; omega
    · omega
  · intro δ hδ
    have hf := (isBistableReaction_truncatedPolyReaction_iff (a := 2) (K := 20) (lam := 1 / 50)
      (by omega) (by omega)).mpr (by norm_num)
    have hex : ∃ N w c,
        IsMovingTravelingWave δ 20 N (truncatedPolyReaction 2 20 (1 / 50)) c w := by
      rw [exists_movingTravelingWave_iff (by omega) hf]
      left
      rw [exists_leftTravelingWave_iff (by omega) hf]
      refine ⟨by omega, 5, by omega, by omega, hδ, ?_⟩
      have hcoe := coe_truncatedPolyReaction_of_le (a := 2) (K := 20) (lam := 1 / 50)
        (by norm_num) (p := 5) (by omega)
      rw [truncatedPolyInt_of_gt_a (by omega)] at hcoe
      have hce : (9 : ℤ) < ⌈(5 : ℝ) + (1 / 50 : ℝ) * 5 * (20 - 5) * (5 - 2)⌉ := by
        rw [Int.lt_ceil]; norm_num
      simp only [Nat.cast_ofNat] at hcoe; omega
    rcases hex with ⟨N, w, c, hw⟩; exact ⟨N, c, w, hw⟩

/-- Fourth qualitative conclusion (small steepness, fixed `K ≥ 4`): there exists a uniform
threshold `lamLo > 0` such that no moving traveling wave exists for any `a` with `2 ≤ a`,
`a + 2 ≤ K`, any `0 ≤ lam < lamLo`, and any `δ : ℕ`. -/
theorem truncatedPoly_uniform_small_lambda_no_moving {K : ℕ} (hK : 4 ≤ K) :
    ∃ lamLo : ℝ, 0 < lamLo ∧ ∀ a : ℕ, 2 ≤ a → a + 2 ≤ K →
      ∀ lam : ℝ, 0 ≤ lam → lam < lamLo →
        ∀ δ N c w, ¬ IsMovingTravelingWave δ K N (truncatedPolyReaction a K lam) c w := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨1 / (K : ℝ) ^ 3, by positivity, fun a ha haK lam hlam0 hlam ↦
    truncatedPoly_no_moving_of_lt_inv_cube ha haK hlam0 hlam⟩

end QualitativeConclusions

end Papers.arxiv_2412_17441
