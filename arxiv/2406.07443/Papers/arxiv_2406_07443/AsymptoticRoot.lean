module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "Constructions of Turán
   systems that are tight up to a multiplicative constant", arXiv:2406.07443,
   https://arxiv.org/abs/2406.07443, DOI: https://doi.org/10.1016/j.aim.2025.110148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Transcendental Root, Optimal Constants, and Asymptotic Bounds for Turán Systems

Real-analytic root theory, optimal constant calculus, concrete numerical feasibility bounds,
and asymptotic estimates for the equation $\mathrm{e}^c = (c + 1)^{R + 1}$ appearing in
Pikhurko's recursive construction of Turán $(n, r + R, r)$-systems
(`main.tex`).

1. **Transcendental root `cZero` and optimal `muOpt`, `betaOpt`**: for every `R ≥ 1`,
   `cZero R = sSup {c : ℝ | Real.exp c = (c + 1) ^ (R + 1)}` is the greatest real root (and unique
   positive root) of `Real.exp c = (c + 1) ^ (R + 1)`, satisfies `(R : ℝ) < cZero R`, separates
   the sub- and super-exponential regimes on `(0, ∞)`, and yields exact feasibility of
   `(betaOpt R, cZero R, muOpt R)` for the general recursive inequality.
2. **Concrete numerical feasibility bounds**: rational certificate
   `(784 / 1000, 289 / 100, 6239 / 1000)` for the `s = r + 1` recursive bound, enclosure
   `2512 / 1000 < cZero 1 < 2513 / 1000` with `muOpt 1 < 4911 / 1000`, and rational certificate
   `(715 / 1000, 251 / 100, 49109 / 10000)` for the `R = 1` asymptotic recursive inequality.
3. **Asymptotic root enclosure and optimal constant growth**: for `R ≥ 3`,
   `R * Real.log R + R * Real.log (Real.log R) < cZero R`, and for sufficiently large `R`,
   `cZero R < R * Real.log R + 2 * R * Real.log (Real.log R)` and
   `muOpt R < R * Real.log R + 3 * R * Real.log (Real.log R)`.

## Main declarations

- `Papers.arxiv_2406_07443.cZero`, `cZero_def`, `cZero_zero`, `isGreatest_root_cZero`,
  `exp_cZero`, `cZero_pos`, `natCast_lt_cZero`, `eq_cZero_of_pos_of_exp_eq`,
  `cZero_lt_iff_pow_lt_exp`, `lt_cZero_iff_exp_lt_pow`, `cZero_le_iff_pow_le_exp`,
  `le_cZero_iff_exp_le_pow`
- `Papers.arxiv_2406_07443.muOpt`, `muOpt_def`, `muOpt_zero`, `muOpt_eq_mul`,
  `muOpt_eq_exp_div`, `muOpt_pos`, `one_lt_muOpt`,
  `Papers.arxiv_2406_07443.betaOpt`, `betaOpt_def`, `betaOpt_zero`, `betaOpt_pos`,
  `betaOpt_lt_one`, `exp_neg_cZero_lt_one_sub_betaOpt_pow`,
  `cZero_div_betaOpt_pow_add_exp_neg_mul_muOpt_eq`,
  `cZero_div_betaOpt_pow_add_exp_neg_mul_muOpt_le`
- `Papers.arxiv_2406_07443.mainPartOne_natFloor_ge`, `mainPartOne_intFloor_ge`,
  `mainPartOne_exp_ineq`, `mainPartOne_params_feasible`
- `Papers.arxiv_2406_07443.cZero_one_gt`, `cZero_one_lt`, `muOpt_one_lt`,
  `mainPartTwo_rational_exp_lt`, `mainPartTwo_rational_ineq`, `mainPartTwo_rational_feasible`
- `Papers.arxiv_2406_07443.natCast_mul_log_add_lt_cZero`, `cZero_lt_of_nine_le_log_log`,
  `muOpt_lt_of_nine_le_log_log`, `eventually_cZero_bounds`, `exists_cZero_bounds`,
  `eventually_muOpt_lt`, `exists_muOpt_lt`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{th:main}` (first part, `main.tex:297-309`) via `\label{lm:main}`:
  `mainPartOne_natFloor_ge`, `mainPartOne_intFloor_ge`, `mainPartOne_exp_ineq`,
  `mainPartOne_params_feasible`.
- `\label{th:New}` (`\label{eq:new}`, proof at `main.tex:380-412`) via `\label{lm:General}`:
  `cZero`, `isGreatest_root_cZero`, `exp_cZero`, `cZero_pos`,
  `natCast_lt_cZero`, `eq_cZero_of_pos_of_exp_eq`, `cZero_lt_iff_pow_lt_exp`,
  `lt_cZero_iff_exp_lt_pow`, `muOpt`, `betaOpt`, `exp_neg_cZero_lt_one_sub_betaOpt_pow`,
  `cZero_div_betaOpt_pow_add_exp_neg_mul_muOpt_eq`,
  `cZero_div_betaOpt_pow_add_exp_neg_mul_muOpt_le`.
- `\label{th:main}` (second part, proof at `main.tex:415-416`): `cZero_one_gt`, `cZero_one_lt`,
  `muOpt_one_lt`, `mainPartTwo_rational_exp_lt`, `mainPartTwo_rational_ineq`,
  `mainPartTwo_rational_feasible`.
- `\label{cr:General}` (`\label{eq:c0}`, proof at `main.tex:421-451`):
  `natCast_mul_log_add_lt_cZero`, `cZero_lt_of_nine_le_log_log`, `muOpt_lt_of_nine_le_log_log`,
  `eventually_cZero_bounds`, `exists_cZero_bounds`, `eventually_muOpt_lt`, `exists_muOpt_lt`.

## Implementation notes

- In `main.tex:435-438`, the lower-bound derivation for `\eqref{eq:c0}` writes
  `c + 1 ≤ e * R * ln R` when bounding `c - (R + 1) * ln(c + 1)` from above (reversing the
  inequality direction on `-(R + 1) * ln(c + 1)`). The statement `\eqref{eq:c0}` itself holds
  without modification; in `natCast_mul_log_add_lt_cZero`, the lower bound is proved cleanly for
  all `R ≥ 3` via `R * ln R < c + 1`, giving `c - (R + 1) * ln(c + 1) < -(ln R + ln ln R) < 0`.
- For `main.tex:415-416`, `cZero_one_gt` and `cZero_one_lt` establish the rational enclosure
  `2512 / 1000 < cZero 1 < 2513 / 1000`, yielding `muOpt 1 < 4911 / 1000` (`muOpt_one_lt`),
  alongside the explicit rational certificate `(715 / 1000, 251 / 100, 49109 / 10000)` in
  `mainPartTwo_rational_feasible`.

## Formalization Notes

None.
-/

public section

open Filter Finset Set

namespace Papers.arxiv_2406_07443

/-! ### 1. Transcendental Root `cZero`, `muOpt`, and `betaOpt` -/

section TranscendentalRoot

/-- The largest real root `c₀(R)` of `Real.exp c = (c + 1) ^ (R + 1)`. -/
noncomputable def cZero (R : ℕ) : ℝ :=
  sSup {c : ℝ | Real.exp c = (c + 1) ^ (R + 1)}

/-- Definitional characterization of `cZero`. -/
theorem cZero_def (R : ℕ) : cZero R = sSup {c : ℝ | Real.exp c = (c + 1) ^ (R + 1)} := by
  rfl

/-- At `R = 0`, the unique real root of `Real.exp c = c + 1` is `0`. -/
@[simp]
theorem cZero_zero : cZero 0 = 0 := by
  have hset : {c : ℝ | Real.exp c = (c + 1) ^ (0 + 1)} = {0} := by
    ext c
    simp only [zero_add, pow_one, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro h
      by_contra hc
      exact (Real.add_one_lt_exp hc).ne' h
    · rintro rfl
      simp
  rw [cZero_def, hset, csSup_singleton]

private noncomputable def rootGap (R : ℕ) (c : ℝ) : ℝ :=
  c - ((R : ℝ) + 1) * Real.log (c + 1)

private lemma rootGap_zero (R : ℕ) : rootGap R 0 = 0 := by
  simp [rootGap]

private lemma pow_succ_eq_exp_mul_log (R : ℕ) {c : ℝ} (hc : -1 < c) :
    (c + 1) ^ (R + 1) = Real.exp (((R : ℝ) + 1) * Real.log (c + 1)) := by
  have hc1 : 0 < c + 1 := by linarith
  have hmul : ((R : ℝ) + 1) * Real.log (c + 1) = ((R + 1 : ℕ) : ℝ) * Real.log (c + 1) := by
    push_cast
    ring
  rw [hmul, Real.exp_nat_mul, Real.exp_log hc1]

private lemma exp_lt_pow_iff_rootGap_neg (R : ℕ) {c : ℝ} (hc : -1 < c) :
    Real.exp c < (c + 1) ^ (R + 1) ↔ rootGap R c < 0 := by
  rw [pow_succ_eq_exp_mul_log R hc, Real.exp_lt_exp, rootGap, sub_lt_zero]

private lemma pow_lt_exp_iff_rootGap_pos (R : ℕ) {c : ℝ} (hc : -1 < c) :
    (c + 1) ^ (R + 1) < Real.exp c ↔ 0 < rootGap R c := by
  rw [pow_succ_eq_exp_mul_log R hc, Real.exp_lt_exp, rootGap, sub_pos]

private lemma exp_eq_pow_iff_rootGap_eq (R : ℕ) {c : ℝ} (hc : -1 < c) :
    Real.exp c = (c + 1) ^ (R + 1) ↔ rootGap R c = 0 := by
  rw [pow_succ_eq_exp_mul_log R hc, Real.exp_eq_exp, rootGap, sub_eq_zero]

private lemma continuousOn_rootGap_nonneg (R : ℕ) :
    ContinuousOn (rootGap R) (Ici (0 : ℝ)) := by
  have hlog : ContinuousOn (fun c : ℝ ↦ Real.log (c + 1)) (Ici (0 : ℝ)) :=
    Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn fun x hx ↦ by
      have hx0 : 0 ≤ x := hx
      exact ne_of_gt (by linarith)
  exact continuousOn_id.sub (continuousOn_const.mul hlog)

private lemma hasDerivAt_rootGap (R : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (rootGap R) (1 - ((R : ℝ) + 1) / (x + 1)) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have hadd : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (1 / (x + 1)) x := hadd.log hx1
  have hsub : HasDerivAt (fun t : ℝ ↦ t - ((R : ℝ) + 1) * Real.log (t + 1))
      (1 - ((R : ℝ) + 1) * (1 / (x + 1))) x :=
    (hasDerivAt_id x).fun_sub (hlog.const_mul ((R : ℝ) + 1))
  change HasDerivAt (fun t : ℝ ↦ t - ((R : ℝ) + 1) * Real.log (t + 1)) _ x
  rwa [← mul_one_div]

private lemma strictAntiOn_rootGap_Icc (R : ℕ) :
    StrictAntiOn (rootGap R) (Icc (0 : ℝ) R) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x ↦ 1 - ((R : ℝ) + 1) / (x + 1))
    (convex_Icc (0 : ℝ) R) ((continuousOn_rootGap_nonneg R).mono Icc_subset_Ici_self)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Icc] at hx
    exact (hasDerivAt_rootGap R (by linarith [hx.1])).hasDerivWithinAt
  · rw [interior_Icc] at hx
    have hx1 : 0 < x + 1 := by linarith [hx.1]
    have hnum : x - (R : ℝ) < 0 := sub_neg.mpr hx.2
    have heq : 1 - ((R : ℝ) + 1) / (x + 1) = (x - (R : ℝ)) / (x + 1) := by
      field_simp
      ring
    rw [heq]
    exact div_neg_of_neg_of_pos hnum hx1

private lemma strictMonoOn_rootGap_Ici (R : ℕ) :
    StrictMonoOn (rootGap R) (Ici (R : ℝ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x ↦ 1 - ((R : ℝ) + 1) / (x + 1))
    (convex_Ici (R : ℝ))
    ((continuousOn_rootGap_nonneg R).mono (Ici_subset_Ici.mpr (Nat.cast_nonneg R)))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ici] at hx
    have hxR : (R : ℝ) < x := hx
    exact (hasDerivAt_rootGap R (by linarith [Nat.cast_nonneg (α := ℝ) R, hxR])).hasDerivWithinAt
  · rw [interior_Ici] at hx
    have hRx : (R : ℝ) < x := hx
    have hx1 : 0 < x + 1 := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have hnum : 0 < x - (R : ℝ) := sub_pos.mpr hRx
    have heq : 1 - ((R : ℝ) + 1) / (x + 1) = (x - (R : ℝ)) / (x + 1) := by
      field_simp
      ring
    rw [heq]
    exact div_pos hnum hx1

private lemma rootGap_upper_witness_pos (R : ℕ) :
    let B : ℝ := 2 * ((R : ℝ) + 1) ^ 2
    (R : ℝ) < B ∧ 0 < rootGap R B := by
  intro B
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hRB : (R : ℝ) < B := by
    have hsq : 1 ≤ ((R : ℝ) + 1) ^ 2 := by nlinarith
    dsimp [B]
    nlinarith
  have ht : (0 : ℝ) < 2 * ((R : ℝ) + 1) := by positivity
  have hexp := Real.sum_le_exp_of_nonneg ht.le 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    at hexp
  norm_num [Nat.factorial_succ, Nat.factorial_zero] at hexp
  have hB_lt : B + 1 < Real.exp (2 * ((R : ℝ) + 1)) := by
    have hsq : (2 * ((R : ℝ) + 1)) ^ 2 / 2 = B := by dsimp [B]; ring
    linarith
  have hpow_lt : (B + 1) ^ (R + 1) < Real.exp B := by
    have hB1 : 0 ≤ B + 1 := by dsimp [B]; positivity
    calc
      (B + 1) ^ (R + 1) < (Real.exp (2 * ((R : ℝ) + 1))) ^ (R + 1) :=
        pow_lt_pow_left₀ hB_lt hB1 (Nat.succ_ne_zero R)
      _ = Real.exp (((R + 1 : ℕ) : ℝ) * (2 * ((R : ℝ) + 1))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp B := by dsimp [B]; push_cast; ring_nf
  exact ⟨hRB, (pow_lt_exp_iff_rootGap_pos R (by linarith)).mp hpow_lt⟩

private lemma exists_pos_root_spec {R : ℕ} (hR : 1 ≤ R) :
    ∃ c₀ : ℝ, (R : ℝ) < c₀ ∧ Real.exp c₀ = (c₀ + 1) ^ (R + 1) ∧
      (∀ c : ℝ, 0 < c → c < c₀ → Real.exp c < (c + 1) ^ (R + 1)) ∧
      (∀ c : ℝ, c₀ < c → (c + 1) ^ (R + 1) < Real.exp c) := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hgapR : rootGap R R < 0 := by
    rw [← rootGap_zero R]
    exact strictAntiOn_rootGap_Icc R (left_mem_Icc.mpr hRpos.le) (right_mem_Icc.mpr hRpos.le) hRpos
  let B : ℝ := 2 * ((R : ℝ) + 1) ^ 2
  obtain ⟨hRB, hgapB⟩ := rootGap_upper_witness_pos R
  have hcont : ContinuousOn (rootGap R) (Icc (R : ℝ) B) :=
    (continuousOn_rootGap_nonneg R).mono (fun x hx ↦ hRpos.le.trans hx.1)
  have hmem : (0 : ℝ) ∈ Icc (rootGap R R) (rootGap R B) := ⟨hgapR.le, hgapB.le⟩
  obtain ⟨c₀, hc₀Icc, hc₀eq⟩ := intermediate_value_Icc hRB.le hcont hmem
  have hRc₀ : (R : ℝ) < c₀ := by
    refine lt_of_le_of_ne hc₀Icc.1 ?_
    intro heq
    rw [heq, hc₀eq] at hgapR
    exact (lt_irrefl (0 : ℝ)) hgapR
  have hexp : Real.exp c₀ = (c₀ + 1) ^ (R + 1) :=
    (exp_eq_pow_iff_rootGap_eq R (by linarith)).mpr hc₀eq
  refine ⟨c₀, hRc₀, hexp, ?_, ?_⟩
  · intro c hc hcc₀
    refine (exp_lt_pow_iff_rootGap_neg R (by linarith)).mpr ?_
    rcases le_or_gt c (R : ℝ) with hcR | hRc
    · rw [← rootGap_zero R]
      exact strictAntiOn_rootGap_Icc R (left_mem_Icc.mpr hRpos.le) ⟨hc.le, hcR⟩ hc
    · rw [← hc₀eq]
      exact strictMonoOn_rootGap_Ici R hRc.le hc₀Icc.1 hcc₀
  · intro c hc₀c
    refine (pow_lt_exp_iff_rootGap_pos R (by linarith)).mpr ?_
    rw [← hc₀eq]
    exact strictMonoOn_rootGap_Ici R hc₀Icc.1 (hRc₀.trans hc₀c).le hc₀c

private lemma cZero_spec {R : ℕ} (hR : 1 ≤ R) :
    (R : ℝ) < cZero R ∧
      IsGreatest {c : ℝ | Real.exp c = (c + 1) ^ (R + 1)} (cZero R) ∧
      (∀ c : ℝ, 0 < c → c < cZero R → Real.exp c < (c + 1) ^ (R + 1)) ∧
      (∀ c : ℝ, cZero R < c → (c + 1) ^ (R + 1) < Real.exp c) := by
  obtain ⟨c₀, hRc₀, hexp, hbelow, habove⟩ := exists_pos_root_spec hR
  have hc₀_pos : 0 < c₀ :=
    lt_trans (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hR)) hRc₀
  have hgreat : IsGreatest {c : ℝ | Real.exp c = (c + 1) ^ (R + 1)} c₀ := by
    refine ⟨hexp, fun c hc ↦ ?_⟩
    rcases le_or_gt c 0 with hc0 | hcpos
    · exact hc0.trans hc₀_pos.le
    · rcases lt_trichotomy c c₀ with hlt | rfl | hgt
      · exact absurd hc (hbelow c hcpos hlt).ne
      · exact le_rfl
      · exact absurd hc (habove c hgt).ne'
  have heq : c₀ = cZero R := by
    rw [cZero_def]
    exact hgreat.csSup_eq.symm
  subst heq
  exact ⟨hRc₀, hgreat, hbelow, habove⟩

/-- For `1 ≤ R`, `cZero R` is the greatest real root of `Real.exp c = (c + 1) ^ (R + 1)`. -/
theorem isGreatest_root_cZero {R : ℕ} (hR : 1 ≤ R) :
    IsGreatest {c : ℝ | Real.exp c = (c + 1) ^ (R + 1)} (cZero R) :=
  (cZero_spec hR).2.1

/-- For `1 ≤ R`, `cZero R` satisfies `Real.exp (cZero R) = (cZero R + 1) ^ (R + 1)`. -/
theorem exp_cZero {R : ℕ} (hR : 1 ≤ R) :
    Real.exp (cZero R) = (cZero R + 1) ^ (R + 1) :=
  (isGreatest_root_cZero hR).1

/-- For `1 ≤ R`, `cZero R` is strictly greater than `(R : ℝ)`. -/
theorem natCast_lt_cZero {R : ℕ} (hR : 1 ≤ R) : (R : ℝ) < cZero R :=
  (cZero_spec hR).1

/-- For `1 ≤ R`, `cZero R` is strictly positive. -/
theorem cZero_pos {R : ℕ} (hR : 1 ≤ R) : 0 < cZero R :=
  lt_of_le_of_lt (Nat.cast_nonneg R) (natCast_lt_cZero hR)

/-- For `1 ≤ R`, `cZero R` is the unique positive root of `Real.exp c = (c + 1) ^ (R + 1)`. -/
theorem eq_cZero_of_pos_of_exp_eq {R : ℕ} (hR : 1 ≤ R) {c : ℝ} (hc : 0 < c)
    (heq : Real.exp c = (c + 1) ^ (R + 1)) : c = cZero R := by
  obtain ⟨_, hgreat, hbelow, habove⟩ := cZero_spec hR
  rcases lt_trichotomy c (cZero R) with hlt | rfl | hgt
  · exact absurd heq (hbelow c hc hlt).ne
  · rfl
  · exact absurd heq (habove c hgt).ne'

/-- On `(0, ∞)` for `1 ≤ R`, `cZero R < c` if and only if `(c + 1) ^ (R + 1) < Real.exp c`. -/
theorem cZero_lt_iff_pow_lt_exp {R : ℕ} (hR : 1 ≤ R) {c : ℝ} (hc : 0 < c) :
    cZero R < c ↔ (c + 1) ^ (R + 1) < Real.exp c := by
  obtain ⟨_, hgreat, hbelow, habove⟩ := cZero_spec hR
  refine ⟨habove c, fun hlt ↦ ?_⟩
  rcases lt_trichotomy c (cZero R) with hc_lt | rfl | hc_gt
  · exact absurd hlt (hbelow c hc hc_lt).asymm
  · exact absurd hgreat.1 hlt.ne'
  · exact hc_gt

/-- On `(0, ∞)` for `1 ≤ R`, `c < cZero R` if and only if `Real.exp c < (c + 1) ^ (R + 1)`. -/
theorem lt_cZero_iff_exp_lt_pow {R : ℕ} (hR : 1 ≤ R) {c : ℝ} (hc : 0 < c) :
    c < cZero R ↔ Real.exp c < (c + 1) ^ (R + 1) := by
  obtain ⟨_, hgreat, hbelow, habove⟩ := cZero_spec hR
  refine ⟨hbelow c hc, fun hlt ↦ ?_⟩
  rcases lt_trichotomy c (cZero R) with hc_lt | rfl | hc_gt
  · exact hc_lt
  · exact absurd hgreat.1 hlt.ne
  · exact absurd hlt (habove c hc_gt).asymm

/-- On `(0, ∞)` for `1 ≤ R`, `cZero R ≤ c` if and only if `(c + 1) ^ (R + 1) ≤ Real.exp c`. -/
theorem cZero_le_iff_pow_le_exp {R : ℕ} (hR : 1 ≤ R) {c : ℝ} (hc : 0 < c) :
    cZero R ≤ c ↔ (c + 1) ^ (R + 1) ≤ Real.exp c := by
  rw [← not_lt, ← not_lt, lt_cZero_iff_exp_lt_pow hR hc]

/-- On `(0, ∞)` for `1 ≤ R`, `c ≤ cZero R` if and only if `Real.exp c ≤ (c + 1) ^ (R + 1)`. -/
theorem le_cZero_iff_exp_le_pow {R : ℕ} (hR : 1 ≤ R) {c : ℝ} (hc : 0 < c) :
    c ≤ cZero R ↔ Real.exp c ≤ (c + 1) ^ (R + 1) := by
  rw [← not_lt, ← not_lt, cZero_lt_iff_pow_lt_exp hR hc]

/-- The optimal constant `μ(R) = (c₀(R) + 1) ^ (R + 1) / c₀(R) ^ R`. -/
noncomputable def muOpt (R : ℕ) : ℝ :=
  (cZero R + 1) ^ (R + 1) / cZero R ^ R

/-- Definitional characterization of `muOpt`. -/
theorem muOpt_def (R : ℕ) : muOpt R = (cZero R + 1) ^ (R + 1) / cZero R ^ R := by
  rfl

/-- At `R = 0`, `muOpt 0 = 1`. -/
@[simp]
theorem muOpt_zero : muOpt 0 = 1 := by
  simp [muOpt_def]

/-- The optimal split ratio `β(R) = c₀(R) / (c₀(R) + 1)`. -/
noncomputable def betaOpt (R : ℕ) : ℝ :=
  cZero R / (cZero R + 1)

/-- Definitional characterization of `betaOpt`. -/
theorem betaOpt_def (R : ℕ) : betaOpt R = cZero R / (cZero R + 1) := by
  rfl

/-- At `R = 0`, `betaOpt 0 = 0`. -/
@[simp]
theorem betaOpt_zero : betaOpt 0 = 0 := by
  simp [betaOpt_def]

/-- For `1 ≤ R`, `betaOpt R` is strictly positive. -/
theorem betaOpt_pos {R : ℕ} (hR : 1 ≤ R) : 0 < betaOpt R := by
  rw [betaOpt_def]
  have hc := cZero_pos hR
  positivity

/-- For `1 ≤ R`, `betaOpt R` is strictly less than `1`. -/
theorem betaOpt_lt_one {R : ℕ} (hR : 1 ≤ R) : betaOpt R < 1 := by
  rw [betaOpt_def]
  have hc := cZero_pos hR
  rw [div_lt_one (by linarith)]
  linarith

/-- For `1 ≤ R`, `muOpt R` is strictly positive. -/
theorem muOpt_pos {R : ℕ} (hR : 1 ≤ R) : 0 < muOpt R := by
  rw [muOpt_def]
  have hc := cZero_pos hR
  positivity

/-- For `1 ≤ R`, `muOpt R` is strictly greater than `1`. -/
theorem one_lt_muOpt {R : ℕ} (hR : 1 ≤ R) : 1 < muOpt R := by
  rw [muOpt_def]
  have hc := cZero_pos hR
  have hpow : cZero R ^ R < (cZero R + 1) ^ (R + 1) := by
    calc
      cZero R ^ R < (cZero R + 1) ^ R :=
        pow_lt_pow_left₀ (by linarith) hc.le (by omega)
      _ ≤ (cZero R + 1) ^ (R + 1) :=
        pow_le_pow_right₀ (by linarith) (Nat.le_succ R)
  exact (one_lt_div (pow_pos hc R)).mpr hpow

/-- Product form `muOpt R = (c₀(R) + 1) * (1 + 1 / c₀(R)) ^ R` for `1 ≤ R`. -/
theorem muOpt_eq_mul {R : ℕ} (hR : 1 ≤ R) :
    muOpt R = (cZero R + 1) * (1 + 1 / cZero R) ^ R := by
  have hc := (cZero_pos hR).ne'
  rw [muOpt_def, pow_succ', mul_div_assoc]
  congr 1
  rw [← div_pow]
  congr 1
  field_simp

/-- Exponential form `muOpt R = Real.exp (cZero R) / cZero R ^ R` for `1 ≤ R`. -/
theorem muOpt_eq_exp_div {R : ℕ} (hR : 1 ≤ R) :
    muOpt R = Real.exp (cZero R) / cZero R ^ R := by
  rw [muOpt_def, exp_cZero hR]

/-- For `1 ≤ R`, the optimal parameters satisfy `Real.exp (-cZero R) < (1 - betaOpt R) ^ R`. -/
theorem exp_neg_cZero_lt_one_sub_betaOpt_pow {R : ℕ} (hR : 1 ≤ R) :
    Real.exp (-cZero R) < (1 - betaOpt R) ^ R := by
  have hc := cZero_pos hR
  have h1c : 0 < cZero R + 1 := by linarith
  have hsub : 1 - betaOpt R = (cZero R + 1)⁻¹ := by
    rw [betaOpt_def]
    field_simp
    ring
  rw [Real.exp_neg, exp_cZero hR, hsub, inv_pow, inv_lt_inv₀ (pow_pos h1c (R + 1)) (pow_pos h1c R)]
  rw [pow_succ']
  exact lt_mul_of_one_lt_left (pow_pos h1c R) (by linarith)

/-- For `1 ≤ R`, `(betaOpt R, cZero R, muOpt R)` attains equality in the recursive constraint. -/
theorem cZero_div_betaOpt_pow_add_exp_neg_mul_muOpt_eq {R : ℕ} (hR : 1 ≤ R) :
    cZero R / betaOpt R ^ R + Real.exp (-cZero R) * muOpt R / (1 - betaOpt R) ^ R = muOpt R := by
  have hc : cZero R ≠ 0 := (cZero_pos hR).ne'
  have hc1 : cZero R + 1 ≠ 0 := by linarith [cZero_pos hR]
  have hsub : 1 - betaOpt R = (cZero R + 1)⁻¹ := by
    rw [betaOpt_def]
    field_simp
    ring
  rw [hsub, betaOpt_def, muOpt_def, Real.exp_neg, exp_cZero hR, div_pow, inv_pow]
  field_simp
  exact (pow_succ' _ _).symm

/-- For `1 ≤ R`, `(betaOpt R, cZero R, muOpt R)` satisfies the general recursive inequality. -/
theorem cZero_div_betaOpt_pow_add_exp_neg_mul_muOpt_le {R : ℕ} (hR : 1 ≤ R) :
    cZero R / betaOpt R ^ R + Real.exp (-cZero R) * muOpt R / (1 - betaOpt R) ^ R ≤ muOpt R :=
  (cZero_div_betaOpt_pow_add_exp_neg_mul_muOpt_eq hR).le

end TranscendentalRoot

/-! ### 2. Concrete Numerical Feasibility Bounds -/

section ConcreteNumerical

/-- `⌊(784 / 1000) * (6239 / 1000)⌋₊` is at least `289 / 100`. -/
theorem mainPartOne_natFloor_ge :
    (289 / 100 : ℝ) ≤ (⌊(784 / 1000 : ℝ) * (6239 / 1000 : ℝ)⌋₊ : ℝ) := by
  have hfl : (4 : ℕ) ≤ ⌊(784 / 1000 : ℝ) * (6239 / 1000 : ℝ)⌋₊ :=
    Nat.le_floor (by norm_num)
  have hflR : (4 : ℝ) ≤ (⌊(784 / 1000 : ℝ) * (6239 / 1000 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hfl
  linarith

/-- `⌊(784 / 1000) * (6239 / 1000)⌋` is at least `289 / 100`. -/
theorem mainPartOne_intFloor_ge :
    (289 / 100 : ℝ) ≤ (⌊(784 / 1000 : ℝ) * (6239 / 1000 : ℝ)⌋ : ℝ) := by
  have hfl : (4 : ℤ) ≤ ⌊(784 / 1000 : ℝ) * (6239 / 1000 : ℝ)⌋ :=
    Int.le_floor.mpr (by norm_num)
  have hflR : (4 : ℝ) ≤ (⌊(784 / 1000 : ℝ) * (6239 / 1000 : ℝ)⌋ : ℝ) := by exact_mod_cast hfl
  linarith

/-- The exponential inequality holds at `(β, c, μ) = (784 / 1000, 289 / 100, 6239 / 1000)`. -/
theorem mainPartOne_exp_ineq :
    (289 / 100 : ℝ) / ((784 / 1000 : ℝ) * (6239 / 1000 : ℝ) - 1) +
      Real.exp (-(289 / 100 : ℝ)) / (1 - (784 / 1000 : ℝ)) ≤ 1 := by
  have hsum : (17992 : ℝ) / 1000 ≤ ∑ i ∈ range 12, (289 / 100 : ℝ) ^ i / Nat.factorial i := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.factorial_zero]
  have hexp_ge : (17992 : ℝ) / 1000 ≤ Real.exp (289 / 100 : ℝ) :=
    hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  have hexp_neg_le : Real.exp (-(289 / 100 : ℝ)) ≤ 1000 / 17992 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hexp_ge)
  calc
    (289 / 100 : ℝ) / ((784 / 1000 : ℝ) * (6239 / 1000 : ℝ) - 1) +
        Real.exp (-(289 / 100 : ℝ)) / (1 - (784 / 1000 : ℝ))
        ≤ (289 / 100 : ℝ) / ((784 / 1000 : ℝ) * (6239 / 1000 : ℝ) - 1) +
          (1000 / 17992 : ℝ) / (1 - (784 / 1000 : ℝ)) := by
      gcongr
    _ ≤ 1 := by norm_num

/-- All hypotheses of the `s = r + 1` recursive construction hold at
`(784 / 1000, 289 / 100, 6239 / 1000)`. -/
theorem mainPartOne_params_feasible :
    0 < (784 / 1000 : ℝ) ∧ (784 / 1000 : ℝ) < 1 ∧
      1 < (289 / 100 : ℝ) ∧ 1 < (6239 / 1000 : ℝ) ∧
      (289 / 100 : ℝ) ≤ (⌊(784 / 1000 : ℝ) * (6239 / 1000 : ℝ)⌋₊ : ℝ) ∧
      (289 / 100 : ℝ) ≤ (⌊(784 / 1000 : ℝ) * (6239 / 1000 : ℝ)⌋ : ℝ) ∧
      (289 / 100 : ℝ) / ((784 / 1000 : ℝ) * (6239 / 1000 : ℝ) - 1) +
        Real.exp (-(289 / 100 : ℝ)) / (1 - (784 / 1000 : ℝ)) ≤ 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    mainPartOne_natFloor_ge, mainPartOne_intFloor_ge, mainPartOne_exp_ineq⟩

/-- Lower enclosure `2512 / 1000 < cZero 1`. -/
theorem cZero_one_gt : (2512 / 1000 : ℝ) < cZero 1 := by
  refine (lt_cZero_iff_exp_lt_pow (le_refl 1) (by norm_num)).mpr ?_
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have htail := Real.exp_bound' (x := (512 / 1000 : ℝ)) (by norm_num) (by norm_num) (n := 5)
    (by decide)
  have htail_num : Real.exp (512 / 1000 : ℝ) ≤ 1669 / 1000 := by
    have hpoly : (∑ m ∈ range 5, (512 / 1000 : ℝ) ^ m / m.factorial) +
        (512 / 1000 : ℝ) ^ 5 * (5 + 1) / (Nat.factorial 5 * 5) ≤ 1669 / 1000 := by
      norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.factorial_zero]
    exact htail.trans hpoly
  have hsplit : Real.exp (2512 / 1000 : ℝ) = Real.exp 1 ^ 2 * Real.exp (512 / 1000 : ℝ) := by
    rw [show (2512 / 1000 : ℝ) = (2 : ℕ) * 1 + 512 / 1000 by norm_num, Real.exp_add,
      Real.exp_nat_mul]
  have hexp_lt : Real.exp (2512 / 1000 : ℝ) < (2.7182818286 : ℝ) ^ 2 * (1669 / 1000) := by
    rw [hsplit]
    have hsq : Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le two_ne_zero
    calc
      Real.exp 1 ^ 2 * Real.exp (512 / 1000 : ℝ)
          < (2.7182818286 : ℝ) ^ 2 * Real.exp (512 / 1000 : ℝ) :=
        mul_lt_mul_of_pos_right hsq (Real.exp_pos _)
      _ ≤ (2.7182818286 : ℝ) ^ 2 * (1669 / 1000) :=
        mul_le_mul_of_nonneg_left htail_num (by norm_num)
  have hpow : ((2.7182818286 : ℝ) ^ 2 * (1669 / 1000)) < (2512 / 1000 + 1 : ℝ) ^ (1 + 1) := by
    norm_num
  exact hexp_lt.trans hpow

/-- Upper enclosure `cZero 1 < 2513 / 1000`. -/
theorem cZero_one_lt : cZero 1 < (2513 / 1000 : ℝ) := by
  refine (cZero_lt_iff_pow_lt_exp (le_refl 1) (by norm_num)).mpr ?_
  have hsum : (123415 : ℝ) / 10000 ≤ ∑ i ∈ range 12, (2513 / 1000 : ℝ) ^ i / Nat.factorial i := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.factorial_zero]
  have hexp_ge : (123415 : ℝ) / 10000 ≤ Real.exp (2513 / 1000 : ℝ) :=
    hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  have hpow : (2513 / 1000 + 1 : ℝ) ^ (1 + 1) < 123415 / 10000 := by norm_num
  exact hpow.trans_le hexp_ge

/-- At `R = 1`, the optimal constant satisfies `muOpt 1 < 4911 / 1000`. -/
theorem muOpt_one_lt : muOpt 1 < (4911 / 1000 : ℝ) := by
  have h1c : 1 < cZero 1 := by exact_mod_cast natCast_lt_cZero (le_refl 1)
  have hc_lt : cZero 1 < 2513 / 1000 := cZero_one_lt
  have hc_pos : 0 < cZero 1 := lt_trans zero_lt_one h1c
  have hmono : (cZero 1 + 1) ^ 2 / cZero 1 < (2513 / 1000 + 1 : ℝ) ^ 2 / (2513 / 1000) := by
    have hdiff : (2513 / 1000 + 1 : ℝ) ^ 2 / (2513 / 1000) - (cZero 1 + 1) ^ 2 / cZero 1 =
        (2513 / 1000 - cZero 1) * (2513 / 1000 * cZero 1 - 1) / (2513 / 1000 * cZero 1) := by
      field_simp
      ring
    rw [← sub_pos, hdiff]
    have hnum1 : 0 < 2513 / 1000 - cZero 1 := sub_pos.mpr hc_lt
    have hnum2 : 0 < 2513 / 1000 * cZero 1 - 1 := by nlinarith
    positivity
  have hnum : (2513 / 1000 + 1 : ℝ) ^ 2 / (2513 / 1000) < 4911 / 1000 := by norm_num
  rw [muOpt_def, show 1 + 1 = 2 by rfl, pow_one]
  exact hmono.trans hnum

/-- Exponential constraint for `(β, c) = (715 / 1000, 251 / 100)` at `R = 1`. -/
theorem mainPartTwo_rational_exp_lt :
    Real.exp (-(251 / 100 : ℝ)) < (1 - (715 / 1000 : ℝ)) ^ 1 := by
  have hexp_ge : 1 + (251 / 100 : ℝ) < Real.exp (251 / 100 : ℝ) := by
    linarith [Real.add_one_lt_exp (show (251 / 100 : ℝ) ≠ 0 by norm_num)]
  have hexp_neg : Real.exp (-(251 / 100 : ℝ)) < (351 / 100 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  linarith [show (351 / 100 : ℝ)⁻¹ < (1 - 715 / 1000 : ℝ) ^ 1 by norm_num]

/-- Main recursive inequality for `(β, c, μ₀) = (715 / 1000, 251 / 100, 49109 / 10000)` at
`R = 1`. -/
theorem mainPartTwo_rational_ineq :
    (251 / 100 : ℝ) / (715 / 1000 : ℝ) ^ 1 +
      Real.exp (-(251 / 100 : ℝ)) * (49109 / 10000 : ℝ) / (1 - (715 / 1000 : ℝ)) ^ 1 ≤
        (49109 / 10000 : ℝ) := by
  have hsum : (123047 : ℝ) / 10000 ≤ ∑ i ∈ range 12, (251 / 100 : ℝ) ^ i / Nat.factorial i := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ, Nat.factorial_zero]
  have hexp_ge : (123047 : ℝ) / 10000 ≤ Real.exp (251 / 100 : ℝ) :=
    hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  have hexp_neg_le : Real.exp (-(251 / 100 : ℝ)) ≤ 10000 / 123047 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hexp_ge)
  calc
    (251 / 100 : ℝ) / (715 / 1000 : ℝ) ^ 1 +
        Real.exp (-(251 / 100 : ℝ)) * (49109 / 10000 : ℝ) / (1 - (715 / 1000 : ℝ)) ^ 1
        ≤ (251 / 100 : ℝ) / (715 / 1000 : ℝ) ^ 1 +
          (10000 / 123047 : ℝ) * (49109 / 10000 : ℝ) / (1 - (715 / 1000 : ℝ)) ^ 1 := by
      gcongr
    _ ≤ (49109 / 10000 : ℝ) := by norm_num

/-- Complete rational feasibility certificate for `R = 1` with
`μ₀ = 49109 / 10000 < 4911 / 1000`. -/
theorem mainPartTwo_rational_feasible :
    0 < (715 / 1000 : ℝ) ∧ (715 / 1000 : ℝ) < 1 ∧
      0 < (251 / 100 : ℝ) ∧ 0 < (49109 / 10000 : ℝ) ∧ (49109 / 10000 : ℝ) < (4911 / 1000 : ℝ) ∧
      Real.exp (-(251 / 100 : ℝ)) < (1 - (715 / 1000 : ℝ)) ^ 1 ∧
      (251 / 100 : ℝ) / (715 / 1000 : ℝ) ^ 1 +
        Real.exp (-(251 / 100 : ℝ)) * (49109 / 10000 : ℝ) / (1 - (715 / 1000 : ℝ)) ^ 1 ≤
          (49109 / 10000 : ℝ) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    mainPartTwo_rational_exp_lt, mainPartTwo_rational_ineq⟩

end ConcreteNumerical

/-! ### 3. Asymptotic Root Enclosure and Growth of `muOpt` -/

section AsymptoticBounds

private lemma one_lt_log_of_three_le {R : ℕ} (hR : 3 ≤ R) : 1 < Real.log (R : ℝ) := by
  have h3R : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog3 : (1 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  exact hlog3.trans_le (Real.log_le_log (by norm_num) h3R)

/-- Lower asymptotic enclosure `R * Real.log R + R * Real.log (Real.log R) < cZero R` for all
`R ≥ 3`. -/
theorem natCast_mul_log_add_lt_cZero {R : ℕ} (hR : 3 ≤ R) :
    (R : ℝ) * Real.log R + R * Real.log (Real.log R) < cZero R := by
  have hR1 : 1 ≤ R := le_trans (by omega) hR
  have hRpos : (0 : ℝ) < R := by positivity
  have hL1 : 1 < Real.log (R : ℝ) := one_lt_log_of_three_le hR
  have hLpos : 0 < Real.log (R : ℝ) := zero_lt_one.trans hL1
  have hLLpos : 0 < Real.log (Real.log (R : ℝ)) := Real.log_pos hL1
  have hRLLpos : 0 < (R : ℝ) * Real.log (Real.log R) := mul_pos hRpos hLLpos
  let c₁ : ℝ := (R : ℝ) * Real.log R + R * Real.log (Real.log R)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hRL_lt : (R : ℝ) * Real.log R < c₁ + 1 := by dsimp [c₁]; linarith
  have hlog_c₁ : Real.log (R : ℝ) + Real.log (Real.log R) < Real.log (c₁ + 1) := by
    rw [← Real.log_mul hRpos.ne' hLpos.ne']
    exact Real.log_lt_log (mul_pos hRpos hLpos) hRL_lt
  have hgap : rootGap R c₁ < 0 := by
    have hmul : ((R : ℝ) + 1) * (Real.log (R : ℝ) + Real.log (Real.log R)) <
        ((R : ℝ) + 1) * Real.log (c₁ + 1) :=
      mul_lt_mul_of_pos_left hlog_c₁ (by positivity)
    have hid : ((R : ℝ) + 1) * (Real.log (R : ℝ) + Real.log (Real.log R)) =
        c₁ + (Real.log (R : ℝ) + Real.log (Real.log R)) := by
      dsimp [c₁]; ring
    dsimp [rootGap]
    linarith
  exact (lt_cZero_iff_exp_lt_pow hR1 hc₁_pos).mpr
    ((exp_lt_pow_iff_rootGap_neg R (by linarith)).mpr hgap)

/-- Upper asymptotic enclosure `cZero R < R * Real.log R + 2 * R * Real.log (Real.log R)`
whenever `3 ≤ R` and `9 ≤ Real.log (Real.log R)`. -/
theorem cZero_lt_of_nine_le_log_log {R : ℕ} (hR : 3 ≤ R)
    (hLL : 9 ≤ Real.log (Real.log (R : ℝ))) :
    cZero R < (R : ℝ) * Real.log R + 2 * R * Real.log (Real.log R) := by
  have hR1 : 1 ≤ R := le_trans (by omega) hR
  have hR3 : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hL1 : 1 < Real.log (R : ℝ) := one_lt_log_of_three_le hR
  have hLpos : 0 < Real.log (R : ℝ) := zero_lt_one.trans hL1
  have hLL_le_sub : Real.log (Real.log (R : ℝ)) ≤ Real.log (R : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hLpos
  have hL_ge : (10 : ℝ) ≤ Real.log (R : ℝ) := by linarith
  have hL_lt_R : Real.log (R : ℝ) < R := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < R by linarith)]
  have hLL_lt_half : Real.log (Real.log (R : ℝ)) < Real.log (R : ℝ) / 2 := by
    have hlog2 : Real.log 2 < 1 := Real.log_lt_iff_lt_exp zero_lt_two |>.mpr (by
      simpa using Real.exp_one_gt_two)
    have hhalf : Real.log (Real.log (R : ℝ) / 2) ≤ Real.log (R : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hsplit : Real.log (Real.log (R : ℝ)) = Real.log 2 + Real.log (Real.log (R : ℝ) / 2) := by
      rw [← Real.log_mul two_ne_zero (by linarith)]
      ring_nf
    linarith
  let c₂ : ℝ := (R : ℝ) * Real.log R + 2 * R * Real.log (Real.log R)
  have hc₂_pos : 0 < c₂ := by
    dsimp [c₂]
    have hRpos : (0 : ℝ) < R := by linarith
    nlinarith
  have hc₂_ub : c₂ + 1 < Real.exp 1 * R * Real.log (R : ℝ) := by
    have hRL_ge : (30 : ℝ) ≤ (R : ℝ) * Real.log R := by nlinarith
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2LL : 2 * (R : ℝ) * Real.log (Real.log R) < (R : ℝ) * Real.log R := by nlinarith
    have he_mul : (2.7 : ℝ) * (R : ℝ) * Real.log R < Real.exp 1 * R * Real.log R := by
      have hpos : 0 < (R : ℝ) * Real.log R := by linarith
      nlinarith
    dsimp [c₂]
    linarith
  have hlog_c₂ : Real.log (c₂ + 1) < 1 + Real.log (R : ℝ) + Real.log (Real.log R) := by
    have hpos_rhs : 0 < Real.exp 1 * R * Real.log (R : ℝ) := by positivity
    have hlt := Real.log_lt_log (by linarith) hc₂_ub
    rwa [Real.log_mul (mul_pos (Real.exp_pos 1) (by linarith)).ne' hLpos.ne',
      Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp] at hlt
  have hgap : 0 < rootGap R c₂ := by
    have hmul : ((R : ℝ) + 1) * Real.log (c₂ + 1) <
        ((R : ℝ) + 1) * (1 + Real.log (R : ℝ) + Real.log (Real.log R)) :=
      mul_lt_mul_of_pos_left hlog_c₂ (by positivity)
    have hid : c₂ - ((R : ℝ) + 1) * (1 + Real.log (R : ℝ) + Real.log (Real.log R)) =
        (R : ℝ) * Real.log (Real.log R) - (R + Real.log (R : ℝ) + Real.log (Real.log R) + 1) := by
      dsimp [c₂]; ring
    have hRLL_ge : 9 * (R : ℝ) ≤ (R : ℝ) * Real.log (Real.log R) := by nlinarith
    have hrem_lt : (R : ℝ) + Real.log (R : ℝ) + Real.log (Real.log R) + 1 < 4 * R := by linarith
    dsimp [rootGap]
    linarith
  exact (cZero_lt_iff_pow_lt_exp hR1 hc₂_pos).mpr
    ((pow_lt_exp_iff_rootGap_pos R (by linarith)).mpr hgap)

/-- Upper bound `muOpt R < R * Real.log R + 3 * R * Real.log (Real.log R)` whenever `3 ≤ R` and
`9 ≤ Real.log (Real.log R)`. -/
theorem muOpt_lt_of_nine_le_log_log {R : ℕ} (hR : 3 ≤ R)
    (hLL : 9 ≤ Real.log (Real.log (R : ℝ))) :
    muOpt R < (R : ℝ) * Real.log R + 3 * R * Real.log (Real.log R) := by
  have hR1 : 1 ≤ R := le_trans (by omega) hR
  have hR3 : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hL1 : 1 < Real.log (R : ℝ) := one_lt_log_of_three_le hR
  have hLpos : 0 < Real.log (R : ℝ) := zero_lt_one.trans hL1
  have hLL_le_sub : Real.log (Real.log (R : ℝ)) ≤ Real.log (R : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hLpos
  have hLL_lt_L : Real.log (Real.log (R : ℝ)) < Real.log (R : ℝ) := by linarith
  have hL_ge : (10 : ℝ) ≤ Real.log (R : ℝ) := by linarith
  let L : ℝ := Real.log (R : ℝ)
  let LL : ℝ := Real.log L
  let c₁ : ℝ := (R : ℝ) * L + R * LL
  let c₂ : ℝ := (R : ℝ) * L + 2 * R * LL
  have hc₁_lt : c₁ < cZero R := natCast_mul_log_add_lt_cZero hR
  have hc₂_gt : cZero R < c₂ := cZero_lt_of_nine_le_log_log hR hLL
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₀_pos : 0 < cZero R := cZero_pos hR1
  have hbase_lt : 1 + 1 / cZero R < 1 + 1 / c₁ := by
    linarith [one_div_lt_one_div_of_lt hc₁_pos hc₁_lt]
  have hpow_lt : (1 + 1 / cZero R) ^ R < (1 + 1 / c₁) ^ R :=
    pow_lt_pow_left₀ hbase_lt (by positivity) (by omega)
  have hmu_lt : muOpt R < (c₂ + 1) * (1 + 1 / c₁) ^ R := by
    rw [muOpt_eq_mul hR1]
    exact mul_lt_mul'' (by linarith) hpow_lt (by positivity) (by positivity)
  have hpow_exp : (1 + 1 / c₁) ^ R ≤ Real.exp (1 / L) := by
    have hadd : 1 + 1 / c₁ ≤ Real.exp (1 / c₁) := by
      simpa [add_comm] using Real.add_one_le_exp (1 / c₁)
    have hrpow : (1 + 1 / c₁) ^ R ≤ Real.exp ((R : ℝ) * (1 / c₁)) := by
      calc
        (1 + 1 / c₁) ^ R ≤ (Real.exp (1 / c₁)) ^ R :=
          pow_le_pow_left₀ (by positivity) hadd R
        _ = Real.exp ((R : ℝ) * (1 / c₁)) := (Real.exp_nat_mul _ _).symm
    have hRdiv : (R : ℝ) * (1 / c₁) ≤ 1 / L := by
      have hRL_le_c₁ : (R : ℝ) * L ≤ c₁ := by dsimp [c₁]; nlinarith
      rw [mul_one_div, div_le_div_iff₀ hc₁_pos hLpos]
      nlinarith
    exact hrpow.trans (Real.exp_le_exp.mpr hRdiv)
  have hexp_le : Real.exp (1 / L) ≤ 1 + 2 / L := by
    have hsub : 1 - 1 / L ≤ Real.exp (-(1 / L)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / L))
    have h1L_pos : 0 < 1 - 1 / L := by
      rw [sub_pos, div_lt_one hLpos]
      linarith
    have hexp_inv : Real.exp (1 / L) ≤ (1 - 1 / L)⁻¹ := by
      rw [← inv_inv (Real.exp (1 / L)), ← Real.exp_neg]
      exact inv_anti₀ h1L_pos hsub
    have hrat : (1 - 1 / L)⁻¹ ≤ 1 + 2 / L := by
      rw [inv_le_iff_one_le_mul₀ h1L_pos]
      have h2L : 2 / L ≤ 1 := (div_le_one hLpos).mpr (by linarith)
      calc
        (1 : ℝ) ≤ 1 + (1 - 2 / L) / L :=
          le_add_of_nonneg_right (div_nonneg (by linarith) hLpos.le)
        _ = (1 + 2 / L) * (1 - 1 / L) := by ring
    exact hexp_inv.trans hrat
  have hprod_lt : (c₂ + 1) * (1 + 2 / L) < (R : ℝ) * L + 3 * R * LL := by
    have hLL_div : LL / L < 1 := (div_lt_one hLpos).mpr hLL_lt_L
    have h4R : 4 * (R : ℝ) * (LL / L) < 4 * R := by nlinarith
    have h2L : 2 / L < 1 := (div_lt_one hLpos).mpr (by linarith)
    have hRLL_ge : 9 * (R : ℝ) ≤ (R : ℝ) * LL := by nlinarith
    have hmul_id : (c₂ + 1) * (1 + 2 / L) =
        (R : ℝ) * L + 2 * R * LL + 1 + 2 * R + 4 * R * (LL / L) + 2 / L := by
      dsimp [c₂]
      calc
        ((R : ℝ) * L + 2 * R * LL + 1) * (1 + 2 / L)
            = (R : ℝ) * L + 2 * R * LL + 1 + 2 * R * (L / L) + 4 * R * (LL / L) + 2 / L := by
              ring
        _ = (R : ℝ) * L + 2 * R * LL + 1 + 2 * R + 4 * R * (LL / L) + 2 / L := by
              rw [div_self hLpos.ne', mul_one]
    linarith
  have hchain : (c₂ + 1) * (1 + 1 / c₁) ^ R ≤ (c₂ + 1) * (1 + 2 / L) :=
    mul_le_mul_of_nonneg_left (hpow_exp.trans hexp_le) (by dsimp [c₂]; positivity)
  exact (hmu_lt.trans_le hchain).trans hprod_lt

private lemma eventually_three_le_and_nine_le_log_log :
    ∀ᶠ R : ℕ in Filter.atTop, 3 ≤ R ∧ 9 ≤ Real.log (Real.log (R : ℝ)) := by
  have hlog : Tendsto (fun R : ℕ ↦ Real.log (R : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun R : ℕ ↦ Real.log (Real.log (R : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  exact (Filter.eventually_ge_atTop 3).and (hloglog.eventually_ge_atTop 9)

/-- Eventually as `R → ∞`, `cZero R` lies in
`(R * log R + R * log (log R), R * log R + 2 * R * log (log R))`. -/
theorem eventually_cZero_bounds :
    ∀ᶠ R : ℕ in Filter.atTop,
      (R : ℝ) * Real.log R + R * Real.log (Real.log R) < cZero R ∧
        cZero R < (R : ℝ) * Real.log R + 2 * R * Real.log (Real.log R) :=
  eventually_three_le_and_nine_le_log_log.mono fun R hR ↦
    ⟨natCast_mul_log_add_lt_cZero (R := R) hR.1, cZero_lt_of_nine_le_log_log hR.1 hR.2⟩

/-- There exists `R₀ ≥ 3` such that for all `R ≥ R₀`, `cZero R` lies in
`(R * log R + R * log (log R), R * log R + 2 * R * log (log R))`. -/
theorem exists_cZero_bounds :
    ∃ R₀ : ℕ, 3 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      (R : ℝ) * Real.log R + R * Real.log (Real.log R) < cZero R ∧
        cZero R < (R : ℝ) * Real.log R + 2 * R * Real.log (Real.log R) := by
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    (eventually_three_le_and_nine_le_log_log.and eventually_cZero_bounds)
  exact ⟨R₀, (hR₀ R₀ le_rfl).1.1, fun R hR ↦ (hR₀ R hR).2⟩

/-- Eventually as `R → ∞`, `muOpt R < R * Real.log R + 3 * R * Real.log (Real.log R)`. -/
theorem eventually_muOpt_lt :
    ∀ᶠ R : ℕ in Filter.atTop,
      muOpt R < (R : ℝ) * Real.log R + 3 * R * Real.log (Real.log R) :=
  eventually_three_le_and_nine_le_log_log.mono fun R hR ↦
    muOpt_lt_of_nine_le_log_log (R := R) hR.1 hR.2

/-- There exists `R₀ ≥ 3` such that for all `R ≥ R₀`,
`muOpt R < R * Real.log R + 3 * R * Real.log (Real.log R)`. -/
theorem exists_muOpt_lt :
    ∃ R₀ : ℕ, 3 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      muOpt R < (R : ℝ) * Real.log R + 3 * R * Real.log (Real.log R) := by
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    (eventually_three_le_and_nine_le_log_log.and eventually_muOpt_lt)
  exact ⟨R₀, (hR₀ R₀ le_rfl).1.1, fun R hR ↦ (hR₀ R hR).2⟩

end AsymptoticBounds

end Papers.arxiv_2406_07443
