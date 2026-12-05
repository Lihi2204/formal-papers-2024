module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Masáková, Edita Pelantová,
   "Periodicity and pure periodicity in alternate base systems", arXiv:2402.01367v1,
   https://arxiv.org/abs/2402.01367v1, DOI: https://doi.org/10.1007/s40993-024-00542-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01367.AlternateBase
public import Papers.arxiv_2402_01367.QuadraticRewriting

import Papers.arxiv_2402_01367.PisotPeriodicity

/-!
# Rényi and Alternate Expansions of `1`, Schmidt Pure Periodicity, and `(F)` for $\delta_m$

This module formalizes the greedy and quasigreedy expansions of `1` in Rényi base
`![quadPisotDelta m]`, `quadAltBase m`, and `altShift (quadAltBase m) 1`
(`\eqref{eq:rozvojejednicekpriklad}`), together with Schmidt pure periodicity (`γ = 1`) and the
Frougny–Solomyak finiteness property `(F)` for `![quadPisotDelta m]` in Section 6
(`\label{sec:example}`) of `main.tex` (`arXiv:2402.01367`).

## Main declarations

* `Papers.«arxiv-2402.01367».isAlternateBase_singleton_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».altProd_singleton_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».greedyDigit_singleton_quadPisotDelta_one`,
  `Papers.«arxiv-2402.01367».quasiGreedyOne_singleton_quadPisotDelta`
* `Papers.«arxiv-2402.01367».isAlternateBase_quadAltBase`,
  `Papers.«arxiv-2402.01367».altProd_quadAltBase`,
  `Papers.«arxiv-2402.01367».greedyDigit_quadAltBase_one`,
  `Papers.«arxiv-2402.01367».greedyDigit_altShift_quadAltBase_one`,
  `Papers.«arxiv-2402.01367».quasiGreedyOne_quadAltBase`,
  `Papers.«arxiv-2402.01367».quasiGreedyOne_altShift_quadAltBase`
* `Papers.«arxiv-2402.01367».isPurelyPeriodicSeq_singleton_quadPisotDelta_of_rat`,
  `Papers.«arxiv-2402.01367».hasPurePeriodicity_singleton_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».purePeriodicitySup_singleton_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».hasFinitenessProperty_singleton_quadPisotDelta`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Section 6 (`\label{sec:example}`),
  Equation (`\eqref{eq:rozvojejednicekpriklad}`), and Proposition 14 (`\label{pro:gama1}`):
  `Papers.«arxiv-2402.01367».greedyDigit_singleton_quadPisotDelta_one`,
  `Papers.«arxiv-2402.01367».quasiGreedyOne_singleton_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».greedyDigit_quadAltBase_one`,
  `Papers.«arxiv-2402.01367».greedyDigit_altShift_quadAltBase_one`,
  `Papers.«arxiv-2402.01367».quasiGreedyOne_quadAltBase`,
  `Papers.«arxiv-2402.01367».quasiGreedyOne_altShift_quadAltBase`,
  `Papers.«arxiv-2402.01367».isPurelyPeriodicSeq_singleton_quadPisotDelta_of_rat`,
  `Papers.«arxiv-2402.01367».hasPurePeriodicity_singleton_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».purePeriodicitySup_singleton_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».hasFinitenessProperty_singleton_quadPisotDelta`.
-/

public section

namespace Papers.arxiv_2402_01367

open Filter Finset Numeration Polynomial
open scoped IntermediateField

private lemma toLex_lt_of_at {f g : ℕ → ℕ} (m : ℕ) (hpre : ∀ j < m, f j = g j)
    (hm : f m < g m) : toLex f < toLex g := ⟨m, hpre, hm⟩

private lemma toLex_lt_zero {f g : ℕ → ℕ} (h0 : f 0 < g 0) : toLex f < toLex g :=
  ⟨0, fun _ h ↦ (Nat.not_lt_zero _ h).elim, h0⟩

private lemma of_toLex_lt {f g : ℕ → ℕ} (h : toLex f < toLex g) :
    ∃ m : ℕ, (∀ j < m, f j = g j) ∧ f m < g m := h

private lemma altSeq_singleton_apply (δ : ℝ) (k : ℕ) : altSeq ![δ] k = δ := by
  rw [altSeq_apply, Subsingleton.elim (⟨k % 1, Nat.mod_lt k Nat.one_pos⟩ : Fin 1) 0]; rfl

/-- In a `1`-periodic alternate base `![δ]`, the single weight component equals `1`. -/
@[simp] theorem altWeightVec_singleton_zero (δ : ℝ) : altWeightVec ![δ] 0 = 1 :=
  altWeightVec_last ![δ]

/-! ### 1. Base Properties and Greedy/Quasigreedy Expansions of `1` -/

/-- For every `m : ℕ`, the singleton `![quadPisotDelta m]` is an alternate base (`p = 1`). -/
theorem isAlternateBase_singleton_quadPisotDelta (m : ℕ) :
    IsAlternateBase ![quadPisotDelta m] := by
  rw [isAlternateBase_iff]; intro j; rw [Subsingleton.elim j 0]; exact one_lt_quadPisotDelta m

/-- The fundamental product of `![quadPisotDelta m]` is `quadPisotDelta m`. -/
@[simp, grind =] theorem altProd_singleton_quadPisotDelta (m : ℕ) :
    altProd ![quadPisotDelta m] = quadPisotDelta m := by
  rw [altProd_def, Fin.prod_univ_one]; rfl

/-- In Rényi base `![quadPisotDelta m]`, the greedy expansion of `1` is `(m + 1) 1 0^ω`. -/
theorem greedyDigit_singleton_quadPisotDelta_one (m : ℕ) :
    greedyDigit (altSeq ![quadPisotDelta m]) 1 =
      fun k ↦ if k = 0 then m + 1 else if k = 1 then 1 else 0 := by
  have hd0 : greedyDigit (altSeq ![quadPisotDelta m]) 1 0 = m + 1 := by
    rw [greedyDigit_def, greedyRem_zero, altSeq_singleton_apply, mul_one, floor_quadPisotDelta]
  have hr1 : greedyRem (altSeq ![quadPisotDelta m]) 1 1 = (quadPisotDelta m)⁻¹ := by
    rw [greedyRem_succ, greedyRem_zero, hd0, altSeq_singleton_apply, mul_one]
    push_cast; exact quadPisotDelta_sub_add_one m
  have hd1 : greedyDigit (altSeq ![quadPisotDelta m]) 1 1 = 1 := by
    rw [greedyDigit_def, hr1, altSeq_singleton_apply,
      mul_inv_cancel₀ (quadPisotDelta_pos m).ne', Nat.floor_one]
  have hr2 : greedyRem (altSeq ![quadPisotDelta m]) 1 2 = 0 := by
    rw [greedyRem_succ, hr1, hd1, altSeq_singleton_apply,
      mul_inv_cancel₀ (quadPisotDelta_pos m).ne', Nat.cast_one, sub_self]
  ext k; rcases k with _ | _ | k
  · exact hd0
  · exact hd1
  · rw [show k + 1 + 1 = 2 + k by omega, greedyDigit_add, hr2, greedyDigit_zero, Pi.zero_apply,
      ite_eq_right (by omega), ite_eq_right (by omega)]

/-- In Rényi base `![quadPisotDelta m]`, the quasigreedy expansion of `1` is `((m + 1) 0)^ω`. -/
theorem quasiGreedyOne_singleton_quadPisotDelta (m : ℕ) :
    quasiGreedyOne (altSeq ![quadPisotDelta m]) =
      fun k ↦ if k % 2 = 0 then m + 1 else 0 := by
  have hB := isAlternateBase_singleton_quadPisotDelta m
  have hd1 : greedyDigit (altSeq ![quadPisotDelta m]) 1 1 ≠ 0 := by
    rw [congrFun (greedyDigit_singleton_quadPisotDelta_one m) 1]; simp
  have hz : ∀ j > 1, greedyDigit (altSeq ![quadPisotDelta m]) 1 j = 0 := fun j hj ↦ by
    rw [congrFun (greedyDigit_singleton_quadPisotDelta_one m) j, ite_eq_right (by omega),
      ite_eq_right (by omega)]
  have hrec : ∀ k : ℕ, quasiGreedyOne (altSeq ![quadPisotDelta m]) k =
      if k % 2 = 0 then m + 1 else 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [quasiGreedyOne_of_greedyDigit_one_eq_zero_after hB.isCantorBase_altSeq
        hB.hasDivergentProd_altSeq hd1 hz k]
      rcases k with _ | _ | k
      · simp [greedyDigit_singleton_quadPisotDelta_one]
      · simp [greedyDigit_singleton_quadPisotDelta_one]
      · have hsh : shiftBase (altSeq ![quadPisotDelta m]) 2 = altSeq ![quadPisotDelta m] := by
          simpa using shiftBase_altSeq_mul ![quadPisotDelta m] 2
        have hmod : (k + 1 + 1) % 2 = k % 2 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hsh,
          show k + 1 + 1 - 2 = k by omega, ih k (by omega), hmod]
  exact funext hrec

/-- For `1 ≤ m`, `quadAltBase m = ![quadBeta1 m, quadBeta2 m]` is an alternate base (`p = 2`). -/
theorem isAlternateBase_quadAltBase {m : ℕ} (hm : 1 ≤ m) :
    IsAlternateBase (quadAltBase m) := by
  rw [isAlternateBase_iff]; rintro ⟨_ | _ | j, hj⟩
  · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, quadAltBase_zero]; exact (quadBeta1_bounds hm).1
  · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, quadAltBase_one]
    linarith [(quadBeta2_bounds m).1, (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)]
  · omega

/-- For every `m : ℕ`, the fundamental product of `quadAltBase m` is `quadPisotDelta m`. -/
@[simp, grind =] theorem altProd_quadAltBase (m : ℕ) :
    altProd (quadAltBase m) = quadPisotDelta m := by
  rw [altProd_def, Fin.prod_univ_two, quadAltBase_zero, quadAltBase_one, quadBeta1_mul_quadBeta2]

/-- Evaluation of `altShift (quadAltBase m) 1` at index `0`. -/
theorem altShift_quadAltBase_one_zero (m : ℕ) :
    altShift (quadAltBase m) 1 0 = quadBeta2 m := by
  rw [altShift_apply]; exact quadAltBase_one m

/-- Evaluation of `altShift (quadAltBase m) 1` at index `1`. -/
theorem altShift_quadAltBase_one_one (m : ℕ) :
    altShift (quadAltBase m) 1 1 = quadBeta1 m := by
  rw [altShift_apply]; exact quadAltBase_zero m

/-- Shifting `altSeq (quadAltBase m)` by `2 * k` leaves the sequence unchanged. -/
theorem shiftBase_altSeq_quadAltBase_even (m k : ℕ) :
    shiftBase (altSeq (quadAltBase m)) (2 * k) = altSeq (quadAltBase m) := by
  rw [mul_comm, shiftBase_altSeq_mul]

/-- Shifting `altSeq (quadAltBase m)` by `2 * k + 1` yields
`altSeq (altShift (quadAltBase m) 1)`. -/
theorem shiftBase_altSeq_quadAltBase_odd (m k : ℕ) :
    shiftBase (altSeq (quadAltBase m)) (2 * k + 1) = altSeq (altShift (quadAltBase m) 1) := by
  rw [← shiftBase_shiftBase, shiftBase_altSeq_quadAltBase_even, shiftBase_altSeq]

/-- Shifting `altSeq (altShift (quadAltBase m) 1)` by `2 * k` leaves the sequence unchanged. -/
theorem shiftBase_altSeq_altShift_quadAltBase_even (m k : ℕ) :
    shiftBase (altSeq (altShift (quadAltBase m) 1)) (2 * k) =
      altSeq (altShift (quadAltBase m) 1) := by
  rw [mul_comm, shiftBase_altSeq_mul]

/-- Shifting `altSeq (altShift (quadAltBase m) 1)` by `2 * k + 1` yields
`altSeq (quadAltBase m)`. -/
theorem shiftBase_altSeq_altShift_quadAltBase_odd (m k : ℕ) :
    shiftBase (altSeq (altShift (quadAltBase m) 1)) (2 * k + 1) = altSeq (quadAltBase m) := by
  rw [← shiftBase_altSeq, shiftBase_shiftBase, show 1 + (2 * k + 1) = (k + 1) * 2 by omega,
    shiftBase_altSeq_mul]

/-- For `1 ≤ m`, the greedy expansion of `1` in `quadAltBase m` is `1 1 0^ω`. -/
theorem greedyDigit_quadAltBase_one {m : ℕ} (hm : 1 ≤ m) :
    greedyDigit (altSeq (quadAltBase m)) 1 = fun k ↦ if k = 0 ∨ k = 1 then 1 else 0 := by
  have hden : 0 < quadPisotDelta m - 1 := sub_pos.mpr (one_lt_quadPisotDelta m)
  have hb0 : altSeq (quadAltBase m) 0 = quadBeta1 m := by
    rw [altSeq_apply]; exact quadAltBase_zero m
  have hb1 : altSeq (quadAltBase m) 1 = quadBeta2 m := by
    rw [altSeq_apply]; exact quadAltBase_one m
  have hd0 : greedyDigit (altSeq (quadAltBase m)) 1 0 = 1 := by
    rw [greedyDigit_def, greedyRem_zero, hb0, mul_one, floor_quadBeta1 hm]
  have hr1 : greedyRem (altSeq (quadAltBase m)) 1 1 = 1 / (quadPisotDelta m - 1) := by
    rw [greedyRem_succ, greedyRem_zero, hb0, hd0, mul_one, Nat.cast_one, quadBeta1_def]
    field_simp [hden.ne']; ring
  have hd1 : greedyDigit (altSeq (quadAltBase m)) 1 1 = 1 := by
    rw [greedyDigit_def, hb1, hr1, quadBeta2_def, mul_one_div_cancel hden.ne', Nat.floor_one]
  have hr2 : greedyRem (altSeq (quadAltBase m)) 1 2 = 0 := by
    rw [greedyRem_succ, hb1, hr1, hd1, quadBeta2_def, mul_one_div_cancel hden.ne', Nat.cast_one,
      sub_self]
  ext k; rcases k with _ | _ | k
  · exact hd0
  · exact hd1
  · rw [show k + 1 + 1 = 2 + k by omega, greedyDigit_add, hr2, greedyDigit_zero, Pi.zero_apply,
      ite_eq_right (by omega)]

/-- For `1 ≤ m`, the greedy expansion of `1` in `altShift (quadAltBase m) 1` is `m 0 1 0^ω`. -/
theorem greedyDigit_altShift_quadAltBase_one {m : ℕ} (hm : 1 ≤ m) :
    greedyDigit (altSeq (altShift (quadAltBase m) 1)) 1 =
      fun k ↦ if k = 0 then m else if k = 2 then 1 else 0 := by
  have hden : 1 < quadPisotDelta m - 1 := by linarith [two_lt_quadPisotDelta hm]
  have hb0 : altSeq (altShift (quadAltBase m) 1) 0 = quadBeta2 m := by
    rw [altSeq_apply]; exact altShift_quadAltBase_one_zero m
  have hb1 : altSeq (altShift (quadAltBase m) 1) 1 = quadBeta1 m := by
    rw [altSeq_apply]; exact altShift_quadAltBase_one_one m
  have hb2 : altSeq (altShift (quadAltBase m) 1) 2 = quadBeta2 m := by
    rw [altSeq_apply]; exact altShift_quadAltBase_one_zero m
  have hd0 : greedyDigit (altSeq (altShift (quadAltBase m) 1)) 1 0 = m := by
    rw [greedyDigit_def, greedyRem_zero, hb0, mul_one, floor_quadBeta2]
  have hr1 : greedyRem (altSeq (altShift (quadAltBase m) 1)) 1 1 = (quadPisotDelta m)⁻¹ := by
    rw [greedyRem_succ, greedyRem_zero, hb0, hd0, mul_one, quadBeta2_def]
    linarith [quadPisotDelta_sub_add_one m]
  have hprod1 : altSeq (altShift (quadAltBase m) 1) 1 *
      greedyRem (altSeq (altShift (quadAltBase m) 1)) 1 1 = 1 / (quadPisotDelta m - 1) := by
    rw [hb1, hr1, quadBeta1_def]
    field_simp [(quadPisotDelta_pos m).ne', (zero_lt_one.trans hden).ne']
  have hd1 : greedyDigit (altSeq (altShift (quadAltBase m) 1)) 1 1 = 0 := by
    rw [greedyDigit_def, hprod1]
    exact Nat.floor_eq_zero.mpr ((div_lt_one (zero_lt_one.trans hden)).mpr hden)
  have hr2 : greedyRem (altSeq (altShift (quadAltBase m) 1)) 1 2 = 1 / (quadPisotDelta m - 1) := by
    rw [greedyRem_succ, hprod1, hd1, Nat.cast_zero, sub_zero]
  have hd2 : greedyDigit (altSeq (altShift (quadAltBase m) 1)) 1 2 = 1 := by
    rw [greedyDigit_def, hb2, hr2, quadBeta2_def,
      mul_one_div_cancel (zero_lt_one.trans hden).ne', Nat.floor_one]
  have hr3 : greedyRem (altSeq (altShift (quadAltBase m) 1)) 1 3 = 0 := by
    rw [greedyRem_succ, hb2, hr2, hd2, quadBeta2_def,
      mul_one_div_cancel (zero_lt_one.trans hden).ne', Nat.cast_one, sub_self]
  ext k; rcases k with _ | _ | _ | k
  · exact hd0
  · exact hd1
  · exact hd2
  · rw [show k + 1 + 1 + 1 = 3 + k by omega, greedyDigit_add, hr3, greedyDigit_zero, Pi.zero_apply,
      ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For `1 ≤ m`, the quasigreedy expansion of `1` in `quadAltBase m` is `(1 0)^ω`. -/
theorem quasiGreedyOne_quadAltBase {m : ℕ} (hm : 1 ≤ m) :
    quasiGreedyOne (altSeq (quadAltBase m)) = fun k ↦ if k % 2 = 0 then 1 else 0 := by
  have hB := isAlternateBase_quadAltBase hm
  have hd1 : greedyDigit (altSeq (quadAltBase m)) 1 1 ≠ 0 := by
    rw [congrFun (greedyDigit_quadAltBase_one hm) 1]; simp
  have hz : ∀ j > 1, greedyDigit (altSeq (quadAltBase m)) 1 j = 0 := fun j hj ↦ by
    rw [congrFun (greedyDigit_quadAltBase_one hm) j, ite_eq_right (by omega)]
  have hrec : ∀ k : ℕ, quasiGreedyOne (altSeq (quadAltBase m)) k = if k % 2 = 0 then 1 else 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [quasiGreedyOne_of_greedyDigit_one_eq_zero_after hB.isCantorBase_altSeq
        hB.hasDivergentProd_altSeq hd1 hz k]
      rcases k with _ | _ | k
      · simp [greedyDigit_quadAltBase_one hm]
      · simp [greedyDigit_quadAltBase_one hm]
      · have hmod : (k + 1 + 1) % 2 = k % 2 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          shiftBase_altSeq_quadAltBase_even m 1, show k + 1 + 1 - 2 = k by omega,
          ih k (by omega), hmod]
  exact funext hrec

/-- For `1 ≤ m`, the quasigreedy expansion of `1` in `altShift (quadAltBase m) 1` is
`m 0 (0 1)^ω`. -/
theorem quasiGreedyOne_altShift_quadAltBase {m : ℕ} (hm : 1 ≤ m) :
    quasiGreedyOne (altSeq (altShift (quadAltBase m) 1)) =
      fun k ↦ if k = 0 then m else if k = 1 then 0 else if k % 2 = 0 then 0 else 1 := by
  have hB := (isAlternateBase_quadAltBase hm).altShift 1
  have hd2 : greedyDigit (altSeq (altShift (quadAltBase m) 1)) 1 2 ≠ 0 := by
    rw [congrFun (greedyDigit_altShift_quadAltBase_one hm) 2]; simp
  have hz : ∀ j > 2, greedyDigit (altSeq (altShift (quadAltBase m) 1)) 1 j = 0 := fun j hj ↦ by
    rw [congrFun (greedyDigit_altShift_quadAltBase_one hm) j, ite_eq_right (by omega),
      ite_eq_right (by omega)]
  ext k
  rw [quasiGreedyOne_of_greedyDigit_one_eq_zero_after hB.isCantorBase_altSeq
    hB.hasDivergentProd_altSeq hd2 hz k]
  rcases k with _ | _ | _ | k
  · simp [greedyDigit_altShift_quadAltBase_one hm]
  · simp [greedyDigit_altShift_quadAltBase_one hm]
  · simp [greedyDigit_altShift_quadAltBase_one hm]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      shiftBase_altSeq_altShift_quadAltBase_odd m 1,
      congrFun (quasiGreedyOne_quadAltBase hm) (k + 1 + 1 + 1 - 3),
      show k + 1 + 1 + 1 - 3 = k by omega]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hk3 : (k + 1 + 1 + 1) % 2 = 1 := by omega
      simp [hk0, hk3]
    · have hk3 : (k + 1 + 1 + 1) % 2 = 0 := by omega
      simp [hk1, hk3]

/-! ### 2. Schmidt `p = 1` Pure Periodicity and Frougny–Solomyak Finiteness -/

/-- For every `u : ℚ⟮quadPisotDelta m⟯` and `k : ℕ`, the `k`-th greedy remainder in base
`![quadPisotDelta m]` coincides with the real coercion of `(quadGreedyStep m)^[k] u`. -/
theorem greedyRem_singleton_quadPisotDelta_eq_iterate (m : ℕ) (u : ℚ⟮quadPisotDelta m⟯) (k : ℕ) :
    greedyRem (altSeq ![quadPisotDelta m]) (u : ℝ) k = (((quadGreedyStep m)^[k] u) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coe_quadGreedyStep, greedyRem_succ, greedyDigit_def,
      altSeq_singleton_apply, ih]

/-- For every `u : ℚ⟮quadPisotDelta m⟯` and `k : ℕ`, the `k`-th greedy digit in base
`![quadPisotDelta m]` equals `⌊quadPisotDelta m * ((quadGreedyStep m)^[k] u : ℝ)⌋₊`. -/
theorem greedyDigit_singleton_quadPisotDelta_eq_floor_iterate (m : ℕ) (u : ℚ⟮quadPisotDelta m⟯)
    (k : ℕ) :
    greedyDigit (altSeq ![quadPisotDelta m]) (u : ℝ) k =
      ⌊quadPisotDelta m * (((quadGreedyStep m)^[k] u) : ℝ)⌋₊ := by
  rw [greedyDigit_def, altSeq_singleton_apply, greedyRem_singleton_quadPisotDelta_eq_iterate]

private lemma exists_iterate_quadGreedyStep_periodic (m : ℕ) {u : ℚ⟮quadPisotDelta m⟯}
    (hu : (u : ℝ) ∈ Set.Ico 0 1) :
    ∃ r s : ℕ, 0 < s ∧ (quadGreedyStep m)^[r + s] u = (quadGreedyStep m)^[r] u := by
  have hB := isAlternateBase_singleton_quadPisotDelta m
  have hPisot : TauCeti.IsPisot (altProd ![quadPisotDelta m]) := by
    rw [altProd_singleton_quadPisotDelta]; exact isPisot_quadPisotDelta m
  have hmem : ∀ j : Fin 1, (![quadPisotDelta m] : Fin 1 → ℝ) j ∈
      ℚ⟮altProd ![quadPisotDelta m]⟯ := fun j ↦ by
    rw [Subsingleton.elim j 0, altProd_singleton_quadPisotDelta]
    exact IntermediateField.mem_adjoin_simple_self ℚ (quadPisotDelta m)
  have hu_per : (u : ℝ) ∈ altPerSet ![quadPisotDelta m] := by
    rw [altPerSet_eq_adjoin_inter_Ico_of_isPisot hB hPisot hmem, altProd_singleton_quadPisotDelta]
    exact ⟨u.2, hu⟩
  obtain ⟨r, s, hs, hper⟩ := isEventuallyPeriodicSeq_iff.mp ((mem_altPerSet_iff _ _).mp hu_per).2
  have h1 := shiftSeq_greedyDigit (altSeq ![quadPisotDelta m]) (u : ℝ) (r + s)
  have h2 := shiftSeq_greedyDigit (altSeq ![quadPisotDelta m]) (u : ℝ) r
  have hsh1 : shiftBase (altSeq ![quadPisotDelta m]) (r + s) = altSeq ![quadPisotDelta m] := by
    simpa using shiftBase_altSeq_mul ![quadPisotDelta m] (r + s)
  have hsh2 : shiftBase (altSeq ![quadPisotDelta m]) r = altSeq ![quadPisotDelta m] := by
    simpa using shiftBase_altSeq_mul ![quadPisotDelta m] r
  rw [hsh1] at h1; rw [hsh2] at h2
  have hdig_eq : greedyDigit (altSeq ![quadPisotDelta m])
        (greedyRem (altSeq ![quadPisotDelta m]) (u : ℝ) (r + s)) =
      greedyDigit (altSeq ![quadPisotDelta m])
        (greedyRem (altSeq ![quadPisotDelta m]) (u : ℝ) r) := by
    rw [← h1, ← h2]; ext t
    rw [shiftSeq_apply, shiftSeq_apply, show r + s + t = (r + t) + s by omega]
    exact hper (r + t) (Nat.le_add_right r t)
  have hr_mem : ∀ k, greedyRem (altSeq ![quadPisotDelta m]) (u : ℝ) k ∈ Set.Icc 0 1 := fun k ↦
    Set.Ico_subset_Icc_self (greedyRem_mem_Ico hB.isCantorBase_altSeq hu k)
  have hrem_eq := injOn_greedyDigit_Icc hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
    (hr_mem (r + s)) (hr_mem r) hdig_eq
  refine ⟨r, s, hs, Subtype.ext ?_⟩
  rwa [← greedyRem_singleton_quadPisotDelta_eq_iterate,
    ← greedyRem_singleton_quadPisotDelta_eq_iterate]

/-- Schmidt pure periodicity for `p = 1`: every rational `q ∈ [0, 1)` has a purely periodic greedy
expansion in Rényi base `![quadPisotDelta m]`. -/
theorem isPurelyPeriodicSeq_singleton_quadPisotDelta_of_rat (m : ℕ) {q : ℚ}
    (hq : (q : ℝ) ∈ Set.Ico 0 1) :
    IsPurelyPeriodicSeq (greedyDigit (altSeq ![quadPisotDelta m]) (q : ℝ)) := by
  let u₀ : ℚ⟮quadPisotDelta m⟯ := algebraMap ℚ ℚ⟮quadPisotDelta m⟯ q
  have hu₀_coe : (u₀ : ℝ) = (q : ℝ) := by simp [u₀]
  obtain ⟨r, s, hs, hper⟩ := exists_iterate_quadGreedyStep_periodic m (hu := hu₀_coe.symm ▸ hq)
  have homega : ∀ k : ℕ, InQuadOmega m ((quadGreedyStep m)^[k] u₀) := fun k ↦ by
    induction k with
    | zero => exact inQuadOmega_algebraMap_rat m hq
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.quadGreedyStep
  have hcancel : ∀ j : ℕ, (quadGreedyStep m)^[j + s] u₀ = (quadGreedyStep m)^[j] u₀ →
      (quadGreedyStep m)^[s] u₀ = u₀ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [show j + 1 + s = (j + s) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply'] at hj
      exact ih (quadGreedyStep_injective_of_inQuadOmega (homega (j + s)) (homega j) hj)
  have hus : (quadGreedyStep m)^[s] u₀ = u₀ := hcancel r hper
  rw [isPurelyPeriodicSeq_iff]
  refine ⟨s, hs, fun k ↦ ?_⟩
  rw [← hu₀_coe, greedyDigit_singleton_quadPisotDelta_eq_floor_iterate,
    greedyDigit_singleton_quadPisotDelta_eq_floor_iterate, Function.iterate_add_apply, hus]

/-- For every `m : ℕ`, the singleton base `![quadPisotDelta m]` satisfies `HasPurePeriodicity`. -/
theorem hasPurePeriodicity_singleton_quadPisotDelta (m : ℕ) :
    HasPurePeriodicity ![quadPisotDelta m] :=
  (hasPurePeriodicity_iff _).mpr
    ⟨1, zero_lt_one, fun _ hq ↦ isPurelyPeriodicSeq_singleton_quadPisotDelta_of_rat m hq⟩

/-- For every `m : ℕ`, `purePeriodicitySup ![quadPisotDelta m] = 1`. -/
theorem purePeriodicitySup_singleton_quadPisotDelta (m : ℕ) :
    purePeriodicitySup ![quadPisotDelta m] = 1 := by
  refine le_antisymm
    (purePeriodicitySup_mem_Ioc (hasPurePeriodicity_singleton_quadPisotDelta m)).2 ?_
  rw [purePeriodicitySup_def]
  exact le_csSup ⟨1, fun _ h ↦ h.1.2⟩
    ⟨⟨zero_le_one, le_rfl⟩, fun _ hq ↦ isPurelyPeriodicSeq_singleton_quadPisotDelta_of_rat m hq⟩

/-- When `altProd B = quadPisotDelta m` and all weights belong to `ℤ[quadPisotDelta m]`,
`altFinSet B ⊆ ℤ[quadPisotDelta m]`. -/
theorem altFinSet_subset_adjoin_int_of_altWeightVec {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {m : ℕ} (hprod : altProd B = quadPisotDelta m)
    (hw : ∀ j : Fin p, altWeightVec B j ∈ Algebra.adjoin ℤ ({quadPisotDelta m} : Set ℝ)) :
    altFinSet B ⊆ (Algebra.adjoin ℤ ({quadPisotDelta m} : Set ℝ) : Set ℝ) := by
  intro x hx
  rw [mem_altFinSet_iff, isFiniteSeq_iff] at hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx.2
  have hrep := (isCantorRep_altSeq_iff_hasSum_altBlockDigit hB).mp
    (isCantorRep_greedyDigit hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq ⟨hx.1.1, hx.1.2.le⟩)
  have hfin_sum : HasSum (fun k : ℕ ↦ altBlockDigit B (greedyDigit (altSeq B) x) k /
      (altProd B) ^ (k + 1))
      (∑ k ∈ Finset.range N, altBlockDigit B (greedyDigit (altSeq B) x) k /
        (altProd B) ^ (k + 1)) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    have hblk0 : altBlockDigit B (greedyDigit (altSeq B) x) k = 0 := by
      rw [altBlockDigit_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hN _ (hk.trans ((Nat.le_mul_of_pos_right k (NeZero.pos p)).trans (Nat.le_add_right _ _))),
        Nat.cast_zero, zero_mul]
    rw [hblk0, zero_div]
  rw [hrep.unique hfin_sum, hprod]
  have hinv : (quadPisotDelta m)⁻¹ ∈ Algebra.adjoin ℤ ({quadPisotDelta m} : Set ℝ) :=
    Real.mem_adjoin_int_inv_of_isAlgebraicUnit (isPisotUnit_quadPisotDelta m).isAlgebraicUnit
  refine sum_mem fun k _ ↦ ?_
  rw [div_eq_mul_inv, ← inv_pow, altBlockDigit_def]
  exact mul_mem (sum_mem fun j _ ↦ mul_mem (Subalgebra.natCast_mem _ _) (hw j))
    (pow_mem hinv (k + 1))

/-- Every `z ∈ [0, 1) ∩ ℤ[quadPisotDelta m]` has a finite greedy expansion in
`![quadPisotDelta m]`. -/
theorem mem_altFinSet_singleton_quadPisotDelta_of_mem_adjoin_int (m : ℕ) {z : ℝ}
    (hz_Ico : z ∈ Set.Ico 0 1)
    (hz_int : z ∈ Algebra.adjoin ℤ ({quadPisotDelta m} : Set ℝ)) :
    z ∈ altFinSet ![quadPisotDelta m] := by
  let u₀ : ℚ⟮quadPisotDelta m⟯ := ⟨z, adjoin_int_subset_adjoin_rat (quadPisotDelta m) hz_int⟩
  have hu_int : ∀ k : ℕ,
      (((quadGreedyStep m)^[k] u₀) : ℝ) ∈ Algebra.adjoin ℤ ({quadPisotDelta m} : Set ℝ) := by
    intro k; induction k with
    | zero => exact hz_int
    | succ k ih =>
      rw [Function.iterate_succ_apply', coe_quadGreedyStep]
      exact sub_mem (mul_mem (Algebra.self_mem_adjoin_singleton ℤ _) ih)
        (Subalgebra.natCast_mem _ _)
  obtain ⟨r, s, hs, hper⟩ := exists_iterate_quadGreedyStep_periodic m (u := u₀) hz_Ico
  let v : ℕ → ℚ⟮quadPisotDelta m⟯ := fun j ↦ (quadGreedyStep m)^[r + j] u₀
  have hv_mem : ∀ j : ℕ, (v j : ℝ) ∈ Set.Ico 0 1 := fun j ↦ by
    dsimp [v]; rw [← greedyRem_singleton_quadPisotDelta_eq_iterate]
    exact greedyRem_mem_Ico (isAlternateBase_singleton_quadPisotDelta m).isCantorBase_altSeq
      hz_Ico (r + j)
  have hv_step : ∀ j : ℕ, v (j + 1) = quadGreedyStep m (v j) := fun j ↦ by
    dsimp [v]; rw [← Nat.add_assoc, Function.iterate_succ_apply']
  have hur_zero : (quadGreedyStep m)^[r] u₀ = 0 :=
    eq_zero_of_inQuadOmega_of_mem_adjoin_int
      (inQuadOmega_of_periodic_quadGreedyStep hv_mem hv_step hs hper) (hu_int r)
  have hrem_zero : greedyRem (altSeq ![quadPisotDelta m]) z r = 0 := by
    change greedyRem (altSeq ![quadPisotDelta m]) (u₀ : ℝ) r = 0
    rw [greedyRem_singleton_quadPisotDelta_eq_iterate, hur_zero, ZeroMemClass.coe_zero]
  rw [mem_altFinSet_iff, isFiniteSeq_iff]
  refine ⟨hz_Ico, eventually_atTop.mpr ⟨r, fun k hk ↦ ?_⟩⟩
  rw [show k = r + (k - r) by omega, greedyDigit_add, hrem_zero, greedyDigit_zero, Pi.zero_apply]

/-- Frougny–Solomyak finiteness property (F) for Rényi base `![quadPisotDelta m]`. -/
theorem hasFinitenessProperty_singleton_quadPisotDelta (m : ℕ) :
    HasFinitenessProperty ![quadPisotDelta m] := by
  have hsub : altFinSet ![quadPisotDelta m] ⊆
      (Algebra.adjoin ℤ ({quadPisotDelta m} : Set ℝ) : Set ℝ) :=
    altFinSet_subset_adjoin_int_of_altWeightVec (isAlternateBase_singleton_quadPisotDelta m)
      (altProd_singleton_quadPisotDelta m) fun j ↦ by
        rw [Subsingleton.elim j 0, altWeightVec_singleton_zero]
        exact Subalgebra.one_mem _
  rw [hasFinitenessProperty_iff]
  intro x hx y hy
  exact ⟨fun hadd ↦ mem_altFinSet_singleton_quadPisotDelta_of_mem_adjoin_int m hadd
      (add_mem (hsub hx) (hsub hy)),
    fun hsub_mem ↦ mem_altFinSet_singleton_quadPisotDelta_of_mem_adjoin_int m hsub_mem
      (sub_mem (hsub hx) (hsub hy))⟩


end Papers.arxiv_2402_01367
