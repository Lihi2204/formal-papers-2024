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

public import Papers.arxiv_2402_01367.QuadraticClass

import Papers.arxiv_2402_01367.PolynomialMatrix

/-!
# Shifted Quadratic Alternate Bases, Remark 16, and the `m = 1` Boundary Counterexample

This module formalizes Remark 16 (`\label{rem:comments}`) in Section 6 (`\label{sec:example}`) of
`main.tex` (`arXiv:2402.01367`): greedy expansions of `1 / 2` in
`altShift (quadAltBase m) 1` for even `m = 2 * k` (`1 ≤ k`) and odd `m = 2 * k + 1` (`1 ≤ k`), the
`m = 1` (`k = 0`) counterexample where `1 / 2` has the purely periodic expansion `(0 1 0 0)^ω`, and
the unconditional upper bound `purePeriodicitySup (altShift (quadAltBase m) 1) ≤ 1 / 2` for all
`1 ≤ m`.

## Main declarations

* `Papers.«arxiv-2402.01367».greedyDigit_altShift_quadAltBase_even_one_half`
* `Papers.«arxiv-2402.01367».not_isPurelyPeriodicSeq_altShift_quadAltBase_even_one_half`
* `Papers.«arxiv-2402.01367».greedyDigit_altShift_quadAltBase_odd_one_half`
* `Papers.«arxiv-2402.01367».not_isPurelyPeriodicSeq_altShift_quadAltBase_odd_one_half`
* `Papers.«arxiv-2402.01367».greedyDigit_altShift_quadAltBase_one_one_half`
* `Papers.«arxiv-2402.01367».counterexample_rem_comments_odd_zero`
* `Papers.«arxiv-2402.01367».purePeriodicitySup_altShift_quadAltBase_le_one_half`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Remark 16
  (`\label{rem:comments}`):
  `Papers.«arxiv-2402.01367».greedyDigit_altShift_quadAltBase_even_one_half`,
  `Papers.«arxiv-2402.01367».not_isPurelyPeriodicSeq_altShift_quadAltBase_even_one_half`,
  `Papers.«arxiv-2402.01367».greedyDigit_altShift_quadAltBase_odd_one_half`,
  `Papers.«arxiv-2402.01367».not_isPurelyPeriodicSeq_altShift_quadAltBase_odd_one_half`,
  `Papers.«arxiv-2402.01367».greedyDigit_altShift_quadAltBase_one_one_half`,
  `Papers.«arxiv-2402.01367».counterexample_rem_comments_odd_zero`,
  `Papers.«arxiv-2402.01367».purePeriodicitySup_altShift_quadAltBase_le_one_half`.

## Formalization notes

- Remark 16 (`main.tex`, `arXiv:2402.01367`, `\label{rem:comments}`,
  lines 950–954): for odd `m = 2 * k + 1` with `k ≥ 0`, the remark states that the greedy expansion
  of `1 / 2` in `altShift (quadAltBase m) 1` is `k (0 (k + 1))^ω` and concludes that `1 / 2` is not
  purely periodic in both parity cases. At `m = 1` (`k = 0`), `0 (0 1)^ω` is not admissible because
  its shift by `2` positions is `(1 0)^ω`, exceeding `d^*_{B^{(2)}}(1) = 1 0 (0 1)^ω`; the true
  greedy expansion of `1 / 2` at `m = 1` is `(0 1 0 0)^ω`, which *is* purely periodic of period `4`,
  formalized in `Papers.«arxiv-2402.01367».greedyDigit_altShift_quadAltBase_one_one_half` and
  `Papers.«arxiv-2402.01367».counterexample_rem_comments_odd_zero`. The odd-`m` formula holds
  sharply for `1 ≤ k` (`Papers.«arxiv-2402.01367».greedyDigit_altShift_quadAltBase_odd_one_half`),
  and `purePeriodicitySup (altShift (quadAltBase m) 1) ≤ 1 / 2` holds unconditionally for all
  `1 ≤ m` because at `m = 1` no rational `q ∈ (1 / 2, 1)` has a purely periodic expansion
  (`Papers.«arxiv-2402.01367».purePeriodicitySup_altShift_quadAltBase_le_one_half`).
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


private lemma shiftSeq_periodicMod {L : ℕ} [NeZero L] (v : Fin L → ℕ) (i t : ℕ) :
    shiftSeq (fun k ↦ v ⟨k % L, Nat.mod_lt k (NeZero.pos L)⟩) i t =
      v ⟨(i % L + t) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  rw [shiftSeq_apply]; congr 1; ext; simp [Nat.add_mod]


/-! ### 5. Shifted Base `altShift (quadAltBase m) 1` (`\label{rem:comments}`) and `m = 1` Erratum -/

/-- For even `m = 2 * k` (`1 ≤ k`), the greedy expansion of `1 / 2` in
`altShift (quadAltBase (2 * k)) 1` is `k (0 0 0 k 0 (k + 1))^ω`. -/
theorem greedyDigit_altShift_quadAltBase_even_one_half {k : ℕ} (hk : 1 ≤ k) :
    greedyDigit (altSeq (altShift (quadAltBase (2 * k)) 1)) (1 / 2) =
      fun n ↦ if n = 0 then k
        else ![0, 0, 0, k, 0, k + 1] ⟨(n - 1) % 6, Nat.mod_lt _ (by omega)⟩ := by
  have hm : 1 ≤ 2 * k := by omega
  let pat : Fin 6 → ℕ := ![0, 0, 0, k, 0, k + 1]
  let a : ℕ → ℕ := fun n ↦ if n = 0 then k else pat ⟨(n - 1) % 6, Nat.mod_lt _ (by omega)⟩
  have hB' := (isAlternateBase_quadAltBase hm).altShift 1
  have hpat_even : ∀ r : Fin 6, r.val % 2 = 0 → pat r = 0 := by
    intro r hr; fin_cases r <;> simp [pat] at hr ⊢
  have ha_odd : ∀ u : ℕ, a (2 * u + 1) = 0 := fun u ↦ by
    change (if 2 * u + 1 = 0 then k else pat ⟨(2 * u + 1 - 1) % 6, _⟩) = 0
    rw [ite_eq_right (by omega)]
    exact hpat_even ⟨(2 * u + 1 - 1) % 6, _⟩ (by dsimp; omega)
  have hpat_ge : ∀ r : Fin 6, r.val % 2 = 1 → ¬ pat r < 2 * k → k = 1 ∧ r.val = 5 := by
    intro r hro hge; fin_cases r <;> simp [pat] at hro hge ⊢ <;> omega
  obtain ⟨x, hx_Ico, hx_dig⟩ := (exists_mem_Ico_greedyDigit_eq_iff hB'.isCantorBase_altSeq
    hB'.hasDivergentProd_altSeq a).mpr fun i ↦ by
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · obtain ⟨u, rfl⟩ : ∃ u, i = 2 * u := ⟨i / 2, by omega⟩
        rw [shiftBase_altSeq_altShift_quadAltBase_even, quasiGreedyOne_altShift_quadAltBase hm]
        rcases Nat.eq_zero_or_pos u with rfl | hu_pos
        · exact toLex_lt_zero (by rw [shiftSeq_apply]; dsimp [a]; omega)
        · have hau : a (2 * u) = pat ⟨(2 * u - 1) % 6, Nat.mod_lt _ (by omega)⟩ := by
            change (if 2 * u = 0 then k else _) = _; rw [ite_eq_right (by omega)]
          by_cases hlt : a (2 * u) < 2 * k
          · exact toLex_lt_zero (by simpa [shiftSeq_apply] using hlt)
          · obtain ⟨rfl, hr5⟩ := hpat_ge ⟨(2 * u - 1) % 6, _⟩ (by dsimp; omega) (hau ▸ hlt)
            dsimp at hr5
            refine toLex_lt_of_at 3 (fun t ht ↦ ?_) ?_
            · interval_cases t
              · rw [shiftSeq_apply, add_zero, hau,
                  show (⟨(2 * u - 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = 5 from Fin.ext hr5]
                simp [pat]
              · simpa [shiftSeq_apply] using ha_odd u
              · rw [shiftSeq_apply]
                change (if 2 * u + 2 = 0 then 1 else pat ⟨(2 * u + 2 - 1) % 6, _⟩) = 0
                rw [ite_eq_right (by omega),
                  show (⟨(2 * u + 2 - 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = 1 from
                    Fin.ext (by simp; omega)]
                rfl
            · rw [shiftSeq_apply, show 2 * u + 3 = 2 * (u + 1) + 1 by omega, ha_odd (u + 1)]
              simp
      · obtain ⟨u, rfl⟩ : ∃ u, i = 2 * u + 1 := ⟨i / 2, by omega⟩
        rw [shiftBase_altSeq_altShift_quadAltBase_odd, quasiGreedyOne_quadAltBase hm]
        exact toLex_lt_zero (by simp [shiftSeq_apply, ha_odd u])
  have hval := eventuallyPeriodic_altSeq_value hB'
    (hx_dig ▸ isCantorRep_greedyDigit hB'.isCantorBase_altSeq hB'.hasDivergentProd_altSeq
      ⟨hx_Ico.1, hx_Ico.2.le⟩) (r := 1) (s := 3) (by omega)
    (fun t ht ↦ by
      change (if t + 3 * 2 = 0 then k else pat ⟨(t + 3 * 2 - 1) % 6, _⟩) =
        if t = 0 then k else pat ⟨(t - 1) % 6, _⟩
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega))
  change x * (altProd (altShift (quadAltBase (2 * k)) 1)) ^ 1 *
    ((altProd (altShift (quadAltBase (2 * k)) 1)) ^ 3 - 1) = _ at hval
  obtain ⟨hw0, hw1⟩ := altWeightVec_fin_two (altShift (quadAltBase (2 * k)) 1)
  rw [altProd_altShift, altProd_quadAltBase, pow_one, Fin.sum_univ_two, hw0, hw1, mul_one,
    altShift_quadAltBase_one_one, quadBeta1_def, eval_altPreperiodPoly, eval_altPreperiodPoly,
    eval_altPeriodPoly, eval_altPeriodPoly, Fin.val_zero, Fin.val_one] at hval
  have hodd1 : ∑ u ∈ Finset.range 1,
      (a (u * 2 + 1) : ℝ) * (quadPisotDelta (2 * k)) ^ (1 - 1 - u) = 0 := by simp [ha_odd 0]
  have hodd3 : ∑ u ∈ Finset.range 3,
      (a ((1 + u) * 2 + 1) : ℝ) * (quadPisotDelta (2 * k)) ^ (3 - 1 - u) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by rw [mul_comm (1 + u) 2, ha_odd (1 + u), Nat.cast_zero, zero_mul]
  rw [hodd1, hodd3, mul_zero, add_zero, add_zero] at hval
  let δ := quadPisotDelta (2 * k)
  have heven_eval : ((δ ^ 3 - 1) * (∑ u ∈ Finset.range 1, (a (u * 2 + 0) : ℝ) * δ ^ (1 - 1 - u)) +
      ∑ u ∈ Finset.range 3, (a ((1 + u) * 2 + 0) : ℝ) * δ ^ (3 - 1 - u)) * (δ / (δ - 1)) =
      (1 / 2 : ℝ) * δ * (δ ^ 3 - 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a, pat]
    have hden : δ - 1 ≠ 0 := (sub_pos.mpr (one_lt_quadPisotDelta (2 * k))).ne'
    have hsq := quadPisotDelta_sq_sub (2 * k)
    push_cast at hsq ⊢
    field_simp [hden]
    dsimp only [δ]
    linear_combination -(quadPisotDelta (2 * k)) * ((quadPisotDelta (2 * k)) ^ 2 + 1) * hsq
  have hfac_ne : δ * (δ ^ 3 - 1) ≠ 0 := mul_ne_zero (quadPisotDelta_pos (2 * k)).ne'
    (sub_pos.mpr (one_lt_pow₀ (one_lt_quadPisotDelta (2 * k)) (by omega))).ne'
  have hx_eq : x = 1 / 2 := mul_right_cancel₀ hfac_ne (by
    dsimp only [δ] at heven_eval ⊢
    rw [mul_assoc] at hval heven_eval
    exact hval.trans heven_eval)
  exact hx_eq ▸ hx_dig

/-- For even `m = 2 * k` (`1 ≤ k`), `1 / 2` does not have a purely periodic greedy expansion in
`altShift (quadAltBase (2 * k)) 1`. -/
theorem not_isPurelyPeriodicSeq_altShift_quadAltBase_even_one_half {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsPurelyPeriodicSeq (greedyDigit (altSeq (altShift (quadAltBase (2 * k)) 1)) (1 / 2)) := by
  rw [greedyDigit_altShift_quadAltBase_even_one_half hk, isPurelyPeriodicSeq_iff]
  rintro ⟨s, hs, hper⟩
  let a : ℕ → ℕ := fun n ↦
    if n = 0 then k else ![0, 0, 0, k, 0, k + 1] ⟨(n - 1) % 6, Nat.mod_lt _ (by omega)⟩
  change ∀ n, a (n + s) = a n at hper
  have hmul : ∀ j : ℕ, a (j * s) = a 0 := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, hper, ih]
  have h6s : a (6 * s) = k + 1 := by
    change (if 6 * s = 0 then k else ![0, 0, 0, k, 0, k + 1] ⟨(6 * s - 1) % 6, _⟩) = k + 1
    rw [ite_eq_right (by omega),
      show (⟨(6 * s - 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = 5 from Fin.ext (by simp; omega)]
    rfl
  have ha0 : a 0 = k := rfl
  have := (hmul 6).symm.trans h6s
  omega

/-- For odd `m = 2 * k + 1` with `1 ≤ k`, the greedy expansion of `1 / 2` in
`altShift (quadAltBase (2 * k + 1)) 1` is `k (0 (k + 1))^ω`. -/
theorem greedyDigit_altShift_quadAltBase_odd_one_half {k : ℕ} (hk : 1 ≤ k) :
    greedyDigit (altSeq (altShift (quadAltBase (2 * k + 1)) 1)) (1 / 2) =
      fun n ↦ if n = 0 then k else ![0, k + 1] ⟨(n - 1) % 2, Nat.mod_lt _ (by omega)⟩ := by
  have hm : 1 ≤ 2 * k + 1 := by omega
  let pat : Fin 2 → ℕ := ![0, k + 1]
  let a : ℕ → ℕ := fun n ↦ if n = 0 then k else pat ⟨(n - 1) % 2, Nat.mod_lt _ (by omega)⟩
  have hB' := (isAlternateBase_quadAltBase hm).altShift 1
  have ha_odd : ∀ u : ℕ, a (2 * u + 1) = 0 := fun u ↦ by
    change (if 2 * u + 1 = 0 then k else pat ⟨(2 * u + 1 - 1) % 2, _⟩) = 0
    rw [ite_eq_right (by omega),
      show (⟨(2 * u + 1 - 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 from Fin.ext (by simp)]
    rfl
  have ha_even_pos : ∀ u : ℕ, 1 ≤ u → a (2 * u) = k + 1 := fun u hu ↦ by
    change (if 2 * u = 0 then k else pat ⟨(2 * u - 1) % 2, _⟩) = k + 1
    rw [ite_eq_right (by omega),
      show (⟨(2 * u - 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 from
        Fin.ext (by simp; omega)]
    rfl
  obtain ⟨x, hx_Ico, hx_dig⟩ := (exists_mem_Ico_greedyDigit_eq_iff hB'.isCantorBase_altSeq
    hB'.hasDivergentProd_altSeq a).mpr fun i ↦ by
      rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
      · obtain ⟨u, rfl⟩ : ∃ u, i = 2 * u := ⟨i / 2, by omega⟩
        rw [shiftBase_altSeq_altShift_quadAltBase_even, quasiGreedyOne_altShift_quadAltBase hm]
        refine toLex_lt_zero ?_
        rcases Nat.eq_zero_or_pos u with rfl | hu_pos
        · rw [shiftSeq_apply]; dsimp [a]; omega
        · simp only [shiftSeq_apply, add_zero, ↓reduceIte, ha_even_pos u hu_pos]; omega
      · obtain ⟨u, rfl⟩ : ∃ u, i = 2 * u + 1 := ⟨i / 2, by omega⟩
        rw [shiftBase_altSeq_altShift_quadAltBase_odd, quasiGreedyOne_quadAltBase hm]
        exact toLex_lt_zero (by simp [shiftSeq_apply, ha_odd u])
  have hval := eventuallyPeriodic_altSeq_value hB'
    (hx_dig ▸ isCantorRep_greedyDigit hB'.isCantorBase_altSeq hB'.hasDivergentProd_altSeq
      ⟨hx_Ico.1, hx_Ico.2.le⟩) (r := 1) (s := 1) Nat.one_pos
    (fun t ht ↦ by
      change (if t + 1 * 2 = 0 then k else pat ⟨(t + 1 * 2 - 1) % 2, _⟩) =
        if t = 0 then k else pat ⟨(t - 1) % 2, _⟩
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega))
  change x * (altProd (altShift (quadAltBase (2 * k + 1)) 1)) ^ 1 *
    ((altProd (altShift (quadAltBase (2 * k + 1)) 1)) ^ 1 - 1) = _ at hval
  obtain ⟨hw0, hw1⟩ := altWeightVec_fin_two (altShift (quadAltBase (2 * k + 1)) 1)
  rw [altProd_altShift, altProd_quadAltBase, pow_one, Fin.sum_univ_two, hw0, hw1, mul_one,
    altShift_quadAltBase_one_one, quadBeta1_def, eval_altPreperiodPoly, eval_altPreperiodPoly,
    eval_altPeriodPoly, eval_altPeriodPoly, Fin.val_zero, Fin.val_one] at hval
  have hodd1 : ∑ u ∈ Finset.range 1,
      (a (u * 2 + 1) : ℝ) * (quadPisotDelta (2 * k + 1)) ^ (1 - 1 - u) = 0 := by simp [ha_odd 0]
  have hodd2 : ∑ u ∈ Finset.range 1,
      (a ((1 + u) * 2 + 1) : ℝ) * (quadPisotDelta (2 * k + 1)) ^ (1 - 1 - u) = 0 := by
    simp [ha_odd 1]
  rw [hodd1, hodd2, mul_zero, add_zero, add_zero] at hval
  let δ := quadPisotDelta (2 * k + 1)
  have heven_eval : ((δ - 1) * (∑ u ∈ Finset.range 1, (a (u * 2 + 0) : ℝ) * δ ^ (1 - 1 - u)) +
      ∑ u ∈ Finset.range 1, (a ((1 + u) * 2 + 0) : ℝ) * δ ^ (1 - 1 - u)) * (δ / (δ - 1)) =
      (1 / 2 : ℝ) * δ * (δ - 1) := by
    rw [Finset.sum_range_one, Finset.sum_range_one]
    simp only [zero_mul, Nat.add_zero, show a 0 = k from rfl,
      show a (1 * 2) = k + 1 from ha_even_pos 1 le_rfl]
    have hden : δ - 1 ≠ 0 := (sub_pos.mpr (one_lt_quadPisotDelta (2 * k + 1))).ne'
    have hsq := quadPisotDelta_sq_sub (2 * k + 1)
    push_cast at hsq ⊢
    field_simp [hden]
    dsimp only [δ]
    linear_combination -(quadPisotDelta (2 * k + 1)) * hsq
  have hfac_ne : δ * (δ - 1) ≠ 0 := mul_ne_zero (quadPisotDelta_pos (2 * k + 1)).ne'
    (sub_pos.mpr (one_lt_quadPisotDelta (2 * k + 1))).ne'
  have hx_eq : x = 1 / 2 := mul_right_cancel₀ hfac_ne (by
    dsimp only [δ] at heven_eval ⊢
    rw [mul_assoc] at hval heven_eval
    exact hval.trans heven_eval)
  exact hx_eq ▸ hx_dig

/-- For odd `m = 2 * k + 1` with `1 ≤ k`, `1 / 2` does not have a purely periodic greedy expansion
in `altShift (quadAltBase (2 * k + 1)) 1`. -/
theorem not_isPurelyPeriodicSeq_altShift_quadAltBase_odd_one_half {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsPurelyPeriodicSeq
        (greedyDigit (altSeq (altShift (quadAltBase (2 * k + 1)) 1)) (1 / 2)) := by
  rw [greedyDigit_altShift_quadAltBase_odd_one_half hk, isPurelyPeriodicSeq_iff]
  rintro ⟨s, hs, hper⟩
  let a : ℕ → ℕ := fun n ↦
    if n = 0 then k else ![0, k + 1] ⟨(n - 1) % 2, Nat.mod_lt _ (by omega)⟩
  change ∀ n, a (n + s) = a n at hper
  have h2s_eq : a (2 * s) = a 0 := by
    rw [show 2 * s = s + s by omega, hper s, show s = 0 + s by omega, hper 0]
  have h2s_val : a (2 * s) = k + 1 := by
    change (if 2 * s = 0 then k else ![0, k + 1] ⟨(2 * s - 1) % 2, _⟩) = k + 1
    rw [ite_eq_right (by omega),
      show (⟨(2 * s - 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 from Fin.ext (by simp; omega)]
    rfl
  have ha0 : a 0 = k := rfl
  omega

/-- At `m = 1` (`k = 0`), the greedy expansion of `1 / 2` in `altShift (quadAltBase 1) 1` is
`(0 1 0 0)^ω`. -/
theorem greedyDigit_altShift_quadAltBase_one_one_half :
    greedyDigit (altSeq (altShift (quadAltBase 1) 1)) (1 / 2) =
      fun n ↦ ![0, 1, 0, 0] ⟨n % 4, Nat.mod_lt n (by omega)⟩ := by
  let v : Fin 4 → ℕ := ![0, 1, 0, 0]
  let a : ℕ → ℕ := fun n ↦ v ⟨n % 4, Nat.mod_lt n (by omega)⟩
  have hB' := (isAlternateBase_quadAltBase le_rfl).altShift 1
  obtain ⟨x, hx_Ico, hx_dig⟩ := (exists_mem_Ico_greedyDigit_eq_iff hB'.isCantorBase_altSeq
    hB'.hasDivergentProd_altSeq a).mpr fun i ↦ by
      have hfun : shiftSeq a i =
          fun t ↦ v ⟨((⟨i % 4, Nat.mod_lt i (by omega)⟩ : Fin 4).val + t) % 4,
            Nat.mod_lt _ (by omega)⟩ := funext (shiftSeq_periodicMod v i)
      rw [hfun]
      have hpar : (⟨i % 4, Nat.mod_lt i (by omega)⟩ : Fin 4).val % 2 = i % 2 := by dsimp; omega
      generalize (⟨i % 4, Nat.mod_lt i (by omega)⟩ : Fin 4) = r at hpar ⊢
      fin_cases r
      · rw [show i = 2 * (i / 2) by simp at hpar; omega, shiftBase_altSeq_altShift_quadAltBase_even,
          quasiGreedyOne_altShift_quadAltBase le_rfl]
        exact toLex_lt_zero (by simp [v])
      · rw [show i = 2 * (i / 2) + 1 by simp at hpar; omega,
          shiftBase_altSeq_altShift_quadAltBase_odd, quasiGreedyOne_quadAltBase le_rfl]
        refine toLex_lt_of_at 2 (fun t ht ↦ ?_) (by simp [v])
        interval_cases t <;> simp [v]
      · rw [show i = 2 * (i / 2) by simp at hpar; omega, shiftBase_altSeq_altShift_quadAltBase_even,
          quasiGreedyOne_altShift_quadAltBase le_rfl]
        exact toLex_lt_zero (by simp [v])
      · rw [show i = 2 * (i / 2) + 1 by simp at hpar; omega,
          shiftBase_altSeq_altShift_quadAltBase_odd, quasiGreedyOne_quadAltBase le_rfl]
        exact toLex_lt_zero (by simp [v])
  have hx_val := purelyPeriodic_fin_two_value hB'
    (hx_dig ▸ isCantorRep_greedyDigit hB'.isCantorBase_altSeq hB'.hasDivergentProd_altSeq
      ⟨hx_Ico.1, hx_Ico.2.le⟩) (n := 2) (by omega)
    (fun t ↦ by dsimp [a]; congr 1; exact Fin.ext (Nat.add_mod_right t 4))
  rw [altProd_altShift, altProd_quadAltBase, altShift_quadAltBase_one_one, quadBeta1_def] at hx_val
  have hsum_eval : ∑ i : Fin 2,
        ((a (2 * (i : ℕ)) : ℝ) * (quadPisotDelta 1 / (quadPisotDelta 1 - 1)) +
          (a (2 * (i : ℕ) + 1) : ℝ)) * (quadPisotDelta 1) ^ (2 - 1 - (i : ℕ)) =
      (1 / 2 : ℝ) * ((quadPisotDelta 1) ^ 2 - 1) := by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, a, v]
    norm_num
    linear_combination -(1 / 2 : ℝ) * quadPisotDelta_sq_sub 1
  have hdn_ne : (quadPisotDelta 1) ^ 2 - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_pow₀ (one_lt_quadPisotDelta 1) (by omega))).ne'
  exact (mul_right_cancel₀ hdn_ne (hx_val.trans hsum_eval)) ▸ hx_dig

/-- Disproof of the `k = 0` (`m = 1`) case of the odd-`m` formula and non-pure-periodicity claim
for `1 / 2` in `altShift (quadAltBase 1) 1`: `1 / 2` *does* have a purely periodic expansion in
`altShift (quadAltBase 1) 1`, and its greedy digit sequence `(0 1 0 0)^ω` differs from
`0 (0 1)^ω`. -/
theorem counterexample_rem_comments_odd_zero :
    IsPurelyPeriodicSeq (greedyDigit (altSeq (altShift (quadAltBase 1) 1)) (1 / 2)) ∧
      greedyDigit (altSeq (altShift (quadAltBase 1) 1)) (1 / 2) ≠
        fun n ↦ if n = 0 then 0 else ![0, 1] ⟨(n - 1) % 2, Nat.mod_lt _ (by omega)⟩ := by
  rw [greedyDigit_altShift_quadAltBase_one_one_half]
  refine ⟨isPurelyPeriodicSeq_iff.mpr ⟨4, by omega, fun n ↦ ?_⟩, fun heq ↦ ?_⟩
  · congr 1; exact Fin.ext (Nat.add_mod_right n 4)
  · have h1 := congrFun heq 1; simp at h1

private lemma not_isPurelyPeriodicSeq_altShift_quadAltBase_one_of_gt_half {q : ℚ}
    (hq_Ico : (q : ℝ) ∈ Set.Ico 0 1) (hq_gt : (1 / 2 : ℝ) < (q : ℝ)) :
    ¬ IsPurelyPeriodicSeq (greedyDigit (altSeq (altShift (quadAltBase 1) 1)) (q : ℝ)) := by
  intro hpp
  have hB' := (isAlternateBase_quadAltBase le_rfl).altShift 1
  let δ := quadPisotDelta 1
  let a := greedyDigit (altSeq (altShift (quadAltBase 1) 1)) (q : ℝ)
  have hδ_pos : 0 < δ := quadPisotDelta_pos 1
  have hδ1 : 1 < δ := one_lt_quadPisotDelta 1
  obtain ⟨s₀, hs₀, hper₀⟩ := isPurelyPeriodicSeq_iff.mp hpp
  have hper4 : ∀ t : ℕ, a (t + (2 * s₀) * 2) = a t := fun t ↦ by
    dsimp [a]
    rw [show t + (2 * s₀) * 2 = t + s₀ + s₀ + s₀ + s₀ by omega, hper₀, hper₀, hper₀, hper₀]
  have hb_lt2_idx : ∀ idx : Fin 2, altShift (quadAltBase 1) 1 idx < 2 := by
    rintro ⟨_ | _ | j, hj⟩
    · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, altShift_quadAltBase_one_zero]
      have hb2 := (quadBeta2_bounds 1).2; norm_num at hb2; exact hb2
    · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, altShift_quadAltBase_one_one]
      exact (quadBeta1_bounds le_rfl).2
    · omega
  have ha_le1 : ∀ t : ℕ, a t ≤ 1 := fun t ↦ by
    have hlt := greedyDigit_lt_base hB'.isCantorBase_altSeq hq_Ico t
    rw [altSeq_apply] at hlt
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt.trans (hb_lt2_idx _))
  have hadm := (exists_mem_Ico_greedyDigit_eq_iff hB'.isCantorBase_altSeq
    hB'.hasDivergentProd_altSeq a).mp ⟨(q : ℝ), hq_Ico, rfl⟩
  have hno11 : ∀ j : ℕ, ¬ (a (2 * j) = 1 ∧ a (2 * j + 1) = 1) := fun j ⟨h0, h1⟩ ↦ by
    obtain ⟨t, hpre, ht⟩ := of_toLex_lt (hadm (2 * j))
    rcases t with _ | _ | t
    · rw [shiftSeq_apply, add_zero, shiftBase_altSeq_altShift_quadAltBase_even,
        congrFun (quasiGreedyOne_altShift_quadAltBase le_rfl) 0] at ht
      simp [h0] at ht
    · rw [shiftSeq_apply, shiftBase_altSeq_altShift_quadAltBase_even,
        congrFun (quasiGreedyOne_altShift_quadAltBase le_rfl) 1] at ht
      simp at ht
    · have hp1 := hpre 1 (by omega)
      rw [shiftSeq_apply, shiftBase_altSeq_altShift_quadAltBase_even,
        congrFun (quasiGreedyOne_altShift_quadAltBase le_rfl) 1] at hp1
      simp [h1] at hp1
  let g : ℚ⟮δ⟯ := IntermediateField.AdjoinSimple.gen ℚ δ
  let β₁K : ℚ⟮δ⟯ := g / (g - 1)
  have hβ₁K_coe : (β₁K : ℝ) = quadBeta1 1 := (quadBeta1_def 1).symm
  have hβ₁K_conj : (quadPisotConjAut 1 β₁K : ℝ) = 1 / (1 + δ) := by
    dsimp [β₁K]
    rw [map_div₀, map_sub, map_one, quadPisotConjAut_gen]
    change (-(δ⁻¹)) / (-(δ⁻¹) - 1) = 1 / (1 + δ)
    have h1 : -(δ⁻¹) - 1 ≠ 0 := by linarith [inv_pos.mpr hδ_pos]
    have h2 : 1 + δ ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2]; field_simp [hδ_pos.ne']; ring
  let dK : ℕ → ℚ⟮δ⟯ := fun j ↦ (a (2 * j) : ℚ⟮δ⟯) * β₁K + (a (2 * j + 1) : ℚ⟮δ⟯)
  have hdK_conj_bounds : ∀ j : ℕ,
      0 ≤ (quadPisotConjAut 1 (dK j) : ℝ) ∧ (quadPisotConjAut 1 (dK j) : ℝ) ≤ 1 := fun j ↦ by
    have h0_le := ha_le1 (2 * j)
    have h1_le := ha_le1 (2 * j + 1)
    have hnot := hno11 j
    have heval : (quadPisotConjAut 1 (dK j) : ℝ) =
        (a (2 * j) : ℝ) * (1 / (1 + δ)) + (a (2 * j + 1) : ℝ) := by
      dsimp [dK]; rw [map_add, map_mul, map_natCast, map_natCast]; push_cast; rw [hβ₁K_conj]
    rw [heval]
    interval_cases (a (2 * j)) <;> interval_cases (a (2 * j + 1))
    · simp
    · simp
    · refine ⟨by positivity, ?_⟩
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
      exact (div_le_one (by linarith)).mpr (by linarith)
    · exact (hnot ⟨rfl, rfl⟩).elim
  have hval := purelyPeriodic_fin_two_value hB'
    (isCantorRep_greedyDigit hB'.isCantorBase_altSeq hB'.hasDivergentProd_altSeq
      ⟨hq_Ico.1, hq_Ico.2.le⟩) (n := 2 * s₀) (by omega) hper4
  rw [altProd_altShift, altProd_quadAltBase, altShift_quadAltBase_one_one] at hval
  have hfield_eq : algebraMap ℚ ℚ⟮δ⟯ q * (g ^ (2 * s₀) - 1) =
      ∑ i : Fin (2 * s₀), dK (i : ℕ) * g ^ (2 * s₀ - 1 - (i : ℕ)) :=
    Subtype.ext (by simpa [g, dK, hβ₁K_coe, a, δ] using hval)
  have hconj_eq : (q : ℝ) * ((-(δ⁻¹)) ^ (2 * s₀) - 1) =
      ∑ k ∈ Finset.range (2 * s₀),
        (quadPisotConjAut 1 (dK k) : ℝ) * (-(δ⁻¹)) ^ (2 * s₀ - 1 - k) := by
    have hc := congrArg (fun z : ℚ⟮δ⟯ ↦ (quadPisotConjAut 1 z : ℝ)) hfield_eq
    simp only [map_mul, map_sub, map_pow, map_one, map_sum] at hc
    dsimp only [g] at hc
    rw [(quadPisotConjAut 1).commutes q, quadPisotConjAut_gen 1] at hc
    push_cast at hc
    rw [IntermediateField.AdjoinSimple.coe_gen] at hc
    simpa [δ] using hc.trans (Fin.sum_univ_eq_sum_range (fun k ↦
      (quadPisotConjAut 1 (dK k) : ℝ) * (-(quadPisotDelta 1)⁻¹) ^ (2 * s₀ - 1 - k)) (2 * s₀))
  let c : ℕ → ℝ := fun e ↦ (quadPisotConjAut 1 (dK (2 * s₀ - 1 - e)) : ℝ)
  have hrhs_ref : ∑ k ∈ Finset.range (2 * s₀),
        (quadPisotConjAut 1 (dK k) : ℝ) * (-(δ⁻¹)) ^ (2 * s₀ - 1 - k) =
      ∑ e ∈ Finset.range (2 * s₀), c e * (-(δ⁻¹)) ^ e := by
    rw [← Finset.sum_range_reflect (fun e ↦ c e * (-(δ⁻¹)) ^ e) (2 * s₀)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp [c]; rw [show 2 * s₀ - 1 - (2 * s₀ - 1 - k) = k by have := Finset.mem_range.mp hk; omega]
  have hpair_ge : ∀ N : ℕ, N ≤ s₀ →
      -(∑ i ∈ Finset.range N, (δ⁻¹) ^ (2 * i + 1)) ≤
        ∑ e ∈ Finset.range (2 * N), c e * (-(δ⁻¹)) ^ e := by
    intro N hN; induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, neg_add]
      have h0 : 0 ≤ c (2 * N) * (-(δ⁻¹)) ^ (2 * N) := by
        rw [Even.neg_pow ⟨N, by omega⟩]
        exact mul_nonneg (hdK_conj_bounds _).1 (pow_nonneg (inv_nonneg.mpr hδ_pos.le) _)
      have h1 : -((δ⁻¹) ^ (2 * N + 1)) ≤ c (2 * N + 1) * (-(δ⁻¹)) ^ (2 * N + 1) := by
        rw [Odd.neg_pow ⟨N, rfl⟩]
        nlinarith [(hdK_conj_bounds (2 * s₀ - 1 - (2 * N + 1))).2,
          pow_nonneg (inv_nonneg.mpr hδ_pos.le) (2 * N + 1)]
      linarith [ih (by omega)]
  have hgeom_id : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, (δ⁻¹) ^ (2 * i + 1) = (1 - (δ⁻¹) ^ (2 * N)) / 2 := by
    have hid : 2 * δ⁻¹ = 1 - (δ⁻¹) ^ 2 := by
      have hsq := quadPisotDelta_sq_sub 1
      norm_num at hsq
      field_simp [hδ_pos.ne']
      linarith
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 2 by omega]
      linear_combination (1 / 2 : ℝ) * (δ⁻¹) ^ (2 * N) * hid
  have hlhs_eq : (q : ℝ) * ((-(δ⁻¹)) ^ (2 * s₀) - 1) = -(q : ℝ) * (1 - (δ⁻¹) ^ (2 * s₀)) := by
    rw [Even.neg_pow ⟨s₀, by omega⟩]; ring
  have hpos_one_sub : 0 < 1 - (δ⁻¹) ^ (2 * s₀) :=
    sub_pos.mpr (pow_lt_one₀ (inv_nonneg.mpr hδ_pos.le) (inv_lt_one_of_one_lt₀ hδ1) (by omega))
  have hineq : -(1 - (δ⁻¹) ^ (2 * s₀)) / 2 ≤ -(q : ℝ) * (1 - (δ⁻¹) ^ (2 * s₀)) := by
    have h1 := hpair_ge s₀ le_rfl
    rw [hgeom_id s₀, ← neg_div] at h1
    linarith [hconj_eq.trans hrhs_ref, hlhs_eq]
  linarith [mul_lt_mul_of_pos_right (by linarith : -(q : ℝ) < -(1 / 2 : ℝ)) hpos_one_sub]

/-- For every `1 ≤ m`, `purePeriodicitySup (altShift (quadAltBase m) 1) ≤ 1 / 2`. -/
theorem purePeriodicitySup_altShift_quadAltBase_le_one_half {m : ℕ} (hm : 1 ≤ m) :
    purePeriodicitySup (altShift (quadAltBase m) 1) ≤ 1 / 2 := by
  let S : Set ℝ := {γ : ℝ | γ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ q : ℚ, (q : ℝ) ∈ Set.Ico (0 : ℝ) γ →
    IsPurelyPeriodicSeq (greedyDigit (altSeq (altShift (quadAltBase m) 1)) (q : ℝ))}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ h ↦ absurd h.1 (not_le_of_gt h.2)⟩
  rw [purePeriodicitySup_def]
  refine csSup_le hS_ne fun γ hγ ↦ ?_
  by_contra! hgt
  rcases eq_or_lt_of_le hm with rfl | hm2
  · obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hgt
    have hq_Ico : (q : ℝ) ∈ Set.Ico 0 1 := ⟨by linarith, hq_lt.trans_le hγ.1.2⟩
    exact not_isPurelyPeriodicSeq_altShift_quadAltBase_one_of_gt_half hq_Ico hq_gt
      (hγ.2 q ⟨hq_Ico.1, hq_lt⟩)
  · have hhalf_pp : IsPurelyPeriodicSeq
        (greedyDigit (altSeq (altShift (quadAltBase m) 1)) (1 / 2)) := by
      have hmem : ((1 / 2 : ℚ) : ℝ) ∈ Set.Ico (0 : ℝ) γ := ⟨by norm_num, by norm_num; exact hgt⟩
      simpa using hγ.2 (1 / 2 : ℚ) hmem
    rcases Nat.mod_two_eq_zero_or_one m with hm_ev | hm_od
    · rw [show m = 2 * (m / 2) by omega] at hhalf_pp
      exact not_isPurelyPeriodicSeq_altShift_quadAltBase_even_one_half (by omega) hhalf_pp
    · rw [show m = 2 * (m / 2) + 1 by omega] at hhalf_pp
      exact not_isPurelyPeriodicSeq_altShift_quadAltBase_odd_one_half (by omega) hhalf_pp


end Papers.arxiv_2402_01367
