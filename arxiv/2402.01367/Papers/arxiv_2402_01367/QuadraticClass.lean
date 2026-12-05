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

public import Papers.arxiv_2402_01367.QuadraticRenyi

import Papers.arxiv_2402_01367.PolynomialMatrix

/-!
# Pure Periodicity (`γ = 1`), Property `(F)`, and Example 15 for `quadAltBase m`

This module formalizes Proposition 14 (`\label{pro:gama1}`), the finiteness property `(F)` for
`quadAltBase m`, and worked Example 15 (`r = 3 / 4`, `m = 2`) in Section 6 (`\label{sec:example}`)
of `main.tex` (`arXiv:2402.01367`).

## Main declarations

* `Papers.«arxiv-2402.01367».isPurelyPeriodicSeq_quadAltBase_of_rat`
* `Papers.«arxiv-2402.01367».hasPurePeriodicity_quadAltBase`
* `Papers.«arxiv-2402.01367».purePeriodicitySup_quadAltBase`
* `Papers.«arxiv-2402.01367».hasFinitenessProperty_quadAltBase`
* `Papers.«arxiv-2402.01367».greedyDigit_singleton_quadPisotDelta_two_three_quarters`
* `Papers.«arxiv-2402.01367».greedyDigit_quadAltBase_two_three_quarters`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Proposition 14
  (`\label{pro:gama1}`) and Section 6 (`\label{sec:example}`):
  `Papers.«arxiv-2402.01367».isPurelyPeriodicSeq_quadAltBase_of_rat`,
  `Papers.«arxiv-2402.01367».hasPurePeriodicity_quadAltBase`,
  `Papers.«arxiv-2402.01367».purePeriodicitySup_quadAltBase`,
  `Papers.«arxiv-2402.01367».hasFinitenessProperty_quadAltBase`.
- `main.tex` (`arXiv:2402.01367`), Example 15 (`r = 3 / 4`, `m = 2`,
  lines 897–937):
  `Papers.«arxiv-2402.01367».greedyDigit_singleton_quadPisotDelta_two_three_quarters`,
  `Papers.«arxiv-2402.01367».greedyDigit_quadAltBase_two_three_quarters`.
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


/-! ### 3. Pure Periodicity (`\label{pro:gama1}`) and Property (F) of `quadAltBase m` -/

/-- In a `2`-periodic alternate base `B : Fin 2 → ℝ`, the weight vector has components
`B 1` and `1`. -/
theorem altWeightVec_fin_two (B : Fin 2 → ℝ) :
    altWeightVec B 0 = B 1 ∧ altWeightVec B 1 = 1 := by
  have h1 : altWeightVec B 1 = 1 := altWeightVec_last B
  have h0 : altWeightVec B 0 = B 1 * altWeightVec B 1 := altWeightVec_succ B 0 (by omega)
  rw [h1, mul_one] at h0; exact ⟨h0, h1⟩

private lemma altBlockDigit_fin_two (B : Fin 2 → ℝ) (a : ℕ → ℕ) (k : ℕ) :
    altBlockDigit B a k = (a (2 * k) : ℝ) * B 1 + (a (2 * k + 1) : ℝ) := by
  obtain ⟨hw0, hw1⟩ := altWeightVec_fin_two B
  rw [altBlockDigit_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, add_zero, Fin.val_one, hw0, hw1, mul_one, mul_comm k 2]

private lemma exists_mem_Ico_greedyDigit_quadAltBase_of_blocks {m : ℕ} (hm : 1 ≤ m)
    {P : ℕ → ℕ × ℕ}
    (hP_alph : ∀ k, P k = (1, 0) ∨ ((P k).1 = 0 ∧ (P k).2 ≤ m))
    (hP_succ : ∀ k, P k = (0, m) → P (k + 1) = (0, 0))
    (hP_zero : ∀ k, ∃ j ≥ k, (P j).1 = 0) :
    ∃ x ∈ Set.Ico (0 : ℝ) 1, greedyDigit (altSeq (quadAltBase m)) x =
      fun t ↦ if t % 2 = 0 then (P (t / 2)).1 else (P (t / 2)).2 := by
  let a : ℕ → ℕ := fun t ↦ if t % 2 = 0 then (P (t / 2)).1 else (P (t / 2)).2
  have hB := isAlternateBase_quadAltBase hm
  have heven : ∀ k : ℕ,
      toLex (shiftSeq a (2 * k)) < toLex (quasiGreedyOne (altSeq (quadAltBase m))) := by
    intro k
    have hex : ∃ s : ℕ, (P (k + s)).1 = 0 := by
      obtain ⟨j, hjk, hj0⟩ := hP_zero k
      exact ⟨j - k, by rwa [Nat.add_sub_of_le hjk]⟩
    let s₀ : ℕ := Nat.find hex
    have hs₀_eq : (P (k + s₀)).1 = 0 := Nat.find_spec hex
    have hs₀_min : ∀ s < s₀, P (k + s) = (1, 0) := fun s hs ↦
      (hP_alph (k + s)).resolve_right fun h ↦ Nat.find_min hex hs h.1
    refine toLex_lt_of_at (2 * s₀) (fun t ht ↦ ?_) ?_
    · rw [shiftSeq_apply, congrFun (quasiGreedyOne_quadAltBase hm) t]
      dsimp [a]
      rw [show (2 * k + t) / 2 = k + t / 2 by omega, show (2 * k + t) % 2 = t % 2 by omega,
        hs₀_min (t / 2) (by omega)]
    · rw [shiftSeq_apply, congrFun (quasiGreedyOne_quadAltBase hm) (2 * s₀)]
      dsimp [a]
      rw [show (2 * k + 2 * s₀) % 2 = 0 by omega, show (2 * s₀) % 2 = 0 by omega,
        show (2 * k + 2 * s₀) / 2 = k + s₀ by omega, hs₀_eq]
      simp
  refine (exists_mem_Ico_greedyDigit_eq_iff hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
    a).mpr fun i ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1
  · rw [show i = 2 * (i / 2) by omega, shiftBase_altSeq_quadAltBase_even]
    exact heven (i / 2)
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
    rw [shiftBase_altSeq_quadAltBase_odd]
    have ha0 : shiftSeq a (2 * k + 1) 0 = (P k).2 := by
      rw [shiftSeq_apply, add_zero]; dsimp [a]
      rw [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]; simp
    have hP2_le : (P k).2 ≤ m :=
      (hP_alph k).elim (fun h ↦ by rw [h]; exact Nat.zero_le m) And.right
    rcases lt_or_eq_of_le hP2_le with hlt | heq
    · refine toLex_lt_zero ?_
      rw [ha0, congrFun (quasiGreedyOne_altShift_quadAltBase hm) 0]; simpa using hlt
    · have hPk_eq : P k = (0, m) := by
        rcases hP_alph k with h10 | ⟨h1, _⟩
        · rw [h10] at heq; simp at heq; omega
        · exact Prod.ext h1 heq
      have hPk1 : P (k + 1) = (0, 0) := hP_succ k hPk_eq
      obtain ⟨u₀, hpre_u, hu₀⟩ := of_toLex_lt (heven (k + 2))
      refine toLex_lt_of_at (3 + u₀) (fun t ht ↦ ?_) ?_
      · rcases t with _ | _ | _ | u
        · rw [ha0, heq, congrFun (quasiGreedyOne_altShift_quadAltBase hm) 0]; simp
        · rw [shiftSeq_apply, congrFun (quasiGreedyOne_altShift_quadAltBase hm) 1]; dsimp [a]
          rw [show (2 * k + 1 + 1) % 2 = 0 by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
            hPk1]; simp
        · rw [shiftSeq_apply, congrFun (quasiGreedyOne_altShift_quadAltBase hm) 2]; dsimp [a]
          rw [show (2 * k + 1 + 2) % 2 = 1 by omega, show (2 * k + 1 + 2) / 2 = k + 1 by omega,
            hPk1]; simp
        · have hstep := hpre_u u (by omega)
          rw [shiftSeq_apply] at hstep ⊢
          rw [show 2 * k + 1 + (u + 1 + 1 + 1) = 2 * (k + 2) + u by omega, hstep,
            congrFun (quasiGreedyOne_altShift_quadAltBase hm) (u + 1 + 1 + 1),
            ite_eq_right (by omega), ite_eq_right (by omega),
            congrFun (quasiGreedyOne_quadAltBase hm) u]
          rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
          · have hu3 : (u + 1 + 1 + 1) % 2 = 1 := by omega
            simp [hu0, hu3]
          · have hu3 : (u + 1 + 1 + 1) % 2 = 0 := by omega
            simp [hu1, hu3]
      · rw [shiftSeq_apply, congrFun (quasiGreedyOne_quadAltBase hm) u₀] at hu₀
        rw [shiftSeq_apply, show 2 * k + 1 + (3 + u₀) = 2 * (k + 2) + u₀ by omega,
          congrFun (quasiGreedyOne_altShift_quadAltBase hm) (3 + u₀),
          ite_eq_right (by omega), ite_eq_right (by omega)]
        rcases Nat.mod_two_eq_zero_or_one u₀ with hu0 | hu1
        · have hu3 : (3 + u₀) % 2 = 1 := by omega
          simpa [hu0, hu3] using hu₀
        · simp [hu1] at hu₀

private lemma greedyDigit_singleton_quadPisotDelta_bounds (m : ℕ) {z : ℝ} (hz : z ∈ Set.Ico 0 1) :
    (∀ i : ℕ, greedyDigit (altSeq ![quadPisotDelta m]) z i ≤ m + 1) ∧
      (∀ i : ℕ, greedyDigit (altSeq ![quadPisotDelta m]) z i = m + 1 →
        greedyDigit (altSeq ![quadPisotDelta m]) z (i + 1) = 0) := by
  have hB := isAlternateBase_singleton_quadPisotDelta m
  have hadm := (exists_mem_Ico_greedyDigit_eq_iff hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
    (greedyDigit (altSeq ![quadPisotDelta m]) z)).mp ⟨z, hz, rfl⟩
  have hsh : ∀ i, shiftBase (altSeq ![quadPisotDelta m]) i = altSeq ![quadPisotDelta m] :=
    fun i ↦ by simpa using shiftBase_altSeq_mul ![quadPisotDelta m] i
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨t, hpre, ht⟩ := of_toLex_lt (hadm i)
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [shiftSeq_apply, add_zero, hsh i,
        congrFun (quasiGreedyOne_singleton_quadPisotDelta m) 0] at ht
      exact ht.le
    · have h0 := hpre 0 ht_pos
      rw [shiftSeq_apply, add_zero, hsh i,
        congrFun (quasiGreedyOne_singleton_quadPisotDelta m) 0] at h0
      exact h0.le
  · obtain ⟨t, hpre, ht⟩ := of_toLex_lt (hadm i)
    rcases t with _ | _ | t
    · rw [shiftSeq_apply, add_zero, hsh i,
        congrFun (quasiGreedyOne_singleton_quadPisotDelta m) 0] at ht
      simp at ht; omega
    · rw [shiftSeq_apply, hsh i,
        congrFun (quasiGreedyOne_singleton_quadPisotDelta m) 1] at ht
      simp at ht
    · have h1 := hpre 1 (by omega)
      rw [shiftSeq_apply, hsh i,
        congrFun (quasiGreedyOne_singleton_quadPisotDelta m) 1] at h1
      simpa using h1

/-- Closed-form value identity for a purely `2 * n`-periodic representation in a `2`-periodic
alternate base `B : Fin 2 → ℝ`. -/
theorem purelyPeriodic_fin_two_value {B : Fin 2 → ℝ} (hB : IsAlternateBase B) {x : ℝ}
    {a : ℕ → ℕ} (hrep : IsCantorRep (altSeq B) x a) {n : ℕ} (hn : 0 < n)
    (hper : ∀ t, a (t + n * 2) = a t) :
    x * ((altProd B) ^ n - 1) =
      ∑ i : Fin n,
        ((a (2 * (i : ℕ)) : ℝ) * B 1 + (a (2 * (i : ℕ) + 1) : ℝ)) *
          (altProd B) ^ (n - 1 - (i : ℕ)) := by
  have hval := eventuallyPeriodic_altSeq_value hB hrep (r := 0) (s := n) hn fun t _ ↦ hper t
  change x * (altProd B) ^ 0 * ((altProd B) ^ n - 1) = _ at hval
  obtain ⟨hw0, hw1⟩ := altWeightVec_fin_two B
  simp only [pow_zero, mul_one, Fin.sum_univ_two, eval_altPreperiodPoly, Finset.sum_range_zero,
    mul_zero, zero_add, eval_altPeriodPoly, hw0, hw1] at hval
  rw [hval, Finset.sum_mul, ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.val_zero, Fin.val_one, add_zero, mul_comm (i : ℕ) 2]
  ring

/-- For `1 ≤ m`, every rational number `q ∈ [0, 1)` has a purely periodic greedy expansion in
`quadAltBase m`. -/
theorem isPurelyPeriodicSeq_quadAltBase_of_rat {m : ℕ} (hm : 1 ≤ m) {q : ℚ}
    (hq : (q : ℝ) ∈ Set.Ico 0 1) :
    IsPurelyPeriodicSeq (greedyDigit (altSeq (quadAltBase m)) (q : ℝ)) := by
  rcases eq_or_lt_of_le hq.1 with hq0 | hq_pos
  · rw [← hq0, greedyDigit_zero, isPurelyPeriodicSeq_iff]
    exact ⟨1, Nat.one_pos, fun _ ↦ rfl⟩
  · obtain ⟨s₀, hs₀, hper₀⟩ :=
      isPurelyPeriodicSeq_iff.mp (isPurelyPeriodicSeq_singleton_quadPisotDelta_of_rat m hq)
    let n : ℕ := 2 * s₀
    have hn : 2 ≤ n := by dsimp [n]; omega
    have hper_n : ∀ t : ℕ, greedyDigit (altSeq ![quadPisotDelta m]) (q : ℝ) (t + n) =
        greedyDigit (altSeq ![quadPisotDelta m]) (q : ℝ) t := fun t ↦ by
      dsimp [n]; rw [show t + 2 * s₀ = (t + s₀) + s₀ by omega, hper₀, hper₀]
    obtain ⟨hd_le_all, hd_succ_all⟩ := greedyDigit_singleton_quadPisotDelta_bounds m hq
    let d : Fin n → ℕ := fun i ↦ greedyDigit (altSeq ![quadPisotDelta m]) (q : ℝ) i.val
    have hd_le : ∀ i : Fin n, d i ≤ m + 1 := fun i ↦ hd_le_all i.val
    have hB1 := isAlternateBase_singleton_quadPisotDelta m
    have hval1 := eventuallyPeriodic_altSeq_value hB1
      (isCantorRep_greedyDigit hB1.isCantorBase_altSeq hB1.hasDivergentProd_altSeq
        ⟨hq.1, hq.2.le⟩) (r := 0) (s := n) (by omega)
      (fun t _ ↦ by simpa using hper_n t)
    have hsum_d : (q : ℝ) * ((quadPisotDelta m) ^ n - 1) =
        ∑ i : Fin n, (d i : ℝ) * (quadPisotDelta m) ^ (n - 1 - (i : ℕ)) := by
      change (q : ℝ) * (altProd ![quadPisotDelta m]) ^ 0 *
        ((altProd ![quadPisotDelta m]) ^ n - 1) = _ at hval1
      rw [altProd_singleton_quadPisotDelta, pow_zero, mul_one, Fin.sum_univ_one,
        eval_altPreperiodPoly, Finset.sum_range_zero, mul_zero, zero_add, eval_altPeriodPoly,
        altWeightVec_singleton_zero, mul_one, ← Fin.sum_univ_eq_sum_range] at hval1
      simpa [d] using hval1
    have hd_last : d ⟨n - 1, by omega⟩ = 0 :=
      last_digit_eq_zero_of_mul_pow_sub_one (by omega) ⟨hq_pos, hq.2⟩ hd_le hsum_d
    obtain ⟨blocks, h_alph, h_sum, h_last, h_succ⟩ :=
      exists_admissible_blocks_of_quadPisotDigits hm hn hd_le hd_last (fun i _ h ↦ hd_succ_all i h)
    have hex_zero : ∃ i₀ : Fin n, (blocks i₀).1 = 0 := by
      by_contra! hall
      have hall10 : ∀ i : Fin n, blocks i = (1, 0) := fun i ↦
        (h_alph i).resolve_right fun h ↦ hall i h.1
      have hgeom : ∑ i : Fin n, (((blocks i).1 : ℝ) * quadBeta2 m + ((blocks i).2 : ℝ)) *
          (quadPisotDelta m) ^ (n - 1 - (i : ℕ)) = (quadPisotDelta m) ^ n - 1 := by
        simp_rw [hall10]
        simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero, quadBeta2_def]
        rw [Fin.sum_univ_eq_sum_range
            (fun j ↦ (quadPisotDelta m - 1) * (quadPisotDelta m) ^ (n - 1 - j)) n,
          ← Finset.mul_sum, Finset.sum_range_reflect (fun j ↦ (quadPisotDelta m) ^ j) n,
          mul_comm (quadPisotDelta m - 1), geom_sum_mul (quadPisotDelta m) n]
      have hdn_pos : 0 < (quadPisotDelta m) ^ n - 1 :=
        sub_pos.mpr (one_lt_pow₀ (one_lt_quadPisotDelta m) (by omega))
      linarith [h_sum.trans hsum_d.symm, mul_lt_of_lt_one_left hdn_pos hq.2]
    obtain ⟨i₀, hi₀⟩ := hex_zero
    let P : ℕ → ℕ × ℕ := fun k ↦ blocks ⟨k % n, Nat.mod_lt k (by omega)⟩
    have hP_alph : ∀ k, P k = (1, 0) ∨ ((P k).1 = 0 ∧ (P k).2 ≤ m) := fun k ↦ h_alph ⟨k % n, _⟩
    have hP_succ : ∀ k, P k = (0, m) → P (k + 1) = (0, 0) := fun k hk ↦ by
      have hne_last : k % n ≠ n - 1 := fun heq ↦ by
        have hfin : (⟨k % n, Nat.mod_lt k (by omega)⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext heq
        dsimp [P] at hk; rw [hfin] at hk
        rcases h_last with hl0 | hl1
        · rw [hl0] at hk; simp at hk; omega
        · rw [hl1] at hk; simp at hk
      obtain ⟨hi1, hblk1⟩ := h_succ ⟨k % n, Nat.mod_lt k (by omega)⟩ hk
      have hmod1 : (k + 1) % n = k % n + 1 := by
        conv_lhs => rw [← Nat.mod_add_div k n, show k % n + n * (k / n) + 1 =
          (k % n + 1) + n * (k / n) by ring]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi1]
      dsimp [P]
      rw [show (⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨k % n + 1, hi1⟩ from
        Fin.ext hmod1]
      exact hblk1
    have hP_zero : ∀ k, ∃ j ≥ k, (P j).1 = 0 := fun k ↦ by
      refine ⟨(k / n + 1) * n + i₀.val, ?_, ?_⟩
      · nlinarith [Nat.div_add_mod k n, Nat.mod_lt k (by omega : 0 < n)]
      · dsimp [P]
        have hmod : ((k / n + 1) * n + i₀.val) % n = i₀.val := by
          rw [mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt i₀.isLt]
        rw [show (⟨((k / n + 1) * n + i₀.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i₀ from
          Fin.ext hmod]
        exact hi₀
    obtain ⟨x, hx_Ico, hx_dig⟩ :=
      exists_mem_Ico_greedyDigit_quadAltBase_of_blocks hm hP_alph hP_succ hP_zero
    let a : ℕ → ℕ := fun t ↦ if t % 2 = 0 then (P (t / 2)).1 else (P (t / 2)).2
    change greedyDigit (altSeq (quadAltBase m)) x = a at hx_dig
    have ha_per : ∀ t : ℕ, a (t + n * 2) = a t := fun t ↦ by
      dsimp [a, P]
      have hdiv2 : ((t + n * 2) / 2) % n = (t / 2) % n := by
        rw [show t + n * 2 = t + 2 * n by ring, Nat.add_mul_div_left _ _ (by omega),
          Nat.add_mod_right]
      rw [Nat.add_mul_mod_self_right,
        show (⟨((t + n * 2) / 2) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(t / 2) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext hdiv2]
    have hB2 := isAlternateBase_quadAltBase hm
    have hx_val := purelyPeriodic_fin_two_value hB2
      (hx_dig ▸ isCantorRep_greedyDigit hB2.isCantorBase_altSeq hB2.hasDivergentProd_altSeq
        ⟨hx_Ico.1, hx_Ico.2.le⟩) (by omega : 0 < n) ha_per
    rw [altProd_quadAltBase, quadAltBase_one] at hx_val
    have hx_sum_eq : ∑ i : Fin n,
          ((a (2 * (i : ℕ)) : ℝ) * quadBeta2 m + (a (2 * (i : ℕ) + 1) : ℝ)) *
            (quadPisotDelta m) ^ (n - 1 - (i : ℕ)) =
        ∑ i : Fin n,
          (((blocks i).1 : ℝ) * quadBeta2 m + ((blocks i).2 : ℝ)) *
            (quadPisotDelta m) ^ (n - 1 - (i : ℕ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have ha_ev : a (2 * (i : ℕ)) = (blocks i).1 := by
        dsimp [a, P]; simp [Nat.mod_eq_of_lt i.isLt]
      have ha_od : a (2 * (i : ℕ) + 1) = (blocks i).2 := by
        dsimp [a, P]
        rw [show (2 * (i : ℕ) + 1) % 2 = 1 by omega, show (2 * (i : ℕ) + 1) / 2 = (i : ℕ) by omega]
        simp [Nat.mod_eq_of_lt i.isLt]
      rw [ha_ev, ha_od]
    have hdn_ne : (quadPisotDelta m) ^ n - 1 ≠ 0 :=
      (sub_pos.mpr (one_lt_pow₀ (one_lt_quadPisotDelta m) (by omega))).ne'
    have hxq : x = (q : ℝ) :=
      mul_right_cancel₀ hdn_ne ((hx_val.trans hx_sum_eq).trans (h_sum.trans hsum_d.symm))
    rw [← hxq, hx_dig, isPurelyPeriodicSeq_iff]
    exact ⟨n * 2, by omega, ha_per⟩

/-- For `1 ≤ m`, `quadAltBase m` satisfies the pure periodicity property `HasPurePeriodicity`. -/
theorem hasPurePeriodicity_quadAltBase {m : ℕ} (hm : 1 ≤ m) :
    HasPurePeriodicity (quadAltBase m) :=
  (hasPurePeriodicity_iff _).mpr
    ⟨1, zero_lt_one, fun _ hq ↦ isPurelyPeriodicSeq_quadAltBase_of_rat hm hq⟩

/-- For `1 ≤ m`, `purePeriodicitySup (quadAltBase m) = 1`. -/
theorem purePeriodicitySup_quadAltBase {m : ℕ} (hm : 1 ≤ m) :
    purePeriodicitySup (quadAltBase m) = 1 := by
  refine le_antisymm (purePeriodicitySup_mem_Ioc (hasPurePeriodicity_quadAltBase hm)).2 ?_
  rw [purePeriodicitySup_def]
  exact le_csSup ⟨1, fun _ h ↦ h.1.2⟩
    ⟨⟨zero_le_one, le_rfl⟩, fun _ hq ↦ isPurelyPeriodicSeq_quadAltBase_of_rat hm hq⟩

private lemma finite_block_sum_eq_mul_pow {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {z : ℝ} {a : ℕ → ℕ} (hrep : IsCantorRep (altSeq B) z a)
    {n : ℕ} (hz_after : ∀ t ≥ n * p, a t = 0) :
    z * (altProd B) ^ n =
      ∑ i : Fin n, altBlockDigit B a (i : ℕ) * (altProd B) ^ (n - 1 - (i : ℕ)) := by
  have hδ0 : altProd B ≠ 0 := hB.altProd_ne_zero
  have hhas := (isCantorRep_altSeq_iff_hasSum_altBlockDigit hB).mp hrep
  have hfin : HasSum (fun k : ℕ ↦ altBlockDigit B a k / (altProd B) ^ (k + 1))
      (∑ k ∈ Finset.range n, altBlockDigit B a k / (altProd B) ^ (k + 1)) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    have hblk0 : altBlockDigit B a k = 0 := by
      rw [altBlockDigit_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hz_after _ ((Nat.mul_le_mul_right p hk).trans (Nat.le_add_right _ _)),
        Nat.cast_zero, zero_mul]
    rw [hblk0, zero_div]
  rw [hhas.unique hfin, Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun k ↦ altBlockDigit B a k * (altProd B) ^ (n - 1 - k)) n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero (k + 1) hδ0), mul_assoc, ← pow_add,
    show n - 1 - k + (k + 1) = n by omega]

private lemma altFinSet_singleton_subset_altFinSet_quadAltBase {m : ℕ} (hm : 1 ≤ m) :
    altFinSet ![quadPisotDelta m] ⊆ altFinSet (quadAltBase m) := by
  intro z hz
  rw [mem_altFinSet_iff, isFiniteSeq_iff] at hz
  obtain ⟨K, hK⟩ := eventually_atTop.mp hz.2
  let n : ℕ := K + 2
  have hn : 2 ≤ n := by dsimp [n]; omega
  obtain ⟨hd_le_all, hd_succ_all⟩ := greedyDigit_singleton_quadPisotDelta_bounds m hz.1
  let d : Fin n → ℕ := fun i ↦ greedyDigit (altSeq ![quadPisotDelta m]) z i.val
  have hd_last : d ⟨n - 1, by omega⟩ = 0 := hK (n - 1) (by dsimp [n]; omega)
  obtain ⟨blocks, h_alph, h_sum, h_last, h_succ⟩ :=
    exists_admissible_blocks_of_quadPisotDigits hm hn (fun i ↦ hd_le_all i.val) hd_last
      (fun i _ h ↦ hd_succ_all i h)
  let P : ℕ → ℕ × ℕ := fun k ↦ if h : k < n then blocks ⟨k, h⟩ else (0, 0)
  have hP_alph : ∀ k, P k = (1, 0) ∨ ((P k).1 = 0 ∧ (P k).2 ≤ m) := fun k ↦ by
    dsimp [P]; split_ifs with hk
    · exact h_alph ⟨k, hk⟩
    · exact Or.inr ⟨rfl, Nat.zero_le m⟩
  have hP_succ : ∀ k, P k = (0, m) → P (k + 1) = (0, 0) := fun k hk ↦ by
    dsimp [P] at hk ⊢
    split_ifs at hk with hkn
    · have hne_last : k ≠ n - 1 := fun heq ↦ by
        rw [show (⟨k, hkn⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext heq] at hk
        rcases h_last with hl0 | hl1
        · rw [hl0] at hk; simp at hk; omega
        · rw [hl1] at hk; simp at hk
      obtain ⟨hk1, hblk1⟩ := h_succ ⟨k, hkn⟩ hk
      split_ifs with h'
      · exact hblk1
      · exact absurd hk1 h'
    · simp at hk; omega
  have hP_zero : ∀ k, ∃ j ≥ k, (P j).1 = 0 := fun k ↦
    ⟨max k n, le_max_left k n, by
      have hnot : ¬ max k n < n := by omega
      simp [P, hnot]⟩
  obtain ⟨x, hx_Ico, hx_dig⟩ :=
    exists_mem_Ico_greedyDigit_quadAltBase_of_blocks hm hP_alph hP_succ hP_zero
  let a : ℕ → ℕ := fun t ↦ if t % 2 = 0 then (P (t / 2)).1 else (P (t / 2)).2
  change greedyDigit (altSeq (quadAltBase m)) x = a at hx_dig
  have ha_zero : ∀ t ≥ n * 2, a t = 0 := fun t ht ↦ by
    have hnot : ¬ t / 2 < n := by omega
    simp [a, P, hnot]
  have hB2 := isAlternateBase_quadAltBase hm
  have hB1 := isAlternateBase_singleton_quadPisotDelta m
  have hx_mul := finite_block_sum_eq_mul_pow hB2
    (hx_dig ▸ isCantorRep_greedyDigit hB2.isCantorBase_altSeq hB2.hasDivergentProd_altSeq
      ⟨hx_Ico.1, hx_Ico.2.le⟩) ha_zero
  have hz_mul := finite_block_sum_eq_mul_pow hB1
    (isCantorRep_greedyDigit hB1.isCantorBase_altSeq hB1.hasDivergentProd_altSeq
      ⟨hz.1.1, hz.1.2.le⟩) (n := n) (fun t ht ↦ hK t (by dsimp [n] at ht; omega))
  rw [altProd_quadAltBase] at hx_mul
  rw [altProd_singleton_quadPisotDelta] at hz_mul
  have hx_sum : ∑ i : Fin n,
        altBlockDigit (quadAltBase m) a (i : ℕ) * (quadPisotDelta m) ^ (n - 1 - (i : ℕ)) =
      ∑ i : Fin n, (((blocks i).1 : ℝ) * quadBeta2 m + ((blocks i).2 : ℝ)) *
        (quadPisotDelta m) ^ (n - 1 - (i : ℕ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [altBlockDigit_fin_two, quadAltBase_one]
    have ha_ev : a (2 * (i : ℕ)) = (blocks i).1 := by dsimp [a, P]; simp [i.isLt]
    have ha_od : a (2 * (i : ℕ) + 1) = (blocks i).2 := by
      dsimp [a, P]
      have h1 : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
      have h2 : (2 * (i : ℕ) + 1) / 2 = (i : ℕ) := by omega
      rw [h1, h2]; simp [i.isLt]
    rw [ha_ev, ha_od]
  have hz_sum : ∑ i : Fin n, altBlockDigit ![quadPisotDelta m]
        (greedyDigit (altSeq ![quadPisotDelta m]) z) (i : ℕ) *
        (quadPisotDelta m) ^ (n - 1 - (i : ℕ)) =
      ∑ i : Fin n, (d i : ℝ) * (quadPisotDelta m) ^ (n - 1 - (i : ℕ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [altBlockDigit_def, Fin.sum_univ_one, altWeightVec_singleton_zero]
    simp [d]
  have hxz : x = z := mul_right_cancel₀ (pow_pos (quadPisotDelta_pos m) n).ne'
    ((hx_mul.trans hx_sum).trans (h_sum.trans (hz_mul.trans hz_sum).symm))
  rw [← hxz, mem_altFinSet_iff, isFiniteSeq_iff, hx_dig]
  exact ⟨hx_Ico, eventually_atTop.mpr ⟨n * 2, ha_zero⟩⟩

/-- For `1 ≤ m`, `quadAltBase m` satisfies the finiteness property `HasFinitenessProperty` (F). -/
theorem hasFinitenessProperty_quadAltBase {m : ℕ} (hm : 1 ≤ m) :
    HasFinitenessProperty (quadAltBase m) := by
  have hsub : altFinSet (quadAltBase m) ⊆
      (Algebra.adjoin ℤ ({quadPisotDelta m} : Set ℝ) : Set ℝ) := by
    obtain ⟨hw0, hw1⟩ := altWeightVec_fin_two (quadAltBase m)
    refine altFinSet_subset_adjoin_int_of_altWeightVec (isAlternateBase_quadAltBase hm)
      (altProd_quadAltBase m) ?_
    rintro ⟨_ | _ | j, hj⟩
    · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, hw0, quadAltBase_one, quadBeta2_def]
      exact sub_mem (Algebra.self_mem_adjoin_singleton ℤ _) (one_mem _)
    · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, hw1]; exact one_mem _
    · omega
  rw [hasFinitenessProperty_iff]
  intro x hx y hy
  exact ⟨fun hadd ↦ altFinSet_singleton_subset_altFinSet_quadAltBase hm
      (mem_altFinSet_singleton_quadPisotDelta_of_mem_adjoin_int m hadd
        (add_mem (hsub hx) (hsub hy))),
    fun hsub_mem ↦ altFinSet_singleton_subset_altFinSet_quadAltBase hm
      (mem_altFinSet_singleton_quadPisotDelta_of_mem_adjoin_int m hsub_mem
        (sub_mem (hsub hx) (hsub hy)))⟩

/-! ### 4. Worked Example (`r = 3 / 4`, `m = 2`) -/

private lemma shiftSeq_periodicMod {L : ℕ} [NeZero L] (v : Fin L → ℕ) (i t : ℕ) :
    shiftSeq (fun k ↦ v ⟨k % L, Nat.mod_lt k (NeZero.pos L)⟩) i t =
      v ⟨(i % L + t) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  rw [shiftSeq_apply]; congr 1; ext; simp [Nat.add_mod]

/-- In Rényi base `![quadPisotDelta 2]` (`δ = (3 + √13) / 2`), the greedy expansion of `3 / 4` is
`(2 1 1 2 3 0)^ω`. -/
theorem greedyDigit_singleton_quadPisotDelta_two_three_quarters :
    greedyDigit (altSeq ![quadPisotDelta 2]) (3 / 4) =
      fun k ↦ ![2, 1, 1, 2, 3, 0] ⟨k % 6, Nat.mod_lt k (by omega)⟩ := by
  let v : Fin 6 → ℕ := ![2, 1, 1, 2, 3, 0]
  let a : ℕ → ℕ := fun k ↦ v ⟨k % 6, Nat.mod_lt k (by omega)⟩
  have hB := isAlternateBase_singleton_quadPisotDelta 2
  have hstep : ∀ r : Fin 6,
      toLex (fun t ↦ v ⟨(r.val + t) % 6, Nat.mod_lt _ (by omega)⟩) <
        toLex (quasiGreedyOne (altSeq ![quadPisotDelta 2])) := by
    intro r
    rw [quasiGreedyOne_singleton_quadPisotDelta 2]
    fin_cases r
    · exact toLex_lt_zero (by simp [v])
    · exact toLex_lt_zero (by simp [v])
    · exact toLex_lt_zero (by simp [v])
    · exact toLex_lt_zero (by simp [v])
    · refine toLex_lt_of_at 2 (fun t ht ↦ ?_) (by simp [v])
      interval_cases t <;> simp [v]
    · exact toLex_lt_zero (by simp [v])
  obtain ⟨x, hx_Ico, hx_dig⟩ := (exists_mem_Ico_greedyDigit_eq_iff hB.isCantorBase_altSeq
    hB.hasDivergentProd_altSeq a).mpr fun i ↦ by
      have hsh : shiftBase (altSeq ![quadPisotDelta 2]) i = altSeq ![quadPisotDelta 2] := by
        simpa using shiftBase_altSeq_mul ![quadPisotDelta 2] i
      have hfun : shiftSeq a i =
          fun t ↦ v ⟨(i % 6 + t) % 6, Nat.mod_lt _ (by omega)⟩ :=
        funext (shiftSeq_periodicMod v i)
      rw [hsh, hfun]
      exact hstep ⟨i % 6, Nat.mod_lt i (by omega)⟩
  have hval := eventuallyPeriodic_altSeq_value hB
    (hx_dig ▸ isCantorRep_greedyDigit hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
      ⟨hx_Ico.1, hx_Ico.2.le⟩) (r := 0) (s := 6) (by omega)
    (fun t _ ↦ by dsimp [a]; congr 1; exact Fin.ext (Nat.add_mod_right t 6))
  change x * (altProd ![quadPisotDelta 2]) ^ 0 *
    ((altProd ![quadPisotDelta 2]) ^ 6 - 1) = _ at hval
  rw [altProd_singleton_quadPisotDelta, pow_zero, mul_one, Fin.sum_univ_one, eval_altPreperiodPoly,
    Finset.sum_range_zero, mul_zero, zero_add, eval_altPeriodPoly, altWeightVec_singleton_zero,
    mul_one] at hval
  have hsum_eval : ∑ k ∈ Finset.range 6,
        (a ((0 + k) * 1 + 0) : ℝ) * (quadPisotDelta 2) ^ (6 - 1 - k) =
      (3 / 4 : ℝ) * ((quadPisotDelta 2) ^ 6 - 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a, v]
    norm_num
    linear_combination -(3 / 4 * (quadPisotDelta 2) ^ 4 + 1 / 4 * (quadPisotDelta 2) ^ 3 +
      1 / 2 * (quadPisotDelta 2) ^ 2 + 3 / 4 * quadPisotDelta 2 + 3 / 4) *
      quadPisotDelta_sq_sub 2
  have hdn_ne : (quadPisotDelta 2) ^ 6 - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_pow₀ (one_lt_quadPisotDelta 2) (by omega))).ne'
  exact (mul_right_cancel₀ hdn_ne (hval.trans hsum_eval)) ▸ hx_dig

/-- In the alternate base `quadAltBase 2` (`((5 + √13) / 6, (1 + √13) / 2)`), the greedy expansion
of `3 / 4` is `(1 0 0 0 0 1 1 0 0 2 0 0)^ω`. -/
theorem greedyDigit_quadAltBase_two_three_quarters :
    greedyDigit (altSeq (quadAltBase 2)) (3 / 4) =
      fun k ↦ ![1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0] ⟨k % 12, Nat.mod_lt k (by omega)⟩ := by
  let blk : Fin 6 → ℕ × ℕ := ![(1, 0), (0, 0), (0, 1), (1, 0), (0, 2), (0, 0)]
  let P : ℕ → ℕ × ℕ := fun k ↦ blk ⟨k % 6, Nat.mod_lt k (by omega)⟩
  have hblk_alph : ∀ r : Fin 6, blk r = (1, 0) ∨ ((blk r).1 = 0 ∧ (blk r).2 ≤ 2) := by
    intro r; fin_cases r <;> simp [blk]
  have hblk_eq02 : ∀ r : Fin 6, blk r = (0, 2) → r.val = 4 := by
    intro r hr; fin_cases r <;> simp [blk] at hr ⊢
  have hP_succ : ∀ k, P k = (0, 2) → P (k + 1) = (0, 0) := fun k hk ↦ by
    have hr4 : k % 6 = 4 := hblk_eq02 ⟨k % 6, Nat.mod_lt k (by omega)⟩ hk
    have hmod1 : (k + 1) % 6 = 5 := by omega
    dsimp [P]
    rw [show (⟨(k + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = 5 from Fin.ext hmod1]; rfl
  have hP_zero : ∀ k, ∃ j ≥ k, (P j).1 = 0 := fun k ↦
    ⟨6 * k + 1, by omega, by
      dsimp [P]
      rw [show (⟨(6 * k + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = 1 from Fin.ext (by simp)]
      rfl⟩
  obtain ⟨x, hx_Ico, hx_dig⟩ := exists_mem_Ico_greedyDigit_quadAltBase_of_blocks
    (by omega : 1 ≤ 2) (fun k ↦ hblk_alph ⟨k % 6, _⟩) hP_succ hP_zero
  let w : ℕ → ℕ := fun k ↦ ![1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0] ⟨k % 12, Nat.mod_lt k (by omega)⟩
  have hr12_eq : ∀ r : Fin 12,
      (if r.val % 2 = 0 then (blk ⟨r.val / 2, by omega⟩).1 else (blk ⟨r.val / 2, by omega⟩).2) =
        ![1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0] r := by
    intro r; fin_cases r <;> simp [blk]
  have haw : (fun t ↦ if t % 2 = 0 then (P (t / 2)).1 else (P (t / 2)).2) = w := by
    ext t; dsimp [P, w]
    have hmod2 : t % 2 = (t % 12) % 2 := by omega
    have hdiv6 : (t / 2) % 6 = (t % 12) / 2 := by omega
    rw [hmod2, show (⟨(t / 2) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
      ⟨(t % 12) / 2, by omega⟩ from Fin.ext hdiv6]
    exact hr12_eq ⟨t % 12, Nat.mod_lt t (by omega)⟩
  rw [haw] at hx_dig
  have hB2 := isAlternateBase_quadAltBase (by omega : 1 ≤ 2)
  have hx_val := purelyPeriodic_fin_two_value hB2
    (hx_dig ▸ isCantorRep_greedyDigit hB2.isCantorBase_altSeq hB2.hasDivergentProd_altSeq
      ⟨hx_Ico.1, hx_Ico.2.le⟩) (n := 6) (by omega)
    (fun t ↦ by dsimp [w]; congr 1; exact Fin.ext (Nat.add_mod_right t 12))
  rw [altProd_quadAltBase, quadAltBase_one, quadBeta2_def] at hx_val
  have hsum_eval : ∑ i : Fin 6,
        ((w (2 * (i : ℕ)) : ℝ) * (quadPisotDelta 2 - 1) + (w (2 * (i : ℕ) + 1) : ℝ)) *
          (quadPisotDelta 2) ^ (6 - 1 - (i : ℕ)) =
      (3 / 4 : ℝ) * ((quadPisotDelta 2) ^ 6 - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      ((w (2 * j) : ℝ) * (quadPisotDelta 2 - 1) + (w (2 * j + 1) : ℝ)) *
        (quadPisotDelta 2) ^ (6 - 1 - j)) 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, w]
    norm_num
    linear_combination (1 / 4 * (quadPisotDelta 2) ^ 4 - 1 / 4 * (quadPisotDelta 2) ^ 3 -
      1 / 2 * (quadPisotDelta 2) ^ 2 + 1 / 4 * quadPisotDelta 2 - 3 / 4) *
      quadPisotDelta_sq_sub 2
  have hdn_ne : (quadPisotDelta 2) ^ 6 - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_pow₀ (one_lt_quadPisotDelta 2) (by omega))).ne'
  exact (mul_right_cancel₀ hdn_ne (hx_val.trans hsum_eval)) ▸ hx_dig


end Papers.arxiv_2402_01367
