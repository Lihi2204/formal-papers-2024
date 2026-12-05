module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11319.Defs
public import TauCeti.Computability.AutomaticSequence

import PaperLib.Computability.AutomaticSequence.Basic
import PaperLib.Computability.AutomaticSequence.Decimation

/-!
# Two-Sequence Finiteness and Automaticity of Consecutive Ratio Sequences

This module formalizes the two-sequence finiteness bounds and automaticity transfer theorems
(`Theorem 4.1` / `\label{main}`) from Section 4 of Miska, Sobolewski, and Ulas
(`arXiv:2412.11319v2`), covering both universal rational-function ratio sequences in `ℚ(a, b)`
and fixed-integer specializations `(a, b : ℤ)` in `ℚ` and `OnePoint ℝ`.

## Main declarations

* `finite_and_ncard_twoSeqRatFuncRatioSet_le`, `finite_and_ncard_seqRatioSet_twoSeqMetaFib_le`: if
  `twoSeqResetSet u v` has bounded gaps `≤ c` (`0 < c`), then `twoSeqRatFuncRatioSet u v` and every
  integer specialization `seqRatioSet (twoSeqMetaFib a b u v)` are finite of cardinality at most
  `4 ^ (c - 1) + 1`.
* `isAutomatic_twoSeqMetaFibRatRatio`, `isAutomatic_projRatioSeq_twoSeqMetaFib`: if
  `twoSeqResetSet u v` has bounded gaps `≤ c` (`0 < c`) and `u`, `v` are `k`-automatic, then both
  `twoSeqMetaFibRatRatio u v` and every integer specialization
  `projRatioSeq (twoSeqMetaFib a b u v)` are `k`-automatic.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 4
  `\label{sec:fin_auto}`, Theorem 4.1 (`\label{main}`, lines 272–307):
  `finite_and_ncard_twoSeqRatFuncRatioSet_le`, `finite_and_ncard_seqRatioSet_twoSeqMetaFib_le`,
  `isAutomatic_twoSeqMetaFibRatRatio`, `isAutomatic_projRatioSeq_twoSeqMetaFib`.

## Formalization notes

* In `arXiv:2412.11319v2`, equation `\label{fdefinition2}` (line 267) omits the coefficient `b` on
  the second summand (`a \tilde{f}(n - 1 - u_n) + \tilde{f}(n - 2 - v_n)`), whereas `\tilde{f}(2) =
  a + b` and `\label{cases}` use `a \tilde{f}(n - 1 - u_n) + b \tilde{f}(n - 2 - v_n)`.
-/

public section

open scoped OnePoint

namespace Papers.arxiv_2412_11319

open TauCeti

/-! ### 1. Internal rational-function abbreviations and fractional step operators -/

private noncomputable def ratD1 : MetaFibRatField := paramA + paramB
private noncomputable def ratD2 : MetaFibRatField := paramA ^ 2 + paramA * paramB + paramB
private noncomputable def ratD3 : MetaFibRatField :=
  paramA ^ 3 + paramA ^ 2 * paramB + 2 * paramA * paramB + paramB ^ 2

private noncomputable def resetPair1 : MetaFibRatField × MetaFibRatField := (1, ratD1)
private noncomputable def resetPair2 : MetaFibRatField × MetaFibRatField :=
  (ratD2 / ratD1, ratD3 / ratD2)
private noncomputable def resetPair3 : MetaFibRatField × MetaFibRatField :=
  (ratD2 / ratD1, ratD1 ^ 2 / ratD2)

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private noncomputable def twoSeqRatioNext (p : MetaFibRatField × MetaFibRatField)
    (b : Fin 2 × Fin 2) : MetaFibRatField :=
  if b.1 = 0 then
    if b.2 = 0 then paramA + paramB / p.2 else paramA + paramB / (p.2 * p.1)
  else
    if b.2 = 0 then (paramA + paramB) / p.2 else paramA / p.2 + paramB / (p.2 * p.1)

private noncomputable def twoSeqRatioStep (p : MetaFibRatField × MetaFibRatField)
    (b : Fin 2 × Fin 2) : MetaFibRatField × MetaFibRatField :=
  (p.2, twoSeqRatioNext p b)

private noncomputable def twoSeqRatioWalk (p : MetaFibRatField × MetaFibRatField) :
    ∀ {m : ℕ}, (Fin m → Fin 2 × Fin 2) → MetaFibRatField × MetaFibRatField
  | 0, _ => p
  | m + 1, w =>
    twoSeqRatioStep (twoSeqRatioWalk p (fun i : Fin m ↦ w i.castSucc)) (w (Fin.last m))

private lemma twoSeqMetaFibRatRatio_step_eq (u v : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n) :
    twoSeqMetaFibRatRatio u v n =
      twoSeqRatioNext (twoSeqMetaFibRatRatio u v (n - 2), twoSeqMetaFibRatRatio u v (n - 1))
        (u (n + 1), v (n + 1)) := by
  rcases fin2_cases (u (n + 1)) with hu | hu <;> rcases fin2_cases (v (n + 1)) with hv | hv
  · simp [twoSeqRatioNext, hu, hv, twoSeqMetaFibRatRatio_of_zero_zero u v hn hu hv]
  · simp [twoSeqRatioNext, hu, hv, twoSeqMetaFibRatRatio_of_zero_one u v hn hu hv]
  · simp [twoSeqRatioNext, hu, hv, twoSeqMetaFibRatRatio_of_one_zero u v hn hu hv]
  · simp [twoSeqRatioNext, hu, hv, twoSeqMetaFibRatRatio_of_one_one u v hn hu hv]

private lemma twoSeqMetaFibRatRatio_pair_succ (u v : ℕ → Fin 2) {k : ℕ} (hk : 1 ≤ k) :
    (twoSeqMetaFibRatRatio u v k, twoSeqMetaFibRatRatio u v (k + 1)) =
      twoSeqRatioStep (twoSeqMetaFibRatRatio u v (k - 1), twoSeqMetaFibRatRatio u v k)
        (u (k + 2), v (k + 2)) := by
  ext
  · rfl
  · simp only [twoSeqRatioStep]
    rw [twoSeqMetaFibRatRatio_step_eq u v (by omega), show k + 1 - 2 = k - 1 by omega,
      show k + 1 - 1 = k by omega]

private lemma twoSeqMetaFibRatRatio_pair_walk (u v : ℕ → Fin 2) (r m : ℕ) :
    (twoSeqMetaFibRatRatio u v (r + m), twoSeqMetaFibRatRatio u v (r + m + 1)) =
      twoSeqRatioWalk (twoSeqMetaFibRatRatio u v r, twoSeqMetaFibRatRatio u v (r + 1))
        (fun i : Fin m ↦ (u (r + 3 + i.1), v (r + 3 + i.1))) := by
  induction m with
  | zero => simp [twoSeqRatioWalk]
  | succ m ih =>
    have hstep := twoSeqMetaFibRatRatio_pair_succ u v (k := r + m + 1) (by omega)
    rw [show r + m + 1 - 1 = r + m by omega, show r + m + 1 + 2 = r + 3 + m by omega] at hstep
    rw [show r + (m + 1) = r + m + 1 by omega, hstep, ih]
    simp [twoSeqRatioWalk, Fin.val_castSucc, Fin.val_last]

private lemma algebra_step_d1_div : paramA + paramB / (paramA + paramB) = ratD2 / ratD1 := by
  rw [add_div' _ _ _ paramA_add_paramB_ne_zero]; simp only [ratD1, ratD2]; congr 1; ring

private lemma ncard_le_of_subset_finset {α : Type*} {s : Set α} {t : Finset α} {b : ℕ}
    (hsub : s ⊆ (t : Set α)) (hcard : t.card ≤ b) : s.Finite ∧ s.ncard ≤ b :=
  ⟨t.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub t.finite_toSet).trans (by simpa)⟩

/-! ### 2. Reset-set gap lemmas and genuine reset-pair classification -/

private lemma exists_mem_between_of_hasBoundedGaps {S : Set ℕ} {c : ℕ}
    (h0 : 0 ∈ S) (hgaps : HasBoundedGaps S c) (n : ℕ) :
    ∃ k : ℕ, Nat.nth (· ∈ S) k ≤ n ∧ n < Nat.nth (· ∈ S) (k + 1) ∧
      Nat.nth (· ∈ S) (k + 1) ≤ Nat.nth (· ∈ S) k + c := by
  rw [hasBoundedGaps_iff] at hgaps
  rcases hgaps with ⟨hinf, hstep⟩
  have hrec : ∀ m : ℕ, ∃ k : ℕ, Nat.nth (· ∈ S) k ≤ m ∧ m < Nat.nth (· ∈ S) (k + 1) := by
    intro m
    induction m with
    | zero =>
      have hnth0 : Nat.nth (· ∈ S) 0 = 0 := nth_zero_of_zero_mem h0
      have hlt01 : Nat.nth (· ∈ S) 0 < Nat.nth (· ∈ S) 1 :=
        (Nat.nth_lt_nth hinf).mpr Nat.zero_lt_one
      exact ⟨0, hnth0.le, by simpa [hnth0] using hlt01⟩
    | succ m ih =>
      obtain ⟨k, hle, hlt⟩ := ih
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
      · have heq' : m + 1 = Nat.nth (· ∈ S) (k + 1) := heq
        exact ⟨k + 1, heq'.symm.le, heq' ▸ (Nat.nth_lt_nth hinf).mpr (Nat.lt_succ_self (k + 1))⟩
      · exact ⟨k, Nat.le_succ_of_le hle, hlt'⟩
  obtain ⟨k, hle, hlt⟩ := hrec n
  exact ⟨k, hle, hlt, hstep k⟩

private lemma exists_reset_in_window_of_hasBoundedGaps {S : Set ℕ} {c : ℕ} (hc : 0 < c)
    (h0 : 0 ∈ S) (hgaps : HasBoundedGaps S c) (a : ℕ) :
    ∃ r ∈ S, a ≤ r ∧ r ≤ a + c - 1 := by
  obtain ⟨k, hle, hlt, hstep⟩ := exists_mem_between_of_hasBoundedGaps h0 hgaps (a + c - 1)
  rw [hasBoundedGaps_iff] at hgaps
  exact ⟨Nat.nth (· ∈ S) k, Nat.nth_mem_of_infinite hgaps.1 k, by omega, hle⟩

private lemma exists_mem_between_ge_two {S : Set ℕ} {c n : ℕ} (h0 : 0 ∈ S)
    (hgaps : HasBoundedGaps S c) (hn : Nat.nth (· ∈ S) 2 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 ≤ Nat.nth (· ∈ S) k ∧ Nat.nth (· ∈ S) k ≤ n ∧
      n < Nat.nth (· ∈ S) (k + 1) ∧ Nat.nth (· ∈ S) (k + 1) ≤ Nat.nth (· ∈ S) k + c := by
  obtain ⟨k, hle, hlt, hstep⟩ := exists_mem_between_of_hasBoundedGaps h0 hgaps n
  rw [hasBoundedGaps_iff] at hgaps
  have hk2 : 2 ≤ k := by
    by_contra hlt2
    have hle2 : Nat.nth (· ∈ S) (k + 1) ≤ Nat.nth (· ∈ S) 2 :=
      (Nat.nth_le_nth hgaps.1).mpr (by omega)
    omega
  exact ⟨k, hk2, hk2.trans ((Nat.nth_strictMono hgaps.1).id_le k), hle, hlt, hstep⟩

private lemma succ_notMem_twoSeqResetSet {u v : ℕ → Fin 2} {r : ℕ} (hr0 : r ≠ 0)
    (hr : r ∈ twoSeqResetSet u v) : r + 1 ∉ twoSeqResetSet u v := by
  rw [mem_twoSeqResetSet_iff] at hr ⊢
  rcases hr with ⟨_, _, hv1, _⟩ | rfl
  · rintro (⟨_, hv1_zero, _, _⟩ | hzero)
    · rw [hv1] at hv1_zero; exact absurd hv1_zero (by decide)
    · omega
  · exact False.elim (hr0 rfl)

private lemma two_le_of_hasBoundedGaps_twoSeqResetSet {u v : ℕ → Fin 2} {c : ℕ} (hc : 0 < c)
    (hgaps : HasBoundedGaps (twoSeqResetSet u v) c) : 2 ≤ c := by
  rw [hasBoundedGaps_iff] at hgaps
  rcases hgaps with ⟨hinf, hstep⟩
  let n1 := Nat.nth (· ∈ twoSeqResetSet u v) 1
  let n2 := Nat.nth (· ∈ twoSeqResetSet u v) 2
  have h01 : 0 < n1 := by
    rw [← nth_twoSeqResetSet_zero u v]
    exact (Nat.nth_lt_nth hinf).mpr Nat.zero_lt_one
  have h12 : n1 < n2 := (Nat.nth_lt_nth hinf).mpr (by omega)
  have hnot_succ := succ_notMem_twoSeqResetSet (r := n1) (by omega) (Nat.nth_mem_of_infinite hinf 1)
  have hne_succ : n2 ≠ n1 + 1 := fun heq ↦ hnot_succ (heq ▸ Nat.nth_mem_of_infinite hinf 2)
  have hgap : n2 ≤ n1 + c := hstep 1
  have hc1 : c ≠ 1 := by omega
  omega

private lemma resetBasePairs_def_aux :
    ({resetPair1, resetPair2, resetPair3} : Finset (MetaFibRatField × MetaFibRatField)).card ≤ 3 :=
  by
  classical
  exact (Finset.card_insert_le resetPair1 {resetPair2, resetPair3}).trans
    (Nat.add_le_add_right (Finset.card_insert_le resetPair2 {resetPair3}) 1)

private noncomputable def resetBasePairs : Finset (MetaFibRatField × MetaFibRatField) := by
  classical exact {resetPair1, resetPair2, resetPair3}

private noncomputable def resetBaseValues : Finset MetaFibRatField := by
  classical exact {1, ratD1, ratD2 / ratD1, ratD3 / ratD2, ratD1 ^ 2 / ratD2}

private lemma card_resetBasePairs_le : resetBasePairs.card ≤ 3 := resetBasePairs_def_aux

private lemma card_resetBaseValues_le : resetBaseValues.card ≤ 5 := by
  classical
  have h1 := Finset.card_insert_le (1 : MetaFibRatField)
    {ratD1, ratD2 / ratD1, ratD3 / ratD2, ratD1 ^ 2 / ratD2}
  have h2 := Finset.card_insert_le ratD1 {ratD2 / ratD1, ratD3 / ratD2, ratD1 ^ 2 / ratD2}
  have h3 := Finset.card_insert_le (ratD2 / ratD1) {ratD3 / ratD2, ratD1 ^ 2 / ratD2}
  have h4 := Finset.card_insert_le (ratD3 / ratD2) {ratD1 ^ 2 / ratD2}
  have h5 : ({ratD1 ^ 2 / ratD2} : Finset MetaFibRatField).card = 1 := Finset.card_singleton _
  dsimp only [resetBaseValues]; omega

private lemma mem_resetBaseValues_of_mem_resetBasePairs {p : MetaFibRatField × MetaFibRatField}
    (hp : p ∈ resetBasePairs) : p.1 ∈ resetBaseValues ∧ p.2 ∈ resetBaseValues := by
  classical
  simp only [resetBasePairs, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp [resetPair1, resetPair2, resetPair3, resetBaseValues]

private lemma twoSeqMetaFibRatRatio_pair_zero_mem (u v : ℕ → Fin 2) :
    (twoSeqMetaFibRatRatio u v 0, twoSeqMetaFibRatRatio u v 1) ∈ resetBasePairs := by
  classical simp [resetBasePairs, resetPair1, ratD1]

private lemma twoSeqMetaFibRatRatio_pair_mem_of_two_le (u v : ℕ → Fin 2) {r : ℕ} (hr2 : 2 ≤ r)
    (hmem : r ∈ twoSeqResetSet u v) :
    (twoSeqMetaFibRatRatio u v r, twoSeqMetaFibRatRatio u v (r + 1)) ∈ resetBasePairs := by
  classical
  rw [mem_twoSeqResetSet_iff] at hmem
  rcases hmem with ⟨hu, hv0, hv1, hv2⟩ | rfl
  · rcases hu with ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩
    · rw [twoSeqMetaFibRatRatio_pair_of_zero_one u v hr2 hu0 hu1 hv0 hv1 hv2]
      simp [resetBasePairs, resetPair1, ratD1]
    · rcases fin2_cases (u (r + 2)) with hu2 | hu2
      · rw [twoSeqMetaFibRatRatio_pair_of_one_zero_zero u v hr2 hu0 hu1 hu2 hv0 hv1 hv2]
        simp [resetBasePairs, resetPair2, ratD1, ratD2, ratD3]
      · rw [twoSeqMetaFibRatRatio_pair_of_one_zero_one u v hr2 hu0 hu1 hu2 hv0 hv1 hv2]
        simp [resetBasePairs, resetPair3, ratD1, ratD2]
  · omega

/-! ### 3. Two-sequence finiteness and automaticity -/

private noncomputable def twoSeqReachPairs (S : Finset (MetaFibRatField × MetaFibRatField))
    (m : ℕ) : Finset (MetaFibRatField × MetaFibRatField) := by
  classical exact S.biUnion fun p ↦ Finset.univ.image (twoSeqRatioWalk p (m := m))

private noncomputable def twoSeqZeroVSecond (T : Finset (MetaFibRatField × MetaFibRatField)) :
    Finset MetaFibRatField := by
  classical
  exact T.biUnion fun p ↦
    ({(0 : Fin 2), 1} : Finset (Fin 2)).image fun eu ↦ (twoSeqRatioStep p (eu, 0)).2

private lemma mem_twoSeqReachPairs {S : Finset (MetaFibRatField × MetaFibRatField)}
    {p : MetaFibRatField × MetaFibRatField} (hp : p ∈ S) {m : ℕ} (w : Fin m → Fin 2 × Fin 2) :
    twoSeqRatioWalk p w ∈ twoSeqReachPairs S m := by
  classical
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩⟩

private lemma card_twoSeqReachPairs_le (S : Finset (MetaFibRatField × MetaFibRatField)) (m : ℕ) :
    (twoSeqReachPairs S m).card ≤ S.card * 4 ^ m := by
  classical
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans
    (by simp [Fintype.card_pi, Fintype.card_prod]))

private lemma mem_twoSeqZeroVSecond {T : Finset (MetaFibRatField × MetaFibRatField)}
    {p : MetaFibRatField × MetaFibRatField} (hp : p ∈ T) (eu : Fin 2) :
    (twoSeqRatioStep p (eu, 0)).2 ∈ twoSeqZeroVSecond T := by
  classical
  refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨eu, ?_, rfl⟩⟩
  rcases fin2_cases eu with rfl | rfl <;> simp

private lemma card_twoSeqZeroVSecond_le (T : Finset (MetaFibRatField × MetaFibRatField)) :
    (twoSeqZeroVSecond T).card ≤ 2 * T.card := by
  classical
  have hcard2 : ({(0 : Fin 2), 1} : Finset (Fin 2)).card ≤ 2 := Finset.card_insert_le 0 {1}
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ ↦
    Finset.card_image_le.trans hcard2).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))

private lemma sum_three_mul_four_pow (k : ℕ) :
    5 + ∑ m ∈ Finset.range k, 3 * 4 ^ (m + 1) = 4 ^ (k + 1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

private lemma add_one_le_six_mul_four_pow (d : ℕ) : d + 1 ≤ 6 * 4 ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ']; omega

private lemma twoSeqMetaFibRatRatio_two_of_one_mem {u v : ℕ → Fin 2}
    (h1 : 1 ∈ twoSeqResetSet u v) :
    twoSeqMetaFibRatRatio u v 2 ∈ resetBaseValues := by
  classical
  rw [mem_twoSeqResetSet_iff] at h1
  rcases h1 with ⟨_, _, _, hv3⟩ | h10
  · rcases fin2_cases (u 3) with hu3 | hu3
    · rw [twoSeqMetaFibRatRatio_of_zero_zero u v (by omega) hu3 hv3,
        twoSeqMetaFibRatRatio_one, algebra_step_d1_div]; simp [resetBaseValues]
    · rw [twoSeqMetaFibRatRatio_of_one_zero u v (by omega) hu3 hv3,
        twoSeqMetaFibRatRatio_one, div_self paramA_add_paramB_ne_zero]; simp [resetBaseValues]
  · omega

private lemma ncard_twoSeqRatFuncRatioSet_le_of_two_le_nth_one {u v : ℕ → Fin 2} {c : ℕ}
    (hc2 : 2 ≤ c) (hgaps : HasBoundedGaps (twoSeqResetSet u v) c)
    (hn1 : 2 ≤ Nat.nth (· ∈ twoSeqResetSet u v) 1) :
    (twoSeqRatFuncRatioSet u v).Finite ∧ (twoSeqRatFuncRatioSet u v).ncard ≤ 4 ^ (c - 1) + 1 := by
  classical
  let A : Finset MetaFibRatField :=
    resetBaseValues ∪ (Finset.range (c - 2)).biUnion fun m ↦
      (twoSeqReachPairs resetBasePairs (m + 1)).image Prod.snd
  refine ncard_le_of_subset_finset (t := A) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    obtain ⟨k, hle, hlt, hstep⟩ :=
      exists_mem_between_of_hasBoundedGaps (zero_mem_twoSeqResetSet u v) hgaps n
    rw [hasBoundedGaps_iff] at hgaps
    let r := Nat.nth (· ∈ twoSeqResetSet u v) k
    have hr_pair : (twoSeqMetaFibRatRatio u v r, twoSeqMetaFibRatRatio u v (r + 1)) ∈
        resetBasePairs := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa [show r = 0 from nth_twoSeqResetSet_zero u v] using
          twoSeqMetaFibRatRatio_pair_zero_mem u v
      · exact twoSeqMetaFibRatRatio_pair_mem_of_two_le u v
          (hn1.trans ((Nat.nth_le_nth hgaps.1).mpr hkpos)) (Nat.nth_mem_of_infinite hgaps.1 k)
    change r ≤ n at hle
    change n < Nat.nth (· ∈ twoSeqResetSet u v) (k + 1) at hlt
    change Nat.nth (· ∈ twoSeqResetSet u v) (k + 1) ≤ r + c at hstep
    rcases eq_or_lt_of_le hle with rfl | hgt0
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _
        (mem_resetBaseValues_of_mem_resetBasePairs hr_pair).1)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt0) with rfl | hgt1
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _
          (mem_resetBaseValues_of_mem_resetBasePairs hr_pair).2)
      · let m := n - r - 2
        rw [show n = r + (m + 1) + 1 by omega]
        have hwalk := congrArg Prod.snd (twoSeqMetaFibRatRatio_pair_walk u v r (m + 1))
        dsimp only at hwalk; rw [hwalk]
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨m, Finset.mem_range.mpr (by omega),
            Finset.mem_image_of_mem Prod.snd (mem_twoSeqReachPairs hr_pair _)⟩))
  · calc
      A.card ≤ 5 + ∑ m ∈ Finset.range (c - 2), 3 * 4 ^ (m + 1) :=
        ((Finset.card_union_le _ _).trans (Nat.add_le_add card_resetBaseValues_le
          Finset.card_biUnion_le)).trans (Nat.add_le_add_left (Finset.sum_le_sum fun m _ ↦
            Finset.card_image_le.trans ((card_twoSeqReachPairs_le resetBasePairs (m + 1)).trans
              (Nat.mul_le_mul_right _ card_resetBasePairs_le))) 5)
      _ = 4 ^ (c - 2 + 1) + 1 := sum_three_mul_four_pow (c - 2)
      _ = 4 ^ (c - 1) + 1 := by rw [show c - 2 + 1 = c - 1 by omega]

private lemma tail_mem_of_nth_one_eq_one {u v : ℕ → Fin 2} {c : ℕ} (hc3 : 3 ≤ c)
    (hgaps : HasBoundedGaps (twoSeqResetSet u v) c) {n : ℕ}
    (hn : Nat.nth (· ∈ twoSeqResetSet u v) 2 ≤ n) :
    twoSeqMetaFibRatRatio u v n ∈
      (resetBaseValues ∪
        ((Finset.range (c - 3)).biUnion fun m ↦
          (twoSeqReachPairs resetBasePairs (m + 1)).image Prod.snd) ∪
        twoSeqZeroVSecond (twoSeqReachPairs resetBasePairs (c - 3))) := by
  classical
  obtain ⟨k, _, hr2, hle, hlt, hstep⟩ :=
    exists_mem_between_ge_two (zero_mem_twoSeqResetSet u v) hgaps hn
  rw [hasBoundedGaps_iff] at hgaps
  let r := Nat.nth (· ∈ twoSeqResetSet u v) k
  have hr_pair := twoSeqMetaFibRatRatio_pair_mem_of_two_le u v hr2
    (Nat.nth_mem_of_infinite hgaps.1 k)
  change r ≤ n at hle
  change n < Nat.nth (· ∈ twoSeqResetSet u v) (k + 1) at hlt
  change Nat.nth (· ∈ twoSeqResetSet u v) (k + 1) ≤ r + c at hstep
  rcases eq_or_lt_of_le hle with rfl | hgt0
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (mem_resetBaseValues_of_mem_resetBasePairs hr_pair).1)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt0) with rfl | hgt1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_resetBaseValues_of_mem_resetBasePairs hr_pair).2)
    · by_cases hlast : n < r + c - 1
      · let m := n - r - 2
        rw [show n = r + (m + 1) + 1 by omega]
        have hwalk := congrArg Prod.snd (twoSeqMetaFibRatRatio_pair_walk u v r (m + 1))
        dsimp only at hwalk; rw [hwalk]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨m, Finset.mem_range.mpr (by omega),
            Finset.mem_image_of_mem Prod.snd (mem_twoSeqReachPairs hr_pair _)⟩))
      · have hr_next_eq : Nat.nth (· ∈ twoSeqResetSet u v) (k + 1) = r + c := by omega
        have hr_next_mem : r + c ∈ twoSeqResetSet u v :=
          hr_next_eq ▸ Nat.nth_mem_of_infinite hgaps.1 (k + 1)
        have hv_zero : v (n + 1) = 0 := by
          rw [show n + 1 = r + c by omega]
          rw [mem_twoSeqResetSet_iff] at hr_next_mem
          rcases hr_next_mem with ⟨_, hv0, _, _⟩ | h0
          · exact hv0
          · omega
        have hp_prev : (twoSeqMetaFibRatRatio u v (r + (c - 3)),
            twoSeqMetaFibRatRatio u v (r + (c - 3) + 1)) ∈
              twoSeqReachPairs resetBasePairs (c - 3) := by
          rw [twoSeqMetaFibRatRatio_pair_walk u v r (c - 3)]
          exact mem_twoSeqReachPairs hr_pair _
        have hstep_last := twoSeqMetaFibRatRatio_pair_succ u v (k := r + (c - 3) + 1) (by omega)
        rw [show r + (c - 3) + 1 - 1 = r + (c - 3) by omega,
          show r + (c - 3) + 1 + 1 = n by omega,
          show r + (c - 3) + 1 + 2 = n + 1 by omega, hv_zero] at hstep_last
        have hsnd := congrArg Prod.snd hstep_last; dsimp only at hsnd; rw [hsnd]
        exact Finset.mem_union_right _ (mem_twoSeqZeroVSecond hp_prev (u (n + 1)))

private lemma ncard_twoSeqRatFuncRatioSet_le_of_nth_one_eq_one {u v : ℕ → Fin 2} {c : ℕ}
    (hc2 : 2 ≤ c) (hgaps : HasBoundedGaps (twoSeqResetSet u v) c)
    (hn1 : Nat.nth (· ∈ twoSeqResetSet u v) 1 = 1) :
    (twoSeqRatFuncRatioSet u v).Finite ∧ (twoSeqRatFuncRatioSet u v).ncard ≤ 4 ^ (c - 1) + 1 := by
  classical
  have hgaps0 := hgaps
  rw [hasBoundedGaps_iff] at hgaps
  have h1_mem : 1 ∈ twoSeqResetSet u v := hn1 ▸ Nat.nth_mem_of_infinite hgaps.1 1
  let n2 := Nat.nth (· ∈ twoSeqResetSet u v) 2
  have hn2_le : n2 ≤ 1 + c := by have h := hgaps.2 1; rw [hn1] at h; exact h
  have h012_mem : ∀ n < 3, twoSeqMetaFibRatRatio u v n ∈ resetBaseValues := by
    intro n hn
    match n with
    | 0 => simp [resetBaseValues]
    | 1 => simp [resetBaseValues, ratD1]
    | 2 => exact twoSeqMetaFibRatRatio_two_of_one_mem h1_mem
  rcases eq_or_lt_of_le hc2 with rfl | hc3
  · refine ncard_le_of_subset_finset (t := resetBaseValues) ?_ card_resetBaseValues_le
    rintro _ ⟨n, rfl⟩
    by_cases hn3 : n < 3
    · exact Finset.mem_coe.mpr (h012_mem n hn3)
    · obtain ⟨k, _, hr2, hle, hlt, hstep⟩ :=
        exists_mem_between_ge_two (n := n) (zero_mem_twoSeqResetSet u v) hgaps0 (by omega)
      let r := Nat.nth (· ∈ twoSeqResetSet u v) k
      have hr_pair := twoSeqMetaFibRatRatio_pair_mem_of_two_le u v hr2
        (Nat.nth_mem_of_infinite hgaps.1 k)
      change r ≤ n at hle
      change n < Nat.nth (· ∈ twoSeqResetSet u v) (k + 1) at hlt
      change Nat.nth (· ∈ twoSeqResetSet u v) (k + 1) ≤ r + 2 at hstep
      rcases eq_or_lt_of_le hle with rfl | hgt0
      · exact Finset.mem_coe.mpr (mem_resetBaseValues_of_mem_resetBasePairs hr_pair).1
      · rw [show n = r + 1 by omega]
        exact Finset.mem_coe.mpr (mem_resetBaseValues_of_mem_resetBasePairs hr_pair).2
  · let Tail : Finset MetaFibRatField :=
      resetBaseValues ∪
        ((Finset.range (c - 3)).biUnion fun m ↦
          (twoSeqReachPairs resetBasePairs (m + 1)).image Prod.snd) ∪
        twoSeqZeroVSecond (twoSeqReachPairs resetBasePairs (c - 3))
    let Rem : Finset MetaFibRatField :=
      (Finset.range (c - 2)).image fun i ↦ twoSeqMetaFibRatRatio u v (i + 3)
    refine ncard_le_of_subset_finset (t := Tail ∪ Rem) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      by_cases hn_tail : n2 ≤ n
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _
          (tail_mem_of_nth_one_eq_one (by omega) hgaps0 hn_tail))
      · by_cases hn3 : n < 3
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (h012_mem n hn3))))
        · refine Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨n - 3, Finset.mem_range.mpr (by omega), ?_⟩))
          congr 1; omega
    · have hTail_card : Tail.card ≤ 1 + 10 * 4 ^ (c - 3) := by
        have hsum1 : ∑ m ∈ Finset.range (c - 3),
            ((twoSeqReachPairs resetBasePairs (m + 1)).image Prod.snd).card ≤
              ∑ m ∈ Finset.range (c - 3), 3 * 4 ^ (m + 1) :=
          Finset.sum_le_sum fun m _ ↦ Finset.card_image_le.trans
            ((card_twoSeqReachPairs_le resetBasePairs (m + 1)).trans
              (Nat.mul_le_mul_right _ card_resetBasePairs_le))
        have hzero_card : (twoSeqZeroVSecond (twoSeqReachPairs resetBasePairs (c - 3))).card ≤
            6 * 4 ^ (c - 3) :=
          (card_twoSeqZeroVSecond_le _).trans ((Nat.mul_le_mul_left 2
            ((card_twoSeqReachPairs_le resetBasePairs (c - 3)).trans
              (Nat.mul_le_mul_right _ card_resetBasePairs_le))).trans_eq (by ring))
        calc
          Tail.card ≤ 5 + ∑ m ∈ Finset.range (c - 3), 3 * 4 ^ (m + 1) + 6 * 4 ^ (c - 3) :=
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_union_le _ _).trans
                (Nat.add_le_add_left Finset.card_biUnion_le _)) _)).trans
              (Nat.add_le_add (Nat.add_le_add card_resetBaseValues_le hsum1) hzero_card)
          _ = 1 + 10 * 4 ^ (c - 3) := by rw [sum_three_mul_four_pow (c - 3)]; ring
      have hRem_card : Rem.card ≤ c - 2 :=
        Finset.card_image_le.trans (Finset.card_range (c - 2)).le
      have h1 := Finset.card_union_le Tail Rem
      have hbd := add_one_le_six_mul_four_pow (c - 3)
      have hpow : 4 ^ (c - 1) = 16 * 4 ^ (c - 3) := by
        rw [show c - 1 = (c - 3) + 2 by omega, pow_add]; ring
      omega

/-- If `twoSeqResetSet u v` has bounded gaps at most `c` (`0 < c`), then
the universal rational-function ratio set `twoSeqRatFuncRatioSet u v ⊆ ℚ(a, b)` is finite and has
cardinality at most `4 ^ (c - 1) + 1`. -/
theorem finite_and_ncard_twoSeqRatFuncRatioSet_le {u v : ℕ → Fin 2} {c : ℕ} (hc : 0 < c)
    (hgaps : HasBoundedGaps (twoSeqResetSet u v) c) :
    (twoSeqRatFuncRatioSet u v).Finite ∧ (twoSeqRatFuncRatioSet u v).ncard ≤ 4 ^ (c - 1) + 1 := by
  have hc2 : 2 ≤ c := two_le_of_hasBoundedGaps_twoSeqResetSet hc hgaps
  have hpos : 0 < Nat.nth (· ∈ twoSeqResetSet u v) 1 := by
    rw [hasBoundedGaps_iff] at hgaps
    rw [← nth_twoSeqResetSet_zero u v]
    exact (Nat.nth_lt_nth hgaps.1).mpr Nat.zero_lt_one
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with heq1 | hge2
  · exact ncard_twoSeqRatFuncRatioSet_le_of_nth_one_eq_one hc2 hgaps heq1.symm
  · exact ncard_twoSeqRatFuncRatioSet_le_of_two_le_nth_one hc2 hgaps hge2

/-- Integer specialization of `finite_and_ncard_twoSeqRatFuncRatioSet_le`: if
`twoSeqResetSet u v` has bounded gaps at most `c` (`0 < c`), then for all `a, b : ℤ` the guarded
consecutive ratio set `seqRatioSet (twoSeqMetaFib a b u v) ⊆ ℚ` is finite and has cardinality at
most `4 ^ (c - 1) + 1`. -/
theorem finite_and_ncard_seqRatioSet_twoSeqMetaFib_le (a b : ℤ) {u v : ℕ → Fin 2} {c : ℕ}
    (hc : 0 < c) (hgaps : HasBoundedGaps (twoSeqResetSet u v) c) :
    (seqRatioSet (twoSeqMetaFib a b u v)).Finite ∧
      (seqRatioSet (twoSeqMetaFib a b u v)).ncard ≤ 4 ^ (c - 1) + 1 := by
  obtain ⟨hfin, hle⟩ := finite_and_ncard_twoSeqRatFuncRatioSet_le hc hgaps
  obtain ⟨hfin_seq, hle_seq⟩ := ncard_seqRatioSet_twoSeqMetaFib_le a b u v hfin
  exact ⟨hfin_seq, hle_seq.trans hle⟩

/-! ### Local-window automaticity of `twoSeqMetaFibRatRatio` -/

private def isLocalTwoSeqReset {L : ℕ} (w : Fin L → Fin 2 × Fin 2) (i : ℕ) : Prop :=
  ∃ (h0 : i < L) (h1 : i + 1 < L) (h2 : i + 2 < L),
    (((w ⟨i, h0⟩).1 = 0 ∧ (w ⟨i + 1, h1⟩).1 = 1) ∨
      ((w ⟨i, h0⟩).1 = 1 ∧ (w ⟨i + 1, h1⟩).1 = 0)) ∧
      (w ⟨i, h0⟩).2 = 0 ∧ (w ⟨i + 1, h1⟩).2 = 1 ∧ (w ⟨i + 2, h2⟩).2 = 0

private noncomputable def localResetBasePair {L : ℕ} (w : Fin L → Fin 2 × Fin 2) (i : ℕ)
    (h0 : i < L) (h1 : i + 1 < L) (h2 : i + 2 < L) : MetaFibRatField × MetaFibRatField :=
  if (w ⟨i, h0⟩).1 = 0 ∧ (w ⟨i + 1, h1⟩).1 = 1 then resetPair1
  else if (w ⟨i + 2, h2⟩).1 = 0 then resetPair2
  else resetPair3

private noncomputable def evalTwoSeqWindowAt (c : ℕ) (w : Fin (c + 4) → Fin 2 × Fin 2)
    (j : Fin c) : MetaFibRatField :=
  let base := localResetBasePair w j.1 (by omega) (by omega) (by omega)
  if j.1 = c - 1 then base.1
  else (twoSeqRatioWalk base (m := c - 2 - j.1) (fun t ↦ w ⟨j.1 + 3 + t.1, by omega⟩)).2

private noncomputable def evalTwoSeqWindow (c : ℕ) (w : Fin (c + 4) → Fin 2 × Fin 2) :
    MetaFibRatField := by
  classical
  exact if hex : ∃ j : Fin c, isLocalTwoSeqReset w j.1 then evalTwoSeqWindowAt c w hex.choose else 1

private lemma isAutomatic_fin_tuple {k m : ℕ} [NeZero k] {Δ : Type*} {f : Fin m → ℕ → Δ}
    (hf : ∀ i : Fin m, IsAutomatic k (f i)) :
    IsAutomatic k (fun n (i : Fin m) ↦ f i n) := by
  induction m with
  | zero =>
    have heq : (fun n (i : Fin 0) ↦ f i n) = fun _ ↦ Fin.elim0 :=
      funext fun _ ↦ funext fun i ↦ Fin.elim0 i
    rw [heq]
    exact isAutomatic_const Fin.elim0
  | succ m ih =>
    have hmap := (ih (fun i ↦ hf i.castSucc) |>.prodMk (hf (Fin.last m))).map
      (fun p : (Fin m → Δ) × Δ ↦ Fin.snoc (α := fun _ ↦ Δ) p.1 p.2)
    have heq : (fun n ↦ Fin.snoc (α := fun _ ↦ Δ) (fun i : Fin m ↦ f i.castSucc n)
        (f (Fin.last m) n)) = (fun n (i : Fin (m + 1)) ↦ f i n) :=
      funext fun _ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
    rwa [heq] at hmap

private lemma exists_localTwoSeqReset_window {u v : ℕ → Fin 2} {c : ℕ} (hc : 0 < c)
    (hgaps : HasBoundedGaps (twoSeqResetSet u v) c) (n : ℕ) :
    ∃ j : Fin c, isLocalTwoSeqReset (fun k : Fin (c + 4) ↦ (u (n + 2 + k.1), v (n + 2 + k.1)))
      j.1 := by
  obtain ⟨r, hr_mem, hr_ge, hr_le⟩ :=
    exists_reset_in_window_of_hasBoundedGaps hc (zero_mem_twoSeqResetSet u v) hgaps (n + 2)
  refine ⟨⟨r - (n + 2), by omega⟩, by omega, by omega, by omega, ?_⟩
  rw [mem_twoSeqResetSet_iff] at hr_mem
  rcases hr_mem with ⟨hu_r, hv0, hv1, hv2⟩ | rfl
  · simpa [show n + 2 + (r - (n + 2)) = r by omega,
      show n + 2 + (r - (n + 2) + 1) = r + 1 by omega,
      show n + 2 + (r - (n + 2) + 2) = r + 2 by omega] using ⟨hu_r, hv0, hv1, hv2⟩
  · omega

private lemma mem_twoSeqResetSet_of_local {u v : ℕ → Fin 2} {c n : ℕ} {j : Fin c}
    (h : isLocalTwoSeqReset (fun k : Fin (c + 4) ↦ (u (n + 2 + k.1), v (n + 2 + k.1))) j.1) :
    n + 2 + j.1 ∈ twoSeqResetSet u v := by
  obtain ⟨_, _, _, hu_loc, hv0, hv1, hv2⟩ := h
  rw [mem_twoSeqResetSet_iff]
  exact Or.inl ⟨by simpa [add_assoc] using hu_loc, hv0,
    by simpa [add_assoc] using hv1, by simpa [add_assoc] using hv2⟩

private lemma isAutomatic_of_window_eval {k c : ℕ} [NeZero k] {u v : ℕ → Fin 2} {Δ : Type*}
    (hu : IsAutomatic k u) (hv : IsAutomatic k v) (eval : (Fin (c + 4) → Fin 2 × Fin 2) → Δ)
    {seq : ℕ → Δ}
    (heq : ∀ n : ℕ, seq (n + (c + 1)) =
      eval (fun j : Fin (c + 4) ↦ (u (n + 2 + j.1), v (n + 2 + j.1)))) :
    IsAutomatic k seq := by
  let huv : IsAutomatic k (fun n ↦ (u n, v n)) := hu.prodMk hv
  have hW : IsAutomatic k (fun n (j : Fin (c + 4)) ↦ (u (n + 2 + j.1), v (n + 2 + j.1))) :=
    isAutomatic_fin_tuple fun j ↦ by
      simpa [Nat.add_assoc] using huv.comp_add_right (2 + j.1)
  rw [← isAutomatic_comp_add_right_iff (c + 1)]
  simpa [funext heq] using hW.map eval

/-- If `twoSeqResetSet u v` has bounded gaps at most `c` (`0 < c`) and both `u` and `v` are
`k`-automatic (`[NeZero k]`), then the rational-function ratio sequence
`twoSeqMetaFibRatRatio u v : ℕ → ℚ(a, b)` is `k`-automatic. -/
theorem isAutomatic_twoSeqMetaFibRatRatio {k : ℕ} [NeZero k] {u v : ℕ → Fin 2} {c : ℕ}
    (hc : 0 < c) (hgaps : HasBoundedGaps (twoSeqResetSet u v) c)
    (hu : IsAutomatic k u) (hv : IsAutomatic k v) :
    IsAutomatic k (twoSeqMetaFibRatRatio u v) := by
  classical
  refine isAutomatic_of_window_eval hu hv (evalTwoSeqWindow c) fun n ↦ ?_
  have hex := exists_localTwoSeqReset_window hc hgaps n
  rw [evalTwoSeqWindow, dite_eq_left hex]
  set j := hex.choose; let r' := n + 2 + j.1
  obtain ⟨_, _, _, hu_loc, hv0_loc, hv1_loc, hv2_loc⟩ := hex.choose_spec
  have hpair_eq : (twoSeqMetaFibRatRatio u v r', twoSeqMetaFibRatRatio u v (r' + 1)) =
      localResetBasePair (fun k : Fin (c + 4) ↦ (u (n + 2 + k.1), v (n + 2 + k.1)))
        j.1 (by omega) (by omega) (by omega) := by
    unfold localResetBasePair
    dsimp only at hu_loc hv0_loc hv1_loc hv2_loc ⊢
    simp only [← add_assoc] at hu_loc hv0_loc hv1_loc hv2_loc ⊢
    change u r' = 0 ∧ u (r' + 1) = 1 ∨ u r' = 1 ∧ u (r' + 1) = 0 at hu_loc
    change v r' = 0 at hv0_loc
    change v (r' + 1) = 1 at hv1_loc
    change v (r' + 2) = 0 at hv2_loc
    change _ = if u r' = 0 ∧ u (r' + 1) = 1 then resetPair1
      else if u (r' + 2) = 0 then resetPair2 else resetPair3
    rcases hu_loc with ⟨hu0', hu1'⟩ | ⟨hu0', hu1'⟩
    · rw [ite_eq_left ⟨hu0', hu1'⟩,
        twoSeqMetaFibRatRatio_pair_of_zero_one u v (by omega) hu0' hu1' hv0_loc hv1_loc hv2_loc]
      rfl
    · rw [ite_eq_right (fun h ↦ by rw [hu0'] at h; exact absurd h.1 (by decide))]
      rcases fin2_cases (u (r' + 2)) with hu2' | hu2'
      · rw [ite_eq_left hu2',
          twoSeqMetaFibRatRatio_pair_of_one_zero_zero u v (by omega)
            hu0' hu1' hu2' hv0_loc hv1_loc hv2_loc]; rfl
      · rw [ite_eq_right (by rw [hu2']; decide),
          twoSeqMetaFibRatRatio_pair_of_one_zero_one u v (by omega)
            hu0' hu1' hu2' hv0_loc hv1_loc hv2_loc]; rfl
  unfold evalTwoSeqWindowAt; dsimp only
  by_cases hj_last : j.1 = c - 1
  · rw [ite_eq_left hj_last, show n + (c + 1) = r' by omega, ← hpair_eq]
  · rw [ite_eq_right hj_last, show n + (c + 1) = r' + (c - 2 - j.1) + 1 by omega]
    have hwalk := congrArg Prod.snd (twoSeqMetaFibRatRatio_pair_walk u v r' (c - 2 - j.1))
    dsimp only at hwalk; rw [hwalk, hpair_eq]
    congr 2; funext t; exact Prod.ext (congrArg u (by omega)) (congrArg v (by omega))

private def shiftedResetSeq (a b : ℤ) (uv : ℕ → Fin 2 × Fin 2) : ℕ → ℤ
  | 0 => if (uv 0).1 = 0 then 1 else a + b
  | 1 => if (uv 0).1 = 0 then 1 else a ^ 2 + a * b + b
  | 2 => if (uv 0).1 = 0 then a + b
    else if (uv 2).1 = 0 then a ^ 3 + a ^ 2 * b + 2 * a * b + b ^ 2 else (a + b) ^ 2
  | t + 3 => a * shiftedResetSeq a b uv (t + 2 - ((uv (t + 3)).1 : ℕ)) +
      b * shiftedResetSeq a b uv (t + 1 - ((uv (t + 3)).2 : ℕ))
termination_by n => n
decreasing_by all_goals omega

private lemma shiftedResetSeq_congr (a b : ℤ) {uv₁ uv₂ : ℕ → Fin 2 × Fin 2} {n : ℕ}
    (h : ∀ t, t ≤ max 2 n → uv₁ t = uv₂ t) :
    shiftedResetSeq a b uv₁ n = shiftedResetSeq a b uv₂ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [shiftedResetSeq, h 0 (by omega)]
    | 2 => simp [shiftedResetSeq, h 0 (by omega), h 2 (by omega)]
    | t + 3 =>
      simp only [shiftedResetSeq, h (t + 3) (by omega)]
      rw [ih _ (by omega) fun k hk ↦ h k (by omega), ih _ (by omega) fun k hk ↦ h k (by omega)]

private lemma twoSeqMetaFib_add_eq_mul_shiftedResetSeq (a b : ℤ) {u v : ℕ → Fin 2} {r : ℕ}
    (hr2 : 2 ≤ r) (hmem : r ∈ twoSeqResetSet u v) (s : ℕ) :
    twoSeqMetaFib a b u v (r + s) =
      (if u r = 0 then twoSeqMetaFib a b u v r else twoSeqMetaFib a b u v (r - 2)) *
        shiftedResetSeq a b (fun t ↦ (u (r + t), v (r + t))) s := by
  rw [mem_twoSeqResetSet_iff] at hmem
  rcases hmem with ⟨hu, hv0, hv1, hv2⟩ | rfl; swap; · omega
  induction s using Nat.strongRecOn with
  | ind s ih =>
    match s with
    | 0 =>
      rcases hu with ⟨hu0, _⟩ | ⟨hu0, _⟩
      · simp [shiftedResetSeq, hu0]
      · simp [shiftedResetSeq, hu0, twoSeqMetaFib_eq_of_one_zero a b u v hr2 hu0 hv0, mul_comm]
    | 1 =>
      rcases hu with ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩
      · simp [shiftedResetSeq, hu0, twoSeqMetaFib_succ_eq_of_zero_one a b u v hr2 hu0 hu1 hv0 hv1]
      · simp [shiftedResetSeq, hu0, twoSeqMetaFib_succ_eq_of_one_zero a b u v hr2 hu0 hu1 hv0 hv1,
          mul_comm]
    | 2 =>
      rcases hu with ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩
      · simp only [shiftedResetSeq, hu0, ↓reduceIte, Nat.add_zero]
        rw [twoSeqMetaFib_add_two_eq_of_zero_one a b u v hr2 hu0 hu1 hv0 hv1 hv2,
          twoSeqMetaFib_succ_eq_of_zero_one a b u v hr2 hu0 hu1 hv0 hv1, mul_comm]
      · simp only [shiftedResetSeq, Nat.add_zero, ite_eq_right (by rw [hu0]; decide : u r ≠ 0)]
        rcases fin2_cases (u (r + 2)) with hu2 | hu2
        · rw [ite_eq_left hu2,
            twoSeqMetaFib_add_two_eq_of_one_zero_zero a b u v hr2 hu0 hu1 hu2 hv0 hv1 hv2,
            mul_comm]
        · rw [ite_eq_right (by rw [hu2]; decide),
            twoSeqMetaFib_add_two_eq_of_one_zero_one a b u v hr2 hu0 hu2 hv0 hv2, mul_comm]
    | t + 3 =>
      let iu := (u (r + (t + 3)) : ℕ); let iv := (v (r + (t + 3)) : ℕ)
      have := (u (r + (t + 3))).2; have := (v (r + (t + 3))).2
      rw [twoSeqMetaFib_of_ge_three a b u v (by omega),
        show r + (t + 3) - 1 - iu = r + (t + 2 - iu) by omega,
        show r + (t + 3) - 2 - iv = r + (t + 1 - iv) by omega,
        ih _ (by omega), ih _ (by omega)]
      simp only [shiftedResetSeq]; ring

private lemma projRatioSeq_add_mul_left {f g : ℕ → ℤ} {c : ℤ} (hc : c ≠ 0) {m j : ℕ}
    (hf0 : f (m + j) = c * g j) (hf1 : f (m + (j + 1)) = c * g (j + 1)) :
    projRatioSeq f (m + j) = projRatioSeq g j := by
  rw [projRatioSeq_def, projRatioSeq_def, show m + j + 1 = m + (j + 1) by omega, hf0, hf1]
  by_cases hg0 : g j = 0
  · simp [hg0, hc]
  · have hcg0 : c * g j ≠ 0 := mul_ne_zero hc hg0
    simp only [hcg0, hg0, ↓reduceIte]; congr 1; push_cast
    exact mul_div_mul_left _ _ (Int.cast_ne_zero.mpr hc)

private noncomputable def evalTwoSeqProjWindow (a b : ℤ) (c : ℕ)
    (w : Fin (c + 4) → Fin 2 × Fin 2) : OnePoint ℝ := by
  classical
  exact if hex : ∃ j : Fin c, isLocalTwoSeqReset w j.1 then
    projRatioSeq (shiftedResetSeq a b fun t ↦
      if ht : hex.choose.1 + t < c + 4 then w ⟨hex.choose.1 + t, ht⟩ else (0, 0))
      (c - 1 - hex.choose.1)
  else ((0 : ℝ) : OnePoint ℝ)

/-- Fixed-integer automaticity transfer: if `twoSeqResetSet u v` has bounded gaps at most `c`
(`0 < c`) and both `u` and `v` are `k`-automatic (`[NeZero k]`), then for all `a, b : ℤ` the
projective consecutive ratio sequence `projRatioSeq (twoSeqMetaFib a b u v)` in `OnePoint ℝ` is
`k`-automatic. -/
theorem isAutomatic_projRatioSeq_twoSeqMetaFib (a b : ℤ) {k : ℕ} [NeZero k] {u v : ℕ → Fin 2}
    {c : ℕ} (hc : 0 < c) (hgaps : HasBoundedGaps (twoSeqResetSet u v) c)
    (hu : IsAutomatic k u) (hv : IsAutomatic k v) :
    IsAutomatic k (projRatioSeq (twoSeqMetaFib a b u v)) := by
  classical
  by_cases hvan : ∃ r ∈ twoSeqResetSet u v, 2 ≤ r ∧
      (if u r = 0 then twoSeqMetaFib a b u v r else twoSeqMetaFib a b u v (r - 2)) = 0
  · obtain ⟨r, hr_mem, hr2, hzero⟩ := hvan
    have hfz (s : ℕ) : twoSeqMetaFib a b u v (r + s) = 0 := by
      rw [twoSeqMetaFib_add_eq_mul_shiftedResetSeq a b hr2 hr_mem s, hzero, zero_mul]
    exact isAutomatic_of_eventually_const (N := r) (c := ((0 : ℝ) : OnePoint ℝ)) fun n hn ↦ by
      rw [projRatioSeq_def, show n = r + (n - r) by omega,
        show r + (n - r) + 1 = r + (n - r + 1) by omega, hfz (n - r), hfz (n - r + 1)]; simp
  · refine isAutomatic_of_window_eval hu hv (evalTwoSeqProjWindow a b c) fun n ↦ ?_
    have hex := exists_localTwoSeqReset_window hc hgaps n
    rw [evalTwoSeqProjWindow, dite_eq_left hex]
    set j := hex.choose; let r' := n + 2 + j.1; have hjc := j.2
    have hr'_mem : r' ∈ twoSeqResetSet u v := mem_twoSeqResetSet_of_local hex.choose_spec
    have hmul (s : ℕ) (hs : s ≤ c - j.1) :=
      (twoSeqMetaFib_add_eq_mul_shiftedResetSeq a b (by omega) hr'_mem s).trans
        (congrArg (_ * ·) (shiftedResetSeq_congr a b (uv₂ := fun t ↦
          if ht : j.1 + t < c + 4 then
            (u (n + 2 + (j.1 + t)), v (n + 2 + (j.1 + t))) else (0, 0))
          fun t ht ↦ by rw [dite_eq_left (by omega)]; simp [r', add_assoc]))
    rw [show n + (c + 1) = r' + (c - 1 - j.1) by omega]
    exact projRatioSeq_add_mul_left (fun h0 ↦ hvan ⟨r', hr'_mem, by omega, h0⟩)
      (hmul (c - 1 - j.1) (by omega)) (hmul (c - 1 - j.1 + 1) (by omega))

end Papers.arxiv_2412_11319
