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

public import Mathlib.Algebra.Group.Nat.Even
public import Papers.arxiv_2412_11319.Defs
public import TauCeti.Computability.AutomaticSequence

import PaperLib.Computability.AutomaticSequence.Basic
import PaperLib.Computability.AutomaticSequence.Decimation
import Papers.arxiv_2412_11319.FinitenessTwoSeq

/-!
# Single-Sequence Finiteness, Automaticity, and Converse Counterexamples

This module formalizes the single-sequence finiteness bounds and `c = 2` sharpness counterexample
(`Proposition 4.2` / `\label{main2}`), automaticity transfer, converse automaticity
(`Proposition 4.4` / `\label{u_automatic}`), and the two-sequence `mod 4` counterexample and
shifted-square repair (`Example 4.5`) from Section 4 of Miska, Sobolewski, and Ulas
(`arXiv:2412.11319v2`).

## Main declarations

* `altOneZeroSeq`, `counterexample_main2_c_eq_two`: the `2`-periodic sequence `1, 0, 1, 0, ...` has
  `HasBoundedGaps (resetSet altOneZeroSeq) 2` while both `ratFuncRatioSet altOneZeroSeq` and
  `seqRatioSet (metaFib 1 1 altOneZeroSeq)` have exact cardinality `3 > 2 ^ (2 - 1)`.
* `finite_and_ncard_ratFuncRatioSet_le_of_one_notMem`,
  `finite_and_ncard_seqRatioSet_metaFib_le_of_one_notMem`,
  `finite_and_ncard_ratFuncRatioSet_le_of_three_le`,
  `finite_and_ncard_seqRatioSet_metaFib_le_of_three_le`,
  `finite_and_ncard_ratFuncRatioSet_le_three_of_two`,
  `finite_and_ncard_seqRatioSet_metaFib_le_three_of_two`, `isAutomatic_metaFibRatRatio`,
  `isAutomatic_projRatioSeq_metaFib`: single-sequence cardinality bounds and automaticity transfer
  under bounded reset gaps.
* `isAutomatic_of_isAutomatic_metaFibRatRatio`: if `metaFibRatRatio u` is `k`-automatic, then `u`
  is `k`-automatic.
* `modFourExampleU`, `modFourExampleV`, `squareIndicator`, `shiftedSquareSeq`,
  `twoSeqMetaFibRatRatio_modFourExample_eq`, `twoSeqMetaFibRatRatio_modFourExample_periodic`,
  `isAutomatic_twoSeqMetaFibRatRatio_modFourExample`,
  `isAutomatic_modFourExampleU_squareIndicator`, `not_isAutomatic_squareIndicator`,
  `not_isAutomatic_modFourExampleU_shiftedSquareSeq`: periodic two-sequence ratio example,
  automaticity when `s` is the unshifted indicator of squares, non-automaticity of
  `squareIndicator` for `2 ≤ k`, and non-automaticity of `modFourExampleU shiftedSquareSeq` with
  automatic consecutive ratio sequence.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 4
  `\label{sec:fin_auto}`:
  * `\label{main2}` (lines 311–316): `counterexample_main2_c_eq_two`,
    `finite_and_ncard_ratFuncRatioSet_le_of_one_notMem`,
    `finite_and_ncard_seqRatioSet_metaFib_le_of_one_notMem`,
    `finite_and_ncard_ratFuncRatioSet_le_of_three_le`,
    `finite_and_ncard_seqRatioSet_metaFib_le_of_three_le`,
    `finite_and_ncard_ratFuncRatioSet_le_three_of_two`,
    `finite_and_ncard_seqRatioSet_metaFib_le_three_of_two`, `isAutomatic_metaFibRatRatio`,
    `isAutomatic_projRatioSeq_metaFib`.
  * Proposition 4.4 (`\label{u_automatic}`, lines 335–344):
    `isAutomatic_of_isAutomatic_metaFibRatRatio`.
  * Example 4.5 (lines 348–366): `modFourExampleU`, `modFourExampleV`, `squareIndicator`,
    `shiftedSquareSeq`, `twoSeqMetaFibRatRatio_modFourExample_eq`,
    `twoSeqMetaFibRatRatio_modFourExample_periodic`,
    `isAutomatic_twoSeqMetaFibRatRatio_modFourExample`,
    `isAutomatic_modFourExampleU_squareIndicator`, `not_isAutomatic_squareIndicator`,
    `not_isAutomatic_modFourExampleU_shiftedSquareSeq`.

## Formalization notes

* In `\label{main2}` (lines 311–316), the bound `#\mathcal{V}(f) ≤ 2^{c - 1}` does not hold at
  `c = 2` when `1 ∈ \mathcal{R}(\mathbf{u})`: for `altOneZeroSeq`, `\mathcal{R}(\mathbf{u})
  = \{0\} ∪ (2\mathbb{N} + 1)` has gap `2`, yet `#\mathcal{V}(f) = 3 > 2^{2 - 1}` both in `ℚ(a, b)`
  and at `(a, b) = (1, 1)` (`counterexample_main2_c_eq_two`). The bound `2^{c - 1}` holds whenever
  `1 ∉ \mathcal{R}(\mathbf{u})` (`finite_and_ncard_ratFuncRatioSet_le_of_one_notMem`) and
  unconditionally for `c ≥ 3` (`finite_and_ncard_ratFuncRatioSet_le_of_three_le`), while at `c = 2`
  the sharp unconditional bound is `3` (`finite_and_ncard_ratFuncRatioSet_le_three_of_two`).
* In lines 348–366, setting `u_n = s_n` on `n ≡ 2 (mod 4)` with `s = squareIndicator` makes
  `u = v` `4`-periodic and `k`-automatic for all nonzero `k`
  (`isAutomatic_modFourExampleU_squareIndicator`) because no square is `2 mod 4`. Using
  `shiftedSquareSeq` places `squareIndicator` along `4m + 2`, making `u` non-automatic for every
  `k ≥ 2` while `\tilde{h}` stays `4`-periodic and automatic
  (`not_isAutomatic_modFourExampleU_shiftedSquareSeq`).
-/

public section

namespace Papers.arxiv_2412_11319

open TauCeti

/-! ### 1. Local single-sequence step operators and reset-set gap lemmas -/

private noncomputable def ratD1 : MetaFibRatField := paramA + paramB
private noncomputable def ratD2 : MetaFibRatField := paramA ^ 2 + paramA * paramB + paramB
private noncomputable def ratD3 : MetaFibRatField :=
  paramA ^ 3 + paramA ^ 2 * paramB + 2 * paramA * paramB + paramB ^ 2

private noncomputable def resetPair1 : MetaFibRatField × MetaFibRatField := (1, ratD1)

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private noncomputable def oneSeqRatioNext (p : MetaFibRatField × MetaFibRatField)
    (e : Fin 2) : MetaFibRatField :=
  if e = 0 then paramA + paramB / p.2 else paramA / p.2 + paramB / (p.2 * p.1)

private noncomputable def oneSeqRatioStep (p : MetaFibRatField × MetaFibRatField)
    (e : Fin 2) : MetaFibRatField × MetaFibRatField :=
  (p.2, oneSeqRatioNext p e)

private noncomputable def oneSeqRatioWalk (p : MetaFibRatField × MetaFibRatField) :
    ∀ {m : ℕ}, (Fin m → Fin 2) → MetaFibRatField × MetaFibRatField
  | 0, _ => p
  | m + 1, w =>
    oneSeqRatioStep (oneSeqRatioWalk p (fun i : Fin m ↦ w i.castSucc)) (w (Fin.last m))

private lemma metaFibRatRatio_step_eq (u : ℕ → Fin 2) {n : ℕ} (hn : 2 ≤ n) :
    metaFibRatRatio u n =
      oneSeqRatioNext (metaFibRatRatio u (n - 2), metaFibRatRatio u (n - 1)) (u (n + 1)) := by
  rcases fin2_cases (u (n + 1)) with hu | hu
  · simp [oneSeqRatioNext, hu, metaFibRatRatio_of_eq_zero u hn hu]
  · have h := metaFibRatRatio_of_eq_one u hn hu
    simp only [oneSeqRatioNext, hu, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    simpa [mul_comm] using h

private lemma metaFibRatRatio_pair_succ (u : ℕ → Fin 2) {k : ℕ} (hk : 1 ≤ k) :
    (metaFibRatRatio u k, metaFibRatRatio u (k + 1)) =
      oneSeqRatioStep (metaFibRatRatio u (k - 1), metaFibRatRatio u k) (u (k + 2)) := by
  ext
  · rfl
  · simp only [oneSeqRatioStep]
    rw [metaFibRatRatio_step_eq u (by omega), show k + 1 - 2 = k - 1 by omega,
      show k + 1 - 1 = k by omega]

private lemma metaFibRatRatio_pair_walk (u : ℕ → Fin 2) (r m : ℕ) :
    (metaFibRatRatio u (r + m), metaFibRatRatio u (r + m + 1)) =
      oneSeqRatioWalk (metaFibRatRatio u r, metaFibRatRatio u (r + 1))
        (fun i : Fin m ↦ u (r + 3 + i.1)) := by
  induction m with
  | zero => simp [oneSeqRatioWalk]
  | succ m ih =>
    have hstep := metaFibRatRatio_pair_succ u (k := r + m + 1) (by omega)
    rw [show r + m + 1 - 1 = r + m by omega, show r + m + 1 + 2 = r + 3 + m by omega] at hstep
    rw [show r + (m + 1) = r + m + 1 by omega, hstep, ih]
    simp [oneSeqRatioWalk, Fin.val_castSucc, Fin.val_last]

private lemma algebra_step_d1_div : paramA + paramB / (paramA + paramB) = ratD2 / ratD1 := by
  rw [add_div' _ _ _ paramA_add_paramB_ne_zero]; simp only [ratD1, ratD2]; congr 1; ring

private lemma algebra_step_d2_div_d1_zero_zero :
    paramA + paramB / (ratD2 / ratD1) = ratD3 / ratD2 := by
  have h2 : ratD2 ≠ 0 := paramA_sq_add_paramA_mul_paramB_add_paramB_ne_zero
  rw [div_div_eq_mul_div, add_div' _ _ _ h2]; congr 1; simp [ratD1, ratD2, ratD3]; ring

private lemma ncard_le_of_subset_finset {α : Type*} {s : Set α} {t : Finset α} {b : ℕ}
    (hsub : s ⊆ (t : Set α)) (hcard : t.card ≤ b) : s.Finite ∧ s.ncard ≤ b :=
  ⟨t.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub t.finite_toSet).trans (by simpa)⟩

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

private lemma two_le_of_hasBoundedGaps_resetSet {u : ℕ → Fin 2} {c : ℕ} (hc : 0 < c)
    (hgaps : HasBoundedGaps (resetSet u) c) : 2 ≤ c := by
  rw [hasBoundedGaps_iff] at hgaps
  rcases hgaps with ⟨hinf, hstep⟩
  let n1 := Nat.nth (· ∈ resetSet u) 1
  let n2 := Nat.nth (· ∈ resetSet u) 2
  have h01 : 0 < n1 := by
    rw [← nth_resetSet_zero u]
    exact (Nat.nth_lt_nth hinf).mpr Nat.zero_lt_one
  have h12 : n1 < n2 := (Nat.nth_lt_nth hinf).mpr (by omega)
  have hn1_mem : n1 ∈ resetSet u := Nat.nth_mem_of_infinite hinf 1
  have hnot_succ : n1 + 1 ∉ resetSet u := by
    rw [mem_resetSet_iff] at hn1_mem ⊢
    rcases hn1_mem with ⟨_, h1, _⟩ | hn1_0
    · rintro (⟨h0, _, _⟩ | h0)
      · rw [h1] at h0; exact absurd h0 (by decide)
      · omega
    · omega
  have hne_succ : n2 ≠ n1 + 1 := fun heq ↦ hnot_succ (heq ▸ Nat.nth_mem_of_infinite hinf 2)
  have hgap : n2 ≤ n1 + c := hstep 1
  have hc1 : c ≠ 1 := by omega
  omega

private lemma nth_resetSet_one_and_ratio_two {u : ℕ → Fin 2} (hinf : (resetSet u).Infinite)
    (h1 : (1 : ℕ) ∈ resetSet u) :
    Nat.nth (· ∈ resetSet u) 1 = 1 ∧ metaFibRatRatio u 2 = ratD2 / ratD1 := by
  have hpos : 0 < Nat.nth (· ∈ resetSet u) 1 := by
    rw [← nth_resetSet_zero u]
    exact (Nat.nth_lt_nth hinf).mpr Nat.zero_lt_one
  have hle1 : Nat.nth (· ∈ resetSet u) 1 ≤ 1 := by
    by_contra hgt1
    have hle0 := Nat.le_nth_of_lt_nth_succ (p := (· ∈ resetSet u)) (k := 0)
      (Nat.lt_of_not_ge hgt1) h1
    rw [nth_resetSet_zero u] at hle0; omega
  have hu3 : u 3 = 0 := by
    rw [mem_resetSet_iff] at h1
    rcases h1 with ⟨_, _, h3⟩ | h10
    · exact h3
    · omega
  refine ⟨by omega, ?_⟩
  rw [metaFibRatRatio_of_eq_zero u (by omega) hu3, metaFibRatRatio_one]
  exact algebra_step_d1_div

/-! ### 2. Single-sequence bounds, `c = 2` counterexample, and automaticity -/

/-- The `2`-periodic binary sequence `1, 0, 1, 0, ...`, taking value `1` on even indices and `0` on
odd indices. -/
def altOneZeroSeq (n : ℕ) : Fin 2 :=
  if n % 2 = 0 then 1 else 0

/-- Definitional unfolding of `altOneZeroSeq`. -/
theorem altOneZeroSeq_def (n : ℕ) : altOneZeroSeq n = if n % 2 = 0 then 1 else 0 := by rfl

private lemma mem_resetSet_altOneZeroSeq_iff (n : ℕ) :
    n ∈ resetSet altOneZeroSeq ↔ n = 0 ∨ n % 2 = 1 := by
  rw [mem_resetSet_iff]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [altOneZeroSeq_def, h0, hn0]
    · simp [altOneZeroSeq_def, h1, show (n + 1) % 2 = 0 by omega,
        show (n + 2) % 2 = 1 by omega, hn0]

private lemma nth_resetSet_altOneZeroSeq (k : ℕ) :
    Nat.nth (· ∈ resetSet altOneZeroSeq) k = if k = 0 then 0 else 2 * k - 1 := by
  let g : ℕ → ℕ := fun i ↦ if i = 0 then 0 else 2 * i - 1
  have hmaps : ∀ i, g i ∈ resetSet altOneZeroSeq := fun i ↦ by
    rw [mem_resetSet_altOneZeroSeq_iff]
    rcases eq_or_ne i 0 with rfl | hi
    · simp [g]
    · right; simp only [g, ite_eq_right hi]; omega
  have hsurj : ∀ m ∈ resetSet altOneZeroSeq, ∃ i, g i = m := fun m hm ↦ by
    rw [mem_resetSet_altOneZeroSeq_iff] at hm
    rcases hm with rfl | hodd
    · exact ⟨0, rfl⟩
    · refine ⟨(m + 1) / 2, ?_⟩
      simp only [g, ite_eq_right (show (m + 1) / 2 ≠ 0 by omega)]; omega
  have hmono : StrictMono g := fun i j hij ↦ by
    rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
    · omega
    · simp only [g, ite_true, ite_eq_right hj]; omega
    · omega
    · simp only [g, ite_eq_right hi, ite_eq_right hj]; omega
  have hinf : (resetSet altOneZeroSeq).Infinite :=
    Set.infinite_of_injective_forall_mem hmono.injective hmaps
  exact (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn
    (p := (· ∈ resetSet altOneZeroSeq)) g
    (fun x hx ↦ by obtain ⟨i, rfl⟩ := hsurj x hx; exact ⟨i, fun hf ↦ absurd hf hinf, rfl⟩)
    (fun i _ ↦ hmaps i) (fun i _ j _ hij ↦ hmono hij) (fun hf ↦ absurd hf hinf)).symm

private lemma hasBoundedGaps_altOneZeroSeq : HasBoundedGaps (resetSet altOneZeroSeq) 2 := by
  rw [hasBoundedGaps_iff]
  refine ⟨Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m + 1)
    (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega) fun m ↦ ?_, fun k ↦ ?_⟩
  · rw [mem_resetSet_altOneZeroSeq_iff]; right; omega
  · rw [nth_resetSet_altOneZeroSeq, nth_resetSet_altOneZeroSeq]; split_ifs <;> omega

private lemma metaFibRatRatio_altOneZeroSeq (n : ℕ) :
    metaFibRatRatio altOneZeroSeq n =
      if n = 0 then 1 else if n = 1 then ratD1 else if n = 2 then ratD2 / ratD1
      else if n % 2 = 0 then ratD1 else 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp [ratD1]
    · rcases eq_or_ne n 2 with rfl | hn2
      · rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_left rfl,
          metaFibRatRatio_of_eq_zero altOneZeroSeq (by omega) (by simp [altOneZeroSeq_def]),
          metaFibRatRatio_one]
        exact algebra_step_d1_div
      · rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hn2]
        rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
        · rw [ite_eq_left heven, show n = (n - 1) + 1 by omega,
            metaFibRatRatio_reset_one altOneZeroSeq (by omega)
              ((mem_resetSet_altOneZeroSeq_iff _).mpr (Or.inr (by omega))), ratD1]
        · rw [ite_eq_right (by omega), metaFibRatRatio_reset_zero altOneZeroSeq (by omega)
            ((mem_resetSet_altOneZeroSeq_iff n).mpr (Or.inr hodd))]

private lemma ratFuncRatioSet_altOneZeroSeq_eq :
    ratFuncRatioSet altOneZeroSeq = {1, ratD1, ratD2 / ratD1} := by
  ext x; rw [ratFuncRatioSet_def, Set.mem_range]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨n, h⟩ ↦ by rw [← h, metaFibRatRatio_altOneZeroSeq]; split_ifs <;> simp, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [ratD1]⟩
  · exact ⟨2, by rw [metaFibRatRatio_altOneZeroSeq]; simp⟩

/-- Counterexample at `c = 2` for the single-sequence ratio cardinality bound `2 ^ (c - 1)`:
`altOneZeroSeq` satisfies `HasBoundedGaps (resetSet altOneZeroSeq) 2`, while both
`ratFuncRatioSet altOneZeroSeq` and `seqRatioSet (metaFib 1 1 altOneZeroSeq)` are finite of
cardinality `3 > 2 ^ (2 - 1)`. -/
theorem counterexample_main2_c_eq_two :
    HasBoundedGaps (resetSet altOneZeroSeq) 2 ∧
      (ratFuncRatioSet altOneZeroSeq).Finite ∧
      (ratFuncRatioSet altOneZeroSeq).ncard = 3 ∧
      2 ^ (2 - 1) < (ratFuncRatioSet altOneZeroSeq).ncard ∧
      (seqRatioSet (metaFib 1 1 altOneZeroSeq)).Finite ∧
      (seqRatioSet (metaFib 1 1 altOneZeroSeq)).ncard = 3 ∧
      2 ^ (2 - 1) < (seqRatioSet (metaFib 1 1 altOneZeroSeq)).ncard := by
  have hf3 : metaFib (1 : ℤ) 1 altOneZeroSeq 3 = 3 := by
    rw [metaFib_of_eq_zero 1 1 altOneZeroSeq (by omega) (by simp [altOneZeroSeq_def])]; simp
  have hsub_seq : ({(1 : ℚ), 2, (3 : ℚ) / 2} : Set ℚ) ⊆
      seqRatioSet (metaFib 1 1 altOneZeroSeq) := by
    rintro q (rfl | rfl | rfl)
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨2, by simp, by norm_num [hf3]⟩
  have hcard3_q : ({(1 : ℚ), 2, (3 : ℚ) / 2} : Set ℚ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_pair (by norm_num)]
  have hfin_rat : (ratFuncRatioSet altOneZeroSeq).Finite := by
    rw [ratFuncRatioSet_altOneZeroSeq_eq]; exact ((Set.finite_singleton _).insert _).insert _
  have hle_rat : (ratFuncRatioSet altOneZeroSeq).ncard ≤ 3 := by
    rw [ratFuncRatioSet_altOneZeroSeq_eq]
    have h1 := Set.ncard_insert_le (1 : MetaFibRatField) {ratD1, ratD2 / ratD1}
    have h2 := Set.ncard_insert_le ratD1 {ratD2 / ratD1}
    have h3 : ({ratD2 / ratD1} : Set MetaFibRatField).ncard = 1 := Set.ncard_singleton _
    omega
  obtain ⟨hfin_seq, hseq_le_rat⟩ := ncard_seqRatioSet_metaFib_le 1 1 altOneZeroSeq hfin_rat
  have hge_seq : 3 ≤ (seqRatioSet (metaFib 1 1 altOneZeroSeq)).ncard :=
    hcard3_q ▸ Set.ncard_le_ncard hsub_seq hfin_seq
  exact ⟨hasBoundedGaps_altOneZeroSeq, hfin_rat, by omega, by omega, hfin_seq, by omega, by omega⟩

/-! ### Repaired and sharp single-sequence finiteness bounds -/

private noncomputable def oneSeqReachPairs (p0 : MetaFibRatField × MetaFibRatField)
    (m : ℕ) : Finset (MetaFibRatField × MetaFibRatField) := by
  classical exact Finset.univ.image (oneSeqRatioWalk p0 (m := m))

private lemma mem_oneSeqReachPairs (p0 : MetaFibRatField × MetaFibRatField) {m : ℕ}
    (w : Fin m → Fin 2) :
    oneSeqRatioWalk p0 w ∈ oneSeqReachPairs p0 m := by
  classical exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩

private lemma card_oneSeqReachPairs_le (p0 : MetaFibRatField × MetaFibRatField) (m : ℕ) :
    (oneSeqReachPairs p0 m).card ≤ 2 ^ m := by
  classical exact Finset.card_image_le.trans (by simp [Fintype.card_pi])

private lemma sum_two_pow_add_two (k : ℕ) :
    2 + ∑ m ∈ Finset.range k, 2 ^ (m + 1) = 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

private lemma add_one_le_two_pow (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ']; omega

private lemma metaFibRatRatio_reset_pair (u : ℕ → Fin 2) {r : ℕ} (hr2 : 2 ≤ r)
    (hmem : r ∈ resetSet u) :
    (metaFibRatRatio u r, metaFibRatRatio u (r + 1)) = resetPair1 :=
  Prod.ext (metaFibRatRatio_reset_zero u hr2 hmem) (metaFibRatRatio_reset_one u hr2 hmem)

/-- If `0 < c`, `resetSet u` has bounded gaps at most `c`, and `1 ∉ resetSet u`, then
`ratFuncRatioSet u` is finite and has cardinality at most `2 ^ (c - 1)`. -/
theorem finite_and_ncard_ratFuncRatioSet_le_of_one_notMem {u : ℕ → Fin 2} {c : ℕ}
    (hc : 0 < c) (hgaps : HasBoundedGaps (resetSet u) c) (h1 : (1 : ℕ) ∉ resetSet u) :
    (ratFuncRatioSet u).Finite ∧ (ratFuncRatioSet u).ncard ≤ 2 ^ (c - 1) := by
  classical
  have hc2 : 2 ≤ c := two_le_of_hasBoundedGaps_resetSet hc hgaps
  let Base1 : Finset MetaFibRatField := {1, ratD1}
  let A : Finset MetaFibRatField :=
    Base1 ∪ (Finset.range (c - 2)).biUnion fun m ↦
      (oneSeqReachPairs resetPair1 (m + 1)).image Prod.snd
  refine ncard_le_of_subset_finset (t := A) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    obtain ⟨k, hle, hlt, hstep⟩ :=
      exists_mem_between_of_hasBoundedGaps (zero_mem_resetSet u) hgaps n
    rw [hasBoundedGaps_iff] at hgaps
    let r := Nat.nth (· ∈ resetSet u) k
    have hr_pair : (metaFibRatRatio u r, metaFibRatRatio u (r + 1)) = resetPair1 := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · simp [hr0, resetPair1, ratD1]
      · have hr_mem : r ∈ resetSet u := Nat.nth_mem_of_infinite hgaps.1 k
        have hr_ne1 : r ≠ 1 := fun heq ↦ h1 (heq ▸ hr_mem)
        exact metaFibRatRatio_reset_pair u (by omega) hr_mem
    change r ≤ n at hle
    change n < Nat.nth (· ∈ resetSet u) (k + 1) at hlt
    change Nat.nth (· ∈ resetSet u) (k + 1) ≤ r + c at hstep
    rcases eq_or_lt_of_le hle with rfl | hgt0
    · have hfst := congrArg Prod.fst hr_pair; dsimp [resetPair1] at hfst
      rw [hfst]; exact Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [Base1]))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt0) with rfl | hgt1
      · have hsnd := congrArg Prod.snd hr_pair; dsimp [resetPair1] at hsnd
        rw [hsnd]; exact Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [Base1]))
      · let m := n - r - 2
        rw [show n = r + (m + 1) + 1 by omega]
        have hwalk := congrArg Prod.snd (metaFibRatRatio_pair_walk u r (m + 1))
        dsimp only at hwalk; rw [hwalk, hr_pair]
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨m, Finset.mem_range.mpr (by omega),
            Finset.mem_image_of_mem Prod.snd (mem_oneSeqReachPairs resetPair1 _)⟩))
  · calc
      A.card ≤ 2 + ∑ m ∈ Finset.range (c - 2), 2 ^ (m + 1) :=
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)).trans
          (Nat.add_le_add (Finset.card_insert_le 1 {ratD1}) (Finset.sum_le_sum fun m _ ↦
            Finset.card_image_le.trans (card_oneSeqReachPairs_le resetPair1 (m + 1))))
      _ = 2 ^ (c - 2 + 1) := sum_two_pow_add_two (c - 2)
      _ = 2 ^ (c - 1) := by rw [show c - 2 + 1 = c - 1 by omega]

/-- Integer specialization of `finite_and_ncard_ratFuncRatioSet_le_of_one_notMem`. -/
theorem finite_and_ncard_seqRatioSet_metaFib_le_of_one_notMem (a b : ℤ) {u : ℕ → Fin 2} {c : ℕ}
    (hc : 0 < c) (hgaps : HasBoundedGaps (resetSet u) c) (h1 : (1 : ℕ) ∉ resetSet u) :
    (seqRatioSet (metaFib a b u)).Finite ∧ (seqRatioSet (metaFib a b u)).ncard ≤ 2 ^ (c - 1) := by
  obtain ⟨hfin, hle⟩ := finite_and_ncard_ratFuncRatioSet_le_of_one_notMem hc hgaps h1
  obtain ⟨hfin_seq, hle_seq⟩ := ncard_seqRatioSet_metaFib_le a b u hfin
  exact ⟨hfin_seq, hle_seq.trans hle⟩

/-- For all `c ≥ 3`, if `resetSet u` has bounded gaps at most `c` (with no restriction on
`1 ∈ resetSet u`), then `ratFuncRatioSet u` is finite and has cardinality at most `2 ^ (c - 1)`. -/
theorem finite_and_ncard_ratFuncRatioSet_le_of_three_le {u : ℕ → Fin 2} {c : ℕ}
    (hc : 3 ≤ c) (hgaps : HasBoundedGaps (resetSet u) c) :
    (ratFuncRatioSet u).Finite ∧ (ratFuncRatioSet u).ncard ≤ 2 ^ (c - 1) := by
  classical
  by_cases h1 : (1 : ℕ) ∈ resetSet u
  · have hgaps0 := hgaps
    rw [hasBoundedGaps_iff] at hgaps
    obtain ⟨hn1, hrat2⟩ := nth_resetSet_one_and_ratio_two hgaps.1 h1
    let n2 := Nat.nth (· ∈ resetSet u) 2
    have hn2_le : n2 ≤ 1 + c := by have h := hgaps.2 1; rw [hn1] at h; exact h
    let Base1 : Finset MetaFibRatField := {1, ratD1}
    let Tail : Finset MetaFibRatField :=
      Base1 ∪
        ((Finset.range (c - 3)).biUnion fun m ↦
          (oneSeqReachPairs resetPair1 (m + 1)).image Prod.snd) ∪
        ((oneSeqReachPairs resetPair1 (c - 3)).image fun p ↦ (oneSeqRatioStep p 0).2)
    have hrat2_mem_tail : ratD2 / ratD1 ∈ Tail := by
      have hstep0 : (oneSeqRatioStep resetPair1 0).2 = ratD2 / ratD1 := by
        simp only [oneSeqRatioStep, oneSeqRatioNext, ↓reduceIte, resetPair1, ratD1]
        exact algebra_step_d1_div
      rcases eq_or_lt_of_le hc with rfl | hc4
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨resetPair1, ?_, hstep0⟩)
        simpa [oneSeqRatioWalk] using mem_oneSeqReachPairs resetPair1 (fun _ : Fin 0 ↦ 0)
      · refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩))
        refine Finset.mem_image.mpr ⟨oneSeqRatioStep resetPair1 0, ?_, hstep0⟩
        simpa [oneSeqRatioWalk] using mem_oneSeqReachPairs resetPair1 (fun _ : Fin 1 ↦ 0)
    have hTail_mem : ∀ n, n2 ≤ n → metaFibRatRatio u n ∈ Tail := by
      intro n hn
      obtain ⟨k, _, hr2, hle, hlt, hstep⟩ :=
        exists_mem_between_ge_two (zero_mem_resetSet u) hgaps0 hn
      let r := Nat.nth (· ∈ resetSet u) k
      have hr_pair := metaFibRatRatio_reset_pair u hr2 (Nat.nth_mem_of_infinite hgaps.1 k)
      change r ≤ n at hle
      change n < Nat.nth (· ∈ resetSet u) (k + 1) at hlt
      change Nat.nth (· ∈ resetSet u) (k + 1) ≤ r + c at hstep
      rcases eq_or_lt_of_le hle with rfl | hgt0
      · have hfst := congrArg Prod.fst hr_pair; dsimp [resetPair1] at hfst; rw [hfst]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Base1]))
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt0) with rfl | hgt1
        · have hsnd := congrArg Prod.snd hr_pair; dsimp [resetPair1] at hsnd; rw [hsnd]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Base1]))
        · by_cases hlast : n < r + c - 1
          · let m := n - r - 2
            rw [show n = r + (m + 1) + 1 by omega]
            have hwalk := congrArg Prod.snd (metaFibRatRatio_pair_walk u r (m + 1))
            dsimp only at hwalk; rw [hwalk, hr_pair]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨m, Finset.mem_range.mpr (by omega),
                Finset.mem_image_of_mem Prod.snd (mem_oneSeqReachPairs resetPair1 _)⟩))
          · have hr_next_eq : Nat.nth (· ∈ resetSet u) (k + 1) = r + c := by omega
            have hr_next_mem : r + c ∈ resetSet u :=
              hr_next_eq ▸ Nat.nth_mem_of_infinite hgaps.1 (k + 1)
            have hu_zero : u (n + 1) = 0 := by
              rw [show n + 1 = r + c by omega]
              rw [mem_resetSet_iff] at hr_next_mem
              rcases hr_next_mem with ⟨hu0, _, _⟩ | h0
              · exact hu0
              · omega
            have hp_prev : (metaFibRatRatio u (r + (c - 3)),
                metaFibRatRatio u (r + (c - 3) + 1)) ∈ oneSeqReachPairs resetPair1 (c - 3) := by
              rw [metaFibRatRatio_pair_walk u r (c - 3), hr_pair]
              exact mem_oneSeqReachPairs resetPair1 _
            have hstep_last := metaFibRatRatio_pair_succ u (k := r + (c - 3) + 1) (by omega)
            rw [show r + (c - 3) + 1 - 1 = r + (c - 3) by omega,
              show r + (c - 3) + 1 + 1 = n by omega,
              show r + (c - 3) + 1 + 2 = n + 1 by omega, hu_zero] at hstep_last
            have hsnd := congrArg Prod.snd hstep_last; dsimp only at hsnd; rw [hsnd]
            exact Finset.mem_union_right _
              (Finset.mem_image_of_mem (fun p ↦ (oneSeqRatioStep p 0).2) hp_prev)
    let Rem : Finset MetaFibRatField :=
      (Finset.range (c - 2)).image fun i ↦ metaFibRatRatio u (i + 3)
    refine ncard_le_of_subset_finset (t := Tail ∪ Rem) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      by_cases hn_tail : n2 ≤ n
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hTail_mem n hn_tail))
      · by_cases hn3 : n < 3
        · match n with
          | 0 =>
            exact Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Base1]))))
          | 1 =>
            exact Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [Base1, ratD1]))))
          | 2 => rw [hrat2]; exact Finset.mem_coe.mpr (Finset.mem_union_left _ hrat2_mem_tail)
        · refine Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨n - 3, Finset.mem_range.mpr (by omega), ?_⟩))
          congr 1; omega
    · have hTail_card : Tail.card ≤ 3 * 2 ^ (c - 3) := by
        calc
          Tail.card ≤ 2 + ∑ m ∈ Finset.range (c - 3), 2 ^ (m + 1) + 2 ^ (c - 3) :=
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_union_le _ _).trans
                (Nat.add_le_add_left Finset.card_biUnion_le _)) _)).trans
              (Nat.add_le_add (Nat.add_le_add (Finset.card_insert_le 1 {ratD1})
                (Finset.sum_le_sum fun m _ ↦
                  Finset.card_image_le.trans (card_oneSeqReachPairs_le resetPair1 (m + 1))))
                (Finset.card_image_le.trans (card_oneSeqReachPairs_le resetPair1 (c - 3))))
          _ = 3 * 2 ^ (c - 3) := by rw [sum_two_pow_add_two (c - 3)]; ring
      have hRem_card : Rem.card ≤ c - 2 :=
        Finset.card_image_le.trans (Finset.card_range (c - 2)).le
      have h1' := Finset.card_union_le Tail Rem
      have hbd := add_one_le_two_pow (c - 3)
      have hpow : 2 ^ (c - 1) = 4 * 2 ^ (c - 3) := by
        rw [show c - 1 = (c - 3) + 2 by omega, pow_add]; ring
      omega
  · exact finite_and_ncard_ratFuncRatioSet_le_of_one_notMem (by omega) hgaps h1

/-- Integer specialization of `finite_and_ncard_ratFuncRatioSet_le_of_three_le`. -/
theorem finite_and_ncard_seqRatioSet_metaFib_le_of_three_le (a b : ℤ) {u : ℕ → Fin 2} {c : ℕ}
    (hc : 3 ≤ c) (hgaps : HasBoundedGaps (resetSet u) c) :
    (seqRatioSet (metaFib a b u)).Finite ∧ (seqRatioSet (metaFib a b u)).ncard ≤ 2 ^ (c - 1) := by
  obtain ⟨hfin, hle⟩ := finite_and_ncard_ratFuncRatioSet_le_of_three_le hc hgaps
  obtain ⟨hfin_seq, hle_seq⟩ := ncard_seqRatioSet_metaFib_le a b u hfin
  exact ⟨hfin_seq, hle_seq.trans hle⟩

/-- Sharp unconditional bound at `c = 2`: if `HasBoundedGaps (resetSet u) 2`, then
`ratFuncRatioSet u` is finite and has cardinality at most `3`. -/
theorem finite_and_ncard_ratFuncRatioSet_le_three_of_two {u : ℕ → Fin 2}
    (hgaps : HasBoundedGaps (resetSet u) 2) :
    (ratFuncRatioSet u).Finite ∧ (ratFuncRatioSet u).ncard ≤ 3 := by
  classical
  by_cases h1 : (1 : ℕ) ∈ resetSet u
  · have hgaps0 := hgaps
    rw [hasBoundedGaps_iff] at hgaps
    obtain ⟨hn1, hrat2⟩ := nth_resetSet_one_and_ratio_two hgaps.1 h1
    have hn2_le : Nat.nth (· ∈ resetSet u) 2 ≤ 3 := by
      have h := hgaps.2 1; rw [hn1] at h; exact h
    let B3 : Finset MetaFibRatField := {1, ratD1, ratD2 / ratD1}
    refine ncard_le_of_subset_finset (t := B3) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      by_cases hn3 : n < 3
      · match n with
        | 0 => exact Finset.mem_coe.mpr (by simp [B3])
        | 1 => exact Finset.mem_coe.mpr (by simp [B3, ratD1])
        | 2 => rw [hrat2]; exact Finset.mem_coe.mpr (by simp [B3])
      · obtain ⟨k, _, hr2, hle, hlt, hstep⟩ :=
          exists_mem_between_ge_two (n := n) (zero_mem_resetSet u) hgaps0 (by omega)
        let r := Nat.nth (· ∈ resetSet u) k
        have hr_mem : r ∈ resetSet u := Nat.nth_mem_of_infinite hgaps.1 k
        change r ≤ n at hle
        change n < Nat.nth (· ∈ resetSet u) (k + 1) at hlt
        change Nat.nth (· ∈ resetSet u) (k + 1) ≤ r + 2 at hstep
        rcases eq_or_lt_of_le hle with rfl | hgt0
        · rw [metaFibRatRatio_reset_zero u hr2 hr_mem]
          exact Finset.mem_coe.mpr (by simp [B3])
        · rw [show n = r + 1 by omega, metaFibRatRatio_reset_one u hr2 hr_mem]
          exact Finset.mem_coe.mpr (by simp [B3, ratD1])
    · have h1' := Finset.card_insert_le (1 : MetaFibRatField) {ratD1, ratD2 / ratD1}
      have h2' := Finset.card_insert_le ratD1 {ratD2 / ratD1}
      have h3' : ({ratD2 / ratD1} : Finset MetaFibRatField).card = 1 := Finset.card_singleton _
      dsimp only [B3]; omega
  · obtain ⟨hfin, hle⟩ := finite_and_ncard_ratFuncRatioSet_le_of_one_notMem (by omega) hgaps h1
    exact ⟨hfin, hle.trans (by norm_num)⟩

/-- Integer specialization of `finite_and_ncard_ratFuncRatioSet_le_three_of_two`. -/
theorem finite_and_ncard_seqRatioSet_metaFib_le_three_of_two (a b : ℤ) {u : ℕ → Fin 2}
    (hgaps : HasBoundedGaps (resetSet u) 2) :
    (seqRatioSet (metaFib a b u)).Finite ∧ (seqRatioSet (metaFib a b u)).ncard ≤ 3 := by
  obtain ⟨hfin, hle⟩ := finite_and_ncard_ratFuncRatioSet_le_three_of_two hgaps
  obtain ⟨hfin_seq, hle_seq⟩ := ncard_seqRatioSet_metaFib_le a b u hfin
  exact ⟨hfin_seq, hle_seq.trans hle⟩

/-- If `0 < c`, `resetSet u` has bounded gaps at most `c`, and `u` is `k`-automatic (`[NeZero k]`),
then the rational-function ratio sequence `metaFibRatRatio u : ℕ → ℚ(a, b)` is `k`-automatic. -/
theorem isAutomatic_metaFibRatRatio {k : ℕ} [NeZero k] {u : ℕ → Fin 2} {c : ℕ}
    (hc : 0 < c) (hgaps : HasBoundedGaps (resetSet u) c) (hu : IsAutomatic k u) :
    IsAutomatic k (metaFibRatRatio u) := by
  rw [← twoSeqResetSet_self] at hgaps; rw [← twoSeqMetaFibRatRatio_self]
  exact isAutomatic_twoSeqMetaFibRatRatio hc hgaps hu hu

/-- Fixed-integer single-sequence automaticity transfer: if `0 < c`, `resetSet u` has bounded
gaps at most `c`, and `u` is `k`-automatic (`[NeZero k]`), then for all `a, b : ℤ` the projective
consecutive ratio sequence `projRatioSeq (metaFib a b u)` in `OnePoint ℝ` is `k`-automatic. -/
theorem isAutomatic_projRatioSeq_metaFib (a b : ℤ) {k : ℕ} [NeZero k] {u : ℕ → Fin 2} {c : ℕ}
    (hc : 0 < c) (hgaps : HasBoundedGaps (resetSet u) c) (hu : IsAutomatic k u) :
    IsAutomatic k (projRatioSeq (metaFib a b u)) := by
  rw [← twoSeqResetSet_self] at hgaps; rw [← twoSeqMetaFib_self]
  exact isAutomatic_projRatioSeq_twoSeqMetaFib a b hc hgaps hu hu

/-! ### 3. Inverse automaticity for single-sequence ratio sequences -/

private lemma metaFibRatRatio_add_two_eq_iff_eq_zero (u : ℕ → Fin 2) (n : ℕ) :
    metaFibRatRatio u (n + 2) = paramA + paramB / metaFibRatRatio u (n + 1) ↔
      u (n + 3) = 0 := by
  refine ⟨fun heq ↦ ?_, fun hu0 ↦ metaFibRatRatio_of_eq_zero u (by omega) hu0⟩
  rcases fin2_cases (u (n + 3)) with hu0 | hu1
  · exact hu0
  · exfalso
    have hne2 : metaFibRat u (n + 2) ≠ 0 := metaFibRat_ne_zero u (n + 2)
    have hmul : metaFibRat u (n + 3) =
        paramA * metaFibRat u (n + 2) + paramB * metaFibRat u (n + 1) := by
      rw [metaFibRatRatio_def, metaFibRatRatio_def, div_div_eq_mul_div,
        add_div' _ _ _ hne2, div_eq_div_iff hne2 hne2] at heq
      exact mul_right_cancel₀ hne2 heq
    have hrec1 : metaFibRat u (n + 3) =
        paramA * metaFibRat u (n + 1) + paramB * metaFibRat u n := by
      simpa [metaFibRat_def] using metaFib_of_eq_one paramA paramB u (n := n + 3) (by omega) hu1
    have hrat_eq : paramA * metaFibRat u (n + 2) + paramB * metaFibRat u (n + 1) =
        paramA * metaFibRat u (n + 1) + paramB * metaFibRat u n := hmul.symm.trans hrec1
    rw [paramA_def, paramB_def, ← algebraMap_metaFibPoly, ← algebraMap_metaFibPoly,
      ← algebraMap_metaFibPoly, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      ← map_add, ← map_add] at hrat_eq
    have heval := congrArg (MvPolynomial.eval ![(1 : ℚ), 1])
      ((IsFractionRing.injective MetaFibPolyRing MetaFibRatField) hrat_eq)
    simp only [map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_metaFibPoly, one_mul] at heval
    have hcast (m : ℕ) : metaFib (1 : ℚ) 1 u m = ((metaFib (1 : ℤ) 1 u m : ℤ) : ℚ) := by
      simpa using (map_metaFib (Int.castRingHom ℚ) 1 1 u m).symm
    rw [hcast, hcast, hcast] at heval
    have hq_eq : ((metaFib (1 : ℤ) 1 u (n + 2) : ℤ) : ℚ) = ((metaFib (1 : ℤ) 1 u n : ℤ) : ℚ) := by
      linarith
    have hz_eq : metaFib (1 : ℤ) 1 u (n + 2) = metaFib (1 : ℤ) 1 u n := Int.cast_injective hq_eq
    have hlt := metaFib_one_one_sub_two_lt u (n := n + 2) (by omega)
    rw [Nat.add_sub_cancel] at hlt; omega

/-- If the rational-function ratio sequence `metaFibRatRatio u : ℕ → ℚ(a, b)` is `k`-automatic
(`[NeZero k]`), then the underlying binary sequence `u : ℕ → Fin 2` is also `k`-automatic. -/
theorem isAutomatic_of_isAutomatic_metaFibRatRatio {k : ℕ} [NeZero k] {u : ℕ → Fin 2}
    (hh : IsAutomatic k (metaFibRatRatio u)) : IsAutomatic k u := by
  classical
  let decode : MetaFibRatField × MetaFibRatField → Fin 2 := fun p ↦
    if p.1 = paramA + paramB / p.2 then 0 else 1
  have hshift : IsAutomatic k (fun n ↦ u (n + 3)) := by
    convert ((hh.comp_add_right 2).prodMk (hh.comp_add_right 1)).map decode with n
    rcases fin2_cases (u (n + 3)) with hu0 | hu1
    · simp [decode, hu0, (metaFibRatRatio_add_two_eq_iff_eq_zero u n).mpr hu0]
    · have hne : metaFibRatRatio u (n + 2) ≠ paramA + paramB / metaFibRatRatio u (n + 1) := by
        intro heq
        have hu0 := (metaFibRatRatio_add_two_eq_iff_eq_zero u n).mp heq
        rw [hu1] at hu0; exact absurd hu0 (by decide)
      simp [decode, hu1, hne]
  exact (isAutomatic_comp_add_right_iff 3).mp hshift

/-! ### 4. Two-sequence counterexample to inverse automaticity and square indicators -/

/-- The first binary shift sequence `u_n` in the period-`4` two-sequence construction: `0` when
`n ≡ 0, 3 (mod 4)`, `1` when `n ≡ 1 (mod 4)`, and `s n` when `n ≡ 2 (mod 4)`. -/
def modFourExampleU (s : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  if n % 4 = 1 then 1 else if n % 4 = 2 then s n else 0

/-- Definitional unfolding of `modFourExampleU`. -/
theorem modFourExampleU_def (s : ℕ → Fin 2) (n : ℕ) :
    modFourExampleU s n = if n % 4 = 1 then 1 else if n % 4 = 2 then s n else 0 := by rfl

/-- The second binary shift sequence `v_n` in the period-`4` two-sequence construction: `1` when
`n ≡ 1 (mod 4)` and `0` otherwise. -/
def modFourExampleV (n : ℕ) : Fin 2 :=
  if n % 4 = 1 then 1 else 0

/-- Definitional unfolding of `modFourExampleV`. -/
theorem modFourExampleV_def (n : ℕ) : modFourExampleV n = if n % 4 = 1 then 1 else 0 := by rfl

/-- For every binary sequence `s : ℕ → Fin 2`, the consecutive ratio sequence
`twoSeqMetaFibRatRatio (modFourExampleU s) modFourExampleV` repeats the `4` values
`1`, `a + b`, `(a^2 + ab + b) / (a + b)`, `(a^3 + a^2 b + 2ab + b^2) / (a^2 + ab + b)` modulo `4`
independently of `s`. -/
theorem twoSeqMetaFibRatRatio_modFourExample_eq (s : ℕ → Fin 2) (n : ℕ) :
    twoSeqMetaFibRatRatio (modFourExampleU s) modFourExampleV n =
      if n % 4 = 0 then 1
      else if n % 4 = 1 then paramA + paramB
      else if n % 4 = 2 then
        (paramA ^ 2 + paramA * paramB + paramB) / (paramA + paramB)
      else
        (paramA ^ 3 + paramA ^ 2 * paramB + 2 * paramA * paramB + paramB ^ 2) /
          (paramA ^ 2 + paramA * paramB + paramB) := by
  have hpair4 : ∀ m : ℕ,
      (twoSeqMetaFibRatRatio (modFourExampleU s) modFourExampleV (4 * m),
        twoSeqMetaFibRatRatio (modFourExampleU s) modFourExampleV (4 * m + 1)) =
          (1, paramA + paramB) := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · exact twoSeqMetaFibRatRatio_pair_of_zero_one (modFourExampleU s) modFourExampleV
        (n := 4 * m) (by omega) (by simp [modFourExampleU_def])
        (by simp [modFourExampleU_def, show (4 * m + 1) % 4 = 1 by omega])
        (by simp [modFourExampleV_def])
        (by simp [modFourExampleV_def, show (4 * m + 1) % 4 = 1 by omega])
        (by simp [modFourExampleV_def, show (4 * m + 2) % 4 = 2 by omega])
  have h2_eq : ∀ m : ℕ,
      twoSeqMetaFibRatRatio (modFourExampleU s) modFourExampleV (4 * m + 2) = ratD2 / ratD1 :=
    fun m ↦ by
      have hsnd := congrArg Prod.snd (hpair4 m); dsimp only at hsnd
      rw [twoSeqMetaFibRatRatio_of_zero_zero (modFourExampleU s) modFourExampleV (by omega)
          (by simp [modFourExampleU_def, show (4 * m + 3) % 4 = 3 by omega])
          (by simp [modFourExampleV_def, show (4 * m + 3) % 4 = 3 by omega]),
        show 4 * m + 2 - 1 = 4 * m + 1 by omega, hsnd]
      exact algebra_step_d1_div
  have h3_eq : ∀ m : ℕ,
      twoSeqMetaFibRatRatio (modFourExampleU s) modFourExampleV (4 * m + 3) = ratD3 / ratD2 :=
    fun m ↦ by
      rw [twoSeqMetaFibRatRatio_of_zero_zero (modFourExampleU s) modFourExampleV (by omega)
          (by simp [modFourExampleU_def, show (4 * m + 4) % 4 = 0 by omega])
          (by simp [modFourExampleV_def, show (4 * m + 4) % 4 = 0 by omega]),
        show 4 * m + 3 - 1 = 4 * m + 2 by omega, h2_eq m]
      exact algebra_step_d2_div_d1_zero_zero
  let m := n / 4
  have hdiv : 4 * m + n % 4 = n := Nat.div_add_mod n 4
  have hlt4 : n % 4 < 4 := Nat.mod_lt n (by omega)
  match hr : n % 4 with
  | 0 => rw [show n = 4 * m by omega]; exact congrArg Prod.fst (hpair4 m)
  | 1 => rw [show n = 4 * m + 1 by omega]; exact congrArg Prod.snd (hpair4 m)
  | 2 => rw [show n = 4 * m + 2 by omega]; exact h2_eq m
  | 3 => rw [show n = 4 * m + 3 by omega]; exact h3_eq m
  | _ + 4 => omega

/-- For every binary sequence `s : ℕ → Fin 2`, the ratio sequence
`twoSeqMetaFibRatRatio (modFourExampleU s) modFourExampleV` is purely periodic with period `4`. -/
theorem twoSeqMetaFibRatRatio_modFourExample_periodic (s : ℕ → Fin 2) (n : ℕ) :
    twoSeqMetaFibRatRatio (modFourExampleU s) modFourExampleV (n + 4) =
      twoSeqMetaFibRatRatio (modFourExampleU s) modFourExampleV n := by
  rw [twoSeqMetaFibRatRatio_modFourExample_eq, twoSeqMetaFibRatRatio_modFourExample_eq,
    Nat.add_mod_right]

/-- For every binary sequence `s : ℕ → Fin 2` and every nonzero radix `k`, the ratio sequence
`twoSeqMetaFibRatRatio (modFourExampleU s) modFourExampleV` is `k`-automatic. -/
theorem isAutomatic_twoSeqMetaFibRatRatio_modFourExample {k : ℕ} [NeZero k] (s : ℕ → Fin 2) :
    IsAutomatic k (twoSeqMetaFibRatRatio (modFourExampleU s) modFourExampleV) :=
  isAutomatic_of_eventually_periodic (N := 0) (p := 4) (by omega) fun n _ ↦
    twoSeqMetaFibRatRatio_modFourExample_periodic s n

/-- The binary characteristic sequence of squares on `ℕ`, taking value `1` if `IsSquare n` and `0`
otherwise. -/
def squareIndicator (n : ℕ) : Fin 2 :=
  if IsSquare n then 1 else 0

/-- Definitional unfolding of `squareIndicator`. -/
theorem squareIndicator_def (n : ℕ) : squareIndicator n = if IsSquare n then 1 else 0 := by rfl

private lemma not_isSquare_of_mod_four_eq_two {n : ℕ} (h : n % 4 = 2) : ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have hmul : (r * r) % 4 = ((r % 4) * (r % 4)) % 4 := Nat.mul_mod r r 4
  have hlt : r % 4 < 4 := Nat.mod_lt r (by omega)
  match hr : r % 4 with
  | 0 | 1 | 2 | 3 => rw [hr] at hmul; omega
  | _ + 4 => omega

/-- Because no square in `ℕ` is congruent to `2` modulo `4`, substituting `squareIndicator` directly
into `modFourExampleU` collapses to the `4`-periodic sequence `modFourExampleV`. -/
theorem modFourExampleU_squareIndicator_eq :
    modFourExampleU squareIndicator = modFourExampleV := by
  ext n
  simp only [modFourExampleU_def, modFourExampleV_def, squareIndicator_def]
  by_cases h1 : n % 4 = 1
  · simp [h1]
  · by_cases h2 : n % 4 = 2
    · simp [h2, not_isSquare_of_mod_four_eq_two h2]
    · simp [h1, h2]

/-- Counterexample to the literal `s = squareIndicator` choice in `modFourExampleU`: for every
nonzero radix `k`, `modFourExampleU squareIndicator` is `4`-periodic and hence `k`-automatic. -/
theorem isAutomatic_modFourExampleU_squareIndicator {k : ℕ} [NeZero k] :
    IsAutomatic k (modFourExampleU squareIndicator) := by
  rw [modFourExampleU_squareIndicator_eq]
  refine isAutomatic_of_eventually_periodic (N := 0) (p := 4) (by omega) fun n _ ↦ ?_
  simp [modFourExampleV_def, Nat.add_mod_right]

private lemma not_isSquare_between_consecutive {M N : ℕ} (hgt : M * M < N)
    (hlt : N < (M + 1) * (M + 1)) : ¬ IsSquare N := by
  rintro ⟨r, rfl⟩
  by_cases hr : r ≤ M
  · have hle := Nat.mul_le_mul hr hr; omega
  · have hle := Nat.mul_le_mul (show M + 1 ≤ r by omega) (show M + 1 ≤ r by omega); omega

/-- For every radix `k ≥ 2`, the characteristic sequence of squares `squareIndicator` is not
`k`-automatic. -/
theorem not_isAutomatic_squareIndicator {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ¬ IsAutomatic k squareIndicator := by
  intro ha
  let g : ℕ → ℕ → Fin 2 := fun i n ↦ squareIndicator (k ^ (2 * (i + 1)) * n + 1)
  have hg_mem : ∀ i : ℕ, g i ∈ kernel k squareIndicator := fun i ↦ by
    have hpow : 2 ≤ k ^ (2 * (i + 1)) := hk.trans (Nat.le_self_pow (by omega) k)
    exact mem_kernel.mpr ⟨2 * (i + 1), 1, by omega, rfl⟩
  have hne_lt : ∀ {i j : ℕ}, i < j → g i ≠ g j := by
    intro i j hij hgeq
    let a := i + 1; let b := j + 1; let n0 := k ^ (2 * b) + 2
    have hgj : g j n0 = 1 := by
      have hsq : IsSquare (k ^ (2 * b) * n0 + 1) := ⟨k ^ (2 * b) + 1, by dsimp [n0]; ring⟩
      change squareIndicator (k ^ (2 * b) * n0 + 1) = 1
      rw [squareIndicator_def, ite_eq_left hsq]
    have hgi : g i n0 = 0 := by
      let M := k ^ (a + b)
      have hval : k ^ (2 * a) * n0 + 1 = M * M + 2 * k ^ (2 * a) + 1 := by
        calc
          k ^ (2 * a) * (k ^ (2 * b) + 2) + 1 = k ^ (2 * a + 2 * b) + 2 * k ^ (2 * a) + 1 := by
            rw [pow_add]; ring
          _ = M * M + 2 * k ^ (2 * a) + 1 := by
            rw [show 2 * a + 2 * b = (a + b) + (a + b) by omega, pow_add]
      have hpow_pos : 0 < k ^ (2 * a) := pow_pos (by omega) (2 * a)
      have hpow_lt : k ^ (2 * a) < M := Nat.pow_lt_pow_right (by omega) (by omega)
      have hnot_sq : ¬ IsSquare (k ^ (2 * a) * n0 + 1) := by
        rw [hval]
        refine not_isSquare_between_consecutive (M := M) (by omega) ?_
        calc
          M * M + 2 * k ^ (2 * a) + 1 < M * M + 2 * M + 1 := by omega
          _ = (M + 1) * (M + 1) := by ring
      change squareIndicator (k ^ (2 * a) * n0 + 1) = 0
      rw [squareIndicator_def, ite_eq_right hnot_sq]
    have heval := congrFun hgeq n0; rw [hgi, hgj] at heval; exact absurd heval (by decide)
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hne_lt hlt hij)
    · rfl
    · exact False.elim (hne_lt hgt hij.symm)
  exact Set.infinite_of_injective_forall_mem hg_inj hg_mem ha.finite_kernel

/-- Binary sequence placing `squareIndicator` along the `2 mod 4` residue progression via
`n ↦ squareIndicator ((n - 2) / 4)`. -/
def shiftedSquareSeq (n : ℕ) : Fin 2 :=
  squareIndicator ((n - 2) / 4)

/-- Definitional unfolding of `shiftedSquareSeq`. -/
theorem shiftedSquareSeq_def (n : ℕ) : shiftedSquareSeq n = squareIndicator ((n - 2) / 4) := by rfl

/-- Repaired non-automatic witness for the two-sequence ratio construction: for every radix `k ≥ 2`,
`modFourExampleU shiftedSquareSeq` is not `k`-automatic, whereas for every nonzero radix `k'`,
`twoSeqMetaFibRatRatio (modFourExampleU shiftedSquareSeq) modFourExampleV` is `k'`-automatic. -/
theorem not_isAutomatic_modFourExampleU_shiftedSquareSeq :
    (∀ k : ℕ, [NeZero k] → 2 ≤ k → ¬ IsAutomatic k (modFourExampleU shiftedSquareSeq)) ∧
      (∀ k' : ℕ, [NeZero k'] →
        IsAutomatic k'
          (twoSeqMetaFibRatRatio (modFourExampleU shiftedSquareSeq) modFourExampleV)) := by
  refine ⟨fun k _ hk hu ↦ ?_, fun k' _ ↦
    isAutomatic_twoSeqMetaFibRatRatio_modFourExample shiftedSquareSeq⟩
  have hdec : (fun m : ℕ ↦ modFourExampleU shiftedSquareSeq (4 * m + 2)) = squareIndicator := by
    ext m
    rw [modFourExampleU_def, shiftedSquareSeq_def, show (4 * m + 2) % 4 = 2 by omega]
    simp
  exact not_isAutomatic_squareIndicator hk (hdec ▸ hu.comp_mul_add 4 2)

end Papers.arxiv_2412_11319
