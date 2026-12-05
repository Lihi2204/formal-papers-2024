module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Runs in Paperfolding
   Sequences", arXiv:2412.17930, https://arxiv.org/abs/2412.17930, DOI:
   https://doi.org/10.1017/S0004972725100440. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import PaperLib.Computability.AutomaticSequence.SynchronizedSequence
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2412_17930.EndPositions
public import TauCeti.Computability.AutomaticSequence

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Regular Paperfolding Run Sequences, Specialized Automata, and Hendriks's Sum Property

Formalizes Section 4 of Jeffrey Shallit, *Runs in Paperfolding Sequences* (`arXiv:2412.17930`,
`arxiv2.tex`), specializing the run-length, run-start, and run-end
sequences to the regular unfolding `regularUnfolding` (`1^\omega`):

1. **Regular paperfolding run sequences and `TauCeti.paperfolding` bridge**
   (`arxiv2.tex:620-638`): `regRunLen` (`g(n)`, OEIS A088431), `regRunEnd` (`h(n)`), and
   `regRunStart` (OEIS A371594), their concrete prefixes (`regRun_prefix_examples`), dyadic
   formulas for the associated sequence `regAssoc := assocSeq regularUnfolding`
   (`infPfWord_regAssoc_two_mul`), and the canonical bridge identifying
   `infPfWord regularUnfolding (n + 1)` with `TauCeti.paperfolding n`
   (`infPfWord_regularUnfolding_succ_eq_paperfolding`, `paperfolding_eq_decide_infPfWord`),
   yielding `2`-automaticity (`isAutomatic_infPfWord_regularUnfolding`) and non-eventual
   periodicity (`not_eventually_periodic_infPfWord_regularUnfolding`).
2. **Run-length DFAO and `2`-automaticity** (`\label{fig4}`, `RLR.pdf`): the `12`-state LSD-first
   DFAO `rlrDFAO : TauCeti.DFAO (Fin 2) (Fin 12) ℕ`, full-word correctness `output_eval_rlrDFAO`,
   digit-list specialization `output_eval_rlrDFAO_digits`, `isAutomatic_regRunLen`, and the
   exact characterization of length-`1` runs `regRunLen_eq_one_iff` (`arxiv2.tex:664-665`).
3. **Synchronized start- and end-position DFAs** (`\label{fig7}`, `sp_reg.pdf`,
   `ep_reg.pdf`): `spRegDFA` (`11` live states + dead sink `none`) and `epRegDFA` (`9` live states
   + dead sink `none`), full-word characterizations `mem_accepts_spRegDFA` and
   `mem_accepts_epRegDFA`, `2`-synchronization (`isSynchronizedSeq_regRunStart`,
   `isSynchronizedSeq_regRunEnd`), and the modulo-`4` ending formula `regRunEnd_of_mod_four_eq_one`
   with Walnut check `walnut_test32a_check` (`eval test32a`, `arxiv2.tex:698-702`).
4. **Complementary sequence `regT`, automaton `ttDFA`, and Theorem 10 (Hendriks's sum property)**
   (`\label{fig9}`, `tt.pdf`, `arxiv2.tex:709-757`): the sets `regHSet` and `regCompSet`, the
   increasing enumeration `regT`, its closed form `regT_eq`, monotonicity and image
   (`strictMonoOn_regT`, `image_regT_eq_regCompSet`), `2`-synchronization
   (`isSynchronizedSeq_regT`), the `7`-live-state DFA `ttDFA` with `mem_accepts_ttDFA` and the
   four Walnut verification properties (`ttDFA_total`, `ttDFA_functional`, `ttDFA_strictMono`,
   `ttDFA_range_iff_not_epRegDFA`), and Theorem 10 (Hendriks's sum property:
   `regRunLen_regRunEnd_add_one`, `regRunLen_regT_two_mul`, `regRunLen_regT_two_mul_sub_one`,
   `hendriks_sum_property`, and Walnut checks `walnut_parta_check`, `walnut_partb_check`,
   `walnut_partc_check`).

## Main declarations

- `regRunLen`, `regRunEnd`, `regRunStart`, `regRun_prefix_examples`, `regAssoc`,
  `infPfWord_regAssoc_two_mul`, `infPfWord_regularUnfolding_succ_eq_paperfolding`,
  `paperfolding_eq_decide_infPfWord`, `isAutomatic_infPfWord_regularUnfolding`,
  `not_eventually_periodic_infPfWord_regularUnfolding`.
- `rlrDFAO`, `output_eval_rlrDFAO`, `output_eval_rlrDFAO_digits`, `isAutomatic_regRunLen`,
  `regRunLen_eq_one_iff`.
- `spRegDFA`, `mem_accepts_spRegDFA`, `isSynchronizedSeq_regRunStart`, `epRegDFA`,
  `mem_accepts_epRegDFA`, `isSynchronizedSeq_regRunEnd`, `regRunEnd_of_mod_four_eq_one`,
  `walnut_test32a_check`.
- `regHSet`, `regCompSet`, `regT`, `regT_eq`, `strictMonoOn_regT`, `image_regT_eq_regCompSet`,
  `isSynchronizedSeq_regT`, `ttDFA`, `mem_accepts_ttDFA`, `ttDFA_total`, `ttDFA_functional`,
  `ttDFA_strictMono`, `ttDFA_range_iff_not_epRegDFA`, `regRunLen_regRunEnd_add_one`,
  `regRunLen_regT_two_mul`, `regRunLen_regT_two_mul_sub_one`, `hendriks_sum_property`,
  `walnut_parta_check`, `walnut_partb_check`, `walnut_partc_check`.

## Source correspondence

Corresponds to `arxiv2.tex`, Section 4 (`arXiv:2412.17930v2`):
- Regular run sequences and canonical `TauCeti.paperfolding` bridge (`arxiv2.tex:620-638`,
  complementing `PaperLib.Computability.AutomaticSequence.RudinShapiro`): `regRunLen`,
  `regRunEnd`, `regRunStart`, `regRun_prefix_examples`,
  `infPfWord_regularUnfolding_succ_eq_paperfolding`, `paperfolding_eq_decide_infPfWord`,
  `isAutomatic_infPfWord_regularUnfolding`,
  `not_eventually_periodic_infPfWord_regularUnfolding`.
- Figure 4 (`\label{fig4}`, `RLR.pdf`, `arxiv2.tex:640-658`): `rlrDFAO`, `output_eval_rlrDFAO`,
  `output_eval_rlrDFAO_digits`, `isAutomatic_regRunLen`.
- Length-`1` run criterion (`arxiv2.tex:664-665`): `regRunLen_eq_one_iff`.
- Figures 7–8 (`\label{fig7}`, `sp_reg.pdf`, `ep_reg.pdf`,
  `arxiv2.tex:668-693`): `spRegDFA`, `mem_accepts_spRegDFA`, `isSynchronizedSeq_regRunStart`,
  `epRegDFA`, `mem_accepts_epRegDFA`, `isSynchronizedSeq_regRunEnd`.
- Modulo-`4` ending formula and `eval test32a` (`arxiv2.tex:698-702`):
  `regRunEnd_of_mod_four_eq_one`, `walnut_test32a_check`.
- Theorem 10 (Hendriks's sum property), Figure 9 (`\label{fig9}`, `tt.pdf`), and Walnut queries
  `eval parta`, `eval partb`, `eval partc` (`arxiv2.tex:709-757`): `regHSet`, `regCompSet`,
  `regT`, `regT_eq`, `strictMonoOn_regT`, `image_regT_eq_regCompSet`, `isSynchronizedSeq_regT`,
  `ttDFA`, `mem_accepts_ttDFA`, `ttDFA_total`, `ttDFA_functional`, `ttDFA_strictMono`,
  `ttDFA_range_iff_not_epRegDFA`, `regRunLen_regRunEnd_add_one`, `regRunLen_regT_two_mul`,
  `regRunLen_regT_two_mul_sub_one`, `hendriks_sum_property`, `walnut_parta_check`,
  `walnut_partb_check`, `walnut_partc_check`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17930

section RegularSequences

/-- Length `g(n)` of the `n`-th maximal contiguous run of the regular paperfolding sequence
(`1`-indexed, with `regRunLen 0 = 0`; OEIS A088431). -/
def regRunLen (n : ℕ) : ℕ := infPfRunLen regularUnfolding n

/-- `1`-indexed ending position `h(n)` of the `n`-th maximal contiguous run of the regular
paperfolding sequence (`regRunEnd 0 = 0`). -/
def regRunEnd (n : ℕ) : ℕ := infPfRunEnd regularUnfolding n

/-- `1`-indexed starting position of the `n`-th maximal contiguous run of the regular paperfolding
sequence (`regRunStart 0 = 0`; OEIS A371594). -/
def regRunStart (n : ℕ) : ℕ := infPfRunStart regularUnfolding n

lemma regRunLen_def (n : ℕ) : regRunLen n = infPfRunLen regularUnfolding n := rfl

lemma regRunEnd_def (n : ℕ) : regRunEnd n = infPfRunEnd regularUnfolding n := rfl

lemma regRunStart_def (n : ℕ) : regRunStart n = infPfRunStart regularUnfolding n := rfl

@[simp, grind =] lemma regRunLen_zero : regRunLen 0 = 0 := rfl
@[simp, grind =] lemma regRunEnd_zero : regRunEnd 0 = 0 := rfl
@[simp, grind =] lemma regRunStart_zero : regRunStart 0 = 0 := rfl

@[simp, grind =] lemma regRunStart_one : regRunStart 1 = 1 :=
  isUnfoldingSeq_regularUnfolding.infPfRunStart_one

lemma regRunStart_succ (n : ℕ) : regRunStart (n + 1) = regRunEnd n + 1 := by
  cases n with
  | zero => simp [regRunStart_one]
  | succ k =>
    exact (isUnfoldingSeq_regularUnfolding.infPfRunEnd_add_one (n := k + 1) (by omega)).symm

/-- Associated unfolding instruction sequence `assocSeq regularUnfolding` of the regular
paperfolding sequence, equal to `1` at `0` and `-1` at every positive index. -/
def regAssoc : ℕ → ℤ := assocSeq regularUnfolding

lemma regAssoc_eq : regAssoc = assocSeq regularUnfolding := rfl

lemma regAssoc_def (n : ℕ) : regAssoc n = assocSeq regularUnfolding n := rfl

@[simp, grind =] lemma regAssoc_zero : regAssoc 0 = 1 := by
  rw [regAssoc_def, assocSeq_zero, regularUnfolding_apply, regularUnfolding_apply]
  rfl

@[simp, grind =] lemma regAssoc_succ (k : ℕ) : regAssoc (k + 1) = -1 := by
  rw [regAssoc_def, assocSeq_succ, regularUnfolding_apply, regularUnfolding_apply]
  rfl

lemma isUnfoldingSeq_regAssoc : IsUnfoldingSeq regAssoc :=
  isUnfoldingSeq_regularUnfolding.assocSeq

private lemma neg_one_pow_two_mul (m : ℕ) : (-1 : ℤ) ^ (2 * m) = 1 := by
  rw [pow_mul]
  norm_num

private lemma neg_one_pow_two_mul_add_one (m : ℕ) : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul]
  rfl

private lemma infPfWord_const_neg_one_two_mul {m : ℕ} (hm : 1 ≤ m) :
    infPfWord (fun _ ↦ (-1 : ℤ)) (2 * m) = infPfWord (fun _ ↦ (-1 : ℤ)) m :=
  infPfWord_two_mul (fun _ ↦ (-1 : ℤ)) hm

/-- Doubling identity for the associated paperfolding sequence of the regular paperfolding
sequence: `infPfWord regAssoc (2 * k) = (-1) ^ k * infPfWord regAssoc k` for all `k ≥ 1`. -/
theorem infPfWord_regAssoc_two_mul {k : ℕ} (hk : 1 ≤ k) :
    infPfWord regAssoc (2 * k) = (-1 : ℤ) ^ k * infPfWord regAssoc k := by
  have hshift : (fun i ↦ regAssoc (i + 1)) = fun _ ↦ (-1 : ℤ) := by
    funext i
    exact regAssoc_succ i
  have heven : ∀ m, 1 ≤ m → infPfWord regAssoc (2 * m) = infPfWord (fun _ ↦ (-1 : ℤ)) m := by
    intro m hm
    rw [infPfWord_two_mul regAssoc hm, hshift]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [heven (2 * m) hk, infPfWord_const_neg_one_two_mul hm, ← heven m hm,
      neg_one_pow_two_mul, one_mul]
  · rw [heven (2 * m + 1) hk, infPfWord_two_mul_add_one (fun _ ↦ (-1 : ℤ)) m,
      infPfWord_two_mul_add_one regAssoc m, regAssoc_zero, mul_one,
      neg_one_pow_two_mul_add_one, mul_comm]

/-- Odd-index values of the `0`-augmented associated sequence `augPf regAssoc`: `1` at `4k + 1`
and `-1` at `4k + 3`. -/
lemma augPf_regAssoc_two_mul_add_one (k : ℕ) :
    augPf regAssoc (2 * k + 1) = if k % 2 = 0 then 1 else -1 := by
  rw [augPf_two_mul_add_one_mod, regAssoc_zero]

private lemma augPf_regAssoc_four_mul_add_one (k : ℕ) : augPf regAssoc (4 * k + 1) = 1 := by
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega, augPf_regAssoc_two_mul_add_one]
  simp

private lemma augPf_regAssoc_four_mul_add_three (k : ℕ) : augPf regAssoc (4 * k + 3) = -1 := by
  rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by omega, augPf_regAssoc_two_mul_add_one]
  simp

/-- Doubling invariance of `augPf regAssoc` on even indices:
`augPf regAssoc (4 * k) = augPf regAssoc (2 * k)` for every `k : ℕ`. -/
lemma augPf_regAssoc_four_mul (k : ℕ) :
    augPf regAssoc (4 * k) = augPf regAssoc (2 * k) := by
  cases k with
  | zero => rfl
  | succ m =>
    rw [augPf_of_one_le regAssoc (by omega), augPf_of_one_le regAssoc (by omega),
      show 4 * (m + 1) = 2 * (2 * (m + 1)) by omega,
      infPfWord_regAssoc_two_mul (by omega), neg_one_pow_two_mul, one_mul]

/-- Values of `augPf regAssoc` at indices `4 * k + 2`: `-1` for even `k` (`8q + 2`) and `1` for
odd `k` (`8q + 6`). -/
lemma augPf_regAssoc_four_mul_add_two (k : ℕ) :
    augPf regAssoc (4 * k + 2) = if k % 2 = 0 then -1 else 1 := by
  rw [augPf_of_one_le regAssoc (by omega), show 4 * k + 2 = 2 * (2 * k + 1) by omega,
    infPfWord_regAssoc_two_mul (by omega), neg_one_pow_two_mul_add_one,
    infPfWord_two_mul_add_one_mod, regAssoc_zero]
  split_ifs <;> rfl

/-- Closed form for `regRunEnd n` for all `n : ℕ` in terms of `augPf regAssoc n`. -/
lemma regRunEnd_eq (n : ℕ) :
    regRunEnd n = if augPf regAssoc n = 1 then 2 * n else 2 * n - 1 := by
  cases n with
  | zero => simp [regRunEnd_zero]
  | succ k =>
    have hE := infPfRunEnd_add_eps_eq_two_mul isUnfoldingSeq_regularUnfolding (n := k + 1)
      (by omega)
    rw [← regRunEnd_def, infPfEndEps_def, ← regAssoc_eq, ← augPf_succ] at hE
    split_ifs at hE ⊢ <;> omega

/-- Closed form for `regRunStart n` for `n ≥ 1` in terms of `augPf regAssoc (n - 1)`. -/
lemma regRunStart_eq_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    regRunStart n = 2 * (n - 1) + if augPf regAssoc (n - 1) = 1 then 1 else 0 := by
  rw [regRunStart_def, isUnfoldingSeq_regularUnfolding.infPfRunStart_eq hn, ← regAssoc_eq]

private lemma two_mul_regRunLen {n : ℕ} (hn : 1 ≤ n) :
    2 * (regRunLen n : ℤ) = 4 + augPf regAssoc n - augPf regAssoc (n - 1) := by
  rw [regRunLen_def, isUnfoldingSeq_regularUnfolding.two_mul_infPfRunLen hn, ← regAssoc_eq]

@[simp, grind =] lemma regRunLen_one : regRunLen 1 = 2 := by
  have h2 := two_mul_regRunLen (n := 1) le_rfl
  have hc : augPf regAssoc 1 = 1 := augPf_regAssoc_four_mul_add_one 0
  rw [hc, show (1 : ℕ) - 1 = 0 from rfl, augPf_zero] at h2
  omega

private lemma regRunLen_four_mul_add_two (k : ℕ) :
    regRunLen (4 * k + 2) = if k % 2 = 0 then 1 else 2 := by
  have h2 := two_mul_regRunLen (n := 4 * k + 2) (by omega)
  rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega, augPf_regAssoc_four_mul_add_one,
    augPf_regAssoc_four_mul_add_two] at h2
  split_ifs at h2 ⊢ <;> omega

private lemma regRunLen_four_mul_add_three (k : ℕ) :
    regRunLen (4 * k + 3) = if k % 2 = 0 then 2 else 1 := by
  have h2 := two_mul_regRunLen (n := 4 * k + 3) (by omega)
  rw [show 4 * k + 3 - 1 = 4 * k + 2 by omega, augPf_regAssoc_four_mul_add_three,
    augPf_regAssoc_four_mul_add_two] at h2
  split_ifs at h2 ⊢ <;> omega

private lemma regRunLen_eight_mul_add_four (k : ℕ) :
    regRunLen (8 * k + 4) = if k % 2 = 0 then 2 else 3 := by
  have h2 := two_mul_regRunLen (n := 8 * k + 4) (by omega)
  have hc : augPf regAssoc (8 * k + 4) = if k % 2 = 0 then -1 else 1 := by
    rw [show 8 * k + 4 = 4 * (2 * k + 1) by omega, augPf_regAssoc_four_mul,
      show 2 * (2 * k + 1) = 4 * k + 2 by omega, augPf_regAssoc_four_mul_add_two]
  rw [hc, show 8 * k + 4 - 1 = 4 * (2 * k) + 3 by omega, augPf_regAssoc_four_mul_add_three] at h2
  split_ifs at h2 ⊢ <;> omega

private lemma regRunLen_eight_mul_add_five (k : ℕ) :
    regRunLen (8 * k + 5) = if k % 2 = 0 then 3 else 2 := by
  have h2 := two_mul_regRunLen (n := 8 * k + 5) (by omega)
  have hc : augPf regAssoc (8 * k + 5) = 1 := by
    rw [show 8 * k + 5 = 4 * (2 * k + 1) + 1 by omega, augPf_regAssoc_four_mul_add_one]
  have hp : augPf regAssoc (8 * k + 5 - 1) = if k % 2 = 0 then -1 else 1 := by
    rw [show 8 * k + 5 - 1 = 4 * (2 * k + 1) by omega, augPf_regAssoc_four_mul,
      show 2 * (2 * k + 1) = 4 * k + 2 by omega, augPf_regAssoc_four_mul_add_two]
  rw [hc, hp] at h2
  split_ifs at h2 ⊢ <;> omega

private lemma regRunLen_eight_mul (k : ℕ) : regRunLen (8 * k) = regRunLen (4 * k) := by
  cases k with
  | zero => rfl
  | succ m =>
    have h8 := two_mul_regRunLen (n := 8 * (m + 1)) (by omega)
    have h4 := two_mul_regRunLen (n := 4 * (m + 1)) (by omega)
    have hcur : augPf regAssoc (8 * (m + 1)) = augPf regAssoc (4 * (m + 1)) := by
      rw [show 8 * (m + 1) = 4 * (2 * (m + 1)) by omega, augPf_regAssoc_four_mul,
        show 2 * (2 * (m + 1)) = 4 * (m + 1) by omega]
    rw [hcur, show 8 * (m + 1) - 1 = 4 * (2 * m + 1) + 3 by omega,
      augPf_regAssoc_four_mul_add_three] at h8
    rw [show 4 * (m + 1) - 1 = 4 * m + 3 by omega, augPf_regAssoc_four_mul_add_three] at h4
    omega

private lemma regRunLen_eight_mul_add_one (k : ℕ) :
    regRunLen (8 * k + 1) = regRunLen (4 * k + 1) := by
  have h8 := two_mul_regRunLen (n := 8 * k + 1) (by omega)
  have h4 := two_mul_regRunLen (n := 4 * k + 1) (by omega)
  have hc8 : augPf regAssoc (8 * k + 1) = 1 := by
    rw [show 8 * k + 1 = 4 * (2 * k) + 1 by omega, augPf_regAssoc_four_mul_add_one]
  have hp8 : augPf regAssoc (8 * k + 1 - 1) = augPf regAssoc (4 * k) := by
    rw [show 8 * k + 1 - 1 = 4 * (2 * k) by omega, augPf_regAssoc_four_mul,
      show 2 * (2 * k) = 4 * k by omega]
  rw [hc8, hp8] at h8
  rw [show 4 * k + 1 - 1 = 4 * k by omega, augPf_regAssoc_four_mul_add_one] at h4
  omega

/-- Concrete initial values of `regRunLen` (`1..16`), `regRunEnd` (`1..11`), and `regRunStart`
(`1..9`). -/
theorem regRun_prefix_examples :
    (List.range' 1 16).map regRunLen = [2, 1, 2, 2, 3, 2, 1, 2, 3, 1, 2, 3, 2, 2, 1, 2] ∧
    (List.range' 1 11).map regRunEnd = [2, 3, 5, 7, 10, 12, 13, 15, 18, 19, 21] ∧
    (List.range' 1 9).map regRunStart = [1, 3, 4, 6, 8, 11, 13, 14, 16] := by
  have hseq : seqPrefix regularUnfolding 6 = [1, 1, 1, 1, 1, 1] := rfl
  have hlen : (List.range' 1 16).map regRunLen =
      (List.range' 1 16).map (pfRunLenAt [1, 1, 1, 1, 1, 1]) := by
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range'] at hi
    rw [regRunLen_def,
      isUnfoldingSeq_regularUnfolding.infPfRunLen_eq_pfRunLenAt (m := 6) (by omega) (by omega),
      hseq]
  have hend : (List.range' 1 11).map regRunEnd =
      (List.range' 1 11).map (pfRunEndAt [1, 1, 1, 1, 1, 1]) := by
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range'] at hi
    rw [regRunEnd_def,
      isUnfoldingSeq_regularUnfolding.infPfRunEnd_eq_pfRunEndAt (m := 6) (by omega) (by omega),
      hseq]
  have hstart : (List.range' 1 9).map regRunStart =
      (List.range' 1 9).map (pfRunStartAt [1, 1, 1, 1, 1, 1]) := by
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range'] at hi
    rw [regRunStart_def,
      isUnfoldingSeq_regularUnfolding.infPfRunStart_eq_pfRunStartAt (m := 6) (by omega)
        (by omega), hseq]
  rw [hlen, hend, hstart]
  decide

/-- The `1`-indexed regular infinite paperfolding sequence `infPfWord regularUnfolding` agrees
with the canonical `0`-indexed `TauCeti.paperfolding` sequence (`true ↦ -1`, `false ↦ 1`). -/
theorem infPfWord_regularUnfolding_succ_eq_paperfolding (n : ℕ) :
    infPfWord regularUnfolding (n + 1) = if TauCeti.paperfolding n then (-1 : ℤ) else 1 := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · cases k with
      | zero =>
        have h1 : infPfWord regularUnfolding 1 = 1 := by
          simpa using infPfWord_two_pow regularUnfolding 0
        rw [mul_zero, zero_add, h1, TauCeti.paperfolding_zero]
        rfl
      | succ j =>
        have hodd :
            infPfWord regularUnfolding (2 * (j + 1) + 1) =
              if (j + 1) % 2 = 0 then (1 : ℤ) else -1 := by
          rw [infPfWord_two_mul_add_one_mod, regularUnfolding_apply]
        rw [hodd, TauCeti.paperfolding_two_mul]
        rcases Nat.mod_two_eq_zero_or_one (j + 1) with hk | hk <;> simp [hk]
    · have hshift : (fun i ↦ regularUnfolding (i + 1)) = regularUnfolding := rfl
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        infPfWord_two_mul regularUnfolding (by omega), hshift, ih k (by omega),
        TauCeti.paperfolding_two_mul_add_one]

/-- Boolean characterization of `TauCeti.paperfolding` in terms of `infPfWord regularUnfolding`. -/
theorem paperfolding_eq_decide_infPfWord (n : ℕ) :
    TauCeti.paperfolding n = decide (infPfWord regularUnfolding (n + 1) = -1) := by
  rw [infPfWord_regularUnfolding_succ_eq_paperfolding]
  cases TauCeti.paperfolding n <;> simp

/-- The regular paperfolding sequence `n ↦ infPfWord regularUnfolding (n + 1)` is `2`-automatic.
-/
theorem isAutomatic_infPfWord_regularUnfolding :
    TauCeti.IsAutomatic 2 (fun n ↦ infPfWord regularUnfolding (n + 1)) := by
  have hfun :
      (fun n ↦ infPfWord regularUnfolding (n + 1)) =
        fun n ↦ if TauCeti.paperfolding n then (-1 : ℤ) else 1 :=
    funext infPfWord_regularUnfolding_succ_eq_paperfolding
  rw [hfun]
  exact TauCeti.isAutomatic_paperfolding.map (fun b : Bool ↦ if b then (-1 : ℤ) else 1)

/-- The regular paperfolding sequence `n ↦ infPfWord regularUnfolding (n + 1)` is not eventually
periodic. -/
theorem not_eventually_periodic_infPfWord_regularUnfolding :
    ¬ ∃ N p : ℕ, 0 < p ∧
      ∀ n, N ≤ n → infPfWord regularUnfolding (n + p + 1) = infPfWord regularUnfolding (n + 1) := by
  rintro ⟨N, p, hp, hper⟩
  refine TauCeti.not_eventually_periodic_paperfolding ⟨N, p, hp, fun n hn ↦ ?_⟩
  rw [paperfolding_eq_decide_infPfWord, paperfolding_eq_decide_infPfWord, hper n hn]

end RegularSequences

section DigitHelpers

private lemma ofDigits_map_fin_ofNat (n : ℕ) :
    Nat.ofDigits 2 (((Nat.digits 2 n).map (Fin.ofNat 2)).map Fin.val) = n := by
  have hmap : ((Nat.digits 2 n).map (Fin.ofNat 2)).map Fin.val = Nat.digits 2 n := by
    rw [List.map_map]
    calc
      (Nat.digits 2 n).map (Fin.val ∘ Fin.ofNat 2) = (Nat.digits 2 n).map id := by
        refine List.map_congr_left fun d hd ↦ ?_
        simp only [Function.comp_apply, Fin.val_ofNat, id_eq]
        exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by omega) hd)
      _ = Nat.digits 2 n := List.map_id _
  rw [hmap, Nat.ofDigits_digits]

private lemma evalFrom_mem_accept_iff {σ : Type*} (M : DFA (Fin 2 × Fin 2) σ)
    (P : σ → ℕ → ℕ → Prop)
    (h0 : ∀ s, s ∈ M.accept ↔ P s 0 0)
    (hstep : ∀ s (a b : Fin 2) x y,
      P (M.step s (a, b)) x y ↔ P s (a.val + 2 * x) (b.val + 2 * y))
    (s : σ) (w : List (Fin 2 × Fin 2)) :
    M.evalFrom s w ∈ M.accept ↔
      P s (Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val))
        (Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val)) := by
  induction w generalizing s with
  | nil => simpa using h0 s
  | cons ab w ih =>
    rcases ab with ⟨a, b⟩
    simp only [DFA.evalFrom_cons, List.map_cons, Nat.ofDigits_cons]
    exact (ih (M.step s (a, b))).trans (hstep s a b _ _)

private lemma augPf_step_even (c : ℤ) (x : ℕ) :
    augPf regAssoc (2 * (2 * x)) = c ↔ augPf regAssoc (2 * x) = c := by
  rw [show 2 * (2 * x) = 4 * x by omega, augPf_regAssoc_four_mul]

private lemma augPf_step_odd_one (x : ℕ) :
    augPf regAssoc (2 * (1 + 2 * x)) = 1 ↔ x % 2 = 1 := by
  rw [show 2 * (1 + 2 * x) = 4 * x + 2 by omega, augPf_regAssoc_four_mul_add_two]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

private lemma augPf_step_odd_neg (x : ℕ) :
    augPf regAssoc (2 * (1 + 2 * x)) = -1 ↔ x % 2 = 0 := by
  rw [show 2 * (1 + 2 * x) = 4 * x + 2 by omega, augPf_regAssoc_four_mul_add_two]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

end DigitHelpers

section RunLengthDFAO

/-- The `12`-state LSD-first DFAO computing the regular paperfolding run-length sequence
`regRunLen` on base-`2` digit words. -/
def rlrDFAO : TauCeti.DFAO (Fin 2) (Fin 12) ℕ where
  step q a :=
    match q.val, a.val with
    | 0, 0 => 1 | 0, 1 => 2
    | 1, 0 => 3 | 1, 1 => 4
    | 2, 0 => 5 | 2, 1 => 6
    | 3, 0 => 3 | 3, 1 => 7
    | 4, 0 => 8 | 4, 1 => 9
    | 5, 0 => 5 | 5, 1 => 10
    | 6, 0 => 9 | 6, 1 => 8
    | 7, 0 => 9 | 7, 1 => 11
    | 8, 0 => 8 | 8, 1 => 8
    | 9, 0 => 9 | 9, 1 => 9
    | 10, 0 => 11 | 10, 1 => 9
    | 11, 0 => 11 | 11, 1 => 11
    | _, _ => 0
  start := 0
  output q :=
    match q.val with
    | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 2
    | 6 => 2 | 7 => 2 | 8 => 1 | 9 => 2 | 10 => 3 | 11 => 3
    | _ => 0

@[simp, grind =] lemma rlrDFAO_start : rlrDFAO.start = 0 := rfl

private def rlrSpec (q : Fin 12) (m : ℕ) : ℕ :=
  match q.val with
  | 0 => regRunLen m
  | 1 => regRunLen (2 * m)
  | 2 => regRunLen (2 * m + 1)
  | 3 => regRunLen (4 * m)
  | 4 => if m % 2 = 0 then 1 else 2
  | 5 => regRunLen (4 * m + 1)
  | 6 => if m % 2 = 0 then 2 else 1
  | 7 => if m % 2 = 0 then 2 else 3
  | 8 => 1
  | 9 => 2
  | 10 => if m % 2 = 0 then 3 else 2
  | 11 => 3
  | _ => 0

private lemma rlrSpec_zero (q : Fin 12) : rlrDFAO.output q = rlrSpec q 0 := by
  fin_cases q <;> simp [rlrDFAO, rlrSpec, regRunLen_zero, regRunLen_one]

private lemma rlrSpec_step (q : Fin 12) (a : Fin 2) (m : ℕ) :
    rlrSpec (rlrDFAO.step q a) m = rlrSpec q (a.val + 2 * m) := by
  fin_cases q <;> fin_cases a <;> simp [rlrDFAO, rlrSpec] <;>
    grind [regRunLen_four_mul_add_two, regRunLen_four_mul_add_three,
      regRunLen_eight_mul_add_four, regRunLen_eight_mul_add_five,
      regRunLen_eight_mul, regRunLen_eight_mul_add_one]

private lemma output_evalFrom_rlrDFAO (q : Fin 12) (w : List (Fin 2)) :
    rlrDFAO.output (rlrDFAO.evalFrom q w) = rlrSpec q (Nat.ofDigits 2 (w.map Fin.val)) := by
  induction w generalizing q with
  | nil =>
    simp only [TauCeti.DFAO.evalFrom_nil, List.map_nil, Nat.ofDigits_nil]
    exact rlrSpec_zero q
  | cons a w ih =>
    simp only [TauCeti.DFAO.evalFrom_cons, List.map_cons, Nat.ofDigits_cons]
    exact (ih (rlrDFAO.step q a)).trans (rlrSpec_step q a _)

/-- On every binary word `w` read least significant digit first, `rlrDFAO` outputs the run length
`regRunLen` of the natural number represented by `w`. -/
theorem output_eval_rlrDFAO (w : List (Fin 2)) :
    rlrDFAO.output (rlrDFAO.eval w) = regRunLen (Nat.ofDigits 2 (w.map Fin.val)) := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, rlrDFAO_start]
  exact output_evalFrom_rlrDFAO 0 w

/-- Specialization of `output_eval_rlrDFAO` to canonical base-`2` digit lists `Nat.digits 2 n`. -/
theorem output_eval_rlrDFAO_digits (n : ℕ) :
    regRunLen n = rlrDFAO.output (rlrDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) := by
  rw [output_eval_rlrDFAO, ofDigits_map_fin_ofNat]

/-- The regular paperfolding run-length sequence `regRunLen` is `2`-automatic. -/
theorem isAutomatic_regRunLen : TauCeti.IsAutomatic 2 regRunLen :=
  TauCeti.isAutomatic_iff.mpr ⟨Fin 12, inferInstance, rlrDFAO, output_eval_rlrDFAO_digits⟩

/-- A run of the regular paperfolding sequence has length `1` if and only if its `1`-based index
is congruent to `2` or `7` modulo `8`. -/
theorem regRunLen_eq_one_iff (n : ℕ) :
    regRunLen n = 1 ↔ n % 8 = 2 ∨ n % 8 = 7 := by
  set k := n / 4
  set r := n % 4
  have hn : n = 4 * k + r := by omega
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with hr | hr | hr | hr <;> rw [hn, hr]
  · rw [Nat.add_zero]
    have hne : regRunLen (4 * k) ≠ 1 := by
      cases k with
      | zero => simp [regRunLen_zero]
      | succ m =>
        have h2 := two_mul_regRunLen (n := 4 * (m + 1)) (by omega)
        have hmem := isUnfoldingSeq_regAssoc.augPf_mem (4 * (m + 1))
        rw [show 4 * (m + 1) - 1 = 4 * m + 3 by omega, augPf_regAssoc_four_mul_add_three] at h2
        omega
    omega
  · have hne : regRunLen (4 * k + 1) ≠ 1 := by
      have h2 := two_mul_regRunLen (n := 4 * k + 1) (by omega)
      have hmem := isUnfoldingSeq_regAssoc.augPf_mem (4 * k + 1 - 1)
      rw [augPf_regAssoc_four_mul_add_one] at h2
      omega
    omega
  · rw [regRunLen_four_mul_add_two]
    split_ifs <;> omega
  · rw [regRunLen_four_mul_add_three]
    split_ifs <;> omega

end RunLengthDFAO

section SynchronizedStartAndEndDFAs

/-- The synchronized LSD-first DFA recognizing pairs `(n, regRunStart n)` in base `2`, with `11`
live states `some 0, …, some 10` and a dead sink `none`. -/
def spRegDFA : DFA (Fin 2 × Fin 2) (Option (Fin 11)) where
  step s ab :=
    match s with
    | none => none
    | some q =>
      match q.val, ab.1.val, ab.2.val with
      | 0, 0, 0 => some 1 | 0, 1, 0 => some 2 | 0, 0, 1 => some 3 | 0, 1, 1 => some 4
      | 1, 0, 0 => some 5 | 1, 0, 1 => some 6
      | 2, 0, 0 => some 2 | 2, 1, 0 => some 7
      | 3, 1, 1 => some 8
      | 4, 0, 0 => some 4 | 4, 1, 0 => some 9
      | 5, 0, 0 => some 5
      | 6, 0, 1 => some 6 | 6, 1, 1 => some 8
      | 7, 0, 1 => some 8
      | 8, 0, 0 => some 8 | 8, 1, 0 => some 10
      | 9, 1, 1 => some 10
      | 10, 0, 1 => some 8 | 10, 1, 1 => some 10
      | _, _, _ => none
  start := some 0
  accept := {some 0, some 1, some 4, some 5, some 8}

@[simp, grind =] lemma spRegDFA_start : spRegDFA.start = some 0 := rfl

lemma spRegDFA_accept : spRegDFA.accept = {some 0, some 1, some 4, some 5, some 8} := rfl

private def spRegSpec (s : Option (Fin 11)) (x y : ℕ) : Prop :=
  match s with
  | none => False
  | some q =>
    match q.val with
    | 0 => y = regRunStart x
    | 1 => (x = 0 ∧ y = 0) ∨ (x % 2 = 0 ∧ y + 1 = 2 * x)
    | 2 => augPf regAssoc (2 * x) = -1 ∧ y = 2 * x
    | 3 => x % 2 = 1 ∧ y + 1 = 2 * x
    | 4 => augPf regAssoc (2 * x) = 1 ∧ y = 2 * x
    | 5 => x = 0 ∧ y = 0
    | 6 => y + 1 = 2 * x
    | 7 => x % 2 = 0 ∧ y = 2 * x + 1
    | 8 => y = 2 * x
    | 9 => x % 2 = 1 ∧ y = 2 * x + 1
    | 10 => y = 2 * x + 1
    | _ => False

private lemma spRegSpec_zero (s : Option (Fin 11)) :
    s ∈ spRegDFA.accept ↔ spRegSpec s 0 0 := by
  cases s with
  | none => simp [spRegDFA_accept, spRegSpec]
  | some q => fin_cases q <;> simp [spRegDFA_accept, spRegSpec, regRunStart_zero]

private lemma spRegSpec_step_zero (a b : Fin 2) (x y : ℕ) :
    spRegSpec (spRegDFA.step (some 0) (a, b)) x y ↔
      y * 2 + b.val = regRunStart (2 * x + a.val) := by
  fin_cases a <;> fin_cases b
  · change ((x = 0 ∧ y = 0) ∨ (x % 2 = 0 ∧ y + 1 = 2 * x)) ↔ y * 2 = regRunStart (2 * x)
    cases x with
    | zero => simp [regRunStart_zero]
    | succ k =>
      rw [regRunStart_eq_of_one_le (by omega),
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega, augPf_regAssoc_two_mul_add_one]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk] <;> omega
  · change (x % 2 = 1 ∧ y + 1 = 2 * x) ↔ y * 2 + 1 = regRunStart (2 * x)
    cases x with
    | zero => simp [regRunStart_zero]
    | succ k =>
      rw [regRunStart_eq_of_one_le (by omega),
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega, augPf_regAssoc_two_mul_add_one]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk] <;> omega
  · change (augPf regAssoc (2 * x) = -1 ∧ y = 2 * x) ↔ y * 2 = regRunStart (2 * x + 1)
    rw [regRunStart_eq_of_one_le (by omega), show 2 * x + 1 - 1 = 2 * x by omega]
    have hmem := isUnfoldingSeq_regAssoc.augPf_mem (2 * x)
    split_ifs <;> omega
  · change (augPf regAssoc (2 * x) = 1 ∧ y = 2 * x) ↔ y * 2 + 1 = regRunStart (2 * x + 1)
    rw [regRunStart_eq_of_one_le (by omega), show 2 * x + 1 - 1 = 2 * x by omega]
    have hmem := isUnfoldingSeq_regAssoc.augPf_mem (2 * x)
    split_ifs <;> omega

private lemma spRegSpec_step (s : Option (Fin 11)) (a b : Fin 2) (x y : ℕ) :
    spRegSpec (spRegDFA.step s (a, b)) x y ↔
      spRegSpec s (a.val + 2 * x) (b.val + 2 * y) := by
  cases s with
  | none => rfl
  | some q =>
    fin_cases q
    · simpa [spRegSpec, Nat.add_comm, Nat.mul_comm] using spRegSpec_step_zero a b x y
    all_goals
      fin_cases a <;> fin_cases b <;> dsimp only [spRegDFA, spRegSpec] <;>
        simp [augPf_step_even, augPf_step_odd_one, augPf_step_odd_neg] <;> grind

/-- A paired LSD-first binary word `w` is accepted by `spRegDFA` if and only if its second track
encodes `regRunStart` of its first track. -/
theorem mem_accepts_spRegDFA (w : List (Fin 2 × Fin 2)) :
    w ∈ spRegDFA.accepts ↔
      Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) =
        regRunStart (Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val)) := by
  rw [DFA.mem_accepts]
  exact evalFrom_mem_accept_iff spRegDFA spRegSpec spRegSpec_zero spRegSpec_step (some 0) w

/-- The regular paperfolding run-start sequence `regRunStart` is `2`-synchronized, witnessed by
`spRegDFA`. -/
theorem isSynchronizedSeq_regRunStart : Computability.IsSynchronizedSeq 2 regRunStart :=
  Computability.IsSynchronizedSeq.of_all_words (by decide) spRegDFA fun w ↦ by
    simpa only [List.map_map, Function.comp_def] using mem_accepts_spRegDFA w

/-- The synchronized LSD-first DFA recognizing pairs `(n, regRunEnd n)` in base `2`, with `9`
live states `some 0, …, some 8` and a dead sink `none`. -/
def epRegDFA : DFA (Fin 2 × Fin 2) (Option (Fin 9)) where
  step s ab :=
    match s with
    | none => none
    | some q =>
      match q.val, ab.1.val, ab.2.val with
      | 0, 0, 0 => some 1 | 0, 1, 0 => some 2 | 0, 0, 1 => some 3 | 0, 1, 1 => some 4
      | 1, 0, 0 => some 1 | 1, 1, 0 => some 5
      | 2, 0, 1 => some 6
      | 3, 0, 1 => some 3 | 3, 1, 1 => some 7
      | 4, 1, 0 => some 8
      | 5, 1, 1 => some 8
      | 6, 0, 0 => some 6 | 6, 1, 0 => some 8
      | 7, 0, 0 => some 6
      | 8, 0, 1 => some 6 | 8, 1, 1 => some 8
      | _, _, _ => none
  start := some 0
  accept := {some 0, some 1, some 6, some 7}

@[simp, grind =] lemma epRegDFA_start : epRegDFA.start = some 0 := rfl

lemma epRegDFA_accept : epRegDFA.accept = {some 0, some 1, some 6, some 7} := rfl

private def epRegSpec (s : Option (Fin 9)) (x y : ℕ) : Prop :=
  match s with
  | none => False
  | some q =>
    match q.val with
    | 0 => y = regRunEnd x
    | 1 => augPf regAssoc (2 * x) = 1 ∧ y = 2 * x
    | 2 => x % 2 = 0 ∧ y = 2 * x + 1
    | 3 => augPf regAssoc (2 * x) = -1 ∧ 2 * x = y + 1
    | 4 => x % 2 = 1 ∧ y = 2 * x
    | 5 => x % 2 = 1 ∧ y = 2 * x + 1
    | 6 => y = 2 * x
    | 7 => x % 2 = 0 ∧ y = 2 * x
    | 8 => y = 2 * x + 1
    | _ => False

private lemma epRegSpec_zero (s : Option (Fin 9)) :
    s ∈ epRegDFA.accept ↔ epRegSpec s 0 0 := by
  cases s with
  | none => simp [epRegDFA_accept, epRegSpec]
  | some q => fin_cases q <;> simp [epRegDFA_accept, epRegSpec, regRunEnd_zero]

private lemma epRegSpec_step_zero (a b : Fin 2) (x y : ℕ) :
    epRegSpec (epRegDFA.step (some 0) (a, b)) x y ↔
      y * 2 + b.val = regRunEnd (2 * x + a.val) := by
  fin_cases a <;> fin_cases b
  · change (augPf regAssoc (2 * x) = 1 ∧ y = 2 * x) ↔ y * 2 = regRunEnd (2 * x)
    rw [regRunEnd_eq]
    have hmem := isUnfoldingSeq_regAssoc.augPf_mem (2 * x)
    cases x with
    | zero => simp
    | succ k => split_ifs <;> omega
  · change (augPf regAssoc (2 * x) = -1 ∧ 2 * x = y + 1) ↔ y * 2 + 1 = regRunEnd (2 * x)
    rw [regRunEnd_eq]
    have hmem := isUnfoldingSeq_regAssoc.augPf_mem (2 * x)
    cases x with
    | zero => simp
    | succ k => split_ifs <;> omega
  · change (x % 2 = 0 ∧ y = 2 * x + 1) ↔ y * 2 = regRunEnd (2 * x + 1)
    rw [regRunEnd_eq, augPf_regAssoc_two_mul_add_one]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx] <;> omega
  · change (x % 2 = 1 ∧ y = 2 * x) ↔ y * 2 + 1 = regRunEnd (2 * x + 1)
    rw [regRunEnd_eq, augPf_regAssoc_two_mul_add_one]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx] <;> omega

private lemma epRegSpec_step (s : Option (Fin 9)) (a b : Fin 2) (x y : ℕ) :
    epRegSpec (epRegDFA.step s (a, b)) x y ↔
      epRegSpec s (a.val + 2 * x) (b.val + 2 * y) := by
  cases s with
  | none => rfl
  | some q =>
    fin_cases q
    · simpa [epRegSpec, Nat.add_comm, Nat.mul_comm] using epRegSpec_step_zero a b x y
    all_goals
      fin_cases a <;> fin_cases b <;> dsimp only [epRegDFA, epRegSpec] <;>
        simp [augPf_step_even, augPf_step_odd_one, augPf_step_odd_neg] <;> grind

/-- A paired LSD-first binary word `w` is accepted by `epRegDFA` if and only if its second track
encodes `regRunEnd` of its first track. -/
theorem mem_accepts_epRegDFA (w : List (Fin 2 × Fin 2)) :
    w ∈ epRegDFA.accepts ↔
      Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) =
        regRunEnd (Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val)) := by
  rw [DFA.mem_accepts]
  exact evalFrom_mem_accept_iff epRegDFA epRegSpec epRegSpec_zero epRegSpec_step (some 0) w

/-- The regular paperfolding run-end sequence `regRunEnd` is `2`-synchronized, witnessed by
`epRegDFA`. -/
theorem isSynchronizedSeq_regRunEnd : Computability.IsSynchronizedSeq 2 regRunEnd :=
  Computability.IsSynchronizedSeq.of_all_words (by decide) epRegDFA fun w ↦ by
    simpa only [List.map_map, Function.comp_def] using mem_accepts_epRegDFA w

/-- Whenever `n ≡ 1 (mod 4)`, the `n`-th run of the regular paperfolding sequence ends at `2 * n`.
-/
theorem regRunEnd_of_mod_four_eq_one (n : ℕ) (hn : n % 4 = 1) : regRunEnd n = 2 * n := by
  have haug : augPf regAssoc n = 1 := by
    rw [show n = 4 * (n / 4) + 1 by omega, augPf_regAssoc_four_mul_add_one]
  rw [regRunEnd_eq, haug]
  simp

/-- Walnut verification check (`eval test32a`): on paired words whose first track represents
`n ≡ 1 (mod 4)`, `epRegDFA` accepts if and only if the second track equals `2 * n`. -/
theorem walnut_test32a_check (w : List (Fin 2 × Fin 2))
    (hmod :
      Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) =
        4 * (Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) / 4) + 1) :
    w ∈ epRegDFA.accepts ↔
      Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) =
        2 * Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) := by
  rw [mem_accepts_epRegDFA, regRunEnd_of_mod_four_eq_one _ (by omega)]

end SynchronizedStartAndEndDFAs

section HendriksSumProperty

/-- The set `H = { regRunEnd n + 1 | n : ℕ }` of shifted run-ending positions of the regular
paperfolding sequence. -/
def regHSet : Set ℕ := {x | ∃ n : ℕ, x = regRunEnd n + 1}

/-- The set of positive integers outside `regHSet`. -/
def regCompSet : Set ℕ := {x | 1 ≤ x ∧ x ∉ regHSet}

lemma regHSet_def : regHSet = {x | ∃ n : ℕ, x = regRunEnd n + 1} := rfl

lemma regCompSet_def : regCompSet = {x | 1 ≤ x ∧ x ∉ regHSet} := rfl

@[simp, grind =] lemma mem_regHSet_iff {x : ℕ} :
    x ∈ regHSet ↔ ∃ n : ℕ, x = regRunEnd n + 1 := Iff.rfl

@[simp, grind =] lemma mem_regCompSet_iff {x : ℕ} :
    x ∈ regCompSet ↔ 1 ≤ x ∧ x ∉ regHSet := Iff.rfl

/-- Increasing `1`-indexed enumeration `t(n)` of `regCompSet` (with `regT 0 = 0`). -/
noncomputable def regT (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth (· ∈ regCompSet) (n - 1)

lemma regT_def (n : ℕ) :
    regT n = if n = 0 then 0 else Nat.nth (· ∈ regCompSet) (n - 1) := rfl

@[simp, grind =] lemma regT_zero : regT 0 = 0 := rfl

private def regTFormula (k : ℕ) : ℕ :=
  2 * (k + 1) + if infPfWord (assocSeq regularUnfolding) (k + 1) = 1 then 0 else 1

private lemma strictMono_regTFormula : StrictMono regTFormula := by
  intro a b hab
  dsimp only [regTFormula]
  split_ifs <;> omega

private lemma regRunEnd_add_one_of_pos {n : ℕ} (hn : 1 ≤ n) :
    regRunEnd n + 1 =
      if infPfWord (assocSeq regularUnfolding) n = 1 then 2 * n + 1 else 2 * n := by
  rw [regRunEnd_eq, augPf_of_one_le regAssoc hn, regAssoc_eq]
  split_ifs <;> omega

private lemma range_regTFormula_eq_regCompSet : Set.range regTFormula = regCompSet := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    rw [mem_regCompSet_iff]
    refine ⟨by dsimp only [regTFormula]; split_ifs <;> omega, ?_⟩
    rintro ⟨m, hm⟩
    cases m with
    | zero =>
      rw [regRunEnd_zero] at hm
      dsimp only [regTFormula] at hm
      split_ifs at hm <;> omega
    | succ j =>
      rw [regRunEnd_add_one_of_pos (by omega)] at hm
      dsimp only [regTFormula] at hm
      have hkj : k = j := by split_ifs at hm <;> omega
      subst hkj
      split_ifs at hm <;> omega
  · intro hx
    rw [mem_regCompSet_iff] at hx
    rcases hx with ⟨hx1, hxH⟩
    have hx_ne1 : x ≠ 1 := fun h1 ↦ hxH ⟨0, by simp [h1]⟩
    set n := x / 2
    have hn1 : 1 ≤ n := by omega
    have hneq : x ≠ regRunEnd n + 1 := fun h ↦ hxH ⟨n, h⟩
    rw [regRunEnd_add_one_of_pos hn1] at hneq
    refine ⟨n - 1, ?_⟩
    dsimp only [regTFormula]
    rw [show n - 1 + 1 = n by omega]
    split_ifs at hneq ⊢ <;> omega

private lemma regCompSet_infinite : regCompSet.Infinite := by
  rw [← range_regTFormula_eq_regCompSet]
  exact Set.infinite_range_of_injective strictMono_regTFormula.injective

/-- Explicit closed form for `regT n` (`n ≥ 1`):
`regT n = 2 * n + (if infPfWord (assocSeq regularUnfolding) n = 1 then 0 else 1)`. -/
theorem regT_eq {n : ℕ} (hn : 1 ≤ n) :
    regT n = 2 * n + if infPfWord (assocSeq regularUnfolding) n = 1 then 0 else 1 := by
  have hofPred : Set.ofPred (· ∈ regCompSet) = regCompSet := rfl
  have hdom : ∀ k : ℕ, ∀ hf : Set.Finite (Set.ofPred (· ∈ regCompSet)), k < hf.toFinset.card :=
    fun _ hf ↦ (regCompSet_infinite hf).elim
  have hmaps : Set.MapsTo regTFormula
      {k : ℕ | ∀ hf : Set.Finite (Set.ofPred (· ∈ regCompSet)), k < hf.toFinset.card}
      (Set.ofPred (· ∈ regCompSet)) := by
    intro k _
    rw [hofPred, ← range_regTFormula_eq_regCompSet]
    exact ⟨k, rfl⟩
  have hsurj : Set.SurjOn regTFormula
      {k : ℕ | ∀ hf : Set.Finite (Set.ofPred (· ∈ regCompSet)), k < hf.toFinset.card}
      (Set.ofPred (· ∈ regCompSet)) := by
    intro x hx
    rw [hofPred, ← range_regTFormula_eq_regCompSet] at hx
    rcases hx with ⟨k, rfl⟩
    exact ⟨k, hdom k, rfl⟩
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn regTFormula hsurj hmaps
    (strictMono_regTFormula.strictMonoOn _) (hdom (n - 1))
  rw [regT_def, ← heq]
  simp only [show n ≠ 0 by omega, ↓reduceIte]
  dsimp only [regTFormula]
  rw [show n - 1 + 1 = n by omega]

/-- `regT` is strictly increasing on `{n : ℕ | 1 ≤ n}`. -/
theorem strictMonoOn_regT : StrictMonoOn regT {n : ℕ | 1 ≤ n} := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  rw [regT_eq ha1, regT_eq hb1]
  split_ifs <;> omega

/-- The image of `{n : ℕ | 1 ≤ n}` under `regT` is precisely `regCompSet`. -/
theorem image_regT_eq_regCompSet : regT '' {n : ℕ | 1 ≤ n} = regCompSet := by
  rw [← range_regTFormula_eq_regCompSet]
  ext x
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hn1 : 1 ≤ n := hn
    refine ⟨n - 1, ?_⟩
    dsimp only [regTFormula]
    rw [regT_eq hn1, show n - 1 + 1 = n by omega]
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, Nat.le_add_left 1 k, by rw [regT_eq (Nat.le_add_left 1 k)]; rfl⟩

/-- The synchronized LSD-first DFA recognizing pairs `(n, regT n)` (`n ≥ 1`) in base `2`, with `7`
live states `some 0, …, some 6` and a dead sink `none`. -/
def ttDFA : DFA (Fin 2 × Fin 2) (Option (Fin 7)) where
  step s ab :=
    match s with
    | none => none
    | some q =>
      match q.val, ab.1.val, ab.2.val with
      | 0, 0, 0 => some 1 | 0, 0, 1 => some 2 | 0, 1, 0 => some 3 | 0, 1, 1 => some 4
      | 1, 0, 0 => some 1 | 1, 1, 0 => some 4
      | 2, 0, 0 => some 2 | 2, 1, 0 => some 3
      | 3, 0, 1 => some 5
      | 4, 1, 1 => some 6
      | 5, 0, 0 => some 5 | 5, 1, 0 => some 6
      | 6, 0, 1 => some 5 | 6, 1, 1 => some 6
      | _, _, _ => none
  start := some 0
  accept := {some 5}

@[simp, grind =] lemma ttDFA_start : ttDFA.start = some 0 := rfl

lemma ttDFA_accept : ttDFA.accept = {some 5} := rfl

private def ttSpec (s : Option (Fin 7)) (x y : ℕ) : Prop :=
  match s with
  | none => False
  | some q =>
    match q.val with
    | 0 => 1 ≤ x ∧ y = regT x
    | 1 => 1 ≤ x ∧ augPf regAssoc (2 * x) = 1 ∧ y = 2 * x
    | 2 => augPf regAssoc (2 * x) = -1 ∧ y = 2 * x
    | 3 => x % 2 = 0 ∧ y = 2 * x + 1
    | 4 => x % 2 = 1 ∧ y = 2 * x + 1
    | 5 => y = 2 * x
    | 6 => y = 2 * x + 1
    | _ => False

private lemma ttSpec_zero (s : Option (Fin 7)) :
    s ∈ ttDFA.accept ↔ ttSpec s 0 0 := by
  cases s with
  | none => simp [ttDFA_accept, ttSpec]
  | some q => fin_cases q <;> simp [ttDFA_accept, ttSpec]

private lemma ttSpec_step_zero (a b : Fin 2) (x y : ℕ) :
    ttSpec (ttDFA.step (some 0) (a, b)) x y ↔
      1 ≤ 2 * x + a.val ∧ y * 2 + b.val = regT (2 * x + a.val) := by
  fin_cases a <;> fin_cases b
  · change (1 ≤ x ∧ augPf regAssoc (2 * x) = 1 ∧ y = 2 * x) ↔ 1 ≤ 2 * x ∧ y * 2 = regT (2 * x)
    cases x with
    | zero => simp
    | succ k =>
      rw [regT_eq (by omega), ← regAssoc_eq, ← augPf_of_one_le regAssoc (by omega)]
      have hmem := isUnfoldingSeq_regAssoc.augPf_mem (2 * (k + 1))
      split_ifs <;> omega
  · change (augPf regAssoc (2 * x) = -1 ∧ y = 2 * x) ↔ 1 ≤ 2 * x ∧ y * 2 + 1 = regT (2 * x)
    cases x with
    | zero => simp
    | succ k =>
      rw [regT_eq (by omega), ← regAssoc_eq, ← augPf_of_one_le regAssoc (by omega)]
      have hmem := isUnfoldingSeq_regAssoc.augPf_mem (2 * (k + 1))
      split_ifs <;> omega
  · change (x % 2 = 0 ∧ y = 2 * x + 1) ↔ 1 ≤ 2 * x + 1 ∧ y * 2 = regT (2 * x + 1)
    rw [regT_eq (by omega), ← regAssoc_eq, ← augPf_of_one_le regAssoc (by omega),
      augPf_regAssoc_two_mul_add_one]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx] <;> omega
  · change (x % 2 = 1 ∧ y = 2 * x + 1) ↔ 1 ≤ 2 * x + 1 ∧ y * 2 + 1 = regT (2 * x + 1)
    rw [regT_eq (by omega), ← regAssoc_eq, ← augPf_of_one_le regAssoc (by omega),
      augPf_regAssoc_two_mul_add_one]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx] <;> omega

private lemma ttSpec_step (s : Option (Fin 7)) (a b : Fin 2) (x y : ℕ) :
    ttSpec (ttDFA.step s (a, b)) x y ↔
      ttSpec s (a.val + 2 * x) (b.val + 2 * y) := by
  cases s with
  | none => rfl
  | some q =>
    fin_cases q
    · simpa [ttSpec, Nat.add_comm, Nat.mul_comm] using ttSpec_step_zero a b x y
    all_goals
      fin_cases a <;> fin_cases b <;> dsimp only [ttDFA, ttSpec] <;>
        simp [augPf_step_even, augPf_step_odd_one, augPf_step_odd_neg] <;> grind

/-- A paired LSD-first binary word `w` is accepted by `ttDFA` if and only if its first track
encodes a positive integer `n ≥ 1` and its second track encodes `regT n`. -/
theorem mem_accepts_ttDFA (w : List (Fin 2 × Fin 2)) :
    w ∈ ttDFA.accepts ↔
      1 ≤ Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) ∧
        Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) =
          regT (Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val)) := by
  rw [DFA.mem_accepts]
  exact evalFrom_mem_accept_iff ttDFA ttSpec ttSpec_zero ttSpec_step (some 0) w

private def ttZeroDFA : DFA (Fin 2 × Fin 2) (Bool × Option (Fin 7)) where
  step qs ab := (qs.1 && decide (ab = (0, 0)), ttDFA.step qs.2 ab)
  start := (true, some 0)
  accept := {qs | qs.1 = true ∨ qs.2 ∈ ttDFA.accept}

private lemma ttZeroDFA_evalFrom (b : Bool) (s : Option (Fin 7)) (w : List (Fin 2 × Fin 2)) :
    ttZeroDFA.evalFrom (b, s) w =
      (b && w.all (fun ab ↦ decide (ab = (0, 0))), ttDFA.evalFrom s w) := by
  induction w generalizing b s with
  | nil => simp
  | cons ab w ih =>
    rw [DFA.evalFrom_cons]
    change ttZeroDFA.evalFrom (b && decide (ab = (0, 0)), ttDFA.step s ab) w = _
    rw [ih, DFA.evalFrom_cons]
    simp only [List.all_cons, Bool.and_assoc]

private lemma all_eq_zero_iff_ofDigits (w : List (Fin 2 × Fin 2)) :
    w.all (fun ab ↦ decide (ab = (0, 0))) = true ↔
      Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) = 0 ∧
        Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) = 0 := by
  induction w with
  | nil => simp
  | cons ab w ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.map_cons,
      Nat.ofDigits_cons, ih]
    fin_cases a <;> fin_cases b <;> simp

private lemma mem_accepts_ttZeroDFA (w : List (Fin 2 × Fin 2)) :
    w ∈ ttZeroDFA.accepts ↔
      Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) =
        regT (Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val)) := by
  rw [DFA.mem_accepts]
  change ttZeroDFA.evalFrom (true, some 0) w ∈ ttZeroDFA.accept ↔ _
  rw [ttZeroDFA_evalFrom, Bool.true_and]
  change (w.all (fun ab ↦ decide (ab = (0, 0))) = true ∨ w ∈ ttDFA.accepts) ↔ _
  rw [all_eq_zero_iff_ofDigits, mem_accepts_ttDFA]
  set x := Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val)
  set y := Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val)
  cases x with
  | zero => simp [regT_zero]
  | succ k => simp

/-- The complementary enumeration `regT` (`regT 0 = 0`) is `2`-synchronized. -/
theorem isSynchronizedSeq_regT : Computability.IsSynchronizedSeq 2 regT :=
  Computability.IsSynchronizedSeq.of_all_words (by decide) ttZeroDFA fun w ↦ by
    simpa only [List.map_map, Function.comp_def] using mem_accepts_ttZeroDFA w

/-- Totality of `ttDFA` on positive integers: every `n ≥ 1` has a paired word accepted by
`ttDFA`. -/
theorem ttDFA_total (n : ℕ) (hn : 1 ≤ n) :
    ∃ (x : ℕ) (w : List (Fin 2 × Fin 2)),
      w ∈ ttDFA.accepts ∧
        Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) = n ∧
        Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) = x := by
  let w := Computability.pairedDigits 2 n (regT n)
    (max (Nat.digits 2 n).length (Nat.digits 2 (regT n)).length)
  have hfst : Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) = n := by
    rw [List.map_map]
    exact Computability.ofDigits_fst_pairedDigits le_rfl le_rfl
  have hsnd : Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) = regT n := by
    rw [List.map_map]
    exact Computability.ofDigits_snd_pairedDigits le_rfl le_rfl
  exact ⟨regT n, w, (mem_accepts_ttDFA w).mpr ⟨by rw [hfst]; exact hn, by rw [hfst, hsnd]⟩,
    hfst, hsnd⟩

/-- Functionality of `ttDFA`: no natural number `n` is accepted with two distinct second
coordinates. -/
theorem ttDFA_functional {n x y : ℕ} {w₁ w₂ : List (Fin 2 × Fin 2)}
    (hw₁ : w₁ ∈ ttDFA.accepts)
    (hfst₁ : Nat.ofDigits 2 ((w₁.map Prod.fst).map Fin.val) = n)
    (hsnd₁ : Nat.ofDigits 2 ((w₁.map Prod.snd).map Fin.val) = x)
    (hw₂ : w₂ ∈ ttDFA.accepts)
    (hfst₂ : Nat.ofDigits 2 ((w₂.map Prod.fst).map Fin.val) = n)
    (hsnd₂ : Nat.ofDigits 2 ((w₂.map Prod.snd).map Fin.val) = y) :
    x = y := by
  rw [mem_accepts_ttDFA, hfst₁, hsnd₁] at hw₁
  rw [mem_accepts_ttDFA, hfst₂, hsnd₂] at hw₂
  exact hw₁.2.trans hw₂.2.symm

/-- Strict monotonicity of the relation recognized by `ttDFA` on consecutive positive indices. -/
theorem ttDFA_strictMono {n y z : ℕ} {w₁ w₂ : List (Fin 2 × Fin 2)} (hn : 1 ≤ n)
    (hw₁ : w₁ ∈ ttDFA.accepts)
    (hfst₁ : Nat.ofDigits 2 ((w₁.map Prod.fst).map Fin.val) = n)
    (hsnd₁ : Nat.ofDigits 2 ((w₁.map Prod.snd).map Fin.val) = y)
    (hw₂ : w₂ ∈ ttDFA.accepts)
    (hfst₂ : Nat.ofDigits 2 ((w₂.map Prod.fst).map Fin.val) = n + 1)
    (hsnd₂ : Nat.ofDigits 2 ((w₂.map Prod.snd).map Fin.val) = z) :
    y < z := by
  rw [mem_accepts_ttDFA, hfst₁, hsnd₁] at hw₁
  rw [mem_accepts_ttDFA, hfst₂, hsnd₂] at hw₂
  rw [hw₁.2, hw₂.2]
  exact strictMonoOn_regT hn (by omega : 1 ≤ n + 1) (Nat.lt_succ_self n)

/-- A positive integer `x ≥ 1` occurs as a second coordinate of `ttDFA` if and only if `x` is not
of the form `y + 1` for any pair `(m, y)` accepted by `epRegDFA`. -/
theorem ttDFA_range_iff_not_epRegDFA (x : ℕ) (hx : 1 ≤ x) :
    (∃ n : ℕ, 1 ≤ n ∧ ∃ w ∈ ttDFA.accepts,
      Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) = n ∧
      Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) = x) ↔
      ¬ ∃ m y : ℕ, (∃ w ∈ epRegDFA.accepts,
        Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) = m ∧
        Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) = y) ∧ x = y + 1 := by
  have hlhs : (∃ n : ℕ, 1 ≤ n ∧ ∃ w ∈ ttDFA.accepts,
      Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) = n ∧
      Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) = x) ↔ x ∈ regCompSet := by
    rw [← image_regT_eq_regCompSet]
    constructor
    · rintro ⟨n, hn, w, hw, hfst, hsnd⟩
      rw [mem_accepts_ttDFA, hfst, hsnd] at hw
      exact ⟨n, hn, hw.2.symm⟩
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨y, w, hw, hfst, hsnd⟩ := ttDFA_total n hn
      have hy : y = regT n := by
        rw [← hsnd, ← hfst]
        exact ((mem_accepts_ttDFA w).mp hw).2
      subst hy
      exact ⟨n, hn, w, hw, hfst, hsnd⟩
  have hrhs : (∃ m y : ℕ, (∃ w ∈ epRegDFA.accepts,
      Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) = m ∧
      Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) = y) ∧ x = y + 1) ↔ x ∈ regHSet := by
    rw [mem_regHSet_iff]
    constructor
    · rintro ⟨m, y, ⟨w, hw, hfst, hsnd⟩, rfl⟩
      rw [mem_accepts_epRegDFA, hfst, hsnd] at hw
      exact ⟨m, by rw [hw]⟩
    · rintro ⟨m, rfl⟩
      let w := Computability.pairedDigits 2 m (regRunEnd m)
        (max (Nat.digits 2 m).length (Nat.digits 2 (regRunEnd m)).length)
      have hfst : Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) = m := by
        rw [List.map_map]
        exact Computability.ofDigits_fst_pairedDigits le_rfl le_rfl
      have hsnd : Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) = regRunEnd m := by
        rw [List.map_map]
        exact Computability.ofDigits_snd_pairedDigits le_rfl le_rfl
      exact ⟨m, regRunEnd m,
        ⟨w, (mem_accepts_epRegDFA w).mpr (by rw [hfst, hsnd]), hfst, hsnd⟩, rfl⟩
  rw [hlhs, hrhs, mem_regCompSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

private lemma regRunLen_regRunEnd_add_one_of_pos {i : ℕ} (hi : 1 ≤ i) :
    regRunLen (regRunEnd i + 1) = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hE := regRunEnd_eq (k + 1)
  have hmem := isUnfoldingSeq_regAssoc.augPf_mem (k + 1)
  have h2i : augPf regAssoc (2 * (k + 1)) = (-1 : ℤ) ^ (k + 1) * augPf regAssoc (k + 1) := by
    rw [augPf_of_one_le regAssoc (by omega), augPf_of_one_le regAssoc (by omega),
      infPfWord_regAssoc_two_mul (by omega)]
  rcases hmem with hpos | hneg
  · rw [hpos] at hE h2i
    simp only [↓reduceIte] at hE
    rw [hE]
    have h2 := two_mul_regRunLen (n := 2 * (k + 1) + 1) (by omega)
    have hodd : augPf regAssoc (2 * (k + 1) + 1) = (-1 : ℤ) ^ (k + 1) := by
      rw [augPf_two_mul_add_one, regAssoc_zero, mul_one]
    rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, hodd, h2i, mul_one] at h2
    omega
  · rw [hneg] at hE h2i
    simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] at hE
    rw [hE, show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega]
    have h2 := two_mul_regRunLen (n := 2 * (k + 1)) (by omega)
    have hodd : augPf regAssoc (2 * (k + 1) - 1) = (-1 : ℤ) ^ k := by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, augPf_two_mul_add_one, regAssoc_zero,
        mul_one]
    have hpow : (-1 : ℤ) ^ (k + 1) * (-1) = (-1 : ℤ) ^ k := by
      rw [pow_succ, mul_assoc]; ring
    rw [hodd, h2i, hpow] at h2
    omega

/-- Every shifted run-ending position `regRunEnd i + 1` (`i : ℕ`) indexes a run of length `2` in
the regular paperfolding sequence. -/
theorem regRunLen_regRunEnd_add_one (i : ℕ) : regRunLen (regRunEnd i + 1) = 2 := by
  cases i with
  | zero => simp [regRunEnd_zero, regRunLen_one]
  | succ k => exact regRunLen_regRunEnd_add_one_of_pos (Nat.le_add_left 1 k)

/-- For every `i ≥ 1`, the `regT (2 * i)`-th run of the regular paperfolding sequence has length
`3`. -/
theorem regRunLen_regT_two_mul (i : ℕ) (hi : 1 ≤ i) : regRunLen (regT (2 * i)) = 3 := by
  rw [regT_eq (by omega), ← regAssoc_eq, ← augPf_of_one_le regAssoc (by omega)]
  have hmem := isUnfoldingSeq_regAssoc.augPf_mem (2 * i)
  rcases hmem with hpos | hneg
  · rw [hpos]
    simp only [↓reduceIte, Nat.add_zero]
    rw [show 2 * (2 * i) = 4 * i by omega]
    have h2 := two_mul_regRunLen (n := 4 * i) (by omega)
    rw [augPf_regAssoc_four_mul, hpos, show 4 * i - 1 = 4 * (i - 1) + 3 by omega,
      augPf_regAssoc_four_mul_add_three] at h2
    omega
  · rw [hneg]
    simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    rw [show 2 * (2 * i) + 1 = 4 * i + 1 by omega]
    have h2 := two_mul_regRunLen (n := 4 * i + 1) (by omega)
    rw [augPf_regAssoc_four_mul_add_one, show 4 * i + 1 - 1 = 4 * i by omega,
      augPf_regAssoc_four_mul, hneg] at h2
    omega

/-- For every `i ≥ 1`, the `regT (2 * i - 1)`-th run of the regular paperfolding sequence has
length `1`. -/
theorem regRunLen_regT_two_mul_sub_one (i : ℕ) (hi : 1 ≤ i) :
    regRunLen (regT (2 * i - 1)) = 1 := by
  rw [regRunLen_eq_one_iff, regT_eq (by omega), ← regAssoc_eq,
    ← augPf_of_one_le regAssoc (by omega),
    show 2 * i - 1 = 2 * (i - 1) + 1 by omega, augPf_regAssoc_two_mul_add_one]
  rcases Nat.mod_two_eq_zero_or_one (i - 1) with h | h <;> simp [h] <;> omega

/-- Hendriks's sum property for the regular paperfolding sequence: shifted run-ending positions
index runs of length `2`, while even and odd indices of the complementary enumeration `regT`
index runs of length `3` and `1` respectively. -/
theorem hendriks_sum_property :
    (∀ i : ℕ, regRunLen (regRunEnd i + 1) = 2) ∧
    (∀ i : ℕ, 1 ≤ i → regRunLen (regT (2 * i)) = 3) ∧
    (∀ i : ℕ, 1 ≤ i → regRunLen (regT (2 * i - 1)) = 1) :=
  ⟨regRunLen_regRunEnd_add_one, regRunLen_regT_two_mul, regRunLen_regT_two_mul_sub_one⟩

/-- Walnut verification check (`eval parta`): whenever `epRegDFA` accepts `(i, x)` with `i ≥ 1`
and `wx` is any LSD-first binary word representing `x + 1`, `rlrDFAO` outputs `2` on `wx`. -/
theorem walnut_parta_check {i x : ℕ} {w : List (Fin 2 × Fin 2)} {wx : List (Fin 2)}
    (hi : 1 ≤ i) (hw : w ∈ epRegDFA.accepts)
    (hfst : Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) = i)
    (hsnd : Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) = x)
    (hwx : Nat.ofDigits 2 (wx.map Fin.val) = x + 1) :
    rlrDFAO.output (rlrDFAO.eval wx) = 2 := by
  rw [mem_accepts_epRegDFA, hfst, hsnd] at hw
  rw [output_eval_rlrDFAO, hwx, hw, regRunLen_regRunEnd_add_one_of_pos hi]

/-- Walnut verification check (`eval partb`): whenever `ttDFA` accepts `(2 * i, x)` with `i ≥ 1`
and `wx` is any LSD-first binary word representing `x`, `rlrDFAO` outputs `3` on `wx`. -/
theorem walnut_partb_check {i x : ℕ} {w : List (Fin 2 × Fin 2)} {wx : List (Fin 2)}
    (hi : 1 ≤ i) (hw : w ∈ ttDFA.accepts)
    (hfst : Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) = 2 * i)
    (hsnd : Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) = x)
    (hwx : Nat.ofDigits 2 (wx.map Fin.val) = x) :
    rlrDFAO.output (rlrDFAO.eval wx) = 3 := by
  rw [mem_accepts_ttDFA, hfst, hsnd] at hw
  rw [output_eval_rlrDFAO, hwx, hw.2, regRunLen_regT_two_mul i hi]

/-- Walnut verification check (`eval partc`): whenever `ttDFA` accepts `(2 * i - 1, x)` with
`i ≥ 1` and `wx` is any LSD-first binary word representing `x`, `rlrDFAO` outputs `1` on `wx`. -/
theorem walnut_partc_check {i x : ℕ} {w : List (Fin 2 × Fin 2)} {wx : List (Fin 2)}
    (hi : 1 ≤ i) (hw : w ∈ ttDFA.accepts)
    (hfst : Nat.ofDigits 2 ((w.map Prod.fst).map Fin.val) = 2 * i - 1)
    (hsnd : Nat.ofDigits 2 ((w.map Prod.snd).map Fin.val) = x)
    (hwx : Nat.ofDigits 2 (wx.map Fin.val) = x) :
    rlrDFAO.output (rlrDFAO.eval wx) = 1 := by
  rw [mem_accepts_ttDFA, hfst, hsnd] at hw
  rw [output_eval_rlrDFAO, hwx, hw.2, regRunLen_regT_two_mul_sub_one i hi]

end HendriksSumProperty

end Papers.arxiv_2412_17930
