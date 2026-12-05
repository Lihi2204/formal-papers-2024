module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02727.ZeckendorfDigits
import all Papers.arxiv_2405_02727.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Verification and Minimality of the Concrete Golden-Ratio Automata

This module constructs and verifies a reusable exact `ℚ(√5)` interval-invariant verifier and a
Myhill–Nerode minimality verifier for Zeckendorf partial DFAOs, and applies them to prove
universal correctness and minimality of all three concrete golden-ratio automata from Aaron
Barnoff, Curtis Bright, and Jeffrey Shallit, *"Using finite automata to compute the base-`b`
representation of the golden ratio and other quadratic irrationals"* (`arXiv:2405.02727v1`),
under standard Lean axioms:

1. **Exact `ℚ(√5)` interval-invariant engine**: `irrational_goldenRatio`, `zeckIntervalCheck`,
   and `zeckIntervalCheck_sound` certify that a Zeckendorf `PartialDFAO (Fin 2) (Fin N) (Fin b)`
   computes `phiDigitDiff b (zeckWordEval w)` on every valid Zeckendorf word `w` and hence
   `phiBaseBDigit b n` on `zeckWord (b ^ n)` for all `n : ℕ`.
2. **Myhill–Nerode minimality engine**: `bitsOfNat`, `DistTree`, `DistTree.eval`, `minimalCheck`,
   and `minimalCheck_sound` certify reachability (via ranked parent witnesses), liveness, and
   pairwise state distinguishability (`PartialDFAO.IsMinimal`) via adaptive distinguishing trees.
3. **Concrete golden-ratio automata**:
   * 8-state base-2 automaton `fd2PartialDFAO` / `fd2DFAO` (universal correctness & minimality);
   * 13-state base-3 automaton `fd3PartialDFAO` / `fd3DFAO` (universal correctness & minimality);
   * 97-state base-10 automaton: literal table `fd10Table6LiteralDFAO` with counterexample at
     `q = 68199` and unreachability of `(25, 1) ↦ 0` on valid Zeckendorf words, together with the
     repaired 97-state `fd10PartialDFAO` / `fd10DFAO` (universal correctness & minimality).

## Main declarations

* `Papers.arxiv_2405_02727.irrational_goldenRatio`,
  `Papers.arxiv_2405_02727.zeckIntervalCheck`,
  `Papers.arxiv_2405_02727.zeckIntervalCheck_sound`,
  `Papers.arxiv_2405_02727.DistTree`, `Papers.arxiv_2405_02727.minimalCheck`,
  `Papers.arxiv_2405_02727.minimalCheck_sound`
* `Papers.arxiv_2405_02727.fd2PartialDFAO`, `Papers.arxiv_2405_02727.fd2DFAO`,
  `Papers.arxiv_2405_02727.fd2PartialDFAO_computes_phiDigitDiff`,
  `Papers.arxiv_2405_02727.fd2DFAO_computes_phiDigitDiff`,
  `Papers.arxiv_2405_02727.fd2DFAO_computes_phiBaseBDigit`,
  `Papers.arxiv_2405_02727.fd2PartialDFAO_isMinimal`,
  `Papers.arxiv_2405_02727.fd2PartialDFAO_card_le`
* `Papers.arxiv_2405_02727.fd3PartialDFAO`, `Papers.arxiv_2405_02727.fd3DFAO`,
  `Papers.arxiv_2405_02727.fd3PartialDFAO_computes_phiDigitDiff`,
  `Papers.arxiv_2405_02727.fd3DFAO_computes_phiDigitDiff`,
  `Papers.arxiv_2405_02727.fd3DFAO_computes_phiBaseBDigit`,
  `Papers.arxiv_2405_02727.fd3PartialDFAO_isMinimal`,
  `Papers.arxiv_2405_02727.fd3PartialDFAO_card_le`
* `Papers.arxiv_2405_02727.fd10Table6LiteralTable`,
  `Papers.arxiv_2405_02727.fd10Table6LiteralDFAO`,
  `Papers.arxiv_2405_02727.fd10Table6Literal_erratum_68199`,
  `Papers.arxiv_2405_02727.fd10Table6Literal_state25_one_unreachable`,
  `Papers.arxiv_2405_02727.fd10Table`, `Papers.arxiv_2405_02727.fd10PartialDFAO`,
  `Papers.arxiv_2405_02727.fd10DFAO`,
  `Papers.arxiv_2405_02727.fd10PartialDFAO_computes_phiDigitDiff`,
  `Papers.arxiv_2405_02727.fd10DFAO_computes_phiDigitDiff`,
  `Papers.arxiv_2405_02727.fd10DFAO_computes_phiBaseBDigit`,
  `Papers.arxiv_2405_02727.fd10PartialDFAO_isMinimal`,
  `Papers.arxiv_2405_02727.fd10PartialDFAO_card_le`

## Source correspondence

* Section 3, Figure 2 (8-state base-2 automaton `FD2` and trace on `2^4 = 16`):
  `fd2Step`, `fd2Output`, `fd2PartialDFAO`, `fd2DFAO`, `fd2DFAO_trace_16`, `fd2DFAO_eval_powers`,
  `fd2PartialDFAO_computes_phiDigitDiff`, `fd2DFAO_computes_phiDigitDiff`,
  `fd2DFAO_computes_phiBaseBDigit`, `fd2PartialDFAO_isMinimal`, `fd2PartialDFAO_card_le`
* Section 3, Figure 3 (13-state base-3 automaton `FD3` and trace on `3^3 = 27`):
  `fd3Step`, `fd3Output`, `fd3PartialDFAO`, `fd3DFAO`, `fd3DFAO_trace_27`, `fd3DFAO_eval_powers`,
  `fd3PartialDFAO_computes_phiDigitDiff`, `fd3DFAO_computes_phiDigitDiff`,
  `fd3DFAO_computes_phiBaseBDigit`, `fd3PartialDFAO_isMinimal`, `fd3PartialDFAO_card_le`
* Appendix, Table 6 (`arxiv2.tex`, lines 1290–1351, 97-state base-10 automaton `FD10`):
  `fd10Table6LiteralTable`, `fd10Table6LiteralDFAO`, `fd10Table6Literal_erratum_68199`,
  `fd10Table6Literal_state25_one_unreachable`, `fd10Table`, `fd10PartialDFAO`, `fd10DFAO`,
  `zeckWord_100`, `zeckWord_1000`, `zeckWord_10000`, `fd10DFAO_eval_powers`,
  `fd10PartialDFAO_computes_phiDigitDiff`, `fd10DFAO_computes_phiDigitDiff`,
  `fd10DFAO_computes_phiBaseBDigit`, `fd10PartialDFAO_isMinimal`, `fd10PartialDFAO_card_le`

## Formalization Notes

* Appendix Table 6 (`arxiv2.tex`, lines 1321 and 1344, `arXiv:2405.02727v1`):
  row 48 prints `δ(48, 1) = 25` instead of `45`, causing `fd10Table6LiteralDFAO` to output `3`
  instead of `phiDigitDiff 10 68199 = 2` on `zeckWord 68199` (`fd10Table6Literal_erratum_68199`);
  row 25 prints `δ(25, 1) = 0` instead of `---`, which is unreachable on valid Zeckendorf words
  (`fd10Table6Literal_state25_one_unreachable`). The repaired table `fd10Table` sets row 48 to
  `(24, 45, 2)` and row 25 to `(40, 97, 4)`, yielding a universally sound minimal 97-state DFAO.
-/

public section

namespace Papers.arxiv_2405_02727

/-! ### Part 1: Irrationality of `φ` and Exact `ℚ(√5)` Interval-Invariant Engine -/

/-- The golden ratio `φ = (1 + √5) / 2` is irrational. -/
theorem irrational_goldenRatio : Irrational Real.goldenRatio := by
  intro ⟨q, hq⟩
  have h5 : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
  apply h5
  refine ⟨2 * q - 1, ?_⟩
  have hφ : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  push_cast; linarith

private theorem irrational_natCast_mul_goldenRatio {m : ℕ} (hm : m ≠ 0) :
    Irrational ((m : ℝ) * Real.goldenRatio) := by
  intro ⟨q, hq⟩
  apply irrational_goldenRatio
  refine ⟨q / (m : ℚ), ?_⟩
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  push_cast; rw [div_eq_iff hmR]; linarith

private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private theorem eq_replicate_zero_of_zeckWordEval_eq_zero :
    ∀ {w : List (Fin 2)}, zeckWordEval w = 0 → w = List.replicate w.length 0
  | [], _ => rfl
  | a :: t, hw => by
    rw [zeckWordEval_cons] at hw
    have hfib : 0 < Nat.fib (t.length + 2) := Nat.fib_pos.mpr (by omega)
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · simp only [Fin.val_zero, zero_mul, zero_add] at hw
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons 0) (eq_replicate_zero_of_zeckWordEval_eq_zero hw)
    · simp only [Fin.val_one, one_mul] at hw; omega

private theorem not_isValidZeckWord_append_one_of_getLast?_eq_one {w : List (Fin 2)}
    (hlast : w.getLast? = some 1) : ¬ IsValidZeckWord (w ++ [1]) := by
  intro hv
  have hne : w ≠ [] := by intro h; subst h; simp at hlast
  have hsplit : w.dropLast ++ [1] = w := by
    have h1 : w.getLast hne = 1 := by
      have h2 := List.getLast?_eq_some_getLast hne
      rw [hlast] at h2; exact Option.some.inj h2.symm
    simpa [h1] using List.dropLast_append_getLast hne
  have hsuf : ([1, 1] : List (Fin 2)) <:+ w ++ [1] := by
    refine ⟨w.dropLast, ?_⟩
    calc
      w.dropLast ++ [1, 1] = (w.dropLast ++ [1]) ++ [1] := by simp
      _ = w ++ [1] := by rw [hsplit]
  exact (by decide : ¬ IsValidZeckWord ([1, 1] : List (Fin 2))) (hv.suffix hsuf)

private theorem goldenConj_mul_quadVal5_sub (a b : ℤ) (den : ℕ) (hden : (den : ℝ) ≠ 0)
    (bit : Fin 2) :
    Real.goldenConj * (((a : ℝ) + (b : ℝ) * Real.sqrt 5) / (den : ℝ)) -
      (bit.val : ℝ) * Real.goldenConj ^ 2 =
    ((((a - 5 * b - (bit.val : ℤ) * 3 * (den : ℤ) : ℤ) : ℝ) +
      ((b - a + (bit.val : ℤ) * (den : ℤ) : ℤ) : ℝ) * Real.sqrt 5)) /
      (2 * (den : ℝ)) := by
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hψ : Real.goldenConj = (1 - Real.sqrt 5) / 2 := rfl
  have hψ2 : Real.goldenConj ^ 2 = (3 - Real.sqrt 5) / 2 := by
    rw [Real.goldenConj_sq, hψ]; ring
  have hprod : (1 - Real.sqrt 5) * ((a : ℝ) + (b : ℝ) * Real.sqrt 5) =
      (a : ℝ) - 5 * (b : ℝ) + ((b : ℝ) - (a : ℝ)) * Real.sqrt 5 := by
    calc
      (1 - Real.sqrt 5) * ((a : ℝ) + (b : ℝ) * Real.sqrt 5) =
          (a : ℝ) - (b : ℝ) * (Real.sqrt 5 * Real.sqrt 5) +
            ((b : ℝ) - (a : ℝ)) * Real.sqrt 5 := by ring
      _ = (a : ℝ) - 5 * (b : ℝ) + ((b : ℝ) - (a : ℝ)) * Real.sqrt 5 := by rw [hsq5]; ring
  rw [hψ2, hψ]; push_cast; field_simp [hden]; linarith [hprod]

private theorem quadLeZ_five_div {a₁ b₁ a₂ b₂ : ℤ} {den : ℝ} (hden : 0 < den)
    (h : quadLeZ 5 a₁ b₁ a₂ b₂ = true) :
    ((a₁ : ℝ) + (b₁ : ℝ) * Real.sqrt 5) / den ≤ ((a₂ : ℝ) + (b₂ : ℝ) * Real.sqrt 5) / den := by
  have hle := quadLeZ_sound h
  norm_num at hle
  exact div_le_div_of_nonneg_right hle hden.le

private theorem zeckStep_interval_bounds {den : ℕ} (hden : 0 < den) (bit : Fin 2)
    {la lb ua ub la' lb' ua' ub' : ℤ} {x : ℝ}
    (hL : ((la : ℝ) + (lb : ℝ) * Real.sqrt 5) / (den : ℝ) ≤ x)
    (hU : x ≤ ((ua : ℝ) + (ub : ℝ) * Real.sqrt 5) / (den : ℝ))
    (hlo : quadLeZ 5 (2 * la') (2 * lb') (ua - 5 * ub - (bit.val : ℤ) * 3 * (den : ℤ))
      (ub - ua + (bit.val : ℤ) * (den : ℤ)) = true)
    (hhi : quadLeZ 5 (la - 5 * lb - (bit.val : ℤ) * 3 * (den : ℤ))
      (lb - la + (bit.val : ℤ) * (den : ℤ)) (2 * ua') (2 * ub') = true) :
    ((la' : ℝ) + (lb' : ℝ) * Real.sqrt 5) / (den : ℝ) ≤
      Real.goldenConj * x - (bit.val : ℝ) * Real.goldenConj ^ 2 ∧
    Real.goldenConj * x - (bit.val : ℝ) * Real.goldenConj ^ 2 ≤
      ((ua' : ℝ) + (ub' : ℝ) * Real.sqrt 5) / (den : ℝ) := by
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have h2den_pos : (0 : ℝ) < 2 * (den : ℝ) := by positivity
  have hψ_neg : Real.goldenConj < 0 := Real.goldenConj_neg
  have h1 := quadLeZ_five_div h2den_pos hlo
  have h2 := quadLeZ_five_div h2den_pos hhi
  have heqU := goldenConj_mul_quadVal5_sub ua ub den hden_pos.ne' bit
  have heqL := goldenConj_mul_quadVal5_sub la lb den hden_pos.ne' bit
  have hL' : ((la' : ℝ) + (lb' : ℝ) * Real.sqrt 5) / (den : ℝ) =
      (((2 * la' : ℤ) : ℝ) + ((2 * lb' : ℤ) : ℝ) * Real.sqrt 5) / (2 * (den : ℝ)) := by
    push_cast; field_simp [hden_pos.ne']
  have hU' : ((ua' : ℝ) + (ub' : ℝ) * Real.sqrt 5) / (den : ℝ) =
      (((2 * ua' : ℤ) : ℝ) + ((2 * ub' : ℤ) : ℝ) * Real.sqrt 5) / (2 * (den : ℝ)) := by
    push_cast; field_simp [hden_pos.ne']
  have hmulU := mul_le_mul_of_nonpos_left hU hψ_neg.le
  have hmulL := mul_le_mul_of_nonpos_left hL hψ_neg.le
  exact ⟨by linarith, by linarith⟩

/-- Looks up interval entry `(la, lb, ua, ub, br)` for state `q : Fin N` in `ivs`. -/
@[expose] def zeckIvAt {N : ℕ} (ivs : Array (ℤ × ℤ × ℤ × ℤ × Bool)) (q : Fin N) :
    ℤ × ℤ × ℤ × ℤ × Bool :=
  ivs.getD q.val (0, 0, 0, 0, false)

/-- Checks bit-`0` transition totality, follow-up bit-`1` definedness, and interval containment
for state `q`. -/
@[expose] def zeckStep0Ok {N b : ℕ} (M : PartialDFAO (Fin 2) (Fin N) (Fin b))
    (ivs : Array (ℤ × ℤ × ℤ × ℤ × Bool)) (q : Fin N) : Bool :=
  let (la, lb, ua, ub, _) := zeckIvAt ivs q
  match M.step q 0 with
  | none => false
  | some q' =>
    let (la', lb', ua', ub', _) := zeckIvAt ivs q'
    (M.step q' 1).isSome &&
    quadLeZ 5 (2 * la') (2 * lb') (ua - 5 * ub) (ub - ua) &&
    quadLeZ 5 (la - 5 * lb) (lb - la) (2 * ua') (2 * ub')

/-- Checks bit-`1` transition interval containment for state `q` when defined. -/
@[expose] def zeckStep1Ok {N b : ℕ} (M : PartialDFAO (Fin 2) (Fin N) (Fin b))
    (den : ℕ) (ivs : Array (ℤ × ℤ × ℤ × ℤ × Bool)) (q : Fin N) : Bool :=
  let (la, lb, ua, ub, _) := zeckIvAt ivs q
  match M.step q 1 with
  | none => true
  | some q' =>
    let (la', lb', ua', ub', _) := zeckIvAt ivs q'
    quadLeZ 5 (2 * la') (2 * lb') (ua - 5 * ub - 3 * (den : ℤ)) (ub - ua + (den : ℤ)) &&
    quadLeZ 5 (la - 5 * lb - 3 * (den : ℤ)) (lb - la + (den : ℤ)) (2 * ua') (2 * ub')

/-- Checks output definedness and digit-interval containment for state `q`. -/
@[expose] def zeckOutOk {N b : ℕ} (M : PartialDFAO (Fin 2) (Fin N) (Fin b))
    (den : ℕ) (ivs : Array (ℤ × ℤ × ℤ × ℤ × Bool)) (q : Fin N) : Bool :=
  let (la, lb, ua, ub, br) := zeckIvAt ivs q
  match M.output q with
  | none => false
  | some d =>
    let shift : ℤ := if br then (b : ℤ) else 0
    quadLeZ 5 (((d.val : ℤ) - shift) * (den : ℤ)) 0 ((b : ℤ) * la) ((b : ℤ) * lb) &&
    quadLeZ 5 ((b : ℤ) * ua) ((b : ℤ) * ub) ((((d.val + 1 : ℕ) : ℤ) - shift) * (den : ℤ)) 0

/-- Decidable `ℚ(√5)` interval-invariant verifier for a Zeckendorf partial DFAO
`M : PartialDFAO (Fin 2) (Fin N) (Fin b)`. Each entry `(la, lb, ua, ub, br)` of `ivs` specifies
the interval `[(la + lb √5) / den, (ua + ub √5) / den]` for `-zeckBinetError w` and the branch
flag `br` (`false` for `[d/b, (d+1)/b]`, `true` for `[d/b - 1, (d+1)/b - 1]`). -/
@[expose] def zeckIntervalCheck {N b : ℕ} (M : PartialDFAO (Fin 2) (Fin N) (Fin b))
    (den : ℕ) (ivs : Array (ℤ × ℤ × ℤ × ℤ × Bool)) : Bool :=
  let (la0, lb0, ua0, ub0, _) := zeckIvAt ivs M.start
  decide (1 ≤ b) &&
  decide (0 < den) &&
  (M.step M.start 0 == some M.start) &&
  (Option.map Fin.val (M.output M.start) == some 0) &&
  (M.step M.start 1).isSome &&
  quadLeZ 5 la0 lb0 0 0 &&
  quadLeZ 5 0 0 ua0 ub0 &&
  (List.finRange N).all fun q ↦
    zeckStep0Ok M ivs q && zeckStep1Ok M den ivs q && zeckOutOk M den ivs q

/-- **Soundness of `zeckIntervalCheck`**: if `zeckIntervalCheck M den ivs = true`, then `M`
computes `phiDigitDiff b (zeckWordEval w)` on every valid Zeckendorf word `w`, and consequently
computes `phiBaseBDigit b n` on `zeckWord (b ^ n)` for every `n : ℕ`. -/
theorem zeckIntervalCheck_sound {N b : ℕ} (M : PartialDFAO (Fin 2) (Fin N) (Fin b))
    (den : ℕ) (ivs : Array (ℤ × ℤ × ℤ × ℤ × Bool))
    (hchk : zeckIntervalCheck M den ivs = true) :
    (∀ w : List (Fin 2), IsValidZeckWord w →
      Option.map Fin.val (M.compute w) = some (phiDigitDiff b (zeckWordEval w))) ∧
    (∀ n : ℕ, Option.map Fin.val (M.compute (zeckWord (b ^ n))) = some (phiBaseBDigit b n)) := by
  unfold zeckIntervalCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hb, hden⟩, hloop⟩, hout0⟩, hstart1⟩, hla0⟩, hua0⟩, hall⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  let L (q : Fin N) : ℝ :=
    (((zeckIvAt ivs q).1 : ℝ) + ((zeckIvAt ivs q).2.1 : ℝ) * Real.sqrt 5) / (den : ℝ)
  let U (q : Fin N) : ℝ :=
    (((zeckIvAt ivs q).2.2.1 : ℝ) + ((zeckIvAt ivs q).2.2.2.1 : ℝ) * Real.sqrt 5) / (den : ℝ)
  have hinv : ∀ w : List (Fin 2), IsValidZeckWord w →
      ∃ q : Fin N, M.eval w = some q ∧
        (w.getLast? ≠ some 1 → (M.step q 1).isSome = true) ∧
        L q ≤ -zeckBinetError w ∧ -zeckBinetError w ≤ U q := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨M.start, rfl, fun _ ↦ hstart1,
        by simpa [L] using quadLeZ_five_div hden_pos hla0,
        by simpa [U] using quadLeZ_five_div hden_pos hua0⟩
    | append_singleton w a ih =>
      intro hw
      rcases ih (hw.prefix ⟨[a], rfl⟩) with ⟨q, hq_eval, hq_one, hL, hU⟩
      rcases hall q (List.mem_finRange q) with ⟨⟨hok0, hok1⟩, _⟩
      have hstep_err : -zeckBinetError (w ++ [a]) =
          Real.goldenConj * (-zeckBinetError w) - (a.val : ℝ) * Real.goldenConj ^ 2 := by
        rw [zeckBinetError_append_singleton]; ring
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · unfold zeckStep0Ok at hok0
        cases hst : M.step q 0 with
        | none => rw [hst] at hok0; simp at hok0
        | some q' =>
          rw [hst] at hok0; simp only [Bool.and_eq_true] at hok0
          rcases hok0 with ⟨⟨hq'1, hlo0⟩, hhi0⟩
          have hbd := zeckStep_interval_bounds hden 0 hL hU
            (by simpa using hlo0) (by simpa using hhi0)
          rw [← hstep_err] at hbd
          exact ⟨q', by rw [PartialDFAO.eval_append_singleton, hq_eval]; exact hst,
            fun _ ↦ hq'1, hbd.1, hbd.2⟩
      · have hsome1 := hq_one (fun hl ↦ not_isValidZeckWord_append_one_of_getLast?_eq_one hl hw)
        unfold zeckStep1Ok at hok1
        cases hst : M.step q 1 with
        | none => simp [hst] at hsome1
        | some q' =>
          rw [hst] at hok1; simp only [Bool.and_eq_true] at hok1
          rcases hok1 with ⟨hlo1, hhi1⟩
          have hbd := zeckStep_interval_bounds hden 1 hL hU
            (by simpa using hlo1) (by simpa using hhi1)
          rw [← hstep_err] at hbd
          exact ⟨q', by rw [PartialDFAO.eval_append_singleton, hq_eval]; exact hst,
            fun hne ↦ (hne (by simp)).elim, hbd.1, hbd.2⟩
  have hmain : ∀ w : List (Fin 2), IsValidZeckWord w →
      Option.map Fin.val (M.compute w) = some (phiDigitDiff b (zeckWordEval w)) := by
    intro w hw
    by_cases h0 : zeckWordEval w = 0
    · have hcomp : M.compute w = M.output M.start := by
        rw [eq_replicate_zero_of_zeckWordEval_eq_zero h0,
          show List.replicate w.length (0 : Fin 2) =
            List.replicate w.length (0 : Fin 2) ++ [] by simp,
          M.compute_replicate_zero_append hloop, PartialDFAO.compute_nil]
      rw [hcomp, hout0, h0, phiDigitDiff_def]; simp
    · rcases hinv w hw with ⟨q, hq_eval, _, hL, hU⟩
      have hq_out := (hall q (List.mem_finRange q)).2
      unfold zeckOutOk at hq_out
      cases hout : M.output q with
      | none => rw [hout] at hq_out; simp at hq_out
      | some d =>
        rw [hout] at hq_out; simp only [Bool.and_eq_true] at hq_out
        rcases hq_out with ⟨hlo_d, hhi_d⟩
        rw [show Option.map Fin.val (M.compute w) = some d.val by
          simp [PartialDFAO.compute_def, hq_eval, hout]]
        have hx_sub : (zeckWordEval w : ℝ) * Real.goldenRatio -
            ((zeckWordShiftEval w : ℤ) : ℝ) = -zeckBinetError w := by
          rw [zeckBinetError_def]; push_cast; ring
        have hloR := quadLeZ_sound hlo_d; have hhiR := quadLeZ_sound hhi_d
        norm_num at hloR hhiR
        have hcase :
            ((d.val : ℝ) / (b : ℝ) ≤ -zeckBinetError w ∧
              -zeckBinetError w ≤ ((d.val + 1 : ℕ) : ℝ) / (b : ℝ)) ∨
            ((d.val : ℝ) / (b : ℝ) - 1 ≤ -zeckBinetError w ∧
              -zeckBinetError w ≤ ((d.val + 1 : ℕ) : ℝ) / (b : ℝ) - 1) := by
          cases hbr : (zeckIvAt ivs q).2.2.2.2
          · left
            simp only [hbr, Bool.false_eq_true, ↓reduceIte, sub_zero] at hloR hhiR
            have h1 : (d.val : ℝ) / (b : ℝ) ≤ L q := by
              dsimp only [L]; rw [div_le_div_iff₀ hb_pos hden_pos]; linarith
            have h2 : U q ≤ ((d.val + 1 : ℕ) : ℝ) / (b : ℝ) := by
              dsimp only [U]; rw [div_le_div_iff₀ hden_pos hb_pos]; push_cast at hhiR ⊢; linarith
            exact ⟨h1.trans hL, hU.trans h2⟩
          · right
            simp only [hbr, ↓reduceIte] at hloR hhiR
            have h1 : (d.val : ℝ) / (b : ℝ) - 1 ≤ L q := by
              dsimp only [L]
              rw [show (d.val : ℝ) / (b : ℝ) - 1 = ((d.val : ℝ) - (b : ℝ)) / (b : ℝ) by
                field_simp [hb_pos.ne'], div_le_div_iff₀ hb_pos hden_pos]
              linarith
            have h2 : U q ≤ ((d.val + 1 : ℕ) : ℝ) / (b : ℝ) - 1 := by
              dsimp only [U]
              rw [show ((d.val + 1 : ℕ) : ℝ) / (b : ℝ) - 1 =
                (((d.val + 1 : ℕ) : ℝ) - (b : ℝ)) / (b : ℝ) by field_simp [hb_pos.ne'],
                div_le_div_iff₀ hden_pos hb_pos]
              push_cast at hhiR ⊢; linarith
            exact ⟨h1.trans hL, hU.trans h2⟩
        rw [← hx_sub] at hcase
        have hfl := natFloor_mul_sub_mul_floor_eq_of_irrational
          (irrational_natCast_mul_goldenRatio h0)
          (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le) hb d.isLt hcase
        have hdiff : phiDigitDiff b (zeckWordEval w) = d.val := by
          rw [phiDigitDiff_def,
            show ((b * zeckWordEval w : ℕ) : ℝ) * Real.goldenRatio =
              (b : ℝ) * ((zeckWordEval w : ℝ) * Real.goldenRatio) by push_cast; ring]
          exact hfl
        rw [hdiff]
  refine ⟨hmain, fun n ↦ ?_⟩
  have h := hmain (zeckWord (b ^ n)) (isValidZeckWord_zeckWord (b ^ n))
  rwa [zeckWordEval_zeckWord, phiDigitDiff_pow] at h

/-! ### Part 2: Myhill–Nerode Minimality Engine (Ranked Reachability + Distinguishing Trees) -/

/-- Decodes a sentinel-coded natural number (`1` = `[]`, `2 * k + a` = `a :: ...`) using `fuel`
steps of structural recursion into a binary word `List (Fin 2)`. -/
@[expose] def bitsOfNat : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | fuel + 1, n =>
    if n ≤ 1 then [] else (if n % 2 = 0 then 0 else 1) :: bitsOfNat fuel (n / 2)

/-- Adaptive decision tree certifying pairwise Myhill–Nerode distinguishability of states in
`Fin N` via sentinel-encoded query words (`bitsOfNat`). -/
inductive DistTree (N : ℕ) where
  /-- Terminal leaf identifying state `q : Fin N`. -/
  | leaf (q : Fin N)
  /-- Query node branching on the output of `M` after reading `bitsOfNat 20 wordCode`. -/
  | node (wordCode : ℕ) (branches : List (ℕ × DistTree N))

/-- Evaluates a `DistTree` on state `q` of `M` with recursion fuel `fuel`, branching on the
output key of `bitsOfNat 20 c` at each internal node. -/
@[expose] def DistTree.eval {N b : ℕ} (M : PartialDFAO (Fin 2) (Fin N) (Fin b)) :
    ℕ → DistTree N → Fin N → Option (Fin N)
  | 0, _, _ => none
  | _ + 1, .leaf r, _ => some r
  | fuel + 1, .node c sub, q =>
    let key := ((M.evalFrom (some q) (bitsOfNat 20 c)).bind M.output).elim 0 (fun d ↦ d.val + 1)
    match sub.find? (fun p ↦ p.1 == key) with
    | none => none
    | some (_, t') => DistTree.eval M fuel t' q

private theorem distTree_eval_eq_of_indist {N b : ℕ} (M : PartialDFAO (Fin 2) (Fin N) (Fin b))
    {q₁ q₂ : Fin N}
    (hind : ∀ u : List (Fin 2),
      (M.evalFrom (some q₁) u).bind M.output = (M.evalFrom (some q₂) u).bind M.output) :
    ∀ (fuel : ℕ) (t : DistTree N), t.eval M fuel q₁ = t.eval M fuel q₂
  | 0, _ => rfl
  | _ + 1, .leaf _ => rfl
  | fuel + 1, .node c sub => by
    simp only [DistTree.eval]
    rw [hind (bitsOfNat 20 c)]
    cases sub.find? (fun p ↦ p.1 ==
        ((M.evalFrom (some q₂) (bitsOfNat 20 c)).bind M.output).elim 0 (fun d ↦ d.val + 1)) with
    | none => rfl
    | some p => exact distTree_eval_eq_of_indist M hind fuel p.2

/-- Checks that state `q` is either `M.start` or reached in one step from a strictly lower-ranked
parent recorded in `reach`. -/
@[expose] def reachEntryOk {N b : ℕ} (M : PartialDFAO (Fin 2) (Fin N) (Fin b))
    (reach : Array (ℕ × ℕ × Fin 2)) (q : Fin N) : Bool :=
  (q == M.start) ||
  let entry := reach.getD q.val (0, 0, 0)
  if hp : entry.2.1 < N then
    decide ((reach.getD entry.2.1 (0, 0, 0)).1 < entry.1) &&
      (M.step ⟨entry.2.1, hp⟩ entry.2.2 == some q)
  else false

/-- Decidable Myhill–Nerode minimality verifier checking ranked parent reachability (`reach`),
state liveness (defined output at every state), and adaptive distinguishability (`tree`). -/
@[expose] def minimalCheck {N b : ℕ} (M : PartialDFAO (Fin 2) (Fin N) (Fin b))
    (reach : Array (ℕ × ℕ × Fin 2)) (tree : DistTree N) : Bool :=
  (List.finRange N).all (reachEntryOk M reach) &&
  (List.finRange N).all (fun q ↦ (M.output q).isSome) &&
  (List.finRange N).all (fun q ↦ tree.eval M 10 q == some q)

/-- **Soundness of `minimalCheck`**: if `minimalCheck M reach tree = true`, then `M.IsMinimal`
holds. -/
theorem minimalCheck_sound {N b : ℕ} (M : PartialDFAO (Fin 2) (Fin N) (Fin b))
    (reach : Array (ℕ × ℕ × Fin 2)) (tree : DistTree N)
    (hchk : minimalCheck M reach tree = true) : M.IsMinimal := by
  unfold minimalCheck at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hreach, hout⟩, htree⟩
  have hreach_all : ∀ k : ℕ, ∀ q : Fin N, (reach.getD q.val (0, 0, 0)).1 = k →
      ∃ w : List (Fin 2), M.eval w = some q := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro q hkq
      by_cases hq0 : q = M.start
      · exact ⟨[], by rw [hq0]; rfl⟩
      · have hok := hreach q (List.mem_finRange q)
        unfold reachEntryOk at hok
        simp only [Bool.or_eq_true, beq_iff_eq, hq0, false_or] at hok
        split_ifs at hok with hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        rcases hok with ⟨hrk, hst⟩
        have hrk' : (reach.getD (reach.getD q.val (0, 0, 0)).2.1 (0, 0, 0)).1 < k := by
          rw [← hkq]; exact hrk
        rcases ih _ hrk' ⟨(reach.getD q.val (0, 0, 0)).2.1, hp⟩ rfl with ⟨w, hw⟩
        exact ⟨w ++ [(reach.getD q.val (0, 0, 0)).2.2], by
          rw [PartialDFAO.eval_append_singleton, hw, Option.bind_some, hst]⟩
  refine ⟨fun q ↦ hreach_all _ q rfl,
    fun q ↦ ⟨[], by simpa using Option.isSome_iff_ne_none.mp (hout q (List.mem_finRange q))⟩,
    fun q₁ q₂ hne ↦ ?_⟩
  by_contra h; push Not at h
  have heq := distTree_eval_eq_of_indist M h 10 tree
  rw [htree q₁ (List.mem_finRange q₁), htree q₂ (List.mem_finRange q₂)] at heq
  exact hne (Option.some.inj heq)

private theorem totalDFAO_eval_eq_partial {N b : ℕ} (M : PartialDFAO (Fin 2) (Fin N) (Fin b))
    (out : Fin N → Fin b) (d0 : Fin b) (D : TauCeti.DFAO (Fin 2) (Option (Fin N)) (Fin b))
    (hstep : D.step = fun s a ↦ s.bind (fun q ↦ M.step q a))
    (hstart : D.start = some M.start) (hout : D.output = fun s ↦ (s.map out).getD d0)
    (hMout : M.output = fun q ↦ some (out q)) (w : List (Fin 2)) (k : ℕ)
    (hk : Option.map Fin.val (M.compute w) = some k) : (D.output (D.eval w)).val = k := by
  have hev : D.eval w = M.eval w := by rw [dfao_eval_eq_foldl, hstep, hstart]; rfl
  rw [hev, hout]
  cases hme : M.eval w with
  | none => simp [PartialDFAO.compute_def, hme] at hk
  | some q =>
    simp only [PartialDFAO.compute_def, hme, Option.bind_some, hMout, Option.map_some,
      Option.some.injEq] at hk
    simpa using hk

private theorem zeckWord_of_can {n : ℕ} {w : List (Fin 2)}
    (h : IsCanonicalZeckWord w ∧ zeckWordEval w = n := by decide) : zeckWord n = w := by
  rw [← h.2, ← eq_zeckWord_of_isCanonicalZeckWord h.1]

/-! ### Part 3: 8-State Base-2 Golden-Ratio Automaton (`FD2`) -/

/-- Partial transition function of the 8-state base-2 golden-ratio automaton `FD2`. -/
@[expose] def fd2Step : Fin 8 → Fin 2 → Option (Fin 8)
  | 0, 0 => some 0 | 0, 1 => some 1 | 1, 0 => some 2 | 1, 1 => none
  | 2, 0 => some 3 | 2, 1 => some 4 | 3, 0 => some 5 | 3, 1 => some 6
  | 4, 0 => some 2 | 4, 1 => none | 5, 0 => some 7 | 5, 1 => some 1
  | 6, 0 => some 5 | 6, 1 => none | 7, 0 => some 5 | 7, 1 => some 1
/-- State output function of the 8-state base-2 golden-ratio automaton `FD2`. -/
@[expose] def fd2Output : Fin 8 → Fin 2 := ![0, 1, 0, 1, 0, 0, 1, 1]
/-- The 8-state base-2 golden-ratio partial DFAO `FD2`. -/
@[expose] def fd2PartialDFAO : PartialDFAO (Fin 2) (Fin 8) (Fin 2) where
  step := fd2Step; start := 0; output q := some (fd2Output q)
/-- The 8-state base-2 golden-ratio DFAO `FD2` (with dead state `none`). -/
@[expose] def fd2DFAO : TauCeti.DFAO (Fin 2) (Option (Fin 8)) (Fin 2) where
  step s a := s.bind (fun q ↦ fd2Step q a); start := some 0; output s := (s.map fd2Output).getD 0
private def fd2Intervals : Array (ℤ × ℤ × ℤ × ℤ × Bool) :=
  #[(0, 0, 0, 0, false), (-2, 0, 1, -1, true), (3, -1, 2, 0, false), (1, -1, 4, -2, true),
    (-1, -1, -2, 0, true), (0, 0, 3, -1, false), (1, -1, 0, 0, true), (4, -2, 0, 0, true)]
private def fd2Reach : Array (ℕ × ℕ × Fin 2) :=
  #[(0, 0, 0), (1, 0, 1), (2, 1, 0), (3, 2, 0), (3, 2, 1), (4, 3, 0), (4, 3, 1), (5, 5, 0)]
private def fd2DistTree : DistTree 8 :=
  .node 3 [(0, .node 1 [(1, .leaf 4), (2, .node 6 [(1, .leaf 1), (2, .leaf 6)])]), (1, .leaf 2),
    (2, .node 1 [(1, .node 2 [(1, .leaf 0), (2, .leaf 5)]),
      (2, .node 13 [(1, .leaf 7), (2, .leaf 3)])])]
private theorem fd2_interval_check : zeckIntervalCheck fd2PartialDFAO 4 fd2Intervals = true := by
  decide
/-- Trace of `fd2DFAO` on `zeckWord (2 ^ 4) = 100100`, visiting states `1, 2, 3, 6, 5, 7` from
state `0` and outputting `1`. -/
theorem fd2DFAO_trace_16 :
    List.scanl fd2DFAO.step fd2DFAO.start ([1, 0, 0, 1, 0, 0] : List (Fin 2)) =
      [some 0, some 1, some 2, some 3, some 6, some 5, some 7] ∧
    fd2DFAO.output (fd2DFAO.eval ([1, 0, 0, 1, 0, 0] : List (Fin 2))) = 1 := by
  simp only [List.scanl_cons, List.scanl_nil, dfao_eval_eq_foldl]; decide
/-- Evaluation of `fd2DFAO` on `zeckWord (2 ^ i)` for `i = 0, ..., 5`, yielding
`[1, 0, 0, 1, 1, 1]`. -/
theorem fd2DFAO_eval_powers :
    [0, 1, 2, 3, 4, 5].map (fun i ↦ fd2DFAO.output (fd2DFAO.eval (zeckWord (2 ^ i)))) =
      [1, 0, 0, 1, 1, 1] := by
  simp only [List.map, zeckWord_two_pow_zero, zeckWord_two_pow_one, zeckWord_two_pow_two,
    zeckWord_two_pow_three, zeckWord_two_pow_four, zeckWord_two_pow_five, dfao_eval_eq_foldl]
  decide
/-- Universal correctness of `fd2PartialDFAO` on all valid Zeckendorf words `w`. -/
theorem fd2PartialDFAO_computes_phiDigitDiff :
    ∀ w : List (Fin 2), IsValidZeckWord w →
      Option.map Fin.val (fd2PartialDFAO.compute w) = some (phiDigitDiff 2 (zeckWordEval w)) :=
  (zeckIntervalCheck_sound fd2PartialDFAO 4 fd2Intervals fd2_interval_check).1
/-- Universal correctness of `fd2DFAO` on all valid Zeckendorf words `w`. -/
theorem fd2DFAO_computes_phiDigitDiff (w : List (Fin 2)) (hw : IsValidZeckWord w) :
    (fd2DFAO.output (fd2DFAO.eval w)).val = phiDigitDiff 2 (zeckWordEval w) :=
  totalDFAO_eval_eq_partial fd2PartialDFAO fd2Output 0 fd2DFAO rfl rfl rfl rfl w _
    (fd2PartialDFAO_computes_phiDigitDiff w hw)
/-- Universal correctness of `fd2DFAO`: for every `n : ℕ`, feeding `zeckWord (2 ^ n)` outputs the
`n`-th binary fractional digit `phiBaseBDigit 2 n` of `φ`. -/
theorem fd2DFAO_computes_phiBaseBDigit (n : ℕ) :
    (fd2DFAO.output (fd2DFAO.eval (zeckWord (2 ^ n)))).val = phiBaseBDigit 2 n :=
  totalDFAO_eval_eq_partial fd2PartialDFAO fd2Output 0 fd2DFAO rfl rfl rfl rfl (zeckWord (2 ^ n))
    _ ((zeckIntervalCheck_sound fd2PartialDFAO 4 fd2Intervals fd2_interval_check).2 n)
/-- Myhill–Nerode minimality of the 8-state base-2 golden-ratio partial DFAO `fd2PartialDFAO`. -/
theorem fd2PartialDFAO_isMinimal : fd2PartialDFAO.IsMinimal :=
  minimalCheck_sound fd2PartialDFAO fd2Reach fd2DistTree (by decide)
/-- Every partial DFAO computing the exact same partial function as `fd2PartialDFAO` has at least
`8` states. -/
theorem fd2PartialDFAO_card_le {τ : Type*} [Fintype τ]
    (N : PartialDFAO (Fin 2) τ (Fin 2)) (heq : ∀ w, N.compute w = fd2PartialDFAO.compute w) :
    8 ≤ Fintype.card τ :=
  fd2PartialDFAO.card_le_of_isMinimal fd2PartialDFAO_isMinimal N heq

/-! ### Part 4: 13-State Base-3 Golden-Ratio Automaton (`FD3`) -/

/-- Partial transition function of the 13-state base-3 golden-ratio automaton `FD3`. -/
@[expose] def fd3Step : Fin 13 → Fin 2 → Option (Fin 13)
  | 0, 0 => some 0 | 0, 1 => some 1 | 1, 0 => some 2 | 1, 1 => none
  | 2, 0 => some 3 | 2, 1 => some 4 | 3, 0 => some 5 | 3, 1 => some 6
  | 4, 0 => some 7 | 4, 1 => none | 5, 0 => some 8 | 5, 1 => some 4
  | 6, 0 => some 2 | 6, 1 => none | 7, 0 => some 3 | 7, 1 => some 9
  | 8, 0 => some 10 | 8, 1 => some 1 | 9, 0 => some 11 | 9, 1 => none
  | 10, 0 => some 8 | 10, 1 => some 1 | 11, 0 => some 12 | 11, 1 => some 9
  | 12, 0 => some 2 | 12, 1 => some 6

/-- State output function of the 13-state base-3 golden-ratio automaton `FD3`. -/
@[expose] def fd3Output : Fin 13 → Fin 3 := ![0, 1, 0, 2, 1, 0, 2, 0, 2, 1, 0, 1, 2]

/-- The 13-state base-3 golden-ratio partial DFAO `FD3`. -/
@[expose] def fd3PartialDFAO : PartialDFAO (Fin 2) (Fin 13) (Fin 3) where
  step := fd3Step
  start := 0
  output q := some (fd3Output q)

/-- The 13-state base-3 golden-ratio DFAO `FD3` (with dead state `none`). -/
@[expose] def fd3DFAO : TauCeti.DFAO (Fin 2) (Option (Fin 13)) (Fin 3) where
  step s a := s.bind (fun q ↦ fd3Step q a)
  start := some 0
  output s := (s.map fd3Output).getD 0

private def fd3Intervals : Array (ℤ × ℤ × ℤ × ℤ × Bool) :=
  #[(0, 0, 0, 0, false), (2, -2, -2, 0, true), (3, -1, 6, -2, false), (1, -1, 4, -2, true),
    (-1, -1, 2, -2, true), (7, -3, 3, -1, false), (-2, 0, 1, -1, true), (6, -2, 2, 0, false),
    (4, -2, 0, 0, true), (-4, 0, -1, -1, true), (0, 0, 7, -3, false), (2, 0, 5, -1, false),
    (5, -3, 1, -1, true)]

private def fd3Reach : Array (ℕ × ℕ × Fin 2) :=
  #[(0, 0, 0), (1, 0, 1), (2, 1, 0), (3, 2, 0), (3, 2, 1), (4, 3, 0), (4, 3, 1), (4, 4, 0),
    (5, 5, 0), (5, 7, 1), (6, 8, 0), (6, 9, 0), (7, 11, 0)]

private def fd3DistTree : DistTree 13 :=
  .node 1 [(1, .node 6 [(2, .node 2 [(1, .leaf 0), (3, .node 21 [(1, .leaf 10), (2, .leaf 5)])]),
    (3, .node 5 [(1, .leaf 2), (2, .leaf 7)])]), (2, .node 2 [(1, .node 10 [(1, .leaf 1),
    (2, .leaf 4)]), (2, .leaf 9), (3, .leaf 11)]), (3, .node 3 [(0, .leaf 6), (2, .leaf 8),
    (3, .node 12 [(2, .leaf 3), (3, .leaf 12)])])]

private theorem fd3_interval_check : zeckIntervalCheck fd3PartialDFAO 6 fd3Intervals = true := by
  decide

/-- Trace of `fd3DFAO` on `zeckWord (3 ^ 3) = 1001001`, visiting states `1, 2, 3, 6, 2, 3, 6`
from state `0` and outputting `2`. -/
theorem fd3DFAO_trace_27 :
    List.scanl fd3DFAO.step fd3DFAO.start ([1, 0, 0, 1, 0, 0, 1] : List (Fin 2)) =
      [some 0, some 1, some 2, some 3, some 6, some 2, some 3, some 6] ∧
    fd3DFAO.output (fd3DFAO.eval ([1, 0, 0, 1, 0, 0, 1] : List (Fin 2))) = 2 := by
  simp only [List.scanl_cons, List.scanl_nil, dfao_eval_eq_foldl]; decide

/-- Evaluation of `fd3DFAO` on `zeckWord (3 ^ i)` for `i = 0, ..., 5`, yielding
`[1, 2, 1, 2, 0, 0]`. -/
theorem fd3DFAO_eval_powers :
    [0, 1, 2, 3, 4, 5].map (fun i ↦ fd3DFAO.output (fd3DFAO.eval (zeckWord (3 ^ i)))) =
      [1, 2, 1, 2, 0, 0] := by
  simp only [List.map, zeckWord_three_pow_zero, zeckWord_three_pow_one, zeckWord_three_pow_two,
    zeckWord_three_pow_three, zeckWord_three_pow_four, zeckWord_three_pow_five,
    dfao_eval_eq_foldl]
  decide

/-- Universal correctness of `fd3PartialDFAO` on all valid Zeckendorf words `w`. -/
theorem fd3PartialDFAO_computes_phiDigitDiff :
    ∀ w : List (Fin 2), IsValidZeckWord w →
      Option.map Fin.val (fd3PartialDFAO.compute w) = some (phiDigitDiff 3 (zeckWordEval w)) :=
  (zeckIntervalCheck_sound fd3PartialDFAO 6 fd3Intervals fd3_interval_check).1

/-- Universal correctness of `fd3DFAO` on all valid Zeckendorf words `w`. -/
theorem fd3DFAO_computes_phiDigitDiff (w : List (Fin 2)) (hw : IsValidZeckWord w) :
    (fd3DFAO.output (fd3DFAO.eval w)).val = phiDigitDiff 3 (zeckWordEval w) :=
  totalDFAO_eval_eq_partial fd3PartialDFAO fd3Output 0 fd3DFAO rfl rfl rfl rfl w _
    (fd3PartialDFAO_computes_phiDigitDiff w hw)

/-- Universal correctness of `fd3DFAO`: for every `n : ℕ`, feeding `zeckWord (3 ^ n)` outputs the
`n`-th ternary fractional digit `phiBaseBDigit 3 n` of `φ`. -/
theorem fd3DFAO_computes_phiBaseBDigit (n : ℕ) :
    (fd3DFAO.output (fd3DFAO.eval (zeckWord (3 ^ n)))).val = phiBaseBDigit 3 n :=
  totalDFAO_eval_eq_partial fd3PartialDFAO fd3Output 0 fd3DFAO rfl rfl rfl rfl (zeckWord (3 ^ n))
    _ ((zeckIntervalCheck_sound fd3PartialDFAO 6 fd3Intervals fd3_interval_check).2 n)

/-- Myhill–Nerode minimality of the 13-state base-3 golden-ratio partial DFAO `fd3PartialDFAO`. -/
theorem fd3PartialDFAO_isMinimal : fd3PartialDFAO.IsMinimal :=
  minimalCheck_sound fd3PartialDFAO fd3Reach fd3DistTree (by decide)

/-- Every partial DFAO computing the exact same partial function as `fd3PartialDFAO` has at least
`13` states. -/
theorem fd3PartialDFAO_card_le {τ : Type*} [Fintype τ]
    (N : PartialDFAO (Fin 2) τ (Fin 3)) (heq : ∀ w, N.compute w = fd3PartialDFAO.compute w) :
    13 ≤ Fintype.card τ :=
  fd3PartialDFAO.card_le_of_isMinimal fd3PartialDFAO_isMinimal N heq

/-! ### Part 5: 97-State Base-10 Golden-Ratio Automaton (`FD10`) and Printed Table Erratum -/

/-- Exact literal 97-state base-10 transition table `(δ(q, 0), δ(q, 1), τ(q))` as printed in the
source preprint (with row 25 `(40, 0, 4)` and row 48 `(24, 25, 2)`; `97` encodes `---`). -/
@[expose] def fd10Table6LiteralTable : Array (ℕ × ℕ × Fin 10) :=
  #[(0, 1, 0), (2, 97, 6), (3, 4, 2), (5, 6, 8), (7, 97, 4), (8, 9, 0), (10, 97, 7),
    (11, 12, 3), (13, 14, 9), (15, 97, 5), (16, 17, 1), (18, 19, 7), (20, 97, 4), (21, 22, 0),
    (23, 97, 6), (24, 25, 2), (26, 27, 8), (28, 97, 5), (29, 30, 1), (31, 97, 7), (32, 33, 3),
    (34, 14, 9), (35, 97, 5), (36, 37, 2), (38, 39, 8), (40, 0, 4), (41, 42, 0), (43, 97, 6),
    (44, 45, 3), (46, 47, 9), (48, 97, 5), (49, 50, 1), (51, 52, 7), (53, 97, 3), (54, 55, 0),
    (56, 4, 2), (5, 57, 8), (58, 97, 4), (59, 9, 1), (60, 97, 7), (61, 12, 3), (62, 14, 9),
    (63, 97, 5), (64, 65, 1), (66, 67, 8), (68, 97, 4), (41, 69, 0), (70, 97, 6), (24, 25, 2),
    (46, 27, 9), (71, 97, 5), (72, 30, 1), (73, 97, 7), (32, 74, 3), (75, 1, 9), (35, 97, 6),
    (76, 6, 8), (77, 97, 7), (78, 12, 3), (79, 47, 9), (80, 17, 1), (51, 19, 7), (81, 55, 0),
    (24, 4, 2), (26, 82, 8), (83, 97, 4), (29, 9, 1), (84, 97, 7), (61, 85, 3), (86, 97, 5),
    (87, 37, 2), (88, 45, 2), (46, 89, 9), (72, 50, 1), (90, 97, 3), (54, 1, 0), (91, 9, 0),
    (16, 92, 1), (18, 19, 8), (41, 22, 0), (46, 27, 8), (34, 1, 9), (77, 97, 6), (44, 12, 3),
    (80, 50, 1), (53, 97, 4), (93, 4, 2), (94, 82, 8), (38, 67, 8), (95, 97, 6), (96, 74, 3),
    (13, 47, 9), (83, 97, 5), (76, 39, 8), (8, 42, 0), (87, 65, 2), (73, 52, 7)]

/-- Partial transition function of the literal printed 97-state base-10 automaton. -/
@[expose] def fd10Table6LiteralStep (q : Fin 97) (a : Fin 2) : Option (Fin 97) :=
  let entry := fd10Table6LiteralTable.getD q.val (97, 97, 0)
  let next := if a = 0 then entry.1 else entry.2.1
  if h : next < 97 then some ⟨next, h⟩ else none

/-- State output function of the literal printed 97-state base-10 automaton. -/
@[expose] def fd10Table6LiteralOutput (q : Fin 97) : Fin 10 :=
  (fd10Table6LiteralTable.getD q.val (97, 97, 0)).2.2

/-- Totalized DFAO of the literal printed 97-state base-10 automaton (with dead state `none`). -/
@[expose] def fd10Table6LiteralDFAO : TauCeti.DFAO (Fin 2) (Option (Fin 97)) (Fin 10) where
  step s a := s.bind (fun q ↦ fd10Table6LiteralStep q a)
  start := some 0
  output s := (s.map fd10Table6LiteralOutput).getD 0

/-- Repaired 97-state base-10 transition table `(δ(q, 0), δ(q, 1), τ(q))` correcting row 25 to
`(40, 97, 4)` and row 48 to `(24, 45, 2)` (`97` encodes `---`). -/
@[expose] def fd10Table : Array (ℕ × ℕ × Fin 10) :=
  #[(0, 1, 0), (2, 97, 6), (3, 4, 2), (5, 6, 8), (7, 97, 4), (8, 9, 0), (10, 97, 7),
    (11, 12, 3), (13, 14, 9), (15, 97, 5), (16, 17, 1), (18, 19, 7), (20, 97, 4), (21, 22, 0),
    (23, 97, 6), (24, 25, 2), (26, 27, 8), (28, 97, 5), (29, 30, 1), (31, 97, 7), (32, 33, 3),
    (34, 14, 9), (35, 97, 5), (36, 37, 2), (38, 39, 8), (40, 97, 4), (41, 42, 0), (43, 97, 6),
    (44, 45, 3), (46, 47, 9), (48, 97, 5), (49, 50, 1), (51, 52, 7), (53, 97, 3), (54, 55, 0),
    (56, 4, 2), (5, 57, 8), (58, 97, 4), (59, 9, 1), (60, 97, 7), (61, 12, 3), (62, 14, 9),
    (63, 97, 5), (64, 65, 1), (66, 67, 8), (68, 97, 4), (41, 69, 0), (70, 97, 6), (24, 45, 2),
    (46, 27, 9), (71, 97, 5), (72, 30, 1), (73, 97, 7), (32, 74, 3), (75, 1, 9), (35, 97, 6),
    (76, 6, 8), (77, 97, 7), (78, 12, 3), (79, 47, 9), (80, 17, 1), (51, 19, 7), (81, 55, 0),
    (24, 4, 2), (26, 82, 8), (83, 97, 4), (29, 9, 1), (84, 97, 7), (61, 85, 3), (86, 97, 5),
    (87, 37, 2), (88, 45, 2), (46, 89, 9), (72, 50, 1), (90, 97, 3), (54, 1, 0), (91, 9, 0),
    (16, 92, 1), (18, 19, 8), (41, 22, 0), (46, 27, 8), (34, 1, 9), (77, 97, 6), (44, 12, 3),
    (80, 50, 1), (53, 97, 4), (93, 4, 2), (94, 82, 8), (38, 67, 8), (95, 97, 6), (96, 74, 3),
    (13, 47, 9), (83, 97, 5), (76, 39, 8), (8, 42, 0), (87, 65, 2), (73, 52, 7)]

/-- Partial transition function `δ(q, a)` of the repaired 97-state base-10 automaton `FD10`. -/
@[expose] def fd10Step (q : Fin 97) (a : Fin 2) : Option (Fin 97) :=
  let entry := fd10Table.getD q.val (97, 97, 0)
  let next := if a = 0 then entry.1 else entry.2.1
  if h : next < 97 then some ⟨next, h⟩ else none

/-- State output function `τ(q)` of the repaired 97-state base-10 automaton `FD10`. -/
@[expose] def fd10Output (q : Fin 97) : Fin 10 :=
  (fd10Table.getD q.val (97, 97, 0)).2.2

/-- The repaired 97-state base-10 golden-ratio partial DFAO `FD10`. -/
@[expose] def fd10PartialDFAO : PartialDFAO (Fin 2) (Fin 97) (Fin 10) where
  step := fd10Step
  start := 0
  output q := some (fd10Output q)

/-- The repaired 97-state base-10 golden-ratio DFAO `FD10` (with dead state `none`). -/
@[expose] def fd10DFAO : TauCeti.DFAO (Fin 2) (Option (Fin 97)) (Fin 10) where
  step s a := s.bind (fun q ↦ fd10Step q a)
  start := some 0
  output s := (s.map fd10Output).getD 0

private def fd10Intervals : Array (ℤ × ℤ × ℤ × ℤ × Bool) :=
  #[(0, 0, 0, 0, false), (-1, -3, 6, -6, true), (18, -6, 7, -1, false), (6, -4, 24, -12, true),
    (-2, -4, -6, -2, true), (24, -10, 13, -5, false), (12, -8, 1, -3, true),
    (2, 2, 9, -1, false), (19, -9, 8, -4, true), (11, -9, 7, -7, true),
    (8, -2, 26, -10, false), (7, -5, -4, 0, true), (6, -8, 2, -6, true),
    (14, -6, 3, -1, false), (6, -6, 2, -4, true), (21, -7, 28, -10, false),
    (20, -10, 9, -5, true), (8, -8, -3, -3, true), (27, -11, 16, -6, false),
    (-3, -1, 4, -4, true), (16, -4, 23, -7, false), (4, -2, 22, -10, true),
    (3, -5, -8, 0, true), (11, -3, 18, -6, false), (21, -11, -1, -1, true),
    (9, -9, -2, -4, true), (17, -7, 6, -2, false), (-2, -2, 5, -5, true),
    (6, 0, 24, -8, false), (23, -11, 12, -6, true), (4, -6, 11, -9, true),
    (12, -4, 1, 1, false), (11, -7, 18, -10, true), (-1, -5, -12, 0, true),
    (18, -8, 7, -3, false), (7, -1, 14, -4, false), (24, -12, 13, -7, true),
    (-6, -2, 1, -5, true), (2, 0, 9, -3, false), (1, -3, 8, -6, true), (9, -1, 27, -9, false),
    (8, -4, 4, -2, true), (7, -7, -4, -2, true), (15, -5, 4, 0, false), (14, -8, 3, -3, true),
    (2, -6, 9, -9, true), (21, -9, 17, -7, false), (2, -4, 9, -7, true),
    (28, -10, 17, -5, false), (-2, 0, 16, -8, true), (-3, -3, 4, -6, true),
    (16, -6, 23, -9, false), (4, -4, 11, -7, true), (23, -7, 12, -2, false),
    (11, -5, 0, 0, true), (-8, 0, -1, -3, true), (17, -9, 6, -4, true), (-6, 0, 12, -8, true),
    (13, -3, 2, 2, false), (12, -6, 1, -1, true), (19, -7, 8, -2, false),
    (18, -10, 7, -5, true), (7, -3, 14, -6, false), (3, 1, 21, -7, false),
    (2, -2, 20, -10, true), (1, -5, -10, 0, true), (9, -3, 27, -11, false),
    (8, -6, -3, -1, true), (27, -9, 16, -4, false), (-4, -2, 3, -5, true),
    (22, -8, 11, -3, false), (17, -5, 6, 0, false), (16, -8, 23, -11, true),
    (23, -9, 12, -4, false), (3, -7, -1, -5, true), (0, 0, 18, -8, false),
    (13, -5, 2, 0, false), (26, -10, 15, -5, false), (-4, 0, 14, -8, true),
    (3, -1, 21, -9, false), (9, -5, -2, 0, true), (22, -10, 11, -5, true),
    (5, -5, -6, 0, true), (24, -8, 13, -3, false), (1, 1, 19, -7, false),
    (-12, 0, 6, -8, true), (14, -4, 3, 1, false), (13, -7, 2, -2, true),
    (3, -3, 21, -11, true), (9, -7, -2, -2, true), (12, -2, 19, -5, false),
    (1, -1, 19, -9, true), (-10, 0, 8, -8, true), (-1, -1, 17, -9, true),
    (6, -2, 24, -10, false), (4, 0, 22, -8, false), (22, -12, 11, -7, true)]

private def fd10Reach : Array (ℕ × ℕ × Fin 2) :=
  #[(0, 0, 0), (1, 0, 1), (2, 1, 0), (3, 2, 0), (3, 2, 1), (4, 3, 0), (4, 3, 1), (4, 4, 0),
    (5, 5, 0), (5, 5, 1), (5, 6, 0), (5, 7, 0), (5, 7, 1), (6, 8, 0), (6, 8, 1), (6, 9, 0),
    (6, 10, 0), (6, 10, 1), (6, 11, 0), (6, 11, 1), (6, 12, 0), (7, 13, 0), (7, 13, 1),
    (7, 14, 0), (7, 15, 0), (7, 15, 1), (7, 16, 0), (7, 16, 1), (7, 17, 0), (7, 18, 0),
    (7, 18, 1), (7, 19, 0), (7, 20, 0), (7, 20, 1), (8, 21, 0), (8, 22, 0), (8, 23, 0),
    (8, 23, 1), (8, 24, 0), (8, 24, 1), (8, 25, 0), (8, 26, 0), (8, 26, 1), (8, 27, 0),
    (8, 28, 0), (8, 28, 1), (8, 29, 0), (8, 29, 1), (8, 30, 0), (8, 31, 0), (8, 31, 1),
    (8, 32, 0), (8, 32, 1), (8, 33, 0), (9, 34, 0), (9, 34, 1), (9, 35, 0), (9, 36, 1),
    (9, 37, 0), (9, 38, 0), (9, 39, 0), (9, 40, 0), (9, 41, 0), (9, 42, 0), (9, 43, 0),
    (9, 43, 1), (9, 44, 0), (9, 44, 1), (9, 45, 0), (9, 46, 1), (9, 47, 0), (9, 50, 0),
    (9, 51, 0), (9, 52, 0), (9, 53, 1), (10, 54, 0), (10, 56, 0), (10, 57, 0), (10, 58, 0),
    (10, 59, 0), (10, 60, 0), (10, 62, 0), (10, 64, 1), (10, 65, 0), (10, 67, 0), (10, 68, 1),
    (10, 69, 0), (10, 70, 0), (10, 71, 0), (10, 72, 1), (10, 74, 0), (11, 76, 0), (11, 77, 1),
    (11, 86, 0), (11, 87, 0), (11, 89, 0), (11, 90, 0)]

private def fd10DistTree : DistTree 97 :=
  .node 1 [(1, .node 3 [(6, .node 12 [(6, .node 50 [(7, .leaf 76), (8, .node 37509 [(9, .leaf
    5), (10, .leaf 94)])]), (7, .node 17 [(1, .node 2185 [(1, .leaf 46), (2, .node 12816 [(7,
    .leaf 79), (8, .leaf 13)])]), (2, .leaf 26)])]), (7, .node 2 [(1, .leaf 0), (10, .node 3204
    [(7, .leaf 62), (8, .node 801 [(7, .leaf 34), (8, .leaf 75)])])])]), (2, .node 2 [(9, .node
    53 [(4, .node 3 [(5, .leaf 43), (6, .leaf 77)]), (5, .node 5 [(3, .leaf 84), (4, .node 68
    [(1, .leaf 60), (2, .leaf 10)])])]), (10, .node 10 [(2, .leaf 31), (3, .node 8740 [(1,
    .node 586 [(9, .node 169 [(3, .leaf 73), (4, .leaf 51)]), (10, .node 173141 [(3, .leaf 18),
    (4, .leaf 66)])]), (2, .leaf 38)])])]), (3, .node 4 [(1, .node 9 [(8, .node 200 [(7, .node
    546 [(1, .leaf 86), (2, .leaf 35)]), (8, .leaf 2)]), (9, .node 6 [(7, .node 73 [(9, .leaf
    95), (10, .leaf 70)]), (8, .leaf 23)])]), (2, .node 42 [(3, .leaf 71), (4, .node 43285 [(3,
    .leaf 48), (4, .node 9377 [(9, .leaf 15), (10, .leaf 63)])])])]), (4, .node 2 [(4, .node
    1352 [(3, .leaf 74), (4, .leaf 33)]), (8, .node 3 [(4, .node 2705 [(3, .node 676 [(3, .leaf
    90), (4, .leaf 53)]), (4, .leaf 20)]), (5, .node 2344 [(9, .node 10821 [(3, .leaf 68), (4,
    .leaf 40)]), (10, .leaf 7)])]), (9, .node 13 [(4, .node 18 [(9, .leaf 83), (10, .leaf
    58)]), (5, .leaf 28)])]), (5, .node 4 [(8, .node 6 [(4, .node 5410 [(3, .leaf 85), (4,
    .leaf 12)]), (5, .node 4688 [(9, .node 21642 [(3, .leaf 45), (4, .leaf 25)]), (10, .leaf
    4)])]), (9, .node 36 [(9, .leaf 65), (10, .leaf 37)])]), (6, .node 2 [(3, .node 8 [(1,
    .node 1092 [(1, .leaf 69), (2, .leaf 22)]), (2, .node 86570 [(3, .node 84 [(3, .leaf 50),
    (4, .leaf 30)]), (4, .node 18754 [(9, .leaf 9), (10, .leaf 42)])])]), (4, .node 26 [(4,
    .leaf 92), (5, .leaf 17)])]), (7, .node 12 [(7, .node 2 [(2, .node 6 [(5, .leaf 27), (6,
    .leaf 82)]), (3, .node 146 [(9, .leaf 89), (10, .leaf 47)])]), (8, .node 18 [(8, .node 400
    [(7, .leaf 55), (8, .leaf 1)]), (9, .leaf 14)])]), (8, .node 41 [(0, .node 10 [(3, .node 4
    [(9, .leaf 67), (10, .node 20 [(2, .leaf 19), (3, .leaf 52)])]), (4, .node 136 [(1, .leaf
    39), (2, .node 106 [(4, .leaf 57), (5, .leaf 6)])])]), (2, .node 1172 [(9, .leaf 61), (10,
    .leaf 11)]), (3, .node 338 [(3, .leaf 96), (4, .leaf 32)])]), (9, .node 2 [(1, .node 3 [(7,
    .node 13 [(5, .node 34 [(1, .leaf 80), (2, .leaf 16)]), (6, .node 24 [(6, .leaf 87), (7,
    .leaf 64)])]), (8, .node 213 [(4, .leaf 36), (5, .node 100 [(7, .node 273 [(1, .leaf 93),
    (2, .leaf 56)]), (8, .leaf 3)])])]), (2, .node 9 [(9, .node 21 [(3, .node 17480 [(1, .leaf
    44), (2, .leaf 88)]), (4, .leaf 24)]), (10, .leaf 78)])]), (10, .node 25 [(7, .node 5 [(2,
    .leaf 49), (3, .node 4370 [(1, .node 293 [(9, .leaf 72), (10, .leaf 29)]), (2, .node 25632
    [(7, .leaf 59), (8, .leaf 91)])])]), (8, .node 37 [(8, .node 1602 [(7, .leaf 81), (8, .leaf
    54)]), (9, .node 6 [(6, .leaf 8), (7, .node 6408 [(7, .leaf 41), (8, .leaf 21)])])])])]

private theorem list_all_chunks4 {α : Type*} (l : List α) (p : α → Bool)
    (h1 : (l.take 25).all p = true)
    (h2 : ((l.drop 25).take 25).all p = true)
    (h3 : ((l.drop 50).take 25).all p = true)
    (h4 : (l.drop 75).all p = true) : l.all p = true := by
  have heq : l = l.take 25 ++ (l.drop 25).take 25 ++ (l.drop 50).take 25 ++ l.drop 75 := by
    have h75 := List.take_append_drop 25 (l.drop 50)
    rw [List.drop_drop] at h75
    have h50 := List.take_append_drop 25 (l.drop 25)
    rw [List.drop_drop] at h50
    have h25 := List.take_append_drop 25 l
    simp only [List.append_assoc, h75, h50, h25]
  rw [heq, List.all_append, List.all_append, List.all_append, h1, h2, h3, h4]
  rfl

private theorem fd10_iv_c1 :
    ((List.finRange 97).take 25).all (fun q ↦
      zeckStep0Ok fd10PartialDFAO fd10Intervals q &&
      zeckStep1Ok fd10PartialDFAO 20 fd10Intervals q &&
      zeckOutOk fd10PartialDFAO 20 fd10Intervals q) = true := by decide +kernel

private theorem fd10_iv_c2 :
    (((List.finRange 97).drop 25).take 25).all (fun q ↦
      zeckStep0Ok fd10PartialDFAO fd10Intervals q &&
      zeckStep1Ok fd10PartialDFAO 20 fd10Intervals q &&
      zeckOutOk fd10PartialDFAO 20 fd10Intervals q) = true := by decide +kernel

private theorem fd10_iv_c3 :
    (((List.finRange 97).drop 50).take 25).all (fun q ↦
      zeckStep0Ok fd10PartialDFAO fd10Intervals q &&
      zeckStep1Ok fd10PartialDFAO 20 fd10Intervals q &&
      zeckOutOk fd10PartialDFAO 20 fd10Intervals q) = true := by decide +kernel

private theorem fd10_iv_c4 :
    ((List.finRange 97).drop 75).all (fun q ↦
      zeckStep0Ok fd10PartialDFAO fd10Intervals q &&
      zeckStep1Ok fd10PartialDFAO 20 fd10Intervals q &&
      zeckOutOk fd10PartialDFAO 20 fd10Intervals q) = true := by decide +kernel

private theorem fd10_interval_check :
    zeckIntervalCheck fd10PartialDFAO 20 fd10Intervals = true := by
  have hall := list_all_chunks4 (List.finRange 97) _ fd10_iv_c1 fd10_iv_c2 fd10_iv_c3 fd10_iv_c4
  have hpre :
      (let (la0, lb0, ua0, ub0, _) := zeckIvAt fd10Intervals fd10PartialDFAO.start
       decide (1 ≤ 10) && decide (0 < 20) &&
       (fd10PartialDFAO.step fd10PartialDFAO.start 0 == some fd10PartialDFAO.start) &&
       (Option.map Fin.val (fd10PartialDFAO.output fd10PartialDFAO.start) == some 0) &&
       (fd10PartialDFAO.step fd10PartialDFAO.start 1).isSome &&
       quadLeZ 5 la0 lb0 0 0 && quadLeZ 5 0 0 ua0 ub0) = true := by decide +kernel
  unfold zeckIntervalCheck
  exact Bool.and_eq_true _ _ |>.mpr ⟨hpre, hall⟩

/-- Canonical Zeckendorf binary word `(10^2)_F = (100)_F = 1000010100`. -/
theorem zeckWord_100 : zeckWord 100 = [1, 0, 0, 0, 0, 1, 0, 1, 0, 0] := zeckWord_of_can

/-- Canonical Zeckendorf binary word `(10^3)_F = (1000)_F = 100000000100000`. -/
theorem zeckWord_1000 : zeckWord 1000 = [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] :=
  zeckWord_of_can

/-- Canonical Zeckendorf binary word `(10^4)_F = (10000)_F = 1010010000010001010`. -/
theorem zeckWord_10000 :
    zeckWord 10000 = [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0] := zeckWord_of_can

/-- Evaluation of `fd10DFAO` on `zeckWord (10 ^ i)` for `i = 0, 1, 2, 3, 4`, yielding
`[6, 1, 8, 0, 3]`. -/
theorem fd10DFAO_eval_powers :
    [0, 1, 2, 3, 4].map (fun i ↦ fd10DFAO.output (fd10DFAO.eval (zeckWord (10 ^ i)))) =
      [6, 1, 8, 0, 3] := by
  have h0 : zeckWord (10 ^ 0) = [1] := zeckWord_two_pow_zero
  have h1 : zeckWord (10 ^ 1) = [1, 0, 0, 1, 0] := zeckWord_10
  have h2 : zeckWord (10 ^ 2) = [1, 0, 0, 0, 0, 1, 0, 1, 0, 0] := zeckWord_100
  have h3 : zeckWord (10 ^ 3) = [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := zeckWord_1000
  have h4 : zeckWord (10 ^ 4) = [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0] :=
    zeckWord_10000
  simp only [List.map, h0, h1, h2, h3, h4, dfao_eval_eq_foldl]; decide

/-- Universal correctness of `fd10PartialDFAO` on all valid Zeckendorf words `w`. -/
theorem fd10PartialDFAO_computes_phiDigitDiff :
    ∀ w : List (Fin 2), IsValidZeckWord w →
      Option.map Fin.val (fd10PartialDFAO.compute w) = some (phiDigitDiff 10 (zeckWordEval w)) :=
  (zeckIntervalCheck_sound fd10PartialDFAO 20 fd10Intervals fd10_interval_check).1

/-- Universal correctness of `fd10DFAO` on all valid Zeckendorf words `w`. -/
theorem fd10DFAO_computes_phiDigitDiff (w : List (Fin 2)) (hw : IsValidZeckWord w) :
    (fd10DFAO.output (fd10DFAO.eval w)).val = phiDigitDiff 10 (zeckWordEval w) :=
  totalDFAO_eval_eq_partial fd10PartialDFAO fd10Output 0 fd10DFAO rfl rfl rfl rfl w _
    (fd10PartialDFAO_computes_phiDigitDiff w hw)

/-- Universal correctness of `fd10DFAO`: for every `n : ℕ`, feeding `zeckWord (10 ^ n)` outputs
the `n`-th decimal fractional digit `phiBaseBDigit 10 n` of `φ`. -/
theorem fd10DFAO_computes_phiBaseBDigit (n : ℕ) :
    (fd10DFAO.output (fd10DFAO.eval (zeckWord (10 ^ n)))).val = phiBaseBDigit 10 n :=
  totalDFAO_eval_eq_partial fd10PartialDFAO fd10Output 0 fd10DFAO rfl rfl rfl rfl
    (zeckWord (10 ^ n)) _
    ((zeckIntervalCheck_sound fd10PartialDFAO 20 fd10Intervals fd10_interval_check).2 n)

private theorem fd10_reach_out_ok :
    ((List.finRange 97).all (reachEntryOk fd10PartialDFAO fd10Reach) &&
     (List.finRange 97).all (fun q ↦ (fd10PartialDFAO.output q).isSome)) = true := by
  decide +kernel

private theorem fd10_dist_c1 :
    ((List.finRange 97).take 25).all
      (fun q ↦ fd10DistTree.eval fd10PartialDFAO 10 q == some q) = true := by decide +kernel

private theorem fd10_dist_c2 :
    (((List.finRange 97).drop 25).take 25).all
      (fun q ↦ fd10DistTree.eval fd10PartialDFAO 10 q == some q) = true := by decide +kernel

private theorem fd10_dist_c3 :
    (((List.finRange 97).drop 50).take 25).all
      (fun q ↦ fd10DistTree.eval fd10PartialDFAO 10 q == some q) = true := by decide +kernel

private theorem fd10_dist_c4 :
    ((List.finRange 97).drop 75).all
      (fun q ↦ fd10DistTree.eval fd10PartialDFAO 10 q == some q) = true := by decide +kernel

/-- Myhill–Nerode minimality of the repaired 97-state base-10 partial DFAO `fd10PartialDFAO`. -/
theorem fd10PartialDFAO_isMinimal : fd10PartialDFAO.IsMinimal := by
  refine minimalCheck_sound fd10PartialDFAO fd10Reach fd10DistTree ?_
  have hdist := list_all_chunks4 (List.finRange 97) _
    fd10_dist_c1 fd10_dist_c2 fd10_dist_c3 fd10_dist_c4
  unfold minimalCheck
  exact Bool.and_eq_true _ _ |>.mpr ⟨fd10_reach_out_ok, hdist⟩

/-- Every partial DFAO computing the exact same partial function as `fd10PartialDFAO` has at least
`97` states. -/
theorem fd10PartialDFAO_card_le {τ : Type*} [Fintype τ]
    (N : PartialDFAO (Fin 2) τ (Fin 10)) (heq : ∀ w, N.compute w = fd10PartialDFAO.compute w) :
    97 ≤ Fintype.card τ :=
  fd10PartialDFAO.card_le_of_isMinimal fd10PartialDFAO_isMinimal N heq

/-- Counterexample showing that the literal printed 97-state base-10 table disagrees with
`phiDigitDiff 10` at `q = 68199`: it outputs `3` whereas `phiDigitDiff 10 68199 = 2`. -/
theorem fd10Table6Literal_erratum_68199 :
    (fd10Table6LiteralDFAO.output (fd10Table6LiteralDFAO.eval (zeckWord 68199))).val = 3 ∧
    phiDigitDiff 10 68199 = 2 ∧
    (fd10Table6LiteralDFAO.output (fd10Table6LiteralDFAO.eval (zeckWord 68199))).val ≠
      phiDigitDiff 10 68199 := by
  have hw : zeckWord 68199 =
      ([1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1] : List (Fin 2)) ++
        [0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] := zeckWord_of_can
  have hlit1 : List.foldl fd10Table6LiteralDFAO.step fd10Table6LiteralDFAO.start
      ([1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1] : List (Fin 2)) = some 12 := by decide
  have hlit :
      (fd10Table6LiteralDFAO.output (fd10Table6LiteralDFAO.eval (zeckWord 68199))).val = 3 := by
    rw [hw, dfao_eval_eq_foldl, List.foldl_append, hlit1]; decide
  have hrep1 : List.foldl fd10DFAO.step fd10DFAO.start
      ([1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1] : List (Fin 2)) = some 85 := by decide
  have htrue : phiDigitDiff 10 68199 = 2 := by
    have h1 := fd10DFAO_computes_phiDigitDiff (zeckWord 68199) (isValidZeckWord_zeckWord 68199)
    rw [zeckWordEval_zeckWord] at h1
    rw [← h1, hw, dfao_eval_eq_foldl, List.foldl_append, hrep1]; decide
  exact ⟨hlit, htrue, by rw [hlit, htrue]; decide⟩

/-- No valid Zeckendorf word ever takes the erroneous transition `(25, 1) ↦ 0` of the literal
printed 97-state base-10 table: every word reaching state `25` ends in `1`, so appending `1`
produces the forbidden factor `"11"`. -/
theorem fd10Table6Literal_state25_one_unreachable (w : List (Fin 2))
    (hw : fd10Table6LiteralDFAO.eval w = some 25) :
    ¬ IsValidZeckWord (w ++ [1]) := by
  have hno0b : (List.finRange 97).all (fun q ↦ fd10Table6LiteralStep q 0 != some 25) = true := by
    decide
  have hno0 : ∀ q : Fin 97, fd10Table6LiteralStep q 0 ≠ some 25 := fun q ↦ by
    simpa using List.all_eq_true.mp hno0b q (List.mem_finRange q)
  cases w using List.reverseRecOn with
  | nil =>
    rw [TauCeti.DFAO.eval_nil] at hw
    exact absurd hw (by decide)
  | append_singleton u a =>
    rw [TauCeti.DFAO.eval_append_singleton] at hw
    change (fd10Table6LiteralDFAO.eval u).bind (fun q ↦ fd10Table6LiteralStep q a) = some 25 at hw
    cases hu : fd10Table6LiteralDFAO.eval u with
    | none => rw [hu] at hw; simp at hw
    | some q =>
      rw [hu, Option.bind_some] at hw
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · exact (hno0 q hw).elim
      · exact not_isValidZeckWord_append_one_of_getLast?_eq_one (by simp)

end Papers.arxiv_2405_02727
