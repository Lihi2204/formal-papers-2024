module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Angelini, Michael S. Branicky,
   Giovanni Resta, N. J. A. Sloane, and David W. Wilson, "The Comma Sequence: A Simple Sequence
   With Bizarre Properties", arXiv:2401.14346, https://arxiv.org/abs/2401.14346. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14346.Basic

/-!
# Constant-Leading-Digit Runs, Boundary Landmines, and Proof of Conjecture 7.1

This module formalizes Section 6 and the first half of Section 7 of É. Angelini, M. S. Branicky,
G. Resta, N. J. A. Sloane, and D. W. Wilson, *The Comma Sequence: A Simple Sequence With Bizarre
Properties* (`arXiv:2401.14346`) under standard Lean axioms.

## Main declarations

- `constLeadStep`, `constLeadIter`, `constLeadIter_mod`, `constLeadIter_eq`, `constLeadIter_mul`,
  `commaSeq?_eq_some_constLeadIter`: constant-leading-digit recurrence, repaired closed-form
  formulas for `n` steps and `m * b` block jumps (restoring the missing `b *` factor in the
  source display equations), bridge to `commaSeq?`, and the base-`10` `k = 100058` run.
- `counterexample_eq6_3_unscaled`, `counterexample_eq6_4_unscaled`: compiling counterexamples
  showing the literal unscaled equations without `b *` fail at `b = 10, k = 100058`.
- `naiveLandmineDensity`, `commaBoundaryDeaths`, `commaBoundarySurvivals`,
  `commaBoundaryDeaths_eq_one`: naive landmine density `(b - 2) / b ^ 2`, exact boundary death
  and survival counts on `[b ^ (m + 2) - b ^ 2, b ^ (m + 2))`, and `m`-invariance for all
  `m ≥ 1` and `b ≥ 2`.
- `counterexample_range_power_notation`: compiling counterexample at `b = 3, m = 2` showing that
  digit-concatenation notation `(b - 1)^{m+2}` differs from literal exponentiation
  `(b - 1) ^ (m + 2)`.
- `triangular`, `triangularDiffCount`, `commaBoundaryDeaths_one_eq_sum_Icc_three`,
  `commaBoundaryDeaths_one_eq_sum_Icc_two_sub_one`, `commaBoundaryDeaths_ten_one`: unconditional
  proof of Conjecture 7.1 via the dynamical invariant
  `J(x, y) = x + (y + 1) * (y + 2) / 2` on `{0, …, b - 1} ^ 2`.

## Source correspondence

- `\label{SecAP}`, `\eqref{Eq6.1}`–`\eqref{Eq6.4}`: `constLeadStep`, `constLeadIter`,
  `constLeadIter_mod`, `constLeadIter_eq`, `constLeadIter_mul`, `commaSeq?_eq_some_constLeadIter`,
  `constLeadIter_ten_benchmark`, `commaSeq?_ten_100058_run`, `counterexample_eq6_3_unscaled`,
  `counterexample_eq6_4_unscaled`.
- `\label{SecMines}`, `\label{Darien}`: `naiveLandmineDensity`, `commaBoundaryDeaths`,
  `commaBoundarySurvivals`, `commaBoundaryDeaths_eq_one`, `commaBoundaryDeaths_ten_one`,
  `counterexample_range_power_notation`, `triangular`, `triangularDiffCount`,
  `commaBoundaryDeaths_one_eq_sum_Icc_three`, `commaBoundaryDeaths_one_eq_sum_Icc_two_sub_one`.

## Formalization Notes

See `README.md#formalization-notes` for `\eqref{Eq6.3}`–`\eqref{Eq6.4}` (missing `b *` factor
before the modular sum) and Section 7 digit-concatenation notation `(b - 1)^{m+2}` vs
`b ^ (m + 2) - 1`.
-/

@[expose] public section

namespace Papers.arxiv_2401_14346

open Finset

/-! ### Section 6: Constant-leading-digit runs and block-jump formulas -/

/-- One constant-leading-digit step `k ↦ k + (k % b) * b + f` in base `b` with leading digit `f`.
-/
def constLeadStep (b f k : ℕ) : ℕ := k + (k % b) * b + f

theorem constLeadStep_def (b f k : ℕ) : constLeadStep b f k = k + (k % b) * b + f := rfl

/-- Modulo `b`, a constant-leading-digit step adds `f`. -/
@[simp, grind =] theorem constLeadStep_mod (b f k : ℕ) :
    constLeadStep b f k % b = (k + f) % b := by
  rw [constLeadStep, show k + (k % b) * b + f = k + f + (k % b) * b by omega,
    Nat.add_mul_mod_self_right]

/-- `n`-fold iteration of `constLeadStep b f` starting at `k`. -/
def constLeadIter (b f k n : ℕ) : ℕ := Nat.iterate (constLeadStep b f) n k

theorem constLeadIter_def (b f k n : ℕ) :
    constLeadIter b f k n = Nat.iterate (constLeadStep b f) n k := rfl

@[simp, grind =] theorem constLeadIter_zero (b f k : ℕ) : constLeadIter b f k 0 = k := rfl

@[simp, grind =] theorem constLeadIter_succ (b f k n : ℕ) :
    constLeadIter b f k (n + 1) = constLeadStep b f (constLeadIter b f k n) :=
  Function.iterate_succ_apply' _ _ _

/-- Modulo `b`, `constLeadIter b f k n` is congruent to `k + n * f`. -/
theorem constLeadIter_mod (b f k n : ℕ) :
    constLeadIter b f k n % b = (k + n * f) % b := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [constLeadIter_succ, constLeadStep_mod, ← Nat.mod_add_mod, ih, Nat.mod_add_mod,
      show k + m * f + f = k + (m + 1) * f by ring]

/-- `constLeadIter b f k` is monotone in the step count `n`. -/
theorem constLeadIter_mono (b f k : ℕ) : Monotone (constLeadIter b f k) :=
  monotone_nat_of_le_succ fun n ↦ by rw [constLeadIter_succ, constLeadStep]; omega

/-- Repaired closed-form formula `\eqref{Eq6.3}` for `constLeadIter b f k n` (with the `b *`
factor restored before the sum of residues). -/
theorem constLeadIter_eq (b f k n : ℕ) :
    constLeadIter b f k n = k + b * ∑ j ∈ Finset.range n, ((k % b + j * f) % b) + n * f := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [constLeadIter_succ, constLeadStep, constLeadIter_mod, ih, Finset.sum_range_succ,
      Nat.mod_add_mod]
    ring

private lemma sum_range_mul_mod (b f k m : ℕ) :
    ∑ j ∈ Finset.range (m * b), ((k % b + j * f) % b) =
      m * ∑ j ∈ Finset.range b, ((k % b + j * f) % b) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hshift : ∑ j ∈ Finset.range b, ((k % b + (r * b + j) * f) % b) =
        ∑ j ∈ Finset.range b, ((k % b + j * f) % b) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k % b + (r * b + j) * f = k % b + j * f + (r * f) * b by ring,
        Nat.add_mul_mod_self_right]
    rw [hshift]
    ring

/-- Repaired block-jump formula `\eqref{Eq6.4}` advancing `m * b` steps at once (with the `b *`
factor restored before the period sum). -/
theorem constLeadIter_mul (b f k m : ℕ) :
    constLeadIter b f k (m * b) =
      k + m * (b * f + b * ∑ j ∈ Finset.range b, ((k % b + j * f) % b)) := by
  rw [constLeadIter_eq, sum_range_mul_mod]
  ring

/-- Bridge from `constLeadIter` to `commaSeq?`: whenever `f * b ^ (i + 2) ≤ k` and
`constLeadIter b f k n ≤ (f + 1) * (b ^ (i + 2) - b ^ 2)` (`1 ≤ f < b`), the first `n` steps of
`commaSeq? b k` match `constLeadIter b f k`. -/
theorem commaSeq?_eq_some_constLeadIter {b f k i n : ℕ} (hb : 2 ≤ b) (hf1 : 1 ≤ f) (hfb : f < b)
    (hlo : f * b ^ (i + 2) ≤ k)
    (hhi : constLeadIter b f k n ≤ (f + 1) * (b ^ (i + 2) - b ^ 2)) :
    commaSeq? b k n = some (constLeadIter b f k n) := by
  have hb1 : 1 < b := by omega
  have hb2_le : b ^ 2 ≤ b ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_le_b2 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
  have hsub_add : (f + 1) * (b ^ (i + 2) - b ^ 2) + (f + 1) * b ^ 2 = (f + 1) * b ^ (i + 2) := by
    rw [← mul_add, Nat.sub_add_cancel hb2_le]
  suffices h : ∀ m ≤ n, commaSeq? b k m = some (constLeadIter b f k m) from h n le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ r ih =>
    rw [commaSeq?_succ, ih (by omega), Option.bind_some]
    set x := constLeadIter b f k r
    have hkx : k ≤ x := constLeadIter_mono b f k (Nat.zero_le r)
    have hxn : x ≤ constLeadIter b f k n := constLeadIter_mono b f k (by omega)
    have hx_lo : f * b ^ (i + 2) ≤ x := hlo.trans hkx
    have hx_bound : x + b ^ 2 ≤ (f + 1) * b ^ (i + 2) := by
      have : b ^ 2 ≤ (f + 1) * b ^ 2 := by nlinarith
      omega
    have hx_lt : x < (f + 1) * b ^ (i + 2) := by omega
    have hld : leadingDigit b x = f :=
      leadingDigit_eq_of_le_of_lt (k := i + 2) hb hf1 hfb hx_lo hx_lt
    have hpow_le : b ^ (i + 2) ≤ x := le_trans (by nlinarith) hx_lo
    have hlt_pow : x < b ^ (i + 3) := by
      calc x < (f + 1) * b ^ (i + 2) := hx_lt
        _ ≤ b * b ^ (i + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = b ^ (i + 3) := by rw [← pow_succ']
    have hlog : Nat.log b x = i + 2 :=
      le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow hb1 (by omega)).mpr hlt_pow))
        ((Nat.le_log_iff_pow_le hb1 (by omega)).mpr hpow_le)
    have hsucc := commaSuccessor?_eq_some_of_add_sq_le hb (by omega : 1 ≤ x)
      (by rw [hld, hlog]; exact hx_bound)
    rw [hld] at hsucc
    simpa [constLeadIter_succ, constLeadStep, x, add_assoc] using hsucc

/-- Base-`10` `k = 100058` benchmark from Section 6: `10`-step period sum `460`, `217` blocks plus
one step of `81` increasing by `460 * 217 + 81 = 99901` to `199959`. -/
theorem constLeadIter_ten_benchmark :
    (10 * 1 + 10 * ∑ j ∈ Finset.range 10, ((100058 % 10 + j * 1) % 10) = 460) ∧
      constLeadIter 10 1 100058 2170 = 199878 ∧
      460 * 217 + 81 = 99901 ∧
      constLeadIter 10 1 100058 2171 = 199959 := by
  have hper : 10 * 1 + 10 * ∑ j ∈ Finset.range 10, ((100058 % 10 + j * 1) % 10) = 460 := by
    decide
  have h2170 : constLeadIter 10 1 100058 2170 = 199878 := by
    rw [show (2170 : ℕ) = 217 * 10 by decide, constLeadIter_mul 10 1 100058 217, hper]
  refine ⟨hper, h2170, by decide, ?_⟩
  rw [constLeadIter_succ, h2170]; decide

/-- Actual decimal comma sequence from `100058` reaches `199959` at step `2171` and crosses `200000`
to `200051` at step `2172`. -/
theorem commaSeq?_ten_100058_run :
    commaSeq? 10 100058 2171 = some 199959 ∧ commaSeq? 10 100058 2172 = some 200051 := by
  have hper : 10 * 1 + 10 * ∑ j ∈ Finset.range 10, ((100058 % 10 + j * 1) % 10) = 460 := by
    decide
  have h2160_val : constLeadIter 10 1 100058 2160 = 199418 := by
    rw [show (2160 : ℕ) = 216 * 10 by decide, constLeadIter_mul 10 1 100058 216, hper]
  have h2160 : commaSeq? 10 100058 2160 = some 199418 := by
    have h := commaSeq?_eq_some_constLeadIter (b := 10) (f := 1) (k := 100058) (i := 3) (n := 2160)
      (by omega) (by omega) (by omega) (by decide) (by rw [h2160_val]; decide)
    rwa [h2160_val] at h
  refine ⟨?_, ?_⟩
  · rw [show (2171 : ℕ) = 2160 + 11 by omega, commaSeq?_add h2160]; decide
  · rw [show (2172 : ℕ) = 2160 + 12 by omega, commaSeq?_add h2160]; decide

/-- Counterexample showing the literal unscaled `\eqref{Eq6.3}` (omitting `b *` before the sum)
fails at `b = 10, f = 1, k = 100058, n = 10`. -/
theorem counterexample_eq6_3_unscaled :
    constLeadIter 10 1 100058 10 ≠
      100058 + (∑ j ∈ Finset.range 10, ((100058 % 10 + j * 1) % 10)) + 10 * 1 := by
  decide

/-- Counterexample showing the literal unscaled `\eqref{Eq6.4}` (omitting `b *` before the sum)
fails at `b = 10, f = 1, k = 100058, m = 1`. -/
theorem counterexample_eq6_4_unscaled :
    constLeadIter 10 1 100058 (1 * 10) ≠
      100058 + 1 * (10 * 1 + ∑ j ∈ Finset.range 10, ((100058 % 10 + j * 1) % 10)) := by
  decide

/-! ### Section 7: Naive landmine density and `m`-invariance of boundary deaths -/

/-- Naive density `(b - 2) / b ^ 2` of landmines in the final `b ^ 2` numbers below `b ^ k`. -/
noncomputable def naiveLandmineDensity (b : ℕ) : ℝ := ((b : ℝ) - 2) / (b : ℝ) ^ 2

theorem naiveLandmineDensity_def (b : ℕ) :
    naiveLandmineDensity b = ((b : ℝ) - 2) / (b : ℝ) ^ 2 := rfl

@[simp, grind =] theorem naiveLandmineDensity_two : naiveLandmineDensity 2 = 0 := by
  norm_num [naiveLandmineDensity]

@[simp, grind =] theorem naiveLandmineDensity_ten : naiveLandmineDensity 10 = 8 / 100 := by
  norm_num [naiveLandmineDensity]

/-- Number of starting states `s ∈ [b ^ (m + 2) - b ^ 2, b ^ (m + 2))` whose base-`b` comma
sequence dies before reaching `b ^ (m + 2)`. -/
noncomputable def commaBoundaryDeaths (b m : ℕ) : ℕ :=
  (@Finset.filter ℕ
    (fun s ↦ ∀ n ≤ b ^ 2, Option.elim (commaSeq? b s n) True (· < b ^ (m + 2)))
    (Classical.decPred _) (Finset.Ico (b ^ (m + 2) - b ^ 2) (b ^ (m + 2)))).card

theorem commaBoundaryDeaths_def (b m : ℕ) :
    commaBoundaryDeaths b m =
      (@Finset.filter ℕ
        (fun s ↦ ∀ n ≤ b ^ 2, Option.elim (commaSeq? b s n) True (· < b ^ (m + 2)))
        (Classical.decPred _) (Finset.Ico (b ^ (m + 2) - b ^ 2) (b ^ (m + 2)))).card := rfl

/-- Number of starting states in `[b ^ (m + 2) - b ^ 2, b ^ (m + 2))` that escape past
`b ^ (m + 2)`. -/
noncomputable def commaBoundarySurvivals (b m : ℕ) : ℕ := b ^ 2 - commaBoundaryDeaths b m

theorem commaBoundarySurvivals_def (b m : ℕ) :
    commaBoundarySurvivals b m = b ^ 2 - commaBoundaryDeaths b m := rfl

/-- At most `b ^ 2` boundary starting states can die. -/
theorem commaBoundaryDeaths_le_sq (b m : ℕ) : commaBoundaryDeaths b m ≤ b ^ 2 := by
  calc commaBoundaryDeaths b m ≤ (Finset.Ico (b ^ (m + 2) - b ^ 2) (b ^ (m + 2))).card :=
        @Finset.card_filter_le _ _ _ (Classical.decPred _)
    _ = b ^ (m + 2) - (b ^ (m + 2) - b ^ 2) := Nat.card_Ico _ _
    _ ≤ b ^ 2 := by omega

private lemma commaSeq?_ge_add_of_eq_some {b s n x : ℕ} (hb : 2 ≤ b)
    (hx : commaSeq? b s n = some x) : s + n ≤ x := by
  induction n generalizing x with
  | zero => simp only [commaSeq?_zero, Option.some.injEq] at hx; omega
  | succ m ih =>
    obtain ⟨prev, hprev, hsucc⟩ := exists_commaSeq?_pred_of_succ_eq_some hx
    have hlt := lt_of_isCommaChild hb (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild
    have hpm := ih hprev
    omega

/-- The bounded `≤ b ^ 2`-step check in `commaBoundaryDeaths` holds if and only if the entire comma
sequence starting at `s` stays strictly below `b ^ (m + 2)`. -/
theorem mem_filter_commaBoundaryDeaths_iff {b m s : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (hs : s ∈ Finset.Ico (b ^ (m + 2) - b ^ 2) (b ^ (m + 2))) :
    (∀ n ≤ b ^ 2, Option.elim (commaSeq? b s n) True (· < b ^ (m + 2))) ↔
      ∀ n x, commaSeq? b s n = some x → x < b ^ (m + 2) := by
  have hb2_le : b ^ 2 ≤ b ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hs_lo : b ^ (m + 2) - b ^ 2 ≤ s := (Finset.mem_Ico.mp hs).1
  refine ⟨fun hchk n x hnx ↦ ?_, fun hall n _ ↦ ?_⟩
  · by_cases hn : n ≤ b ^ 2
    · have h := hchk n hn
      rwa [hnx, Option.elim_some] at h
    · exfalso
      have hge_sq : b ^ 2 ≤ n := by omega
      obtain ⟨y, hy⟩ : ∃ y, commaSeq? b s (b ^ 2) = some y := by
        rcases hsq : commaSeq? b s (b ^ 2) with _ | y
        · exact absurd (commaSeq?_eq_none_of_eq_none hsq hge_sq) (by simp [hnx])
        · exact ⟨y, rfl⟩
      have h := hchk (b ^ 2) le_rfl
      rw [hy, Option.elim_some] at h
      have hylb := commaSeq?_ge_add_of_eq_some hb hy
      omega
  · rcases hsq : commaSeq? b s n with _ | y
    · trivial
    · rw [Option.elim_some]; exact hall n y hsq

private lemma leadingDigit_add_pow_sub_pow_eq {b m z : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (hz_lo : b ^ (m + 2) - b ^ 2 ≤ z) (hz_hi : z < b ^ (m + 2) + 2 * b ^ 2) :
    leadingDigit b (z + (b ^ (m + 3) - b ^ (m + 2))) = leadingDigit b z := by
  have hb_mul_bm1 : b * b ^ (m + 1) = b ^ (m + 2) := by rw [← pow_succ']
  have hb_mul_bm2 : b * b ^ (m + 2) = b ^ (m + 3) := by rw [← pow_succ']
  have hb2_le_bm1 : b ^ 2 ≤ b ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbm2_le_bm3 : b ^ (m + 2) ≤ b ^ (m + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2b2_lt_bm2 : 2 * b ^ 2 ≤ b ^ (m + 2) := by
    calc 2 * b ^ 2 ≤ b * b ^ 2 := Nat.mul_le_mul_right _ hb
      _ = b ^ 3 := by ring
      _ ≤ b ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbm1_le_z : (b - 1) * b ^ (m + 1) ≤ z := by
    have hexp : (b - 1) * b ^ (m + 1) + b ^ (m + 1) = b ^ (m + 2) := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega), hb_mul_bm1]
    omega
  rcases lt_or_ge z (b ^ (m + 2)) with hzlt | hzge
  · have hld1 : leadingDigit b z = b - 1 :=
      leadingDigit_eq_of_le_of_lt (k := m + 1) hb (by omega) (by omega) hbm1_le_z
        (by rw [Nat.sub_add_cancel (by omega), hb_mul_bm1]; exact hzlt)
    have hshift_lo : (b - 1) * b ^ (m + 2) ≤ z + (b ^ (m + 3) - b ^ (m + 2)) := by
      have hexp : (b - 1) * b ^ (m + 2) + b ^ (m + 2) = b ^ (m + 3) := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega), hb_mul_bm2]
      omega
    have hshift_hi : z + (b ^ (m + 3) - b ^ (m + 2)) < b * b ^ (m + 2) := by
      rw [hb_mul_bm2]; omega
    rw [hld1, leadingDigit_eq_of_le_of_lt (k := m + 2) hb (by omega) (by omega) hshift_lo
      (by rw [Nat.sub_add_cancel (by omega)]; exact hshift_hi)]
  · have hld1 : leadingDigit b z = 1 :=
      leadingDigit_eq_of_le_of_lt (k := m + 2) hb le_rfl (by omega)
        (by simpa using hzge) (by omega)
    have hshift_lo : 1 * b ^ (m + 3) ≤ z + (b ^ (m + 3) - b ^ (m + 2)) := by omega
    have hshift_hi : z + (b ^ (m + 3) - b ^ (m + 2)) < (1 + 1) * b ^ (m + 3) := by omega
    rw [hld1, leadingDigit_eq_of_le_of_lt (k := m + 3) hb le_rfl (by omega) hshift_lo hshift_hi]

/-- Translation by `Δ = b ^ (m + 3) - b ^ (m + 2)` commutes with `commaSuccessor? b` on the
boundary transition band `[b ^ (m + 2) - b ^ 2, b ^ (m + 2) + b ^ 2 - 1]`. -/
theorem commaSuccessor?_add_pow_sub_pow {b m k : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (hk_lo : b ^ (m + 2) - b ^ 2 ≤ k) (hk_hi : k ≤ b ^ (m + 2) + b ^ 2 - 1) :
    commaSuccessor? b (k + (b ^ (m + 3) - b ^ (m + 2))) =
      (commaSuccessor? b k).map (· + (b ^ (m + 3) - b ^ (m + 2))) := by
  set Δ := b ^ (m + 3) - b ^ (m + 2)
  have hb_dvd_Δ : b ∣ Δ := by
    have h1 : b ∣ b ^ (m + 2) := dvd_pow_self b (by omega)
    have h2 : b ∣ b ^ (m + 3) := dvd_pow_self b (by omega)
    exact Nat.dvd_sub h2 h1
  have hmod_Δ : (k + Δ) % b = k % b := by
    obtain ⟨q, hq⟩ := hb_dvd_Δ
    rw [hq, mul_comm b q, Nat.add_mul_mod_self_right]
  have h2b2_le : 2 * b ^ 2 ≤ b ^ (m + 2) := by
    calc 2 * b ^ 2 ≤ b * b ^ 2 := Nat.mul_le_mul_right _ hb
      _ = b ^ 3 := by ring
      _ ≤ b ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hk1 : 1 ≤ k := by have : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega); omega
  have hchildren : commaChildren b (k + Δ) = (commaChildren b k).image (· + Δ) := by
    ext y
    simp only [mem_commaChildren_iff, isCommaChild_iff, commaPair_def, Finset.mem_image]
    constructor
    · rintro ⟨_, hy1, hy_eq⟩
      have he_bound : (k % b) * b + leadingDigit b y < b ^ 2 := by
        have hkm : k % b ≤ b - 1 := by have := Nat.mod_lt k (by omega : 0 < b); omega
        have hld : leadingDigit b y ≤ b - 1 := by
          have := leadingDigit_lt hb hy1; omega
        calc (k % b) * b + leadingDigit b y
            ≤ (b - 1) * b + (b - 1) := Nat.add_le_add (Nat.mul_le_mul_right b hkm) hld
          _ < b * b := by
              rcases b with _ | b'
              · omega
              · simp only [Nat.add_sub_cancel]; ring_nf; omega
          _ = b ^ 2 := (sq b).symm
      have hy_decomp : y = k + ((k % b) * b + leadingDigit b y) + Δ := by
        rw [hmod_Δ] at hy_eq; omega
      have hld_y : leadingDigit b y = leadingDigit b (k + ((k % b) * b + leadingDigit b y)) := by
        conv_lhs => rw [hy_decomp]
        exact leadingDigit_add_pow_sub_pow_eq hb hm (by omega) (by omega)
      refine ⟨k + ((k % b) * b + leadingDigit b y),
        ⟨hk1, by omega, by rw [← hld_y]⟩, hy_decomp.symm⟩
    · rintro ⟨z, ⟨_, hz1, hz_eq⟩, rfl⟩
      have he_bound : (k % b) * b + leadingDigit b z < b ^ 2 := by
        have hkm : k % b ≤ b - 1 := by have := Nat.mod_lt k (by omega : 0 < b); omega
        have hld : leadingDigit b z ≤ b - 1 := by
          have := leadingDigit_lt hb hz1; omega
        calc (k % b) * b + leadingDigit b z
            ≤ (b - 1) * b + (b - 1) := Nat.add_le_add (Nat.mul_le_mul_right b hkm) hld
          _ < b * b := by
              rcases b with _ | b'
              · omega
              · simp only [Nat.add_sub_cancel]; ring_nf; omega
          _ = b ^ 2 := (sq b).symm
      have hz_decomp : z = k + ((k % b) * b + leadingDigit b z) := by omega
      have hld_z : leadingDigit b (z + Δ) = leadingDigit b z := by
        rw [hz_decomp]
        exact leadingDigit_add_pow_sub_pow_eq hb hm (by omega) (by omega)
      refine ⟨by omega, by omega, ?_⟩
      rw [hmod_Δ, hld_z]
      omega
  rw [commaSuccessor?_def, commaSuccessor?_def, hchildren]
  rcases (commaChildren b k).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · simp only [hne, hne.image, ↓reduceDIte, Option.map_some, Option.some.injEq]
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ hne))
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have := Finset.min'_le _ x hx
      omega

/-- Step invariance `commaBoundaryDeaths b (m + 1) = commaBoundaryDeaths b m` for `m ≥ 1, b ≥ 2`. -/
theorem commaBoundaryDeaths_succ {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    commaBoundaryDeaths b (m + 1) = commaBoundaryDeaths b m := by
  set Δ := b ^ (m + 3) - b ^ (m + 2)
  have hb2_le_m2 : b ^ 2 ≤ b ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm2_le_m3 : b ^ (m + 2) ≤ b ^ (m + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub_eq : b ^ (m + 3) - b ^ 2 = (b ^ (m + 2) - b ^ 2) + Δ := by omega
  have htop_eq : b ^ (m + 3) = b ^ (m + 2) + Δ := by omega
  have hprefix : ∀ s ∈ Finset.Ico (b ^ (m + 2) - b ^ 2) (b ^ (m + 2)), ∀ n,
      (∀ k ≤ n, ∀ x, commaSeq? b s k = some x → x < b ^ (m + 2)) →
      (commaSeq? b s n = none ∧ commaSeq? b (s + Δ) n = none) ∨
        ∃ x, commaSeq? b s n = some x ∧ commaSeq? b (s + Δ) n = some (x + Δ) := by
    intro s hs n
    obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Ico.mp hs
    induction n with
    | zero => intro _; exact Or.inr ⟨s, rfl, rfl⟩
    | succ r ih =>
      intro hall
      rcases ih (fun k hk x hx ↦ hall k (by omega) x hx) with ⟨hnone1, hnone2⟩ | ⟨x, hx1, hx2⟩
      · exact Or.inl ⟨by simp [hnone1], by simp [hnone2]⟩
      · have hxlt : x < b ^ (m + 2) := hall r (by omega) x hx1
        have hx_lo : b ^ (m + 2) - b ^ 2 ≤ x :=
          hs_lo.trans (by have := commaSeq?_ge_add_of_eq_some hb hx1; omega)
        have hx_hi : x ≤ b ^ (m + 2) + b ^ 2 - 1 := by omega
        have hstep := commaSuccessor?_add_pow_sub_pow hb hm hx_lo hx_hi
        rw [commaSeq?_succ, hx1, Option.bind_some, commaSeq?_succ, hx2, Option.bind_some, hstep]
        rcases commaSuccessor? b x with _ | y
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨y, rfl, rfl⟩
  have hprefix_shift : ∀ s ∈ Finset.Ico (b ^ (m + 2) - b ^ 2) (b ^ (m + 2)), ∀ n,
      (∀ k ≤ n, ∀ y, commaSeq? b (s + Δ) k = some y → y < b ^ (m + 3)) →
      (commaSeq? b s n = none ∧ commaSeq? b (s + Δ) n = none) ∨
        ∃ x, commaSeq? b s n = some x ∧ commaSeq? b (s + Δ) n = some (x + Δ) := by
    intro s hs n
    obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Ico.mp hs
    induction n with
    | zero => intro _; exact Or.inr ⟨s, rfl, rfl⟩
    | succ r ih =>
      intro hall
      rcases ih (fun k hk y hy ↦ hall k (by omega) y hy) with ⟨hnone1, hnone2⟩ | ⟨x, hx1, hx2⟩
      · exact Or.inl ⟨by simp [hnone1], by simp [hnone2]⟩
      · have hylt : x + Δ < b ^ (m + 3) := hall r (by omega) (x + Δ) hx2
        have hxlt : x < b ^ (m + 2) := by omega
        have hx_lo : b ^ (m + 2) - b ^ 2 ≤ x :=
          hs_lo.trans (by have := commaSeq?_ge_add_of_eq_some hb hx1; omega)
        have hx_hi : x ≤ b ^ (m + 2) + b ^ 2 - 1 := by omega
        have hstep := commaSuccessor?_add_pow_sub_pow hb hm hx_lo hx_hi
        rw [commaSeq?_succ, hx1, Option.bind_some, commaSeq?_succ, hx2, Option.bind_some, hstep]
        rcases commaSuccessor? b x with _ | y
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨y, rfl, rfl⟩
  have hdef1 : commaBoundaryDeaths b (m + 1) =
      (@Finset.filter ℕ
        (fun s ↦ ∀ n ≤ b ^ 2, Option.elim (commaSeq? b s n) True (· < b ^ (m + 3)))
        (Classical.decPred _) (Finset.Ico (b ^ (m + 3) - b ^ 2) (b ^ (m + 3)))).card := by
    rw [commaBoundaryDeaths_def, show m + 1 + 2 = m + 3 by omega]
  have hiff3 : ∀ s ∈ Finset.Ico (b ^ (m + 3) - b ^ 2) (b ^ (m + 3)),
      (∀ n ≤ b ^ 2, Option.elim (commaSeq? b s n) True (· < b ^ (m + 3))) ↔
        ∀ n x, commaSeq? b s n = some x → x < b ^ (m + 3) := by
    intro s hs
    have hs1 : s ∈ Finset.Ico (b ^ (m + 1 + 2) - b ^ 2) (b ^ (m + 1 + 2)) := by
      rwa [show m + 1 + 2 = m + 3 by omega]
    simpa [show m + 1 + 2 = m + 3 by omega] using
      mem_filter_commaBoundaryDeaths_iff hb (by omega : 1 ≤ m + 1) hs1
  rw [hdef1, commaBoundaryDeaths_def]
  let instDec3 : DecidablePred
      (fun s ↦ ∀ n ≤ b ^ 2, Option.elim (commaSeq? b s n) True (· < b ^ (m + 3))) :=
    Classical.decPred _
  let instDec2 : DecidablePred
      (fun s ↦ ∀ n ≤ b ^ 2, Option.elim (commaSeq? b s n) True (· < b ^ (m + 2))) :=
    Classical.decPred _
  refine Finset.card_bij (fun s _ ↦ s - Δ) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨hs_mem, hs_chk⟩ := hs
    obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Ico.mp hs_mem
    have hs_mem' : s - Δ ∈ Finset.Ico (b ^ (m + 2) - b ^ 2) (b ^ (m + 2)) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    refine ⟨hs_mem', (mem_filter_commaBoundaryDeaths_iff hb hm hs_mem').mpr ?_⟩
    have hall := (hiff3 s hs_mem).mp hs_chk
    have hs_eq : s - Δ + Δ = s := by omega
    intro n x hnx
    rcases hprefix_shift (s - Δ) hs_mem' n (fun k _ y hy ↦ hall k y (hs_eq ▸ hy)) with
      ⟨hnone, _⟩ | ⟨x', hx1, hx2⟩
    · simp [hnone] at hnx
    · rw [hx1, Option.some.injEq] at hnx
      subst hnx
      have hylt := hall n (x' + Δ) (hs_eq ▸ hx2)
      omega
  · intro s₁ hs₁ s₂ hs₂ h
    have hs₁_lo : b ^ (m + 3) - b ^ 2 ≤ s₁ :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hs₁).1).1
    have hs₂_lo : b ^ (m + 3) - b ^ 2 ≤ s₂ :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hs₂).1).1
    omega
  · intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨ht_mem, ht_chk⟩ := ht
    obtain ⟨ht_lo, ht_hi⟩ := Finset.mem_Ico.mp ht_mem
    refine ⟨t + Δ, ?_, by omega⟩
    have hs_mem : t + Δ ∈ Finset.Ico (b ^ (m + 3) - b ^ 2) (b ^ (m + 3)) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [Finset.mem_filter]
    refine ⟨hs_mem, (hiff3 (t + Δ) hs_mem).mpr ?_⟩
    have hall := (mem_filter_commaBoundaryDeaths_iff hb hm ht_mem).mp ht_chk
    intro n y hny
    rcases hprefix t ht_mem n (fun k _ x hx ↦ hall k x hx) with ⟨_, hnone⟩ | ⟨x, hx1, hx2⟩
    · simp [hnone] at hny
    · rw [hx2, Option.some.injEq] at hny
      subst hny
      have hxlt := hall n x hx1
      omega

/-- `m`-invariance: `commaBoundaryDeaths b m = commaBoundaryDeaths b 1` for all `m ≥ 1, b ≥ 2`. -/
theorem commaBoundaryDeaths_eq_one {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    commaBoundaryDeaths b m = commaBoundaryDeaths b 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => simp
  | succ r ih =>
    rw [show 1 + (r + 1) = (1 + r) + 1 by omega, commaBoundaryDeaths_succ hb (by omega), ih]

/-- Counterexample at `b = 3, m = 2` showing that digit-concatenation notation `(b - 1)^{m+2}`
(`= 2222_3 = 80`) differs from literal exponentiation `(b - 1) ^ (m + 2) = 16 < 72 = 3 ^ 4 - 3 ^ 2`.
-/
theorem counterexample_range_power_notation :
    (3 - 1) ^ (2 + 2) < 3 ^ (2 + 2) - 3 ^ 2 := by
  decide

/-! ### Section 7 (Conjecture 7.1): Dynamical invariant and triangular-difference formula -/

/-- The `k`-th triangular number `T(k) = k * (k + 1) / 2`. -/
def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

theorem triangular_def (k : ℕ) : triangular k = k * (k + 1) / 2 := rfl

@[simp, grind =] theorem triangular_zero : triangular 0 = 0 := rfl

@[simp, grind =] theorem triangular_one : triangular 1 = 1 := rfl

/-- Twice the `k`-th triangular number equals `k * (k + 1)`. -/
theorem two_mul_triangular (k : ℕ) : 2 * triangular k = k * (k + 1) := by
  rw [triangular, Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd]

private lemma triangular_succ (k : ℕ) : triangular (k + 1) = triangular k + (k + 1) := by
  have h1 := two_mul_triangular (k + 1)
  have h2 := two_mul_triangular k
  have hring : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

/-- The triangular-number sequence `k ↦ T(k)` is strictly monotone. -/
theorem triangular_strictMono : StrictMono triangular :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [triangular_succ]; omega

/-- Number of representations `m = T(d + n) - T(n)` with `d ≥ 1` and `n ≥ 1`. -/
def triangularDiffCount (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun p ↦ triangular (p.1 + p.2) = triangular p.2 + m)).card

theorem triangularDiffCount_def (m : ℕ) :
    triangularDiffCount m =
      ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
        (fun p ↦ triangular (p.1 + p.2) = triangular p.2 + m)).card := rfl

@[simp, grind =] theorem triangularDiffCount_zero : triangularDiffCount 0 = 0 := by decide

@[simp, grind =] theorem triangularDiffCount_one : triangularDiffCount 1 = 0 := by decide

@[simp, grind =] theorem triangularDiffCount_two : triangularDiffCount 2 = 1 := by decide

/-- Equivalence between `T(a + b) = T(b) + m` and the divisor factorization
`a * (2 * b + a + 1) = 2 * m`. -/
theorem triangular_add_eq_iff (a b m : ℕ) :
    triangular (a + b) = triangular b + m ↔ a * (2 * b + a + 1) = 2 * m := by
  have h1 := two_mul_triangular (a + b)
  have h2 := two_mul_triangular b
  have hring : (a + b) * (a + b + 1) = b * (b + 1) + a * (2 * b + a + 1) := by ring
  omega

/-- Twice `n * (n + 3) / 2` equals `n * (n + 3)`. -/
theorem two_mul_tri_shift (n : ℕ) : 2 * (n * (n + 3) / 2) = n * (n + 3) :=
  Nat.mul_div_cancel' (by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (2 * k + 3), by rw [hk]; ring⟩
    · exact ⟨(2 * k + 1) * (k + 2), by rw [hk]; ring⟩)

/-- Two-digit boundary coordinate `(b - 1) * b ^ 2 + x * b + y` in `[b ^ 3 - b ^ 2, b ^ 3)`. -/
def boundaryCoord (b x y : ℕ) : ℕ := (b - 1) * b ^ 2 + x * b + y

/-- Dynamical invariant `J(x, y) = x + (y + 1) * (y + 2) / 2` on `{0, …, b - 1} ^ 2`. -/
def boundaryInvariant (x y : ℕ) : ℕ := x + (y + 1) * (y + 2) / 2

private lemma boundaryInvariant_eq_add_triangular (x y : ℕ) :
    boundaryInvariant x y = x + triangular (y + 1) := rfl

private lemma boundaryInvariant_step {x y : ℕ} (hy : 1 ≤ y) :
    boundaryInvariant (x + y + 1) (y - 1) = boundaryInvariant x y := by
  rw [boundaryInvariant_eq_add_triangular, boundaryInvariant_eq_add_triangular,
    show y - 1 + 1 = y by omega, triangular_succ]
  omega

private lemma pow_three_sub_pow_two {b : ℕ} (hb : 2 ≤ b) : b ^ 3 - b ^ 2 = (b - 1) * b ^ 2 := by
  have : (b - 1) * b ^ 2 + b ^ 2 = b ^ 3 := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega)]; ring
  omega

private lemma boundaryCoord_mem_Ico {b x y : ℕ} (hb : 2 ≤ b) (hx : x < b) (hy : y < b) :
    boundaryCoord b x y ∈ Finset.Ico (b ^ 3 - b ^ 2) (b ^ 3) := by
  have hsub := pow_three_sub_pow_two hb
  have hb23 : b ^ 2 ≤ b ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * b + y < b ^ 2 := by nlinarith
  exact Finset.mem_Ico.mpr ⟨by rw [boundaryCoord, hsub]; omega, by rw [boundaryCoord]; omega⟩

private lemma commaChildren_boundaryCoord_lt {b x y e : ℕ} (hb : 2 ≤ b) (hx : x < b) (hy : y < b)
    (he1 : 1 ≤ e) (heb : e < b) :
    (b - 1) * b ^ 2 < boundaryCoord b x y + (boundaryCoord b x y % b) * b + e ∧
      boundaryCoord b x y + (boundaryCoord b x y % b) * b + e < 2 * b ^ 3 := by
  have hmod : boundaryCoord b x y % b = y := by
    rw [boundaryCoord, show (b - 1) * b ^ 2 + x * b + y = y + ((b - 1) * b + x) * b by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  rw [hmod, boundaryCoord]
  have hb23 : b ^ 2 ≤ b ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hb3 : b ^ 3 = (b - 1) * b ^ 2 + b ^ 2 := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega)]; ring
  have hquad : (x + y) * b + (y + e) < b ^ 3 := by
    have hxy_le : x + y ≤ 2 * b - 2 := by omega
    have hye_le : y + e ≤ 2 * b - 2 := by omega
    have h1 : (x + y) * b + (y + e) ≤ (2 * b - 2) * b + (2 * b - 2) :=
      Nat.add_le_add (Nat.mul_le_mul_right b hxy_le) hye_le
    have h2b : 2 * b - 2 + 2 = 2 * b := by omega
    have hmul2 : (2 * b - 2) * b + 2 * b = 2 * b ^ 2 := by
      calc (2 * b - 2) * b + 2 * b = (2 * b - 2 + 2) * b := by ring
        _ = 2 * b * b := by rw [h2b]
        _ = 2 * b ^ 2 := by ring
    have h2b2_le_b3 : 2 * b ^ 2 ≤ b ^ 3 := by
      calc 2 * b ^ 2 ≤ b * b ^ 2 := Nat.mul_le_mul_right _ hb
        _ = b ^ 3 := by ring
    omega
  have hlin : x * b + y + y * b + e = (x + y) * b + (y + e) := by ring
  refine ⟨by omega, by omega⟩

private lemma commaSuccessor?_boundaryCoord_cases {b x y : ℕ}
    (hb : 2 ≤ b) (hx : x < b) (hy : y < b) :
    (y = 0 ∧ commaSuccessor? b (boundaryCoord b x y) = some (boundaryCoord b x (b - 1))) ∨
    (1 ≤ y ∧ x + y ≤ b - 2 ∧
      commaSuccessor? b (boundaryCoord b x y) = some (boundaryCoord b (x + y + 1) (y - 1))) ∨
    (1 ≤ x ∧ x ≤ b - 2 ∧ x + y = b - 1 ∧
      commaSuccessor? b (boundaryCoord b x y) = none) ∨
    (((x = 0 ∧ y = b - 1) ∨ (1 ≤ y ∧ b ≤ x + y)) ∧
      ∃ z, commaSuccessor? b (boundaryCoord b x y) = some z ∧ b ^ 3 ≤ z) := by
  set s := boundaryCoord b x y
  have hs1 : 1 ≤ s := by
    have hb2_pos : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
    have hmul_pos : 1 ≤ (b - 1) * b ^ 2 := Nat.mul_pos (by omega) hb2_pos
    rw [show s = (b - 1) * b ^ 2 + x * b + y from rfl]; omega
  have hsmod : s % b = y := by
    rw [show s = y + ((b - 1) * b + x) * b by
        rw [show s = boundaryCoord b x y from rfl, boundaryCoord]; ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  have hb3 : b ^ 3 = (b - 1) * b ^ 2 + b ^ 2 := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega)]; ring
  have hld_cand : ∀ e, 1 ≤ e → e < b →
      leadingDigit b (s + y * b + e) =
        if (x + y) * b + (y + e) < b ^ 2 then b - 1 else 1 := by
    intro e he1 heb
    obtain ⟨hlo, hhi⟩ := commaChildren_boundaryCoord_lt hb hx hy he1 heb
    rw [hsmod] at hlo hhi
    have heq : s + y * b + e = (b - 1) * b ^ 2 + ((x + y) * b + (y + e)) := by
      rw [show s = boundaryCoord b x y from rfl, boundaryCoord]; ring
    split_ifs with hlt
    · exact leadingDigit_eq_of_le_of_lt (k := 2) hb (by omega) (by omega)
        (by omega) (by rw [Nat.sub_add_cancel (by omega), show b * b ^ 2 = b ^ 3 by ring]; omega)
    · exact leadingDigit_eq_of_le_of_lt (k := 3) hb le_rfl (by omega)
        (by rw [hb3]; omega) (by simpa using hhi)
  have hb2_sq : b ^ 2 = b * b := sq b
  have hb_sub1 : (b - 1) * b + b = b ^ 2 := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega)]; ring
  have hb_sub : (b - 2) * b + 2 * b = b ^ 2 := by
    have h2b : b - 2 + 2 = b := by omega
    calc (b - 2) * b + 2 * b = (b - 2 + 2) * b := by ring
      _ = b * b := by rw [h2b]
      _ = b ^ 2 := hb2_sq.symm
  by_cases hy0 : y = 0
  · subst hy0
    refine Or.inl ⟨rfl, ?_⟩
    have hstep : boundaryCoord b x (b - 1) = s + 0 * b + (b - 1) := by
      rw [show s = boundaryCoord b x 0 from rfl, boundaryCoord, boundaryCoord]; ring
    have hxb : x * b ≤ (b - 1) * b := Nat.mul_le_mul_right b (by omega)
    have hlt0 : (x + 0) * b + (0 + (b - 1)) < b ^ 2 := by
      rw [add_zero, zero_add]; omega
    have hchild : IsCommaChild b s (boundaryCoord b x (b - 1)) := by
      refine ⟨hs1, ?_, ?_⟩
      · have hb2_pos : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
        have hmul_pos : 1 ≤ (b - 1) * b ^ 2 := Nat.mul_pos (by omega) hb2_pos
        rw [boundaryCoord]; omega
      · rw [commaPair_def, hsmod, hstep, hld_cand (b - 1) (by omega) (by omega),
          ite_eq_left_iff.mpr (fun hnot ↦ absurd hlt0 hnot), add_assoc]
    rw [commaSuccessor?_eq_some_iff, isCommaSuccessor_iff]
    refine ⟨hchild, fun m hm ↦ ?_⟩
    have hmeq : m = s + 0 * b + leadingDigit b m := by
      simpa [commaPair_def, hsmod, add_assoc] using hm.2.2
    have hld_m := hld_cand (leadingDigit b m)
      (one_le_leadingDigit hb hm.2.1) (leadingDigit_lt hb hm.2.1)
    have hld_lt : leadingDigit b m < b := leadingDigit_lt hb hm.2.1
    rw [← hmeq] at hld_m
    split_ifs at hld_m with hlt
    · omega
    · exfalso; omega
  · have hy1 : 1 ≤ y := by omega
    by_cases hxy_le : x + y ≤ b - 2
    · have hxy_prod : (x + y) * b ≤ (b - 2) * b := Nat.mul_le_mul_right b hxy_le
      refine Or.inr (Or.inl ⟨hy1, hxy_le, ?_⟩)
      have hstep : boundaryCoord b (x + y + 1) (y - 1) = s + y * b + (b - 1) := by
        rw [show s = boundaryCoord b x y from rfl, boundaryCoord, boundaryCoord]
        have : y - 1 + 1 = y := by omega
        nlinarith
      have hchild : IsCommaChild b s (boundaryCoord b (x + y + 1) (y - 1)) := by
        refine ⟨hs1, ?_, ?_⟩
        · have hb2_pos : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
          have hmul_pos : 1 ≤ (b - 1) * b ^ 2 := Nat.mul_pos (by omega) hb2_pos
          rw [boundaryCoord]; omega
        · rw [commaPair_def, hsmod, hstep, hld_cand (b - 1) (by omega) (by omega),
            ite_eq_left_iff.mpr (fun hnot ↦ by omega), add_assoc]
      rw [commaSuccessor?_eq_some_iff, isCommaSuccessor_iff]
      refine ⟨hchild, fun m hm ↦ ?_⟩
      have hmeq : m = s + y * b + leadingDigit b m := by
        simpa [commaPair_def, hsmod, add_assoc] using hm.2.2
      have hld_m := hld_cand (leadingDigit b m)
        (one_le_leadingDigit hb hm.2.1) (leadingDigit_lt hb hm.2.1)
      have hld_lt : leadingDigit b m < b := leadingDigit_lt hb hm.2.1
      rw [← hmeq] at hld_m
      split_ifs at hld_m with hlt
      · omega
      · exfalso; omega
    · by_cases hxy_eq : x + y = b - 1 ∧ 1 ≤ x
      · have hxy_prod : (x + y) * b = (b - 1) * b := by rw [hxy_eq.1]
        refine Or.inr (Or.inr (Or.inl ⟨hxy_eq.2, by omega, hxy_eq.1, ?_⟩))
        rw [commaSuccessor?_eq_none_iff]
        intro m hm
        have hmeq : m = s + y * b + leadingDigit b m := by
          simpa [commaPair_def, hsmod, add_assoc] using hm.2.2
        have hld_m := hld_cand (leadingDigit b m)
          (one_le_leadingDigit hb hm.2.1) (leadingDigit_lt hb hm.2.1)
        have hld1_m : 1 ≤ leadingDigit b m := one_le_leadingDigit hb hm.2.1
        have hld_lt : leadingDigit b m < b := leadingDigit_lt hb hm.2.1
        rw [← hmeq] at hld_m
        split_ifs at hld_m with hlt <;> omega
      · have hesc : (x = 0 ∧ y = b - 1) ∨ (1 ≤ y ∧ b ≤ x + y) := by omega
        have hge_b2 : b ^ 2 ≤ (x + y) * b + (y + 1) := by
          rcases hesc with ⟨rfl, rfl⟩ | ⟨_, hge⟩
          · simp only [zero_add]; omega
          · have hmul : b ^ 2 ≤ (x + y) * b := by
              rw [hb2_sq]; exact Nat.mul_le_mul_right b hge
            omega
        refine Or.inr (Or.inr (Or.inr ⟨hesc, s + y * b + 1, ?_, ?_⟩))
        · have hchild : IsCommaChild b s (s + y * b + 1) := by
            refine ⟨hs1, by omega, ?_⟩
            rw [commaPair_def, hsmod, hld_cand 1 le_rfl (by omega),
              ite_eq_right_iff.mpr (fun hlt ↦ by omega), add_assoc]
          rw [commaSuccessor?_eq_some_iff, isCommaSuccessor_iff]
          refine ⟨hchild, fun m hm ↦ ?_⟩
          have hmeq : m = s + y * b + leadingDigit b m := by
            simpa [commaPair_def, hsmod, add_assoc] using hm.2.2
          have hld_m := hld_cand (leadingDigit b m)
            (one_le_leadingDigit hb hm.2.1) (leadingDigit_lt hb hm.2.1)
          have hld1_m : 1 ≤ leadingDigit b m := one_le_leadingDigit hb hm.2.1
          rw [← hmeq] at hld_m
          split_ifs at hld_m with hlt
          · exfalso; omega
          · omega
        · have hlin : x * b + y + y * b + 1 = (x + y) * b + (y + 1) := by ring
          rw [show s = boundaryCoord b x y from rfl, boundaryCoord, hb3]; omega

private lemma dies_boundaryCoord_iff {b x y : ℕ} (hb : 2 ≤ b) (hx : x < b) (hy : y < b) :
    (∀ n z, commaSeq? b (boundaryCoord b x y) n = some z → z < b ^ 3) ↔
      ∃ n' ∈ Finset.Icc 1 (b - 2), ∃ d ∈ Finset.Icc 1 b,
        x + triangular (n' + d) - triangular n' = b ∧ y = n' + d - 1 := by
  constructor
  · intro hall
    have hrec : ∀ k x₀ y₀, x₀ < b → y₀ < b →
        (∀ n z, commaSeq? b (boundaryCoord b x₀ y₀) n = some z → z < b ^ 3) →
        y₀ ≤ k →
        ∃ x_s y_s, 1 ≤ x_s ∧ x_s ≤ b - 2 ∧ x_s + y_s = b - 1 ∧ y_s ≤ y₀ ∧
          boundaryInvariant x₀ y₀ = boundaryInvariant x_s y_s := by
      intro k
      induction k with
      | zero =>
        intro x₀ y₀ hx₀ hy₀ hall₀ hy_le
        obtain rfl : y₀ = 0 := by omega
        rcases commaSuccessor?_boundaryCoord_cases hb hx₀ hy₀ with
          ⟨_, hstep0⟩ | ⟨hy1, _, _⟩ | ⟨_, _, hxy, _⟩ | ⟨hesc, _⟩
        · have h1 : commaSeq? b (boundaryCoord b x₀ 0) 1 = some (boundaryCoord b x₀ (b - 1)) := by
            simpa [commaSeq?_one] using hstep0
          rcases commaSuccessor?_boundaryCoord_cases hb hx₀ (by omega : b - 1 < b) with
            ⟨hb0, _⟩ | ⟨_, hxy_le, _⟩ | ⟨_, _, hxy_eq, _⟩ | ⟨_, z, hz_succ, hz_ge⟩
          · omega
          · omega
          · omega
          · exfalso
            have h2 : commaSeq? b (boundaryCoord b x₀ 0) 2 = some z := by
              rw [commaSeq?_succ, h1, Option.bind_some]; exact hz_succ
            have := hall₀ 2 z h2; omega
        · omega
        · omega
        · omega
      | succ r ih =>
        intro x₀ y₀ hx₀ hy₀ hall₀ hy_le
        rcases commaSuccessor?_boundaryCoord_cases hb hx₀ hy₀ with
          ⟨rfl, hstep0⟩ | ⟨hy1, hxy_le, hstep⟩ | ⟨hx1, hx_le, hxy_eq, _⟩ | ⟨_, z, hz_succ, hz_ge⟩
        · exact ih x₀ 0 hx₀ hy₀ hall₀ (Nat.zero_le r)
        · have h1 : commaSeq? b (boundaryCoord b x₀ y₀) 1 =
              some (boundaryCoord b (x₀ + y₀ + 1) (y₀ - 1)) := by
            simpa [commaSeq?_one] using hstep
          have hall₁ : ∀ n z, commaSeq? b (boundaryCoord b (x₀ + y₀ + 1) (y₀ - 1)) n = some z →
              z < b ^ 3 := fun n z hnz ↦ by
            apply hall₀ (n + 1) z
            rw [show n + 1 = 1 + n by omega, commaSeq?_add h1]; exact hnz
          obtain ⟨x_s, y_s, hxs1, hxs_le, hxsys, hys_le, hinv⟩ :=
            ih (x₀ + y₀ + 1) (y₀ - 1) (by omega) (by omega) hall₁ (by omega)
          exact ⟨x_s, y_s, hxs1, hxs_le, hxsys, by omega,
            (boundaryInvariant_step hy1).symm.trans hinv⟩
        · exact ⟨x₀, y₀, hx1, hx_le, hxy_eq, le_rfl, rfl⟩
        · exfalso
          have h1 : commaSeq? b (boundaryCoord b x₀ y₀) 1 = some z := by
            simpa [commaSeq?_one] using hz_succ
          have := hall₀ 1 z h1; omega
    obtain ⟨x_s, y_s, hxs1, hxs_le, hxsys, hys_le, hinv⟩ := hrec y x y hx hy hall le_rfl
    refine ⟨y_s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      y - y_s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, by omega⟩
    rw [boundaryInvariant_eq_add_triangular, boundaryInvariant_eq_add_triangular,
      triangular_succ y_s] at hinv
    rw [show y_s + (y - y_s + 1) = y + 1 by omega]
    omega
  · rintro ⟨n', hn', d, hd, htri, rfl⟩
    obtain ⟨hn'1, hn'b⟩ := Finset.mem_Icc.mp hn'
    obtain ⟨hd1, hdb⟩ := Finset.mem_Icc.mp hd
    have hn'1_le_b : n' + 1 ≤ b := by omega
    have hb_sub_n : (b - (n' + 1)) + (n' + 1) = b := Nat.sub_add_cancel hn'1_le_b
    have hwalk : ∀ t ≤ d - 1, ∀ x₀ y₀, x₀ < b → y₀ < b →
        y₀ = n' + t → boundaryInvariant x₀ y₀ = boundaryInvariant (b - (n' + 1)) n' →
        ∀ n z, commaSeq? b (boundaryCoord b x₀ y₀) n = some z → z < b ^ 3 := by
      intro t
      induction t with
      | zero =>
        intro _ x₀ y₀ hx₀ hy₀ hy₀_eq hinv
        have hy₀_n' : y₀ = n' := by simpa using hy₀_eq
        rw [hy₀_n'] at hy₀ hinv ⊢
        have hx₀_eq : x₀ = b - (n' + 1) := by
          rw [boundaryInvariant_eq_add_triangular, boundaryInvariant_eq_add_triangular] at hinv
          omega
        rw [hx₀_eq] at hx₀ ⊢
        rcases commaSuccessor?_boundaryCoord_cases hb hx₀ hy₀ with
          ⟨hn'0, _⟩ | ⟨_, hxy_le, _⟩ | ⟨_, _, _, hnone⟩ | ⟨hesc, _⟩
        · omega
        · omega
        · have h1 : commaSeq? b (boundaryCoord b (b - (n' + 1)) n') 1 = none := by
            rw [commaSeq?_succ, commaSeq?_zero, Option.bind_some, hnone]
          intro n z hnz
          rcases n with _ | m
          · simp only [commaSeq?_zero, Option.some.injEq] at hnz
            subst hnz
            exact (Finset.mem_Ico.mp (boundaryCoord_mem_Ico hb hx₀ hy₀)).2
          · have hnone_n := commaSeq?_eq_none_of_eq_none h1 (by omega : 1 ≤ m + 1)
            rw [hnone_n] at hnz
            simp at hnz
        · omega
      | succ r ih =>
        intro ht x₀ y₀ hx₀ hy₀ hy₀_eq hinv
        have hy₀_1 : 1 ≤ y₀ := by omega
        have hx₀_tri : x₀ + triangular (n' + r + 2) = (b - (n' + 1)) + triangular (n' + 1) := by
          rw [boundaryInvariant_eq_add_triangular, boundaryInvariant_eq_add_triangular,
            show y₀ + 1 = n' + r + 2 by omega] at hinv
          exact hinv
        have hsucc_tri : triangular (n' + r + 2) = triangular (n' + r + 1) + (n' + r + 2) := by
          rw [show n' + r + 2 = (n' + r + 1) + 1 by omega, triangular_succ]
        have hmon : triangular (n' + 1) ≤ triangular (n' + r + 1) :=
          triangular_strictMono.monotone (by omega)
        have hxy_le : x₀ + y₀ ≤ b - 2 := by omega
        rcases commaSuccessor?_boundaryCoord_cases hb hx₀ hy₀ with
          ⟨hy₀_0, _⟩ | ⟨_, _, hstep⟩ | ⟨_, _, hxy_eq, _⟩ | ⟨hesc, _⟩
        · omega
        · intro n z hnz
          rcases n with _ | m
          · simp only [commaSeq?_zero, Option.some.injEq] at hnz
            subst hnz
            exact (Finset.mem_Ico.mp (boundaryCoord_mem_Ico hb hx₀ hy₀)).2
          · have h1 : commaSeq? b (boundaryCoord b x₀ y₀) 1 =
                some (boundaryCoord b (x₀ + y₀ + 1) (y₀ - 1)) := by
              simpa [commaSeq?_one] using hstep
            rw [show m + 1 = 1 + m by omega, commaSeq?_add h1] at hnz
            exact ih (by omega) (x₀ + y₀ + 1) (y₀ - 1) (by omega) (by omega)
              (by omega) ((boundaryInvariant_step hy₀_1).trans hinv) m z hnz
        · omega
        · omega
    have hle_t : triangular n' ≤ triangular (n' + d) :=
      triangular_strictMono.monotone (by omega)
    have hle_xt : triangular n' ≤ x + triangular (n' + d) :=
      le_trans hle_t (Nat.le_add_left _ _)
    have htri_succ : triangular (n' + 1) = triangular n' + (n' + 1) := triangular_succ n'
    exact hwalk (d - 1) le_rfl x (n' + d - 1) hx hy (by omega)
      (by rw [boundaryInvariant_eq_add_triangular, boundaryInvariant_eq_add_triangular,
        show n' + d - 1 + 1 = n' + d by omega]; omega)

/-- Lower bounds on triangular differences `T(n' + d) - T(n')` for `n' ≥ 1` and `d ≥ 1`. -/
theorem triangular_sub_triangular_ge {n' d : ℕ} (hn' : 1 ≤ n') (hd : 1 ≤ d) :
    n' + d ≤ triangular (n' + d) - triangular n' ∧ 2 ≤ triangular (n' + d) - triangular n' := by
  have hle : triangular n' ≤ triangular (n' + d) :=
    triangular_strictMono.monotone (by omega)
  have heq : triangular (d + n') = triangular n' + (triangular (n' + d) - triangular n') := by
    rw [add_comm d n']; omega
  have hprod := (triangular_add_eq_iff d n' (triangular (n' + d) - triangular n')).mp heq
  have h1 : 2 * (n' + d) ≤ d * (2 * n' + d + 1) := by nlinarith
  have h2 : 4 ≤ d * (2 * n' + d + 1) := by nlinarith
  omega

/-- **Unconditional Proof of Conjecture 7.1**: for every base `b ≥ 2`, the
number of boundary deaths `commaBoundaryDeaths b 1` equals
`∑ m ∈ Finset.Icc 3 b, triangularDiffCount m`. -/
theorem commaBoundaryDeaths_one_eq_sum_Icc_three {b : ℕ} (hb : 2 ≤ b) :
    commaBoundaryDeaths b 1 = ∑ m ∈ Finset.Icc 3 b, triangularDiffCount m := by
  have hb3 := pow_three_sub_pow_two hb
  set S_coords := @Finset.filter ℕ
    (fun s ↦ ∀ n ≤ b ^ 2, Option.elim (commaSeq? b s n) True (· < b ^ 3))
    (Classical.decPred _) (Finset.Ico (b ^ 3 - b ^ 2) (b ^ 3))
  let instDec : DecidablePred
      (fun s ↦ ∀ n ≤ b ^ 2, Option.elim (commaSeq? b s n) True (· < b ^ 3)) :=
    Classical.decPred _
  set S_pairs := (Finset.Icc 1 (b - 2) ×ˢ Finset.Icc 1 b).filter
    (fun q ↦ triangular (q.1 + q.2) - triangular q.1 ≤ b)
  have hbij : S_pairs.card = S_coords.card := by
    refine Finset.card_bij
      (fun q _ ↦ boundaryCoord b (b - (triangular (q.1 + q.2) - triangular q.1)) (q.1 + q.2 - 1))
      ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq_mem, hle_b⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_mem
      obtain ⟨hn'1, hn'b⟩ := Finset.mem_Icc.mp hq1
      obtain ⟨hd1, hdb⟩ := Finset.mem_Icc.mp hq2
      obtain ⟨hsum_le, hge2⟩ := triangular_sub_triangular_ge hn'1 hd1
      have hx_lt : b - (triangular (q.1 + q.2) - triangular q.1) < b := by omega
      have hy_lt : q.1 + q.2 - 1 < b := by omega
      have hmem := boundaryCoord_mem_Ico hb hx_lt hy_lt
      refine Finset.mem_filter.mpr
        ⟨hmem, (mem_filter_commaBoundaryDeaths_iff hb le_rfl hmem).mpr ?_⟩
      exact (dies_boundaryCoord_iff hb hx_lt hy_lt).mpr ⟨q.1, hq1, q.2, hq2, by omega, rfl⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨hq₁_mem, hle₁⟩ := Finset.mem_filter.mp hq₁
      obtain ⟨hq₂_mem, hle₂⟩ := Finset.mem_filter.mp hq₂
      obtain ⟨hq₁_1, hq₁_2⟩ := Finset.mem_product.mp hq₁_mem
      obtain ⟨hq₂_1, hq₂_2⟩ := Finset.mem_product.mp hq₂_mem
      obtain ⟨h1_1, _⟩ := Finset.mem_Icc.mp hq₁_1
      obtain ⟨h1_2, _⟩ := Finset.mem_Icc.mp hq₁_2
      obtain ⟨h2_1, _⟩ := Finset.mem_Icc.mp hq₂_1
      obtain ⟨h2_2, _⟩ := Finset.mem_Icc.mp hq₂_2
      obtain ⟨hsum1, hge₁⟩ := triangular_sub_triangular_ge h1_1 h1_2
      obtain ⟨hsum2, hge₂⟩ := triangular_sub_triangular_ge h2_1 h2_2
      have hsub1 : boundaryCoord b (b - (triangular (q₁.1 + q₁.2) - triangular q₁.1))
          (q₁.1 + q₁.2 - 1) - (b - 1) * b ^ 2 =
          (q₁.1 + q₁.2 - 1) + (b - (triangular (q₁.1 + q₁.2) - triangular q₁.1)) * b := by
        rw [boundaryCoord]; ring_nf; omega
      have hsub2 : boundaryCoord b (b - (triangular (q₂.1 + q₂.2) - triangular q₂.1))
          (q₂.1 + q₂.2 - 1) - (b - 1) * b ^ 2 =
          (q₂.1 + q₂.2 - 1) + (b - (triangular (q₂.1 + q₂.2) - triangular q₂.1)) * b := by
        rw [boundaryCoord]; ring_nf; omega
      have hrem1 : (q₁.1 + q₁.2 - 1 + (b - (triangular (q₁.1 + q₁.2) - triangular q₁.1)) * b) % b =
          q₁.1 + q₁.2 - 1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hrem2 : (q₂.1 + q₂.2 - 1 + (b - (triangular (q₂.1 + q₂.2) - triangular q₂.1)) * b) % b =
          q₂.1 + q₂.2 - 1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hquo1 : (q₁.1 + q₁.2 - 1 + (b - (triangular (q₁.1 + q₁.2) - triangular q₁.1)) * b) / b =
          b - (triangular (q₁.1 + q₁.2) - triangular q₁.1) := by
        rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      have hquo2 : (q₂.1 + q₂.2 - 1 + (b - (triangular (q₂.1 + q₂.2) - triangular q₂.1)) * b) / b =
          b - (triangular (q₂.1 + q₂.2) - triangular q₂.1) := by
        rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      have hsum_eq : q₁.1 + q₁.2 = q₂.1 + q₂.2 := by
        have hmod := congrArg (fun z ↦ (z - (b - 1) * b ^ 2) % b) heq
        rw [hsub1, hsub2, hrem1, hrem2] at hmod
        omega
      have htri_eq : triangular q₁.1 = triangular q₂.1 := by
        have hq := congrArg (fun z ↦ (z - (b - 1) * b ^ 2) / b) heq
        rw [hsub1, hsub2, hquo1, hquo2] at hq
        have hle_t1 : triangular q₁.1 ≤ triangular (q₁.1 + q₁.2) :=
          triangular_strictMono.monotone (by omega)
        have hle_t2 : triangular q₂.1 ≤ triangular (q₂.1 + q₂.2) :=
          triangular_strictMono.monotone (by omega)
        rw [hsum_eq] at hle₁ hle_t1 hq
        omega
      have hfst_eq : q₁.1 = q₂.1 := triangular_strictMono.injective htri_eq
      exact Prod.ext hfst_eq (by omega)
    · intro s hs
      obtain ⟨hs_mem, hs_chk⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Ico.mp hs_mem
      have hdiff : s - (b ^ 3 - b ^ 2) < b ^ 2 := by omega
      set x := (s - (b ^ 3 - b ^ 2)) / b
      set y := (s - (b ^ 3 - b ^ 2)) % b
      have hx : x < b := Nat.div_lt_of_lt_mul (by linarith)
      have hy : y < b := Nat.mod_lt _ (by omega)
      have hdiv : b * x + y = s - (b ^ 3 - b ^ 2) := Nat.div_add_mod _ _
      have hseq : boundaryCoord b x y = s := by
        rw [boundaryCoord, ← hb3, mul_comm x b]; omega
      have hdies := (mem_filter_commaBoundaryDeaths_iff hb le_rfl hs_mem).mp hs_chk
      rw [← hseq] at hdies
      obtain ⟨n', hn', d, hd, htri, hy_eq⟩ := (dies_boundaryCoord_iff hb hx hy).mp hdies
      obtain ⟨hn'1, _⟩ := Finset.mem_Icc.mp hn'
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      have hle_t : triangular n' ≤ triangular (n' + d) :=
        triangular_strictMono.monotone (by omega)
      rw [Nat.add_sub_assoc hle_t] at htri
      have hdiff_le_b : triangular (n' + d) - triangular n' ≤ b := by
        rw [← htri]; exact Nat.le_add_left _ _
      have hb_sub_diff : b - (triangular (n' + d) - triangular n') = x := by
        rw [← htri, Nat.add_sub_cancel_right]
      refine ⟨(n', d), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_product]
        dsimp only
        exact ⟨⟨hn', hd⟩, hdiff_le_b⟩
      · dsimp only
        rw [hb_sub_diff, show n' + d - 1 = y by omega, hseq]
  have hpairs_sum : S_pairs.card + 1 = ∑ m ∈ Finset.Icc 2 b, triangularDiffCount m := by
    have hdisj : Disjoint S_pairs {(b - 1, 1)} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    have hunion : S_pairs ∪ {(b - 1, 1)} =
        (Finset.Icc 1 b ×ˢ Finset.Icc 1 b).filter
          (fun q ↦ 2 ≤ triangular (q.1 + q.2) - triangular q.1 ∧
            triangular (q.1 + q.2) - triangular q.1 ≤ b) := by
      ext q
      simp only [S_pairs, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro (⟨⟨⟨hq1_1, _⟩, ⟨hq2_1, hq2_b⟩⟩, hle⟩ | rfl)
        · obtain ⟨_, hge2⟩ := triangular_sub_triangular_ge hq1_1 hq2_1
          exact ⟨⟨⟨hq1_1, by omega⟩, ⟨hq2_1, hq2_b⟩⟩, hge2, hle⟩
        · have hb_sub1 : b - 1 + 1 = b := by omega
          have htri_b : triangular b - triangular (b - 1) = b := by
            have h1 := triangular_succ (b - 1)
            rw [hb_sub1] at h1
            omega
          have hfst : (b - 1, 1).1 = b - 1 := rfl
          have hsnd : (b - 1, 1).2 = 1 := rfl
          rw [hfst, hsnd, hb_sub1, htri_b]
          exact ⟨⟨⟨by omega, by omega⟩, ⟨le_rfl, by omega⟩⟩, by omega, by omega⟩
      · rintro ⟨⟨⟨hq1_1, hq1_b⟩, ⟨hq2_1, hq2_b⟩⟩, _, hle⟩
        obtain ⟨hsum_le, _⟩ := triangular_sub_triangular_ge hq1_1 hq2_1
        by_cases hq1_eq : q.1 = b - 1
        · right
          ext <;> dsimp only <;> omega
        · left
          exact ⟨⟨⟨hq1_1, by omega⟩, ⟨hq2_1, hq2_b⟩⟩, hle⟩
    have hcard_union : (S_pairs ∪ {(b - 1, 1)}).card = S_pairs.card + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    rw [← hcard_union, hunion, Finset.card_eq_sum_card_fiberwise
      (f := fun q : ℕ × ℕ ↦ triangular (q.1 + q.2) - triangular q.1)
      (t := Finset.Icc 2 b)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hm2, hmb⟩ := Finset.mem_Icc.mp hm
      rw [triangularDiffCount]
      refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
        obtain ⟨⟨⟨⟨hq1_1, _⟩, ⟨hq2_1, _⟩⟩, _, _⟩, hdiff⟩ := hq
        obtain ⟨hsum_le, _⟩ := triangular_sub_triangular_ge hq1_1 hq2_1
        have hle_t : triangular q.1 ≤ triangular (q.1 + q.2) :=
          triangular_strictMono.monotone (by omega)
        have hcomm : q.2 + q.1 = q.1 + q.2 := add_comm q.2 q.1
        rw [hcomm]
        exact ⟨⟨⟨hq2_1, by omega⟩, ⟨hq1_1, by omega⟩⟩, by omega⟩
      · intro q₁ _ q₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        obtain ⟨⟨⟨hp1_1, _⟩, ⟨hp2_1, _⟩⟩, heq⟩ := hp
        obtain ⟨hsum_le, hge2⟩ := triangular_sub_triangular_ge hp2_1 hp1_1
        have hcomm : p.2 + p.1 = p.1 + p.2 := add_comm p.2 p.1
        have hdiff : triangular (p.2 + p.1) - triangular p.2 = m := by rw [hcomm]; omega
        refine ⟨(p.2, p.1), ?_, rfl⟩
        dsimp only
        exact ⟨⟨⟨⟨hp2_1, by omega⟩, ⟨hp1_1, by omega⟩⟩, ⟨by omega, by omega⟩⟩, hdiff⟩
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter] at hq
      exact Finset.mem_Icc.mpr hq.2
  have hsplit_2 : ∑ m ∈ Finset.Icc 2 b, triangularDiffCount m =
      (∑ m ∈ Finset.Icc 3 b, triangularDiffCount m) + 1 := by
    have hcons : Finset.Icc 2 b = insert 2 (Finset.Icc 3 b) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hcons, Finset.sum_insert (by simp), triangularDiffCount_two]; omega
  have hdef : commaBoundaryDeaths b 1 = S_coords.card := rfl
  rw [hdef]
  omega

/-- Equivalent `Finset.Icc 2 b` formulation of Conjecture 7.1:
`commaBoundaryDeaths b 1 = (∑ m ∈ Finset.Icc 2 b, triangularDiffCount m) - 1` for `b ≥ 2`. -/
theorem commaBoundaryDeaths_one_eq_sum_Icc_two_sub_one {b : ℕ} (hb : 2 ≤ b) :
    commaBoundaryDeaths b 1 = (∑ m ∈ Finset.Icc 2 b, triangularDiffCount m) - 1 := by
  have h := commaBoundaryDeaths_one_eq_sum_Icc_three hb
  have hcons : Finset.Icc 2 b = insert 2 (Finset.Icc 3 b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hcons, Finset.sum_insert (by simp), triangularDiffCount_two]
  omega

/-- Base-`10` boundary deaths and survivals from Section 7: `12` die and `88` survive. -/
theorem commaBoundaryDeaths_ten_one :
    commaBoundaryDeaths 10 1 = 12 ∧ commaBoundarySurvivals 10 1 = 88 := by
  have h12 : commaBoundaryDeaths 10 1 = 12 := by
    rw [commaBoundaryDeaths_one_eq_sum_Icc_three (by omega)]; decide
  exact ⟨h12, by rw [commaBoundarySurvivals, h12]; decide⟩

end Papers.arxiv_2401_14346
