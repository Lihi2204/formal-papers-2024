module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Alfaya, L. A. Calvo, A. Martínez de
   Guinea, J. Rodrigo, A. Srinivasan, "A classification of Markoff-Fibonacci m-triples",
   arXiv:2405.08509, https://arxiv.org/abs/2405.08509. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08509.FibonacciBounds

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Positivity Characterization, Minimal vs. Non-Minimal Classification, and Markoff 2-Tree

Formalizes Section 3 and Section 4.1 (together with the Figure 1 Markoff $2$-tree Vieta moves)
of D. Alfaya, L. A. Calvo, A. Martínez de Guinea, J. Rodrigo, and A. Srinivasan, *A classification
of Markoff-Fibonacci $m$-triples* (`arXiv:2405.08509`):

- Positivity of $m(a, b, c)$ when $c \ge a + b + 1$ (`markoffFibM_pos_of_add_add_one_le`).
- Negativity when $3 \le a \le b \le c \le a + b$ (`markoffFibM_neg_of_three_le`).
- Non-positivity of $(2, b, b + 1)$ (`markoffFibM_two_succ_le_zero`, equal to `0` iff $b = 2$).
- Exact formula $m(2, b, b + 2) = 1 + (-1)^b$ (`markoffFibM_two_add_two`), together with the
  Markoff $2$-tree Vieta step (`markoffVieta_two_fib_branch`) linking the Figure 1 branch
  $(1, F(b), F(b+2))$ for even $b \ge 2$ via `TauCeti.markoffVieta`.
- Complete positivity criterion `markoffFibM_pos_iff`, minimal vs. non-minimal characterizations
  `isMinimalMarkoffFibIndices_cases_iff` and `isNonMinimalMarkoffFib_iff`, and infinitude of
  $m > 0$ admitting Markoff--Fibonacci $m$-triples (`infinite_markoffFib_m`).

## Main declarations

- `markoffFibM_pos_of_add_add_one_le`, `markoffFibM_neg_of_three_le`,
  `markoffFibM_two_succ_le_zero`, `markoffFibM_two_succ_eq_zero_iff`, `markoffFibM_two_add_two`.
- `markoffFibM_pos_iff`, `isMarkoffFibIndices_pos_cases_iff`,
  `isMinimalMarkoffFibIndices_cases_iff`.
- `isNonMinimalMarkoffFib_iff`, `markoffFibM_minimal_two`, `isMinimalMarkoffTriple_two_iff`,
  `infinite_markoffFib_m`.
- `markoffVieta_two_fib_branch`.

## Source correspondence

- `main.tex` (`arXiv:2405.08509`):
  - Figure `\label{2-markovtree}`: `markoffVieta_two_fib_branch`,
    `markoffFibM_two_add_two`.
  - Lemma `\label{lemma:minimalPositive}`: `markoffFibM_pos_of_add_add_one_le`.
  - Lemma `\label{Javier_non-minimal}`: `markoffFibM_neg_of_three_le`.
  - Lemma `\label{discard_luis}`: `markoffFibM_two_succ_le_zero`,
    `markoffFibM_two_succ_eq_zero_iff`.
  - Proposition `\label{prop:positivity}`: `markoffFibM_pos_iff`,
    `isMarkoffFibIndices_pos_cases_iff`.
  - Proposition `\label{prop:minimalBound}`: `isMinimalMarkoffFibIndices_cases_iff`.
  - Proposition `\label{prop:non-minimal}`: `isNonMinimalMarkoffFib_iff`.
  - Remark after Proposition `\label{prop:non-minimal}`: `markoffFibM_minimal_two`,
    `isMinimalMarkoffTriple_two_iff`.
  - Proposition `\label{prop:infinite}`: `infinite_markoffFib_m`, `markoffFibM_strictMono_above`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_08509

/-! ### Positivity and non-minimal vanishing lemmas -/

/-- If `2 ≤ a ≤ b ≤ c` and `a + b + 1 ≤ c`, then `m(a, b, c) > 0`. -/
theorem markoffFibM_pos_of_add_add_one_le {a b c : ℕ} (ha : 2 ≤ a) (hb : a ≤ b)
    (hc : a + b + 1 ≤ c) : 0 < markoffFibM a b c := by
  have hlt : 3 * Nat.fib a * Nat.fib b < Nat.fib c :=
    (three_mul_lt_fib_iff ha (ha.trans hb)).mpr hc
  have hfa : 0 < Nat.fib a := Nat.fib_pos.mpr (by omega)
  have hfc : 0 < Nat.fib c := Nat.fib_pos.mpr (by omega)
  rw [markoffFibM_def]
  have hltZ : 3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) < (Nat.fib c : ℤ) := by exact_mod_cast hlt
  have hfaZ : 0 < (Nat.fib a : ℤ) := by exact_mod_cast hfa
  have hfcZ : 0 < (Nat.fib c : ℤ) := by exact_mod_cast hfc
  have hprod :
      0 < (Nat.fib c : ℤ) * ((Nat.fib c : ℤ) - 3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ)) :=
    mul_pos hfcZ (sub_pos.mpr hltZ)
  nlinarith

private lemma fib_sub_two_add_fib_add_two (n : ℕ) (hn : 2 ≤ n) :
    Nat.fib n = Nat.fib (n - 2) + Nat.fib (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [show k + 2 - 2 = k from rfl, show k + 2 - 1 = k + 1 from rfl] using
    Nat.fib_add_two (n := k)

private lemma three_mul_fib_gt_fib_add_fib_add {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Nat.fib b + Nat.fib (a + b) < 3 * Nat.fib a * Nat.fib b := by
  rw [fib_add_eq_mul_add_mul a (by omega)]
  have hfa : Nat.fib a = Nat.fib (a - 2) + Nat.fib (a - 1) :=
    fib_sub_two_add_fib_add_two a (by omega)
  have hfa1 : Nat.fib (a + 1) = Nat.fib (a - 1) + Nat.fib a := by
    have h1 : a - 1 + 2 = a + 1 := by omega
    have h2 : a - 1 + 1 = a := by omega
    simpa [h1, h2] using Nat.fib_add_two (n := a - 1)
  have hfb : Nat.fib b = Nat.fib (b - 2) + Nat.fib (b - 1) :=
    fib_sub_two_add_fib_add_two b (by omega)
  have hle_a1 : Nat.fib (a - 1) ≤ Nat.fib a := by
    have := Nat.fib_le_fib_succ (n := a - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hpos_a2 : 0 < Nat.fib (a - 2) := Nat.fib_pos.mpr (by omega)
  have hpos_a : 0 < Nat.fib a := Nat.fib_pos.mpr (by omega)
  have hpos_b2 : 0 < Nat.fib (b - 2) := Nat.fib_pos.mpr (by omega)
  have hpos_b1 : 0 < Nat.fib (b - 1) := Nat.fib_pos.mpr (by omega)
  have hmul : 0 < Nat.fib a * Nat.fib (b - 2) := Nat.mul_pos hpos_a hpos_b2
  have hmul2 : 0 < Nat.fib (a - 2) * Nat.fib (b - 1) := Nat.mul_pos hpos_a2 hpos_b1
  nlinarith

private lemma quad_le_endpoints {x B A K : ℤ} (hlo : B ≤ x) (hhi : x ≤ A) :
    x ^ 2 - K * x ≤ max (B ^ 2 - K * B) (A ^ 2 - K * A) := by
  have hid : x ^ 2 - K * x = (x - B) * (x - A) + (A + B - K) * x - A * B := by ring
  have hconv : (x - B) * (x - A) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hhi)
  rcases le_total 0 (A + B - K) with hpos | hneg
  · have hlin : (A + B - K) * x ≤ (A + B - K) * A := mul_le_mul_of_nonneg_left hhi hpos
    have hA : x ^ 2 - K * x ≤ A ^ 2 - K * A := by linarith
    exact hA.trans (le_max_right _ _)
  · have hlin : (A + B - K) * x ≤ (A + B - K) * B := mul_le_mul_of_nonpos_left hlo hneg
    have hB : x ^ 2 - K * x ≤ B ^ 2 - K * B := by linarith
    exact hB.trans (le_max_left _ _)

/-- If `3 ≤ a ≤ b ≤ c ≤ a + b`, then `m(a, b, c) < 0`. -/
theorem markoffFibM_neg_of_three_le {a b c : ℕ} (ha : 3 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ a + b) : markoffFibM a b c < 0 := by
  have hFb : 0 < Nat.fib b := Nat.fib_pos.mpr (by omega)
  have hFa : 2 ≤ Nat.fib a := by
    have hle : Nat.fib 3 ≤ Nat.fib a := Nat.fib_mono ha
    exact (by decide : 2 ≤ Nat.fib 3).trans hle
  have hFab_le : Nat.fib c ≤ Nat.fib (a + b) := Nat.fib_mono hc
  have hFb_le : Nat.fib b ≤ Nat.fib c := Nat.fib_mono hbc
  have hfa_le_fb : Nat.fib a ≤ Nat.fib b := Nat.fib_mono hab
  have hfb_lt : (Nat.fib a : ℤ) ^ 2 + 2 * (Nat.fib b : ℤ) ^ 2 -
      3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) ^ 2 < 0 := by
    have hfaZ : 2 ≤ (Nat.fib a : ℤ) := by exact_mod_cast hFa
    have hfbZ : 1 ≤ (Nat.fib b : ℤ) := by exact_mod_cast hFb
    have hsq : (Nat.fib a : ℤ) ^ 2 ≤ (Nat.fib b : ℤ) ^ 2 := by
      have : (Nat.fib a : ℤ) ≤ (Nat.fib b : ℤ) := by exact_mod_cast hfa_le_fb
      nlinarith
    nlinarith
  have hfab_lt : (Nat.fib a : ℤ) ^ 2 + (Nat.fib b : ℤ) ^ 2 + (Nat.fib (a + b) : ℤ) ^ 2 -
      3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) * (Nat.fib (a + b) : ℤ) < 0 := by
    have hfa_le_fb1 : Nat.fib a ^ 2 < Nat.fib b * Nat.fib (b + 1) := by
      have hfb_lt_b1 : Nat.fib b < Nat.fib (b + 1) :=
        Nat.fib_lt_fib_succ (by omega)
      nlinarith
    have hineq : Nat.fib b + Nat.fib (a + b) < 3 * Nat.fib a * Nat.fib b :=
      three_mul_fib_gt_fib_add_fib_add ha (ha.trans hab)
    have hfb1_add : (Nat.fib (b + 1) : ℤ) + (Nat.fib b : ℤ) = (Nat.fib (b + 2) : ℤ) := by
      have hrec : Nat.fib (b + 2) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
      omega
    have h1 : (Nat.fib a : ℤ) ^ 2 + (Nat.fib b : ℤ) ^ 2 <
        (Nat.fib b : ℤ) * (Nat.fib (b + 2) : ℤ) := by
      have : (Nat.fib a : ℤ) ^ 2 < (Nat.fib b : ℤ) * (Nat.fib (b + 1) : ℤ) := by
        exact_mod_cast hfa_le_fb1
      have : (Nat.fib a : ℤ) ^ 2 + (Nat.fib b : ℤ) ^ 2 <
          (Nat.fib b : ℤ) * ((Nat.fib (b + 1) : ℤ) + (Nat.fib b : ℤ)) := by linarith
      rwa [hfb1_add] at this
    have hfb2_le : (Nat.fib (b + 2) : ℤ) ≤ (Nat.fib (a + b) : ℤ) := by
      exact_mod_cast Nat.fib_mono (show b + 2 ≤ a + b by omega)
    have hfbZ : 0 ≤ (Nat.fib b : ℤ) := by positivity
    have h2 : (Nat.fib a : ℤ) ^ 2 + (Nat.fib b : ℤ) ^ 2 <
        (Nat.fib b : ℤ) * (Nat.fib (a + b) : ℤ) :=
      lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hfb2_le hfbZ)
    have h3 : (Nat.fib b : ℤ) < 3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib (a + b) : ℤ) := by
      have : (Nat.fib b : ℤ) + (Nat.fib (a + b) : ℤ) < 3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) := by
        exact_mod_cast hineq
      linarith
    have hfab_pos : 0 < (Nat.fib (a + b) : ℤ) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    have h4 : (Nat.fib b : ℤ) * (Nat.fib (a + b) : ℤ) <
        (3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) - (Nat.fib (a + b) : ℤ)) *
          (Nat.fib (a + b) : ℤ) :=
      mul_lt_mul_of_pos_right h3 hfab_pos
    linarith
  have hmid := quad_le_endpoints (x := (Nat.fib c : ℤ)) (B := (Nat.fib b : ℤ))
    (A := (Nat.fib (a + b) : ℤ)) (K := 3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ))
    (by exact_mod_cast hFb_le) (by exact_mod_cast hFab_le)
  rw [markoffFibM_def]
  rcases le_max_iff.mp hmid with hleft | hright
  · linarith
  · linarith

private lemma fib_sq_triple_le {b : ℕ} (hb : 2 ≤ b) :
    1 + Nat.fib b ^ 2 + Nat.fib (b + 1) ^ 2 ≤ Nat.fib (b + 1) * Nat.fib (b + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  induction k with
  | zero => decide
  | succ m ih =>
    have ih' := ih (by omega)
    have h1 : m + 1 + 2 = m + 3 := rfl
    have h2 : m + 1 + 2 + 1 = m + 4 := rfl
    have h3 : m + 1 + 2 + 2 = m + 5 := rfl
    have h4 : m + 2 + 1 = m + 3 := rfl
    have h5 : m + 2 + 2 = m + 4 := rfl
    rw [h1, h2, h3]
    rw [h4, h5] at ih'
    have hrec : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
    have hpos : 0 < Nat.fib (m + 2) ^ 2 := sq_pos_of_pos (Nat.fib_pos.mpr (by omega))
    rw [hrec]
    nlinarith

private lemma fib_sq_triple_lt {b : ℕ} (hb : 3 ≤ b) :
    1 + Nat.fib b ^ 2 + Nat.fib (b + 1) ^ 2 < Nat.fib (b + 1) * Nat.fib (b + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  induction k with
  | zero => decide
  | succ m ih =>
    have ih' := ih (by omega)
    have h1 : m + 1 + 3 = m + 4 := rfl
    have h2 : m + 1 + 3 + 1 = m + 5 := rfl
    have h3 : m + 1 + 3 + 2 = m + 6 := rfl
    have h4 : m + 3 + 1 = m + 4 := rfl
    have h5 : m + 3 + 2 = m + 5 := rfl
    rw [h1, h2, h3]
    rw [h4, h5] at ih'
    have hrec : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
    have hpos : 0 < Nat.fib (m + 3) ^ 2 := sq_pos_of_pos (Nat.fib_pos.mpr (by omega))
    rw [hrec]
    nlinarith

/-- For `b ≥ 2`, `m(2, b, b + 1) ≤ 0`. -/
theorem markoffFibM_two_succ_le_zero {b : ℕ} (hb : 2 ≤ b) :
    markoffFibM 2 b (b + 1) ≤ 0 := by
  rw [markoffFibM_def]
  have hfib2 : (Nat.fib 2 : ℤ) = 1 := rfl
  have hsum : 1 + Nat.fib b ^ 2 + Nat.fib (b + 1) ^ 2 ≤ Nat.fib (b + 1) * Nat.fib (b + 2) :=
    fib_sq_triple_le hb
  have h3b : Nat.fib (b + 2) ≤ 3 * Nat.fib b := fib_add_two_le_three_mul_fib hb
  have hle : 1 + Nat.fib b ^ 2 + Nat.fib (b + 1) ^ 2 ≤ 3 * Nat.fib b * Nat.fib (b + 1) := by
    have := Nat.mul_le_mul_left (Nat.fib (b + 1)) h3b
    linarith
  have hleZ : (1 : ℤ) + (Nat.fib b : ℤ) ^ 2 + (Nat.fib (b + 1) : ℤ) ^ 2 ≤
      3 * (Nat.fib b : ℤ) * (Nat.fib (b + 1) : ℤ) := by
    exact_mod_cast hle
  rw [hfib2]
  linarith

/-- For `b ≥ 2`, `m(2, b, b + 1) = 0 ↔ b = 2`. -/
theorem markoffFibM_two_succ_eq_zero_iff {b : ℕ} (hb : 2 ≤ b) :
    markoffFibM 2 b (b + 1) = 0 ↔ b = 2 := by
  constructor
  · intro heq
    rw [markoffFibM_def] at heq
    have hfib2 : (Nat.fib 2 : ℤ) = 1 := rfl
    rw [hfib2] at heq
    by_contra hne
    have hb3 : 3 ≤ b := by omega
    have hsum : 1 + Nat.fib b ^ 2 + Nat.fib (b + 1) ^ 2 < Nat.fib (b + 1) * Nat.fib (b + 2) :=
      fib_sq_triple_lt hb3
    have h3b : Nat.fib (b + 2) ≤ 3 * Nat.fib b := fib_add_two_le_three_mul_fib hb
    have hmul : Nat.fib (b + 1) * Nat.fib (b + 2) ≤ 3 * Nat.fib b * Nat.fib (b + 1) := by
      have := Nat.mul_le_mul_left (Nat.fib (b + 1)) h3b
      linarith
    have hltZ : (1 : ℤ) + (Nat.fib b : ℤ) ^ 2 + (Nat.fib (b + 1) : ℤ) ^ 2 <
        3 * (Nat.fib b : ℤ) * (Nat.fib (b + 1) : ℤ) := by
      exact_mod_cast (lt_of_lt_of_le hsum hmul)
    linarith
  · rintro rfl
    decide

/-- Exact value `m(2, b, b + 2) = 1 + (-1)^b` for all `b : ℕ`. -/
theorem markoffFibM_two_add_two (b : ℕ) :
    markoffFibM 2 b (b + 2) = 1 + (-1 : ℤ) ^ b := by
  have hv := vajda_fib b 1 1
  have hrec : Nat.fib (b + 2) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
  have hfib1 : (Nat.fib 1 : ℤ) = 1 := rfl
  have hfib2 : (Nat.fib 2 : ℤ) = 1 := rfl
  rw [markoffFibM_def, hfib2]
  have hv' : (Nat.fib (b + 1) : ℤ) ^ 2 - (Nat.fib b : ℤ) * (Nat.fib (b + 2) : ℤ) =
      (-1 : ℤ) ^ b := by
    have heq : b + 1 + 1 = b + 2 := by omega
    rw [heq, hfib1] at hv
    linarith
  have hrecZ : (Nat.fib (b + 1) : ℤ) = (Nat.fib (b + 2) : ℤ) - (Nat.fib b : ℤ) := by
    omega
  rw [hrecZ] at hv'
  linarith

/-- For `b` even, `m(2, b, b + 2) = 2`. -/
theorem markoffFibM_two_add_two_even {b : ℕ} (hb : Even b) :
    markoffFibM 2 b (b + 2) = 2 := by
  rw [markoffFibM_two_add_two, hb.neg_one_pow]
  norm_num

/-- Vieta step along the superior branch of the Markoff $2$-tree: reflecting the middle entry
of `(1, F(b), F(b + 2))` via `TauCeti.markoffVieta 1` yields `(1, F(b + 4), F(b + 2))`. -/
theorem markoffVieta_two_fib_branch (b : ℕ) :
    TauCeti.markoffVieta 1 ![(1 : ℤ), Nat.fib b, Nat.fib (b + 2)] =
      ![(1 : ℤ), Nat.fib (b + 4), Nat.fib (b + 2)] := by
  have h1 : Nat.fib (b + 2) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
  have h2 : Nat.fib (b + 3) = Nat.fib (b + 1) + Nat.fib (b + 2) := Nat.fib_add_two
  have h3 : Nat.fib (b + 4) = Nat.fib (b + 2) + Nat.fib (b + 3) := Nat.fib_add_two
  funext i
  fin_cases i
  · change TauCeti.markoffVieta 1 ![(1 : ℤ), Nat.fib b, Nat.fib (b + 2)] 0 = (1 : ℤ)
    rw [TauCeti.markoffVieta_apply_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    rfl
  · change TauCeti.markoffVieta 1 ![(1 : ℤ), Nat.fib b, Nat.fib (b + 2)] 1 =
      (Nat.fib (b + 4) : ℤ)
    rw [TauCeti.markoffVieta_apply_self]
    have hidx1 : (1 : Fin 3) + 1 = 2 := rfl
    have hidx2 : (1 : Fin 3) + 2 = 0 := rfl
    rw [hidx1, hidx2]
    have hv0 : (![(1 : ℤ), Nat.fib b, Nat.fib (b + 2)] : Fin 3 → ℤ) 0 = 1 := rfl
    have hv1 : (![(1 : ℤ), Nat.fib b, Nat.fib (b + 2)] : Fin 3 → ℤ) 1 = Nat.fib b := rfl
    have hv2 : (![(1 : ℤ), Nat.fib b, Nat.fib (b + 2)] : Fin 3 → ℤ) 2 = Nat.fib (b + 2) := rfl
    rw [hv0, hv1, hv2]
    omega
  · change TauCeti.markoffVieta 1 ![(1 : ℤ), Nat.fib b, Nat.fib (b + 2)] 2 =
      (Nat.fib (b + 2) : ℤ)
    rw [TauCeti.markoffVieta_apply_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    rfl

/-! ### Positivity and minimal/non-minimal classification -/

/-- For `2 ≤ a ≤ b ≤ c`, `m(a, b, c) > 0` if and only if `a + b + 1 ≤ c` or
`(a, b, c) = (2, b, b + 2)` with `b` even. -/
theorem markoffFibM_pos_iff {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    0 < markoffFibM a b c ↔ a + b + 1 ≤ c ∨ (a = 2 ∧ c = b + 2 ∧ Even b) := by
  constructor
  · intro hm
    by_cases hmin : a + b + 1 ≤ c
    · exact Or.inl hmin
    · have hc_le : c ≤ a + b := by omega
      right
      rcases eq_or_lt_of_le ha with rfl | ha3
      · have hcb : c = b ∨ c = b + 1 ∨ c = b + 2 := by omega
        rcases hcb with hcb_eq | hcb_eq | hcb_eq
        · rw [hcb_eq, markoffFibM_def] at hm
          have hfib2 : (Nat.fib 2 : ℤ) = 1 := rfl
          have hfb : 1 ≤ (Nat.fib b : ℤ) := by
            exact_mod_cast Nat.fib_pos.mpr (by omega)
          rw [hfib2] at hm
          nlinarith
        · rw [hcb_eq] at hm
          have hle := markoffFibM_two_succ_le_zero hab
          omega
        · rw [hcb_eq, markoffFibM_two_add_two] at hm
          refine ⟨rfl, hcb_eq, ?_⟩
          by_contra hodd
          rw [Nat.not_even_iff_odd] at hodd
          rw [hodd.neg_one_pow] at hm
          omega
      · exact False.elim ((markoffFibM_neg_of_three_le ha3 hab hbc hc_le).not_gt hm)
  · rintro (hc | ⟨rfl, rfl, hev⟩)
    · exact markoffFibM_pos_of_add_add_one_le ha hab hc
    · rw [markoffFibM_two_add_two_even hev]
      omega

/-- Index characterization of ordered Markoff--Fibonacci $m$-triples (`m > 0`). -/
theorem isMarkoffFibIndices_pos_cases_iff {m a b c : ℕ} (hm : 0 < m) (ha : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    IsMarkoffFibIndices m a b c ↔
      markoffFibM a b c = (m : ℤ) ∧
        (a + b + 1 ≤ c ∨ (a = 2 ∧ c = b + 2 ∧ Even b)) := by
  rw [isMarkoffFibIndices_iff]
  constructor
  · rintro ⟨_, _, _, _, heq⟩
    refine ⟨heq, (markoffFibM_pos_iff ha hab hbc).mp ?_⟩
    omega
  · rintro ⟨heq, _⟩
    exact ⟨hm, ha, hab, hbc, heq⟩

/-- For `2 ≤ a ≤ b ≤ c` and `m > 0`, `(a, b, c)` yields a minimal Markoff--Fibonacci $m$-triple
if and only if `m(a, b, c) = m` and either `a + b + 1 ≤ c` or `(a, b, c) = (2, 2, 4)`. -/
theorem isMinimalMarkoffFibIndices_cases_iff {m a b c : ℕ} (hm : 0 < m) (ha : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    IsMinimalMarkoffFibIndices m a b c ↔
      markoffFibM a b c = (m : ℤ) ∧ (a + b + 1 ≤ c ∨ (a = 2 ∧ b = 2 ∧ c = 4)) := by
  rw [isMinimalMarkoffFibIndices_iff, isMarkoffFibIndices_pos_cases_iff hm ha hab hbc]
  constructor
  · rintro ⟨⟨heq, hpos⟩, hmin⟩
    refine ⟨heq, ?_⟩
    rcases hpos with h1 | ⟨rfl, rfl, _⟩
    · exact Or.inl h1
    · right
      have hc4 : b + 2 ≤ 2 + b := by omega
      have hge3 : 3 * Nat.fib 2 * Nat.fib b ≤ Nat.fib (b + 2) := by
        simpa [show Nat.fib 2 = 1 from rfl] using hmin
      have heq_mul : Nat.fib (b + 2) = 3 * Nat.fib 2 * Nat.fib b := by
        have hle := (fib_le_three_mul_iff (by omega : 2 ≤ 2) (by omega : 2 ≤ b)).mpr hc4
        omega
      obtain ⟨_, hb2, hc4'⟩ := (fib_eq_three_mul_iff (by omega : 2 ≤ 2) (by omega : 2 ≤ b)
        (by omega : 2 ≤ b + 2)).mp heq_mul
      exact ⟨rfl, hb2, hc4'⟩
  · rintro ⟨heq, hcases⟩
    refine ⟨⟨heq, ?_⟩, ?_⟩
    · rcases hcases with h1 | ⟨rfl, rfl, rfl⟩
      · exact Or.inl h1
      · exact Or.inr ⟨rfl, rfl, even_two⟩
    · rcases hcases with h1 | ⟨rfl, rfl, rfl⟩
      · exact (three_mul_lt_fib_iff ha (ha.trans hab)).mpr h1 |>.le
      · decide

/-- Every non-minimal ordered Markoff--Fibonacci $m$-triple `(x, y, z)` (`m > 0`) satisfies
`m = 2` and `(x, y, z) = (1, F(b), F(b + 2))` for some even `b > 2`. -/
theorem isNonMinimalMarkoffFib_iff {m x y z : ℕ} :
    (IsMarkoffFibTriple m x y z ∧ ¬ IsMinimalMarkoffTriple m x y z) ↔
      m = 2 ∧ ∃ b : ℕ, 2 < b ∧ Even b ∧ x = 1 ∧ y = Nat.fib b ∧ z = Nat.fib (b + 2) := by
  constructor
  · rintro ⟨htri, hnon⟩
    have hm : 0 < m := htri.1.1
    rw [isMinimalMarkoffTriple_iff] at hnon
    have hlt : z < 3 * x * y := lt_of_not_ge fun hle ↦ hnon ⟨htri.1, hle⟩
    obtain ⟨a, b, c, hidx, hx, hy, hz⟩ := isMarkoffFibTriple_iff_exists_indices.mp htri
    obtain ⟨hm_pos, ha, hab, hbc, heq_m⟩ := hidx
    obtain ⟨heq, hpos⟩ :=
      (isMarkoffFibIndices_pos_cases_iff hm ha hab hbc).mp ⟨hm_pos, ha, hab, hbc, heq_m⟩
    rcases hpos with hmin | ⟨rfl, rfl, hev⟩
    · have hle : 3 * Nat.fib a * Nat.fib b ≤ Nat.fib c :=
        ((three_mul_lt_fib_iff ha (ha.trans hab)).mpr hmin).le
      rw [hx, hy, hz] at hle
      omega
    · have hb2 : 2 < b := by
        by_contra hle2
        have hb_eq : b = 2 := by omega
        subst hb_eq
        rw [← hx, ← hy, ← hz] at hlt
        revert hlt
        decide
      have hm2 : (m : ℤ) = 2 := by
        rw [← heq, markoffFibM_two_add_two_even hev]
      exact ⟨by omega, b, hb2, hev, by simpa using hx.symm, hy.symm, hz.symm⟩
  · rintro ⟨rfl, b, hb2, hev, rfl, rfl, rfl⟩
    have hm2 : markoffFibM 2 b (b + 2) = 2 := markoffFibM_two_add_two_even hev
    have hlt : Nat.fib (b + 2) < 3 * 1 * Nat.fib b := by
      have hle : Nat.fib (b + 2) ≤ 3 * Nat.fib b := fib_add_two_le_three_mul_fib hb2.le
      have hne : Nat.fib (b + 2) ≠ 3 * Nat.fib b :=
        mt (fib_add_two_eq_three_mul_fib_iff hb2.le).mp (by omega)
      omega
    have hidx : IsMarkoffFibIndices 2 2 b (b + 2) := ⟨by omega, le_rfl, hb2.le, by omega, hm2⟩
    have htri : IsMarkoffFibTriple 2 1 (Nat.fib b) (Nat.fib (b + 2)) :=
      isMarkoffFibTriple_iff_exists_indices.mpr
        ⟨2, b, b + 2, hidx, rfl, rfl, rfl⟩
    refine ⟨htri, ?_⟩
    rw [isMinimalMarkoffTriple_iff]
    omega

/-- The minimal Markoff--Fibonacci $2$-triple `(1, 1, 3) = (F(2), F(2), F(4))`. -/
theorem markoffFibM_minimal_two :
    IsMinimalMarkoffFibTriple 2 1 1 3 ∧ IsMinimalMarkoffFibIndices 2 2 2 4 := by
  have hm : markoffFibM 2 2 4 = 2 := by decide
  have hidx : IsMinimalMarkoffFibIndices 2 2 2 4 :=
    ⟨⟨by omega, le_rfl, le_rfl, by omega, hm⟩, by decide⟩
  exact ⟨⟨⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by decide⟩,
    ⟨2, rfl⟩, ⟨2, rfl⟩, ⟨4, rfl⟩⟩, hidx⟩

/-- `(1, 1, 3)` is the unique ordered minimal Markoff $2$-triple (even among non-Fibonacci
triples). -/
theorem isMinimalMarkoffTriple_two_iff {x y z : ℕ} :
    IsMinimalMarkoffTriple 2 x y z ↔ x = 1 ∧ y = 1 ∧ z = 3 := by
  constructor
  · rintro ⟨⟨_, hx, hxy, _, heq⟩, hmin⟩
    have hle : x ^ 2 + y ^ 2 ≤ 2 := by nlinarith
    have hx1 : x = 1 := by nlinarith
    have hy1 : y = 1 := by nlinarith
    subst hx1 hy1
    have hz3 : z = 3 := by nlinarith
    exact ⟨rfl, rfl, hz3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact markoffFibM_minimal_two.1.1

/-- For fixed `a, b ≥ 2`, the map `c ↦ m(a, b, c)` is strictly increasing for `a + b + 1 ≤ c`. -/
theorem markoffFibM_strictMono_above {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    StrictMonoOn (fun c ↦ markoffFibM a b c) (Set.Ici (a + b + 1)) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  dsimp only
  have hc1_ge : a + b + 1 ≤ c₁ := hc₁
  have hc2_ge : a + b + 1 ≤ c₂ := hc₂
  have h1 : 3 * Nat.fib a * Nat.fib b < Nat.fib c₁ :=
    (three_mul_lt_fib_iff ha hb).mpr hc1_ge
  have h2 : Nat.fib c₁ < Nat.fib c₂ :=
    (fib_lt_fib_iff_of_two_le (by omega) (by omega)).mpr hlt
  have h1Z : 3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) < (Nat.fib c₁ : ℤ) := by exact_mod_cast h1
  have h2Z : (Nat.fib c₁ : ℤ) < (Nat.fib c₂ : ℤ) := by exact_mod_cast h2
  have hsum : 3 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) < (Nat.fib c₁ : ℤ) + (Nat.fib c₂ : ℤ) := by
    linarith
  rw [markoffFibM_def, markoffFibM_def]
  nlinarith

private lemma nat_add_two_le_fib_add_three (k : ℕ) : k + 2 ≤ Nat.fib (k + 3) := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hrec : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    have hpos : 1 ≤ Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
    rw [show m + 1 + 3 = m + 4 from rfl]
    omega

/-- There exist infinitely many `m > 0` for which the $m$-Markoff equation admits a minimal
Markoff--Fibonacci $m$-triple. -/
theorem infinite_markoffFib_m :
    {m : ℕ | 0 < m ∧ ∃ x y z : ℕ, IsMinimalMarkoffFibTriple m x y z}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  let c := max 5 (N + 5)
  have hc5 : 5 ≤ c := le_max_left 5 (N + 5)
  have hm_pos : 0 < markoffFibM 2 2 c := markoffFibM_pos_of_add_add_one_le le_rfl le_rfl hc5
  obtain ⟨m, hm_cast⟩ : ∃ m : ℕ, (m : ℤ) = markoffFibM 2 2 c :=
    ⟨(markoffFibM 2 2 c).toNat, Int.toNat_of_nonneg hm_pos.le⟩
  have hm_gt : N < m := by
    have hfc_ge : 3 * 1 * 1 < Nat.fib c :=
      (three_mul_lt_fib_iff le_rfl le_rfl).mpr hc5
    have hN_lt_fc : N + 3 < Nat.fib c := by
      have hmon : Nat.fib (N + 5) ≤ Nat.fib c := Nat.fib_mono (le_max_right 5 (N + 5))
      have hge : N + 4 ≤ Nat.fib (N + 5) := nat_add_two_le_fib_add_three (N + 2)
      omega
    have hm_ge_fc : (Nat.fib c : ℤ) - 2 ≤ (m : ℤ) := by
      rw [hm_cast, markoffFibM_def]
      have hfib2 : (Nat.fib 2 : ℤ) = 1 := rfl
      have hfc4 : 4 ≤ (Nat.fib c : ℤ) := by exact_mod_cast (show 4 ≤ Nat.fib c by omega)
      rw [hfib2]
      nlinarith
    omega
  have hmin : IsMinimalMarkoffFibIndices m 2 2 c :=
    (isMinimalMarkoffFibIndices_cases_iff (by omega) le_rfl le_rfl (by omega)).mpr
      ⟨hm_cast.symm, Or.inl hc5⟩
  have htri : IsMinimalMarkoffFibTriple m (Nat.fib 2) (Nat.fib 2) (Nat.fib c) :=
    isMinimalMarkoffFibTriple_iff_exists_indices.mpr
      ⟨2, 2, c, hmin, rfl, rfl, rfl⟩
  exact ⟨m, ⟨by omega, Nat.fib 2, Nat.fib 2, Nat.fib c, htri⟩, hm_gt⟩

end Papers.arxiv_2405_08509
