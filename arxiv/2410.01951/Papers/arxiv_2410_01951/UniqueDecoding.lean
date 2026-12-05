module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "List
   Decoding Bounds for Binary Codes with Noiseless Feedback", arXiv:2410.01951 (v1),
   https://arxiv.org/abs/2410.01951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2410_01951.SpencerWinklerCounterexample

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unique Decoding Analysis for the Spencer-Winkler Protocol (`ℓ = 1`)

This module formalizes the analysis of the Spencer-Winkler (`SW`) coin game and feedback code for
unique decoding (`ℓ = 1`), covering both:
1. A genuine-carrier counterexample showing that at linear-in-`1/ε` blocklength `n = k / ε`,
   the fluctuation of `posc_n(2) / n` below `1 / 3` can be of order `Θ(√ε)` rather than `O(ε)`.
2. The unweighted triple-subset potential method (`triplePos`, `tripleInvolution`, `lem_triple`)
   and both sharp repairs: `(1/3 - 2√ε)`-unique decodability at `n = ⌈k / ε⌉₊`, and
   `(1/3 - 2ε)`-unique decodability at `n ≥ 12k / ε^3` yielding a linear-rate `(1, 1/3 - ε)`-list
   feedback code (`swUniqueRounds`, `thm_sw_unique_feedbackCode`).

## Main declarations

* `Papers.arxiv_2410_01951.counterexample_sw_unique_linear_inv_eps`,
  `Papers.arxiv_2410_01951.not_isListDecodableProtocol_sw_unique_linear_inv_eps`:
  counterexample to `posc_n(2) > (1/3 - O(ε)) * n` at blocklength `n = k / ε`.
* `Papers.arxiv_2410_01951.triplePos`, `Papers.arxiv_2410_01951.tripleTupleAt`,
  `Papers.arxiv_2410_01951.topTriple`, `Papers.arxiv_2410_01951.tripleStepMove`,
  `Papers.arxiv_2410_01951.tripleInvolution`: triple coin game and parity-compensating
  involution.
* `Papers.arxiv_2410_01951.tripleDeficit`, `Papers.arxiv_2410_01951.tripleWeight`,
  `Papers.arxiv_2410_01951.triplePotential`, `Papers.arxiv_2410_01951.lem_triple`:
  triple exponential potential recurrence and lower bound on `posc_τ(1) + posc_τ(2) + posc_τ(3)`.
* `Papers.arxiv_2410_01951.thm_sw_unique_sqrt_eps`,
  `Papers.arxiv_2410_01951.thm_sw_unique_eps`, `Papers.arxiv_2410_01951.swUniqueRounds`,
  `Papers.arxiv_2410_01951.isListFeedbackCode_swUniqueRounds`,
  `Papers.arxiv_2410_01951.thm_sw_unique_feedbackCode`: sharp unique-decoding repairs.

## Source correspondence

* `SW-3.7.tex:13-19` (Theorem 4.1, Spencer-Winkler unique decoding claim) →
  `counterexample_sw_unique_linear_inv_eps`, `not_isListDecodableProtocol_sw_unique_linear_inv_eps`,
  `thm_sw_unique_sqrt_eps`, `thm_sw_unique_eps`, `isListFeedbackCode_swUniqueRounds`,
  `thm_sw_unique_feedbackCode`

## Formalization Notes

In `SW-3.7.tex:13-19`, the restated Spencer-Winkler unique-decoding bound claims that at
blocklength `n = k / ε`, `posc_n(2) > (1/3 - O(ε)) * n` holds against all Eve strategies. At
`n = k / ε`, the true fluctuation below `1 / 3` is `Θ(√ε)` rather than `O(ε)`:
`counterexample_sw_unique_linear_inv_eps` constructs `ε ∈ (0, 1)`, `k ≥ 2`, `n = k / ε`, and an
adversarial schedule forcing `posc_n(2) ≤ (1/3 - Cε) * n` for any `C : ℝ`. The two sharp
repairs hold under standard Lean axioms: `thm_sw_unique_sqrt_eps` gives `(1/3 - 2√ε) * n` at
`n = ⌈k / ε⌉₊`, while `thm_sw_unique_eps` and `thm_sw_unique_feedbackCode` achieve `(1/3 - O(ε))`
at `n = O(k / ε^3)`.
-/

public section

namespace Papers.arxiv_2410_01951

open Finset

/-! ### Section 1: Cumulative-Count and Binomial Counterexample at `n = k / ε` -/

private def cnt {K : ℕ} (pos : Fin K → ℕ) (v : ℕ) : ℕ :=
  #{x : Fin K | pos x ≤ v}

private lemma cnt_le_card {K : ℕ} (pos : Fin K → ℕ) (v : ℕ) : cnt pos v ≤ K := by
  simpa [cnt] using card_filter_le (univ : Finset (Fin K)) (fun x ↦ pos x ≤ v)

private lemma posc_le_iff_lt_cnt {K : ℕ} (pos : Fin K → ℕ) (i : Fin K) (v : ℕ) :
    posc pos i ≤ v ↔ i.val < cnt pos v :=
  posc_le_iff_lt_card_filter pos i v

private lemma cnt_swStep_false_zero {K : ℕ} (pos : Fin K → ℕ) :
    (cnt pos 0 + 1) / 2 ≤ cnt (swStep pos false) 0 := by
  have hK0 := cnt_le_card pos 0
  let f : Fin ((cnt pos 0 + 1) / 2) → {x : Fin K // swStep pos false x ≤ 0} :=
    fun r ↦ ⟨coinAt pos ⟨2 * r.val, by omega⟩, by
      have hle : posc pos ⟨2 * r.val, by omega⟩ ≤ 0 :=
        (posc_le_iff_lt_cnt pos _ 0).mpr (by dsimp; omega)
      have hev : Even (2 * r.val) := ⟨r.val, by omega⟩
      rw [swStep_coinAt_false]; simp [hle, hev]⟩
  have hf : Function.Injective f := fun a b hab ↦ Fin.ext <| by
    have := congr_arg Fin.val ((coinAt pos).injective (congr_arg Subtype.val hab))
    dsimp [f] at this; omega
  simpa [cnt, Fintype.card_subtype] using Fintype.card_le_of_injective f hf

private lemma cnt_swStep_false_succ {K : ℕ} (pos : Fin K → ℕ) (v : ℕ) :
    cnt pos v / 2 + (cnt pos (v + 1) + 1) / 2 ≤ cnt (swStep pos false) (v + 1) := by
  have hK1 := cnt_le_card pos v
  have hK2 := cnt_le_card pos (v + 1)
  let A := cnt pos v / 2
  let B := (cnt pos (v + 1) + 1) / 2
  let g : Fin (A + B) → Fin K := fun r ↦
    if hr : r.val < A then coinAt pos ⟨2 * r.val + 1, by omega⟩
    else coinAt pos ⟨2 * (r.val - A), by omega⟩
  have hg : ∀ r : Fin (A + B), swStep pos false (g r) ≤ v + 1 := fun r ↦ by
    dsimp [g]; split_ifs with hr
    · rw [swStep_coinAt_false]
      have hle : posc pos ⟨2 * r.val + 1, by omega⟩ ≤ v :=
        (posc_le_iff_lt_cnt pos _ v).mpr (by dsimp; omega)
      have hnev : ¬ Even (2 * r.val + 1) := by rw [Nat.even_iff]; omega
      simp [hnev]; omega
    · rw [swStep_coinAt_false]
      have hle : posc pos ⟨2 * (r.val - A), by omega⟩ ≤ v + 1 :=
        (posc_le_iff_lt_cnt pos _ (v + 1)).mpr (by dsimp; omega)
      have hev : Even (2 * (r.val - A)) := ⟨r.val - A, by omega⟩
      simpa [hev] using hle
  let f : Fin (A + B) → {x : Fin K // swStep pos false x ≤ v + 1} := fun r ↦ ⟨g r, hg r⟩
  have hf : Function.Injective f := fun r s hrs ↦ by
    have hgr : g r = g s := congr_arg Subtype.val hrs
    dsimp [g] at hgr
    split_ifs at hgr with hr hs <;>
      have hv := congr_arg Fin.val ((coinAt pos).injective hgr) <;>
      dsimp at hv <;> exact Fin.ext (by omega)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_subtype] at hc
  exact hc

private lemma cnt_swTrajectory_false_ge (K t v : ℕ) :
    K * ∑ j ∈ range (v + 1), t.choose j ≤
      2 ^ t * cnt (swTrajectory K (fun _ ↦ false) t) v + t * 2 ^ t := by
  induction t generalizing v with
  | zero =>
    have hsum : ∑ j ∈ range (v + 1), Nat.choose 0 j = 1 := by
      rw [sum_range_succ']; simp [Nat.choose_zero_succ]
    have hcnt : cnt (swTrajectory K (fun _ ↦ false) 0) v = K := by simp [cnt]
    rw [hsum, hcnt]; simp
  | succ t ih =>
    rw [swTrajectory_succ]
    cases v with
    | zero =>
      have hstep : cnt (swTrajectory K (fun _ ↦ false) t) 0 ≤
          2 * cnt (swStep (swTrajectory K (fun _ ↦ false) t) false) 0 := by
        have := cnt_swStep_false_zero (swTrajectory K (fun _ ↦ false) t); omega
      have hpow_le : t * 2 ^ t ≤ (t + 1) * 2 ^ (t + 1) := by
        rw [pow_succ']
        exact (Nat.mul_le_mul_right _ (Nat.le_succ t)).trans
          (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide)))
      calc
        K * ∑ j ∈ range 1, (t + 1).choose j = K * ∑ j ∈ range 1, t.choose j := by simp
        _ ≤ 2 ^ t * cnt (swTrajectory K (fun _ ↦ false) t) 0 + t * 2 ^ t := ih 0
        _ ≤ 2 ^ t * (2 * cnt (swStep (swTrajectory K (fun _ ↦ false) t) false) 0) +
              t * 2 ^ t := by gcongr
        _ = 2 ^ (t + 1) * cnt (swStep (swTrajectory K (fun _ ↦ false) t) false) 0 +
              t * 2 ^ t := by rw [pow_succ']; ring
        _ ≤ 2 ^ (t + 1) * cnt (swStep (swTrajectory K (fun _ ↦ false) t) false) 0 +
              (t + 1) * 2 ^ (t + 1) := Nat.add_le_add_left hpow_le _
    | succ v =>
      have hsum_split : ∑ j ∈ range (v + 2), (t + 1).choose j =
          (∑ j ∈ range (v + 2), t.choose j) + ∑ j ∈ range (v + 1), t.choose j := by
        rw [sum_range_succ' (fun j ↦ (t + 1).choose j) (v + 1),
          sum_range_succ' (fun j ↦ t.choose j) (v + 1)]
        have hsucc : ∑ k ∈ range (v + 1), (t + 1).choose (k + 1) =
            (∑ k ∈ range (v + 1), t.choose k) + ∑ k ∈ range (v + 1), t.choose (k + 1) := by
          simp_rw [Nat.choose_succ_succ, sum_add_distrib]
        rw [hsucc, Nat.choose_zero_right, Nat.choose_zero_right]; omega
      have hstep : cnt (swTrajectory K (fun _ ↦ false) t) v +
            cnt (swTrajectory K (fun _ ↦ false) t) (v + 1) ≤
          2 * cnt (swStep (swTrajectory K (fun _ ↦ false) t) false) (v + 1) + 2 := by
        have := cnt_swStep_false_succ (swTrajectory K (fun _ ↦ false) t) v; omega
      calc
        K * ∑ j ∈ range (v + 2), (t + 1).choose j
            = K * ∑ j ∈ range (v + 2), t.choose j + K * ∑ j ∈ range (v + 1), t.choose j := by
          rw [hsum_split, Nat.mul_add]
        _ ≤ (2 ^ t * cnt (swTrajectory K (fun _ ↦ false) t) (v + 1) + t * 2 ^ t) +
              (2 ^ t * cnt (swTrajectory K (fun _ ↦ false) t) v + t * 2 ^ t) :=
          Nat.add_le_add (ih (v + 1)) (ih v)
        _ = 2 ^ t * (cnt (swTrajectory K (fun _ ↦ false) t) v +
              cnt (swTrajectory K (fun _ ↦ false) t) (v + 1)) + 2 * t * 2 ^ t := by ring
        _ ≤ 2 ^ t * (2 * cnt (swStep (swTrajectory K (fun _ ↦ false) t) false) (v + 1) + 2) +
              2 * t * 2 ^ t := by gcongr
        _ = 2 ^ (t + 1) * cnt (swStep (swTrajectory K (fun _ ↦ false) t) false) (v + 1) +
              (t + 1) * 2 ^ (t + 1) := by rw [pow_succ']; ring

private lemma two_pow_le_mul_central_choose (h : ℕ) :
    2 ^ (2 * h) ≤ (2 * h + 1) * (2 * h).choose h := by
  have hle : ∑ j ∈ range (2 * h + 1), (2 * h).choose j ≤
      ∑ _ ∈ range (2 * h + 1), (2 * h).choose h := sum_le_sum fun j _ ↦ by
    simpa [Nat.mul_div_right h (by decide : 0 < 2)] using Nat.choose_le_middle j (2 * h)
  simpa [Nat.sum_range_choose] using hle

private lemma choose_middle_le_exp_shift {h Δ : ℕ} (hh : 1 ≤ h) (hΔ : 2 * Δ ≤ h) :
    ∀ d ≤ Δ, ((2 * h).choose h : ℝ) ≤
      ((2 * h).choose (h - d) : ℝ) * Real.exp (4 * (d : ℝ) * (Δ : ℝ) / (h : ℝ)) := by
  intro d hd
  induction d with
  | zero => simp
  | succ d ih =>
    have ihd := ih (Nat.le_of_succ_le hd)
    have hhd : d < h := by omega
    have hrel : ((2 * h).choose (h - d) : ℝ) * ((h - d : ℕ) : ℝ) =
        ((2 * h).choose (h - (d + 1)) : ℝ) * ((h + d + 1 : ℕ) : ℝ) := by
      have hid := Nat.choose_succ_right_eq (2 * h) (h - d - 1)
      rw [show h - d - 1 + 1 = h - d by omega, show 2 * h - (h - d - 1) = h + d + 1 by omega,
        show h - d - 1 = h - (d + 1) by omega] at hid
      exact_mod_cast hid
    have hsub_pos : (0 : ℝ) < ((h - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - d)
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hratio : ((h + d + 1 : ℕ) : ℝ) / ((h - d : ℕ) : ℝ) ≤
        Real.exp (4 * (Δ : ℝ) / (h : ℝ)) := by
      have hcast_sub : ((h - d : ℕ) : ℝ) = (h : ℝ) - (d : ℝ) := Nat.cast_sub (by omega)
      have hsub_ge : (h : ℝ) / 2 ≤ ((h - d : ℕ) : ℝ) := by
        have : (2 : ℝ) * (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 2 * d ≤ h)
        linarith
      have hnum_le : 2 * (d : ℝ) + 1 ≤ 2 * (Δ : ℝ) := by
        exact_mod_cast (by omega : 2 * d + 1 ≤ 2 * Δ)
      have hfrac : (2 * (d : ℝ) + 1) / ((h - d : ℕ) : ℝ) ≤ 4 * (Δ : ℝ) / (h : ℝ) := by
        have h1 := div_le_div₀ (by positivity) hnum_le (by positivity) hsub_ge
        have h2 : (2 * (Δ : ℝ)) / ((h : ℝ) / 2) = 4 * (Δ : ℝ) / (h : ℝ) := by field_simp; ring
        linarith
      have hsplit : ((h + d + 1 : ℕ) : ℝ) / ((h - d : ℕ) : ℝ) =
          1 + (2 * (d : ℝ) + 1) / ((h - d : ℕ) : ℝ) := by
        have hne : (h : ℝ) - (d : ℝ) ≠ 0 := by rw [← hcast_sub]; exact hsub_pos.ne'
        rw [hcast_sub]; push_cast; field_simp [hne]; ring
      rw [hsplit]
      exact (add_le_add_right hfrac 1).trans
        (by linarith [Real.add_one_le_exp (4 * (Δ : ℝ) / (h : ℝ))])
    have hstep_r : ((2 * h).choose (h - d) : ℝ) ≤
        ((2 * h).choose (h - (d + 1)) : ℝ) * Real.exp (4 * (Δ : ℝ) / (h : ℝ)) := by
      have hdiv : ((2 * h).choose (h - d) : ℝ) =
          ((2 * h).choose (h - (d + 1)) : ℝ) * (((h + d + 1 : ℕ) : ℝ) / ((h - d : ℕ) : ℝ)) := by
        field_simp [hsub_pos.ne']; linarith
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
    have hexp_mul : Real.exp (4 * (Δ : ℝ) / (h : ℝ)) *
        Real.exp (4 * (d : ℝ) * (Δ : ℝ) / (h : ℝ)) =
        Real.exp (4 * ((d + 1 : ℕ) : ℝ) * (Δ : ℝ) / (h : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc
      ((2 * h).choose h : ℝ) ≤
          ((2 * h).choose (h - d) : ℝ) * Real.exp (4 * (d : ℝ) * (Δ : ℝ) / (h : ℝ)) := ihd
      _ ≤ (((2 * h).choose (h - (d + 1)) : ℝ) * Real.exp (4 * (Δ : ℝ) / (h : ℝ))) *
            Real.exp (4 * (d : ℝ) * (Δ : ℝ) / (h : ℝ)) :=
          mul_le_mul_of_nonneg_right hstep_r (Real.exp_pos _).le
      _ = ((2 * h).choose (h - (d + 1)) : ℝ) *
            Real.exp (4 * ((d + 1 : ℕ) : ℝ) * (Δ : ℝ) / (h : ℝ)) := by
          rw [mul_assoc, hexp_mul]

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h0 := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
  rw [Real.exp_neg] at h
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h hexp_pos.le
  rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
  linarith

private lemma choose_middle_le_pow_mul_sub {h Δ a : ℕ} (hh : 1 ≤ h) (hΔ : 2 * Δ ≤ h)
    (ha : 8 * Δ ^ 2 ≤ h * a) : (2 * h).choose h ≤ 2 ^ a * (2 * h).choose (h - Δ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have ha_real : 4 * (Δ : ℝ) * (Δ : ℝ) / (h : ℝ) ≤ (a : ℝ) * (1 / 2 : ℝ) := by
    have h8 : 8 * (Δ : ℝ) ^ 2 ≤ (h : ℝ) * (a : ℝ) := by exact_mod_cast ha
    rw [div_le_iff₀ hh_pos]; linarith
  have hexp_le : Real.exp (4 * (Δ : ℝ) * (Δ : ℝ) / (h : ℝ)) ≤ (2 : ℝ) ^ a := by
    calc Real.exp (4 * (Δ : ℝ) * (Δ : ℝ) / (h : ℝ)) ≤ Real.exp ((a : ℝ) * (1 / 2 : ℝ)) :=
          Real.exp_le_exp.mpr ha_real
      _ = (Real.exp (1 / 2 : ℝ)) ^ a := by rw [Real.exp_nat_mul]
      _ ≤ (2 : ℝ) ^ a := by gcongr; exact exp_half_le_two
  have hbound : ((2 * h).choose h : ℝ) ≤ ((2 ^ a * (2 * h).choose (h - Δ) : ℕ) : ℝ) := by
    push_cast
    calc ((2 * h).choose h : ℝ) ≤
          ((2 * h).choose (h - Δ) : ℝ) * Real.exp (4 * (Δ : ℝ) * (Δ : ℝ) / (h : ℝ)) :=
          choose_middle_le_exp_shift hh hΔ Δ le_rfl
      _ ≤ ((2 * h).choose (h - Δ) : ℝ) * (2 : ℝ) ^ a :=
          mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ a * ((2 * h).choose (h - Δ) : ℝ) := by ring
  exact_mod_cast hbound

private lemma pow_four_le_two_pow {u : ℕ} (hu : 16 ≤ u) : u ^ 4 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    have hu1 : 1 ≤ u := by omega
    have hu2 : u ≤ u ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left u hu1
    have hu3 : u ^ 2 ≤ u ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hu1
    have hu4 : 16 * u ^ 3 ≤ u ^ 4 := by
      have := Nat.mul_le_mul_left (u ^ 3) hu
      rwa [← pow_succ, mul_comm] at this
    have hexp : (u + 1) ^ 4 = u ^ 4 + 4 * u ^ 3 + 6 * u ^ 2 + 4 * u + 1 := by ring
    calc (u + 1) ^ 4 ≤ 2 * u ^ 4 := by omega
      _ ≤ 2 * 2 ^ u := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (u + 1) := by rw [pow_succ']

private lemma counterexample_params_aux (C : ℝ) (C' s M r k n q Δ h v : ℕ)
    (hC1 : 1 ≤ C') (hC_le : C ≤ (C' : ℝ))
    (hs_def : s = 12 * C' + 4) (hM_def : M = s ^ 2) (hr_def : r = 64 * s ^ 4)
    (hk_def : k = 3 * r) (hn_def : n = M * k) (hq_def : q = 2 * C' * r)
    (hΔ_def : Δ = 3 * q) (hh_def : h = s ^ 2 * r + q) (hv_def : v = h - Δ) :
    let ε : ℝ := 1 / (M : ℝ)
    ∃ choices : Fin n → Bool,
      0 < ε ∧ ε < 1 ∧ 2 ≤ k ∧ 1 ≤ n ∧ (n : ℝ) = (k : ℝ) / ε ∧
        ∀ h1 : 1 < 2 ^ k,
          (posc (playCoinGame (swBobStrategy (2 ^ k) n) choices (Fin.last n)) ⟨1, h1⟩ : ℝ) ≤
            (1 / 3 - C * ε) * (n : ℝ) := by
  intro ε
  have hs16 : 16 ≤ s := by omega
  have hM256 : 256 ≤ M := by rw [hM_def, sq]; exact Nat.mul_le_mul hs16 hs16
  have hr1 : 16 ≤ r := by
    have : 1 ≤ s ^ 4 := Nat.one_le_pow 4 s (by omega)
    rw [hr_def]; omega
  have hk2 : 2 ≤ k := by omega
  have hn1 : 1 ≤ n := by rw [hn_def]; exact Nat.mul_pos (by omega) (by omega)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by
    dsimp [ε]; rw [div_lt_one (by exact_mod_cast (by omega : 0 < M))]
    exact_mod_cast (by omega : 1 < M)
  have hnk : (n : ℝ) = (k : ℝ) / ε := by
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    dsimp [ε]; rw [hn_def]; push_cast; field_simp [hM0]
  have hs_C : 12 * C' < s := by omega
  have hs2_C : 144 * C' ^ 2 ≤ s ^ 2 := by nlinarith only [hs_C]
  have h2Δ_le_h : 2 * Δ ≤ h := by
    have h1 : 12 * C' * r ≤ s ^ 2 * r :=
      Nat.mul_le_mul_right r (hs_C.le.trans (by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)))
    have h2 : 2 * Δ = 12 * C' * r := by rw [hΔ_def, hq_def]; ring
    rw [h2, hh_def]; omega
  have hh1 : 1 ≤ h := by
    have : 1 ≤ s ^ 2 * r := Nat.mul_pos (by positivity) (by omega)
    rw [hh_def]; omega
  have h8Δ : 8 * Δ ^ 2 ≤ h * (2 * r) := by
    have h8eq : 8 * Δ ^ 2 = 2 * (144 * C' ^ 2) * r ^ 2 := by rw [hΔ_def, hq_def]; ring
    calc 8 * Δ ^ 2 = 2 * (144 * C' ^ 2) * r ^ 2 := h8eq
      _ ≤ 2 * s ^ 2 * r ^ 2 := by gcongr
      _ = (s ^ 2 * r) * (2 * r) := by ring
      _ ≤ h * (2 * r) := by rw [hh_def]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hq_le : 2 * q ≤ s ^ 2 * r := by
    have h1 : 4 * C' ≤ s ^ 2 := by
      have : s ≤ s ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc 2 * q = (4 * C') * r := by rw [hq_def]; ring
      _ ≤ s ^ 2 * r := Nat.mul_le_mul_right r h1
  have hv_eq : v = s ^ 2 * r - 2 * q := by omega
  have h2hv : 2 * h + v = n := by
    have hn_eq : n = 3 * (s ^ 2 * r) := by rw [hn_def, hM_def, hk_def]; ring
    omega
  have hchoose_shift : (2 * h).choose h ≤ 2 ^ (2 * r) * (2 * h).choose v := by
    rw [hv_def]; exact choose_middle_le_pow_mul_sub hh1 h2Δ_le_h h8Δ
  have h2h_le_r2 : 2 * h + 2 ≤ r ^ 2 := by
    have h2h_le : 2 * h ≤ 4 * s ^ 2 * r := by
      have : 2 * h = 2 * (s ^ 2 * r) + 2 * q := by rw [hh_def]; ring
      have : 4 * s ^ 2 * r = 4 * (s ^ 2 * r) := by ring
      omega
    have h3 : 4 * s ^ 2 + 2 ≤ 64 * s ^ 4 := by
      have : s ^ 2 ≤ s ^ 4 := by
        rw [show s ^ 4 = s ^ 2 * s ^ 2 by ring]; exact Nat.le_mul_of_pos_left _ (by positivity)
      nlinarith only [this, hs16]
    have h4 : (4 * s ^ 2 + 2) * r ≤ r ^ 2 := by
      simpa [← hr_def, ← sq] using Nat.mul_le_mul_right r h3
    have h5 : 4 * s ^ 2 * r + 2 ≤ (4 * s ^ 2 + 2) * r := by
      have : 4 * s ^ 2 * r + 2 * r = (4 * s ^ 2 + 2) * r := by ring
      omega
    omega
  have hr_pow : (2 * h + 1) * (2 * h + 2) ≤ 2 ^ r := by
    have h1 : (2 * h + 1) * (2 * h + 2) ≤ r ^ 2 * r ^ 2 :=
      Nat.mul_le_mul (by omega) h2h_le_r2
    exact (h1.trans_eq (by ring)).trans (pow_four_le_two_pow hr1)
  have hcnt_v : 2 ≤ cnt (swTrajectory (2 ^ k) (fun _ ↦ false) (2 * h)) v := by
    have hv_sum : (2 * h).choose v ≤ ∑ j ∈ range (v + 1), (2 * h).choose j :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self v))
    have hpow_k : 2 ^ r * 2 ^ (2 * r) = 2 ^ k := by rw [← pow_add, hk_def]; ring_nf
    have hkey : (2 * h + 2) * 2 ^ (2 * h) ≤
        2 ^ (2 * h) * cnt (swTrajectory (2 ^ k) (fun _ ↦ false) (2 * h)) v +
          2 * h * 2 ^ (2 * h) := calc
      (2 * h + 2) * 2 ^ (2 * h) ≤
          (2 * h + 2) * ((2 * h + 1) * (2 * h).choose h) :=
        Nat.mul_le_mul_left _ (two_pow_le_mul_central_choose h)
      _ = (2 * h + 1) * (2 * h + 2) * (2 * h).choose h := by ring
      _ ≤ 2 ^ r * (2 ^ (2 * r) * (2 * h).choose v) := Nat.mul_le_mul hr_pow hchoose_shift
      _ = 2 ^ k * (2 * h).choose v := by rw [← mul_assoc, hpow_k]
      _ ≤ 2 ^ k * ∑ j ∈ range (v + 1), (2 * h).choose j := Nat.mul_le_mul_left _ hv_sum
      _ ≤ 2 ^ (2 * h) * cnt (swTrajectory (2 ^ k) (fun _ ↦ false) (2 * h)) v +
            2 * h * 2 ^ (2 * h) := cnt_swTrajectory_false_ge (2 ^ k) (2 * h) v
    have hkey2 : 2 ^ (2 * h) * 2 ≤
        2 ^ (2 * h) * cnt (swTrajectory (2 ^ k) (fun _ ↦ false) (2 * h)) v := by
      have : (2 * h + 2) * 2 ^ (2 * h) = 2 ^ (2 * h) * 2 + 2 * h * 2 ^ (2 * h) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hkey2 Nat.one_le_two_pow
  let f : ℕ → Bool := fun t ↦ decide (2 * h ≤ t)
  let choices : Fin n → Bool := fun t ↦ f t.val
  refine ⟨choices, hε0, hε1, hk2, hn1, hnk, fun h1 ↦ ?_⟩
  have htraj_play :
      playCoinGame (swBobStrategy (2 ^ k) n) choices (Fin.last n) = swTrajectory (2 ^ k) f n := by
    rw [playCoinGame_swBobStrategy, Fin.val_last]
    exact swTrajectory_congr fun t ht ↦ by simp [choices, ht]
  have htraj_2h :
      swTrajectory (2 ^ k) f (2 * h) = swTrajectory (2 ^ k) (fun _ ↦ false) (2 * h) :=
    swTrajectory_congr fun t ht ↦ by simp [f, ht]
  have hpos1_2h : posc (swTrajectory (2 ^ k) f (2 * h)) ⟨1, h1⟩ ≤ v := by
    rw [htraj_2h, posc_le_iff_lt_cnt]; exact lt_of_lt_of_le (by simp) hcnt_v
  have hpos0_2h : posc (swTrajectory (2 ^ k) f (2 * h)) ⟨0, Nat.one_le_two_pow⟩ = 0 := by
    rw [htraj_2h]
    simpa using posc_zero_swTrajectory_false (Nat.one_le_two_pow (n := k)) (fun _ ↦ false)
      (Nat.zero_le _) (fun _ _ _ ↦ rfl)
  have hnocatch := clm_nocatchup f (i := ⟨0, Nat.one_le_two_pow⟩) h1 (t := 2 * h) (t' := n)
    (by omega) (fun t ht _ ↦ by simp [f, ht])
  have hpos1_n : posc (swTrajectory (2 ^ k) f n) ⟨1, h1⟩ ≤ v := by
    have hle : max (posc (swTrajectory (2 ^ k) f (2 * h)) ⟨1, h1⟩)
        (posc (swTrajectory (2 ^ k) f (2 * h)) ⟨0, Nat.one_le_two_pow⟩ + (n - 2 * h)) ≤ v := by
      rw [hpos0_2h]; omega
    exact hnocatch.trans hle
  rw [htraj_play]
  have hv_cast : (posc (swTrajectory (2 ^ k) f n) ⟨1, h1⟩ : ℝ) ≤ (v : ℝ) := by
    exact_mod_cast hpos1_n
  have hv_rhs : (v : ℝ) ≤ (1 / 3 - C * ε) * (n : ℝ) := by
    have hv_real : (v : ℝ) = ((s ^ 2 * r : ℕ) : ℝ) - 2 * ((q : ℕ) : ℝ) := by
      rw [hv_eq, Nat.cast_sub hq_le]; push_cast; rfl
    have hnrhs : (1 / 3 - C * ε) * (n : ℝ) = ((s ^ 2 * r : ℕ) : ℝ) - 3 * C * (r : ℝ) := by
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      rw [hnk]; dsimp [ε]; rw [hM_def, hk_def]; push_cast; field_simp [hs0]
    have hq_real : (q : ℝ) = 2 * (C' : ℝ) * (r : ℝ) := by rw [hq_def]; push_cast; ring
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    rw [hv_real, hnrhs]; nlinarith only [hC_le, hq_real, hr0]
  exact hv_cast.trans hv_rhs

/-- Explicit counterexample to `posc_n(2) > (1/3 - O(ε)) * n` at blocklength `n = k / ε`: for
every constant `C : ℝ`, there exist `ε ∈ (0, 1)`, `k ≥ 2`, `n = k / ε`, and an Eve choice
sequence in the Spencer-Winkler coin game on `2^k` coins forcing `posc_n(2) ≤ (1/3 - Cε) * n`. -/
theorem counterexample_sw_unique_linear_inv_eps (C : ℝ) :
    ∃ (ε : ℝ) (k n : ℕ) (choices : Fin n → Bool),
      0 < ε ∧ ε < 1 ∧ 2 ≤ k ∧ 1 ≤ n ∧ (n : ℝ) = (k : ℝ) / ε ∧
        ∀ h1 : 1 < 2 ^ k,
          (posc (playCoinGame (swBobStrategy (2 ^ k) n) choices (Fin.last n)) ⟨1, h1⟩ : ℝ) ≤
            (1 / 3 - C * ε) * (n : ℝ) := by
  let C' : ℕ := max 1 ⌈C⌉₊
  let s : ℕ := 12 * C' + 4
  let M : ℕ := s ^ 2
  let r : ℕ := 64 * s ^ 4
  let k : ℕ := 3 * r
  let n : ℕ := M * k
  let q : ℕ := 2 * C' * r
  let Δ : ℕ := 3 * q
  let h : ℕ := s ^ 2 * r + q
  let v : ℕ := h - Δ
  have hC_le : C ≤ (C' : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_right 1 ⌈C⌉₊)
  obtain ⟨choices, hε0, hε1, hk2, hn1, hnk, hposc⟩ :=
    counterexample_params_aux C C' s M r k n q Δ h v (le_max_left _ _) hC_le
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨1 / (M : ℝ), k, n, choices, hε0, hε1, hk2, hn1, hnk, hposc⟩

/-- Protocol-level failure of `(1, 1/3 - Cε)`-list decodability of `swEncoder k n` at
linear-in-`1/ε` blocklength `n = k / ε` for every constant `C : ℝ`. -/
theorem not_isListDecodableProtocol_sw_unique_linear_inv_eps (C : ℝ) :
    ∃ (ε : ℝ) (k n : ℕ), 0 < ε ∧ ε < 1 ∧ 2 ≤ k ∧ 1 ≤ n ∧ (n : ℝ) = (k : ℝ) / ε ∧
      ¬ ∃ decode, IsListDecodableProtocol 1 (1 / 3 - C * ε) ⟨swEncoder k n, decode⟩ := by
  obtain ⟨ε, k, n, choices, hε0, hε1, hk2, hn1, hnk, hposc⟩ :=
    counterexample_sw_unique_linear_inv_eps C
  refine ⟨ε, k, n, hε0, hε1, hk2, hn1, hnk, ?_⟩
  rw [exists_decoder_isListDecodable_iff_bobWinsCoinGame, not_bobWinsCoinGame_iff,
    eveWinsCoinGame_def, encoderToBobStrategy_swEncoder]
  have h1 : 1 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 2)
    (Nat.pow_le_pow_right (by decide) hk2)
  exact ⟨choices, (eveWinsAtEnd_iff_posc_le h1 _).mpr (hposc h1)⟩

/-! ### Section 2: Triple Coin Game, Parity Involution, and Potential Bound -/

/-- Position `∑ x ∈ T, pos x` of a 3-element coin set `T` on board `pos`. -/
noncomputable def triplePos {K : ℕ} (pos : Fin K → ℕ)
    (T : {s : Finset (Fin K) // s.card = 3}) : ℝ :=
  ∑ x ∈ T.1, (pos x : ℝ)

theorem triplePos_def {K : ℕ} (pos : Fin K → ℕ) (T : {s : Finset (Fin K) // s.card = 3}) :
    triplePos pos T = ∑ x ∈ T.1, (pos x : ℝ) := by rfl

@[simp]
theorem triplePos_initPos {K : ℕ} (T : {s : Finset (Fin K) // s.card = 3}) :
    triplePos (initPos K) T = 0 := by simp [triplePos_def]

private lemma triplePos_eq_natCast {K : ℕ} (pos : Fin K → ℕ)
    (T : {s : Finset (Fin K) // s.card = 3}) :
    triplePos pos T = ((∑ x ∈ T.1, pos x : ℕ) : ℝ) := by rw [triplePos_def, Nat.cast_sum]

/-- The 3-element coin set `{c_t(i₀), c_t(i₁), c_t(i₂)}` indexed by a strictly increasing
3-tuple `I` of coin ranks on board `pos`. -/
def tripleTupleAt {K : ℕ} (pos : Fin K → ℕ)
    (I : {q : Fin 3 → Fin K // StrictMono q}) : {s : Finset (Fin K) // s.card = 3} :=
  ⟨univ.image (coinAt pos ∘ I.1), by
    rw [card_image_of_injective _ ((coinAt pos).injective.comp I.2.injective)]; simp⟩

theorem tripleTupleAt_def {K : ℕ} (pos : Fin K → ℕ) (I : {q : Fin 3 → Fin K // StrictMono q}) :
    (tripleTupleAt pos I).1 = univ.image (coinAt pos ∘ I.1) := by rfl

/-- Position of `tripleTupleAt pos I` in terms of sorted positions `posc pos`. -/
theorem triplePos_tripleTupleAt {K : ℕ} (pos : Fin K → ℕ)
    (I : {q : Fin 3 → Fin K // StrictMono q}) :
    triplePos pos (tripleTupleAt pos I) =
      (posc pos (I.1 0) : ℝ) + (posc pos (I.1 1) : ℝ) + (posc pos (I.1 2) : ℝ) := by
  rw [triplePos_def, tripleTupleAt_def,
    sum_image (fun a _ b _ hab ↦ ((coinAt pos).injective.comp I.2.injective) hab),
    Fin.sum_univ_three]
  simp only [Function.comp_apply, pos_coinAt]

/-- Monotonicity of `triplePos pos (tripleTupleAt pos I)` in coordinatewise rank order. -/
theorem triplePos_tripleTupleAt_mono {K : ℕ} (pos : Fin K → ℕ)
    {J I : {q : Fin 3 → Fin K // StrictMono q}} (hJI : ∀ r : Fin 3, J.1 r ≤ I.1 r) :
    triplePos pos (tripleTupleAt pos J) ≤ triplePos pos (tripleTupleAt pos I) := by
  rw [triplePos_tripleTupleAt, triplePos_tripleTupleAt]
  gcongr <;> exact posc_monotone pos (hJI _)

/-- The triple `{c_t(1), c_t(2), c_t(3)}` of the three smallest-positioned coins when `3 ≤ K`. -/
def topTriple {K : ℕ} (hK : 3 ≤ K) (pos : Fin K → ℕ) :
    {s : Finset (Fin K) // s.card = 3} :=
  tripleTupleAt pos ⟨fun r ↦ ⟨r.val, by omega⟩, fun _ _ hab ↦ hab⟩

@[simp]
theorem triplePos_topTriple {K : ℕ} (hK : 3 ≤ K) (pos : Fin K → ℕ) :
    triplePos pos (topTriple hK pos) =
      (posc pos ⟨0, by omega⟩ : ℝ) + (posc pos ⟨1, by omega⟩ : ℝ) +
        (posc pos ⟨2, by omega⟩ : ℝ) :=
  triplePos_tripleTupleAt pos ⟨fun r ↦ ⟨r.val, by omega⟩, fun _ _ hab ↦ hab⟩

private lemma strictMono_fin3_eq_of_mem {K : ℕ} {f g : Fin 3 → Fin K}
    (hf : StrictMono f) (hg : StrictMono g) (hsub : ∀ r : Fin 3, ∃ s : Fin 3, f r = g s) :
    f = g := by
  choose s hs_eq using fun r ↦ let ⟨s, hs⟩ := hsub r; (⟨s, hs.symm⟩ : ∃ s, g s = f r)
  have hs_mono : StrictMono s := fun a b hab ↦
    hg.lt_iff_lt.mp (by rw [hs_eq, hs_eq]; exact hf hab)
  have h01 := hs_mono (by decide : (0 : Fin 3) < 1)
  have h12 := hs_mono (by decide : (1 : Fin 3) < 2)
  have h23 : (s 2).val < 3 := (s 2).isLt
  funext r; rw [← hs_eq r]; congr 1
  fin_cases r <;> ext <;> simp <;> omega

/-- Equivalence between strictly increasing 3-tuples of ranks `Fin 3 → Fin K` and 3-element coin
subsets of `Fin K` induced by `coinAt pos`. -/
noncomputable def tripleTupleAtEquiv {K : ℕ} (pos : Fin K → ℕ) :
    {q : Fin 3 → Fin K // StrictMono q} ≃ {s : Finset (Fin K) // s.card = 3} where
  toFun := tripleTupleAt pos
  invFun T :=
    let S : Finset (Fin K) := T.1.image (coinAt pos).symm
    have hS : S.card = 3 := by
      rw [card_image_of_injective _ (coinAt pos).symm.injective, T.2]
    ⟨S.orderEmbOfFin hS, (S.orderEmbOfFin hS).strictMono⟩
  left_inv I := by
    apply Subtype.ext; dsimp only
    let S : Finset (Fin K) := (tripleTupleAt pos I).1.image (coinAt pos).symm
    have hS : S.card = 3 := by
      rw [card_image_of_injective _ (coinAt pos).symm.injective, (tripleTupleAt pos I).2]
    refine strictMono_fin3_eq_of_mem (S.orderEmbOfFin hS).strictMono I.2 fun r ↦ ?_
    have hmem : S.orderEmbOfFin hS r ∈ S := orderEmbOfFin_mem S hS r
    simp only [S, tripleTupleAt_def, mem_image, mem_univ, true_and, Function.comp_apply] at hmem
    obtain ⟨_, ⟨s, rfl⟩, hyeq⟩ := hmem
    rw [Equiv.symm_apply_apply] at hyeq; exact ⟨s, hyeq.symm⟩
  right_inv T := by
    ext x
    let S : Finset (Fin K) := T.1.image (coinAt pos).symm
    have hS : S.card = 3 := by
      rw [card_image_of_injective _ (coinAt pos).symm.injective, T.2]
    simp only [tripleTupleAt_def, mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨r, rfl⟩
      have hmem : S.orderEmbOfFin hS r ∈ S := orderEmbOfFin_mem S hS r
      simp only [S, mem_image] at hmem
      obtain ⟨y, hy, hy_eq⟩ := hmem
      rwa [show coinAt pos (S.orderEmbOfFin hS r) = y by rw [← hy_eq, Equiv.apply_symm_apply]]
    · intro hx
      have hmem : (coinAt pos).symm x ∈ Set.range (S.orderEmbOfFin hS) :=
        (range_orderEmbOfFin S hS).symm ▸ mem_image_of_mem _ hx
      obtain ⟨r, hr_eq⟩ := hmem
      exact ⟨r, by rw [hr_eq, Equiv.apply_symm_apply]⟩

@[simp]
theorem tripleTupleAtEquiv_apply {K : ℕ} (pos : Fin K → ℕ)
    (I : {q : Fin 3 → Fin K // StrictMono q}) :
    tripleTupleAtEquiv pos I = tripleTupleAt pos I := by rfl

/-- The number of 3-element coin subsets of `Fin K` is `K.choose 3`. -/
theorem card_triple {K : ℕ} :
    Fintype.card {s : Finset (Fin K) // s.card = 3} = K.choose 3 := by
  rw [Fintype.card_subtype]
  have hfilt : (univ : Finset (Finset (Fin K))).filter (fun s ↦ s.card = 3) =
      (univ : Finset (Fin K)).powersetCard 3 := by ext s; simp [mem_powersetCard]
  rw [hfilt, card_powersetCard, card_univ, Fintype.card_fin]

private noncomputable def swRankMove {K : ℕ} (moveOdd : Bool) (j : Fin K) : ℝ :=
  if decide (Even j.val) == moveOdd then 1 else 0

private lemma swStep_coinAt_eq_add_swRankMove {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (j : Fin K) :
    (swStep pos moveOdd (coinAt pos j) : ℝ) = (posc pos j : ℝ) + swRankMove moveOdd j := by
  cases moveOdd <;> by_cases he : Even j.val <;> simp [swRankMove, he]

/-- Single-round displacement of the triple `tripleTupleAt pos I` under `swStep pos moveOdd`. -/
noncomputable def tripleStepMove {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (I : {q : Fin 3 → Fin K // StrictMono q}) : ℝ :=
  triplePos (swStep pos moveOdd) (tripleTupleAt pos I) - triplePos pos (tripleTupleAt pos I)

theorem tripleStepMove_def {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (I : {q : Fin 3 → Fin K // StrictMono q}) :
    tripleStepMove pos moveOdd I =
      triplePos (swStep pos moveOdd) (tripleTupleAt pos I) -
        triplePos pos (tripleTupleAt pos I) := by rfl

private lemma tripleStepMove_eq_linear {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (I : {q : Fin 3 → Fin K // StrictMono q}) :
    tripleStepMove pos moveOdd I =
      swRankMove moveOdd (I.1 0) + swRankMove moveOdd (I.1 1) + swRankMove moveOdd (I.1 2) := by
  rw [tripleStepMove_def, triplePos_def, triplePos_tripleTupleAt, tripleTupleAt_def,
    sum_image (fun a _ b _ hab ↦ ((coinAt pos).injective.comp I.2.injective) hab),
    Fin.sum_univ_three]
  simp only [Function.comp_apply, swStep_coinAt_eq_add_swRankMove]; ring

/-- Exact expression for `tripleStepMove pos moveOdd I` as a sum of three indicator bits. -/
theorem tripleStepMove_eq {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (I : {q : Fin 3 → Fin K // StrictMono q}) :
    tripleStepMove pos moveOdd I =
      (if decide (Even (I.1 0).val) == moveOdd then (1 : ℝ) else 0) +
        (if decide (Even (I.1 1).val) == moveOdd then (1 : ℝ) else 0) +
        (if decide (Even (I.1 2).val) == moveOdd then (1 : ℝ) else 0) :=
  tripleStepMove_eq_linear pos moveOdd I

private def moveBit (moveOdd : Bool) (a : ℕ) : Bool :=
  decide (Even a) == moveOdd

private lemma same_moveBit_gap {moveOdd : Bool} {a b : ℕ} (hab : a < b)
    (h : moveBit moveOdd a = moveBit moveOdd b) : a + 2 ≤ b := by
  dsimp [moveBit] at h
  by_cases ha : Even a <;> by_cases hb : Even b
  · have := Nat.even_iff.mp ha; have := Nat.even_iff.mp hb; omega
  · cases moveOdd <;> simp only [ha, hb, decide_true, decide_false] at h <;> cases h
  · cases moveOdd <;> simp only [ha, hb, decide_true, decide_false] at h <;> cases h
  · have := mt Nat.even_iff.mpr ha; have := mt Nat.even_iff.mpr hb; omega

private lemma moveBit_sub_one {moveOdd : Bool} {a : ℕ} (ha : 1 ≤ a) :
    moveBit moveOdd (a - 1) = !(moveBit moveOdd a) := by
  have hiff : Even (a - 1) ↔ ¬ Even a := by rw [Nat.even_iff, Nat.even_iff]; omega
  dsimp [moveBit]; by_cases he : Even a <;> cases moveOdd <;> simp [hiff, he]

private lemma moveBit_add_one (moveOdd : Bool) (a : ℕ) :
    moveBit moveOdd (a + 1) = !(moveBit moveOdd a) := by
  simpa using (moveBit_sub_one (moveOdd := moveOdd) (a := a + 1) (by omega)).symm

private def mkTripleTuple {K : ℕ} (v₀ v₁ v₂ : ℕ) (h01 : v₀ < v₁) (h12 : v₁ < v₂)
    (h2K : v₂ < K) : {q : Fin 3 → Fin K // StrictMono q} :=
  ⟨![⟨v₀, by omega⟩, ⟨v₁, by omega⟩, ⟨v₂, h2K⟩], fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]; omega⟩

private def tryTriple {K : ℕ} (v₀ v₁ v₂ : ℕ)
    (fb : {q : Fin 3 → Fin K // StrictMono q}) : {q : Fin 3 → Fin K // StrictMono q} :=
  if h : v₀ < v₁ ∧ v₁ < v₂ ∧ v₂ < K then mkTripleTuple v₀ v₁ v₂ h.1 h.2.1 h.2.2 else fb

private lemma tryTriple_pos {K : ℕ} {v₀ v₁ v₂ : ℕ}
    {fb : {q : Fin 3 → Fin K // StrictMono q}}
    (h01 : v₀ < v₁) (h12 : v₁ < v₂) (h2K : v₂ < K) :
    tryTriple v₀ v₁ v₂ fb = mkTripleTuple v₀ v₁ v₂ h01 h12 h2K := by
  simp [tryTriple, h01, h12, h2K]

private lemma tryTriple_neg {K : ℕ} {v₀ v₁ v₂ : ℕ}
    {fb : {q : Fin 3 → Fin K // StrictMono q}}
    (h : ¬ (v₀ < v₁ ∧ v₁ < v₂ ∧ v₂ < K)) : tryTriple v₀ v₁ v₂ fb = fb := by
  simp [tryTriple, h]

@[simp]
private lemma mkTripleTuple_val_0 {K : ℕ} (v₀ v₁ v₂ : ℕ) (h01 : v₀ < v₁) (h12 : v₁ < v₂)
    (h2K : v₂ < K) : ((mkTripleTuple v₀ v₁ v₂ h01 h12 h2K).1 0).val = v₀ := rfl

@[simp]
private lemma mkTripleTuple_val_1 {K : ℕ} (v₀ v₁ v₂ : ℕ) (h01 : v₀ < v₁) (h12 : v₁ < v₂)
    (h2K : v₂ < K) : ((mkTripleTuple v₀ v₁ v₂ h01 h12 h2K).1 1).val = v₁ := rfl

@[simp]
private lemma mkTripleTuple_val_2 {K : ℕ} (v₀ v₁ v₂ : ℕ) (h01 : v₀ < v₁) (h12 : v₁ < v₂)
    (h2K : v₂ < K) : ((mkTripleTuple v₀ v₁ v₂ h01 h12 h2K).1 2).val = v₂ := rfl

private lemma tripleTuple_ext {K : ℕ} {I J : {q : Fin 3 → Fin K // StrictMono q}}
    (h0 : (I.1 0).val = (J.1 0).val) (h1 : (I.1 1).val = (J.1 1).val)
    (h2 : (I.1 2).val = (J.1 2).val) : I = J := by
  ext r; fin_cases r <;> assumption

private def tripleInvolutionMap {K : ℕ} (moveOdd : Bool)
    (I : {q : Fin 3 → Fin K // StrictMono q}) : {q : Fin 3 → Fin K // StrictMono q} :=
  match moveBit moveOdd (I.1 0).val, moveBit moveOdd (I.1 1).val,
        moveBit moveOdd (I.1 2).val with
  | false, false, false => tryTriple (I.1 0).val ((I.1 1).val - 1) ((I.1 2).val - 1) I
  | false, true,  true  => tryTriple (I.1 0).val ((I.1 1).val + 1) ((I.1 2).val + 1) I
  | _,     _,     _     => I

private lemma tripleInvolutionMap_eq {K : ℕ} (moveOdd : Bool)
    (I : {q : Fin 3 → Fin K // StrictMono q}) :
    tripleInvolutionMap moveOdd I =
      match moveBit moveOdd (I.1 0).val, moveBit moveOdd (I.1 1).val,
            moveBit moveOdd (I.1 2).val with
      | false, false, false => tryTriple (I.1 0).val ((I.1 1).val - 1) ((I.1 2).val - 1) I
      | false, true,  true  => tryTriple (I.1 0).val ((I.1 1).val + 1) ((I.1 2).val + 1) I
      | _,     _,     _     => I := rfl

private lemma tripleInvolutionMap_involutive {K : ℕ} (moveOdd : Bool) :
    Function.Involutive (tripleInvolutionMap (K := K) moveOdd) := by
  intro I
  have h01 : (I.1 0).val < (I.1 1).val := I.2 (by decide : (0 : Fin 3) < 1)
  have h12 : (I.1 1).val < (I.1 2).val := I.2 (by decide : (1 : Fin 3) < 2)
  have h2K : (I.1 2).val < K := (I.1 2).isLt
  rw [tripleInvolutionMap_eq moveOdd I]
  cases hb0 : moveBit moveOdd (I.1 0).val <;>
    cases hb1 : moveBit moveOdd (I.1 1).val <;>
    cases hb2 : moveBit moveOdd (I.1 2).val <;>
    dsimp only
  · have hg01 := same_moveBit_gap h01 (hb0.trans hb1.symm)
    have hg12 := same_moveBit_gap h12 (hb1.trans hb2.symm)
    rw [tryTriple_pos (by omega) (by omega) (by omega), tripleInvolutionMap_eq]
    have hn1 : moveBit moveOdd ((I.1 1).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb1]; rfl
    have hn2 : moveBit moveOdd ((I.1 2).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb2]; rfl
    simp only [mkTripleTuple_val_0, mkTripleTuple_val_1, mkTripleTuple_val_2, hb0, hn1, hn2]
    rw [tryTriple_pos (by omega) (by omega) (by omega)]
    exact tripleTuple_ext rfl (by simp; omega) (by simp; omega)
  case false.true.true =>
    have hg12 := same_moveBit_gap h12 (hb1.trans hb2.symm)
    by_cases hlt : (I.1 2).val + 1 < K
    · rw [tryTriple_pos (by omega) (by omega) hlt, tripleInvolutionMap_eq]
      have hn1 : moveBit moveOdd ((I.1 1).val + 1) = false := by rw [moveBit_add_one, hb1]; rfl
      have hn2 : moveBit moveOdd ((I.1 2).val + 1) = false := by rw [moveBit_add_one, hb2]; rfl
      simp only [mkTripleTuple_val_0, mkTripleTuple_val_1, mkTripleTuple_val_2, hb0, hn1, hn2]
      rw [tryTriple_pos (by omega) (by omega) (by omega)]
      exact tripleTuple_ext rfl (by simp) (by simp)
    · rw [tryTriple_neg (by omega), tripleInvolutionMap_eq]; simp only [hb0, hb1, hb2]
      exact tryTriple_neg (by omega)
  all_goals rw [tripleInvolutionMap_eq]; simp only [hb0, hb1, hb2]

/-- Explicit parity-compensating involution on strictly increasing 3-tuples of ranks in `Fin K`
pairing every stationary triple (`tripleStepMove = 0`) with a strictly smaller triple of
displacement `2`. -/
def tripleInvolution {K : ℕ} (moveOdd : Bool) :
    Equiv.Perm {q : Fin 3 → Fin K // StrictMono q} where
  toFun := tripleInvolutionMap moveOdd
  invFun := tripleInvolutionMap moveOdd
  left_inv := tripleInvolutionMap_involutive moveOdd
  right_inv := tripleInvolutionMap_involutive moveOdd

@[simp]
theorem tripleInvolution_symm {K : ℕ} (moveOdd : Bool) :
    (tripleInvolution (K := K) moveOdd).symm = tripleInvolution moveOdd := by rfl

@[simp]
theorem tripleInvolution_apply_apply {K : ℕ} (moveOdd : Bool)
    (I : {q : Fin 3 → Fin K // StrictMono q}) :
    tripleInvolution moveOdd (tripleInvolution moveOdd I) = I :=
  tripleInvolutionMap_involutive moveOdd I

private lemma tripleStepMove_eq_bits {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (I : {q : Fin 3 → Fin K // StrictMono q}) :
    tripleStepMove pos moveOdd I =
      (if moveBit moveOdd (I.1 0).val = true then (1 : ℝ) else 0) +
        (if moveBit moveOdd (I.1 1).val = true then 1 else 0) +
        (if moveBit moveOdd (I.1 2).val = true then 1 else 0) :=
  tripleStepMove_eq_linear pos moveOdd I

private lemma tripleStepMove_mkTripleTuple {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (v₀ v₁ v₂ : ℕ) (h01 : v₀ < v₁) (h12 : v₁ < v₂) (h2K : v₂ < K) :
    tripleStepMove pos moveOdd (mkTripleTuple v₀ v₁ v₂ h01 h12 h2K) =
      (if moveBit moveOdd v₀ = true then (1 : ℝ) else 0) +
        (if moveBit moveOdd v₁ = true then 1 else 0) +
        (if moveBit moveOdd v₂ = true then 1 else 0) :=
  tripleStepMove_eq_bits pos moveOdd _

/-- Properties of `tripleInvolution`: every bijected pair moves by at least `2` in total, and
every triple with `tripleStepMove < 1` actually has `tripleStepMove = 0` and maps to a strictly
smaller rank 3-tuple. -/
theorem tripleInvolution_spec {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (I : {q : Fin 3 → Fin K // StrictMono q}) :
    2 ≤ tripleStepMove pos moveOdd I +
        tripleStepMove pos moveOdd (tripleInvolution moveOdd I) ∧
      (tripleStepMove pos moveOdd I < 1 →
        tripleStepMove pos moveOdd I = 0 ∧
          (∀ r : Fin 3, (tripleInvolution moveOdd I).1 r ≤ I.1 r) ∧
          tripleInvolution moveOdd I ≠ I) := by
  have h01 : (I.1 0).val < (I.1 1).val := I.2 (by decide : (0 : Fin 3) < 1)
  have h12 : (I.1 1).val < (I.1 2).val := I.2 (by decide : (1 : Fin 3) < 2)
  have h2K : (I.1 2).val < K := (I.1 2).isLt
  change 2 ≤ tripleStepMove pos moveOdd I +
      tripleStepMove pos moveOdd (tripleInvolutionMap moveOdd I) ∧
    (tripleStepMove pos moveOdd I < 1 →
      tripleStepMove pos moveOdd I = 0 ∧
        (∀ r : Fin 3, (tripleInvolutionMap moveOdd I).1 r ≤ I.1 r) ∧
        tripleInvolutionMap moveOdd I ≠ I)
  rw [tripleInvolutionMap_eq moveOdd I]
  cases hb0 : moveBit moveOdd (I.1 0).val <;>
    cases hb1 : moveBit moveOdd (I.1 1).val <;>
    cases hb2 : moveBit moveOdd (I.1 2).val <;>
    dsimp only
  · have hg01 := same_moveBit_gap h01 (hb0.trans hb1.symm)
    have hg12 := same_moveBit_gap h12 (hb1.trans hb2.symm)
    rw [tryTriple_pos (by omega) (by omega) (by omega), tripleStepMove_mkTripleTuple,
      tripleStepMove_eq_bits]
    have hn1 : moveBit moveOdd ((I.1 1).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb1]; rfl
    have hn2 : moveBit moveOdd ((I.1 2).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb2]; rfl
    refine ⟨by simp [hb0, hb1, hb2, hn1, hn2]; norm_num,
      fun _ ↦ ⟨by simp [hb0, hb1, hb2], fun r ↦ ?_, fun heq ↦ ?_⟩⟩
    · rw [Fin.le_def]; fin_cases r <;> simp
    · have hv := congr_arg (fun T : {q : Fin 3 → Fin K // StrictMono q} ↦ (T.1 1).val) heq
      simp at hv; omega
  case false.true.true =>
    have hg12 := same_moveBit_gap h12 (hb1.trans hb2.symm)
    by_cases hlt : (I.1 2).val + 1 < K
    · rw [tryTriple_pos (by omega) (by omega) hlt, tripleStepMove_mkTripleTuple,
        tripleStepMove_eq_bits]
      have hn1 : moveBit moveOdd ((I.1 1).val + 1) = false := by rw [moveBit_add_one, hb1]; rfl
      have hn2 : moveBit moveOdd ((I.1 2).val + 1) = false := by rw [moveBit_add_one, hb2]; rfl
      simp [hb0, hb1, hb2, hn1, hn2]; norm_num
    · rw [tryTriple_neg (by omega), tripleStepMove_eq_bits]; simp [hb0, hb1, hb2]; norm_num
  all_goals rw [tripleStepMove_eq_bits]; simp [hb0, hb1, hb2]; norm_num

/-- Deficit `max(0, t - triplePos pos T)` measuring how far triple `T` lags behind `t`. -/
noncomputable def tripleDeficit {K : ℕ} (t : ℕ) (pos : Fin K → ℕ)
    (T : {s : Finset (Fin K) // s.card = 3}) : ℝ :=
  max 0 ((t : ℝ) - triplePos pos T)

theorem tripleDeficit_def {K : ℕ} (t : ℕ) (pos : Fin K → ℕ)
    (T : {s : Finset (Fin K) // s.card = 3}) :
    tripleDeficit t pos T = max 0 ((t : ℝ) - triplePos pos T) := by rfl

theorem tripleDeficit_nonneg {K : ℕ} (t : ℕ) (pos : Fin K → ℕ)
    (T : {s : Finset (Fin K) // s.card = 3}) : 0 ≤ tripleDeficit t pos T :=
  le_max_left 0 _

private lemma tripleDeficit_eq_zero_of_lt_one {K : ℕ} (t : ℕ) (pos : Fin K → ℕ)
    (T : {s : Finset (Fin K) // s.card = 3}) (hlt : tripleDeficit t pos T < 1) :
    tripleDeficit t pos T = 0 := by
  rw [tripleDeficit_def, triplePos_eq_natCast] at hlt ⊢
  set S : ℕ := ∑ x ∈ T.1, pos x
  by_cases hle : t ≤ S
  · exact max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr hle))
  · push Not at hle
    have hcast : (S : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast (hle : S + 1 ≤ t)
    linarith [le_max_right (0 : ℝ) ((t : ℝ) - (S : ℝ))]

/-- Exponential deficit weight `(1 + η) ^ (tripleDeficit t pos T)` of triple `T`. -/
noncomputable def tripleWeight {K : ℕ} (η : ℝ) (t : ℕ) (pos : Fin K → ℕ)
    (T : {s : Finset (Fin K) // s.card = 3}) : ℝ :=
  (1 + η) ^ tripleDeficit t pos T

theorem tripleWeight_def {K : ℕ} (η : ℝ) (t : ℕ) (pos : Fin K → ℕ)
    (T : {s : Finset (Fin K) // s.card = 3}) :
    tripleWeight η t pos T = (1 + η) ^ tripleDeficit t pos T := by rfl

theorem one_le_tripleWeight {K : ℕ} {η : ℝ} (hη : 0 ≤ η) (t : ℕ) (pos : Fin K → ℕ)
    (T : {s : Finset (Fin K) // s.card = 3}) : 1 ≤ tripleWeight η t pos T :=
  Real.one_le_rpow (by linarith) (tripleDeficit_nonneg t pos T)

/-- Total triple potential `∑ T, tripleWeight η t pos T` summed over all `K.choose 3` triples. -/
noncomputable def triplePotential {K : ℕ} (η : ℝ) (t : ℕ) (pos : Fin K → ℕ) : ℝ :=
  ∑ T : {s : Finset (Fin K) // s.card = 3}, tripleWeight η t pos T

theorem triplePotential_def {K : ℕ} (η : ℝ) (t : ℕ) (pos : Fin K → ℕ) :
    triplePotential η t pos =
      ∑ T : {s : Finset (Fin K) // s.card = 3}, tripleWeight η t pos T := by rfl

@[simp]
theorem triplePotential_initPos {K : ℕ} (η : ℝ) :
    triplePotential η 0 (initPos K) = (K.choose 3 : ℝ) := by
  rw [triplePotential_def]
  have h1 : ∀ T : {s : Finset (Fin K) // s.card = 3}, tripleWeight η 0 (initPos K) T = 1 :=
    fun T ↦ by simp [tripleWeight_def, tripleDeficit_def]
  simp only [h1, sum_const, card_univ, nsmul_one, card_triple]

private lemma avg_one_add_inv_le_exp_sq_half {η : ℝ} (hη : 0 < η) :
    ((1 + η) + (1 + η)⁻¹) / 2 ≤ Real.exp (η ^ 2 / 2) := by
  have hpos : 0 < 1 + η := by linarith
  have hident : 1 + η ^ 2 / 2 - ((1 + η) + (1 + η)⁻¹) / 2 = η ^ 3 / (2 * (1 + η)) := by
    field_simp; ring
  have h1 : 0 ≤ 1 + η ^ 2 / 2 - ((1 + η) + (1 + η)⁻¹) / 2 := hident ▸ by positivity
  linarith [Real.add_one_le_exp (η ^ 2 / 2)]

private lemma triple_claim_sum_bijected_of_lt {K : ℕ} {η : ℝ} (hη : 0 < η) (t : ℕ)
    (pos : Fin K → ℕ) (moveOdd : Bool) (I : {q : Fin 3 → Fin K // StrictMono q})
    (hlt : tripleStepMove pos moveOdd I < 1) :
    tripleWeight η (t + 1) (swStep pos moveOdd) (tripleTupleAt pos I) +
        tripleWeight η (t + 1) (swStep pos moveOdd)
          (tripleTupleAt pos (tripleInvolution moveOdd I)) ≤
      Real.exp (η ^ 2 / 2) *
          (tripleWeight η t pos (tripleTupleAt pos I) +
            tripleWeight η t pos (tripleTupleAt pos (tripleInvolution moveOdd I))) + η := by
  set J := tripleInvolution moveOdd I with hJ_def
  set x := tripleTupleAt pos I with hx_def
  set y := tripleTupleAt pos J with hy_def
  set pos' := swStep pos moveOdd with hpos'_def
  obtain ⟨hsum_move, hlt_prop⟩ := tripleInvolution_spec pos moveOdd I
  obtain ⟨hmoveI0, hJI_prop⟩ := hlt_prop hlt
  have hmoveJ : 2 ≤ tripleStepMove pos moveOdd J := by rw [← hJ_def] at hsum_move; linarith
  have hpos_yx : triplePos pos y ≤ triplePos pos x := triplePos_tripleTupleAt_mono pos hJI_prop.1
  have hdef_xy : tripleDeficit t pos x ≤ tripleDeficit t pos y := by
    rw [tripleDeficit_def, tripleDeficit_def]; exact max_le_max_left 0 (by linarith)
  have hB1 : 1 ≤ 1 + η := by linarith
  have hB_pos : 0 < 1 + η := by linarith
  have hw_xy : tripleWeight η t pos x ≤ tripleWeight η t pos y :=
    Real.rpow_le_rpow_of_exponent_le hB1 hdef_xy
  have hposx' : triplePos pos' x = triplePos pos x := by
    have h := tripleStepMove_def pos moveOdd I; rw [← hx_def, ← hpos'_def] at h; linarith
  have hposy' : triplePos pos y + 2 ≤ triplePos pos' y := by
    have h := tripleStepMove_def pos moveOdd J; rw [← hy_def, ← hpos'_def] at h; linarith
  have hdef_x' : tripleDeficit (t + 1) pos' x ≤ tripleDeficit t pos x + 1 := by
    rw [tripleDeficit_def, Nat.cast_add, Nat.cast_one]
    exact max_le (by linarith [tripleDeficit_nonneg t pos x])
      (by linarith [show (t : ℝ) - triplePos pos x ≤ tripleDeficit t pos x from le_max_right 0 _])
  by_cases hdy : 1 ≤ tripleDeficit t pos y
  · have hdef_y' : tripleDeficit (t + 1) pos' y ≤ tripleDeficit t pos y - 1 := by
      rw [tripleDeficit_def, Nat.cast_add, Nat.cast_one]
      exact max_le (by linarith)
        (by linarith [show (t : ℝ) - triplePos pos y ≤ tripleDeficit t pos y from le_max_right 0 _])
    have hwx' : tripleWeight η (t + 1) pos' x ≤ (1 + η) * tripleWeight η t pos x := calc
      tripleWeight η (t + 1) pos' x ≤ (1 + η) ^ (tripleDeficit t pos x + 1) :=
        Real.rpow_le_rpow_of_exponent_le hB1 hdef_x'
      _ = (1 + η) * tripleWeight η t pos x := by
        rw [tripleWeight_def, Real.rpow_add hB_pos, Real.rpow_one, mul_comm]
    have hwy' : tripleWeight η (t + 1) pos' y ≤ (1 + η)⁻¹ * tripleWeight η t pos y := calc
      tripleWeight η (t + 1) pos' y ≤ (1 + η) ^ (tripleDeficit t pos y + (-1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
      _ = (1 + η)⁻¹ * tripleWeight η t pos y := by
        rw [tripleWeight_def, Real.rpow_add hB_pos, Real.rpow_neg_one, mul_comm]
    have hinv_le : (1 + η)⁻¹ ≤ 1 + η := by linarith [inv_le_one_of_one_le₀ hB1]
    have hrearr : (1 + η) * tripleWeight η t pos x + (1 + η)⁻¹ * tripleWeight η t pos y ≤
        (((1 + η) + (1 + η)⁻¹) / 2) *
          (tripleWeight η t pos x + tripleWeight η t pos y) := by nlinarith
    have hw_sum_nonneg : 0 ≤ tripleWeight η t pos x + tripleWeight η t pos y := by
      linarith [one_le_tripleWeight hη.le t pos x, one_le_tripleWeight hη.le t pos y]
    have hmul := mul_le_mul_of_nonneg_right (avg_one_add_inv_le_exp_sq_half hη) hw_sum_nonneg
    linarith
  · push Not at hdy
    have hdy0 : tripleDeficit t pos y = 0 := tripleDeficit_eq_zero_of_lt_one t pos y hdy
    have hdx0 : tripleDeficit t pos x = 0 :=
      le_antisymm (hdef_xy.trans_eq hdy0) (tripleDeficit_nonneg t pos x)
    have hdef_y' : tripleDeficit (t + 1) pos' y = 0 := by
      rw [tripleDeficit_def, Nat.cast_add, Nat.cast_one, max_eq_left_iff]
      linarith [show (t : ℝ) - triplePos pos y ≤ tripleDeficit t pos y from le_max_right 0 _]
    have hwy' : tripleWeight η (t + 1) pos' y = 1 := by simp [tripleWeight_def, hdef_y']
    have hwx' : tripleWeight η (t + 1) pos' x ≤ 1 + η := calc
      tripleWeight η (t + 1) pos' x ≤ (1 + η) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
      _ = 1 + η := Real.rpow_one (1 + η)
    have hwx1 := one_le_tripleWeight hη.le t pos x
    have hwy1 := one_le_tripleWeight hη.le t pos y
    have hexp1 : 1 ≤ Real.exp (η ^ 2 / 2) := Real.one_le_exp (by positivity)
    nlinarith

/-- Bijected-pair potential bound for the triple coin game along `swStep pos moveOdd`. -/
theorem triple_claim_sum_bijected {K : ℕ} {η : ℝ} (hη : 0 < η) (t : ℕ) (pos : Fin K → ℕ)
    (moveOdd : Bool) (I : {q : Fin 3 → Fin K // StrictMono q}) :
    tripleWeight η (t + 1) (swStep pos moveOdd) (tripleTupleAt pos I) +
        tripleWeight η (t + 1) (swStep pos moveOdd)
          (tripleTupleAt pos (tripleInvolution moveOdd I)) ≤
      Real.exp (η ^ 2 / 2) *
          (tripleWeight η t pos (tripleTupleAt pos I) +
            tripleWeight η t pos (tripleTupleAt pos (tripleInvolution moveOdd I))) + η := by
  by_cases hI : tripleStepMove pos moveOdd I < 1
  · exact triple_claim_sum_bijected_of_lt hη t pos moveOdd I hI
  · by_cases hJ : tripleStepMove pos moveOdd (tripleInvolution moveOdd I) < 1
    · have hsymm := triple_claim_sum_bijected_of_lt hη t pos moveOdd (tripleInvolution moveOdd I) hJ
      rw [tripleInvolution_apply_apply] at hsymm; linarith
    · push Not at hI hJ
      let x := tripleTupleAt pos I
      let y := tripleTupleAt pos (tripleInvolution moveOdd I)
      let pos' := swStep pos moveOdd
      have hB1 : 1 ≤ 1 + η := by linarith
      have hdx : tripleDeficit (t + 1) pos' x ≤ tripleDeficit t pos x := by
        rw [tripleDeficit_def, Nat.cast_add, Nat.cast_one]
        exact max_le (tripleDeficit_nonneg t pos x) (by
          linarith [tripleStepMove_def pos moveOdd I,
            show (t : ℝ) - triplePos pos x ≤ tripleDeficit t pos x from le_max_right 0 _])
      have hdy : tripleDeficit (t + 1) pos' y ≤ tripleDeficit t pos y := by
        rw [tripleDeficit_def, Nat.cast_add, Nat.cast_one]
        exact max_le (tripleDeficit_nonneg t pos y) (by
          linarith [tripleStepMove_def pos moveOdd (tripleInvolution moveOdd I),
            show (t : ℝ) - triplePos pos y ≤ tripleDeficit t pos y from le_max_right 0 _])
      have hwx : tripleWeight η (t + 1) pos' x ≤ tripleWeight η t pos x :=
        Real.rpow_le_rpow_of_exponent_le hB1 hdx
      have hwy : tripleWeight η (t + 1) pos' y ≤ tripleWeight η t pos y :=
        Real.rpow_le_rpow_of_exponent_le hB1 hdy
      have hwx1 := one_le_tripleWeight hη.le t pos x
      have hwy1 := one_le_tripleWeight hη.le t pos y
      have hexp1 : 1 ≤ Real.exp (η ^ 2 / 2) := Real.one_le_exp (by positivity)
      nlinarith

/-- Single-round recurrence bound on `triplePotential` under `swStep pos moveOdd`. -/
theorem triplePotential_swStep_le {K : ℕ} {η : ℝ} (hη : 0 < η) (t : ℕ) (pos : Fin K → ℕ)
    (moveOdd : Bool) :
    triplePotential η (t + 1) (swStep pos moveOdd) ≤
      Real.exp (η ^ 2 / 2) * triplePotential η t pos + η * (K.choose 3 : ℝ) / 2 := by
  let pos' := swStep pos moveOdd
  let φ := tripleInvolution (K := K) moveOdd
  have hsum_pair :
      ∑ I : {q : Fin 3 → Fin K // StrictMono q},
          (tripleWeight η (t + 1) pos' (tripleTupleAt pos I) +
            tripleWeight η (t + 1) pos' (tripleTupleAt pos (φ I))) ≤
        ∑ I : {q : Fin 3 → Fin K // StrictMono q},
          (Real.exp (η ^ 2 / 2) *
              (tripleWeight η t pos (tripleTupleAt pos I) +
                tripleWeight η t pos (tripleTupleAt pos (φ I))) + η) :=
    sum_le_sum fun I _ ↦ triple_claim_sum_bijected hη t pos moveOdd I
  have hpot_eq : ∀ (u : ℕ) (p : Fin K → ℕ),
      ∑ I : {q : Fin 3 → Fin K // StrictMono q}, tripleWeight η u p (tripleTupleAt pos I) =
        triplePotential η u p := fun u p ↦ by
    rw [triplePotential_def, ← (tripleTupleAtEquiv pos).sum_comp]; rfl
  have hpot_phi : ∀ (u : ℕ) (p : Fin K → ℕ),
      ∑ I : {q : Fin 3 → Fin K // StrictMono q}, tripleWeight η u p (tripleTupleAt pos (φ I)) =
        triplePotential η u p := fun u p ↦ by
    rw [Equiv.sum_comp φ (fun I ↦ tripleWeight η u p (tripleTupleAt pos I)), hpot_eq]
  have hcardI : Fintype.card {q : Fin 3 → Fin K // StrictMono q} = K.choose 3 := by
    rw [Fintype.card_congr (tripleTupleAtEquiv (initPos K)), card_triple]
  rw [sum_add_distrib, hpot_eq, hpot_phi, sum_add_distrib, ← mul_sum, sum_add_distrib,
    hpot_eq, hpot_phi, sum_const, card_univ, hcardI, nsmul_eq_mul] at hsum_pair
  linarith

/-- Multi-round triple potential bound along `swTrajectory K moveOdd τ`. -/
theorem triplePotential_swTrajectory_le {K : ℕ} {η : ℝ} (hη : 0 < η) (moveOdd : ℕ → Bool)
    (τ : ℕ) :
    triplePotential η τ (swTrajectory K moveOdd τ) ≤
      Real.exp ((τ : ℝ) * η ^ 2 / 2) * (K.choose 3 : ℝ) * (1 + 1 / η) := by
  let A : ℝ := (K.choose 3 : ℝ)
  have hA_nonneg : 0 ≤ A := Nat.cast_nonneg _
  have hrec : ∀ m : ℕ,
      triplePotential η m (swTrajectory K moveOdd m) ≤
        Real.exp ((m : ℝ) * η ^ 2 / 2) * A +
          (Real.exp ((m : ℝ) * η ^ 2 / 2) - 1) * A / η := by
    intro m; induction m with
    | zero => simp [A]
    | succ m ih =>
      rw [swTrajectory_succ]
      have hstep := triplePotential_swStep_le hη m (swTrajectory K moveOdd m) (moveOdd m)
      let E : ℝ := Real.exp (η ^ 2 / 2)
      let Em : ℝ := Real.exp ((m : ℝ) * η ^ 2 / 2)
      have hE_ge : 1 + η ^ 2 / 2 ≤ E := by linarith [Real.add_one_le_exp (η ^ 2 / 2)]
      have hexp_succ : Real.exp (((m + 1 : ℕ) : ℝ) * η ^ 2 / 2) = E * Em := by
        rw [Nat.cast_add, Nat.cast_one,
          show ((m : ℝ) + 1) * η ^ 2 / 2 = η ^ 2 / 2 + (m : ℝ) * η ^ 2 / 2 by ring, Real.exp_add]
      have hmul := mul_le_mul_of_nonneg_left ih (Real.exp_pos (η ^ 2 / 2)).le
      have hkey : η * A / 2 ≤ (E - 1) * A / η := by
        rw [le_div_iff₀ hη, show η * A / 2 * η = (η ^ 2 / 2) * A by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) hA_nonneg
      have halg : E * (Em * A + (Em - 1) * A / η) + (E - 1) * A / η =
          E * Em * A + (E * Em - 1) * A / η := by field_simp; ring
      rw [hexp_succ]; linarith
  have hsub : (Real.exp ((τ : ℝ) * η ^ 2 / 2) - 1) * A / η ≤
      Real.exp ((τ : ℝ) * η ^ 2 / 2) * (A / η) := by
    have : 0 ≤ A / η := div_nonneg hA_nonneg hη.le
    have : (Real.exp ((τ : ℝ) * η ^ 2 / 2) - 1) * A / η =
        Real.exp ((τ : ℝ) * η ^ 2 / 2) * (A / η) - A / η := by ring
    linarith
  calc triplePotential η τ (swTrajectory K moveOdd τ)
      ≤ Real.exp ((τ : ℝ) * η ^ 2 / 2) * A +
          (Real.exp ((τ : ℝ) * η ^ 2 / 2) - 1) * A / η := hrec τ
    _ ≤ Real.exp ((τ : ℝ) * η ^ 2 / 2) * A + Real.exp ((τ : ℝ) * η ^ 2 / 2) * (A / η) := by
        linarith
    _ = Real.exp ((τ : ℝ) * η ^ 2 / 2) * A * (1 + 1 / η) := by ring

private lemma nat_choose_le_pow : ∀ (r K : ℕ), K.choose r ≤ K ^ r
  | 0, _ => by simp
  | _ + 1, 0 => by simp
  | r + 1, K + 1 => by
    rw [Nat.choose_succ_succ]
    calc K.choose r + K.choose (r + 1) ≤ K ^ r + K ^ (r + 1) :=
          Nat.add_le_add (nat_choose_le_pow r K) (nat_choose_le_pow (r + 1) K)
      _ = K ^ r * (K + 1) := by ring
      _ ≤ (K + 1) ^ r * (K + 1) :=
          Nat.mul_le_mul_right (K + 1) (Nat.pow_le_pow_left (Nat.le_succ K) r)
      _ = (K + 1) ^ (r + 1) := by ring

/-- Triple potential lower bound: for `2 ≤ k`, `0 < η < 1`, and `τ ≤ n`, the sum of the first
three sorted coin positions at round `τ` satisfies
`posc_τ(1) + posc_τ(2) + posc_τ(3) ≥ τ - (η * n + 6 * k / η + 2 / η ^ 2)`. -/
theorem lem_triple {k n τ : ℕ} {η : ℝ} (hk : 2 ≤ k) (hη0 : 0 < η) (hη1 : η < 1)
    (hτ : τ ≤ n) (moveOdd : ℕ → Bool) :
    let p := swTrajectory (2 ^ k) moveOdd τ
    have h3 : 3 ≤ 2 ^ k := le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
    (τ : ℝ) - (η * (n : ℝ) + 6 * (k : ℝ) / η + 2 / η ^ 2) ≤
      (posc p ⟨0, by omega⟩ : ℝ) + (posc p ⟨1, by omega⟩ : ℝ) + (posc p ⟨2, h3⟩ : ℝ) := by
  intro p h3
  let T₀ := topTriple h3 p
  rw [← triplePos_topTriple h3 p]
  have hw_le_pot : tripleWeight η τ p T₀ ≤ triplePotential η τ p := by
    rw [triplePotential_def]
    exact single_le_sum (fun T _ ↦ by linarith [one_le_tripleWeight hη0.le τ p T]) (mem_univ T₀)
  have hchoose_le : (((2 ^ k).choose 3 : ℕ) : ℝ) ≤ (((2 ^ k : ℕ) : ℝ)) ^ 3 := by
    exact_mod_cast nat_choose_le_pow 3 (2 ^ k)
  have hpow_pos : (0 : ℝ) < (((2 ^ k : ℕ) : ℝ)) ^ 3 := by positivity
  have h1_inv_pos : 0 < 1 + 1 / η := by positivity
  have hexp_pos : 0 < Real.exp ((τ : ℝ) * η ^ 2 / 2) := Real.exp_pos _
  have hw_upper : tripleWeight η τ p T₀ ≤
      Real.exp ((τ : ℝ) * η ^ 2 / 2) * (((2 ^ k : ℕ) : ℝ)) ^ 3 * (1 + 1 / η) :=
    hw_le_pot.trans ((triplePotential_swTrajectory_le hη0 moveOdd τ).trans (by gcongr))
  set d : ℝ := tripleDeficit τ p T₀ with hd_def
  have hd_nonneg : 0 ≤ d := tripleDeficit_nonneg τ p T₀
  have hB_pos : 0 < 1 + η := by linarith
  have hw_pos : 0 < tripleWeight η τ p T₀ := by
    rw [tripleWeight_def]; exact Real.rpow_pos_of_pos hB_pos _
  have hlog := Real.log_le_log hw_pos hw_upper
  rw [tripleWeight_def, ← hd_def, Real.log_rpow hB_pos,
    Real.log_mul (mul_pos hexp_pos hpow_pos).ne' h1_inv_pos.ne',
    Real.log_mul hexp_pos.ne' hpow_pos.ne', Real.log_exp, Real.log_pow,
    Nat.cast_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlog2 : Real.log (2 : ℝ) ≤ 1 :=
    (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
      (Real.log_exp 1)
  have hlog_inv : Real.log (1 + 1 / η) ≤ 1 / η :=
    (Real.log_le_log h1_inv_pos (by linarith [Real.add_one_le_exp (1 / η)])).trans_eq
      (Real.log_exp (1 / η))
  have hlog_eta : η / 2 ≤ Real.log (1 + η) := by
    have hexp : -Real.log (1 + η) + 1 ≤ (1 + η)⁻¹ := by
      have h := Real.add_one_le_exp (-Real.log (1 + η))
      rwa [Real.exp_neg, Real.exp_log hB_pos] at h
    have hident : 1 - (1 + η)⁻¹ - η / 2 = η * (1 - η) / (2 * (1 + η)) := by field_simp; ring
    have hnonneg : 0 ≤ 1 - (1 + η)⁻¹ - η / 2 :=
      hident ▸ div_nonneg (mul_nonneg hη0.le (by linarith)) (by positivity)
    linarith
  have hd_log : d * (η / 2) ≤ (n : ℝ) * η ^ 2 / 2 + 3 * (k : ℝ) + 1 / η := by
    have h1 : d * (η / 2) ≤ d * Real.log (1 + η) := mul_le_mul_of_nonneg_left hlog_eta hd_nonneg
    have h2 : (τ : ℝ) * η ^ 2 / 2 ≤ (n : ℝ) * η ^ 2 / 2 := by
      have : (τ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hτ; gcongr
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have h3 : 3 * ((k : ℝ) * Real.log (2 : ℝ)) ≤ 3 * (k : ℝ) := by nlinarith
    linarith
  have hd_bound : d ≤ η * (n : ℝ) + 6 * (k : ℝ) / η + 2 / η ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hd_log (by positivity : (0 : ℝ) ≤ 2 / η)
    have hlhs : 2 / η * (d * (η / 2)) = d := by field_simp
    have hrhs : 2 / η * ((n : ℝ) * η ^ 2 / 2 + 3 * (k : ℝ) + 1 / η) =
        η * (n : ℝ) + 6 * (k : ℝ) / η + 2 / η ^ 2 := by field_simp; ring
    linarith
  have hdef_ge : (τ : ℝ) - triplePos p T₀ ≤ d := le_max_right 0 _
  linarith

/-! ### Section 3: Threshold Crossing and Both Sharp Repairs of Unique Decoding -/

/-- When `3 ≤ K` and `posc pos 1 < posc pos 2`, any Spencer-Winkler step increases the sum of the
two smallest sorted coin positions `posc pos 0 + posc pos 1` by at least `1`. -/
theorem posc_zero_add_one_swStep_ge {K : ℕ} (hK : 3 ≤ K) (pos : Fin K → ℕ) (moveOdd : Bool)
    (hlt : posc pos ⟨1, by omega⟩ < posc pos ⟨2, hK⟩) :
    posc pos ⟨0, by omega⟩ + posc pos ⟨1, by omega⟩ + 1 ≤
      posc (swStep pos moveOdd) ⟨0, by omega⟩ + posc (swStep pos moveOdd) ⟨1, by omega⟩ := by
  set pos' := swStep pos moveOdd
  let c₀ := coinAt pos ⟨0, by omega⟩
  let c₁ := coinAt pos ⟨1, by omega⟩
  let p₀ := posc pos ⟨0, by omega⟩
  let p₁ := posc pos ⟨1, by omega⟩
  let p₂ := posc pos ⟨2, hK⟩
  have h01 : p₀ ≤ p₁ := posc_monotone pos (Fin.mk_le_mk.mpr (by omega))
  have hc0_sum : pos' c₀ + pos' c₁ = p₀ + p₁ + 1 := by
    cases moveOdd <;> simp [pos', c₀, c₁, p₀, p₁, swStep_coinAt_true, swStep_coinAt_false] <;> omega
  have hc0_le : pos' c₀ ≤ p₁ + 1 := by
    have : pos' c₀ ≤ p₀ + 1 := by
      cases moveOdd <;> simp [pos', c₀, p₀, swStep_coinAt_true, swStep_coinAt_false]
    omega
  have hc1_le : pos' c₁ ≤ p₁ + 1 := by
    cases moveOdd <;> simp [pos', c₁, p₁, swStep_coinAt_true, swStep_coinAt_false]
  have hother : ∀ x : Fin K, x ≠ c₀ → x ≠ c₁ → p₁ + 1 ≤ pos' x := by
    intro x hx0 hx1
    let j := (coinAt pos).symm x
    have hj0 : j.val ≠ 0 := fun h ↦ hx0 (by
      simpa [j, c₀] using congr_arg (coinAt pos) (Fin.ext h : j = ⟨0, by omega⟩))
    have hj1 : j.val ≠ 1 := fun h ↦ hx1 (by
      simpa [j, c₁] using congr_arg (coinAt pos) (Fin.ext h : j = ⟨1, by omega⟩))
    have hp_le : p₂ ≤ pos x := by
      have hm : p₂ ≤ posc pos j := posc_monotone pos (Fin.le_def.mpr (by omega : 2 ≤ j.val))
      have hj_pos : posc pos j = pos x := by rw [posc_def]; simp [j]
      exact hm.trans_eq hj_pos
    have hstep : pos x ≤ pos' x := by
      rw [show pos' = swStep pos moveOdd from rfl, swStep_def]
      exact le_stepPos pos (swOddRankedCoins pos) moveOdd x
    omega
  let a := min (pos' c₀) (pos' c₁)
  let b := max (pos' c₀) (pos' c₁)
  have hb_le : b ≤ p₁ + 1 := max_le hc0_le hc1_le
  have ha_le : a ≤ posc pos' ⟨0, by omega⟩ := by
    rw [posc_def]
    by_cases h0 : coinAt pos' ⟨0, by omega⟩ = c₀
    · rw [h0]; exact min_le_left _ _
    · by_cases h1 : coinAt pos' ⟨0, by omega⟩ = c₁
      · rw [h1]; exact min_le_right _ _
      · exact (min_le_max.trans hb_le).trans (hother _ h0 h1)
  have hb_le_posc : b ≤ posc pos' ⟨1, by omega⟩ := by
    by_contra! hlt_b
    let d₀ := coinAt pos' ⟨0, by omega⟩
    let d₁ := coinAt pos' ⟨1, by omega⟩
    have hd01 : d₀ ≠ d₁ := fun h ↦ by
      have := congr_arg Fin.val ((coinAt pos').injective h); simp at this
    have hd0_lt : pos' d₀ < b := by
      have hm : posc pos' ⟨0, by omega⟩ ≤ posc pos' ⟨1, by omega⟩ :=
        posc_monotone pos' (Fin.mk_le_mk.mpr (by omega))
      rw [posc_def] at hm; exact hm.trans_lt hlt_b
    have hd1_lt : pos' d₁ < b := by rw [posc_def] at hlt_b; exact hlt_b
    have hmem : ∀ d : Fin K, pos' d < b → d = c₀ ∨ d = c₁ := fun d hd ↦ by
      by_contra! hnot; have := hother d hnot.1 hnot.2; omega
    rcases hmem d₀ hd0_lt with h0 | h0 <;> rcases hmem d₁ hd1_lt with h1 | h1
    · exact hd01 (h0.trans h1.symm)
    · rw [h0] at hd0_lt; rw [h1] at hd1_lt; omega
    · rw [h0] at hd0_lt; rw [h1] at hd1_lt; omega
    · exact hd01 (h0.trans h1.symm)
  omega

private lemma posc_swTrajectory_mono {K : ℕ} (moveOdd : ℕ → Bool) {t t' : ℕ} (htt' : t ≤ t')
    (i : Fin K) :
    posc (swTrajectory K moveOdd t) i ≤ posc (swTrajectory K moveOdd t') i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt'
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show t + (d + 1) = (t + d) + 1 by omega, swTrajectory_succ, swStep_def]
    exact (ih (by omega)).trans (claim_posc _ _ _ i).1

private lemma posc_zero_add_one_swTrajectory_ge {K : ℕ} (hK : 3 ≤ K) (moveOdd : ℕ → Bool)
    {t₀ n : ℕ} (htn : t₀ ≤ n)
    (hlt : ∀ s, t₀ ≤ s → s < n →
      posc (swTrajectory K moveOdd s) ⟨1, by omega⟩ <
        posc (swTrajectory K moveOdd s) ⟨2, hK⟩) :
    posc (swTrajectory K moveOdd t₀) ⟨0, by omega⟩ +
        posc (swTrajectory K moveOdd t₀) ⟨1, by omega⟩ + (n - t₀) ≤
      posc (swTrajectory K moveOdd n) ⟨0, by omega⟩ +
        posc (swTrajectory K moveOdd n) ⟨1, by omega⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htn; clear htn; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show t₀ + (d + 1) = (t₀ + d) + 1 by omega, swTrajectory_succ]
    have ihd := ih fun s hs1 hs2 ↦ hlt s hs1 (by omega)
    have hstep := posc_zero_add_one_swStep_ge hK (swTrajectory K moveOdd (t₀ + d))
      (moveOdd (t₀ + d)) (hlt (t₀ + d) (by omega) (by omega))
    omega

/-- General threshold-crossing lemma: if `posc_τ(0) + posc_τ(1) + posc_τ(2) ≥ τ - B` for all
`τ ≤ n`, and `3 * R < n - B - 1`, then `R < posc_n(1)`. -/
theorem posc_one_gt_of_triple_lower {K n : ℕ} (hK : 3 ≤ K) {B R : ℝ} (moveOdd : ℕ → Bool)
    (hlb : ∀ τ ≤ n, (τ : ℝ) - B ≤
      (posc (swTrajectory K moveOdd τ) ⟨0, by omega⟩ : ℝ) +
        (posc (swTrajectory K moveOdd τ) ⟨1, by omega⟩ : ℝ) +
        (posc (swTrajectory K moveOdd τ) ⟨2, hK⟩ : ℝ))
    (hR : 3 * R < (n : ℝ) - B - 1) :
    R < (posc (swTrajectory K moveOdd n) ⟨1, by omega⟩ : ℝ) := by
  classical
  by_cases hR0 : R < 0
  · exact hR0.trans_le (Nat.cast_nonneg _)
  · push Not at hR0
    have hex : ∃ t : ℕ, t ≤ n ∧ R < (posc (swTrajectory K moveOdd t) ⟨2, hK⟩ : ℝ) := by
      refine ⟨n, le_rfl, ?_⟩
      have hn_lb := hlb n le_rfl
      have h02 : (posc (swTrajectory K moveOdd n) ⟨0, by omega⟩ : ℝ) ≤
          posc (swTrajectory K moveOdd n) ⟨2, hK⟩ :=
        Nat.cast_le.mpr (posc_monotone _ (Fin.mk_le_mk.mpr (by omega)))
      have h12 : (posc (swTrajectory K moveOdd n) ⟨1, by omega⟩ : ℝ) ≤
          posc (swTrajectory K moveOdd n) ⟨2, hK⟩ :=
        Nat.cast_le.mpr (posc_monotone _ (Fin.mk_le_mk.mpr (by omega)))
      linarith
    let t₀ := Nat.find hex
    have ht₀_spec := Nat.find_spec hex
    have ht₀_le : t₀ ≤ n := ht₀_spec.1
    have ht₀_gt : R < (posc (swTrajectory K moveOdd t₀) ⟨2, hK⟩ : ℝ) := ht₀_spec.2
    have ht₀_pos : 1 ≤ t₀ := by
      by_contra! h0
      have hz : t₀ = 0 := by omega
      rw [hz, swTrajectory_zero, posc_initPos] at ht₀_gt
      push_cast at ht₀_gt; linarith
    have hprev_le : (posc (swTrajectory K moveOdd (t₀ - 1)) ⟨2, hK⟩ : ℝ) ≤ R := by
      by_contra! hgt; exact Nat.find_min hex (by omega : t₀ - 1 < t₀) ⟨by omega, hgt⟩
    have ht₀_upper : (posc (swTrajectory K moveOdd t₀) ⟨2, hK⟩ : ℝ) ≤ R + 1 := by
      have hstep : posc (swTrajectory K moveOdd t₀) ⟨2, hK⟩ ≤
          posc (swTrajectory K moveOdd (t₀ - 1)) ⟨2, hK⟩ + 1 := by
        rw [show t₀ = (t₀ - 1) + 1 by omega, swTrajectory_succ, swStep_def]
        exact (claim_posc _ _ _ ⟨2, hK⟩).2
      have hcast : (posc (swTrajectory K moveOdd t₀) ⟨2, hK⟩ : ℝ) ≤
          (posc (swTrajectory K moveOdd (t₀ - 1)) ⟨2, hK⟩ : ℝ) + 1 := by exact_mod_cast hstep
      linarith
    by_contra! hn_le
    have hlt_win : ∀ s, t₀ ≤ s → s < n →
        posc (swTrajectory K moveOdd s) ⟨1, by omega⟩ <
          posc (swTrajectory K moveOdd s) ⟨2, hK⟩ := fun s hs1 hs2 ↦ by
      have hs_le : (posc (swTrajectory K moveOdd s) ⟨1, by omega⟩ : ℝ) ≤ R :=
        (Nat.cast_le.mpr (posc_swTrajectory_mono moveOdd hs2.le ⟨1, by omega⟩)).trans hn_le
      have ht₀_le_s : R < (posc (swTrajectory K moveOdd s) ⟨2, hK⟩ : ℝ) :=
        ht₀_gt.trans_le (Nat.cast_le.mpr (posc_swTrajectory_mono moveOdd hs1 ⟨2, hK⟩))
      exact Nat.cast_lt.mp (hs_le.trans_lt ht₀_le_s)
    have hsum_cast : (posc (swTrajectory K moveOdd t₀) ⟨0, by omega⟩ : ℝ) +
        (posc (swTrajectory K moveOdd t₀) ⟨1, by omega⟩ : ℝ) + ((n - t₀ : ℕ) : ℝ) ≤
        (posc (swTrajectory K moveOdd n) ⟨0, by omega⟩ : ℝ) +
          (posc (swTrajectory K moveOdd n) ⟨1, by omega⟩ : ℝ) := by
      exact_mod_cast posc_zero_add_one_swTrajectory_ge hK moveOdd ht₀_le hlt_win
    rw [Nat.cast_sub ht₀_le] at hsum_cast
    have ht₀_lb := hlb t₀ ht₀_le
    have h01_n : (posc (swTrajectory K moveOdd n) ⟨0, by omega⟩ : ℝ) ≤
        posc (swTrajectory K moveOdd n) ⟨1, by omega⟩ :=
      Nat.cast_le.mpr (posc_monotone _ (Fin.mk_le_mk.mpr (by omega)))
    linarith

/-- Sharp `O(√ε)` unique-decoding repair at blocklength `n = ⌈k / ε⌉₊`: for `0 < ε < 1 / 36`
and `k ≥ max 2 ⌈1 / ε⌉₊`, `posc_n(2) > (1/3 - 2√ε) * n` holds against all Eve strategies. -/
theorem thm_sw_unique_sqrt_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 36) {k : ℕ}
    (hk : max 2 ⌈1 / ε⌉₊ ≤ k) (moveOdd : ℕ → Bool) :
    let n := ⌈(k : ℝ) / ε⌉₊
    (1 / 3 - 2 * Real.sqrt ε) * (n : ℝ) <
      (posc (swTrajectory (2 ^ k) moveOdd n)
        ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 2)
          (Nat.pow_le_pow_right (by decide) ((le_max_left 2 _).trans hk))⟩ : ℝ) := by
  intro n
  have hk2 : 2 ≤ k := (le_max_left 2 _).trans hk
  have h3 : 3 ≤ 2 ^ k := le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
  have hk_ceil : 1 / ε ≤ (k : ℝ) :=
    (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast (le_max_right 2 _).trans hk)
  have hkn : (k : ℝ) / ε ≤ (n : ℝ) := Nat.le_ceil _
  have h1eps2 : 1 / ε ^ 2 ≤ (n : ℝ) := calc
    1 / ε ^ 2 = (1 / ε) / ε := by ring
    _ ≤ (k : ℝ) / ε := div_le_div_of_nonneg_right hk_ceil hε0.le
    _ ≤ (n : ℝ) := hkn
  have hn1 : 1 ≤ n := by
    have h1296 : (1296 : ℝ) < 1 / ε ^ 2 := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    exact_mod_cast (by linarith : (1 : ℝ) < (n : ℝ)).le
  set η : ℝ := Real.sqrt (6 * ε)
  have hη0 : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη1 : η < 1 := by
    rw [show η = Real.sqrt (6 * ε) by rfl, Real.sqrt_lt' (by norm_num)]; linarith
  let B : ℝ := η * (n : ℝ) + 6 * (k : ℝ) / η + 2 / η ^ 2
  have hlb : ∀ τ ≤ n, (τ : ℝ) - B ≤
      (posc (swTrajectory (2 ^ k) moveOdd τ) ⟨0, by omega⟩ : ℝ) +
        (posc (swTrajectory (2 ^ k) moveOdd τ) ⟨1, by omega⟩ : ℝ) +
        (posc (swTrajectory (2 ^ k) moveOdd τ) ⟨2, h3⟩ : ℝ) :=
    fun τ hτ ↦ lem_triple hk2 hη0 hη1 hτ moveOdd
  have hsqrt_eq : η = Real.sqrt 6 * Real.sqrt ε := by
    dsimp [η]; rw [Real.sqrt_mul (by norm_num)]
  have hη_sq : η ^ 2 = 6 * ε := Real.sq_sqrt (by positivity)
  have hk_le_eps_n : (k : ℝ) ≤ ε * (n : ℝ) := by linarith [(div_le_iff₀ hε0).mp hkn]
  have hterm2 : 6 * (k : ℝ) / η ≤ Real.sqrt 6 * Real.sqrt ε * (n : ℝ) := by
    calc 6 * (k : ℝ) / η ≤ 6 * (ε * (n : ℝ)) / η :=
          div_le_div_of_nonneg_right (by linarith) hη0.le
      _ = η * (n : ℝ) := by
          rw [div_eq_iff hη0.ne']
          calc 6 * (ε * (n : ℝ)) = η ^ 2 * (n : ℝ) := by rw [hη_sq]; ring
            _ = η * (n : ℝ) * η := by ring
      _ = Real.sqrt 6 * Real.sqrt ε * (n : ℝ) := by rw [hsqrt_eq]
  have hsqrt_eps_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsqrt_eps_lt : Real.sqrt ε < 1 / 6 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hterm3 : 2 / η ^ 2 + 1 < Real.sqrt ε * (n : ℝ) := by
    have h2 : 2 / η ^ 2 + 1 = (ε / 3 + ε ^ 2) / ε ^ 2 := by
      rw [hη_sq]; field_simp [hε0.ne']; ring
    have he1 : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε0.le).symm
    have hnum : ε / 3 + ε ^ 2 < Real.sqrt ε := by nlinarith
    have h1 : 1 ≤ ε ^ 2 * (n : ℝ) := by
      linarith [(div_le_iff₀ (by positivity : 0 < ε ^ 2)).mp h1eps2]
    have hden : Real.sqrt ε ≤ ε ^ 2 * (Real.sqrt ε * (n : ℝ)) := by nlinarith
    have hdiv : (ε / 3 + ε ^ 2) / ε ^ 2 < Real.sqrt ε * (n : ℝ) :=
      (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mpr (by linarith)
    linarith
  have hsqrt6_lt : 2 * Real.sqrt 6 < 5 := by
    have : Real.sqrt 6 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hns : 0 < Real.sqrt ε * (n : ℝ) := mul_pos hsqrt_eps_pos (by exact_mod_cast hn1)
  have hB1 : B + 1 < (2 * Real.sqrt 6 + 1) * (Real.sqrt ε * (n : ℝ)) := by
    dsimp [B]; nlinarith [hsqrt_eq]
  have hB_lt : B + 1 < 6 * Real.sqrt ε * (n : ℝ) := by nlinarith
  exact posc_one_gt_of_triple_lower h3 moveOdd hlb (by linarith)

/-- Sharp `O(ε)` unique-decoding repair at blocklength `n ≥ 12k / ε^3`: for `2 ≤ k`, `0 < ε`,
`1 ≤ n`, and `12k / ε^3 ≤ n`, `posc_n(2) > (1/3 - 2ε) * n` holds against all Eve strategies. -/
theorem thm_sw_unique_eps {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε) (hn1 : 1 ≤ n)
    (hn : 12 * (k : ℝ) / ε ^ 3 ≤ (n : ℝ)) (moveOdd : ℕ → Bool) :
    (1 / 3 - 2 * ε) * (n : ℝ) <
      (posc (swTrajectory (2 ^ k) moveOdd n)
        ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 2)
          (Nat.pow_le_pow_right (by decide) hk)⟩ : ℝ) := by
  by_cases hε_big : 1 / 6 < ε
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact (mul_neg_of_neg_of_pos (by linarith) hn_pos).trans_le (Nat.cast_nonneg _)
  · push Not at hε_big
    have h3 : 3 ≤ 2 ^ k := le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
    set η : ℝ := 3 * ε
    have hη0 : 0 < η := by positivity
    have hη1 : η < 1 := by linarith
    let B : ℝ := η * (n : ℝ) + 6 * (k : ℝ) / η + 2 / η ^ 2
    have hlb : ∀ τ ≤ n, (τ : ℝ) - B ≤
        (posc (swTrajectory (2 ^ k) moveOdd τ) ⟨0, by omega⟩ : ℝ) +
          (posc (swTrajectory (2 ^ k) moveOdd τ) ⟨1, by omega⟩ : ℝ) +
          (posc (swTrajectory (2 ^ k) moveOdd τ) ⟨2, h3⟩ : ℝ) :=
      fun τ hτ ↦ lem_triple hk hη0 hη1 hτ moveOdd
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hterm2 : 6 * (k : ℝ) / η ≤ ε * (n : ℝ) := by
      have h1 : 6 * (k : ℝ) / η = ε ^ 2 / 6 * (12 * (k : ℝ) / ε ^ 3) := by
        dsimp [η]; field_simp [hε.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ ε ^ 2 / 6)
      have h3_le : ε ^ 2 / 6 ≤ ε := by nlinarith
      exact (h1 ▸ h2).trans (mul_le_mul_of_nonneg_right h3_le hn0)
    have hn24 : 24 / ε ^ 3 ≤ (n : ℝ) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 24 ≤ 12 * k))
        (by positivity)).trans hn
    have hterm3 : 2 / η ^ 2 ≤ ε * (n : ℝ) / 2 := by
      have h1 : 2 / η ^ 2 = ε / 108 * (24 / ε ^ 3) := by
        dsimp [η]; field_simp [hε.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left hn24 (by positivity : 0 ≤ ε / 108)
      nlinarith
    have h1_lt : 1 < ε * (n : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hn24 hε.le
      have hid : ε * (24 / ε ^ 3) = 24 / ε ^ 2 := by field_simp [hε.ne']
      have h24 : (24 : ℝ) * 36 ≤ 24 / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    have hB_lt : B + 1 < 6 * ε * (n : ℝ) := by dsimp [B, η]; linarith
    exact posc_one_gt_of_triple_lower h3 moveOdd hlb (by linarith)

/-- Explicit linear-in-`k` blocklength schedule `n(k) = ⌈12k / (ε/2)^3⌉₊` giving
`(1, 1/3 - ε)`-list decodability of the Spencer-Winkler code. -/
noncomputable def swUniqueRounds (ε : ℝ) (k : ℕ) : ℕ :=
  ⌈12 * (k : ℝ) / (ε / 2) ^ 3⌉₊

theorem swUniqueRounds_def (ε : ℝ) (k : ℕ) :
    swUniqueRounds ε k = ⌈12 * (k : ℝ) / (ε / 2) ^ 3⌉₊ := by rfl

@[simp]
theorem swUniqueRounds_zero (ε : ℝ) : swUniqueRounds ε 0 = 0 := by simp [swUniqueRounds]

/-- For every `ε > 0`, the Spencer-Winkler code with blocklength schedule `swUniqueRounds ε`
is a `(1, 1/3 - ε)`-list feedback code. -/
theorem isListFeedbackCode_swUniqueRounds {ε : ℝ} (hε : 0 < ε) :
    IsListFeedbackCode 1 (1 / 3 - ε) (swFeedbackCode 1 (swUniqueRounds ε)) := by
  rw [isListFeedbackCode_iff]
  intro k
  rw [isListDecodableProtocol_swFeedbackCode_iff, bobWinsCoinGame_def]
  intro choices
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have hkz : k = 0 := by omega
    subst hkz; rw [bobWinsAtEnd_def]
    exact (card_filter_le (univ : Finset (Fin (2 ^ 0))) _).trans_eq (by simp)
  · subst hk1
    have hlt1 : 1 < 2 ^ 1 := by decide
    rw [bobWinsAtEnd_iff_lt_posc hlt1, playCoinGame_swBobStrategy, Fin.val_last]
    let f : ℕ → Bool := fun s ↦ if hs : s < swUniqueRounds ε 1 then choices ⟨s, hs⟩ else false
    have hn1 : 1 ≤ swUniqueRounds ε 1 := Nat.ceil_pos.mpr (by positivity)
    have hn_pos : (0 : ℝ) < (swUniqueRounds ε 1 : ℝ) := by exact_mod_cast hn1
    have hsum := sum_posc_swTrajectory (K := 2) (by decide) f (swUniqueRounds ε 1)
    rw [Fin.sum_univ_two] at hsum
    have h01 : posc (swTrajectory 2 f (swUniqueRounds ε 1)) 0 ≤
        posc (swTrajectory 2 f (swUniqueRounds ε 1)) 1 :=
      posc_monotone _ (by decide)
    have hn_le_2p : (swUniqueRounds ε 1 : ℝ) ≤
        2 * (posc (swTrajectory 2 f (swUniqueRounds ε 1)) 1 : ℝ) := by
      exact_mod_cast (by omega : swUniqueRounds ε 1 ≤
        2 * posc (swTrajectory 2 f (swUniqueRounds ε 1)) 1)
    change (1 / 3 - ε) * (swUniqueRounds ε 1 : ℝ) <
      (posc (swTrajectory 2 f (swUniqueRounds ε 1)) 1 : ℝ)
    nlinarith
  · have hlt1 : 1 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 2)
      (Nat.pow_le_pow_right (by decide) hk2)
    rw [bobWinsAtEnd_iff_lt_posc hlt1, playCoinGame_swBobStrategy, Fin.val_last]
    let f : ℕ → Bool := fun s ↦ if hs : s < swUniqueRounds ε k then choices ⟨s, hs⟩ else false
    have hn_le : 12 * (k : ℝ) / (ε / 2) ^ 3 ≤ (swUniqueRounds ε k : ℝ) := Nat.le_ceil _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hn1 : 1 ≤ swUniqueRounds ε k := Nat.ceil_pos.mpr (by positivity)
    have hmain := thm_sw_unique_eps hk2 (half_pos hε) hn1 hn_le f
    rwa [show 1 / 3 - 2 * (ε / 2) = 1 / 3 - ε by ring] at hmain

/-- Existence of a linear-rate `(1, 1/3 - ε)`-list feedback code for every `ε > 0`. -/
theorem thm_sw_unique_feedbackCode {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : FeedbackCode) (M : ℝ), 0 < M ∧ IsListFeedbackCode 1 (1 / 3 - ε) C ∧
      ∀ k : ℕ, ((C.protocol k).rounds : ℝ) ≤ M * (k : ℝ) := by
  refine ⟨swFeedbackCode 1 (swUniqueRounds ε), 12 / (ε / 2) ^ 3 + 1, by positivity,
    isListFeedbackCode_swUniqueRounds hε, fun k ↦ ?_⟩
  rw [swFeedbackCode_rounds]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [swUniqueRounds_def]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * (k : ℝ) / (ε / 2) ^ 3)
    have hmul : 12 * (k : ℝ) / (ε / 2) ^ 3 + 1 ≤ (12 / (ε / 2) ^ 3 + 1) * (k : ℝ) := by
      have : 12 * (k : ℝ) / (ε / 2) ^ 3 = (12 / (ε / 2) ^ 3) * (k : ℝ) := by ring
      nlinarith
    linarith

end Papers.arxiv_2410_01951
