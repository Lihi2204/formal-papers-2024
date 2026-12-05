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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2410_01951.CoinGame

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bound on the List-Decoding Radius of Binary Feedback Codes

This module proves that for every positive integer `ℓ`, no binary feedback error-correcting code is
`(ℓ, 1 / 2 - 1 / (2 ^ (ℓ + 2) - 2))`-list decodable. We prove the 3-coin partial-game bound for
`ℓ = 1`, establish by nested induction on `ℓ` and remaining rounds `n - m` the `(2 ^ (ℓ + 1) - 1)`
partial-game bound `inductiveThreshold`, and combine three initial halving rounds on
`K ≥ 8 * (2 ^ (ℓ + 1) - 1)` coins with the `m = 0` threshold bound on `n - 3` rounds.

## Main declarations

* `Papers.arxiv_2410_01951.upperBoundRadius`, `Papers.arxiv_2410_01951.upperBoundRadius_eq_div`,
  `Papers.arxiv_2410_01951.upperBoundRadius_bounds`: the list-decoding impossibility radius.
* `Papers.arxiv_2410_01951.baseCaseBound`, `Papers.arxiv_2410_01951.eveWinsIn_base_case`,
  `Papers.arxiv_2410_01951.thm_base_case`: adversarial strategy for partially played 3-coin games.
* `Papers.arxiv_2410_01951.inductiveThreshold`, `Papers.arxiv_2410_01951.eqn_bound_ell_sub_one`,
  `Papers.arxiv_2410_01951.inductiveThreshold_sub_one_le`,
  `Papers.arxiv_2410_01951.eveWinsIn_inductive_step`,
  `Papers.arxiv_2410_01951.thm_inductive_step`: recursive strategy on `2 ^ (ℓ + 1) - 1` coins.
* `Papers.arxiv_2410_01951.eveWinsIn_upperBoundRadius`,
  `Papers.arxiv_2410_01951.eveWinsCoinGame_upperBoundRadius`,
  `Papers.arxiv_2410_01951.not_isListDecodableProtocol_upperBoundRadius`,
  `Papers.arxiv_2410_01951.not_exists_asymptotic_listFeedbackCode_upperBound`,
  `Papers.arxiv_2410_01951.thm_upper_bound`: coin-game and feedback-code impossibility theorems.

## Source correspondence

* `introduction.tex:20-23`, `upper-bound.tex:1-5` →
  `upperBoundRadius`, `upperBoundRadius_eq_div`, `thm_upper_bound`
* `upper-bound.tex:15-49` →
  `baseCaseBound`, `eveWinsIn_base_case`, `thm_base_case`
* `upper-bound.tex:56-122` → `inductiveThreshold`, `eqn_bound_ell_sub_one`,
  `inductiveThreshold_sub_one_le`, `eveWinsIn_inductive_step`, `thm_inductive_step`
* `upper-bound.tex:124-129` → `eveWinsIn_upperBoundRadius`,
  `eveWinsCoinGame_upperBoundRadius`, `not_isListDecodableProtocol_upperBoundRadius`,
  `not_exists_asymptotic_listFeedbackCode_upperBound`, `thm_upper_bound`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_01951

open Finset

/-! ### Section 1: Upper-Bound Error Radius -/

/-- The `ℓ`-list feedback decoding upper-bound radius `1 / 2 - 1 / (2 ^ (ℓ + 2) - 2)`. -/
noncomputable def upperBoundRadius (ℓ : ℕ) : ℝ :=
  1 / 2 - 1 / ((2 : ℝ) ^ (ℓ + 2) - 2)

/-- Definitional unfolding of `upperBoundRadius`. -/
theorem upperBoundRadius_def (ℓ : ℕ) :
    upperBoundRadius ℓ = 1 / 2 - 1 / ((2 : ℝ) ^ (ℓ + 2) - 2) := by rfl

/-- Equivalent ratio expression `(2 ^ ℓ - 1) / (2 ^ (ℓ + 1) - 1)` for `upperBoundRadius ℓ`. -/
theorem upperBoundRadius_eq_div (ℓ : ℕ) :
    upperBoundRadius ℓ = ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (ℓ + 1) - 1) := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by exact_mod_cast Nat.le_self_pow ℓ.succ_ne_zero 2
  have hd1 : (2 : ℝ) ^ (ℓ + 1) - 1 ≠ 0 := by linarith
  have hd2 : (2 : ℝ) ^ (ℓ + 2) - 2 ≠ 0 := by
    have : (2 : ℝ) ^ (ℓ + 2) = 2 * (2 : ℝ) ^ (ℓ + 1) := by ring
    linarith
  rw [upperBoundRadius_def]; field_simp; ring

/-- At list size `ℓ = 1` (unique decoding), `upperBoundRadius 1 = 1 / 3`. -/
theorem upperBoundRadius_one : upperBoundRadius 1 = 1 / 3 := by
  rw [upperBoundRadius_def]; norm_num

/-- At list size `ℓ = 2`, `upperBoundRadius 2 = 3 / 7`. -/
theorem upperBoundRadius_two : upperBoundRadius 2 = 3 / 7 := by
  rw [upperBoundRadius_def]; norm_num

/-- At list size `ℓ = 3`, `upperBoundRadius 3 = 7 / 15`. -/
theorem upperBoundRadius_three : upperBoundRadius 3 = 7 / 15 := by
  rw [upperBoundRadius_def]; norm_num

/-- For every `ℓ ≥ 1`, `upperBoundRadius ℓ` lies in `[1 / 3, 1 / 2)`. -/
theorem upperBoundRadius_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    1 / 3 ≤ upperBoundRadius ℓ ∧ upperBoundRadius ℓ < 1 / 2 := by
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 2) := by
    exact_mod_cast
      (by norm_num : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hinv_pos : 0 < 1 / ((2 : ℝ) ^ (ℓ + 2) - 2) := one_div_pos.mpr (by linarith)
  have hinv_le : 1 / ((2 : ℝ) ^ (ℓ + 2) - 2) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [upperBoundRadius_def]
  exact ⟨by linarith, by linarith⟩

/-! ### Section 2: Base Case on Three Coins (`ℓ = 1`) -/

/-- Upper bound `max(⌈(n - m + posc_m(1) + posc_m(2) + posc_m(3)) / 3⌉, posc_m(2))` on the final
second-smallest coin position in an `n`-round 3-coin game with `m` rounds completed. -/
noncomputable def baseCaseBound (n m : ℕ) (pos : Fin 3 → ℕ) : ℕ :=
  max ⌈((n - m + posc pos 0 + posc pos 1 + posc pos 2 : ℕ) : ℝ) / 3⌉₊ (posc pos 1)

/-- Definitional unfolding of `baseCaseBound`. -/
theorem baseCaseBound_def (n m : ℕ) (pos : Fin 3 → ℕ) :
    baseCaseBound n m pos =
      max ⌈((n - m + posc pos 0 + posc pos 1 + posc pos 2 : ℕ) : ℝ) / 3⌉₊ (posc pos 1) := by rfl

private lemma sum_posc_three (pos : Fin 3 → ℕ) :
    posc pos 0 + posc pos 1 + posc pos 2 = ∑ x : Fin 3, pos x := by
  have h := sum_posc pos; rw [Fin.sum_univ_three] at h; omega

private lemma exists_stepPos_sum_le {K : ℕ} (pos : Fin K → ℕ) (S : Finset (Fin K)) :
    ∃ choice : Bool, ∑ x : Fin K, stepPos pos S choice x ≤ (∑ x : Fin K, pos x) + K / 2 := by
  have hle : S.card ≤ K := by simpa using S.card_le_univ
  by_cases hcard : S.card ≤ K / 2
  · exact ⟨true, by rw [sum_stepPos_true]; omega⟩
  · exact ⟨false, by rw [sum_stepPos_false]; omega⟩

private lemma eveWinsIn_avoid_coin {K : ℕ} (rem : ℕ) (pos : Fin K → ℕ) (x₁ : Fin K) :
    EveWinsIn rem pos
      (fun finalPos ↦ finalPos x₁ = pos x₁ ∧ ∀ x : Fin K, finalPos x ≤ pos x + rem) := by
  induction rem generalizing pos with
  | zero => rw [eveWinsIn_zero]; exact ⟨rfl, fun _ ↦ by omega⟩
  | succ rem ih =>
    rw [eveWinsIn_succ]; intro S
    by_cases hx₁ : x₁ ∈ S
    · refine Or.inr ((ih (stepPos pos S false)).mono fun finalPos ⟨hfix, hbd⟩ ↦
        ⟨by rw [hfix]; simp [hx₁], fun x ↦ ?_⟩)
      have := hbd x; have := stepPos_le_succ pos S false x; omega
    · refine Or.inl ((ih (stepPos pos S true)).mono fun finalPos ⟨hfix, hbd⟩ ↦
        ⟨by rw [hfix]; simp [hx₁], fun x ↦ ?_⟩)
      have := hbd x; have := stepPos_le_succ pos S true x; omega

/-- Game-tree form of the 3-coin base case: from any board `pos : Fin 3 → ℕ` after `m ≤ n` rounds,
Eve has a strategy over the remaining `n - m` rounds ensuring
`posc finalPos 1 ≤ baseCaseBound n m pos`. -/
theorem eveWinsIn_base_case {n m : ℕ} (hm : m ≤ n) (pos : Fin 3 → ℕ) :
    EveWinsIn (n - m) pos (fun finalPos ↦ posc finalPos 1 ≤ baseCaseBound n m pos) := by
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hgoal : ∀ (r : ℕ) (p : Fin 3 → ℕ), EveWinsIn r p (fun finalPos ↦
      posc finalPos 1 ≤ max ⌈((r + posc p 0 + posc p 1 + posc p 2 : ℕ) : ℝ) / 3⌉₊ (posc p 1)) := by
    intro r; induction r with
    | zero => intro p; rw [eveWinsIn_zero]; exact le_max_right _ _
    | succ r ih =>
      intro p
      let c : ℕ := ⌈((r + 1 + posc p 0 + posc p 1 + posc p 2 : ℕ) : ℝ) / 3⌉₊
      by_cases hc : c ≤ posc p 1
      · have hceil : (((r + 1 + posc p 0 + posc p 1 + posc p 2 : ℕ) : ℝ) / 3) ≤ (c : ℝ) :=
          Nat.le_ceil _
        have hc_real : (c : ℝ) ≤ (posc p 1 : ℝ) := by exact_mod_cast hc
        have hsum3 : r + 1 + posc p 0 + posc p 1 + posc p 2 ≤ 3 * posc p 1 := by
          exact_mod_cast (show ((r + 1 + posc p 0 + posc p 1 + posc p 2 : ℕ) : ℝ) ≤
            3 * (posc p 1 : ℝ) by linarith)
        have hp12 : posc p 1 ≤ posc p 2 := posc_monotone p (by decide)
        let x₀ : Fin 3 := coinAt p 0
        let x₁ : Fin 3 := coinAt p 1
        have hx₀₁ : x₀ ≠ x₁ := (coinAt p).injective.ne (by decide)
        refine (eveWinsIn_avoid_coin (r + 1) p x₁).mono fun finalPos ⟨hfix, hbd⟩ ↦ ?_
        rw [max_eq_right hc]
        refine posc_le_of_subset_le (T := {x₀, x₁}) (fun x hx ↦ ?_) (by rw [card_pair hx₀₁]; decide)
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · have := hbd x₀; have : p x₀ = posc p 0 := pos_coinAt p 0; omega
        · rw [hfix]; exact le_of_eq (pos_coinAt p 1)
      · push Not at hc
        rw [eveWinsIn_succ]; intro S
        obtain ⟨choice, hstep_sum⟩ := exists_stepPos_sum_le p S
        let p' := stepPos p S choice
        have hstep' : ∑ x : Fin 3, p' x ≤ (∑ x : Fin 3, p x) + 1 := by simpa [p'] using hstep_sum
        have hsum_p' : r + posc p' 0 + posc p' 1 + posc p' 2 ≤
            r + 1 + posc p 0 + posc p 1 + posc p 2 := by
          have := sum_posc_three p'; have := sum_posc_three p; omega
        have hc'_le_c : ⌈((r + posc p' 0 + posc p' 1 + posc p' 2 : ℕ) : ℝ) / 3⌉₊ ≤ c := by
          refine Nat.ceil_le.mpr (le_trans ?_ (Nat.le_ceil _))
          have hcast : ((r + posc p' 0 + posc p' 1 + posc p' 2 : ℕ) : ℝ) ≤
              ((r + 1 + posc p 0 + posc p 1 + posc p 2 : ℕ) : ℝ) := by exact_mod_cast hsum_p'
          linarith
        have hp'1 : posc p' 1 ≤ c := by
          have : posc p' 1 ≤ posc p 1 + 1 := (claim_posc p S choice 1).2; omega
        have hwin := (ih p').mono fun finalPos hfp ↦
          hfp.trans ((max_le hc'_le_c hp'1).trans (le_max_left c (posc p 1)))
        cases choice
        · exact Or.inr hwin
        · exact Or.inl hwin
  simpa [baseCaseBound_def, Nat.add_sub_cancel_left] using hgoal rem pos

/-- Trajectory prefix-extension form of the 3-coin base case: in any `n`-round coin game on `3`
coins where `m ≤ n` rounds have already been played with Eve choices `prefixChoices`, Eve can extend
`prefixChoices` to all `n` rounds so that the final second-smallest coin position is at most
`baseCaseBound n m pos_m`. -/
theorem thm_base_case {n m : ℕ} (hm : m ≤ n) (bob : BobStrategy 3 n)
    (prefixChoices : Fin m → Bool) :
    let pos_m := playCoinGame (n := m)
      (fun t hist ↦ bob ⟨t.val, t.isLt.trans_le hm⟩ hist) prefixChoices (Fin.last m)
    ∃ choices : Fin n → Bool,
      (∀ t : Fin m, choices ⟨t.val, t.isLt.trans_le hm⟩ = prefixChoices t) ∧
        posc (playCoinGame bob choices (Fin.last n)) 1 ≤ baseCaseBound n m pos_m :=
  (eveWinsIn_base_case hm _).exists_extension hm bob prefixChoices

/-! ### Section 3: Inductive Step on `2 ^ (ℓ + 1) - 1` Coins -/

/-- Threshold `θ_ℓ = ⌈((2 ^ ℓ - 1) * (n - m) + ∑ i, posc_m(i)) / (2 ^ (ℓ + 1) - 1)⌉` bounding the
final `(ℓ + 1)`-th coin position in an `n`-round `(2 ^ (ℓ + 1) - 1)`-coin game from round `m`. -/
noncomputable def inductiveThreshold (ℓ n m : ℕ) (pos : Fin (2 ^ (ℓ + 1) - 1) → ℕ) : ℕ :=
  ⌈(((2 ^ ℓ - 1) * (n - m) + ∑ i, posc pos i : ℕ) : ℝ) / ((2 : ℝ) ^ (ℓ + 1) - 1)⌉₊

/-- Definitional unfolding of `inductiveThreshold`. -/
theorem inductiveThreshold_def (ℓ n m : ℕ) (pos : Fin (2 ^ (ℓ + 1) - 1) → ℕ) :
    inductiveThreshold ℓ n m pos =
      ⌈(((2 ^ ℓ - 1) * (n - m) + ∑ i, posc pos i : ℕ) : ℝ) / ((2 : ℝ) ^ (ℓ + 1) - 1)⌉₊ := by rfl

private lemma posc_apply_of_monotone {K : ℕ} {f : Fin K → ℕ} (hf : Monotone f) (i : Fin K) :
    posc f i = f i := by
  rw [posc_def, coinAt_def, Tuple.sort_eq_refl_iff_monotone.mpr hf]; rfl

private lemma two_mul_sum_mid_le_sum_posc {ℓ : ℕ} (pos : Fin (2 ^ (ℓ + 1) - 1) → ℕ) :
    posc pos ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow ℓ.succ_ne_zero)⟩ +
      2 * ∑ j : Fin (2 ^ ℓ - 1), posc pos ⟨j.val + 1, by rw [Nat.pow_succ]; omega⟩ ≤
      ∑ i : Fin (2 ^ (ℓ + 1) - 1), posc pos i := by
  have h1le : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hK : 1 + ((2 ^ ℓ - 1) + (2 ^ ℓ - 1)) = 2 ^ (ℓ + 1) - 1 := by rw [Nat.pow_succ]; omega
  have hsplit : ∑ i : Fin (2 ^ (ℓ + 1) - 1), posc pos i =
      ∑ i : Fin (1 + ((2 ^ ℓ - 1) + (2 ^ ℓ - 1))), posc pos (Fin.cast hK i) :=
    (Equiv.sum_comp (Fin.castOrderIso hK).toEquiv (posc pos)).symm
  rw [hsplit, Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_add]
  have h0 : posc pos (Fin.cast hK (Fin.castAdd ((2 ^ ℓ - 1) + (2 ^ ℓ - 1)) 0)) =
      posc pos ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow ℓ.succ_ne_zero)⟩ := by congr 1
  have hleft :
      ∑ j : Fin (2 ^ ℓ - 1), posc pos (Fin.cast hK (Fin.natAdd 1 (Fin.castAdd (2 ^ ℓ - 1) j))) =
        ∑ j : Fin (2 ^ ℓ - 1), posc pos ⟨j.val + 1, by rw [Nat.pow_succ]; omega⟩ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]; omega
  have hmid_le :
      ∑ j : Fin (2 ^ ℓ - 1), posc pos (Fin.cast hK (Fin.natAdd 1 (Fin.castAdd (2 ^ ℓ - 1) j))) ≤
        ∑ j : Fin (2 ^ ℓ - 1),
          posc pos (Fin.cast hK (Fin.natAdd 1 (Fin.natAdd (2 ^ ℓ - 1) j))) := by
    refine Finset.sum_le_sum fun j _ ↦ posc_monotone pos ?_
    rw [Fin.le_def]; simp
  rw [h0, hleft]; rw [hleft] at hmid_le; omega

/-- Sum bound on the middle `2 ^ ℓ - 1` coins `c_T(2), ..., c_T(2 ^ ℓ)` at transition round `T`
(`m ≤ T ≤ n`) when the smallest coin hits `θ_ℓ + T - n` after `T - m` smaller-set steps. -/
theorem eqn_bound_ell_sub_one {ℓ n m T : ℕ} (hℓ : 1 ≤ ℓ) (hmT : m ≤ T) (hTn : T ≤ n)
    (pos_m pos_T : Fin (2 ^ (ℓ + 1) - 1) → ℕ)
    (hsum : ∑ i, posc pos_T i ≤ (2 ^ ℓ - 1) * (T - m) + ∑ i, posc pos_m i)
    (hpos0 : (posc pos_T ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow ℓ.succ_ne_zero)⟩ : ℤ) =
      (inductiveThreshold ℓ n m pos_m : ℤ) + (T : ℤ) - (n : ℤ)) :
    ((∑ j : Fin (2 ^ ℓ - 1), posc pos_T ⟨j.val + 1, by rw [Nat.pow_succ]; omega⟩ : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ (ℓ - 1) - 1) * (T : ℝ) - ((2 : ℝ) ^ ℓ - 1) / 2 * (m : ℝ) +
        (1 / 2) * ((n : ℝ) + (∑ i, posc pos_m i : ℕ) - (inductiveThreshold ℓ n m pos_m : ℝ)) := by
  have hpos0_nat : posc pos_T ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow ℓ.succ_ne_zero)⟩ + (n - T) =
      inductiveThreshold ℓ n m pos_m := by omega
  have hcomb_nat : inductiveThreshold ℓ n m pos_m +
      2 * ∑ j : Fin (2 ^ ℓ - 1), posc pos_T ⟨j.val + 1, by rw [Nat.pow_succ]; omega⟩ ≤
      (2 ^ ℓ - 1) * (T - m) + ∑ i, posc pos_m i + (n - T) := by
    have := (two_mul_sum_mid_le_sum_posc pos_T).trans hsum; omega
  have hcomb_real : (inductiveThreshold ℓ n m pos_m : ℝ) +
      2 * ((∑ j : Fin (2 ^ ℓ - 1), posc pos_T ⟨j.val + 1, by rw [Nat.pow_succ]; omega⟩ : ℕ) : ℝ) ≤
      ((2 ^ ℓ - 1 : ℕ) : ℝ) * ((T - m : ℕ) : ℝ) + ((∑ i, posc pos_m i : ℕ) : ℝ) +
        ((n - T : ℕ) : ℝ) := by exact_mod_cast hcomb_nat
  have hpow_pred : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓ]
    ring
  rw [Nat.cast_sub (Nat.one_le_two_pow (n := ℓ)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_sub hmT, Nat.cast_sub hTn, hpow_pred] at hcomb_real
  rw [hpow_pred]
  linarith [show (2 * (2 : ℝ) ^ (ℓ - 1) - 1) * ((T : ℝ) - (m : ℝ)) + ((∑ i, posc pos_m i : ℕ) : ℝ) +
      ((n : ℝ) - (T : ℝ)) - (inductiveThreshold ℓ n m pos_m : ℝ) =
    2 * (((2 : ℝ) ^ (ℓ - 1) - 1) * (T : ℝ) - (2 * (2 : ℝ) ^ (ℓ - 1) - 1) / 2 * (m : ℝ) +
      1 / 2 * ((n : ℝ) + ((∑ i, posc pos_m i : ℕ) : ℝ) -
        (inductiveThreshold ℓ n m pos_m : ℝ))) by ring]

/-- Ceiling comparison `θ'_{ℓ - 1} ≤ θ_ℓ` at transition round `T`: when the restricted `(2 ^ ℓ - 1)`
subgame board `pos'_T` consists of the coins `c_T(2), ..., c_T(2 ^ ℓ)`, its `(ℓ - 1)`-threshold
from round `T` does not exceed the outer `ℓ`-threshold `inductiveThreshold ℓ n m pos_m`. -/
theorem inductiveThreshold_sub_one_le {ℓ n m T : ℕ} (hℓ : 2 ≤ ℓ) (hmT : m ≤ T) (hTn : T ≤ n)
    (pos_m pos_T : Fin (2 ^ (ℓ + 1) - 1) → ℕ)
    (pos'_T : Fin (2 ^ ((ℓ - 1) + 1) - 1) → ℕ)
    (hsum : ∑ i, posc pos_T i ≤ (2 ^ ℓ - 1) * (T - m) + ∑ i, posc pos_m i)
    (hpos0 : (posc pos_T ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow ℓ.succ_ne_zero)⟩ : ℤ) =
      (inductiveThreshold ℓ n m pos_m : ℤ) + (T : ℤ) - (n : ℤ))
    (hsub : ∑ j, posc pos'_T j =
      ∑ j : Fin (2 ^ ℓ - 1), posc pos_T ⟨j.val + 1, by rw [Nat.pow_succ]; omega⟩) :
    inductiveThreshold (ℓ - 1) n T pos'_T ≤ inductiveThreshold ℓ n m pos_m := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have heqn := eqn_bound_ell_sub_one hℓ1 hmT hTn pos_m pos_T hsum hpos0
  rw [← hsub] at heqn
  rw [inductiveThreshold_def (ℓ - 1) n T pos'_T]
  refine Nat.ceil_le.mpr ?_
  let θ : ℕ := inductiveThreshold ℓ n m pos_m
  let A : ℝ := ((2 : ℝ) ^ ℓ - 1) * ((n : ℝ) - (m : ℝ)) + ((∑ i, posc pos_m i : ℕ) : ℝ)
  have hm_le_n : m ≤ n := hmT.trans hTn
  have hA_eq : (((2 ^ ℓ - 1) * (n - m) + ∑ i, posc pos_m i : ℕ) : ℝ) = A := by
    simp only [A, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.one_le_two_pow (n := ℓ)),
      Nat.cast_sub hm_le_n, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hθ_ge : A / ((2 : ℝ) ^ (ℓ + 1) - 1) ≤ (θ : ℝ) := by
    rw [← hA_eq]; exact (Nat.le_ceil _).trans (by simp [θ, inductiveThreshold_def])
  have hpow_pred : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hℓ1]
    ring
  have hpow_succ : (2 : ℝ) ^ (ℓ + 1) = 2 * (2 : ℝ) ^ ℓ := by ring
  have hpow_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    exact_mod_cast (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by norm_num) hℓ)
  have hden_eq : (2 : ℝ) ^ ((ℓ - 1) + 1) - 1 = (2 : ℝ) ^ ℓ - 1 := by rw [Nat.sub_add_cancel hℓ1]
  have hden_sub_pos : 0 < (2 : ℝ) ^ ((ℓ - 1) + 1) - 1 := by linarith
  have hden_pos : 0 < (2 : ℝ) ^ (ℓ + 1) - 1 := by linarith
  have hnum_sub : (((2 ^ (ℓ - 1) - 1) * (n - T) + ∑ j, posc pos'_T j : ℕ) : ℝ) =
      ((2 : ℝ) ^ (ℓ - 1) - 1) * ((n : ℝ) - (T : ℝ)) + ((∑ j, posc pos'_T j : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.one_le_two_pow (n := ℓ - 1)),
      Nat.cast_sub hTn, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hnum_le : ((2 : ℝ) ^ (ℓ - 1) - 1) * ((n : ℝ) - (T : ℝ)) + ((∑ j, posc pos'_T j : ℕ) : ℝ) ≤
      (A - (θ : ℝ)) / 2 := by
    have heqn' : ((∑ j, posc pos'_T j : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ (ℓ - 1) - 1) * (T : ℝ) - (2 * (2 : ℝ) ^ (ℓ - 1) - 1) / 2 * (m : ℝ) +
          1 / 2 * ((n : ℝ) + ((∑ i, posc pos_m i : ℕ) : ℝ) - (θ : ℝ)) := by
      simpa [θ, hpow_pred] using heqn
    have hA' : (A - (θ : ℝ)) / 2 =
        ((2 * (2 : ℝ) ^ (ℓ - 1) - 1) * ((n : ℝ) - (m : ℝ)) +
          ((∑ i, posc pos_m i : ℕ) : ℝ) - (θ : ℝ)) / 2 := by simp only [A, hpow_pred]
    linarith [show ((2 : ℝ) ^ (ℓ - 1) - 1) * ((n : ℝ) - (T : ℝ)) +
        (((2 : ℝ) ^ (ℓ - 1) - 1) * (T : ℝ) - (2 * (2 : ℝ) ^ (ℓ - 1) - 1) / 2 * (m : ℝ) +
          1 / 2 * ((n : ℝ) + ((∑ i, posc pos_m i : ℕ) : ℝ) - (θ : ℝ))) =
      ((2 * (2 : ℝ) ^ (ℓ - 1) - 1) * ((n : ℝ) - (m : ℝ)) +
        ((∑ i, posc pos_m i : ℕ) : ℝ) - (θ : ℝ)) / 2 by ring]
  have hA_sub_θ : (A - (θ : ℝ)) / 2 ≤ (θ : ℝ) * ((2 : ℝ) ^ ℓ - 1) := by
    have hmul := (div_le_iff₀ hden_pos).mp hθ_ge
    linarith [show (θ : ℝ) * ((2 : ℝ) ^ (ℓ + 1) - 1) =
      2 * ((θ : ℝ) * ((2 : ℝ) ^ ℓ - 1)) + (θ : ℝ) by rw [hpow_succ]; ring]
  rw [hnum_sub, div_le_iff₀ hden_sub_pos, hden_eq]
  exact hnum_le.trans hA_sub_θ

private lemma all_le_threshold_of_zero_ge {ℓ n : ℕ} (pos : Fin (2 ^ (ℓ + 1) - 1) → ℕ)
    (h0 : inductiveThreshold ℓ n n pos ≤
      posc pos ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow ℓ.succ_ne_zero)⟩)
    (idx : Fin (2 ^ (ℓ + 1) - 1)) :
    posc pos idx ≤ inductiveThreshold ℓ n n pos := by
  let K : ℕ := 2 ^ (ℓ + 1) - 1
  let θ : ℕ := inductiveThreshold ℓ n n pos
  have hK_pos : 0 < K := Nat.sub_pos_of_lt (Nat.one_lt_two_pow ℓ.succ_ne_zero)
  have hK_cast : ((2 : ℝ) ^ (ℓ + 1) - 1) = (K : ℝ) := by
    simp [K, Nat.cast_sub (Nat.one_le_two_pow (n := ℓ + 1))]
  have hceil : ((∑ i, posc pos i : ℕ) : ℝ) / (K : ℝ) ≤ (θ : ℝ) := by
    simpa [θ, inductiveThreshold_def, hK_cast] using
      Nat.le_ceil ((((2 ^ ℓ - 1) * (n - n) + ∑ i, posc pos i : ℕ) : ℝ) / ((2 : ℝ) ^ (ℓ + 1) - 1))
  have hsum_le : ∑ i : Fin K, posc pos i ≤ θ * K := by
    exact_mod_cast (div_le_iff₀ (by exact_mod_cast hK_pos : 0 < (K : ℝ))).mp hceil
  by_contra! hgt
  have hall : ∀ i : Fin K, θ ≤ posc pos i := fun i ↦
    h0.trans (posc_monotone pos (Fin.le_def.mpr (Nat.zero_le i.val)))
  have hsplit : ∑ i : Fin K, posc pos i = posc pos idx + ∑ i ∈ univ.erase idx, posc pos i :=
    (add_sum_erase univ (posc pos) (mem_univ idx)).symm
  have herase : (K - 1) * θ ≤ ∑ i ∈ univ.erase idx, posc pos i :=
    (by simp [card_erase_of_mem, K] : (K - 1) * θ = ∑ _i ∈ univ.erase idx, θ).trans_le
      (Finset.sum_le_sum fun i _ ↦ hall i)
  have hmul_comm : (K - 1) * θ + θ = θ * K := by
    rw [show (K - 1) * θ + θ = ((K - 1) + 1) * θ by ring, Nat.sub_add_cancel hK_pos, Nat.mul_comm]
  rw [hsplit] at hsum_le; omega

/-- Game-tree form of the `(2 ^ (ℓ + 1) - 1)`-coin inductive step: for `1 ≤ ℓ`, `m ≤ n`, and any
board `pos` satisfying `posc pos 0 ≥ inductiveThreshold ℓ n m pos + m - n`, Eve has an adaptive
strategy over the remaining `n - m` rounds ensuring
`posc finalPos ℓ ≤ inductiveThreshold ℓ n m pos`. -/
theorem eveWinsIn_inductive_step {ℓ n m : ℕ} (hℓ : 1 ≤ ℓ) (hm : m ≤ n)
    (pos : Fin (2 ^ (ℓ + 1) - 1) → ℕ)
    (hpos0 : (inductiveThreshold ℓ n m pos : ℤ) + (m : ℤ) - (n : ℤ) ≤
      (posc pos ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow ℓ.succ_ne_zero)⟩ : ℤ)) :
    EveWinsIn (n - m) pos (fun finalPos ↦
      posc finalPos ⟨ℓ, Nat.lt_sub_of_add_lt (ℓ + 1).lt_two_pow_self⟩ ≤
        inductiveThreshold ℓ n m pos) := by
  induction ℓ, hℓ using Nat.le_induction generalizing n m with
  | base =>
    let pos3 : Fin 3 → ℕ := pos
    let θ₁ : ℕ := inductiveThreshold 1 n m pos
    have hθ₁_eq : θ₁ = ⌈((n - m + posc pos3 0 + posc pos3 1 + posc pos3 2 : ℕ) : ℝ) / 3⌉₊ := by
      change inductiveThreshold 1 n m pos = _
      rw [inductiveThreshold_def]
      change ⌈(((2 ^ 1 - 1) * (n - m) + ∑ i : Fin 3, posc pos3 i : ℕ) : ℝ) /
        ((2 : ℝ) ^ (1 + 1) - 1)⌉₊ = _
      rw [Fin.sum_univ_three (posc pos3)]; norm_num [Nat.add_assoc]
    have hceil : (((n - m + posc pos3 0 + posc pos3 1 + posc pos3 2 : ℕ) : ℝ) / 3) ≤ (θ₁ : ℝ) :=
      hθ₁_eq ▸ Nat.le_ceil _
    have h3θ₁ : n - m + posc pos3 0 + posc pos3 1 + posc pos3 2 ≤ 3 * θ₁ := by
      exact_mod_cast (show ((n - m + posc pos3 0 + posc pos3 1 + posc pos3 2 : ℕ) : ℝ) ≤
        3 * (θ₁ : ℝ) by linarith)
    have hp12 : posc pos3 1 ≤ posc pos3 2 := posc_monotone pos3 (by decide)
    have hp1_le_θ₁ : posc pos3 1 ≤ θ₁ := by
      have : (θ₁ : ℤ) + (m : ℤ) - (n : ℤ) ≤ (posc pos3 0 : ℤ) := hpos0; omega
    have hbase_eq : baseCaseBound n m pos3 = θ₁ := by
      rw [baseCaseBound_def, ← hθ₁_eq]; exact max_eq_left hp1_le_θ₁
    exact (eveWinsIn_base_case hm pos3).mono fun _ hfp ↦ by rwa [hbase_eq] at hfp
  | succ d hd ih_d =>
    have hK_pos : 0 < 2 ^ ((d + 1) + 1) - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_two_pow (d + 1).succ_ne_zero)
    have hK'_pos : 0 < 2 ^ (d + 1) - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow d.succ_ne_zero)
    obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hm
    have hsub_rem : n - m = rem := by omega
    rw [hsub_rem]
    induction rem generalizing m pos with
    | zero =>
      rw [eveWinsIn_zero]
      have hmn : m = n := by omega
      subst hmn
      exact all_le_threshold_of_zero_ge pos (by omega)
        ⟨d + 1, Nat.lt_sub_of_add_lt (d + 2).lt_two_pow_self⟩
    | succ rem ih_rem =>
      let K : ℕ := 2 ^ ((d + 1) + 1) - 1
      let K' : ℕ := 2 ^ (d + 1) - 1
      let θ : ℕ := inductiveThreshold (d + 1) n m pos
      by_cases hgt : (θ : ℤ) + (m : ℤ) - (n : ℤ) < (posc pos ⟨0, hK_pos⟩ : ℤ)
      · rw [eveWinsIn_succ]; intro S
        obtain ⟨choice, hstep_sum⟩ := exists_stepPos_sum_le pos S
        let pos' := stepPos pos S choice
        have hhalf : K / 2 = 2 ^ (d + 1) - 1 := by
          have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
          have : 2 ^ ((d + 1) + 1) = 2 * 2 ^ (d + 1) := by ring
          omega
        have hsum_pos' : ∑ i, posc pos' i ≤ (∑ i, posc pos i) + (2 ^ (d + 1) - 1) := by
          rw [sum_posc pos', sum_posc pos]; simpa [pos', K, hhalf] using hstep_sum
        have hnum_le : (2 ^ (d + 1) - 1) * (n - (m + 1)) + ∑ i, posc pos' i ≤
            (2 ^ (d + 1) - 1) * (n - m) + ∑ i, posc pos i := by
          rw [show n - (m + 1) = rem by omega, hsub_rem]
          calc
            (2 ^ (d + 1) - 1) * rem + ∑ i, posc pos' i ≤
                (2 ^ (d + 1) - 1) * rem + ((∑ i, posc pos i) + (2 ^ (d + 1) - 1)) := by omega
            _ = (2 ^ (d + 1) - 1) * (rem + 1) + ∑ i, posc pos i := by ring
        have hθ'_le_θ : inductiveThreshold (d + 1) n (m + 1) pos' ≤ θ := by
          rw [inductiveThreshold_def]
          refine Nat.ceil_le.mpr (le_trans ?_ (Nat.le_ceil _))
          have hden_pos : 0 < (2 : ℝ) ^ ((d + 1) + 1) - 1 := by
            have : (1 : ℝ) < (2 : ℝ) ^ ((d + 1) + 1) :=
              one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
            linarith
          exact div_le_div_of_nonneg_right (by exact_mod_cast hnum_le) hden_pos.le
        have hpos'0_ge : (inductiveThreshold (d + 1) n (m + 1) pos' : ℤ) + ((m + 1 : ℕ) : ℤ) -
            (n : ℤ) ≤ (posc pos' ⟨0, hK_pos⟩ : ℤ) := by
          have : posc pos ⟨0, hK_pos⟩ ≤ posc pos' ⟨0, hK_pos⟩ := (claim_posc pos S choice _).1
          dsimp only [θ] at hgt; omega
        have hwin :=
          (ih_rem (by omega) pos' hpos'0_ge (by omega) (by omega)).mono fun _ hfp ↦
            hfp.trans hθ'_le_θ
        cases choice
        · exact Or.inr hwin
        · exact Or.inl hwin
      · have heq0 : (posc pos ⟨0, hK_pos⟩ : ℤ) = (θ : ℤ) + (m : ℤ) - (n : ℤ) := by omega
        have hj_bound : ∀ j : Fin K', j.val + 1 < K := fun j ↦ by
          have := j.isLt; dsimp only [K]; rw [Nat.pow_succ]; omega
        let emb : Fin K' ↪ Fin K :=
          ⟨fun j ↦ coinAt pos ⟨j.val + 1, hj_bound j⟩, fun _ _ heq ↦ by
            ext; simpa [Fin.ext_iff] using (coinAt pos).injective heq⟩
        have hmono_sub : Monotone (pos ∘ emb) := fun j₁ j₂ hj₁₂ ↦ by
          change pos (coinAt pos ⟨j₁.val + 1, hj_bound j₁⟩) ≤
            pos (coinAt pos ⟨j₂.val + 1, hj_bound j₂⟩)
          rw [pos_coinAt pos, pos_coinAt pos]
          exact posc_monotone pos (Fin.mk_le_mk.mpr (Nat.add_le_add_right (Fin.le_def.mp hj₁₂) 1))
        have hposc_sub : ∀ j : Fin K', posc (pos ∘ emb) j = posc pos ⟨j.val + 1, hj_bound j⟩ :=
          fun j ↦ (posc_apply_of_monotone hmono_sub j).trans (pos_coinAt pos _)
        have hθ'_le_θ : inductiveThreshold d n m (pos ∘ emb) ≤ θ :=
          inductiveThreshold_sub_one_le (ℓ := d + 1) (by omega) le_rfl hm pos pos (pos ∘ emb)
            (by simp) heq0 (Finset.sum_congr rfl fun j _ ↦ hposc_sub j)
        have hsub0 : (inductiveThreshold d n m (pos ∘ emb) : ℤ) + (m : ℤ) - (n : ℤ) ≤
            (posc (pos ∘ emb) ⟨0, hK'_pos⟩ : ℤ) := by
          have h01 : posc pos ⟨0, hK_pos⟩ ≤ posc pos ⟨1, hj_bound ⟨0, hK'_pos⟩⟩ :=
            posc_monotone pos (Fin.mk_le_mk.mpr (Nat.zero_le 1))
          have hsub0_eq := hposc_sub ⟨0, hK'_pos⟩
          simp only [zero_add] at hsub0_eq; omega
        have hsub_win := ih_d hm (pos ∘ emb) hsub0
        rw [hsub_rem] at hsub_win
        refine (hsub_win.lift_embedding emb pos).mono fun finalPos ⟨hsub_final, hgrowth⟩ ↦ ?_
        have hlt_sub_card : d < #{j : Fin K' | (finalPos ∘ emb) j ≤ θ} :=
          (posc_le_iff_lt_card_filter (finalPos ∘ emb)
            ⟨d, Nat.lt_sub_of_add_lt (d + 1).lt_two_pow_self⟩ θ).mp (hsub_final.trans hθ'_le_θ)
        let S_sub : Finset (Fin K') := univ.filter fun j ↦ finalPos (emb j) ≤ θ
        let x₀ : Fin K := coinAt pos ⟨0, hK_pos⟩
        have hx₀_not_mem : x₀ ∉ S_sub.map emb := fun hmem ↦ by
          obtain ⟨j, _, hj_eq⟩ := mem_map.mp hmem
          have : j.val + 1 = 0 := congrArg Fin.val ((coinAt pos).injective hj_eq); omega
        have hx₀_le : finalPos x₀ ≤ θ := by
          have := hgrowth x₀; have : pos x₀ = posc pos ⟨0, hK_pos⟩ := pos_coinAt pos _; omega
        refine posc_le_of_subset_le (T := insert x₀ (S_sub.map emb)) (fun x hx ↦ ?_) ?_
        · rcases mem_insert.mp hx with rfl | hx_map
          · exact hx₀_le
          · obtain ⟨j, hj, rfl⟩ := mem_map.mp hx_map; exact (mem_filter.mp hj).2
        · rw [card_insert_of_notMem hx₀_not_mem, card_map]
          change d + 1 < #{j : Fin K' | (finalPos ∘ emb) j ≤ θ} + 1; omega

/-- Trajectory prefix-extension form of the `(2 ^ (ℓ + 1) - 1)`-coin inductive step: in any
`n`-round coin game on `2 ^ (ℓ + 1) - 1` coins (`1 ≤ ℓ`) where `m ≤ n` rounds have already been
played with Eve choices `prefixChoices` and the resulting board `pos_m` satisfies
`posc pos_m 0 ≥ inductiveThreshold ℓ n m pos_m + m - n`, Eve can extend `prefixChoices` to all `n`
rounds so that the final `(ℓ + 1)`-th coin position is at most `inductiveThreshold ℓ n m pos_m`. -/
theorem thm_inductive_step {ℓ n m : ℕ} (hℓ : 1 ≤ ℓ) (hm : m ≤ n)
    (bob : BobStrategy (2 ^ (ℓ + 1) - 1) n) (prefixChoices : Fin m → Bool)
    (hpos0 :
      let pos_m := playCoinGame (n := m)
        (fun t hist ↦ bob ⟨t.val, t.isLt.trans_le hm⟩ hist) prefixChoices (Fin.last m)
      (inductiveThreshold ℓ n m pos_m : ℤ) + (m : ℤ) - (n : ℤ) ≤
        (posc pos_m ⟨0, Nat.sub_pos_of_lt (Nat.one_lt_two_pow ℓ.succ_ne_zero)⟩ : ℤ)) :
    let pos_m := playCoinGame (n := m)
      (fun t hist ↦ bob ⟨t.val, t.isLt.trans_le hm⟩ hist) prefixChoices (Fin.last m)
    ∃ choices : Fin n → Bool,
      (∀ t : Fin m, choices ⟨t.val, t.isLt.trans_le hm⟩ = prefixChoices t) ∧
        posc (playCoinGame bob choices (Fin.last n))
          ⟨ℓ, Nat.lt_sub_of_add_lt (ℓ + 1).lt_two_pow_self⟩ ≤
          inductiveThreshold ℓ n m pos_m :=
  (eveWinsIn_inductive_step hℓ hm _ hpos0).exists_extension hm bob prefixChoices

/-! ### Section 4: Concluding the Upper Bound on List-Decodable Feedback Codes -/

private lemma eveWinsIn_keep_zero {K : ℕ} (t M : ℕ) (pos : Fin K → ℕ)
    (hZ : 2 ^ t * M ≤ #{x : Fin K | pos x = 0}) :
    EveWinsIn t pos (fun pos' ↦ M ≤ #{x : Fin K | pos' x = 0}) := by
  induction t generalizing pos with
  | zero => rw [eveWinsIn_zero]; simpa using hZ
  | succ t ih =>
    rw [eveWinsIn_succ]; intro S
    let Z : Finset (Fin K) := univ.filter fun x ↦ pos x = 0
    have hsplit : (Z.filter (· ∈ S)).card + (Z.filter (· ∉ S)).card = Z.card :=
      card_filter_add_card_filter_not (· ∈ S)
    have hZ_ge : 2 * (2 ^ t * M) ≤ Z.card := by
      have : 2 ^ (t + 1) * M = 2 * (2 ^ t * M) := by ring
      simpa [Z, this] using hZ
    by_cases hleft : 2 ^ t * M ≤ (Z.filter (· ∈ S)).card
    · refine Or.inr (ih (stepPos pos S false) (hleft.trans (card_le_card fun x hx ↦ ?_)))
      simp only [Z, mem_filter, mem_univ, true_and] at hx ⊢; simp [hx.1, hx.2]
    · refine Or.inl (ih (stepPos pos S true)
        ((by omega : 2 ^ t * M ≤ (Z.filter (· ∉ S)).card).trans (card_le_card fun x hx ↦ ?_)))
      simp only [Z, mem_filter, mem_univ, true_and] at hx ⊢; simp [hx.1, hx.2]

/-- Game-tree winning theorem at `upperBoundRadius ℓ`: for every `ℓ ≥ 1`, every coin count
`K ≥ 8 * (2 ^ (ℓ + 1) - 1)`, and every horizon `n`, Eve has a winning strategy from `initPos K` in
the `(ℓ, upperBoundRadius ℓ; K, n)` coin game. -/
theorem eveWinsIn_upperBoundRadius {ℓ K n : ℕ} (hℓ : 1 ≤ ℓ)
    (hK : 8 * (2 ^ (ℓ + 1) - 1) ≤ K) :
    EveWinsIn n (initPos K) (EveWinsAtEnd ℓ (upperBoundRadius ℓ) n) := by
  let K₀ : ℕ := 2 ^ (ℓ + 1) - 1
  have hℓ_lt_K₀ : ℓ < K₀ := Nat.lt_sub_of_add_lt (ℓ + 1).lt_two_pow_self
  have hK₀_pos : 0 < K₀ := Nat.sub_pos_of_lt (Nat.one_lt_two_pow ℓ.succ_ne_zero)
  have hK₀_le_K : K₀ ≤ K := by dsimp only [K₀]; omega
  have hr_ge : 1 / 3 ≤ upperBoundRadius ℓ := (upperBoundRadius_bounds hℓ).1
  have hr_nonneg : 0 ≤ upperBoundRadius ℓ := by linarith
  have hinit_card : #{x : Fin K | initPos K x = 0} = K := by simp
  by_cases hn : n < 3
  · have hpow_le : 2 ^ n ≤ 8 :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : n ≤ 3)).trans_eq (by norm_num)
    have hZ0 : 2 ^ n * K₀ ≤ #{x : Fin K | initPos K x = 0} := by
      rw [hinit_card]; exact (Nat.mul_le_mul_right K₀ hpow_le).trans hK
    refine (eveWinsIn_keep_zero n K₀ (initPos K) hZ0).mono fun finalPos hZ ↦ ?_
    rw [eveWinsAtEnd_def]
    have hsub : (univ.filter fun x : Fin K ↦ finalPos x = 0) ⊆
        univ.filter fun x : Fin K ↦ (finalPos x : ℝ) ≤ upperBoundRadius ℓ * (n : ℝ) := fun x hx ↦ by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [hx, Nat.cast_zero]; exact mul_nonneg hr_nonneg (Nat.cast_nonneg n)
    have := card_le_card hsub; omega
  · push Not at hn
    have hZ3 : 2 ^ 3 * K₀ ≤ #{x : Fin K | initPos K x = 0} := by
      rw [hinit_card]; simpa [K₀] using hK
    have hn_split : 3 + (n - 3) = n := by omega
    have h3 : EveWinsIn (3 + (n - 3)) (initPos K) (EveWinsAtEnd ℓ (upperBoundRadius ℓ) n) := by
      refine (eveWinsIn_keep_zero 3 K₀ (initPos K) hZ3).trans fun pos₃ hpos₃ ↦ ?_
      let emb : Fin K₀ ↪ Fin K :=
        ⟨fun j ↦ coinAt pos₃ ⟨j.val, j.isLt.trans_le hK₀_le_K⟩, fun _ _ heq ↦ by
          ext; simpa [Fin.ext_iff] using (coinAt pos₃).injective heq⟩
      have hsub_init : pos₃ ∘ emb = initPos K₀ := by
        funext j; rw [initPos_apply]
        change pos₃ (coinAt pos₃ ⟨j.val, j.isLt.trans_le hK₀_le_K⟩) = 0
        rw [pos_coinAt pos₃]
        have hj_lt :
            (⟨j.val, j.isLt.trans_le hK₀_le_K⟩ : Fin K).val < #{x : Fin K | pos₃ x ≤ 0} := by
          simpa using j.isLt.trans_le hpos₃
        exact Nat.eq_zero_of_le_zero ((posc_le_iff_lt_card_filter pos₃ _ 0).mpr hj_lt)
      let θ₀ : ℕ := inductiveThreshold ℓ (n - 3) 0 (initPos K₀)
      have hsum_init0 : ∑ i : Fin (2 ^ (ℓ + 1) - 1), posc (initPos K₀) i = 0 := by simp
      have hθ₀_eq_ceil :
          θ₀ = ⌈(((2 ^ ℓ - 1) * (n - 3) : ℕ) : ℝ) / ((2 : ℝ) ^ (ℓ + 1) - 1)⌉₊ := by
        change inductiveThreshold ℓ (n - 3) 0 (initPos K₀) = _
        rw [inductiveThreshold_def, Nat.sub_zero, hsum_init0, Nat.add_zero]
      have h1le : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
      have hθ₀_le_rem : θ₀ ≤ n - 3 := by
        rw [hθ₀_eq_ceil]; refine Nat.ceil_le.mpr ?_
        have hpow_le : (2 : ℝ) ^ ℓ - 1 ≤ (2 : ℝ) ^ (ℓ + 1) - 1 := by
          have hcast : ((2 : ℝ) ^ ℓ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ ℓ)
          linarith
        have hden_pos : 0 < (2 : ℝ) ^ (ℓ + 1) - 1 := by
          have : (1 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := one_lt_pow₀ (by norm_num) ℓ.succ_ne_zero
          linarith
        rw [div_le_iff₀ hden_pos, Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one, mul_comm ((n - 3 : ℕ) : ℝ)]
        exact mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      have h0_cond : (θ₀ : ℤ) + (0 : ℤ) - ((n - 3 : ℕ) : ℤ) ≤
          (posc (initPos K₀) ⟨0, hK₀_pos⟩ : ℤ) := by rw [posc_initPos]; omega
      have hsub_win : EveWinsIn (n - 3) (pos₃ ∘ emb)
          (fun subFinal ↦ posc subFinal ⟨ℓ, hℓ_lt_K₀⟩ ≤ θ₀) := by
        rw [hsub_init]
        simpa [Nat.sub_zero] using
          eveWinsIn_inductive_step hℓ (Nat.zero_le (n - 3)) (initPos K₀) h0_cond
      have hθ₀_real_le : (θ₀ : ℝ) ≤ upperBoundRadius ℓ * (n : ℝ) := by
        have harg_eq : (((2 ^ ℓ - 1) * (n - 3) : ℕ) : ℝ) / ((2 : ℝ) ^ (ℓ + 1) - 1) =
            upperBoundRadius ℓ * ((n - 3 : ℕ) : ℝ) := by
          rw [upperBoundRadius_eq_div, Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_pow,
            Nat.cast_ofNat, Nat.cast_one, div_mul_eq_mul_div]
        have hθ₀_eq : (θ₀ : ℝ) = (⌈upperBoundRadius ℓ * ((n - 3 : ℕ) : ℝ)⌉₊ : ℝ) := by
          rw [hθ₀_eq_ceil, harg_eq]
        have hceil_lt : (⌈upperBoundRadius ℓ * ((n - 3 : ℕ) : ℝ)⌉₊ : ℝ) <
            upperBoundRadius ℓ * ((n - 3 : ℕ) : ℝ) + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg hr_nonneg (Nat.cast_nonneg _))
        linarith [show upperBoundRadius ℓ * ((n - 3 : ℕ) : ℝ) + 1 =
          upperBoundRadius ℓ * (n : ℝ) - 3 * upperBoundRadius ℓ + 1 by rw [Nat.cast_sub hn]; ring]
      refine (hsub_win.lift_embedding emb pos₃).mono fun finalPos ⟨hsub_final, _⟩ ↦ ?_
      rw [eveWinsAtEnd_def]
      have hlt_sub : ℓ < #{j : Fin K₀ | (finalPos ∘ emb) j ≤ θ₀} :=
        (posc_le_iff_lt_card_filter (finalPos ∘ emb) ⟨ℓ, hℓ_lt_K₀⟩ θ₀).mp hsub_final
      let S_low : Finset (Fin K₀) := univ.filter fun j ↦ finalPos (emb j) ≤ θ₀
      have hmap_sub : S_low.map emb ⊆
          univ.filter fun x : Fin K ↦ (finalPos x : ℝ) ≤ upperBoundRadius ℓ * (n : ℝ) :=
        fun x hx ↦ by
          obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
          simp only [S_low, mem_filter, mem_univ, true_and] at hj ⊢
          exact (Nat.cast_le.mpr hj).trans hθ₀_real_le
      have hcard_map : (S_low.map emb).card = #{j : Fin K₀ | (finalPos ∘ emb) j ≤ θ₀} :=
        card_map emb
      have := card_le_card hmap_sub; omega
    rwa [hn_split] at h3

/-- Strategy-level winning theorem at `upperBoundRadius ℓ`: for every `ℓ ≥ 1`, every coin count
`K ≥ 8 * (2 ^ (ℓ + 1) - 1)`, every horizon `n`, and every adaptive `bob : BobStrategy K n`, Eve wins
the `(ℓ, upperBoundRadius ℓ; K, n)` coin game. -/
theorem eveWinsCoinGame_upperBoundRadius {ℓ K n : ℕ} (hℓ : 1 ≤ ℓ)
    (hK : 8 * (2 ^ (ℓ + 1) - 1) ≤ K) (bob : BobStrategy K n) :
    EveWinsCoinGame ℓ (upperBoundRadius ℓ) bob := by
  rw [eveWinsCoinGame_def]
  exact (eveWinsIn_upperBoundRadius hℓ hK).exists_choices bob

/-- Single-protocol impossibility theorem: for every `ℓ ≥ 1`, every message length `k` with
`8 * (2 ^ (ℓ + 1) - 1) ≤ 2 ^ k`, and every `k`-bit feedback protocol `π`, `π` is not
`(ℓ, upperBoundRadius ℓ)`-list decodable. -/
theorem not_isListDecodableProtocol_upperBoundRadius {ℓ k : ℕ} (hℓ : 1 ≤ ℓ)
    (hk : 8 * (2 ^ (ℓ + 1) - 1) ≤ 2 ^ k) (π : FeedbackProtocol k) :
    ¬ IsListDecodableProtocol ℓ (upperBoundRadius ℓ) π := by
  intro hdec
  have hbob : BobWinsCoinGame ℓ (upperBoundRadius ℓ) (encoderToBobStrategy π.toFeedbackEncoder) :=
    (exists_decoder_isListDecodable_iff_bobWinsCoinGame π.toFeedbackEncoder).mp ⟨π.decode, hdec⟩
  have heve : EveWinsCoinGame ℓ (upperBoundRadius ℓ) (encoderToBobStrategy π.toFeedbackEncoder) :=
    eveWinsCoinGame_upperBoundRadius hℓ hk (encoderToBobStrategy π.toFeedbackEncoder)
  exact not_bobWinsCoinGame_iff.mpr heve hbob

/-- Asymptotic impossibility theorem: for every `ℓ ≥ 1`, there does not exist a binary feedback code
family that is `(ℓ, upperBoundRadius ℓ)`-list decodable for all sufficiently large message lengths
`k`. -/
theorem not_exists_asymptotic_listFeedbackCode_upperBound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬ ∃ C : FeedbackCode, IsAsymptoticListFeedbackCode ℓ (upperBoundRadius ℓ) C := by
  rintro ⟨C, hC⟩
  obtain ⟨k₀, hk₀⟩ := isAsymptoticListFeedbackCode_iff.mp hC
  let k : ℕ := max k₀ (ℓ + 4)
  have hk_bound : 8 * (2 ^ (ℓ + 1) - 1) ≤ 2 ^ k :=
    calc
      8 * (2 ^ (ℓ + 1) - 1) ≤ 8 * 2 ^ (ℓ + 1) := Nat.mul_le_mul_left 8 (Nat.sub_le _ _)
      _ = 2 ^ (ℓ + 4) := by ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (le_max_right k₀ (ℓ + 4))
  exact not_isListDecodableProtocol_upperBoundRadius hℓ hk_bound (C.protocol k)
    (hk₀ k (le_max_left k₀ (ℓ + 4)))

/-- Upper bound on list-decodable binary feedback codes: for every positive integer `ℓ`, there is no
`(ℓ, 1 / 2 - 1 / (2 ^ (ℓ + 2) - 2))`-list feedback code. -/
theorem thm_upper_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬ ∃ C : FeedbackCode, IsListFeedbackCode ℓ (1 / 2 - 1 / ((2 : ℝ) ^ (ℓ + 2) - 2)) C := by
  rintro ⟨C, hC⟩
  rw [← upperBoundRadius_def ℓ] at hC
  exact not_exists_asymptotic_listFeedbackCode_upperBound hℓ ⟨C, hC.toAsymptotic⟩

end Papers.arxiv_2410_01951
