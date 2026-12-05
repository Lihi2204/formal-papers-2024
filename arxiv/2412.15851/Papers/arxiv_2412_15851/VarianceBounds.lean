module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On the behavior of
   binary block-counting functions under addition", arXiv:2412.15851 (v1),
   https://arxiv.org/abs/2412.15851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15851.ForcingBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Forcing Bounds and Two-Sided Variance Order Bounds (Section 6, Lemma 6.3 & Proposition A)

Completion of Lemma 6.3 (`\label{lem:q_bounds}`) and proof of Proposition A
(`\label{prop:variance_ineq}`) for Bartosz Sobolewski, *On the behavior of binary block-counting
functions under addition* (`arXiv:2412.15851v1`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2412.15851».varForcingScalar_ge_of_not_exceptional`,
  `Papers.«arxiv-2412.15851».varForcingScalar_bounds`, `Papers.«arxiv-2412.15851».varLowerConst`,
  `Papers.«arxiv-2412.15851».varUpperConst`, `Papers.«arxiv-2412.15851».blockVar_bounds`,
  `Papers.«arxiv-2412.15851».blockVar_lower_bound`,
  `Papers.«arxiv-2412.15851».blockVar_upper_bound`, `Papers.«arxiv-2412.15851».blockVar_pos`

## Source correspondence
`Block_counting.tex` (`arXiv:2412.15851v1`), Section 6 (`1581–1847`).
-/

@[expose] public section
namespace Papers.arxiv_2412_15851
/-! ### 1. General forcing-term lower bound and full Lemma 6.3 (`\label{lem:q_bounds}`) -/
private lemma two_pow_eq_two_mul_pred {a : ℕ} (ha : 1 ≤ a) : 2 ^ a = 2 * 2 ^ (a - 1) := by
  rw [mul_comm, ← pow_succ, show a - 1 + 1 = a by omega]
private lemma mod_lt_two_mul {a M : ℕ} (h : a < 2 * M) : a % M = if a < M then a else a - M := by
  split_ifs with h1; · exact Nat.mod_eq_of_lt h1
  conv_lhs => rw [show a = (a - M) + M by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
private lemma two_pow_dvd_of_dvd_three_mul : ∀ k v : ℕ, 2 ^ k ∣ 3 * v → 2 ^ k ∣ v
  | 0, _, _ => one_dvd _
  | k + 1, v, ⟨q, hq⟩ => by
    rw [pow_succ', mul_assoc] at hq; rw [pow_succ']
    exact (show v = 2 * (v / 2) by omega) ▸
      Nat.mul_dvd_mul_left 2 (two_pow_dvd_of_dvd_three_mul k (v / 2) ⟨q, by omega⟩)
private lemma prefixSuffixWeightNat_pair_bound {u v : List Bool} (hlen3 : 3 ≤ u.length)
    (hv : u = v ++ [false]) {s : ℕ} (hs0 : 0 < s) (hslt : s < 2 ^ u.length)
    (hnot2 : ¬ (IsSingleFlipWord u ∧ s = 2 ^ (u.length - 1)))
    (hnot3 : ¬ (IsSingleFlipWord u ∧ (s = 2 ^ (u.length - 1) + 1 ∨ s = 2 ^ (u.length - 1) - 1)))
    (hnot4 : ¬ (IsDoublePrefixWord u ∧
      (s = 2 ^ (u.length - 2) ∨ s = 2 ^ u.length - 2 ^ (u.length - 2))))
    (hsymm : wordOfNat (u.length - 1) (((2 ^ u.length + binWordVal u - s) / 2) %
        2 ^ (u.length - 1)) ≠ u.drop 1 ∨
      wordOfNat (u.length - 1) (((binWordVal u + s) / 2) % 2 ^ (u.length - 1)) = u.drop 1) :
    prefixSuffixWeightNat u ((binWordVal u + s) / 2) +
        prefixSuffixWeightNat u ((2 ^ u.length + binWordVal u - s) / 2) ≤
      3 * 2 ^ (u.length - 3) + 2 * prefixSuffixWeightNat u (binWordVal u / 2) := by
  set K := 2 ^ (u.length - 3); have hK : 0 < K := Nat.two_pow_pos _; set M := 2 ^ (u.length - 1)
  have h2K : 2 ^ (u.length - 2) = 2 * K := by
    rw [two_pow_eq_two_mul_pred (by omega), show u.length - 2 - 1 = u.length - 3 by omega]
  have h4K : M = 4 * K := by
    dsimp [M]; rw [two_pow_eq_two_mul_pred (by omega),
      show u.length - 1 - 1 = u.length - 2 by omega, h2K]; ring
  have h8K : 2 ^ u.length = 8 * K := by
    rw [two_pow_eq_two_mul_pred (by omega)]; change 2 * M = 8 * K; omega
  have hM_pos : 0 < M := by omega
  set W := binWordVal u; have hW_even := binWordVal_even_of_append_false hv
  set W' := W / 2; have hW_eq : W = 2 * W' := by omega
  have hW'_lt : W' < M := by have := binWordVal_lt_two_pow u; omega
  set j₁ := ((W + s) / 2) % M; set j₂ := ((2 ^ u.length + W - s) / 2) % M
  set x₁ := wordOfNat (u.length - 1) j₁; set x₂ := wordOfNat (u.length - 1) j₂
  have hj₁_ite : j₁ = if W' + s / 2 < M then W' + s / 2 else W' + s / 2 - M := by
    dsimp [j₁]; rw [show (W + s) / 2 = W' + s / 2 by omega, mod_lt_two_mul (by omega)]
  have hj₂_ite : j₂ = if M + W' - (s + 1) / 2 < M then M + W' - (s + 1) / 2 else
      M + W' - (s + 1) / 2 - M := by
    dsimp [j₂]; rw [show (2 ^ u.length + W - s) / 2 = M + W' - (s + 1) / 2 by omega,
      mod_lt_two_mul (by omega)]
  have hj_iff : ∀ j < M, wordOfNat (u.length - 1) j = u.drop 1 ↔ j = W % M := fun j hj ↦ by
    rw [← wordOfNat_binWordVal_mod_tail u]; refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hv := congrArg binWordVal h
    rwa [binWordVal_wordOfNat_of_lt hj, binWordVal_wordOfNat_of_lt (Nat.mod_lt _ hM_pos)] at hv
  by_cases hx1 : x₁ = u.drop 1
  · have hj₁_W : j₁ = W % M := (hj_iff j₁ (Nat.mod_lt _ hM_pos)).mp hx1
    rw [hj₁_ite, mod_lt_two_mul (by omega : W < 2 * M)] at hj₁_W
    exact prefixSuffixWeightNat_pair_of_div_eq hlen3 hv hs0 hslt hnot2 hnot3 hnot4
      (by split_ifs at hj₁_W <;> omega)
  · have hx2 : x₂ ≠ u.drop 1 := hsymm.resolve_right hx1
    rw [prefixSuffixWeightNat_def u ((W + s) / 2),
      prefixSuffixWeightNat_def u ((2 ^ u.length + W - s) / 2)]
    change prefixSuffixWeight u x₁ + prefixSuffixWeight u x₂ ≤
      3 * 2 ^ (u.length - 3) + 2 * prefixSuffixWeightNat u W'
    by_cases hsub_b : x₁.take (u.length - 2) = u.drop 2 ∧ x₂.take (u.length - 2) = u.drop 2
    · obtain ⟨htk1, htk2⟩ := hsub_b; set v₂ := binWordVal (u.drop 2)
      have hv₂_lt : v₂ < 2 ^ (u.length - 2) := by
        simpa [show (u.drop 2).length = u.length - 2 by simp] using binWordVal_lt_two_pow (u.drop 2)
      have hj_decomp : ∀ j < M, (wordOfNat (u.length - 1) j).take (u.length - 2) = u.drop 2 →
          (j = 2 * v₂ ∨ j = 2 * v₂ + 1) ∧ wordOfNat (u.length - 1) j = u.drop 2 ++ [j % 2 == 1] :=
        fun j hj htk ↦ by
          have hw_s : wordOfNat (u.length - 1) j = wordOfNat (u.length - 2) (j / 2) ++ [j % 2 == 1]
            := by simpa [show u.length - 2 + 1 = u.length - 1 by omega] using
                    wordOfNat_succ_right (u.length - 2) j
          rw [hw_s, List.take_left' (length_wordOfNat _ _)] at htk
          have hval := congrArg binWordVal htk
          rw [binWordVal_wordOfNat_of_lt (by omega)] at hval; exact ⟨by omega, by rw [hw_s, htk]⟩
      obtain ⟨hj₁_cases, hb₁⟩ := hj_decomp j₁ (Nat.mod_lt _ hM_pos) htk1
      obtain ⟨hj₂_cases, hb₂⟩ := hj_decomp j₂ (Nat.mod_lt _ hM_pos) htk2
      have hj_sum : (s % 2 = 0 ∧ (j₁ + j₂ + 4 * K = W ∨ (j₁ + j₂ = W ∧ j₁ ≠ j₂) ∨
            j₁ + j₂ = W + 4 * K)) ∨
          (s % 2 = 1 ∧ (j₁ + j₂ + 4 * K + 1 = W ∨ j₁ + j₂ + 1 = W ∨
            j₁ + j₂ + 1 = W + 4 * K)) := by split_ifs at hj₁_ite hj₂_ite <;> omega
      have hodd_W' : W' % 2 = 1 := by
        by_cases hj1_even : j₁ = 2 * v₂ ∧ s % 2 = 0
        · exfalso
          have h4v_cases : 4 * v₂ = W + 4 * K ∨ 4 * v₂ + 4 * K = W := by omega
          have hW_mod2 : W % (2 * K) = v₂ := by
            rw [← h2K]; conv_lhs => rw [show W = binWordVal (u.take 2 ++ u.drop 2) by
              rw [List.take_append_drop]]
            rw [binWordVal_append, show (u.drop 2).length = u.length - 2 by simp,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hv₂_lt]
          have h4v : (4 * v₂) % (2 * K) = v₂ := by
            rcases h4v_cases with h | h
            · rw [h, show W + 4 * K = W + (2 * K) * 2 by ring, Nat.add_mul_mod_self_left, hW_mod2]
            · conv_rhs => rw [← hW_mod2, ← h, show 4 * v₂ + 4 * K = 4 * v₂ + (2 * K) * 2 by ring,
                Nat.add_mul_mod_self_left]
          have hdvd3 : 2 ^ (u.length - 2) ∣ 3 * v₂ := ⟨(4 * v₂) / (2 * K),
            by rw [h2K]; have := Nat.div_add_mod (4 * v₂) (2 * K); omega⟩
          have hv₂0 := Nat.eq_zero_of_dvd_of_lt
            (two_pow_dvd_of_dvd_three_mul (u.length - 2) v₂ hdvd3) hv₂_lt
          have hWM0 : W % M = 0 := by rw [show W = M by omega, Nat.mod_self]
          exact hx1 ((hj_iff j₁ (Nat.mod_lt _ hM_pos)).mpr (by omega))
        · omega
      have hbd1 := prefixSuffixWeight_drop_two_append_le hlen3 hv hodd_W' (j₁ % 2 == 1)
      have hbd2 := prefixSuffixWeight_drop_two_append_le hlen3 hv hodd_W' (j₂ % 2 == 1)
      dsimp [x₁, x₂]; rw [hb₁, hb₂]; omega
    · have h1_le := prefixSuffixWeight_le_of_ne_tail (length_wordOfNat _ _) hx1
      have h2_le := prefixSuffixWeight_le_of_ne_tail (length_wordOfNat _ _) hx2
      by_cases htk1 : x₁.take (u.length - 2) = u.drop 2
      · have := prefixSuffixWeight_le_of_ne_tail_of_take_ne hlen3 (length_wordOfNat _ _) hx2
          (fun h2 ↦ hsub_b ⟨htk1, h2⟩)
        dsimp [x₁, x₂] at *; omega
      · have := prefixSuffixWeight_le_of_ne_tail_of_take_ne hlen3 (length_wordOfNat _ _) hx1 htk1
        dsimp [x₁, x₂] at *; omega
/-- General forcing-term lower bound of Lemma 6.3 (`2 ≤ |w|`): outside cases (i)–(iv),
`q^w_t ≥ 2^{-(|w|+1)}`. -/
theorem varForcingScalar_ge_of_not_exceptional {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (h1 : t % 2 ^ w.length ≠ 0)
    (h2 : ¬ (IsSingleFlipWord w ∧ t % 2 ^ w.length = 2 ^ (w.length - 1)))
    (h3 : ¬ (IsSingleFlipWord w ∧
      (t % 2 ^ w.length = 2 ^ (w.length - 1) + 1 ∨ t % 2 ^ w.length = 2 ^ (w.length - 1) - 1)))
    (h4 : ¬ (3 ≤ w.length ∧ IsDoublePrefixWord w ∧
      (t % 2 ^ w.length = 2 ^ (w.length - 2) ∨
        t % 2 ^ w.length = 2 ^ w.length - 2 ^ (w.length - 2)))) :
    1 / (2 : ℝ) ^ (w.length + 1) ≤ varForcingScalar w t := by
  obtain ⟨u, v, hv, hlen, hq_eq, hsf_iff, hdbl_iff⟩ := exists_append_false_rep hw
  have hu : 2 ≤ u.length := hlen ▸ hw
  rw [hq_eq, varForcingScalar_mod hu t, ← hlen]; set s := t % 2 ^ u.length
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by simpa [s, hlen] using h1)
  have hslt : s < 2 ^ u.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hnot2 : ¬ (IsSingleFlipWord u ∧ s = 2 ^ (u.length - 1)) := by
    simpa [s, hlen, hsf_iff] using h2
  have hnot3 : ¬ (IsSingleFlipWord u ∧ (s = 2 ^ (u.length - 1) + 1 ∨ s = 2 ^ (u.length - 1) - 1)) :=
    by simpa [s, hlen, hsf_iff] using h3
  have hnot4 : ¬ (3 ≤ u.length ∧ IsDoublePrefixWord u ∧
      (s = 2 ^ (u.length - 2) ∨ s = 2 ^ u.length - 2 ^ (u.length - 2))) := by
    simpa [s, hlen, hdbl_iff] using h4
  clear_value s; clear h1 h2 h3 h4 hq_eq hsf_iff hdbl_iff hlen hw w t
  rcases eq_or_lt_of_le hu with hlen2 | hlen3
  · obtain ⟨b₀, rfl⟩ : ∃ b₀ : Bool, u = [b₀, false] := by
      cases v with | nil => simp [hv] at hlen2 | cons b₀ v' =>
        cases v' with | nil => exact ⟨b₀, hv⟩ | cons _ _ => simp [hv] at hlen2
    cases b₀
    · simp only [List.length_cons, List.length_nil] at hslt ⊢
      rw [varForcingScalar_false_false]; interval_cases s <;> norm_num
    · have hsf : IsSingleFlipWord [true, false] := Or.inr rfl
      simp only [List.length_cons, List.length_nil] at hslt
      interval_cases s <;>
        [exact absurd ⟨hsf, Or.inr rfl⟩ hnot3; exact absurd ⟨hsf, rfl⟩ hnot2;
         exact absurd ⟨hsf, Or.inl rfl⟩ hnot3]
  · have hsc := two_pow_two_mul_sub_two_mul_varForcingScalar hu
      (binWordVal_even_of_append_false hv) hs0 hslt
    have hnat : prefixSuffixWeightNat u ((binWordVal u + s) / 2) +
        prefixSuffixWeightNat u ((2 ^ u.length + binWordVal u - s) / 2) ≤
        3 * 2 ^ (u.length - 3) + 2 * prefixSuffixWeightNat u (binWordVal u / 2) := by
      by_cases hx2 : wordOfNat (u.length - 1) (((2 ^ u.length + binWordVal u - s) / 2) %
          2 ^ (u.length - 1)) = u.drop 1
      · have h2M := two_pow_eq_two_mul_pred (by omega : 1 ≤ u.length)
        have hp1 := Nat.one_le_two_pow (n := u.length - 1)
        have hp2 : 2 ^ (u.length - 2) ≤ 2 ^ u.length := Nat.pow_le_pow_right (by omega) (by omega)
        have hsym := prefixSuffixWeightNat_pair_bound hlen3 hv (s := 2 ^ u.length - s)
          (by omega) (by omega) (fun ⟨hsf, h⟩ ↦ hnot2 ⟨hsf, by omega⟩)
          (fun ⟨hsf, h⟩ ↦ hnot3 ⟨hsf, by omega⟩) (fun ⟨hdbl, h⟩ ↦ hnot4 ⟨hlen3, hdbl, by omega⟩)
          (Or.inr (by rwa [show binWordVal u + (2 ^ u.length - s) =
            2 ^ u.length + binWordVal u - s by omega]))
        rwa [show binWordVal u + (2 ^ u.length - s) = 2 ^ u.length + binWordVal u - s by omega,
          show 2 ^ u.length + binWordVal u - (2 ^ u.length - s) = binWordVal u + s by omega,
          add_comm] at hsym
      · exact prefixSuffixWeightNat_pair_bound hlen3 hv hs0 hslt hnot2 hnot3
          (fun ⟨hdbl, h⟩ ↦ hnot4 ⟨hlen3, hdbl, h⟩) (Or.inl hx2)
    have hreal : (prefixSuffixWeightNat u ((binWordVal u + s) / 2) : ℝ) +
        (prefixSuffixWeightNat u ((2 ^ u.length + binWordVal u - s) / 2) : ℝ) ≤
        3 * (2 : ℝ) ^ (u.length - 3) + 2 * (prefixSuffixWeightNat u (binWordVal u / 2) : ℝ) :=
      mod_cast hnat
    have hpow1 : (2 : ℝ) ^ (u.length - 1) = 4 * (2 : ℝ) ^ (u.length - 3) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, mul_comm, ← pow_add,
        show u.length - 3 + 2 = u.length - 1 by omega]
    have hge : (2 : ℝ) ^ (u.length - 3) ≤
        (2 : ℝ) ^ (u.length - 3) * ((2 : ℝ) ^ (u.length + 1) * varForcingScalar u s) := by
      rw [← mul_assoc, ← pow_add, show (u.length - 3) + (u.length + 1) = 2 * u.length - 2 by omega]
      linarith
    rw [div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ (u.length + 1))]
    exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (2 : ℝ) ^ (u.length - 3))
/-- Full forcing-term upper and lower bound classification (`\label{lem:q_bounds}`, Lemma 6.3). -/
theorem varForcingScalar_bounds {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    varForcingScalar w t < 3 / (2 : ℝ) ^ (w.length - 1) ∧
      ((t % 2 ^ w.length = 0 ∧ varForcingScalar w t = 0) ∨
        (IsSingleFlipWord w ∧ t % 2 ^ w.length = 2 ^ (w.length - 1) ∧ varForcingScalar w t =
          (1 / (2 : ℝ) ^ (w.length - 1)) * (1 / (2 : ℝ) ^ (w.length - 2) - 1)) ∨
        (IsSingleFlipWord w ∧ (t % 2 ^ w.length = 2 ^ (w.length - 1) + 1 ∨
          t % 2 ^ w.length = 2 ^ (w.length - 1) - 1) ∧
          varForcingScalar w t = 1 / (2 : ℝ) ^ (2 * w.length - 2)) ∨
        (3 ≤ w.length ∧ IsDoublePrefixWord w ∧ (t % 2 ^ w.length = 2 ^ (w.length - 2) ∨
          t % 2 ^ w.length = 2 ^ w.length - 2 ^ (w.length - 2)) ∧
          1 / (2 : ℝ) ^ (2 * w.length - 2) ≤ varForcingScalar w t) ∨
        1 / (2 : ℝ) ^ (w.length + 1) ≤ varForcingScalar w t) := by
  refine ⟨varForcingScalar_lt hw t, ?_⟩
  by_cases h1 : t % 2 ^ w.length = 0; · exact Or.inl ⟨h1, varForcingScalar_of_mod_eq_zero hw h1⟩
  by_cases h2 : IsSingleFlipWord w ∧ t % 2 ^ w.length = 2 ^ (w.length - 1)
  · exact Or.inr (Or.inl ⟨h2.1, h2.2, varForcingScalar_of_singleFlip_half hw h2.1 h2.2⟩)
  by_cases h3 : IsSingleFlipWord w ∧
      (t % 2 ^ w.length = 2 ^ (w.length - 1) + 1 ∨ t % 2 ^ w.length = 2 ^ (w.length - 1) - 1)
  · exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2, varForcingScalar_of_singleFlip_adj hw h3.1 h3.2⟩))
  by_cases h4 : 3 ≤ w.length ∧ IsDoublePrefixWord w ∧
      (t % 2 ^ w.length = 2 ^ (w.length - 2) ∨ t % 2 ^ w.length = 2 ^ w.length - 2 ^ (w.length - 2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h4.1, h4.2.1, h4.2.2, varForcingScalar_of_doublePrefix_quarter h4.1 h4.2.1 h4.2.2⟩)))
  exact Or.inr (Or.inr (Or.inr (Or.inr (varForcingScalar_ge_of_not_exceptional hw h1 h2 h3 h4))))
/-! ### 2. Proposition A constants and block-appending variance identities -/
/-- Lower-bound constant `c_1(w) = 4^{-(|w|-1)} = 2^{-(2|w|-2)}` in Proposition A. -/
noncomputable def varLowerConst (w : List Bool) : ℝ := 1 / (4 : ℝ) ^ (w.length - 1)
theorem varLowerConst_def (w : List Bool) : varLowerConst w = 1 / (4 : ℝ) ^ (w.length - 1) := rfl
/-- Upper-bound constant `c_2(w) = 3 (|w| + 2) / 2^{|w| - 2}` in Proposition A. -/
noncomputable def varUpperConst (w : List Bool) : ℝ :=
  3 * (w.length + 2 : ℝ) / (2 : ℝ) ^ ((w.length : ℤ) - 2)
theorem varUpperConst_def (w : List Bool) :
    varUpperConst w = 3 * (w.length + 2 : ℝ) / (2 : ℝ) ^ ((w.length : ℤ) - 2) := rfl
/-- Strict positivity `0 < varLowerConst w`. -/
theorem varLowerConst_pos (w : List Bool) : 0 < varLowerConst w := by
  rw [varLowerConst_def]; positivity
private lemma varLowerConst_eq_two_pow {w : List Bool} (hw : 2 ≤ w.length) :
    varLowerConst w = 1 / (2 : ℝ) ^ (2 * w.length - 2) := by
  rw [varLowerConst_def, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
    show 2 * (w.length - 1) = 2 * w.length - 2 by omega]
private lemma varUpperConst_eq_two_pow {w : List Bool} (hw : 2 ≤ w.length) :
    varUpperConst w = 3 * (w.length + 2 : ℝ) / (2 : ℝ) ^ (w.length - 2) := by
  rw [varUpperConst_def, show (w.length : ℤ) - 2 = ((w.length - 2 : ℕ) : ℤ) by omega, zpow_natCast]
/-- Strict ordering `varLowerConst w < varUpperConst w` when `2 ≤ |w|`. -/
theorem varLowerConst_lt_varUpperConst {w : List Bool} (hw : 2 ≤ w.length) :
    varLowerConst w < varUpperConst w := by
  rw [varLowerConst_eq_two_pow hw, varUpperConst_eq_two_pow hw]
  have hpow : (2 : ℝ) ^ (w.length - 2) ≤ (2 : ℝ) ^ (2 * w.length - 2) :=
    mod_cast (Nat.pow_le_pow_right (by omega) (by omega) :
      2 ^ (w.length - 2) ≤ 2 ^ (2 * w.length - 2))
  exact (one_div_le_one_div_of_le (by positivity) hpow).trans_lt
    (div_lt_div_of_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) w.length]) (by positivity))
/-- Appending `0^k`: `v^w_{2^k t} - v^w_t = ∑_{h=1}^k q^w_{2^h t}` (`\eqref{eq:v_block0_even}`). -/
theorem blockVar_two_pow_mul {w : List Bool} (hw : 2 ≤ w.length) (k t : ℕ) :
    blockVar w (2 ^ k * t) - blockVar w t =
      ∑ h ∈ Finset.Icc 1 k, varForcingScalar w (2 ^ h * t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k),
      show 2 ^ (k + 1) * t = 2 * (2 ^ k * t) by rw [pow_succ']; ring, blockVar_two_mul hw]; linarith
/-- Appending `0^k` at `2^k t + 1` (`\eqref{eq:v_block0_odd}`, `2 ≤ |w|`). -/
theorem blockVar_two_pow_mul_add_one {w : List Bool} (hw : 2 ≤ w.length) (k t : ℕ) :
    blockVar w (2 ^ k * t + 1) -
        ((1 - 1 / (2 : ℝ) ^ k) * blockVar w t + (1 / (2 : ℝ) ^ k) * blockVar w (t + 1)) =
      ∑ h ∈ Finset.Icc 1 k,
        ((1 - 1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * t) +
          (1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * t + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : blockVar w (2 ^ (k + 1) * t + 1) =
        (1 / 2 : ℝ) * (blockVar w (2 ^ k * t) + blockVar w (2 ^ k * t + 1)) +
          varForcingScalar w (2 ^ (k + 1) * t + 1) := by
      rw [show 2 ^ (k + 1) * t = 2 * (2 ^ k * t) by rw [pow_succ']; ring]
      exact blockVar_two_mul_add_one hw (2 ^ k * t)
    have hsum : (∑ h ∈ Finset.Icc 1 k,
        ((1 - 1 / (2 : ℝ) ^ (k + 1 - h)) * varForcingScalar w (2 ^ h * t) +
          (1 / (2 : ℝ) ^ (k + 1 - h)) * varForcingScalar w (2 ^ h * t + 1))) =
        (1 / 2 : ℝ) * (∑ h ∈ Finset.Icc 1 k, varForcingScalar w (2 ^ h * t)) +
          (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 k,
            ((1 - 1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * t) +
              (1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * t + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [show k + 1 - h = (k - h) + 1 by have := (Finset.mem_Icc.mp hh).2; omega, pow_succ]; ring
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.sub_self, pow_zero, hsum, ← ih,
      ← blockVar_two_pow_mul hw k t, hstep, pow_succ]; ring
/-- Appending `1^k` at `2^k t + 2^k - 1` (`\eqref{eq:v_block1_odd}`, `2 ≤ |w|`). -/
theorem blockVar_two_pow_mul_add_pred {w : List Bool} (hw : 2 ≤ w.length) (k t : ℕ) :
    blockVar w (2 ^ k * t + (2 ^ k - 1)) -
        ((1 / (2 : ℝ) ^ k) * blockVar w t + (1 - 1 / (2 : ℝ) ^ k) * blockVar w (t + 1)) =
      ∑ h ∈ Finset.Icc 1 k,
        ((1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * t + (2 ^ h - 1)) +
          (1 - 1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * (t + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := Nat.one_le_two_pow (n := k)
    have hstep : blockVar w (2 ^ (k + 1) * t + (2 ^ (k + 1) - 1)) =
        (1 / 2 : ℝ) * (blockVar w (2 ^ k * t + (2 ^ k - 1)) + blockVar w (2 ^ k * (t + 1))) +
          varForcingScalar w (2 ^ (k + 1) * t + (2 ^ (k + 1) - 1)) := by
      rw [show 2 ^ (k + 1) * t + (2 ^ (k + 1) - 1) = 2 * (2 ^ k * t + (2 ^ k - 1)) + 1 by
        rw [pow_succ', mul_assoc]; omega, blockVar_two_mul_add_one hw,
        show 2 ^ k * t + (2 ^ k - 1) + 1 = 2 ^ k * (t + 1) by rw [Nat.mul_succ]; omega]
    have hsum : (∑ h ∈ Finset.Icc 1 k,
        ((1 / (2 : ℝ) ^ (k + 1 - h)) * varForcingScalar w (2 ^ h * t + (2 ^ h - 1)) +
          (1 - 1 / (2 : ℝ) ^ (k + 1 - h)) * varForcingScalar w (2 ^ h * (t + 1)))) =
        (1 / 2 : ℝ) * (∑ h ∈ Finset.Icc 1 k, varForcingScalar w (2 ^ h * (t + 1))) +
          (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc 1 k,
            ((1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * t + (2 ^ h - 1)) +
              (1 - 1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * (t + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [show k + 1 - h = (k - h) + 1 by have := (Finset.mem_Icc.mp hh).2; omega, pow_succ]; ring
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.sub_self, pow_zero, hsum,
      ← blockVar_two_pow_mul hw k (t + 1), ← ih, hstep, pow_succ]; ring
/-- Appending `1^k` at `2^k (t + 1)` (`\eqref{eq:v_block1_even}`, `2 ≤ |w|`). -/
theorem blockVar_two_pow_mul_succ {w : List Bool} (hw : 2 ≤ w.length) (k t : ℕ) :
    blockVar w (2 ^ k * (t + 1)) - blockVar w (t + 1) =
      ∑ h ∈ Finset.Icc 1 k, varForcingScalar w (2 ^ h * (t + 1)) :=
  blockVar_two_pow_mul hw k (t + 1)
/-! ### 3. Binary run-stripping, `N^{01}(t)`, and two-sided Proposition A proof -/
private lemma exists_two_pow_mul_odd {n : ℕ} (hn : 1 ≤ n) :
    ∃ k v : ℕ, n = 2 ^ k * v ∧ v % 2 = 1 ∧ 1 ≤ v := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · obtain ⟨k, v, hk, hv, hv1⟩ := ih (n / 2) (by omega) (by omega)
      exact ⟨k + 1, v, by rw [pow_succ', mul_assoc]; omega, hv, hv1⟩
    · exact ⟨0, n, by simp, h1, hn⟩
private lemma even_or_odd_run_decomp {n : ℕ} (hn : 1 ≤ n) :
    (n % 2 = 0 ∧ ∃ k u : ℕ, 1 ≤ k ∧ u % 2 = 1 ∧ 1 ≤ u ∧ u < n ∧ n = 2 ^ k * u) ∨
      (n % 2 = 1 ∧ ∃ k u : ℕ, 1 ≤ k ∧ u % 2 = 0 ∧ u < n ∧
        n = 2 ^ k * u + (2 ^ k - 1) ∧ n + 1 = 2 ^ k * (u + 1)) := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · obtain ⟨_ | k, u, hnu, hu_odd, hu1⟩ := exists_two_pow_mul_odd hn; · simp at hnu; omega
    have hpow : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := k); omega
    exact Or.inl ⟨h0, k + 1, u, by omega, hu_odd, hu1, by rw [hnu]; nlinarith, hnu⟩
  · obtain ⟨_ | k, v, hnv, hv_odd, hv1⟩ := exists_two_pow_mul_odd (by omega : 1 ≤ n + 1)
    · simp at hnv; omega
    have hpow : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := k); omega
    set u := v - 1; rw [show v = u + 1 by omega] at hnv
    have hnv' : n + 1 = 2 ^ (k + 1) * u + 2 ^ (k + 1) := by rwa [Nat.mul_succ] at hnv
    have h2u : 2 * u ≤ 2 ^ (k + 1) * u := Nat.mul_le_mul_right u hpow
    exact Or.inr ⟨h1, k + 1, u, by omega, by omega, by omega, by omega, hnv⟩
private lemma blockCount_zero_one_two_pow_mul (k u : ℕ) :
    blockCount [false, true] (2 ^ k * u) = blockCount [false, true] u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, blockCount_zero_one_two_mul, ih]
private lemma blockCount_zero_one_four_mul_add_three (s : ℕ) :
    blockCount [false, true] (4 * s + 3) = blockCount [false, true] (2 * s + 1) := by
  rw [blockCount_recurrence (by decide) (fun h ↦ by nomatch h.1),
    show (4 * s + 3) / 2 = 2 * s + 1 by omega,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by change (4 * s + 3) % 4 ≠ 1; omega)), add_zero]
private lemma blockCount_zero_one_two_pow_mul_add_pred {k u : ℕ} (hk : 1 ≤ k) (hu : u % 2 = 0) :
    blockCount [false, true] (2 ^ k * u + (2 ^ k - 1)) = blockCount [false, true] u + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · rw [pow_one, show 2 * u + (2 - 1) = 4 * (u / 2) + 1 by omega,
        blockCount_zero_one_four_mul_add_one, ← blockCount_zero_one_two_mul,
        show 2 * (u / 2) = u by omega]
    · set s := 2 ^ k * u + (2 ^ k - 1)
      have hs_odd : s % 2 = 1 := by
        have := Nat.one_le_two_pow (n := k - 1)
        dsimp [s]; rw [two_pow_eq_two_mul_pred hk_pos, mul_assoc]; omega
      have hidx : 2 ^ (k + 1) * u + (2 ^ (k + 1) - 1) = 4 * (s / 2) + 3 := by
        have := Nat.one_le_two_pow (n := k); dsimp [s]; rw [pow_succ', mul_assoc]; omega
      rw [hidx, blockCount_zero_one_four_mul_add_three,
        show 2 * (s / 2) + 1 = s by omega, ih hk_pos]
/-- Every positive integer `t ≥ 1` has at least one `01` occurrence in `0 (t)_2`. -/
theorem blockCount_zero_one_pos {t : ℕ} (ht : 1 ≤ t) : 1 ≤ blockCount [false, true] t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases even_or_odd_run_decomp ht with ⟨_, k, u, _, _, hu1, hlt, rfl⟩ |
        ⟨_, k, u, hk, hu_even, _, rfl, _⟩
    · rw [blockCount_zero_one_two_pow_mul]; exact ih u hlt hu1
    · rw [blockCount_zero_one_two_pow_mul_add_pred hk hu_even]; omega
private lemma sum_inv_two_pow_icc_le (ℓ k : ℕ) :
    (∑ h ∈ Finset.Icc ℓ k, (1 : ℝ) / (2 : ℝ) ^ (k - h)) ≤ 2 := by
  induction k with
  | zero =>
    rcases eq_or_ne ℓ 0 with rfl | h0 <;> [simp; (rw [Finset.Icc_eq_empty (by omega)]; simp)]
  | succ k ih =>
    by_cases hle : ℓ ≤ k + 1
    · rw [Finset.sum_Icc_succ_top hle, Nat.sub_self, pow_zero, div_one]
      have hhalf : (∑ h ∈ Finset.Icc ℓ k, (1 : ℝ) / (2 : ℝ) ^ (k + 1 - h)) =
          (1 / 2 : ℝ) * ∑ h ∈ Finset.Icc ℓ k, (1 : ℝ) / (2 : ℝ) ^ (k - h) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h hh ↦ ?_
        rw [show k + 1 - h = (k - h) + 1 by have := (Finset.mem_Icc.mp hh).2; omega, pow_succ]; ring
      linarith
    · rw [Finset.Icc_eq_empty hle]; simp
private lemma weighted_sum_icc_upper {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (wt a b : ℕ → ℝ)
    (hwt : ∀ h, 0 ≤ wt h ∧ wt h ≤ 1 / (2 : ℝ) ^ (k - h))
    (ha : ∀ h, a h ≤ 3 / (2 : ℝ) ^ (ℓ - 1)) (ha0 : ∀ h, ℓ ≤ h → a h = 0)
    (hb : ∀ h, b h ≤ 3 / (2 : ℝ) ^ (ℓ - 1)) :
    (∑ h ∈ Finset.Icc 1 k, ((1 - wt h) * a h + wt h * b h)) ≤
      3 * (ℓ + 1 : ℝ) / (2 : ℝ) ^ (ℓ - 1) := by
  set M₀ := 3 / (2 : ℝ) ^ (ℓ - 1); have hM₀ : 0 ≤ M₀ := by positivity
  have hterm : ∀ h ∈ Finset.Icc 1 k, (1 - wt h) * a h + wt h * b h ≤
      (if h ≤ ℓ - 1 then M₀ else 0) +
        (if ℓ ≤ h then M₀ * (1 / (2 : ℝ) ^ (k - h)) else 0) := fun h _ ↦ by
    have hw_le : (1 : ℝ) / (2 : ℝ) ^ (k - h) ≤ 1 :=
      div_le_one_of_le₀ (mod_cast Nat.one_le_two_pow) (by positivity)
    split_ifs <;> first | omega | ((try rw [ha0 h (by omega)]); nlinarith [hwt h, ha h, hb h])
  have h1 : (∑ h ∈ Finset.Icc 1 k, if h ≤ ℓ - 1 then M₀ else 0) ≤ (ℓ - 1 : ℝ) * M₀ := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 (ℓ - 1))
      (fun h hh ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢; omega)
      fun _ _ _ ↦ hM₀).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, show ℓ - 1 + 1 - 1 = ℓ - 1 by omega, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have h2 : (∑ h ∈ Finset.Icc 1 k, if ℓ ≤ h then M₀ * (1 / (2 : ℝ) ^ (k - h)) else 0) ≤
      2 * M₀ := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc ℓ k)
      (fun h hh ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢; omega)
      fun _ _ _ ↦ by positivity).trans ?_
    rw [← Finset.mul_sum]; nlinarith [sum_inv_two_pow_icc_le ℓ k]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, show 3 * (ℓ + 1 : ℝ) / (2 : ℝ) ^ (ℓ - 1) = (ℓ + 1 : ℝ) * M₀ by
    dsimp [M₀]; ring]; linarith
private lemma max_blockVar_step_le {w : List Bool} (hw : 2 ≤ w.length) (k u : ℕ) :
    max (blockVar w (2 ^ k * u)) (blockVar w (2 ^ k * u + 1)) ≤
        max (blockVar w u) (blockVar w (u + 1)) +
          3 * (w.length + 1 : ℝ) / (2 : ℝ) ^ (w.length - 1) ∧
      (1 ≤ k → max (blockVar w (2 ^ k * u + (2 ^ k - 1))) (blockVar w (2 ^ k * (u + 1))) ≤
        max (blockVar w u) (blockVar w (u + 1)) +
          3 * (w.length + 1 : ℝ) / (2 : ℝ) ^ (w.length - 1)) := by
  have ha0 : ∀ v h, w.length ≤ h → varForcingScalar w (2 ^ h * v) = 0 := fun v h hh ↦
    varForcingScalar_of_mod_eq_zero hw (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left
      (Nat.pow_dvd_pow 2 hh) v))
  have hbd := fun s ↦ (varForcingScalar_lt hw s).le
  have hs0 : ∀ v, (∑ h ∈ Finset.Icc 1 k, varForcingScalar w (2 ^ h * v)) ≤
      3 * (w.length + 1 : ℝ) / (2 : ℝ) ^ (w.length - 1) := fun v ↦ by
    simpa using weighted_sum_icc_upper (k := k) hw (fun _ ↦ 0)
      (fun h ↦ varForcingScalar w (2 ^ h * v)) (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, by positivity⟩)
      (fun _ ↦ hbd _) (ha0 v) (fun _ ↦ by positivity)
  have hwt1 : ∀ h, 0 ≤ 1 / (2 : ℝ) ^ (k - h) ∧ 1 / (2 : ℝ) ^ (k - h) ≤ 1 / (2 : ℝ) ^ (k - h) :=
    fun _ ↦ ⟨by positivity, le_rfl⟩
  have hs2 := weighted_sum_icc_upper (k := k) hw (fun h ↦ 1 / (2 : ℝ) ^ (k - h))
    (fun h ↦ varForcingScalar w (2 ^ h * u)) (fun h ↦ varForcingScalar w (2 ^ h * u + 1))
    hwt1 (fun _ ↦ hbd _) (ha0 u) (fun _ ↦ hbd _)
  have hs3 : (∑ h ∈ Finset.Icc 1 k,
      ((1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * u + (2 ^ h - 1)) +
        (1 - 1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * (u + 1)))) ≤
      3 * (w.length + 1 : ℝ) / (2 : ℝ) ^ (w.length - 1) :=
    (Finset.sum_congr rfl fun h _ ↦ by ring).trans_le <|
      weighted_sum_icc_upper (k := k) hw (fun h ↦ 1 / (2 : ℝ) ^ (k - h))
        (fun h ↦ varForcingScalar w (2 ^ h * (u + 1)))
        (fun h ↦ varForcingScalar w (2 ^ h * u + (2 ^ h - 1))) hwt1
        (fun _ ↦ hbd _) (ha0 (u + 1)) (fun _ ↦ hbd _)
  have hw_le : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 :=
    div_le_one_of_le₀ (mod_cast Nat.one_le_two_pow) (by positivity)
  have hw_nn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by positivity
  have hml := le_max_left (blockVar w u) (blockVar w (u + 1))
  have hmr := le_max_right (blockVar w u) (blockVar w (u + 1))
  refine ⟨max_le ?_ ?_, fun _ ↦ max_le ?_ ?_⟩
  · linarith [hs0 u, blockVar_two_pow_mul hw k u]
  · nlinarith [blockVar_two_pow_mul_add_one hw k u]
  · nlinarith [blockVar_two_pow_mul_add_pred hw k u]
  · linarith [hs0 (u + 1), blockVar_two_pow_mul_succ hw k u]
/-- Upper bound of Proposition A (`\label{prop:variance_ineq}`, `2 ≤ |w|`):
`v^w_t ≤ (3 (|w| + 2) / 2^{|w| - 2}) N^{01}(t)`. -/
theorem blockVar_upper_bound {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    blockVar w t ≤ varUpperConst w * (blockCount [false, true] t : ℝ) := by
  rcases eq_or_ne t 0 with rfl | ht0; · simp [blockVar_zero]
  set C := 3 * (w.length + 1 : ℝ) / (2 : ℝ) ^ (w.length - 1); set B₀ := 6 / (2 : ℝ) ^ (w.length - 1)
  have hC : 0 ≤ C := by positivity
  have hB₀ : 0 ≤ B₀ := by positivity
  have hR0 : max (blockVar w 0) (blockVar w 1) ≤ B₀ := by
    rw [blockVar_zero, max_eq_right (blockVar_nonneg w 1), blockVar_one hw,
      show B₀ = 2 * (3 / (2 : ℝ) ^ (w.length - 1)) by dsimp [B₀]; ring]
    linarith [varForcingScalar_lt hw 1]
  have hrec : ∀ n : ℕ, 1 ≤ n → max (blockVar w n) (blockVar w (n + 1)) ≤
      B₀ + 2 * C * ((blockCount [false, true] n : ℝ) - 1) + if n % 2 = 1 then C else 2 * C := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; rcases even_or_odd_run_decomp hn with ⟨h0, k, u, _, hu_odd, hu1, hlt, rfl⟩ |
          ⟨h1, k, u, hk, hu_even, hlt, hn_eq, hn1_eq⟩
      · have hihu := ih u hlt hu1; simp only [hu_odd, ↓reduceIte] at hihu
        have hnot1 : ¬ (2 ^ k * u) % 2 = 1 := by omega
        simp only [hnot1, ↓reduceIte, blockCount_zero_one_two_pow_mul]
        linarith [(max_blockVar_step_le hw k u).1]
      · have hstep := (max_blockVar_step_le hw k u).2 hk; simp only [h1, ↓reduceIte]
        rw [hn1_eq, hn_eq, blockCount_zero_one_two_pow_mul_add_pred hk hu_even,
          Nat.cast_add, Nat.cast_one]
        rcases eq_or_ne u 0 with rfl | hu0
        · simp only [blockCount_zero_of_two_le (by decide : 2 ≤ [false, true].length),
            Nat.cast_zero]; linarith
        · have hihu := ih u hlt (Nat.pos_of_ne_zero hu0)
          have hnot1 : ¬ u % 2 = 1 := by omega
          simp only [hnot1, ↓reduceIte] at hihu; linarith
  have hn_pos : (1 : ℝ) ≤ (blockCount [false, true] t : ℝ) :=
    mod_cast blockCount_zero_one_pos (Nat.pos_of_ne_zero ht0)
  have hmax := hrec t (Nat.pos_of_ne_zero ht0)
  have htop : max (blockVar w t) (blockVar w (t + 1)) ≤
      (B₀ + 2 * C) * (blockCount [false, true] t : ℝ) := by split_ifs at hmax <;> nlinarith
  have hconst : B₀ + 2 * C = varUpperConst w := by
    rw [varUpperConst_eq_two_pow hw]; dsimp [B₀, C]
    rw [show (2 : ℝ) ^ (w.length - 1) = 2 * (2 : ℝ) ^ (w.length - 2) by
      rw [mul_comm, ← pow_succ, show w.length - 2 + 1 = w.length - 1 by omega]]; field_simp; ring
  exact (le_max_left _ _).trans (hconst ▸ htop)
private lemma varForcingScalar_len_two_of_ne {w : List Bool} (hlen2 : w.length = 2)
    (hne01 : w ≠ [false, true]) (hne10 : w ≠ [true, false]) (t : ℕ) :
    varForcingScalar w t = varForcingScalar [false, false] t := by
  obtain ⟨b₀, b₁, rfl⟩ : ∃ b₀ b₁ : Bool, w = [b₀, b₁] := by
    cases w with | nil => simp at hlen2 | cons b₀ w' => cases w' with
      | nil => simp at hlen2 | cons b₁ w'' => cases w'' with
        | nil => exact ⟨b₀, b₁, rfl⟩ | cons _ _ => simp at hlen2
  cases b₀ <;> cases b₁ <;>
    [rfl; exact absurd rfl hne01; exact absurd rfl hne10;
     exact varForcingScalar_bitCompl (w := [false, false]) (by decide) t]
private lemma not_isSingleFlipWord_of_len_two {w : List Bool} (hlen2 : w.length = 2)
    (hne01 : w ≠ [false, true]) (hne10 : w ≠ [true, false]) : ¬ IsSingleFlipWord w := by
  rw [isSingleFlipWord_def, hlen2]; rintro (h | h) <;> [exact hne01 h; exact hne10 h]
private lemma varForcingScalar_ge_of_odd {w : List Bool} (hw : 2 ≤ w.length)
    (hne01 : w ≠ [false, true]) (hne10 : w ≠ [true, false]) {s : ℕ} (hs : s % 2 = 1) :
    varLowerConst w ≤ varForcingScalar w s := by
  rw [varLowerConst_eq_two_pow hw]
  rcases eq_or_lt_of_le hw with hlen2 | hlen3
  · rw [varForcingScalar_len_two_of_ne hlen2.symm hne01 hne10, ← hlen2,
      varForcingScalar_false_false]
    rcases (by omega : s % 4 = 1 ∨ s % 4 = 3) with h | h <;> (rw [h]; norm_num)
  · have hpar : (s % 2 ^ w.length) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ ⟨2 ^ (w.length - 1), two_pow_eq_two_mul_pred (by omega)⟩, hs]
    have hp1 : 2 ^ (w.length - 1) % 2 = 0 := by rw [two_pow_eq_two_mul_pred (by omega)]; omega
    have hp2 : 2 ^ (w.length - 2) % 2 = 0 := by rw [two_pow_eq_two_mul_pred (by omega)]; omega
    have hp0 : 2 ^ w.length % 2 = 0 := by rw [two_pow_eq_two_mul_pred (by omega)]; omega
    have hp_le : 2 ^ (w.length - 2) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) (by omega)
    rcases (varForcingScalar_bounds hw s).2 with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ |
        ⟨_, _, h, hge⟩ | hge
    · omega
    · omega
    · linarith
    · rcases h with h | h <;> omega
    · exact (one_div_le_one_div_of_le (by positivity)
        (mod_cast (Nat.pow_le_pow_right (by omega) (by omega) :
          2 ^ (w.length + 1) ≤ 2 ^ (2 * w.length - 2)))).trans hge
private lemma varForcingScalar_ge_two_pow_mul_odd {w : List Bool} (hw : 2 ≤ w.length)
    (hne01 : w ≠ [false, true]) (hne10 : w ≠ [true, false]) {h v : ℕ}
    (hh1 : 1 ≤ h) (hh_ub : h ≤ w.length - 1) (hv : v % 2 = 1)
    (hnot_sf : ¬ (IsSingleFlipWord w ∧ h = w.length - 1)) :
    varLowerConst w ≤ varForcingScalar w (2 ^ h * v) := by
  rcases eq_or_lt_of_le hw with hlen2 | hlen3
  · obtain rfl : h = 1 := by omega
    rw [varLowerConst_def, ← hlen2, pow_one,
      varForcingScalar_len_two_of_ne hlen2.symm hne01 hne10, varForcingScalar_false_false,
      show 2 ^ 1 * v % 4 = 2 by omega]; norm_num
  · rw [varLowerConst_eq_two_pow hw]
    have hd_even : 2 ∣ 2 ^ (w.length - h) :=
      ⟨2 ^ (w.length - h - 1), two_pow_eq_two_mul_pred (by omega)⟩
    have hrem_odd : (v % 2 ^ (w.length - h)) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ hd_even, hv]
    have hmod_eq : (2 ^ h * v) % 2 ^ w.length = 2 ^ h * (v % 2 ^ (w.length - h)) := by
      rw [show 2 ^ w.length = 2 ^ h * 2 ^ (w.length - h) by
        rw [← pow_add, show h + (w.length - h) = w.length by omega], Nat.mul_mod_mul_left]
    have hne0 : (2 ^ h * v) % 2 ^ w.length ≠ 0 := by
      rw [hmod_eq]; intro h0; rcases mul_eq_zero.mp h0 with h1 | h2
      · linarith [Nat.two_pow_pos h]
      · rw [h2] at hrem_odd; simp at hrem_odd
    have hmod_even : ((2 ^ h * v) % 2 ^ w.length) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ ⟨2 ^ (w.length - 1), two_pow_eq_two_mul_pred (by omega)⟩,
        two_pow_eq_two_mul_pred hh1, mul_assoc]; omega
    have hp1_even : 2 ^ (w.length - 1) % 2 = 0 := by rw [two_pow_eq_two_mul_pred (by omega)]; omega
    have hp1_ge : 2 ≤ 2 ^ (w.length - 1) := by
      rw [two_pow_eq_two_mul_pred (by omega)]
      have := Nat.one_le_two_pow (n := w.length - 1 - 1); omega
    rcases (varForcingScalar_bounds hw (2 ^ h * v)).2 with ⟨h0, _⟩ | ⟨hsf, hhalf, _⟩ |
        ⟨_, hadj, _⟩ | ⟨_, _, _, hge⟩ | hge
    · exact absurd h0 hne0
    · exfalso; apply hnot_sf; refine ⟨hsf, ?_⟩
      rcases eq_or_lt_of_le hh_ub with heq | hlt; · exact heq
      rw [hmod_eq] at hhalf
      obtain ⟨q, hq⟩ := (Nat.pow_dvd_pow 2 (by omega) : 2 ^ (h + 1) ∣ 2 ^ (w.length - 1))
      rw [hq, pow_succ, mul_assoc] at hhalf
      have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h) hhalf; omega
    · rcases hadj with hadj | hadj <;> omega
    · exact hge
    · exact (one_div_le_one_div_of_le (by positivity)
        (mod_cast (Nat.pow_le_pow_right (by omega) (by omega) :
          2 ^ (w.length + 1) ≤ 2 ^ (2 * w.length - 2)))).trans hge
private lemma sigma_lower_bound {w : List Bool} (hw : 2 ≤ w.length) (hne01 : w ≠ [false, true])
    (hne10 : w ≠ [true, false]) {k v : ℕ} (hk : 1 ≤ k) (hv : v % 2 = 1) (wt b : ℕ → ℝ)
    (hwt : ∀ h, 0 ≤ wt h ∧ wt h ≤ 1)
    (hwt_pair : w.length - 1 ≤ k → wt (w.length - 2) = wt (w.length - 1) / 2)
    (hb : ∀ h ∈ Finset.Icc 1 k, varLowerConst w ≤ b h) :
    varLowerConst w ≤ ∑ h ∈ Finset.Icc 1 k,
      ((1 - wt h) * varForcingScalar w (2 ^ h * v) + wt h * b h) := by
  set B := varLowerConst w; have hB_pos : 0 < B := varLowerConst_pos w
  have ha0 : ∀ h, w.length ≤ h → varForcingScalar w (2 ^ h * v) = 0 := fun h hh ↦
    varForcingScalar_of_mod_eq_zero hw (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left
      (Nat.pow_dvd_pow 2 hh) v))
  by_cases hpair : IsSingleFlipWord w ∧ w.length - 1 ≤ k
  · obtain ⟨hsf, hk_ge⟩ := hpair
    have hlen3 : 3 ≤ w.length := (eq_or_lt_of_le hw).elim
      (fun h2 ↦ absurd hsf (not_isSingleFlipWord_of_len_two h2.symm hne01 hne10)) id
    set h₁ := w.length - 2; set h₂ := w.length - 1; set A := 1 / (2 : ℝ) ^ (w.length - 1)
    have hB_eq : B = 1 / (2 : ℝ) ^ (2 * w.length - 2) := varLowerConst_eq_two_pow hw
    have hA_ge : 4 * B ≤ A := by
      rw [hB_eq, show (2 : ℝ) ^ (2 * w.length - 2) =
        (2 : ℝ) ^ (w.length - 1) * (2 : ℝ) ^ (w.length - 1) by
          rw [← pow_add, show w.length - 1 + (w.length - 1) = 2 * w.length - 2 by omega],
        ← one_div_mul_one_div]
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (w.length - 1) :=
        mod_cast (Nat.pow_le_pow_right (by omega) (by omega) : 2 ^ 2 ≤ 2 ^ (w.length - 1))
      have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h4
      dsimp [A]; nlinarith [show (0 : ℝ) < A by positivity]
    have ha_h₁ : varForcingScalar w (2 ^ h₁ * v) = A - B := by
      rw [hB_eq]; exact varForcingScalar_two_pow_sub_two_mul_odd hlen3 hsf hv
    have ha_h₂ : varForcingScalar w (2 ^ h₂ * v) = 2 * B - A := by
      have hmod_half : (2 ^ h₂ * v) % 2 ^ w.length = 2 ^ h₂ := by
        rw [show 2 ^ w.length = 2 ^ h₂ * 2 by rw [← pow_succ, show h₂ + 1 = w.length by omega],
          Nat.mul_mod_mul_left, hv, mul_one]
      rw [varForcingScalar_of_singleFlip_half hw hsf hmod_half, hB_eq]; dsimp [A]
      rw [show (2 : ℝ) ^ (2 * w.length - 2) =
        (2 : ℝ) ^ (w.length - 1) * ((2 : ℝ) ^ (w.length - 2) * 2) by
          rw [← pow_succ, ← pow_add,
            show w.length - 1 + (w.length - 2 + 1) = 2 * w.length - 2 by omega]]; field_simp
    have hh₁_mem : h₁ ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hh₂_mem : h₂ ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, hk_ge⟩
    have hsub : ({h₁, h₂} : Finset ℕ) ⊆ Finset.Icc 1 k := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hh₁_mem
      · exact Finset.mem_singleton.mp hx' ▸ hh₂_mem
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair (by omega : h₁ ≠ h₂)]
    have hsdiff_nn : 0 ≤ ∑ x ∈ Finset.Icc 1 k \ {h₁, h₂},
        ((1 - wt x) * varForcingScalar w (2 ^ x * v) + wt x * b x) :=
      Finset.sum_nonneg fun x hx ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
          not_or] at hx
        have ha_nn : 0 ≤ varForcingScalar w (2 ^ x * v) := by
          rcases lt_or_ge x w.length with hx_lt | hx_ge
          · exact hB_pos.le.trans (varForcingScalar_ge_two_pow_mul_odd hw hne01 hne10 hx.1.1
              (by omega) hv (fun ⟨_, heq⟩ ↦ hx.2.2 heq))
          · rw [ha0 x hx_ge]
        nlinarith [hwt x, hb x (Finset.mem_Icc.mpr hx.1)]
    rw [ha_h₁, ha_h₂, show wt h₁ = wt h₂ / 2 from hwt_pair hk_ge]
    nlinarith [hwt h₂, hb h₁ hh₁_mem, hb h₂ hh₂_mem]
  · have h1_mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
    rw [← Finset.add_sum_erase _ _ h1_mem, pow_one]
    have ha1 : B ≤ varForcingScalar w (2 * v) := by
      simpa using varForcingScalar_ge_two_pow_mul_odd hw hne01 hne10 (h := 1) le_rfl (by omega) hv
        (fun ⟨hs, heq⟩ ↦ not_isSingleFlipWord_of_len_two (by omega) hne01 hne10 hs)
    have hrest : 0 ≤ ∑ h ∈ (Finset.Icc 1 k).erase 1,
        ((1 - wt h) * varForcingScalar w (2 ^ h * v) + wt h * b h) :=
      Finset.sum_nonneg fun h hh ↦ by
        have hm := Finset.mem_of_mem_erase hh
        have ha_nn : 0 ≤ varForcingScalar w (2 ^ h * v) := by
          rcases lt_or_ge h w.length with hlt | hge
          · exact hB_pos.le.trans (varForcingScalar_ge_two_pow_mul_odd hw hne01 hne10
              (Finset.mem_Icc.mp hm).1 (by omega) hv
              (fun ⟨hs, heq⟩ ↦ hpair ⟨hs, heq ▸ (Finset.mem_Icc.mp hm).2⟩))
          · rw [ha0 h hge]
        nlinarith [hwt h, hb h hm]
    nlinarith [hwt 1, hb 1 h1_mem]
private lemma blockVar_lower_bound_true_false (t : ℕ) :
    (1 / 4 : ℝ) * (blockCount [false, true] t : ℝ) ≤ blockVar [true, false] t := by
  have hw : 2 ≤ ([true, false] : List Bool).length := by decide
  have hv_even : ∀ s : ℕ, blockVar [true, false] (2 * s) = blockVar [true, false] s := fun s ↦ by
    rw [blockVar_two_mul hw s, varForcingScalar_true_false, show 2 * s % 2 = 0 by omega]; norm_num
  have hv_odd : ∀ s : ℕ, blockVar [true, false] (2 * s + 1) =
      (1 / 2 : ℝ) * (blockVar [true, false] s + blockVar [true, false] (s + 1)) + 1 / 4 :=
    fun s ↦ by rw [blockVar_two_mul_add_one hw s, varForcingScalar_true_false,
      show (2 * s + 1) % 2 = 1 by omega]; norm_num
  have hdiff : ∀ s : ℕ, |blockVar [true, false] (s + 1) - blockVar [true, false] s| ≤ 1 / 2 := by
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [zero_add, blockVar_one hw, blockVar_zero, varForcingScalar_true_false]; norm_num
      · rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
        · have hm := abs_le.mp (ih m (by omega))
          rw [hv_odd m, hv_even m, abs_le]; constructor <;> linarith
        · have hm := abs_le.mp (ih m (by omega))
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hv_even (m + 1), hv_odd m, abs_le]
          constructor <;> linarith
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0; · simp [blockVar_zero]
    rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
    · rw [hv_even s, blockCount_zero_one_two_mul]; exact ih s (by omega)
    · rcases Nat.even_or_odd' s with ⟨m, rfl | rfl⟩
      · rw [hv_odd (2 * m), hv_even m, show 2 * (2 * m) + 1 = 4 * m + 1 by ring,
          blockCount_zero_one_four_mul_add_one, Nat.cast_add, Nat.cast_one]
        linarith [ih m (by omega), (abs_le.mp (hdiff m)).1, hv_odd m]
      · rw [hv_odd (2 * m + 1), show 2 * (2 * m + 1) + 1 = 4 * m + 3 by ring,
          blockCount_zero_one_four_mul_add_three]
        linarith [ih (2 * m + 1) (by omega), (abs_le.mp (hdiff (2 * m + 1))).1]
/-- Lower bound of Proposition A (`\label{prop:variance_ineq}`, `2 ≤ |w|`):
`4^{-(|w|-1)} N^{01}(t) ≤ v^w_t`. -/
theorem blockVar_lower_bound {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    varLowerConst w * (blockCount [false, true] t : ℝ) ≤ blockVar w t := by
  by_cases h01 : w = [false, true]
  · subst h01; have hc : List.bitCompl [true, false] = [false, true] := rfl
    rw [varLowerConst_def, ← hc, blockVar_bitCompl (by decide), hc]
    simpa using blockVar_lower_bound_true_false t
  by_cases h10 : w = [true, false]
  · subst h10; rw [varLowerConst_def]; simpa using blockVar_lower_bound_true_false t
  rcases eq_or_ne t 0 with rfl | ht0; · simp [blockVar_zero]
  suffices hrec : ∀ n : ℕ, 1 ≤ n →
      varLowerConst w * (blockCount [false, true] n : ℝ) ≤ min (blockVar w n) (blockVar w (n + 1))
    from (hrec t (Nat.pos_of_ne_zero ht0)).trans (min_le_left _ _)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; have hB_pos := varLowerConst_pos w
    have hwt_fn : ∀ k h, 0 ≤ 1 / (2 : ℝ) ^ (k - h) ∧ 1 / (2 : ℝ) ^ (k - h) ≤ 1 := fun k h ↦
      ⟨by positivity, div_le_one_of_le₀ (mod_cast Nat.one_le_two_pow) (by positivity)⟩
    have hwt_pr : ∀ k, w.length - 1 ≤ k →
        1 / (2 : ℝ) ^ (k - (w.length - 2)) = (1 / (2 : ℝ) ^ (k - (w.length - 1))) / 2 :=
      fun k _ ↦ by rw [show k - (w.length - 2) = (k - (w.length - 1)) + 1 by omega, pow_succ]; ring
    have hs_zero : ∀ k v, 1 ≤ k → v % 2 = 1 →
        varLowerConst w ≤ ∑ h ∈ Finset.Icc 1 k, varForcingScalar w (2 ^ h * v) := fun k v hk hv ↦ by
      simpa using sigma_lower_bound hw h01 h10 hk hv (fun _ ↦ 0) (fun _ ↦ varLowerConst w)
        (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (fun _ ↦ by norm_num) (fun _ _ ↦ le_rfl)
    rcases even_or_odd_run_decomp hn with ⟨_, k, u, hk, hu_odd, hu1, hlt, rfl⟩ |
        ⟨_, k, u, hk, hu_even, hlt, hn_eq, hn1_eq⟩
    · have hihu := ih u hlt hu1
      have hs2 := sigma_lower_bound hw h01 h10 hk hu_odd (fun h ↦ 1 / (2 : ℝ) ^ (k - h))
        (fun h ↦ varForcingScalar w (2 ^ h * u + 1)) (hwt_fn k) (hwt_pr k)
        (fun h hh ↦ varForcingScalar_ge_of_odd hw h01 h10 (s := 2 ^ h * u + 1) (by
          rw [two_pow_eq_two_mul_pred (Finset.mem_Icc.mp hh).1, mul_assoc]; omega))
      obtain ⟨hw_nn, hw_le⟩ := hwt_fn k 0; rw [Nat.sub_zero] at hw_nn hw_le
      have hml := min_le_left (blockVar w u) (blockVar w (u + 1))
      have hmr := min_le_right (blockVar w u) (blockVar w (u + 1))
      rw [blockCount_zero_one_two_pow_mul]; refine le_min ?_ ?_
      · linarith [hs_zero k u hk hu_odd, blockVar_two_pow_mul hw k u]
      · nlinarith [blockVar_two_pow_mul_add_one hw k u]
    · have hv_odd : (u + 1) % 2 = 1 := by omega
      have hs3 : varLowerConst w ≤ ∑ h ∈ Finset.Icc 1 k,
          ((1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * u + (2 ^ h - 1)) +
            (1 - 1 / (2 : ℝ) ^ (k - h)) * varForcingScalar w (2 ^ h * (u + 1))) :=
        (sigma_lower_bound hw h01 h10 hk hv_odd (fun h ↦ 1 / (2 : ℝ) ^ (k - h))
          (fun h ↦ varForcingScalar w (2 ^ h * u + (2 ^ h - 1))) (hwt_fn k) (hwt_pr k)
          (fun h hh ↦ varForcingScalar_ge_of_odd hw h01 h10 (s := 2 ^ h * u + (2 ^ h - 1)) (by
            have := Nat.one_le_two_pow (n := h - 1)
            rw [two_pow_eq_two_mul_pred (Finset.mem_Icc.mp hh).1, mul_assoc]; omega))).trans_eq
          (Finset.sum_congr rfl fun h _ ↦ by ring)
      obtain ⟨hw_nn, hw_le⟩ := hwt_fn k 0; rw [Nat.sub_zero] at hw_nn hw_le
      have hmin_u : varLowerConst w * (blockCount [false, true] u : ℝ) ≤
          min (blockVar w u) (blockVar w (u + 1)) := by
        rcases eq_or_ne u 0 with rfl | hu0; · simp [blockVar_zero, blockVar_nonneg]
        exact ih u hlt (Nat.pos_of_ne_zero hu0)
      have hml := min_le_left (blockVar w u) (blockVar w (u + 1))
      have hmr := min_le_right (blockVar w u) (blockVar w (u + 1))
      rw [hn1_eq, hn_eq, blockCount_zero_one_two_pow_mul_add_pred hk hu_even, Nat.cast_add,
        Nat.cast_one]; refine le_min ?_ ?_
      · nlinarith [blockVar_two_pow_mul_add_pred hw k u]
      · linarith [hs_zero k (u + 1) hk hv_odd, blockVar_two_pow_mul_succ hw k u]
/-- Proposition A (`\label{prop:variance_ineq}`, `2 ≤ |w|`): two-sided variance order bounds in
terms of `N^{01}(t) = blockCount [false, true] t`. -/
theorem blockVar_bounds {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    varLowerConst w * (blockCount [false, true] t : ℝ) ≤ blockVar w t ∧
      blockVar w t ≤ varUpperConst w * (blockCount [false, true] t : ℝ) :=
  ⟨blockVar_lower_bound hw t, blockVar_upper_bound hw t⟩
/-- Strict positivity `0 < blockVar w t` for `2 ≤ |w|` and `1 ≤ t`. -/
theorem blockVar_pos {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ} (ht : 1 ≤ t) :
    0 < blockVar w t := by
  have h1 : (1 : ℝ) ≤ (blockCount [false, true] t : ℝ) := mod_cast blockCount_zero_one_pos ht
  exact (mul_pos (varLowerConst_pos w) (by linarith)).trans_le (blockVar_lower_bound hw t)
end Papers.arxiv_2412_15851
