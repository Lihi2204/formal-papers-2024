module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, Symmetry, Smoothing: I", lipics-ccc-2024-18, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2024.18. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2024_18.Defs

import Papers.lipics_ccc_2024_18.KrawtchoukBounds
import Papers.lipics_ccc_2024_18.SmallBiasDistance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Typical Shifts Base Helpers: Entropy Bounds, Parseval Shift Identity, and Krawtchouk Estimates

Shared binomial-entropy inequalities, logarithmic convexity bounds, Parseval identity for shifted
expectations (`expect_shift_sub_sq_eq_expect_xor`), and middle-frequency Krawtchouk bounds used in
Section 5 (Theorem 14) of Derksen, Ivanov, Lee, and Viola (LIPIcs CCC 2024,
`doi:10.4230/LIPIcs.CCC.2024.18`).
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset PaperLib.BooleanFunction
open scoped BigOperators ENNReal

private lemma expect_eq_sum {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma krawtchoukBar_eq {n k : ℕ} (x : Fin n → Bool) :
    krawtchoukBar n k x = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, chi ℝ S x := rfl

private lemma normKrawtchoukBar_eq {n k : ℕ} (x : Fin n → Bool) :
    normKrawtchoukBar n k x = krawtchoukBar n k x / (n.choose k : ℝ) := rfl

private lemma binEntropy2_eq (p : ℝ) : binEntropy2 p = Real.binEntropy p / Real.log 2 := rfl

/-! ### 1. Binomial-Entropy, Krawtchouk Symmetry, and Elementary Calculus Helpers -/

private lemma two_rpow_neg_mul_binEntropy2 {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    (2 : ℝ) ^ (-((n : ℝ) * binEntropy2 ((m : ℝ) / (n : ℝ)))) =
      ((m : ℝ) / (n : ℝ)) ^ m * (1 - (m : ℝ) / (n : ℝ)) ^ (n - m) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
  · simp [binEntropy2_eq, Real.binEntropy_zero]
  · rcases eq_or_lt_of_le hm with rfl | hmn
    · simp [binEntropy2_eq, div_self hnpos.ne', Real.binEntropy_one]
    · have hp : 0 < (m : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hmpos) hnpos
      have h1p : 0 < 1 - (m : ℝ) / (n : ℝ) := by
        rw [sub_pos, div_lt_one hnpos]; exact_mod_cast hmn
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hexp :
          Real.log 2 * -((n : ℝ) * binEntropy2 ((m : ℝ) / (n : ℝ))) =
            (m : ℝ) * Real.log ((m : ℝ) / (n : ℝ)) +
              ((n - m : ℕ) : ℝ) * Real.log (1 - (m : ℝ) / (n : ℝ)) := by
        rw [binEntropy2_eq, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [Real.negMulLog]
        rw [Nat.cast_sub hm]; field_simp [hlog2, hnpos.ne']; ring
      rw [hexp, Real.exp_add, ← Real.log_pow, ← Real.log_pow,
        Real.exp_log (pow_pos hp m), Real.exp_log (pow_pos h1p (n - m))]

private lemma choose_ge_inv_succ_mul_two_pow_binEntropy2 {n l : ℕ} (hn : 0 < n) (hl : l ≤ n) :
    ((n + 1 : ℝ)⁻¹) * (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))) ≤ (n.choose l : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | _
  · simp only [Nat.cast_zero, zero_div, binEntropy2_eq, Real.binEntropy_zero, mul_zero,
      Real.rpow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one]
    exact inv_le_one_of_one_le₀ (by linarith)
  · rcases eq_or_lt_of_le hl with rfl | hln
    · simp only [div_self hnpos.ne', binEntropy2_eq, Real.binEntropy_one, zero_div, mul_zero,
        Real.rpow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      exact inv_le_one_of_one_le₀ (by linarith)
    · let p : ℝ := (l : ℝ) / (n : ℝ)
      have h1p : 0 < 1 - p := by rw [sub_pos, div_lt_one hnpos]; exact_mod_cast hln
      let term : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
      have hsum : ∑ j ∈ range (n + 1), term j = 1 := by
        have := add_pow p (1 - p) n
        rw [add_sub_cancel, one_pow] at this
        rw [this]
        exact sum_congr rfl fun j _ ↦ by dsimp only [term]; ring
      have hstep : ∀ j < n,
          term (j + 1) * ((j + 1 : ℝ) * (1 - p)) = term j * ((n - j : ℝ) * p) := fun j hj ↦ by
        have hch : (n.choose (j + 1) : ℝ) * (j + 1 : ℝ) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq n j
        have hsub : n - (j + 1) + 1 = n - j := by omega
        dsimp only [term]
        rw [Nat.cast_sub hj.le] at hch
        calc (n.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - (j + 1)) *
              ((j + 1 : ℝ) * (1 - p))
            = ((n.choose (j + 1) : ℝ) * (j + 1 : ℝ)) * (p ^ j * p) *
                ((1 - p) ^ (n - (j + 1)) * (1 - p)) := by rw [pow_succ]; ring
          _ = ((n.choose j : ℝ) * (n - j : ℝ)) * (p ^ j * p) * (1 - p) ^ (n - j) := by
              rw [hch, ← pow_succ, ← pow_succ, hsub]
          _ = _ := by ring
      have hmono : ∀ j < l, term j ≤ term (j + 1) := fun j hj ↦ by
        have hden : 0 < (j + 1 : ℝ) * (1 - p) := by positivity
        have hnum : (j + 1 : ℝ) * (1 - p) ≤ (n - j : ℝ) * p := by
          have hj1 : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ l)
          have hdiff : ((n : ℝ) - j) * p - ((j : ℝ) + 1) * (1 - p) =
              ((n : ℝ) * ((l : ℝ) - ((j : ℝ) + 1)) + (l : ℝ)) / (n : ℝ) := by
            dsimp only [p]; field_simp [hnpos.ne']; ring
          have hnn : 0 ≤ ((n : ℝ) * ((l : ℝ) - ((j : ℝ) + 1)) + (l : ℝ)) / (n : ℝ) :=
            div_nonneg (add_nonneg (mul_nonneg hnpos.le (sub_nonneg.mpr hj1)) (Nat.cast_nonneg l))
              hnpos.le
          linarith
        have h1 : term j * ((j + 1 : ℝ) * (1 - p)) ≤ term j * ((n - j : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
        rw [← hstep j (hj.trans hln)] at h1
        exact le_of_mul_le_mul_right h1 hden
      have hanti : ∀ j, l ≤ j → j < n → term (j + 1) ≤ term j := fun j hlj hj ↦ by
        have hden : 0 < (j + 1 : ℝ) * (1 - p) := by positivity
        have hnum : (n - j : ℝ) * p ≤ (j + 1 : ℝ) * (1 - p) := by
          have hlj' : (l : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlj
          have hln' : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln.le
          have hdiff : ((j : ℝ) + 1) * (1 - p) - ((n : ℝ) - j) * p =
              ((n : ℝ) * ((j : ℝ) - (l : ℝ)) + ((n : ℝ) - (l : ℝ))) / (n : ℝ) := by
            dsimp only [p]; field_simp [hnpos.ne']; ring
          have hnn : 0 ≤ ((n : ℝ) * ((j : ℝ) - (l : ℝ)) + ((n : ℝ) - (l : ℝ))) / (n : ℝ) :=
            div_nonneg (add_nonneg (mul_nonneg hnpos.le (sub_nonneg.mpr hlj'))
              (sub_nonneg.mpr hln')) hnpos.le
          linarith
        have h1 : term j * ((n - j : ℝ) * p) ≤ term j * ((j + 1 : ℝ) * (1 - p)) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
        rw [← hstep j hj] at h1
        exact le_of_mul_le_mul_right h1 hden
      have hle_left : ∀ b ≤ l, ∀ j ≤ b, term j ≤ term b := fun b hbl ↦ by
        induction b with
        | zero => intro j hj; rw [Nat.le_zero.mp hj]
        | succ b ih =>
          intro j hj
          rcases eq_or_lt_of_le hj with rfl | hlt
          · exact le_rfl
          · exact (ih (by omega) j (by omega)).trans (hmono b (by omega))
      have hle_right : ∀ d : ℕ, l + d ≤ n → term (l + d) ≤ term l := fun d ↦ by
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          exact (hanti (l + d) (by omega) (by omega)).trans (ih (by omega))
      have hmax : ∀ j ∈ range (n + 1), term j ≤ term l := fun j hj ↦ by
        rcases le_total j l with hjl | hlj
        · exact hle_left l le_rfl j hjl
        · have h := hle_right (j - l) (by have := mem_range.mp hj; omega)
          rwa [Nat.add_sub_cancel' hlj] at h
      have h1_le : 1 ≤ (n + 1 : ℝ) * term l := by
        calc (1 : ℝ) = ∑ j ∈ range (n + 1), term j := hsum.symm
          _ ≤ ∑ _j ∈ range (n + 1), term l := sum_le_sum hmax
          _ = (n + 1 : ℝ) * term l := by simp [nsmul_eq_mul]
      have hent : p ^ l * (1 - p) ^ (n - l) =
          ((2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact (two_rpow_neg_mul_binEntropy2 hn hl).symm
      have hpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))) := by positivity
      have hinv : (n + 1 : ℝ)⁻¹ ≤ term l := (inv_le_iff_one_le_mul₀' (by positivity)).mpr h1_le
      calc (n + 1 : ℝ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ)))
          ≤ term l * (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hinv hpow_pos.le
        _ = (n.choose l : ℝ) *
              (p ^ l * (1 - p) ^ (n - l) *
                (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ)))) := by
            dsimp only [term]; ring
        _ = (n.choose l : ℝ) := by
            rw [hent, inv_mul_cancel₀ hpow_pos.ne', mul_one]

private lemma normKrawtchoukBar_sub_abs_eq {n l : ℕ} (hl : l ≤ n) (x : Fin n → Bool) :
    |normKrawtchoukBar n (n - l) x| = |normKrawtchoukBar n l x| := by
  have hbij : krawtchoukBar n (n - l) x =
      chi ℝ (univ : Finset (Fin n)) x * krawtchoukBar n l x := by
    rw [krawtchoukBar_eq, krawtchoukBar_eq, Finset.mul_sum]
    refine (Finset.sum_bij (fun S _ ↦ Sᶜ)
      (fun S hS ↦ by
        rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
        rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hS).2])
      (fun S₁ _ S₂ _ h ↦ compl_inj_iff.mp h)
      (fun T hT ↦ ⟨Tᶜ, by
        rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
        have hTc := (mem_powersetCard.mp hT).2
        have hTn : T.card ≤ n := T.card_le_univ.trans_eq (by simp)
        rw [card_compl, Fintype.card_fin, hTc]; omega, compl_compl T⟩)
      (fun S _ ↦ by
        have hmul : chi ℝ (univ : Finset (Fin n)) x = chi ℝ Sᶜ x * chi ℝ S x := by
          rw [← chi_union disjoint_compl_left, show Sᶜ ∪ S = univ by ext i; simp]
        have := congrArg (· * chi ℝ S x) hmul
        rw [mul_assoc, chi_mul_self, mul_one] at this
        exact this)).symm
  rw [normKrawtchoukBar_eq, normKrawtchoukBar_eq, abs_div, abs_div, hbij, abs_mul, abs_chi,
    one_mul, Nat.choose_symm hl]

theorem binEntropy2_monotoneOn : MonotoneOn binEntropy2 (Set.Icc 0 (1 / 2 : ℝ)) := by
  have hcont : Continuous Real.binEntropy := by
    have heq : Real.binEntropy = fun p ↦ Real.negMulLog p + Real.negMulLog (1 - p) :=
      funext Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub
    rw [heq]
    exact Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hmono : MonotoneOn Real.binEntropy (Set.Icc 0 (1 / 2 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont.continuousOn
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (Real.hasDerivAt_binEntropy (by linarith [hx.1])
          (by linarith [hx.2])).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(Real.hasDerivAt_binEntropy (by linarith [hx.1]) (by linarith [hx.2])).deriv, sub_nonneg]
    exact Real.log_le_log hx.1 (by linarith [hx.2])
  intro a ha b hb hab
  rw [binEntropy2_eq, binEntropy2_eq]
  exact div_le_div_of_nonneg_right (hmono ha hb hab) (Real.log_pos (by norm_num)).le

private lemma log_one_add_ge {t : ℝ} (ht : 0 ≤ t) : 2 * t / (2 + t) ≤ Real.log (1 + t) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - 2 * u / (2 + u)
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ici 0) := by
    have hcont : ContinuousOn g (Set.Ici 0) := by
      refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.log (by fun_prop) fun u hu ↦ by linarith [Set.mem_Ici.mp hu]
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ by
          linarith [Set.mem_Ici.mp hu]
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivAt g (u ^ 2 / ((1 + u) * (2 + u) ^ 2)) u := fun u hu ↦ by
      have hu1 : 1 + u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
      have hu2 : 2 + u ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
      have hd1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
        simpa using ((hasDerivAt_id u).const_add 1).log hu1
      have hd2 : HasDerivAt (fun x ↦ 2 * x / (2 + x)) (4 / (2 + u) ^ 2) u := by
        have hnum : HasDerivAt (fun x ↦ 2 * x) 2 u := by
          simpa using (hasDerivAt_id' u).const_mul 2
        have hden : HasDerivAt (fun x ↦ 2 + x) 1 u := by
          simpa using (hasDerivAt_id' u).const_add 2
        convert hnum.div hden hu2 using 1
        ring
      convert hd1.sub hd2 using 1
      field_simp [hu1, hu2]; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun u hu ↦ (hderiv u (by simpa using hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    have hu' : u ∈ Set.Ioi (0 : ℝ) := by simpa using hu
    rw [(hderiv u hu').deriv]
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu'
    positivity
  have hle : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

theorem binEntropy2_one_eighth_gt : (0.54 : ℝ) < binEntropy2 (1 / 8 : ℝ) := by
  have hlog2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog87 : (13 / 98 : ℝ) ≤ Real.log (8 / 7 : ℝ) := by
    have h := log_one_add_ge (by norm_num : (0 : ℝ) ≤ 1 / 7)
    norm_num at h ⊢; linarith
  have hbin : (0.3755 : ℝ) < Real.binEntropy (1 / 8 : ℝ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have h1 : Real.log (1 / 8 : ℝ) = - (3 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
    have h2 : Real.log (1 - 1 / 8 : ℝ) = - Real.log (8 / 7 : ℝ) := by
      rw [show (1 - 1 / 8 : ℝ) = (8 / 7 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [h1, h2]
    linarith
  rw [binEntropy2_eq, lt_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

theorem binEntropy2_one_seventh_gt : (0.591 : ℝ) < binEntropy2 (1 / 7 : ℝ) := by
  have hlog2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog76 : (2 / 13 : ℝ) ≤ Real.log (7 / 6 : ℝ) := by
    have h := log_one_add_ge (by norm_num : (0 : ℝ) ≤ 1 / 6)
    norm_num at h ⊢; linarith
  have hlog87_ub : Real.log (8 / 7 : ℝ) ≤ (0.1336 : ℝ) := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1336) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum ⊢
    linarith
  have hlog7 : 3 * Real.log 2 - 0.1336 ≤ Real.log 7 := by
    have heq : (7 : ℝ) = 2 ^ 3 / (8 / 7) := by norm_num
    rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith
  have hbin : (0.4097 : ℝ) < Real.binEntropy (1 / 7 : ℝ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have h1 : Real.log (1 / 7 : ℝ) = - Real.log 7 := by rw [one_div, Real.log_inv]
    have h2 : Real.log (1 - 1 / 7 : ℝ) = - Real.log (7 / 6 : ℝ) := by
      rw [show (1 - 1 / 7 : ℝ) = (7 / 6 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [h1, h2]
    linarith
  rw [binEntropy2_eq, lt_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

theorem binEntropy2_one_fifth_gt : (0.72 : ℝ) < binEntropy2 (1 / 5 : ℝ) := by
  have hlog2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog54 : (2 / 9 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
    have h := log_one_add_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    norm_num at h ⊢; linarith
  have hlog5 : 2 * Real.log 2 + 2 / 9 ≤ Real.log 5 := by
    have heq : (5 : ℝ) = 2 ^ 2 * (5 / 4) := by norm_num
    rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith
  have hbin : (0.4994 : ℝ) < Real.binEntropy (1 / 5 : ℝ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have h1 : Real.log (1 / 5 : ℝ) = - Real.log 5 := by rw [one_div, Real.log_inv]
    have h2 : Real.log (1 - 1 / 5 : ℝ) = - Real.log (5 / 4 : ℝ) := by
      rw [show (1 - 1 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [h1, h2]
    linarith
  rw [binEntropy2_eq, lt_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

theorem binEntropy2_one_fourth_gt : (0.80 : ℝ) < binEntropy2 (1 / 4 : ℝ) := by
  have hlog2_gt : (0.69314 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.69315 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog43 : (5 / 18 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    have h := log_one_add_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
    norm_num at h ⊢; linarith
  have hbin : (0.5548 : ℝ) < Real.binEntropy (1 / 4 : ℝ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog]
    have h1 : Real.log (1 / 4 : ℝ) = - (2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have h2 : Real.log (1 - 1 / 4 : ℝ) = - Real.log (4 / 3 : ℝ) := by
      rw [show (1 - 1 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [h1, h2]
    linarith
  rw [binEntropy2_eq, lt_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

theorem mul_log_antitoneOn : AntitoneOn (fun x : ℝ ↦ x * Real.log x)
    (Set.Ioc 0 (1 / Real.exp 1)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.log x) (Set.Ioc 0 (1 / Real.exp 1)) :=
    continuousOn_id.mul (continuousOn_id.log fun x hx ↦ ne_of_gt (Set.mem_Ioc.mp hx).1)
  have hderiv : ∀ x ∈ interior (Set.Ioc 0 (1 / Real.exp 1)),
      HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log x + 1) x := fun x hx ↦ by
    rw [interior_Ioc] at hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    convert (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hx0) using 1
    field_simp [hx0]
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / Real.exp 1)) hcont
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [(hderiv x hx).deriv]
  rw [interior_Ioc] at hx
  have hle : Real.log x ≤ Real.log (1 / Real.exp 1) :=
    Real.log_le_log hx.1 hx.2.le
  rw [one_div, Real.log_inv, Real.log_exp] at hle
  linarith

theorem mul_log_ge_neg_inv_exp {u : ℝ} (hu : 0 < u) : -(Real.exp 1)⁻¹ ≤ u * Real.log u := by
  have h1 : 1 + (-Real.log (Real.exp 1 * u)) ≤ Real.exp (-Real.log (Real.exp 1 * u)) := by
    linarith [Real.add_one_le_exp (-Real.log (Real.exp 1 * u))]
  rw [Real.exp_neg, Real.exp_log (mul_pos (Real.exp_pos 1) hu)] at h1
  have h2 : 1 - (Real.exp 1 * u)⁻¹ ≤ Real.log (Real.exp 1 * u) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h2 hu.le
  rw [mul_sub, mul_one, Real.log_mul (Real.exp_pos 1).ne' hu.ne', Real.log_exp,
    show u * (Real.exp 1 * u)⁻¹ = (Real.exp 1)⁻¹ by field_simp [hu.ne']] at hmul
  linarith

theorem mul_log_ge_of_le_inv_exp {u b : ℝ} (hu : 0 < u) (hb : b ≤ 1 / Real.exp 1)
    (hub : u ≤ b) : b * Real.log b ≤ u * Real.log u :=
  mul_log_antitoneOn (Set.mem_Ioc.mpr ⟨hu, hub.trans hb⟩)
    (Set.mem_Ioc.mpr ⟨lt_of_lt_of_le hu hub, hb⟩) hub

theorem rpow_add_le_rpow_add_of_nonneg {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 * a) ^ p + (2 * b) ^ p := by
  rcases le_total a b with hab | hba
  · have h1 : a + b ≤ 2 * b := by linarith
    calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by positivity) h1 hp
      _ ≤ (2 * a) ^ p + (2 * b) ^ p := le_add_of_nonneg_left (by positivity)
  · have h1 : a + b ≤ 2 * a := by linarith
    calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by positivity) h1 hp
      _ ≤ (2 * a) ^ p + (2 * b) ^ p := le_add_of_nonneg_right (by positivity)

/-! ### 2. Parseval Identity for Shifted Expectations -/

theorem expect_shift_sub_sq_eq_expect_xor {n k : ℕ} {D : PMF (Fin n → Bool)}
    (hD : ∀ S : Finset (Fin n), (1 ≤ S.card ∧ S.card ≤ k) ∨ (n - k ≤ S.card ∧ S.card ≤ n) →
      expect D (chi ℝ S) = 0)
    (f : (Fin n → Bool) → ℝ) :
    𝔼 u : Fin n → Bool, (expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f) ^ 2 =
      expect (xorPMF D D) (fun z ↦ ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦
        k < S.card ∧ S.card < n - k), fourierCoeff f S ^ 2 * chi ℝ S z) := by
  let g : (Fin n → Bool) → ℝ := fun u ↦ expect D (fun x ↦ f (u + x)) - expect (uniformPMF n) f
  have hg_fourier : ∀ S : Finset (Fin n),
      fourierCoeff g S = if S = ∅ then 0 else fourierCoeff f S * expect D (chi ℝ S) := by
    have hg_exp : g = fun u ↦ ∑ T : Finset (Fin n),
        (if T = ∅ then 0 else fourierCoeff f T * expect D (chi ℝ T)) * chi ℝ T u := by
      ext u
      dsimp only [g]
      have hf_exp : ∀ x : Fin n → Bool,
          f (u + x) = ∑ T : Finset (Fin n), (fourierCoeff f T * chi ℝ T u) * chi ℝ T x :=
        fun x ↦ by
          rw [← sum_fourierCoeff_mul_chi f (u + x)]
          refine sum_congr rfl fun T _ ↦ ?_
          rw [chi_add]; ring
      have hD_exp : expect D (fun x ↦ f (u + x)) =
          ∑ T : Finset (Fin n), (fourierCoeff f T * expect D (chi ℝ T)) * chi ℝ T u := by
        calc expect D (fun x ↦ f (u + x))
            = ∑ x : Fin n → Bool, (D x).toReal *
                ∑ T : Finset (Fin n), (fourierCoeff f T * chi ℝ T u) * chi ℝ T x := by
              rw [expect_eq_sum]; exact sum_congr rfl fun x _ ↦ by rw [hf_exp x]
          _ = ∑ x : Fin n → Bool, ∑ T : Finset (Fin n),
                (D x).toReal * ((fourierCoeff f T * chi ℝ T u) * chi ℝ T x) :=
              sum_congr rfl fun x _ ↦ mul_sum _ _ _
          _ = ∑ T : Finset (Fin n), ∑ x : Fin n → Bool,
                (D x).toReal * ((fourierCoeff f T * chi ℝ T u) * chi ℝ T x) :=
              Finset.sum_comm
          _ = ∑ T : Finset (Fin n), (fourierCoeff f T * expect D (chi ℝ T)) * chi ℝ T u := by
              refine sum_congr rfl fun T _ ↦ ?_
              rw [expect_eq_sum, Finset.mul_sum, Finset.sum_mul]
              exact sum_congr rfl fun x _ ↦ by ring
      rw [hD_exp, ← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n))),
        ← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
      have hchi0 : chi ℝ (∅ : Finset (Fin n)) u = 1 := chi_empty u
      have hD0 : expect D (chi ℝ ∅) = 1 := by
        rw [show chi ℝ (∅ : Finset (Fin n)) = fun _ ↦ 1 from funext chi_empty, expect_const]
      rw [hchi0, hD0, mul_one, mul_one, fourierCoeff_empty, expect_uniformPMF,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_mul, zero_add, add_sub_cancel_left]
      refine sum_congr rfl fun T hT ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hT).1]
    rw [hg_exp]; exact fourierCoeff_sum_mul_chi _
  have hg_sq : 𝔼 u : Fin n → Bool, g u ^ 2 =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k),
        fourierCoeff f S ^ 2 * expect (xorPMF D D) (chi ℝ S) := by
    rw [expect_sq_eq_sum_fourierCoeff_sq g]
    simp_rw [hg_fourier]
    let mid : Finset (Finset (Fin n)) :=
      univ.filter fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k
    rw [← Finset.sum_subset (subset_univ mid)]
    · refine sum_congr rfl fun S hS ↦ ?_
      have hSm := (mem_filter.mp hS).2
      have hne : S ≠ ∅ := by intro h; subst h; simp at hSm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_pow, expect_xorPMF_chi]
      ring
    · intro S _ hnot
      by_cases hS0 : S = ∅
      · simp [hS0]
      · have hS1 : 1 ≤ S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hS0)
        have hSn : S.card ≤ n := S.card_le_univ.trans_eq (by simp)
        have hcase : (1 ≤ S.card ∧ S.card ≤ k) ∨ (n - k ≤ S.card ∧ S.card ≤ n) := by
          simp only [mid, mem_filter, mem_univ, true_and, not_and, not_lt] at hnot
          by_cases h1 : S.card ≤ k
          · exact Or.inl ⟨hS1, h1⟩
          · exact Or.inr ⟨hnot (Nat.lt_of_not_le h1), hSn⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS0, hD S hcase, mul_zero, sq, mul_zero]
  rw [hg_sq, expect_eq_sum]
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [expect_eq_sum, Finset.mul_sum]
  exact sum_congr rfl fun z _ ↦ by ring

theorem abs_sum_mid_fourierCoeff_sq_le_one {n k : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf1 : ∀ x, |f x| ≤ 1) (z : Fin n → Bool) :
    |∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k),
        fourierCoeff f S ^ 2 * chi ℝ S z| ≤ 1 := by
  let mid := univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k)
  calc |∑ S ∈ mid, fourierCoeff f S ^ 2 * chi ℝ S z|
      ≤ ∑ S ∈ mid, |fourierCoeff f S ^ 2 * chi ℝ S z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ mid, fourierCoeff f S ^ 2 := sum_congr rfl fun S _ ↦ by
        rw [abs_mul, abs_sq, abs_chi, mul_one]
    _ ≤ ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 :=
        sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = 𝔼 x : Fin n → Bool, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
    _ ≤ 1 := expect_le univ_nonempty fun x _ ↦ (sq_le_one_iff_abs_le_one _).mpr (hf1 x)

theorem abs_sum_mid_le_sup_normKrawtchoukBar {n k : ℕ}
    {f : (Fin n → Bool) → ℝ} (hf : BooleanFunction.IsSymmetric f) (hf1 : ∀ x, |f x| ≤ 1)
    (z : Fin n → Bool) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ l ∈ Icc (k + 1) (n / 2), |normKrawtchoukBar n l z| ≤ B) :
    |∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k),
        fourierCoeff f S ^ 2 * chi ℝ S z| ≤ B := by
  let mid := univ.filter (fun S : Finset (Fin n) ↦ k < S.card ∧ S.card < n - k)
  have hmaps : ∀ S ∈ mid, S.card ∈ Icc (k + 1) (n - k - 1) := fun S hS ↦ by
    have h := (mem_filter.mp hS).2
    exact mem_Icc.mpr ⟨h.1, by omega⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ l ∈ Icc (k + 1) (n - k - 1),
      |∑ S ∈ mid.filter (fun S : Finset (Fin n) ↦ S.card = l),
        fourierCoeff f S ^ 2 * chi ℝ S z| ≤
      (∑ S ∈ mid.filter (fun S : Finset (Fin n) ↦ S.card = l), fourierCoeff f S ^ 2) * B := by
    intro l hl
    have hl_mem := mem_Icc.mp hl
    have hln : l ≤ n := by omega
    have hfilt : mid.filter (fun S : Finset (Fin n) ↦ S.card = l) =
        (univ : Finset (Fin n)).powersetCard l := by
      ext S; simp only [mid, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩
    rw [hfilt]
    obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (by simpa using hln)
    have hfc_eq : ∀ S ∈ (univ : Finset (Fin n)).powersetCard l,
        fourierCoeff f S ^ 2 = fourierCoeff f S₀ ^ 2 := fun S hS ↦ by
      rw [fourierCoeff_eq_of_isSymmetric hf ((mem_powersetCard.mp hS).2.trans hS₀.symm)]
    have hsum_lhs : ∑ S ∈ (univ : Finset (Fin n)).powersetCard l,
          fourierCoeff f S ^ 2 * chi ℝ S z =
        fourierCoeff f S₀ ^ 2 * krawtchoukBar n l z := by
      rw [krawtchoukBar_eq, Finset.mul_sum]
      exact sum_congr rfl fun S hS ↦ by rw [hfc_eq S hS]
    have hsum_w : ∑ S ∈ (univ : Finset (Fin n)).powersetCard l, fourierCoeff f S ^ 2 =
        (n.choose l : ℝ) * fourierCoeff f S₀ ^ 2 := by
      rw [sum_congr rfl hfc_eq, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hBl : |normKrawtchoukBar n l z| ≤ B := by
      rcases le_or_gt l (n / 2) with hl2 | hl2
      · exact hB l (mem_Icc.mpr ⟨hl_mem.1, hl2⟩)
      · rw [← normKrawtchoukBar_sub_abs_eq hln z]
        exact hB (n - l) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hch_pos : (0 : ℝ) < n.choose l := Nat.cast_pos.mpr (Nat.choose_pos hln)
    rw [hsum_lhs, hsum_w, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hkb_eq : |krawtchoukBar n l z| = (n.choose l : ℝ) * |normKrawtchoukBar n l z| := by
      rw [normKrawtchoukBar_eq, abs_div, abs_of_pos hch_pos, mul_div_cancel₀ _ hch_pos.ne']
    rw [hkb_eq]
    calc fourierCoeff f S₀ ^ 2 * ((n.choose l : ℝ) * |normKrawtchoukBar n l z|)
        = ((n.choose l : ℝ) * fourierCoeff f S₀ ^ 2) * |normKrawtchoukBar n l z| := by ring
      _ ≤ ((n.choose l : ℝ) * fourierCoeff f S₀ ^ 2) * B :=
          mul_le_mul_of_nonneg_left hBl (by positivity)
  have hsum_w_le1 :
      ∑ l ∈ Icc (k + 1) (n - k - 1),
        ∑ S ∈ mid.filter (fun S : Finset (Fin n) ↦ S.card = l), fourierCoeff f S ^ 2 ≤ 1 := by
    rw [sum_fiberwise_of_maps_to hmaps]
    calc ∑ S ∈ mid, fourierCoeff f S ^ 2
        ≤ ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = 𝔼 x : Fin n → Bool, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
      _ ≤ 1 := expect_le univ_nonempty fun x _ ↦ (sq_le_one_iff_abs_le_one _).mpr (hf1 x)
  calc |∑ l ∈ Icc (k + 1) (n - k - 1),
          ∑ S ∈ mid.filter (fun S : Finset (Fin n) ↦ S.card = l),
            fourierCoeff f S ^ 2 * chi ℝ S z|
      ≤ ∑ l ∈ Icc (k + 1) (n - k - 1),
          |∑ S ∈ mid.filter (fun S : Finset (Fin n) ↦ S.card = l),
            fourierCoeff f S ^ 2 * chi ℝ S z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Icc (k + 1) (n - k - 1),
          (∑ S ∈ mid.filter (fun S : Finset (Fin n) ↦ S.card = l), fourierCoeff f S ^ 2) * B :=
        sum_le_sum hterm
    _ = (∑ l ∈ Icc (k + 1) (n - k - 1),
          ∑ S ∈ mid.filter (fun S : Finset (Fin n) ↦ S.card = l), fourierCoeff f S ^ 2) * B :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hsum_w_le1 hB_nn
    _ = B := one_mul B

theorem isKWiseUniform_xorPMF_self {n k : ℕ} {D : PMF (Fin n → Bool)}
    (hD : ∀ S : Finset (Fin n), (1 ≤ S.card ∧ S.card ≤ k) ∨ (n - k ≤ S.card ∧ S.card ≤ n) →
      expect D (chi ℝ S) = 0) :
    IsKWiseUniform (xorPMF D D) k := by
  intro S hS1 hSk
  rw [expect_xorPMF_chi, hD S (Or.inl ⟨hS1, hSk⟩), mul_zero, abs_zero]

/-! ### 3. Polynomial / Exponential Tail Helper for Entropy Range -/

theorem add_one_le_ten_point_five_mul_exp_gap {n : ℕ} {a : ℝ} (ha : (0.0416 : ℝ) ≤ a) :
    ((n : ℝ) + 1) * Real.exp (-a * (n : ℝ)) ≤ 10.5 := by
  have hx : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsum : 1 + (0.0416 : ℝ) * (n : ℝ) + ((0.0416 : ℝ) * (n : ℝ)) ^ 2 / 2 ≤
      Real.exp (0.0416 * (n : ℝ)) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (0.0416 : ℝ) * (n : ℝ)) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at h
    exact h
  have hexp : Real.exp (0.0416 * (n : ℝ)) ≤ Real.exp (a * (n : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx)
  have hpoly : (n : ℝ) + 1 ≤
      10.5 * (1 + (0.0416 : ℝ) * (n : ℝ) + ((0.0416 : ℝ) * (n : ℝ)) ^ 2 / 2) := by
    nlinarith [sq_nonneg ((n : ℝ) - 31)]
  have hexp_pos : 0 < Real.exp (a * (n : ℝ)) := Real.exp_pos _
  rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ hexp_pos]
  exact hpoly.trans (mul_le_mul_of_nonneg_left (hsum.trans hexp) (by norm_num))

theorem neg_rpow_ge_exp_of_bound {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {c M : ℝ} (hc : 0 < c)
    (hbound : ∀ u : ℝ, 0 < u → u ≤ c * (k : ℝ) / (n : ℝ) → -M ≤ u * Real.log u) :
    Real.exp (-((n : ℝ) * M / (4 * c))) ≤ (c * (k : ℝ) / (n : ℝ)) ^ ((k : ℝ) / 4) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set u : ℝ := c * (k : ℝ) / (n : ℝ)
  have hu_pos : 0 < u := by positivity
  have hlog : -M ≤ u * Real.log u := hbound u hu_pos le_rfl
  have hexp_ge : -((n : ℝ) * M / (4 * c)) ≤ ((k : ℝ) / 4) * Real.log u := by
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (n : ℝ) / (4 * c))
    have h1 : (n : ℝ) / (4 * c) * (u * Real.log u) = ((k : ℝ) / 4) * Real.log u := by
      dsimp only [u]; field_simp [hc.ne', hnpos.ne']
    have h2 : (n : ℝ) / (4 * c) * (-M) = -((n : ℝ) * M / (4 * c)) := by ring
    linarith
  rw [Real.rpow_def_of_pos hu_pos, mul_comm (Real.log u)]
  exact Real.exp_le_exp.mpr hexp_ge

theorem abs_normKrawtchoukBar_le_succ_mul_two_rpow_entropy {n l : ℕ} (hn : 0 < n) (hln : l ≤ n)
    (z : Fin n → Bool) :
    |normKrawtchoukBar n l z| ≤
      ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) / 2) *
        (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2)) := by
  have hkraw := abs_krawtchoukBar_le_binEntropy2_sq hn hln z
  have hch := choose_ge_inv_succ_mul_two_pow_binEntropy2 hn hln
  have hch_pos : (0 : ℝ) < n.choose l := Nat.cast_pos.mpr (Nat.choose_pos hln)
  have hpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))) := by positivity
  have hdiv : (n.choose l : ℝ)⁻¹ ≤
      ((n : ℝ) + 1) * ((2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))))⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hch (by positivity : 0 ≤ (n : ℝ) + 1)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), one_mul] at hmul
    rw [inv_le_iff_one_le_mul₀ hch_pos]
    calc (1 : ℝ) = (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))) *
            ((2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))))⁻¹ :=
          (mul_inv_cancel₀ hpow_pos.ne').symm
      _ ≤ ((n : ℝ) + 1) * (n.choose l : ℝ) *
            ((2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))))⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = ((n : ℝ) + 1) *
            ((2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))))⁻¹ * (n.choose l : ℝ) := by ring
  rw [normKrawtchoukBar_eq, abs_div, abs_of_pos hch_pos, div_eq_mul_inv]
  calc |krawtchoukBar n l z| * (n.choose l : ℝ)⁻¹
      ≤ (2 : ℝ) ^ (((n : ℝ) / 2) * (binEntropy2 ((l : ℝ) / (n : ℝ)) +
          (signSum z) ^ 2 / (n : ℝ) ^ 2)) *
          (((n : ℝ) + 1) * ((2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ))))⁻¹) :=
        mul_le_mul hkraw hdiv (by positivity) (by positivity)
    _ = ((n : ℝ) + 1) * ((2 : ℝ) ^ (((n : ℝ) / 2) * (binEntropy2 ((l : ℝ) / (n : ℝ)) +
          (signSum z) ^ 2 / (n : ℝ) ^ 2)) /
          (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((l : ℝ) / (n : ℝ)))) := by ring
    _ = ((n : ℝ) + 1) * (2 : ℝ) ^ (-((n : ℝ) / 2) *
          (binEntropy2 ((l : ℝ) / (n : ℝ)) - (signSum z) ^ 2 / (n : ℝ) ^ 2)) := by
        rw [← Real.rpow_sub (by norm_num)]
        congr 2; ring

end Papers.lipics_ccc_2024_18
