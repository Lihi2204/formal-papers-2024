module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil Immerman,
   Phokion G. Kolaitis, Jonathan Lenchner, and Rik Sengupta, "On the Number of Quantifiers Needed
   to Define Boolean Functions", lipics-mfcs-2024-34, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.34. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2024_34.Strings
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Proposition 14 Lower Bound via Ehrenfeucht–Fraïssé Game

This module formalizes the lower bound of Proposition 14: for every `n ≥ 4`, there exist distinct
`n`-bit binary strings `w, w'` (with a single shifted `1`) such that every separating sentence
for `({B_str hn w}, {B_str hn w'})` has quantifier number at least `Nat.log 2 n`.
-/

public section

open FirstOrder Language Structure

namespace Papers.lipics_mfcs_2024_34

private def strVal {n k : ℕ} (a : Fin k → Fin n) : tauString.Constants ⊕ Fin k → ℤ
  | .inl .min => 0
  | .inl .max => (n : ℤ) - 1
  | .inr i => (a i).val

private theorem strVal_bounds {n k : ℕ} (hn : 1 ≤ n) (a : Fin k → Fin n)
    (p : tauString.Constants ⊕ Fin k) :
    0 ≤ strVal a p ∧ strVal a p ≤ n - 1 := by
  rcases p with (_ | _) | i
  · simp [strVal]; omega
  · simp [strVal]; omega
  · simp only [strVal]; omega

private theorem GapClose.split_asym {P G H u : ℤ} (hP : 2 ≤ P)
    (hGH : GapClose (2 * P - 1) G H) (hu : 0 < u) (huG : u < G) :
    ∃ v, 0 < v ∧ v < H ∧ GapClose (P - 1) u v ∧ GapClose P (G - u) (H - v) := by
  simp only [gapClose_iff] at hGH ⊢
  by_cases hu' : u < P - 1
  · exact ⟨u, by omega, by omega, by omega, by omega⟩
  · by_cases hu'' : G - u < P
    · exact ⟨H - (G - u), by omega, by omega, by omega, by omega⟩
    · exact ⟨P - 1, by omega, by omega, by omega, by omega⟩

private def strWithOne {n : ℕ} (idx : Fin n) : Fin n → Bool :=
  fun j => decide (j = idx)

private def ExactSide {n k : ℕ} (r : ℕ) (a₀ b₀ : Fin n) (xs ys : Fin k → Fin n) : Prop :=
  ∀ p : tauString.Constants ⊕ Fin k,
    GapClose (2 ^ r) (strVal xs p - a₀.val) (strVal ys p - b₀.val)

private def LeftTight {n k : ℕ} (r : ℕ) (a₀ b₀ : Fin n) (xs ys : Fin k → Fin n) : Prop :=
  (∀ p : tauString.Constants ⊕ Fin k,
    GapClose (2 ^ r - 1) (strVal xs p - a₀.val) (strVal ys p - b₀.val)) ∧
  (∀ p : tauString.Constants ⊕ Fin k,
    a₀.val < strVal xs p →
    (2 : ℤ) ^ r ≤ strVal xs p - a₀.val ∧ (2 : ℤ) ^ r ≤ strVal ys p - b₀.val)

private def RightTight {n k : ℕ} (r : ℕ) (a₀ b₀ : Fin n) (xs ys : Fin k → Fin n) : Prop :=
  (∀ p : tauString.Constants ⊕ Fin k,
    GapClose (2 ^ r - 1) (strVal xs p - a₀.val) (strVal ys p - b₀.val)) ∧
  (∀ p : tauString.Constants ⊕ Fin k,
    strVal xs p < a₀.val →
    (2 : ℤ) ^ r ≤ a₀.val - strVal xs p ∧ (2 : ℤ) ^ r ≤ b₀.val - strVal ys p)

private def SideGood {n k : ℕ} (r : ℕ) (a₀ b₀ : Fin n) (xs ys : Fin k → Fin n) : Prop :=
  r = 0 ∨ ExactSide r a₀ b₀ xs ys ∨
    (1 ≤ r ∧ (∀ i : Fin k, xs i ≠ a₀) ∧
      (LeftTight r a₀ b₀ xs ys ∨ RightTight r a₀ b₀ xs ys))

private def StrGood {n k : ℕ} (r : ℕ) (a₀ b₀ : Fin n) (xs ys : Fin k → Fin n) : Prop :=
  (∀ i : Fin k, (xs i = a₀ ↔ ys i = b₀)) ∧
  (∀ p q : tauString.Constants ⊕ Fin k,
    GapClose (2 ^ r) (strVal xs q - strVal xs p) (strVal ys q - strVal ys p)) ∧
  SideGood r a₀ b₀ xs ys

private theorem SideGood.gap_m1 {n k r : ℕ} {a₀ b₀ : Fin n} {xs ys : Fin k → Fin n}
    (hr : 1 ≤ r) (h : SideGood r a₀ b₀ xs ys) (p : tauString.Constants ⊕ Fin k) :
    GapClose (2 ^ r - 1) (strVal xs p - a₀.val) (strVal ys p - b₀.val) := by
  have hpow : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  rcases h with rfl | hex | ⟨_, _, hL | hR⟩
  · omega
  · exact (hex p).mono (by omega)
  · exact hL.1 p
  · exact hR.1 p

private theorem SideGood.symm {n k r : ℕ} {a₀ b₀ : Fin n} {xs ys : Fin k → Fin n}
    (h1 : ∀ i : Fin k, (xs i = a₀ ↔ ys i = b₀))
    (hs : SideGood r a₀ b₀ xs ys) : SideGood r b₀ a₀ ys xs := by
  rcases hs with rfl | hex | ⟨hr1, hne, hL | hR⟩
  · exact .inl rfl
  · exact .inr (.inl fun p => (hex p).symm)
  · have h2r : (1 : ℤ) ≤ 2 ^ r - 1 := by
      have : (2 : ℤ) ^ 1 ≤ 2 ^ r := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hr1
      omega
    refine .inr (.inr ⟨hr1, fun i hbi => hne i ((h1 i).2 hbi),
      .inl ⟨fun p => (hL.1 p).symm, ?_⟩⟩)
    intro p hbp
    have hgap := hL.1 p
    simp only [gapClose_iff] at hgap
    have hap : a₀.val < strVal xs p := by omega
    exact ⟨(hL.2 p hap).2, (hL.2 p hap).1⟩
  · have h2r : (1 : ℤ) ≤ 2 ^ r - 1 := by
      have : (2 : ℤ) ^ 1 ≤ 2 ^ r := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hr1
      omega
    refine .inr (.inr ⟨hr1, fun i hbi => hne i ((h1 i).2 hbi),
      .inr ⟨fun p => (hR.1 p).symm, ?_⟩⟩)
    intro p hbp
    have hgap := hR.1 p
    simp only [gapClose_iff] at hgap
    have hap : strVal xs p < a₀.val := by omega
    exact ⟨(hR.2 p hap).2, (hR.2 p hap).1⟩

private theorem StrGood.symm {n k r : ℕ} {a₀ b₀ : Fin n} {xs ys : Fin k → Fin n}
    (h : StrGood r a₀ b₀ xs ys) : StrGood r b₀ a₀ ys xs :=
  ⟨fun i => (h.1 i).symm, fun p q => (h.2.1 p q).symm, SideGood.symm h.1 h.2.2⟩

private def liftStrIdx {k : ℕ} : tauString.Constants ⊕ Fin k → tauString.Constants ⊕ Fin (k + 1)
  | .inl c => .inl c
  | .inr i => .inr i.castSucc

private theorem strVal_snoc_lift {n k : ℕ} (a : Fin k → Fin n) (c : Fin n)
    (p : tauString.Constants ⊕ Fin k) :
    strVal (Fin.snoc a c) (liftStrIdx p) = strVal a p := by
  rcases p with (_ | _) | i <;> simp [liftStrIdx, strVal]

private theorem strVal_snoc_last {n k : ℕ} (a : Fin k → Fin n) (c : Fin n) :
    strVal (Fin.snoc a c) (.inr (Fin.last k)) = c.val := by
  simp [strVal]

private theorem eq_liftStrIdx_or_last {k : ℕ} (p : tauString.Constants ⊕ Fin (k + 1)) :
    (∃ p', p = liftStrIdx p') ∨ p = .inr (Fin.last k) := by
  rcases p with c | i
  · exact .inl ⟨.inl c, rfl⟩
  · induction i using Fin.lastCases with
    | last => exact .inr rfl
    | cast i => exact .inl ⟨.inr i, rfl⟩

private theorem StrGood.isMatchingPair {n k r : ℕ} (hn : 1 ≤ n) {a₀ b₀ : Fin n}
    (ha₀ : 0 < a₀.val ∧ a₀.val < n - 1) (hb₀ : 0 < b₀.val ∧ b₀.val < n - 1)
    {xs ys : Fin k → Fin n} (h : StrGood r a₀ b₀ xs ys) :
    ({ Carrier := Fin n, str := stringStruct hn (strWithOne a₀), nonempty := ⟨⟨0, hn⟩⟩,
       pebbles := xs } : PebbledStructure.{0, 0, 0} tauString k).IsMatchingPair
      { Carrier := Fin n, str := stringStruct hn (strWithOne b₀), nonempty := ⟨⟨0, hn⟩⟩,
        pebbles := ys } := by
  let A : PebbledStructure.{0, 0, 0} tauString k :=
    { Carrier := Fin n, str := stringStruct hn (strWithOne a₀),
      nonempty := ⟨⟨0, hn⟩⟩, pebbles := xs }
  let B : PebbledStructure.{0, 0, 0} tauString k :=
    { Carrier := Fin n, str := stringStruct hn (strWithOne b₀),
      nonempty := ⟨⟨0, hn⟩⟩, pebbles := ys }
  change A.IsMatchingPair B
  have heval1 : ∀ x, (A.eval x).val = (strVal xs x).toNat := by
    rintro ((_ | _) | i) <;> simp [A, strVal]
  have heval2 : ∀ x, (B.eval x).val = (strVal ys x).toNat := by
    rintro ((_ | _) | i) <;> simp [B, strVal]
  have h1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have heq : ∀ x y, strVal xs x = strVal xs y ↔ strVal ys x = strVal ys y := fun x y => by
    have hxy := h.2.1 x y; simp only [gapClose_iff] at hxy; omega
  have hlt : ∀ x y, strVal xs x < strVal xs y ↔ strVal ys x < strVal ys y := fun x y => by
    have hxy := h.2.1 x y; simp only [gapClose_iff] at hxy; omega
  have ha_eq : ∀ x, (A.eval x = a₀) ↔ (B.eval x = b₀) := by
    intro x
    rcases x with (_ | _) | i
    · simp only [A, B, eval_stringStruct_min, Fin.ext_iff]; omega
    · simp only [A, B, eval_stringStruct_max, Fin.ext_iff]; omega
    · simp only [A, B, PebbledStructure.eval_inr]; exact h.1 i
  refine ⟨fun x y => ?_, fun {l} R f => ?_⟩
  · rw [← Fin.val_eq_val, ← Fin.val_eq_val, heval1, heval1, heval2, heval2]
    have hx1 := strVal_bounds hn xs x; have hy1 := strVal_bounds hn xs y
    have hx2 := strVal_bounds hn ys x; have hy2 := strVal_bounds hn ys y
    have := heq x y
    omega
  · cases l with
    | zero => exact R.elim
    | succ l =>
      cases l with
      | zero =>
        change (strWithOne a₀ _ = true) ↔ (strWithOne b₀ _ = true)
        simp only [strWithOne, decide_eq_true_eq, Function.comp_apply]
        exact ha_eq (f 0)
      | succ l =>
        cases l with
        | zero =>
          change _ < _ ↔ _ < _
          rw [Fin.lt_def, Fin.lt_def]
          simp only [Function.comp_apply, heval1, heval2]
          have hx0 := strVal_bounds hn xs (f 0); have hx1 := strVal_bounds hn xs (f 1)
          have hy0 := strVal_bounds hn ys (f 0); have hy1 := strVal_bounds hn ys (f 1)
          have := hlt (f 0) (f 1)
          omega
        | succ _ => exact R.elim

private local instance instFintypeTauStringConstants : Fintype tauString.Constants :=
  inferInstanceAs (Fintype OrdConst)

private def strOptVal {n k : ℕ} (a₀ : Fin n) (xs : Fin k → Fin n) :
    Option (tauString.Constants ⊕ Fin k) → ℤ
  | none => a₀.val
  | some p => strVal xs p

private theorem strOptVal_none {n k : ℕ} (a₀ : Fin n) (xs : Fin k → Fin n) :
    strOptVal a₀ xs none = a₀.val := rfl

private theorem strOptVal_some {n k : ℕ} (a₀ : Fin n) (xs : Fin k → Fin n)
    (p : tauString.Constants ⊕ Fin k) :
    strOptVal a₀ xs (some p) = strVal xs p := rfl

private theorem StrGood.forth {n k r : ℕ} (hn : 1 ≤ n) {a₀ b₀ : Fin n}
    (ha₀ : 0 < a₀.val ∧ a₀.val < n - 1) (hb₀ : 0 < b₀.val ∧ b₀.val < n - 1)
    {xs ys : Fin k → Fin n} (h : StrGood (r + 1) a₀ b₀ xs ys) (c : Fin n) :
    ∃ d : Fin n, StrGood r a₀ b₀ (Fin.snoc xs c) (Fin.snoc ys d) := by
  have hP : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have h2_pq : ∀ p q,
      GapClose (2 * 2 ^ r) (strVal xs q - strVal xs p) (strVal ys q - strVal ys p) :=
    fun p q => by simpa only [pow_succ, mul_comm] using h.2.1 p q
  have hgap1_a : ∀ p, GapClose 1 (strVal xs p - a₀.val) (strVal ys p - b₀.val) := by
    have h2r_1 : (1 : ℤ) ≤ 2 ^ (r + 1) - 1 := by
      have : (2 : ℤ) ^ 1 ≤ 2 ^ (r + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact fun p => (h.2.2.gap_m1 (by omega) p).mono h2r_1
  have snoc_peb : ∀ (d : Fin n), (c = a₀ ↔ d = b₀) →
      (∀ p, GapClose (2 ^ r) ((c.val : ℤ) - strVal xs p) ((d.val : ℤ) - strVal ys p)) →
      SideGood r a₀ b₀ (Fin.snoc xs c) (Fin.snoc ys d) →
      StrGood r a₀ b₀ (Fin.snoc xs c) (Fin.snoc ys d) := by
    intro d hcd hnew_p hside
    refine ⟨fun i => ?_, fun p q => ?_, hside⟩
    · induction i using Fin.lastCases with
      | last => simpa using hcd
      | cast j => simpa using h.1 j
    · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl <;>
        rcases eq_liftStrIdx_or_last q with ⟨q, rfl⟩ | rfl <;>
        simp only [strVal_snoc_lift, strVal_snoc_last]
      · exact (h.2.1 p q).mono
          (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
      · exact hnew_p p
      · have := (hnew_p q).neg; rwa [neg_sub, neg_sub] at this
      · simp
  by_cases hc_a : c = a₀
  · subst hc_a
    refine ⟨b₀, snoc_peb b₀ (by simp) (fun p => ?_) ?_⟩
    · have hgap := h.2.2.gap_m1 (by omega) p
      have hneg := hgap.neg
      rw [neg_sub, neg_sub] at hneg
      rcases eq_or_ne r 0 with rfl | hr1
      · simpa using hneg.mono (by norm_num)
      · have hle : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) - 1 := by
          have h2 : (2 : ℤ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
          have h1 : (2 : ℤ) ^ 1 ≤ 2 ^ r := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ r)
          omega
        exact hneg.mono hle
    · rcases eq_or_ne r 0 with rfl | hr1
      · exact .inl rfl
      · refine .inr (.inl fun p => ?_)
        rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
        · simp only [strVal_snoc_lift]
          have hle : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) - 1 := by
            have h2 : (2 : ℤ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
            have h1 : (2 : ℤ) ^ 1 ≤ 2 ^ r := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ r)
            omega
          exact (h.2.2.gap_m1 (by omega) p).mono hle
        · simp only [strVal_snoc_last]; simp
  · by_cases hx : ∃ p : tauString.Constants ⊕ Fin k, strVal xs p = c.val
    · obtain ⟨p₀, hp₀⟩ := hx
      have hbd := strVal_bounds hn ys p₀
      let d : Fin n := ⟨(strVal ys p₀).toNat, by omega⟩
      have hd : (d.val : ℤ) = strVal ys p₀ := by dsimp [d]; omega
      have hne_db : d ≠ b₀ := by
        intro heq
        have hdb : strVal ys p₀ = b₀.val := by rw [← hd, heq]
        have h1 := hgap1_a p₀
        simp only [gapClose_iff] at h1
        have hca : (c.val : ℤ) ≠ a₀.val := fun hc => hc_a (Fin.ext (by omega))
        omega
      refine ⟨d, snoc_peb d (by simp [hc_a, hne_db]) (fun p => ?_) ?_⟩
      · have h1 := h2_pq p p₀
        rw [hd, ← hp₀]
        simp only [gapClose_iff] at h1 ⊢
        omega
      · rcases eq_or_ne r 0 with rfl | hr1
        · exact .inl rfl
        · have hcp : (c.val : ℤ) - a₀.val = strVal xs p₀ - a₀.val := by rw [hp₀]
          have hdp : (d.val : ℤ) - b₀.val = strVal ys p₀ - b₀.val := by rw [hd]
          rcases h.2.2 with hzero | hex | ⟨_, hne, hL | hR⟩
          · exact False.elim (by omega)
          · refine .inr (.inl fun p => ?_)
            rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
            · simp only [strVal_snoc_lift]
              exact (hex p).mono
                (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
            · simp only [strVal_snoc_last, hcp, hdp]
              exact (hex p₀).mono
                (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
          · refine .inr (.inr ⟨by omega, fun i => ?_, .inl ⟨fun p => ?_, fun p hp => ?_⟩⟩)
            · induction i using Fin.lastCases with
              | last => simpa using hc_a
              | cast j => simpa using hne j
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift]
                exact (hL.1 p).mono (by
                  have hpow : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                  omega)
              · simp only [strVal_snoc_last, hcp, hdp]
                exact (hL.1 p₀).mono (by
                  have hpow : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                  omega)
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift] at hp ⊢
                have h2 := hL.2 p hp
                have hpow : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                omega
              · simp only [strVal_snoc_last] at hp ⊢
                rw [← hp₀] at hp ⊢
                rw [hd]
                have h2 := hL.2 p₀ hp
                have hpow : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                omega
          · refine .inr (.inr ⟨by omega, fun i => ?_, .inr ⟨fun p => ?_, fun p hp => ?_⟩⟩)
            · induction i using Fin.lastCases with
              | last => simpa using hc_a
              | cast j => simpa using hne j
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift]
                exact (hR.1 p).mono (by
                  have hpow : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                  omega)
              · simp only [strVal_snoc_last, hcp, hdp]
                exact (hR.1 p₀).mono (by
                  have hpow : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                  omega)
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift] at hp ⊢
                have h2 := hR.2 p hp
                have hpow : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                omega
              · simp only [strVal_snoc_last] at hp ⊢
                rw [← hp₀] at hp ⊢
                rw [hd]
                have h2 := hR.2 p₀ hp
                have hpow : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                omega
    · simp only [not_exists] at hx
      have hmin_lt : strVal xs (.inl .min) < c.val := by
        have hne := hx (.inl .min); simp only [strVal] at hne ⊢; omega
      have hmax_gt : (c.val : ℤ) < strVal xs (.inl .max) := by
        have hne := hx (.inl .max); simp only [strVal] at hne ⊢; omega
      rcases eq_or_ne r 0 with rfl | hr1
      · classical
        obtain ⟨pl, hmem_l, hmax⟩ := Finset.exists_max_image
          ((Finset.univ : Finset (tauString.Constants ⊕ Fin k)).filter fun p =>
            strVal xs p < c.val)
          (strVal xs) ⟨.inl .min, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin_lt⟩⟩
        obtain ⟨pr, hmem_r, hmin⟩ := Finset.exists_min_image
          ((Finset.univ : Finset (tauString.Constants ⊕ Fin k)).filter fun p =>
            (c.val : ℤ) < strVal xs p)
          (strVal xs) ⟨.inl .max, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmax_gt⟩⟩
        have hpl := (Finset.mem_filter.1 hmem_l).2
        have hpr := (Finset.mem_filter.1 hmem_r).2
        have hG : GapClose 2 (strVal xs pr - strVal xs pl) (strVal ys pr - strVal ys pl) := by
          simpa using h2_pq pl pr
        have hbd_yl := strVal_bounds hn ys pl
        have hbd_yr := strVal_bounds hn ys pr
        have hy_gap2 : 2 ≤ strVal ys pr - strVal ys pl := by
          simp only [gapClose_iff] at hG; omega
        have hex_d : ∃ d : Fin n, d ≠ b₀ ∧
            strVal ys pl < (d.val : ℤ) ∧ (d.val : ℤ) < strVal ys pr := by
          by_cases ha_in : strVal xs pl < a₀.val ∧ (a₀.val : ℤ) < strVal xs pr
          · have hxs3 : 3 ≤ strVal xs pr - strVal xs pl := by
              have hca : (c.val : ℤ) ≠ a₀.val := fun h => hc_a (Fin.ext (by omega))
              omega
            have hys3 : 3 ≤ strVal ys pr - strVal ys pl := by
              rcases h.2.2 with hzero | hex | ⟨_, _, hL | hR⟩
              · exact False.elim (by omega)
              · have hl := hex pl; have hr := hex pr
                simp only [gapClose_iff] at hl hr; norm_num at hl hr; omega
              · have hl := hgap1_a pl; have hr := hL.2 pr ha_in.2
                simp only [gapClose_iff] at hl; omega
              · have hl := hR.2 pl ha_in.1; have hr := hgap1_a pr
                simp only [gapClose_iff] at hr; omega
            by_cases h1b : (strVal ys pl + 1).toNat = b₀.val
            · refine ⟨⟨(strVal ys pl + 2).toNat, by omega⟩, ?_, ?_, ?_⟩
              · intro hdb
                have hv := congrArg Fin.val hdb
                dsimp only at hv; omega
              · dsimp only; omega
              · dsimp only; omega
            · refine ⟨⟨(strVal ys pl + 1).toNat, by omega⟩, ?_, ?_, ?_⟩
              · intro hdb
                apply h1b
                exact congrArg Fin.val hdb
              · dsimp only; omega
              · dsimp only; omega
          · have hb_notin : ¬ (strVal ys pl < b₀.val ∧ (b₀.val : ℤ) < strVal ys pr) := by
              have hl := hgap1_a pl; have hr := hgap1_a pr
              simp only [gapClose_iff] at hl hr
              omega
            refine ⟨⟨(strVal ys pl + 1).toNat, by omega⟩, ?_, ?_, ?_⟩
            · intro hdb
              have hv := congrArg Fin.val hdb
              dsimp only at hv
              apply hb_notin
              omega
            · dsimp only; omega
            · dsimp only; omega
        obtain ⟨d, hne_db, hdl, hdr⟩ := hex_d
        refine ⟨d, snoc_peb d (by simp [hc_a, hne_db]) (fun p => ?_) (.inl rfl)⟩
        rcases lt_or_gt_of_ne (hx p) with hlt | hgt
        · have hle := hmax p (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
          have hpeb := h2_pq p pl
          simp only [gapClose_iff] at hpeb ⊢; omega
        · have hle := hmin p (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩)
          have hpeb := h2_pq pr p
          simp only [gapClose_iff] at hpeb ⊢; omega
      · have hr1' : 1 ≤ r := by omega
        have hP2 : (2 : ℤ) ≤ 2 ^ r := by
          have : (2 : ℤ) ^ 1 ≤ 2 ^ r := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hr1'
          omega
        have h2pow : (2 : ℤ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
        have h2r_m1 : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) - 1 := by omega
        classical
        obtain ⟨ol, hmem_l, hmax⟩ := Finset.exists_max_image
          ((Finset.univ : Finset (Option (tauString.Constants ⊕ Fin k))).filter fun o =>
            strOptVal a₀ xs o < c.val)
          (strOptVal a₀ xs)
          ⟨some (.inl .min), Finset.mem_filter.2 ⟨Finset.mem_univ _, hmin_lt⟩⟩
        obtain ⟨or_, hmem_r, hmin⟩ := Finset.exists_min_image
          ((Finset.univ : Finset (Option (tauString.Constants ⊕ Fin k))).filter fun o =>
            (c.val : ℤ) < strOptVal a₀ xs o)
          (strOptVal a₀ xs)
          ⟨some (.inl .max), Finset.mem_filter.2 ⟨Finset.mem_univ _, hmax_gt⟩⟩
        have hol := (Finset.mem_filter.1 hmem_l).2
        have hor := (Finset.mem_filter.1 hmem_r).2
        rcases ol with _ | pl <;> rcases or_ with _ | pr
        · rw [strOptVal_none] at hol hor; omega
        · rw [strOptVal_none] at hol hmax
          rw [strOptVal_some] at hor hmin
          have ha_lt_c : (a₀.val : ℤ) < c.val := hol
          have hc_lt_pr : (c.val : ℤ) < strVal xs pr := hor
          have ha_lt_pr : (a₀.val : ℤ) < strVal xs pr := by omega
          have hmin_pr : ∀ p, (a₀.val : ℤ) < strVal xs p → strVal xs pr ≤ strVal xs p := by
            intro p hp
            have hcp : (c.val : ℤ) < strVal xs p := by
              by_contra hnc
              by_cases hlt : strVal xs p < c.val
              · have hle := hmax (some p)
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [strOptVal_some] using hlt⟩)
                rw [strOptVal_some] at hle; omega
              · exact hx p (by omega)
            have hle := hmin (some p)
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [strOptVal_some] using hcp⟩)
            rwa [strOptVal_some] at hle
          have hbd_pr := strVal_bounds hn ys pr
          rcases h.2.2 with hzero | hex | ⟨_, hne, hL | hR⟩
          · exact False.elim (by omega)
          · have hG : GapClose (2 * 2 ^ r) (strVal xs pr - a₀.val) (strVal ys pr - b₀.val) := by
              simpa only [pow_succ, mul_comm] using hex pr
            have hHpos : 0 < strVal ys pr - b₀.val := by simp only [gapClose_iff] at hG; omega
            obtain ⟨v, hv0, hvH, hv1, hv2⟩ := GapClose.split (u := (c.val : ℤ) - a₀.val)
              hP hHpos hG (by omega) (by omega)
            let d : Fin n := ⟨(b₀.val + v).toNat, by omega⟩
            have hd : (d.val : ℤ) = b₀.val + v := by dsimp [d]; omega
            have hne_db : d ≠ b₀ := fun heq => by have := congrArg Fin.val heq; omega
            refine ⟨d, snoc_peb d (by simp [hc_a, hne_db]) (fun p => ?_) (.inr (.inl fun p => ?_))⟩
            · rcases lt_trichotomy (strVal xs p) a₀.val with hp_lt | hp_eq | hp_gt
              · have hpa : GapClose (2 ^ r) (strVal xs p - a₀.val) (strVal ys p - b₀.val) :=
                  (hex p).mono
                    (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
                simp only [gapClose_iff] at hpa hv1 ⊢; rw [hd]; omega
              · have hpy : strVal ys p = b₀.val := by
                  have hep := hex p
                  have hpow1 : (1 : ℤ) ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
                  simp only [gapClose_iff] at hep; omega
                rw [hp_eq, hpy, hd]
                simp only [gapClose_iff] at hv1 ⊢; omega
              · have hle := hmin_pr p hp_gt
                have hprp := h2_pq pr p
                simp only [gapClose_iff] at hprp hv2 ⊢; omega
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift]
                exact (hex p).mono
                  (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
              · simp only [strVal_snoc_last, hd]; simpa using hv1
          · have hne_xs : ∀ p, strVal xs p ≠ a₀.val := fun p => by
              rcases p with (_ | _) | i
              · simp only [strVal]; omega
              · simp only [strVal]; omega
              · simp only [strVal]; exact fun heq => hne i (Fin.ext (by omega))
            have h2_pr := hL.2 pr ha_lt_pr
            rw [h2pow] at h2_pr
            have hG : GapClose (2 * 2 ^ r) (strVal xs pr - a₀.val) (strVal ys pr - b₀.val) := by
              simp only [gapClose_iff]; right; left; constructor <;> omega
            have hHpos : 0 < strVal ys pr - b₀.val := by omega
            obtain ⟨v, hv0, hvH, hv1, hv2⟩ := GapClose.split (u := (c.val : ℤ) - a₀.val)
              hP hHpos hG (by omega) (by omega)
            let d : Fin n := ⟨(b₀.val + v).toNat, by omega⟩
            have hd : (d.val : ℤ) = b₀.val + v := by dsimp [d]; omega
            have hne_db : d ≠ b₀ := fun heq => by have := congrArg Fin.val heq; omega
            refine ⟨d, snoc_peb d (by simp [hc_a, hne_db]) (fun p => ?_) (.inr (.inl fun p => ?_))⟩
            · rcases lt_or_gt_of_ne (hne_xs p) with hp_lt | hp_gt
              · have hpa := (hL.1 p).mono h2r_m1
                simp only [gapClose_iff] at hpa hv1 ⊢; omega
              · have hle := hmin_pr p hp_gt
                have hprp := h2_pq pr p
                simp only [gapClose_iff] at hprp hv2 ⊢; omega
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift]
                exact (hL.1 p).mono h2r_m1
              · simp only [strVal_snoc_last, hd]; simpa using hv1
          · have hne_xs : ∀ p, strVal xs p ≠ a₀.val := fun p => by
              rcases p with (_ | _) | i
              · simp only [strVal]; omega
              · simp only [strVal]; omega
              · simp only [strVal]; exact fun heq => hne i (Fin.ext (by omega))
            have hG : GapClose (2 * 2 ^ r - 1) (strVal xs pr - a₀.val) (strVal ys pr - b₀.val) := by
              simpa only [pow_succ, mul_comm] using hR.1 pr
            obtain ⟨v, hv0, hvH, hv1, hv2⟩ := GapClose.split_asym hP2 hG
              (u := (c.val : ℤ) - a₀.val) (by omega) (by omega)
            let d : Fin n := ⟨(b₀.val + v).toNat, by omega⟩
            have hd : (d.val : ℤ) = b₀.val + v := by dsimp [d]; omega
            have hne_db : d ≠ b₀ := fun heq => by have := congrArg Fin.val heq; omega
            refine ⟨d, snoc_peb d (by simp [hc_a, hne_db]) (fun p => ?_)
                (.inr (.inr ⟨hr1', fun i => ?_, .inr ⟨fun p => ?_, fun p hp => ?_⟩⟩))⟩
            · rcases lt_or_gt_of_ne (hne_xs p) with hp_lt | hp_gt
              · have hpa := hR.2 p hp_lt
                rw [h2pow] at hpa
                simp only [gapClose_iff]; right; left; rw [hd]; constructor <;> omega
              · have hle := hmin_pr p hp_gt
                have hprp := h2_pq pr p
                simp only [gapClose_iff] at hprp hv2 ⊢; rw [hd]; omega
            · induction i using Fin.lastCases with
              | last => simpa using hc_a
              | cast j => simpa using hne j
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift]
                have hpow2 : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                exact (hR.1 p).mono (by omega)
              · simp only [strVal_snoc_last, hd]; simpa using hv1
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift] at hp ⊢
                have hpow2 : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                have := hR.2 p hp; omega
              · simp only [strVal_snoc_last] at hp; omega
        · rw [strOptVal_some] at hol hmax
          rw [strOptVal_none] at hor hmin
          have hpl_lt_c : strVal xs pl < c.val := hol
          have hc_lt_a : (c.val : ℤ) < a₀.val := hor
          have hpl_lt_a : strVal xs pl < a₀.val := by omega
          have hmax_pl : ∀ p, strVal xs p < a₀.val → strVal xs p ≤ strVal xs pl := by
            intro p hp
            have hpc : strVal xs p < c.val := by
              by_contra hnc
              have hne_x := hx p
              have hle := hmin (some p)
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [strOptVal_some]; omega⟩)
              rw [strOptVal_some] at hle; omega
            have hle := hmax (some p)
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [strOptVal_some] using hpc⟩)
            rwa [strOptVal_some] at hle
          have hbd_pl := strVal_bounds hn ys pl
          rcases h.2.2 with hzero | hex | ⟨_, hne, hL | hR⟩
          · exact False.elim (by omega)
          · have hG : GapClose (2 * 2 ^ r) (a₀.val - strVal xs pl) (b₀.val - strVal ys pl) := by
              have hneg := (hex pl).neg
              rw [neg_sub, neg_sub] at hneg
              simpa only [pow_succ, mul_comm] using hneg
            have hHpos : 0 < b₀.val - strVal ys pl := by simp only [gapClose_iff] at hG; omega
            obtain ⟨v, hv0, hvH, hv1, hv2⟩ := GapClose.split (u := (a₀.val : ℤ) - c.val)
              hP hHpos hG (by omega) (by omega)
            let d : Fin n := ⟨(b₀.val - v).toNat, by omega⟩
            have hd : (d.val : ℤ) = b₀.val - v := by dsimp [d]; omega
            have hne_db : d ≠ b₀ := fun heq => by have := congrArg Fin.val heq; omega
            refine ⟨d, snoc_peb d (by simp [hc_a, hne_db]) (fun p => ?_) (.inr (.inl fun p => ?_))⟩
            · rcases lt_trichotomy (strVal xs p) a₀.val with hp_lt | hp_eq | hp_gt
              · have hle := hmax_pl p hp_lt
                have hppl := h2_pq p pl
                simp only [gapClose_iff] at hppl hv2 ⊢; omega
              · have hpy : strVal ys p = b₀.val := by
                  have hep := hex p
                  have hpow1 : (1 : ℤ) ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
                  simp only [gapClose_iff] at hep; omega
                rw [hp_eq, hpy, hd]
                simp only [gapClose_iff] at hv1 ⊢; omega
              · have hpa : GapClose (2 ^ r) (strVal xs p - a₀.val) (strVal ys p - b₀.val) :=
                  (hex p).mono
                    (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
                simp only [gapClose_iff] at hpa hv1 ⊢; rw [hd]; omega
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift]
                exact (hex p).mono
                  (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
              · simp only [strVal_snoc_last, hd]
                have hneg := hv1.neg; rw [neg_sub] at hneg
                simpa only [sub_sub_cancel_left] using hneg
          · have hne_xs : ∀ p, strVal xs p ≠ a₀.val := fun p => by
              rcases p with (_ | _) | i
              · simp only [strVal]; omega
              · simp only [strVal]; omega
              · simp only [strVal]; exact fun heq => hne i (Fin.ext (by omega))
            have hG : GapClose (2 * 2 ^ r - 1) (a₀.val - strVal xs pl) (b₀.val - strVal ys pl) := by
              have hneg := (hL.1 pl).neg
              rw [neg_sub, neg_sub] at hneg
              simpa only [pow_succ, mul_comm] using hneg
            obtain ⟨v, hv0, hvH, hv1, hv2⟩ := GapClose.split_asym hP2 hG
              (u := (a₀.val : ℤ) - c.val) (by omega) (by omega)
            let d : Fin n := ⟨(b₀.val - v).toNat, by omega⟩
            have hd : (d.val : ℤ) = b₀.val - v := by dsimp [d]; omega
            have hne_db : d ≠ b₀ := fun heq => by have := congrArg Fin.val heq; omega
            refine ⟨d, snoc_peb d (by simp [hc_a, hne_db]) (fun p => ?_)
                (.inr (.inr ⟨hr1', fun i => ?_, .inl ⟨fun p => ?_, fun p hp => ?_⟩⟩))⟩
            · rcases lt_or_gt_of_ne (hne_xs p) with hp_lt | hp_gt
              · have hle := hmax_pl p hp_lt
                have hppl := h2_pq p pl
                simp only [gapClose_iff] at hppl hv2 ⊢; rw [hd]; omega
              · have hpa := hL.2 p hp_gt
                rw [h2pow] at hpa
                simp only [gapClose_iff]; right; right; rw [hd]; constructor <;> omega
            · induction i using Fin.lastCases with
              | last => simpa using hc_a
              | cast j => simpa using hne j
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift]
                have hpow2 : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                exact (hL.1 p).mono (by omega)
              · simp only [strVal_snoc_last, hd]
                have hneg := hv1.neg; rw [neg_sub] at hneg
                simpa only [sub_sub_cancel_left] using hneg
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift] at hp ⊢
                have hpow2 : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                have := hL.2 p hp; omega
              · simp only [strVal_snoc_last] at hp; omega
          · have hne_xs : ∀ p, strVal xs p ≠ a₀.val := fun p => by
              rcases p with (_ | _) | i
              · simp only [strVal]; omega
              · simp only [strVal]; omega
              · simp only [strVal]; exact fun heq => hne i (Fin.ext (by omega))
            have h2_pl := hR.2 pl hpl_lt_a
            rw [h2pow] at h2_pl
            have hG : GapClose (2 * 2 ^ r) (a₀.val - strVal xs pl) (b₀.val - strVal ys pl) := by
              simp only [gapClose_iff]; right; left; constructor <;> omega
            have hHpos : 0 < b₀.val - strVal ys pl := by omega
            obtain ⟨v, hv0, hvH, hv1, hv2⟩ := GapClose.split (u := (a₀.val : ℤ) - c.val)
              hP hHpos hG (by omega) (by omega)
            let d : Fin n := ⟨(b₀.val - v).toNat, by omega⟩
            have hd : (d.val : ℤ) = b₀.val - v := by dsimp [d]; omega
            have hne_db : d ≠ b₀ := fun heq => by have := congrArg Fin.val heq; omega
            refine ⟨d, snoc_peb d (by simp [hc_a, hne_db]) (fun p => ?_) (.inr (.inl fun p => ?_))⟩
            · rcases lt_or_gt_of_ne (hne_xs p) with hp_lt | hp_gt
              · have hle := hmax_pl p hp_lt
                have hppl := h2_pq p pl
                simp only [gapClose_iff] at hppl hv2 ⊢; omega
              · have hpa := (hR.1 p).mono h2r_m1
                simp only [gapClose_iff] at hpa hv1 ⊢; omega
            · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift]
                exact (hR.1 p).mono h2r_m1
              · simp only [strVal_snoc_last, hd]
                have hneg := hv1.neg; rw [neg_sub] at hneg
                simpa only [sub_sub_cancel_left] using hneg
        · rw [strOptVal_some] at hol hor hmax hmin
          have hG : GapClose (2 * 2 ^ r) (strVal xs pr - strVal xs pl)
              (strVal ys pr - strVal ys pl) := h2_pq pl pr
          have hHpos : 0 < strVal ys pr - strVal ys pl := by simp only [gapClose_iff] at hG; omega
          obtain ⟨v, hv0, hvH, hv1, hv2⟩ := GapClose.split (u := (c.val : ℤ) - strVal xs pl)
            hP hHpos hG (by omega) (by omega)
          have hbd_pl := strVal_bounds hn ys pl
          have hbd_pr := strVal_bounds hn ys pr
          let d : Fin n := ⟨(strVal ys pl + v).toNat, by omega⟩
          have hd : (d.val : ℤ) = strVal ys pl + v := by dsimp [d]; omega
          have ha_out : (a₀.val : ℤ) ≤ strVal xs pl ∨ strVal xs pr ≤ a₀.val := by
            by_cases hlt : (a₀.val : ℤ) < c.val
            · have hle := hmax none
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [strOptVal_none] using hlt⟩)
              rw [strOptVal_none] at hle; exact .inl hle
            · have hgt : (c.val : ℤ) < a₀.val := by
                have : (a₀.val : ℤ) ≠ c.val := fun hc => hc_a (Fin.ext (by omega))
                omega
              have hle := hmin none
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [strOptVal_none] using hgt⟩)
              rw [strOptVal_none] at hle; exact .inr hle
          have hne_db : d ≠ b₀ := by
            intro heq
            rcases ha_out with hle | hle
            · have h1 := hgap1_a pl; simp only [gapClose_iff] at h1; omega
            · have h1 := hgap1_a pr; simp only [gapClose_iff] at h1; omega
          refine ⟨d, snoc_peb d (by simp [hc_a, hne_db]) (fun p => ?_) ?_⟩
          · rcases lt_or_gt_of_ne (hx p) with hlt | hgt
            · have hle := hmax (some p)
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [strOptVal_some] using hlt⟩)
              rw [strOptVal_some] at hle
              have hppl := h2_pq p pl
              simp only [gapClose_iff] at hppl hv1 ⊢; rw [hd]; omega
            · have hle := hmin (some p)
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [strOptVal_some] using hgt⟩)
              rw [strOptVal_some] at hle
              have hprp := h2_pq pr p
              simp only [gapClose_iff] at hprp hv2 ⊢; rw [hd]; omega
          · rcases h.2.2 with hzero | hex | ⟨_, hne, hL | hR⟩
            · exact False.elim (by omega)
            · refine .inr (.inl fun p => ?_)
              rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
              · simp only [strVal_snoc_lift]
                exact (hex p).mono
                  (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r))
              · simp only [strVal_snoc_last, hd]
                rcases ha_out with hle | hle
                · have hpl := hex pl
                  simp only [gapClose_iff] at hpl hv1 ⊢; omega
                · have hpr := hex pr
                  simp only [gapClose_iff] at hpr hv2 ⊢; omega
            · have hne_pl : strVal xs pl ≠ a₀.val := by
                rcases pl with (_ | _) | i
                · simp only [strVal]; omega
                · simp only [strVal]; omega
                · simp only [strVal]; exact fun heq => hne i (Fin.ext (by omega))
              have hne_pr : strVal xs pr ≠ a₀.val := by
                rcases pr with (_ | _) | i
                · simp only [strVal]; omega
                · simp only [strVal]; omega
                · simp only [strVal]; exact fun heq => hne i (Fin.ext (by omega))
              refine .inr (.inr ⟨hr1', fun i => ?_, .inl ⟨fun p => ?_, fun p hp => ?_⟩⟩)
              · induction i using Fin.lastCases with
                | last => simpa using hc_a
                | cast j => simpa using hne j
              · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
                · simp only [strVal_snoc_lift]
                  have hpow2 : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                  exact (hL.1 p).mono (by omega)
                · simp only [strVal_snoc_last, hd]
                  rcases ha_out with hle | hle
                  · have h2 := hL.2 pl (by omega)
                    rw [h2pow] at h2
                    simp only [gapClose_iff]; right; left; constructor <;> omega
                  · have hpr := hL.1 pr
                    simp only [gapClose_iff] at hpr hv2 ⊢; omega
              · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
                · simp only [strVal_snoc_lift] at hp ⊢
                  have h2 := hL.2 p hp
                  have hpow2 : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                  omega
                · simp only [strVal_snoc_last] at hp ⊢
                  rw [hd]
                  rcases ha_out with hle | hle
                  · have h2 := hL.2 pl (by omega)
                    rw [h2pow] at h2
                    omega
                  · omega
            · have hne_pl : strVal xs pl ≠ a₀.val := by
                rcases pl with (_ | _) | i
                · simp only [strVal]; omega
                · simp only [strVal]; omega
                · simp only [strVal]; exact fun heq => hne i (Fin.ext (by omega))
              have hne_pr : strVal xs pr ≠ a₀.val := by
                rcases pr with (_ | _) | i
                · simp only [strVal]; omega
                · simp only [strVal]; omega
                · simp only [strVal]; exact fun heq => hne i (Fin.ext (by omega))
              refine .inr (.inr ⟨hr1', fun i => ?_, .inr ⟨fun p => ?_, fun p hp => ?_⟩⟩)
              · induction i using Fin.lastCases with
                | last => simpa using hc_a
                | cast j => simpa using hne j
              · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
                · simp only [strVal_snoc_lift]
                  have hpow2 : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                  exact (hR.1 p).mono (by omega)
                · simp only [strVal_snoc_last, hd]
                  rcases ha_out with hle | hle
                  · have hpl := hR.1 pl
                    simp only [gapClose_iff] at hpl hv1 ⊢; omega
                  · have h2 := hR.2 pr (by omega)
                    rw [h2pow] at h2
                    simp only [gapClose_iff]; right; right; constructor <;> omega
              · rcases eq_liftStrIdx_or_last p with ⟨p, rfl⟩ | rfl
                · simp only [strVal_snoc_lift] at hp ⊢
                  have h2 := hR.2 p hp
                  have hpow2 : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) := by
                    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
                  omega
                · simp only [strVal_snoc_last] at hp ⊢
                  rw [hd]
                  rcases ha_out with hle | hle
                  · omega
                  · have h2 := hR.2 pr (by omega)
                    rw [h2pow] at h2
                    omega

private theorem StrGood.back {n k r : ℕ} (hn : 1 ≤ n) {a₀ b₀ : Fin n}
    (ha₀ : 0 < a₀.val ∧ a₀.val < n - 1) (hb₀ : 0 < b₀.val ∧ b₀.val < n - 1)
    {xs ys : Fin k → Fin n} (h : StrGood (r + 1) a₀ b₀ xs ys) (d : Fin n) :
    ∃ c : Fin n, StrGood r a₀ b₀ (Fin.snoc xs c) (Fin.snoc ys d) :=
  (h.symm.forth hn hb₀ ha₀ d).imp fun _ hc => hc.symm

private theorem StrGood.realize_iff {n : ℕ} (hn : 1 ≤ n) {a₀ b₀ : Fin n}
    (ha₀ : 0 < a₀.val ∧ a₀.val < n - 1) (hb₀ : 0 < b₀.val ∧ b₀.val < n - 1) :
    ∀ {k r : ℕ} {xs ys : Fin k → Fin n},
      StrGood r a₀ b₀ xs ys → ∀ {φ : tauString.BoundedFormula Empty k},
        Cslib.Logic.FO.quantifierRank φ ≤ r →
        (@BoundedFormula.Realize tauString (Fin n) (stringStruct hn (strWithOne a₀)) Empty k
          φ default xs ↔
         @BoundedFormula.Realize tauString (Fin n) (stringStruct hn (strWithOne b₀)) Empty k
          φ default ys)
  | _, _, _, _, _, .falsum, _ => Iff.rfl
  | _, _, _, _, h, .equal t₁ t₂, _ =>
      (h.isMatchingPair hn ha₀ hb₀).realize_iff_of_isQF hasNoPositiveArityFunctions_tauString
        (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
  | _, _, _, _, h, .rel R ts, _ =>
      (h.isMatchingPair hn ha₀ hb₀).realize_iff_of_isQF hasNoPositiveArityFunctions_tauString
        (BoundedFormula.IsAtomic.rel R ts).isQF
  | _, _, _, _, h, .imp φ ψ, hqr => by
      rw [Cslib.Logic.FO.quantifierRank_imp, max_le_iff] at hqr
      exact imp_congr (h.realize_iff hn ha₀ hb₀ hqr.1) (h.realize_iff hn ha₀ hb₀ hqr.2)
  | _, r, _, _, h, .all φ, hqr => by
      rw [Cslib.Logic.FO.quantifierRank_all] at hqr
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      simp only [BoundedFormula.realize_all]
      constructor
      · intro hA d
        obtain ⟨c, hc⟩ := h.back hn ha₀ hb₀ d
        exact (hc.realize_iff hn ha₀ hb₀ (by omega)).1 (hA c)
      · intro hB c
        obtain ⟨d, hd⟩ := h.forth hn ha₀ hb₀ c
        exact (hd.realize_iff hn ha₀ hb₀ (by omega)).2 (hB d)

private theorem strGood_step1 {n r : ℕ} (hn : 8 ≤ n) (hr : 1 ≤ r) (hr_bd : r + 2 ≤ Nat.log 2 n)
    (c : Fin n) :
    let a₀ : Fin n := ⟨2 ^ (Nat.log 2 n - 1) - 1, by
      have hp : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h2 : 2 ^ (Nat.log 2 n - 1) ≤ 2 ^ Nat.log 2 n :=
        Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      omega⟩
    let b₀ : Fin n := ⟨2 ^ (Nat.log 2 n - 1), by
      have hp : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hk : 3 ≤ Nat.log 2 n := by
        rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
      have : 2 * 2 ^ (Nat.log 2 n - 1) = 2 ^ Nat.log 2 n := by
        rw [← pow_succ']; congr 1; omega
      omega⟩
    ∃ d : Fin n, StrGood r a₀ b₀ ![c] ![d] := by
  intro a₀ b₀
  have ha_val : a₀.val = 2 ^ (Nat.log 2 n - 1) - 1 := rfl
  have hb_val : b₀.val = 2 ^ (Nat.log 2 n - 1) := rfl
  have hlog3 : 3 ≤ Nat.log 2 n := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
  have hpow_n : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow_split : 2 * 2 ^ (Nat.log 2 n - 1) = 2 ^ Nat.log 2 n := by
    rw [← pow_succ']; congr 1; omega
  have hP2 : (2 : ℤ) ≤ 2 ^ r := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ r := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hr
  have h2Pr : (2 : ℤ) ^ (r + 1) ≤ 2 ^ (Nat.log 2 n - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPr2 : 2 * (2 ^ r : ℤ) ≤ 2 ^ (Nat.log 2 n - 1) := by
    simpa only [pow_succ, mul_comm] using h2Pr
  have h4_le_b : 4 ≤ b₀.val := by
    rw [hb_val]
    have : 2 ^ 2 ≤ 2 ^ (Nat.log 2 n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ha_pos : 0 < a₀.val := by omega
  have hb_twice_nat : 2 * b₀.val ≤ n := by rw [hb_val, hpow_split]; exact hpow_n
  have hb_twice : (2 : ℤ) * b₀.val ≤ n := by exact_mod_cast hb_twice_nat
  have ha_add1 : a₀.val + 1 = b₀.val := by omega
  have hab_z : (a₀.val : ℤ) + 1 = b₀.val := by exact_mod_cast ha_add1
  have h2Pr_b : 2 * (2 : ℤ) ^ r ≤ b₀.val := by
    have hPr_nat : 2 * 2 ^ r ≤ 2 ^ (Nat.log 2 n - 1) := by exact_mod_cast hPr2
    have hnat : 2 * 2 ^ r ≤ b₀.val := by rw [hb_val]; exact hPr_nat
    exact_mod_cast hnat
  have ha_int : (2 : ℤ) ^ r ≤ a₀.val := by omega
  have hb_int : (2 : ℤ) ^ r ≤ b₀.val := by omega
  have hna_int : 2 * (2 : ℤ) ^ r ≤ (n - 1 : ℤ) - a₀.val := by omega
  have hnb_int : 2 * (2 : ℤ) ^ r - 1 ≤ (n - 1 : ℤ) - b₀.val := by omega
  have mk_good : ∀ (d : Fin n), (c = a₀ ↔ d = b₀) →
      GapClose (2 ^ r) c.val d.val →
      GapClose (2 ^ r) ((n - 1 : ℤ) - c.val) ((n - 1 : ℤ) - d.val) →
      SideGood r a₀ b₀ ![c] ![d] →
      StrGood r a₀ b₀ ![c] ![d] := by
    intro d hcd h0 hmax hside
    refine ⟨fun i => by cases Subsingleton.elim i 0; exact hcd, fun p q => ?_, hside⟩
    rcases p with (_ | _) | ip <;> rcases q with (_ | _) | iq
    all_goals try cases Subsingleton.elim ip 0
    all_goals try cases Subsingleton.elim iq 0
    all_goals simp only [strVal, Matrix.cons_val_zero, sub_self, zero_sub, sub_zero]
    all_goals first
      | exact Or.inl rfl
      | simpa using h0
      | exact h0.neg
      | simpa using hmax
      | (have := hmax.neg; rwa [neg_sub, neg_sub] at this)
  by_cases hc0 : c.val = 0
  · refine ⟨⟨0, by omega⟩, mk_good ⟨0, by omega⟩ ?_ (by simp [hc0]) ?_
      (.inr (.inl fun p => ?_))⟩
    · simp only [Fin.ext_iff, hc0]; omega
    · simp [hc0]
    · rcases p with (_ | _) | ip
      · simp only [strVal]; right; right; constructor <;> omega
      · simp only [strVal]; right; left; constructor <;> omega
      · cases Subsingleton.elim ip 0; simp only [strVal, Matrix.cons_val_zero, hc0]
        right; right; constructor <;> omega
  · by_cases hcn : c.val = n - 1
    · refine ⟨⟨n - 1, by omega⟩, mk_good ⟨n - 1, by omega⟩ ?_ ?_ (by simp [hcn])
        (.inr (.inl fun p => ?_))⟩
      · simp only [Fin.ext_iff, hcn]; omega
      · simp [hcn]
      · rcases p with (_ | _) | ip
        · simp only [strVal]; right; right; constructor <;> omega
        · simp only [strVal]; right; left; constructor <;> omega
        · cases Subsingleton.elim ip 0; simp only [strVal, Matrix.cons_val_zero, hcn]
          right; left; constructor <;> omega
    · by_cases hca : c = a₀
      · subst hca
        refine ⟨b₀, mk_good b₀ (by simp) ?_ ?_ (.inr (.inl fun p => ?_))⟩
        · right; left; constructor <;> omega
        · right; left; constructor <;> omega
        · rcases p with (_ | _) | ip
          · simp only [strVal]; right; right; constructor <;> omega
          · simp only [strVal]; right; left; constructor <;> omega
          · cases Subsingleton.elim ip 0; simp [strVal]
      · by_cases hlt_a : c.val < a₀.val
        · have hGH : GapClose (2 * (2 : ℤ) ^ r - 1) a₀.val b₀.val := by
            simp only [gapClose_iff]; right; left; constructor <;> omega
          obtain ⟨v, hv0, hvb, hcv, hbv⟩ := GapClose.split_asym hP2 hGH
            (u := (a₀.val : ℤ) - c.val) (by omega) (by omega)
          let d : Fin n := ⟨(b₀.val - v).toNat, by omega⟩
          have hd : (d.val : ℤ) = b₀.val - v := by dsimp [d]; omega
          refine ⟨d, mk_good d (by simp only [hca, false_iff, Fin.ext_iff]; omega)
            (by rw [hd]; simpa using hbv) ?_
            (.inr (.inr ⟨hr, fun i => by cases Subsingleton.elim i 0; exact hca,
              .inl ⟨fun p => ?_, fun p hp => ?_⟩⟩))⟩
          · rw [hd]; right; left; constructor <;> omega
          · rcases p with (_ | _) | ip
            · simp only [strVal]; right; right; constructor <;> omega
            · simp only [strVal]; right; left; constructor <;> omega
            · cases Subsingleton.elim ip 0
              simp only [strVal, Matrix.cons_val_zero, hd]
              simp only [gapClose_iff] at hcv ⊢; omega
          · rcases p with (_ | _) | ip
            · simp only [strVal] at hp; omega
            · simp only [strVal]; omega
            · cases Subsingleton.elim ip 0; simp only [strVal, Matrix.cons_val_zero] at hp; omega
        · have hgt_a : a₀.val < c.val := by
            have hne : c.val ≠ a₀.val := fun heq => hca (Fin.ext heq)
            omega
          have hGH : GapClose (2 * (2 : ℤ) ^ r - 1)
              ((n - 1 : ℤ) - a₀.val) ((n - 1 : ℤ) - b₀.val) := by
            simp only [gapClose_iff]; right; left; constructor <;> omega
          obtain ⟨v, hv0, hvb, hcv, hbv⟩ := GapClose.split_asym hP2 hGH
            (u := (c.val : ℤ) - a₀.val) (by omega) (by omega)
          let d : Fin n := ⟨(b₀.val + v).toNat, by omega⟩
          have hd : (d.val : ℤ) = b₀.val + v := by dsimp [d]; omega
          refine ⟨d, mk_good d (by simp only [hca, false_iff, Fin.ext_iff]; omega) ?_
            (by rw [hd]; simpa [sub_sub, add_assoc] using hbv)
            (.inr (.inr ⟨hr, fun i => by cases Subsingleton.elim i 0; exact hca,
              .inr ⟨fun p => ?_, fun p hp => ?_⟩⟩))⟩
          · rw [hd]; right; left; constructor <;> omega
          · rcases p with (_ | _) | ip
            · simp only [strVal]; right; right; constructor <;> omega
            · simp only [strVal]; right; left; constructor <;> omega
            · cases Subsingleton.elim ip 0
              simp only [strVal, Matrix.cons_val_zero, hd]; simpa using hcv
          · rcases p with (_ | _) | ip
            · simp only [strVal]; omega
            · simp only [strVal] at hp; omega
            · cases Subsingleton.elim ip 0; simp only [strVal, Matrix.cons_val_zero] at hp; omega

private theorem strGood_step1_symm {n r : ℕ} (hn : 8 ≤ n) (hr : 1 ≤ r)
    (hr_bd : r + 2 ≤ Nat.log 2 n) (d : Fin n) :
    let a₀ : Fin n := ⟨2 ^ (Nat.log 2 n - 1) - 1, by
      have hp : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h2 : 2 ^ (Nat.log 2 n - 1) ≤ 2 ^ Nat.log 2 n :=
        Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      omega⟩
    let b₀ : Fin n := ⟨2 ^ (Nat.log 2 n - 1), by
      have hp : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hk : 3 ≤ Nat.log 2 n := by
        rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
      have : 2 * 2 ^ (Nat.log 2 n - 1) = 2 ^ Nat.log 2 n := by
        rw [← pow_succ']; congr 1; omega
      omega⟩
    ∃ c : Fin n, StrGood r a₀ b₀ ![c] ![d] := by
  intro a₀ b₀
  have ha_val : a₀.val = 2 ^ (Nat.log 2 n - 1) - 1 := rfl
  have hb_val : b₀.val = 2 ^ (Nat.log 2 n - 1) := rfl
  have hlog3 : 3 ≤ Nat.log 2 n := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
  have hpow_n : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow_split : 2 * 2 ^ (Nat.log 2 n - 1) = 2 ^ Nat.log 2 n := by
    rw [← pow_succ']; congr 1; omega
  have hP2 : (2 : ℤ) ≤ 2 ^ r := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ r := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hr
  have h2Pr : (2 : ℤ) ^ (r + 1) ≤ 2 ^ (Nat.log 2 n - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPr2 : 2 * (2 ^ r : ℤ) ≤ 2 ^ (Nat.log 2 n - 1) := by
    simpa only [pow_succ, mul_comm] using h2Pr
  have h4_le_b : 4 ≤ b₀.val := by
    rw [hb_val]
    have : 2 ^ 2 ≤ 2 ^ (Nat.log 2 n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ha_pos : 0 < a₀.val := by omega
  have hb_twice_nat : 2 * b₀.val ≤ n := by rw [hb_val, hpow_split]; exact hpow_n
  have hb_twice : (2 : ℤ) * b₀.val ≤ n := by exact_mod_cast hb_twice_nat
  have ha_add1 : a₀.val + 1 = b₀.val := by omega
  have hab_z : (a₀.val : ℤ) + 1 = b₀.val := by exact_mod_cast ha_add1
  have h2Pr_b : 2 * (2 : ℤ) ^ r ≤ b₀.val := by
    have hPr_nat : 2 * 2 ^ r ≤ 2 ^ (Nat.log 2 n - 1) := by exact_mod_cast hPr2
    have hnat : 2 * 2 ^ r ≤ b₀.val := by rw [hb_val]; exact hPr_nat
    exact_mod_cast hnat
  have ha_int : (2 : ℤ) ^ r ≤ a₀.val := by omega
  have hb_int : (2 : ℤ) ^ r ≤ b₀.val := by omega
  have hna_int : 2 * (2 : ℤ) ^ r ≤ (n - 1 : ℤ) - a₀.val := by omega
  have hnb_int : 2 * (2 : ℤ) ^ r - 1 ≤ (n - 1 : ℤ) - b₀.val := by omega
  have mk_good : ∀ (c : Fin n), (c = a₀ ↔ d = b₀) →
      GapClose (2 ^ r) c.val d.val →
      GapClose (2 ^ r) ((n - 1 : ℤ) - c.val) ((n - 1 : ℤ) - d.val) →
      SideGood r a₀ b₀ ![c] ![d] →
      StrGood r a₀ b₀ ![c] ![d] := by
    intro c hcd h0 hmax hside
    refine ⟨fun i => by cases Subsingleton.elim i 0; exact hcd, fun p q => ?_, hside⟩
    rcases p with (_ | _) | ip <;> rcases q with (_ | _) | iq
    all_goals try cases Subsingleton.elim ip 0
    all_goals try cases Subsingleton.elim iq 0
    all_goals simp only [strVal, Matrix.cons_val_zero, sub_self, zero_sub, sub_zero]
    all_goals first
      | exact Or.inl rfl
      | simpa using h0
      | exact h0.neg
      | simpa using hmax
      | (have := hmax.neg; rwa [neg_sub, neg_sub] at this)
  by_cases hd0 : d.val = 0
  · refine ⟨⟨0, by omega⟩, mk_good ⟨0, by omega⟩ ?_ (by simp [hd0]) ?_
      (.inr (.inl fun p => ?_))⟩
    · simp only [Fin.ext_iff, hd0]; omega
    · simp [hd0]
    · rcases p with (_ | _) | ip
      · simp only [strVal]; right; right; constructor <;> omega
      · simp only [strVal]; right; left; constructor <;> omega
      · cases Subsingleton.elim ip 0; simp only [strVal, Matrix.cons_val_zero, hd0]
        right; right; constructor <;> omega
  · by_cases hdn : d.val = n - 1
    · refine ⟨⟨n - 1, by omega⟩, mk_good ⟨n - 1, by omega⟩ ?_ ?_ (by simp [hdn])
        (.inr (.inl fun p => ?_))⟩
      · simp only [Fin.ext_iff, hdn]; omega
      · simp [hdn]
      · rcases p with (_ | _) | ip
        · simp only [strVal]; right; right; constructor <;> omega
        · simp only [strVal]; right; left; constructor <;> omega
        · cases Subsingleton.elim ip 0; simp only [strVal, Matrix.cons_val_zero, hdn]
          right; left; constructor <;> omega
    · by_cases hdb : d = b₀
      · subst hdb
        refine ⟨a₀, mk_good a₀ (by simp) ?_ ?_ (.inr (.inl fun p => ?_))⟩
        · right; left; constructor <;> omega
        · right; left; constructor <;> omega
        · rcases p with (_ | _) | ip
          · simp only [strVal]; right; right; constructor <;> omega
          · simp only [strVal]; right; left; constructor <;> omega
          · cases Subsingleton.elim ip 0; simp [strVal]
      · by_cases hlt_b : d.val < b₀.val
        · have hGH : GapClose (2 * (2 : ℤ) ^ r - 1) b₀.val a₀.val := by
            simp only [gapClose_iff]; right; left; constructor <;> omega
          obtain ⟨v, hv0, hva, hdv, hav⟩ := GapClose.split_asym hP2 hGH
            (u := (b₀.val : ℤ) - d.val) (by omega) (by omega)
          let c : Fin n := ⟨(a₀.val - v).toNat, by omega⟩
          have hc : (c.val : ℤ) = a₀.val - v := by dsimp [c]; omega
          have hc_ne : c ≠ a₀ := fun heq => by have := congrArg Fin.val heq; omega
          refine ⟨c, mk_good c (by simp only [hdb, iff_false, Fin.ext_iff]; omega)
            (by rw [hc]; simpa using hav.symm) ?_
            (.inr (.inr ⟨hr, fun i => by cases Subsingleton.elim i 0; exact hc_ne,
              .inl ⟨fun p => ?_, fun p hp => ?_⟩⟩))⟩
          · rw [hc]; right; left; constructor <;> omega
          · rcases p with (_ | _) | ip
            · simp only [strVal]; right; right; constructor <;> omega
            · simp only [strVal]; right; left; constructor <;> omega
            · cases Subsingleton.elim ip 0
              simp only [strVal, Matrix.cons_val_zero, hc]
              simp only [gapClose_iff] at hdv ⊢; omega
          · rcases p with (_ | _) | ip
            · simp only [strVal] at hp; omega
            · simp only [strVal]; omega
            · cases Subsingleton.elim ip 0; simp only [strVal, Matrix.cons_val_zero] at hp; omega
        · have hgt_b : b₀.val < d.val := by
            have hne : d.val ≠ b₀.val := fun heq => hdb (Fin.ext heq)
            omega
          have hGH : GapClose (2 * (2 : ℤ) ^ r - 1)
              ((n - 1 : ℤ) - b₀.val) ((n - 1 : ℤ) - a₀.val) := by
            simp only [gapClose_iff]; right; left; constructor <;> omega
          obtain ⟨v, hv0, hva, hdv, hav⟩ := GapClose.split_asym hP2 hGH
            (u := (d.val : ℤ) - b₀.val) (by omega) (by omega)
          let c : Fin n := ⟨(a₀.val + v).toNat, by omega⟩
          have hc : (c.val : ℤ) = a₀.val + v := by dsimp [c]; omega
          have hc_ne : c ≠ a₀ := fun heq => by have := congrArg Fin.val heq; omega
          refine ⟨c, mk_good c (by simp only [hdb, iff_false, Fin.ext_iff]; omega) ?_
            (by rw [hc]; simpa [sub_sub, add_assoc] using hav.symm)
            (.inr (.inr ⟨hr, fun i => by cases Subsingleton.elim i 0; exact hc_ne,
              .inr ⟨fun p => ?_, fun p hp => ?_⟩⟩))⟩
          · rw [hc]; right; left; constructor <;> omega
          · rcases p with (_ | _) | ip
            · simp only [strVal]; right; right; constructor <;> omega
            · simp only [strVal]; right; left; constructor <;> omega
            · cases Subsingleton.elim ip 0
              simp only [strVal, Matrix.cons_val_zero, hc]; simpa using hdv.symm
          · rcases p with (_ | _) | ip
            · simp only [strVal]; omega
            · simp only [strVal] at hp; omega
            · cases Subsingleton.elim ip 0; simp only [strVal, Matrix.cons_val_zero] at hp; omega

/-- **Proposition 14 (One vs. One - Lower Bound)** (`paper.md:295`):
For all `n ≥ 4`, there exist distinct `n`-bit strings `w, w'` such that every separating sentence
for `({B_str hn w}, {B_str hn w'})` has at least `Nat.log 2 n` quantifiers. -/
theorem prop14_one_vs_one_lower {n : ℕ} (hn : 4 ≤ n) :
    ∃ w w' : Fin n → Bool, w ≠ w' ∧
      ∀ φ : tauString.Sentence,
        Separates φ {B_str (by omega) w} {B_str (by omega) w'} →
        Nat.log 2 n ≤ quantifierNumber φ := by
  have hn1 : 1 ≤ n := by omega
  have hlog2 : 2 ≤ Nat.log 2 n := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; exact hn
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2pow_sub : 2 ≤ 2 ^ (Nat.log 2 n - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (Nat.log 2 n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let a₀ : Fin n := ⟨2 ^ (Nat.log 2 n - 1) - 1, by
    have : 2 ^ (Nat.log 2 n - 1) ≤ 2 ^ Nat.log 2 n :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    omega⟩
  let b₀ : Fin n := ⟨2 ^ (Nat.log 2 n - 1), by
    have : 2 * 2 ^ (Nat.log 2 n - 1) = 2 ^ Nat.log 2 n := by
      rw [← pow_succ']; congr 1; omega
    omega⟩
  have ha₀ : 0 < a₀.val ∧ a₀.val < n - 1 := by
    have : 2 * 2 ^ (Nat.log 2 n - 1) = 2 ^ Nat.log 2 n := by
      rw [← pow_succ']; congr 1; omega
    dsimp [a₀]; omega
  have hb₀ : 0 < b₀.val ∧ b₀.val < n - 1 := by
    have : 2 * 2 ^ (Nat.log 2 n - 1) = 2 ^ Nat.log 2 n := by
      rw [← pow_succ']; congr 1; omega
    dsimp [b₀]; omega
  refine ⟨strWithOne a₀, strWithOne b₀, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq a₀
    simp only [strWithOne, decide_true] at h0
    have hne : a₀ ≠ b₀ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [a₀, b₀] at hv
      omega
    exact hne (of_decide_eq_true h0.symm)
  · intro φ hsep
    by_contra hlt
    have hqr : Cslib.Logic.FO.quantifierRank φ ≤ Nat.log 2 n - 1 :=
      (quantifierRank_le_quantifierNumber φ).trans (by omega)
    have hA : @BoundedFormula.Realize tauString (Fin n) (stringStruct hn1 (strWithOne a₀)) Empty 0
        φ default Fin.elim0 := hsep.1 _ rfl
    have hB : ¬ @BoundedFormula.Realize tauString (Fin n) (stringStruct hn1 (strWithOne b₀)) Empty 0
        φ default Fin.elim0 := hsep.2 _ rfl
    have hg0 : StrGood 0 a₀ b₀ (Fin.elim0 : Fin 0 → Fin n) (Fin.elim0 : Fin 0 → Fin n) := by
      refine ⟨fun i => i.elim0, fun p q => ?_, .inl rfl⟩
      rcases p with (_ | _) | ip <;> rcases q with (_ | _) | iq
      · simp
      · simp only [strVal]; simp only [gapClose_iff]; right; left; constructor <;> omega
      · exact iq.elim0
      · simp only [strVal]; simp only [gapClose_iff]; right; right; constructor <;> omega
      · simp
      · exact iq.elim0
      · exact ip.elim0
      · exact ip.elim0
      · exact ip.elim0
    by_cases hn8 : 8 ≤ n
    · have hlog3 : 3 ≤ Nat.log 2 n := by
        rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; exact hn8
      have hagree : ∀ {m : ℕ} (hm : m = 0) (ψ : tauString.BoundedFormula Empty m),
          Cslib.Logic.FO.quantifierRank ψ ≤ Nat.log 2 n - 1 →
          (@BoundedFormula.Realize tauString (Fin n) (stringStruct hn1 (strWithOne a₀)) Empty m
            ψ default (hm ▸ Fin.elim0) ↔
           @BoundedFormula.Realize tauString (Fin n) (stringStruct hn1 (strWithOne b₀)) Empty m
            ψ default (hm ▸ Fin.elim0)) := by
        intro m hm ψ hqrψ
        induction ψ with
        | falsum => exact Iff.rfl
        | equal t₁ t₂ =>
          subst hm
          exact hg0.realize_iff hn1 ha₀ hb₀ (by simp)
        | rel R ts =>
          subst hm
          exact hg0.realize_iff hn1 ha₀ hb₀ (by simp)
        | imp ψ₁ ψ₂ ih₁ ih₂ =>
          subst hm
          rw [Cslib.Logic.FO.quantifierRank_imp, max_le_iff] at hqrψ
          exact imp_congr (ih₁ rfl hqrψ.1) (ih₂ rfl hqrψ.2)
        | @all _ ψ' =>
          subst hm
          rw [Cslib.Logic.FO.quantifierRank_all] at hqrψ
          simp only [BoundedFormula.realize_all]
          constructor
          · intro hA' d
            obtain ⟨c, hc⟩ :=
              strGood_step1_symm hn8 (r := Nat.log 2 n - 2) (by omega) (by omega) d
            have hsnoc_c : Fin.snoc (Fin.elim0 : Fin 0 → Fin n) c = ![c] := by
              funext i; fin_cases i; rfl
            have hsnoc_d : Fin.snoc (Fin.elim0 : Fin 0 → Fin n) d = ![d] := by
              funext i; fin_cases i; rfl
            rw [← hsnoc_c, ← hsnoc_d] at hc
            exact (hc.realize_iff hn1 ha₀ hb₀ (by omega)).1 (hA' c)
          · intro hB' c
            obtain ⟨d, hd⟩ :=
              strGood_step1 hn8 (r := Nat.log 2 n - 2) (by omega) (by omega) c
            have hsnoc_c : Fin.snoc (Fin.elim0 : Fin 0 → Fin n) c = ![c] := by
              funext i; fin_cases i; rfl
            have hsnoc_d : Fin.snoc (Fin.elim0 : Fin 0 → Fin n) d = ![d] := by
              funext i; fin_cases i; rfl
            rw [← hsnoc_c, ← hsnoc_d] at hd
            exact (hd.realize_iff hn1 ha₀ hb₀ (by omega)).2 (hB' d)
      exact hB ((hagree rfl φ hqr).1 hA)
    · have hlog_eq : Nat.log 2 n = 2 := by
        have hlt_log : Nat.log 2 n < 3 :=
          (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).2 (by omega)
        omega
      have ha_eq : a₀ = ⟨1, by omega⟩ := by
        apply Fin.ext; dsimp [a₀]; rw [hlog_eq]; norm_num
      have hb_eq : b₀ = ⟨2, by omega⟩ := by
        apply Fin.ext; dsimp [b₀]; rw [hlog_eq]; norm_num
      have ha_val : a₀.val = 1 := by rw [ha_eq]
      have hb_val : b₀.val = 2 := by rw [hb_eq]
      have match1 : ∀ c d : Fin n,
          (c.val = 0 ↔ d.val = 0) →
          (c.val = n - 1 ↔ d.val = n - 1) →
          (c = a₀ ↔ d = b₀) →
          ({ Carrier := Fin n, str := stringStruct hn1 (strWithOne a₀), nonempty := ⟨⟨0, hn1⟩⟩,
             pebbles := fun _ => c } : PebbledStructure.{0, 0, 0} tauString 1).IsMatchingPair
            { Carrier := Fin n, str := stringStruct hn1 (strWithOne b₀), nonempty := ⟨⟨0, hn1⟩⟩,
              pebbles := fun _ => d } := by
        intro c d hc0 hcn hcab
        have hord_lt : ∀ p q : tauString.Constants ⊕ Fin 1,
            (({ Carrier := Fin n, str := stringStruct hn1 (strWithOne a₀),
                nonempty := ⟨⟨0, hn1⟩⟩, pebbles := fun _ => c } :
                PebbledStructure tauString 1).eval p).val <
            (({ Carrier := Fin n, str := stringStruct hn1 (strWithOne a₀),
                nonempty := ⟨⟨0, hn1⟩⟩, pebbles := fun _ => c } :
                PebbledStructure tauString 1).eval q).val ↔
            (({ Carrier := Fin n, str := stringStruct hn1 (strWithOne b₀),
                nonempty := ⟨⟨0, hn1⟩⟩, pebbles := fun _ => d } :
                PebbledStructure tauString 1).eval p).val <
            (({ Carrier := Fin n, str := stringStruct hn1 (strWithOne b₀),
                nonempty := ⟨⟨0, hn1⟩⟩, pebbles := fun _ => d } :
                PebbledStructure tauString 1).eval q).val := by
          intro p q
          rcases p with (_ | _) | ip <;> rcases q with (_ | _) | iq
          all_goals simp
          all_goals omega
        refine ⟨fun p q => ?_, fun {l} R f => ?_⟩
        · rw [← Fin.val_eq_val, ← Fin.val_eq_val]
          have h1 := hord_lt p q; have h2 := hord_lt q p
          omega
        · cases l with
          | zero => exact R.elim
          | succ l =>
            cases l with
            | zero =>
              change (strWithOne a₀ _ = true) ↔ (strWithOne b₀ _ = true)
              simp only [strWithOne, decide_eq_true_eq, Function.comp_apply]
              rcases f 0 with (_ | _) | i
              · simp only [eval_stringStruct_min, Fin.ext_iff]
                omega
              · simp only [eval_stringStruct_max, Fin.ext_iff]
                omega
              · simpa using hcab
            | succ l =>
              cases l with
              | zero =>
                change _ < _ ↔ _ < _
                rw [Fin.lt_def, Fin.lt_def]
                exact hord_lt (f 0) (f 1)
              | succ _ => exact R.elim
      have step_forth : ∀ c : Fin n, ∃ d : Fin n,
          ({ Carrier := Fin n, str := stringStruct hn1 (strWithOne a₀), nonempty := ⟨⟨0, hn1⟩⟩,
             pebbles := fun _ => c } : PebbledStructure.{0, 0, 0} tauString 1).IsMatchingPair
            { Carrier := Fin n, str := stringStruct hn1 (strWithOne b₀), nonempty := ⟨⟨0, hn1⟩⟩,
              pebbles := fun _ => d } := by
        intro c
        by_cases hc0 : c.val = 0
        · exact ⟨⟨0, hn1⟩, match1 c ⟨0, hn1⟩ (by simp [hc0]) (by dsimp; omega)
            (by simp [Fin.ext_iff, hc0, ha_eq, hb_eq])⟩
        · by_cases hcn : c.val = n - 1
          · exact ⟨⟨n - 1, by omega⟩, match1 c ⟨n - 1, by omega⟩ (by dsimp; omega)
              (by simp [hcn]) (by simp [Fin.ext_iff, hcn, ha_eq, hb_eq]; omega)⟩
          · by_cases hca : c = a₀
            · exact ⟨b₀, match1 c b₀ (by rw [hca]; omega) (by rw [hca]; omega) (by simp [hca])⟩
            · exact ⟨⟨1, by omega⟩, match1 c ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                (by simp only [hca, false_iff, Fin.ext_iff, hb_eq]; omega)⟩
      have step_back : ∀ d : Fin n, ∃ c : Fin n,
          ({ Carrier := Fin n, str := stringStruct hn1 (strWithOne a₀), nonempty := ⟨⟨0, hn1⟩⟩,
             pebbles := fun _ => c } : PebbledStructure.{0, 0, 0} tauString 1).IsMatchingPair
            { Carrier := Fin n, str := stringStruct hn1 (strWithOne b₀), nonempty := ⟨⟨0, hn1⟩⟩,
              pebbles := fun _ => d } := by
        intro d
        by_cases hd0 : d.val = 0
        · exact ⟨⟨0, hn1⟩, match1 ⟨0, hn1⟩ d (by simp [hd0]) (by dsimp; omega)
            (by simp [Fin.ext_iff, hd0, ha_eq, hb_eq])⟩
        · by_cases hdn : d.val = n - 1
          · exact ⟨⟨n - 1, by omega⟩, match1 ⟨n - 1, by omega⟩ d (by dsimp; omega)
              (by simp [hdn]) (by simp [Fin.ext_iff, hdn, ha_eq, hb_eq]; omega)⟩
          · by_cases hdb : d = b₀
            · exact ⟨a₀, match1 a₀ d (by rw [hdb]; omega) (by rw [hdb]; omega) (by simp [hdb])⟩
            · exact ⟨⟨2, by omega⟩, match1 ⟨2, by omega⟩ d (by dsimp; omega) (by dsimp; omega)
                (by simp only [hdb, iff_false, Fin.ext_iff, ha_eq]; omega)⟩
      have isQF_of_qr0 : ∀ {m : ℕ} {ψ : tauString.BoundedFormula Empty m},
          Cslib.Logic.FO.quantifierRank ψ = 0 → ψ.IsQF := by
        intro m ψ hq
        induction ψ with
        | falsum => exact .falsum
        | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
        | rel R ts => exact (BoundedFormula.IsAtomic.rel R ts).isQF
        | imp ψ₁ ψ₂ ih₁ ih₂ =>
          rw [Cslib.Logic.FO.quantifierRank_imp, Nat.max_eq_zero_iff] at hq
          exact (ih₁ hq.1).imp (ih₂ hq.2)
        | all _ =>
          rw [Cslib.Logic.FO.quantifierRank_all] at hq
          omega
      have hagree1 : ∀ {m : ℕ} (hm : m = 0) (ψ : tauString.BoundedFormula Empty m),
          Cslib.Logic.FO.quantifierRank ψ ≤ 1 →
          (@BoundedFormula.Realize tauString (Fin n) (stringStruct hn1 (strWithOne a₀)) Empty m
            ψ default (hm ▸ Fin.elim0) ↔
           @BoundedFormula.Realize tauString (Fin n) (stringStruct hn1 (strWithOne b₀)) Empty m
            ψ default (hm ▸ Fin.elim0)) := by
        intro m hm ψ hqrψ
        induction ψ with
        | falsum => exact Iff.rfl
        | equal t₁ t₂ =>
          subst hm
          exact hg0.realize_iff hn1 ha₀ hb₀ (by simp)
        | rel R ts =>
          subst hm
          exact hg0.realize_iff hn1 ha₀ hb₀ (by simp)
        | imp ψ₁ ψ₂ ih₁ ih₂ =>
          subst hm
          rw [Cslib.Logic.FO.quantifierRank_imp, max_le_iff] at hqrψ
          exact imp_congr (ih₁ rfl hqrψ.1) (ih₂ rfl hqrψ.2)
        | @all _ ψ' =>
          subst hm
          rw [Cslib.Logic.FO.quantifierRank_all] at hqrψ
          have hqf : ψ'.IsQF := isQF_of_qr0 (by omega)
          simp only [BoundedFormula.realize_all]
          constructor
          · intro hA' d
            obtain ⟨c, hc⟩ := step_back d
            have hsnoc_c : Fin.snoc (Fin.elim0 : Fin 0 → Fin n) c = (fun _ => c) := by
              funext i; fin_cases i; rfl
            have hsnoc_d : Fin.snoc (Fin.elim0 : Fin 0 → Fin n) d = (fun _ => d) := by
              funext i; fin_cases i; rfl
            have hq := (hc.realize_iff_of_isQF hasNoPositiveArityFunctions_tauString hqf).1
              (by simpa only [hsnoc_c] using hA' c)
            simpa only [hsnoc_d] using hq
          · intro hB' c
            obtain ⟨d, hd⟩ := step_forth c
            have hsnoc_c : Fin.snoc (Fin.elim0 : Fin 0 → Fin n) c = (fun _ => c) := by
              funext i; fin_cases i; rfl
            have hsnoc_d : Fin.snoc (Fin.elim0 : Fin 0 → Fin n) d = (fun _ => d) := by
              funext i; fin_cases i; rfl
            have hq := (hd.realize_iff_of_isQF hasNoPositiveArityFunctions_tauString hqf).2
              (by simpa only [hsnoc_d] using hB' d)
            simpa only [hsnoc_c] using hq
      exact hB ((hagree1 rfl φ (by omega)).1 hA)

end Papers.lipics_mfcs_2024_34
