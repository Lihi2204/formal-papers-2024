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

public import Papers.arxiv_2412_15851.SecondMoments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forcing-Term Exceptional Families and Suffix-Overlap Identities (Section 6, Lemma 6.3)

Exceptional forcing-term identities and suffix-overlap estimates (`\label{lem:q_bounds}`, Lemma 6.3,
cases (ii)–(iv) and equal-quotient overlap bounds) for Bartosz Sobolewski, *On the behavior of
binary block-counting functions under addition* (`arXiv:2412.15851v1`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2412.15851».IsSingleFlipWord`, `Papers.«arxiv-2412.15851».IsDoublePrefixWord`,
  `Papers.«arxiv-2412.15851».two_pow_two_mul_sub_two_mul_varForcingScalar`
- `Papers.«arxiv-2412.15851».varForcingScalar_of_singleFlip_half`,
  `Papers.«arxiv-2412.15851».varForcingScalar_of_singleFlip_adj`,
  `Papers.«arxiv-2412.15851».varForcingScalar_two_pow_sub_two_mul_odd`,
  `Papers.«arxiv-2412.15851».varForcingScalar_of_doublePrefix_quarter`

## Source correspondence
`Block_counting.tex` (`arXiv:2412.15851v1`), Section 6 (`1581–1732`).
-/

@[expose] public section
namespace Papers.arxiv_2412_15851
/-! ### 1. Exceptional word families, overlap weights, and reflection symmetry -/
private lemma two_pow_eq_two_mul_pred {a : ℕ} (ha : 1 ≤ a) : 2 ^ a = 2 * 2 ^ (a - 1) := by
  rw [mul_comm, ← pow_succ, show a - 1 + 1 = a by omega]
private lemma mod_lt_two_mul {a M : ℕ} (h : a < 2 * M) : a % M = if a < M then a else a - M := by
  split_ifs with h1; · exact Nat.mod_eq_of_lt h1
  conv_lhs => rw [show a = (a - M) + M by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
/-- Exceptional binary words `w ∈ {0 1^{|w|-1}, 1 0^{|w|-1}}` in cases (ii)–(iii) of Lemma 6.3. -/
def IsSingleFlipWord (w : List Bool) : Prop :=
  w = false :: List.replicate (w.length - 1) true ∨ w = true :: List.replicate (w.length - 1) false
theorem isSingleFlipWord_def (w : List Bool) : IsSingleFlipWord w ↔
    w = false :: List.replicate (w.length - 1) true ∨
      w = true :: List.replicate (w.length - 1) false := Iff.rfl
/-- Exceptional words `w ∈ {001^{|w|-2}, 010^{|w|-2}, 101^{|w|-2}, 110^{|w|-2}}` in case (iv). -/
def IsDoublePrefixWord (w : List Bool) : Prop :=
  w = [false, false] ++ List.replicate (w.length - 2) true ∨
    w = [false, true] ++ List.replicate (w.length - 2) false ∨
    w = [true, false] ++ List.replicate (w.length - 2) true ∨
    w = [true, true] ++ List.replicate (w.length - 2) false
theorem isDoublePrefixWord_def (w : List Bool) : IsDoublePrefixWord w ↔
    w = [false, false] ++ List.replicate (w.length - 2) true ∨
      w = [false, true] ++ List.replicate (w.length - 2) false ∨
      w = [true, false] ++ List.replicate (w.length - 2) true ∨
      w = [true, true] ++ List.replicate (w.length - 2) false := Iff.rfl
private lemma bitCompl_replicate (n : ℕ) (b : Bool) :
    List.bitCompl (List.replicate n b) = List.replicate n (!b) := by simp [List.bitCompl_def]
/-- Bitwise complementation preserves `IsSingleFlipWord`. -/
theorem isSingleFlipWord_bitCompl {w : List Bool} :
    IsSingleFlipWord (List.bitCompl w) ↔ IsSingleFlipWord w := by
  suffices h : ∀ u : List Bool, IsSingleFlipWord u → IsSingleFlipWord (List.bitCompl u) from
    ⟨fun hc ↦ List.bitCompl_bitCompl w ▸ h _ hc, h w⟩
  rintro u (hu | hu) <;> [right; left] <;>
    (rw [List.length_bitCompl]; conv_lhs => rw [hu]) <;> simp [bitCompl_replicate]
/-- Bitwise complementation preserves `IsDoublePrefixWord`. -/
theorem isDoublePrefixWord_bitCompl {w : List Bool} :
    IsDoublePrefixWord (List.bitCompl w) ↔ IsDoublePrefixWord w := by
  suffices h : ∀ u : List Bool, IsDoublePrefixWord u → IsDoublePrefixWord (List.bitCompl u) from
    ⟨fun hc ↦ List.bitCompl_bitCompl w ▸ h _ hc, h w⟩
  rintro u (hu | hu | hu | hu) <;>
    [refine Or.inr (Or.inr (Or.inr ?_)); refine Or.inr (Or.inr (Or.inl ?_));
     refine Or.inr (Or.inl ?_); refine Or.inl ?_] <;>
    (rw [List.length_bitCompl]; conv_lhs => rw [hu]) <;> simp [bitCompl_replicate]
/-- Periodicity reduction `q^w_t = q^w_{t % 2^|w|}` for `2 ≤ |w|`. -/
theorem varForcingScalar_mod {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) :
    varForcingScalar w t = varForcingScalar w (t % 2 ^ w.length) :=
  (Function.Periodic.map_mod_nat (varForcingScalar_periodic hw) t).symm
/-- Representative `u = v ++ [false]` (`w` or `bitCompl w`) preserving `varForcingScalar` and
exceptional predicates. -/
theorem exists_append_false_rep {w : List Bool} (hw : 2 ≤ w.length) :
    ∃ u v : List Bool, u = v ++ [false] ∧ u.length = w.length ∧
      (∀ t, varForcingScalar w t = varForcingScalar u t) ∧
      (IsSingleFlipWord w ↔ IsSingleFlipWord u) ∧
      (IsDoublePrefixWord w ↔ IsDoublePrefixWord u) := by
  have hne : w ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  have hsplit : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_append_getLast hne).symm
  cases hb : w.getLast hne
  · exact ⟨w, w.dropLast, hb ▸ hsplit, rfl, fun _ ↦ rfl, Iff.rfl, Iff.rfl⟩
  · refine ⟨List.bitCompl w, List.bitCompl w.dropLast, ?_, List.length_bitCompl w,
      fun t ↦ (varForcingScalar_bitCompl hw t).symm, isSingleFlipWord_bitCompl.symm,
      isDoublePrefixWord_bitCompl.symm⟩
    (conv_lhs => rw [hsplit, hb]); simp [List.bitCompl_def]
/-- A binary word ending in `false` has even `binWordVal`. -/
theorem binWordVal_even_of_append_false {w u : List Bool} (hw : w = u ++ [false]) :
    binWordVal w % 2 = 0 := by rw [hw, binWordVal_append]; simp
private lemma binWordVal_odd_of_append_replicate_true (v : List Bool) {k : ℕ} (hk : 1 ≤ k) :
    binWordVal (v ++ List.replicate k true) % 2 = 1 := by
  have hp := Nat.one_le_two_pow (n := k - 1)
  rw [binWordVal_append, List.length_replicate, binWordVal_replicate_true,
    two_pow_eq_two_mul_pred hk, mul_assoc]; omega
private lemma isSingleFlipWord_of_append_false {w u : List Bool} (hw : 2 ≤ w.length)
    (hu : w = u ++ [false]) :
    IsSingleFlipWord w ↔ w = true :: List.replicate (w.length - 1) false := by
  rw [isSingleFlipWord_def]; refine ⟨fun h ↦ h.resolve_left fun h0 ↦ ?_, Or.inr⟩
  have hodd := binWordVal_odd_of_append_replicate_true [false] (by omega : 1 ≤ w.length - 1)
  rw [show [false] ++ List.replicate (w.length - 1) true = w from h0.symm] at hodd
  have hev := binWordVal_even_of_append_false hu; omega
private lemma isDoublePrefixWord_of_append_false {w u : List Bool} (hw : 3 ≤ w.length)
    (hu : w = u ++ [false]) : IsDoublePrefixWord w ↔
      w = [false, true] ++ List.replicate (w.length - 2) false ∨
        w = [true, true] ++ List.replicate (w.length - 2) false := by
  have hnot : ∀ a b : Bool, w ≠ [a, b] ++ List.replicate (w.length - 2) true := fun a b heq ↦ by
    have hodd := binWordVal_odd_of_append_replicate_true [a, b] (by omega : 1 ≤ w.length - 2)
    rw [← heq] at hodd; have hev := binWordVal_even_of_append_false hu; omega
  rw [isDoublePrefixWord_def]; refine ⟨?_, fun h ↦
    h.elim (fun h2 ↦ Or.inr (Or.inl h2)) (fun h4 ↦ Or.inr (Or.inr (Or.inr h4)))⟩
  rintro (h1 | h2 | h3 | h4) <;>
    [exact absurd h1 (hnot false false); exact Or.inl h2;
     exact absurd h3 (hnot true false); exact Or.inr h4]
/-- `wordOfNat (|u| - 1) (binWordVal u % 2 ^ (|u| - 1)) = u.drop 1`. -/
theorem wordOfNat_binWordVal_mod_tail (u : List Bool) :
    wordOfNat (u.length - 1) (binWordVal u % 2 ^ (u.length - 1)) = u.drop 1 := by
  have hlen : (u.drop 1).length = u.length - 1 := by simp
  have hsplit : binWordVal u = 2 ^ (u.length - 1) * binWordVal (u.take 1) + binWordVal (u.drop 1) :=
    by (conv_lhs => rw [(List.take_append_drop 1 u).symm]); rw [binWordVal_append, hlen]
  rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [← hlen]; exact binWordVal_lt_two_pow _),
    ← hlen, wordOfNat_binWordVal]
/-- Integer overlap weight `∑_{p ∈ PS(w, z)} 2^{|p|-1}` scaling `2^{|w|-1} m^w_{t, j}`. -/
def prefixSuffixWeight (w z : List Bool) : ℕ := ∑ p ∈ prefixSuffixSet w z, 2 ^ (p.length - 1)
theorem prefixSuffixWeight_def (w z : List Bool) :
    prefixSuffixWeight w z = ∑ p ∈ prefixSuffixSet w z, 2 ^ (p.length - 1) := rfl
/-- Residue-indexed overlap weight `prefixSuffixWeight w (wordOfNat (|w|-1) (j % 2^{|w|-1}))`. -/
def prefixSuffixWeightNat (w : List Bool) (j : ℕ) : ℕ :=
  prefixSuffixWeight w (wordOfNat (w.length - 1) (j % 2 ^ (w.length - 1)))
theorem prefixSuffixWeightNat_def (w : List Bool) (j : ℕ) : prefixSuffixWeightNat w j =
    prefixSuffixWeight w (wordOfNat (w.length - 1) (j % 2 ^ (w.length - 1))) := rfl
/-- Modulo-`2^{|w|-1}` invariance of `prefixSuffixWeightNat`. -/
theorem prefixSuffixWeightNat_mod (w : List Bool) (j : ℕ) :
    prefixSuffixWeightNat w (j % 2 ^ (w.length - 1)) = prefixSuffixWeightNat w j := by
  rw [prefixSuffixWeightNat_def, prefixSuffixWeightNat_def, Nat.mod_mod]
/-- Evaluation of `prefixSuffixWeightNat w j` for `j < 2 ^ (|w| - 1)`. -/
theorem prefixSuffixWeightNat_of_lt {w : List Bool} {j : ℕ} (hj : j < 2 ^ (w.length - 1)) :
    prefixSuffixWeightNat w j = prefixSuffixWeight w (wordOfNat (w.length - 1) j) := by
  rw [prefixSuffixWeightNat_def, Nat.mod_eq_of_lt hj]
private lemma sum_two_pow_range_nat : ∀ n : ℕ, (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_two_pow_range_nat n, pow_succ]
    have := Nat.one_le_two_pow (n := n); omega
private lemma sum_range_ite_two_pow_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ Finset.range n, if P i then 2 ^ i else 0) ≤ 2 ^ n - 1 := by
  rw [← sum_two_pow_range_nat]
  exact Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
private lemma sum_icc_eq_sum_range (g : ℕ → ℕ) :
    ∀ n : ℕ, (∑ m ∈ Finset.Icc 1 n, g m) = ∑ i ∈ Finset.range n, g (i + 1)
  | 0 => by simp
  | k + 1 => by rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ,
      sum_icc_eq_sum_range g k]
private lemma prefixSuffixWeight_eq_sum_drop {w z : List Bool} (hz : z.length = w.length - 1) :
    prefixSuffixWeight w z = ∑ i ∈ Finset.range (w.length - 1),
      if z.take (i + 1) = w.drop (w.length - 1 - i) then 2 ^ i else 0 := by
  rw [prefixSuffixWeight_def, prefixSuffixSet_def, Finset.sum_filter,
    Finset.sum_image fun m₁ hm₁ m₂ hm₂ heq ↦ by
      have hlen := congrArg List.length heq
      rwa [List.length_take_of_le (Finset.mem_Icc.mp hm₁).2,
        List.length_take_of_le (Finset.mem_Icc.mp hm₂).2] at hlen,
    sum_icc_eq_sum_range _ z.length, hz]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi; rw [List.length_take_of_le (by omega), Nat.add_sub_cancel]
  refine if_congr ⟨fun ⟨s, hs⟩ ↦ ?_, fun heq ↦ heq ▸ List.drop_suffix _ w⟩ rfl rfl
  have hlen := congrArg List.length hs
  rw [List.length_append, List.length_take_of_le (by omega)] at hlen
  rw [show w.length - 1 - i = s.length by omega, ← hs, List.drop_left]
private lemma condMean_eq_prefixSuffixWeightNat {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) :
    (2 : ℝ) ^ (w.length - 1) * condMean w t j =
      (prefixSuffixWeightNat w (j + t) : ℝ) - (prefixSuffixWeightNat w j : ℝ) := by
  set r := w.length - 1
  rw [condMean_eq_sum_prefixSuffixSet hw t j (length_wordOfNat r (j % 2 ^ r))
    (length_wordOfNat r ((j + t) % 2 ^ r)) (by rw [binWordVal_wordOfNat, Nat.mod_mod])
    (by rw [binWordVal_wordOfNat, Nat.mod_mod]), ← mul_assoc,
    mul_one_div_cancel (by positivity : (2 : ℝ) ^ r ≠ 0), one_mul, prefixSuffixWeightNat_def,
    prefixSuffixWeightNat_def, prefixSuffixWeight_def, prefixSuffixWeight_def]; push_cast; rfl
/-- Scaled integer-overlap identity for `2^{2|w|-2} q^w_t` when `binWordVal w` is even and
`0 < t < 2 ^ |w|` (`Block_counting.tex:1636`). -/
theorem two_pow_two_mul_sub_two_mul_varForcingScalar {w : List Bool} (hw : 2 ≤ w.length)
    (hW : binWordVal w % 2 = 0) {t : ℕ} (ht0 : 0 < t) (ht : t < 2 ^ w.length) :
    (2 : ℝ) ^ (2 * w.length - 2) * varForcingScalar w t =
      (2 : ℝ) ^ (w.length - 1) + 2 * (prefixSuffixWeightNat w (binWordVal w / 2) : ℝ) -
        ((prefixSuffixWeightNat w ((binWordVal w + t) / 2) : ℝ) +
          (prefixSuffixWeightNat w ((2 ^ w.length + binWordVal w - t) / 2) : ℝ)) := by
  set ℓ := w.length; set M := 2 ^ (ℓ - 1); have hM_pos := Nat.two_pow_pos (ℓ - 1)
  have h2M : 2 ^ ℓ = 2 * M := two_pow_eq_two_mul_pred (by omega)
  set W := binWordVal w; set W' := W / 2; have hW_eq : W = 2 * W' := by omega
  have hW'_lt : W' < M := by
    have hlt := binWordVal_lt_two_pow w; rw [show 2 ^ w.length = 2 * M from h2M] at hlt; omega
  have hq := two_pow_mul_varForcingScalar_of_mod_ne_zero hw
    (by rw [Nat.mod_eq_of_lt ht]; omega : t % 2 ^ ℓ ≠ 0)
  rw [Nat.mod_eq_of_lt ht, show (t * W) % 2 = 0 by rw [Nat.mul_mod, hW]; simp, add_zero] at hq
  rw [show (2 : ℝ) ^ (2 * ℓ - 2) * varForcingScalar w t =
      (2 : ℝ) ^ (ℓ - 1) * ((2 : ℝ) ^ (ℓ - 1) * varForcingScalar w t) by
    rw [← mul_assoc, ← pow_add, show (ℓ - 1) + (ℓ - 1) = 2 * ℓ - 2 by omega],
    hq, mul_sub, mul_add, mul_one, condMean_eq_prefixSuffixWeightNat hw (t / 2) W']
  set n₂ := (2 ^ ℓ + W - t) % 2 ^ ℓ
  have hn₂_ite : n₂ = if 2 * M + 2 * W' - t < 2 * M then 2 * M + 2 * W' - t else 2 * W' - t := by
    dsimp [n₂]; rw [h2M, hW_eq, mod_lt_two_mul (by omega)]; split_ifs <;> omega
  have hpar : (t * n₂) % 2 = t % 2 := by
    rw [Nat.mul_mod, show n₂ % 2 = t % 2 by rw [hn₂_ite]; split_ifs <;> omega]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]
  have h1_mod : ((2 ^ ℓ + W - t) / 2) % M = n₂ / 2 := by
    rw [h2M, hW_eq, mod_lt_two_mul (by omega), hn₂_ite]; split_ifs <;> omega
  have h2_mod : (n₂ / 2 + (t / 2 + (t * n₂) % 2)) % M = W' := by
    rw [hpar, mod_lt_two_mul (by rw [hn₂_ite]; split_ifs <;> omega), hn₂_ite]; split_ifs <;> omega
  rw [condMean_eq_prefixSuffixWeightNat hw (t / 2 + (t * n₂) % 2) (n₂ / 2),
    ← prefixSuffixWeightNat_mod w (n₂ / 2), ← prefixSuffixWeightNat_mod w ((2 ^ ℓ + W - t) / 2),
    ← prefixSuffixWeightNat_mod w (n₂ / 2 + _), ← prefixSuffixWeightNat_mod w W',
    show (W + t) / 2 = W' + t / 2 by omega, h1_mod,
    Nat.mod_eq_of_lt (by rw [hn₂_ite]; split_ifs <;> omega : n₂ / 2 < M), h2_mod,
    Nat.mod_eq_of_lt hW'_lt]; ring
/-- Reflection symmetry `q^w_{2^|w| - t} = q^w_t` for `t ≤ 2 ^ |w|` (`2 ≤ |w|`). -/
theorem varForcingScalar_two_pow_sub {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : t ≤ 2 ^ w.length) : varForcingScalar w (2 ^ w.length - t) = varForcingScalar w t := by
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0; · simpa using varForcingScalar_periodic hw 0
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · rw [Nat.sub_self]; simpa using (varForcingScalar_periodic hw 0).symm
  obtain ⟨u, _, hv, hlen, hq_eq, _, _⟩ := exists_append_false_rep hw
  rw [hq_eq, hq_eq, ← hlen]; have hu : 2 ≤ u.length := hlen ▸ hw
  have ht_u : t < 2 ^ u.length := hlen.symm ▸ ht_lt
  have hW := binWordVal_even_of_append_false hv
  have h1 := two_pow_two_mul_sub_two_mul_varForcingScalar hu hW ht0 ht_u
  have h2 := two_pow_two_mul_sub_two_mul_varForcingScalar hu hW
    (by omega : 0 < 2 ^ u.length - t) (by omega : 2 ^ u.length - t < 2 ^ u.length)
  rw [show binWordVal u + (2 ^ u.length - t) = 2 ^ u.length + binWordVal u - t by omega,
    show 2 ^ u.length + binWordVal u - (2 ^ u.length - t) = binWordVal u + t by omega] at h2
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ (2 * u.length - 2) ≠ 0) (by linarith)
/-! ### 2. Exact length-`2` formulas and `prefixSuffixWeight` estimates -/
private lemma prefixSuffixWeightNat_pair (b : Bool) (j : ℕ) :
    prefixSuffixWeightNat [b, false] j = 1 - j % 2 := by
  rw [prefixSuffixWeightNat_def, List.length_cons, List.length_cons, List.length_nil,
    Nat.add_sub_cancel, pow_one]
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h] <;> cases b <;> decide
/-- Exact forcing scalar `q^{00}_t` (`0` mod `4` gives `0`, `2` gives `1`, odd gives `3/4`). -/
theorem varForcingScalar_false_false (t : ℕ) : varForcingScalar [false, false] t =
    if t % 4 = 0 then 0 else if t % 4 = 2 then 1 else 3 / 4 := by
  have hw : 2 ≤ ([false, false] : List Bool).length := by decide
  rw [varForcingScalar_mod hw t]; change varForcingScalar [false, false] (t % 4) = _
  have hmod : t % 4 < 4 := Nat.mod_lt t (by omega); set r := t % 4
  rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hr0
  · rw [← hr0]; simpa using varForcingScalar_zero hw
  · have h := two_pow_two_mul_sub_two_mul_varForcingScalar hw (by decide) hr0 (by simpa using hmod)
    interval_cases r <;>
      (norm_num [prefixSuffixWeightNat_pair, show binWordVal [false, false] = 0 from rfl] at h ⊢;
       linarith)
/-- Exact forcing scalar `q^{10}_t` (`0` for even `t` and `1/4` for odd `t`). -/
theorem varForcingScalar_true_false (t : ℕ) :
    varForcingScalar [true, false] t = if t % 2 = 0 then 0 else 1 / 4 := by
  have hw : 2 ≤ ([true, false] : List Bool).length := by decide
  rw [varForcingScalar_mod hw t, show t % 2 = (t % 4) % 2 by omega]
  change varForcingScalar [true, false] (t % 4) = _
  have hmod : t % 4 < 4 := Nat.mod_lt t (by omega); set r := t % 4
  rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hr0
  · rw [← hr0]; simpa using varForcingScalar_zero hw
  · have h := two_pow_two_mul_sub_two_mul_varForcingScalar hw (by decide) hr0 (by simpa using hmod)
    interval_cases r <;>
      (norm_num [prefixSuffixWeightNat_pair, show binWordVal [true, false] = 2 from rfl] at h ⊢;
       linarith)
/-- If `z ≠ w.drop 1` (`|z| = |w| - 1`), `prefixSuffixWeight w z ≤ 2 ^ (|w| - 2) - 1`. -/
theorem prefixSuffixWeight_le_of_ne_tail {w z : List Bool} (hz : z.length = w.length - 1)
    (hne : z ≠ w.drop 1) : prefixSuffixWeight w z ≤ 2 ^ (w.length - 2) - 1 := by
  rcases Nat.lt_or_ge w.length 2 with hlt | hw
  · rw [prefixSuffixWeight_eq_sum_drop hz, show w.length - 1 = 0 by omega]; simp
  · rw [prefixSuffixWeight_eq_sum_drop hz, show w.length - 1 = (w.length - 2) + 1 by omega,
      Finset.sum_range_succ]
    have htop : z.take (w.length - 2 + 1) ≠ w.drop (w.length - 2 + 1 - (w.length - 2)) := by
      rw [show w.length - 2 + 1 = z.length by omega, List.take_length,
        show z.length - (w.length - 2) = 1 by omega]; exact hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h htop, add_zero]; exact sum_range_ite_two_pow_le _ _
/-- If `z ≠ w.drop 1` and `z.take (|w| - 2) ≠ w.drop 2` (`3 ≤ |w|`),
`prefixSuffixWeight w z ≤ 2 ^ (|w| - 3) - 1`. -/
theorem prefixSuffixWeight_le_of_ne_tail_of_take_ne {w z : List Bool} (hw : 3 ≤ w.length)
    (hz : z.length = w.length - 1) (hne1 : z ≠ w.drop 1)
    (hne2 : z.take (w.length - 2) ≠ w.drop 2) :
    prefixSuffixWeight w z ≤ 2 ^ (w.length - 3) - 1 := by
  rw [prefixSuffixWeight_eq_sum_drop hz, show w.length - 1 = (w.length - 3) + 1 + 1 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have htop1 : z.take (w.length - 3 + 1 + 1) ≠ w.drop (w.length - 3 + 1 + 1 - (w.length - 3 + 1)) :=
    by rw [show w.length - 3 + 1 + 1 = z.length by omega, List.take_length,
        show z.length - (w.length - 3 + 1) = 1 by omega]; exact hne1
  have htop2 : z.take (w.length - 3 + 1) ≠ w.drop (w.length - 3 + 1 + 1 - (w.length - 3)) := by
    rw [show w.length - 3 + 1 = w.length - 2 by omega,
      show w.length - 2 + 1 - (w.length - 3) = 2 by omega]; exact hne2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h htop1, ite_eq_right_iff.mpr fun h ↦ absurd h htop2,
    add_zero, add_zero]; exact sum_range_ite_two_pow_le _ _
private lemma prefixSuffixWeight_replicate_true_of_append_false {w u : List Bool}
    (hu : w = u ++ [false]) : prefixSuffixWeight w (List.replicate (w.length - 1) true) = 0 := by
  rw [prefixSuffixWeight_eq_sum_drop (by simp)]
  refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
  rw [Finset.mem_range] at hi; have hw_len : w.length = u.length + 1 := by rw [hu]; simp
  have hlhs : binWordVal ((List.replicate (w.length - 1) true).take (i + 1)) % 2 = 1 := by
    rw [List.take_replicate, Nat.min_eq_left (by omega)]
    exact binWordVal_odd_of_append_replicate_true [] (by omega : 1 ≤ i + 1)
  have hrhs : binWordVal (w.drop (w.length - 1 - i)) % 2 = 0 := by
    rw [hw_len, Nat.add_sub_cancel] at hi ⊢; rw [hu, List.drop_append_of_le_length (by omega)]
    exact binWordVal_even_of_append_false rfl
  rw [heq] at hlhs; omega
private lemma drop_singleFlip_of_lt {n j : ℕ} (hj : j < n) :
    (true :: List.replicate n false).drop (n - j) = false :: List.replicate j false := by
  rw [show n - j = (n - 1 - j) + 1 by omega, List.drop_succ_cons, List.drop_replicate,
    show n - (n - 1 - j) = j + 1 by omega, List.replicate_succ]
private lemma prefixSuffixWeight_singleFlip_zeros (m : ℕ) :
    prefixSuffixWeight (true :: List.replicate m false) (List.replicate m false) = 2 ^ m - 1 := by
  rw [prefixSuffixWeight_eq_sum_drop (by simp), List.length_cons, List.length_replicate,
    Nat.add_sub_cancel, ← sum_two_pow_range_nat]
  refine Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun hne ↦ absurd ?_ hne
  rw [Finset.mem_range] at hi; rw [List.take_replicate, Nat.min_eq_left (by omega),
    drop_singleFlip_of_lt hi, List.replicate_succ]
private lemma prefixSuffixWeight_singleFlip_cons_true (m : ℕ) (z' : List Bool)
    (hz' : z'.length = m) :
    prefixSuffixWeight (true :: List.replicate (m + 1) false) (true :: z') = 0 := by
  rw [prefixSuffixWeight_eq_sum_drop (by simp [hz'])]
  refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
  simp only [Finset.mem_range, List.length_cons, List.length_replicate,
    Nat.add_sub_cancel] at hi heq
  rw [List.take_succ_cons, drop_singleFlip_of_lt hi] at heq; injection heq with h1; cases h1
private lemma prefixSuffixWeight_singleFlip_false_true (k : ℕ) :
    prefixSuffixWeight (true :: List.replicate (k + 2) false)
      (false :: true :: List.replicate k false) = 1 := by
  rw [prefixSuffixWeight_eq_sum_drop (by simp), List.length_cons, List.length_replicate,
    Nat.add_sub_cancel, Finset.sum_range_succ']; simp only [zero_add, Nat.sub_zero, pow_zero]
  have h0 : (false :: true :: List.replicate k false).take 1 =
      (true :: List.replicate (k + 2) false).drop (k + 2) := by
    simp [show k + 2 = (k + 1) + 1 by omega, List.drop_replicate]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
  suffices hrest : (∑ i ∈ Finset.range (k + 1),
      if (false :: true :: List.replicate k false).take (i + 1 + 1) =
        (true :: List.replicate (k + 2) false).drop (k + 2 - (i + 1)) then 2 ^ (i + 1) else 0) = 0
    by omega
  refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
  rw [Finset.mem_range] at hi; rw [List.take_succ_cons, List.take_succ_cons,
    drop_singleFlip_of_lt (by omega : i + 1 < k + 2), List.replicate_succ] at heq
  injection heq with _ h2; injection h2 with h2'; cases h2'
private lemma wordOfNat_replicate_false (k : ℕ) : wordOfNat k 0 = List.replicate k false := by
  rw [← binWordVal_inj_of_length_eq (by simp)]; simp
private lemma wordOfNat_replicate_true (k : ℕ) :
    wordOfNat k (2 ^ k - 1) = List.replicate k true := by
  rw [← binWordVal_inj_of_length_eq (by simp),
    binWordVal_wordOfNat_of_lt (by have := Nat.two_pow_pos k; omega), binWordVal_replicate_true]
private lemma wordOfNat_two_pow_pred (k : ℕ) :
    wordOfNat (k + 1) (2 ^ k) = true :: List.replicate k false := by
  rw [← binWordVal_inj_of_length_eq (by simp), binWordVal_wordOfNat_of_lt
    (Nat.pow_lt_pow_right (by omega) (by omega)), binWordVal_cons]; simp
private lemma wordOfNat_false_true_zeros (k : ℕ) :
    wordOfNat (k + 2) (2 ^ k) = false :: true :: List.replicate k false := by
  rw [← binWordVal_inj_of_length_eq (by simp), binWordVal_wordOfNat_of_lt
    (Nat.pow_lt_pow_right (by omega) (by omega)), binWordVal_cons, binWordVal_cons]; simp
private lemma wordOfNat_true_true_zeros (k : ℕ) :
    wordOfNat (k + 2) (3 * 2 ^ k) = true :: true :: List.replicate k false := by
  have hlt : 3 * 2 ^ k < 2 ^ (k + 2) := by
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]; have := Nat.two_pow_pos k; omega
  rw [← binWordVal_inj_of_length_eq (by simp), binWordVal_wordOfNat_of_lt hlt, binWordVal_cons,
    binWordVal_cons]; simp; ring
private lemma prefixSuffixWeightNat_self_pow (w : List Bool) :
    prefixSuffixWeightNat w (2 ^ (w.length - 1)) =
      prefixSuffixWeight w (List.replicate (w.length - 1) false) := by
  rw [prefixSuffixWeightNat_def, Nat.mod_self, wordOfNat_replicate_false]
private lemma prefixSuffixWeightNat_zero (w : List Bool) :
    prefixSuffixWeightNat w 0 = prefixSuffixWeight w (List.replicate (w.length - 1) false) := by
  rw [prefixSuffixWeightNat_def, Nat.zero_mod, wordOfNat_replicate_false]
private lemma singleFlip_weight_half (m : ℕ) :
    prefixSuffixWeightNat (true :: List.replicate (m + 1) false) (2 ^ (m + 1)) =
      2 ^ (m + 1) - 1 := by
  have h := prefixSuffixWeightNat_self_pow (true :: List.replicate (m + 1) false)
  simp only [List.length_cons, List.length_replicate, Nat.add_sub_cancel] at h
  exact h.trans (prefixSuffixWeight_singleFlip_zeros (m + 1))
private lemma singleFlip_scaled_eq (m : ℕ) {s : ℕ} (hs0 : 0 < s) (hs : s < 2 ^ (m + 2)) :
    (2 : ℝ) ^ (2 * m + 2) * varForcingScalar (true :: List.replicate (m + 1) false) s =
      (2 : ℝ) ^ (m + 1) -
        ((prefixSuffixWeightNat (true :: List.replicate (m + 1) false)
            ((2 ^ (m + 1) + s) / 2) : ℝ) +
          (prefixSuffixWeightNat (true :: List.replicate (m + 1) false)
            ((2 ^ (m + 2) + 2 ^ (m + 1) - s) / 2) : ℝ)) := by
  set u := true :: List.replicate (m + 1) false; have hlen : u.length = m + 2 := by simp [u]
  have hW : binWordVal u = 2 ^ (m + 1) := by dsimp [u]; rw [binWordVal_cons]; simp
  have hsc := two_pow_two_mul_sub_two_mul_varForcingScalar (w := u) (by omega)
    (by rw [hW, pow_succ]; omega) hs0 (hlen.symm ▸ hs)
  have hlt_m : 2 ^ m < 2 ^ (u.length - 1) := by
    rw [hlen, show m + 2 - 1 = m + 1 by omega]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hov0 : prefixSuffixWeightNat u (2 ^ m) = 0 := by
    rw [prefixSuffixWeightNat_of_lt hlt_m, hlen, show m + 2 - 1 = m + 1 by omega,
      wordOfNat_two_pow_pred m]
    exact prefixSuffixWeight_singleFlip_cons_true m _ List.length_replicate
  rw [hlen, show m + 2 - 1 = m + 1 by omega, show 2 * (m + 2) - 2 = 2 * m + 2 by omega, hW,
    show 2 ^ (m + 1) / 2 = 2 ^ m by rw [pow_succ]; omega, hov0] at hsc
  push_cast at hsc; linarith
private lemma two_pow_add_one_two_three (k : ℕ) :
    2 ^ (k + 1) = 2 * 2 ^ k ∧ 2 ^ (k + 2) = 4 * 2 ^ k ∧ 2 ^ (k + 3) = 8 * 2 ^ k := by
  rw [pow_add, pow_add, pow_add]; norm_num; exact ⟨by ring, by ring, by ring⟩
/-! ### 3. Exceptional cases (ii), (iii), (iv) and suffix-overlap inequalities -/
/-- Case (ii) of Lemma 6.3 (`2 ≤ |w|`, `t ≡ 2^{|w|-1} (mod 2^{|w|})`):
`q^w_t = 2^{-(|w|-1)} (2^{-(|w|-2)} - 1)` for `IsSingleFlipWord w`. -/
theorem varForcingScalar_of_singleFlip_half {w : List Bool} (hw : 2 ≤ w.length)
    (hflip : IsSingleFlipWord w) {t : ℕ} (ht : t % 2 ^ w.length = 2 ^ (w.length - 1)) :
    varForcingScalar w t = (1 / (2 : ℝ) ^ (w.length - 1)) * (1 / (2 : ℝ) ^ (w.length - 2) - 1) := by
  obtain ⟨u, v, hv, hlen, hq_eq, hsf_iff, _⟩ := exists_append_false_rep hw
  rw [hq_eq, varForcingScalar_mod (hlen ▸ hw) t, hlen, ht, ← hlen]
  have hform := (isSingleFlipWord_of_append_false (hlen ▸ hw) hv).mp (hsf_iff.mp hflip)
  set m := u.length - 2; have hlen_u : u.length = m + 2 := by omega
  have hu_eq : u = true :: List.replicate (m + 1) false := by
    rw [hform, show u.length - 1 = m + 1 by omega]
  have hsc := singleFlip_scaled_eq m (Nat.two_pow_pos (m + 1))
    (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [show (2 ^ (m + 1) + 2 ^ (m + 1)) / 2 = 2 ^ (m + 1) by omega,
    show (2 ^ (m + 2) + 2 ^ (m + 1) - 2 ^ (m + 1)) / 2 = 2 ^ (m + 1) by
      rw [Nat.add_sub_cancel, pow_succ]; omega,
    singleFlip_weight_half m, ← hu_eq, Nat.cast_sub (Nat.one_le_two_pow (n := m + 1))] at hsc
  push_cast at hsc; rw [hlen_u, show m + 2 - 1 = m + 1 by omega]
  have hrhs : (2 : ℝ) ^ (2 * m + 2) *
      ((1 / (2 : ℝ) ^ (m + 1)) * (1 / (2 : ℝ) ^ m - 1)) = 2 - (2 : ℝ) ^ (m + 1) := by
    rw [show (2 : ℝ) ^ (2 * m + 2) = (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ m * 2) by
      rw [← pow_succ, ← pow_add, show m + 1 + (m + 1) = 2 * m + 2 by omega]]
    field_simp; rw [pow_succ]; ring
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ (2 * m + 2) ≠ 0) (by linarith)
/-- Case (iii) of Lemma 6.3 (`2 ≤ |w|`, `t ≡ 2^{|w|-1} ± 1 (mod 2^{|w|})`):
`q^w_t = 2^{-(2|w|-2)}` for `IsSingleFlipWord w`. -/
theorem varForcingScalar_of_singleFlip_adj {w : List Bool} (hw : 2 ≤ w.length)
    (hflip : IsSingleFlipWord w) {t : ℕ}
    (ht : t % 2 ^ w.length = 2 ^ (w.length - 1) + 1 ∨ t % 2 ^ w.length = 2 ^ (w.length - 1) - 1) :
    varForcingScalar w t = 1 / (2 : ℝ) ^ (2 * w.length - 2) := by
  obtain ⟨u, v, hv, hlen, hq_eq, hsf_iff, _⟩ := exists_append_false_rep hw
  have hu : 2 ≤ u.length := hlen ▸ hw; rw [hq_eq, varForcingScalar_mod hu t, ← hlen]
  suffices hsub : varForcingScalar u (2 ^ (u.length - 1) - 1) = 1 / (2 : ℝ) ^ (2 * u.length - 2) by
    rcases (by simpa [hlen] using ht : t % 2 ^ u.length = 2 ^ (u.length - 1) + 1 ∨
        t % 2 ^ u.length = 2 ^ (u.length - 1) - 1) with h1 | h2
    · have hp := two_pow_eq_two_mul_pred (by omega : 1 ≤ u.length)
      have := Nat.two_pow_pos (u.length - 1)
      rw [h1, show 2 ^ (u.length - 1) + 1 = 2 ^ u.length - (2 ^ (u.length - 1) - 1) by omega,
        varForcingScalar_two_pow_sub hu (by omega), hsub]
    · rw [h2, hsub]
  have hform := (isSingleFlipWord_of_append_false hu hv).mp (hsf_iff.mp hflip)
  set m := u.length - 2; have hlen_u : u.length = m + 2 := by omega
  have hu_eq : u = true :: List.replicate (m + 1) false := by
    rw [hform, show u.length - 1 = m + 1 by omega]
  have hm_pos : 2 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  have h2m : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
  have hsc := singleFlip_scaled_eq m (s := 2 ^ (m + 1) - 1) (by omega) (by omega)
  have hf1 : prefixSuffixWeightNat u (2 ^ (m + 1) - 1) = 0 := by
    rw [prefixSuffixWeightNat_of_lt (by rw [hlen_u, show m + 2 - 1 = m + 1 by omega]; omega),
      show u.length - 1 = m + 1 by omega, wordOfNat_replicate_true,
      show m + 1 = u.length - 1 by omega]
    exact prefixSuffixWeight_replicate_true_of_append_false hv
  rw [show (2 ^ (m + 1) + (2 ^ (m + 1) - 1)) / 2 = 2 ^ (m + 1) - 1 by omega,
    show (2 ^ (m + 2) + 2 ^ (m + 1) - (2 ^ (m + 1) - 1)) / 2 = 2 ^ (m + 1) by omega,
    singleFlip_weight_half m, ← hu_eq, hf1, Nat.cast_sub (by omega : 1 ≤ 2 ^ (m + 1))] at hsc
  push_cast at hsc; rw [hlen_u, show m + 2 - 1 = m + 1 by omega,
    show 2 * (m + 2) - 2 = 2 * m + 2 by omega,
    eq_div_iff (by positivity : (2 : ℝ) ^ (2 * m + 2) ≠ 0)]; linarith
/-- Odd-multiple single-flip identity (`3 ≤ |w|`, `u` odd):
`q^w_{2^{|w|-2} u} = 2^{-(|w|-1)} - 2^{-(2|w|-2)}`. -/
theorem varForcingScalar_two_pow_sub_two_mul_odd {w : List Bool} (hw : 3 ≤ w.length)
    (hflip : IsSingleFlipWord w) {u : ℕ} (hu : u % 2 = 1) :
    varForcingScalar w (2 ^ (w.length - 2) * u) =
      1 / (2 : ℝ) ^ (w.length - 1) - 1 / (2 : ℝ) ^ (2 * w.length - 2) := by
  obtain ⟨v, _, hz, hlen, hq_eq, hsf_iff, _⟩ := exists_append_false_rep (by omega : 2 ≤ w.length)
  have hv2 : 2 ≤ v.length := (by omega); rw [hq_eq, varForcingScalar_mod hv2 _, ← hlen]
  set k := v.length - 3; have hlen_v : v.length = k + 3 := by omega
  have hv_eq : v = true :: List.replicate (k + 2) false := by
    rw [(isSingleFlipWord_of_append_false hv2 hz).mp (hsf_iff.mp hflip),
      show v.length - 1 = k + 2 by omega]
  have hk0 := Nat.two_pow_pos k; obtain ⟨hp1, hp2, hp3⟩ := two_pow_add_one_two_three k
  suffices hbase : varForcingScalar v (2 ^ (k + 1)) =
      1 / (2 : ℝ) ^ (v.length - 1) - 1 / (2 : ℝ) ^ (2 * v.length - 2) by
    have hs_mod : (2 ^ (v.length - 2) * u) % 2 ^ v.length = 2 ^ (k + 1) * (u % 4) := by
      rw [hlen_v, show k + 3 - 2 = k + 1 by omega,
        show 2 ^ (k + 3) = 2 ^ (k + 1) * 4 by rw [hp3, hp1]; ring, Nat.mul_mod_mul_left]
    rw [hs_mod]; rcases (by omega : u % 4 = 1 ∨ u % 4 = 3) with h1 | h3
    · rw [h1, mul_one, hbase]
    · rw [h3, show 2 ^ (k + 1) * 3 = 2 ^ v.length - 2 ^ (k + 1) by rw [hlen_v, hp3, hp1]; omega,
        varForcingScalar_two_pow_sub hv2 (by rw [hlen_v, hp3, hp1]; omega), hbase]
  have hsc := singleFlip_scaled_eq (k + 1) (Nat.two_pow_pos (k + 1))
    (Nat.pow_lt_pow_right (by omega) (by omega))
  have hf_q : prefixSuffixWeightNat v (5 * 2 ^ k) = 1 := by
    rw [prefixSuffixWeightNat_def, hlen_v, show k + 3 - 1 = k + 2 by omega, hp2,
      show 5 * 2 ^ k = 4 * 2 ^ k + 2 ^ k by ring, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega), wordOfNat_false_true_zeros k]
    (conv_lhs => rw [hv_eq]); exact prefixSuffixWeight_singleFlip_false_true k
  have hf_3 : prefixSuffixWeightNat v (3 * 2 ^ k) = 0 := by
    rw [prefixSuffixWeightNat_of_lt (by rw [hlen_v, show k + 3 - 1 = k + 2 by omega, hp2]; omega),
      hlen_v, show k + 3 - 1 = k + 2 by omega, wordOfNat_true_true_zeros k]
    (conv_lhs => rw [hv_eq]); exact prefixSuffixWeight_singleFlip_cons_true (k + 1) _ (by simp)
  rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega, ← hv_eq,
    show (2 ^ (k + 2) + 2 ^ (k + 1)) / 2 = 3 * 2 ^ k by omega,
    show (2 ^ (k + 3) + 2 ^ (k + 2) - 2 ^ (k + 1)) / 2 = 5 * 2 ^ k by omega, hf_3, hf_q] at hsc
  norm_num at hsc; rw [hlen_v, show k + 3 - 1 = k + 2 by omega,
    show 2 * (k + 3) - 2 = 2 * k + 4 by omega]
  have hrhs : (2 : ℝ) ^ (2 * k + 4) *
      (1 / (2 : ℝ) ^ (k + 2) - 1 / (2 : ℝ) ^ (2 * k + 4)) = (2 : ℝ) ^ (k + 2) - 1 := by
    rw [show (2 : ℝ) ^ (2 * k + 4) = (2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) by
      rw [← pow_add, show k + 2 + (k + 2) = 2 * k + 4 by omega]]; field_simp
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ (2 * k + 4) ≠ 0) (by linarith)
private lemma eq_replicate_false_or_append_true_zeros :
    ∀ v : List Bool, v = List.replicate v.length false ∨
      ∃ (p : List Bool) (s : ℕ), v = p ++ [true] ++ List.replicate s false
  | [] => Or.inl rfl
  | b :: v => (eq_replicate_false_or_append_true_zeros v).elim
      (fun hv ↦ b.casesOn (Or.inl (by simp [List.replicate_succ, ← hv]))
        (Or.inr ⟨[], v.length, by simp [← hv]⟩))
      (fun ⟨p, s, hv⟩ ↦ Or.inr ⟨b :: p, s, by simp [hv]⟩)
private lemma append_false_trailing_decomp {u v : List Bool} (hv : u = v ++ [false])
    (h0 : u ≠ List.replicate u.length false)
    (hsf : u ≠ true :: List.replicate (u.length - 1) false) :
    ∃ (b₀ : Bool) (y : List Bool) (k₀ : ℕ), 1 ≤ k₀ ∧ y.length + 2 + k₀ = u.length ∧
      u = b₀ :: (y ++ [true] ++ List.replicate k₀ false) := by
  obtain ⟨p, s_z, hv_decomp⟩ := (eq_replicate_false_or_append_true_zeros v).resolve_left fun hv0 ↦
    h0 (by rw [show u.length = v.length + 1 by rw [hv]; simp, List.replicate_succ', hv];
           exact congrArg (· ++ [false]) hv0)
  have hp_ne : p ≠ [] := fun hp0 ↦ hsf <| by
    have hlen_u : u.length - 1 = s_z + 1 := by rw [hv, hv_decomp, hp0]; simp
    rw [hlen_u, hv, hv_decomp, hp0]; simp [List.replicate_succ']
  obtain ⟨b₀, y, rfl⟩ : ∃ b₀ y, p = b₀ :: y :=
    ⟨p.head hp_ne, p.tail, (List.cons_head_tail hp_ne).symm⟩
  have hu_form : u = b₀ :: (y ++ [true] ++ List.replicate (s_z + 1) false) := by
    rw [hv, hv_decomp]; simp only [List.cons_append, List.append_assoc, ← List.replicate_succ']
  exact ⟨b₀, y, s_z + 1, by omega,
    by have := congrArg List.length hu_form; simp at this; omega, hu_form⟩
private lemma prefixSuffixWeight_zeros_of_trailing_zeros {b₀ : Bool} {y : List Bool} {s : ℕ} :
    prefixSuffixWeight (b₀ :: (y ++ [true] ++ List.replicate s false))
      (List.replicate (y.length + 1 + s) false) ≤ 2 ^ s - 1 := by
  set w := b₀ :: (y ++ [true] ++ List.replicate s false)
  have hw_len : w.length = y.length + 2 + s := by simp [w]; omega
  rw [prefixSuffixWeight_eq_sum_drop (by simp [hw_len]), hw_len,
    show y.length + 2 + s - 1 = s + (y.length + 1) by omega, Finset.sum_range_add]
  have hright : (∑ x ∈ Finset.range (y.length + 1),
      if (List.replicate (y.length + 1 + s) false).take (s + x + 1) =
        w.drop (s + (y.length + 1) - (s + x)) then 2 ^ (s + x) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
    rw [Finset.mem_range] at hx; have hget := congrArg (fun l : List Bool ↦ l[x]?) heq
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_replicate,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : x < y.length + 1 + s) h),
      List.getElem?_drop] at hget
    have hw_idx : w[(s + (y.length + 1) - (s + x)) + x]? = some true := by
      have hw_split : w = (b₀ :: y) ++ ([true] ++ List.replicate s false) := by simp [w]
      rw [show (s + (y.length + 1) - (s + x)) + x = (b₀ :: y).length by simp; omega,
        hw_split, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    rw [hw_idx] at hget; simp at hget
  rw [hright, add_zero]; exact sum_range_ite_two_pow_le _ _
private lemma prefixSuffixWeight_tail_of_trailing_zeros {b₀ : Bool} {y : List Bool} {s : ℕ} :
    prefixSuffixWeight (b₀ :: (y ++ [true] ++ List.replicate s false))
      (y ++ [true] ++ List.replicate s false) ≤ 2 ^ (y.length + s) + 2 ^ y.length - 1 := by
  set z := y ++ [true] ++ List.replicate s false; set w := b₀ :: z
  have hw_len : w.length = y.length + 2 + s := by simp [w, z]; omega
  rw [prefixSuffixWeight_eq_sum_drop (by simp [z, hw_len]; omega), hw_len,
    show y.length + 2 + s - 1 = (y.length + s) + 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_add]
  have hmid : (∑ x ∈ Finset.range s,
      if z.take (y.length + x + 1) = w.drop ((y.length + s) + 1 - (y.length + x))
        then 2 ^ (y.length + x) else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
    rw [Finset.mem_range] at hx; have hget := congrArg (fun l : List Bool ↦ l[y.length]?) heq
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at hget
    have hz_idx : z[y.length]? = some true := by
      rw [show z = y ++ ([true] ++ List.replicate s false) by simp [z],
        List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have hw_idx : w[((y.length + s) + 1 - (y.length + x)) + y.length]? = some false := by
      rw [show w = (b₀ :: y ++ [true]) ++ List.replicate s false by simp [w, z],
        List.getElem?_append_right (by simp; omega), List.getElem?_replicate,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by simp; omega) h)]
    rw [hz_idx, hw_idx] at hget; simp at hget
  rw [hmid, add_zero]
  have hleft := sum_range_ite_two_pow_le y.length
    (fun x ↦ z.take (x + 1) = w.drop ((y.length + s) + 1 - x))
  have htop : (if z.take (y.length + s + 1) =
      w.drop ((y.length + s) + 1 - (y.length + s)) then 2 ^ (y.length + s) else 0) ≤
      2 ^ (y.length + s) := by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
  have := Nat.one_le_two_pow (n := y.length); omega
/-- Case (iv) of Lemma 6.3 (`3 ≤ |w|`): for `IsDoublePrefixWord w` and
`t ≡ ± 2^{|w|-2} (mod 2^{|w|})`, `2^{-(2|w|-2)} ≤ q^w_t`. -/
theorem varForcingScalar_of_doublePrefix_quarter {w : List Bool} (hw : 3 ≤ w.length)
    (hdbl : IsDoublePrefixWord w) {t : ℕ}
    (ht : t % 2 ^ w.length = 2 ^ (w.length - 2) ∨
      t % 2 ^ w.length = 2 ^ w.length - 2 ^ (w.length - 2)) :
    1 / (2 : ℝ) ^ (2 * w.length - 2) ≤ varForcingScalar w t := by
  obtain ⟨u, v, hv, hlen, hq_eq, _, hdbl_iff⟩ := exists_append_false_rep (by omega : 2 ≤ w.length)
  have hu2 : 2 ≤ u.length := (by omega); rw [hq_eq, varForcingScalar_mod hu2 t, ← hlen]
  set m := u.length - 3; have hlen_u : u.length = m + 3 := by omega
  have hpow0 := Nat.two_pow_pos m; obtain ⟨hp1, hp2, hp3⟩ := two_pow_add_one_two_three m
  suffices hbase : 1 / (2 : ℝ) ^ (2 * u.length - 2) ≤ varForcingScalar u (2 ^ (m + 1)) by
    rcases (by simpa [← hlen, hlen_u, show m + 3 - 2 = m + 1 by omega] using ht :
        t % 2 ^ u.length = 2 ^ (m + 1) ∨ t % 2 ^ u.length = 2 ^ u.length - 2 ^ (m + 1)) with h1 | h2
    · rwa [h1]
    · rwa [h2, varForcingScalar_two_pow_sub hu2 (by rw [hlen_u, hp3, hp1]; omega)]
  have hform := (isDoublePrefixWord_of_append_false (hlen ▸ hw) hv).mp (hdbl_iff.mp hdbl)
  obtain ⟨b₀, hu_eq⟩ : ∃ b₀ : Bool, u = b₀ :: ([] ++ [true] ++ List.replicate (m + 1) false) :=
    hform.elim (fun h1 ↦ ⟨false, by simpa [show u.length - 2 = m + 1 by omega] using h1⟩)
      (fun h2 ↦ ⟨true, by simpa [show u.length - 2 = m + 1 by omega] using h2⟩)
  have hW : binWordVal u = 2 ^ (m + 2) * b₀.toNat + 2 ^ (m + 1) := by
    rw [hu_eq, List.nil_append, List.singleton_append, binWordVal_cons, binWordVal_cons]; simp
  have hsc := two_pow_two_mul_sub_two_mul_varForcingScalar hu2
    (binWordVal_even_of_append_false hv) (t := 2 ^ (m + 1)) (by omega) (by rw [hlen_u]; omega)
  have hbd_zeros : prefixSuffixWeightNat u 0 ≤ 2 ^ (m + 1) - 1 := by
    rw [prefixSuffixWeightNat_zero, hlen_u, show m + 3 - 1 = [].length + 1 + (m + 1) by simp; omega]
    (conv_lhs => rw [hu_eq]); exact prefixSuffixWeight_zeros_of_trailing_zeros
  have hbd_tail : prefixSuffixWeightNat u (2 ^ (m + 1)) ≤ 2 ^ (m + 1) := by
    rw [prefixSuffixWeightNat_of_lt (by rw [hlen_u, show m + 3 - 1 = m + 2 by omega]; omega),
      hlen_u, show m + 3 - 1 = m + 2 by omega,
      show wordOfNat (m + 2) (2 ^ (m + 1)) = [] ++ [true] ++ List.replicate (m + 1) false by
        simpa using wordOfNat_two_pow_pred (m + 1)]
    (conv_lhs => rw [hu_eq])
    simpa using prefixSuffixWeight_tail_of_trailing_zeros (b₀ := b₀) (y := []) (s := m + 1)
  have hsum_le : prefixSuffixWeightNat u ((binWordVal u + 2 ^ (m + 1)) / 2) +
      prefixSuffixWeightNat u ((2 ^ u.length + binWordVal u - 2 ^ (m + 1)) / 2) + 1 ≤
      2 ^ (m + 2) := by
    rw [← prefixSuffixWeightNat_mod u ((binWordVal u + _) / 2),
      ← prefixSuffixWeightNat_mod u ((2 ^ u.length + _ - _) / 2),
      hlen_u, show m + 3 - 1 = m + 2 by omega, hW]
    cases b₀ <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, zero_add]
    · rw [show (2 ^ (m + 1) + 2 ^ (m + 1)) / 2 = 2 ^ (m + 1) by omega,
        show (2 ^ (m + 3) + 2 ^ (m + 1) - 2 ^ (m + 1)) / 2 = 2 ^ (m + 2) by omega,
        Nat.mod_self, Nat.mod_eq_of_lt (by omega : 2 ^ (m + 1) < 2 ^ (m + 2))]; omega
    · rw [show (2 ^ (m + 2) + 2 ^ (m + 1) + 2 ^ (m + 1)) / 2 = 2 ^ (m + 2) by omega,
        show (2 ^ (m + 3) + (2 ^ (m + 2) + 2 ^ (m + 1)) - 2 ^ (m + 1)) / 2 =
          2 ^ (m + 2) + 2 ^ (m + 1) by omega, Nat.mod_self, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : 2 ^ (m + 1) < 2 ^ (m + 2))]; omega
  have hc : (prefixSuffixWeightNat u ((binWordVal u + 2 ^ (m + 1)) / 2) : ℝ) +
      (prefixSuffixWeightNat u ((2 ^ u.length + binWordVal u - 2 ^ (m + 1)) / 2) : ℝ) + 1 ≤
      (2 : ℝ) ^ (m + 2) := by exact_mod_cast hsum_le
  rw [hlen_u] at hc
  rw [hlen_u, show m + 3 - 1 = m + 2 by omega, show 2 * (m + 3) - 2 = 2 * m + 4 by omega] at hsc
  rw [hlen_u, show 2 * (m + 3) - 2 = 2 * m + 4 by omega,
    div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 4))]
  linarith [Nat.cast_nonneg (α := ℝ) (prefixSuffixWeightNat u (binWordVal u / 2))]
private lemma two_pow_sum_le_of_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ a + 2 ^ b ≤ 2 ^ (a + b - 1) + 2 := by
  have := Nat.one_le_two_pow (n := a - 1); have := Nat.one_le_two_pow (n := b - 1)
  rw [two_pow_eq_two_mul_pred ha, two_pow_eq_two_mul_pred hb,
    two_pow_eq_two_mul_pred (by omega : 1 ≤ a + b - 1),
    show a + b - 1 - 1 = (a - 1) + (b - 1) by omega, pow_add]; nlinarith
/-- Overlap pair bound in Lemma 6.3 Subcases Ia & IIa (`s / 2 = binWordVal u / 2`). -/
theorem prefixSuffixWeightNat_pair_of_div_eq {u v : List Bool} (hlen3 : 3 ≤ u.length)
    (hv : u = v ++ [false]) {s : ℕ} (hs0 : 0 < s) (hslt : s < 2 ^ u.length)
    (hnot2 : ¬ (IsSingleFlipWord u ∧ s = 2 ^ (u.length - 1)))
    (hnot3 : ¬ (IsSingleFlipWord u ∧ (s = 2 ^ (u.length - 1) + 1 ∨ s = 2 ^ (u.length - 1) - 1)))
    (hnot4 : ¬ (IsDoublePrefixWord u ∧
      (s = 2 ^ (u.length - 2) ∨ s = 2 ^ u.length - 2 ^ (u.length - 2))))
    (hrW' : s / 2 = binWordVal u / 2) :
    prefixSuffixWeightNat u ((binWordVal u + s) / 2) +
        prefixSuffixWeightNat u ((2 ^ u.length + binWordVal u - s) / 2) ≤
      3 * 2 ^ (u.length - 3) + 2 * prefixSuffixWeightNat u (binWordVal u / 2) := by
  set K := 2 ^ (u.length - 3); have hK : 0 < K := Nat.two_pow_pos _
  obtain ⟨h2K, h4K, h8K⟩ : 2 ^ (u.length - 2) = 2 * K ∧ 2 ^ (u.length - 1) = 4 * K ∧
      2 ^ u.length = 8 * K := by
    have := two_pow_add_one_two_three (u.length - 3)
    rwa [show u.length - 3 + 1 = u.length - 2 by omega, show u.length - 3 + 2 = u.length - 1 by
      omega, show u.length - 3 + 3 = u.length by omega] at this
  set W := binWordVal u; have hW_even := binWordVal_even_of_append_false hv
  set W' := W / 2; have hW_eq : W = 2 * W' := by omega
  have hW'_lt : W' < 4 * K := by have := binWordVal_lt_two_pow u; omega
  have hx1 : prefixSuffixWeightNat u ((W + s) / 2) = prefixSuffixWeight u (u.drop 1) := by
    rw [show (W + s) / 2 = W by omega, prefixSuffixWeightNat_def, wordOfNat_binWordVal_mod_tail]
  by_cases hu_zeros : u = List.replicate u.length false
  · have hW0 : W = 0 := by dsimp [W]; conv_lhs => rw [hu_zeros]; simp
    have hs1 : s = 1 := by dsimp [W'] at hrW'; omega
    have hx2 : prefixSuffixWeightNat u ((2 ^ u.length + W - s) / 2) = 0 := by
      rw [show (2 ^ u.length + W - s) / 2 = 2 ^ (u.length - 1) - 1 by omega,
        prefixSuffixWeightNat_of_lt (by omega), wordOfNat_replicate_true,
        prefixSuffixWeight_replicate_true_of_append_false hv]
    have htail0 : u.drop 1 = List.replicate (u.length - 1) false := by
      (conv_lhs => rw [hu_zeros]); simp [List.drop_replicate]
    rw [hx1, hx2, htail0, show W' = 0 by omega, prefixSuffixWeightNat_zero]; omega
  · have hu_ne_sf : u ≠ true :: List.replicate (u.length - 1) false := fun hsf ↦ by
      have : binWordVal u = 4 * K := by conv_lhs => rw [hsf]; simp [binWordVal_cons, h4K]
      rcases (by dsimp [W', W] at hrW'; omega : s = 4 * K ∨ s = 4 * K + 1) with hs | hs
      · exact hnot2 ⟨Or.inr hsf, by omega⟩
      · exact hnot3 ⟨Or.inr hsf, Or.inl (by omega)⟩
    obtain ⟨b₀, y, k₀, hk₀_pos, hy_len, hu_form⟩ :=
      append_false_trailing_decomp hv hu_zeros hu_ne_sf
    have hbd_tail : prefixSuffixWeight u (u.drop 1) ≤ 2 * K + 2 ^ y.length - 1 := by
      rw [← h2K]; conv_lhs => rw [hu_form]
      simpa [List.drop_one, show y.length + k₀ = u.length - 2 by omega] using
        prefixSuffixWeight_tail_of_trailing_zeros (b₀ := b₀) (y := y) (s := k₀)
    rcases Nat.even_or_odd' s with ⟨r, rfl | rfl⟩
    · rw [show 2 * r / 2 = r by omega] at hrW'
      have hx2 : prefixSuffixWeightNat u ((2 ^ u.length + W - 2 * r) / 2) =
          prefixSuffixWeight u (List.replicate (u.length - 1) false) := by
        rw [show (2 ^ u.length + W - 2 * r) / 2 = 2 ^ (u.length - 1) by omega,
          prefixSuffixWeightNat_self_pow]
      have hy_ne_nil : y ≠ [] := fun hy0 ↦ by
        subst hy0; rw [List.length_nil, zero_add] at hy_len
        have hk₀ : k₀ = u.length - 2 := by omega
        have hdbl_u : IsDoublePrefixWord u := by
          rw [isDoublePrefixWord_of_append_false hlen3 hv, hu_form, hk₀]; cases b₀ <;> simp
        have hW_form : binWordVal u = 4 * K * b₀.toNat + 2 * K := by
          conv_lhs => rw [hu_form, hk₀]
          simp [binWordVal_cons, show u.length - 2 + 1 = u.length - 1 by omega, h4K, h2K]
        have hW'_cases : W' = K ∨ W' = 3 * K := by
          dsimp [W', W]; rw [hW_form]
          cases b₀ <;> simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, zero_add]
            <;> [left; right] <;> omega
        exact hnot4 ⟨hdbl_u, by rcases hW'_cases with h | h <;> [left; right] <;> omega⟩
      have hbd_zeros : prefixSuffixWeight u (List.replicate (u.length - 1) false) ≤ 2 ^ k₀ - 1 := by
        rw [show u.length - 1 = y.length + 1 + k₀ by omega]; conv_lhs => rw [hu_form]
        exact prefixSuffixWeight_zeros_of_trailing_zeros
      have hprod := two_pow_sum_le_of_pos (List.length_pos_iff_ne_nil.mpr hy_ne_nil) hk₀_pos
      rw [show y.length + k₀ - 1 = u.length - 3 by omega] at hprod
      have := Nat.one_le_two_pow (n := y.length); have := Nat.one_le_two_pow (n := k₀)
      rw [hx1, hx2]; omega
    · rw [show (2 * r + 1) / 2 = r by omega] at hrW'
      have hx2 : prefixSuffixWeightNat u ((2 ^ u.length + W - (2 * r + 1)) / 2) = 0 := by
        rw [show (2 ^ u.length + W - (2 * r + 1)) / 2 = 2 ^ (u.length - 1) - 1 by omega,
          prefixSuffixWeightNat_of_lt (by omega), wordOfNat_replicate_true,
          prefixSuffixWeight_replicate_true_of_append_false hv]
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : y.length ≤ u.length - 3)
      rw [hx1, hx2]; omega
/-- When `w = u₀ ++ [false]` (`3 ≤ |w|`) has `(binWordVal w / 2) % 2 = 1` (`w` ends in `[1, 0]`),
`2 * prefixSuffixWeight w (w.drop 2 ++ [b]) ≤ 3 * 2 ^ (|w| - 3)`. -/
theorem prefixSuffixWeight_drop_two_append_le {w u₀ : List Bool} (hw : 3 ≤ w.length)
    (hu₀ : w = u₀ ++ [false]) (hodd : (binWordVal w / 2) % 2 = 1) (b : Bool) :
    2 * prefixSuffixWeight w (w.drop 2 ++ [b]) ≤ 3 * 2 ^ (w.length - 3) := by
  have hu₀_ne : u₀ ≠ [] := by rintro rfl; simp [hu₀] at hw
  have hsplit := (List.dropLast_append_getLast hu₀_ne).symm
  have hval : binWordVal w = 2 * (2 * binWordVal u₀.dropLast + (u₀.getLast hu₀_ne).toNat) := by
    rw [hu₀, binWordVal_append]; (conv_lhs => rw [hsplit]); simp [binWordVal_append]
  have hlast : u₀.getLast hu₀_ne = true := by
    rw [hval] at hodd; cases hb : u₀.getLast hu₀_ne <;> simp [hb] at hodd ⊢
  have hw_tf : w = u₀.dropLast ++ [true, false] := by conv_lhs => rw [hu₀, hsplit, hlast]; simp
  have hp_len : u₀.dropLast.length = w.length - 2 := by
    have := congrArg List.length hw_tf
    rw [List.length_append, List.length_cons, List.length_cons, List.length_nil] at this; omega
  have hw_penult : w[w.length - 2]? = some true := by
    rw [← hp_len]; (conv_lhs => rw [hw_tf]); simp
  have hw_last : w[w.length - 1]? = some false := by
    rw [show w.length - 1 = u₀.dropLast.length + 1 by omega]; (conv_lhs => rw [hw_tf]); simp
  set z := w.drop 2 ++ [b]; have hz_len : z.length = w.length - 1 := by simp [z]; omega
  have hne_tail : z ≠ w.drop 1 := fun heq ↦ by
    have hget := congrArg (fun l : List Bool ↦ l[w.length - 3]?) heq
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop, List.getElem?_drop,
      show 2 + (w.length - 3) = w.length - 1 by omega,
      show 1 + (w.length - 3) = w.length - 2 by omega, hw_last, hw_penult] at hget; simp at hget
  rcases eq_or_lt_of_le hw with hlen3 | hlen4
  · have hle := prefixSuffixWeight_le_of_ne_tail hz_len hne_tail; rw [← hlen3] at hle ⊢; omega
  · have hne_d3 : z.take (w.length - 3) ≠ w.drop 3 := fun heq ↦ by
      have hget := congrArg (fun l : List Bool ↦ l[w.length - 4]?) heq
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_drop, List.getElem?_drop, show 2 + (w.length - 4) = w.length - 2 by omega,
        show 3 + (w.length - 4) = w.length - 1 by omega, hw_penult, hw_last] at hget; simp at hget
    set d := w.length - 4
    have hd0 : (if z.take (d + 1) = w.drop (d + 3 - d) then 2 ^ d else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim <| hne_d3 <| by
        rwa [show d + 1 = w.length - 3 by omega, show d + 3 - d = 3 by omega] at h
    have hd2 : (if z.take (d + 2 + 1) = w.drop (d + 3 - (d + 2)) then 2 ^ (d + 2) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim <| hne_tail <| by
        rwa [show d + 2 + 1 = z.length by omega, List.take_length,
          show z.length - (d + 2) = 1 by omega] at h
    rw [prefixSuffixWeight_eq_sum_drop hz_len, show w.length - 1 = d + 3 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hd0, hd2]
    have hlow := sum_range_ite_two_pow_le d (fun i ↦ z.take (i + 1) = w.drop (d + 3 - i))
    have hmid : (if z.take (d + 1 + 1) = w.drop (d + 3 - (d + 1)) then 2 ^ (d + 1) else 0) ≤
        2 ^ (w.length - 3) := by
      rw [show d + 1 = w.length - 3 by omega]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
    have hp := two_pow_eq_two_mul_pred (by omega : 1 ≤ w.length - 3)
    rw [show w.length - 3 - 1 = d by omega] at hp
    have := Nat.one_le_two_pow (n := d); omega
end Papers.arxiv_2412_15851
