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

public import Papers.arxiv_2412_15851.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dyadic Progressions, the Carry-Stop Partition, and Level-Set Structure

This module formalizes the dyadic carry-stop partition `ℱ_t`, the addition-partner suffix map, the
complement involution, and Proposition 4.2 of Bartosz Sobolewski, *On the behavior of binary
block-counting functions under addition* (`arXiv:2412.15851v1`), under standard Lean axioms:

- **Dyadic progressions & partition** (`Block_counting.tex`, lines 498–506): `dyadicProg`,
  `IsCarrySuffix`, `carryWordSet`, `carryPartition`, `existsUnique_mem_carryWordSet`,
  `sUnion_carryPartition`, `pairwiseDisjoint_carryPartition`.
- **Addition partner & symmetry** (lines 534–543, 620–632): `carryPartnerSuffix`,
  `blockDiff_eq_on_carryWord`, `blockDiff_const_on_carryPartition`, `symmCarryWord`,
  `symmCarryWordEquiv`, `blockDiff_symmCarryWord`.
- **Proposition 4.2 & formalization notes** (`\label{prop:arith_prog}`, lines 508–609):
  `blockDiffSet_eq_sUnion_carryPartition`, `abs_blockDiff_le_of_not_const_word`,
  `blockDiffSet_eq_empty_of_not_const_word`, `blockDiffSet_finite_union_of_const_word` (repaired
  bound `2 ^ max (2 * binLen t + k.natAbs + w.length + 1) (binLen t + k.natAbs + 2 * w.length)`),
  `counterexample_prop_arith_prog_b_two`, and `counterexample_prop_arith_prog_b_four`.
-/

@[expose] public section

namespace Papers.arxiv_2412_15851

/-! ### 1. Dyadic progressions `𝒜(x)` -/

/-- The dyadic progression `𝒜(x) = 2^{|x|} ℕ + [x]_2` of naturals ending with binary suffix `x`. -/
def dyadicProg (x : List Bool) : Set ℕ := Set.range (fun m : ℕ ↦ 2 ^ x.length * m + binWordVal x)
theorem dyadicProg_def (x : List Bool) :
    dyadicProg x = Set.range (fun m : ℕ ↦ 2 ^ x.length * m + binWordVal x) := rfl

/-- Membership in `dyadicProg x` holds iff `n % 2 ^ x.length = binWordVal x`. -/
@[simp, grind =] theorem mem_dyadicProg {x : List Bool} {n : ℕ} :
    n ∈ dyadicProg x ↔ n % 2 ^ x.length = binWordVal x := by
  rw [dyadicProg_def, Set.mem_range]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ⟨n / 2 ^ x.length, by rw [← h, Nat.div_add_mod]⟩⟩
  rw [← hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (binWordVal_lt_two_pow x)]

/-- Every dyadic progression `dyadicProg x` is nonempty. -/
theorem dyadicProg_nonempty (x : List Bool) : (dyadicProg x).Nonempty := ⟨binWordVal x, 0, by simp⟩

/-- Two binary words determine the same dyadic progression if and only if they are equal. -/
theorem dyadicProg_inj {x y : List Bool} : dyadicProg x = dyadicProg y ↔ x = y := by
  refine ⟨fun hxy ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hno_lt : ∀ {a b : List Bool}, dyadicProg a = dyadicProg b → ¬ a.length < b.length := by
    intro a b hab hlt
    have h0 : (binWordVal a) % 2 ^ b.length = binWordVal b := mem_dyadicProg.mp (hab ▸ ⟨0, by simp⟩)
    have h1 : (2 ^ a.length + binWordVal a) % 2 ^ b.length = binWordVal b :=
      mem_dyadicProg.mp (hab ▸ ⟨1, by simp⟩)
    have hpow2 : 2 * 2 ^ a.length ≤ 2 ^ b.length := by
      simpa [pow_succ, mul_comm] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hlt
    have := binWordVal_lt_two_pow a; have := Nat.two_pow_pos a.length
    rw [Nat.mod_eq_of_lt (by omega)] at h0 h1; omega
  have hlen := Nat.le_antisymm (Nat.not_lt.mp (hno_lt hxy.symm)) (Nat.not_lt.mp (hno_lt hxy))
  have hmem : (binWordVal x) % 2 ^ y.length = binWordVal y := mem_dyadicProg.mp (hxy ▸ ⟨0, by simp⟩)
  rw [← hlen, Nat.mod_eq_of_lt (binWordVal_lt_two_pow x)] at hmem
  exact (binWordVal_inj_of_length_eq hlen).mp hmem

/-- For any prefix `v`, `[v ++ x]_2` belongs to `dyadicProg x`. -/
theorem binWordVal_append_mem_dyadicProg (v x : List Bool) :
    binWordVal (v ++ x) ∈ dyadicProg x := ⟨binWordVal v, (binWordVal_append v x).symm⟩

/-- Every element `n ∈ dyadicProg x` is `binWordVal (v ++ x)` for some prefix `v`. -/
theorem exists_binWordVal_append_of_mem_dyadicProg {x : List Bool} {n : ℕ} (hn : n ∈ dyadicProg x) :
    ∃ v : List Bool, binWordVal (v ++ x) = n := by
  rcases hn with ⟨m, rfl⟩; exact ⟨canonicalBin m, by simp⟩

/-! ### 2. Carry-stop suffixes and the partition `ℱ_t` -/

/-- Carry-stopping suffixes `x`: `|x| = h(t)` without carry, or `x = 0 1^s y` with carry. -/
def IsCarrySuffix (t : ℕ) (x : List Bool) : Prop :=
  (x.length = binLen t ∧ binWordVal x + t < 2 ^ binLen t) ∨
    (∃ s : ℕ, ∃ y : List Bool, y.length = binLen t ∧ 2 ^ binLen t ≤ binWordVal y + t ∧
      x = false :: (List.replicate s true ++ y))
theorem isCarrySuffix_def (t : ℕ) (x : List Bool) :
    IsCarrySuffix t x ↔
      (x.length = binLen t ∧ binWordVal x + t < 2 ^ binLen t) ∨
        (∃ s : ℕ, ∃ y : List Bool, y.length = binLen t ∧ 2 ^ binLen t ≤ binWordVal y + t ∧
          x = false :: (List.replicate s true ++ y)) := Iff.rfl

/-- Buffered carry-stopping binary words `u ++ x` with `|u| = ℓ - 1` and `IsCarrySuffix t x`. -/
def carryWordSet (ℓ t : ℕ) : Set (List Bool) :=
  {w : List Bool | ∃ u x : List Bool, u.length = ℓ - 1 ∧ IsCarrySuffix t x ∧ w = u ++ x}
theorem carryWordSet_def (ℓ t : ℕ) :
    carryWordSet ℓ t =
      {w : List Bool | ∃ u x : List Bool, u.length = ℓ - 1 ∧ IsCarrySuffix t x ∧ w = u ++ x} := rfl
/-- The carry-stop family `ℱ_t = {𝒜(w) | w ∈ carryWordSet ℓ t}` of dyadic progressions. -/
def carryPartition (ℓ t : ℕ) : Set (Set ℕ) := dyadicProg '' carryWordSet ℓ t
theorem carryPartition_def (ℓ t : ℕ) : carryPartition ℓ t = dyadicProg '' carryWordSet ℓ t := rfl
/-- Every word `w ∈ carryWordSet ℓ t` has length at least `binLen t + (ℓ - 1)`. -/
theorem length_ge_of_mem_carryWordSet {ℓ t : ℕ} {w : List Bool} (hw : w ∈ carryWordSet ℓ t) :
    binLen t + (ℓ - 1) ≤ w.length := by
  rcases hw with ⟨u, x, hu, ⟨hx, _⟩ | ⟨s, y, hy, _, rfl⟩, rfl⟩
  · simp only [List.length_append, hu, hx]; omega
  · simp only [List.length_append, List.length_cons, List.length_replicate, hu, hy]; omega

private lemma two_pow_mul_odd_inj {s₁ q₁ s₂ q₂ : ℕ}
    (h : 2 ^ s₁ * (2 * q₁ + 1) = 2 ^ s₂ * (2 * q₂ + 1)) : s₁ = s₂ ∧ q₁ = q₂ := by
  induction s₁ generalizing s₂ with
  | zero =>
    cases s₂ with
    | zero => simp only [pow_zero, one_mul] at h; exact ⟨rfl, by omega⟩
    | succ s₂ => have hm := congrArg (· % 2) h; simp [pow_succ, Nat.mul_mod] at hm
  | succ s₁ ih =>
    cases s₂ with
    | zero => have hm := congrArg (· % 2) h; simp [pow_succ, Nat.mul_mod] at hm
    | succ s₂ =>
      have h2 : 2 * (2 ^ s₁ * (2 * q₁ + 1)) = 2 * (2 ^ s₂ * (2 * q₂ + 1)) := by
        linear_combination (norm := (rw [pow_succ, pow_succ]; ring)) h
      exact (ih (Nat.mul_left_cancel (by omega : 0 < 2) h2)).imp_left (congrArg Nat.succ)
private lemma exists_trailing_ones_decomp (q : ℕ) :
    ∃ s q' : ℕ, q = 2 ^ (s + 1) * q' + (2 ^ s - 1) := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exact ⟨0, q / 2, by simp; omega⟩
    · obtain ⟨s, q', hq'⟩ := ih (q / 2) (by omega)
      have := Nat.one_le_two_pow (n := s)
      refine ⟨s + 1, q', ?_⟩
      calc q = 2 * (q / 2) + 1 := by omega
        _ = 2 ^ (s + 2) * q' + (2 * (2 ^ s - 1) + 1) := by rw [hq', pow_succ (2 : ℕ) (s + 1)]; ring
        _ = 2 ^ (s + 2) * q' + (2 ^ (s + 1) - 1) := by rw [pow_succ (2 : ℕ) s]; omega
private lemma mem_dyadicProg_wordOfNat_append {x : List Bool} {q : ℕ} (k : ℕ) :
    2 ^ x.length * q + binWordVal x ∈ dyadicProg (wordOfNat k q ++ x) := by
  refine ⟨q / 2 ^ k, ?_⟩
  have hq : 2 ^ k * (q / 2 ^ k) + binWordVal (wordOfNat k q) = q := by
    rw [binWordVal_wordOfNat, Nat.div_add_mod]
  rw [List.length_append, length_wordOfNat, binWordVal_append, pow_add]
  linear_combination 2 ^ x.length * hq
private lemma binWordVal_case_two_decomp {h : ℕ} (s q : ℕ) {y : List Bool} (hy : y.length = h) :
    2 ^ (false :: (List.replicate s true ++ y)).length * q +
        binWordVal (false :: (List.replicate s true ++ y)) =
      2 ^ h * (2 ^ (s + 1) * q + (2 ^ s - 1)) + binWordVal y := by
  simp only [List.length_cons, List.length_append, List.length_replicate, hy, binWordVal_cons,
    Bool.toNat_false, mul_zero, zero_add, binWordVal_append, binWordVal_replicate_true,
    show s + h + 1 = s + 1 + h by omega, pow_add]; ring
private lemma wordOfNat_mul_add {k : ℕ} (q : ℕ) {y : List Bool} (hy : y.length = k) :
    (2 ^ k * q + binWordVal y) % 2 ^ k = binWordVal y ∧
      (2 ^ k * q + binWordVal y) / 2 ^ k = q ∧ wordOfNat k (2 ^ k * q + binWordVal y) = y := by
  have hlt : binWordVal y < 2 ^ k := hy ▸ binWordVal_lt_two_pow y
  have hmod : (2 ^ k * q + binWordVal y) % 2 ^ k = binWordVal y := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  refine ⟨hmod, by rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, add_zero], ?_⟩
  rw [← binWordVal_inj_of_length_eq (by simp [hy]), binWordVal_wordOfNat, hmod]
private lemma carryWordSet_mem_dyadicProg_char {ℓ t n : ℕ} {w : List Bool}
    (hw : w ∈ carryWordSet ℓ t) (hn : n ∈ dyadicProg w) :
    ((n % 2 ^ binLen t) + t < 2 ^ binLen t ∧
        w = wordOfNat (ℓ - 1) (n / 2 ^ binLen t) ++ wordOfNat (binLen t) n) ∨
      (2 ^ binLen t ≤ (n % 2 ^ binLen t) + t ∧
        ∃ s q' : ℕ, n / 2 ^ binLen t + 1 = 2 ^ s * (2 * q' + 1) ∧ w =
          wordOfNat (ℓ - 1) q' ++
            (false :: (List.replicate s true ++ wordOfNat (binLen t) n))) := by
  rcases hw with ⟨u, x, hu, hx, rfl⟩
  rcases hn with ⟨m, hm⟩; dsimp only at hm; subst hm
  obtain ⟨_, _, hu_eq⟩ := wordOfNat_mul_add m hu
  set q := 2 ^ (ℓ - 1) * m + binWordVal u
  have hn_eq : 2 ^ (u ++ x).length * m + binWordVal (u ++ x) = 2 ^ x.length * q + binWordVal x := by
    simp only [q, ← hu, List.length_append, pow_add, binWordVal_append]; ring
  rw [hn_eq]
  rcases hx with ⟨hx_len, hx_lt⟩ | ⟨s, y, hy_len, hy_ge, rfl⟩
  · rw [hx_len]; obtain ⟨hmod, hdiv, hx_w⟩ := wordOfNat_mul_add q hx_len
    exact Or.inl ⟨by omega, by rw [hdiv, hx_w, hu_eq]⟩
  · rw [binWordVal_case_two_decomp s q hy_len]
    obtain ⟨hmod, hdiv, hy_w⟩ := wordOfNat_mul_add (2 ^ (s + 1) * q + (2 ^ s - 1)) hy_len
    refine Or.inr ⟨by omega, s, q, ?_, by rw [hy_w, hu_eq]⟩
    rw [hdiv]
    calc 2 ^ (s + 1) * q + (2 ^ s - 1) + 1 = 2 ^ s * 2 * q + (2 ^ s - 1 + 1) := by
          rw [pow_succ]; ring
      _ = 2 ^ s * (2 * q + 1) := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]; ring
private lemma carryWordSet_eq_of_mem_dyadicProg {ℓ t n : ℕ} {w₁ w₂ : List Bool}
    (hw₁ : w₁ ∈ carryWordSet ℓ t) (hw₂ : w₂ ∈ carryWordSet ℓ t)
    (hn₁ : n ∈ dyadicProg w₁) (hn₂ : n ∈ dyadicProg w₂) : w₁ = w₂ := by
  rcases carryWordSet_mem_dyadicProg_char hw₁ hn₁ with ⟨hlt₁, rfl⟩ | ⟨hge₁, s₁, q₁, hq₁, rfl⟩ <;>
    rcases carryWordSet_mem_dyadicProg_char hw₂ hn₂ with ⟨hlt₂, rfl⟩ | ⟨hge₂, s₂, q₂, hq₂, rfl⟩
  · rfl
  · omega
  · omega
  · obtain ⟨rfl, rfl⟩ := two_pow_mul_odd_inj (hq₁.symm.trans hq₂); rfl

/-- Every natural number `n` belongs to `dyadicProg w` for a unique word `w ∈ carryWordSet ℓ t`. -/
theorem existsUnique_mem_carryWordSet (ℓ t n : ℕ) :
    ∃! w : List Bool, w ∈ carryWordSet ℓ t ∧ n ∈ dyadicProg w := by
  set h := binLen t; set y := wordOfNat h n
  have hy_len : y.length = h := length_wordOfNat h n
  have hn_decomp : 2 ^ h * (n / 2 ^ h) + binWordVal y = n := by
    rw [binWordVal_wordOfNat, Nat.div_add_mod]
  suffices hex : ∃ w, w ∈ carryWordSet ℓ t ∧ n ∈ dyadicProg w by
    obtain ⟨w, hw, hn⟩ := hex
    exact ⟨w, ⟨hw, hn⟩, fun w' ⟨hw', hn'⟩ ↦ carryWordSet_eq_of_mem_dyadicProg hw' hw hn' hn⟩
  by_cases hlt : binWordVal y + t < 2 ^ h
  · refine ⟨wordOfNat (ℓ - 1) (n / 2 ^ h) ++ y, ⟨wordOfNat (ℓ - 1) (n / 2 ^ h), y,
      length_wordOfNat _ _, Or.inl ⟨hy_len, hlt⟩, rfl⟩, ?_⟩
    simpa only [hy_len, hn_decomp] using
      mem_dyadicProg_wordOfNat_append (x := y) (q := n / 2 ^ h) (ℓ - 1)
  · obtain ⟨s, q', hq'⟩ := exists_trailing_ones_decomp (n / 2 ^ h)
    set x := false :: (List.replicate s true ++ y)
    have hnx : 2 ^ x.length * q' + binWordVal x = n := by
      rw [binWordVal_case_two_decomp s q' hy_len, ← hq', hn_decomp]
    refine ⟨wordOfNat (ℓ - 1) q' ++ x, ⟨wordOfNat (ℓ - 1) q', x, length_wordOfNat _ _,
      Or.inr ⟨s, y, hy_len, Nat.not_lt.mp hlt, rfl⟩, rfl⟩, ?_⟩
    simpa only [hnx] using mem_dyadicProg_wordOfNat_append (x := x) (q := q') (ℓ - 1)
/-- The progressions in `carryPartition ℓ t` cover `ℕ`. -/
theorem sUnion_carryPartition (ℓ t : ℕ) : ⋃₀ carryPartition ℓ t = Set.univ := by
  ext n; simp only [Set.mem_sUnion, Set.mem_univ, iff_true, carryPartition_def, Set.mem_image]
  obtain ⟨w, ⟨hw, hn⟩, _⟩ := existsUnique_mem_carryWordSet ℓ t n
  exact ⟨dyadicProg w, ⟨w, hw, rfl⟩, hn⟩
/-- Distinct cells of `carryPartition ℓ t` are pairwise disjoint. -/
theorem pairwiseDisjoint_carryPartition (ℓ t : ℕ) :
    (carryPartition ℓ t).PairwiseDisjoint id := by
  rintro A₁ ⟨w₁, hw₁, rfl⟩ A₂ ⟨w₂, hw₂, rfl⟩ hne
  exact Set.disjoint_left.mpr fun n hn₁ hn₂ ↦
    hne (congrArg dyadicProg (carryWordSet_eq_of_mem_dyadicProg hw₁ hw₂ hn₁ hn₂))

/-! ### 3. Addition partner `x'`, constancy of `d^w_t`, and complement involution -/

private lemma two_pow_mul_pred_add (h s : ℕ) : 2 ^ h * (2 ^ s - 1) + 2 ^ h = 2 ^ (s + h) := by
  calc 2 ^ h * (2 ^ s - 1) + 2 ^ h = 2 ^ h * (2 ^ s - 1 + 1) := by ring
    _ = 2 ^ (s + h) := by rw [Nat.sub_add_cancel Nat.one_le_two_pow, pow_add, mul_comm]

/-- Every carry-stopping suffix `x` satisfies `[x]_2 + t < 2^{|x|}`. -/
theorem binWordVal_add_lt_of_isCarrySuffix {t : ℕ} {x : List Bool} (hx : IsCarrySuffix t x) :
    binWordVal x + t < 2 ^ x.length := by
  rcases hx with ⟨hlen, hlt⟩ | ⟨s, y, hy, _, rfl⟩
  · rwa [hlen]
  · have ht : t < 2 ^ binLen t := lt_two_pow_length_canonicalBin t
    have hy_lt : binWordVal y < 2 ^ binLen t := hy ▸ binWordVal_lt_two_pow y
    have hmul_id := two_pow_mul_pred_add (binLen t) s
    have hle_sh : 2 ^ binLen t ≤ 2 ^ (s + binLen t) := Nat.pow_le_pow_right (by omega) (by omega)
    have htop : 2 ^ (s + binLen t + 1) = 2 ^ (s + binLen t) + 2 ^ (s + binLen t) := by
      rw [pow_succ]; ring
    simp only [binWordVal_cons, Bool.toNat_false, mul_zero, zero_add, binWordVal_append,
      binWordVal_replicate_true, List.length_cons, List.length_append, List.length_replicate, hy]
    omega

/-- The addition-partner suffix `x'` of equal length `|x|` encoding `[x]_2 + t`. -/
def carryPartnerSuffix (t : ℕ) (x : List Bool) : List Bool := wordOfNat x.length (binWordVal x + t)
theorem carryPartnerSuffix_def (t : ℕ) (x : List Bool) :
    carryPartnerSuffix t x = wordOfNat x.length (binWordVal x + t) := rfl
@[simp, grind =] theorem length_carryPartnerSuffix (t : ℕ) (x : List Bool) :
    (carryPartnerSuffix t x).length = x.length := length_wordOfNat x.length (binWordVal x + t)
/-- When `IsCarrySuffix t x`, `carryPartnerSuffix t x` evaluates to `binWordVal x + t`. -/
theorem binWordVal_carryPartnerSuffix {t : ℕ} {x : List Bool} (hx : IsCarrySuffix t x) :
    binWordVal (carryPartnerSuffix t x) = binWordVal x + t :=
  binWordVal_wordOfNat_of_lt (binWordVal_add_lt_of_isCarrySuffix hx)

/-- Carry-propagation formula for `carryPartnerSuffix` on `x = 0 1^s y`. -/
theorem carryPartnerSuffix_case_two {t : ℕ} (s : ℕ) {y : List Bool} (hy : y.length = binLen t)
    (hge : 2 ^ binLen t ≤ binWordVal y + t) :
    carryPartnerSuffix t (false :: (List.replicate s true ++ y)) =
      true ::
        (List.replicate s false ++ wordOfNat (binLen t) (binWordVal y + t - 2 ^ binLen t)) := by
  set z := wordOfNat (binLen t) (binWordVal y + t - 2 ^ binLen t)
  have ht : t < 2 ^ binLen t := lt_two_pow_length_canonicalBin t
  have hy_lt : binWordVal y < 2 ^ binLen t := hy ▸ binWordVal_lt_two_pow y
  have hz_val : binWordVal z = binWordVal y + t - 2 ^ binLen t :=
    binWordVal_wordOfNat_of_lt (by omega)
  have hmul_id := two_pow_mul_pred_add (binLen t) s
  rw [← binWordVal_inj_of_length_eq (by simp [z, hy]),
    binWordVal_carryPartnerSuffix (Or.inr ⟨s, y, hy, hge, rfl⟩)]
  simp only [z, binWordVal_cons, Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, zero_add,
    binWordVal_append, binWordVal_replicate_true, binWordVal_replicate_false, List.length_append,
    List.length_replicate, length_wordOfNat, hy, hz_val]; omega

/-- On `dyadicProg (u ++ x)` (`|u| = |w| - 1`), `blockDiff w t n = |u ++ x'|_w - |u ++ x|_w`. -/
theorem blockDiff_eq_on_carryWord {w u x : List Bool} {t : ℕ} (hw : 2 ≤ w.length)
    (hu : u.length = w.length - 1) (hx : IsCarrySuffix t x) {n : ℕ}
    (hn : n ∈ dyadicProg (u ++ x)) :
    blockDiff w t n =
      (Nat.listWordCount w (u ++ wordOfNat x.length (binWordVal x + t)) : ℤ) -
        Nat.listWordCount w (u ++ x) := by
  obtain ⟨v, rfl⟩ := exists_binWordVal_append_of_mem_dyadicProg hn
  rw [← List.append_assoc]
  exact blockDiff_no_carry v hw (length_wordOfNat _ _).symm hu
    (binWordVal_wordOfNat_of_lt (binWordVal_add_lt_of_isCarrySuffix hx))
/-- `blockDiff w t` is constant on every progression `A ∈ carryPartition w.length t` (`2 ≤ |w|`). -/
theorem blockDiff_const_on_carryPartition {w : List Bool} {t : ℕ} (hw : 2 ≤ w.length) {A : Set ℕ}
    (hA : A ∈ carryPartition w.length t) {m n : ℕ} (hm : m ∈ A) (hn : n ∈ A) :
    blockDiff w t m = blockDiff w t n := by
  rcases hA with ⟨_, ⟨u, x, hu, hx, rfl⟩, rfl⟩
  rw [blockDiff_eq_on_carryWord hw hu hx hm, blockDiff_eq_on_carryWord hw hu hx hn]

/-- Complement-symmetry map `ux ↦ List.bitCompl (ux')` on carry-stopping words. -/
def symmCarryWord (t : ℕ) (ux : List Bool) : List Bool :=
  List.bitCompl (wordOfNat ux.length (binWordVal ux + t))
theorem symmCarryWord_def (t : ℕ) (ux : List Bool) :
    symmCarryWord t ux = List.bitCompl (wordOfNat ux.length (binWordVal ux + t)) := rfl
@[simp, grind =] theorem length_symmCarryWord (t : ℕ) (ux : List Bool) :
    (symmCarryWord t ux).length = ux.length := by
  rw [symmCarryWord_def, List.length_bitCompl, length_wordOfNat]
private lemma bitCompl_append (a b : List Bool) :
    List.bitCompl (a ++ b) = List.bitCompl a ++ List.bitCompl b := by
  simp only [List.bitCompl_def, List.map_append]
private lemma bitCompl_replicate (n : ℕ) (b : Bool) :
    List.bitCompl (List.replicate n b) = List.replicate n (!b) := by
  simp only [List.bitCompl_def, List.map_replicate]
private lemma binWordVal_append_add_lt {t : ℕ} (u : List Bool) {x : List Bool}
    (hlt : binWordVal x + t < 2 ^ x.length) :
    binWordVal (u ++ x) + t < 2 ^ (u ++ x).length := by
  have hu_lt := binWordVal_lt_two_pow u
  rw [List.length_append, pow_add, binWordVal_append]
  calc 2 ^ x.length * binWordVal u + binWordVal x + t
      < 2 ^ x.length * (binWordVal u + 1) := by linarith
    _ ≤ 2 ^ x.length * 2 ^ u.length := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ u.length * 2 ^ x.length := mul_comm _ _
/-- Decomposition `symmCarryWord t (u ++ x) = List.bitCompl (u ++ x')` when `IsCarrySuffix t x`. -/
theorem symmCarryWord_append {t : ℕ} (u : List Bool) {x : List Bool} (hx : IsCarrySuffix t x) :
    symmCarryWord t (u ++ x) =
      List.bitCompl (u ++ wordOfNat x.length (binWordVal x + t)) := by
  have hlt := binWordVal_add_lt_of_isCarrySuffix hx
  rw [symmCarryWord_def]; congr 1
  rw [← binWordVal_inj_of_length_eq (by simp),
    binWordVal_wordOfNat_of_lt (binWordVal_append_add_lt u hlt), binWordVal_append u x,
    binWordVal_append u (wordOfNat x.length (binWordVal x + t)), length_wordOfNat,
    binWordVal_wordOfNat_of_lt hlt, add_assoc]
private lemma isCarrySuffix_bitCompl_partner {t : ℕ} {x : List Bool} (hx : IsCarrySuffix t x) :
    IsCarrySuffix t (List.bitCompl (wordOfNat x.length (binWordVal x + t))) := by
  rcases hx with ⟨hlen, hlt⟩ | ⟨s, y, hy, hge, rfl⟩
  · refine Or.inl ⟨by simp [hlen], ?_⟩
    rw [binWordVal_bitCompl, length_wordOfNat, hlen, binWordVal_wordOfNat_of_lt (hlen ▸ hlt)]
    have := Nat.one_le_two_pow (n := binLen t); omega
  · have hpartner := carryPartnerSuffix_case_two s hy hge
    rw [carryPartnerSuffix_def] at hpartner
    rw [hpartner, List.bitCompl_cons, Bool.not_true, bitCompl_append, bitCompl_replicate,
      Bool.not_false]
    refine Or.inr ⟨s, List.bitCompl (wordOfNat (binLen t) (binWordVal y + t - 2 ^ binLen t)),
      by simp, ?_, rfl⟩
    have ht : t < 2 ^ binLen t := lt_two_pow_length_canonicalBin t
    have hy_lt : binWordVal y < 2 ^ binLen t := hy ▸ binWordVal_lt_two_pow y
    rw [binWordVal_bitCompl, length_wordOfNat, binWordVal_wordOfNat_of_lt (by omega)]; omega
/-- `symmCarryWord t` maps `carryWordSet ℓ t` into itself. -/
theorem symmCarryWord_mem_carryWordSet {ℓ t : ℕ} {ux : List Bool} (hux : ux ∈ carryWordSet ℓ t) :
    symmCarryWord t ux ∈ carryWordSet ℓ t := by
  rcases hux with ⟨u, x, hu, hx, rfl⟩
  rw [symmCarryWord_append u hx, bitCompl_append]
  exact ⟨List.bitCompl u, List.bitCompl (wordOfNat x.length (binWordVal x + t)),
    by simp [hu], isCarrySuffix_bitCompl_partner hx, rfl⟩
/-- `symmCarryWord t` is an involution on `carryWordSet ℓ t`. -/
theorem symmCarryWord_symmCarryWord {ℓ t : ℕ} {ux : List Bool} (hux : ux ∈ carryWordSet ℓ t) :
    symmCarryWord t (symmCarryWord t ux) = ux := by
  rcases hux with ⟨u, x, _, hx, rfl⟩
  have hlt := binWordVal_append_add_lt u (binWordVal_add_lt_of_isCarrySuffix hx)
  rw [symmCarryWord_def, symmCarryWord_def, List.length_bitCompl, length_wordOfNat,
    binWordVal_bitCompl, length_wordOfNat, binWordVal_wordOfNat_of_lt hlt,
    show 2 ^ (u ++ x).length - 1 - (binWordVal (u ++ x) + t) + t =
      2 ^ (u ++ x).length - 1 - binWordVal (u ++ x) by omega,
    ← bitCompl_wordOfNat (binWordVal_lt_two_pow (u ++ x)), wordOfNat_binWordVal,
    List.bitCompl_bitCompl]
/-- Self-inverse equivalence induced by `symmCarryWord t` on `carryWordSet ℓ t`. -/
def symmCarryWordEquiv (ℓ t : ℕ) : carryWordSet ℓ t ≃ carryWordSet ℓ t where
  toFun w := ⟨symmCarryWord t w.1, symmCarryWord_mem_carryWordSet w.2⟩
  invFun w := ⟨symmCarryWord t w.1, symmCarryWord_mem_carryWordSet w.2⟩
  left_inv w := Subtype.ext (symmCarryWord_symmCarryWord w.2)
  right_inv w := Subtype.ext (symmCarryWord_symmCarryWord w.2)
/-- Complement symmetry `d^{\overline{w}}_t(m) = -d^w_t(n)` across `symmCarryWord`. -/
theorem blockDiff_symmCarryWord {w ux : List Bool} {t : ℕ} (hw : 2 ≤ w.length)
    (hux : ux ∈ carryWordSet w.length t) {n m : ℕ} (hn : n ∈ dyadicProg ux)
    (hm : m ∈ dyadicProg (symmCarryWord t ux)) :
    blockDiff (List.bitCompl w) t m = -blockDiff w t n := by
  rcases hux with ⟨u, x, hu, hx, rfl⟩
  set x' := wordOfNat x.length (binWordVal x + t)
  have hx_lt := binWordVal_add_lt_of_isCarrySuffix hx
  rw [symmCarryWord_append u hx, bitCompl_append] at hm
  have hx'_part : wordOfNat (List.bitCompl x').length (binWordVal (List.bitCompl x') + t) =
      List.bitCompl x := by
    have hsub : binWordVal (List.bitCompl x') + t = 2 ^ x.length - 1 - binWordVal x := by
      rw [binWordVal_bitCompl, length_wordOfNat, binWordVal_wordOfNat_of_lt hx_lt]; omega
    rw [List.length_bitCompl, length_wordOfNat, hsub,
      ← bitCompl_wordOfNat (binWordVal_lt_two_pow x), wordOfNat_binWordVal]
  rw [blockDiff_eq_on_carryWord (by simp [hw]) (by simp [hu]) (isCarrySuffix_bitCompl_partner hx)
      hm, hx'_part, ← bitCompl_append, ← bitCompl_append, listWordCount_bitCompl,
    listWordCount_bitCompl, blockDiff_eq_on_carryWord hw hu hx hn]; ring
/-- `dyadicProg (symmCarryWord t ux) ⊆ 𝒟^{\overline{w}}_t(-k)` iff `dyadicProg ux ⊆ 𝒟^w_t(k)`. -/
theorem dyadicProg_symmCarryWord_subset_blockDiffSet_iff {w ux : List Bool} {t : ℕ}
    (hw : 2 ≤ w.length) (hux : ux ∈ carryWordSet w.length t) (k : ℤ) :
    dyadicProg (symmCarryWord t ux) ⊆ blockDiffSet (List.bitCompl w) t (-k) ↔
      dyadicProg ux ⊆ blockDiffSet w t k := by
  refine ⟨fun hsub n hn ↦ ?_, fun hsub m hm ↦ ?_⟩
  · obtain ⟨m, hm⟩ := dyadicProg_nonempty (symmCarryWord t ux)
    have hmk : blockDiff (List.bitCompl w) t m = -k := hsub hm
    have hflip := blockDiff_symmCarryWord hw hux hn hm; rw [mem_blockDiffSet]; linarith
  · obtain ⟨n, hn⟩ := dyadicProg_nonempty ux
    have hnk : blockDiff w t n = k := hsub hn
    have hflip := blockDiff_symmCarryWord hw hux hn hm; rw [mem_blockDiffSet]; linarith

/-! ### 4. Level-set union structure, non-constant bound, and constant-word finiteness -/

/-- Every level set `blockDiffSet w t k` (`2 ≤ |w|`) is a union of cells of `carryPartition`. -/
theorem blockDiffSet_eq_sUnion_carryPartition {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ)
    (k : ℤ) : blockDiffSet w t k = ⋃₀ {A ∈ carryPartition w.length t | A ⊆ blockDiffSet w t k} := by
  refine Set.Subset.antisymm (fun n hn ↦ ?_) (Set.sUnion_subset fun _ hA ↦ hA.2)
  have huniv : n ∈ ⋃₀ carryPartition w.length t := sUnion_carryPartition w.length t ▸ Set.mem_univ n
  rcases Set.mem_sUnion.mp huniv with ⟨A, hA, hnA⟩
  exact Set.mem_sUnion.mpr ⟨A, ⟨hA, fun m hmA ↦
    (blockDiff_const_on_carryPartition hw hA hmA hnA).trans hn⟩, hnA⟩

private lemma nat_div_le_div_of_le (m : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    m / b ≤ m / a := by
  by_contra hlt
  have hm1 := (Nat.mul_le_mul_left a (by omega : m / a + 1 ≤ m / b)).trans
    (Nat.mul_le_mul_right (m / b) hab)
  rw [Nat.mul_succ] at hm1
  have := Nat.div_add_mod m b; have := Nat.div_add_mod m a; have := Nat.mod_lt m ha; omega
private lemma getElem_eq_mod_of_take_eq_drop {w : List Bool} {p : ℕ} (hp : 1 ≤ p)
    (hpw : p ≤ w.length) (hborder : w.take (w.length - p) = w.drop p) :
    ∀ i (hi : i < w.length), w[i] = w[i % p]'(lt_of_lt_of_le (Nat.mod_lt i hp) hpw) := by
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi; by_cases hlt : i < p
    · simp only [Nat.mod_eq_of_lt hlt]
    · have hij : i - p < w.length - p := by omega
      have hget := congrArg (fun l : List Bool ↦ l[i - p]?) hborder
      rw [List.getElem?_take_of_lt hij, List.getElem?_drop, show p + (i - p) = i by omega,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi, Option.some.injEq] at hget
      have hmod : i % p = (i - p) % p := by
        conv_lhs => rw [show i = p + (i - p) by omega, Nat.add_mod_left]
      rw [← hget, ih (i - p) (by omega) (by omega)]; simp only [hmod]
private lemma eq_replicate_of_border_of_replicate_isInfix {w : List Bool} {p s : ℕ} {b : Bool}
    (hp : 1 ≤ p) (hpw : p ≤ w.length) (hborder : w.take (w.length - p) = w.drop p)
    (hps : p ≤ s) (hinf : List.replicate s b <:+: w) : w = List.replicate w.length b := by
  rcases hinf with ⟨pre, suf, heq⟩
  have hlen_le : pre.length + s ≤ w.length := by
    have := congrArg List.length heq; simp only [List.length_append, List.length_replicate] at this
    omega
  refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  rw [List.getElem_replicate]
  set d := (j % p + p - pre.length % p) % p
  have hd_lt : d < p := Nat.mod_lt _ hp
  have hmod : (pre.length + d) % p = j % p := by
    have := Nat.mod_lt pre.length hp; have hr := Nat.mod_lt j hp
    calc (pre.length + d) % p
        = (pre.length % p + (j % p + p - pre.length % p)) % p :=
          (Nat.add_mod_mod _ _ _).trans (Nat.mod_add_mod _ _ _).symm
      _ = (j % p + p) % p := by congr 1; omega
      _ = j % p := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  have hpos_lt : pre.length + d < w.length := by omega
  have hget := congrArg (fun l : List Bool ↦ l[pre.length + d]?) heq.symm
  rw [List.getElem?_eq_getElem hpos_lt,
    List.getElem?_append_left (by simp only [List.length_append, List.length_replicate]; omega),
    List.getElem?_append_right (by omega), show pre.length + d - pre.length = d by omega,
    List.getElem?_replicate, ite_eq_left_iff.mpr (fun h ↦ absurd (lt_of_lt_of_le hd_lt hps) h),
    Option.some.injEq] at hget
  rw [getElem_eq_mod_of_take_eq_drop hp hpw hborder j hj₁, ← hget,
    getElem_eq_mod_of_take_eq_drop hp hpw hborder (pre.length + d) hpos_lt]; simp only [hmod]
private lemma period_sep_of_occurrences {w v : List Bool} {p : ℕ} (hpw : p ≤ w.length)
    (hmin : ∀ d, 1 ≤ d → d < p → w.take (w.length - d) ≠ w.drop d) {i₁ i₂ : ℕ}
    (h₁ : (v.drop i₁).take w.length = w) (h₂ : (v.drop i₂).take w.length = w) (hlt : i₁ < i₂) :
    p ≤ i₂ - i₁ := by
  by_contra hnot; set d := i₂ - i₁
  refine hmin d (by omega) (by omega) (List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_)
  rw [List.getElem_take, List.getElem_drop]
  have hdj : d + j < w.length := by simp only [List.length_take] at hj₁; omega
  have hjw : j < w.length := by omega
  have hg1 := congrArg (fun l : List Bool ↦ l[d + j]?) h₁.symm
  have hg2 := congrArg (fun l : List Bool ↦ l[j]?) h₂.symm
  rw [List.getElem?_eq_getElem hdj, List.getElem?_take_of_lt hdj, List.getElem?_drop,
    show i₁ + (d + j) = i₂ + j by omega] at hg1
  rw [List.getElem?_eq_getElem hjw, List.getElem?_take_of_lt hjw, List.getElem?_drop] at hg2
  exact Option.some.inj (hg2.trans hg1.symm)
private lemma listWordCount_le_div_period {w v : List Bool} {p : ℕ} (hp : 1 ≤ p)
    (hpw : p ≤ w.length) (hmin : ∀ d, 1 ≤ d → d < p → w.take (w.length - d) ≠ w.drop d)
    (hlv : w.length ≤ v.length) : Nat.listWordCount w v ≤ (v.length - w.length) / p + 1 := by
  rw [Nat.listWordCount_eq_card_filter_take_drop]
  set O := (Finset.range (v.length + 1 - w.length)).filter (fun i ↦ (v.drop i).take w.length = w)
  have hdir : ∀ {a b : ℕ}, a ∈ O → b ∈ O → a < b → a / p ≠ b / p := by
    intro a b ha hb hlt heq
    have hsep := period_sep_of_occurrences hpw hmin (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2 hlt
    have := (Nat.add_div_right a hp).symm.trans_le (Nat.div_le_div_right (by omega : a + p ≤ b))
    omega
  have hinj : Set.InjOn (fun i ↦ i / p) (O : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq (hdir hi₁ hi₂ hlt)
    · rfl
    · exact absurd heq.symm (hdir hi₂ hi₁ hgt)
  have hmaps : ∀ i ∈ O, i / p ∈ Finset.range ((v.length - w.length) / p + 1) := fun i hi ↦ by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  calc O.card = (O.image (fun i ↦ i / p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((v.length - w.length) / p + 1)).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ = (v.length - w.length) / p + 1 := Finset.card_range _
private lemma subslice_eq_replicate_of_mid {w a c : List Bool} {s i d k : ℕ} {b : Bool}
    (hiw : ((a ++ List.replicate s b ++ c).drop i).take w.length = w)
    (hdk : d + k ≤ w.length) (h1 : a.length ≤ i + d) (h2 : i + d + k ≤ a.length + s) :
    (w.drop d).take k = List.replicate k b := by
  refine List.ext_getElem (by simp; omega) fun j _ hj₂ ↦ ?_
  rw [List.getElem_replicate, List.getElem_take, List.getElem_drop]
  have hj_lt : j < k := by simpa using hj₂
  have hltw : d + j < w.length := by omega
  have hg := congrArg (fun l : List Bool ↦ l[d + j]?) hiw.symm
  rw [List.getElem?_eq_getElem hltw, List.getElem?_take_of_lt hltw, List.getElem?_drop,
    List.getElem?_append_left (by simp only [List.length_append, List.length_replicate]; omega),
    List.getElem?_append_right (by omega), List.getElem?_replicate,
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i + (d + j) - a.length < s) h)] at hg
  exact Option.some.inj hg
private lemma card_filter_ge_le_listWordCount (w pre c : List Bool) :
    (((Finset.range ((pre ++ c).length + 1 - w.length)).filter
      (fun i ↦ ((pre ++ c).drop i).take w.length = w)).filter
      (fun i ↦ pre.length ≤ i)).card ≤ Nat.listWordCount w c := by
  rw [Nat.listWordCount_eq_card_filter_take_drop]
  set O₄ := ((Finset.range ((pre ++ c).length + 1 - w.length)).filter
    (fun i ↦ ((pre ++ c).drop i).take w.length = w)).filter (fun i ↦ pre.length ≤ i)
  set Oc := (Finset.range (c.length + 1 - w.length)).filter (fun j ↦ (c.drop j).take w.length = w)
  have hinj : Set.InjOn (fun i ↦ i - pre.length) (O₄ : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    dsimp only at heq
    have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2; omega
  have hmaps : ∀ i ∈ O₄, i - pre.length ∈ Oc := fun i hi ↦ by
    obtain ⟨⟨hir, hiw⟩, _⟩ := (Finset.mem_filter.mp hi).imp_left Finset.mem_filter.mp
    rw [Finset.mem_range, List.length_append] at hir
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    conv_lhs at hiw => rw [show i = pre.length + (i - pre.length) by omega]
    rwa [← List.drop_drop, List.drop_left] at hiw
  exact (Finset.card_image_of_injOn hinj).symm.trans_le
    (Finset.card_le_card (Finset.image_subset_iff.mpr hmaps))
private lemma card_le_one_of_not_lt {S : Finset ℕ} (h : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ¬ x₁ < x₂) :
    S.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd hlt (h i₁ hi₁ i₂ hi₂)
  · rfl
  · exact absurd hgt (h i₂ hi₂ i₁ hi₁)
private lemma listWordCount_append_replicate_le_of_not_infix {w a c : List Bool} {p s : ℕ}
    {b : Bool} (hp : 1 ≤ p) (hpw : p ≤ w.length) (ha : a.length = w.length)
    (hborder : w.take (w.length - p) = w.drop p)
    (hmin : ∀ d, 1 ≤ d → d < p → w.take (w.length - d) ≠ w.drop d)
    (hwb : w ≠ List.replicate w.length b) (hps : p ≤ s) :
    Nat.listWordCount w (a ++ List.replicate s b ++ c) ≤ 3 + Nat.listWordCount w c := by
  set ℓ := w.length
  have hno_inf : ∀ k, p ≤ k → ¬ (List.replicate k b <:+: w) := fun k hpk hinf ↦
    hwb (eq_replicate_of_border_of_replicate_isInfix hp hpw hborder hpk hinf)
  rw [Nat.listWordCount_eq_card_filter_take_drop]
  set O := (Finset.range ((a ++ List.replicate s b ++ c).length + 1 - ℓ)).filter
    (fun i ↦ ((a ++ List.replicate s b ++ c).drop i).take ℓ = w)
  set O₂ := O.filter (fun i ↦ 0 < i ∧ i < ℓ)
  set O₃ := O.filter (fun i ↦ ℓ ≤ i ∧ i < ℓ + s)
  set O₄ := O.filter (fun i ↦ (a ++ List.replicate s b).length ≤ i)
  have hpre_len : (a ++ List.replicate s b).length = ℓ + s := by simp [ha, ℓ]
  have hcov : O ⊆ insert 0 (O₂ ∪ (O₃ ∪ O₄)) := fun i hi ↦ by
    simp only [O₂, O₃, O₄, hpre_len, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, hi,
      true_and]; omega
  have hc2 : O₂.card ≤ 1 := card_le_one_of_not_lt fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    obtain ⟨hx₁O, _⟩ := Finset.mem_filter.mp hx₁; obtain ⟨hx₂O, _, _⟩ := Finset.mem_filter.mp hx₂
    have hsep := period_sep_of_occurrences hpw hmin (Finset.mem_filter.mp hx₁O).2
      (Finset.mem_filter.mp hx₂O).2 hlt
    have hrep := subslice_eq_replicate_of_mid (Finset.mem_filter.mp hx₂O).2
      (d := ℓ - x₂) (k := min x₂ s) (by omega) (by omega) (by omega)
    exact hno_inf (min x₂ s) (by omega) (hrep ▸
      (List.take_prefix _ (w.drop _)).isInfix.trans (List.drop_suffix _ w).isInfix)
  have hc3 : O₃.card ≤ 1 := card_le_one_of_not_lt fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    obtain ⟨hx₁O, _, _⟩ := Finset.mem_filter.mp hx₁; obtain ⟨hx₂O, _, _⟩ := Finset.mem_filter.mp hx₂
    have hsep := period_sep_of_occurrences hpw hmin (Finset.mem_filter.mp hx₁O).2
      (Finset.mem_filter.mp hx₂O).2 hlt
    have hrep := subslice_eq_replicate_of_mid (Finset.mem_filter.mp hx₁O).2
      (d := 0) (k := min ℓ (ℓ + s - x₁)) (by omega) (by omega) (by omega)
    rw [List.drop_zero] at hrep
    exact hno_inf (min ℓ (ℓ + s - x₁)) (by omega) (hrep ▸ (List.take_prefix _ w).isInfix)
  have hc4 : O₄.card ≤ Nat.listWordCount w c :=
    card_filter_ge_le_listWordCount w (a ++ List.replicate s b) c
  have hun := (Finset.card_insert_le 0 (O₂ ∪ (O₃ ∪ O₄))).trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) 1)
  have hle := (Finset.card_le_card hcov).trans hun; omega

/-- For non-constant `w` (`2 ≤ |w|`), `|d^w_t(n)| ≤ h(t) / 2 + 3` for all `t, n ∈ ℕ`. -/
theorem abs_blockDiff_le_of_not_const_word {w : List Bool} (hw : 2 ≤ w.length)
    (hw0 : w ≠ List.replicate w.length false) (hw1 : w ≠ List.replicate w.length true)
    (t n : ℕ) : |(blockDiff w t n : ℝ)| ≤ (binLen t : ℝ) / 2 + 3 := by
  suffices hnat : 2 * (blockDiff w t n).natAbs ≤ binLen t + 6 by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hreal : (2 : ℝ) * ((blockDiff w t n).natAbs : ℝ) ≤ (binLen t : ℝ) + 6 := by
      exact_mod_cast hnat
    linarith
  set ℓ := w.length; set h := binLen t
  set S := (Finset.range ℓ).filter (fun k ↦ w.take k = w.drop (ℓ - k))
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [ℓ]⟩
  obtain ⟨hq_lt, hq_eq⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
  rw [Finset.mem_range] at hq_lt; set p := ℓ - S.max' ⟨0, h0S⟩
  have hp1 : 1 ≤ p := by omega
  have hpw : p ≤ ℓ := by omega
  have hborder : w.take (ℓ - p) = w.drop p := by
    simpa only [show ℓ - p = S.max' ⟨0, h0S⟩ by omega] using hq_eq
  have hp2 : 2 ≤ p := by
    by_contra hp_lt; have hp_eq : p = 1 := by omega
    have hw_rep : w = List.replicate ℓ (w[0]'(by omega)) :=
      List.ext_getElem (by simp [ℓ]) fun j hj _ ↦ by
        have hm := getElem_eq_mod_of_take_eq_drop hp1 hpw hborder j hj
        simp only [hp_eq, Nat.mod_one, List.getElem_replicate] at hm ⊢; exact hm
    cases hb : w[0]'(by omega) with
    | false => exact hw0 (hb ▸ hw_rep)
    | true => exact hw1 (hb ▸ hw_rep)
  have hmin : ∀ d, 1 ≤ d → d < p → w.take (ℓ - d) ≠ w.drop d := fun d _ _ heq ↦ by
    have := Finset.le_max' S (ℓ - d) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by simpa only [show ℓ - (ℓ - d) = d by omega] using heq⟩)
    omega
  have hdiv2 : ∀ v : List Bool, ℓ ≤ v.length → Nat.listWordCount w v ≤ (v.length - ℓ) / 2 + 1 :=
    fun v hlv ↦ (listWordCount_le_div_period hp1 hpw hmin hlv).trans
      (Nat.add_le_add_right (nat_div_le_div_of_le _ (by omega) hp2) 1)
  obtain ⟨_, ⟨⟨u, x, hu, hx, rfl⟩, hn_ux⟩, _⟩ := existsUnique_mem_carryWordSet ℓ t n
  rw [blockDiff_eq_on_carryWord hw hu hx hn_ux]
  rcases hx with ⟨hx_len, _⟩ | ⟨s, y, hy_len, hy_ge, rfl⟩
  · by_cases hh0 : h = 0
    · rw [Nat.listWordCount_eq_zero_of_lt (by simp [hu, hx_len, h, hh0]; omega),
        Nat.listWordCount_eq_zero_of_lt (by simp [hu, hx_len, h, hh0]; omega)]; simp
    · have hc_short : ∀ z : List Bool, z.length = h →
          Nat.listWordCount w (u ++ z) ≤ (h - 1) / 2 + 1 := fun z hz ↦ by
        have hlen : (u ++ z).length = ℓ - 1 + h := by simp [hu, hz]
        simpa only [hlen, show ℓ - 1 + h - ℓ = h - 1 by omega] using hdiv2 (u ++ z) (by omega)
      have := hc_short (wordOfNat x.length (binWordVal x + t)) (by simp [hx_len, h])
      have := hc_short x hx_len; omega
  · have hpart := carryPartnerSuffix_case_two s hy_len hy_ge
    rw [carryPartnerSuffix_def] at hpart; rw [hpart]
    have hbound : ∀ (a c : List Bool) (b : Bool), a.length = ℓ → c.length = h →
        w ≠ List.replicate ℓ b →
        2 * Nat.listWordCount w (a ++ List.replicate s b ++ c) ≤ h + 6 := by
      intro a c b ha hc hwb
      by_cases hsp : s ≤ p
      · have hvlen : (a ++ List.replicate s b ++ c).length = ℓ + s + h := by simp [ha, hc]; omega
        have h1 : Nat.listWordCount w (a ++ List.replicate s b ++ c) ≤ (s + h) / p + 1 := by
          simpa only [hvlen, ℓ, show w.length + s + h - w.length = s + h by omega] using
            listWordCount_le_div_period hp1 hpw hmin (v := a ++ List.replicate s b ++ c) (by omega)
        have h2 : (s + h) / p ≤ h / p + 1 := by
          rw [← Nat.add_div_left h hp1]; exact Nat.div_le_div_right (by omega)
        have h3 := nat_div_le_div_of_le h (by omega) hp2; omega
      · have hsplit := listWordCount_append_replicate_le_of_not_infix (s := s) hp1 hpw ha hborder
          hmin hwb (c := c) (by omega)
        by_cases hhl : h < ℓ
        · have := Nat.listWordCount_eq_zero_of_lt (w := w) (hc ▸ hhl); omega
        · have hcc : Nat.listWordCount w c ≤ (h - 2) / 2 + 1 :=
            (hdiv2 c (by omega)).trans (by
              rw [hc]; exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)
          omega
    set z := wordOfNat h (binWordVal y + t - 2 ^ h)
    have := hbound (u ++ [true]) z false (by simp [hu]; omega) (length_wordOfNat _ _) hw0
    have := hbound (u ++ [false]) y true (by simp [hu]; omega) hy_len hw1
    rw [show u ++ (true :: (List.replicate s false ++ z)) =
          (u ++ [true]) ++ List.replicate s false ++ z by simp,
        show u ++ (false :: (List.replicate s true ++ y)) =
          (u ++ [false]) ++ List.replicate s true ++ y by simp]; omega
/-- For non-constant `w` (`2 ≤ |w|`), `𝒟^w_t(k) = ∅` whenever `|k| > h(t) / 2 + 3`. -/
theorem blockDiffSet_eq_empty_of_not_const_word {w : List Bool} (hw : 2 ≤ w.length)
    (hw0 : w ≠ List.replicate w.length false) (hw1 : w ≠ List.replicate w.length true)
    (t : ℕ) {k : ℤ} (hk : (binLen t : ℝ) / 2 + 3 < |(k : ℝ)|) : blockDiffSet w t k = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ ?_
  have hle := abs_blockDiff_le_of_not_const_word hw hw0 hw1 t n
  rw [mem_blockDiffSet.mp hn] at hle; linarith

private lemma listWordCount_replicate_true_mid_false_le {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) (hs : 1 ≤ s)
    {a z : List Bool} (ha : a.length = ℓ) :
    Nat.listWordCount (List.replicate ℓ true) (a ++ List.replicate s false ++ z) ≤
      1 + Nat.listWordCount (List.replicate ℓ true) z := by
  set w := List.replicate ℓ true
  rw [Nat.listWordCount_eq_card_filter_take_drop]
  set O := (Finset.range ((a ++ List.replicate s false ++ z).length + 1 - w.length)).filter
    (fun i ↦ ((a ++ List.replicate s false ++ z).drop i).take w.length = w)
  set O₄ := O.filter (fun i ↦ (a ++ List.replicate s false).length ≤ i)
  have hcov : O ⊆ insert 0 O₄ := fun i hi ↦ by
    obtain ⟨_, hiw⟩ := Finset.mem_filter.mp hi
    rcases eq_or_ne i 0 with rfl | hi0
    · exact Finset.mem_insert_self 0 O₄
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, ?_⟩)
      rw [show (a ++ List.replicate s false).length = ℓ + s by simp [ha]]
      by_contra hlt_ls; have hw_len : w.length = ℓ := List.length_replicate
      have hrep := subslice_eq_replicate_of_mid hiw (d := ℓ - i) (k := 1)
        (by omega) (by omega) (by omega)
      simp only [w, List.drop_replicate, List.take_replicate,
        Nat.min_eq_left (by omega : 1 ≤ ℓ - (ℓ - i))] at hrep; cases hrep
  have hc4 : O₄.card ≤ Nat.listWordCount w z :=
    card_filter_ge_le_listWordCount w (a ++ List.replicate s false) z
  have hle := (Finset.card_le_card hcov).trans (Finset.card_insert_le 0 O₄); omega
private lemma listWordCount_replicate_true_infix_ge {ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hls : ℓ ≤ s)
    (pre suf : List Bool) :
    s + 1 - ℓ ≤
      Nat.listWordCount (List.replicate ℓ true) (pre ++ List.replicate s true ++ suf) := by
  have hsuff : s + 1 - ℓ ≤ Nat.listWordCount (List.replicate ℓ true)
      (List.replicate (ℓ - 1) true ++ (List.replicate (s + 1 - ℓ) true ++ suf)) := by
    rw [← List.append_assoc, ← List.replicate_add, ← listWordCount_bitCompl, bitCompl_replicate,
      Bool.not_true, bitCompl_append, bitCompl_replicate, Bool.not_true,
      listWordCount_replicate_false_cons ℓ (s + 1 - ℓ) hℓ]; omega
  have hsplit : pre ++ List.replicate s true ++ suf =
      pre ++ List.replicate (ℓ - 1) true ++ (List.replicate (s + 1 - ℓ) true ++ suf) := by
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (List.replicate _ _),
      ← List.replicate_add, show ℓ - 1 + (s + 1 - ℓ) = s by omega]
  rw [hsplit, listWordCount_append_buffer (by simp [hℓ]) (by simp)]; omega
private lemma length_le_of_mem_carryWordSet_replicate_true {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (k : ℤ)
    {ux : List Bool} (hux : ux ∈ carryWordSet ℓ t)
    (hsub : dyadicProg ux ⊆ blockDiffSet (List.replicate ℓ true) t k) :
    ux.length ≤ max (2 * binLen t + k.natAbs + ℓ + 1) (binLen t + k.natAbs + 2 * ℓ) := by
  rcases hux with ⟨u, x, hu, ⟨hx_len, _⟩ | ⟨s, y, hy_len, hy_ge, rfl⟩, rfl⟩
  · simp only [List.length_append, hu, hx_len]; omega
  · simp only [List.length_append, List.length_cons, List.length_replicate, hu, hy_len]
    by_cases hsl : s < ℓ
    · omega
    · obtain ⟨n, hn⟩ := dyadicProg_nonempty (u ++ false :: (List.replicate s true ++ y))
      have hbd := blockDiff_eq_on_carryWord (w := List.replicate ℓ true) (by simp; omega)
        (by simp [hu]) (Or.inr ⟨s, y, hy_len, hy_ge, rfl⟩) hn
      have hpart := carryPartnerSuffix_case_two s hy_len hy_ge
      rw [carryPartnerSuffix_def] at hpart; rw [mem_blockDiffSet.mp (hsub hn), hpart] at hbd
      set z := wordOfNat (binLen t) (binWordVal y + t - 2 ^ binLen t)
      rw [show u ++ (true :: (List.replicate s false ++ z)) =
            (u ++ [true]) ++ List.replicate s false ++ z by simp,
          show u ++ (false :: (List.replicate s true ++ y)) =
            (u ++ [false]) ++ List.replicate s true ++ y by simp] at hbd
      have hz_le := Nat.listWordCount_le (List.replicate ℓ true) z
      rw [length_wordOfNat, List.length_replicate] at hz_le
      have := listWordCount_replicate_true_mid_false_le hℓ (s := s) (z := z) (by omega)
        (a := u ++ [true]) (by simp [hu]; omega)
      have := listWordCount_replicate_true_infix_ge (ℓ := ℓ) (s := s) (by omega) (by omega)
        (u ++ [false]) y
      omega

/-- For `w ∈ {0^{|w|}, 1^{|w|}}` (`2 ≤ |w|`), `𝒟^w_t(k)` is a finite union of cells from
`carryPartition w.length t` with difference bounded by the sharp Case II carry bound. -/
theorem blockDiffSet_finite_union_of_const_word {w : List Bool} (hw : 2 ≤ w.length)
    (hconst : w = List.replicate w.length false ∨ w = List.replicate w.length true)
    (t : ℕ) (k : ℤ) :
    {A ∈ carryPartition w.length t | A ⊆ blockDiffSet w t k}.Finite ∧
      ∀ x ∈ carryWordSet w.length t, dyadicProg x ⊆ blockDiffSet w t k →
        2 ^ x.length ≤ 2 ^ max (2 * binLen t + k.natAbs + w.length + 1)
          (binLen t + k.natAbs + 2 * w.length) := by
  set M := max (2 * binLen t + k.natAbs + w.length + 1) (binLen t + k.natAbs + 2 * w.length)
  have hlen_bound : ∀ x ∈ carryWordSet w.length t,
      dyadicProg x ⊆ blockDiffSet w t k → x.length ≤ M := fun x hx hsub ↦ by
    rcases hconst with hw0 | hw1
    · have hcompl : List.bitCompl w = List.replicate w.length true := by
        conv_lhs => rw [hw0]
        exact bitCompl_replicate w.length false
      have hsymm_sub := (dyadicProg_symmCarryWord_subset_blockDiffSet_iff hw hx k).mpr hsub
      rw [hcompl] at hsymm_sub
      simpa only [length_symmCarryWord, Int.natAbs_neg] using
        length_le_of_mem_carryWordSet_replicate_true hw (-k)
          (symmCarryWord_mem_carryWordSet hx) hsymm_sub
    · rw [hw1] at hsub; exact length_le_of_mem_carryWordSet_replicate_true hw k hx hsub
  refine ⟨?_, fun x hx hsub ↦ Nat.pow_le_pow_right (by omega) (hlen_bound x hx hsub)⟩
  refine ((((Finset.range (M + 1)).biUnion (List.wordsOfLength Bool) :
    Finset (List Bool)) : Set (List Bool)).toFinite.image dyadicProg).subset ?_
  rintro A ⟨⟨x, hx, rfl⟩, hsub⟩
  exact ⟨x, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
    ⟨x.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_bound x hx hsub)),
      List.mem_wordsOfLength.mpr rfl⟩), rfl⟩
/-- Specialization of `blockDiffSet_finite_union_of_const_word` when `w.length - 1 ≤ binLen t`. -/
theorem blockDiffSet_finite_union_of_const_word_of_le {w : List Bool} (hw : 2 ≤ w.length)
    (hconst : w = List.replicate w.length false ∨ w = List.replicate w.length true)
    {t : ℕ} (ht : w.length - 1 ≤ binLen t) (k : ℤ) :
    {A ∈ carryPartition w.length t | A ⊆ blockDiffSet w t k}.Finite ∧
      ∀ x ∈ carryWordSet w.length t, dyadicProg x ⊆ blockDiffSet w t k →
        2 ^ x.length ≤ 2 ^ (2 * binLen t + k.natAbs + w.length + 1) := by
  obtain ⟨hfin, hbd⟩ := blockDiffSet_finite_union_of_const_word hw hconst t k
  have hmax : max (2 * binLen t + k.natAbs + w.length + 1) (binLen t + k.natAbs + 2 * w.length) =
      2 * binLen t + k.natAbs + w.length + 1 := Nat.max_eq_left (by omega)
  exact ⟨hfin, fun x hx hsub ↦ hmax ▸ hbd x hx hsub⟩
/-- Counterexample (`w = 11`, `t = 1`, `k = 0`, `n = 11`) refuting the unedited `2 ^ 3` bound. -/
theorem counterexample_prop_arith_prog_b_two :
    11 ∈ blockDiffSet [true, true] 1 0 ∧
      ¬ ∃ a b : ℕ,
        2 ^ a ≤ 2 ^ (2 * binLen 1 + (0 : ℤ).natAbs + ([true, true] : List Bool).length - 1) ∧
        11 ∈ Set.range (fun m : ℕ ↦ 2 ^ a * m + b) ∧
        Set.range (fun m : ℕ ↦ 2 ^ a * m + b) ⊆ blockDiffSet [true, true] 1 0 := by
  refine ⟨by rw [mem_blockDiffSet]; decide, fun ⟨a, b, ha, ⟨m₀, hm₀⟩, hsub⟩ ↦ ?_⟩
  have hexp : 2 * binLen 1 + (0 : ℤ).natAbs + ([true, true] : List Bool).length - 1 = 3 := by
    decide
  have ha3 : a ≤ 3 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (hexp ▸ ha)
  have hbad : blockDiff [true, true] 1 (11 + 2 ^ a * 2 ^ (2 - a)) = 0 :=
    hsub ⟨m₀ + 2 ^ (2 - a), by rw [← hm₀]; ring⟩
  revert hbad; interval_cases a <;> decide
/-- Counterexample (`w = 1111`, `t = 1`, `k = 0`, `n = 239`) refuting the unedited `2 ^ 5` bound. -/
theorem counterexample_prop_arith_prog_b_four :
    239 ∈ blockDiffSet [true, true, true, true] 1 0 ∧
      ¬ ∃ a b : ℕ,
        2 ^ a ≤
          2 ^ (2 * binLen 1 + (0 : ℤ).natAbs + ([true, true, true, true] : List Bool).length - 1) ∧
        239 ∈ Set.range (fun m : ℕ ↦ 2 ^ a * m + b) ∧
        Set.range (fun m : ℕ ↦ 2 ^ a * m + b) ⊆ blockDiffSet [true, true, true, true] 1 0 := by
  refine ⟨by rw [mem_blockDiffSet]; decide, fun ⟨a, b, ha, ⟨m₀, hm₀⟩, hsub⟩ ↦ ?_⟩
  have hexp :
      2 * binLen 1 + (0 : ℤ).natAbs + ([true, true, true, true] : List Bool).length - 1 = 5 := by
    decide
  have ha5 : a ≤ 5 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (hexp ▸ ha)
  have hbad : blockDiff [true, true, true, true] 1 (239 + 2 ^ a * 2 ^ (4 - a)) = 0 :=
    hsub ⟨m₀ + 2 ^ (4 - a), by rw [← hm₀]; ring⟩
  revert hbad; interval_cases a <;> decide

end Papers.arxiv_2412_15851
