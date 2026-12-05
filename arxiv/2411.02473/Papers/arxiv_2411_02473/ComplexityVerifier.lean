module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2411_02473.ComplexityDefs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Binary Verifier Circuit for `SCHMIDT-PARTITION`

Provides binary arithmetic lemmas (`bitsVal`, `colMul`, `carryRec`), `encodeBinaryNatList` bit
indexing (`enc_len_props`, `getD_enc_cons`, `encBitIdx`, `isWellFormed_iff_enc`,
`prod_dims_lt_two_pow`), and the polynomial-time verifier `spVerify` together with its polynomial
computability proof (`spVerify_computableInPolyTime`).

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): lines 525–534 (`NP` verifier).
-/

public section

namespace Papers.arxiv_2411_02473

open Computability

/-! ### 1. Binary bit-value, schoolbook column multiplication, and carries -/

/-- Natural number value of a `B`-bit LSB-first Boolean vector `f`. -/
def bitsVal (B : ℕ) (f : ℕ → Bool) : ℕ :=
  ∑ j ∈ Finset.range B, if f j then 2 ^ j else 0

/-- Definitional expansion of `bitsVal`. -/
theorem bitsVal_def (B : ℕ) (f : ℕ → Bool) :
    bitsVal B f = ∑ j ∈ Finset.range B, if f j then 2 ^ j else 0 := by rfl

/-- Congruence of `bitsVal` on indices `< B`. -/
theorem bitsVal_congr {B : ℕ} {f g : ℕ → Bool} (h : ∀ j < B, f j = g j) :
    bitsVal B f = bitsVal B g := by
  rw [bitsVal_def, bitsVal_def]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

/-- Any `B`-bit vector has value strictly less than `2 ^ B`. -/
theorem bitsVal_lt (B : ℕ) (f : ℕ → Bool) : bitsVal B f < 2 ^ B := by
  induction B with | zero => simp [bitsVal] | succ B ih =>
    rw [bitsVal, Finset.sum_range_succ, pow_succ', ← bitsVal]; cases f B <;> simp <;> omega

/-- Lower bound `2 ^ j ≤ bitsVal B f` whenever bit `j < B` is `true`. -/
theorem pow_le_bitsVal {B j : ℕ} {f : ℕ → Bool} (hj : j < B) (hf : f j = true) :
    2 ^ j ≤ bitsVal B f := by
  rw [bitsVal]; simpa [hf] using Finset.single_le_sum (f := fun i ↦ if f i then 2 ^ i else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hj)

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private lemma bitsVal_encodeBinaryNat (n : ℕ) :
    bitsVal (encodeBinaryNat n).length (fun j ↦ (encodeBinaryNat n).getD j false) = n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [bitsVal]
    · rw [encodeBinaryNat_eq_cons n hn0, bitsVal, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ']
      have hmul : (∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
          if (encodeBinaryNat (n / 2)).getD j false then 2 * 2 ^ j else 0) =
          2 * bitsVal (encodeBinaryNat (n / 2)).length
            (fun j ↦ (encodeBinaryNat (n / 2)).getD j false) := by
        rw [bitsVal, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hmul, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

private lemma lt_two_pow_length_encodeBinaryNat (n : ℕ) : n < 2 ^ (encodeBinaryNat n).length := by
  conv_lhs => rw [← bitsVal_encodeBinaryNat n]
  exact bitsVal_lt _ _

private lemma length_encodeBinaryNat_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (encodeBinaryNat n).length := by
  by_contra h0
  have hlen : (encodeBinaryNat n).length = 0 := by omega
  have hnil : encodeBinaryNat n = encodeBinaryNat 0 := by
    rw [List.length_eq_zero_iff.mp hlen, encodeBinaryNat_zero]
  have := encodeBinaryNat_injective hnil; omega

/-- Bitwise lexicographic characterization of `bitsVal B A ≤ bitsVal B C`. -/
theorem bitsVal_le_iff (B : ℕ) (A C : ℕ → Bool) :
    bitsVal B A ≤ bitsVal B C ↔
      (∀ j < B, A j = C j) ∨
      ∃ j < B, A j = false ∧ C j = true ∧ ∀ k < B, j < k → A k = C k := by
  induction B with
  | zero => simp [bitsVal]
  | succ B ih =>
    have hA := bitsVal_lt B A; have hC := bitsVal_lt B C
    have hadd (f : ℕ → Bool) :
        bitsVal (B + 1) f = bitsVal B f + if f B then 2 ^ B else 0 := by
      simp [bitsVal, Finset.sum_range_succ]
    rw [hadd A, hadd C]
    have hstep (hAB : A B = C B) :
        ((∀ j < B, A j = C j) ∨
          ∃ j < B, A j = false ∧ C j = true ∧ ∀ k < B, j < k → A k = C k) ↔
        ((∀ j < B + 1, A j = C j) ∨
          ∃ j < B + 1, A j = false ∧ C j = true ∧ ∀ k < B + 1, j < k → A k = C k) := by
      refine ⟨?_, ?_⟩
      · rintro (heq | ⟨j, hj, h1, h2, h3⟩)
        · exact Or.inl fun j hj ↦
            if hlt : j < B then heq j hlt else by rw [show j = B by omega, hAB]
        · exact Or.inr ⟨j, by omega, h1, h2, fun k hk hjk ↦
            if hlt : k < B then h3 k hlt hjk else by rw [show k = B by omega, hAB]⟩
      · rintro (heq | ⟨j, hj, h1, h2, h3⟩)
        · exact Or.inl fun j hj ↦ heq j (by omega)
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact Or.inr ⟨j, hlt, h1, h2, fun k hk hjk ↦ h3 k (by omega) hjk⟩
          · rw [hAB, h2] at h1; cases h1
    cases ha : A B <;> cases hc : C B <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    · exact ih.trans (hstep (by rw [ha, hc]))
    · exact ⟨fun _ ↦ Or.inr ⟨B, Nat.lt_succ_self B, ha, hc, fun _ _ _ ↦ by omega⟩,
        fun _ ↦ by omega⟩
    · refine ⟨fun h ↦ by omega, fun h ↦ ?_⟩
      rcases h with heq | ⟨j, hj, _, h2, h3⟩
      · have := heq B (Nat.lt_succ_self B); rw [ha, hc] at this; cases this
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl <;>
          [have := h3 B (Nat.lt_succ_self B) hlt; skip] <;> simp_all
    · rw [Nat.add_le_add_iff_right]; exact ih.trans (hstep (by rw [ha, hc]))

/-- Schoolbook column partial-product count at bit position `j` for `B`-bit operands `A, D`. -/
def colMul (A D : ℕ → Bool) (B j : ℕ) : ℕ :=
  ((List.range B).filter fun r ↦ decide (r ≤ j) && A r && D (j - r)).length

/-- Definitional expansion of `colMul`. -/
theorem colMul_def (A D : ℕ → Bool) (B j : ℕ) :
    colMul A D B j =
      ((List.range B).filter fun r ↦ decide (r ≤ j) && A r && D (j - r)).length := by rfl

private lemma length_filter_range (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ∑ r ∈ Finset.range n, if p r then 1 else 0 := by
  induction n with | zero => simp | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih]
    cases hpn : p n <;> simp [hpn]

/-- Weighted sum of column counts equals `bitsVal B A * bitsVal B D` when no overflow occurs. -/
theorem sum_colMul (A D : ℕ → Bool) (B : ℕ)
    (hno : ∀ r < B, ∀ s < B, A r = true → D s = true → r + s < B) :
    (∑ j ∈ Finset.range B, colMul A D B j * 2 ^ j) = bitsVal B A * bitsVal B D := by
  have hcol j : colMul A D B j * 2 ^ j =
      ∑ r ∈ Finset.range B, if (r ≤ j ∧ A r = true ∧ D (j - r) = true) then 2 ^ j else 0 := by
    rw [colMul, length_filter_range, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h1 : r ≤ j <;> by_cases h2 : A r = true <;>
      by_cases h3 : D (j - r) = true <;> simp [h1, h2, h3]
  simp_rw [hcol]; rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range B,
      (∑ j ∈ Finset.range B, if (r ≤ j ∧ A r = true ∧ D (j - r) = true) then 2 ^ j else 0) =
        ∑ s ∈ Finset.range B, if (A r = true ∧ D s = true) then 2 ^ r * 2 ^ s else 0 :=
    fun r hr ↦ by
      have hrB := Finset.mem_range.mp hr
      by_cases ha : A r = true
      · have h1 : (∑ j ∈ Finset.range B,
            if (r ≤ j ∧ A r = true ∧ D (j - r) = true) then 2 ^ j else 0) =
            ∑ s ∈ Finset.range (B - r), if D s = true then 2 ^ (r + s) else 0 := by
          conv_lhs => rw [show B = r + (B - r) by omega, Finset.sum_range_add]
          rw [Finset.sum_eq_zero (fun x hx ↦ by
            simp [show ¬ r ≤ x by have := Finset.mem_range.mp hx; omega]), zero_add]
          exact Finset.sum_congr rfl fun s _ ↦ by simp [ha]
        have h2 : (∑ s ∈ Finset.range B,
            if (A r = true ∧ D s = true) then 2 ^ r * 2 ^ s else 0) =
            ∑ s ∈ Finset.range (B - r), if D s = true then 2 ^ (r + s) else 0 := by
          conv_lhs => rw [show B = (B - r) + r by omega, Finset.sum_range_add]
          have hz : (∑ t ∈ Finset.range r, if (A r = true ∧ D (B - r + t) = true)
              then 2 ^ r * 2 ^ (B - r + t) else 0) = 0 :=
            Finset.sum_eq_zero fun t ht ↦ by
              by_cases hd : D (B - r + t) = true
              · exact absurd
                  (hno r hrB (B - r + t) (by have := Finset.mem_range.mp ht; omega) ha hd)
                  (by omega)
              · simp [hd]
          rw [hz, add_zero]; exact Finset.sum_congr rfl fun s _ ↦ by simp [ha, pow_add]
        rw [h1, h2]
      · simp [ha]
  rw [Finset.sum_congr rfl hinner, bitsVal, bitsVal, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    by_cases ha : A r = true <;> by_cases hd : D s = true <;> simp [ha, hd]

/-- Carry propagation recurrence for binary column sums `c`. -/
def carryRec (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (carryRec c j + c j) / 2

/-- Base equation `carryRec c 0 = 0`. -/
@[simp]
theorem carryRec_zero (c : ℕ → ℕ) : carryRec c 0 = 0 := by rfl

/-- Step equation `carryRec c (j + 1) = (carryRec c j + c j) / 2`. -/
@[simp]
theorem carryRec_succ (c : ℕ → ℕ) (j : ℕ) :
    carryRec c (j + 1) = (carryRec c j + c j) / 2 := by rfl

/-- Telescoping carry identity relating column counts `c` and carry sequence `k`. -/
theorem sum_col_eq_bits_add_carry (c k : ℕ → ℕ) (B : ℕ) (hk0 : k 0 = 0)
    (hstep : ∀ j < B, k (j + 1) = (k j + c j) / 2) :
    (∑ j ∈ Finset.range B, c j * 2 ^ j) =
      (∑ j ∈ Finset.range B, ((k j + c j) % 2) * 2 ^ j) + k B * 2 ^ B := by
  induction B with
  | zero => simp [hk0]
  | succ B ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      ih (fun j hj ↦ hstep j (by omega)), hstep B (Nat.lt_succ_self B), pow_succ']
    have hdm : 2 * ((k B + c B) / 2) + (k B + c B) % 2 = k B + c B := Nat.div_add_mod _ 2
    have hpow : (k B + c B) * 2 ^ B =
        ((k B + c B) % 2) * 2 ^ B + ((k B + c B) / 2) * (2 * 2 ^ B) := by
      calc (k B + c B) * 2 ^ B = (2 * ((k B + c B) / 2) + (k B + c B) % 2) * 2 ^ B := by rw [hdm]
        _ = ((k B + c B) % 2) * 2 ^ B + ((k B + c B) / 2) * (2 * 2 ^ B) := by ring
    linarith

/-- Uniqueness of base-2 expansions with remainder carries. -/
theorem bits_eq_of_sum_eq (b₁ b₂ : ℕ → ℕ) :
    ∀ m k₁ k₂, (∀ j < m, b₁ j < 2 ∧ b₂ j < 2) →
      (∑ j ∈ Finset.range m, b₁ j * 2 ^ j) + k₁ * 2 ^ m =
      (∑ j ∈ Finset.range m, b₂ j * 2 ^ j) + k₂ * 2 ^ m →
      (∀ j < m, b₁ j = b₂ j) ∧ k₁ = k₂ := by
  intro m; induction m with
  | zero => intro k₁ k₂ _ h; simpa using h
  | succ m ih =>
    intro k₁ k₂ hlt h; simp only [Finset.sum_range_succ, pow_succ'] at h
    obtain ⟨hp, ht⟩ := ih (b₁ m + 2 * k₁) (b₂ m + 2 * k₂) (fun j hj ↦ hlt j (by omega))
      (by linarith)
    have hm := hlt m (Nat.lt_succ_self m)
    exact ⟨fun j hj ↦ if hjm : j < m then hp j hjm else by rw [show j = m by omega]; omega,
      by omega⟩

/-! ### 2. Bit-level structure of `encodeBinaryNatList` -/

/-- Even-length and cons-splitting invariants of `encodeBinaryNatList`. -/
theorem enc_len_props (ds : List ℕ) :
    (encodeBinaryNatList ds).length % 2 = 0 ∧
    ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length :=
    fun bs ↦ by induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with | nil => rw [encodeBinaryNatList_nil]; rfl | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds; rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp; omega⟩

/-- Bit-level `getD` access across the head element, separator `[false, false]`, and tail of
`encodeBinaryNatList (d :: ds)`. -/
theorem getD_enc_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length) false = false ∧
    (encodeBinaryNatList (d :: ds)).getD (2 * (encodeBinaryNat d).length + 1) false = false ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p)) false =
      (encodeBinaryNatList ds).getD (2 * p) false) ∧
    ((encodeBinaryNatList (d :: ds)).getD (2 * ((encodeBinaryNat d).length + 1 + p) + 1) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false) := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have h0 : ([false, false] ++ encodeBinaryNatList ds).getD 0 false = false := rfl
  have h1 : ([false, false] ++ encodeBinaryNatList ds).getD 1 false = false := rfl
  have h2 : ([false, false] ++ encodeBinaryNatList ds).getD (2 * p + 2) false =
      (encodeBinaryNatList ds).getD (2 * p) false := by
    rw [show ([false, false] ++ encodeBinaryNatList ds) =
        false :: false :: encodeBinaryNatList ds from rfl,
      show 2 * p + 2 = (2 * p).succ.succ from rfl, List.getD_cons_succ, List.getD_cons_succ]
  have h3 : ([false, false] ++ encodeBinaryNatList ds).getD (2 * p + 3) false =
      (encodeBinaryNatList ds).getD (2 * p + 1) false := by
    rw [show ([false, false] ++ encodeBinaryNatList ds) =
        false :: false :: encodeBinaryNatList ds from rfl,
      show 2 * p + 3 = (2 * p + 1).succ.succ from rfl, List.getD_cons_succ, List.getD_cons_succ]
  refine ⟨(haux _ _ p).1,
    (haux _ ([false, false] ++ encodeBinaryNatList ds) 0).2.trans h0,
    (haux _ ([false, false] ++ encodeBinaryNatList ds) 1).2.trans h1, ?_, ?_⟩
  · rw [show 2 * ((encodeBinaryNat d).length + 1 + p) =
      2 * (encodeBinaryNat d).length + (2 * p + 2) by omega]
    exact (haux _ ([false, false] ++ encodeBinaryNatList ds) (2 * p + 2)).2.trans h2
  · rw [show 2 * ((encodeBinaryNat d).length + 1 + p) + 1 =
      2 * (encodeBinaryNat d).length + (2 * p + 3) by omega]
    exact (haux _ ([false, false] ++ encodeBinaryNatList ds) (2 * p + 3)).2.trans h3

/-- Running bit offset within the current number token of `encodeBinaryNatList`. -/
def encBitIdx (L : List Bool) : ℕ → ℕ
  | 0 => 0
  | p + 1 => if L.getD (2 * p) false then encBitIdx L p + 1 else 0

/-- Base equation `encBitIdx L 0 = 0`. -/
@[simp]
theorem encBitIdx_zero (L : List Bool) : encBitIdx L 0 = 0 := by rfl

/-- Step equation for `encBitIdx`. -/
@[simp]
theorem encBitIdx_succ (L : List Bool) (p : ℕ) :
    encBitIdx L (p + 1) = if L.getD (2 * p) false then encBitIdx L p + 1 else 0 := by rfl

/-- `encBitIdx L p ≤ p`. -/
theorem encBitIdx_le (L : List Bool) (p : ℕ) : encBitIdx L p ≤ p := by
  induction p with | zero => exact le_rfl | succ p ih => rw [encBitIdx]; split_ifs <;> omega

/-- Value of `encBitIdx` across head and tail tokens of `encodeBinaryNatList (d :: ds)`. -/
theorem encBitIdx_cons (d : ℕ) (ds : List ℕ) :
    (∀ p ≤ (encodeBinaryNat d).length, encBitIdx (encodeBinaryNatList (d :: ds)) p = p) ∧
    (∀ q, encBitIdx (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      encBitIdx (encodeBinaryNatList ds) q) := by
  let m := (encodeBinaryNat d).length
  refine ⟨fun p hp ↦ by
    induction p with | zero => rfl | succ p ih =>
      rw [encBitIdx, ((getD_enc_cons d ds p).1 (by omega)).1, ih (by omega)]; rfl, fun q ↦ ?_⟩
  induction q with
  | zero => simp only [encBitIdx, (getD_enc_cons d ds 0).2.1]; rfl
  | succ q ih => rw [show m + 1 + (q + 1) = (m + 1 + q) + 1 by omega, encBitIdx, encBitIdx,
      (getD_enc_cons d ds q).2.2.2.1, ih]

private lemma all_pos_iff_enc (d : ℕ) (ds : List ℕ) :
    (∀ x ∈ d :: ds, 1 ≤ x) ↔
      (encodeBinaryNatList (d :: ds)).getD 0 false = true ∧
      ∀ p < (encodeBinaryNatList (d :: ds)).length / 2 - 1,
        (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∨
        (encodeBinaryNatList (d :: ds)).getD (2 * (p + 1)) false = true := by
  induction ds generalizing d with
  | nil =>
    rw [(enc_len_props []).2 d]
    simp only [encodeBinaryNatList_nil, List.length_nil, Nat.zero_div, add_zero,
      Nat.add_sub_cancel, List.mem_singleton, forall_eq]
    refine ⟨fun hd ↦ ⟨((getD_enc_cons d [] 0).1 (length_encodeBinaryNat_pos hd)).1,
        fun p hp ↦ Or.inl ((getD_enc_cons d [] p).1 hp).1⟩, fun ⟨h0, _⟩ ↦ ?_⟩
    by_contra hlt; obtain rfl : d = 0 := by omega
    have hf := (getD_enc_cons 0 [] 0).2.1
    simp only [encodeBinaryNat_zero, List.length_nil, mul_zero] at hf; rw [hf] at h0; cases h0
  | cons d' ds ih =>
    let m := (encodeBinaryNat d).length
    have hlen : (encodeBinaryNatList (d :: d' :: ds)).length / 2 =
        m + 1 + (encodeBinaryNatList (d' :: ds)).length / 2 := (enc_len_props (d' :: ds)).2 d
    have hB' : 1 ≤ (encodeBinaryNatList (d' :: ds)).length / 2 := by
      rw [(enc_len_props ds).2 d']; omega
    constructor
    · intro h
      have hd : 1 ≤ d := h d (by simp)
      obtain ⟨h0', hrest'⟩ := (ih d').mp fun x hx ↦ h x (List.mem_cons_of_mem d hx)
      refine ⟨((getD_enc_cons d (d' :: ds) 0).1 (length_encodeBinaryNat_pos hd)).1, fun p hp ↦ ?_⟩
      rw [hlen] at hp; rcases lt_trichotomy p m with hpm | rfl | hmp
      · exact Or.inl ((getD_enc_cons d (d' :: ds) p).1 hpm).1
      · right; rw [show m + 1 = m + 1 + 0 by omega, (getD_enc_cons d (d' :: ds) 0).2.2.2.1]
        exact h0'
      · obtain ⟨q, rfl⟩ : ∃ q, p = m + 1 + q := ⟨p - (m + 1), by omega⟩
        rw [(getD_enc_cons d (d' :: ds) q).2.2.2.1, show m + 1 + q + 1 = m + 1 + (q + 1) by omega,
          (getD_enc_cons d (d' :: ds) (q + 1)).2.2.2.1]
        exact hrest' q (by omega)
    · intro ⟨h0, hpair⟩
      have hd : 1 ≤ d := by
        by_contra hlt; obtain rfl : d = 0 := by omega
        have hf := (getD_enc_cons 0 (d' :: ds) 0).2.1
        simp only [encodeBinaryNat_zero, List.length_nil, mul_zero] at hf; rw [hf] at h0; cases h0
      have h0' : (encodeBinaryNatList (d' :: ds)).getD 0 false = true := by
        have hp := hpair m (by rw [hlen]; omega)
        rw [(getD_enc_cons d (d' :: ds) 0).2.1, show m + 1 = m + 1 + 0 by omega,
          (getD_enc_cons d (d' :: ds) 0).2.2.2.1] at hp
        exact hp.resolve_left (by decide)
      have hall := (ih d').mpr ⟨h0', fun q hq ↦ by
        have hp := hpair (m + 1 + q) (by rw [hlen]; omega)
        rwa [(getD_enc_cons d (d' :: ds) q).2.2.2.1,
          show m + 1 + q + 1 = m + 1 + (q + 1) by omega,
          (getD_enc_cons d (d' :: ds) (q + 1)).2.2.2.1] at hp⟩
      intro x hx; rcases List.mem_cons.mp hx with rfl | hmem; exacts [hd, hall x hmem]

/-- Bit-level characterization of `I.IsWellFormed` on `encodeSchmidtPartition I`. -/
theorem isWellFormed_iff_enc (I : SchmidtPartitionInstance) :
    I.IsWellFormed ↔
      (encodeSchmidtPartition I).getD 0 false = true ∧
      ∀ p < (encodeSchmidtPartition I).length / 2 - 1,
        (encodeSchmidtPartition I).getD (2 * p) false = true ∨
        (encodeSchmidtPartition I).getD (2 * (p + 1)) false = true := by
  rw [SchmidtPartitionInstance.isWellFormed_iff, encodeSchmidtPartition_def,
    ← all_pos_iff_enc I.target I.dims]; simp [and_comm]

/-- Both `I.target` and the total product of `I.dims` fit strictly inside `(encodeSchmidtPartition
I).length / 2` bits. -/
theorem prod_dims_lt_two_pow (I : SchmidtPartitionInstance) :
    I.target < 2 ^ ((encodeSchmidtPartition I).length / 2) ∧
    (∏ i : Fin I.dims.length, I.dims[i]) < 2 ^ ((encodeSchmidtPartition I).length / 2) := by
  have hB : (encodeBinaryNat I.target).length + 1 +
      ∑ i : Fin I.dims.length, (encodeBinaryNat I.dims[i]).length ≤
      (encodeSchmidtPartition I).length / 2 := by
    have hsum : ∀ l : List ℕ, (∑ i : Fin l.length, (encodeBinaryNat l[i]).length) + l.length =
        (encodeBinaryNatList l).length / 2 := fun l ↦ by
      induction l with | nil => simp | cons d ds ih =>
        simp only [List.length_cons, Fin.sum_univ_succ]
        change (encodeBinaryNat d).length +
            (∑ i : Fin ds.length, (encodeBinaryNat ds[i]).length) + (ds.length + 1) = _
        rw [(enc_len_props ds).2 d, ← ih]; omega
    rw [encodeSchmidtPartition_def, (enc_len_props I.dims).2 I.target, ← hsum I.dims]; omega
  refine ⟨lt_of_lt_of_le (lt_two_pow_length_encodeBinaryNat I.target)
      (Nat.pow_le_pow_right (by decide) (by omega)),
    lt_of_le_of_lt ((Finset.prod_le_prod fun i _ ↦
      (lt_two_pow_length_encodeBinaryNat I.dims[i]).le).trans_eq
        (Finset.prod_pow_eq_pow_sum Finset.univ
          (fun i : Fin I.dims.length ↦ (encodeBinaryNat I.dims[i]).length) 2))
      (Nat.pow_lt_pow_right (by decide) (by omega))⟩

/-! ### 3. Verifier circuit and polynomial-time computability -/

/-- Bit-width bound `B = (encodeSchmidtPartition I).length / 2`. -/
def spB (I : SchmidtPartitionInstance) : ℕ := (encodeSchmidtPartition I).length / 2

/-- Definitional expansion of `spB`. -/
theorem spB_def (I : SchmidtPartitionInstance) :
    spB I = (encodeSchmidtPartition I).length / 2 := by rfl

/-- Partition side selector bit read from witness tape `w` at step `p`. -/
def spSide (w : List Bool) (p : ℕ) : Bool := w.getD p false

/-- Definitional expansion of `spSide`. -/
theorem spSide_def (w : List Bool) (p : ℕ) : spSide w p = w.getD p false := by rfl

/-- True-side partial product bit `r` at step `p` read from witness tape `w`. -/
def spPT (w : List Bool) (B p r : ℕ) : Bool := w.getD (B + p * B + r) false

/-- Definitional expansion of `spPT`. -/
theorem spPT_def (w : List Bool) (B p r : ℕ) :
    spPT w B p r = w.getD (B + p * B + r) false := by rfl

/-- False-side partial product bit `r` at step `p` read from witness tape `w`. -/
def spPF (w : List Bool) (B p r : ℕ) : Bool := w.getD (B + (B + 1) * B + p * B + r) false

/-- Definitional expansion of `spPF`. -/
theorem spPF_def (w : List Bool) (B p r : ℕ) :
    spPF w B p r = w.getD (B + (B + 1) * B + p * B + r) false := by rfl

/-- Flag bit indicating step `p` is still inside the target token. -/
def spInT (w : List Bool) (B p : ℕ) : Bool := w.getD (B + 2 * (B + 1) * B + p) false

/-- Definitional expansion of `spInT`. -/
theorem spInT_def (w : List Bool) (B p : ℕ) :
    spInT w B p = w.getD (B + 2 * (B + 1) * B + p) false := by rfl

/-- Unary-encoded auxiliary counter (`bIdx` or carry) decoded from witness tape `w`. -/
def spU (w : List Bool) (B slot j : ℕ) : ℕ :=
  ((List.range B).filter fun r ↦
    w.getD (B + 2 * (B + 1) * B + (B + 1) + (slot * (B + 1) + j) * B + r) false).length

/-- Definitional expansion of `spU`. -/
theorem spU_def (w : List Bool) (B slot j : ℕ) :
    spU w B slot j = ((List.range B).filter fun r ↦
      w.getD (B + 2 * (B + 1) * B + (B + 1) + (slot * (B + 1) + j) * B + r) false).length := by rfl

/-- Bit `r` of the number token ending at pair `p` of length `bIdx`. -/
def spDigit (L : List Bool) (bIdx p r : ℕ) : Bool :=
  decide (r < bIdx) && L.getD (2 * (p - bIdx + r) + 1) false

/-- Definitional expansion of `spDigit`. -/
theorem spDigit_def (L : List Bool) (bIdx p r : ℕ) :
    spDigit L bIdx p r = (decide (r < bIdx) && L.getD (2 * (p - bIdx + r) + 1) false) := by rfl

/-- Column partial-product count at bit `j` for verifier step `p`. -/
def spColMul (w L : List Bool) (B p j : ℕ) : ℕ :=
  ((List.range B).filter fun r ↦ decide (r ≤ j) &&
    (if spSide w p then spPT w B p r else spPF w B p r) &&
    spDigit L (spU w B 0 p) p (j - r)).length

/-- Definitional expansion of `spColMul`. -/
theorem spColMul_def (w L : List Bool) (B p j : ℕ) :
    spColMul w L B p j = ((List.range B).filter fun r ↦ decide (r ≤ j) &&
      (if spSide w p then spPT w B p r else spPF w B p r) &&
      spDigit L (spU w B 0 p) p (j - r)).length := by rfl

/-- Boolean circuit comparing `B`-bit LSB-first numbers `A ≤ C`. -/
def spLeBits (B : ℕ) (A C : ℕ → Bool) : Bool :=
  (List.range B).all (fun j ↦ A j == C j) ||
  (List.range B).any (fun j ↦ !(A j) && C j &&
    (List.range B).all (fun k ↦ !(decide (j < k)) || (A k == C k)))

/-- Definitional expansion of `spLeBits`. -/
theorem spLeBits_def (B : ℕ) (A C : ℕ → Bool) :
    spLeBits B A C = ((List.range B).all (fun j ↦ A j == C j) ||
      (List.range B).any (fun j ↦ !(A j) && C j &&
        (List.range B).all (fun k ↦ !(decide (j < k)) || (A k == C k)))) := by rfl

/-- `spLeBits B A C = true` if and only if `bitsVal B A ≤ bitsVal B C`. -/
theorem spLeBits_iff (B : ℕ) (A C : ℕ → Bool) :
    spLeBits B A C = true ↔ bitsVal B A ≤ bitsVal B C := by
  rw [bitsVal_le_iff]
  simp only [spLeBits, Bool.or_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨fun h ↦ h.imp id fun ⟨j, hj, ⟨hAj, hCj⟩, hk⟩ ↦
      ⟨j, hj, hAj, hCj, fun k hkB hjk ↦ (hk k hkB).resolve_left (by simp [hjk])⟩,
    fun h ↦ h.imp id fun ⟨j, hj, hAj, hCj, hk⟩ ↦ ⟨j, hj, ⟨hAj, hCj⟩, fun k hkB ↦
      if hjk : j < k then Or.inr (hk k hkB hjk) else Or.inl (by simp [hjk])⟩⟩

/-- Decoded value of a `spDigit` block equals `d`. -/
theorem bitsVal_spDigit_block {L : List Bool} {B off d : ℕ}
    (hmB : (encodeBinaryNat d).length ≤ B)
    (h1 : ∀ r < (encodeBinaryNat d).length,
      L.getD (2 * (off + r) + 1) false = (encodeBinaryNat d).getD r false) :
    bitsVal B (spDigit L (encodeBinaryNat d).length (off + (encodeBinaryNat d).length)) = d := by
  let m := (encodeBinaryNat d).length
  have hcongr : ∀ r < B, spDigit L m (off + m) r =
      (decide (r < m) && (encodeBinaryNat d).getD r false) := fun r _ ↦ by
    by_cases hrm : r < m
    · rw [spDigit, decide_eq_true hrm, Bool.true_and, Bool.true_and,
        show off + m - m + r = off + r by omega, h1 r hrm]
    · simp [spDigit, hrm]
  rw [bitsVal_congr hcongr, bitsVal, show B = m + (B - m) by omega, Finset.sum_range_add]
  have hz : (∑ x ∈ Finset.range (B - m),
      if (decide (m + x < m) && (encodeBinaryNat d).getD (m + x) false) = true then
        2 ^ (m + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [show ¬ m + x < m by omega]
  have hsub : (∑ r ∈ Finset.range m,
      if (decide (r < m) && (encodeBinaryNat d).getD r false) = true then 2 ^ r else 0) =
      bitsVal m (fun r ↦ (encodeBinaryNat d).getD r false) := by
    rw [bitsVal]; exact Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.mp hr]
  rw [hz, add_zero, hsub]; exact bitsVal_encodeBinaryNat d

/-- Polynomial-time verifier checking witness tape `iw.2` against
`iw.1 : SchmidtPartitionInstance`. -/
def spVerify (iw : SchmidtPartitionInstance × List Bool) : Bool :=
  let L := encodeSchmidtPartition iw.1; let B := spB iw.1; let w := iw.2
  let wfOk := L.getD 0 false && (List.range (B - 1)).all fun p ↦
    L.getD (2 * p) false || L.getD (2 * (p + 1)) false
  let idxOk := decide (spU w B 0 0 = 0) && (List.range B).all fun p ↦
    decide (spU w B 0 (p + 1) = if L.getD (2 * p) false then spU w B 0 p + 1 else 0)
  let tgtOk := spInT w B 0 && (List.range B).all fun p ↦
    spInT w B (p + 1) == (spInT w B p && L.getD (2 * p) false)
  let initOk := (List.range B).all fun r ↦
    (spPT w B 0 r == decide (r = 0)) && (spPF w B 0 r == decide (r = 0))
  let stepOk := (List.range B).all fun p ↦
    let sd := spSide w p
    let A := if sd then spPT w B p else spPF w B p
    let C := if sd then spPT w B (p + 1) else spPF w B (p + 1)
    let U0 := if sd then spPF w B p else spPT w B p
    let U1 := if sd then spPF w B (p + 1) else spPT w B (p + 1)
    if L.getD (2 * p) false || spInT w B p then
      (List.range B).all (fun r ↦ spPT w B (p + 1) r == spPT w B p r) &&
      (List.range B).all (fun r ↦ spPF w B (p + 1) r == spPF w B p r)
    else
      (List.range B).all (fun r ↦ U1 r == U0 r) &&
      (List.range B).all (fun r ↦ (List.range B).all fun s ↦
        !(A r && spDigit L (spU w B 0 p) p s) || decide (r + s < B)) &&
      decide (spU w B (p + 1) 0 = 0) && decide (spU w B (p + 1) B = 0) &&
      (List.range B).all fun j ↦
        let col := spColMul w L B p j
        decide (spU w B (p + 1) (j + 1) = (spU w B (p + 1) j + col) / 2) &&
        decide ((spU w B (p + 1) j + col) % 2 = if C j then 1 else 0)
  let threshOk := (List.range B).all fun p ↦
    !(spInT w B p && !(L.getD (2 * p) false)) ||
      (spLeBits B (spDigit L (spU w B 0 p) p) (spPT w B B) &&
       spLeBits B (spDigit L (spU w B 0 p) p) (spPF w B B))
  wfOk && idxOk && tgtOk && initOk && stepOk && threshOk

/-- Definitional expansion of `spVerify`. -/
theorem spVerify_def (iw : SchmidtPartitionInstance × List Bool) :
    spVerify iw =
      (let L := encodeSchmidtPartition iw.1; let B := spB iw.1; let w := iw.2
      let wfOk := L.getD 0 false && (List.range (B - 1)).all fun p ↦
        L.getD (2 * p) false || L.getD (2 * (p + 1)) false
      let idxOk := decide (spU w B 0 0 = 0) && (List.range B).all fun p ↦
        decide (spU w B 0 (p + 1) = if L.getD (2 * p) false then spU w B 0 p + 1 else 0)
      let tgtOk := spInT w B 0 && (List.range B).all fun p ↦
        spInT w B (p + 1) == (spInT w B p && L.getD (2 * p) false)
      let initOk := (List.range B).all fun r ↦
        (spPT w B 0 r == decide (r = 0)) && (spPF w B 0 r == decide (r = 0))
      let stepOk := (List.range B).all fun p ↦
        let sd := spSide w p
        let A := if sd then spPT w B p else spPF w B p
        let C := if sd then spPT w B (p + 1) else spPF w B (p + 1)
        let U0 := if sd then spPF w B p else spPT w B p
        let U1 := if sd then spPF w B (p + 1) else spPT w B (p + 1)
        if L.getD (2 * p) false || spInT w B p then
          (List.range B).all (fun r ↦ spPT w B (p + 1) r == spPT w B p r) &&
          (List.range B).all (fun r ↦ spPF w B (p + 1) r == spPF w B p r)
        else
          (List.range B).all (fun r ↦ U1 r == U0 r) &&
          (List.range B).all (fun r ↦ (List.range B).all fun s ↦
            !(A r && spDigit L (spU w B 0 p) p s) || decide (r + s < B)) &&
          decide (spU w B (p + 1) 0 = 0) && decide (spU w B (p + 1) B = 0) &&
          (List.range B).all fun j ↦
            let col := spColMul w L B p j
            decide (spU w B (p + 1) (j + 1) = (spU w B (p + 1) j + col) / 2) &&
            decide ((spU w B (p + 1) j + col) % 2 = if C j then 1 else 0)
      let threshOk := (List.range B).all fun p ↦
        !(spInT w B p && !(L.getD (2 * p) false)) ||
          (spLeBits B (spDigit L (spU w B 0 p) p) (spPT w B B) &&
           spLeBits B (spDigit L (spU w B 0 p) p) (spPF w B B))
      wfOk && idxOk && tgtOk && initOk && stepOk && threshOk) := by rfl

section PolyTimeHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private abbrev CIP := @ComputableInPolyTime
private lemma pfst [Finite αΓ] [Finite βΓ] :
    CIP (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    CIP (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : CIP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea unaryUnit (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea unaryUnit (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea unaryUnit (fun x ↦ f x / g x) := (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma peq {f g : α → ℕ} (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma plt {f g : α → ℕ} (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma ple {f g : α → ℕ} (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : CIP ea id f)
    (hg : CIP ea unaryUnit g) : CIP ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pmod2 [Finite αΓ] {f : α → ℕ} (hf : CIP ea unaryUnit f) :
    CIP ea unaryUnit (fun x ↦ f x % 2) :=
  (hf.prodMk (pconst 2)).comp computableInPolyTime_mod_unary
end PolyTimeHelpers

/-- Push function application inside `if c then f else g`. -/
theorem bool_ite_fun_apply (c : Bool) (f g : ℕ → Bool) (r : ℕ) :
    (if c then f else g) r = if c then f r else g r := by cases c <;> rfl

/-- The binary verifier `spVerify` is computable in polynomial time. -/
theorem spVerify_computableInPolyTime :
    ComputableInPolyTime (encodeProdList encodeSchmidtPartition (id : List Bool → List Bool))
      encodeBool spVerify := by
  let enc := encodeProdList encodeSchmidtPartition (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let encU := encodeProdList enc (encodeProdList unaryUnit unaryUnit)
  let encU1 := encodeProdList encU unaryUnit
  have hL_enc : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun iw ↦ encodeSchmidtPartition iw.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hB_enc : ComputableInPolyTime enc unaryUnit (fun iw ↦ spB iw.1) :=
    pdiv (hL_enc.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 2)
  have hW_enc : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hU_fn : ComputableInPolyTime encU unaryUnit
      (fun q : (SchmidtPartitionInstance × List Bool) × (ℕ × ℕ) ↦
        spU q.1.2 (spB q.1.1) q.2.1 q.2.2) := by
    have hB_u1 : ComputableInPolyTime encU1 unaryUnit (fun r ↦ spB r.1.1.1) :=
      pfst.comp (pfst.comp hB_enc)
    have hBase := padd (padd hB_u1 (pmul (pmul (pconst 2) (padd hB_u1 (pconst 1))) hB_u1))
      (padd hB_u1 (pconst 1))
    have hIdx := padd (padd hBase (pmul (padd (pmul (pfst.comp (psnd.comp pfst))
      (padd hB_u1 (pconst 1))) (pfst.comp (psnd.comp psnd))) hB_u1)) psnd
    exact ((pfst.comp hB_enc).count_lt (pgetD (pfst.comp (pfst.comp hW_enc)) hIdx)).of_eq
      fun _ ↦ rfl
  let getU {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {f : α → SchmidtPartitionInstance × List Bool} {hs hj : α → ℕ}
      (hf : ComputableInPolyTime ea enc f) (hhs : ComputableInPolyTime ea unaryUnit hs)
      (hhj : ComputableInPolyTime ea unaryUnit hj) :=
    (hf.prodMk (hhs.prodMk hhj)).comp hU_fn
  let getPT {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {f : α → SchmidtPartitionInstance × List Bool} {hp hr : α → ℕ}
      (hf : ComputableInPolyTime ea enc f) (hhp : ComputableInPolyTime ea unaryUnit hp)
      (hhr : ComputableInPolyTime ea unaryUnit hr) :=
    pgetD (hf.comp hW_enc) (padd (padd (hf.comp hB_enc) (pmul hhp (hf.comp hB_enc))) hhr)
  let getPF {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {f : α → SchmidtPartitionInstance × List Bool} {hp hr : α → ℕ}
      (hf : ComputableInPolyTime ea enc f) (hhp : ComputableInPolyTime ea unaryUnit hp)
      (hhr : ComputableInPolyTime ea unaryUnit hr) :=
    pgetD (hf.comp hW_enc) (padd (padd (padd (hf.comp hB_enc)
      (pmul (padd (hf.comp hB_enc) (pconst 1)) (hf.comp hB_enc)))
      (pmul hhp (hf.comp hB_enc))) hhr)
  let getInT {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {f : α → SchmidtPartitionInstance × List Bool} {hp : α → ℕ}
      (hf : ComputableInPolyTime ea enc f) (hhp : ComputableInPolyTime ea unaryUnit hp) :=
    pgetD (hf.comp hW_enc) (padd (padd (hf.comp hB_enc)
      (pmul (pmul (pconst 2) (padd (hf.comp hB_enc) (pconst 1))) (hf.comp hB_enc))) hhp)
  let getDig {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {f : α → SchmidtPartitionInstance × List Bool} {hp hr : α → ℕ}
      (hf : ComputableInPolyTime ea enc f) (hhp : ComputableInPolyTime ea unaryUnit hp)
      (hhr : ComputableInPolyTime ea unaryUnit hr) :=
    (plt hhr (getU hf (pconst 0) hhp)).and (pgetD (hf.comp hL_enc)
      (padd (pmul (pconst 2) (padd (psub hhp (getU hf (pconst 0) hhp)) hhr)) (pconst 1)))
  have hWF := (pgetD hL_enc (pconst 0)).and ((psub hB_enc (pconst 1)).forall_lt
    ((pgetD (pfst.comp hL_enc) (pmul (pconst 2) psnd)).or
      (pgetD (pfst.comp hL_enc) (pmul (pconst 2) (padd psnd (pconst 1))))))
  have hIdx := (peq (getU (computableInPolyTime_id enc) (pconst 0) (pconst 0)) (pconst 0)).and
    (hB_enc.forall_lt (peq (getU pfst (pconst 0) (padd psnd (pconst 1)))
      (ComputableInPolyTime.ite (pgetD (pfst.comp hL_enc) (pmul (pconst 2) psnd))
        (padd (getU pfst (pconst 0) psnd) (pconst 1)) (pconst 0))))
  have hTgt := (getInT (computableInPolyTime_id enc) (pconst 0)).and
    (hB_enc.forall_lt ((getInT pfst (padd psnd (pconst 1))).beq_bool
      ((getInT pfst psnd).and (pgetD (pfst.comp hL_enc) (pmul (pconst 2) psnd)))))
  have hInit := hB_enc.forall_lt
    (((getPT pfst (pconst 0) psnd).beq_bool (peq psnd (pconst 0))).and
      ((getPF pfst (pconst 0) psnd).beq_bool (peq psnd (pconst 0))))
  let hf2 : ComputableInPolyTime enc2 enc (fun q ↦ q.1.1) := pfst.comp pfst
  let hf3 : ComputableInPolyTime enc3 enc (fun q ↦ q.1.1.1) := pfst.comp hf2
  let hp2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  let hp3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.2) := pfst.comp hp2
  have hSd2 : ComputableInPolyTime enc2 encodeBool (fun q ↦ spSide q.1.1.2 q.1.2) :=
    pfst.comp (pgetD (pfst.comp hW_enc) psnd)
  have hSd3 : ComputableInPolyTime enc3 encodeBool (fun q ↦ spSide q.1.1.1.2 q.1.1.2) :=
    pfst.comp hSd2
  have hBranchT := ((pfst.comp hB_enc).forall_lt
      ((getPT hf2 (padd hp2 (pconst 1)) psnd).beq_bool (getPT hf2 hp2 psnd))).and
    ((pfst.comp hB_enc).forall_lt
      ((getPF hf2 (padd hp2 (pconst 1)) psnd).beq_bool (getPF hf2 hp2 psnd)))
  have hUnch := (pfst.comp hB_enc).forall_lt
    ((ComputableInPolyTime.ite hSd2 (getPF hf2 (padd hp2 (pconst 1)) psnd)
      (getPT hf2 (padd hp2 (pconst 1)) psnd)).beq_bool
     (ComputableInPolyTime.ite hSd2 (getPF hf2 hp2 psnd) (getPT hf2 hp2 psnd)))
  have hNoOv := (pfst.comp hB_enc).forall_lt ((hf2.comp hB_enc).forall_lt
    (((ComputableInPolyTime.ite hSd3 (getPT hf3 hp3 (pfst.comp psnd))
        (getPF hf3 hp3 (pfst.comp psnd))).and (getDig hf3 hp3 psnd)).not.or
      (plt (padd (pfst.comp psnd) psnd) (hf3.comp hB_enc))))
  have hCol := (hf2.comp hB_enc).count_lt (((ple psnd (pfst.comp psnd)).and
    (ComputableInPolyTime.ite hSd3 (getPT hf3 hp3 psnd) (getPF hf3 hp3 psnd))).and
    (getDig hf3 hp3 (psub (pfst.comp psnd) psnd)))
  have hCarries := ((peq (getU pfst (padd psnd (pconst 1)) (pconst 0)) (pconst 0)).and
    (peq (getU pfst (padd psnd (pconst 1)) (pfst.comp hB_enc)) (pconst 0))).and
    ((pfst.comp hB_enc).forall_lt
      ((peq (getU hf2 (padd hp2 (pconst 1)) (padd psnd (pconst 1)))
        (pdiv (padd (getU hf2 (padd hp2 (pconst 1)) psnd) hCol) (pconst 2))).and
      (peq (pmod2 (padd (getU hf2 (padd hp2 (pconst 1)) psnd) hCol))
        (ComputableInPolyTime.ite (ComputableInPolyTime.ite hSd2
          (getPT hf2 (padd hp2 (pconst 1)) psnd) (getPF hf2 (padd hp2 (pconst 1)) psnd))
          (pconst 1) (pconst 0)))))
  have hStep := hB_enc.forall_lt (ComputableInPolyTime.ite
    ((pgetD (pfst.comp hL_enc) (pmul (pconst 2) psnd)).or (getInT pfst psnd))
    hBranchT ((hUnch.and hNoOv).and hCarries))
  let hLe (g : (SchmidtPartitionInstance × List Bool) → ℕ → Bool)
      (hg2 : ComputableInPolyTime enc2 encodeBool (fun q ↦ g q.1.1 q.2))
      (hg3 : ComputableInPolyTime enc3 encodeBool (fun q ↦ g q.1.1.1 q.2)) :=
    ((pfst.comp hB_enc).forall_lt ((getDig hf2 hp2 psnd).beq_bool hg2)).or
    ((pfst.comp hB_enc).exists_lt (((getDig hf2 hp2 psnd).not.and hg2).and
      ((hf2.comp hB_enc).forall_lt ((plt (pfst.comp psnd) psnd).not.or
        ((getDig hf3 hp3 psnd).beq_bool hg3)))))
  have hThresh := hB_enc.forall_lt (((getInT pfst psnd).and
    (pgetD (pfst.comp hL_enc) (pmul (pconst 2) psnd)).not).not.or
    ((hLe (fun iw r ↦ spPT iw.2 (spB iw.1) (spB iw.1) r)
        (getPT hf2 (hf2.comp hB_enc) psnd) (getPT hf3 (hf3.comp hB_enc) psnd)).and
     (hLe (fun iw r ↦ spPF iw.2 (spB iw.1) (spB iw.1) r)
        (getPF hf2 (hf2.comp hB_enc) psnd) (getPF hf3 (hf3.comp hB_enc) psnd))))
  exact (((((hWF.and hIdx).and hTgt).and hInit).and hStep).and hThresh).of_eq fun iw ↦ by
    dsimp only [spVerify, spColMul, spSide, spLeBits]
    simp only [bool_ite_fun_apply, spPT, spPF, spInT, spDigit, id_eq, Bool.and_assoc,
      Function.comp_apply]; rfl

end Papers.arxiv_2411_02473
