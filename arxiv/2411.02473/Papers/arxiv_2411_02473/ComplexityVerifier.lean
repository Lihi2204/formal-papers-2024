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

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Binary Verifier Circuit and Binary-`K` Polynomial-Time Solver

1. Provides binary arithmetic lemmas (`bitsVal`, `colMul`, `carryRec`), `encodeBinaryNatList` bit
   indexing (`enc_len_props`, `getD_enc_cons`, `encBitIdx`, `isWellFormed_iff_enc`,
   `prod_dims_lt_two_pow`), and the polynomial-time verifier `spVerify` (for the qudit
   generalization `QuditSchmidtPartitionInstance`) together with `spVerify_computableInPolyTime`.
2. Proves that when the threshold `K` itself is encoded in binary alongside binary qubit counts
   `d₁, …, dₙ` (`SchmidtPartitionBinaryKInstance` / `schmidtPartitionBinaryKLanguage`), the
   decision problem collapses unconditionally to deterministic polynomial time
   (`schmidtPartitionBinaryKLanguage_inP`), because `Nat.clog 2 K` is bounded by the input
   bit-length.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): lines 525–534 (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2411_02473

open Computability

section PolyTimeHelpers

private abbrev CIP := @ComputableInPolyTime
private abbrev idB : List Bool → List Bool := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    CIP (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    CIP (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    CIP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : CIP ea idB f) (hg : CIP ea unaryUnit g) :
    CIP ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pmod2 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ}
    (hf : CIP ea unaryUnit f) :
    CIP ea unaryUnit (fun x ↦ f x % 2) :=
  (hf.prodMk (pconst 2)).comp computableInPolyTime_mod_unary

end PolyTimeHelpers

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
  induction B with
  | zero => simp [bitsVal]
  | succ B ih =>
    rw [bitsVal, Finset.sum_range_succ, pow_succ', ← bitsVal]
    cases f B <;> simp <;> omega

/-- Lower bound `2 ^ j ≤ bitsVal B f` whenever bit `j < B` is `true`. -/
theorem pow_le_bitsVal {B j : ℕ} {f : ℕ → Bool} (hj : j < B) (hf : f j = true) :
    2 ^ j ≤ bitsVal B f := by
  rw [bitsVal]
  simpa [hf] using Finset.single_le_sum (f := fun i ↦ if f i then 2 ^ i else 0)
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
  induction n with
  | zero => simp
  | succ n ih =>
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

/-- Bit-level characterization of `I.IsWellFormed` on `encodeQuditSchmidtPartition I`. -/
theorem isWellFormed_iff_enc (I : QuditSchmidtPartitionInstance) :
    I.IsWellFormed ↔
      (encodeQuditSchmidtPartition I).getD 0 false = true ∧
      ∀ p < (encodeQuditSchmidtPartition I).length / 2 - 1,
        (encodeQuditSchmidtPartition I).getD (2 * p) false = true ∨
        (encodeQuditSchmidtPartition I).getD (2 * (p + 1)) false = true := by
  rw [QuditSchmidtPartitionInstance.isWellFormed_iff, encodeQuditSchmidtPartition_def,
    ← all_pos_iff_enc I.target I.dims]; simp [and_comm]

/-- Both `I.target` and the total product of `I.dims` fit strictly inside
`(encodeQuditSchmidtPartition I).length / 2` bits. -/
theorem prod_dims_lt_two_pow (I : QuditSchmidtPartitionInstance) :
    I.target < 2 ^ ((encodeQuditSchmidtPartition I).length / 2) ∧
    (∏ i : Fin I.dims.length, I.dims[i]) < 2 ^ ((encodeQuditSchmidtPartition I).length / 2) := by
  have hB : (encodeBinaryNat I.target).length + 1 +
      ∑ i : Fin I.dims.length, (encodeBinaryNat I.dims[i]).length ≤
      (encodeQuditSchmidtPartition I).length / 2 := by
    have hsum : ∀ l : List ℕ, (∑ i : Fin l.length, (encodeBinaryNat l[i]).length) + l.length =
        (encodeBinaryNatList l).length / 2 := fun l ↦ by
      induction l with | nil => simp | cons d ds ih =>
        simp only [List.length_cons, Fin.sum_univ_succ]
        change (encodeBinaryNat d).length +
            (∑ i : Fin ds.length, (encodeBinaryNat ds[i]).length) + (ds.length + 1) = _
        rw [(enc_len_props ds).2 d, ← ih]; omega
    rw [encodeQuditSchmidtPartition_def, (enc_len_props I.dims).2 I.target, ← hsum I.dims]; omega
  refine ⟨lt_of_lt_of_le (lt_two_pow_length_encodeBinaryNat I.target)
      (Nat.pow_le_pow_right (by decide) (by omega)),
    lt_of_le_of_lt ((Finset.prod_le_prod fun i _ ↦
      (lt_two_pow_length_encodeBinaryNat I.dims[i]).le).trans_eq
        (Finset.prod_pow_eq_pow_sum Finset.univ
          (fun i : Fin I.dims.length ↦ (encodeBinaryNat I.dims[i]).length) 2))
      (Nat.pow_lt_pow_right (by decide) (by omega))⟩

/-! ### 3. Verifier circuit and polynomial-time computability -/

/-- Bit-width bound `B = (encodeQuditSchmidtPartition I).length / 2`. -/
def spB (I : QuditSchmidtPartitionInstance) : ℕ := (encodeQuditSchmidtPartition I).length / 2

/-- Definitional expansion of `spB`. -/
theorem spB_def (I : QuditSchmidtPartitionInstance) :
    spB I = (encodeQuditSchmidtPartition I).length / 2 := by rfl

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
      w.getD (B + 2 * (B + 1) * B + (B + 1) + (slot * (B + 1) + j) * B + r) false).length := by
  rfl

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
`iw.1 : QuditSchmidtPartitionInstance`. -/
def spVerify (iw : QuditSchmidtPartitionInstance × List Bool) : Bool :=
  let L := encodeQuditSchmidtPartition iw.1; let B := spB iw.1; let w := iw.2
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
theorem spVerify_def (iw : QuditSchmidtPartitionInstance × List Bool) :
    spVerify iw =
      (let L := encodeQuditSchmidtPartition iw.1; let B := spB iw.1; let w := iw.2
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

/-- Push function application inside `if c then f else g`. -/
theorem bool_ite_fun_apply (c : Bool) (f g : ℕ → Bool) (r : ℕ) :
    (if c then f else g) r = if c then f r else g r := by cases c <;> rfl

/-- The binary verifier `spVerify` is computable in polynomial time. -/
theorem spVerify_computableInPolyTime :
    ComputableInPolyTime
      (encodeProdList encodeQuditSchmidtPartition (id : List Bool → List Bool))
      encodeBool spVerify := by
  let enc := encodeProdList encodeQuditSchmidtPartition (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let encU := encodeProdList enc (encodeProdList unaryUnit unaryUnit)
  let encU1 := encodeProdList encU unaryUnit
  have hL_enc : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun iw ↦ encodeQuditSchmidtPartition iw.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hB_enc : ComputableInPolyTime enc unaryUnit (fun iw ↦ spB iw.1) :=
    pdiv (hL_enc.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 2)
  have hW_enc : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hU_fn : ComputableInPolyTime encU unaryUnit
      (fun q : (QuditSchmidtPartitionInstance × List Bool) × (ℕ × ℕ) ↦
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
      {f : α → QuditSchmidtPartitionInstance × List Bool} {hs hj : α → ℕ}
      (hf : ComputableInPolyTime ea enc f) (hhs : ComputableInPolyTime ea unaryUnit hs)
      (hhj : ComputableInPolyTime ea unaryUnit hj) :=
    (hf.prodMk (hhs.prodMk hhj)).comp hU_fn
  let getPT {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {f : α → QuditSchmidtPartitionInstance × List Bool} {hp hr : α → ℕ}
      (hf : ComputableInPolyTime ea enc f) (hhp : ComputableInPolyTime ea unaryUnit hp)
      (hhr : ComputableInPolyTime ea unaryUnit hr) :=
    pgetD (hf.comp hW_enc) (padd (padd (hf.comp hB_enc) (pmul hhp (hf.comp hB_enc))) hhr)
  let getPF {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {f : α → QuditSchmidtPartitionInstance × List Bool} {hp hr : α → ℕ}
      (hf : ComputableInPolyTime ea enc f) (hhp : ComputableInPolyTime ea unaryUnit hp)
      (hhr : ComputableInPolyTime ea unaryUnit hr) :=
    pgetD (hf.comp hW_enc) (padd (padd (padd (hf.comp hB_enc)
      (pmul (padd (hf.comp hB_enc) (pconst 1)) (hf.comp hB_enc)))
      (pmul hhp (hf.comp hB_enc))) hhr)
  let getInT {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {f : α → QuditSchmidtPartitionInstance × List Bool} {hp : α → ℕ}
      (hf : ComputableInPolyTime ea enc f) (hhp : ComputableInPolyTime ea unaryUnit hp) :=
    pgetD (hf.comp hW_enc) (padd (padd (hf.comp hB_enc)
      (pmul (pmul (pconst 2) (padd (hf.comp hB_enc) (pconst 1))) (hf.comp hB_enc))) hhp)
  let getDig {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {f : α → QuditSchmidtPartitionInstance × List Bool} {hp hr : α → ℕ}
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
  let hLe (g : (QuditSchmidtPartitionInstance × List Bool) → ℕ → Bool)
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

/-! ### 4. Polynomial-time solver for literal binary-`K` qubit `SCHMIDT-PARTITION` -/

private lemma count_range_lt_eq (B m : ℕ) (hm : m ≤ B) :
    ((List.range B).filter fun s ↦ decide (s < m)).length = m := by
  induction B with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    rcases lt_or_eq_of_le hm with hlt | hEq
    · have hB : ¬ B < m := by omega
      simp [ih (Nat.lt_succ_iff.mp hlt), hB]
    · rw [hEq]
      have hself : (List.range B).filter (fun s ↦ decide (s < B + 1)) = List.range B :=
        List.filter_eq_self.mpr fun s hs ↦
          decide_eq_true (Nat.lt_trans (List.mem_range.mp hs) (Nat.lt_succ_self B))
      rw [hself]
      simp

private def clog2 (K : ℕ) : ℕ :=
  ((List.range ((encodeBinaryNat K).length + 1)).filter fun s ↦ decide (2 ^ s < K)).length

private lemma clog2_eq_clog (K : ℕ) : clog2 K = Nat.clog 2 K := by
  have hle : Nat.clog 2 K ≤ (encodeBinaryNat K).length := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact (lt_two_pow_length_encodeBinaryNat K).le
  have hcongr : ∀ s, decide (2 ^ s < K) = decide (s < Nat.clog 2 K) := fun s ↦ by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
      ← not_iff_not, not_lt, not_lt, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  rw [clog2, List.filter_congr (fun s _ ↦ hcongr s)]
  exact count_range_lt_eq ((encodeBinaryNat K).length + 1) (Nat.clog 2 K) (by omega)

private lemma clog2_le_length_encodeBinaryNat (K : ℕ) :
    clog2 K ≤ (encodeBinaryNat K).length := by
  rw [clog2_eq_clog, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact (lt_two_pow_length_encodeBinaryNat K).le

private lemma computableInPolyTime_clog2 :
    ComputableInPolyTime encodeBinaryNat unaryUnit clog2 := by
  have hBound : ComputableInPolyTime encodeBinaryNat unaryUnit
      (fun K ↦ (encodeBinaryNat K).length + 1) :=
    padd computableInPolyTime_natBitLength_binary (pconst 1)
  have hPow2 : ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun q : ℕ × ℕ ↦ 2 ^ q.2) := by
    refine (((pconst 1).prodMk psnd).comp computableInPolyTime_shiftLeft_binary).of_eq fun q ↦ ?_
    simp
  have hPred : ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBool
      (fun q : ℕ × ℕ ↦ decide (2 ^ q.2 < q.1)) :=
    (hPow2.prodMk pfst).comp computableInPolyTime_lt_binNat
  exact hBound.count_lt hPred

private def binToUnaryBounded (T d : ℕ) : ℕ :=
  ((List.range T).filter fun s ↦ decide (s < d)).length

private lemma binToUnaryBounded_eq_of_lt {T d : ℕ} (hd : d < T) :
    binToUnaryBounded T d = d :=
  count_range_lt_eq T d hd.le

private lemma computableInPolyTime_binToUnaryBounded :
    ComputableInPolyTime (encodeProdList unaryUnit encodeBinaryNat) unaryUnit
      (fun p : ℕ × ℕ ↦ binToUnaryBounded p.1 p.2) := by
  have hBound : ComputableInPolyTime (encodeProdList unaryUnit encodeBinaryNat) unaryUnit
      (fun p : ℕ × ℕ ↦ p.1) := pfst
  have hPred : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit encodeBinaryNat) unaryUnit) encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ decide (q.2 < q.1.2)) :=
    ((psnd.comp computableInPolyTime_unaryToBinary).prodMk
      (pfst.comp psnd)).comp computableInPolyTime_lt_binNat
  exact hBound.count_lt hPred

private lemma length_encodeBinaryNat_le_cons_tail (k : ℕ) (ds : List ℕ) :
    (encodeBinaryNat k).length ≤ (encodeBinaryNatList (k :: ds)).length ∧
      ds.length ≤ (encodeBinaryNatList (k :: ds)).length := by
  have hk : (encodeBinaryNat k).length ≤ (encodeBinaryNatList (k :: ds)).length := by
    rw [encodeBinaryNatList_cons]
    have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
      intro bs
      induction bs with
      | nil => rfl
      | cons b bs ih => simp [ih]; omega
    simp only [List.length_append, List.length_cons, List.length_nil, hfm]; omega
  have hds := length_le_length_encodeBinaryNatList (k :: ds)
  simp only [List.length_cons] at hds
  exact ⟨hk, by omega⟩

private def spBkHasBig (xs : List ℕ) : Bool :=
  (List.range xs.tail.length).any fun j ↦ decide (clog2 (xs.headD 0) ≤ xs.tail.getD j 0)

private def spBkBigOk (xs : List ℕ) : Bool :=
  (List.range xs.tail.length).any fun j ↦
    decide (clog2 (xs.headD 0) ≤ xs.tail.getD j 0) &&
      decide (clog2 (xs.headD 0) + xs.tail.getD j 0 ≤ xs.tail.sum)

private def spBkDpInit (xs : List ℕ) : List Bool :=
  true :: List.replicate (xs.tail.length * clog2 (xs.headD 0)) false

private def spBkDpStep (q : (List ℕ × ℕ) × List Bool) : List Bool :=
  let xs := q.1.1
  let j := q.1.2
  let dp := q.2
  let T := clog2 (xs.headD 0)
  let M := xs.tail.length * T
  let d := binToUnaryBounded T (xs.tail.getD j 0)
  (List.range (M + 1)).map fun s ↦
    dp.getD s false || (decide (d ≤ s) && dp.getD (s - d) false)

private def spBkDpFinal (xs : List ℕ) : List Bool :=
  iterUnary spBkDpStep spBkDpInit xs xs.tail.length

private def spBkSmallOk (xs : List ℕ) : Bool :=
  let T := clog2 (xs.headD 0)
  let M := xs.tail.length * T
  let dp := spBkDpFinal xs
  (List.range (M + 1)).any fun s ↦
    decide (T ≤ s) && decide (T + s ≤ xs.tail.sum) && dp.getD s false

private lemma length_iterUnary_spBkDpStep (xs : List ℕ) (k : ℕ) :
    (iterUnary spBkDpStep spBkDpInit xs k).length =
      xs.tail.length * clog2 (xs.headD 0) + 1 := by
  induction k with
  | zero => simp [spBkDpInit]
  | succ k _ => simp [spBkDpStep]

private lemma spBkDp_spec (k₀ : ℕ) (ds : List ℕ)
    (hsmall : ∀ j < ds.length, ds.getD j 0 < clog2 k₀) (j : ℕ) (hj : j ≤ ds.length) :
    ∀ s ≤ ds.length * clog2 k₀,
      (iterUnary spBkDpStep spBkDpInit (k₀ :: ds) j).getD s false = true ↔
        ∃ E : Finset (Fin ds.length), (∀ i ∈ E, i.1 < j) ∧ (∑ i ∈ E, ds[i]) = s := by
  let T := clog2 k₀
  let M := ds.length * T
  induction j with
  | zero =>
    intro s hs
    simp only [iterUnary_zero, spBkDpInit, List.tail_cons, List.headD_cons]
    cases s with
    | zero =>
      simp only [List.getD_cons_zero, true_iff]
      exact ⟨∅, fun i hi ↦ by simp at hi, by simp⟩
    | succ s' =>
      have hfalse : (List.replicate M false).getD s' false = false := by
        rw [List.getD_eq_getElem?_getD]
        by_cases hlt : s' < M <;> simp [hlt]
      rw [List.getD_cons_succ]
      change (List.replicate M false).getD s' false = true ↔ _
      rw [hfalse]
      simp only [Bool.false_eq_true, false_iff, not_exists]
      rintro E ⟨hE, hsum⟩
      have hE0 : E = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]
        intro hi; have := hE i hi; omega
      simp [hE0] at hsum
  | succ j ih =>
    intro s hs
    change s ≤ M at hs
    have hj_lt : j < ds.length := by omega
    have hj_le : j ≤ ds.length := by omega
    let jFin : Fin ds.length := ⟨j, hj_lt⟩
    have hd_lt : ds.getD j 0 < T := hsmall j hj_lt
    have hd_eq : binToUnaryBounded T (ds.getD j 0) = ds.getD j 0 :=
      binToUnaryBounded_eq_of_lt hd_lt
    have hd_get : ds.getD j 0 = ds[jFin] := by
      simp [jFin, List.getD_eq_getElem?_getD, hj_lt]
    rw [iterUnary_succ]
    change ((List.range (M + 1)).map fun s' ↦
      (iterUnary spBkDpStep spBkDpInit (k₀ :: ds) j).getD s' false ||
        (decide (binToUnaryBounded T (ds.getD j 0) ≤ s') &&
          (iterUnary spBkDpStep spBkDpInit (k₀ :: ds) j).getD
            (s' - binToUnaryBounded T (ds.getD j 0)) false)).getD s false = true ↔ _
    have hslt : s < M + 1 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hslt, hd_eq]
    simp only [Option.map_some, Option.getD_some, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (hprev | ⟨hle, hsub⟩)
      · obtain ⟨E, hE, hsum⟩ := (ih hj_le s hs).mp hprev
        exact ⟨E, fun i hi ↦ (hE i hi).trans (Nat.lt_succ_self j), hsum⟩
      · have hs_sub : s - ds.getD j 0 ≤ ds.length * clog2 k₀ :=
          Nat.le_trans (Nat.sub_le s _) hs
        obtain ⟨E, hE, hsum⟩ := (ih hj_le (s - ds.getD j 0) hs_sub).mp hsub
        have hjnotin : jFin ∉ E := fun hmem ↦ by
          have hlt' := hE jFin hmem
          change j < j at hlt'
          omega
        refine ⟨insert jFin E, fun i hi ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | hiE
          · exact Nat.lt_succ_self j
          · exact Nat.lt_trans (hE i hiE) (Nat.lt_succ_self j)
        · rw [Finset.sum_insert hjnotin, hsum, ← hd_get]
          exact Nat.add_sub_cancel' hle
    · rintro ⟨E, hE, hsum⟩
      by_cases hjmem : jFin ∈ E
      · right
        have hle_j : ds[jFin] ≤ s := by
          rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hjmem
        have hle : ds.getD j 0 ≤ s := by rwa [hd_get]
        have hs_sub : s - ds.getD j 0 ≤ ds.length * clog2 k₀ :=
          Nat.le_trans (Nat.sub_le s _) hs
        refine ⟨hle, (ih hj_le (s - ds.getD j 0) hs_sub).mpr ⟨E.erase jFin, ?_, ?_⟩⟩
        · intro i hi
          have hne := (Finset.mem_erase.mp hi).1
          have hlt := hE i (Finset.mem_erase.mp hi).2
          have : i.1 ≠ j := fun heq ↦ hne (Fin.ext heq)
          omega
        · have hadd := Finset.add_sum_erase E (fun i ↦ ds[i]) hjmem
          rw [hsum] at hadd
          change (∑ i ∈ E.erase jFin, ds[i]) = s - ds.getD j 0
          rw [hd_get]; omega
      · left
        refine (ih hj_le s hs).mpr ⟨E, fun i hi ↦ ?_, hsum⟩
        have hlt := hE i hi
        have hne : i ≠ jFin := fun heq ↦ hjmem (heq ▸ hi)
        have : i.1 ≠ j := fun heq ↦ hne (Fin.ext heq)
        omega

private lemma computableInPolyTime_spBk :
    ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun xs ↦
        (((List.range xs.tail.length).all fun j ↦ decide (1 ≤ xs.tail.getD j 0)) &&
          decide (1 ≤ xs.headD 0)) &&
          (if spBkHasBig xs then spBkBigOk xs else spBkSmallOk xs)) := by
  have hK : CIP encodeBinaryNatList encodeBinaryNat (fun xs ↦ xs.headD 0) :=
    computableInPolyTime_headD_binNatList
  have hT : CIP encodeBinaryNatList unaryUnit (fun xs ↦ clog2 (xs.headD 0)) :=
    hK.comp computableInPolyTime_clog2
  have hds : CIP encodeBinaryNatList encodeBinaryNatList List.tail :=
    computableInPolyTime_tail_binNatList
  have hN : CIP encodeBinaryNatList unaryUnit (fun xs ↦ xs.tail.length) :=
    hds.comp computableInPolyTime_length_binNatList
  have hM : CIP encodeBinaryNatList unaryUnit (fun xs ↦ xs.tail.length * clog2 (xs.headD 0)) :=
    pmul hN hT
  have hSum : CIP encodeBinaryNatList encodeBinaryNat (fun xs ↦ xs.tail.sum) :=
    hds.comp computableInPolyTime_sum_binNatList
  have hallPos : CIP encodeBinaryNatList encodeBool
      (fun xs ↦ (List.range xs.tail.length).all fun j ↦ decide (1 ≤ xs.tail.getD j 0)) :=
    hN.forall_lt (((pconst 1).prodMk
      (((pfst.comp hds).prodMk psnd).comp computableInPolyTime_getD_binNatList)).comp
      computableInPolyTime_le_binNat)
  have hK1 : CIP encodeBinaryNatList encodeBool (fun xs ↦ decide (1 ≤ xs.headD 0)) :=
    ((pconst 1).prodMk hK).comp computableInPolyTime_le_binNat
  have hHeader := hallPos.and hK1
  have hItem : CIP (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ q.1.tail.getD q.2 0) :=
    ((pfst.comp hds).prodMk psnd).comp computableInPolyTime_getD_binNatList
  have hT_bin : CIP (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun q : List ℕ × ℕ ↦ clog2 (q.1.headD 0)) :=
    (pfst.comp hT).comp computableInPolyTime_unaryToBinary
  have hHasBig : CIP encodeBinaryNatList encodeBool spBkHasBig :=
    hN.exists_lt ((hT_bin.prodMk hItem).comp computableInPolyTime_le_binNat)
  have hBigOk : CIP encodeBinaryNatList encodeBool spBkBigOk := by
    have hc1 := (hT_bin.prodMk hItem).comp computableInPolyTime_le_binNat
    have hAdd := (hT_bin.prodMk hItem).comp computableInPolyTime_add_binNat
    have hc2 := (hAdd.prodMk (pfst.comp hSum)).comp computableInPolyTime_le_binNat
    exact hN.exists_lt (hc1.and hc2)
  have hDpInit : CIP encodeBinaryNatList idB spBkDpInit := by
    have hrep : CIP encodeBinaryNatList idB
        (fun xs ↦ List.replicate (xs.tail.length * clog2 (xs.headD 0)) false) :=
      (hM.prodMk (pconst false)).comp computableInPolyTime_list_replicate
    exact ((pconst true).prodMk hrep).comp computableInPolyTime_list_cons
  have hDpStep : CIP (encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) idB) idB
      spBkDpStep := by
    let encS := encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) idB
    have hM' : CIP encS unaryUnit
        (fun q : (List ℕ × ℕ) × List Bool ↦ q.1.1.tail.length * clog2 (q.1.1.headD 0) + 1) :=
      padd ((pfst.comp pfst).comp hM) (pconst 1)
    let encB := encodeProdList encS unaryUnit
    have hdp : CIP encB idB (fun r : ((List ℕ × ℕ) × List Bool) × ℕ ↦ r.1.2) :=
      pfst.comp psnd
    have hs : CIP encB unaryUnit (fun r : ((List ℕ × ℕ) × List Bool) × ℕ ↦ r.2) := psnd
    have hd : CIP encB unaryUnit
        (fun r : ((List ℕ × ℕ) × List Bool) × ℕ ↦
          binToUnaryBounded (clog2 (r.1.1.1.headD 0)) (r.1.1.1.tail.getD r.1.1.2 0)) :=
      (((pfst.comp (pfst.comp (pfst.comp hT))).prodMk
        ((pfst.comp pfst).comp hItem)).comp computableInPolyTime_binToUnaryBounded)
    have hbit : CIP encB encodeBool
        (fun r : ((List ℕ × ℕ) × List Bool) × ℕ ↦
          let d := binToUnaryBounded (clog2 (r.1.1.1.headD 0)) (r.1.1.1.tail.getD r.1.1.2 0)
          r.1.2.getD r.2 false || (decide (d ≤ r.2) && r.1.2.getD (r.2 - d) false)) :=
      (pgetD hdp hs).or ((ple hd hs).and (pgetD hdp (psub hs hd)))
    exact hM'.build_bool_list hbit
  have hDpFinal : CIP encodeBinaryNatList idB spBkDpFinal := by
    refine ComputableInPolyTime.iterate_unary hN hDpInit hDpStep
      (Polynomial.X * Polynomial.X + Polynomial.C 1) fun xs j _ ↦ ?_
    rw [length_iterUnary_spBkDpStep]
    have hle := length_encodeBinaryNat_le_cons_tail (xs.headD 0) xs.tail
    cases xs with
    | nil => simp [clog2]
    | cons k ds =>
      simp only [List.tail_cons, List.headD_cons] at hle ⊢
      have hclog : clog2 k ≤ (encodeBinaryNatList (k :: ds)).length :=
        (clog2_le_length_encodeBinaryNat k).trans hle.1
      have hmul : ds.length * clog2 k ≤
          (encodeBinaryNatList (k :: ds)).length * (encodeBinaryNatList (k :: ds)).length :=
        Nat.mul_le_mul hle.2 hclog
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      omega
  have hSmallOk : CIP encodeBinaryNatList encodeBool spBkSmallOk := by
    let encS := encodeProdList encodeBinaryNatList unaryUnit
    have hM1 : CIP encodeBinaryNatList unaryUnit
        (fun xs ↦ xs.tail.length * clog2 (xs.headD 0) + 1) := padd hM (pconst 1)
    have hc1 : CIP encS encodeBool
        (fun q : List ℕ × ℕ ↦ decide (clog2 (q.1.headD 0) ≤ q.2)) :=
      ple (pfst.comp hT) psnd
    have hTs_bin : CIP encS encodeBinaryNat
        (fun q : List ℕ × ℕ ↦ clog2 (q.1.headD 0) + q.2) :=
      (padd (pfst.comp hT) psnd).comp computableInPolyTime_unaryToBinary
    have hc2 : CIP encS encodeBool
        (fun q : List ℕ × ℕ ↦ decide (clog2 (q.1.headD 0) + q.2 ≤ q.1.tail.sum)) :=
      (hTs_bin.prodMk (pfst.comp hSum)).comp computableInPolyTime_le_binNat
    have hc3 : CIP encS encodeBool
        (fun q : List ℕ × ℕ ↦ (spBkDpFinal q.1).getD q.2 false) :=
      pgetD (pfst.comp hDpFinal) psnd
    exact hM1.exists_lt ((hc1.and hc2).and hc3)
  exact hHeader.and (ComputableInPolyTime.ite hHasBig hBigOk hSmallOk)

private lemma spBkHasBig_cons_iff (k₀ : ℕ) (ds : List ℕ) :
    spBkHasBig (k₀ :: ds) = true ↔ ∃ j < ds.length, clog2 k₀ ≤ ds.getD j 0 := by
  simp only [spBkHasBig, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  simp only [List.tail_cons, List.headD_cons]

private lemma spBkBigOk_cons_iff (k₀ : ℕ) (ds : List ℕ) :
    spBkBigOk (k₀ :: ds) = true ↔
      ∃ j < ds.length, clog2 k₀ ≤ ds.getD j 0 ∧ clog2 k₀ + ds.getD j 0 ≤ ds.sum := by
  simp only [spBkBigOk, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  simp only [List.tail_cons, List.headD_cons]

private lemma spBkSmallOk_cons_iff (k₀ : ℕ) (ds : List ℕ) :
    spBkSmallOk (k₀ :: ds) = true ↔
      ∃ s < ds.length * clog2 k₀ + 1,
        (clog2 k₀ ≤ s ∧ clog2 k₀ + s ≤ ds.sum) ∧
        (iterUnary spBkDpStep spBkDpInit (k₀ :: ds) ds.length).getD s false = true := by
  simp only [spBkSmallOk, spBkDpFinal, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [List.tail_cons, List.headD_cons]

/-- Literal binary-`K` qubit-system `SCHMIDT-PARTITION` (`schmidtPartitionBinaryKLanguage`)
belongs unconditionally to `InP encodeSchmidtPartitionBinaryK`. -/
theorem schmidtPartitionBinaryKLanguage_inP :
    InP encodeSchmidtPartitionBinaryK schmidtPartitionBinaryKLanguage := by
  let encList : SchmidtPartitionBinaryKInstance → List ℕ := fun I ↦ I.target :: I.qubits
  have hEnc : ComputableInPolyTime encodeSchmidtPartitionBinaryK encodeBinaryNatList encList :=
    (computableInPolyTime_id idB).reencode fun I ↦ (encodeSchmidtPartitionBinaryK_def I).symm
  let d : SchmidtPartitionBinaryKInstance → Bool := fun I ↦
    (((List.range (encList I).tail.length).all fun j ↦
        decide (1 ≤ (encList I).tail.getD j 0)) &&
      decide (1 ≤ (encList I).headD 0)) &&
      (if spBkHasBig (encList I) then spBkBigOk (encList I) else spBkSmallOk (encList I))
  refine inP_iff.mpr ⟨d, fun I ↦ ?_, hEnc.comp computableInPolyTime_spBk⟩
  rw [mem_schmidtPartitionBinaryKLanguage_iff_clog,
    SchmidtPartitionBinaryKInstance.isWellFormed_iff]
  dsimp only [d]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  dsimp only [encList]
  simp only [List.tail_cons, List.headD_cons]
  have hsum_tot : ∀ E : Finset (Fin I.qubits.length),
      (∑ i ∈ E, I.qubits[i]) + (∑ i ∈ Eᶜ, I.qubits[i]) = I.qubits.sum := fun E ↦ by
    rw [Finset.sum_add_sum_compl]; simp [Fin.sum_univ_getElem]
  constructor
  · rintro ⟨⟨hpos, hK1⟩, E, hE0, hE1⟩
    rw [← clog2_eq_clog I.target] at hE0 hE1
    refine ⟨⟨(forall_mem_one_le_iff_all_range I.qubits).mp hpos, hK1⟩, ?_⟩
    by_cases hbig : spBkHasBig (I.target :: I.qubits) = true
    · rw [ite_eq_left hbig, spBkBigOk_cons_iff]
      obtain ⟨j, hj, hjT⟩ := (spBkHasBig_cons_iff I.target I.qubits).mp hbig
      have hjget : I.qubits.getD j 0 = I.qubits[j]'hj := by
        simp [List.getD_eq_getElem?_getD, hj]
      have hjFin : (⟨j, hj⟩ : Fin I.qubits.length) ∈ E ∨
          (⟨j, hj⟩ : Fin I.qubits.length) ∈ Eᶜ := by
        by_cases hm : (⟨j, hj⟩ : Fin I.qubits.length) ∈ E <;> simp [hm]
      have hle_sum : clog2 I.target + I.qubits[j] ≤ I.qubits.sum := by
        have ht := hsum_tot E
        rcases hjFin with hm | hm
        · have h1 : I.qubits[j] ≤ ∑ i ∈ E, I.qubits[i] :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
          omega
        · have h1 : I.qubits[j] ≤ ∑ i ∈ Eᶜ, I.qubits[i] :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
          omega
      exact ⟨j, hj, hjT, by rw [hjget]; exact hle_sum⟩
    · rw [ite_eq_right (fun h ↦ absurd h hbig), spBkSmallOk_cons_iff]
      have hsmall : ∀ j < I.qubits.length, I.qubits.getD j 0 < clog2 I.target := by
        intro j hj
        by_contra hge
        exact hbig ((spBkHasBig_cons_iff I.target I.qubits).mpr ⟨j, hj, by omega⟩)
      let s : ℕ := ∑ i ∈ E, I.qubits[i]
      have hsum_le : I.qubits.sum ≤ I.qubits.length * clog2 I.target := by
        have hsum_fin : (∑ i : Fin I.qubits.length, I.qubits[i]) = I.qubits.sum := by
          simp [Fin.sum_univ_getElem]
        rw [← hsum_fin]
        calc (∑ i : Fin I.qubits.length, I.qubits[i])
            ≤ ∑ _i : Fin I.qubits.length, clog2 I.target := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi := hsmall i.1 i.2
              have higet : I.qubits.getD i.1 0 = I.qubits[i] := by
                simp [List.getD_eq_getElem?_getD, i.2]
              omega
          _ = I.qubits.length * clog2 I.target := by simp
      have ht := hsum_tot E
      have hs_le : s ≤ I.qubits.length * clog2 I.target := by
        dsimp only [s]; omega
      have hSs : clog2 I.target + s ≤ I.qubits.sum := by
        dsimp only [s]; omega
      have hdp := (spBkDp_spec I.target I.qubits hsmall I.qubits.length le_rfl s hs_le).mpr
        ⟨E, fun i _ ↦ i.2, rfl⟩
      exact ⟨s, Nat.lt_succ_of_le hs_le, ⟨hE0, hSs⟩, hdp⟩
  · rintro ⟨⟨hall, hK1⟩, hbranch⟩
    refine ⟨⟨(forall_mem_one_le_iff_all_range I.qubits).mpr hall, hK1⟩, ?_⟩
    rw [← clog2_eq_clog I.target]
    by_cases hbig : spBkHasBig (I.target :: I.qubits) = true
    · rw [ite_eq_left hbig, spBkBigOk_cons_iff] at hbranch
      obtain ⟨j, hj, hjT, hjSum⟩ := hbranch
      have hjget : I.qubits.getD j 0 = I.qubits[j]'hj := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [hjget] at hjT hjSum
      let E : Finset (Fin I.qubits.length) := {⟨j, hj⟩}
      have hEc : (∑ i ∈ Eᶜ, I.qubits[i]) = I.qubits.sum - I.qubits[j] := by
        have ht : I.qubits[j] + (∑ i ∈ Eᶜ, I.qubits[i]) = I.qubits.sum := by
          simpa [E] using hsum_tot E
        omega
      exact ⟨E, by simpa [E] using hjT, by rw [hEc]; omega⟩
    · rw [ite_eq_right (fun h ↦ absurd h hbig), spBkSmallOk_cons_iff] at hbranch
      obtain ⟨s, hs, ⟨hTs, hSs⟩, hdp⟩ := hbranch
      have hsmall : ∀ j < I.qubits.length, I.qubits.getD j 0 < clog2 I.target := by
        intro j hj
        by_contra hge
        exact hbig ((spBkHasBig_cons_iff I.target I.qubits).mpr ⟨j, hj, by omega⟩)
      obtain ⟨E, _, hsumE⟩ := (spBkDp_spec I.target I.qubits hsmall I.qubits.length le_rfl s
        (Nat.lt_succ_iff.mp hs)).mp hdp
      have ht := hsum_tot E
      exact ⟨E, by omega, by omega⟩

end Papers.arxiv_2411_02473
