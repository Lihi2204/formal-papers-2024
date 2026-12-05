module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaike van Twiller, Agnieszka Sivertsen,
   Rune M. Jensen, Kent H. Andersen, "An Efficient Integer Programming Model for Solving the
   Master Planning Problem of Container Vessel Stowage", arXiv:2408.08224,
   https://arxiv.org/abs/2408.08224v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.PartitionReduction
public import Papers.arxiv_2408_08224.StrictReduction

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Encoding, Polynomial-Time Computability, and NP-Hardness of Template Planning

Formalizes the prefix-free binary encoding `encodeDiscreteMPP` of discrete Master Planning
Problem instances (`DiscreteMPPInstance`), proves that both the paper's 3-port reduction
`partitionToTemplatePaper` (Section 4.4 of `arXiv:2408.08224v1`) and the 4-port strict reduction
`partitionToTemplateStrict` are computable in deterministic polynomial time
(`Computability.ComputableInPolyTime`) via an explicit multi-stack binary ripple-carry adder,
and deduces unconditional $\mathrm{NP}$-hardness (`Computability.IsNPHard`) of both
`irredundantTemplateFeasibleLanguage` and `templateFeasibleLanguage` by Karp reduction from
`Computability.posPartitionLanguage`.

## Main declarations

- `Papers.arxiv_2408_08224.encodeBoolListFrame`, `encodeBoolListList`, `encodeNatListList`,
  `encodeDiscreteMPP`, `encodeDiscreteMPP_injective`: prefix-free binary encodings of nested lists
  and `DiscreteMPPInstance`.
- `Papers.arxiv_2408_08224.computableInPolyTime_partitionToTemplatePaper`,
  `computableInPolyTime_partitionToTemplateStrict`: polynomial-time computability of the two
  reductions under `(encodeBinaryNatList, encodeDiscreteMPP)`.
- `Papers.arxiv_2408_08224.polyTimeManyOneReducible_posPartition_irredundantTemplate`,
  `polyTimeManyOneReducible_posPartition_template`: polynomial-time many-one (Karp) reductions
  from `Computability.posPartitionLanguage`.
- `Papers.arxiv_2408_08224.isNPHard_irredundantTemplateFeasibleLanguage`,
  `isNPHard_templateFeasibleLanguage`: unconditional $\mathrm{NP}$-hardness theorems for
  template planning feasibility.

## Source correspondence

- `sections/04_model.tex`:
  polynomial-time reduction from `Partition` and $\mathrm{NP}$-hardness of Template Planning.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08224

open Computability

/-! ### Prefix-Free Binary Encoding of `DiscreteMPPInstance` -/

/-- Prefix-free binary framing of a Boolean word: replaces each bit `b` with `[true, b]` and
appends the end-of-word sentinel `[false, false]`. -/
def encodeBoolListFrame (L : List Bool) : List Bool :=
  L.flatMap (fun b ↦ [true, b]) ++ [false, false]

/-- Prefix-free concatenation encoding of a list of Boolean words. -/
def encodeBoolListList : List (List Bool) → List Bool
  | [] => []
  | L :: Ls => encodeBoolListFrame L ++ encodeBoolListList Ls

private lemma encodeBoolListFrame_append_inj :
    ∀ (L₁ L₂ rest₁ rest₂ : List Bool),
      encodeBoolListFrame L₁ ++ rest₁ = encodeBoolListFrame L₂ ++ rest₂ →
        L₁ = L₂ ∧ rest₁ = rest₂
  | [], [], _, _, h => ⟨rfl, by simpa [encodeBoolListFrame] using h⟩
  | [], b :: _, _, _, h => by simp [encodeBoolListFrame] at h
  | b :: _, [], _, _, h => by simp [encodeBoolListFrame] at h
  | b₁ :: L₁, b₂ :: L₂, rest₁, rest₂, h => by
    simp only [encodeBoolListFrame, List.flatMap_cons, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    rcases h with ⟨_, rfl, htail⟩
    obtain ⟨rfl, rfl⟩ := encodeBoolListFrame_append_inj L₁ L₂ rest₁ rest₂ htail
    exact ⟨rfl, rfl⟩

/-- `encodeBoolListList` is injective on `List (List Bool)`. -/
theorem encodeBoolListList_injective : Function.Injective encodeBoolListList := by
  intro Ls₁
  induction Ls₁ with
  | nil =>
    intro Ls₂ h
    cases Ls₂ with
    | nil => rfl
    | cons _ _ => simp [encodeBoolListList, encodeBoolListFrame] at h
  | cons L₁ Ls₁ ih =>
    intro Ls₂ h
    cases Ls₂ with
    | nil => simp [encodeBoolListList, encodeBoolListFrame] at h
    | cons L₂ Ls₂ =>
      simp only [encodeBoolListList] at h
      obtain ⟨rfl, htail⟩ := encodeBoolListFrame_append_inj L₁ L₂ _ _ h
      rw [ih htail]

private lemma encodeBinaryNatList_nil' : encodeBinaryNatList [] = [] := encodeBinaryNatList_nil

private lemma encodeBinaryNatList_cons' (d : ℕ) (ds : List ℕ) :
    encodeBinaryNatList (d :: ds) =
      encodeBoolListFrame (encodeBinaryNat d) ++ encodeBinaryNatList ds := by
  simp [encodeBinaryNatList_cons, encodeBoolListFrame, List.append_assoc]

/-- Prefix-free binary encoding of a list of lists of natural numbers. -/
def encodeNatListList (xss : List (List ℕ)) : List Bool :=
  encodeBoolListList (xss.map encodeBinaryNatList)

/-- `encodeNatListList` is injective on `List (List ℕ)`. -/
theorem encodeNatListList_injective : Function.Injective encodeNatListList :=
  encodeBoolListList_injective.comp (List.map_injective_iff.mpr encodeBinaryNatList_injective)

/-- Prefix-free binary encoding of `DiscreteMPPInstance` over `Bool`. -/
def encodeDiscreteMPP (d : DiscreteMPPInstance) : List Bool :=
  encodeBoolListList
    [ encodeBinaryNat d.numLegs,
      encodeBinaryNat d.numBays,
      encodeBinaryNatList d.hatchCovers,
      encodeNatListList d.regDemand20,
      encodeNatListList d.regDemand40,
      encodeNatListList d.reeferDemand20,
      encodeNatListList d.reeferDemand40,
      encodeNatListList d.avgWeight,
      encodeBinaryNatList d.bayMidPos,
      encodeBinaryNatList d.bayForePos,
      encodeNatListList d.longDist,
      encodeNatListList d.buoyancy,
      encodeNatListList d.volCap,
      encodeNatListList d.reeferCap,
      encodeNatListList d.weightCap,
      encodeBinaryNatList d.maxLongCrane,
      encodeBinaryNatList d.lcgLowerPos,
      encodeBinaryNatList d.lcgLowerNeg,
      encodeBinaryNatList d.lcgUpperPos,
      encodeBinaryNatList d.lcgUpperNeg,
      encodeBinaryNatList d.bmLowerPos,
      encodeBinaryNatList d.bmLowerNeg,
      encodeBinaryNatList d.bmUpperPos,
      encodeBinaryNatList d.bmUpperNeg,
      encodeBinaryNat d.bigM ]

/-- `encodeDiscreteMPP` is injective on `DiscreteMPPInstance`. -/
theorem encodeDiscreteMPP_injective : Function.Injective encodeDiscreteMPP := by
  intro d₁ d₂ h
  have hlist := encodeBoolListList_injective h
  simp only [List.cons.injEq, and_true] at hlist
  rcases hlist with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  exact DiscreteMPPInstance.ext
    (encodeBinaryNat_injective h1) (encodeBinaryNat_injective h2) (encodeBinaryNatList_injective h3)
    (encodeNatListList_injective h4) (encodeNatListList_injective h5)
    (encodeNatListList_injective h6) (encodeNatListList_injective h7)
    (encodeNatListList_injective h8) (encodeBinaryNatList_injective h9)
    (encodeBinaryNatList_injective h10) (encodeNatListList_injective h11)
    (encodeNatListList_injective h12) (encodeNatListList_injective h13)
    (encodeNatListList_injective h14) (encodeNatListList_injective h15)
    (encodeBinaryNatList_injective h16) (encodeBinaryNatList_injective h17)
    (encodeBinaryNatList_injective h18) (encodeBinaryNatList_injective h19)
    (encodeBinaryNatList_injective h20) (encodeBinaryNatList_injective h21)
    (encodeBinaryNatList_injective h22) (encodeBinaryNatList_injective h23)
    (encodeBinaryNatList_injective h24) (encodeBinaryNat_injective h25)

/-! ### Pair-Block Structural Lemmas for `encodeBinaryNatList` -/

private lemma encodeBinaryNatList_replicate_zero (n : ℕ) :
    encodeBinaryNatList (List.replicate n 0) = List.replicate (2 * n) false := by
  induction n with
  | zero => simp [encodeBinaryNatList_nil]
  | succ n ih =>
    rw [List.replicate_succ, encodeBinaryNatList_cons, encodeBinaryNat_zero, ih]
    simp [show 2 * (n + 1) = 2 * n + 2 by omega, List.replicate_succ]

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_singleton, List.append_assoc]

private lemma enc_len_props (ds : List ℕ) :
    (encodeBinaryNatList ds).length % 2 = 0 ∧
    ∀ d, (encodeBinaryNatList (d :: ds)).length / 2 =
      (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => simp [encodeBinaryNatList_nil]
    | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
      simp; omega
  exact ⟨hev ds, fun d ↦ by
    have := hev ds
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
    simp; omega⟩

private lemma getD_enc_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p < (encodeBinaryNat d).length →
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false = true ∧
      (encodeBinaryNatList (d :: ds)).getD (2 * p + 1) false =
        (encodeBinaryNat d).getD p false) ∧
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
    intro bs r
    induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q
      refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeBinaryNatList_cons, List.append_assoc]
  have hf := fun q ↦ haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) q
  refine ⟨fun hp ↦ (hf p).1 hp, ?_, ?_, ?_, ?_⟩
  · simpa using (hf 0).2
  · simpa using (hf 1).2
  · have h := (hf (2 + 2 * p)).2
    rw [show 2 * (encodeBinaryNat d).length + (2 + 2 * p) =
      2 * ((encodeBinaryNat d).length + 1 + p) by omega,
      show 2 + 2 * p = 2 * p + 1 + 1 by omega, List.cons_append, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_succ] at h
    exact h
  · have h := (hf (2 + (2 * p + 1))).2
    rw [show 2 * (encodeBinaryNat d).length + (2 + (2 * p + 1)) =
      2 * ((encodeBinaryNat d).length + 1 + p) + 1 by omega,
      show 2 + (2 * p + 1) = (2 * p + 1) + 1 + 1 by omega, List.cons_append, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_succ] at h
    exact h

/-! ### Decoding List Length and Positivity from `encodeBinaryNatList` -/

private def countPairsFalse (L : List Bool) : ℕ :=
  ((List.range (L.length / 2)).filter fun p ↦ !(L.getD (2 * p) false)).length

private lemma countPairsFalse_encode (ds : List ℕ) :
    countPairsFalse (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [countPairsFalse, encodeBinaryNatList_nil]
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let f (p : ℕ) := !((encodeBinaryNatList (d :: ds)).getD (2 * p) false)
    have h1 : ((List.range m).filter f).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      dsimp only [f]
      rw [((getD_enc_cons d ds p).1 (List.mem_range.mp hp)).1]
      simp
    have h2 : ([m].filter f).length = 1 := by
      simp only [List.filter_cons, List.filter_nil, f, m, (getD_enc_cons d ds 0).2.1,
        Bool.not_false]
      rfl
    have h3 : (((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).filter
        f).length = ds.length := by
      rw [List.filter_map, List.length_map, ← ih]
      congr 1
      refine List.filter_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def, f]
      rw [(getD_enc_cons d ds q).2.2.2.1]
    dsimp only [countPairsFalse]
    rw [(enc_len_props ds).2 d, list_range_add (m + 1), List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append, h1, h2, h3]
    simp only [List.length_cons]; omega

private def checkAllPosPairs (L : List Bool) : Bool :=
  (List.range (L.length / 2)).all fun p ↦
    L.getD (2 * p) false || (decide (0 < p) && L.getD (2 * (p - 1)) false)

private lemma checkAllPosPairs_encode (ds : List ℕ) :
    checkAllPosPairs (encodeBinaryNatList ds) = decide (∀ d ∈ ds, 1 ≤ d) := by
  induction ds with
  | nil => simp [checkAllPosPairs, encodeBinaryNatList_nil]
  | cons d ds ih =>
    let m := (encodeBinaryNat d).length
    let g (p : ℕ) :=
      (encodeBinaryNatList (d :: ds)).getD (2 * p) false ||
        (decide (0 < p) && (encodeBinaryNatList (d :: ds)).getD (2 * (p - 1)) false)
    have h1 : (List.range m).all g = true := by
      rw [List.all_eq_true]
      intro p hp
      dsimp only [g]
      rw [((getD_enc_cons d ds p).1 (List.mem_range.mp hp)).1]
      simp
    have h3 : ((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).all g =
        decide (∀ x ∈ ds, 1 ≤ x) := by
      rw [← ih, List.all_map]
      have hpoint : (g ∘ fun x ↦ m + 1 + x) = fun q ↦
          ((encodeBinaryNatList ds).getD (2 * q) false ||
            (decide (0 < q) && (encodeBinaryNatList ds).getD (2 * (q - 1)) false)) :=
        funext fun q ↦ by
          dsimp only [Function.comp_def, g]
          rw [(getD_enc_cons d ds q).2.2.2.1]
          cases q with
          | zero => rw [Nat.add_zero, Nat.add_sub_cancel, (getD_enc_cons d ds 0).2.1]; simp
          | succ q' =>
            rw [show m + 1 + (q' + 1) - 1 = m + 1 + q' by omega,
              show q' + 1 - 1 = q' by omega, (getD_enc_cons d ds q').2.2.2.1]
            simp
      rw [hpoint]; rfl
    have hsplit : checkAllPosPairs (encodeBinaryNatList (d :: ds)) =
        (((List.range m).all g && g m) &&
          ((List.range ((encodeBinaryNatList ds).length / 2)).map (m + 1 + ·)).all g) := by
      rw [checkAllPosPairs]
      have hlen := (enc_len_props ds).2 d
      rw [hlen, list_range_add (m + 1), List.range_succ,
        List.all_append, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    rw [hsplit, h1, Bool.true_and, h3]
    by_cases hd : 1 ≤ d
    · have hmpos : 0 < m := by
        by_contra h0
        have := encodeBinaryNat_injective
          ((List.length_eq_zero_iff.mp (by omega : m = 0)).trans encodeBinaryNat_zero.symm)
        omega
      have hgm : g m = true := by
        dsimp only [g, m]
        rw [(getD_enc_cons d ds 0).2.1, decide_eq_true hmpos,
          ((getD_enc_cons d ds (m - 1)).1 (by omega)).1]
        rfl
      rw [hgm, Bool.true_and]; simp [hd]
    · obtain rfl : d = 0 := by omega
      have hm0 : m = 0 := by simp [m]
      have hgm : g m = false := by
        dsimp only [g]
        rw [hm0, Nat.mul_zero]
        have hsep := (getD_enc_cons 0 ds 0).2.1
        simp only [encodeBinaryNat_zero, List.length_nil, Nat.mul_zero] at hsep
        rw [hsep]; rfl
      rw [hgm, Bool.false_and]; simp

/-! ### Multi-Stack Ripple-Carry Binary Adder on `List Bool` -/

/-- Natural-number value of an LSB-first Boolean list. -/
private def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

/-- A Boolean list has no trailing `false`s (`[]` or ends with `true`). -/
private def CanonicalBits (bs : List Bool) : Prop :=
  bs = [] ∨ bs.getLastD false = true

private lemma canonicalBits_cons_of_ne_nil {b : Bool} {bs : List Bool} (hne : bs ≠ [])
    (hc : CanonicalBits bs) : CanonicalBits (b :: bs) := by
  rcases hc with rfl | hlast
  · exact (hne rfl).elim
  · right
    cases bs with
    | nil => exact (hne rfl).elim
    | cons c cs => simpa [List.getLastD] using hlast

private lemma canonicalBits_tail {bs : List Bool} (hc : CanonicalBits bs) :
    CanonicalBits bs.tail := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons _ tl =>
    cases tl with
    | nil => exact Or.inl rfl
    | cons c cs =>
      rcases hc with h | hlast
      · cases h
      · right; simpa [List.getLastD] using hlast

private lemma encodeBinaryNat_eq_cons_bits (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private lemma sum_bits_pow_eq (n : ℕ) :
    ∑ j ∈ Finset.range (encodeBinaryNat n).length,
      (if (encodeBinaryNat n).getD j false then 2 ^ j else 0) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [encodeBinaryNat_eq_cons_bits n hn0, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ']
      rw [show ∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
            (if (encodeBinaryNat (n / 2)).getD j false then 2 * 2 ^ j else 0) =
            2 * ∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
              (if (encodeBinaryNat (n / 2)).getD j false then 2 ^ j else 0) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

private lemma bitsVal_encodeBinaryNat (n : ℕ) : bitsVal (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [encodeBinaryNat_zero, bitsVal]
    · rw [encodeBinaryNat_eq_cons_bits n hn, bitsVal, ih (n / 2)
        (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

private lemma canonicalBits_encodeBinaryNat (n : ℕ) : CanonicalBits (encodeBinaryNat n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inl encodeBinaryNat_zero
    · rw [encodeBinaryNat_eq_cons_bits n hn]
      rcases eq_or_ne (n / 2) 0 with h0 | hpos
      · rw [h0, encodeBinaryNat_zero]; right; have h1 : n = 1 := by omega
        subst h1; simp [List.getLastD]
      · exact canonicalBits_cons_of_ne_nil
          (fun h ↦ hpos (encodeBinaryNat_injective (h.trans encodeBinaryNat_zero.symm)))
          (ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)))

private lemma eq_encodeBinaryNat_of_canonical {bs : List Bool} (hc : CanonicalBits bs) :
    bs = encodeBinaryNat (bitsVal bs) := by
  induction bs with
  | nil => exact encodeBinaryNat_zero.symm
  | cons b tl ih =>
    cases tl with
    | nil =>
      rcases hc with h | hlast
      · cases h
      · simp only [List.getLastD] at hlast
        subst hlast
        rw [bitsVal, bitsVal, encodeBinaryNat_def]
        decide
    | cons c cs =>
      have htlc : CanonicalBits (c :: cs) := canonicalBits_tail hc
      have htl_eq := ih htlc
      have htl_ne : c :: cs ≠ [] := by simp
      have hval_pos : 0 < bitsVal (c :: cs) := by
        by_contra h0
        have hz : bitsVal (c :: cs) = 0 := by omega
        rw [hz, encodeBinaryNat_zero] at htl_eq
        exact htl_ne htl_eq
      have htot_ne : (if b then 1 else 0) + 2 * bitsVal (c :: cs) ≠ 0 := by omega
      rw [bitsVal, encodeBinaryNat_eq_cons_bits _ htot_ne]
      congr 1
      · cases b <;> simp
      · have hdiv : ((if b then 1 else 0) + 2 * bitsVal (c :: cs)) / 2 = bitsVal (c :: cs) := by
          cases b <;> simp; omega
        rw [hdiv]
        exact htl_eq

private lemma encodeBinaryNat_div_two (n : ℕ) :
    encodeBinaryNat (n / 2) = (encodeBinaryNat n).tail := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [encodeBinaryNat_zero]
  · rw [encodeBinaryNat_eq_cons_bits n hn]; rfl

private lemma encodeBinaryNat_headD_eq_odd (n : ℕ) :
    (encodeBinaryNat n).headD false = decide (n % 2 = 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [encodeBinaryNat_zero]
  · rw [encodeBinaryNat_eq_cons_bits n hn]; rfl

/-- Single-step state transition of the binary ripple-carry adder adding `2 ^ pos` to `bs`.
State layout: `carry :: reversedOutputBits`. -/
private def addBitStep (q : ((List Bool × ℕ) × ℕ) × List Bool) : List Bool :=
  let bs := q.1.1.1; let pos := q.1.1.2; let i := q.1.2
  let b := bs.getD i false
  let cIn := q.2.headD false || decide (i = pos)
  (b && cIn) :: (b ^^ cIn) :: q.2.tail

/-- Adds `2 ^ pos` to an LSB-first Boolean list `bs`, returning an LSB-first Boolean list with no
trailing `false`s whenever `CanonicalBits bs`. -/
private def addBitAt (bs : List Bool) (pos : ℕ) : List Bool :=
  let st := iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) (max bs.length (pos + 1))
  if st.headD false then (true :: st.tail).reverse else st.tail.reverse

private lemma bitsVal_reverse_cons (xs : List Bool) (b : Bool) :
    bitsVal (b :: xs).reverse = bitsVal xs.reverse + (if b then 2 ^ xs.length else 0) := by
  have hstep : ∀ u v : List Bool, bitsVal (u ++ v) = bitsVal u + 2 ^ u.length * bitsVal v := by
    intro u v
    induction u with
    | nil => simp [bitsVal]
    | cons a u ihu =>
      rw [List.cons_append, bitsVal, ihu, bitsVal, List.length_cons, pow_succ']; ring
  rw [List.reverse_cons, hstep xs.reverse [b]]
  cases b <;> simp [bitsVal]

private lemma addBitStep_spec (bs : List Bool) (pos k : ℕ) :
    (k ≤ pos → (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).headD false = false) ∧
    (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).tail.length = k ∧
    bitsVal (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).tail.reverse +
      (if (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).headD false then 2 ^ k else 0) =
      (∑ i ∈ Finset.range k, (if bs.getD i false then 2 ^ i else 0)) +
        (if pos < k then 2 ^ pos else 0) := by
  induction k with
  | zero => simp [iterUnary_zero, bitsVal]
  | succ k ih =>
    rcases ih with ⟨hcz, hlen, hval⟩
    rw [iterUnary_succ]
    dsimp only [addBitStep, List.tail_cons, List.headD_cons]
    refine ⟨fun hk ↦ ?_, by simp [hlen], ?_⟩
    · have hc0 := hcz (by omega)
      have hne : k ≠ pos := by omega
      rw [hc0]; simp [hne]
    · rw [bitsVal_reverse_cons, hlen, Finset.sum_range_succ, pow_succ']
      set cPrev := (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).headD false
      set b := bs.getD k false
      have hbit_arith :
          (if (b ^^ (cPrev || decide (k = pos))) then (2 ^ k : ℕ) else 0) +
            (if (b && (cPrev || decide (k = pos))) then 2 * 2 ^ k else 0) =
          (if b then 2 ^ k else 0) + (if cPrev then 2 ^ k else 0) +
            (if k = pos then 2 ^ k else 0) := by
        by_cases hkp : k = pos
        · have hc0 : cPrev = false := hcz (by omega)
          subst hkp; simp only [hc0]; cases b <;> simp; ring_nf
        · cases b <;> cases cPrev <;> simp [hkp]; omega
      have hpos_split : (if pos < k + 1 then (2 ^ pos : ℕ) else 0) =
          (if pos < k then 2 ^ pos else 0) + (if k = pos then 2 ^ k else 0) := by
        by_cases hkp : k = pos
        · subst hkp; simp
        · by_cases hlt : pos < k
          · simp [hlt, hkp, show pos < k + 1 by omega]
          · simp [hlt, hkp, show ¬ pos < k + 1 by omega]
      linarith

private lemma bitsVal_eq_sum_getD (bs : List Bool) :
    bitsVal bs = ∑ i ∈ Finset.range bs.length, (if bs.getD i false then 2 ^ i else 0) := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    rw [bitsVal, List.length_cons, Finset.sum_range_succ', ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ', Finset.mul_sum]
    have hsum : (∑ x ∈ Finset.range tl.length, (if tl.getD x false then 2 * 2 ^ x else 0)) =
        ∑ x ∈ Finset.range tl.length, 2 * (if tl.getD x false then 2 ^ x else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hsum]
    cases b <;> simp; ring

private lemma bitsVal_addBitAt (bs : List Bool) (pos : ℕ) :
    bitsVal (addBitAt bs pos) = bitsVal bs + 2 ^ pos := by
  dsimp only [addBitAt]
  set k := max bs.length (pos + 1)
  rcases addBitStep_spec bs pos k with ⟨_, hlen, hval⟩
  have hsum_bs : (∑ i ∈ Finset.range k, (if bs.getD i false then 2 ^ i else 0)) = bitsVal bs := by
    have hk_ge : bs.length ≤ k := le_max_left _ _
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk_ge
    rw [hd, Finset.sum_range_add, bitsVal_eq_sum_getD]
    have hz : (∑ x ∈ Finset.range d, (if bs.getD (bs.length + x) false then 2 ^ (bs.length + x)
        else 0)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
    rw [hz, add_zero]
  have hpos_lt : pos < k := lt_of_lt_of_le (Nat.lt_succ_self pos) (le_max_right _ _)
  rw [hsum_bs, ite_eq_left_iff.mpr (fun hn ↦ (hn hpos_lt).elim)] at hval
  cases hc : (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).headD false
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hc] at hval
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hval
    exact hval
  · simp only [↓reduceIte]
    rw [hc] at hval
    simp only [↓reduceIte] at hval
    rw [bitsVal_reverse_cons, hlen, show (if true = true then 2 ^ k else 0) = 2 ^ k from rfl]
    exact hval

private lemma getLastD_eq_getD {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.getLastD d = l.getD (l.length - 1) d := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    cases xs with | nil => rfl | cons y ys => simpa [List.getLastD] using ih (List.cons_ne_nil y ys)

private lemma canonicalBits_addBitAt {bs : List Bool} (hc : CanonicalBits bs) (pos : ℕ) :
    CanonicalBits (addBitAt bs pos) := by
  dsimp only [addBitAt]
  set k := max bs.length (pos + 1)
  have hk_pos : 1 ≤ k := le_trans (by omega : 1 ≤ pos + 1) (le_max_right _ _)
  rcases addBitStep_spec bs pos k with ⟨_, hlen, hval⟩
  cases hcarry : (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).headD false
  · have hpos_val : 0 < bitsVal
        (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).tail.reverse := by
      have : 0 < 2 ^ pos := Nat.two_pow_pos pos
      have hval2 := bitsVal_addBitAt bs pos
      dsimp only [addBitAt] at hval2
      change bitsVal (if (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).headD false then
        (true :: (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).tail).reverse
        else (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).tail.reverse) =
        bitsVal bs + 2 ^ pos at hval2
      rw [hcarry] at hval2
      simp only [Bool.false_eq_true, ↓reduceIte] at hval2
      omega
    have hne : (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).tail.reverse ≠ [] := by
      intro hnil; rw [hnil] at hpos_val; cases hpos_val
    simp only [Bool.false_eq_true, ↓reduceIte]
    right
    have hhead_st : ∀ m,
        (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) (m + 1)).tail.headD false =
        (bs.getD m false ^^
          ((iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) m).headD false ||
            decide (m = pos))) := fun m ↦ by rw [iterUnary_succ]; rfl
    obtain ⟨m, hm_eq⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hlast_eq :
        (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).tail.reverse.getLastD false =
          (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).tail.headD false := by
      cases hst : (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) k).tail with
      | nil => simp [hst] at hne
      | cons x xs => simp
    rw [hlast_eq, hm_eq, hhead_st]
    by_cases hgt : pos + 1 ≤ bs.length
    · have hm : m = bs.length - 1 := by
        have : max bs.length (pos + 1) = bs.length := max_eq_left hgt
        omega
      have hbm : bs.getD m false = true := by
        rcases hc with hnil | hlast
        · subst hnil; simp at hgt
        · rw [hm, ← getLastD_eq_getD bs false (by intro hn; subst hn; simp at hgt)]
          exact hlast
      have hcout := hcarry
      rw [hm_eq, iterUnary_succ] at hcout
      dsimp only [addBitStep, List.headD_cons] at hcout
      by_cases hmp : m = pos
      · rw [hbm, decide_eq_true hmp, Bool.or_true, Bool.true_and] at hcout
        cases hcout
      · simp only [hbm, decide_eq_false hmp, Bool.or_false, Bool.true_xor]
        rw [hbm, decide_eq_false hmp, Bool.or_false, Bool.true_and] at hcout
        rw [hcout]; decide
    · have hm : m = pos := by
        have : max bs.length (pos + 1) = pos + 1 := max_eq_right (by omega)
        omega
      have hbm : bs.getD m false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [hbm, hm]; simp
  · simp only [↓reduceIte]
    right; simp

private lemma addBitAt_encodeBinaryNat (n pos : ℕ) :
    addBitAt (encodeBinaryNat n) pos = encodeBinaryNat (n + 2 ^ pos) := by
  have hc := canonicalBits_addBitAt (canonicalBits_encodeBinaryNat n) pos
  rw [eq_encodeBinaryNat_of_canonical hc, bitsVal_addBitAt, bitsVal_encodeBinaryNat]

private lemma length_addBitAt_le (bs : List Bool) (pos : ℕ) :
    (addBitAt bs pos).length ≤ max bs.length (pos + 1) + 1 := by
  dsimp only [addBitAt]
  set k := max bs.length (pos + 1)
  have hlen := (addBitStep_spec bs pos k).2.1
  split_ifs <;> simp [hlen]

/-! ### Polynomial-Time Computability of `addBitAt` and `sumBits` -/

private lemma computableInPolyTime_addBitAt :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ addBitAt p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let pbs : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst :=
    computableInPolyTime_fst _ _
  let ppos : ComputableInPolyTime enc unaryUnit Prod.snd :=
    computableInPolyTime_snd _ _
  let pbound : ComputableInPolyTime enc unaryUnit
      (fun p : List Bool × ℕ ↦
        if decide (p.1.length ≤ p.2 + 1) then p.2 + 1 else p.1.length) :=
    ComputableInPolyTime.ite
      (((pbs.comp (computableInPolyTime_length _)).prodMk
        (ppos.comp computableInPolyTime_succ_unary)).comp computableInPolyTime_le_unary)
      (ppos.comp computableInPolyTime_succ_unary)
      (pbs.comp (computableInPolyTime_length _))
  let encStep := encodeProdList enc unaryUnit
  let encFull := encodeProdList encStep (id : List Bool → List Bool)
  let qbs : ComputableInPolyTime encFull (id : List Bool → List Bool) (fun q ↦ q.1.1.1) :=
    ((computableInPolyTime_fst encStep (id : List Bool → List Bool)).comp
      (computableInPolyTime_fst enc unaryUnit)).comp pbs
  let qpos : ComputableInPolyTime encFull unaryUnit (fun q ↦ q.1.1.2) :=
    ((computableInPolyTime_fst encStep (id : List Bool → List Bool)).comp
      (computableInPolyTime_fst enc unaryUnit)).comp ppos
  let qi : ComputableInPolyTime encFull unaryUnit (fun q ↦ q.1.2) :=
    (computableInPolyTime_fst encStep (id : List Bool → List Bool)).comp
      (computableInPolyTime_snd enc unaryUnit)
  let qst : ComputableInPolyTime encFull (id : List Bool → List Bool) (fun q ↦ q.2) :=
    computableInPolyTime_snd _ _
  let qb : ComputableInPolyTime encFull encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
    (qbs.prodMk qi).comp computableInPolyTime_list_getD
  let qcIn : ComputableInPolyTime encFull encodeBool
      (fun q ↦ q.2.headD false || decide (q.1.2 = q.1.1.2)) :=
    (qst.comp computableInPolyTime_list_headD).or
      ((qi.prodMk qpos).comp computableInPolyTime_eq_unary)
  let qbOut : ComputableInPolyTime encFull encodeBool
      (fun q ↦ (q.1.1.1.getD q.1.2 false) ^^ (q.2.headD false || decide (q.1.2 = q.1.1.2))) :=
    (qb.beq_bool qcIn).not
  let qcOut : ComputableInPolyTime encFull encodeBool
      (fun q ↦ (q.1.1.1.getD q.1.2 false) && (q.2.headD false || decide (q.1.2 = q.1.1.2))) :=
    qb.and qcIn
  let hstep : ComputableInPolyTime encFull (id : List Bool → List Bool) addBitStep :=
    (qcOut.prodMk ((qbOut.prodMk (qst.comp computableInPolyTime_list_tail)).comp
      computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  have hbound_eq : ∀ p : List Bool × ℕ,
      (if decide (p.1.length ≤ p.2 + 1) then p.2 + 1 else p.1.length) =
        max p.1.length (p.2 + 1) := fun ⟨bs, pos⟩ ↦ by
    by_cases h : bs.length ≤ pos + 1
    · simp [h]
    · simp [h, max_eq_left (by omega : pos + 1 ≤ bs.length)]
  have hiter := (pbound.of_eq hbound_eq).iterate_unary
    (computableInPolyTime_const enc (id : List Bool → List Bool) [false])
    hstep (Polynomial.X + Polynomial.C 2) fun ⟨bs, pos⟩ j hj ↦ by
      have hlen := (addBitStep_spec bs pos j).2.1
      have hj_le : j ≤ max bs.length (pos + 1) := hj
      have hst_len : (iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) j).length ≤ j + 1 := by
        cases hst : iterUnary addBitStep (fun _ ↦ [false]) (bs, pos) j with
        | nil => simp
        | cons _ tl => rw [hst, List.tail_cons] at hlen; simp [hlen]
      simp only [enc, length_encodeProdList, id_eq, length_unaryUnit, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      omega
  have hres := ComputableInPolyTime.ite
    (hiter.comp computableInPolyTime_list_headD)
    ((((computableInPolyTime_const enc encodeBool true).prodMk
      (hiter.comp computableInPolyTime_list_tail)).comp computableInPolyTime_list_cons).comp
      computableInPolyTime_list_reverse)
    ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse)
  exact hres.of_eq fun ⟨bs, pos⟩ ↦ by rfl

/-- Bit-significance index of pair `p` inside `L`: counts consecutive `true` pairs immediately
preceding `p`. -/
private def bitIdxRun : List Bool → ℕ → ℕ
  | _, 0 => 0
  | L, p + 1 => if L.getD (2 * p) false then bitIdxRun L p + 1 else 0

private lemma bitIdxRun_enc_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    (p ≤ (encodeBinaryNat d).length →
      bitIdxRun (encodeBinaryNatList (d :: ds)) p = p) ∧
    bitIdxRun (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + p) =
      bitIdxRun (encodeBinaryNatList ds) p := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · induction p with
    | zero => rfl
    | succ p ih =>
      simp only [bitIdxRun]
      rw [((getD_enc_cons d ds p).1 (by omega)).1, ih (by omega)]; simp
  · induction p with
    | zero => simp only [bitIdxRun]; rw [(getD_enc_cons d ds 0).2.1]; simp
    | succ p ih =>
      rw [show (encodeBinaryNat d).length + 1 + (p + 1) =
        ((encodeBinaryNat d).length + 1 + p) + 1 by omega]
      simp only [bitIdxRun]
      rw [(getD_enc_cons d ds p).2.2.2.1, ih]

private lemma bitIdxRun_le (L : List Bool) (p : ℕ) : bitIdxRun L p ≤ p := by
  induction p with
  | zero => simp [bitIdxRun]
  | succ p ih => simp only [bitIdxRun]; split_ifs <;> omega

/-- Accumulates `2 ^ (bitIdxRun L p)` into `acc` for each `p < k` where `L[2p] = true` and
`L[2p+1] = true`. -/
private def sumBitsAux (L : List Bool) : ℕ → List Bool
  | 0 => []
  | p + 1 =>
    let acc := sumBitsAux L p
    if L.getD (2 * p) false && L.getD (2 * p + 1) false then
      addBitAt acc (bitIdxRun L p)
    else acc

private lemma sumBitsAux_encode_cons (d : ℕ) (ds : List ℕ) :
    ∀ k ≤ (encodeBinaryNat d).length,
      sumBitsAux (encodeBinaryNatList (d :: ds)) k =
        encodeBinaryNat (∑ i ∈ Finset.range k,
          (if (encodeBinaryNat d).getD i false then 2 ^ i else 0)) := by
  intro k hk
  induction k with
  | zero => simp [sumBitsAux, encodeBinaryNat_zero]
  | succ k ih =>
    simp only [sumBitsAux, Finset.sum_range_succ]
    rw [ih (by omega), ((getD_enc_cons d ds k).1 (by omega)).1,
      ((getD_enc_cons d ds k).1 (by omega)).2, (bitIdxRun_enc_cons d ds k).1 (by omega)]
    cases hbit : (encodeBinaryNat d).getD k false
    · simp
    · simp only [Bool.true_and, ↓reduceIte, addBitAt_encodeBinaryNat]

private lemma sumBitsAux_encode_step (d : ℕ) (ds : List ℕ) (q : ℕ) :
    sumBitsAux (encodeBinaryNatList (d :: ds)) ((encodeBinaryNat d).length + 1 + q) =
      encodeBinaryNat (d + bitsVal (sumBitsAux (encodeBinaryNatList ds) q)) := by
  induction q with
  | zero =>
    have hsep := (getD_enc_cons d ds 0).2.1
    rw [Nat.add_zero]
    simp only [sumBitsAux, hsep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [sumBitsAux_encode_cons d ds (encodeBinaryNat d).length le_rfl, sum_bits_pow_eq d]
    simp [bitsVal]
  | succ q ih =>
    rw [show (encodeBinaryNat d).length + 1 + (q + 1) =
      ((encodeBinaryNat d).length + 1 + q) + 1 by omega]
    simp only [sumBitsAux]
    rw [ih, (getD_enc_cons d ds q).2.2.2.1, (getD_enc_cons d ds q).2.2.2.2,
      (bitIdxRun_enc_cons d ds q).2]
    cases h1 : (encodeBinaryNatList ds).getD (2 * q) false <;>
      cases h2 : (encodeBinaryNatList ds).getD (2 * q + 1) false <;>
      simp [addBitAt_encodeBinaryNat, bitsVal_addBitAt, Nat.add_assoc]

/-- Computes `encodeBinaryNat ds.sum` directly from `L = encodeBinaryNatList ds`. -/
private def sumBitsFromEnc (L : List Bool) : List Bool :=
  sumBitsAux L (L.length / 2)

private lemma sumBitsFromEnc_encode (ds : List ℕ) :
    sumBitsFromEnc (encodeBinaryNatList ds) = encodeBinaryNat ds.sum := by
  induction ds with
  | nil => simp [sumBitsFromEnc, encodeBinaryNatList_nil, sumBitsAux, encodeBinaryNat_zero]
  | cons d ds ih =>
    dsimp only [sumBitsFromEnc]
    rw [(enc_len_props ds).2 d, sumBitsAux_encode_step, List.sum_cons]
    have hih : bitsVal (sumBitsAux (encodeBinaryNatList ds) ((encodeBinaryNatList ds).length / 2)) =
        ds.sum := by
      change bitsVal (sumBitsFromEnc (encodeBinaryNatList ds)) = ds.sum
      rw [ih, bitsVal_encodeBinaryNat]
    rw [hih]

private lemma length_sumBitsAux_le (L : List Bool) (k : ℕ) :
    (sumBitsAux L k).length ≤ 2 * k + 1 := by
  induction k with
  | zero => simp [sumBitsAux]
  | succ k ih =>
    simp only [sumBitsAux]
    split_ifs
    · have h1 := length_addBitAt_le (sumBitsAux L k) (bitIdxRun L k)
      have h2 := bitIdxRun_le L k; omega
    · omega

private lemma computableInPolyTime_bitIdxRun :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun q ↦ bitIdxRun q.1 q.2) := by
  let encL : List Bool → List Bool := id
  let enc := encodeProdList encL unaryUnit
  let encFull := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let qL : ComputableInPolyTime encFull encL (fun q ↦ q.1.1.1) :=
    ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
      (computableInPolyTime_fst _ _)
  let qp : ComputableInPolyTime encFull unaryUnit (fun q ↦ q.1.2) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
  let stepFn : ((List Bool × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ if q.1.1.1.getD (2 * q.1.2) false then true :: q.2 else []
  let hstep : ComputableInPolyTime encFull encL stepFn :=
    ComputableInPolyTime.ite
      ((qL.prodMk (((computableInPolyTime_const encFull unaryUnit 2).prodMk qp).comp
        computableInPolyTime_mul_unary)).comp computableInPolyTime_list_getD)
      (((computableInPolyTime_const encFull encodeBool true).prodMk
        (computableInPolyTime_snd _ _)).comp computableInPolyTime_list_cons)
      (computableInPolyTime_const encFull encL [])
  have hinv : ∀ (q : List Bool × ℕ) (k : ℕ),
      iterUnary stepFn (fun _ ↦ []) q k = List.replicate (bitIdxRun q.1 k) true := fun q k ↦ by
    induction k with
    | zero => rw [iterUnary_zero]; rfl
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [stepFn, bitIdxRun]
      cases q.1.getD (2 * k) false <;> simp [List.replicate_succ]
  have hiter := (computableInPolyTime_snd encL unaryUnit).iterate_unary
    (computableInPolyTime_const enc encL []) hstep Polynomial.X fun q j hj ↦ by
      rw [hinv q j]
      simp only [length_encodeProdList, length_unaryUnit, List.length_replicate, Polynomial.eval_X]
      have h1 := bitIdxRun_le q.1 j
      have hj' : j ≤ q.2 := hj
      omega
  exact (hiter.comp (computableInPolyTime_length encL)).of_eq fun q ↦ by
    dsimp only [Function.comp_apply, encL, id_eq]
    rw [hinv q q.2, List.length_replicate]

private lemma computableInPolyTime_sumBitsFromEnc :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      sumBitsFromEnc := by
  let encL : List Bool → List Bool := id
  let encStep := encodeProdList encL unaryUnit
  let encFull := encodeProdList encStep (id : List Bool → List Bool)
  let qL : ComputableInPolyTime encFull encL (fun q ↦ q.1.1) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)
  let qp : ComputableInPolyTime encFull unaryUnit (fun q ↦ q.1.2) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
  let qst : ComputableInPolyTime encFull encL (fun q ↦ q.2) := computableInPolyTime_snd _ _
  let qData : ComputableInPolyTime encFull encodeBool (fun q ↦ q.1.1.getD (2 * q.1.2) false) :=
    (qL.prodMk (((computableInPolyTime_const encFull unaryUnit 2).prodMk qp).comp
      computableInPolyTime_mul_unary)).comp computableInPolyTime_list_getD
  let qOne : ComputableInPolyTime encFull encodeBool
      (fun q ↦ q.1.1.getD (2 * q.1.2 + 1) false) :=
    (qL.prodMk ((((computableInPolyTime_const encFull unaryUnit 2).prodMk qp).comp
      computableInPolyTime_mul_unary).comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_list_getD
  let qidx : ComputableInPolyTime encFull unaryUnit (fun q ↦ bitIdxRun q.1.1 q.1.2) :=
    (computableInPolyTime_fst _ _).comp computableInPolyTime_bitIdxRun
  let stepFn : (List Bool × ℕ) × List Bool → List Bool := fun q ↦
    if q.1.1.getD (2 * q.1.2) false && q.1.1.getD (2 * q.1.2 + 1) false then
      addBitAt q.2 (bitIdxRun q.1.1 q.1.2)
    else q.2
  let hstep : ComputableInPolyTime encFull encL stepFn :=
    ComputableInPolyTime.ite (qData.and qOne)
      ((qst.prodMk qidx).comp computableInPolyTime_addBitAt) qst
  have hinv : ∀ (L : List Bool) (k : ℕ),
      iterUnary stepFn (fun _ ↦ []) L k = sumBitsAux L k := fun L k ↦ by
    induction k with
    | zero => rw [iterUnary_zero]; rfl
    | succ k ih => rw [iterUnary_succ, ih]; rfl
  let hbound : ComputableInPolyTime encL unaryUnit (fun L : List Bool ↦ L.length / 2) :=
    ((computableInPolyTime_length encL).prodMk
      (computableInPolyTime_const encL unaryUnit 2)).comp computableInPolyTime_div_unary
  exact (hbound.iterate_unary (computableInPolyTime_const encL encL []) hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun L j hj ↦ by
      rw [hinv L j]
      simp only [encL, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      have h2 := length_sumBitsAux_le L j
      have hjL : j ≤ L.length := hj.trans (Nat.div_le_self L.length 2)
      omega).of_eq fun L ↦ hinv L (L.length / 2)

/-! ### Polynomial-Time Computability of Both Reductions -/

private lemma computableInPolyTime_encodeBoolListFrame :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      encodeBoolListFrame := by
  let encL : List Bool → List Bool := id
  let encPair := encodeProdList encL unaryUnit
  let hb : ComputableInPolyTime encPair encodeBool (fun q : List Bool × ℕ ↦ q.1.getD q.2 false) :=
    computableInPolyTime_list_getD
  let hchunk : ComputableInPolyTime encPair (id : List Bool → List Bool)
      (fun q : List Bool × ℕ ↦ [true, q.1.getD q.2 false]) :=
    ((computableInPolyTime_const encPair encodeBool true).prodMk
      ((hb.prodMk (computableInPolyTime_const encPair (id : List Bool → List Bool) [])).comp
        computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  have hbuild := (computableInPolyTime_length encL).build_flatMap_bool hchunk
  have hres := (hbuild.prodMk (computableInPolyTime_const encL (id : List Bool → List Bool)
    [false, false])).comp computableInPolyTime_list_append
  exact hres.of_eq fun L ↦ by
    dsimp only [Function.comp_apply, encodeBoolListFrame]
    congr 1
    have hmap : L = (List.range L.length).map fun i ↦ L.getD i false :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
    conv_rhs => rw [hmap, List.flatMap_map]
    rfl

private def natToBinaryBits (n : ℕ) : List Bool :=
  iterUnary (fun q ↦ addBitAt q.2 0) (fun _ ↦ []) () n

private lemma iterUnary_addBitZero {α : Type} (x : α) (j : ℕ) :
    iterUnary (fun q : (α × ℕ) × List Bool ↦ addBitAt q.2 0) (fun _ ↦ []) x j =
      encodeBinaryNat j := by
  induction j with
  | zero => rw [iterUnary_zero, encodeBinaryNat_zero]
  | succ j ih => rw [iterUnary_succ, ih, addBitAt_encodeBinaryNat]; rfl

private lemma natToBinaryBits_eq (n : ℕ) : natToBinaryBits n = encodeBinaryNat n :=
  iterUnary_addBitZero () n

private lemma computableInPolyTime_natToBinaryBits :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) natToBinaryBits := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  let hstep : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ addBitAt q.2 0) :=
    ((computableInPolyTime_snd _ _).prodMk (computableInPolyTime_const enc unaryUnit 0)).comp
      computableInPolyTime_addBitAt
  have hlen_enc : ∀ j, (encodeBinaryNat j).length ≤ j + 1 := fun j ↦ by
    induction j with
    | zero => simp [encodeBinaryNat_zero]
    | succ j _ =>
      have hs : encodeBinaryNat (j + 1) = addBitAt (encodeBinaryNat j) 0 := by
        rw [addBitAt_encodeBinaryNat]; rfl
      rw [hs]; have h1 := length_addBitAt_le (encodeBinaryNat j) 0; omega
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const unaryUnit (id : List Bool → List Bool) [])
    hstep (Polynomial.X + Polynomial.C 1) fun n j hj ↦ by
      simp only [length_unaryUnit, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [iterUnary_addBitZero n j]
      have h1 := hlen_enc j
      have hn : j ≤ n := hj
      omega
  exact hiter.of_eq fun n ↦ (iterUnary_addBitZero n n).trans (iterUnary_addBitZero () n).symm

private theorem polyApp {α : Type} {ea : α → List Bool} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private theorem polyConstBits {α : Type} (ea : α → List Bool) (bs : List Bool) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun _ ↦ bs) :=
  computableInPolyTime_const ea (id : List Bool → List Bool) bs

/-- **Polynomial-Time Computability of the 3-Port Reduction**: `partitionToTemplatePaper`
is computable in deterministic polynomial time from `encodeBinaryNatList` to
`encodeDiscreteMPP`. -/
theorem computableInPolyTime_partitionToTemplatePaper :
    ComputableInPolyTime encodeBinaryNatList encodeDiscreteMPP partitionToTemplatePaper := by
  let encL : List Bool → List Bool := id
  let hcount : ComputableInPolyTime encL unaryUnit countPairsFalse :=
    (((computableInPolyTime_length encL).prodMk
      (computableInPolyTime_const encL unaryUnit 2)).comp computableInPolyTime_div_unary).count_lt
      (((computableInPolyTime_fst _ _).prodMk
        (((computableInPolyTime_const _ unaryUnit 2).prodMk (computableInPolyTime_snd _ _)).comp
          computableInPolyTime_mul_unary)).comp computableInPolyTime_list_getD).not
  let hpos : ComputableInPolyTime encL encodeBool checkAllPosPairs :=
    (((computableInPolyTime_length encL).prodMk
      (computableInPolyTime_const encL unaryUnit 2)).comp computableInPolyTime_div_unary).forall_lt
      ((((computableInPolyTime_fst _ _).prodMk
        (((computableInPolyTime_const _ unaryUnit 2).prodMk (computableInPolyTime_snd _ _)).comp
          computableInPolyTime_mul_unary)).comp computableInPolyTime_list_getD).or
        ((((computableInPolyTime_const _ unaryUnit 0).prodMk (computableInPolyTime_snd _ _)).comp
          computableInPolyTime_lt_unary).and
          (((computableInPolyTime_fst _ _).prodMk
            (((computableInPolyTime_const _ unaryUnit 2).prodMk
              (((computableInPolyTime_snd _ _).prodMk
                (computableInPolyTime_const _ unaryUnit 1)).comp
                computableInPolyTime_sub_unary)).comp computableInPolyTime_mul_unary)).comp
            computableInPolyTime_list_getD)))
  let hsumBits := computableInPolyTime_sumBitsFromEnc
  let heven : ComputableInPolyTime encL encodeBool
      (fun L ↦ !((sumBitsFromEnc L).headD false)) :=
    (hsumBits.comp computableInPolyTime_list_headD).not
  let hcond : ComputableInPolyTime encL encodeBool
      (fun L ↦ decide (2 ≤ countPairsFalse L) && checkAllPosPairs L &&
        !((sumBitsFromEnc L).headD false)) :=
    ((((computableInPolyTime_const encL unaryUnit 2).prodMk hcount).comp
      computableInPolyTime_le_unary).and hpos).and heven
  let hnBits : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ natToBinaryBits (countPairsFalse L)) :=
    hcount.comp computableInPolyTime_natToBinaryBits
  let hnPlus1Bits : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ addBitAt (natToBinaryBits (countPairsFalse L)) 0) :=
    (hnBits.prodMk (computableInPolyTime_const encL unaryUnit 0)).comp
      computableInPolyTime_addBitAt
  let hhalfBits : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ (sumBitsFromEnc L).tail) :=
    hsumBits.comp computableInPolyTime_list_tail
  let hrepZero : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ List.replicate (2 * countPairsFalse L) false) :=
    ((((computableInPolyTime_const encL unaryUnit 2).prodMk hcount).comp
      computableInPolyTime_mul_unary).prodMk
      (computableInPolyTime_const encL encodeBool false)).comp
      computableInPolyTime_list_replicate
  let p1 : List Bool :=
    encodeBoolListFrame (encodeBinaryNat 3) ++
    encodeBoolListFrame (encodeBinaryNat 1)
  let h_hc : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame
        (encodeBoolListFrame (addBitAt (natToBinaryBits (countPairsFalse L)) 0))) :=
    (hnPlus1Bits.comp computableInPolyTime_encodeBoolListFrame).comp
      computableInPolyTime_encodeBoolListFrame
  let h_halfFrame : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (sumBitsFromEnc L).tail) :=
    hhalfBits.comp computableInPolyTime_encodeBoolListFrame
  let h_regRow1 : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (sumBitsFromEnc L).tail ++
        encodeBoolListFrame (sumBitsFromEnc L).tail)) :=
    (polyApp (polyApp (polyConstBits encL (encodeBoolListFrame (encodeBinaryNat 0) ++
      encodeBoolListFrame (encodeBinaryNat 0))) h_halfFrame) h_halfFrame).comp
      computableInPolyTime_encodeBoolListFrame
  let h_regDemand20 : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeNatListList [[0, 0, 0, 0]] ++
        encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (sumBitsFromEnc L).tail ++
          encodeBoolListFrame (sumBitsFromEnc L).tail) ++
        encodeNatListList [[0, 0, 0, 0], [0, 0, 0, 0]])) :=
    (polyApp (polyApp (polyConstBits encL (encodeNatListList [[0, 0, 0, 0]]))
      h_regRow1)
      (polyConstBits encL (encodeNatListList [[0, 0, 0, 0], [0, 0, 0, 0]]))).comp
      computableInPolyTime_encodeBoolListFrame
  let p3 : List Bool :=
    encodeBoolListFrame (encodeNatListList []) ++ encodeBoolListFrame (encodeNatListList []) ++
    encodeBoolListFrame (encodeNatListList []) ++ encodeBoolListFrame (encodeNatListList []) ++
    encodeBoolListFrame (encodeBinaryNatList [0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0]) ++
    encodeBoolListFrame (encodeNatListList [[0]]) ++
    encodeBoolListFrame (encodeNatListList [[0], [0], [0], [0]])
  let h_vol : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame L)) :=
    ((computableInPolyTime_id encL).comp computableInPolyTime_encodeBoolListFrame).comp
      computableInPolyTime_encodeBoolListFrame
  let h_zeroCap : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame
        (encodeBoolListFrame (List.replicate (2 * countPairsFalse L) false))) :=
    (hrepZero.comp computableInPolyTime_encodeBoolListFrame).comp
      computableInPolyTime_encodeBoolListFrame
  let h_sumFrame : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (sumBitsFromEnc L)) :=
    hsumBits.comp computableInPolyTime_encodeBoolListFrame
  let p4 : List Bool :=
    encodeBoolListFrame (encodeBinaryNatList [0, 0, 0, 0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0, 0, 0, 0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0, 0, 0, 0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0, 0, 0, 0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0])
  let gValid : List Bool → List Bool := fun L ↦
    p1 ++
    encodeBoolListFrame (encodeBoolListFrame (addBitAt (natToBinaryBits (countPairsFalse L)) 0)) ++
    encodeBoolListFrame (encodeNatListList [[0, 0, 0, 0]] ++
      encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (sumBitsFromEnc L).tail ++
        encodeBoolListFrame (sumBitsFromEnc L).tail) ++
      encodeNatListList [[0, 0, 0, 0], [0, 0, 0, 0]]) ++
    p3 ++ encodeBoolListFrame (encodeBoolListFrame L) ++
    encodeBoolListFrame (encodeBoolListFrame (List.replicate (2 * countPairsFalse L) false)) ++
    encodeBoolListFrame (encodeBoolListFrame (List.replicate (2 * countPairsFalse L) false)) ++
    encodeBoolListFrame (encodeBoolListFrame (sumBitsFromEnc L) ++
      encodeBoolListFrame (sumBitsFromEnc L) ++
      encodeBoolListFrame (sumBitsFromEnc L) ++ encodeBoolListFrame (sumBitsFromEnc L)) ++
    p4 ++ encodeBoolListFrame (sumBitsFromEnc L)
  let h_crane : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame (sumBitsFromEnc L) ++
        encodeBoolListFrame (sumBitsFromEnc L) ++
        encodeBoolListFrame (sumBitsFromEnc L) ++
        encodeBoolListFrame (sumBitsFromEnc L))) :=
    (polyApp (polyApp (polyApp h_sumFrame h_sumFrame) h_sumFrame) h_sumFrame).comp
      computableInPolyTime_encodeBoolListFrame
  have hgValid : ComputableInPolyTime encL (id : List Bool → List Bool) gValid :=
    polyApp (polyApp (polyApp (polyApp (polyApp (polyApp (polyApp (polyApp
      (polyApp (polyConstBits encL p1) h_hc) h_regDemand20)
      (polyConstBits encL p3)) h_vol) h_zeroCap) h_zeroCap) h_crane)
      (polyConstBits encL p4)) h_sumFrame
  let g : List Bool → List Bool := fun L ↦
    if decide (2 ≤ countPairsFalse L) && checkAllPosPairs L &&
        !((sumBitsFromEnc L).headD false) then
      gValid L
    else
      encodeDiscreteMPP infeasibleDiscreteMPP
  have hg : ComputableInPolyTime encL (id : List Bool → List Bool) g :=
    ComputableInPolyTime.ite hcond hgValid
      (polyConstBits encL (encodeDiscreteMPP infeasibleDiscreteMPP))
  refine hg.reencode fun ds ↦ ?_
  dsimp only [g]
  rw [partitionToTemplatePaper_def, countPairsFalse_encode, checkAllPosPairs_encode,
    sumBitsFromEnc_encode, encodeBinaryNat_headD_eq_odd]
  have hmod_eq : (!decide (ds.sum % 2 = 1)) = decide (ds.sum % 2 = 0) := by
    by_cases h : ds.sum % 2 = 0 <;> simp [h]; omega
  rw [hmod_eq]
  by_cases hc :
      (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) && decide (ds.sum % 2 = 0)) = true
  · simp only [hc, ↓reduceIte]
    dsimp only [gValid, p1, p3, p4]
    rw [countPairsFalse_encode, natToBinaryBits_eq, addBitAt_encodeBinaryNat,
      sumBitsFromEnc_encode, ← encodeBinaryNat_div_two, ← encodeBinaryNatList_replicate_zero,
      paperValidDiscreteMPP_def]
    simp only [encodeDiscreteMPP, encodeNatListList, encodeBoolListList,
      encodeBinaryNatList_nil', encodeBinaryNatList_cons', encodeBinaryNat_zero,
      List.map_cons, List.map_nil, List.append_nil, Nat.pow_zero, List.append_assoc]
  · simp [hc]

/-- **Polynomial-Time Computability of the 4-Port Strict Reduction**:
`partitionToTemplateStrict` is computable in deterministic polynomial time from
`encodeBinaryNatList` to `encodeDiscreteMPP`. -/
theorem computableInPolyTime_partitionToTemplateStrict :
    ComputableInPolyTime encodeBinaryNatList encodeDiscreteMPP partitionToTemplateStrict := by
  let encL : List Bool → List Bool := id
  let hcount : ComputableInPolyTime encL unaryUnit countPairsFalse :=
    (((computableInPolyTime_length encL).prodMk
      (computableInPolyTime_const encL unaryUnit 2)).comp computableInPolyTime_div_unary).count_lt
      (((computableInPolyTime_fst _ _).prodMk
        (((computableInPolyTime_const _ unaryUnit 2).prodMk (computableInPolyTime_snd _ _)).comp
          computableInPolyTime_mul_unary)).comp computableInPolyTime_list_getD).not
  let hpos : ComputableInPolyTime encL encodeBool checkAllPosPairs :=
    (((computableInPolyTime_length encL).prodMk
      (computableInPolyTime_const encL unaryUnit 2)).comp computableInPolyTime_div_unary).forall_lt
      ((((computableInPolyTime_fst _ _).prodMk
        (((computableInPolyTime_const _ unaryUnit 2).prodMk (computableInPolyTime_snd _ _)).comp
          computableInPolyTime_mul_unary)).comp computableInPolyTime_list_getD).or
        ((((computableInPolyTime_const _ unaryUnit 0).prodMk (computableInPolyTime_snd _ _)).comp
          computableInPolyTime_lt_unary).and
          (((computableInPolyTime_fst _ _).prodMk
            (((computableInPolyTime_const _ unaryUnit 2).prodMk
              (((computableInPolyTime_snd _ _).prodMk
                (computableInPolyTime_const _ unaryUnit 1)).comp
                computableInPolyTime_sub_unary)).comp computableInPolyTime_mul_unary)).comp
            computableInPolyTime_list_getD)))
  let hsumBits := computableInPolyTime_sumBitsFromEnc
  let heven : ComputableInPolyTime encL encodeBool
      (fun L ↦ !((sumBitsFromEnc L).headD false)) :=
    (hsumBits.comp computableInPolyTime_list_headD).not
  let hcond : ComputableInPolyTime encL encodeBool
      (fun L ↦ decide (2 ≤ countPairsFalse L) && checkAllPosPairs L &&
        !((sumBitsFromEnc L).headD false)) :=
    ((((computableInPolyTime_const encL unaryUnit 2).prodMk hcount).comp
      computableInPolyTime_le_unary).and hpos).and heven
  let hnBits : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ natToBinaryBits (countPairsFalse L)) :=
    hcount.comp computableInPolyTime_natToBinaryBits
  let hnPlus1Bits : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ addBitAt (natToBinaryBits (countPairsFalse L)) 0) :=
    (hnBits.prodMk (computableInPolyTime_const encL unaryUnit 0)).comp
      computableInPolyTime_addBitAt
  let hsumPlus1Bits : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ addBitAt (sumBitsFromEnc L) 0) :=
    (hsumBits.prodMk (computableInPolyTime_const encL unaryUnit 0)).comp
      computableInPolyTime_addBitAt
  let hhalfBits : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ (sumBitsFromEnc L).tail) :=
    hsumBits.comp computableInPolyTime_list_tail
  let p1 : List Bool :=
    encodeBoolListFrame (encodeBinaryNat 4) ++
    encodeBoolListFrame (encodeBinaryNat 2)
  let h_hc : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame
        (encodeBoolListFrame (addBitAt (natToBinaryBits (countPairsFalse L)) 0) ++
         encodeBoolListFrame (encodeBinaryNat 2))) :=
    (polyApp (hnPlus1Bits.comp computableInPolyTime_encodeBoolListFrame)
      (computableInPolyTime_const encL (id : List Bool → List Bool) _)).comp
      computableInPolyTime_encodeBoolListFrame
  let p2 : List Bool :=
    encodeBoolListFrame (encodeNatListList
      [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]) ++
    encodeBoolListFrame (encodeNatListList [])
  let h_halfFrame : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (sumBitsFromEnc L).tail) :=
    hhalfBits.comp computableInPolyTime_encodeBoolListFrame
  let h_reeferRow1 : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (sumBitsFromEnc L).tail ++
        encodeBoolListFrame (sumBitsFromEnc L).tail ++
        encodeBoolListFrame (encodeBinaryNat 0))) :=
    (polyApp (polyApp (polyApp (polyConstBits encL
        (encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0)))
      h_halfFrame) h_halfFrame)
      (computableInPolyTime_const encL (id : List Bool → List Bool)
        (encodeBoolListFrame (encodeBinaryNat 0)))).comp
      computableInPolyTime_encodeBoolListFrame
  let h_reeferDemand20 : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeNatListList [[0, 0, 0, 0, 0]] ++
        encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (sumBitsFromEnc L).tail ++
          encodeBoolListFrame (sumBitsFromEnc L).tail ++
          encodeBoolListFrame (encodeBinaryNat 0)) ++
        encodeNatListList [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]])) :=
    (polyApp (polyApp (polyConstBits encL (encodeNatListList [[0, 0, 0, 0, 0]]))
      h_reeferRow1)
      (polyConstBits encL (encodeNatListList
        [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]))).comp
      computableInPolyTime_encodeBoolListFrame
  let h_sumPlus1Frame : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)) :=
    hsumPlus1Bits.comp computableInPolyTime_encodeBoolListFrame
  let p3a : List Bool := encodeBoolListFrame (encodeNatListList [])
  let h_awRow0 : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0))) :=
    (polyApp (polyApp (polyApp (polyApp
      (polyConstBits encL (encodeBoolListFrame (encodeBinaryNat 0)))
      h_sumPlus1Frame) h_sumPlus1Frame) h_sumPlus1Frame) h_sumPlus1Frame).comp
      computableInPolyTime_encodeBoolListFrame
  let h_awRow1 : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (encodeBinaryNat 1) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0))) :=
    (polyApp (polyConstBits encL (encodeBoolListFrame (encodeBinaryNat 0) ++
      encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0) ++
      encodeBoolListFrame (encodeBinaryNat 1))) h_sumPlus1Frame).comp
      computableInPolyTime_encodeBoolListFrame
  let h_awRow2 : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0))) :=
    (polyApp (polyApp (polyConstBits encL (encodeBoolListFrame (encodeBinaryNat 0) ++
      encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0)))
      h_sumPlus1Frame) h_sumPlus1Frame).comp computableInPolyTime_encodeBoolListFrame
  let h_awRow3 : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0))) :=
    (polyApp (polyConstBits encL (encodeBoolListFrame (encodeBinaryNat 0) ++
      encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0) ++
      encodeBoolListFrame (encodeBinaryNat 0))) h_sumPlus1Frame).comp
      computableInPolyTime_encodeBoolListFrame
  let h_avgWeight : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame
        (encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
            encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
            encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
            encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
            encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)) ++
          encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
            encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0) ++
            encodeBoolListFrame (encodeBinaryNat 1) ++
            encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)) ++
          encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
            encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0) ++
            encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
            encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)) ++
          encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
            encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0) ++
            encodeBoolListFrame (encodeBinaryNat 0) ++
            encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)) ++
          encodeBoolListFrame (encodeBinaryNatList [0, 0, 0, 0, 0]))) :=
    (polyApp (polyApp (polyApp (polyApp h_awRow0 h_awRow1) h_awRow2) h_awRow3)
      (computableInPolyTime_const encL (id : List Bool → List Bool) _)).comp
      computableInPolyTime_encodeBoolListFrame
  let p3b : List Bool :=
    encodeBoolListFrame (encodeBinaryNatList [1, 0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0, 1]) ++
    encodeBoolListFrame (encodeNatListList [[0, 0], [0, 0]]) ++
    encodeBoolListFrame (encodeNatListList [[0, 0], [0, 0], [0, 0], [0, 0], [0, 0]])
  let h_capVol : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame L ++
        encodeBoolListFrame (encodeBinaryNatList [1]))) :=
    (polyApp ((computableInPolyTime_id encL).comp computableInPolyTime_encodeBoolListFrame)
      (computableInPolyTime_const encL (id : List Bool → List Bool) _)).comp
      computableInPolyTime_encodeBoolListFrame
  let h_capReefer : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame L ++
        encodeBoolListFrame (encodeBinaryNatList [0]))) :=
    (polyApp ((computableInPolyTime_id encL).comp computableInPolyTime_encodeBoolListFrame)
      (computableInPolyTime_const encL (id : List Bool → List Bool) _)).comp
      computableInPolyTime_encodeBoolListFrame
  let h_capWeight : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame L ++
        encodeBoolListFrame (encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)))) :=
    (polyApp ((computableInPolyTime_id encL).comp computableInPolyTime_encodeBoolListFrame)
      (h_sumPlus1Frame.comp computableInPolyTime_encodeBoolListFrame)).comp
      computableInPolyTime_encodeBoolListFrame
  let h_crane : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
        encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0))) :=
    (polyApp (polyApp (polyApp (polyApp h_sumPlus1Frame h_sumPlus1Frame) h_sumPlus1Frame)
      h_sumPlus1Frame) h_sumPlus1Frame).comp computableInPolyTime_encodeBoolListFrame
  let h_lcgUpperPos : ComputableInPolyTime encL (id : List Bool → List Bool)
      (fun L ↦ encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (sumBitsFromEnc L).tail ++
        encodeBoolListFrame (sumBitsFromEnc L).tail ++
        encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (encodeBinaryNat 0))) :=
    (polyApp (polyApp (polyApp (polyApp
      (polyConstBits encL (encodeBoolListFrame (encodeBinaryNat 0)))
      h_halfFrame) h_halfFrame)
      (polyConstBits encL (encodeBoolListFrame (encodeBinaryNat 0))))
      (polyConstBits encL (encodeBoolListFrame (encodeBinaryNat 0)))).comp
      computableInPolyTime_encodeBoolListFrame
  let p4a : List Bool := encodeBoolListFrame (encodeBinaryNatList [0, 0, 0, 0, 0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0, 0, 0, 0, 0])
  let p4b : List Bool := encodeBoolListFrame (encodeBinaryNatList [0, 0, 0, 0, 0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0, 0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0, 0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0, 0]) ++
    encodeBoolListFrame (encodeBinaryNatList [0, 0])
  let gValid : List Bool → List Bool := fun L ↦
    p1 ++ encodeBoolListFrame
      (encodeBoolListFrame (addBitAt (natToBinaryBits (countPairsFalse L)) 0) ++
       encodeBoolListFrame (encodeBinaryNat 2)) ++
    p2 ++ encodeBoolListFrame (encodeNatListList [[0, 0, 0, 0, 0]] ++
      encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
        encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (sumBitsFromEnc L).tail ++
        encodeBoolListFrame (sumBitsFromEnc L).tail ++ encodeBoolListFrame (encodeBinaryNat 0)) ++
      encodeNatListList [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]) ++
    p3a ++ encodeBoolListFrame
      (encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
          encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
          encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
          encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)) ++
        encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (encodeBinaryNat 1) ++
          encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)) ++
        encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
          encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)) ++
        encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (encodeBinaryNat 0) ++ encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (encodeBinaryNat 0) ++
          encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)) ++
        encodeBoolListFrame (encodeBinaryNatList [0, 0, 0, 0, 0])) ++
    p3b ++
    encodeBoolListFrame (encodeBoolListFrame L ++ encodeBoolListFrame (encodeBinaryNatList [1])) ++
    encodeBoolListFrame (encodeBoolListFrame L ++ encodeBoolListFrame (encodeBinaryNatList [0])) ++
    encodeBoolListFrame (encodeBoolListFrame L ++
      encodeBoolListFrame (encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0))) ++
    encodeBoolListFrame (encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
      encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
      encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
      encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0) ++
      encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)) ++
    p4a ++
    encodeBoolListFrame (encodeBoolListFrame (encodeBinaryNat 0) ++
      encodeBoolListFrame (sumBitsFromEnc L).tail ++
      encodeBoolListFrame (sumBitsFromEnc L).tail ++
      encodeBoolListFrame (encodeBinaryNat 0) ++
      encodeBoolListFrame (encodeBinaryNat 0)) ++
    p4b ++
    encodeBoolListFrame (addBitAt (sumBitsFromEnc L) 0)
  have hgValid : ComputableInPolyTime encL (id : List Bool → List Bool) gValid :=
    polyApp (polyApp (polyApp (polyApp (polyApp (polyApp (polyApp (polyApp
      (polyApp (polyApp (polyApp (polyApp (polyApp (polyApp
        (polyConstBits encL p1) h_hc) (polyConstBits encL p2)) h_reeferDemand20)
        (polyConstBits encL p3a)) h_avgWeight) (polyConstBits encL p3b)) h_capVol)
      h_capReefer) h_capWeight) h_crane) (polyConstBits encL p4a)) h_lcgUpperPos)
      (polyConstBits encL p4b)) h_sumPlus1Frame
  let g : List Bool → List Bool := fun L ↦
    if decide (2 ≤ countPairsFalse L) && checkAllPosPairs L &&
        !((sumBitsFromEnc L).headD false) then
      gValid L
    else
      encodeDiscreteMPP infeasibleDiscreteMPP
  have hg : ComputableInPolyTime encL (id : List Bool → List Bool) g :=
    ComputableInPolyTime.ite hcond hgValid
      (polyConstBits encL (encodeDiscreteMPP infeasibleDiscreteMPP))
  refine hg.reencode fun ds ↦ ?_
  dsimp only [g]
  rw [partitionToTemplateStrict_def]
  rw [countPairsFalse_encode, checkAllPosPairs_encode, sumBitsFromEnc_encode,
    encodeBinaryNat_headD_eq_odd]
  have hmod_eq : (!decide (ds.sum % 2 = 1)) = decide (ds.sum % 2 = 0) := by
    by_cases h : ds.sum % 2 = 0 <;> simp [h]; omega
  rw [hmod_eq]
  by_cases hc :
      (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) && decide (ds.sum % 2 = 0)) = true
  · simp only [hc, ↓reduceIte]
    dsimp only [gValid, p1, p2, p3a, p3b, p4a, p4b]
    rw [countPairsFalse_encode, natToBinaryBits_eq, addBitAt_encodeBinaryNat,
      sumBitsFromEnc_encode, addBitAt_encodeBinaryNat, ← encodeBinaryNat_div_two,
      strictValidDiscreteMPP_def]
    simp only [encodeDiscreteMPP, encodeNatListList, encodeBoolListList,
      encodeBinaryNatList_nil', encodeBinaryNatList_cons', encodeBinaryNat_zero,
      List.map_cons, List.map_nil, List.append_nil, Nat.pow_zero, List.append_assoc]
  · simp [hc]

/-! ### Polynomial-Time Many-One Reductions and Unconditional NP-Hardness -/

/-- **Karp Reduction (`posPartitionLanguage ≤_m^p irredundantTemplateFeasibleLanguage`)** via
`partitionToTemplateStrict`. -/
theorem polyTimeManyOneReducible_posPartition_irredundantTemplate :
    PolyTimeManyOneReducible encodeBinaryNatList encodeDiscreteMPP
      posPartitionLanguage irredundantTemplateFeasibleLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToTemplateStrict, computableInPolyTime_partitionToTemplateStrict,
      mem_posPartitionLanguage_iff_mem_irredundantTemplateFeasibleLanguage⟩
/-- **Karp Reduction (`posPartitionLanguage ≤_m^p templateFeasibleLanguage`)** via
`partitionToTemplateStrict`. -/
theorem polyTimeManyOneReducible_posPartition_template :
    PolyTimeManyOneReducible encodeBinaryNatList encodeDiscreteMPP
      posPartitionLanguage templateFeasibleLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨partitionToTemplateStrict, computableInPolyTime_partitionToTemplateStrict,
      mem_posPartitionLanguage_iff_mem_templateFeasibleLanguage⟩

/-- **NP-Hardness of Template Planning with Zero-Demand Variable Fixing**:
`irredundantTemplateFeasibleLanguage` is $\mathrm{NP}$-hard under `encodeDiscreteMPP`,
proved from `Computability.polyTimeManyOneReducible_threeSAT_posPartition` and
`Computability.IsNPHard.of_threeSAT_reducible`. -/
theorem isNPHard_irredundantTemplateFeasibleLanguage :
    IsNPHard encodeDiscreteMPP irredundantTemplateFeasibleLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_irredundantTemplate)

/-- **NP-Hardness of Unmodified Template Planning**: `templateFeasibleLanguage` is
$\mathrm{NP}$-hard under `encodeDiscreteMPP`, proved from
`Computability.polyTimeManyOneReducible_threeSAT_posPartition` and
`Computability.IsNPHard.of_threeSAT_reducible`. -/
theorem isNPHard_templateFeasibleLanguage :
    IsNPHard encodeDiscreteMPP templateFeasibleLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_template)
end Papers.arxiv_2408_08224
