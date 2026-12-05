module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.CosetCSP
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Sequence Encoding and Isomorphism OR-Construction `OR^ISO` (Section 6.2, Lemma 6.6)

This module formalizes the sequence encoding `seqEncode`, the isomorphism OR-construction
`isoORStruct` (`OR^ISO`), exact color class size preservation `isoORStruct_colorClassSize_eq`,
and **Lemma 6.6 (`lem_or_construction_basics`)**.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset

/-! ### Sequence Encoding and Isomorphism OR-Construction `OR^ISO` (Section 6.2, Lemma 6.6) -/

/-- Relation symbols for sequence encodings and `OR^ISO` over base signature `L`. -/
inductive SeqRel (L : Language.{0, 0}) : ℕ → Type
  /-- Original relation symbol of `L`. -/
  | orig {n : ℕ} (R : L.Relations n) : SeqRel L n
  /-- Binary relation holding on all pairs within the same entry of a component (`B_i^2`). -/
  | sameEntry : SeqRel L 2
  /-- Binary relation holding from every entry-`i` vertex to every entry-`ℓ` vertex with `i < ℓ`
  within the same component. -/
  | ltEntry : SeqRel L 2

/-- Signature for sequence encodings and `OR^ISO` over base signature `L`. -/
abbrev SeqLang (L : Language.{0, 0}) : Language.{0, 0} where
  Functions _ := Empty
  Relations := SeqRel L

instance instIsRelationalSeqLang (L : Language.{0, 0}) : (SeqLang L).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instIsEmptySeqLangZero (L : Language.{0, 0}) [IsEmpty (L.Relations 0)] :
    IsEmpty ((SeqLang L).Relations 0) :=
  ⟨fun R ↦ match R with | .orig r => isEmptyElim r⟩

/-- Bit vectors `a : Fin j → Bool` whose parity `∑ a_i mod 2` equals `k : ZMod 2`. -/
abbrev ParityBit (j : ℕ) (k : ZMod 2) : Type :=
  {a : Fin j → Bool // (∑ i : Fin j, if a i then (1 : ZMod 2) else 0) = k}

/-- Flipping coordinate `i` gives a bijection `ParityBit j k ≃ ParityBit j (k + 1)`. -/
@[expose]
def flipParityBit {j : ℕ} (i : Fin j) (k : ZMod 2) : ParityBit j k ≃ ParityBit j (k + 1) where
  toFun a :=
    ⟨Function.update a.1 i (!a.1 i), by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun ℓ : Fin j ↦ if Function.update a.1 i (!a.1 i) ℓ then (1 : ZMod 2) else 0)
        (Finset.mem_univ i)
      have hsplit' := Finset.add_sum_erase Finset.univ
        (fun ℓ : Fin j ↦ if a.1 ℓ then (1 : ZMod 2) else 0)
        (Finset.mem_univ i)
      have hcongr : ∑ ℓ ∈ Finset.univ.erase i,
          (if Function.update a.1 i (!a.1 i) ℓ then (1 : ZMod 2) else 0) =
        ∑ ℓ ∈ Finset.univ.erase i, (if a.1 ℓ then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]
      rw [← hsplit, hcongr, Function.update_self]
      have hbit :
          (if !a.1 i then (1 : ZMod 2) else 0) = (if a.1 i then (1 : ZMod 2) else 0) + 1 := by
        cases a.1 i <;> decide
      rw [hbit, add_right_comm, hsplit', a.2]⟩
  invFun b :=
    ⟨Function.update b.1 i (!b.1 i), by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun ℓ : Fin j ↦ if Function.update b.1 i (!b.1 i) ℓ then (1 : ZMod 2) else 0)
        (Finset.mem_univ i)
      have hsplit' := Finset.add_sum_erase Finset.univ
        (fun ℓ : Fin j ↦ if b.1 ℓ then (1 : ZMod 2) else 0)
        (Finset.mem_univ i)
      have hcongr : ∑ ℓ ∈ Finset.univ.erase i,
          (if Function.update b.1 i (!b.1 i) ℓ then (1 : ZMod 2) else 0) =
        ∑ ℓ ∈ Finset.univ.erase i, (if b.1 ℓ then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]
      rw [← hsplit, hcongr, Function.update_self]
      have hbit :
          (if !b.1 i then (1 : ZMod 2) else 0) = (if b.1 i then (1 : ZMod 2) else 0) + 1 := by
        cases b.1 i <;> decide
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [hbit, add_right_comm, hsplit', b.2, add_assoc, h2, add_zero]⟩
  left_inv a := Subtype.ext (funext fun ℓ ↦ by
    by_cases h : ℓ = i
    · subst h; simp
    · simp [Function.update_of_ne h])
  right_inv b := Subtype.ext (funext fun ℓ ↦ by
    by_cases h : ℓ = i
    · subst h; simp
    · simp [Function.update_of_ne h])

/-- Cardinality of `ParityBit j k` is `2^(j - 1)` for `1 ≤ j`. -/
theorem card_parityBit {j : ℕ} (hj : 1 ≤ j) (k : ZMod 2) :
    Nat.card (ParityBit j k) = 2 ^ (j - 1) := by
  have hzmod : ∀ x : ZMod 2, (if decide (x = 1) then (1 : ZMod 2) else 0) = x := by
    rintro ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
  let i0 : Fin j := ⟨0, hj⟩
  let e : ParityBit j k ≃ ({ℓ : Fin j // ℓ ≠ i0} → Bool) :=
    { toFun := fun a ℓ ↦ a.1 ℓ.1
      invFun := fun f ↦
        let bit0 : Bool := decide (k - ∑ ℓ ∈ Finset.univ.erase i0,
          (if h : ℓ ≠ i0 then if f ⟨ℓ, h⟩ then (1 : ZMod 2) else 0 else 0) = 1)
        ⟨fun ℓ ↦ if h : ℓ ≠ i0 then f ⟨ℓ, h⟩ else bit0, by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
          simp only [ne_eq, not_true_eq_false, ↓reduceDIte]
          set s : ZMod 2 := ∑ ℓ ∈ Finset.univ.erase i0,
            if h : ℓ ≠ i0 then if f ⟨ℓ, h⟩ then (1 : ZMod 2) else 0 else 0
          have hcongr : ∑ ℓ ∈ Finset.univ.erase i0,
              (if (if h : ℓ ≠ i0 then f ⟨ℓ, h⟩ else bit0) then (1 : ZMod 2) else 0) = s := by
            refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
            have hne : ℓ ≠ i0 := Finset.ne_of_mem_erase hℓ
            simp [hne]
          rw [hcongr]
          have hbit : (if bit0 then (1 : ZMod 2) else 0) = k - s := hzmod (k - s)
          rw [hbit, sub_add_cancel]⟩
      left_inv := fun a ↦ Subtype.ext (funext fun ℓ ↦ by
        by_cases h : ℓ ≠ i0
        · simp [h]
        · push Not at h; subst h
          simp only [ne_eq, not_true_eq_false, ↓reduceDIte]
          have hsum := a.2
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)] at hsum
          set s : ZMod 2 := ∑ x ∈ Finset.univ.erase i0,
            if hx : x ≠ i0 then if a.1 x then (1 : ZMod 2) else 0 else 0
          have hs_eq : ∑ x ∈ Finset.univ.erase i0, (if a.1 x then (1 : ZMod 2) else 0) = s :=
            Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
          rw [hs_eq] at hsum
          have hk : k - s = if a.1 i0 then (1 : ZMod 2) else 0 := eq_sub_of_add_eq hsum |>.symm
          rw [hk]
          cases a.1 i0 <;> decide)
      right_inv := fun f ↦ funext fun ⟨ℓ, hℓ⟩ ↦ by simp [hℓ] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]
  have hcard : Fintype.card {ℓ : Fin j // ℓ ≠ i0} = j - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard]

/-- Sequence encoding `⟨S_0, ..., S_{j-1}⟩` of colored structures `S i : ColoredStruct L (C i)`
as a colored `(SeqLang L)`-structure with color set `Σ i : Fin j, C i`. -/
@[expose]
def seqEncode {L : Language.{0, 0}} {j : ℕ} {C : Fin j → Type}
    (S : ∀ i : Fin j, ColoredStruct L (C i)) :
    ColoredStruct (SeqLang L) (Σ i : Fin j, C i) where
  carrier := Σ i : Fin j, (S i).carrier
  str :=
    { funMap := fun fn ↦ isEmptyElim fn
      RelMap := fun {n} R xs ↦
        match n, R with
        | _, .orig R₀ =>
            ∃ (i : Fin j) (ys : Fin _ → (S i).carrier),
              (∀ m, xs m = ⟨i, ys m⟩) ∧ (S i).str.RelMap R₀ ys
        | 2, .sameEntry => (xs 0).1 = (xs 1).1
        | 2, .ltEntry => (xs 0).1 < (xs 1).1 }
  color x := ⟨x.1, (S x.1).color x.2⟩

/-- Choice of `B₀ i` (`false`) or `B₁ i` (`true`) for entry `i`. -/
@[expose]
def isoOREntry {L : Language.{0, 0}} {j : ℕ} {C : Fin j → Type}
    (B₀ B₁ : ∀ i : Fin j, ColoredStruct L (C i)) (a : Fin j → Bool) (i : Fin j) :
    ColoredStruct L (C i) :=
  if a i then B₁ i else B₀ i

/-- `isoOREntry` equals `if a i then B₁ i else B₀ i`. -/
theorem isoOREntry_eq {L : Language.{0, 0}} {j : ℕ} {C : Fin j → Type}
    (B₀ B₁ : ∀ i : Fin j, ColoredStruct L (C i)) (a : Fin j → Bool) (i : Fin j) :
    isoOREntry B₀ B₁ a i = if a i then B₁ i else B₀ i := rfl

/-- `isoOREntry` at a `false` bit returns `B₀ i`. -/
@[simp]
theorem isoOREntry_false {L : Language.{0, 0}} {j : ℕ} {C : Fin j → Type}
    (B₀ B₁ : ∀ i : Fin j, ColoredStruct L (C i)) {a : Fin j → Bool} {i : Fin j}
    (h : a i = false) : isoOREntry B₀ B₁ a i = B₀ i := by simp [isoOREntry, h]

/-- `isoOREntry` at a `true` bit returns `B₁ i`. -/
@[simp]
theorem isoOREntry_true {L : Language.{0, 0}} {j : ℕ} {C : Fin j → Type}
    (B₀ B₁ : ∀ i : Fin j, ColoredStruct L (C i)) {a : Fin j → Bool} {i : Fin j}
    (h : a i = true) : isoOREntry B₀ B₁ a i = B₁ i := by simp [isoOREntry, h]

/-- The isomorphism OR-construction `C^k` (`k ∈ ZMod 2`) of `(B₀, B₁)` (Section 6.2): disjoint
union of sequence encodings `⟨B_1^{a_1}, ..., B_j^{a_j}⟩` over all `a ∈ ParityBit j k`. -/
@[expose]
def isoORStruct {L : Language.{0, 0}} {j : ℕ} {C : Fin j → Type}
    (B₀ B₁ : ∀ i : Fin j, ColoredStruct L (C i)) (k : ZMod 2) :
    ColoredStruct (SeqLang L) (Σ i : Fin j, C i) where
  carrier := Σ a : ParityBit j k, (seqEncode (isoOREntry B₀ B₁ a.1)).carrier
  str :=
    { funMap := fun fn ↦ isEmptyElim fn
      RelMap := fun {n} R xs ↦
        ∃ (a : ParityBit j k) (ys : Fin n → (seqEncode (isoOREntry B₀ B₁ a.1)).carrier),
          (∀ m, xs m = ⟨a, ys m⟩) ∧ (seqEncode (isoOREntry B₀ B₁ a.1)).str.RelMap R ys }
  color x := (seqEncode (isoOREntry B₀ B₁ x.1.1)).color x.2

instance instFiniteIsoORStruct {L : Language.{0, 0}} {j : ℕ} {C : Fin j → Type}
    (B₀ B₁ : ∀ i : Fin j, ColoredStruct L (C i))
    [∀ i, Finite (B₀ i).carrier] [∀ i, Finite (B₁ i).carrier] (k : ZMod 2) :
    Finite (isoORStruct B₀ B₁ k).carrier := by
  have : ∀ (a : ParityBit j k) (i : Fin j), Finite (isoOREntry B₀ B₁ a.1 i).carrier := by
    intro a i; unfold isoOREntry; split_ifs <;> infer_instance
  change Finite (Σ a : ParityBit j k, Σ i : Fin j, (isoOREntry B₀ B₁ a.1 i).carrier)
  infer_instance

/-- Color class size of `isoORStruct B₀ B₁ k` when every entry has `SameColorSizes (B₀ i) (B₁ i)`:
equals `2^(j - 1) * colorClassSize (B₀ i) c` (hence `SameColorSizes (C^0) (C^1)`!). -/
theorem isoORStruct_colorClassSize_eq {L : Language.{0, 0}} {j : ℕ} (hj : 1 ≤ j)
    {C : Fin j → Type} (B₀ B₁ : ∀ i : Fin j, ColoredStruct L (C i))
    [∀ i, Finite (B₀ i).carrier] [∀ i, Finite (B₁ i).carrier]
    (hsz : ∀ i, SameColorSizes (B₀ i) (B₁ i)) (k : ZMod 2) (c : Σ i : Fin j, C i) :
    colorClassSize (isoORStruct B₀ B₁ k) c = 2 ^ (j - 1) * colorClassSize (B₀ c.1) c.2 := by
  rcases c with ⟨i, c⟩
  have hfib : {x : (isoORStruct B₀ B₁ k).carrier // (isoORStruct B₀ B₁ k).color x = ⟨i, c⟩} ≃
      Σ a : ParityBit j k,
        {y : (isoOREntry B₀ B₁ a.1 i).carrier // (isoOREntry B₀ B₁ a.1 i).color y = c} :=
    { toFun := fun ⟨⟨a, ⟨i', y⟩⟩, hcol⟩ ↦ by
        have hi : i' = i := congrArg Sigma.fst hcol
        subst hi
        exact ⟨a, ⟨y, eq_of_heq (Sigma.mk.inj_iff.mp hcol).2⟩⟩
      invFun := fun ⟨a, ⟨y, hy⟩⟩ ↦ ⟨⟨a, ⟨i, y⟩⟩, Sigma.ext rfl (heq_of_eq hy)⟩
      left_inv := fun ⟨⟨a, ⟨i', y⟩⟩, hcol⟩ ↦ by
        have hi : i' = i := congrArg Sigma.fst hcol
        subst hi; rfl
      right_inv := fun ⟨a, ⟨y, hy⟩⟩ ↦ rfl }
  rw [colorClassSize_eq (isoORStruct B₀ B₁ k), Nat.card_congr hfib]
  have hcard_each : ∀ a : ParityBit j k,
      Nat.card {y : (isoOREntry B₀ B₁ a.1 i).carrier // (isoOREntry B₀ B₁ a.1 i).color y = c} =
        colorClassSize (B₀ i) c := fun a ↦ by
    unfold isoOREntry
    cases a.1 i
    · rfl
    · exact (hsz i c).symm
  let _ : ∀ a : ParityBit j k,
      Finite {y : (isoOREntry B₀ B₁ a.1 i).carrier // (isoOREntry B₀ B₁ a.1 i).color y = c} := by
    intro a
    have : Finite (isoOREntry B₀ B₁ a.1 i).carrier := by
      dsimp only [isoOREntry]; split_ifs <;> infer_instance
    exact Subtype.finite
  let _ : Fintype (ParityBit j k) := Fintype.ofFinite _
  let _ : ∀ a : ParityBit j k,
      Fintype {y : (isoOREntry B₀ B₁ a.1 i).carrier // (isoOREntry B₀ B₁ a.1 i).color y = c} :=
    fun a ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum : ∑ a : ParityBit j k,
      Fintype.card {y : (isoOREntry B₀ B₁ a.1 i).carrier // (isoOREntry B₀ B₁ a.1 i).color y = c} =
      ∑ _ : ParityBit j k, colorClassSize (B₀ i) c :=
    Finset.sum_congr rfl fun a _ ↦ by rw [← Nat.card_eq_fintype_card, hcard_each a]
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    card_parityBit hj k]

/-- **Lemma 6.6 (`lem:or-construction-basics`)**:
For sequences `B₀, B₁` of `j ≥ 1` finite colored structures of color class size at most `d`:
1. `OR^ISO(B₀, B₁).0 ≃ OR^ISO(B₀, B₁).1` if and only if `∃ i, B₀ i ≃ B₁ i`.
2. Both `OR^ISO(B₀, B₁).0` and `OR^ISO(B₀, B₁).1` have color class size at most `2^(j - 1) * d`. -/
theorem lem_or_construction_basics {L : Language.{0, 0}} [IsEmpty (L.Relations 0)]
    {j : ℕ} (hj : 1 ≤ j)
    {C : Fin j → Type} (B₀ B₁ : ∀ i : Fin j, ColoredStruct L (C i))
    [∀ i, Finite (B₀ i).carrier] [∀ i, Finite (B₁ i).carrier]
    (d : ℕ) (hd₀ : ∀ i, HasColorClassSizeLe (B₀ i) d)
    (hd₁ : ∀ i, HasColorClassSizeLe (B₁ i) d) :
    (Nonempty (ColorIso (isoORStruct B₀ B₁ 0) (isoORStruct B₀ B₁ 1)) ↔
      ∃ i : Fin j, Nonempty (ColorIso (B₀ i) (B₁ i))) ∧
    HasColorClassSizeLe (isoORStruct B₀ B₁ 0) (2 ^ (j - 1) * d) ∧
    HasColorClassSizeLe (isoORStruct B₀ B₁ 1) (2 ^ (j - 1) * d) := by
  have hbound : ∀ k : ZMod 2, HasColorClassSizeLe (isoORStruct B₀ B₁ k) (2 ^ (j - 1) * d) := by
    intro k ⟨i, c⟩
    have hfib : {x : (isoORStruct B₀ B₁ k).carrier // (isoORStruct B₀ B₁ k).color x = ⟨i, c⟩} ≃
        Σ a : ParityBit j k,
          {y : (isoOREntry B₀ B₁ a.1 i).carrier // (isoOREntry B₀ B₁ a.1 i).color y = c} :=
      { toFun := fun ⟨⟨a, ⟨i', y⟩⟩, hcol⟩ ↦ by
          have hi : i' = i := congrArg Sigma.fst hcol
          subst hi
          exact ⟨a, ⟨y, eq_of_heq (Sigma.mk.inj_iff.mp hcol).2⟩⟩
        invFun := fun ⟨a, ⟨y, hy⟩⟩ ↦ ⟨⟨a, ⟨i, y⟩⟩, Sigma.ext rfl (heq_of_eq hy)⟩
        left_inv := fun ⟨⟨a, ⟨i', y⟩⟩, hcol⟩ ↦ by
          have hi : i' = i := congrArg Sigma.fst hcol
          subst hi; rfl
        right_inv := fun ⟨a, ⟨y, hy⟩⟩ ↦ rfl }
    rw [colorClassSize_eq (isoORStruct B₀ B₁ k), Nat.card_congr hfib]
    let _ : ∀ a : ParityBit j k,
        Finite {y : (isoOREntry B₀ B₁ a.1 i).carrier // (isoOREntry B₀ B₁ a.1 i).color y = c} := by
      intro a
      have : Finite (isoOREntry B₀ B₁ a.1 i).carrier := by
        dsimp only [isoOREntry]; split_ifs <;> infer_instance
      exact Subtype.finite
    let _ : Fintype (ParityBit j k) := Fintype.ofFinite _
    let _ : ∀ a : ParityBit j k,
        Fintype {y : (isoOREntry B₀ B₁ a.1 i).carrier // (isoOREntry B₀ B₁ a.1 i).color y = c} :=
      fun a ↦ Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hle : ∀ a : ParityBit j k,
        Fintype.card {y : (isoOREntry B₀ B₁ a.1 i).carrier //
          (isoOREntry B₀ B₁ a.1 i).color y = c} ≤ d := fun a ↦ by
      rw [← Nat.card_eq_fintype_card]
      unfold isoOREntry
      cases a.1 i
      · exact hd₀ i c
      · exact hd₁ i c
    calc ∑ a : ParityBit j k,
          Fintype.card {y : (isoOREntry B₀ B₁ a.1 i).carrier //
            (isoOREntry B₀ B₁ a.1 i).color y = c}
        ≤ ∑ _ : ParityBit j k, d := Finset.sum_le_sum fun a _ ↦ hle a
      _ = 2 ^ (j - 1) * d := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
            card_parityBit hj k]
  refine ⟨?_, hbound 0, hbound 1⟩
  constructor
  · -- `→`: by contradiction, assuming `∀ i, ¬ Nonempty (ColorIso (B₀ i) (B₁ i))`.
    rintro ⟨ψ⟩
    by_contra hno
    push Not at hno
    have hne_bit :
        ∀ i : Fin j, ∃ b : Bool, Nonempty (if b then B₁ i else B₀ i).carrier := fun i ↦ by
      by_contra h
      push Not at h
      have he0 : IsEmpty (B₀ i).carrier := h false
      have he1 : IsEmpty (B₁ i).carrier := h true
      exact (hno i).elim {
        toEquiv := Equiv.equivOfIsEmpty _ _
        map_color := fun x ↦ he0.elim x
        map_rel := fun {n} R xs ↦ by
          cases n with
          | zero => exact isEmptyElim R
          | succ m => exact he0.elim (xs 0) }
    choose a ha using hne_bit
    let k₀ : ZMod 2 := ∑ i : Fin j, if a i then (1 : ZMod 2) else 0
    let aP : ParityBit j k₀ := ⟨a, rfl⟩
    let ψ' : ColorIso (isoORStruct B₀ B₁ k₀) (isoORStruct B₀ B₁ (k₀ + 1)) :=
      if hk0 : k₀ = 0 then
        (by rw [hk0, zero_add] : ColorIso (isoORStruct B₀ B₁ 0) (isoORStruct B₀ B₁ 1) =
          ColorIso (isoORStruct B₀ B₁ k₀) (isoORStruct B₀ B₁ (k₀ + 1))).mp ψ
      else
        have hk1 : k₀ = 1 := by
          rcases h : k₀ with ⟨v, hv⟩
          match v, hv with
          | 0, _ => exact absurd h hk0
          | 1, _ => rfl
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        (by rw [hk1, h11] : ColorIso (isoORStruct B₀ B₁ 1) (isoORStruct B₀ B₁ 0) =
          ColorIso (isoORStruct B₀ B₁ k₀) (isoORStruct B₀ B₁ (k₀ + 1))).mp ψ.symm
    let i0 : Fin j := ⟨0, hj⟩
    obtain ⟨x₀⟩ := ha i0
    let u₀ : (isoORStruct B₀ B₁ k₀).carrier := ⟨aP, ⟨i0, x₀⟩⟩
    let y₀ := ψ'.toEquiv u₀
    have hy₀_entry : y₀.2.1 = i0 := congrArg Sigma.fst (ψ'.map_color u₀)
    let bP : ParityBit j (k₀ + 1) := y₀.1
    have hne_ab : ∃ i : Fin j, a i ≠ bP.1 i := by
      by_contra hall
      push Not at hall
      have hba : a = bP.1 := funext hall
      have hsum : k₀ = k₀ + 1 := by
        change (∑ i : Fin j, if a i then (1 : ZMod 2) else 0) = k₀ + 1
        rw [hba, bP.2]
      have h01 : (0 : ZMod 2) = 1 := by simpa using congrArg (· - k₀) hsum
      exact absurd h01 (by decide)
    obtain ⟨i, hi_ne⟩ := hne_ab
    have hcomp_same : ∀ {k : ZMod 2} (p q : (isoORStruct B₀ B₁ k).carrier),
        p.2.1 = i0 → (p.1 = q.1 ↔
          (q.2.1 = i0 ∧ (isoORStruct B₀ B₁ k).str.RelMap SeqRel.sameEntry ![p, q]) ∨
          (i0 < q.2.1 ∧ (isoORStruct B₀ B₁ k).str.RelMap SeqRel.ltEntry ![p, q])) := by
      intro k p q hp0
      rcases p with ⟨pa, ⟨pi, px⟩⟩
      rcases q with ⟨qa, ⟨qi, qx⟩⟩
      dsimp only at hp0 ⊢
      constructor
      · intro hpq
        subst hpq
        by_cases hq0 : qi = i0
        · left
          refine ⟨hq0, pa, ![⟨pi, px⟩, ⟨qi, qx⟩], fun m ↦ ?_, hp0.trans hq0.symm⟩
          fin_cases m <;> rfl
        · right
          have hlt : i0 < qi := Nat.pos_of_ne_zero fun h ↦ hq0 (Fin.ext h)
          refine ⟨hlt, pa, ![⟨pi, px⟩, ⟨qi, qx⟩], fun m ↦ ?_, hp0.symm ▸ hlt⟩
          fin_cases m <;> rfl
      · rintro (⟨_, c, ys, hys, _⟩ | ⟨_, c, ys, hys, _⟩)
        · exact (congrArg Sigma.fst (hys 0)).trans (congrArg Sigma.fst (hys 1)).symm
        · exact (congrArg Sigma.fst (hys 0)).trans (congrArg Sigma.fst (hys 1)).symm
    have hfwd_comp : ∀ x : (isoOREntry B₀ B₁ a i).carrier,
        (ψ'.toEquiv ⟨aP, ⟨i, x⟩⟩).1 = bP ∧ (ψ'.toEquiv ⟨aP, ⟨i, x⟩⟩).2.1 = i := fun x ↦ by
      have hcol : (ψ'.toEquiv ⟨aP, ⟨i, x⟩⟩).2.1 = i := congrArg Sigma.fst (ψ'.map_color _)
      refine ⟨?_, hcol⟩
      have hrel := (hcomp_same u₀ ⟨aP, ⟨i, x⟩⟩ rfl).mp rfl
      have hrel' :
          ((ψ'.toEquiv ⟨aP, ⟨i, x⟩⟩).2.1 = i0 ∧
            (isoORStruct B₀ B₁ (k₀ + 1)).str.RelMap SeqRel.sameEntry
              ![y₀, ψ'.toEquiv ⟨aP, ⟨i, x⟩⟩]) ∨
          (i0 < (ψ'.toEquiv ⟨aP, ⟨i, x⟩⟩).2.1 ∧
            (isoORStruct B₀ B₁ (k₀ + 1)).str.RelMap SeqRel.ltEntry
              ![y₀, ψ'.toEquiv ⟨aP, ⟨i, x⟩⟩]) := by
        rcases hrel with ⟨hi0, hs⟩ | ⟨hi0, hl⟩
        · left
          refine ⟨hcol.trans hi0, ?_⟩
          have hmap := (ψ'.map_rel SeqRel.sameEntry ![u₀, ⟨aP, ⟨i, x⟩⟩]).mpr hs
          convert hmap using 1; funext m; fin_cases m <;> rfl
        · right
          refine ⟨hcol.symm ▸ hi0, ?_⟩
          have hmap := (ψ'.map_rel SeqRel.ltEntry ![u₀, ⟨aP, ⟨i, x⟩⟩]).mpr hl
          convert hmap using 1; funext m; fin_cases m <;> rfl
      exact ((hcomp_same y₀ (ψ'.toEquiv ⟨aP, ⟨i, x⟩⟩) hy₀_entry).mpr hrel').symm
    have hbwd_comp : ∀ y : (isoOREntry B₀ B₁ bP.1 i).carrier,
        (ψ'.toEquiv.symm ⟨bP, ⟨i, y⟩⟩).1 = aP ∧ (ψ'.toEquiv.symm ⟨bP, ⟨i, y⟩⟩).2.1 = i := fun y ↦ by
      have hcol : (ψ'.toEquiv.symm ⟨bP, ⟨i, y⟩⟩).2.1 = i := congrArg Sigma.fst (ψ'.symm.map_color _)
      refine ⟨?_, hcol⟩
      have hrel := (hcomp_same y₀ ⟨bP, ⟨i, y⟩⟩ hy₀_entry).mp rfl
      have hu₀_eq : ψ'.toEquiv.symm y₀ = u₀ := ψ'.toEquiv.symm_apply_apply u₀
      have hrel' :
          ((ψ'.toEquiv.symm ⟨bP, ⟨i, y⟩⟩).2.1 = i0 ∧
            (isoORStruct B₀ B₁ k₀).str.RelMap SeqRel.sameEntry
              ![u₀, ψ'.toEquiv.symm ⟨bP, ⟨i, y⟩⟩]) ∨
          (i0 < (ψ'.toEquiv.symm ⟨bP, ⟨i, y⟩⟩).2.1 ∧
            (isoORStruct B₀ B₁ k₀).str.RelMap SeqRel.ltEntry
              ![u₀, ψ'.toEquiv.symm ⟨bP, ⟨i, y⟩⟩]) := by
        rcases hrel with ⟨hi0, hs⟩ | ⟨hi0, hl⟩
        · left
          refine ⟨hcol.trans hi0, ?_⟩
          have hmap := (ψ'.symm.map_rel SeqRel.sameEntry ![y₀, ⟨bP, ⟨i, y⟩⟩]).mpr hs
          convert hmap using 1; funext m; fin_cases m
          · exact hu₀_eq.symm
          · rfl
        · right
          refine ⟨hcol.symm ▸ hi0, ?_⟩
          have hmap := (ψ'.symm.map_rel SeqRel.ltEntry ![y₀, ⟨bP, ⟨i, y⟩⟩]).mpr hl
          convert hmap using 1; funext m; fin_cases m
          · exact hu₀_eq.symm
          · rfl
      exact ((hcomp_same u₀ (ψ'.toEquiv.symm ⟨bP, ⟨i, y⟩⟩) rfl).mpr hrel').symm
    let extractEntry : ∀ {k : ZMod 2} {p : ParityBit j k} {m : Fin j}
        (z : (isoORStruct B₀ B₁ k).carrier), z.1 = p → z.2.1 = m →
        (isoOREntry B₀ B₁ p.1 m).carrier := fun {k p m} z h1 h2 ↦ by
      rcases z with ⟨p', ⟨m', x'⟩⟩
      dsimp only at h1 h2
      subst h1; subst h2
      exact x'
    have extractEntry_mk : ∀ {k : ZMod 2} {p : ParityBit j k} {m : Fin j}
        (z : (isoORStruct B₀ B₁ k).carrier) (h1 : z.1 = p) (h2 : z.2.1 = m),
        (⟨p, ⟨m, extractEntry z h1 h2⟩⟩ : (isoORStruct B₀ B₁ k).carrier) = z := by
      intro k p m ⟨p', ⟨m', x'⟩⟩ h1 h2
      dsimp only at h1 h2
      subst h1; subst h2; rfl
    let toF : (isoOREntry B₀ B₁ a i).carrier → (isoOREntry B₀ B₁ bP.1 i).carrier := fun x ↦
      extractEntry (ψ'.toEquiv ⟨aP, ⟨i, x⟩⟩) (hfwd_comp x).1 (hfwd_comp x).2
    let invF : (isoOREntry B₀ B₁ bP.1 i).carrier → (isoOREntry B₀ B₁ a i).carrier := fun y ↦
      extractEntry (ψ'.toEquiv.symm ⟨bP, ⟨i, y⟩⟩) (hbwd_comp y).1 (hbwd_comp y).2
    have htoF_eq : ∀ x, ψ'.toEquiv ⟨aP, ⟨i, x⟩⟩ = ⟨bP, ⟨i, toF x⟩⟩ := fun x ↦
      (extractEntry_mk _ _ _).symm
    have hinvF_eq : ∀ y, ψ'.toEquiv.symm ⟨bP, ⟨i, y⟩⟩ = ⟨aP, ⟨i, invF y⟩⟩ := fun y ↦
      (extractEntry_mk _ _ _).symm
    let eEntry : ColorIso (isoOREntry B₀ B₁ a i) (isoOREntry B₀ B₁ bP.1 i) :=
      { toEquiv :=
          { toFun := toF
            invFun := invF
            left_inv := fun x ↦ by
              have h := ψ'.toEquiv.symm_apply_apply ⟨aP, ⟨i, x⟩⟩
              rw [htoF_eq x, hinvF_eq (toF x)] at h
              exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2
            right_inv := fun y ↦ by
              have h := ψ'.toEquiv.apply_symm_apply ⟨bP, ⟨i, y⟩⟩
              rw [hinvF_eq y, htoF_eq (invF y)] at h
              exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2 }
        map_color := fun x ↦ by
          have hc := ψ'.map_color ⟨aP, ⟨i, x⟩⟩
          rw [htoF_eq x] at hc
          exact eq_of_heq (Sigma.mk.inj_iff.mp hc).2
        map_rel := fun {n} R xs ↦ by
          have h := ψ'.map_rel (SeqRel.orig R) (fun m ↦ ⟨aP, ⟨i, xs m⟩⟩)
          have hcomp : ψ'.toEquiv ∘ (fun m ↦ ⟨aP, ⟨i, xs m⟩⟩) =
              fun m ↦ ⟨bP, ⟨i, toF (xs m)⟩⟩ := funext fun m ↦ htoF_eq (xs m)
          rw [hcomp] at h
          have hL : (isoORStruct B₀ B₁ (k₀ + 1)).str.RelMap (SeqRel.orig R)
                (fun m ↦ ⟨bP, ⟨i, toF (xs m)⟩⟩) ↔
              (isoOREntry B₀ B₁ bP.1 i).str.RelMap R (toF ∘ xs) := by
            constructor
            · rintro ⟨b', ys, hys, i', zs, hzs, hR⟩
              cases n with
              | zero => exact isEmptyElim R
              | succ n' =>
                have hb' : bP = b' := congrArg Sigma.fst (hys 0)
                subst hb'
                have hi' : i = i' := by
                  have h0 := eq_of_heq (Sigma.mk.inj_iff.mp (hys 0)).2
                  rw [hzs 0] at h0
                  exact congrArg Sigma.fst h0
                subst hi'
                have hzeq : zs = toF ∘ xs := funext fun m ↦ by
                  have hm := eq_of_heq (Sigma.mk.inj_iff.mp (hys m)).2
                  rw [hzs m] at hm
                  exact (eq_of_heq (Sigma.mk.inj_iff.mp hm).2).symm
                rwa [← hzeq]
            · intro hR
              exact ⟨bP, fun m ↦ ⟨i, toF (xs m)⟩, fun _ ↦ rfl, i, toF ∘ xs, fun _ ↦ rfl, hR⟩
          have hR_iff : (isoORStruct B₀ B₁ k₀).str.RelMap (SeqRel.orig R)
                (fun m ↦ ⟨aP, ⟨i, xs m⟩⟩) ↔
              (isoOREntry B₀ B₁ a i).str.RelMap R xs := by
            constructor
            · rintro ⟨a', ys, hys, i', zs, hzs, hR⟩
              cases n with
              | zero => exact isEmptyElim R
              | succ n' =>
                have ha' : aP = a' := congrArg Sigma.fst (hys 0)
                subst ha'
                have hi' : i = i' := by
                  have h0 := eq_of_heq (Sigma.mk.inj_iff.mp (hys 0)).2
                  rw [hzs 0] at h0
                  exact congrArg Sigma.fst h0
                subst hi'
                have hzeq : zs = xs := funext fun m ↦ by
                  have hm := eq_of_heq (Sigma.mk.inj_iff.mp (hys m)).2
                  rw [hzs m] at hm
                  exact (eq_of_heq (Sigma.mk.inj_iff.mp hm).2).symm
                rwa [← hzeq]
            · intro hR
              exact ⟨aP, fun m ↦ ⟨i, xs m⟩, fun _ ↦ rfl, i, xs, fun _ ↦ rfl, hR⟩
          exact hL.symm.trans (h.trans hR_iff) }
    cases ha_i : a i <;> cases hb_i : bP.1 i
    · exact absurd (ha_i.trans hb_i.symm) hi_ne
    · unfold isoOREntry at eEntry; rw [ha_i, hb_i] at eEntry; exact (hno i).elim eEntry
    · unfold isoOREntry at eEntry; rw [ha_i, hb_i] at eEntry; exact (hno i).elim eEntry.symm
    · exact absurd (ha_i.trans hb_i.symm) hi_ne
  · -- `←`: given `φ : ColorIso (B₀ i) (B₁ i)`, flip bit `i` on every component.
    rintro ⟨i, ⟨φ⟩⟩
    let flip : ParityBit j 0 ≃ ParityBit j 1 :=
      (flipParityBit i (0 : ZMod 2)).trans (Equiv.cast (by rw [zero_add]))
    have hflip_val : ∀ a : ParityBit j 0, (flip a).1 = Function.update a.1 i (!a.1 i) := fun a ↦ rfl
    let mapEntry : ∀ (a : ParityBit j 0) (ℓ : Fin j),
        ColorIso (isoOREntry B₀ B₁ a.1 ℓ) (isoOREntry B₀ B₁ (flip a).1 ℓ) := fun a ℓ ↦ by
      by_cases hℓ : ℓ = i
      · subst hℓ
        have hup : (flip a).1 ℓ = !a.1 ℓ := by rw [hflip_val, Function.update_self]
        unfold isoOREntry
        rw [hup]
        cases a.1 ℓ
        · exact φ
        · exact φ.symm
      · have hup : (flip a).1 ℓ = a.1 ℓ := by rw [hflip_val, Function.update_of_ne hℓ]
        unfold isoOREntry
        rw [hup]
        exact ColorIso.refl _
    let mapEntryInv : ∀ (b : ParityBit j 1) (ℓ : Fin j),
        ColorIso (isoOREntry B₀ B₁ b.1 ℓ) (isoOREntry B₀ B₁ (flip.symm b).1 ℓ) := fun b ℓ ↦
      (congrArg Subtype.val (flip.apply_symm_apply b)) ▸ (mapEntry (flip.symm b) ℓ).symm
    have hinv_left : ∀ (a : ParityBit j 0) (ℓ : Fin j) (x : (isoOREntry B₀ B₁ a.1 ℓ).carrier),
        (⟨flip.symm (flip a), ⟨ℓ, (mapEntryInv (flip a) ℓ).toEquiv
          ((mapEntry a ℓ).toEquiv x)⟩⟩ : (isoORStruct B₀ B₁ 0).carrier) = ⟨a, ⟨ℓ, x⟩⟩ := by
      intro a ℓ x
      have h1 : flip.symm (flip a) = a := flip.symm_apply_apply a
      have h2 : ∀ (b : ParityBit j 1) (hb : b = flip a) (y : (isoOREntry B₀ B₁ b.1 ℓ).carrier),
          y ≍ (mapEntry a ℓ).toEquiv x →
          (⟨flip.symm b, ⟨ℓ, (mapEntryInv b ℓ).toEquiv y⟩⟩ : (isoORStruct B₀ B₁ 0).carrier) =
            ⟨a, ⟨ℓ, x⟩⟩ := by
        intro b hb y hy
        subst hb
        cases eq_of_heq hy
        dsimp only [mapEntryInv]
        have h3 : ∀ (a' : ParityBit j 0) (ha' : flip a' = flip a),
            (⟨a', ⟨ℓ, ((congrArg Subtype.val ha' ▸ (mapEntry a' ℓ).symm :
              ColorIso (isoOREntry B₀ B₁ (flip a).1 ℓ) (isoOREntry B₀ B₁ a'.1 ℓ))).toEquiv
              ((mapEntry a ℓ).toEquiv x)⟩⟩ : (isoORStruct B₀ B₁ 0).carrier) = ⟨a, ⟨ℓ, x⟩⟩ := by
          intro a' ha'
          have heq : a' = a := flip.injective ha'
          subst heq
          simp only [ColorIso.symm_toEquiv, Equiv.symm_apply_apply]
        exact h3 (flip.symm (flip a)) (flip.apply_symm_apply (flip a))
      exact h2 (flip a) rfl ((mapEntry a ℓ).toEquiv x) HEq.rfl
    have hinv_right : ∀ (b : ParityBit j 1) (ℓ : Fin j) (y : (isoOREntry B₀ B₁ b.1 ℓ).carrier),
        (⟨flip (flip.symm b), ⟨ℓ, (mapEntry (flip.symm b) ℓ).toEquiv
          ((mapEntryInv b ℓ).toEquiv y)⟩⟩ : (isoORStruct B₀ B₁ 1).carrier) = ⟨b, ⟨ℓ, y⟩⟩ := by
      intro b ℓ y
      have h3 : ∀ (a : ParityBit j 0) (ha : flip a = b),
          (⟨flip a, ⟨ℓ, (mapEntry a ℓ).toEquiv
            ((congrArg Subtype.val ha ▸ (mapEntry a ℓ).symm :
              ColorIso (isoOREntry B₀ B₁ b.1 ℓ) (isoOREntry B₀ B₁ a.1 ℓ)).toEquiv y)⟩⟩ :
            (isoORStruct B₀ B₁ 1).carrier) = ⟨b, ⟨ℓ, y⟩⟩ := by
        intro a ha
        subst ha
        simp only [ColorIso.symm_toEquiv, Equiv.apply_symm_apply]
      exact h3 (flip.symm b) (flip.apply_symm_apply b)
    let eFwd : (isoORStruct B₀ B₁ 0).carrier → (isoORStruct B₀ B₁ 1).carrier :=
      fun ⟨a, ⟨ℓ, x⟩⟩ ↦ ⟨flip a, ⟨ℓ, (mapEntry a ℓ).toEquiv x⟩⟩
    let eInv : (isoORStruct B₀ B₁ 1).carrier → (isoORStruct B₀ B₁ 0).carrier :=
      fun ⟨b, ⟨ℓ, y⟩⟩ ↦ ⟨flip.symm b, ⟨ℓ, (mapEntryInv b ℓ).toEquiv y⟩⟩
    refine ⟨{
      toEquiv :=
        { toFun := eFwd
          invFun := eInv
          left_inv := fun ⟨a, ⟨ℓ, x⟩⟩ ↦ hinv_left a ℓ x
          right_inv := fun ⟨b, ⟨ℓ, y⟩⟩ ↦ hinv_right b ℓ y }
      map_color := fun ⟨a, ⟨ℓ, x⟩⟩ ↦ Sigma.ext rfl (heq_of_eq ((mapEntry a ℓ).map_color x))
      map_rel := fun {n} R xs ↦ by
        constructor
        · rintro ⟨b, ys, hxs, hrel⟩
          let a := flip.symm b
          refine ⟨a, fun m ↦ ⟨(ys m).1, (mapEntryInv b (ys m).1).toEquiv (ys m).2⟩,
            fun m ↦ ?_, ?_⟩
          · have hm := congrArg eInv (hxs m)
            dsimp only [Function.comp_apply, Equiv.coe_fn_mk] at hm
            rcases hxm : xs m with ⟨a', ⟨ℓ', x'⟩⟩
            rw [hxm] at hm
            have hl : eInv (eFwd ⟨a', ⟨ℓ', x'⟩⟩) = ⟨a', ⟨ℓ', x'⟩⟩ := hinv_left a' ℓ' x'
            rw [hl] at hm
            refine hm.trans ?_
            dsimp only
            rcases ys m with ⟨ℓy, zy⟩
            rfl
          · match n, R with
            | _, .orig R₀ =>
              obtain ⟨ℓ, zs, hys, hR⟩ := hrel
              refine ⟨ℓ, fun m ↦ (mapEntryInv b ℓ).toEquiv (zs m), fun m ↦ ?_, ?_⟩
              · change (⟨(ys m).1, (mapEntryInv b (ys m).1).toEquiv (ys m).2⟩ :
                    Σ i', (isoOREntry B₀ B₁ a.1 i').carrier) =
                  ⟨ℓ, (mapEntryInv b ℓ).toEquiv (zs m)⟩
                rcases hym : ys m with ⟨ℓ', z'⟩
                have heq : (⟨ℓ', z'⟩ : Σ i', (isoOREntry B₀ B₁ b.1 i').carrier) = ⟨ℓ, zs m⟩ :=
                  hym.symm.trans (hys m)
                obtain ⟨rfl, hz⟩ := Sigma.mk.inj_iff.mp heq
                cases eq_of_heq hz
                rfl
              · exact ((mapEntryInv b ℓ).map_rel R₀ zs).mpr hR
            | 2, .sameEntry => exact hrel
            | 2, .ltEntry => exact hrel
        · rintro ⟨a, ys, hxs, hrel⟩
          refine ⟨flip a, fun m ↦ ⟨(ys m).1, (mapEntry a (ys m).1).toEquiv (ys m).2⟩,
            fun m ↦ ?_, ?_⟩
          · dsimp only [Function.comp_apply]
            rw [hxs m]
            rcases hym : ys m with ⟨ℓ', z'⟩
            rfl
          · match n, R with
            | _, .orig R₀ =>
              obtain ⟨ℓ, zs, hys, hR⟩ := hrel
              refine ⟨ℓ, fun m ↦ (mapEntry a ℓ).toEquiv (zs m), fun m ↦ ?_, ?_⟩
              · change (⟨(ys m).1, (mapEntry a (ys m).1).toEquiv (ys m).2⟩ :
                    Σ i', (isoOREntry B₀ B₁ (flip a).1 i').carrier) =
                  ⟨ℓ, (mapEntry a ℓ).toEquiv (zs m)⟩
                rcases hym : ys m with ⟨ℓ', z'⟩
                have heq : (⟨ℓ', z'⟩ : Σ i', (isoOREntry B₀ B₁ a.1 i').carrier) = ⟨ℓ, zs m⟩ :=
                  hym.symm.trans (hys m)
                obtain ⟨rfl, hz⟩ := Sigma.mk.inj_iff.mp heq
                cases eq_of_heq hz
                rfl
              · exact ((mapEntry a ℓ).map_rel R₀ zs).mpr hR
            | 2, .sameEntry => exact hrel
            | 2, .ltEntry => exact hrel }⟩

end Papers.arxiv_2407_09097
