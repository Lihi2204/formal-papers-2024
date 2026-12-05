module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2403_02198.ThreeDMPrep

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unary 3-Partition Definitions and Bin-Classification Lemmas

Core definitions for unary **3-Partition** (`ThreePartition`, `encThreePartUnary`), the
carry-free mixed-radix reduction `threeDMToThreePart`, bin-shape classification, and exact item
multiplicity lemmas.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

/-! ### 3. Unary 3-Partition (`ThreePartition`) -/

/-- An instance `(items, target)` of 3-Partition. -/
@[ext]
structure ThreePartitionInstance where
  /-- Multiset of `3m` positive integers stored as a list. -/
  items : List ℕ
  /-- Common triple sum target `B`. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Unary encoding of `ThreePartitionInstance` (for strong NP-hardness). -/
enc_structure encThreePartUnary : ThreePartitionInstance where
  items : (encList encUnary), target : encUnary

/-- **3-Partition** (unary-encoded for strong NP-hardness): `3m` integers (`m ≥ 1`), each strictly
between `B / 4` and `B / 2`, partitionable into `m` triples each summing to `B`. -/
@[expose] def ThreePartition : Set ThreePartitionInstance :=
  {I | ∃ m ≥ 1, I.items.length = 3 * m ∧
    (∀ a ∈ I.items, I.target < 4 * a ∧ 2 * a < I.target) ∧
    ∃ assign : Fin I.items.length → Fin m,
      ∀ b : Fin m,
        (Finset.univ.filter fun i => assign i = b).card = 3 ∧
        (∑ i ∈ Finset.univ.filter fun i => assign i = b, I.items[i]) = I.target}

/-! ### 4. Polynomial-Magnitude Reduction `ThreeDM → ThreePartition` -/

/-- Pack 5 non-negative mixed-radix digits `(tag, rsq, rlin, elem, bit)` into one natural number
using bases `(B_rsq = 16 K² + 1, B_rlin = 16 K + 1, B_elem = 8 q + 1, B_bit = 16)`. -/
@[expose] def pack3Part (q K tag rsq rlin elem bit : ℕ) : ℕ :=
  let bBit := 16
  let bElem := 8 * q + 1
  let bRlin := 16 * K + 1
  let bRsq := 16 * K * K + 1
  (((tag * bRsq + rsq) * bRlin + rlin) * bElem + elem) * bBit + bit

/-- Polynomial-magnitude (`O(q · K³)`) reduction from `ThreeDM` to unary `ThreePartition`. -/
@[expose] def threeDMToThreePart (I : ThreeDMInstance) : ThreePartitionInstance :=
  let q := I.numElts
  let K := I.triples.length
  let pack := pack3Part q K
  let elemItems : List ℕ :=
    (List.range q).flatMap fun i =>
      let nW := (I.triples.filter fun t => decide (t.1 = i)).length
      let nX := (I.triples.filter fun t => decide (t.2.1 = i)).length
      let nY := (I.triples.filter fun t => decide (t.2.2 = i)).length
      (pack 342 (2 * K * K) (2 * K) (q + i) 1 ::
        List.replicate (nW - 1) (pack 342 (2 * K * K) (2 * K) (q + i) 2)) ++
      (pack 308 (2 * K * K) (2 * K) (q + i) 1 ::
        List.replicate (nX - 1) (pack 308 (2 * K * K) (2 * K) (q + i) 2)) ++
      (pack 330 (2 * K * K) (2 * K) (q + i) 4 ::
        List.replicate (nY - 1) (pack 330 (2 * K * K) (2 * K) (q + i) 2))
  let tripleItems : List ℕ :=
    (List.range K).flatMap fun r =>
      let t := I.triples.getD r (0, 0, 0)
      [ pack 312 (2 * K * K - r * r) (2 * K - r) (q - t.1) 2,
        pack 343 (2 * K * K - r * r) (2 * K - r) (q - t.2.1) 2,
        pack 303 (2 * K * K + 2 * r * r) (2 * K + 2 * r) (q - t.2.2) 2,
        pack 315 (2 * K * K + r * r) (2 * K + r) q 2,
        pack 315 (2 * K * K + r * r) (2 * K + r) q 3,
        pack 318 (2 * K * K + r * r) (2 * K + r) q 2,
        pack 318 (2 * K * K + r * r) (2 * K + r) q 3,
        pack 336 (2 * K * K - 2 * r * r) (2 * K - 2 * r) q 2,
        pack 336 (2 * K * K - 2 * r * r) (2 * K - 2 * r) q 0 ]
  ⟨elemItems ++ tripleItems, pack 969 (6 * K * K) (6 * K) (3 * q) 6⟩

/-- Total polynomial-time reduction `ThreeDM → ThreePartition`. -/
@[expose] def threeDMToThreePartTotal (I : ThreeDMInstance) : ThreePartitionInstance :=
  if decide (I.numElts = 0) ||
     !(I.triples.all fun t => decide (t.1 < I.numElts ∧ t.2.1 < I.numElts ∧ t.2.2 < I.numElts)) ||
     !((List.range I.numElts).all fun i =>
       decide (1 ≤ (I.triples.filter fun t => decide (t.1 = i)).length ∧
         1 ≤ (I.triples.filter fun t => decide (t.2.1 = i)).length ∧
         1 ≤ (I.triples.filter fun t => decide (t.2.2 = i)).length)) then
    ⟨[4, 4, 5], 12⟩
  else
    threeDMToThreePart I

theorem pack3Part_eq (q K tag rsq rlin elem bit : ℕ) :
    pack3Part q K tag rsq rlin elem bit =
      let bBit := 16; let bElem := 8 * q + 1
      let bRlin := 16 * K + 1; let bRsq := 16 * K * K + 1
      (((tag * bRsq + rsq) * bRlin + rlin) * bElem + elem) * bBit + bit := rfl

theorem threeDMToThreePart_eq (I : ThreeDMInstance) :
    threeDMToThreePart I =
      let q := I.numElts; let K := I.triples.length; let pack := pack3Part q K
      let elemItems : List ℕ :=
        (List.range q).flatMap fun i =>
          let nW := (I.triples.filter fun t => decide (t.1 = i)).length
          let nX := (I.triples.filter fun t => decide (t.2.1 = i)).length
          let nY := (I.triples.filter fun t => decide (t.2.2 = i)).length
          (pack 342 (2 * K * K) (2 * K) (q + i) 1 ::
            List.replicate (nW - 1) (pack 342 (2 * K * K) (2 * K) (q + i) 2)) ++
          (pack 308 (2 * K * K) (2 * K) (q + i) 1 ::
            List.replicate (nX - 1) (pack 308 (2 * K * K) (2 * K) (q + i) 2)) ++
          (pack 330 (2 * K * K) (2 * K) (q + i) 4 ::
            List.replicate (nY - 1) (pack 330 (2 * K * K) (2 * K) (q + i) 2))
      let tripleItems : List ℕ :=
        (List.range K).flatMap fun r =>
          let t := I.triples.getD r (0, 0, 0)
          [ pack 312 (2 * K * K - r * r) (2 * K - r) (q - t.1) 2,
            pack 343 (2 * K * K - r * r) (2 * K - r) (q - t.2.1) 2,
            pack 303 (2 * K * K + 2 * r * r) (2 * K + 2 * r) (q - t.2.2) 2,
            pack 315 (2 * K * K + r * r) (2 * K + r) q 2,
            pack 315 (2 * K * K + r * r) (2 * K + r) q 3,
            pack 318 (2 * K * K + r * r) (2 * K + r) q 2,
            pack 318 (2 * K * K + r * r) (2 * K + r) q 3,
            pack 336 (2 * K * K - 2 * r * r) (2 * K - 2 * r) q 2,
            pack 336 (2 * K * K - 2 * r * r) (2 * K - 2 * r) q 0 ]
      ⟨elemItems ++ tripleItems, pack 969 (6 * K * K) (6 * K) (3 * q) 6⟩ := rfl

theorem threeDMToThreePartTotal_eq (I : ThreeDMInstance) :
    threeDMToThreePartTotal I =
      if decide (I.numElts = 0) ||
         !(I.triples.all fun t =>
           decide (t.1 < I.numElts ∧ t.2.1 < I.numElts ∧ t.2.2 < I.numElts)) ||
         !((List.range I.numElts).all fun i =>
           decide (1 ≤ (I.triples.filter fun t => decide (t.1 = i)).length ∧
             1 ≤ (I.triples.filter fun t => decide (t.2.1 = i)).length ∧
             1 ≤ (I.triples.filter fun t => decide (t.2.2 = i)).length)) then
        ⟨[4, 4, 5], 12⟩
      else threeDMToThreePart I := rfl

lemma pack3Part_add3_eq_iff {q K : ℕ}
    {t₁ t₂ t₃ s₁ s₂ s₃ l₁ l₂ l₃ e₁ e₂ e₃ b₁ b₂ b₃ T S L E B : ℕ}
    (hb : b₁ + b₂ + b₃ < 16) (hB : B < 16)
    (he : e₁ + e₂ + e₃ < 8 * q + 1) (hE : E < 8 * q + 1)
    (hl : l₁ + l₂ + l₃ < 16 * K + 1) (hL : L < 16 * K + 1)
    (hs : s₁ + s₂ + s₃ < 16 * K * K + 1) (hS : S < 16 * K * K + 1) :
    pack3Part q K t₁ s₁ l₁ e₁ b₁ + pack3Part q K t₂ s₂ l₂ e₂ b₂ +
        pack3Part q K t₃ s₃ l₃ e₃ b₃ =
      pack3Part q K T S L E B ↔
      t₁ + t₂ + t₃ = T ∧ s₁ + s₂ + s₃ = S ∧ l₁ + l₂ + l₃ = L ∧
      e₁ + e₂ + e₃ = E ∧ b₁ + b₂ + b₃ = B := by
  have h1 : ∀ {m a₁ a₂ r₁ r₂ : ℕ}, r₁ < m → r₂ < m →
      (a₁ * m + r₁ = a₂ * m + r₂ ↔ a₁ = a₂ ∧ r₁ = r₂) := by
    intro m a₁ a₂ r₁ r₂ hr₁ hr₂
    constructor
    · intro heq
      have hmod := congrArg (· % m) heq
      simp only [Nat.mul_comm _ m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁,
        Nat.mod_eq_of_lt hr₂] at hmod
      have hdiv := congrArg (· / m) heq
      have hm : 0 < m := by omega
      simp only [Nat.mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hr₁,
        Nat.div_eq_of_lt hr₂, Nat.add_zero] at hdiv
      exact ⟨hdiv, hmod⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hsum :
      pack3Part q K t₁ s₁ l₁ e₁ b₁ + pack3Part q K t₂ s₂ l₂ e₂ b₂ +
          pack3Part q K t₃ s₃ l₃ e₃ b₃ =
        pack3Part q K (t₁ + t₂ + t₃) (s₁ + s₂ + s₃) (l₁ + l₂ + l₃)
          (e₁ + e₂ + e₃) (b₁ + b₂ + b₃) := by
    unfold pack3Part; ring
  rw [hsum]
  unfold pack3Part
  rw [h1 hb hB, h1 he hE, h1 hl hL, h1 hs hS]
  tauto

/-- Finite verification of our 9 conflict-free tags: among
`{315, 318, 336, 342, 308, 330, 312, 343, 303}`, the only triples summing to `969` are
permutations of `{315, 318, 336}`, `{342, 312, 315}`, `{308, 343, 318}`, `{330, 303, 336}`. -/
lemma tag_triple_classify :
    ∀ a ∈ ([315, 318, 336, 342, 308, 330, 312, 343, 303] : List ℕ),
    ∀ b ∈ ([315, 318, 336, 342, 308, 330, 312, 343, 303] : List ℕ),
    ∀ c ∈ ([315, 318, 336, 342, 308, 330, 312, 343, 303] : List ℕ),
      a + b + c = 969 →
        (a = 315 ∧ b = 318 ∧ c = 336) ∨ (a = 315 ∧ b = 336 ∧ c = 318) ∨
        (a = 318 ∧ b = 315 ∧ c = 336) ∨ (a = 318 ∧ b = 336 ∧ c = 315) ∨
        (a = 336 ∧ b = 315 ∧ c = 318) ∨ (a = 336 ∧ b = 318 ∧ c = 315) ∨
        (a = 342 ∧ b = 312 ∧ c = 315) ∨ (a = 342 ∧ b = 315 ∧ c = 312) ∨
        (a = 312 ∧ b = 342 ∧ c = 315) ∨ (a = 312 ∧ b = 315 ∧ c = 342) ∨
        (a = 315 ∧ b = 342 ∧ c = 312) ∨ (a = 315 ∧ b = 312 ∧ c = 342) ∨
        (a = 308 ∧ b = 343 ∧ c = 318) ∨ (a = 308 ∧ b = 318 ∧ c = 343) ∨
        (a = 343 ∧ b = 308 ∧ c = 318) ∨ (a = 343 ∧ b = 318 ∧ c = 308) ∨
        (a = 318 ∧ b = 308 ∧ c = 343) ∨ (a = 318 ∧ b = 343 ∧ c = 308) ∨
        (a = 330 ∧ b = 303 ∧ c = 336) ∨ (a = 330 ∧ b = 336 ∧ c = 303) ∨
        (a = 303 ∧ b = 330 ∧ c = 336) ∨ (a = 303 ∧ b = 336 ∧ c = 330) ∨
        (a = 336 ∧ b = 330 ∧ c = 303) ∨ (a = 336 ∧ b = 303 ∧ c = 330) := by
  let S : List ℕ := [315, 318, 336, 342, 308, 330, 312, 343, 303]
  let ok : List (ℕ × ℕ × ℕ) :=
    [(315, 318, 336), (315, 336, 318), (318, 315, 336), (318, 336, 315),
     (336, 315, 318), (336, 318, 315), (342, 312, 315), (342, 315, 312),
     (312, 342, 315), (312, 315, 342), (315, 342, 312), (315, 312, 342),
     (308, 343, 318), (308, 318, 343), (343, 308, 318), (343, 318, 308),
     (318, 308, 343), (318, 343, 308), (330, 303, 336), (330, 336, 303),
     (303, 330, 336), (303, 336, 330), (336, 330, 303), (336, 303, 330)]
  have hall : S.all fun a => S.all fun b => S.all fun c =>
      decide (a + b + c ≠ 969) || ok.elem (a, b, c) := by decide
  intro a ha b hb c hc hsum
  have h1 := ((List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall a ha) b hb)) c hc)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.elem_eq_mem] at h1
  have hmem := h1.resolve_left (not_not.mpr hsum)
  simpa [ok] using hmem

lemma quad_align {r₀ r₁ r₂ : ℕ}
    (h1 : r₀ + r₁ = 2 * r₂) (h2 : r₀ * r₀ + r₁ * r₁ = 2 * (r₂ * r₂)) :
    r₀ = r₂ ∧ r₁ = r₂ := by
  have hsq : ((r₀ : ℤ) - (r₁ : ℤ)) ^ 2 = 0 := by
    have h1z : (r₀ : ℤ) + (r₁ : ℤ) = 2 * (r₂ : ℤ) := by exact_mod_cast h1
    have h2z : (r₀ : ℤ) * (r₀ : ℤ) + (r₁ : ℤ) * (r₁ : ℤ) = 2 * ((r₂ : ℤ) * (r₂ : ℤ)) := by
      exact_mod_cast h2
    nlinarith
  have heq : (r₀ : ℤ) = (r₁ : ℤ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  omega

lemma pack3Part_range {q K tag rsq rlin elem bit : ℕ}
    (ht1 : 303 ≤ tag) (ht2 : tag ≤ 343)
    (hs : rsq < 16 * K * K + 1) (hl : rlin < 16 * K + 1)
    (he : elem < 8 * q + 1) (hb : bit < 16) :
    pack3Part q K 969 (6 * K * K) (6 * K) (3 * q) 6 <
      4 * pack3Part q K tag rsq rlin elem bit ∧
    2 * pack3Part q K tag rsq rlin elem bit <
      pack3Part q K 969 (6 * K * K) (6 * K) (3 * q) 6 := by
  set bBit := 16
  set bElem := 8 * q + 1
  set bRlin := 16 * K + 1
  set bRsq := 16 * K * K + 1
  set P := bRsq * bRlin * bElem * bBit
  have hP : 0 < P := by positivity
  have hlo : ∀ {t s l e b : ℕ}, t * P ≤ pack3Part q K t s l e b := by
    intro t s l e b; unfold pack3Part
    have h1 : t * bRsq ≤ t * bRsq + s := Nat.le_add_right _ _
    have h2 : t * bRsq * bRlin ≤ (t * bRsq + s) * bRlin + l :=
      (Nat.mul_le_mul_right _ h1).trans (Nat.le_add_right _ _)
    have h3 : t * bRsq * bRlin * bElem ≤ ((t * bRsq + s) * bRlin + l) * bElem + e :=
      (Nat.mul_le_mul_right _ h2).trans (Nat.le_add_right _ _)
    have h4 : t * bRsq * bRlin * bElem * bBit ≤
        (((t * bRsq + s) * bRlin + l) * bElem + e) * bBit + b :=
      (Nat.mul_le_mul_right _ h3).trans (Nat.le_add_right _ _)
    simpa [P, bRsq, bRlin, bElem, bBit, mul_assoc] using h4
  have hhi : ∀ {t s l e b : ℕ}, s < bRsq → l < bRlin → e < bElem → b < bBit →
      pack3Part q K t s l e b < (t + 1) * P := by
    intro t s l e b hs' hl' he' hb'
    unfold pack3Part
    have h1 : (((t * bRsq + s) * bRlin + l) * bElem + e) * bBit + b + 1 ≤
        (((t * bRsq + s) * bRlin + l) * bElem + (e + 1)) * bBit := by nlinarith
    have h2 : (((t * bRsq + s) * bRlin + l) * bElem + (e + 1)) ≤
        ((t * bRsq + s) * bRlin + (l + 1)) * bElem := by nlinarith
    have h3 : ((t * bRsq + s) * bRlin + (l + 1)) ≤
        (t * bRsq + (s + 1)) * bRlin := by nlinarith
    have h4 : (t * bRsq + (s + 1)) ≤ (t + 1) * bRsq := by nlinarith
    have htot : (((t * bRsq + s) * bRlin + l) * bElem + e) * bBit + b + 1 ≤
        (t + 1) * P := by
      calc (((t * bRsq + s) * bRlin + l) * bElem + e) * bBit + b + 1
          ≤ (((t * bRsq + s) * bRlin + l) * bElem + (e + 1)) * bBit := h1
        _ ≤ ((t * bRsq + s) * bRlin + (l + 1)) * bElem * bBit := Nat.mul_le_mul_right _ h2
        _ ≤ (t * bRsq + (s + 1)) * bRlin * bElem * bBit :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
        _ ≤ (t + 1) * bRsq * bRlin * bElem * bBit :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4))
        _ = (t + 1) * P := by simp [P, mul_assoc]
    exact Nat.lt_of_succ_le htot
  have hT_hi : pack3Part q K 969 (6 * K * K) (6 * K) (3 * q) 6 < 970 * P :=
    hhi (by dsimp only [bRsq]; nlinarith) (by dsimp only [bRlin]; omega)
      (by dsimp only [bElem]; omega) (by dsimp only [bBit]; omega)
  have hT_lo : 969 * P ≤ pack3Part q K 969 (6 * K * K) (6 * K) (3 * q) 6 := hlo
  have hx_lo : 303 * P ≤ pack3Part q K tag rsq rlin elem bit := by
    have := @hlo tag rsq rlin elem bit; nlinarith
  have hx_hi : pack3Part q K tag rsq rlin elem bit < 344 * P := by
    have := hhi (t := tag) hs hl he hb; nlinarith
  constructor <;> nlinarith

lemma threeDMToThreePart_len_and_bounds {I : ThreeDMInstance} (hI : I.IsValid) :
    (threeDMToThreePart I).items.length = 12 * I.triples.length ∧
    (∀ a ∈ (threeDMToThreePart I).items,
      (threeDMToThreePart I).target < 4 * a ∧ 2 * a < (threeDMToThreePart I).target) := by
  set q := I.numElts
  set K := I.triples.length
  have hsum_filter : ∀ (f : ℕ × ℕ × ℕ → ℕ), (∀ t ∈ I.triples, f t < q) →
      (∑ i ∈ Finset.range q, (I.triples.filter fun t => decide (f t = i)).length) = K := by
    intro f hf
    suffices ∀ ts : List (ℕ × ℕ × ℕ), (∀ t ∈ ts, f t < q) →
        (∑ i ∈ Finset.range q, (ts.filter fun t => decide (f t = i)).length) = ts.length from
      this I.triples hf
    intro ts hf
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht := hf t List.mem_cons_self
      have hts := ih fun t' ht' => hf t' (List.mem_cons_of_mem _ ht')
      simp only [List.filter_cons, List.length_cons]
      have hstep : ∀ i ∈ Finset.range q,
          (if decide (f t = i) = true then t :: ts.filter (fun x => decide (f x = i))
            else ts.filter (fun x => decide (f x = i))).length =
          (ts.filter fun x => decide (f x = i)).length + if i = f t then 1 else 0 := by
        intro i _
        by_cases hi : i = f t
        · subst hi; simp
        · have : f t ≠ i := Ne.symm hi; simp [hi, this]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [Finset.mem_range, ht, hts]
  have hlen : (threeDMToThreePart I).items.length = 12 * K := by
    have hsum_range : ∀ (n : ℕ) (g : ℕ → ℕ),
        ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
      intro n g; induction n with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Finset.sum_range_succ]
    simp only [threeDMToThreePart, List.length_append]
    rw [List.length_flatMap, List.length_flatMap, hsum_range, hsum_range]
    have h1 : (∑ i ∈ Finset.range q,
        ((pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 1 ::
            List.replicate ((I.triples.filter fun t => decide (t.1 = i)).length - 1)
              (pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 2)) ++
          (pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 1 ::
            List.replicate ((I.triples.filter fun t => decide (t.2.1 = i)).length - 1)
              (pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 2)) ++
          (pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 4 ::
            List.replicate ((I.triples.filter fun t => decide (t.2.2 = i)).length - 1)
              (pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 2))).length) = 3 * K := by
      have hterm : ∀ i ∈ Finset.range q,
          ((pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 1 ::
              List.replicate ((I.triples.filter fun t => decide (t.1 = i)).length - 1)
                (pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 2)) ++
            (pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 1 ::
              List.replicate ((I.triples.filter fun t => decide (t.2.1 = i)).length - 1)
                (pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 2)) ++
            (pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 4 ::
              List.replicate ((I.triples.filter fun t => decide (t.2.2 = i)).length - 1)
                (pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 2))).length =
          (I.triples.filter fun t => decide (t.1 = i)).length +
          (I.triples.filter fun t => decide (t.2.1 = i)).length +
          (I.triples.filter fun t => decide (t.2.2 = i)).length := by
        intro i hi
        have hcnt := hI.2.2 i (Finset.mem_range.mp hi)
        simp only [List.length_append, List.length_cons, List.length_replicate]
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsum_filter Prod.fst (fun t ht => (hI.2.1 t ht).1),
        hsum_filter (fun t => t.2.1) (fun t ht => (hI.2.1 t ht).2.1),
        hsum_filter (fun t => t.2.2) (fun t ht => (hI.2.1 t ht).2.2)]
      omega
    have h2 : (∑ r ∈ Finset.range K,
        ([pack3Part q K 312 (2 * K * K - r * r) (2 * K - r) (q - (I.triples.getD r (0, 0, 0)).1) 2,
          pack3Part q K 343 (2 * K * K - r * r) (2 * K - r) (q -
            (I.triples.getD r (0, 0, 0)).2.1) 2,
          pack3Part q K 303 (2 * K * K + 2 * r * r) (2 * K +
            2 * r) (q - (I.triples.getD r (0, 0, 0)).2.2) 2,
          pack3Part q K 315 (2 * K * K + r * r) (2 * K + r) q 2,
          pack3Part q K 315 (2 * K * K + r * r) (2 * K + r) q 3,
          pack3Part q K 318 (2 * K * K + r * r) (2 * K + r) q 2,
          pack3Part q K 318 (2 * K * K + r * r) (2 * K + r) q 3,
          pack3Part q K 336 (2 * K * K - 2 * r * r) (2 * K - 2 * r) q 2,
          pack3Part q K 336 (2 * K * K - 2 * r * r) (2 * K - 2 * r) q 0]).length) = 9 * K := by
      simp [Nat.mul_comm]
    dsimp only [q, K] at h1 h2
    rw [h1, h2]; omega
  refine ⟨hlen, fun a ha => ?_⟩
  simp only [threeDMToThreePart, List.mem_append] at ha
  rcases ha with he | ht
  · simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
      List.mem_replicate] at he
    rcases he with ⟨i, hi, ((rfl | ⟨_, rfl⟩) | (rfl | ⟨_, rfl⟩)) | (rfl | ⟨_, rfl⟩)⟩ <;>
      exact pack3Part_range (by omega) (by omega) (by nlinarith) (by omega) (by omega) (by omega)
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ⟨r, hr, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      exact pack3Part_range (by omega) (by omega)
        (by have := Nat.sub_le (2 * K * K) (r * r); have :=
          Nat.sub_le (2 * K * K) (2 * r * r); nlinarith)
        (by omega) (by omega) (by omega)

/-- Exact count of a packed item in `(threeDMToThreePart I).items`. -/
lemma pack3Part_eq_iff {q K t₁ s₁ l₁ e₁ b₁ t₂ s₂ l₂ e₂ b₂ : ℕ}
    (hb₁ : b₁ < 16) (hb₂ : b₂ < 16)
    (he₁ : e₁ < 8 * q + 1) (he₂ : e₂ < 8 * q + 1)
    (hl₁ : l₁ < 16 * K + 1) (hl₂ : l₂ < 16 * K + 1)
    (hs₁ : s₁ < 16 * K * K + 1) (hs₂ : s₂ < 16 * K * K + 1) :
    pack3Part q K t₁ s₁ l₁ e₁ b₁ = pack3Part q K t₂ s₂ l₂ e₂ b₂ ↔
      t₁ = t₂ ∧ s₁ = s₂ ∧ l₁ = l₂ ∧ e₁ = e₂ ∧ b₁ = b₂ := by
  have h := pack3Part_add3_eq_iff (q := q) (K := K)
    (t₁ := t₁) (t₂ := 0) (t₃ := 0) (s₁ := s₁) (s₂ := 0) (s₃ := 0)
    (l₁ := l₁) (l₂ := 0) (l₃ := 0) (e₁ := e₁) (e₂ := 0) (e₃ := 0)
    (b₁ := b₁) (b₂ := 0) (b₃ := 0)
    (T := t₂) (S := s₂) (L := l₂) (E := e₂) (B := b₂)
    (by omega) hb₂ (by omega) he₂ (by omega) hl₂ (by omega) hs₂
  simpa [pack3Part] using h


private lemma threeDM_triples_length_pos {I : ThreeDMInstance} (hI : I.IsValid) :
    1 ≤ I.triples.length := by
  have h0 := (hI.2.2 0 hI.1).1
  have hle := List.length_filter_le (fun t : ℕ × ℕ × ℕ => decide (t.1 = 0)) I.triples
  omega

lemma threeDMToThreePart_decomp {I : ThreeDMInstance} (hI : I.IsValid) :
    ∀ a ∈ (threeDMToThreePart I).items, ∃ t s l e b,
      a = pack3Part I.numElts I.triples.length t s l e b ∧
      t ∈ ([315, 318, 336, 342, 308, 330, 312, 343, 303] : List ℕ) ∧
      s ≤ 4 * I.triples.length * I.triples.length ∧
      l ≤ 4 * I.triples.length ∧ e ≤ 2 * I.numElts ∧ b ≤ 4 := by
  set q := I.numElts
  set K := I.triples.length
  set P := threeDMToThreePart I
  have hKpos : 1 ≤ K := threeDM_triples_length_pos hI
  intro a ha
  simp only [P, threeDMToThreePart, List.mem_append] at ha
  rcases ha with he | ht
  · simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
      List.mem_replicate] at he
    rcases he with ⟨i, hi, ((rfl | ⟨_, rfl⟩) | (rfl | ⟨_, rfl⟩)) | (rfl | ⟨_, rfl⟩)⟩ <;>
      exact ⟨_, _, _, _, _, rfl, by decide, by nlinarith, by omega, by omega, by omega⟩
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ⟨r, hr, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      exact ⟨_, _, _, _, _, rfl, by decide,
        by have := Nat.sub_le (2 * K * K) (r * r); have :=
          Nat.sub_le (2 * K * K) (2 * r * r); nlinarith,
        by omega, by omega, by omega⟩

lemma threeDMToThreePart_item_by_tag {I : ThreeDMInstance} (hI : I.IsValid)
    {x : Fin (threeDMToThreePart I).items.length} {t s l e bt : ℕ}
    (hx : (threeDMToThreePart I).items[x] = pack3Part I.numElts I.triples.length t s l e bt)
    (hs' : s ≤ 4 * I.triples.length * I.triples.length) (hl' : l ≤ 4 * I.triples.length)
    (he' : e ≤ 2 * I.numElts) (hb' : bt ≤ 4) :
    let q := I.numElts
    let K := I.triples.length
    (t = 342 → ∃ i < q, ∃ bit : Fin 2, s = 2 * K * K ∧ l = 2 * K ∧ e = q + i ∧ bt = 2 - bit.1) ∧
    (t = 308 → ∃ i < q, ∃ bit : Fin 2, s = 2 * K * K ∧ l = 2 * K ∧ e = q + i ∧ bt = 2 - bit.1) ∧
    (t = 330 → ∃ i < q, ∃ bit : Fin 2, s = 2 * K * K ∧ l = 2 * K ∧ e = q + i ∧
      bt = 2 + 2 * bit.1) ∧
    (t = 312 → ∃ r : Fin K, s = 2 * K * K - r.1 * r.1 ∧ l = 2 * K - r.1 ∧ e = q - I.triples[r].1 ∧
      bt = 2) ∧
    (t = 343 → ∃ r : Fin K, s = 2 * K * K - r.1 * r.1 ∧ l = 2 * K - r.1 ∧
      e = q - I.triples[r].2.1 ∧ bt = 2) ∧
    (t = 303 → ∃ r : Fin K, s = 2 * K * K + 2 * r.1 * r.1 ∧ l = 2 * K + 2 * r.1 ∧
      e = q - I.triples[r].2.2 ∧ bt = 2) ∧
    (t = 315 → ∃ r : Fin K, ∃ bit : Fin 2, s = 2 * K * K + r.1 * r.1 ∧ l = 2 * K + r.1 ∧ e = q ∧
      bt = 2 + bit.1) ∧
    (t = 318 → ∃ r : Fin K, ∃ bit : Fin 2, s = 2 * K * K + r.1 * r.1 ∧ l = 2 * K + r.1 ∧ e = q ∧
      bt = 2 + bit.1) ∧
    (t = 336 → ∃ r : Fin K, ∃ bit : Fin 2, s = 2 * K * K - 2 * r.1 * r.1 ∧ l = 2 * K - 2 * r.1 ∧
      e = q ∧ bt = 2 - 2 * bit.1) := by
  set q := I.numElts
  set K := I.triples.length
  have hKpos : 1 ≤ K := by
    have h0 := (hI.2.2 0 hI.1).1
    have hle := List.length_filter_le (fun t : ℕ × ℕ × ℕ => decide (t.1 = 0)) I.triples
    omega
  have hmem : (threeDMToThreePart I).items[x] ∈ (threeDMToThreePart I).items := List.getElem_mem x.2
  rw [hx] at hmem
  clear hx
  simp only [threeDMToThreePart, List.mem_append] at hmem
  have hpeq := fun {t' s' l' e' b'} (hs2 : s' < 16 * K * K + 1) (hl2 : l' < 16 * K + 1)
      (he2 : e' < 8 * q + 1) (hb2 : b' < 16)
      (heq : pack3Part q K t s l e bt = pack3Part q K t' s' l' e' b') =>
    (pack3Part_eq_iff (by omega) hb2 (by omega) he2 (by omega) hl2 (by nlinarith only [hs'])
        hs2).mp heq
  have hs_2K : 2 * K * K < 16 * K * K + 1 := by nlinarith only [hKpos]
  have hl_2K : 2 * K < 16 * K + 1 := by omega
  have hq_8 : q < 8 * q + 1 := by omega
  have hb0 : 0 < 16 := by decide
  have hb1 : 1 < 16 := by decide
  have hb2 : 2 < 16 := by decide
  have hb3 : 3 < 16 := by decide
  have hb4 : 4 < 16 := by decide
  rcases hmem with he_mem | ht_mem
  · simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_cons,
      List.mem_replicate] at he_mem
    rcases he_mem with ⟨i, hi, hrest⟩
    have hqi : q + i < 8 * q + 1 := by omega
    rcases hrest with ((heq | ⟨_, heq⟩) | (heq | ⟨_, heq⟩)) | (heq | ⟨_, heq⟩)
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_2K hl_2K hqi hb1 heq
      exact ⟨fun _ => ⟨i, hi, ⟨1, by decide⟩, rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_2K hl_2K hqi hb2 heq
      exact ⟨fun _ => ⟨i, hi, ⟨0, by decide⟩, rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_2K hl_2K hqi hb1 heq
      exact ⟨fun h => absurd h (by decide), fun _ => ⟨i, hi, ⟨1, by decide⟩, rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_2K hl_2K hqi hb2 heq
      exact ⟨fun h => absurd h (by decide), fun _ => ⟨i, hi, ⟨0, by decide⟩, rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_2K hl_2K hqi hb4 heq
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨i, hi, ⟨1, by decide⟩, rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_2K hl_2K hqi hb2 heq
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨i, hi, ⟨0, by decide⟩, rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at ht_mem
    rcases ht_mem with ⟨r, hr, hrest⟩
    have hrK : r < K := hr
    have hs_sub1 : 2 * K * K - r * r < 16 * K * K + 1 := (Nat.sub_le _ _).trans_lt hs_2K
    have hs_sub2 : 2 * K * K - 2 * r * r < 16 * K * K + 1 := (Nat.sub_le _ _).trans_lt hs_2K
    have hs_add1 : 2 * K * K + r * r < 16 * K * K + 1 := by nlinarith only [hrK, hKpos]
    have hs_add2 : 2 * K * K + 2 * r * r < 16 * K * K + 1 := by nlinarith only [hrK, hKpos]
    have hl_sub1 : 2 * K - r < 16 * K + 1 := by omega
    have hl_sub2 : 2 * K - 2 * r < 16 * K + 1 := by omega
    have hl_add1 : 2 * K + r < 16 * K + 1 := by omega
    have hl_add2 : 2 * K + 2 * r < 16 * K + 1 := by omega
    have he_sub1 : q - (I.triples.getD r (0, 0, 0)).1 < 8 * q + 1 := by omega
    have he_sub2 : q - (I.triples.getD r (0, 0, 0)).2.1 < 8 * q + 1 := by omega
    have he_sub3 : q - (I.triples.getD r (0, 0, 0)).2.2 < 8 * q + 1 := by omega
    rcases hrest with heq | heq | heq | heq | heq | heq | heq | heq | heq
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_sub1 hl_sub1 he_sub1 hb2 heq
      rw [List.getD_eq_getElem _ _ hr]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide),
        fun _ => ⟨⟨r, hr⟩, rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide),
          fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_sub1 hl_sub1 he_sub2 hb2 heq
      rw [List.getD_eq_getElem _ _ hr]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨⟨r, hr⟩, rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_add2 hl_add2 he_sub3 hb2 heq
      rw [List.getD_eq_getElem _ _ hr]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => ⟨⟨r, hr⟩, rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_add1 hl_add1 hq_8 hb2 heq
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨⟨r, hr⟩, ⟨0, by decide⟩, rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_add1 hl_add1 hq_8 hb3 heq
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨⟨r, hr⟩, ⟨1, by decide⟩, rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_add1 hl_add1 hq_8 hb2 heq
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide),
        fun _ => ⟨⟨r, hr⟩, ⟨0, by decide⟩, rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_add1 hl_add1 hq_8 hb3 heq
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide),
        fun _ => ⟨⟨r, hr⟩, ⟨1, by decide⟩, rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_sub2 hl_sub2 hq_8 hb2 heq
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨⟨r, hr⟩, ⟨0, by decide⟩, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hpeq hs_sub2 hl_sub2 hq_8 hb0 heq
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => ⟨⟨r, hr⟩, ⟨1, by decide⟩, rfl, rfl, rfl, rfl⟩⟩

lemma bin_solve_W {I : ThreeDMInstance} (hI : I.IsValid)
    {u v w : Fin (threeDMToThreePart I).items.length}
    {su lu eu bu sv lv ev bv sw lw ew bw : ℕ}
    (hu : (threeDMToThreePart I).items[u] = pack3Part I.numElts I.triples.length 342 su lu eu bu)
    (hv : (threeDMToThreePart I).items[v] = pack3Part I.numElts I.triples.length 312 sv lv ev bv)
    (hw : (threeDMToThreePart I).items[w] = pack3Part I.numElts I.triples.length 315 sw lw ew bw)
    (hsu : su ≤ 4 * I.triples.length * I.triples.length) (hlu : lu ≤ 4 * I.triples.length)
    (heu : eu ≤ 2 * I.numElts) (hbu : bu ≤ 4)
    (hsv : sv ≤ 4 * I.triples.length * I.triples.length) (hlv : lv ≤ 4 * I.triples.length)
    (hev : ev ≤ 2 * I.numElts) (hbv : bv ≤ 4)
    (hsw : sw ≤ 4 * I.triples.length * I.triples.length) (hlw : lw ≤ 4 * I.triples.length)
    (hew : ew ≤ 2 * I.numElts) (hbw : bw ≤ 4)
    (hls : lu + lv + lw = 6 * I.triples.length)
    (hes : eu + ev + ew = 3 * I.numElts) (hbs : bu + bv + bw = 6) :
    ∃ (r : Fin I.triples.length) (bit : Fin 2),
      (threeDMToThreePart I).items[u] = pack3Part I.numElts I.triples.length 342
        (2 * I.triples.length * I.triples.length) (2 * I.triples.length)
        (I.numElts + I.triples[r].1) (2 - bit.1) ∧
      (threeDMToThreePart I).items[v] = pack3Part I.numElts I.triples.length 312
        (2 * I.triples.length * I.triples.length - r.1 * r.1) (2 * I.triples.length - r.1)
        (I.numElts - I.triples[r].1) 2 ∧
      (threeDMToThreePart I).items[w] = pack3Part I.numElts I.triples.length 315
        (2 * I.triples.length * I.triples.length + r.1 * r.1) (2 * I.triples.length + r.1)
        I.numElts (2 + bit.1) := by
  obtain ⟨i, _, bU, rfl, rfl, heu_eq, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hu hsu hlu heu hbu).1 rfl
  obtain ⟨r, rfl, rfl, hev_eq, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hv hsv hlv hev hbv).2.2.2.1 rfl
  obtain ⟨r', bW, rfl, rfl, hew_eq, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hw hsw hlw hew hbw).2.2.2.2.2.2.1 rfl
  have htr := (hI.2.1 _ (List.getElem_mem r.2)).1
  have hr_eq : r' = r := Fin.ext (by omega)
  have hi_eq : i = I.triples[r].1 := by omega
  have hb_eq : bW = bU := Fin.ext (by omega)
  rw [heu_eq, hi_eq] at hu; rw [hev_eq] at hv; rw [hew_eq, hr_eq, hb_eq] at hw
  exact ⟨r, bU, hu, hv, hw⟩

lemma bin_solve_X {I : ThreeDMInstance} (hI : I.IsValid)
    {u v w : Fin (threeDMToThreePart I).items.length}
    {su lu eu bu sv lv ev bv sw lw ew bw : ℕ}
    (hu : (threeDMToThreePart I).items[u] = pack3Part I.numElts I.triples.length 308 su lu eu bu)
    (hv : (threeDMToThreePart I).items[v] = pack3Part I.numElts I.triples.length 343 sv lv ev bv)
    (hw : (threeDMToThreePart I).items[w] = pack3Part I.numElts I.triples.length 318 sw lw ew bw)
    (hsu : su ≤ 4 * I.triples.length * I.triples.length) (hlu : lu ≤ 4 * I.triples.length)
    (heu : eu ≤ 2 * I.numElts) (hbu : bu ≤ 4)
    (hsv : sv ≤ 4 * I.triples.length * I.triples.length) (hlv : lv ≤ 4 * I.triples.length)
    (hev : ev ≤ 2 * I.numElts) (hbv : bv ≤ 4)
    (hsw : sw ≤ 4 * I.triples.length * I.triples.length) (hlw : lw ≤ 4 * I.triples.length)
    (hew : ew ≤ 2 * I.numElts) (hbw : bw ≤ 4)
    (hls : lu + lv + lw = 6 * I.triples.length)
    (hes : eu + ev + ew = 3 * I.numElts) (hbs : bu + bv + bw = 6) :
    ∃ (r : Fin I.triples.length) (bit : Fin 2),
      (threeDMToThreePart I).items[u] = pack3Part I.numElts I.triples.length 308
        (2 * I.triples.length * I.triples.length) (2 * I.triples.length)
        (I.numElts + I.triples[r].2.1) (2 - bit.1) ∧
      (threeDMToThreePart I).items[v] = pack3Part I.numElts I.triples.length 343
        (2 * I.triples.length * I.triples.length - r.1 * r.1) (2 * I.triples.length - r.1)
        (I.numElts - I.triples[r].2.1) 2 ∧
      (threeDMToThreePart I).items[w] = pack3Part I.numElts I.triples.length 318
        (2 * I.triples.length * I.triples.length + r.1 * r.1) (2 * I.triples.length + r.1)
        I.numElts (2 + bit.1) := by
  obtain ⟨i, _, bU, rfl, rfl, heu_eq, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hu hsu hlu heu hbu).2.1 rfl
  obtain ⟨r, rfl, rfl, hev_eq, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hv hsv hlv hev hbv).2.2.2.2.1 rfl
  obtain ⟨r', bW, rfl, rfl, hew_eq, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hw hsw hlw hew hbw).2.2.2.2.2.2.2.1 rfl
  have htr := (hI.2.1 _ (List.getElem_mem r.2)).2.1
  have hr_eq : r' = r := Fin.ext (by omega)
  have hi_eq : i = I.triples[r].2.1 := by omega
  have hb_eq : bW = bU := Fin.ext (by omega)
  rw [heu_eq, hi_eq] at hu; rw [hev_eq] at hv; rw [hew_eq, hr_eq, hb_eq] at hw
  exact ⟨r, bU, hu, hv, hw⟩

lemma bin_solve_Y {I : ThreeDMInstance} (hI : I.IsValid)
    {u v w : Fin (threeDMToThreePart I).items.length}
    {su lu eu bu sv lv ev bv sw lw ew bw : ℕ}
    (hu : (threeDMToThreePart I).items[u] = pack3Part I.numElts I.triples.length 330 su lu eu bu)
    (hv : (threeDMToThreePart I).items[v] = pack3Part I.numElts I.triples.length 303 sv lv ev bv)
    (hw : (threeDMToThreePart I).items[w] = pack3Part I.numElts I.triples.length 336 sw lw ew bw)
    (hsu : su ≤ 4 * I.triples.length * I.triples.length) (hlu : lu ≤ 4 * I.triples.length)
    (heu : eu ≤ 2 * I.numElts) (hbu : bu ≤ 4)
    (hsv : sv ≤ 4 * I.triples.length * I.triples.length) (hlv : lv ≤ 4 * I.triples.length)
    (hev : ev ≤ 2 * I.numElts) (hbv : bv ≤ 4)
    (hsw : sw ≤ 4 * I.triples.length * I.triples.length) (hlw : lw ≤ 4 * I.triples.length)
    (hew : ew ≤ 2 * I.numElts) (hbw : bw ≤ 4)
    (hls : lu + lv + lw = 6 * I.triples.length)
    (hes : eu + ev + ew = 3 * I.numElts) (hbs : bu + bv + bw = 6) :
    ∃ (r : Fin I.triples.length) (bit : Fin 2),
      (threeDMToThreePart I).items[u] = pack3Part I.numElts I.triples.length 330
        (2 * I.triples.length * I.triples.length) (2 * I.triples.length)
        (I.numElts + I.triples[r].2.2) (2 + 2 * bit.1) ∧
      (threeDMToThreePart I).items[v] = pack3Part I.numElts I.triples.length 303
        (2 * I.triples.length * I.triples.length + 2 * r.1 * r.1) (2 * I.triples.length + 2 * r.1)
        (I.numElts - I.triples[r].2.2) 2 ∧
      (threeDMToThreePart I).items[w] = pack3Part I.numElts I.triples.length 336
        (2 * I.triples.length * I.triples.length - 2 * r.1 * r.1) (2 * I.triples.length - 2 * r.1)
        I.numElts (2 - 2 * bit.1) := by
  obtain ⟨i, _, bU, rfl, rfl, heu_eq, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hu hsu hlu heu hbu).2.2.1 rfl
  obtain ⟨r, rfl, rfl, hev_eq, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hv hsv hlv hev hbv).2.2.2.2.2.1 rfl
  obtain ⟨r', bW, rfl, rfl, hew_eq, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hw hsw hlw hew hbw).2.2.2.2.2.2.2.2 rfl
  have htr := (hI.2.1 _ (List.getElem_mem r.2)).2.2
  have hr_eq : r' = r := Fin.ext (by omega)
  have hi_eq : i = I.triples[r].2.2 := by omega
  have hb_eq : bW = bU := Fin.ext (by omega)
  rw [heu_eq, hi_eq] at hu; rw [hev_eq] at hv; rw [hew_eq, hr_eq, hb_eq] at hw
  exact ⟨r, bU, hu, hv, hw⟩

lemma bin_solve_T {I : ThreeDMInstance} (hI : I.IsValid)
    {u v w : Fin (threeDMToThreePart I).items.length}
    {su lu eu bu sv lv ev bv sw lw ew bw : ℕ}
    (hu : (threeDMToThreePart I).items[u] = pack3Part I.numElts I.triples.length 315 su lu eu bu)
    (hv : (threeDMToThreePart I).items[v] = pack3Part I.numElts I.triples.length 318 sv lv ev bv)
    (hw : (threeDMToThreePart I).items[w] = pack3Part I.numElts I.triples.length 336 sw lw ew bw)
    (hsu : su ≤ 4 * I.triples.length * I.triples.length) (hlu : lu ≤ 4 * I.triples.length)
    (heu : eu ≤ 2 * I.numElts) (hbu : bu ≤ 4)
    (hsv : sv ≤ 4 * I.triples.length * I.triples.length) (hlv : lv ≤ 4 * I.triples.length)
    (hev : ev ≤ 2 * I.numElts) (hbv : bv ≤ 4)
    (hsw : sw ≤ 4 * I.triples.length * I.triples.length) (hlw : lw ≤ 4 * I.triples.length)
    (hew : ew ≤ 2 * I.numElts) (hbw : bw ≤ 4)
    (hss : su + sv + sw = 6 * I.triples.length * I.triples.length)
    (hls : lu + lv + lw = 6 * I.triples.length) (hbs : bu + bv + bw = 6) :
    ∃ (r : Fin I.triples.length) (bit : Fin 2),
      (threeDMToThreePart I).items[u] = pack3Part I.numElts I.triples.length 315
        (2 * I.triples.length * I.triples.length + r.1 * r.1) (2 * I.triples.length + r.1)
        I.numElts (2 + bit.1) ∧
      (threeDMToThreePart I).items[v] = pack3Part I.numElts I.triples.length 318
        (2 * I.triples.length * I.triples.length + r.1 * r.1) (2 * I.triples.length + r.1)
        I.numElts (2 + bit.1) ∧
      (threeDMToThreePart I).items[w] = pack3Part I.numElts I.triples.length 336
        (2 * I.triples.length * I.triples.length - 2 * r.1 * r.1) (2 * I.triples.length - 2 * r.1)
        I.numElts (2 - 2 * bit.1) := by
  have hKpos : 1 ≤ I.triples.length := by
    have h0 := (hI.2.2 0 hI.1).1
    have hle := List.length_filter_le (fun t : ℕ × ℕ × ℕ => decide (t.1 = 0)) I.triples
    omega
  obtain ⟨r0, c0, rfl, rfl, rfl, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hu hsu hlu heu hbu).2.2.2.2.2.2.1 rfl
  obtain ⟨r1, c1, rfl, rfl, rfl, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hv hsv hlv hev hbv).2.2.2.2.2.2.2.1 rfl
  obtain ⟨r2, c2, rfl, rfl, rfl, rfl⟩ :=
    (threeDMToThreePart_item_by_tag hI hw hsw hlw hew hbw).2.2.2.2.2.2.2.2 rfl
  have h2r2 : 2 * r2.1 ≤ 2 * I.triples.length := by omega
  have h2r2sq : 2 * r2.1 * r2.1 ≤ 2 * I.triples.length * I.triples.length := by
    nlinarith only [r2.2, hKpos]
  have hlin : r0.1 + r1.1 = 2 * r2.1 := by omega
  have hsq : r0.1 * r0.1 + r1.1 * r1.1 = 2 * (r2.1 * r2.1) := by
    have hss' := hss
    zify [h2r2sq] at hss'
    linarith
  obtain ⟨h02, h12⟩ := quad_align hlin hsq
  have hr0 : r0 = r2 := Fin.ext h02
  have hr1 : r1 = r2 := Fin.ext h12
  have hc0 : c0 = c2 := Fin.ext (by omega)
  have hc1 : c1 = c2 := Fin.ext (by omega)
  rw [hr0, hc0] at hu; rw [hr1, hc1] at hv
  exact ⟨r2, c2, hu, hv, hw⟩

private lemma perm6_select {α : Type*} (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P : α → α → α → Prop)
    (h6 : P a b c ∨ P a c b ∨ P b a c ∨ P c a b ∨ P b c a ∨ P c b a) :
    ∃ u v w : α,
      (∀ {β : Type*} [DecidableEq β] (f : α → β), ({f a, f b, f c} : Finset β) = {f u, f v, f w}) ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (∀ (g : α → ℕ), g u + g v + g w = g a + g b + g c) ∧
      (∀ (Q : α → Prop), Q a → Q b → Q c → Q u ∧ Q v ∧ Q w) ∧
      P u v w := by
  rcases h6 with h | h | h | h | h | h
  · exact ⟨a, b, c, fun _ => rfl, hab, hac, hbc, fun _ => rfl,
      fun _ ha hb hc => ⟨ha, hb, hc⟩, h⟩
  · exact ⟨a, c, b, fun f => by ext x; simp; tauto, hac, hab, hbc.symm, fun g => by omega,
      fun _ ha hb hc => ⟨ha, hc, hb⟩, h⟩
  · exact ⟨b, a, c, fun f => by ext x; simp; tauto, hab.symm, hbc, hac, fun g => by omega,
      fun _ ha hb hc => ⟨hb, ha, hc⟩, h⟩
  · exact ⟨c, a, b, fun f => by ext x; simp; tauto, hac.symm, hbc.symm, hab, fun g => by omega,
      fun _ ha hb hc => ⟨hc, ha, hb⟩, h⟩
  · exact ⟨b, c, a, fun f => by ext x; simp; tauto, hbc, hab.symm, hac.symm, fun g => by omega,
      fun _ ha hb hc => ⟨hb, hc, ha⟩, h⟩
  · exact ⟨c, b, a, fun f => by ext x; simp; tauto, hbc.symm, hac.symm, hab.symm, fun g => by omega,
      fun _ ha hb hc => ⟨hc, hb, ha⟩, h⟩

lemma threeDMToThreePart_bin_shape {I : ThreeDMInstance} (hI : I.IsValid)
    {m : ℕ} (hlen3 : (threeDMToThreePart I).items.length = 3 * m)
    {assign : Fin (threeDMToThreePart I).items.length → Fin m}
    (hassign : ∀ b : Fin m,
      (Finset.univ.filter fun i => assign i = b).card = 3 ∧
      (∑ i ∈ Finset.univ.filter fun i => assign i = b,
        (threeDMToThreePart I).items[i]) = (threeDMToThreePart I).target) :
    ∀ bin : Fin m,
      ∃ i₁ i₂ i₃ : Fin (threeDMToThreePart I).items.length,
        Finset.univ.filter (fun i => assign i = bin) = {i₁, i₂, i₃} ∧
        i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
        ((∃ (r : Fin I.triples.length) (b : Fin 2),
            (threeDMToThreePart I).items[i₁] =
              pack3Part I.numElts I.triples.length 342 (2 * I.triples.length * I.triples.length)
                (2 * I.triples.length) (I.numElts + I.triples[r].1) (2 - b.1) ∧
            (threeDMToThreePart I).items[i₂] =
              pack3Part I.numElts I.triples.length 312
                (2 * I.triples.length * I.triples.length - r.1 * r.1)
                (2 * I.triples.length - r.1) (I.numElts - I.triples[r].1) 2 ∧
            (threeDMToThreePart I).items[i₃] =
              pack3Part I.numElts I.triples.length 315
                (2 * I.triples.length * I.triples.length + r.1 * r.1)
                (2 * I.triples.length + r.1) I.numElts (2 + b.1)) ∨
         (∃ (r : Fin I.triples.length) (b : Fin 2),
            (threeDMToThreePart I).items[i₁] =
              pack3Part I.numElts I.triples.length 308 (2 * I.triples.length * I.triples.length)
                (2 * I.triples.length) (I.numElts + I.triples[r].2.1) (2 - b.1) ∧
            (threeDMToThreePart I).items[i₂] =
              pack3Part I.numElts I.triples.length 343
                (2 * I.triples.length * I.triples.length - r.1 * r.1)
                (2 * I.triples.length - r.1) (I.numElts - I.triples[r].2.1) 2 ∧
            (threeDMToThreePart I).items[i₃] =
              pack3Part I.numElts I.triples.length 318
                (2 * I.triples.length * I.triples.length + r.1 * r.1)
                (2 * I.triples.length + r.1) I.numElts (2 + b.1)) ∨
         (∃ (r : Fin I.triples.length) (b : Fin 2),
            (threeDMToThreePart I).items[i₁] =
              pack3Part I.numElts I.triples.length 330 (2 * I.triples.length * I.triples.length)
                (2 * I.triples.length) (I.numElts + I.triples[r].2.2) (2 + 2 * b.1) ∧
            (threeDMToThreePart I).items[i₂] =
              pack3Part I.numElts I.triples.length 303
                (2 * I.triples.length * I.triples.length + 2 * r.1 * r.1)
                (2 * I.triples.length + 2 * r.1) (I.numElts - I.triples[r].2.2) 2 ∧
            (threeDMToThreePart I).items[i₃] =
              pack3Part I.numElts I.triples.length 336
                (2 * I.triples.length * I.triples.length - 2 * r.1 * r.1)
                (2 * I.triples.length - 2 * r.1) I.numElts (2 - 2 * b.1)) ∨
         (∃ (r : Fin I.triples.length) (b : Fin 2),
            (threeDMToThreePart I).items[i₁] =
              pack3Part I.numElts I.triples.length 315
                (2 * I.triples.length * I.triples.length + r.1 * r.1)
                (2 * I.triples.length + r.1) I.numElts (2 + b.1) ∧
            (threeDMToThreePart I).items[i₂] =
              pack3Part I.numElts I.triples.length 318
                (2 * I.triples.length * I.triples.length + r.1 * r.1)
                (2 * I.triples.length + r.1) I.numElts (2 + b.1) ∧
            (threeDMToThreePart I).items[i₃] =
              pack3Part I.numElts I.triples.length 336
                (2 * I.triples.length * I.triples.length - 2 * r.1 * r.1)
                (2 * I.triples.length - 2 * r.1) I.numElts (2 - 2 * b.1))) := by
  set q := I.numElts
  set K := I.triples.length
  have hKpos : 1 ≤ K := by
    have h0 := (hI.2.2 0 hI.1).1
    have hle := List.length_filter_le (fun t : ℕ × ℕ × ℕ => decide (t.1 = 0)) I.triples
    omega
  obtain ⟨hPlen, hPbounds⟩ := threeDMToThreePart_len_and_bounds hI
  have hm4K : m = 4 * K := by omega
  have hdecomp := threeDMToThreePart_decomp hI
  intro bin
  obtain ⟨hcard3, hsumB⟩ := hassign bin
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcard3
  rw [hset, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton] at hsumB
  obtain ⟨t₁, s₁, l₁, e₁, b₁, ha_eq, ht₁, hs₁, hl₁, he₁, hb₁⟩ := hdecomp _ (List.getElem_mem a.2)
  obtain ⟨t₂, s₂, l₂, e₂, b₂, hb_eq, ht₂, hs₂, hl₂, he₂, hb₂⟩ := hdecomp _ (List.getElem_mem b.2)
  obtain ⟨t₃, s₃, l₃, e₃, b₃, hc_eq, ht₃, hs₃, hl₃, he₃, hb₃⟩ := hdecomp _ (List.getElem_mem c.2)
  dsimp only [Fin.getElem_fin] at hsumB
  rw [ha_eq, hb_eq, hc_eq] at hsumB
  have hsumB' :
      pack3Part q K t₁ s₁ l₁ e₁ b₁ + pack3Part q K t₂ s₂ l₂ e₂ b₂ + pack3Part q K t₃ s₃ l₃ e₃ b₃ =
        pack3Part q K 969 (6 * K * K) (6 * K) (3 * q) 6 := by
    have : (threeDMToThreePart I).target = pack3Part q K 969 (6 * K * K) (6 * K) (3 * q) 6 := rfl
    rw [← this]; linarith
  have hdigits := (pack3Part_add3_eq_iff (q := q) (K := K)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by nlinarith only [hs₁, hs₂, hs₃, hKpos])
    (by nlinarith only [hKpos])).mp hsumB'
  rcases hdigits with ⟨htsum, hssum, hlsum, hesum, hbsum⟩
  have hcls := tag_triple_classify t₁ ht₁ t₂ ht₂ t₃ ht₃ htsum
  let idxF : Fin 3 → Fin (threeDMToThreePart I).items.length :=
    fun k => match k with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
  let tF : Fin 3 → ℕ := fun k => match k with | ⟨0, _⟩ => t₁ | ⟨1, _⟩ => t₂ | ⟨2, _⟩ => t₃
  let sF : Fin 3 → ℕ := fun k => match k with | ⟨0, _⟩ => s₁ | ⟨1, _⟩ => s₂ | ⟨2, _⟩ => s₃
  let lF : Fin 3 → ℕ := fun k => match k with | ⟨0, _⟩ => l₁ | ⟨1, _⟩ => l₂ | ⟨2, _⟩ => l₃
  let eF : Fin 3 → ℕ := fun k => match k with | ⟨0, _⟩ => e₁ | ⟨1, _⟩ => e₂ | ⟨2, _⟩ => e₃
  let bF : Fin 3 → ℕ := fun k => match k with | ⟨0, _⟩ => b₁ | ⟨1, _⟩ => b₂ | ⟨2, _⟩ => b₃
  let P3 : Fin 3 → Fin 3 → Fin 3 → Prop := fun x y z =>
    (tF x = 315 ∧ tF y = 318 ∧ tF z = 336) ∨ (tF x = 342 ∧ tF y = 312 ∧ tF z = 315) ∨
    (tF x = 308 ∧ tF y = 343 ∧ tF z = 318) ∨ (tF x = 330 ∧ tF y = 303 ∧ tF z = 336)
  have h6 : P3 0 1 2 ∨ P3 0 2 1 ∨ P3 1 0 2 ∨ P3 2 0 1 ∨ P3 1 2 0 ∨ P3 2 1 0 := by
    rcases hcls with h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (Or.inl ⟨h.1, h.2.1, h.2.2⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨h.1, h.2.2, h.2.1⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h.2.1, h.1, h.2.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h.2.2, h.1, h.2.1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h.2.1, h.2.2, h.1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.2, h.2.1, h.1⟩)))))
    · exact Or.inl (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2⟩))
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h.1, h.2.2, h.2.1⟩)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨h.2.2, h.1, h.2.1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨h.2.1, h.2.2, h.1⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.2, h.2.1, h.1⟩))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2⟩)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.2, h.2.1⟩))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨h.2.2, h.1, h.2.1⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
        ⟨h.2.1, h.2.2, h.1⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h.2.2, h.2.1, h.1⟩)))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2⟩)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨h.1, h.2.2, h.2.1⟩))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨h.2.2, h.1, h.2.1⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr
        ⟨h.2.1, h.2.2, h.1⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨h.2.2, h.2.1, h.1⟩)))))))
  obtain ⟨u, v, w, hperm, huv, huw, hvw, hsum3, hall3, hP3⟩ :=
    perm6_select (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) P3 h6
  have hidx_inj : Function.Injective idxF := by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd hxy hab
    · exact absurd hxy hac
    · exact absurd hxy.symm hab
    · rfl
    · exact absurd hxy hbc
    · exact absurd hxy.symm hac
    · exact absurd hxy.symm hbc
    · rfl
  have hset' : Finset.univ.filter (fun i => assign i = bin) = {idxF u, idxF v, idxF w} :=
    hset.trans (hperm idxF)
  have hne1 : idxF u ≠ idxF v := fun h => huv (hidx_inj h)
  have hne2 : idxF u ≠ idxF w := fun h => huw (hidx_inj h)
  have hne3 : idxF v ≠ idxF w := fun h => hvw (hidx_inj h)
  have hpack := hall3 (fun k => (threeDMToThreePart I).items[idxF k] =
    pack3Part q K (tF k) (sF k) (lF k) (eF k) (bF k)) ha_eq hb_eq hc_eq
  have hsB := hall3 (fun k => sF k ≤ 4 * K * K) hs₁ hs₂ hs₃
  have hlB := hall3 (fun k => lF k ≤ 4 * K) hl₁ hl₂ hl₃
  have heB := hall3 (fun k => eF k ≤ 2 * q) he₁ he₂ he₃
  have hbB := hall3 (fun k => bF k ≤ 4) hb₁ hb₂ hb₃
  have hss : sF u + sF v + sF w = 6 * K * K := (hsum3 sF).trans hssum
  have hls : lF u + lF v + lF w = 6 * K := (hsum3 lF).trans hlsum
  have hes : eF u + eF v + eF w = 3 * q := (hsum3 eF).trans hesum
  have hbs : bF u + bF v + bF w = 6 := (hsum3 bF).trans hbsum
  rcases hP3 with ⟨htu, htv, htw⟩ | ⟨htu, htv, htw⟩ | ⟨htu, htv, htw⟩ | ⟨htu, htv, htw⟩
  · exact ⟨idxF u, idxF v, idxF w, hset', hne1, hne2, hne3, Or.inr (Or.inr (Or.inr
      (bin_solve_T hI (by rw [← htu]; exact hpack.1) (by rw [← htv]; exact hpack.2.1)
        (by rw [← htw]; exact hpack.2.2) hsB.1 hlB.1 heB.1 hbB.1
        hsB.2.1 hlB.2.1 heB.2.1 hbB.2.1 hsB.2.2 hlB.2.2 heB.2.2 hbB.2.2 hss hls hbs)))⟩
  · exact ⟨idxF u, idxF v, idxF w, hset', hne1, hne2, hne3, Or.inl
      (bin_solve_W hI (by rw [← htu]; exact hpack.1) (by rw [← htv]; exact hpack.2.1)
        (by rw [← htw]; exact hpack.2.2) hsB.1 hlB.1 heB.1 hbB.1
        hsB.2.1 hlB.2.1 heB.2.1 hbB.2.1 hsB.2.2 hlB.2.2 heB.2.2 hbB.2.2 hls hes hbs)⟩
  · exact ⟨idxF u, idxF v, idxF w, hset', hne1, hne2, hne3, Or.inr (Or.inl
      (bin_solve_X hI (by rw [← htu]; exact hpack.1) (by rw [← htv]; exact hpack.2.1)
        (by rw [← htw]; exact hpack.2.2) hsB.1 hlB.1 heB.1 hbB.1
        hsB.2.1 hlB.2.1 heB.2.1 hbB.2.1 hsB.2.2 hlB.2.2 heB.2.2 hbB.2.2 hls hes hbs))⟩
  · exact ⟨idxF u, idxF v, idxF w, hset', hne1, hne2, hne3, Or.inr (Or.inr (Or.inl
      (bin_solve_Y hI (by rw [← htu]; exact hpack.1) (by rw [← htv]; exact hpack.2.1)
        (by rw [← htw]; exact hpack.2.2) hsB.1 hlB.1 heB.1 hbB.1
        hsB.2.1 hlB.2.1 heB.2.1 hbB.2.1 hsB.2.2 hlB.2.2 heB.2.2 hbB.2.2 hls hes hbs)))⟩

lemma threeDMToThreePart_count_in_P (P : ThreePartitionInstance) (x : ℕ) :
    (Finset.univ.filter fun idx : Fin P.items.length => P.items[idx] = x).card =
      P.items.count x := by
  have : (Finset.univ.filter fun idx : Fin P.items.length => P.items[idx] = x).card =
      (List.finRange P.items.length |>.filter fun idx => decide (P.items[idx] = x)).length := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange _))]
    congr 1; ext idx; simp
  rw [this, List.count_eq_countP, List.countP_eq_length_filter]
  have hmap : (List.finRange P.items.length).map (fun idx => P.items[idx]) = P.items :=
    List.map_getElem_finRange P.items
  conv_rhs => rw [← hmap, List.filter_map, List.length_map]
  rfl

lemma count_flatMap {α : Type} (l : List α) (f : α → List ℕ) (x : ℕ) :
    (l.flatMap f).count x = (l.map fun a => (f a).count x).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.count_append, ih]

private lemma list_sum_range_nat_defs (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma count_tripleItems_eq_zero_of_tag {I : ThreeDMInstance} (hI : I.IsValid)
    {tag i b : ℕ} (ht : tag ≠ 312 ∧ tag ≠ 343 ∧ tag ≠ 303 ∧ tag ≠ 315 ∧ tag ≠ 318 ∧ tag ≠ 336)
    (hi : i < I.numElts) (hb : b < 16) :
    let q := I.numElts; let K := I.triples.length
    ((List.range K).map fun r =>
      ([pack3Part q K 312 (2 * K * K - r * r) (2 * K - r) (q - (I.triples.getD r (0, 0, 0)).1) 2,
        pack3Part q K 343 (2 * K * K - r * r) (2 * K - r) (q - (I.triples.getD r (0, 0, 0)).2.1) 2,
        pack3Part q K 303 (2 * K * K + 2 * r * r) (2 * K + 2 * r)
          (q - (I.triples.getD r (0, 0, 0)).2.2) 2,
        pack3Part q K 315 (2 * K * K + r * r) (2 * K + r) q 2,
        pack3Part q K 315 (2 * K * K + r * r) (2 * K + r) q 3,
        pack3Part q K 318 (2 * K * K + r * r) (2 * K + r) q 2,
        pack3Part q K 318 (2 * K * K + r * r) (2 * K + r) q 3,
        pack3Part q K 336 (2 * K * K - 2 * r * r) (2 * K - 2 * r) q 2,
        pack3Part q K 336 (2 * K * K - 2 * r * r) (2 * K - 2 * r) q 0]).count
        (pack3Part q K tag (2 * K * K) (2 * K) (q + i) b)).sum = 0 := by
  intro q K
  have hKpos : 1 ≤ K := threeDM_triples_length_pos hI
  apply List.sum_eq_zero; intro c hc
  simp only [List.mem_map, List.mem_range] at hc
  rcases hc with ⟨r, hr, rfl⟩
  have hr' : r < K := hr
  rw [List.count_eq_zero]; intro hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h <;>
    have := (pack3Part_eq_iff (q := q) (K := K) hb (by omega) (by omega) (by omega) (by omega)
      (by omega)
      (by have := Nat.sub_le (2 * K * K) (r * r)
          have := Nat.sub_le (2 * K * K) (2 * r * r); nlinarith)
      (by have := Nat.sub_le (2 * K * K) (r * r)
          have := Nat.sub_le (2 * K * K) (2 * r * r); nlinarith)).mp h <;> omega

private lemma threeDMToThreePart_count_E1 {I : ThreeDMInstance} (hI : I.IsValid)
    {tag b : ℕ} (htb : (tag = 342 ∧ b = 1) ∨ (tag = 308 ∧ b = 1) ∨ (tag = 330 ∧ b = 4))
    {i : ℕ} (hi : i < I.numElts) :
    (threeDMToThreePart I).items.count
      (pack3Part I.numElts I.triples.length tag
        (2 * I.triples.length * I.triples.length) (2 * I.triples.length)
        (I.numElts + i) b) = 1 := by
  set q := I.numElts; set K := I.triples.length; set P := threeDMToThreePart I
  have hKpos : 1 ≤ K := threeDM_triples_length_pos hI
  dsimp only [P, threeDMToThreePart]
  rw [List.count_append, count_flatMap, count_flatMap]
  have htri0 := count_tripleItems_eq_zero_of_tag hI (tag := tag) (b := b)
    (by rcases htb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) hi
    (by rcases htb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  dsimp only [q, K] at htri0 ⊢
  rw [htri0, Nat.add_zero, list_sum_range_nat_defs, Finset.sum_eq_single i]
  · simp only [List.count_append, List.count_cons, List.count_replicate]
    have hne : ∀ {t' e' b' : ℕ}, (t' ≠ tag ∨ e' ≠ q + i ∨ b' ≠ b) →
        e' < 8 * q + 1 → b' < 16 →
        pack3Part q K t' (2 * K * K) (2 * K) e' b' ≠
          pack3Part q K tag (2 * K * K) (2 * K) (q + i) b := by
      intro t' e' b' hor he' hb' heq
      have hK2 : 2 * K * K < 16 * K * K + 1 := by nlinarith only [hKpos]
      have hb16 : b < 16 := by rcases htb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      have := (pack3Part_eq_iff hb' hb16 he' (by omega) (by omega) (by omega) hK2 hK2).mp heq
      omega
    dsimp only [q, K] at hne ⊢
    rcases htb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hne (t' := 342) (e' := I.numElts + i) (b' := 2) (Or.inr (Or.inr (by omega)))
        (by omega) (by omega),
        hne (t' := 308) (e' := I.numElts + i) (b' := 1) (Or.inl (by omega)) (by omega) (by omega),
        hne (t' := 308) (e' := I.numElts + i) (b' := 2) (Or.inl (by omega)) (by omega) (by omega),
        hne (t' := 330) (e' := I.numElts + i) (b' := 4) (Or.inl (by omega)) (by omega) (by omega),
        hne (t' := 330) (e' := I.numElts + i) (b' := 2) (Or.inl (by omega)) (by omega) (by omega)]
    · simp [hne (t' := 308) (e' := I.numElts + i) (b' := 2) (Or.inr (Or.inr (by omega)))
        (by omega) (by omega),
        hne (t' := 342) (e' := I.numElts + i) (b' := 1) (Or.inl (by omega)) (by omega) (by omega),
        hne (t' := 342) (e' := I.numElts + i) (b' := 2) (Or.inl (by omega)) (by omega) (by omega),
        hne (t' := 330) (e' := I.numElts + i) (b' := 4) (Or.inl (by omega)) (by omega) (by omega),
        hne (t' := 330) (e' := I.numElts + i) (b' := 2) (Or.inl (by omega)) (by omega) (by omega)]
    · simp [hne (t' := 330) (e' := I.numElts + i) (b' := 2) (Or.inr (Or.inr (by omega)))
        (by omega) (by omega),
        hne (t' := 342) (e' := I.numElts + i) (b' := 1) (Or.inl (by omega)) (by omega) (by omega),
        hne (t' := 342) (e' := I.numElts + i) (b' := 2) (Or.inl (by omega)) (by omega) (by omega),
        hne (t' := 308) (e' := I.numElts + i) (b' := 1) (Or.inl (by omega)) (by omega) (by omega),
        hne (t' := 308) (e' := I.numElts + i) (b' := 2) (Or.inl (by omega)) (by omega) (by omega)]
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    rw [List.count_eq_zero]; intro hm
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hm
    have hK2 : 2 * K * K < 16 * K * K + 1 := by nlinarith only [hKpos]
    have hb16 : b < 16 := by rcases htb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    rcases hm with ((h | ⟨_, h⟩) | (h | ⟨_, h⟩)) | (h | ⟨_, h⟩) <;>
      have := (pack3Part_eq_iff (q := q) (K := K) hb16 (by omega) (by omega) (by omega)
        (by omega) (by omega) hK2 hK2).mp h <;> omega
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

lemma threeDMToThreePart_count_EW1 {I : ThreeDMInstance} (hI : I.IsValid) :
    ∀ i < I.numElts,
      (threeDMToThreePart I).items.count
        (pack3Part I.numElts I.triples.length 342
          (2 * I.triples.length * I.triples.length) (2 * I.triples.length)
          (I.numElts + i) 1) = 1 :=
  fun _ hi => threeDMToThreePart_count_E1 hI (Or.inl ⟨rfl, rfl⟩) hi

lemma threeDMToThreePart_count_EX1 {I : ThreeDMInstance} (hI : I.IsValid) :
    ∀ i < I.numElts,
      (threeDMToThreePart I).items.count
        (pack3Part I.numElts I.triples.length 308
          (2 * I.triples.length * I.triples.length) (2 * I.triples.length)
          (I.numElts + i) 1) = 1 :=
  fun _ hi => threeDMToThreePart_count_E1 hI (Or.inr (Or.inl ⟨rfl, rfl⟩)) hi

lemma threeDMToThreePart_count_EY1 {I : ThreeDMInstance} (hI : I.IsValid) :
    ∀ i < I.numElts,
      (threeDMToThreePart I).items.count
        (pack3Part I.numElts I.triples.length 330
          (2 * I.triples.length * I.triples.length) (2 * I.triples.length)
          (I.numElts + i) 4) = 1 :=
  fun _ hi => threeDMToThreePart_count_E1 hI (Or.inr (Or.inr ⟨rfl, rfl⟩)) hi

lemma threeDMToThreePart_count_SW {I : ThreeDMInstance} (hI : I.IsValid) :
    ∀ (r : Fin I.triples.length) (tag s l b : ℕ),
      ((tag = 315 ∧ s = 2 * I.triples.length * I.triples.length + r.1 * r.1 ∧
          l = 2 * I.triples.length + r.1 ∧ (b = 2 ∨ b = 3)) ∨
       (tag = 318 ∧ s = 2 * I.triples.length * I.triples.length + r.1 * r.1 ∧
          l = 2 * I.triples.length + r.1 ∧ (b = 2 ∨ b = 3)) ∨
       (tag = 336 ∧ s = 2 * I.triples.length * I.triples.length - 2 * r.1 * r.1 ∧
          l = 2 * I.triples.length - 2 * r.1 ∧ (b = 2 ∨ b = 0))) →
      (threeDMToThreePart I).items.count (pack3Part I.numElts I.triples.length tag s l
          I.numElts b) = 1 := by
  set q := I.numElts; set K := I.triples.length; set P := threeDMToThreePart I
  have hKpos : 1 ≤ K := threeDM_triples_length_pos hI
  have hcount_flatMap := @count_flatMap
  intro r tag s l b hspec
  have hK2 : 2 * K * K < 16 * K * K + 1 := by nlinarith only [hKpos]
  have hs_lt : s < 16 * K * K + 1 := by
    rcases hspec with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
    · nlinarith only [r.2, hKpos]
    · nlinarith only [r.2, hKpos]
    · exact (Nat.sub_le _ _).trans_lt hK2
  have hl_lt : l < 16 * K + 1 := by
    rcases hspec with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega
  have hb_lt : b < 16 := by
    rcases hspec with ⟨_, _, _, h | h⟩ | ⟨_, _, _, h | h⟩ | ⟨_, _, _, h | h⟩ <;> omega
  dsimp only [P, threeDMToThreePart]
  rw [List.count_append, hcount_flatMap, hcount_flatMap]
  have he0 : ((List.range q).map fun i =>
      ((pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 1 ::
          List.replicate ((I.triples.filter fun t => decide (t.1 = i)).length - 1)
            (pack3Part q K 342 (2 * K * K) (2 * K) (q + i) 2)) ++
        (pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 1 ::
          List.replicate ((I.triples.filter fun t => decide (t.2.1 = i)).length - 1)
            (pack3Part q K 308 (2 * K * K) (2 * K) (q + i) 2)) ++
        (pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 4 ::
          List.replicate ((I.triples.filter fun t => decide (t.2.2 = i)).length - 1)
            (pack3Part q K 330 (2 * K * K) (2 * K) (q + i) 2))).count
        (pack3Part q K tag s l q b)).sum = 0 := by
    apply List.sum_eq_zero; intro c hc
    simp only [List.mem_map, List.mem_range] at hc
    rcases hc with ⟨i, hi, rfl⟩
    rw [List.count_eq_zero]; intro hm
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hm
    have htag : tag = 315 ∨ tag = 318 ∨ tag = 336 := by
      rcases hspec with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _,
        _⟩ <;> [left; (right; left); (right; right)] <;> exact h
    have hb1 : 1 < 16 := by decide
    have hb2 : 2 < 16 := by decide
    have hb4 : 4 < 16 := by decide
    have hqi : q + i < 8 * q + 1 := by omega
    have hq8 : q < 8 * q + 1 := by omega
    have h2K16 : 2 * K < 16 * K + 1 := by omega
    clear hspec
    rcases hm with ((h | ⟨_, h⟩) | (h | ⟨_, h⟩)) | (h | ⟨_, h⟩)
    · have hq := (pack3Part_eq_iff (q := q) (K := K) hb1 hb_lt hqi hq8 h2K16 hl_lt hK2 hs_lt).mp
        h.symm
      clear h; omega
    · have hq := (pack3Part_eq_iff (q := q) (K := K) hb2 hb_lt hqi hq8 h2K16 hl_lt hK2 hs_lt).mp
        h.symm
      clear h; omega
    · have hq := (pack3Part_eq_iff (q := q) (K := K) hb1 hb_lt hqi hq8 h2K16 hl_lt hK2 hs_lt).mp
        h.symm
      clear h; omega
    · have hq := (pack3Part_eq_iff (q := q) (K := K) hb2 hb_lt hqi hq8 h2K16 hl_lt hK2 hs_lt).mp
        h.symm
      clear h; omega
    · have hq := (pack3Part_eq_iff (q := q) (K := K) hb4 hb_lt hqi hq8 h2K16 hl_lt hK2 hs_lt).mp
        h.symm
      clear h; omega
    · have hq := (pack3Part_eq_iff (q := q) (K := K) hb2 hb_lt hqi hq8 h2K16 hl_lt hK2 hs_lt).mp
        h.symm
      clear h; omega
  dsimp only [q, K] at he0
  rw [he0, Nat.zero_add]
  have hsum_r : ∀ (n : ℕ) (g : ℕ → ℕ), ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
    intro n g; induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, ih, Finset.sum_range_succ]
  rw [hsum_r, Finset.sum_eq_single r.1]
  · have hne : ∀ {t' s' l' e' b' : ℕ},
        (t' ≠ tag ∨ b' ≠ b) →
        s' < 16 * K * K + 1 → l' < 16 * K + 1 → e' < 8 * q + 1 → b' < 16 →
        (pack3Part q K t' s' l' e' b' == pack3Part q K tag s l q b) = false := by
      intro t' s' l' e' b' hor hs' hl' he' hb'
      rw [beq_eq_false_iff_ne]; intro heq
      have := (pack3Part_eq_iff hb' hb_lt he' (by omega) hl' hl_lt hs' hs_lt).mp heq
      omega
    have hs1 : 2 * K * K + r.1 * r.1 < 16 * K * K + 1 := by nlinarith [r.2]
    have hs2 : 2 * K * K + 2 * r.1 * r.1 < 16 * K * K + 1 := by nlinarith [r.2]
    have hs3 : 2 * K * K - r.1 * r.1 < 16 * K * K + 1 :=
      (Nat.sub_le _ _).trans_lt (by nlinarith)
    have hs4 : 2 * K * K - 2 * r.1 * r.1 < 16 * K * K + 1 :=
      (Nat.sub_le _ _).trans_lt (by nlinarith)
    have hcnt9 : ∀ (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ y : ℕ),
        ([x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉]).count y =
          (if x₁ == y then 1 else 0) + (if x₂ == y then 1 else 0) +
          (if x₃ == y then 1 else 0) + (if x₄ == y then 1 else 0) +
          (if x₅ == y then 1 else 0) + (if x₆ == y then 1 else 0) +
          (if x₇ == y then 1 else 0) + (if x₈ == y then 1 else 0) +
          (if x₉ == y then 1 else 0) := by
      intro x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ y
      simp only [List.count_cons, List.count_nil, beq_iff_eq]
      split_ifs <;> omega
    have hq1 : q - (I.triples.getD r.1 (0, 0, 0)).1 < 8 * q + 1 := by omega
    have hq2 : q - (I.triples.getD r.1 (0, 0, 0)).2.1 < 8 * q + 1 := by omega
    have hq3 : q - (I.triples.getD r.1 (0, 0, 0)).2.2 < 8 * q + 1 := by omega
    have hq0 : q < 8 * q + 1 := by omega
    have hl1 : 2 * K - r.1 < 16 * K + 1 := by omega
    have hl2 : 2 * K + 2 * r.1 < 16 * K + 1 := by omega
    have hl3 : 2 * K + r.1 < 16 * K + 1 := by omega
    have hl4 : 2 * K - 2 * r.1 < 16 * K + 1 := by omega
    rw [hcnt9]
    rcases hspec with ⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl, rfl | rfl⟩ |
        ⟨rfl, rfl, rfl, rfl | rfl⟩
    · rw [hne (Or.inl (by omega)) hs3 hl1 hq1 (by omega),
          hne (Or.inl (by omega)) hs3 hl1 hq2 (by omega),
          hne (Or.inl (by omega)) hs2 hl2 hq3 (by omega),
          beq_self_eq_true,
          hne (Or.inr (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs4 hl4 hq0 (by omega),
          hne (Or.inl (by omega)) hs4 hl4 hq0 (by omega)]; rfl
    · rw [hne (Or.inl (by omega)) hs3 hl1 hq1 (by omega),
          hne (Or.inl (by omega)) hs3 hl1 hq2 (by omega),
          hne (Or.inl (by omega)) hs2 hl2 hq3 (by omega),
          hne (Or.inr (by omega)) hs1 hl3 hq0 (by omega),
          beq_self_eq_true,
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs4 hl4 hq0 (by omega),
          hne (Or.inl (by omega)) hs4 hl4 hq0 (by omega)]; rfl
    · rw [hne (Or.inl (by omega)) hs3 hl1 hq1 (by omega),
          hne (Or.inl (by omega)) hs3 hl1 hq2 (by omega),
          hne (Or.inl (by omega)) hs2 hl2 hq3 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          beq_self_eq_true,
          hne (Or.inr (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs4 hl4 hq0 (by omega),
          hne (Or.inl (by omega)) hs4 hl4 hq0 (by omega)]; rfl
    · rw [hne (Or.inl (by omega)) hs3 hl1 hq1 (by omega),
          hne (Or.inl (by omega)) hs3 hl1 hq2 (by omega),
          hne (Or.inl (by omega)) hs2 hl2 hq3 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inr (by omega)) hs1 hl3 hq0 (by omega),
          beq_self_eq_true,
          hne (Or.inl (by omega)) hs4 hl4 hq0 (by omega),
          hne (Or.inl (by omega)) hs4 hl4 hq0 (by omega)]; rfl
    · rw [hne (Or.inl (by omega)) hs3 hl1 hq1 (by omega),
          hne (Or.inl (by omega)) hs3 hl1 hq2 (by omega),
          hne (Or.inl (by omega)) hs2 hl2 hq3 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          beq_self_eq_true,
          hne (Or.inr (by omega)) hs4 hl4 hq0 (by omega)]; rfl
    · rw [hne (Or.inl (by omega)) hs3 hl1 hq1 (by omega),
          hne (Or.inl (by omega)) hs3 hl1 hq2 (by omega),
          hne (Or.inl (by omega)) hs2 hl2 hq3 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inl (by omega)) hs1 hl3 hq0 (by omega),
          hne (Or.inr (by omega)) hs4 hl4 hq0 (by omega),
          beq_self_eq_true]; rfl
  · intro r' hr' hne
    have hr'' := Finset.mem_range.mp hr'
    rw [List.count_eq_zero]; intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have htag : (tag = 315 ∧ l = 2 * K + r.1) ∨ (tag = 318 ∧ l = 2 * K + r.1) ∨
        (tag = 336 ∧ l = 2 * K - 2 * r.1) := by
      rcases hspec with ⟨h1, _, h2, _⟩ | ⟨h1, _, h2, _⟩ | ⟨h1, _, h2, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    have hr'K : r' < K := hr''
    have hs_sub1 : 2 * K * K - r' * r' < 16 * K * K + 1 := (Nat.sub_le _ _).trans_lt hK2
    have hs_sub2 : 2 * K * K - 2 * r' * r' < 16 * K * K + 1 := (Nat.sub_le _ _).trans_lt hK2
    have hs_add1 : 2 * K * K + r' * r' < 16 * K * K + 1 := by nlinarith only [hr'K, hKpos]
    have hs_add2 : 2 * K * K + 2 * r' * r' < 16 * K * K + 1 := by nlinarith only [hr'K, hKpos]
    have hq8 : q < 8 * q + 1 := by omega
    clear hspec
    rcases hm with h | h | h | h | h | h | h | h | h <;>
      · have hq := (pack3Part_eq_iff (q := q) (K := K) (by omega) hb_lt (by omega) hq8
          (by omega) hl_lt
          (by first | exact hs_sub1 | exact hs_sub2 | exact hs_add1 | exact hs_add2)
          hs_lt).mp h.symm
        clear h; omega
  · intro h; exact absurd (Finset.mem_range.mpr r.2) h

end Papers.arxiv_2403_02198
