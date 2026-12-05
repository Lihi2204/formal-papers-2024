module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Kumar, P. R. Mishra, Susanta
   Samanta, Kishan Chand Gupta, Atul Gaur, "Construction of all MDS and involutory MDS
   matrices", arXiv:2403.10372, https://arxiv.org/abs/2403.10372, DOI:
   https://doi.org/10.3934/amc.2024033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10372.Counting4MDS

import Papers.arxiv_2403_10372.FiniteFieldTables
import Papers.arxiv_2403_10372.Counting4MDS16Data
import Mathlib.Data.Fintype.BigOperators

/-!
# Table 1 Counts for `4 × 4` MDS Matrices over $\mathbb{F}_{2^4}$

This module proves the Table 1 counts (`464227344` representative `4 × 4` MDS matrices and
`15^7 × 464227344` total `4 × 4` MDS matrices) over any finite field of cardinality `16`.
The proof uses a three-stage kernel-verified orbit certificate on `E16`:

1. Stage 3 evaluates `repMDS4Count3` on `125` canonical row-pair representatives via a 14-bit
   forbidden-value mask (`Mask16`) deduced algebraically from `isMDSMatrix_repMatrix_rows3_iff`.
2. Stage 2 maps all `3802` valid second rows over the `4` canonical first-row representatives to
   those `125` roots using short verified `pairGen` words from `Counting4MDS16Data`.
3. Stage 1 maps all `364` sorted valid first rows (6-to-1 from all `2184` valid first rows) to the
   `4` canonical first-row representatives via `rowGen` and `repMDS4Count23_inv`.
-/

namespace Papers.arxiv_2403_10372

public section

section Table1GF16

private abbrev E16Row := E16 × E16 × E16
private abbrev E16Pair := E16Row × E16Row

private def e16Ne (a b : E16) : Bool := !E16.beq a b

private lemma e16Ne_eq_true_iff (a b : E16) : e16Ne a b = true ↔ a ≠ b := by
  rw [e16Ne, Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr (E16.beq_eq_true_iff a b)

private def e16Force {α : Type*} (x : E16) (k : E16 → α) : α :=
  match x with
  | .e0 => k .e0 | .e1 => k .e1 | .e2 => k .e2 | .e3 => k .e3
  | .e4 => k .e4 | .e5 => k .e5 | .e6 => k .e6 | .e7 => k .e7
  | .e8 => k .e8 | .e9 => k .e9 | .e10 => k .e10 | .e11 => k .e11
  | .e12 => k .e12 | .e13 => k .e13 | .e14 => k .e14 | .e15 => k .e15

private lemma e16Force_eq {α : Type*} (x : E16) (k : E16 → α) : e16Force x k = k x := by
  cases x <;> rfl

private def e16ForceRow {α : Type*} (r : E16Row) (k : E16Row → α) : α :=
  e16Force r.1 fun a ↦ e16Force r.2.1 fun b ↦ e16Force r.2.2 fun c ↦ k (a, b, c)

private lemma e16ForceRow_eq {α : Type*} (r : E16Row) (k : E16Row → α) :
    e16ForceRow r k = k r := by
  rcases r with ⟨a, b, c⟩
  simp only [e16ForceRow, e16Force_eq]

private def e16ForcePair {α : Type*} (p : E16Pair) (k : E16Pair → α) : α :=
  e16ForceRow p.1 fun r0 ↦ e16ForceRow p.2 fun r1 ↦ k (r0, r1)

private lemma e16ForcePair_eq {α : Type*} (p : E16Pair) (k : E16Pair → α) :
    e16ForcePair p k = k p := by
  rcases p with ⟨r0, r1⟩
  simp only [e16ForcePair, e16ForceRow_eq]

private def e16RowToGF16 (r : E16Row) : GF16 × GF16 × GF16 :=
  (r.1.toGF16, r.2.1.toGF16, r.2.2.toGF16)

private def e16RowEquiv : E16Row ≃ GF16 × GF16 × GF16 where
  toFun := e16RowToGF16
  invFun := fun ⟨a, b, c⟩ ↦ (E16.ofGF16 a, E16.ofGF16 b, E16.ofGF16 c)
  left_inv := fun ⟨a, b, c⟩ ↦
    Prod.ext (E16.ofGF16_toGF16 a) (Prod.ext (E16.ofGF16_toGF16 b) (E16.ofGF16_toGF16 c))
  right_inv := fun ⟨a, b, c⟩ ↦
    Prod.ext (E16.toGF16_ofGF16 a) (Prod.ext (E16.toGF16_ofGF16 b) (E16.toGF16_ofGF16 c))

private def e16RowBeq (u v : E16Row) : Bool :=
  E16.beq u.1 v.1 && E16.beq u.2.1 v.2.1 && E16.beq u.2.2 v.2.2

private lemma e16RowBeq_eq_true_iff (u v : E16Row) : e16RowBeq u v = true ↔ u = v := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp [e16RowBeq, E16.beq_eq_true_iff, and_assoc]

private def e16PairBeq (u v : E16Pair) : Bool :=
  e16RowBeq u.1 v.1 && e16RowBeq u.2 v.2

private lemma e16PairBeq_eq_true_iff (u v : E16Pair) : e16PairBeq u v = true ↔ u = v := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  simp [e16PairBeq, e16RowBeq_eq_true_iff]

private def e16ValidRowB (r : E16Row) : Bool :=
  e16Ne r.1 .e0 && e16Ne r.1 .e1 && e16Ne r.2.1 .e0 && e16Ne r.2.1 .e1 &&
  e16Ne r.2.2 .e0 && e16Ne r.2.2 .e1 &&
  e16Ne r.1 r.2.1 && e16Ne r.1 r.2.2 && e16Ne r.2.1 r.2.2

private lemma e16_ne_iff (x y : E16) : x ≠ y ↔ x.toGF16 ≠ y.toGF16 :=
  E16.toGF16_injective.ne_iff.symm

private lemma validRow_gf16_iff (x : GF16 × GF16 × GF16) : ValidRow x ↔
    (x.1 ≠ 0 ∧ x.1 ≠ 1 ∧ x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1 ∧
      x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2) := Iff.rfl

private lemma validTwoRows_gf16_iff (x y : GF16 × GF16 × GF16) : ValidTwoRows x y ↔
    (ValidRow x ∧ ValidRow y ∧ x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2 ∧
      x.1 * y.2.1 ≠ x.2.1 * y.1 ∧ x.1 * y.2.2 ≠ x.2.2 * y.1 ∧
      x.2.1 * y.2.2 ≠ x.2.2 * y.2.1 ∧
      (x.1 + 1) * (y.2.1 + 1) ≠ (x.2.1 + 1) * (y.1 + 1) ∧
      (x.1 + 1) * (y.2.2 + 1) ≠ (x.2.2 + 1) * (y.1 + 1) ∧
      (x.2.1 + 1) * (y.2.2 + 1) ≠ (x.2.2 + 1) * (y.2.1 + 1) ∧
      x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.1 * y.2.2 + x.2.2 * y.1 +
        x.1 * y.2.1 + x.2.1 * y.1 ≠ 0) := Iff.rfl

private lemma e16ValidRowB_eq_true_iff (r : E16Row) :
    e16ValidRowB r = true ↔ ValidRow (e16RowToGF16 r) := by
  rw [validRow_gf16_iff]
  simp only [e16ValidRowB, e16RowToGF16, Bool.and_eq_true, e16Ne_eq_true_iff,
    e16_ne_iff, E16.toGF16_e0, E16.toGF16_e1, and_assoc]

private def e16ValidPairB (r0 r1 : E16Row) : Bool :=
  e16ValidRowB r0 && e16ValidRowB r1 &&
  e16Ne r0.1 r1.1 && e16Ne r0.2.1 r1.2.1 && e16Ne r0.2.2 r1.2.2 &&
  e16Ne (E16.mul r0.1 r1.2.1) (E16.mul r0.2.1 r1.1) &&
  e16Ne (E16.mul r0.1 r1.2.2) (E16.mul r0.2.2 r1.1) &&
  e16Ne (E16.mul r0.2.1 r1.2.2) (E16.mul r0.2.2 r1.2.1) &&
  e16Ne (E16.mul (E16.add r0.1 .e1) (E16.add r1.2.1 .e1))
    (E16.mul (E16.add r0.2.1 .e1) (E16.add r1.1 .e1)) &&
  e16Ne (E16.mul (E16.add r0.1 .e1) (E16.add r1.2.2 .e1))
    (E16.mul (E16.add r0.2.2 .e1) (E16.add r1.1 .e1)) &&
  e16Ne (E16.mul (E16.add r0.2.1 .e1) (E16.add r1.2.2 .e1))
    (E16.mul (E16.add r0.2.2 .e1) (E16.add r1.2.1 .e1)) &&
  e16Ne
    (E16.add (E16.add (E16.add (E16.add (E16.add
      (E16.mul r0.2.1 r1.2.2) (E16.mul r0.2.2 r1.2.1))
      (E16.mul r0.1 r1.2.2)) (E16.mul r0.2.2 r1.1))
      (E16.mul r0.1 r1.2.1)) (E16.mul r0.2.1 r1.1)) .e0

private lemma e16ValidPairB_eq_true_iff (r0 r1 : E16Row) :
    e16ValidPairB r0 r1 = true ↔ ValidTwoRows (e16RowToGF16 r0) (e16RowToGF16 r1) := by
  rw [validTwoRows_gf16_iff]
  simp only [e16ValidPairB, Bool.and_eq_true, e16ValidRowB_eq_true_iff, e16Ne_eq_true_iff,
    e16_ne_iff, E16.toGF16_add, E16.toGF16_mul, E16.toGF16_e0, E16.toGF16_e1, e16RowToGF16,
    and_assoc]

/-! #### Stage 3: Fast `Mask16` third-row counter and verification of the `125` roots -/

private structure Mask16 where
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool
  b15 : Bool

private def Mask16.empty : Mask16 :=
  ⟨false, false, false, false, false, false, false,
   false, false, false, false, false, false, false⟩

private def Mask16.mark : Mask16 → E16 → Mask16
  | ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩, x =>
    match x with
    | .e0 | .e1 => ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    | .e2 => ⟨true, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    | .e3 => ⟨b2, true, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    | .e4 => ⟨b2, b3, true, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    | .e5 => ⟨b2, b3, b4, true, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    | .e6 => ⟨b2, b3, b4, b5, true, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    | .e7 => ⟨b2, b3, b4, b5, b6, true, b8, b9, b10, b11, b12, b13, b14, b15⟩
    | .e8 => ⟨b2, b3, b4, b5, b6, b7, true, b9, b10, b11, b12, b13, b14, b15⟩
    | .e9 => ⟨b2, b3, b4, b5, b6, b7, b8, true, b10, b11, b12, b13, b14, b15⟩
    | .e10 => ⟨b2, b3, b4, b5, b6, b7, b8, b9, true, b11, b12, b13, b14, b15⟩
    | .e11 => ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, true, b12, b13, b14, b15⟩
    | .e12 => ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, true, b13, b14, b15⟩
    | .e13 => ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, true, b14, b15⟩
    | .e14 => ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, true, b15⟩
    | .e15 => ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, true⟩

private def Mask16.force {α : Type*} : Mask16 → (Mask16 → α) → α
  | ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩, k =>
    k ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩

private lemma Mask16.force_eq {α : Type*} (m : Mask16) (k : Mask16 → α) : m.force k = k m := by
  rcases m with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

private def Mask16.get (m : Mask16) : E16 → Bool
  | .e0 | .e1 => true
  | .e2 => m.b2 | .e3 => m.b3 | .e4 => m.b4 | .e5 => m.b5
  | .e6 => m.b6 | .e7 => m.b7 | .e8 => m.b8 | .e9 => m.b9
  | .e10 => m.b10 | .e11 => m.b11 | .e12 => m.b12 | .e13 => m.b13
  | .e14 => m.b14 | .e15 => m.b15

private def Mask16.countUnmarked : Mask16 → ℕ
  | ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ =>
    ((if b2 then 0 else 1) + (if b3 then 0 else 1) +
     (if b4 then 0 else 1) + (if b5 then 0 else 1)) +
    (((if b6 then 0 else 1) + (if b7 then 0 else 1) +
      (if b8 then 0 else 1) + (if b9 then 0 else 1)) +
     (((if b10 then 0 else 1) + (if b11 then 0 else 1) +
       (if b12 then 0 else 1) + (if b13 then 0 else 1)) +
      ((if b14 then 0 else 1) + (if b15 then 0 else 1))))

private lemma Mask16.get_empty (y : E16) :
    Mask16.empty.get y = (E16.beq y .e0 || E16.beq y .e1) := by
  cases y <;> rfl

private lemma Mask16.get_mark (m : Mask16) (x y : E16) :
    (m.mark x).get y = (m.get y || E16.beq x y) := by
  rcases m with ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  cases x <;> cases y <;> simp only [Mask16.mark, Mask16.get] <;>
    first | exact (Bool.true_or _).symm | exact (Bool.or_true _).symm |
      exact (Bool.or_false _).symm

private lemma Mask16.countUnmarked_eq (m : Mask16) :
    m.countUnmarked = (E16.all.filter fun c3 ↦ !m.get c3).length := by
  have hstep : ∀ (b : Bool) (x : E16) (l : List E16),
      (if (!b) = true then x :: l else l).length = (if b = true then 0 else 1) + l.length := by
    intro b x l; cases b <;> simp [Nat.add_comm]
  rcases m with ⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  change _ = (([.e0, .e1, .e2, .e3, .e4, .e5, .e6, .e7, .e8, .e9, .e10, .e11, .e12, .e13, .e14,
    .e15] : List E16).filter fun c3 ↦ !Mask16.get _ c3).length
  simp only [Mask16.countUnmarked, List.filter_cons, List.filter_nil, Mask16.get,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep, List.length_nil, add_zero]
  omega

private def e16Non01 : List E16 :=
  [.e2, .e3, .e4, .e5, .e6, .e7, .e8, .e9, .e10, .e11, .e12, .e13, .e14, .e15]

private lemma e16Non01_nodup : e16Non01.Nodup := by decide

private lemma mem_e16Non01 (x : E16) : x ∈ e16Non01 ↔ x ≠ .e0 ∧ x ≠ .e1 := by
  cases x <;> decide

private def sumE16Non01 (f : E16 → ℕ) : ℕ :=
  ((f .e2 + f .e3) + (f .e4 + f .e5)) +
  (((f .e6 + f .e7) + (f .e8 + f .e9)) +
   (((f .e10 + f .e11) + (f .e12 + f .e13)) + (f .e14 + f .e15)))

private def e16Count3Fast (r0 r1 : E16Row) : ℕ :=
  let (a1, a2, a3) := r0
  let (b1, b2, b3) := r1
  let a1' := E16.add a1 .e1; let a2' := E16.add a2 .e1; let a3' := E16.add a3 .e1
  let b1' := E16.add b1 .e1; let b2' := E16.add b2 .e1; let b3' := E16.add b3 .e1
  let ab12 := E16.add (E16.mul a1 b2) (E16.mul a2 b1)
  let ab13 := E16.add (E16.mul a1 b3) (E16.mul a3 b1)
  let ab23 := E16.add (E16.mul a2 b3) (E16.mul a3 b2)
  let ab12' := E16.add (E16.mul a1' b2') (E16.mul a2' b1')
  let ab13' := E16.add (E16.mul a1' b3') (E16.mul a3' b1')
  let ab23' := E16.add (E16.mul a2' b3') (E16.mul a3' b2')
  let ia1 := E16.inv a1; let ia2 := E16.inv a2; let ib1 := E16.inv b1; let ib2 := E16.inv b2
  let ia1' := E16.inv a1'; let ia2' := E16.inv a2'
  let ib1' := E16.inv b1'; let ib2' := E16.inv b2'
  let ia12 := E16.inv (E16.add a1 a2); let ib12 := E16.inv (E16.add b1 b2)
  let ia1b1 := E16.inv (E16.add a1 b1); let ia2b2 := E16.inv (E16.add a2 b2)
  let iab12 := E16.inv ab12; let iab12' := E16.inv ab12'; let a3b3 := E16.add a3 b3
  let m0 := (Mask16.empty.mark a3).mark b3
  sumE16Non01 fun c1 ↦
    if E16.beq c1 a1 || E16.beq c1 b1 then 0
    else
      let c1' := E16.add c1 .e1
      let m1 := (((((m0.mark c1).mark (E16.mul (E16.mul a3 c1) ia1)).mark
        (E16.mul (E16.mul b3 c1) ib1)).mark
        (E16.add (E16.mul (E16.mul a3' c1') ia1') .e1)).mark
        (E16.add (E16.mul (E16.mul b3' c1') ib1') .e1)).mark
        (E16.mul (E16.add ab13 (E16.mul a3b3 c1)) ia1b1)
      m1.force fun m1 ↦
      sumE16Non01 fun c2 ↦
        if E16.beq c2 c1 || E16.beq c2 a2 || E16.beq c2 b2 then 0
        else
          let ac12 := E16.add (E16.mul a1 c2) (E16.mul a2 c1)
          if E16.beq ac12 .e0 then 0
          else
            let bc12 := E16.add (E16.mul b1 c2) (E16.mul b2 c1)
            if E16.beq bc12 .e0 then 0
            else if E16.beq (E16.add ab12 (E16.add ac12 bc12)) .e0 then 0
            else
              let c2' := E16.add c2 .e1
              if E16.beq (E16.mul a1' c2') (E16.mul a2' c1') ||
                 E16.beq (E16.mul b1' c2') (E16.mul b2' c1') then 0
              else
                let m2 := ((((((((((m1.mark c2).mark
                  (E16.mul (E16.mul a3 c2) ia2)).mark
                  (E16.mul (E16.mul b3 c2) ib2)).mark
                  (E16.add (E16.mul (E16.mul a3' c2') ia2') .e1)).mark
                  (E16.add (E16.mul (E16.mul b3' c2') ib2') .e1)).mark
                  (E16.mul (E16.add ac12 (E16.mul a3 (E16.add c1 c2))) ia12)).mark
                  (E16.mul (E16.add bc12 (E16.mul b3 (E16.add c1 c2))) ib12)).mark
                  (E16.mul (E16.add ab23 (E16.mul a3b3 c2)) ia2b2)).mark
                  (E16.mul (E16.add (E16.mul ab13 c2) (E16.mul ab23 c1)) iab12)).mark
                  (E16.add (E16.mul (E16.add (E16.mul ab13' c2') (E16.mul ab23' c1')) iab12') .e1))
                m2.countUnmarked

private lemma lin_ne_zero_gf16 {k x d : GF16} (hk : k ≠ 0) :
    k * x + d ≠ 0 ↔ x ≠ d * k⁻¹ := by
  constructor
  · intro h heq
    apply h
    rw [heq]
    have : k * (d * k⁻¹) = d := by
      rw [mul_left_comm, mul_inv_cancel₀ hk, mul_one]
    rw [this, CharTwo.add_self_eq_zero]
  · intro h heq
    apply h
    have hkd : k * x = d := CharTwo.add_eq_zero.mp heq
    calc x = k⁻¹ * (k * x) := by rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
      _ = k⁻¹ * d := by rw [hkd]
      _ = d * k⁻¹ := mul_comm _ _

private lemma lin_add_one_ne_zero_gf16 {k x d : GF16} (hk : k ≠ 0) :
    k * (x + 1) + d ≠ 0 ↔ x ≠ d * k⁻¹ + 1 := by
  rw [lin_ne_zero_gf16 hk]
  constructor
  · intro h heq; apply h; rw [heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro h heq; apply h; rw [← heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private lemma e16Count3Fast_eq (r0 r1 : E16Row) (hpair : e16ValidPairB r0 r1 = true) :
    repMDS4Count3 (e16RowToGF16 r0) (e16RowToGF16 r1) = e16Count3Fast r0 r1 := by
  classical
  rcases r0 with ⟨a1, a2, a3⟩
  rcases r1 with ⟨b1, b2, b3⟩
  have hV : ValidTwoRows (a1.toGF16, a2.toGF16, a3.toGF16) (b1.toGF16, b2.toGF16, b3.toGF16) :=
    (e16ValidPairB_eq_true_iff _ _).mp hpair
  have ⟨⟨ha1_0, ha1_1, ha2_0, ha2_1, _, _, ha1a2, _, _⟩,
    ⟨hb1_0, hb1_1, hb2_0, hb2_1, _, _, hb1b2, _, _⟩,
    ha1b1, ha2b2, _, hab12_ne, _, _, hab12'_ne, _, _, _⟩ := hV
  have hadd_ne : ∀ {x y : GF16}, x ≠ y → x + y ≠ 0 := fun h heq ↦
    h (CharTwo.add_eq_zero.mp heq)
  have ha1'_0 : a1.toGF16 + 1 ≠ 0 := hadd_ne ha1_1
  have ha2'_0 : a2.toGF16 + 1 ≠ 0 := hadd_ne ha2_1
  have hb1'_0 : b1.toGF16 + 1 ≠ 0 := hadd_ne hb1_1
  have hb2'_0 : b2.toGF16 + 1 ≠ 0 := hadd_ne hb2_1
  have ha12_0 : a1.toGF16 + a2.toGF16 ≠ 0 := hadd_ne ha1a2
  have hb12_0 : b1.toGF16 + b2.toGF16 ≠ 0 := hadd_ne hb1b2
  have ha1b1_0 : a1.toGF16 + b1.toGF16 ≠ 0 := hadd_ne ha1b1
  have ha2b2_0 : a2.toGF16 + b2.toGF16 ≠ 0 := hadd_ne ha2b2
  have hab12_0 : a1.toGF16 * b2.toGF16 + a2.toGF16 * b1.toGF16 ≠ 0 := hadd_ne hab12_ne
  have hab12'_0 : (a1.toGF16 + 1) * (b2.toGF16 + 1) + (a2.toGF16 + 1) * (b1.toGF16 + 1) ≠ 0 :=
    hadd_ne hab12'_ne
  rw [repMDS4Count3_eq_card, ← Nat.card_congr (Equiv.subtypeEquiv e16RowEquiv
      (q := fun r2 ↦ IsMDSMatrix (repMatrix (rows3 (e16RowToGF16 (a1, a2, a3))
        (e16RowToGF16 (b1, b2, b3)) r2))) fun _ ↦ Iff.rfl),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  let P (c1 c2 c3 : E16) : Prop :=
    IsMDSMatrix (repMatrix (rows3 (a1.toGF16, a2.toGF16, a3.toGF16)
      (b1.toGF16, b2.toGF16, b3.toGF16) (c1.toGF16, c2.toGF16, c3.toGF16)))
  have hcard_sum : (Finset.univ.filter fun r2 : E16Row ↦ P r2.1 r2.2.1 r2.2.2).card =
      ∑ c1 : E16, ∑ c2 : E16, (Finset.univ.filter fun c3 : E16 ↦ P c1 c2 c3).card := by
    have hstep1 : ∀ f : E16 → E16 → E16 → Prop,
        (Finset.univ.filter fun r : E16Row ↦ f r.1 r.2.1 r.2.2).card =
          ∑ c1 : E16, ∑ c2 : E16, (Finset.univ.filter fun c3 : E16 ↦ f c1 c2 c3).card := by
      intro f
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      let sw : E16Row ≃ (E16 × E16) × E16 := (Equiv.prodAssoc E16 E16 E16).symm
      exact Fintype.sum_equiv sw _ _ fun ⟨_, _, _⟩ ↦ rfl
    exact hstep1 P
  change (Finset.univ.filter fun r2 : E16Row ↦ P r2.1 r2.2.1 r2.2.2).card = _
  rw [hcard_sum]
  -- Define outer condition on (c1, c2) and exact mask matching e16Count3Fast
  let a1' := E16.add a1 .e1; let a2' := E16.add a2 .e1; let a3' := E16.add a3 .e1
  let b1' := E16.add b1 .e1; let b2' := E16.add b2 .e1; let b3' := E16.add b3 .e1
  let ab12 := E16.add (E16.mul a1 b2) (E16.mul a2 b1)
  let ab13 := E16.add (E16.mul a1 b3) (E16.mul a3 b1)
  let ab23 := E16.add (E16.mul a2 b3) (E16.mul a3 b2)
  let ab12' := E16.add (E16.mul a1' b2') (E16.mul a2' b1')
  let ab13' := E16.add (E16.mul a1' b3') (E16.mul a3' b1')
  let ab23' := E16.add (E16.mul a2' b3') (E16.mul a3' b2')
  let ia1 := E16.inv a1; let ia2 := E16.inv a2; let ib1 := E16.inv b1; let ib2 := E16.inv b2
  let ia1' := E16.inv a1'; let ia2' := E16.inv a2'
  let ib1' := E16.inv b1'; let ib2' := E16.inv b2'
  let ia12 := E16.inv (E16.add a1 a2); let ib12 := E16.inv (E16.add b1 b2)
  let ia1b1 := E16.inv (E16.add a1 b1); let ia2b2 := E16.inv (E16.add a2 b2)
  let iab12 := E16.inv ab12; let iab12' := E16.inv ab12'; let a3b3 := E16.add a3 b3
  let m0 := (Mask16.empty.mark a3).mark b3
  let mkM1 (c1 : E16) : Mask16 :=
    let c1' := E16.add c1 .e1
    (((((m0.mark c1).mark (E16.mul (E16.mul a3 c1) ia1)).mark
      (E16.mul (E16.mul b3 c1) ib1)).mark
      (E16.add (E16.mul (E16.mul a3' c1') ia1') .e1)).mark
      (E16.add (E16.mul (E16.mul b3' c1') ib1') .e1)).mark
      (E16.mul (E16.add ab13 (E16.mul a3b3 c1)) ia1b1)
  let mkM2 (c1 c2 : E16) : Mask16 :=
    let c1' := E16.add c1 .e1
    let c2' := E16.add c2 .e1
    let ac12 := E16.add (E16.mul a1 c2) (E16.mul a2 c1)
    let bc12 := E16.add (E16.mul b1 c2) (E16.mul b2 c1)
    ((((((((((mkM1 c1).mark c2).mark
      (E16.mul (E16.mul a3 c2) ia2)).mark
      (E16.mul (E16.mul b3 c2) ib2)).mark
      (E16.add (E16.mul (E16.mul a3' c2') ia2') .e1)).mark
      (E16.add (E16.mul (E16.mul b3' c2') ib2') .e1)).mark
      (E16.mul (E16.add ac12 (E16.mul a3 (E16.add c1 c2))) ia12)).mark
      (E16.mul (E16.add bc12 (E16.mul b3 (E16.add c1 c2))) ib12)).mark
      (E16.mul (E16.add ab23 (E16.mul a3b3 c2)) ia2b2)).mark
      (E16.mul (E16.add (E16.mul ab13 c2) (E16.mul ab23 c1)) iab12)).mark
      (E16.add (E16.mul (E16.add (E16.mul ab13' c2') (E16.mul ab23' c1')) iab12') .e1)
  let goodC1 (c1 : E16) : Bool :=
    e16Ne c1 .e0 && e16Ne c1 .e1 && e16Ne c1 a1 && e16Ne c1 b1
  let goodC12 (c1 c2 : E16) : Bool :=
    goodC1 c1 && e16Ne c2 .e0 && e16Ne c2 .e1 &&
    e16Ne c2 c1 && e16Ne c2 a2 && e16Ne c2 b2 &&
    e16Ne (E16.add (E16.mul a1 c2) (E16.mul a2 c1)) .e0 &&
    e16Ne (E16.add (E16.mul b1 c2) (E16.mul b2 c1)) .e0 &&
    e16Ne (E16.add ab12 (E16.add (E16.add (E16.mul a1 c2) (E16.mul a2 c1))
      (E16.add (E16.mul b1 c2) (E16.mul b2 c1)))) .e0 &&
    e16Ne (E16.mul a1' (E16.add c2 .e1)) (E16.mul a2' (E16.add c1 .e1)) &&
    e16Ne (E16.mul b1' (E16.add c2 .e1)) (E16.mul b2' (E16.add c1 .e1))
  have hP_iff : ∀ c1 c2 c3 : E16,
      P c1 c2 c3 ↔ goodC12 c1 c2 = true ∧ (mkM2 c1 c2).get c3 = false := by
    intro c1 c2 c3
    dsimp only [P]
    rw [isMDSMatrix_repMatrix_rows3_iff]
    let R := rows3 (a1.toGF16, a2.toGF16, a3.toGF16) (b1.toGF16, b2.toGF16, b3.toGF16)
      (c1.toGF16, c2.toGF16, c3.toGF16)
    have hR : R 0 0 = a1.toGF16 ∧ R 0 1 = a2.toGF16 ∧ R 0 2 = a3.toGF16 ∧
        R 1 0 = b1.toGF16 ∧ R 1 1 = b2.toGF16 ∧ R 1 2 = b3.toGF16 ∧
        R 2 0 = c1.toGF16 ∧ R 2 1 = c2.toGF16 ∧ R 2 2 = c3.toGF16 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hdet_col0 : (replaceColOnes R 0).det =
        (a2.toGF16 + b2.toGF16) * c3.toGF16 +
          ((a2.toGF16 * b3.toGF16 + a3.toGF16 * b2.toGF16) +
            (a3.toGF16 + b3.toGF16) * c2.toGF16) := by
      rw [det_fin_three_char_two]
      simp only [replaceColOnes_apply, hR, ↓reduceIte, Fin.reduceEq]; ring
    have hdet_col1 : (replaceColOnes R 1).det =
        (a1.toGF16 + b1.toGF16) * c3.toGF16 +
          ((a1.toGF16 * b3.toGF16 + a3.toGF16 * b1.toGF16) +
            (a3.toGF16 + b3.toGF16) * c1.toGF16) := by
      rw [det_fin_three_char_two]
      simp only [replaceColOnes_apply, hR, ↓reduceIte, Fin.reduceEq]; ring
    have hdet_col2 : (replaceColOnes R 2).det =
        (a1.toGF16 * b2.toGF16 + a2.toGF16 * b1.toGF16) +
          ((a1.toGF16 * c2.toGF16 + a2.toGF16 * c1.toGF16) +
            (b1.toGF16 * c2.toGF16 + b2.toGF16 * c1.toGF16)) := by
      rw [det_fin_three_char_two]
      simp only [replaceColOnes_apply, hR, ↓reduceIte, Fin.reduceEq]; ring
    have hdet_R : R.det =
        (a1.toGF16 * b2.toGF16 + a2.toGF16 * b1.toGF16) * c3.toGF16 +
          ((a1.toGF16 * b3.toGF16 + a3.toGF16 * b1.toGF16) * c2.toGF16 +
            (a2.toGF16 * b3.toGF16 + a3.toGF16 * b2.toGF16) * c1.toGF16) := by
      rw [det_fin_three_char_two]; simp only [hR]; ring
    have hdet_RU : (R - allOnesMatrix 3 GF16).det =
        ((a1.toGF16 + 1) * (b2.toGF16 + 1) + (a2.toGF16 + 1) * (b1.toGF16 + 1)) *
          (c3.toGF16 + 1) +
        (((a1.toGF16 + 1) * (b3.toGF16 + 1) + (a3.toGF16 + 1) * (b1.toGF16 + 1)) *
          (c2.toGF16 + 1) +
        ((a2.toGF16 + 1) * (b3.toGF16 + 1) + (a3.toGF16 + 1) * (b2.toGF16 + 1)) *
          (c1.toGF16 + 1)) := by
      rw [det_fin_three_char_two]
      simp only [Matrix.sub_apply, CharTwo.sub_eq_add, allOnesMatrix_apply, hR]; ring
    have hrow02 : a2.toGF16 * c3.toGF16 + a3.toGF16 * c2.toGF16 + a1.toGF16 * c3.toGF16 +
          a3.toGF16 * c1.toGF16 + a1.toGF16 * c2.toGF16 + a2.toGF16 * c1.toGF16 =
        (a1.toGF16 + a2.toGF16) * c3.toGF16 +
          ((a1.toGF16 * c2.toGF16 + a2.toGF16 * c1.toGF16) +
            a3.toGF16 * (c1.toGF16 + c2.toGF16)) := by ring
    have hrow12 : b2.toGF16 * c3.toGF16 + b3.toGF16 * c2.toGF16 + b1.toGF16 * c3.toGF16 +
          b3.toGF16 * c1.toGF16 + b1.toGF16 * c2.toGF16 + b2.toGF16 * c1.toGF16 =
        (b1.toGF16 + b2.toGF16) * c3.toGF16 +
          ((b1.toGF16 * c2.toGF16 + b2.toGF16 * c1.toGF16) +
            b3.toGF16 * (c1.toGF16 + c2.toGF16)) := by ring
    have hne_add : ∀ x y : GF16, x + y ≠ 0 ↔ x ≠ y := fun x y ↦
      not_congr CharTwo.add_eq_zero
    have hmul_c3 : ∀ {u v w : GF16}, u ≠ 0 →
        (u * c3.toGF16 ≠ v * w ↔ c3.toGF16 ≠ v * w * u⁻¹) :=
      fun {u v w} hu ↦ by
        rw [← hne_add, lin_ne_zero_gf16 hu]
    have hmul1_c3 : ∀ {u v w : GF16}, u ≠ 0 →
        (u * (c3.toGF16 + 1) ≠ v * w ↔ c3.toGF16 ≠ v * w * u⁻¹ + 1) :=
      fun {u v w} hu ↦ by
        rw [← hne_add, lin_add_one_ne_zero_gf16 hu]
    -- Expand RHS into conjunction of GF16 inequalities
    have hrhs_iff : goodC12 c1 c2 = true ∧ (mkM2 c1 c2).get c3 = false ↔
        (c1.toGF16 ≠ 0 ∧ c1.toGF16 ≠ 1 ∧ c1.toGF16 ≠ a1.toGF16 ∧
         c1.toGF16 ≠ b1.toGF16 ∧ c2.toGF16 ≠ 0 ∧ c2.toGF16 ≠ 1 ∧
         c2.toGF16 ≠ c1.toGF16 ∧ c2.toGF16 ≠ a2.toGF16 ∧
         c2.toGF16 ≠ b2.toGF16 ∧
         a1.toGF16 * c2.toGF16 + a2.toGF16 * c1.toGF16 ≠ 0 ∧
         b1.toGF16 * c2.toGF16 + b2.toGF16 * c1.toGF16 ≠ 0 ∧
         (a1.toGF16 * b2.toGF16 + a2.toGF16 * b1.toGF16) +
           ((a1.toGF16 * c2.toGF16 + a2.toGF16 * c1.toGF16) +
             (b1.toGF16 * c2.toGF16 + b2.toGF16 * c1.toGF16)) ≠ 0 ∧
         (a1.toGF16 + 1) * (c2.toGF16 + 1) ≠ (a2.toGF16 + 1) * (c1.toGF16 + 1) ∧
         (b1.toGF16 + 1) * (c2.toGF16 + 1) ≠ (b2.toGF16 + 1) * (c1.toGF16 + 1)) ∧
        (c3.toGF16 ≠ 0 ∧ c3.toGF16 ≠ 1 ∧ c3.toGF16 ≠ a3.toGF16 ∧
         c3.toGF16 ≠ b3.toGF16 ∧
         c3.toGF16 ≠ c1.toGF16 ∧ c3.toGF16 ≠ a3.toGF16 * c1.toGF16 * a1.toGF16⁻¹ ∧
         c3.toGF16 ≠ b3.toGF16 * c1.toGF16 * b1.toGF16⁻¹ ∧
         c3.toGF16 ≠ (a3.toGF16 + 1) * (c1.toGF16 + 1) * (a1.toGF16 + 1)⁻¹ + 1 ∧
         c3.toGF16 ≠ (b3.toGF16 + 1) * (c1.toGF16 + 1) * (b1.toGF16 + 1)⁻¹ + 1 ∧
         c3.toGF16 ≠ ((a1.toGF16 * b3.toGF16 + a3.toGF16 * b1.toGF16) +
           (a3.toGF16 + b3.toGF16) * c1.toGF16) * (a1.toGF16 + b1.toGF16)⁻¹ ∧
         c3.toGF16 ≠ c2.toGF16 ∧ c3.toGF16 ≠ a3.toGF16 * c2.toGF16 * a2.toGF16⁻¹ ∧
         c3.toGF16 ≠ b3.toGF16 * c2.toGF16 * b2.toGF16⁻¹ ∧
         c3.toGF16 ≠ (a3.toGF16 + 1) * (c2.toGF16 + 1) * (a2.toGF16 + 1)⁻¹ + 1 ∧
         c3.toGF16 ≠ (b3.toGF16 + 1) * (c2.toGF16 + 1) * (b2.toGF16 + 1)⁻¹ + 1 ∧
         c3.toGF16 ≠ ((a1.toGF16 * c2.toGF16 + a2.toGF16 * c1.toGF16) +
           a3.toGF16 * (c1.toGF16 + c2.toGF16)) * (a1.toGF16 + a2.toGF16)⁻¹ ∧
         c3.toGF16 ≠ ((b1.toGF16 * c2.toGF16 + b2.toGF16 * c1.toGF16) +
           b3.toGF16 * (c1.toGF16 + c2.toGF16)) * (b1.toGF16 + b2.toGF16)⁻¹ ∧
         c3.toGF16 ≠ ((a2.toGF16 * b3.toGF16 + a3.toGF16 * b2.toGF16) +
           (a3.toGF16 + b3.toGF16) * c2.toGF16) * (a2.toGF16 + b2.toGF16)⁻¹ ∧
         c3.toGF16 ≠ ((a1.toGF16 * b3.toGF16 + a3.toGF16 * b1.toGF16) * c2.toGF16 +
           (a2.toGF16 * b3.toGF16 + a3.toGF16 * b2.toGF16) * c1.toGF16) *
           (a1.toGF16 * b2.toGF16 + a2.toGF16 * b1.toGF16)⁻¹ ∧
         c3.toGF16 ≠ (((a1.toGF16 + 1) * (b3.toGF16 + 1) + (a3.toGF16 + 1) * (b1.toGF16 + 1)) *
             (c2.toGF16 + 1) +
           ((a2.toGF16 + 1) * (b3.toGF16 + 1) + (a3.toGF16 + 1) * (b2.toGF16 + 1)) *
             (c1.toGF16 + 1)) *
           ((a1.toGF16 + 1) * (b2.toGF16 + 1) + (a2.toGF16 + 1) * (b1.toGF16 + 1))⁻¹ + 1) := by
      have hbeq_f : ∀ x : E16, E16.beq x c3 = false ↔ c3.toGF16 ≠ x.toGF16 := fun x ↦ by
        rw [Bool.eq_false_iff, ne_eq, E16.beq_eq_true_iff, ne_comm]
        exact E16.toGF16_injective.ne_iff.symm
      have hbeq_f0 : E16.beq c3 .e0 = false ↔ c3.toGF16 ≠ 0 := by
        rw [Bool.eq_false_iff, ne_eq, E16.beq_eq_true_iff, ← E16.toGF16_e0]
        exact E16.toGF16_injective.ne_iff.symm
      have hbeq_f1 : E16.beq c3 .e1 = false ↔ c3.toGF16 ≠ 1 := by
        rw [Bool.eq_false_iff, ne_eq, E16.beq_eq_true_iff, ← E16.toGF16_e1]
        exact E16.toGF16_injective.ne_iff.symm
      simp only [goodC12, goodC1, Bool.and_eq_true, e16Ne_eq_true_iff, e16_ne_iff,
        mkM2, mkM1, m0, Mask16.get_mark, Mask16.get_empty, Bool.or_eq_false_iff,
        hbeq_f0, hbeq_f1, hbeq_f, E16.toGF16_add, E16.toGF16_mul, E16.toGF16_inv,
        E16.toGF16_e0, E16.toGF16_e1,
        a1', a2', a3', b1', b2', b3', ab12, ab13, ab23, ab12', ab13', ab23',
        ia1, ia2, ib1, ib2, ia1', ia2', ib1', ib2', ia12, ib12, ia1b1, ia2b2, iab12, iab12', a3b3,
        and_assoc]
    rw [hrhs_iff, and_iff_right hV]
    change ValidTwoRows (a1.toGF16, a2.toGF16, a3.toGF16) (c1.toGF16, c2.toGF16, c3.toGF16) ∧
      ValidTwoRows (b1.toGF16, b2.toGF16, b3.toGF16) (c1.toGF16, c2.toGF16, c3.toGF16) ∧
      (replaceColOnes R 0).det ≠ 0 ∧ (replaceColOnes R 1).det ≠ 0 ∧
      (replaceColOnes R 2).det ≠ 0 ∧ R.det ≠ 0 ∧ (R - allOnesMatrix 3 GF16).det ≠ 0 ↔ _
    rw [hdet_col0, hdet_col1, hdet_col2, hdet_R, hdet_RU,
      lin_ne_zero_gf16 ha2b2_0, lin_ne_zero_gf16 ha1b1_0,
      lin_ne_zero_gf16 hab12_0, lin_add_one_ne_zero_gf16 hab12'_0,
      validTwoRows_gf16_iff, validTwoRows_gf16_iff, and_iff_right hV.1, and_iff_right hV.2.1]
    simp only [validRow_gf16_iff, hrow02, hrow12, lin_ne_zero_gf16 ha12_0, lin_ne_zero_gf16 hb12_0,
      hmul_c3 ha1_0, hmul_c3 ha2_0, hmul_c3 hb1_0, hmul_c3 hb2_0,
      hmul1_c3 ha1'_0, hmul1_c3 ha2'_0, hmul1_c3 hb1'_0, hmul1_c3 hb2'_0,
      ← hne_add (a1.toGF16 * c2.toGF16) (a2.toGF16 * c1.toGF16),
      ← hne_add (b1.toGF16 * c2.toGF16) (b2.toGF16 * c1.toGF16)]
    constructor
    · rintro ⟨⟨⟨hc1_0, hc1_1, hc2_0, hc2_1, hc3_0, hc3_1, hc1c2, hc1c3, hc2c3⟩,
        ha1c1, ha2c2, ha3c3, hac12, hf1, hf2, hac12', hf5, hf6, hf9⟩,
        ⟨_, hb1c1, hb2c2, hb3c3, hbc12, hf3, hf4, hbc12', hf7, hf8, hf10⟩,
        hf11, hf12, hcol2, hf13, hf14⟩
      exact ⟨⟨hc1_0, hc1_1, ha1c1.symm, hb1c1.symm, hc2_0, hc2_1, hc1c2.symm, ha2c2.symm,
          hb2c2.symm, hac12, hbc12, hcol2, hac12', hbc12'⟩,
        ⟨hc3_0, hc3_1, ha3c3.symm, hb3c3.symm, hc1c3.symm, hf1, hf3, hf5, hf7, hf12,
          hc2c3.symm, hf2, hf4, hf6, hf8, hf9, hf10, hf11, hf13, hf14⟩⟩
    · rintro ⟨⟨hc1_0, hc1_1, hc1a1, hc1b1, hc2_0, hc2_1, hc2c1, hc2a2, hc2b2,
        hac12, hbc12, hcol2, hac12', hbc12'⟩,
        ⟨hc3_0, hc3_1, hc3a3, hc3b3, hc3c1, hf1, hf3, hf5, hf7, hf12,
         hc3c2, hf2, hf4, hf6, hf8, hf9, hf10, hf11, hf13, hf14⟩⟩
      have hr2 : c1.toGF16 ≠ 0 ∧ c1.toGF16 ≠ 1 ∧ c2.toGF16 ≠ 0 ∧ c2.toGF16 ≠ 1 ∧
          c3.toGF16 ≠ 0 ∧ c3.toGF16 ≠ 1 ∧ c1.toGF16 ≠ c2.toGF16 ∧
          c1.toGF16 ≠ c3.toGF16 ∧ c2.toGF16 ≠ c3.toGF16 :=
        ⟨hc1_0, hc1_1, hc2_0, hc2_1, hc3_0, hc3_1, hc2c1.symm, hc3c1.symm, hc3c2.symm⟩
      exact ⟨⟨hr2, hc1a1.symm, hc2a2.symm, hc3a3.symm, hac12, hf1, hf2, hac12',
          hf5, hf6, hf9⟩,
        ⟨hr2, hc1b1.symm, hc2b2.symm, hc3b3.symm, hbc12, hf3, hf4, hbc12',
          hf7, hf8, hf10⟩,
        hf11, hf12, hcol2, hf13, hf14⟩
  -- Rewrite inner card using Mask16.countUnmarked_eq
  have hinner_card : ∀ c1 c2 : E16,
      (Finset.univ.filter fun c3 : E16 ↦ P c1 c2 c3).card =
        if goodC12 c1 c2 then (mkM2 c1 c2).countUnmarked else 0 := by
    intro c1 c2
    by_cases hg : goodC12 c1 c2 = true
    · simp only [hg, ↓reduceIte, Mask16.countUnmarked_eq]
      have hnodup : (E16.all.filter fun c3 ↦ !(mkM2 c1 c2).get c3).Nodup :=
        E16.nodup_all.filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      have hset : (Finset.univ.filter fun c3 : E16 ↦ P c1 c2 c3) =
          (E16.all.filter fun c3 ↦ !(mkM2 c1 c2).get c3).toFinset := by
        ext c3
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_filter, E16.mem_all, Bool.not_eq_true', hP_iff, hg]
      exact congrArg Finset.card hset
    · have hgf : goodC12 c1 c2 = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro c3 _ hp
      exact hg ((hP_iff c1 c2 c3).mp hp).1
  simp only [hinner_card]
  -- Collapse ∑ over E16 to sumE16Non01
  have hsum_non01 : ∀ (f : E16 → ℕ), f .e0 = 0 → f .e1 = 0 →
      (∑ x : E16, f x) = sumE16Non01 f := by
    intro f h0 h1
    have hall : (∑ x : E16, f x) = (E16.all.map f).sum := by
      rw [← List.sum_toFinset _ E16.nodup_all]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp [E16.mem_all]
    rw [hall]
    change (([.e0, .e1, .e2, .e3, .e4, .e5, .e6, .e7, .e8, .e9, .e10, .e11, .e12, .e13, .e14,
      .e15] : List E16).map f).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      h0, h1, sumE16Non01]
    omega
  have hsum_congr : ∀ f g : E16 → ℕ, (∀ x : E16, x ≠ .e0 → x ≠ .e1 → f x = g x) →
      sumE16Non01 f = sumE16Non01 g := by
    intro f g h
    simp only [sumE16Non01, h .e2 (by decide) (by decide), h .e3 (by decide) (by decide),
      h .e4 (by decide) (by decide), h .e5 (by decide) (by decide),
      h .e6 (by decide) (by decide), h .e7 (by decide) (by decide),
      h .e8 (by decide) (by decide), h .e9 (by decide) (by decide),
      h .e10 (by decide) (by decide), h .e11 (by decide) (by decide),
      h .e12 (by decide) (by decide), h .e13 (by decide) (by decide),
      h .e14 (by decide) (by decide), h .e15 (by decide) (by decide)]
  have hbeq0 : E16.beq .e0 .e0 = true := rfl
  have hbeq1 : E16.beq .e1 .e1 = true := rfl
  rw [hsum_non01 _ (by simp [goodC12, goodC1, e16Ne, hbeq0])
    (by simp [goodC12, goodC1, e16Ne, hbeq1])]
  rw [e16Count3Fast]
  refine hsum_congr _ _ fun c1 hc1_0ne hc1_1ne ↦ ?_
  have hc1_0 : E16.beq c1 .e0 = false :=
    Bool.eq_false_iff.mpr fun h ↦ hc1_0ne ((E16.beq_eq_true_iff _ _).mp h)
  have hc1_1 : E16.beq c1 .e1 = false :=
    Bool.eq_false_iff.mpr fun h ↦ hc1_1ne ((E16.beq_eq_true_iff _ _).mp h)
  by_cases h1ab : E16.beq c1 a1 || E16.beq c1 b1
  · have hgf : ∀ c2, goodC12 c1 c2 = false := fun c2 ↦ by
      simp only [Bool.or_eq_true] at h1ab
      rcases h1ab with h | h <;> simp [goodC12, goodC1, e16Ne, h]
    simp [h1ab, hgf]
  · have h1ab_f : (E16.beq c1 a1 || E16.beq c1 b1) = false := Bool.eq_false_iff.mpr h1ab
    simp only [h1ab_f, Bool.false_eq_true, ↓reduceIte, Mask16.force_eq]
    rw [hsum_non01 _ (by simp [goodC12, e16Ne, hbeq0]) (by simp [goodC12, e16Ne, hbeq1])]
    refine hsum_congr _ _ fun c2 hc2_0ne hc2_1ne ↦ ?_
    have hc2_0 : E16.beq c2 .e0 = false :=
      Bool.eq_false_iff.mpr fun h ↦ hc2_0ne ((E16.beq_eq_true_iff _ _).mp h)
    have hc2_1 : E16.beq c2 .e1 = false :=
      Bool.eq_false_iff.mpr fun h ↦ hc2_1ne ((E16.beq_eq_true_iff _ _).mp h)
    simp only [Bool.or_eq_false_iff] at h1ab_f
    have hgc1 : goodC1 c1 = true := by simp [goodC1, e16Ne, hc1_0, hc1_1, h1ab_f.1, h1ab_f.2]
    simp only [goodC12, hgc1, Bool.true_and, e16Ne, hc2_0, hc2_1, Bool.not_false]
    cases E16.beq c2 c1 <;> cases E16.beq c2 a2 <;> cases E16.beq c2 b2 <;>
      cases E16.beq (E16.add (E16.mul a1 c2) (E16.mul a2 c1)) .e0 <;>
      cases E16.beq (E16.add (E16.mul b1 c2) (E16.mul b2 c1)) .e0 <;>
      cases E16.beq (E16.add ab12 (E16.add (E16.add (E16.mul a1 c2) (E16.mul a2 c1))
        (E16.add (E16.mul b1 c2) (E16.mul b2 c1)))) .e0 <;>
      cases E16.beq (E16.mul a1' (E16.add c2 .e1)) (E16.mul a2' (E16.add c1 .e1)) <;>
      cases E16.beq (E16.mul b1' (E16.add c2 .e1)) (E16.mul b2' (E16.add c1 .e1)) <;>
      simp [mkM2, mkM1, m0, a1', a2', a3', b1', b2', b3', ab12, ab13, ab23, ab12', ab13', ab23',
        ia1, ia2, ib1, ib2, ia1', ia2', ib1', ib2', ia12, ib12, ia1b1, ia2b2, iab12, iab12', a3b3]

private def e16CheckRoot (k : ℕ) : Bool :=
  let p := e16PairRoot k
  e16ValidPairB p.1 p.2 && Nat.beq (e16Count3Fast p.1 p.2) (e16PairRootVal k)

private def e16CheckRootTree : ℕ → ℕ → Bool
  | 0, lo => e16CheckRoot lo
  | d + 1, lo => e16CheckRootTree d lo && e16CheckRootTree d (lo + 2 ^ d)

private lemma e16CheckRootTree_spec (d lo : ℕ) (h : e16CheckRootTree d lo = true) :
    ∀ k, lo ≤ k → k < lo + 2 ^ d → e16CheckRoot k = true := by
  induction d generalizing lo with
  | zero =>
    intro k h1 h2
    have hk : k = lo := by omega
    exact hk ▸ h
  | succ m ih =>
    simp only [e16CheckRootTree, Bool.and_eq_true] at h
    intro k h1 h2
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    by_cases hlt : k < lo + 2 ^ m
    · exact ih lo h.1 k h1 hlt
    · exact ih (lo + 2 ^ m) h.2 k (by omega) (by omega)

private lemma e16Roots_0 : e16CheckRootTree 4 0 = true := rfl
private lemma e16Roots_16 : e16CheckRootTree 4 16 = true := rfl
private lemma e16Roots_32 : e16CheckRootTree 4 32 = true := rfl
private lemma e16Roots_48 : e16CheckRootTree 4 48 = true := rfl
private lemma e16Roots_64 : e16CheckRootTree 4 64 = true := rfl
private lemma e16Roots_80 : e16CheckRootTree 4 80 = true := rfl
private lemma e16Roots_96 : e16CheckRootTree 4 96 = true := rfl
private lemma e16Roots_112 : e16CheckRootTree 3 112 = true := rfl
private lemma e16Roots_120 : e16CheckRootTree 2 120 = true := rfl
private lemma e16Roots_124 : e16CheckRootTree 0 124 = true := rfl

private lemma repMDS4Count3_e16PairRoot (k : ℕ) (hk : k < 125) :
    repMDS4Count3 (e16RowToGF16 (e16PairRoot k).1) (e16RowToGF16 (e16PairRoot k).2) =
      e16PairRootVal k := by
  have hchk : e16CheckRoot k = true := by
    rcases (by omega : k < 16 ∨ (16 ≤ k ∧ k < 32) ∨ (32 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 64) ∨
      (64 ≤ k ∧ k < 80) ∨ (80 ≤ k ∧ k < 96) ∨ (96 ≤ k ∧ k < 112) ∨ (112 ≤ k ∧ k < 120) ∨
      (120 ≤ k ∧ k < 124) ∨ k = 124) with
      h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | rfl
    · exact e16CheckRootTree_spec 4 0 e16Roots_0 k (Nat.zero_le _) h
    · exact e16CheckRootTree_spec 4 16 e16Roots_16 k h1 h2
    · exact e16CheckRootTree_spec 4 32 e16Roots_32 k h1 h2
    · exact e16CheckRootTree_spec 4 48 e16Roots_48 k h1 h2
    · exact e16CheckRootTree_spec 4 64 e16Roots_64 k h1 h2
    · exact e16CheckRootTree_spec 4 80 e16Roots_80 k h1 h2
    · exact e16CheckRootTree_spec 4 96 e16Roots_96 k h1 h2
    · exact e16CheckRootTree_spec 3 112 e16Roots_112 k h1 h2
    · exact e16CheckRootTree_spec 2 120 e16Roots_120 k h1 h2
    · exact e16Roots_124
  simp only [e16CheckRoot, Bool.and_eq_true, Nat.beq_eq] at hchk
  rw [e16Count3Fast_eq _ _ hchk.1, hchk.2]

/-! #### Stage 2: Checked `pairGen` word evaluator and `4 × 13` chunk verification -/

private def e16PairGenChecked (k : Fin 7) (p : E16Pair) : Option E16Pair :=
  let ((a1, a2, a3), (b1, b2, b3)) := p
  if e16Ne a1 .e0 && e16Ne a2 .e0 && e16Ne a3 .e0 && e16Ne b1 .e0 then
    match k.1 with
    | 0 => some ((a2, a1, a3), (b2, b1, b3))
    | 1 => some ((a1, a3, a2), (b1, b3, b2))
    | 2 => e16ForcePair ((E16.add a1 .e1, E16.add a2 .e1, E16.add a3 .e1),
        (E16.add b1 .e1, E16.add b2 .e1, E16.add b3 .e1)) some
    | 3 => e16Force (E16.inv a1) fun ia1 ↦ e16Force (E16.inv b1) fun ib1 ↦
        e16ForcePair ((ia1, E16.mul a2 ia1, E16.mul a3 ia1),
          (ib1, E16.mul b2 ib1, E16.mul b3 ib1)) some
    | 4 => some ((b1, b2, b3), (a1, a2, a3))
    | 5 => e16Force (E16.inv a1) fun ia1 ↦ e16Force (E16.inv a2) fun ia2 ↦
        e16Force (E16.inv a3) fun ia3 ↦
        e16ForcePair ((ia1, ia2, ia3),
          (E16.mul b1 ia1, E16.mul b2 ia2, E16.mul b3 ia3)) some
    | _ => e16ForcePair ((E16.sq a1, E16.sq a2, E16.sq a3),
        (E16.sq b1, E16.sq b2, E16.sq b3)) some
  else none

private lemma e16PairGenChecked_preserves (k : Fin 7) (p q : E16Pair)
    (h : e16PairGenChecked k p = some q) :
    repMDS4Count3 (e16RowToGF16 q.1) (e16RowToGF16 q.2) =
      repMDS4Count3 (e16RowToGF16 p.1) (e16RowToGF16 p.2) := by
  rcases p with ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
  simp only [e16PairGenChecked] at h
  split_ifs at h with hnz
  simp only [Bool.and_eq_true, e16Ne_eq_true_iff] at hnz
  have h0 : ∀ x : E16, x ≠ .e0 → x.toGF16 ≠ 0 := fun x hx h0 ↦
    hx (E16.toGF16_injective (h0.trans E16.toGF16_e0.symm))
  have hr0 : a1.toGF16 ≠ 0 ∧ a2.toGF16 ≠ 0 ∧ a3.toGF16 ≠ 0 :=
    ⟨h0 _ hnz.1.1.1, h0 _ hnz.1.1.2, h0 _ hnz.1.2⟩
  have hr1 : b1.toGF16 ≠ 0 := h0 _ hnz.2
  have hpg := repMDS4Count3_pairGen k (a1.toGF16, a2.toGF16, a3.toGF16)
    (b1.toGF16, b2.toGF16, b3.toGF16) hr0 hr1
  fin_cases k
  · simp only [Option.some.injEq] at h; subst h; exact hpg
  · simp only [Option.some.injEq] at h; subst h; exact hpg
  · simp only [e16ForcePair_eq, Option.some.injEq] at h; subst h
    change repMDS4Count3 (a1.toGF16 + 1, a2.toGF16 + 1, a3.toGF16 + 1)
      (b1.toGF16 + 1, b2.toGF16 + 1, b3.toGF16 + 1) = _ at hpg
    simpa only [e16RowToGF16, E16.toGF16_add, E16.toGF16_e1] using hpg
  · simp only [e16Force_eq, e16ForcePair_eq, Option.some.injEq] at h; subst h
    change repMDS4Count3 (a1.toGF16⁻¹, a2.toGF16 * a1.toGF16⁻¹, a3.toGF16 * a1.toGF16⁻¹)
      (b1.toGF16⁻¹, b2.toGF16 * b1.toGF16⁻¹, b3.toGF16 * b1.toGF16⁻¹) = _ at hpg
    simpa only [e16RowToGF16, E16.toGF16_inv, E16.toGF16_mul] using hpg
  · simp only [Option.some.injEq] at h; subst h; exact hpg
  · simp only [e16Force_eq, e16ForcePair_eq, Option.some.injEq] at h; subst h
    change repMDS4Count3 (a1.toGF16⁻¹, a2.toGF16⁻¹, a3.toGF16⁻¹)
      (b1.toGF16 * a1.toGF16⁻¹, b2.toGF16 * a2.toGF16⁻¹, b3.toGF16 * a3.toGF16⁻¹) = _ at hpg
    simpa only [e16RowToGF16, E16.toGF16_inv, E16.toGF16_mul] using hpg
  · simp only [e16ForcePair_eq, Option.some.injEq] at h; subst h
    change repMDS4Count3 (a1.toGF16 ^ 2, a2.toGF16 ^ 2, a3.toGF16 ^ 2)
      (b1.toGF16 ^ 2, b2.toGF16 ^ 2, b3.toGF16 ^ 2) = _ at hpg
    simpa only [e16RowToGF16, E16.toGF16_sq] using hpg

private def e16PairMoveChecked (m : ℕ) (p : E16Pair) : Option E16Pair :=
  match m with
  | 1 => e16PairGenChecked 0 p
  | 2 => e16PairGenChecked 1 p
  | 3 => e16PairGenChecked 2 p
  | 4 => e16PairGenChecked 3 p
  | 5 => e16PairGenChecked 4 p
  | 6 => e16PairGenChecked 5 p
  | 7 => e16PairGenChecked 6 p
  | 8 => (e16PairGenChecked 6 p).bind (e16PairGenChecked 6)
  | 9 => ((e16PairGenChecked 6 p).bind (e16PairGenChecked 6)).bind (e16PairGenChecked 6)
  | 10 => (e16PairGenChecked 0 p).bind (e16PairGenChecked 1)
  | 11 => (e16PairGenChecked 1 p).bind (e16PairGenChecked 0)
  | 12 => ((e16PairGenChecked 0 p).bind (e16PairGenChecked 1)).bind (e16PairGenChecked 0)
  | 13 => (e16PairGenChecked 2 p).bind (e16PairGenChecked 3)
  | 14 => (e16PairGenChecked 3 p).bind (e16PairGenChecked 2)
  | 15 => ((e16PairGenChecked 4 p).bind (e16PairGenChecked 5)).bind (e16PairGenChecked 4)
  | _ => none

private lemma e16PairMoveChecked_preserves (m : ℕ) (p q : E16Pair)
    (h : e16PairMoveChecked m p = some q) :
    repMDS4Count3 (e16RowToGF16 q.1) (e16RowToGF16 q.2) =
      repMDS4Count3 (e16RowToGF16 p.1) (e16RowToGF16 p.2) := by
  have hbind2 : ∀ {k1 k2 : Fin 7} {u w : E16Pair},
      (e16PairGenChecked k1 u).bind (e16PairGenChecked k2) = some w →
      repMDS4Count3 (e16RowToGF16 w.1) (e16RowToGF16 w.2) =
        repMDS4Count3 (e16RowToGF16 u.1) (e16RowToGF16 u.2) := by
    intro k1 k2 u w hb
    rcases Option.bind_eq_some_iff.mp hb with ⟨v, hv, hw⟩
    exact (e16PairGenChecked_preserves k2 v w hw).trans (e16PairGenChecked_preserves k1 u v hv)
  have hbind3 : ∀ {k1 k2 k3 : Fin 7} {u w : E16Pair},
      ((e16PairGenChecked k1 u).bind (e16PairGenChecked k2)).bind (e16PairGenChecked k3) =
        some w →
      repMDS4Count3 (e16RowToGF16 w.1) (e16RowToGF16 w.2) =
        repMDS4Count3 (e16RowToGF16 u.1) (e16RowToGF16 u.2) := by
    intro k1 k2 k3 u w hb
    rcases Option.bind_eq_some_iff.mp hb with ⟨v, hv, hw⟩
    exact (e16PairGenChecked_preserves k3 v w hw).trans (hbind2 hv)
  match m with
  | 1 => exact e16PairGenChecked_preserves 0 p q h
  | 2 => exact e16PairGenChecked_preserves 1 p q h
  | 3 => exact e16PairGenChecked_preserves 2 p q h
  | 4 => exact e16PairGenChecked_preserves 3 p q h
  | 5 => exact e16PairGenChecked_preserves 4 p q h
  | 6 => exact e16PairGenChecked_preserves 5 p q h
  | 7 => exact e16PairGenChecked_preserves 6 p q h
  | 8 => exact hbind2 h
  | 9 => exact hbind3 h
  | 10 => exact hbind2 h
  | 11 => exact hbind2 h
  | 12 => exact hbind3 h
  | 13 => exact hbind2 h
  | 14 => exact hbind2 h
  | 15 => exact hbind3 h
  | 0 | _ + 16 => simp [e16PairMoveChecked] at h

private def applyPairWord : ℕ → ℕ → E16Pair → Option E16Pair
  | 0, 0, p => some p
  | 0, _ + 1, _ => none
  | _ + 1, 0, p => some p
  | fuel + 1, w, p => (e16PairMoveChecked (w % 16) p).bind (applyPairWord fuel (w / 16))

private lemma applyPairWord_preserves (fuel w : ℕ) (p q : E16Pair)
    (h : applyPairWord fuel w p = some q) :
    repMDS4Count3 (e16RowToGF16 q.1) (e16RowToGF16 q.2) =
      repMDS4Count3 (e16RowToGF16 p.1) (e16RowToGF16 p.2) := by
  induction fuel generalizing w p with
  | zero =>
    cases w with
    | zero => simp only [applyPairWord, Option.some.injEq] at h; subst h; rfl
    | succ _ => simp [applyPairWord] at h
  | succ f ih =>
    cases w with
    | zero => simp only [applyPairWord, Option.some.injEq] at h; subst h; rfl
    | succ w' =>
      simp only [applyPairWord] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨v, hv, hq⟩
      exact (ih _ _ hq).trans (e16PairMoveChecked_preserves _ _ _ hv)

private def e16ValidR1sFor (r0 : E16Row) (b1 : E16) : List (E16 × E16) :=
  E16.all.flatMap fun b2 ↦
    (E16.all.filter fun b3 ↦ e16ValidPairB r0 (b1, b2, b3)).map fun b3 ↦ (b2, b3)

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private def checkTree {α : Type*} (step : α → ℕ → Option ℕ) :
    ℕ → List α → List ℕ → Option (ℕ × List α × List ℕ)
  | _, [], [] => some (0, [], [])
  | _, [], _ :: _ => none
  | _, _ :: _, [] => none
  | 0, x :: xs, c :: cs =>
    match step x c with
    | some v => some (v, xs, cs)
    | none => none
  | d + 1, x :: xs, c :: cs =>
    match checkTree step d (x :: xs) (c :: cs) with
    | some (v1, xs1, cs1) =>
      match checkTree step d xs1 cs1 with
      | some (v2, xs2, cs2) => some (v1 + v2, xs2, cs2)
      | none => none
    | none => none

private def checkListTree {α : Type*} (step : α → ℕ → Option ℕ)
    (d : ℕ) (xs : List α) (cs : List ℕ) : Option ℕ :=
  match checkTree step d xs cs with
  | some (s, [], []) => some s
  | _ => none

private lemma checkTree_spec {α : Type*} (step : α → ℕ → Option ℕ) (f : α → ℕ)
    (hstep : ∀ x c v, step x c = some v → f x = v) :
    ∀ (d : ℕ) (xs xs' : List α) (cs cs' : List ℕ) (s : ℕ),
      checkTree step d xs cs = some (s, xs', cs') →
      (xs.map f).sum = s + (xs'.map f).sum := by
  intro d; induction d with
  | zero =>
    intro xs xs' cs cs' s h
    match xs, cs with
    | [], [] =>
      simp only [checkTree, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩; simp
    | [], _ :: _ | _ :: _, [] => simp [checkTree] at h
    | x :: xs, c :: cs =>
      simp only [checkTree] at h
      cases hs : step x c with
      | none => simp [hs] at h
      | some v =>
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, _⟩; simp [hstep x c v hs]
  | succ d ih =>
    intro xs xs' cs cs' s h
    match xs, cs with
    | [], [] =>
      simp only [checkTree, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩; simp
    | [], _ :: _ | _ :: _, [] => simp [checkTree] at h
    | x :: xs, c :: cs =>
      simp only [checkTree] at h
      cases h1 : checkTree step d (x :: xs) (c :: cs) with
      | none => simp [h1] at h
      | some res1 =>
        rcases res1 with ⟨v1, xs1, cs1⟩; simp only [h1] at h
        cases h2 : checkTree step d xs1 cs1 with
        | none => simp [h2] at h
        | some res2 =>
          rcases res2 with ⟨v2, xs2, cs2⟩
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, _⟩
          have eq1 := ih (x :: xs) xs1 (c :: cs) cs1 v1 h1
          have eq2 := ih xs1 xs2 cs1 cs2 v2 h2
          omega

private lemma checkListTree_spec {α : Type*} (step : α → ℕ → Option ℕ) (f : α → ℕ)
    (hstep : ∀ x c v, step x c = some v → f x = v)
    (d : ℕ) (xs : List α) (cs : List ℕ) (S : ℕ)
    (h : checkListTree step d xs cs = some S) :
    (xs.map f).sum = S := by
  simp only [checkListTree] at h
  cases ht : checkTree step d xs cs with
  | none => simp only [ht, reduceCtorEq] at h
  | some res =>
    rcases res with ⟨s, xs', cs'⟩
    match xs', cs' with
    | [], [] =>
      simp only [ht, Option.some.injEq] at h
      subst h; simpa using checkTree_spec step f hstep d xs [] cs [] s ht
    | [], _ :: _ | _ :: _, [] | _ :: _, _ :: _ => simp only [ht, reduceCtorEq] at h

private def e16PairStep (r0 : E16Row) (b1 : E16) (p : E16 × E16) (code : ℕ) : Option ℕ :=
  let k := code % 128
  let w := code / 128
  if Nat.blt k 125 then
    match applyPairWord 11 w (r0, (b1, p.1, p.2)) with
    | some q => if e16PairBeq q (e16PairRoot k) then some (e16PairRootVal k) else none
    | none => none
  else none

private lemma e16PairStep_spec (r0 : E16Row) (b1 : E16) (p : E16 × E16) (code v : ℕ)
    (h : e16PairStep r0 b1 p code = some v) :
    repMDS4Count3 (e16RowToGF16 r0) (e16RowToGF16 (b1, p.1, p.2)) = v := by
  simp only [e16PairStep] at h
  split_ifs at h with hk
  have hk_lt : code % 128 < 125 := by simpa [Nat.blt_eq] using hk
  cases hw : applyPairWord 11 (code / 128) (r0, (b1, p.1, p.2)) with
  | none => simp [hw] at h
  | some q =>
    simp only [hw] at h
    split_ifs at h with hq
    simp only [Option.some.injEq] at h
    subst h
    have hq_eq : q = e16PairRoot (code % 128) := (e16PairBeq_eq_true_iff q _).mp hq
    rw [← applyPairWord_preserves 11 (code / 128) _ q hw, hq_eq]
    exact repMDS4Count3_e16PairRoot (code % 128) hk_lt

private def e16CheckPairChunk (ri : ℕ) (b1 : E16) : Option ℕ :=
  checkListTree (e16PairStep (e16RowRep ri) b1) 8
    (e16ValidR1sFor (e16RowRep ri) b1) (e16PairCerts ri b1)

private lemma e16CheckPairChunk_eq (ri : ℕ) (b1 : E16) (S : ℕ)
    (h : e16CheckPairChunk ri b1 = some S) :
    (∑ b2 : E16, ∑ b3 : E16,
        repMDS4Count3 (e16RowToGF16 (e16RowRep ri)) (b1.toGF16, b2.toGF16, b3.toGF16)) = S := by
  classical
  let r0 := e16RowRep ri
  have hlist : ((e16ValidR1sFor r0 b1).map fun p ↦
      repMDS4Count3 (e16RowToGF16 r0) (e16RowToGF16 (b1, p.1, p.2))).sum = S :=
    checkListTree_spec (e16PairStep r0 b1) _ (e16PairStep_spec r0 b1) 8 _ _ S h
  rw [← hlist]
  have hzero : ∀ b2 b3 : E16, e16ValidPairB r0 (b1, b2, b3) = false →
      repMDS4Count3 (e16RowToGF16 r0) (b1.toGF16, b2.toGF16, b3.toGF16) = 0 := by
    intro b2 b3 hf
    rw [repMDS4Count3_eq_card, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨r2, hmds⟩ ↦ ?_⟩
    have hV : ValidTwoRows (e16RowToGF16 r0) (e16RowToGF16 (b1, b2, b3)) :=
      ((isMDSMatrix_repMatrix_rows3_iff _ _ _).mp hmds).1
    have ht : e16ValidPairB r0 (b1, b2, b3) = true := (e16ValidPairB_eq_true_iff _ _).mpr hV
    exact Bool.false_ne_true (hf.symm.trans ht)
  have hsum_e16 : ∀ f : E16 → ℕ, (∑ x : E16, f x) = (E16.all.map f).sum := fun f ↦ by
    rw [← List.sum_toFinset _ E16.nodup_all]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp [E16.mem_all]
  simp only [hsum_e16, e16ValidR1sFor, List.map_flatMap, list_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun b2 _ ↦ ?_)
  rw [List.map_map]
  have hfilt_sum : ∀ (l : List E16),
      (l.map fun b3 ↦ repMDS4Count3 (e16RowToGF16 r0) (b1.toGF16, b2.toGF16, b3.toGF16)).sum =
      ((l.filter fun b3 ↦ e16ValidPairB r0 (b1, b2, b3)).map fun b3 ↦
        repMDS4Count3 (e16RowToGF16 r0) (b1.toGF16, b2.toGF16, b3.toGF16)).sum := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hx : e16ValidPairB r0 (b1, b2, x) with
      | false => simp [hzero b2 x hx, ih]
      | true => simp [ih]
  exact hfilt_sum E16.all

private abbrev chkP := e16CheckPairChunk

-- Verified chunk sums for rep_0..rep_3 (grouped in <= 2 nonzero chunks per lemma)
private lemma e16C_0_012 : chkP 0 .e0 = some 0 ∧ chkP 0 .e1 = some 0 ∧ chkP 0 .e2 = some 0 :=
  ⟨rfl, rfl, rfl⟩
private lemma e16C_0_34 : chkP 0 .e3 = some 17038 ∧ chkP 0 .e4 = some 17038 := ⟨rfl, rfl⟩
private lemma e16C_0_56 : chkP 0 .e5 = some 15646 ∧ chkP 0 .e6 = some 15675 := ⟨rfl, rfl⟩
private lemma e16C_0_78 : chkP 0 .e7 = some 15675 ∧ chkP 0 .e8 = some 15884 := ⟨rfl, rfl⟩
private lemma e16C_0_9a : chkP 0 .e9 = some 18324 ∧ chkP 0 .e10 = some 15675 := ⟨rfl, rfl⟩
private lemma e16C_0_bc : chkP 0 .e11 = some 15884 ∧ chkP 0 .e12 = some 15884 := ⟨rfl, rfl⟩
private lemma e16C_0_de : chkP 0 .e13 = some 15675 ∧ chkP 0 .e14 = some 15884 := ⟨rfl, rfl⟩
private lemma e16C_0_f : chkP 0 .e15 = some 18324 := rfl

private lemma e16C_1_012 : chkP 1 .e0 = some 0 ∧ chkP 1 .e1 = some 0 ∧ chkP 1 .e2 = some 0 :=
  ⟨rfl, rfl, rfl⟩
private lemma e16C_1_34 : chkP 1 .e3 = some 17038 ∧ chkP 1 .e4 = some 15317 := ⟨rfl, rfl⟩
private lemma e16C_1_56 : chkP 1 .e5 = some 15283 ∧ chkP 1 .e6 = some 15865 := ⟨rfl, rfl⟩
private lemma e16C_1_78 : chkP 1 .e7 = some 17356 ∧ chkP 1 .e8 = some 17361 := ⟨rfl, rfl⟩
private lemma e16C_1_9a : chkP 1 .e9 = some 17001 ∧ chkP 1 .e10 = some 15423 := ⟨rfl, rfl⟩
private lemma e16C_1_bc : chkP 1 .e11 = some 15867 ∧ chkP 1 .e12 = some 15635 := ⟨rfl, rfl⟩
private lemma e16C_1_de : chkP 1 .e13 = some 17056 ∧ chkP 1 .e14 = some 15836 := ⟨rfl, rfl⟩
private lemma e16C_1_f : chkP 1 .e15 = some 17352 := rfl

private lemma e16C_2_012 : chkP 2 .e0 = some 0 ∧ chkP 2 .e1 = some 0 ∧ chkP 2 .e2 = some 0 :=
  ⟨rfl, rfl, rfl⟩
private lemma e16C_2_34 : chkP 2 .e3 = some 15788 ∧ chkP 2 .e4 = some 15475 := ⟨rfl, rfl⟩
private lemma e16C_2_56 : chkP 2 .e5 = some 15645 ∧ chkP 2 .e6 = some 16997 := ⟨rfl, rfl⟩
private lemma e16C_2_78 : chkP 2 .e7 = some 16997 ∧ chkP 2 .e8 = some 16993 := ⟨rfl, rfl⟩
private lemma e16C_2_9a : chkP 2 .e9 = some 15865 ∧ chkP 2 .e10 = some 15883 := ⟨rfl, rfl⟩
private lemma e16C_2_bc : chkP 2 .e11 = some 16786 ∧ chkP 2 .e12 = some 16786 := ⟨rfl, rfl⟩
private lemma e16C_2_de : chkP 2 .e13 = some 15883 ∧ chkP 2 .e14 = some 16993 := ⟨rfl, rfl⟩
private lemma e16C_2_f : chkP 2 .e15 = some 15865 := rfl

private lemma e16C_3_012 : chkP 3 .e0 = some 0 ∧ chkP 3 .e1 = some 0 ∧ chkP 3 .e2 = some 0 :=
  ⟨rfl, rfl, rfl⟩
private lemma e16C_3_34 : chkP 3 .e3 = some 15544 ∧ chkP 3 .e4 = some 15715 := ⟨rfl, rfl⟩
private lemma e16C_3_56 : chkP 3 .e5 = some 16048 ∧ chkP 3 .e6 = some 18926 := ⟨rfl, rfl⟩
private lemma e16C_3_78 : chkP 3 .e7 = some 15737 ∧ chkP 3 .e8 = some 15737 := ⟨rfl, rfl⟩
private lemma e16C_3_9a : chkP 3 .e9 = some 15544 ∧ chkP 3 .e10 = some 17245 := ⟨rfl, rfl⟩
private lemma e16C_3_bc : chkP 3 .e11 = some 18926 ∧ chkP 3 .e12 = some 15738 := ⟨rfl, rfl⟩
private lemma e16C_3_de : chkP 3 .e13 = some 15738 ∧ chkP 3 .e14 = some 17245 := ⟨rfl, rfl⟩
private lemma e16C_3_f : chkP 3 .e15 = some 15715 := rfl

private lemma repMDS4Count23_eq_sum_b1 (ri : ℕ) :
    repMDS4Count23 (e16RowToGF16 (e16RowRep ri)) =
      (([.e0, .e1, .e2, .e3, .e4, .e5, .e6, .e7, .e8, .e9, .e10, .e11, .e12, .e13, .e14,
        .e15] : List E16).map fun b1 ↦ ∑ b2 : E16, ∑ b3 : E16,
        repMDS4Count3 (e16RowToGF16 (e16RowRep ri)) (b1.toGF16, b2.toGF16, b3.toGF16)).sum := by
  rw [repMDS4Count23_eq_sum_count3, ← Fintype.sum_equiv e16RowEquiv
    (fun r ↦ repMDS4Count3 (e16RowToGF16 (e16RowRep ri)) (e16RowToGF16 r))
    (fun r ↦ repMDS4Count3 (e16RowToGF16 (e16RowRep ri)) r) (fun _ ↦ rfl)]
  have hsplit : ∑ r1 : E16Row, repMDS4Count3 (e16RowToGF16 (e16RowRep ri)) (e16RowToGF16 r1) =
      ∑ b1 : E16, ∑ b2 : E16, ∑ b3 : E16,
        repMDS4Count3 (e16RowToGF16 (e16RowRep ri)) (b1.toGF16, b2.toGF16, b3.toGF16) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let sw : E16Row ≃ (E16 × E16) × E16 := (Equiv.prodAssoc E16 E16 E16).symm
    exact Fintype.sum_equiv sw _ _ fun ⟨_, _, _⟩ ↦ rfl
  change _ = (E16.all.map _).sum
  rw [hsplit, ← List.sum_toFinset _ E16.nodup_all]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp [E16.mem_all]

private lemma repMDS4Count23_e16RowRep (k : ℕ) (hk : k < 4) :
    repMDS4Count23 (e16RowToGF16 (e16RowRep k)) = e16RowRepVal k := by
  have hsum : ∀ (ri v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : ℕ),
      chkP ri .e0 = some 0 ∧ chkP ri .e1 = some 0 ∧ chkP ri .e2 = some 0 →
      chkP ri .e3 = some v3 ∧ chkP ri .e4 = some v4 →
      chkP ri .e5 = some v5 ∧ chkP ri .e6 = some v6 →
      chkP ri .e7 = some v7 ∧ chkP ri .e8 = some v8 →
      chkP ri .e9 = some v9 ∧ chkP ri .e10 = some v10 →
      chkP ri .e11 = some v11 ∧ chkP ri .e12 = some v12 →
      chkP ri .e13 = some v13 ∧ chkP ri .e14 = some v14 →
      chkP ri .e15 = some v15 →
      repMDS4Count23 (e16RowToGF16 (e16RowRep ri)) =
        v3 + v4 + v5 + v6 + v7 + v8 + v9 + v10 + v11 + v12 + v13 + v14 + v15 := by
    intro ri v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 h012 h34 h56 h78 h9a hbc hde hf
    rw [repMDS4Count23_eq_sum_b1 ri]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      e16CheckPairChunk_eq ri .e0 0 h012.1, e16CheckPairChunk_eq ri .e1 0 h012.2.1,
      e16CheckPairChunk_eq ri .e2 0 h012.2.2, e16CheckPairChunk_eq ri .e3 _ h34.1,
      e16CheckPairChunk_eq ri .e4 _ h34.2, e16CheckPairChunk_eq ri .e5 _ h56.1,
      e16CheckPairChunk_eq ri .e6 _ h56.2, e16CheckPairChunk_eq ri .e7 _ h78.1,
      e16CheckPairChunk_eq ri .e8 _ h78.2, e16CheckPairChunk_eq ri .e9 _ h9a.1,
      e16CheckPairChunk_eq ri .e10 _ h9a.2, e16CheckPairChunk_eq ri .e11 _ hbc.1,
      e16CheckPairChunk_eq ri .e12 _ hbc.2, e16CheckPairChunk_eq ri .e13 _ hde.1,
      e16CheckPairChunk_eq ri .e14 _ hde.2, e16CheckPairChunk_eq ri .e15 _ hf]
    omega
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · exact hsum 0 _ _ _ _ _ _ _ _ _ _ _ _ _ e16C_0_012 e16C_0_34 e16C_0_56 e16C_0_78 e16C_0_9a
      e16C_0_bc e16C_0_de e16C_0_f
  · exact hsum 1 _ _ _ _ _ _ _ _ _ _ _ _ _ e16C_1_012 e16C_1_34 e16C_1_56 e16C_1_78 e16C_1_9a
      e16C_1_bc e16C_1_de e16C_1_f
  · exact hsum 2 _ _ _ _ _ _ _ _ _ _ _ _ _ e16C_2_012 e16C_2_34 e16C_2_56 e16C_2_78 e16C_2_9a
      e16C_2_bc e16C_2_de e16C_2_f
  · exact hsum 3 _ _ _ _ _ _ _ _ _ _ _ _ _ e16C_3_012 e16C_3_34 e16C_3_56 e16C_3_78 e16C_3_9a
      e16C_3_bc e16C_3_de e16C_3_f

/-! #### Stage 1: Checked `rowGen` + `inv` word evaluator and `364` sorted rows -/

private def e16RowGenChecked (k : Fin 6) (r : E16Row) : Option E16Row :=
  let (a, b, c) := r
  if e16Ne a .e0 && e16Ne b .e0 && e16Ne c .e0 then
    match k.1 with
    | 0 => some (b, a, c)
    | 1 => some (a, c, b)
    | 2 => e16ForceRow (E16.add a .e1, E16.add b .e1, E16.add c .e1) some
    | 3 => e16Force (E16.inv a) fun ia ↦ e16ForceRow (ia, E16.mul b ia, E16.mul c ia) some
    | 4 => e16ForceRow (E16.sq a, E16.sq b, E16.sq c) some
    | _ => e16ForceRow (E16.inv a, E16.inv b, E16.inv c) some
  else none

private lemma e16RowGenChecked_preserves (k : Fin 6) (r s : E16Row)
    (h : e16RowGenChecked k r = some s) :
    repMDS4Count23 (e16RowToGF16 s) = repMDS4Count23 (e16RowToGF16 r) := by
  rcases r with ⟨a, b, c⟩
  simp only [e16RowGenChecked] at h
  split_ifs at h with hnz
  simp only [Bool.and_eq_true, e16Ne_eq_true_iff] at hnz
  have h0 : ∀ x : E16, x ≠ .e0 → x.toGF16 ≠ 0 := fun x hx h0 ↦
    hx (E16.toGF16_injective (h0.trans E16.toGF16_e0.symm))
  have ha : a.toGF16 ≠ 0 := h0 _ hnz.1.1
  have hb : b.toGF16 ≠ 0 := h0 _ hnz.1.2
  have hc : c.toGF16 ≠ 0 := h0 _ hnz.2
  fin_cases k
  · simp only [Option.some.injEq] at h; subst h
    exact repMDS4Count23_rowGen 0 (a.toGF16, b.toGF16, c.toGF16) (by simp)
  · simp only [Option.some.injEq] at h; subst h
    exact repMDS4Count23_rowGen 1 (a.toGF16, b.toGF16, c.toGF16) (by simp)
  · simp only [e16ForceRow_eq, Option.some.injEq] at h; subst h
    have h2 := repMDS4Count23_rowGen 2 (a.toGF16, b.toGF16, c.toGF16) (by simp)
    change repMDS4Count23 (a.toGF16 + 1, b.toGF16 + 1, c.toGF16 + 1) = _ at h2
    simpa only [e16RowToGF16, E16.toGF16_add, E16.toGF16_e1] using h2
  · simp only [e16Force_eq, e16ForceRow_eq, Option.some.injEq] at h; subst h
    have h3 := repMDS4Count23_rowGen 3 (a.toGF16, b.toGF16, c.toGF16) (fun _ ↦ ha)
    change repMDS4Count23 (a.toGF16⁻¹, b.toGF16 * a.toGF16⁻¹, c.toGF16 * a.toGF16⁻¹) = _ at h3
    simpa only [e16RowToGF16, E16.toGF16_inv, E16.toGF16_mul] using h3
  · simp only [e16ForceRow_eq, Option.some.injEq] at h; subst h
    have h4 := repMDS4Count23_rowGen 4 (a.toGF16, b.toGF16, c.toGF16) (by simp)
    change repMDS4Count23 (a.toGF16 ^ 2, b.toGF16 ^ 2, c.toGF16 ^ 2) = _ at h4
    simpa only [e16RowToGF16, E16.toGF16_sq] using h4
  · simp only [e16ForceRow_eq, Option.some.injEq] at h; subst h
    simpa only [e16RowToGF16, E16.toGF16_inv] using
      repMDS4Count23_inv (a.toGF16, b.toGF16, c.toGF16) ⟨ha, hb, hc⟩

private def e16RowMoveChecked (m : ℕ) (r : E16Row) : Option E16Row :=
  match m with
  | 1 => e16RowGenChecked 0 r
  | 2 => e16RowGenChecked 1 r
  | 3 => e16RowGenChecked 2 r
  | 4 => e16RowGenChecked 3 r
  | 5 => e16RowGenChecked 4 r
  | 6 => e16RowGenChecked 5 r
  | 7 => (e16RowGenChecked 4 r).bind (e16RowGenChecked 4)
  | _ => none

private lemma e16RowMoveChecked_preserves (m : ℕ) (r s : E16Row)
    (h : e16RowMoveChecked m r = some s) :
    repMDS4Count23 (e16RowToGF16 s) = repMDS4Count23 (e16RowToGF16 r) := by
  match m with
  | 1 => exact e16RowGenChecked_preserves 0 r s h
  | 2 => exact e16RowGenChecked_preserves 1 r s h
  | 3 => exact e16RowGenChecked_preserves 2 r s h
  | 4 => exact e16RowGenChecked_preserves 3 r s h
  | 5 => exact e16RowGenChecked_preserves 4 r s h
  | 6 => exact e16RowGenChecked_preserves 5 r s h
  | 7 =>
    rcases Option.bind_eq_some_iff.mp h with ⟨v, hv, hs⟩
    exact (e16RowGenChecked_preserves 4 v s hs).trans (e16RowGenChecked_preserves 4 r v hv)
  | 0 | _ + 8 => simp [e16RowMoveChecked] at h

private def applyRowWord : ℕ → ℕ → E16Row → Option E16Row
  | 0, 0, r => some r
  | 0, _ + 1, _ => none
  | _ + 1, 0, r => some r
  | fuel + 1, w, r => (e16RowMoveChecked (w % 8) r).bind (applyRowWord fuel (w / 8))

private lemma applyRowWord_preserves (fuel w : ℕ) (r s : E16Row)
    (h : applyRowWord fuel w r = some s) :
    repMDS4Count23 (e16RowToGF16 s) = repMDS4Count23 (e16RowToGF16 r) := by
  induction fuel generalizing w r with
  | zero =>
    cases w with
    | zero => simp only [applyRowWord, Option.some.injEq] at h; subst h; rfl
    | succ _ => simp [applyRowWord] at h
  | succ f ih =>
    cases w with
    | zero => simp only [applyRowWord, Option.some.injEq] at h; subst h; rfl
    | succ w' =>
      simp only [applyRowWord] at h
      rcases Option.bind_eq_some_iff.mp h with ⟨v, hv, hs⟩
      exact (ih _ _ hs).trans (e16RowMoveChecked_preserves _ _ _ hv)

private def e16SortedRowsFor (a : E16) : List (E16 × E16) :=
  (E16.all.filter fun b ↦ E16.blt a b).flatMap fun b ↦
    (E16.all.filter fun c ↦ E16.blt b c).map fun c ↦ (b, c)

private def e16RowStep (a : E16) (p : E16 × E16) (code : ℕ) : Option ℕ :=
  let k := code % 4
  let w := code / 4
  if Nat.blt k 4 then
    match applyRowWord 12 w (a, p.1, p.2) with
    | some s => if e16RowBeq s (e16RowRep k) then some (e16RowRepVal k) else none
    | none => none
  else none

private lemma e16RowStep_spec (a : E16) (p : E16 × E16) (code v : ℕ)
    (h : e16RowStep a p code = some v) :
    repMDS4Count23 (e16RowToGF16 (a, p.1, p.2)) = v := by
  simp only [e16RowStep] at h
  split_ifs at h with hk
  have hk_lt : code % 4 < 4 := by simpa [Nat.blt_eq] using hk
  cases hw : applyRowWord 12 (code / 4) (a, p.1, p.2) with
  | none => simp [hw] at h
  | some s =>
    simp only [hw] at h
    split_ifs at h with hs
    simp only [Option.some.injEq] at h
    subst h
    have hs_eq : s = e16RowRep (code % 4) := (e16RowBeq_eq_true_iff s _).mp hs
    rw [← applyRowWord_preserves 12 (code / 4) _ s hw, hs_eq]
    exact repMDS4Count23_e16RowRep (code % 4) hk_lt

private def e16CheckRowChunk (a : E16) : Option ℕ :=
  checkListTree (e16RowStep a) 8 (e16SortedRowsFor a) (e16RowCerts a)

private lemma e16CheckRowChunk_eq (a : E16) (S : ℕ) (h : e16CheckRowChunk a = some S) :
    ((e16SortedRowsFor a).map fun p ↦ repMDS4Count23 (e16RowToGF16 (a, p.1, p.2))).sum = S :=
  checkListTree_spec (e16RowStep a) _ (e16RowStep_spec a) 8 _ _ S h

private lemma e16R_e2 : e16CheckRowChunk .e2 = some 16579452 := rfl
private lemma e16R_e3 : e16CheckRowChunk .e3 = some 14029908 := rfl
private lemma e16R_e4 : e16CheckRowChunk .e4 = some 11692970 := rfl
private lemma e16R_e5 : e16CheckRowChunk .e5 = some 9568638 := rfl
private lemma e16R_e6 : e16CheckRowChunk .e6 = some 7649304 := rfl
private lemma e16R_e7 : e16CheckRowChunk .e7 = some 5953656 := rfl
private lemma e16R_e8 : e16CheckRowChunk .e8 = some 4461486 := rfl
private lemma e16R_e9 : e16CheckRowChunk .e9 = some 3186714 := rfl
private lemma e16R_e10 : e16CheckRowChunk .e10 = some 2124548 := rfl
private lemma e16R_e11 : e16CheckRowChunk .e11 = some 1274556 := rfl
private lemma e16R_e12 : e16CheckRowChunk .e12 = some 637386 := rfl
private lemma e16R_e13 : e16CheckRowChunk .e13 = some 212606 := rfl
private lemma e16R_e14 : e16CheckRowChunk .e14 = some 0 := rfl
private lemma e16R_e15 : e16CheckRowChunk .e15 = some 0 := rfl

private def e16Sort3 (r : E16Row) : E16Row :=
  let r1 := if E16.blt r.2.1 r.1 then (r.2.1, r.1, r.2.2) else r
  let r2 := if E16.blt r1.2.2 r1.2.1 then (r1.1, r1.2.2, r1.2.1) else r1
  if E16.blt r2.2.1 r2.1 then (r2.2.1, r2.1, r2.2.2) else r2

private lemma repMDS4Count23_e16Sort3 (r : E16Row) :
    repMDS4Count23 (e16RowToGF16 (e16Sort3 r)) = repMDS4Count23 (e16RowToGF16 r) := by
  have h0 : ∀ u : E16Row, repMDS4Count23 (e16RowToGF16 (u.2.1, u.1, u.2.2)) =
      repMDS4Count23 (e16RowToGF16 u) := fun u ↦
    repMDS4Count23_rowGen 0 (e16RowToGF16 u) (by simp)
  have h1 : ∀ u : E16Row, repMDS4Count23 (e16RowToGF16 (u.1, u.2.2, u.2.1)) =
      repMDS4Count23 (e16RowToGF16 u) := fun u ↦
    repMDS4Count23_rowGen 1 (e16RowToGF16 u) (by simp)
  rcases r with ⟨a, b, c⟩
  dsimp only [e16Sort3]
  split_ifs
  · exact (h0 (b, c, a)).trans ((h1 (b, a, c)).trans (h0 (a, b, c)))
  · exact (h1 (b, a, c)).trans (h0 (a, b, c))
  · exact (h0 (b, a, c)).trans (h0 (a, b, c))
  · exact h0 (a, b, c)
  · exact (h0 (a, c, b)).trans (h1 (a, b, c))
  · exact h1 (a, b, c)
  · rfl

private lemma e16Sort3_spec (r : E16Row) (h : e16ValidRowB r = true) :
    let s := e16Sort3 r
    e16ValidRowB s = true ∧ s.1.toNat < s.2.1.toNat ∧ s.2.1.toNat < s.2.2.toNat ∧
      ({s.1, s.2.1, s.2.2} : Finset E16) = {r.1, r.2.1, r.2.2} := by
  have htoNat_inj : Function.Injective E16.toNat := fun x y heq ↦ by
    cases x <;> cases y <;> first | rfl | exact absurd heq (by decide)
  have hlt : ∀ x y : E16, E16.blt x y = true ↔ x.toNat < y.toNat := E16.blt_eq_true_iff
  have hvalid_swap0 : ∀ u : E16Row, e16ValidRowB u = true →
      e16ValidRowB (u.2.1, u.1, u.2.2) = true := fun ⟨a, b, c⟩ hu ↦ by
    simp only [e16ValidRowB, Bool.and_eq_true, e16Ne_eq_true_iff] at hu ⊢
    rcases hu with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h3, h4⟩, h1⟩, h2⟩, h5⟩, h6⟩, h7.symm⟩, h9⟩, h8⟩
  have hvalid_swap1 : ∀ u : E16Row, e16ValidRowB u = true →
      e16ValidRowB (u.1, u.2.2, u.2.1) = true := fun ⟨a, b, c⟩ hu ↦ by
    simp only [e16ValidRowB, Bool.and_eq_true, e16Ne_eq_true_iff] at hu ⊢
    rcases hu with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h5⟩, h6⟩, h3⟩, h4⟩, h8⟩, h7⟩, h9.symm⟩
  have hset_swap0 : ∀ a b c : E16, ({b, a, c} : Finset E16) = {a, b, c} := fun a b c ↦ by
    ext x; simp [or_left_comm]
  have hset_swap1 : ∀ a b c : E16, ({a, c, b} : Finset E16) = {a, b, c} := fun a b c ↦ by
    ext x; simp [or_comm]
  rcases r with ⟨a, b, c⟩
  have hdist : a.toNat ≠ b.toNat ∧ a.toNat ≠ c.toNat ∧ b.toNat ≠ c.toNat := by
    simp only [e16ValidRowB, Bool.and_eq_true, e16Ne_eq_true_iff] at h
    exact ⟨fun heq ↦ h.1.1.2 (htoNat_inj heq), fun heq ↦ h.1.2 (htoNat_inj heq),
      fun heq ↦ h.2 (htoNat_inj heq)⟩
  dsimp only [e16Sort3]
  split_ifs with c1 c2 c3 c4 c5 c6 <;> dsimp only [Prod.fst, Prod.snd] at *
  · simp only [hlt] at c1 c2 c3
    exact ⟨hvalid_swap0 _ (hvalid_swap1 _ (hvalid_swap0 _ h)), c3, by omega, by
      rw [hset_swap0, hset_swap1, hset_swap0]⟩
  · simp only [hlt] at c1 c2 c3
    exact ⟨hvalid_swap1 _ (hvalid_swap0 _ h), by omega, by omega, by
      rw [hset_swap1, hset_swap0]⟩
  · simp only [hlt] at c1 c2 c4; omega
  · simp only [hlt] at c1 c2 c4
    exact ⟨hvalid_swap0 _ h, c1, by omega, hset_swap0 a b c⟩
  · simp only [hlt] at c1 c5 c6
    exact ⟨hvalid_swap0 _ (hvalid_swap1 _ h), c6, by omega, by rw [hset_swap0, hset_swap1]⟩
  · simp only [hlt] at c1 c5 c6
    exact ⟨hvalid_swap1 _ h, by omega, by omega, hset_swap1 a b c⟩
  · simp only [hlt] at c1 c5
    exact ⟨h, by omega, by omega, rfl⟩

/-- **Table 1 ($\mathbb{F}_{2^4}$)** (`main.tex:807, 818`): over any finite field `F` of cardinality
`16`, there are `464227344` representative `4 × 4` MDS matrices. -/
theorem card_repMDS_four_card_sixteen {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 16) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsRepMatrix M ∧ IsMDSMatrix M } = 464227344 := by
  classical
  rw [card_repMDS_eq_of_card_eq (L := GF16) (hcard.trans card_gf16.symm),
    card_repMDS_four_eq_sum_count23, ← Fintype.sum_equiv e16RowEquiv
      (fun r ↦ repMDS4Count23 (e16RowToGF16 r)) (fun r ↦ repMDS4Count23 r) (fun _ ↦ rfl)]
  let V : Finset E16Row := Finset.univ.filter fun r ↦ e16ValidRowB r = true
  let S : Finset E16Row := V.filter fun r ↦ r.1.toNat < r.2.1.toNat ∧ r.2.1.toNat < r.2.2.toNat
  have hrestrict : ∑ r : E16Row, repMDS4Count23 (e16RowToGF16 r) =
      ∑ r ∈ V, repMDS4Count23 (e16RowToGF16 r) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
    rw [repMDS4Count23_eq_card, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨⟨r1, r2⟩, hmds⟩ ↦ ?_⟩
    apply hr
    have hV : ValidRow (e16RowToGF16 r) := ((isMDSMatrix_repMatrix_rows3_iff _ _ _).mp hmds).1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e16ValidRowB_eq_true_iff r).mpr hV⟩
  rw [hrestrict]
  have hmaps : ∀ r ∈ V, e16Sort3 r ∈ S := fun r hr ↦ by
    have hs := e16Sort3_spec r (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩, hs.2.1, hs.2.2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ s ∈ S,
      (∑ r ∈ V with e16Sort3 r = s, repMDS4Count23 (e16RowToGF16 r)) =
        6 * repMDS4Count23 (e16RowToGF16 s) := by
    intro s hs
    rcases s with ⟨a, b, c⟩
    rcases Finset.mem_filter.mp hs with ⟨hsV, hab, hbc⟩
    dsimp only [Prod.fst, Prod.snd] at hab hbc
    have hvalid : e16ValidRowB (a, b, c) = true := (Finset.mem_filter.mp hsV).2
    have hconst : ∀ r ∈ V.filter (fun r ↦ e16Sort3 r = (a, b, c)),
        repMDS4Count23 (e16RowToGF16 r) = repMDS4Count23 (e16RowToGF16 (a, b, c)) := fun r hr ↦ by
      rw [← (Finset.mem_filter.mp hr).2, repMDS4Count23_e16Sort3]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    refine congrArg (· * repMDS4Count23 (e16RowToGF16 (a, b, c))) ?_
    let perms : Finset E16Row :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hne_ab : a ≠ b := fun h ↦ by subst h; omega
    have hne_ac : a ≠ c := fun h ↦ by subst h; omega
    have hne_bc : b ≠ c := fun h ↦ by subst h; omega
    have hcard6 : perms.card = 6 := by
      have hnm : ∀ (u : E16Row) (t : Finset E16Row), u ∉ t → (insert u t).card = t.card + 1 :=
        fun _ _ ↦ Finset.card_insert_of_notMem
      dsimp only [perms]
      repeat rw [hnm _ _ (by simp [hne_ab, hne_ac, hne_bc, hne_ab.symm, hne_ac.symm, hne_bc.symm])]
      rfl
    have hset_eq : V.filter (fun r ↦ e16Sort3 r = (a, b, c)) = perms := by
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, V, Finset.mem_univ, true_and, perms, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hvx, hsort⟩
        have hsp := e16Sort3_spec (x, y, z) hvx
        rw [hsort] at hsp
        have hset := hsp.2.2.2
        have hdist : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
          simp only [e16ValidRowB, Bool.and_eq_true, e16Ne_eq_true_iff] at hvx
          exact ⟨hvx.1.1.2, hvx.1.2, hvx.2⟩
        have hx : x ∈ ({a, b, c} : Finset E16) := by rw [hset]; simp
        have hy : y ∈ ({a, b, c} : Finset E16) := by rw [hset]; simp
        have hz : z ∈ ({a, b, c} : Finset E16) := by rw [hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl <;> simp_all
      · have hlt_ab : E16.blt a b = true := (E16.blt_eq_true_iff a b).mpr hab
        have hlt_ac : E16.blt a c = true := (E16.blt_eq_true_iff a c).mpr (hab.trans hbc)
        have hlt_bc : E16.blt b c = true := (E16.blt_eq_true_iff b c).mpr hbc
        have hnot_ba : E16.blt b a = false := Bool.eq_false_iff.mpr fun h ↦ by
          have := (E16.blt_eq_true_iff b a).mp h; omega
        have hnot_ca : E16.blt c a = false := Bool.eq_false_iff.mpr fun h ↦ by
          have := (E16.blt_eq_true_iff c a).mp h; omega
        have hnot_cb : E16.blt c b = false := Bool.eq_false_iff.mpr fun h ↦ by
          have := (E16.blt_eq_true_iff c b).mp h; omega
        rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        · refine ⟨?_, ?_⟩
          · simp only [e16ValidRowB, Bool.and_eq_true, e16Ne_eq_true_iff] at hvalid ⊢
            rcases hvalid with
              ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
            refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
              first | assumption | exact h7.symm | exact h8.symm | exact h9.symm
          · simp [e16Sort3, hlt_ab, hlt_ac, hlt_bc, hnot_ba, hnot_ca, hnot_cb]
    rw [hset_eq, hcard6]
  rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum]
  -- Evaluate ∑ s ∈ S via e16SortedRowsFor a for a ∈ e16Non01
  have hS_sum : ∑ s ∈ S, repMDS4Count23 (e16RowToGF16 s) =
      (e16Non01.map fun a ↦
        ((e16SortedRowsFor a).map fun p ↦
          repMDS4Count23 (e16RowToGF16 (a, p.1, p.2))).sum).sum := by
    let allSorted : List E16Row :=
      e16Non01.flatMap fun a ↦ (e16SortedRowsFor a).map fun p ↦ (a, p.1, p.2)
    have hnodup_all : allSorted.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun a _ ↦ ?_, ?_⟩
      · refine List.Nodup.map (fun _ _ h ↦ Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1
          (Prod.mk.inj (Prod.mk.inj h).2).2) ?_
        refine List.nodup_flatMap.mpr ⟨fun b _ ↦ ?_, ?_⟩
        · exact (E16.nodup_all.filter _).map fun _ _ h ↦ (Prod.mk.inj h).2
        · exact (E16.nodup_all.filter _).imp_of_mem fun {b1 b2} _ _ hne _ h1 h2 ↦ by
            rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
            rcases List.mem_map.mp h2 with ⟨_, _, hEq⟩
            exact hne (Prod.mk.inj hEq).1.symm
      · exact e16Non01_nodup.imp_of_mem fun {a1 a2} _ _ hne _ h1 h2 ↦ by
          rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp h2 with ⟨_, _, hEq⟩
          exact hne (Prod.mk.inj hEq).1.symm
    have hS_eq : S = allSorted.toFinset := by
      ext ⟨a, b, c⟩
      simp only [S, V, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, allSorted,
        List.mem_flatMap, List.mem_map, e16SortedRowsFor, List.mem_filter, E16.mem_all, true_and,
        E16.blt_eq_true_iff, mem_e16Non01, Prod.mk.injEq, e16ValidRowB, Bool.and_eq_true,
        e16Ne_eq_true_iff]
      constructor
      · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hab, hbc⟩
        exact ⟨a, ⟨ha0, ha1⟩, (b, c), ⟨b, hab, c, hbc, rfl⟩, rfl, rfl, rfl⟩
      · rintro ⟨a', ⟨ha0, ha1⟩, ⟨b', c'⟩,
          ⟨b'', hab, c'', hbc, hbc_eq⟩, ha_eq, hb_eq, hc_eq⟩
        subst ha_eq; subst hb_eq; subst hc_eq
        rcases Prod.mk.inj hbc_eq with ⟨rfl, rfl⟩
        have hgt1 : ∀ x : E16, x ≠ .e0 → x ≠ .e1 → 1 < x.toNat := fun x hx0 hx1 ↦ by
          cases x <;> first | exact absurd rfl hx0 | exact absurd rfl hx1 | decide
        have ha_gt := hgt1 a' ha0 ha1
        have hne_of_lt : ∀ x y : E16, x.toNat < y.toNat → x ≠ y := fun x y h heq ↦ by
          subst heq; omega
        have hne0_of_gt : ∀ x : E16, 1 < x.toNat → x ≠ .e0 := fun x h heq ↦ by
          subst heq; exact absurd h (by decide)
        have hne1_of_gt : ∀ x : E16, 1 < x.toNat → x ≠ .e1 := fun x h heq ↦ by
          subst heq; exact absurd h (by decide)
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, hne0_of_gt b'' (by omega)⟩,
          hne1_of_gt b'' (by omega)⟩,
          hne0_of_gt c'' (by omega)⟩, hne1_of_gt c'' (by omega)⟩,
          hne_of_lt a' b'' hab⟩, hne_of_lt a' c'' (hab.trans hbc)⟩,
          hne_of_lt b'' c'' hbc⟩, hab, hbc⟩
    rw [hS_eq, List.sum_toFinset _ hnodup_all]
    simp only [allSorted, List.map_flatMap, list_sum_flatMap, List.map_map]
    rfl
  rw [hS_sum]
  change 6 * (([.e2, .e3, .e4, .e5, .e6, .e7, .e8, .e9, .e10, .e11, .e12, .e13, .e14,
    .e15] : List E16).map fun a ↦
      ((e16SortedRowsFor a).map fun p ↦ repMDS4Count23 (e16RowToGF16 (a, p.1, p.2))).sum).sum =
    464227344
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    e16CheckRowChunk_eq .e2 _ e16R_e2, e16CheckRowChunk_eq .e3 _ e16R_e3,
    e16CheckRowChunk_eq .e4 _ e16R_e4, e16CheckRowChunk_eq .e5 _ e16R_e5,
    e16CheckRowChunk_eq .e6 _ e16R_e6, e16CheckRowChunk_eq .e7 _ e16R_e7,
    e16CheckRowChunk_eq .e8 _ e16R_e8, e16CheckRowChunk_eq .e9 _ e16R_e9,
    e16CheckRowChunk_eq .e10 _ e16R_e10, e16CheckRowChunk_eq .e11 _ e16R_e11,
    e16CheckRowChunk_eq .e12 _ e16R_e12, e16CheckRowChunk_eq .e13 _ e16R_e13,
    e16CheckRowChunk_eq .e14 _ e16R_e14, e16CheckRowChunk_eq .e15 _ e16R_e15]
  rfl

/-- **Table 1 ($\mathbb{F}_{2^4}$)** (`main.tex:807, 818`): over any finite field `F` of cardinality
`16`, there are `15^7 × 464227344` total `4 × 4` MDS matrices. -/
theorem card_mds_four_card_sixteen {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 16) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsMDSMatrix M } = 15 ^ 7 * 464227344 := by
  rw [card_mdsMatrix_eq_pow_mul_card_repMDS, card_repMDS_four_card_sixteen hcard, hcard]

end Table1GF16

end

end Papers.arxiv_2403_10372
