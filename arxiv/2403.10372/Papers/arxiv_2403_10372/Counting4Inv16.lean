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

public import Papers.arxiv_2403_10372.Counting4Inv

import Papers.arxiv_2403_10372.FiniteFieldTables
import Mathlib.Data.Fintype.BigOperators

/-!
# Table 2 Counts for `4 × 4` Involutory MDS Matrices over $\mathbb{F}_{2^4}$

This module proves the Table 2 counts (`71856` involutory-liftable `4 × 4` representative MDS
matrices and `15^3 × 71856` involutory `4 × 4` MDS matrices) over any finite field of cardinality
`16`, using the normalized involutory parameterization and `(a1 ↔ a4) × Frobenius` orbit reduction
on the fast lookup table `E16`.
-/

namespace Papers.arxiv_2403_10372

public section

/-! ### Table 2 for $\mathbb{F}_{2^4}$ (`card = 16`: `71856` and `15^3 × 71856`) -/

section Table2GF16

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

private structure BEntry where
  b : E16
  n0 : E16
  n1 : E16
  nd : E16
  ab : E16
  cb : E16

private def e16Entry (a1 a3 a4 p q r s b : E16) : BEntry :=
  { b := b
    n0 := E16.add (E16.mul b p) r
    n1 := E16.add (E16.mul b q) s
    nd := E16.add (E16.add (E16.mul b (E16.add a1 b)) a3) (E16.mul a4 b)
    ab := E16.add a1 b
    cb := E16.add a3 (E16.mul a4 b) }

private def e16GoodB (a1 a3 a4 p q r s b : E16) : Bool :=
  let n0 := E16.add (E16.mul b p) r
  let n1 := E16.add (E16.mul b q) s
  let nd := E16.add (E16.add (E16.mul b (E16.add a1 b)) a3) (E16.mul a4 b)
  e16Ne b .e0 && e16Ne (E16.mul a1 b) a3 && e16Ne b a4 &&
  e16Ne n0 .e0 && e16Ne n1 .e0 && e16Ne nd .e0 &&
  e16Ne (E16.mul a1 n1) n0 && e16Ne (E16.mul a1 nd) n0 && e16Ne nd n1 &&
  e16Ne (E16.mul a3 n1) (E16.mul a4 n0) && e16Ne (E16.mul a3 nd) (E16.mul b n0) &&
  e16Ne (E16.mul a4 nd) (E16.mul b n1)

private def e16MkB (a1 a3 a4 p q r s b : E16) : Option BEntry :=
  if e16Ne b .e0 && e16Ne (E16.mul a1 b) a3 && e16Ne b a4 then
    e16Force (E16.add (E16.mul b p) r) fun n0 ↦
    if E16.beq n0 .e0 then none else
    e16Force (E16.add (E16.mul b q) s) fun n1 ↦
    if E16.beq n1 .e0 then none else
    e16Force (E16.add a1 b) fun ab ↦
    e16Force (E16.add a3 (E16.mul a4 b)) fun cb ↦
    e16Force (E16.add (E16.mul b ab) cb) fun nd ↦
    if E16.beq nd .e0 then none else
    if e16Ne (E16.mul a1 n1) n0 && e16Ne (E16.mul a1 nd) n0 && e16Ne nd n1 &&
       e16Ne (E16.mul a3 n1) (E16.mul a4 n0) && e16Ne (E16.mul a3 nd) (E16.mul b n0) &&
       e16Ne (E16.mul a4 nd) (E16.mul b n1) then
      some ⟨b, n0, n1, nd, ab, cb⟩
    else none
  else none

private lemma e16_add_assoc (x y z : E16) :
    E16.add (E16.add x y) z = E16.add x (E16.add y z) :=
  E16.toGF16_injective (by simp [E16.toGF16_add, add_assoc])

private lemma e16MkB_eq (a1 a3 a4 p q r s b : E16) :
    e16MkB a1 a3 a4 p q r s b =
      if e16GoodB a1 a3 a4 p q r s b then some (e16Entry a1 a3 a4 p q r s b) else none := by
  simp only [e16MkB, e16GoodB, e16Entry, e16Force_eq, e16Ne, e16_add_assoc]
  cases E16.beq b .e0 <;> cases E16.beq (E16.mul a1 b) a3 <;> cases E16.beq b a4 <;>
    cases E16.beq (E16.add (E16.mul b p) r) .e0 <;>
    cases E16.beq (E16.add (E16.mul b q) s) .e0 <;>
    cases E16.beq (E16.add (E16.mul b (E16.add a1 b)) (E16.add a3 (E16.mul a4 b))) .e0 <;>
    simp

private def e16PairCheck (a1 a3 a4 : E16) (u v : BEntry) : Bool :=
  e16Force (E16.add (E16.mul v.b u.ab) u.cb) fun n22 ↦
  e16Ne n22 .e0 &&
  e16Force (E16.add (E16.mul u.b v.ab) v.cb) fun n33 ↦
  e16Ne n33 .e0 &&
  e16Ne n22 v.n1 && e16Ne v.nd n22 && e16Ne n33 u.n1 && e16Ne n33 u.nd &&
  e16Ne (E16.mul a1 n22) v.n0 && e16Ne (E16.mul a1 n33) u.n0 &&
  e16Ne (E16.mul a3 n22) (E16.mul u.b v.n0) &&
  e16Ne (E16.mul a4 n22) (E16.mul u.b v.n1) &&
  e16Ne (E16.mul u.b v.nd) (E16.mul v.b n22) &&
  e16Ne (E16.mul a3 n33) (E16.mul v.b u.n0) &&
  e16Ne (E16.mul a4 n33) (E16.mul v.b u.n1) &&
  e16Ne (E16.mul u.b n33) (E16.mul v.b u.nd) &&
  e16Ne (E16.mul v.n0 u.n1) (E16.mul v.n1 u.n0) &&
  e16Ne (E16.mul v.n0 u.nd) (E16.mul n22 u.n0) &&
  e16Ne (E16.mul v.n0 n33) (E16.mul v.nd u.n0) &&
  e16Ne (E16.mul v.n1 u.nd) (E16.mul n22 u.n1) &&
  e16Ne (E16.mul v.n1 n33) (E16.mul v.nd u.n1) &&
  e16Ne (E16.mul n22 n33) (E16.mul v.nd u.nd)

private lemma e16PairCheck_eq_true_iff (a1 a3 a4 b3 b4 : E16)
    (ha1 : a1 ≠ .e0) (ha3 : a3 ≠ .e0) (ha4 : a4 ≠ .e0) (hd1 : E16.mul a1 a4 ≠ a3)
    (hbne : b3 ≠ b4)
    (hb3 : e16GoodB a1 a3 a4 (E16.add (E16.add .e1 (E16.sq a1)) a3) (E16.add a1 a4)
      (E16.mul a3 (E16.add a1 a4)) (E16.add (E16.add .e1 a3) (E16.sq a4)) b3 = true)
    (hb4 : e16GoodB a1 a3 a4 (E16.add (E16.add .e1 (E16.sq a1)) a3) (E16.add a1 a4)
      (E16.mul a3 (E16.add a1 a4)) (E16.add (E16.add .e1 a3) (E16.sq a4)) b4 = true) :
    e16PairCheck a1 a3 a4
      (e16Entry a1 a3 a4 (E16.add (E16.add .e1 (E16.sq a1)) a3) (E16.add a1 a4)
        (E16.mul a3 (E16.add a1 a4)) (E16.add (E16.add .e1 a3) (E16.sq a4)) b3)
      (e16Entry a1 a3 a4 (E16.add (E16.add .e1 (E16.sq a1)) a3) (E16.add a1 a4)
        (E16.mul a3 (E16.add a1 a4)) (E16.add (E16.add .e1 a3) (E16.sq a4)) b4) = true ↔
      IsNormInvMDS4 a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16 := by
  let p := E16.add (E16.add .e1 (E16.sq a1)) a3
  let q := E16.add a1 a4
  let r := E16.mul a3 q
  let s := E16.add (E16.add .e1 a3) (E16.sq a4)
  change e16PairCheck a1 a3 a4 (e16Entry a1 a3 a4 p q r s b3)
    (e16Entry a1 a3 a4 p q r s b4) = true ↔ _
  have hbgf : b3.toGF16 ≠ b4.toGF16 := fun h ↦ hbne (E16.toGF16_injective h)
  have hid_ne : (b3.toGF16 + b4.toGF16)⁻¹ ≠ 0 :=
    inv_ne_zero (fun h ↦ hbgf (CharTwo.add_eq_zero.mp h))
  let id : GF16 := (b3.toGF16 + b4.toGF16)⁻¹
  have hmul_id : ∀ x : GF16, id * x ≠ 0 ↔ x ≠ 0 := fun x ↦
    ⟨fun h hx ↦ h (by rw [hx, mul_zero]), mul_ne_zero hid_ne⟩
  have hd2_id1_l : ∀ z w : GF16, id * z ≠ id * w ↔ z ≠ w := fun z w ↦
    (mul_right_injective₀ hid_ne).ne_iff
  have hd2_id1 : ∀ u v w z : GF16, u * (id * z) ≠ v * (id * w) ↔ u * z ≠ v * w :=
    fun u v w z ↦ by
      have h1 : u * (id * z) = id * (u * z) := by ring
      have h2 : v * (id * w) = id * (v * w) := by ring
      rw [h1, h2]
      exact (mul_right_injective₀ hid_ne).ne_iff
  have hd2_id1_r : ∀ u z w : GF16, u * (id * z) ≠ id * w ↔ u * z ≠ w := fun u z w ↦ by
    simpa only [one_mul] using hd2_id1 u 1 w z
  have hd2_id2 : ∀ u v w z : GF16,
      (id * u) * (id * z) ≠ (id * v) * (id * w) ↔ u * z ≠ v * w := fun u v w z ↦ by
    have h1 : (id * u) * (id * z) = (id * id) * (u * z) := by ring
    have h2 : (id * v) * (id * w) = (id * id) * (v * w) := by ring
    rw [h1, h2]
    exact (mul_right_injective₀ (mul_ne_zero hid_ne hid_ne)).ne_iff
  have hnz : ∀ x : E16, x ≠ .e0 ↔ x.toGF16 ≠ 0 := fun x ↦ by
    rw [← E16.toGF16_e0]; exact E16.toGF16_injective.ne_iff.symm
  have hne : ∀ x y : E16, x ≠ y ↔ x.toGF16 ≠ y.toGF16 := fun x y ↦
    E16.toGF16_injective.ne_iff.symm
  have hgood_gf : ∀ b : E16, e16GoodB a1 a3 a4 p q r s b = true →
      let n0 := b.toGF16 * (1 + a1.toGF16 ^ 2 + a3.toGF16) +
        a3.toGF16 * (a1.toGF16 + a4.toGF16)
      let n1 := b.toGF16 * (a1.toGF16 + a4.toGF16) + (1 + a3.toGF16 + a4.toGF16 ^ 2)
      let nd := b.toGF16 * (a1.toGF16 + b.toGF16) + a3.toGF16 + a4.toGF16 * b.toGF16
      b.toGF16 ≠ 0 ∧ a1.toGF16 * b.toGF16 ≠ a3.toGF16 ∧ b.toGF16 ≠ a4.toGF16 ∧
      n0 ≠ 0 ∧ n1 ≠ 0 ∧ nd ≠ 0 ∧
      a1.toGF16 * n1 ≠ n0 ∧ a1.toGF16 * nd ≠ n0 ∧ nd ≠ n1 ∧
      a3.toGF16 * n1 ≠ a4.toGF16 * n0 ∧ a3.toGF16 * nd ≠ b.toGF16 * n0 ∧
      a4.toGF16 * nd ≠ b.toGF16 * n1 := fun b hb ↦ by
    simp only [e16GoodB, Bool.and_eq_true, e16Ne_eq_true_iff, hnz, hne, E16.toGF16_add,
      E16.toGF16_mul, E16.toGF16_sq, E16.toGF16_e1, p, q, r, s] at hb
    rcases hb with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨hb3_nz, ha1b3, hb3a4, hn30, hn31, hn32, hr03_01, hr03_02, hr03_12,
    hr13_01, hr13_02, hr13_12⟩ := hgood_gf b3 hb3
  obtain ⟨hb4_nz, ha1b4, hb4a4, hn20, hn21, hn23, hr02_01, hr02_03, hr02_13,
    hr12_01, hr12_03, hr12_13⟩ := hgood_gf b4 hb4
  set n30 : GF16 := b3.toGF16 * (1 + a1.toGF16 ^ 2 + a3.toGF16) +
    a3.toGF16 * (a1.toGF16 + a4.toGF16)
  set n31 : GF16 := b3.toGF16 * (a1.toGF16 + a4.toGF16) + (1 + a3.toGF16 + a4.toGF16 ^ 2)
  set n32 : GF16 := b3.toGF16 * (a1.toGF16 + b3.toGF16) + a3.toGF16 + a4.toGF16 * b3.toGF16
  set n33 : GF16 := b3.toGF16 * (a1.toGF16 + b4.toGF16) + (a3.toGF16 + a4.toGF16 * b4.toGF16)
  set n20 : GF16 := b4.toGF16 * (1 + a1.toGF16 ^ 2 + a3.toGF16) +
    a3.toGF16 * (a1.toGF16 + a4.toGF16)
  set n21 : GF16 := b4.toGF16 * (a1.toGF16 + a4.toGF16) + (1 + a3.toGF16 + a4.toGF16 ^ 2)
  set n22 : GF16 := b4.toGF16 * (a1.toGF16 + b3.toGF16) + (a3.toGF16 + a4.toGF16 * b3.toGF16)
  set n23 : GF16 := b4.toGF16 * (a1.toGF16 + b4.toGF16) + a3.toGF16 + a4.toGF16 * b4.toGF16
  rw [isNormInvMDS4_iff_le_two, and_iff_right hbgf]
  let M := normInvMat a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16
  have hM : M 0 0 = a1.toGF16 ∧ M 0 1 = 1 ∧ M 0 2 = 1 ∧ M 0 3 = 1 ∧
      M 1 0 = a3.toGF16 ∧ M 1 1 = a4.toGF16 ∧ M 1 2 = b3.toGF16 ∧ M 1 3 = b4.toGF16 ∧
      M 2 0 = id * n20 ∧ M 2 1 = id * n21 ∧ M 2 2 = id * n22 ∧ M 2 3 = id * n23 ∧
      M 3 0 = id * n30 ∧ M 3 1 = id * n31 ∧ M 3 2 = id * n32 ∧ M 3 3 = id * n33 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by change id * (b4.toGF16 * (a1.toGF16 + b3.toGF16) + a3.toGF16 +
            a4.toGF16 * b3.toGF16) = id * n22
         simp only [n22, add_assoc],
      rfl, rfl, rfl, rfl,
      by change id * (b3.toGF16 * (a1.toGF16 + b4.toGF16) + a3.toGF16 +
            a4.toGF16 * b4.toGF16) = id * n33
         simp only [n33, add_assoc]⟩
  have hfor1 : (∀ i j : Fin 4, M i j ≠ 0) ↔ n22 ≠ 0 ∧ n33 ≠ 0 := by
    constructor
    · intro h
      exact ⟨(hmul_id n22).mp (hM.2.2.2.2.2.2.2.2.2.2.1 ▸ h 2 2),
        (hmul_id n33).mp (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ h 3 3)⟩
    · rintro ⟨hn22, hn33⟩ i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hM, hmul_id, ne_eq, one_ne_zero, not_false_eq_true]
      · exact (hnz a1).mp ha1
      · exact (hnz a3).mp ha3
      · exact (hnz a4).mp ha4
      · exact hb3_nz
      · exact hb4_nz
      · exact hn20
      · exact hn21
      · exact hn22
      · exact hn23
      · exact hn30
      · exact hn31
      · exact hn32
      · exact hn33
  have ha1a4 : a1.toGF16 * a4.toGF16 ≠ a3.toGF16 := by
    rw [← E16.toGF16_mul]; exact (hne _ _).mp hd1
  have hfor2 : (∀ i₁ i₂ j₁ j₂ : Fin 4, i₁ < i₂ → j₁ < j₂ →
      M i₁ j₁ * M i₂ j₂ ≠ M i₁ j₂ * M i₂ j₁) ↔
      n22 ≠ n21 ∧ n23 ≠ n22 ∧ n33 ≠ n31 ∧ n33 ≠ n32 ∧
      a1.toGF16 * n22 ≠ n20 ∧ a1.toGF16 * n33 ≠ n30 ∧
      a3.toGF16 * n22 ≠ b3.toGF16 * n20 ∧ a4.toGF16 * n22 ≠ b3.toGF16 * n21 ∧
      b3.toGF16 * n23 ≠ b4.toGF16 * n22 ∧
      a3.toGF16 * n33 ≠ b4.toGF16 * n30 ∧ a4.toGF16 * n33 ≠ b4.toGF16 * n31 ∧
      b3.toGF16 * n33 ≠ b4.toGF16 * n32 ∧
      n20 * n31 ≠ n21 * n30 ∧ n20 * n32 ≠ n22 * n30 ∧ n20 * n33 ≠ n23 * n30 ∧
      n21 * n32 ≠ n22 * n31 ∧ n21 * n33 ≠ n23 * n31 ∧ n22 * n33 ≠ n23 * n32 := by
    constructor
    · intro h
      have g := fun i₁ i₂ j₁ j₂ (hi : i₁ < i₂) (hj : j₁ < j₂) ↦ h i₁ i₂ j₁ j₂ hi hj
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [hM, one_mul, hd2_id1_l] using g 0 2 1 2 (by decide) (by decide)
      · simpa only [hM, one_mul, hd2_id1_l] using g 0 2 2 3 (by decide) (by decide)
      · simpa only [hM, one_mul, hd2_id1_l] using g 0 3 1 3 (by decide) (by decide)
      · simpa only [hM, one_mul, hd2_id1_l] using g 0 3 2 3 (by decide) (by decide)
      · simpa only [hM, one_mul, hd2_id1_r] using g 0 2 0 2 (by decide) (by decide)
      · simpa only [hM, one_mul, hd2_id1_r] using g 0 3 0 3 (by decide) (by decide)
      · simpa only [hM, hd2_id1] using g 1 2 0 2 (by decide) (by decide)
      · simpa only [hM, hd2_id1] using g 1 2 1 2 (by decide) (by decide)
      · simpa only [hM, hd2_id1] using g 1 2 2 3 (by decide) (by decide)
      · simpa only [hM, hd2_id1] using g 1 3 0 3 (by decide) (by decide)
      · simpa only [hM, hd2_id1] using g 1 3 1 3 (by decide) (by decide)
      · simpa only [hM, hd2_id1] using g 1 3 2 3 (by decide) (by decide)
      · simpa only [hM, hd2_id2] using g 2 3 0 1 (by decide) (by decide)
      · simpa only [hM, hd2_id2] using g 2 3 0 2 (by decide) (by decide)
      · simpa only [hM, hd2_id2] using g 2 3 0 3 (by decide) (by decide)
      · simpa only [hM, hd2_id2] using g 2 3 1 2 (by decide) (by decide)
      · simpa only [hM, hd2_id2] using g 2 3 1 3 (by decide) (by decide)
      · simpa only [hM, hd2_id2] using g 2 3 2 3 (by decide) (by decide)
    · rintro ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
        c13, c14, c15, c16, c17, c18⟩ i₁ i₂ j₁ j₂ hi hj
      fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd hi (by decide) |
        (fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd hj (by decide) |
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hM, one_mul]
           try rw [hd2_id2]
           try rw [hd2_id1]
           try rw [hd2_id1_r]
           try rw [hd2_id1_l]
           first | assumption | exact hbgf.symm))
  rw [show (∀ i j : Fin 4,
        normInvMat a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16 i j ≠ 0) ↔ _ from hfor1,
    show (∀ i₁ i₂ j₁ j₂ : Fin 4, i₁ < i₂ → j₁ < j₂ →
      normInvMat a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16 i₁ j₁ *
        normInvMat a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16 i₂ j₂ ≠
      normInvMat a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16 i₁ j₂ *
        normInvMat a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16 i₂ j₁) ↔ _ from hfor2]
  simp only [e16PairCheck, e16Entry, e16Force_eq, Bool.and_eq_true, e16Ne_eq_true_iff, hnz, hne,
    E16.toGF16_add, E16.toGF16_mul, E16.toGF16_sq, E16.toGF16_e1, p, q, r, s, and_assoc]
  rfl

private def e16CountPairs (a1 a3 a4 : E16) : List BEntry → ℕ
  | [] => 0
  | u :: rest =>
    rest.foldl (fun acc v ↦ if e16PairCheck a1 a3 a4 u v then acc + 1 else acc) 0 +
    e16CountPairs a1 a3 a4 rest

private lemma e16CountPairs_map_eq (a1 a3 a4 : E16) (f : E16 → BEntry) (l : List E16)
    (hl : l.Pairwise fun x y ↦ x.toNat < y.toNat) :
    e16CountPairs a1 a3 a4 (l.map f) =
      (l.map fun b3 ↦
        (l.filter fun b4 ↦ E16.blt b3 b4 && e16PairCheck a1 a3 a4 (f b3) (f b4)).length).sum := by
  induction l with
  | nil => rfl
  | cons b3 rest ih =>
    rcases List.pairwise_cons.mp hl with ⟨hhead, htail⟩
    have hfold : ∀ (xs : List E16) (init : ℕ),
        (xs.map f).foldl (fun acc v ↦ if e16PairCheck a1 a3 a4 (f b3) v then acc + 1 else acc)
          init =
        init + (xs.filter fun b4 ↦ e16PairCheck a1 a3 a4 (f b3) (f b4)).length := by
      intro xs; induction xs with
      | nil => intro init; simp
      | cons y ys ihy =>
        intro init
        simp only [List.map_cons, List.foldl_cons, List.filter_cons]
        by_cases hy : e16PairCheck a1 a3 a4 (f b3) (f y) = true
        · simp only [hy, ↓reduceIte, List.length_cons, ihy]; omega
        · simp only [hy, Bool.false_eq_true, ↓reduceIte, ihy]
    have hfilt_head :
        ((b3 :: rest).filter fun b4 ↦
          E16.blt b3 b4 && e16PairCheck a1 a3 a4 (f b3) (f b4)) =
        rest.filter (fun b4 ↦ e16PairCheck a1 a3 a4 (f b3) (f b4)) := by
      rw [List.filter_cons]
      have hself : E16.blt b3 b3 = false := Bool.eq_false_iff.mpr fun h ↦ by
        have := (E16.blt_eq_true_iff b3 b3).mp h; omega
      simp only [hself, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine List.filter_congr fun b4 hb4 ↦ ?_
      have hlt : E16.blt b3 b4 = true := (E16.blt_eq_true_iff b3 b4).mpr (hhead b4 hb4)
      simp [hlt]
    have hmap_tail :
        (rest.map fun x ↦
          ((b3 :: rest).filter fun b4 ↦
            E16.blt x b4 && e16PairCheck a1 a3 a4 (f x) (f b4)).length) =
        rest.map fun x ↦
          (rest.filter fun b4 ↦
            E16.blt x b4 && e16PairCheck a1 a3 a4 (f x) (f b4)).length := by
      refine List.map_congr_left fun x hx ↦ ?_
      rw [List.filter_cons]
      have hnotlt : E16.blt x b3 = false := Bool.eq_false_iff.mpr fun h ↦ by
        have h1 := (E16.blt_eq_true_iff x b3).mp h
        have h2 := hhead x hx
        omega
      simp [hnotlt]
    rw [List.map_cons, e16CountPairs, hfold, zero_add, ih htail, List.map_cons, List.sum_cons,
      hfilt_head, hmap_tail]

private def e16FiberFast (a1 a3 a4 : E16) : ℕ :=
  if E16.beq a1 .e0 || E16.beq a3 .e0 || E16.beq a4 .e0 ||
      E16.beq (E16.mul a1 a4) a3 ||
      E16.beq (E16.mul (E16.add a1 .e1) (E16.add a4 .e1)) a3 then 0
  else
    e16Force (E16.add (E16.add .e1 (E16.sq a1)) a3) fun p ↦
    e16Force (E16.add a1 a4) fun q ↦
    e16Force (E16.mul a3 q) fun r ↦
    e16Force (E16.add (E16.add .e1 a3) (E16.sq a4)) fun s ↦
    let bs := E16.all.filterMap (e16MkB a1 a3 a4 p q r s)
    2 * e16CountPairs a1 a3 a4 bs

private lemma filterMap_e16MkB_eq (a1 a3 a4 p q r s : E16) (l : List E16) :
    l.filterMap (e16MkB a1 a3 a4 p q r s) =
      (l.filter (e16GoodB a1 a3 a4 p q r s)).map (e16Entry a1 a3 a4 p q r s) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    rw [e16MkB_eq]
    cases e16GoodB a1 a3 a4 p q r s x <;> simp [ih]

private lemma e16FiberFast_eq (a1 a3 a4 : E16) :
    normInvFiberCard a1.toGF16 a3.toGF16 a4.toGF16 = e16FiberFast a1 a3 a4 := by
  classical
  rw [normInvFiberCard_eq_card]
  let eqv : { p : E16 × E16 //
        IsNormInvMDS4 a1.toGF16 a3.toGF16 a4.toGF16 p.1.toGF16 p.2.toGF16 } ≃
      { p : GF16 × GF16 // IsNormInvMDS4 a1.toGF16 a3.toGF16 a4.toGF16 p.1 p.2 } :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(x.toGF16, y.toGF16), h⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(E16.ofGF16 x, E16.ofGF16 y), by
        simpa only [E16.toGF16_ofGF16] using h⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by
        apply Subtype.ext; exact Prod.ext (E16.ofGF16_toGF16 x) (E16.ofGF16_toGF16 y)
      right_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by
        apply Subtype.ext; exact Prod.ext (E16.toGF16_ofGF16 x) (E16.toGF16_ofGF16 y) }
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hbad : a1 = .e0 ∨ a3 = .e0 ∨ a4 = .e0 ∨ E16.mul a1 a4 = a3 ∨
      E16.mul (E16.add a1 .e1) (E16.add a4 .e1) = a3
  · have hzero : (Finset.univ.filter fun p : E16 × E16 ↦
        IsNormInvMDS4 a1.toGF16 a3.toGF16 a4.toGF16 p.1.toGF16 p.2.toGF16).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have hc := hp.block11_cond
      rcases hbad with rfl | rfl | rfl | h | h
      · exact hc.1 E16.toGF16_e0
      · exact hc.2.1 E16.toGF16_e0
      · exact hc.2.2.1 E16.toGF16_e0
      · exact hc.2.2.2.1 (by rw [← E16.toGF16_mul, h])
      · exact hc.2.2.2.2 (by
          rw [← E16.toGF16_e1, ← E16.toGF16_add, ← E16.toGF16_add, ← E16.toGF16_mul, h])
    rw [hzero, e16FiberFast]
    have hcond : (E16.beq a1 .e0 || E16.beq a3 .e0 || E16.beq a4 .e0 ||
        E16.beq (E16.mul a1 a4) a3 ||
        E16.beq (E16.mul (E16.add a1 .e1) (E16.add a4 .e1)) a3) = true := by
      simp only [Bool.or_eq_true, E16.beq_eq_true_iff]
      rcases hbad with h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    simp [hcond]
  · push Not at hbad
    rcases hbad with ⟨ha1, ha3, ha4, hd1, hd2⟩
    let p := E16.add (E16.add .e1 (E16.sq a1)) a3
    let q := E16.add a1 a4
    let r := E16.mul a3 q
    let s := E16.add (E16.add .e1 a3) (E16.sq a4)
    let bs : List E16 := E16.all.filter (e16GoodB a1 a3 a4 p q r s)
    have hpair_all : E16.all.Pairwise fun x y ↦ x.toNat < y.toNat := by decide
    have hpair_bs : bs.Pairwise fun x y ↦ x.toNat < y.toNat := hpair_all.filter _
    have hfast_val : e16FiberFast a1 a3 a4 =
        2 * (Finset.univ.filter fun p : E16 × E16 ↦
          p.1.toNat < p.2.toNat ∧
            IsNormInvMDS4 a1.toGF16 a3.toGF16 a4.toGF16 p.1.toGF16 p.2.toGF16).card := by
      rw [e16FiberFast]
      have hcond_false : (E16.beq a1 .e0 || E16.beq a3 .e0 || E16.beq a4 .e0 ||
          E16.beq (E16.mul a1 a4) a3 ||
          E16.beq (E16.mul (E16.add a1 .e1) (E16.add a4 .e1)) a3) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.or_eq_true, E16.beq_eq_true_iff] at h
        rcases h with ((((h | h) | h) | h) | h) <;> contradiction
      simp only [hcond_false, Bool.false_eq_true, ↓reduceIte, e16Force_eq, filterMap_e16MkB_eq]
      congr 1
      change e16CountPairs a1 a3 a4 (bs.map (e16Entry a1 a3 a4 p q r s)) = _
      rw [e16CountPairs_map_eq a1 a3 a4 (e16Entry a1 a3 a4 p q r s) bs hpair_bs]
      let S_bs : Finset E16 := bs.toFinset
      have hnodup_bs : bs.Nodup := E16.nodup_all.filter _
      have hsum_eq : (bs.map fun b3 ↦
          (bs.filter fun b4 ↦ E16.blt b3 b4 &&
            e16PairCheck a1 a3 a4 (e16Entry a1 a3 a4 p q r s b3)
              (e16Entry a1 a3 a4 p q r s b4)).length).sum =
          ∑ b3 ∈ S_bs, (S_bs.filter fun b4 ↦
            b3.toNat < b4.toNat ∧
              IsNormInvMDS4 a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16).card := by
        rw [← List.sum_toFinset _ hnodup_bs]
        refine Finset.sum_congr rfl fun b3 hb3 ↦ ?_
        have hgb3 : e16GoodB a1 a3 a4 p q r s b3 = true :=
          (List.mem_filter.mp (List.mem_toFinset.mp hb3)).2
        have hnodup_f : (bs.filter fun b4 ↦ E16.blt b3 b4 &&
            e16PairCheck a1 a3 a4 (e16Entry a1 a3 a4 p q r s b3)
              (e16Entry a1 a3 a4 p q r s b4)).Nodup := hnodup_bs.filter _
        rw [← List.toFinset_card_of_nodup hnodup_f]
        have hset : (bs.filter fun b4 ↦ E16.blt b3 b4 &&
            e16PairCheck a1 a3 a4 (e16Entry a1 a3 a4 p q r s b3)
              (e16Entry a1 a3 a4 p q r s b4)).toFinset =
            S_bs.filter fun b4 ↦
              b3.toNat < b4.toNat ∧
                IsNormInvMDS4 a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16 := by
          ext b4
          simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, S_bs,
            Bool.and_eq_true, E16.blt_eq_true_iff]
          constructor
          · rintro ⟨hb4, hlt, hpc⟩
            have hgb4 : e16GoodB a1 a3 a4 p q r s b4 = true := (List.mem_filter.mp hb4).2
            have hne : b3 ≠ b4 := fun heq ↦ by subst heq; omega
            exact ⟨hb4, hlt, (e16PairCheck_eq_true_iff a1 a3 a4 b3 b4 ha1 ha3 ha4 hd1 hne
              hgb3 hgb4).mp hpc⟩
          · rintro ⟨hb4, hlt, hmds⟩
            have hgb4 : e16GoodB a1 a3 a4 p q r s b4 = true := (List.mem_filter.mp hb4).2
            have hne : b3 ≠ b4 := fun heq ↦ by subst heq; omega
            exact ⟨hb4, hlt, (e16PairCheck_eq_true_iff a1 a3 a4 b3 b4 ha1 ha3 ha4 hd1 hne
              hgb3 hgb4).mpr hmds⟩
        exact congrArg Finset.card hset
      rw [hsum_eq, ← Finset.card_sigma]
      refine Finset.card_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_
      · intro ⟨b3, b4⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨_, hb4⟩
        rcases Finset.mem_filter.mp hb4 with ⟨_, hlt, hmds⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hmds⟩
      · intro ⟨x1, x2⟩ _ ⟨y1, y2⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · intro ⟨b3, b4⟩ hx
        rcases Finset.mem_filter.mp hx with ⟨_, hlt, hmds⟩
        have hle := (isNormInvMDS4_iff_le_two
          a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16).mp hmds
        have hmul_ne : ∀ {x y : GF16}, x * y ≠ 0 → y ≠ 0 := fun h hy ↦ h (by rw [hy, mul_zero])
        have hd2_cancel : ∀ {u v w z : GF16},
            u * ((b3.toGF16 + b4.toGF16)⁻¹ * z) ≠ v * ((b3.toGF16 + b4.toGF16)⁻¹ * w) →
            u * z ≠ v * w := fun {u v w z} h heq ↦ h (by
              calc u * ((b3.toGF16 + b4.toGF16)⁻¹ * z)
                  = (b3.toGF16 + b4.toGF16)⁻¹ * (u * z) := by ring
                _ = (b3.toGF16 + b4.toGF16)⁻¹ * (v * w) := by rw [heq]
                _ = v * ((b3.toGF16 + b4.toGF16)⁻¹ * w) := by ring)
        have hmem_bs : ∀ b : E16,
            let n0 := b.toGF16 * (1 + a1.toGF16 ^ 2 + a3.toGF16) +
              a3.toGF16 * (a1.toGF16 + a4.toGF16)
            let n1 := b.toGF16 * (a1.toGF16 + a4.toGF16) + (1 + a3.toGF16 + a4.toGF16 ^ 2)
            let nd := b.toGF16 * (a1.toGF16 + b.toGF16) + a3.toGF16 + a4.toGF16 * b.toGF16
            b.toGF16 ≠ 0 → a1.toGF16 * b.toGF16 ≠ a3.toGF16 → b.toGF16 ≠ a4.toGF16 →
            n0 ≠ 0 → n1 ≠ 0 → nd ≠ 0 →
            a1.toGF16 * n1 ≠ n0 → a1.toGF16 * nd ≠ n0 → nd ≠ n1 →
            a3.toGF16 * n1 ≠ a4.toGF16 * n0 → a3.toGF16 * nd ≠ b.toGF16 * n0 →
            a4.toGF16 * nd ≠ b.toGF16 * n1 → b ∈ S_bs :=
          fun b h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ↦ by
            have hnz : ∀ x : E16, x ≠ .e0 ↔ x.toGF16 ≠ 0 := fun x ↦ by
              rw [← E16.toGF16_e0]; exact E16.toGF16_injective.ne_iff.symm
            have hne : ∀ x y : E16, x ≠ y ↔ x.toGF16 ≠ y.toGF16 := fun x y ↦
              E16.toGF16_injective.ne_iff.symm
            simp only [S_bs, List.mem_toFinset, bs, List.mem_filter, e16GoodB, Bool.and_eq_true,
              e16Ne_eq_true_iff, hnz, hne, E16.toGF16_add, E16.toGF16_mul, E16.toGF16_sq,
              E16.toGF16_e1, p, q, r, s]
            exact ⟨E16.mem_all b, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
              h10⟩, h11⟩, h12⟩⟩
        have hM0 : normInvMat a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16 0 0 = a1.toGF16 ∧
            normInvMat a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16 0 1 = 1 ∧
            normInvMat a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16 0 2 = 1 ∧
            normInvMat a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16 0 3 = 1 :=
          ⟨rfl, rfl, rfl, rfl⟩
        have hb3_mem : b3 ∈ S_bs := hmem_bs b3
          (hle.2.1 1 2)
          (by have h0 := hle.2.2 0 1 0 2 (by decide) (by decide)
              change a1.toGF16 * b3.toGF16 ≠ 1 * a3.toGF16 at h0; simpa only [one_mul] using h0)
          (by have h0 := hle.2.2 0 1 1 2 (by decide) (by decide)
              change 1 * b3.toGF16 ≠ 1 * a4.toGF16 at h0
              simpa only [one_mul, ne_comm] using h0)
          (hmul_ne (hle.2.1 3 0))
          (hmul_ne (hle.2.1 3 1))
          (hmul_ne (hle.2.1 3 2))
          (by have h0 := hd2_cancel (hle.2.2 0 3 0 1 (by decide) (by decide))
              simpa only [hM0, mul_one, one_mul] using h0)
          (by have h0 := hd2_cancel (hle.2.2 0 3 0 2 (by decide) (by decide))
              simpa only [hM0, mul_one, one_mul] using h0)
          (by have h0 := hd2_cancel (hle.2.2 0 3 1 2 (by decide) (by decide))
              simpa only [hM0, mul_one, one_mul] using h0)
          (hd2_cancel (hle.2.2 1 3 0 1 (by decide) (by decide)))
          (hd2_cancel (hle.2.2 1 3 0 2 (by decide) (by decide)))
          (hd2_cancel (hle.2.2 1 3 1 2 (by decide) (by decide)))
        have hb4_mem : b4 ∈ S_bs := hmem_bs b4
          (hle.2.1 1 3)
          (by have h0 := hle.2.2 0 1 0 3 (by decide) (by decide)
              change a1.toGF16 * b4.toGF16 ≠ 1 * a3.toGF16 at h0; simpa only [one_mul] using h0)
          (by have h0 := hle.2.2 0 1 1 3 (by decide) (by decide)
              change 1 * b4.toGF16 ≠ 1 * a4.toGF16 at h0
              simpa only [one_mul, ne_comm] using h0)
          (hmul_ne (hle.2.1 2 0))
          (hmul_ne (hle.2.1 2 1))
          (hmul_ne (hle.2.1 2 3))
          (by have h0 := hd2_cancel (hle.2.2 0 2 0 1 (by decide) (by decide))
              simpa only [hM0, mul_one, one_mul] using h0)
          (by have h0 := hd2_cancel (hle.2.2 0 2 0 3 (by decide) (by decide))
              simpa only [hM0, mul_one, one_mul] using h0)
          (by have h0 := hd2_cancel (hle.2.2 0 2 1 3 (by decide) (by decide))
              simpa only [hM0, mul_one, one_mul] using h0)
          (hd2_cancel (hle.2.2 1 2 0 1 (by decide) (by decide)))
          (hd2_cancel (hle.2.2 1 2 0 3 (by decide) (by decide)))
          (hd2_cancel (hle.2.2 1 2 1 3 (by decide) (by decide)))
        exact ⟨⟨b3, b4⟩, Finset.mem_sigma.mpr ⟨hb3_mem,
          Finset.mem_filter.mpr ⟨hb4_mem, hlt, hmds⟩⟩, rfl⟩
    rw [hfast_val]
    let Slt := Finset.univ.filter fun p : E16 × E16 ↦
      p.1.toNat < p.2.toNat ∧ IsNormInvMDS4 a1.toGF16 a3.toGF16 a4.toGF16 p.1.toGF16 p.2.toGF16
    let Sgt := Finset.univ.filter fun p : E16 × E16 ↦
      p.2.toNat < p.1.toNat ∧ IsNormInvMDS4 a1.toGF16 a3.toGF16 a4.toGF16 p.1.toGF16 p.2.toGF16
    have hdisj : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by omega
    have htoNat_inj : Function.Injective E16.toNat := fun x y h ↦ by
      cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
    have hunion : (Finset.univ.filter fun p : E16 × E16 ↦
        IsNormInvMDS4 a1.toGF16 a3.toGF16 a4.toGF16 p.1.toGF16 p.2.toGF16) = Slt ∪ Sgt := by
      ext ⟨b3, b4⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt]
      constructor
      · intro h
        have hne : b3.toNat ≠ b4.toNat := fun heq ↦
          ((isNormInvMDS4_iff_le_two _ _ _ _ _).mp h).1 (congrArg E16.toGF16 (htoNat_inj heq))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨hgt, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hcard_eq : Sgt.card = Slt.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨b3, b4⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨_, hgt, hmds⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt,
          (isNormInvMDS4_swap_b a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16).mpr hmds⟩
      · intro ⟨x1, x2⟩ _ ⟨y1, y2⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
      · intro ⟨b3, b4⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨_, hlt, hmds⟩
        exact ⟨(b4, b3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt,
          (isNormInvMDS4_swap_b a1.toGF16 a3.toGF16 a4.toGF16 b3.toGF16 b4.toGF16).mpr hmds⟩, rfl⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, two_mul]

private def e16TripleBeq (u v : E16 × E16 × E16) : Bool :=
  E16.beq u.1 v.1 && E16.beq u.2.1 v.2.1 && E16.beq u.2.2 v.2.2

private lemma e16TripleBeq_eq_true_iff (u v : E16 × E16 × E16) :
    e16TripleBeq u v = true ↔ u = v := by
  rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩
  simp [e16TripleBeq, E16.beq_eq_true_iff, and_assoc]

private def e16TripleKey (u : E16 × E16 × E16) : ℕ :=
  u.1.toNat * 256 + u.2.1.toNat * 16 + u.2.2.toNat

private lemma e16TripleKey_injective : Function.Injective e16TripleKey := by
  have hlt : ∀ x : E16, x.toNat < 16 := fun x ↦ by cases x <;> decide
  have hinj : Function.Injective E16.toNat := fun x y h ↦ by
    cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
  change a1.toNat * 256 + a2.toNat * 16 + a3.toNat =
    b1.toNat * 256 + b2.toNat * 16 + b3.toNat at h
  have ha1 := hlt a1; have ha2 := hlt a2; have ha3 := hlt a3
  have hb1 := hlt b1; have hb2 := hlt b2; have hb3 := hlt b3
  exact Prod.ext (hinj (show a1.toNat = b1.toNat by omega))
    (Prod.ext (hinj (show a2.toNat = b2.toNat by omega))
      (hinj (show a3.toNat = b3.toNat by omega)))

private def e16Frob (u : E16 × E16 × E16) : E16 × E16 × E16 :=
  (E16.sq u.1, E16.sq u.2.1, E16.sq u.2.2)

private def e16Swap (u : E16 × E16 × E16) : E16 × E16 × E16 := (u.2.2, u.2.1, u.1)

private def e16Orbit (t : E16 × E16 × E16) : List (E16 × E16 × E16) :=
  let t1 := e16Frob t
  let t2 := e16Frob t1
  let t3 := e16Frob t2
  [t, e16Swap t, t1, e16Swap t1, t2, e16Swap t2, t3, e16Swap t3]

private def e16TripleCanon (t : E16 × E16 × E16) : E16 × E16 × E16 :=
  (e16Orbit t).foldl (fun best u ↦ if e16TripleKey u < e16TripleKey best then u else best) t

private def e16Dedup : List (E16 × E16 × E16) → List (E16 × E16 × E16)
  | [] => []
  | x :: xs =>
    let rest := e16Dedup xs
    if rest.any (e16TripleBeq x) then rest else x :: rest

private lemma mem_e16Dedup {l : List (E16 × E16 × E16)} {x : E16 × E16 × E16} :
    x ∈ e16Dedup l ↔ x ∈ l := by
  induction l generalizing x with
  | nil => simp [e16Dedup]
  | cons y ys ih =>
    simp only [e16Dedup]
    split_ifs with h
    · rw [ih]
      simp only [List.any_eq_true, e16TripleBeq_eq_true_iff] at h
      rcases h with ⟨z, hz, rfl⟩
      have hy : y ∈ ys := ih.mp hz
      exact ⟨fun hx ↦ List.mem_cons_of_mem _ hx, fun hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hy
        · exact hx⟩
    · simp only [List.mem_cons, ih]

private lemma nodup_e16Dedup (l : List (E16 × E16 × E16)) : (e16Dedup l).Nodup := by
  induction l with
  | nil => simp [e16Dedup]
  | cons y ys ih =>
    simp only [e16Dedup]
    split_ifs with h
    · exact ih
    · refine List.nodup_cons.mpr ⟨fun hy ↦ h ?_, ih⟩
      exact List.any_eq_true.mpr ⟨y, hy, (e16TripleBeq_eq_true_iff y y).mpr rfl⟩

private lemma e16Frob4 (v : E16 × E16 × E16) :
    e16Frob (e16Frob (e16Frob (e16Frob v))) = v := by
  have hf4 : ∀ x : E16, E16.sq (E16.sq (E16.sq (E16.sq x))) = x := fun x ↦ by cases x <;> rfl
  rcases v with ⟨a, b, c⟩
  simp [e16Frob, hf4]

private lemma e16Swap_mem_orbit {t u : E16 × E16 × E16} (hu : u ∈ e16Orbit t) :
    e16Swap u ∈ e16Orbit t := by
  have hs2 : ∀ v : E16 × E16 × E16, e16Swap (e16Swap v) = v := fun ⟨_, _, _⟩ ↦ rfl
  simp only [e16Orbit, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs2]

private lemma e16Frob_mem_orbit {t u : E16 × E16 × E16} (hu : u ∈ e16Orbit t) :
    e16Frob u ∈ e16Orbit t := by
  have hsf : ∀ v : E16 × E16 × E16, e16Frob (e16Swap v) = e16Swap (e16Frob v) := fun ⟨_, _, _⟩ ↦ rfl
  simp only [e16Orbit, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsf, e16Frob4]

private lemma e16Orbit_sub_of_mem {t u : E16 × E16 × E16} (hu : u ∈ e16Orbit t) :
    e16Orbit u ⊆ e16Orbit t := by
  intro v hv
  have h1 := e16Frob_mem_orbit hu
  have h2 := e16Frob_mem_orbit h1
  have h3 := e16Frob_mem_orbit h2
  simp only [e16Orbit, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hu
  · exact e16Swap_mem_orbit hu
  · exact h1
  · exact e16Swap_mem_orbit h1
  · exact h2
  · exact e16Swap_mem_orbit h2
  · exact h3
  · exact e16Swap_mem_orbit h3

private lemma e16Orbit_symm {t u : E16 × E16 × E16} (hu : u ∈ e16Orbit t) :
    t ∈ e16Orbit u := by
  have hs2 : ∀ v : E16 × E16 × E16, e16Swap (e16Swap v) = v := fun ⟨_, _, _⟩ ↦ rfl
  have hsf : ∀ v : E16 × E16 × E16, e16Frob (e16Swap v) = e16Swap (e16Frob v) := fun ⟨_, _, _⟩ ↦ rfl
  simp only [e16Orbit, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs2, hsf, e16Frob4]

private lemma e16TripleCanon_mem_orbit (t : E16 × E16 × E16) : e16TripleCanon t ∈ e16Orbit t := by
  have hfold : ∀ (l : List (E16 × E16 × E16)) (b : E16 × E16 × E16),
      b ∈ e16Orbit t → (∀ u ∈ l, u ∈ e16Orbit t) →
      l.foldl (fun best u ↦
        if e16TripleKey u < e16TripleKey best then u else best) b ∈ e16Orbit t := by
    intro l; induction l with
    | nil => intro b hb _; exact hb
    | cons u us ih =>
      intro b hb hl
      simp only [List.foldl_cons]
      split_ifs
      · exact ih u (hl u List.mem_cons_self) fun v hv ↦ hl v (List.mem_cons_of_mem u hv)
      · exact ih b hb fun v hv ↦ hl v (List.mem_cons_of_mem u hv)
  exact hfold (e16Orbit t) t List.mem_cons_self fun u hu ↦ hu

private lemma e16TripleKey_canon_le (t u : E16 × E16 × E16) (hu : u ∈ e16Orbit t) :
    e16TripleKey (e16TripleCanon t) ≤ e16TripleKey u := by
  have hfold : ∀ (l : List (E16 × E16 × E16)) (b : E16 × E16 × E16),
      let res := l.foldl (fun best v ↦ if e16TripleKey v < e16TripleKey best then v else best) b
      e16TripleKey res ≤ e16TripleKey b ∧ ∀ v ∈ l, e16TripleKey res ≤ e16TripleKey v := by
    intro l; induction l with
    | nil => intro b; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
    | cons w ws ih =>
      intro b
      simp only [List.foldl_cons]
      split_ifs with hlt
      · obtain ⟨h1, h2⟩ := ih w
        refine ⟨h1.trans (le_of_lt hlt), fun v hv ↦ ?_⟩
        rcases List.mem_cons.mp hv with rfl | hws
        · exact h1
        · exact h2 v hws
      · obtain ⟨h1, h2⟩ := ih b
        refine ⟨h1, fun v hv ↦ ?_⟩
        rcases List.mem_cons.mp hv with rfl | hws
        · exact h1.trans (Nat.le_of_not_lt hlt)
        · exact h2 v hws
  exact (hfold (e16Orbit t) t).2 u hu

private lemma e16TripleCanon_eq_of_mem_orbit {t u : E16 × E16 × E16} (hu : u ∈ e16Orbit t) :
    e16TripleCanon u = e16TripleCanon t := by
  have hsub1 : e16Orbit u ⊆ e16Orbit t := e16Orbit_sub_of_mem hu
  have hsub2 : e16Orbit t ⊆ e16Orbit u := e16Orbit_sub_of_mem (e16Orbit_symm hu)
  have hle1 : e16TripleKey (e16TripleCanon t) ≤ e16TripleKey (e16TripleCanon u) :=
    e16TripleKey_canon_le t _ (hsub1 (e16TripleCanon_mem_orbit u))
  have hle2 : e16TripleKey (e16TripleCanon u) ≤ e16TripleKey (e16TripleCanon t) :=
    e16TripleKey_canon_le u _ (hsub2 (e16TripleCanon_mem_orbit t))
  exact e16TripleKey_injective (le_antisymm hle2 hle1)

private lemma normInvFiberCard_e16Orbit (t u : E16 × E16 × E16) (ht : t.2.1 ≠ .e0)
    (hu : u ∈ e16Orbit t) :
    normInvFiberCard u.1.toGF16 u.2.1.toGF16 u.2.2.toGF16 =
      normInvFiberCard t.1.toGF16 t.2.1.toGF16 t.2.2.toGF16 := by
  have hf : ∀ v : E16 × E16 × E16,
      normInvFiberCard (e16Frob v).1.toGF16 (e16Frob v).2.1.toGF16 (e16Frob v).2.2.toGF16 =
        normInvFiberCard v.1.toGF16 v.2.1.toGF16 v.2.2.toGF16 := fun v ↦ by
    simpa only [e16Frob, E16.toGF16_sq] using
      normInvFiberCard_frob v.1.toGF16 v.2.1.toGF16 v.2.2.toGF16
  have hs : ∀ v : E16 × E16 × E16, v.2.1.toGF16 ≠ 0 →
      normInvFiberCard (e16Swap v).1.toGF16 (e16Swap v).2.1.toGF16 (e16Swap v).2.2.toGF16 =
        normInvFiberCard v.1.toGF16 v.2.1.toGF16 v.2.2.toGF16 :=
    fun v hv ↦ normInvFiberCard_swap hv
  have ht0 : t.2.1.toGF16 ≠ 0 := by rw [← E16.toGF16_e0]; exact E16.toGF16_injective.ne ht
  have ht1 : (e16Frob t).2.1.toGF16 ≠ 0 := by rw [e16Frob, E16.toGF16_sq]; exact pow_ne_zero 2 ht0
  have ht2 : (e16Frob (e16Frob t)).2.1.toGF16 ≠ 0 := by
    rw [e16Frob, E16.toGF16_sq]; exact pow_ne_zero 2 ht1
  have ht3 : (e16Frob (e16Frob (e16Frob t))).2.1.toGF16 ≠ 0 := by
    rw [e16Frob, E16.toGF16_sq]; exact pow_ne_zero 2 ht2
  simp only [e16Orbit, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact hs t ht0
  · exact hf t
  · rw [hs _ ht1, hf t]
  · rw [hf (e16Frob t), hf t]
  · rw [hs _ ht2, hf (e16Frob t), hf t]
  · rw [hf (e16Frob (e16Frob t)), hf (e16Frob t), hf t]
  · rw [hs _ ht3, hf (e16Frob (e16Frob t)), hf (e16Frob t), hf t]

private def e16ValidB (t : E16 × E16 × E16) : Bool :=
  e16Ne t.1 .e0 && e16Ne t.2.1 .e0 && e16Ne t.2.2 .e0 &&
    e16Ne (E16.mul t.1 t.2.2) t.2.1 &&
    e16Ne (E16.mul (E16.add t.1 .e1) (E16.add t.2.2 .e1)) t.2.1

private lemma e16ValidB_of_mem_orbit {t u : E16 × E16 × E16} (ht : e16ValidB t = true)
    (hu : u ∈ e16Orbit t) : e16ValidB u = true := by
  have hv_iff : ∀ v : E16 × E16 × E16, e16ValidB v = true ↔
      v.1.toGF16 ≠ 0 ∧ v.2.1.toGF16 ≠ 0 ∧ v.2.2.toGF16 ≠ 0 ∧
      v.1.toGF16 * v.2.2.toGF16 ≠ v.2.1.toGF16 ∧
      (v.1.toGF16 + 1) * (v.2.2.toGF16 + 1) ≠ v.2.1.toGF16 := fun v ↦ by
    simp only [e16ValidB, Bool.and_eq_true, e16Ne_eq_true_iff, and_assoc]
    have h0 : ∀ x : E16, x ≠ .e0 ↔ x.toGF16 ≠ 0 := fun x ↦ by
      rw [← E16.toGF16_e0]; exact E16.toGF16_injective.ne_iff.symm
    have hm : ∀ x y z : E16, E16.mul x y ≠ z ↔ x.toGF16 * y.toGF16 ≠ z.toGF16 := fun x y z ↦ by
      rw [← E16.toGF16_mul]; exact E16.toGF16_injective.ne_iff.symm
    simp only [h0, hm, E16.toGF16_add, E16.toGF16_e1]
  have hs : ∀ v : E16 × E16 × E16, e16ValidB v = true → e16ValidB (e16Swap v) = true := by
    intro v hv
    rw [hv_iff] at hv ⊢
    rcases hv with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h3, h2, h1, by simpa [e16Swap, mul_comm] using h4, by simpa [e16Swap, mul_comm] using h5⟩
  have hf : ∀ v : E16 × E16 × E16, e16ValidB v = true → e16ValidB (e16Frob v) = true := by
    intro v hv
    rw [hv_iff] at hv ⊢
    rcases hv with ⟨h1, h2, h3, h4, h5⟩
    have hinj := (frobEquiv (F := GF16)).injective
    have hsq : ∀ x y : GF16, x ≠ y → x ^ 2 ≠ y ^ 2 := fun x y hxy heq ↦
      hxy (hinj (by simpa [frobEquiv_apply] using heq))
    have hsq1 : ∀ x : GF16, (x + 1) ^ 2 = x ^ 2 + 1 := fun x ↦ by
      have h2 : (2 : GF16) = 0 := CharTwo.two_eq_zero
      calc (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
        _ = x ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
    simp only [e16Frob, E16.toGF16_sq]
    refine ⟨pow_ne_zero 2 h1, pow_ne_zero 2 h2, pow_ne_zero 2 h3, ?_, ?_⟩
    · have := hsq _ _ h4; rwa [mul_pow] at this
    · have := hsq _ _ h5; rwa [mul_pow, hsq1, hsq1] at this
  simp only [e16Orbit, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ht
  · exact hs t ht
  · exact hf t ht
  · exact hs _ (hf t ht)
  · exact hf _ (hf t ht)
  · exact hs _ (hf _ (hf t ht))
  · exact hf _ (hf _ (hf t ht))
  · exact hs _ (hf _ (hf _ (hf t ht)))

private def e16OrbitTerm (a1 a3 a4 : E16) : ℕ :=
  let t := (a1, a3, a4)
  if e16ValidB t && e16TripleBeq (e16TripleCanon t) t then
    (e16Dedup (e16Orbit t)).length * e16FiberFast a1 a3 a4
  else 0

private def e16SumChunk (a1 : E16) (a3s : List E16) : ℕ :=
  a3s.foldl (fun acc2 a3 ↦
    acc2 + E16.all.foldl (fun acc3 a4 ↦ acc3 + e16OrbitTerm a1 a3 a4) 0) 0

private def e16Q0 : List E16 := [.e0, .e1, .e2, .e3]
private def e16Q1 : List E16 := [.e4, .e5, .e6, .e7]
private def e16Q2 : List E16 := [.e8, .e9, .e10, .e11]
private def e16Q3 : List E16 := [.e12, .e13, .e14, .e15]

private lemma e16Sum_e0 : e16SumChunk .e0 E16.all = 0 := rfl
private lemma e16Sum_e3 : e16SumChunk .e3 E16.all = 0 := rfl
private lemma e16Sum_e4 : e16SumChunk .e4 E16.all = 0 := rfl
private lemma e16Sum_e5 : e16SumChunk .e5 E16.all = 0 := rfl
private lemma e16Sum_e7 : e16SumChunk .e7 E16.all = 0 := rfl
private lemma e16Sum_e10 : e16SumChunk .e10 E16.all = 0 := rfl
private lemma e16Sum_e11 : e16SumChunk .e11 E16.all = 0 := rfl
private lemma e16Sum_e12 : e16SumChunk .e12 E16.all = 0 := rfl
private lemma e16Sum_e13 : e16SumChunk .e13 E16.all = 0 := rfl
private lemma e16Sum_e14 : e16SumChunk .e14 E16.all = 0 := rfl
private lemma e16Sum_e15 : e16SumChunk .e15 E16.all = 0 := rfl

private lemma e16Sum_e1_q0 : e16SumChunk .e1 e16Q0 = 4152 := rfl
private lemma e16Sum_e1_q1 : e16SumChunk .e1 e16Q1 = 1820 := rfl
private lemma e16Sum_e1_q2 : e16SumChunk .e1 e16Q2 = 6664 := rfl
private lemma e16Sum_e1_q3 : e16SumChunk .e1 e16Q3 = 0 := rfl

private lemma e16Sum_e2_q0 : e16SumChunk .e2 e16Q0 = 5672 := rfl
private lemma e16Sum_e2_q1 : e16SumChunk .e2 e16Q1 = 6968 := rfl
private lemma e16Sum_e2_q2 : e16SumChunk .e2 e16Q2 = 7912 := rfl
private lemma e16Sum_e2_q3 : e16SumChunk .e2 e16Q3 = 7752 := rfl

private lemma e16Sum_e6_q0 : e16SumChunk .e6 e16Q0 = 2236 := rfl
private lemma e16Sum_e6_q1 : e16SumChunk .e6 e16Q1 = 2840 := rfl
private lemma e16Sum_e6_q2 : e16SumChunk .e6 e16Q2 = 5832 := rfl
private lemma e16Sum_e6_q3 : e16SumChunk .e6 e16Q3 = 0 := rfl

private lemma e16Sum_e8_q0 : e16SumChunk .e8 e16Q0 = 3512 := rfl
private lemma e16Sum_e8_q1 : e16SumChunk .e8 e16Q1 = 3576 := rfl
private lemma e16Sum_e8_q2 : e16SumChunk .e8 e16Q2 = 4248 := rfl
private lemma e16Sum_e8_q3 : e16SumChunk .e8 e16Q3 = 2824 := rfl

private lemma e16Sum_e9_q0 : e16SumChunk .e9 e16Q0 = 1464 := rfl
private lemma e16Sum_e9_q1 : e16SumChunk .e9 e16Q1 = 1472 := rfl
private lemma e16Sum_e9_q2 : e16SumChunk .e9 e16Q2 = 2104 := rfl
private lemma e16Sum_e9_q3 : e16SumChunk .e9 e16Q3 = 808 := rfl

private lemma e16SumChunk_append (a1 : E16) (l1 l2 : List E16) :
    e16SumChunk a1 (l1 ++ l2) = e16SumChunk a1 l1 + e16SumChunk a1 l2 := by
  have hgen : ∀ (l : List E16) (init : ℕ),
      l.foldl (fun acc2 a3 ↦
        acc2 + E16.all.foldl (fun acc3 a4 ↦ acc3 + e16OrbitTerm a1 a3 a4) 0) init =
      init + l.foldl (fun acc2 a3 ↦
        acc2 + E16.all.foldl (fun acc3 a4 ↦ acc3 + e16OrbitTerm a1 a3 a4) 0) 0 := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + _), ih (E16.all.foldl _ 0), add_assoc]
  rw [e16SumChunk, List.foldl_append, hgen l2]
  rfl

private lemma e16SumChunk_all_eq_quarters (a1 : E16) :
    e16SumChunk a1 E16.all =
      e16SumChunk a1 e16Q0 + e16SumChunk a1 e16Q1 +
        e16SumChunk a1 e16Q2 + e16SumChunk a1 e16Q3 := by
  have hsplit : E16.all = e16Q0 ++ e16Q1 ++ e16Q2 ++ e16Q3 := rfl
  rw [hsplit, e16SumChunk_append, e16SumChunk_append, e16SumChunk_append]

private lemma e16Table2Sum_eq :
    (E16.all.map fun a1 ↦ e16SumChunk a1 E16.all).sum = 71856 := by
  have h1 : e16SumChunk .e1 E16.all = 12636 := by
    rw [e16SumChunk_all_eq_quarters, e16Sum_e1_q0, e16Sum_e1_q1, e16Sum_e1_q2, e16Sum_e1_q3]
  have h2 : e16SumChunk .e2 E16.all = 28304 := by
    rw [e16SumChunk_all_eq_quarters, e16Sum_e2_q0, e16Sum_e2_q1, e16Sum_e2_q2, e16Sum_e2_q3]
  have h6 : e16SumChunk .e6 E16.all = 10908 := by
    rw [e16SumChunk_all_eq_quarters, e16Sum_e6_q0, e16Sum_e6_q1, e16Sum_e6_q2, e16Sum_e6_q3]
  have h8 : e16SumChunk .e8 E16.all = 14160 := by
    rw [e16SumChunk_all_eq_quarters, e16Sum_e8_q0, e16Sum_e8_q1, e16Sum_e8_q2, e16Sum_e8_q3]
  have h9 : e16SumChunk .e9 E16.all = 5848 := by
    rw [e16SumChunk_all_eq_quarters, e16Sum_e9_q0, e16Sum_e9_q1, e16Sum_e9_q2, e16Sum_e9_q3]
  change (([.e0, .e1, .e2, .e3, .e4, .e5, .e6, .e7, .e8, .e9, .e10, .e11, .e12, .e13, .e14,
      .e15] : List E16).map fun a1 ↦ e16SumChunk a1 E16.all).sum = 71856
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    e16Sum_e0, h1, h2, e16Sum_e3, e16Sum_e4, e16Sum_e5, h6, e16Sum_e7, h8, h9,
    e16Sum_e10, e16Sum_e11, e16Sum_e12, e16Sum_e13, e16Sum_e14, e16Sum_e15]
  rfl

/-- **Table 2 ($\mathbb{F}_{2^4}$)** (`main.tex:820, 838`): over any finite field `F` of cardinality
`16`, there are `71856` involutory-liftable `4 × 4` representative MDS matrices. -/
theorem card_repInvolutoryMDS_four_card_sixteen {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 16) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F //
        IsRepMatrix M ∧ IsMDSMatrix M ∧ IsRepInvolutoryLiftable M } = 71856 := by
  classical
  rw [card_repInvolutoryMDS_eq_of_card_eq (L := GF16) (hcard.trans card_gf16.symm),
    card_repInvolutoryMDS_four_eq_card_normInv, card_normInv_eq_sum_fiber]
  let eqv3 : (E16 × E16 × E16) ≃ (GF16 × GF16 × GF16) :=
    { toFun := fun ⟨a, b, c⟩ ↦ (a.toGF16, b.toGF16, c.toGF16)
      invFun := fun ⟨a, b, c⟩ ↦ (E16.ofGF16 a, E16.ofGF16 b, E16.ofGF16 c)
      left_inv := fun ⟨a, b, c⟩ ↦
        Prod.ext (E16.ofGF16_toGF16 a) (Prod.ext (E16.ofGF16_toGF16 b) (E16.ofGF16_toGF16 c))
      right_inv := fun ⟨a, b, c⟩ ↦
        Prod.ext (E16.toGF16_ofGF16 a) (Prod.ext (E16.toGF16_ofGF16 b) (E16.toGF16_ofGF16 c)) }
  have hsum_e16 : ∑ t : GF16 × GF16 × GF16, normInvFiberCard t.1 t.2.1 t.2.2 =
      ∑ t : E16 × E16 × E16, normInvFiberCard t.1.toGF16 t.2.1.toGF16 t.2.2.toGF16 := by
    symm; exact Fintype.sum_equiv eqv3 _ _ fun ⟨_, _, _⟩ ↦ rfl
  rw [hsum_e16]
  let V : Finset (E16 × E16 × E16) := Finset.univ.filter fun t ↦ e16ValidB t = true
  let C : Finset (E16 × E16 × E16) := V.filter fun t ↦ e16TripleCanon t = t
  have hrestrict : ∑ t : E16 × E16 × E16, normInvFiberCard t.1.toGF16 t.2.1.toGF16 t.2.2.toGF16 =
      ∑ t ∈ V, normInvFiberCard t.1.toGF16 t.2.1.toGF16 t.2.2.toGF16 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_
    rw [normInvFiberCard_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    apply ht
    have hc := hp.block11_cond
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, e16ValidB, Bool.and_eq_true,
      e16Ne_eq_true_iff]
    refine ⟨⟨⟨⟨fun h ↦ hc.1 (h ▸ E16.toGF16_e0), fun h ↦ hc.2.1 (h ▸ E16.toGF16_e0)⟩,
      fun h ↦ hc.2.2.1 (h ▸ E16.toGF16_e0)⟩,
      fun h ↦ hc.2.2.2.1 (by rw [← E16.toGF16_mul, h])⟩,
      fun h ↦ hc.2.2.2.2 (by
        rw [← E16.toGF16_e1, ← E16.toGF16_add, ← E16.toGF16_add, ← E16.toGF16_mul, h])⟩
  rw [hrestrict]
  have hmaps : ∀ t ∈ V, e16TripleCanon t ∈ C := fun t ht ↦ by
    have hvt : e16ValidB t = true := (Finset.mem_filter.mp ht).2
    have hmem := e16TripleCanon_mem_orbit t
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, e16ValidB_of_mem_orbit hvt hmem⟩, e16TripleCanon_eq_of_mem_orbit hmem⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber_sum : ∀ rep ∈ C,
      (∑ t ∈ V with e16TripleCanon t = rep,
          normInvFiberCard t.1.toGF16 t.2.1.toGF16 t.2.2.toGF16) =
        (e16Dedup (e16Orbit rep)).length * e16FiberFast rep.1 rep.2.1 rep.2.2 := by
    intro rep hrep
    have hrepV : rep ∈ V := (Finset.mem_filter.mp hrep).1
    have hrepC : e16TripleCanon rep = rep := (Finset.mem_filter.mp hrep).2
    have hrep_valid : e16ValidB rep = true := (Finset.mem_filter.mp hrepV).2
    have hrep_a3 : rep.2.1 ≠ .e0 := by
      simp only [e16ValidB, Bool.and_eq_true, e16Ne_eq_true_iff] at hrep_valid
      exact hrep_valid.1.1.1.2
    have hfiber_eq : V.filter (fun t ↦ e16TripleCanon t = rep) =
        (e16Dedup (e16Orbit rep)).toFinset := by
      ext t
      simp only [Finset.mem_filter, List.mem_toFinset, mem_e16Dedup]
      constructor
      · rintro ⟨_, hct⟩
        exact e16Orbit_symm (hct ▸ e16TripleCanon_mem_orbit t)
      · intro ht
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e16ValidB_of_mem_orbit hrep_valid ht⟩,
          (e16TripleCanon_eq_of_mem_orbit ht).trans hrepC⟩
    rw [hfiber_eq]
    have hconst : ∀ t ∈ (e16Dedup (e16Orbit rep)).toFinset,
        normInvFiberCard t.1.toGF16 t.2.1.toGF16 t.2.2.toGF16 =
          e16FiberFast rep.1 rep.2.1 rep.2.2 := fun t ht ↦ by
      rw [List.mem_toFinset, mem_e16Dedup] at ht
      rw [normInvFiberCard_e16Orbit rep t hrep_a3 ht, e16FiberFast_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      List.toFinset_card_of_nodup (nodup_e16Dedup _)]
  rw [Finset.sum_congr rfl hfiber_sum]
  have hsum_all :
      ∑ rep ∈ C, (e16Dedup (e16Orbit rep)).length * e16FiberFast rep.1 rep.2.1 rep.2.2 =
      ∑ a1 : E16, ∑ a3 : E16, ∑ a4 : E16, e16OrbitTerm a1 a3 a4 := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let sw : (E16 × E16) × E16 ≃ E16 × E16 × E16 := Equiv.prodAssoc E16 E16 E16
    rw [Fintype.sum_equiv sw _ (fun t : E16 × E16 × E16 ↦ e16OrbitTerm t.1 t.2.1 t.2.2)
      (fun ⟨⟨_, _⟩, _⟩ ↦ rfl)]
    simp only [e16OrbitTerm]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t
    simp only [C, V, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      e16TripleBeq_eq_true_iff]
  rw [hsum_all]
  have hfold_sum : ∀ f : E16 → ℕ, E16.all.foldl (fun acc x ↦ acc + f x) 0 = ∑ x : E16, f x := by
    intro f
    have hgen : ∀ (l : List E16) (init : ℕ),
        l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
      intro l; induction l with
      | nil => intro init; simp
      | cons x xs ih => intro init; simp [ih, add_assoc]
    rw [hgen, zero_add, ← List.sum_toFinset _ E16.nodup_all]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp [E16.mem_all]
  have hchunk_eq : ∀ a1 : E16,
      (∑ a3 : E16, ∑ a4 : E16, e16OrbitTerm a1 a3 a4) = e16SumChunk a1 E16.all := fun a1 ↦ by
    rw [e16SumChunk]
    simp only [hfold_sum]
  simp only [hchunk_eq]
  have hlist_sum : (∑ a1 : E16, e16SumChunk a1 E16.all) =
      (E16.all.map fun a1 ↦ e16SumChunk a1 E16.all).sum := by
    rw [← List.sum_toFinset _ E16.nodup_all]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x; simp [E16.mem_all]
  rw [hlist_sum, e16Table2Sum_eq]

/-- **Table 2 ($\mathbb{F}_{2^4}$)** (`main.tex:820, 838`): over any finite field `F` of cardinality
`16`, there are `15^3 × 71856` involutory `4 × 4` MDS matrices. -/
theorem card_involutoryMDS_four_card_sixteen {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 16) :
    Nat.card { M : Matrix (Fin 4) (Fin 4) F // IsInvolutory M ∧ IsMDSMatrix M } =
      15 ^ 3 * 71856 := by
  have hchar : CharP F 2 := (charP_two_of_card_eq_two_pow (m := 4) hcard).1
  rw [card_involutoryMDS_eq_pow_mul_card_repInvolutoryMDS_char_two,
    card_repInvolutoryMDS_four_card_sixteen hcard, hcard]

end Table2GF16

end

end Papers.arxiv_2403_10372
