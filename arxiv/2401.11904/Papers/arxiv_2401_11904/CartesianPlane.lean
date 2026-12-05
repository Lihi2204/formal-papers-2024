module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Boutry, Stéphane Kastenbaum, Clément
   Saintier, "Towards an Independent Version of Tarski's System of Geometry", arXiv:2401.11904,
   https://arxiv.org/abs/2401.11904, DOI: https://doi.org/10.4204/EPTCS.398.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11904.CartesianModel
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The 2D Cartesian Plane Model of Tarski's Geometry

This module formalizes the 2D specialization (`n = 1`, i.e., `Fin 2 → R`) in Section 3.3
(`main.tex:324-386`) of Boutry, Kastenbaum, and Saintier (`arXiv:2401.11904`):

- `sqrL2Norm2D`, `cartCong_iff_sqrL2Norm2D` (`congP`, `main.tex:329-333`), and
  `cartBetS_iff_2D` (`betSP'`, `main.tex:335-338`).
- `row2`, `witnessA`, `witnessB`, `witnessC`, and `cart_lowerDim_2D` (axiom `A8`,
  `main.tex:348-356`).
- `cong_perp` (`main.tex:360-363`), `col_2D` (`main.tex:369-372`), and its full biconditional
  `col_2D_iff` (including the converse noted in footnote `main.tex:445`).
- `cart_upperDim_2D` (`A9`), `cart_upperDim'_2D` (`A9'`, `main.tex:375-378`), and
  `cart_proclus_2D` (`A10'`, `main.tex:322`).
- Bundled satisfiability theorems for Pythagorean ordered fields, real closed fields
  (`rcf_tarskiNeutral` / `Rcf_to_T2D` and `rcf_tarskiEuclidean` / `Rcf_to_T_euclidean`,
  `main.tex:382-384`), and `ℝ` with full second-order continuity (`real_tarskiSystem` and
  `real_variantSystem`).

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_11904

section Basic2D

/-- Squared Euclidean distance between two 2D points (`sqr_L2_norm_2D`, `main.tex:329-330`). -/
@[expose] def sqrL2Norm2D {R : Type*} [Field R] (a b : Fin 2 → R) : R :=
  (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2

/-- Coordinate characterization of 2D congruence (`Lemma congP`, `main.tex:332-333`). -/
theorem cartCong_iff_sqrL2Norm2D {R : Type*} [Field R] (a b c d : Fin 2 → R) :
    cartCong a b c d ↔ sqrL2Norm2D a b = sqrL2Norm2D c d := by
  have hsq : ∀ u v : Fin 2 → R, (v - u) ⬝ᵥ (v - u) = sqrL2Norm2D u v := by
    intro u v
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, sqrL2Norm2D, sq]
  change (b - a) ⬝ᵥ (b - a) = (d - c) ⬝ᵥ (d - c) ↔ sqrL2Norm2D a b = sqrL2Norm2D c d
  rw [hsq a b, hsq c d]

/-- Coordinate characterization of 2D strict betweenness (`Lemma betSP'`, `main.tex:335-338`). -/
theorem cartBetS_iff_2D {R : Type*} [Field R] [LinearOrder R] (a b c : Fin 2 → R) :
    cartBetS a b c ↔
      b 0 - a 0 = cartBetR a b c * (c 0 - a 0) ∧
      b 1 - a 1 = cartBetR a b c * (c 1 - a 1) ∧
      0 < cartBetR a b c ∧ cartBetR a b c < 1 := by
  rw [cartBetS_iff]
  constructor
  · rintro ⟨hba, hpos, hlt⟩
    exact ⟨congr_fun hba 0, congr_fun hba 1, hpos, hlt⟩
  · rintro ⟨h0, h1, hpos, hlt⟩
    refine ⟨?_, hpos, hlt⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1

/-- Constructor for 2D row vectors (`Definition row2`, `main.tex:348-349`). -/
@[expose] def row2 {R : Type*} (x y : R) : Fin 2 → R := ![x, y]

/-- First coordinate projection of `row2`. -/
@[simp] theorem row2_zero {R : Type*} (x y : R) : row2 x y 0 = x := rfl

/-- Second coordinate projection of `row2`. -/
@[simp] theorem row2_one {R : Type*} (x y : R) : row2 x y 1 = y := rfl

/-- First lower-dimension witness `(0, 0)` (`main.tex:351`). -/
@[expose] def witnessA {R : Type*} [Field R] : Fin 2 → R := row2 0 0

/-- Second lower-dimension witness `(0, 1)` (`main.tex:352`). -/
@[expose] def witnessB {R : Type*} [Field R] : Fin 2 → R := row2 0 1

/-- Third lower-dimension witness `(1, 0)` (`main.tex:353`). -/
@[expose] def witnessC {R : Type*} [Field R] : Fin 2 → R := row2 1 0

/-- Perpendicularity of the midpoint of a segment to an equidistant point (`Lemma cong_perp`,
`main.tex:360-363`). -/
theorem cong_perp {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a p q : Fin 2 → R) (h : cartCong a p a q) :
    let m : Fin 2 → R := (1 / (1 + 1 : R)) • (p + q)
    (p 0 - m 0) * (m 0 - a 0) + (p 1 - m 1) * (m 1 - a 1) = 0 := by
  intro m
  rw [cartCong_iff_sqrL2Norm2D] at h
  have h2ne : (1 + 1 : R) ≠ 0 := by
    have : (0 : R) < 1 + 1 := add_pos zero_lt_one zero_lt_one
    exact ne_of_gt this
  have hm0 : m 0 = (p 0 + q 0) / (1 + 1) := by
    simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hm1 : m 1 = (p 1 + q 1) / (1 + 1) := by
    simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [hm0, hm1]
  change (p 0 - a 0) ^ 2 + (p 1 - a 1) ^ 2 = (q 0 - a 0) ^ 2 + (q 1 - a 1) ^ 2 at h
  field_simp [h2ne]
  linarith

end Basic2D

section CollinearityAndDim2D

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Algebraic determinant condition implies 2D collinearity (`Lemma col_2D`, `main.tex:369-372`). -/
theorem col_2D (a b c : Fin 2 → R)
    (h : (a 0 - b 0) * (b 1 - c 1) = (a 1 - b 1) * (b 0 - c 0)) :
    cartBet a b c ∨ cartBet b c a ∨ cartBet c a b := by
  by_cases hab : a = b
  · exact Or.inl (cartBet_of_cartBetE ((cartBetE_iff a b c).mpr (Or.inl hab)))
  · by_cases hbc : b = c
    · exact Or.inl (cartBet_of_cartBetE ((cartBetE_iff a b c).mpr (Or.inr hbc)))
    · by_cases hac : a = c
      · exact Or.inr (Or.inr (cartBet_of_cartBetE ((cartBetE_iff c a b).mpr (Or.inl hac.symm))))
      · have hca_ne : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
        have hdet : (b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0) := by linarith
        have hex_k : ∃ k : R, b - a = k • (c - a) := by
          by_cases hc0 : c 0 - a 0 ≠ 0
          · refine ⟨(b 0 - a 0) / (c 0 - a 0), ?_⟩
            funext i
            fin_cases i
            · simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              exact (div_mul_cancel₀ (b 0 - a 0) hc0).symm
            · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [hc0]
              linarith
          · push Not at hc0
            have hc1 : c 1 - a 1 ≠ 0 := by
              intro h1
              apply hca_ne
              funext i
              fin_cases i
              · exact hc0
              · exact h1
            have hb0 : b 0 - a 0 = 0 := by
              have : (b 0 - a 0) * (c 1 - a 1) = 0 := by rw [hdet, hc0, mul_zero]
              exact (mul_eq_zero.mp this).resolve_right hc1
            refine ⟨(b 1 - a 1) / (c 1 - a 1), ?_⟩
            funext i
            fin_cases i
            · simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                hb0, hc0, mul_zero]
            · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              exact (div_mul_cancel₀ (b 1 - a 1) hc1).symm
        obtain ⟨k, hk⟩ := hex_k
        by_cases hk0 : 0 ≤ k
        · by_cases hk1 : k ≤ 1
          · exact Or.inl ((cartBet_iff_exists a b c).mpr ⟨k, hk0, hk1, hk⟩)
          · push Not at hk1
            have hkpos : 0 < k := lt_trans zero_lt_one hk1
            have hkne : k ≠ 0 := ne_of_gt hkpos
            have hbac : cartBet a c b := by
              rw [cartBet_iff_exists]
              refine ⟨k⁻¹, (inv_pos.mpr hkpos).le, (inv_le_one_of_one_le₀ hk1.le), ?_⟩
              funext i
              have hi : b i - a i = k * (c i - a i) := congr_fun hk i
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              rw [hi, ← mul_assoc, inv_mul_cancel₀ hkne, one_mul]
            exact Or.inr (Or.inl (cart_betSymm a c b hbac))
        · push Not at hk0
          have h1kpos : 0 < 1 - k := by linarith
          have h1kne : 1 - k ≠ 0 := ne_of_gt h1kpos
          have hbac : cartBet b a c := by
            rw [cartBet_iff_exists]
            refine ⟨(-k) / (1 - k), div_nonneg (by linarith) h1kpos.le,
              (div_le_one h1kpos).mpr (by linarith), ?_⟩
            funext i
            have hi : b i - a i = k * (c i - a i) := congr_fun hk i
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have hcb : c i - b i = (1 - k) * (c i - a i) := by linarith
            rw [hcb]
            field_simp [h1kne]
            linarith
          exact Or.inr (Or.inr (cart_betSymm b a c hbac))

/-- Full algebraic characterization of 2D collinearity (`Lemma col_2D` and its converse,
footnote `main.tex:445`). -/
theorem col_2D_iff (a b c : Fin 2 → R) :
    Col (cartBet (R := R) (n := 1)) a b c ↔
      (a 0 - b 0) * (b 1 - c 1) = (a 1 - b 1) * (b 0 - c 0) := by
  constructor
  · rintro (h | h | h)
    · obtain ⟨k, _, _, hba⟩ := (cartBet_iff_exists a b c).mp h
      have h0 : b 0 - a 0 = k * (c 0 - a 0) := congr_fun hba 0
      have h1 : b 1 - a 1 = k * (c 1 - a 1) := congr_fun hba 1
      have hbc0 : b 0 - c 0 = (k - 1) * (c 0 - a 0) := by linarith
      have hbc1 : b 1 - c 1 = (k - 1) * (c 1 - a 1) := by linarith
      have hab0 : a 0 - b 0 = -k * (c 0 - a 0) := by linarith
      have hab1 : a 1 - b 1 = -k * (c 1 - a 1) := by linarith
      rw [hab0, hab1, hbc0, hbc1]
      ring
    · obtain ⟨k, _, _, hcb⟩ := (cartBet_iff_exists b c a).mp h
      have h0 : c 0 - b 0 = k * (a 0 - b 0) := congr_fun hcb 0
      have h1 : c 1 - b 1 = k * (a 1 - b 1) := congr_fun hcb 1
      have hbc0 : b 0 - c 0 = -k * (a 0 - b 0) := by linarith
      have hbc1 : b 1 - c 1 = -k * (a 1 - b 1) := by linarith
      rw [hbc0, hbc1]
      ring
    · obtain ⟨k, _, _, hac⟩ := (cartBet_iff_exists c a b).mp h
      have h0 : a 0 - c 0 = k * (b 0 - c 0) := congr_fun hac 0
      have h1 : a 1 - c 1 = k * (b 1 - c 1) := congr_fun hac 1
      have hab0 : a 0 - b 0 = (k - 1) * (b 0 - c 0) := by linarith
      have hab1 : a 1 - b 1 = (k - 1) * (b 1 - c 1) := by linarith
      rw [hab0, hab1]
      ring
  · exact col_2D a b c

/-- Axiom `A8` (lower 2-dimensional axiom) in the 2D Cartesian plane using `(0, 0)`, `(0, 1)`,
`(1, 0)` (`main.tex:345-356`). -/
theorem cart_lowerDim_2D : LowerDim (cartBet (R := R) (n := 1)) := by
  have hnotcol : ¬ Col (cartBet (R := R) (n := 1)) witnessA witnessB witnessC := by
    intro h
    have hdet := (col_2D_iff witnessA witnessB witnessC).mp h
    simp only [witnessA, witnessB, witnessC, row2, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hdet
    exact zero_ne_one (by linarith : (0 : R) = 1)
  exact ⟨witnessA, witnessB, witnessC, fun h ↦ hnotcol (Or.inl h),
    fun h ↦ hnotcol (Or.inr (Or.inl h)), fun h ↦ hnotcol (Or.inr (Or.inr h))⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma fin2_eq_of_sub_zero {u v : Fin 2 → R}
    (h0 : u 0 - v 0 = 0) (h1 : u 1 - v 1 = 0) : u = v := by
  funext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1

/-- Axiom `A9` (upper 2-dimensional axiom) in the 2D Cartesian plane, proved via `cong_perp`
and `col_2D` (`main.tex:357-378`). -/
theorem cart_upperDim_2D :
    UpperDim (cartBet (R := R) (n := 1)) (cartCong (R := R) (n := 1)) := by
  intro a b c p q hap hbp hcp hpq
  let m : Fin 2 → R := (1 / (1 + 1 : R)) • (p + q)
  have ha : (p 0 - m 0) * (m 0 - a 0) + (p 1 - m 1) * (m 1 - a 1) = 0 := cong_perp a p q hap
  have hb : (p 0 - m 0) * (m 0 - b 0) + (p 1 - m 1) * (m 1 - b 1) = 0 := cong_perp b p q hbp
  have hc : (p 0 - m 0) * (m 0 - c 0) + (p 1 - m 1) * (m 1 - c 1) = 0 := cong_perp c p q hcp
  have h1 : (p 0 - m 0) * (a 0 - b 0) + (p 1 - m 1) * (a 1 - b 1) = 0 := by linarith
  have h2 : (p 0 - m 0) * (b 0 - c 0) + (p 1 - m 1) * (b 1 - c 1) = 0 := by linarith
  have h2ne : (1 + 1 : R) ≠ 0 := ne_of_gt (add_pos zero_lt_one zero_lt_one)
  have hpm_ne : p 0 - m 0 ≠ 0 ∨ p 1 - m 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hm0 : m 0 = (p 0 + q 0) / (1 + 1) := by
      simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hm1 : m 1 = (p 1 + q 1) / (1 + 1) := by
      simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hp0 : p 0 - q 0 = 0 := by
      have hsub := hboth.1
      rw [hm0] at hsub
      have hdiv : (p 0 - q 0) / (1 + 1) = 0 := by
        field_simp [h2ne] at hsub ⊢
        linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right h2ne
    have hp1 : p 1 - q 1 = 0 := by
      have hsub := hboth.2
      rw [hm1] at hsub
      have hdiv : (p 1 - q 1) / (1 + 1) = 0 := by
        field_simp [h2ne] at hsub ⊢
        linarith
      exact (div_eq_zero_iff.mp hdiv).resolve_right h2ne
    exact hpq (fin2_eq_of_sub_zero hp0 hp1)
  apply col_2D a b c
  rcases hpm_ne with hpm0 | hpm1
  · have hmul : (p 0 - m 0) * ((a 0 - b 0) * (b 1 - c 1) - (a 1 - b 1) * (b 0 - c 0)) = 0 := by
      calc
        (p 0 - m 0) * ((a 0 - b 0) * (b 1 - c 1) - (a 1 - b 1) * (b 0 - c 0))
            = ((p 0 - m 0) * (a 0 - b 0) + (p 1 - m 1) * (a 1 - b 1)) * (b 1 - c 1) -
              ((p 0 - m 0) * (b 0 - c 0) + (p 1 - m 1) * (b 1 - c 1)) * (a 1 - b 1) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hzero := (mul_eq_zero.mp hmul).resolve_left hpm0
    linarith
  · have hmul : (p 1 - m 1) * ((a 0 - b 0) * (b 1 - c 1) - (a 1 - b 1) * (b 0 - c 0)) = 0 := by
      calc
        (p 1 - m 1) * ((a 0 - b 0) * (b 1 - c 1) - (a 1 - b 1) * (b 0 - c 0))
            = ((p 0 - m 0) * (b 0 - c 0) + (p 1 - m 1) * (b 1 - c 1)) * (a 0 - b 0) -
              ((p 0 - m 0) * (a 0 - b 0) + (p 1 - m 1) * (a 1 - b 1)) * (b 0 - c 0) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hzero := (mul_eq_zero.mp hmul).resolve_left hpm1
    linarith

/-- Axiom `A9'` (Gupta's upper 2-dimensional axiom) in the 2D Cartesian plane. -/
theorem cart_upperDim'_2D :
    UpperDim' (cartBet (R := R) (n := 1)) (cartCong (R := R) (n := 1)) :=
  (upperDim_iff_upperDim'
    (fun a b ↦ cartBet_of_cartBetE ((cartBetE_iff a a b).mpr (Or.inl rfl)))
    (fun a b ↦ cartBet_of_cartBetE ((cartBetE_iff a b b).mpr (Or.inr rfl)))).mp
    cart_upperDim_2D

/-- Axiom `A10'` (Proclus' parallel postulate) holds in the 2D Cartesian plane over any linearly
ordered field (`main.tex:322`). -/
theorem cart_proclus_2D : ProclusAxiom (cartBet (R := R) (n := 1)) := by
  intro a b c d p q hpar habp hnabq
  rw [col_2D_iff] at habp hnabq
  have hcol_line : ∀ u v w : Fin 2 → R,
      (u 0 - v 0) * (v 1 - w 1) = (u 1 - v 1) * (v 0 - w 0) ↔
      (v 0 - u 0) * (w 1 - u 1) = (v 1 - u 1) * (w 0 - u 0) := by
    intro u v w
    constructor <;> intro h <;> linarith
  have habp' : (b 0 - a 0) * (p 1 - a 1) = (b 1 - a 1) * (p 0 - a 0) := (hcol_line a b p).mp habp
  have hnabq' : (b 0 - a 0) * (q 1 - a 1) ≠ (b 1 - a 1) * (q 0 - a 0) :=
    fun h ↦ hnabq ((hcol_line a b q).mpr h)
  -- `q - p` is not parallel to `b - a`.
  have hqp_ab_ne : (b 0 - a 0) * (q 1 - p 1) - (b 1 - a 1) * (q 0 - p 0) ≠ 0 := by
    intro h0
    apply hnabq'
    linarith
  rcases hpar with ⟨_, hcd, _, hdisj⟩ | ⟨hab, _, hacd, hbcd⟩
  · -- Strictly parallel case: first deduce direction vectors `b - a` and `d - c` are parallel.
    have hdir : (b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0) = 0 := by
      by_contra hΔ
      set Δ := (b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0)
      set s := ((c 0 - a 0) * (d 1 - c 1) - (c 1 - a 1) * (d 0 - c 0)) / Δ
      let x : Fin 2 → R := a + s • (b - a)
      apply hdisj
      refine ⟨x, ?_, ?_⟩
      · rw [col_2D_iff]
        simp only [x, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [col_2D_iff]
        simp only [x, s, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hΔ]
        simp only [Δ]
        ring
    -- Hence `d - c` is not parallel to `q - p`.
    have hΔ2_ne : (d 0 - c 0) * (q 1 - p 1) - (d 1 - c 1) * (q 0 - p 0) ≠ 0 := by
      intro hΔ2
      have hdc_ne : d 0 - c 0 ≠ 0 ∨ d 1 - c 1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hcd (fin2_eq_of_sub_zero hboth.1 hboth.2).symm
      rcases hdc_ne with hdc0 | hdc1
      · apply hqp_ab_ne
        have hmul : (d 0 - c 0) * ((b 0 - a 0) * (q 1 - p 1) - (b 1 - a 1) * (q 0 - p 0)) = 0 := by
          calc
            (d 0 - c 0) * ((b 0 - a 0) * (q 1 - p 1) - (b 1 - a 1) * (q 0 - p 0))
                = (b 0 - a 0) * ((d 0 - c 0) * (q 1 - p 1) - (d 1 - c 1) * (q 0 - p 0)) +
                  (q 0 - p 0) * ((b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0)) := by ring
            _ = 0 := by rw [hΔ2, hdir]; ring
        exact (mul_eq_zero.mp hmul).resolve_left hdc0
      · apply hqp_ab_ne
        have hmul : (d 1 - c 1) * ((b 0 - a 0) * (q 1 - p 1) - (b 1 - a 1) * (q 0 - p 0)) = 0 := by
          calc
            (d 1 - c 1) * ((b 0 - a 0) * (q 1 - p 1) - (b 1 - a 1) * (q 0 - p 0))
                = (b 1 - a 1) * ((d 0 - c 0) * (q 1 - p 1) - (d 1 - c 1) * (q 0 - p 0)) +
                  (q 1 - p 1) * ((b 0 - a 0) * (d 1 - c 1) - (b 1 - a 1) * (d 0 - c 0)) := by ring
            _ = 0 := by rw [hΔ2, hdir]; ring
        exact (mul_eq_zero.mp hmul).resolve_left hdc1
    set Δ₂ := (d 0 - c 0) * (q 1 - p 1) - (d 1 - c 1) * (q 0 - p 0)
    set t := ((p 0 - c 0) * (q 1 - p 1) - (p 1 - c 1) * (q 0 - p 0)) / Δ₂
    let y : Fin 2 → R := c + t • (d - c)
    refine ⟨y, ?_, ?_⟩
    · rw [col_2D_iff]
      simp only [y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [col_2D_iff]
      simp only [y, t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hΔ2_ne]
      simp only [Δ₂]
      ring
  · -- Coincident-line case: `p` already lies on line `cd`.
    rw [col_2D_iff] at hacd hbcd
    refine ⟨p, ?_, ?_⟩
    · rw [col_2D_iff]
      have hba_ne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hab (fin2_eq_of_sub_zero hboth.1 hboth.2).symm
      have ha1 : (d 0 - c 0) * (a 1 - c 1) = (d 1 - c 1) * (a 0 - c 0) := by linarith
      have : (d 0 - c 0) * (b 1 - c 1) = (d 1 - c 1) * (b 0 - c 0) := by linarith
      have hdir : (d 0 - c 0) * (b 1 - a 1) = (d 1 - c 1) * (b 0 - a 0) := by linarith
      have hp1 : (d 0 - c 0) * (p 1 - c 1) = (d 1 - c 1) * (p 0 - c 0) := by
        rcases hba_ne with hba0 | hba1
        · have hmul :
              (b 0 - a 0) * ((d 0 - c 0) * (p 1 - c 1) - (d 1 - c 1) * (p 0 - c 0)) = 0 := by
            calc
              (b 0 - a 0) * ((d 0 - c 0) * (p 1 - c 1) - (d 1 - c 1) * (p 0 - c 0))
                  = (d 0 - c 0) * ((b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)) +
                    (p 0 - a 0) * ((d 0 - c 0) * (b 1 - a 1) - (d 1 - c 1) * (b 0 - a 0)) +
                    (b 0 - a 0) * ((d 0 - c 0) * (a 1 - c 1) - (d 1 - c 1) * (a 0 - c 0)) := by
                ring
              _ = 0 := by rw [habp', hdir, ha1]; ring
          have h0 := (mul_eq_zero.mp hmul).resolve_left hba0
          linarith
        · have hmul :
              (b 1 - a 1) * ((d 0 - c 0) * (p 1 - c 1) - (d 1 - c 1) * (p 0 - c 0)) = 0 := by
            calc
              (b 1 - a 1) * ((d 0 - c 0) * (p 1 - c 1) - (d 1 - c 1) * (p 0 - c 0))
                  = (d 1 - c 1) * ((b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)) +
                    (p 1 - a 1) * ((d 0 - c 0) * (b 1 - a 1) - (d 1 - c 1) * (b 0 - a 0)) +
                    (b 1 - a 1) * ((d 0 - c 0) * (a 1 - c 1) - (d 1 - c 1) * (a 0 - c 0)) := by
                ring
              _ = 0 := by rw [habp', hdir, ha1]; ring
          have h0 := (mul_eq_zero.mp hmul).resolve_left hba1
          linarith
      linarith
    · exact Or.inr (Or.inr (cartBet_of_cartBetE ((cartBetE_iff p p q).mpr (Or.inl rfl))))

end CollinearityAndDim2D

section BundledCartesianModels

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The Cartesian plane over a Pythagorean ordered field is a model of 2D neutral Tarski
geometry (`A0`–`A9`, `main.tex:201,379`). -/
theorem pythagorean_tarskiNeutral [IsPythagorean R] :
    TarskiNeutral (Fin 2 → R) (cartBet (R := R) (n := 1)) (cartCong (R := R) (n := 1)) where
  point_eq_dec := cart_pointEqDec
  cong_symm := cart_congSymm
  cong_pseudo_trans := cart_congPseudoTrans
  cong_id := cart_congId
  segment_construction := cart_segmentConstruction
  five_segment := cart_fiveSegment
  bet_id := cart_betId
  inner_pasch := cart_innerPasch
  lower_dim := cart_lowerDim_2D
  upper_dim := cart_upperDim_2D

/-- The Cartesian plane over a Pythagorean ordered field is a model of 2D Euclidean Tarski
geometry (`A0`–`A10`, `main.tex:201,379`). -/
theorem pythagorean_tarskiEuclidean [IsPythagorean R] :
    TarskiEuclidean (Fin 2 → R) (cartBet (R := R) (n := 1)) (cartCong (R := R) (n := 1)) :=
  { pythagorean_tarskiNeutral R with euclid := cart_euclid }

/-- The Cartesian plane over a real closed field is a model of 2D neutral Tarski geometry
(`Global Instance Rcf_to_T2D`, `main.tex:382`). -/
theorem rcf_tarskiNeutral [IsRealClosed R] :
    TarskiNeutral (Fin 2 → R) (cartBet (R := R) (n := 1)) (cartCong (R := R) (n := 1)) := by
  have : IsPythagorean R := isPythagorean_of_isRealClosed R
  exact pythagorean_tarskiNeutral R

/-- The Cartesian plane over a real closed field is a model of 2D Euclidean Tarski geometry
(`Global Instance Rcf_to_T_euclidean`, `main.tex:384`). -/
theorem rcf_tarskiEuclidean [IsRealClosed R] :
    TarskiEuclidean (Fin 2 → R) (cartBet (R := R) (n := 1)) (cartCong (R := R) (n := 1)) := by
  have : IsPythagorean R := isPythagorean_of_isRealClosed R
  exact pythagorean_tarskiEuclidean R

/-- The Cartesian plane over a Pythagorean ordered field satisfies the neutral fragment of the
Section 2.3 variant system. -/
theorem pythagorean_variantNeutral [IsPythagorean R] :
    VariantNeutral (Fin 2 → R) (cartBet (R := R) (n := 1)) (cartCong (R := R) (n := 1)) :=
  tarskiNeutral_to_variantNeutral (pythagorean_tarskiNeutral R)

/-- The Cartesian plane over a Pythagorean ordered field satisfies the Euclidean fragment of the
Section 2.3 variant system (`A0, A1, A2', A3–A5, A7', A8, A9', A10', A14, A15`,
`main.tex:201,379`). -/
theorem pythagorean_variantEuclidean [IsPythagorean R] :
    VariantEuclidean (Fin 2 → R) (cartBet (R := R) (n := 1)) (cartCong (R := R) (n := 1)) :=
  { pythagorean_variantNeutral R with proclus := cart_proclus_2D }

/-- The Cartesian plane over a real closed field satisfies the Euclidean fragment of the
Section 2.3 variant system (`main.tex:379-384`). -/
theorem rcf_variantEuclidean [IsRealClosed R] :
    VariantEuclidean (Fin 2 → R) (cartBet (R := R) (n := 1)) (cartCong (R := R) (n := 1)) := by
  have : IsPythagorean R := isPythagorean_of_isRealClosed R
  exact pythagorean_variantEuclidean R

/-- `ℝ²` satisfies the complete planar Tarski axiom system (`A0`–`A11`, including second-order
continuity `A11`), witnessing consistency and joint non-vacuity of `TarskiSystem`. -/
theorem real_tarskiSystem :
    TarskiSystem (Fin 2 → ℝ) (cartBet (R := ℝ) (n := 1)) (cartCong (R := ℝ) (n := 1)) :=
  { rcf_tarskiEuclidean ℝ with continuity := cart_continuity_real }

/-- `ℝ²` satisfies the complete Section 2.3 variant system (`A0, A1, A2', A3–A5, A7', A8, A9',
A10', A11', A14, A15`), witnessing consistency and joint non-vacuity of `VariantSystem`. -/
theorem real_variantSystem :
    VariantSystem (Fin 2 → ℝ) (cartBet (R := ℝ) (n := 1)) (cartCong (R := ℝ) (n := 1)) :=
  { rcf_variantEuclidean ℝ with continuity' := cart_continuity'_real }

/-- `ℝ²` satisfies Gupta's complete independent system (`main.tex:153`). -/
theorem real_guptaSystem :
    GuptaSystem (Fin 2 → ℝ) (cartBet (R := ℝ) (n := 1)) (cartCong (R := ℝ) (n := 1)) :=
  tarskiSystem_to_guptaSystem real_tarskiSystem

end BundledCartesianModels

end Papers.arxiv_2401_11904
