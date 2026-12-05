module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, "Some new
   classes of permutation polynomials and their compositional inverses", arXiv:2407.12688,
   https://arxiv.org/abs/2407.12688, DOI: https://doi.org/10.1016/j.ffa.2025.102685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12688.KnownClassTable3

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Frobenius
import Papers.arxiv_2407_12688.KnownClassProp49

/-!
# Propositions 4.10–4.11 (Table 3 Rows 12–18) and Row 15 Remark

This module formalizes Propositions 4.10 and 4.11 (`\label{P7}`, Table 3 Rows
12–14 and 16–18) together with the remark on Table 3 Row 15 (`[YD2]`) in Section 4.2.3 of
Sartaj Ul Hasan and Ramandeep Kaur, *Some new classes of permutation polynomials and their
compositional inverses* (`arXiv:2407.12688`, `main.tex`, lines
768–786):

1. **Proposition 4.10 (`Prop410Rows12To14`, Table 3 Rows 12–14)**:
   * Additive-radical characterizations (`additiveRadical_table3Row12Poly`,
     `additiveRadical_table3Row13Poly`, `additiveRadical_linear_add_frobSub_pow`,
     `additiveRadical_table3Row14Poly`, `natCard_additiveRadical_linear_add_frobSub_pow`).
   * Unconditional linear inequivalence (`not_isLinearlyEquivalent_cubicTrace_table3Row12`,
     `not_isLinearlyEquivalent_cubicTrace_table3Row13`,
     `not_isLinearlyEquivalent_cubicTrace_table3Row14`).
   * Unconditional QM-inequivalence under Table 3's congruence conditions on Rows 12 and 14
     (`not_isQMEquivalent_cubicTrace_table3Row12`,
     `not_isQMEquivalent_cubicTrace_table3Row13`, `not_isQMEquivalent_cubicTrace_table3Row14`).
2. **Proposition 4.11 (`Prop411Rows16To18`, Table 3 Rows 16–18)**:
   * Row 16 collapse (`eval_table3Row16Poly_eq_of_eval_zero`) and additive-$s$ counterexamples to
     the literal statement (`exists_counterexample_prop411_row16_additive` with $s = s' = 3 > 1$
     for Rows 16–17, and `exists_counterexample_prop411_qm_additive` for Row 18 when $m \nmid k$
     and $(q - 1) \mid (s - 1)$).
   * Sharp repaired linear and QM-inequivalence for Row 16
     (`not_isLinearlyEquivalent_cubicTrace_table3Row16`,
     `not_isQMEquivalent_cubicTrace_table3Row16`), Row 17
     (`not_isLinearlyEquivalent_cubicTrace_table3Row17`,
     `not_isLinearlyEquivalent_cubicTrace_table3Row17_of_dvd`,
     `not_isQMEquivalent_cubicTrace_table3Row17_of_dvd`,
     `not_equiv_cubicTrace_table3Row17_pow_base`), and Row 18
     (`not_isLinearlyEquivalent_cubicTrace_table3Row18`,
     `not_isLinearlyEquivalent_cubicTrace_table3Row18_of_dvd`,
     `not_isQMEquivalent_cubicTrace_table3Row18_of_dvd`).
3. **Row 15 Remark (`Row15Remark`, `main.tex`, line 784)**:
   * `not_all_coeffs_in_baseField_cubicLinPart` and its specializations
     `not_all_coeffs_in_baseField_linPartF1` and
     `not_all_coeffs_in_baseField_linPartF2_to_F6`, with boundary witness
     `exists_linPartF5_all_coeffs_in_baseField` at $a = 2 \in \mu_{57} \cap \mathbb{F}_7$.

## Formalization Notes

* In `main.tex` (`\label{P8}`, lines 775–782), Proposition 4.11
  omits the non-additivity hypothesis on $x \mapsto x^s$ over $\mathbb{F}_q$ in the linear case
  for Row 16 and when $3m \mid k$ for Rows 17–18 (as witnessed by
  `exists_counterexample_prop411_row16_additive` with $s = s' = 3 > 1$), as well as in the QM
  case for Rows 17–18 when $m \nmid k$ (as witnessed by
  `exists_counterexample_prop411_qm_additive`).
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

private lemma pow_prime_pow_gcd_eq_self {E : Type*} [CommMonoid E] {p : ℕ} (x : E) :
    ∀ a b : ℕ, x ^ (p ^ a) = x → x ^ (p ^ b) = x → x ^ (p ^ Nat.gcd a b) = x := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 b => intro _ hb; rw [Nat.gcd_zero_left]; exact hb
  | H1 a b ha ih =>
    intro ha_eq hb_eq
    rw [Nat.gcd_rec]
    apply ih _ ha_eq
    have hpow_mul : ∀ t : ℕ, x ^ (p ^ (a * t)) = x := fun t ↦ by
      induction t with
      | zero => simp only [mul_zero, pow_zero, pow_one]
      | succ t iht => rw [Nat.mul_succ, pow_add, pow_mul, iht, ha_eq]
    have hb_rw : x ^ (p ^ (b % a)) = x ^ (p ^ b) := by
      conv_rhs => rw [← Nat.div_add_mod b a, pow_add, pow_mul, hpow_mul (b / a)]
    rw [hb_rw, hb_eq]

private lemma pow_prime_pow_eq_self_of_dvd {E : Type*} [CommMonoid E] {p d k : ℕ} (x : E)
    (hd : d ∣ k) (hx : x ^ (p ^ d) = x) : x ^ (p ^ k) = x := by
  obtain ⟨r, rfl⟩ := hd
  induction r with
  | zero => simp only [mul_zero, pow_zero, pow_one]
  | succ r ihr => rw [Nat.mul_succ, pow_add, pow_mul, ihr, hx]

private lemma false_of_isQMEquivalent_of_additive_of_additiveRadical_eq_baseField
    {p m s : ℕ} [Fact p.Prime] (hm : 0 < m) (hs : 0 < s) (hdvd : (p ^ m - 1) ∣ (s - 1))
    {L_t g : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hf : (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s).IsPermutation)
    (hqm : FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s) g)
    (hrad : FiniteField.additiveRadical g =
      (baseField p m (3 * m) : Set (GaloisField p (3 * m)))) : False := by
  let E := GaloisField p (3 * m)
  have hp : p.Prime := Fact.out
  have hf_add := eval_cubicTrace_add_of_dvd hm hs hdvd hLt
  have h1 : (1 : E) ∈ FiniteField.additiveRadical g := by
    rw [hrad]
    exact one_mem _
  have h_univ := additiveRadical_eq_univ_of_isQMEquivalent_of_additive hf_add hf hqm one_ne_zero h1
  have hset : (baseField p m (3 * m) : Set E) = Set.univ := hrad.symm.trans h_univ
  have hcard := congrArg (fun S : Set E ↦ Nat.card S) hset
  rw [SetLike.coe_sort_coe, natCard_baseField_three_mul hm, Nat.card_congr (Equiv.Set.univ E),
    GaloisField.card p (3 * m) (by positivity)] at hcard
  have hlt : p ^ m < p ^ (3 * m) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
  omega

/-! ### 3. Proposition 4.10 (Table 3 Rows 12–14: Linear and QM-Inequivalence) -/

section Prop410Rows12To14

private lemma natCard_range_frobSub {p m k : ℕ} [Fact p.Prime] (hm : 0 < m) :
    let E := GaloisField p (3 * m)
    Nat.card (Set.range (fun x : E ↦ x ^ (p ^ k) - x)) =
      p ^ (3 * m - Nat.gcd k (3 * m)) := by
  let E := GaloisField p (3 * m)
  set d := Nat.gcd k (3 * m)
  have hp : p.Prime := Fact.out
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hd_dvd : d ∣ 3 * m := Nat.gcd_dvd_right k (3 * m)
  have hd_le : d ≤ 3 * m := Nat.le_of_dvd h3m_pos hd_dvd
  have hker_iff : ∀ x : E, x ^ (p ^ k) - x = 0 ↔ x ∈ baseField p d (3 * m) := fun x ↦ by
    rw [sub_eq_zero, mem_baseField_iff]
    constructor
    · intro hxk
      exact pow_prime_pow_gcd_eq_self x k (3 * m) hxk (pow_card_eq_self_galoisField hm x)
    · intro hxd
      exact pow_prime_pow_eq_self_of_dvd x (Nat.gcd_dvd_left k (3 * m)) hxd
  let φ : E →+ E :=
    { toFun := fun x ↦ x ^ (p ^ k) - x
      map_zero' := by rw [zero_pow (pow_pos hp.pos k).ne', sub_self]
      map_add' := fun x y ↦ by rw [add_pow_char_pow]; ring }
  have hker_eq : (φ.ker : Set E) = (baseField p d (3 * m) : Set E) := by
    ext x; exact hker_iff x
  have hrange_eq : Set.range (fun x : E ↦ x ^ (p ^ k) - x) = (φ.range : Set E) := rfl
  dsimp only
  rw [hrange_eq]
  have hmul : Nat.card φ.range * Nat.card φ.ker = Nat.card E := by
    have h1 := AddSubgroup.card_mul_index φ.ker
    rw [AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, mul_comm] at h1
    exact h1
  have hcard_ker : Nat.card φ.ker = p ^ d := by
    rw [show Nat.card φ.ker = Nat.card (φ.ker : Set E) from rfl, hker_eq]
    exact natCard_baseField h3m_pos hd_dvd
  have hcard_E : Nat.card E = p ^ (3 * m) := GaloisField.card p (3 * m) h3m_pos.ne'
  rw [hcard_ker, hcard_E] at hmul
  have hpow_eq : p ^ (3 * m) = p ^ (3 * m - d) * p ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd_le]
  rw [hpow_eq] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos d) hmul

private lemma charTwo_frobAdd_eq_frobSub (m k : ℕ) (x : GaloisField 2 (3 * m)) :
    x ^ (2 ^ k) + x = x ^ (2 ^ k) - x := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

/-- Additive radical of Table 3 Row 12 (`[XFZ]`, Prop 1) equals `baseField 2 m (3 * m)`. -/
theorem additiveRadical_table3Row12Poly {m s' : ℕ} (hm : 0 < m) (hs' : 0 < s')
    (hmod : s' * (2 ^ m + 1) ≡ 1 [MOD 2 ^ (3 * m) - 1]) (b : GaloisField 2 (3 * m)) :
    FiniteField.additiveRadical (table3Row12Poly m s' b) =
      (baseField 2 m (3 * m) : Set (GaloisField 2 (3 * m))) := by
  let E := GaloisField 2 (3 * m)
  set q := 2 ^ m
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hq2 : 2 ≤ q := le_trans (by decide) (Nat.le_self_pow hm.ne' 2)
  have hpow_inv : ∀ w : E, (w ^ s') ^ (q + 1) = w := fun w ↦ by
    rw [← pow_mul]
    by_cases hw : w = 0
    · rw [hw, zero_pow (Nat.mul_pos hs' (Nat.succ_pos q)).ne']
    · have h1 : 1 ≤ s' * (q + 1) := Nat.mul_pos hs' (Nat.succ_pos q)
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' h1).mp hmod.symm
      have heq : s' * (q + 1) = (2 ^ (3 * m) - 1) * t + 1 := by omega
      let _ : Fintype E := Fintype.ofFinite E
      have hw1 : w ^ (2 ^ (3 * m) - 1) = 1 := by
        rw [← GaloisField.card 2 (3 * m) h3m_pos.ne', Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one w hw
      rw [heq, pow_add, pow_mul, hw1, one_pow, one_mul, pow_one]
  apply Set.Subset.antisymm
  · intro u hu
    change u ∈ baseField 2 m (3 * m)
    rw [mem_baseField_iff]
    set y : E := u ^ q + u
    by_contra hu_ne
    have hy0 : y ≠ 0 := by
      intro h0
      apply hu_ne
      have := eq_neg_of_add_eq_zero_left h0
      simpa [CharTwo.neg_eq] using this
    let S : Set E := Set.range (fun x : E ↦ x ^ q + x)
    have hadd_S : ∀ z ∈ S, (z + y) ^ s' = z ^ s' + y ^ s' := by
      rintro z ⟨x, rfl⟩
      have h := FiniteField.mem_additiveRadical.mp hu x
      simp only [eval_table3Row12Poly] at h
      have hux : (u + x) ^ q + (u + x) = y + (x ^ q + x) := by
        rw [add_pow_char_pow]; dsimp only [y]; ring
      rw [hux, add_comm y (x ^ q + x)] at h
      linear_combination h
    let P : E[X] := C (y ^ s') * X ^ q + C ((y ^ s') ^ q) * X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hcq : P.coeff q = y ^ s' := by
        dsimp only [P]
        rw [coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl, coeff_C_mul_X,
          ite_eq_right (by omega : q ≠ 1), add_zero]
      rw [h0, coeff_zero] at hcq
      exact pow_ne_zero s' hy0 hcq.symm
    have hP_deg : P.natDegree ≤ q :=
      (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ q)
        (((natDegree_C_mul_le _ X).trans natDegree_X_le).trans (by omega)))
    have hP_root : ∀ z ∈ S, P.eval (z ^ s') = 0 := fun z hz ↦ by
      have h1 : ((z + y) ^ s') ^ (q + 1) = (z ^ s' + y ^ s') ^ (q + 1) :=
        congrArg (· ^ (q + 1)) (hadd_S z hz)
      have h2 : (z ^ s') ^ (2 ^ m) * z ^ s' = z := by rw [← pow_succ, hpow_inv z]
      have h3 : (y ^ s') ^ (2 ^ m) * y ^ s' = y := by rw [← pow_succ, hpow_inv y]
      rw [hpow_inv (z + y), pow_succ, add_pow_char_pow, add_mul, mul_add, mul_add, h2, h3]
        at h1
      dsimp only [P, q]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination -h1
    let _ : Fintype E := Fintype.ofFinite E
    let _ : DecidableEq E := Classical.decEq E
    let _ : DecidablePred (· ∈ S) := Classical.decPred _
    have hinj : Function.Injective (fun z : E ↦ z ^ s') :=
      Function.LeftInverse.injective hpow_inv
    let T : Finset E := (Finset.univ.filter (· ∈ S)).image (fun z ↦ z ^ s')
    have hT_card : T.card = q ^ 2 := by
      rw [card_image_of_injective _ hinj]
      have hS_eq : S = Set.range (fun x : E ↦ x ^ (2 ^ m) - x) := by
        ext z
        simp only [S, q, Set.mem_range]
        exact exists_congr fun x ↦ by rw [charTwo_frobAdd_eq_frobSub]
      have hcardS : Nat.card S = 2 ^ (2 * m) := by
        rw [hS_eq, natCard_range_frobSub (p := 2) (k := m) hm,
          show Nat.gcd m (3 * m) = m from Nat.gcd_eq_left (dvd_mul_left m 3),
          show 3 * m - m = 2 * m by omega]
      have hfilter : (Finset.univ.filter (· ∈ S)).card = Nat.card S := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hfilter, hcardS,
        show q ^ 2 = 2 ^ (2 * m) by dsimp only [q]; rw [← pow_mul, mul_comm]]
    have hT_le : T.card ≤ P.natDegree := by
      have hsub : T.val ⊆ P.roots := by
        intro w hw
        change w ∈ T at hw
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
        exact (mem_roots hP_ne).mpr (hP_root z (mem_filter.mp hz).2)
      exact (Multiset.card_le_card ((Multiset.le_iff_subset T.nodup).mpr hsub)).trans
        (Polynomial.card_roots' P)
    have : q ^ 2 ≤ q := hT_card ▸ hT_le.trans hP_deg
    nlinarith only [hq2, this]
  · intro u hu
    rw [FiniteField.mem_additiveRadical]
    have huq : u ^ q = u := mem_baseField_iff.mp hu
    intro y
    simp only [eval_table3Row12Poly]
    have h1 : (u + y) ^ q + (u + y) = y ^ q + y := by
      rw [add_pow_char_pow, huq]
      have : u + u = 0 := CharTwo.add_self_eq_zero u
      linear_combination this
    have h2 : u ^ q + u = 0 := by rw [huq, CharTwo.add_self_eq_zero]
    rw [h1, h2, zero_pow hs'.ne']
    ring

/-- Additive radical of Table 3 Row 13 (`[XFZ]`, Prop 2) equals `baseField 2 m (3 * m)`. -/
theorem additiveRadical_table3Row13Poly {m : ℕ} (hm : 0 < m) (b : GaloisField 2 (3 * m)) :
    FiniteField.additiveRadical (table3Row13Poly m (2 ^ (2 * m) + 1) b) =
      (baseField 2 m (3 * m) : Set (GaloisField 2 (3 * m))) := by
  let E := GaloisField 2 (3 * m)
  set q := 2 ^ m
  have hq2 : 2 ≤ q := le_trans (by decide) (Nat.le_self_pow hm.ne' 2)
  have hq2_eq : q ^ 2 = 2 ^ (2 * m) := by dsimp only [q]; rw [← pow_mul, mul_comm]
  apply Set.Subset.antisymm
  · intro u hu
    change u ∈ baseField 2 m (3 * m)
    rw [mem_baseField_iff]
    set y : E := u ^ q + u
    by_contra hu_ne
    have hy0 : y ≠ 0 := by
      intro h0; apply hu_ne
      simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h0
    let S : Set E := Set.range (fun x : E ↦ x ^ q + x)
    let P : E[X] := C y * X ^ q + C (y + y ^ (q ^ 2)) * X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hcq : P.coeff q = y := by
        dsimp only [P]
        rw [coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl, coeff_C_mul_X,
          ite_eq_right (by omega : q ≠ 1), add_zero]
      rw [h0, coeff_zero] at hcq
      exact hy0 hcq.symm
    have hP_deg : P.natDegree ≤ q :=
      (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ q)
        (((natDegree_C_mul_le _ X).trans natDegree_X_le).trans (by omega)))
    have hP_root : ∀ z ∈ S, P.eval z = 0 := by
      rintro z ⟨x, rfl⟩
      have h := FiniteField.mem_additiveRadical.mp hu x
      simp only [eval_table3Row13Poly] at h
      have hux : (u + x) ^ q + (u + x) = y + (x ^ q + x) := by
        rw [add_pow_char_pow]; dsimp only [y]; ring
      rw [hux, ← hq2_eq] at h
      have hpow : (y + (x ^ q + x)) ^ (q ^ 2 + 1) =
          y ^ (q ^ 2 + 1) + (x ^ q + x) ^ (q ^ 2 + 1) := by
        linear_combination h
      rw [pow_succ, hq2_eq, add_pow_char_pow, ← hq2_eq] at hpow
      have hcross : y * (x ^ q + x) ^ (q ^ 2) + y ^ (q ^ 2) * (x ^ q + x) = 0 := by
        linear_combination hpow - (pow_succ y (q ^ 2)).symm -
          (pow_succ (x ^ q + x) (q ^ 2)).symm
      have hx_cube : x ^ (q ^ 3) = x := pow_q_cube_eq_self hm x
      have hz_q2 : (x ^ q + x) ^ (q ^ 2) = (x ^ q + x) ^ q + (x ^ q + x) := by
        have h1 : (x ^ q + x) ^ (q ^ 2) = x + x ^ (q ^ 2) := by
          rw [hq2_eq, add_pow_char_pow, ← hq2_eq, ← pow_mul, show q * q ^ 2 = q ^ 3 by ring,
            hx_cube]
        have h2 : (x ^ q + x) ^ q = x ^ (q ^ 2) + x ^ q := by
          dsimp only [q]; rw [add_pow_char_pow, ← pow_mul, ← sq]
        rw [h1, h2]
        have hself : x ^ q + x ^ q = 0 := CharTwo.add_self_eq_zero _
        linear_combination -hself
      rw [hz_q2] at hcross
      dsimp only [P]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination hcross
    let _ : Fintype E := Fintype.ofFinite E
    let _ : DecidablePred (· ∈ S) := Classical.decPred _
    let T : Finset E := Finset.univ.filter (· ∈ S)
    have hT_card : T.card = q ^ 2 := by
      have hS_eq : S = Set.range (fun x : E ↦ x ^ (2 ^ m) - x) := by
        ext z
        simp only [S, q, Set.mem_range]
        exact exists_congr fun x ↦ by rw [charTwo_frobAdd_eq_frobSub]
      have hcardS : Nat.card S = 2 ^ (2 * m) := by
        rw [hS_eq, natCard_range_frobSub (p := 2) (k := m) hm,
          show Nat.gcd m (3 * m) = m from Nat.gcd_eq_left (dvd_mul_left m 3),
          show 3 * m - m = 2 * m by omega]
      rw [show T.card = Nat.card S by rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
        hcardS, hq2_eq]
    have hT_le : T.card ≤ P.natDegree := by
      have hsub : T.val ⊆ P.roots := by
        intro z hz
        change z ∈ T at hz
        exact (mem_roots hP_ne).mpr (hP_root z (mem_filter.mp hz).2)
      exact (Multiset.card_le_card ((Multiset.le_iff_subset T.nodup).mpr hsub)).trans
        (Polynomial.card_roots' P)
    have : q ^ 2 ≤ q := hT_card ▸ hT_le.trans hP_deg
    nlinarith only [hq2, this]
  · intro u hu
    rw [FiniteField.mem_additiveRadical]
    have huq : u ^ q = u := mem_baseField_iff.mp hu
    intro y
    simp only [eval_table3Row13Poly]
    have h1 : (u + y) ^ q + (u + y) = y ^ q + y := by
      rw [add_pow_char_pow, huq]
      have : u + u = 0 := CharTwo.add_self_eq_zero u
      linear_combination this
    have h2 : u ^ q + u = 0 := by rw [huq, CharTwo.add_self_eq_zero]
    rw [h1, h2, zero_pow (Nat.succ_ne_zero _)]
    ring

/-- Unified additive-radical characterization for $b X + (X^{p^k} - X)^{s'}$ over
$\mathbb{F}_{p^{3m}}$ when $(p^k - 1) s' \equiv 0 \pmod{p^{3m} - 1}$ and
$2 \gcd(k, 3m) < 3m$: the additive radical equals `baseField p (Nat.gcd k (3 * m)) (3 * m)`. -/
theorem additiveRadical_linear_add_frobSub_pow {p m k s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs' : 0 < s') (hmod : (p ^ k - 1) * s' ≡ 0 [MOD p ^ (3 * m) - 1])
    (h2d : 2 * Nat.gcd k (3 * m) < 3 * m) (b : GaloisField p (3 * m)) :
    FiniteField.additiveRadical (C b * X + (X ^ (p ^ k) - X) ^ s') =
      (baseField p (Nat.gcd k (3 * m)) (3 * m) : Set (GaloisField p (3 * m))) := by
  let E := GaloisField p (3 * m)
  set d := Nat.gcd k (3 * m)
  let Fd := baseField p d (3 * m)
  have hp : p.Prime := Fact.out
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hd_dvd : d ∣ 3 * m := Nat.gcd_dvd_right k (3 * m)
  have hd_dvd_k : d ∣ k := Nat.gcd_dvd_left k (3 * m)
  have hc_pk : ∀ c : E, c ∈ Fd → c ^ (p ^ k) = c := fun c hc ↦
    pow_prime_pow_eq_self_of_dvd c hd_dvd_k (mem_baseField_iff.mp hc)
  have hmem_Fd_pow : ∀ w : E, w ^ s' ∈ Fd := fun w ↦ by
    rw [mem_baseField_iff]
    by_cases hw : w = 0
    · rw [hw, zero_pow hs'.ne', zero_pow (pow_pos hp.pos d).ne']
    · have hwk : (w ^ s') ^ (p ^ k) = w ^ s' := by
        have hdvd_M : (p ^ (3 * m) - 1) ∣ (p ^ k - 1) * s' :=
          Nat.modEq_zero_iff_dvd.mp hmod
        obtain ⟨t, ht⟩ := hdvd_M
        let _ : Fintype E := Fintype.ofFinite E
        have hw1 : w ^ (p ^ (3 * m) - 1) = 1 := by
          rw [← GaloisField.card p (3 * m) h3m_pos.ne', Nat.card_eq_fintype_card]
          exact FiniteField.pow_card_sub_one_eq_one w hw
        have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
        have hexp : s' * p ^ k = (p ^ k - 1) * s' + s' := by
          have : (p ^ k - 1 + 1) * s' = p ^ k * s' := by rw [Nat.sub_add_cancel hpk1]
          linarith
        rw [← pow_mul, hexp, pow_add, ht, pow_mul, hw1, one_pow, one_mul]
      exact pow_prime_pow_gcd_eq_self (w ^ s') k (3 * m) hwk
        (pow_card_eq_self_galoisField hm _)
  apply Set.Subset.antisymm
  · intro u hu
    change u ∈ Fd
    by_contra hu_not
    set y : E := u ^ (p ^ k) - u
    have hy0 : y ≠ 0 := by
      intro h0
      apply hu_not
      have huk : u ^ (p ^ k) = u := sub_eq_zero.mp h0
      rw [mem_baseField_iff]
      exact pow_prime_pow_gcd_eq_self u k (3 * m) huk (pow_card_eq_self_galoisField hm u)
    let S : Set E := Set.range (fun x : E ↦ x ^ (p ^ k) - x)
    have hy_mem : y ∈ S := ⟨u, rfl⟩
    have hS_smul : ∀ c : Fd, ∀ z ∈ S, algebraMap Fd E c * z ∈ S := by
      rintro c z ⟨x, rfl⟩
      refine ⟨algebraMap Fd E c * x, ?_⟩
      dsimp only
      rw [mul_pow, hc_pk (algebraMap Fd E c) c.2]; ring
    have hadd_S : ∀ z ∈ S, (z + y) ^ s' = z ^ s' + y ^ s' := by
      rintro z ⟨x, rfl⟩
      have h := FiniteField.mem_additiveRadical.mp hu x
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub] at h
      have hux : (u + x) ^ (p ^ k) - (u + x) = y + (x ^ (p ^ k) - x) := by
        rw [add_pow_char_pow]; dsimp only [y]; ring
      rw [hux, add_comm y] at h
      linear_combination h
    have hadd_cy : ∀ (c : Fd) (z : E), z ∈ S →
        (z + algebraMap Fd E c * y) ^ s' = z ^ s' + (algebraMap Fd E c * y) ^ s' := by
      intro c z hz
      by_cases hc : c = 0
      · rw [hc, map_zero, zero_mul, add_zero, zero_pow hs'.ne', add_zero]
      · have hz' : algebraMap Fd E c⁻¹ * z ∈ S := hS_smul c⁻¹ z hz
        have h1 := hadd_S _ hz'
        have hmul := congrArg ((algebraMap Fd E c) ^ s' * ·) h1
        rw [← mul_pow, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul,
          mul_add, ← mul_pow, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul,
          ← mul_pow] at hmul
        exact hmul
    have hpow_add_Fd : ∀ c₁ c₂ : Fd, (c₁ + c₂) ^ s' = c₁ ^ s' + c₂ ^ s' := fun c₁ c₂ ↦ by
      have h1 := hadd_cy c₂ (algebraMap Fd E c₁ * y) (hS_smul c₁ y hy_mem)
      rw [← add_mul, ← map_add, mul_pow, mul_pow, mul_pow, ← add_mul] at h1
      have h2 := mul_right_cancel₀ (pow_ne_zero s' hy0) h1
      rw [← map_pow, ← map_pow, ← map_pow, ← map_add] at h2
      exact (algebraMap Fd E).injective h2
    let fpow : Fd →+ Fd :=
      { toFun := fun c ↦ c ^ s'
        map_zero' := zero_pow hs'.ne'
        map_add' := hpow_add_Fd }
    have hfpow_inj : Function.Injective fpow := by
      intro c₁ c₂ heq
      have hsub : fpow (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    have hfpow_surj : Function.Surjective fpow := Finite.injective_iff_surjective.mp hfpow_inj
    let Line : Set E := Set.range (fun c : Fd ↦ algebraMap Fd E c * y)
    have hcard_Line : Nat.card Line = p ^ d := by
      have hinj_L : Function.Injective (fun c : Fd ↦ algebraMap Fd E c * y) := fun c₁ c₂ h ↦
        (algebraMap Fd E).injective (mul_right_cancel₀ hy0 h)
      rw [Nat.card_range_of_injective hinj_L, natCard_baseField h3m_pos hd_dvd]
    have hcard_S : Nat.card S = p ^ (3 * m - d) := natCard_range_frobSub hm
    have hlt_card : Nat.card Line < Nat.card S := by
      rw [hcard_Line, hcard_S]
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
    have hex_z : ∃ z ∈ S, z ∉ Line := by
      by_contra hall
      push Not at hall
      have hle : Nat.card S ≤ Nat.card Line :=
        Nat.card_mono (Set.toFinite Line) (fun z hz ↦ hall z hz)
      omega
    obtain ⟨z, hzS, hz_not⟩ := hex_z
    let target : Fd := -⟨z ^ s', hmem_Fd_pow z⟩ / ⟨y ^ s', hmem_Fd_pow y⟩
    obtain ⟨c, hc⟩ := hfpow_surj target
    have hc_eq : (algebraMap Fd E c) ^ s' = -(z ^ s') / (y ^ s') := by
      have h1 : algebraMap Fd E (c ^ s') = algebraMap Fd E target := congrArg _ hc
      rw [map_pow] at h1
      change (algebraMap Fd E c) ^ s' = (target : E) at h1
      dsimp only [target] at h1
      rw [IntermediateField.coe_div, IntermediateField.coe_neg] at h1
      exact h1
    have hzero : (z + algebraMap Fd E c * y) ^ s' = 0 := by
      rw [hadd_cy c z hzS, mul_pow, hc_eq, div_mul_cancel₀ _ (pow_ne_zero s' hy0),
        add_neg_cancel]
    have hzy0 : z + algebraMap Fd E c * y = 0 := eq_zero_of_pow_eq_zero hzero
    exact hz_not ⟨-c, by dsimp only; rw [map_neg]; linear_combination -hzy0⟩
  · intro u hu
    rw [FiniteField.mem_additiveRadical]
    have huk : u ^ (p ^ k) = u := hc_pk u hu
    intro y
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub]
    have h1 : (u + y) ^ (p ^ k) - (u + y) = y ^ (p ^ k) - y := by
      rw [add_pow_char_pow, huk]; ring
    rw [h1, huk, sub_self, zero_pow hs'.ne']; ring

/-- Additive radical of Table 3 Row 14 (`[XFZ]`, Prop 5) equals `baseField p m (3 * m)`. -/
theorem additiveRadical_table3Row14Poly {p m s' : ℕ} [Fact p.Prime] (hm : 0 < m) (hs' : 0 < s')
    (hmod : (p ^ m - 1) * s' ≡ 0 [MOD p ^ (3 * m) - 1]) (b : GaloisField p (3 * m)) :
    FiniteField.additiveRadical (table3Row14Poly p m s' b) =
      (baseField p m (3 * m) : Set (GaloisField p (3 * m))) := by
  rw [table3Row14Poly_def]
  have hgcd : Nat.gcd m (3 * m) = m := Nat.gcd_eq_left (dvd_mul_left m 3)
  have h := additiveRadical_linear_add_frobSub_pow (p := p) (m := m) (k := m) (s' := s')
    hm hs' hmod (by rw [hgcd]; omega) b
  rwa [hgcd] at h

/-- Cardinality dichotomy for the additive radical of $b X + (X^{p^k} - X)^{s'}$ over
$\mathbb{F}_{p^{3m}}$ for arbitrary $k$ with $(p^k - 1) s' \equiv 0 \pmod{p^{3m} - 1}$: its
cardinality is either $p^{\gcd(k, 3m)}$ or $p^{3m}$. -/
theorem natCard_additiveRadical_linear_add_frobSub_pow {p m k s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs' : 0 < s') (hmod : (p ^ k - 1) * s' ≡ 0 [MOD p ^ (3 * m) - 1])
    (b : GaloisField p (3 * m)) :
    Nat.card (FiniteField.additiveRadical (C b * X + (X ^ (p ^ k) - X) ^ s')) =
        p ^ Nat.gcd k (3 * m) ∨
      Nat.card (FiniteField.additiveRadical (C b * X + (X ^ (p ^ k) - X) ^ s')) =
        p ^ (3 * m) := by
  let E := GaloisField p (3 * m)
  set d := Nat.gcd k (3 * m)
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hd_dvd : d ∣ 3 * m := Nat.gcd_dvd_right k (3 * m)
  have hd_le : d ≤ 3 * m := Nat.le_of_dvd h3m_pos hd_dvd
  by_cases h3m_dvd : 3 * m ∣ k
  · right
    have hrad : FiniteField.additiveRadical (C b * X + (X ^ (p ^ k) - X) ^ s') = Set.univ := by
      ext u; simp only [Set.mem_univ, iff_true, FiniteField.mem_additiveRadical]
      have hzero : ∀ x : E, x ^ (p ^ k) - x = 0 := fun x ↦ by
        rw [sub_eq_zero]
        exact pow_prime_pow_eq_self_of_dvd x h3m_dvd (pow_card_eq_self_galoisField hm x)
      intro y
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub, hzero,
        zero_pow hs'.ne']
      ring
    rw [hrad, Nat.card_congr (Equiv.Set.univ E), GaloisField.card p (3 * m) h3m_pos.ne']
  · have h2d_le : 2 * d ≤ 3 * m := by
      obtain ⟨r, hr⟩ := hd_dvd
      have hr2 : 2 ≤ r := by
        by_contra hlt
        have : r = 0 ∨ r = 1 := by omega
        rcases this with rfl | rfl
        · omega
        · rw [mul_one] at hr; exact h3m_dvd (hr ▸ Nat.gcd_dvd_left k (3 * m))
      nlinarith only [hr, hr2]
    by_cases h2d_lt : 2 * d < 3 * m
    · left
      rw [additiveRadical_linear_add_frobSub_pow hm hs' hmod h2d_lt b,
        SetLike.coe_sort_coe, natCard_baseField h3m_pos hd_dvd]
    · have h2d_eq : 2 * d = 3 * m := by omega
      let Fd := baseField p d (3 * m)
      have hc_pk : ∀ c : E, c ∈ Fd → c ^ (p ^ k) = c := fun c hc ↦
        pow_prime_pow_eq_self_of_dvd c (Nat.gcd_dvd_left k (3 * m)) (mem_baseField_iff.mp hc)
      by_cases hpow_Fd : ∃ u v : Fd, (u + v) ^ s' ≠ u ^ s' + v ^ s'
      · left
        have hrad := additiveRadical_add_pow_eq_ker (F := Fd) (E := E)
          (L := C b * X) (L' := X ^ (p ^ k) - X)
          (fun x y ↦ by simp only [eval_mul, eval_C, eval_X]; ring)
          (fun x y ↦ by simp only [eval_sub, eval_pow, eval_X, add_pow_char_pow]; ring)
          (fun c x ↦ by
            simp only [eval_sub, eval_pow, eval_X, mul_pow]
            rw [hc_pk (algebraMap Fd E c) c.2]; ring)
          hs' hpow_Fd
        have hker : {x : E | ((X ^ (p ^ k) - X : E[X])).eval x = 0} = (Fd : Set E) := by
          ext x
          rw [Set.mem_ofPred_eq]
          simp only [eval_sub, eval_pow, eval_X, sub_eq_zero]
          constructor
          · intro hxk
            rw [SetLike.mem_coe, mem_baseField_iff]
            exact pow_prime_pow_gcd_eq_self x k (3 * m) hxk (pow_card_eq_self_galoisField hm x)
          · intro hx; exact hc_pk x hx
        rw [hrad, hker, SetLike.coe_sort_coe, natCard_baseField h3m_pos hd_dvd]
      · right
        push Not at hpow_Fd
        let S : Set E := Set.range (fun x : E ↦ x ^ (p ^ k) - x)
        have hcard_S : Nat.card S = p ^ d := by
          rw [natCard_range_frobSub (p := p) (k := k) hm, show 3 * m - d = d by omega]
        have hp : p.Prime := Fact.out
        have hd_pos : 0 < d := by omega
        have hS_gt1 : 1 < Nat.card S := by
          rw [hcard_S]; exact one_lt_pow₀ hp.one_lt hd_pos.ne'
        have _ : Finite S := Set.toFinite S
        have _ : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp hS_gt1
        obtain ⟨⟨y₀, hy₀⟩, hy₀_ne⟩ := exists_ne
          (⟨0, ⟨0, by dsimp only; rw [zero_pow (pow_pos hp.pos k).ne', sub_self]⟩⟩ : S)
        have hy₀_ne0 : y₀ ≠ 0 := fun h ↦ hy₀_ne (Subtype.ext h)
        let Line : Set E := Set.range (fun c : Fd ↦ algebraMap Fd E c * y₀)
        have hLine_sub : Line ⊆ S := by
          rintro _ ⟨c, rfl⟩
          obtain ⟨x₀, rfl⟩ := hy₀
          refine ⟨algebraMap Fd E c * x₀, ?_⟩
          dsimp only
          rw [mul_pow, hc_pk (algebraMap Fd E c) c.2]; ring
        have hcard_Line : Nat.card Line = p ^ d := by
          have hinj : Function.Injective (fun c : Fd ↦ algebraMap Fd E c * y₀) :=
            fun c₁ c₂ h ↦ (algebraMap Fd E).injective (mul_right_cancel₀ hy₀_ne0 h)
          rw [Nat.card_range_of_injective hinj, natCard_baseField h3m_pos hd_dvd]
        have hLine_eq : Line = S := by
          let _ : Fintype E := Fintype.ofFinite E
          let _ : DecidablePred (· ∈ Line) := Classical.decPred _
          let _ : DecidablePred (· ∈ S) := Classical.decPred _
          have hsub_fin : Finset.univ.filter (· ∈ Line) ⊆ Finset.univ.filter (· ∈ S) :=
            fun z hz ↦ mem_filter.mpr ⟨mem_univ z, hLine_sub (mem_filter.mp hz).2⟩
          have hcard_eq : (Finset.univ.filter (· ∈ Line)).card =
              (Finset.univ.filter (· ∈ S)).card := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
              ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hcard_Line, hcard_S]
          have hfin_eq := Finset.eq_of_subset_of_card_le hsub_fin hcard_eq.ge
          ext z
          simpa only [mem_filter, mem_univ, true_and] using Finset.ext_iff.mp hfin_eq z
        have hrad : FiniteField.additiveRadical (C b * X + (X ^ (p ^ k) - X) ^ s') =
            Set.univ := by
          ext u; simp only [Set.mem_univ, iff_true, FiniteField.mem_additiveRadical]
          intro y
          obtain ⟨c₁, hc₁⟩ : u ^ (p ^ k) - u ∈ Line := hLine_eq.symm ▸ ⟨u, rfl⟩
          obtain ⟨c₂, hc₂⟩ : y ^ (p ^ k) - y ∈ Line := hLine_eq.symm ▸ ⟨y, rfl⟩
          dsimp only at hc₁ hc₂
          simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_sub]
          have hux : (u + y) ^ (p ^ k) - (u + y) = algebraMap Fd E (c₁ + c₂) * y₀ := by
            rw [add_pow_char_pow, map_add, add_mul, hc₁, hc₂]; ring
          rw [hux, ← hc₁, ← hc₂, mul_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow,
            hpow_Fd c₁ c₂, map_add]
          ring
        rw [hrad, Nat.card_congr (Equiv.Set.univ E), GaloisField.card p (3 * m) h3m_pos.ne']

private lemma q_sq_le_natCard_additiveRadical_cubicTrace {p m s : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) {L_t : (GaloisField p (3 * m))[X]}
    (hLt : L_t.IsQLinearized (p ^ m)) :
    (p ^ m) ^ 2 ≤ Nat.card (FiniteField.additiveRadical
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)) := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  have hringChar : ringChar E = p := by
    rw [← Algebra.ringChar_eq (ZMod p) E, ZMod.ringChar_zmod_n]
  have hLt_add : ∀ x y : E, L_t.eval (x + y) = L_t.eval x + L_t.eval y :=
    FiniteField.eval_add_of_isQLinearized_ringChar
      (hringChar.symm ▸ isQLinearized_of_isQLinearized_pow hLt)
  have hTr_add : ∀ x y : E, Tr.eval (x + y) = Tr.eval x + Tr.eval y :=
    FiniteField.eval_add_of_isQLinearized_ringChar
      (hringChar.symm ▸ isQLinearized_prime_relTracePoly E p m (3 * m))
  let Φ : E →+ E :=
    { toFun := fun x ↦ Tr.eval x
      map_zero' := (isQLinearized_relTracePoly E p m (3 * m)).eval_zero
        (one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne')
      map_add' := hTr_add }
  have hsub := FiniteField.ker_subset_additiveRadical_of_add (f := L_t + Tr ^ s)
    hLt_add Φ (AddMonoidHom.id E) hs (fun x ↦ by simp only [eval_add, eval_pow]; rfl)
  have heqv : {x : E | Φ x = 0} ≃ LinearMap.ker (Algebra.trace F E) :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [Set.mem_ofPred_eq, LinearMap.mem_ker]
      change Tr.eval x = 0 ↔ Algebra.trace F E x = 0
      rw [eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) x,
        ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]
  have hker_card : Nat.card {x : E | Φ x = 0} = (p ^ m) ^ 2 := by
    rw [Nat.card_congr heqv, FiniteField.natCard_ker_trace, finrank_baseField_three_mul hm,
      natCard_baseField_three_mul hm]
  dsimp only [Tr] at hsub
  exact hker_card ▸ Nat.card_mono (Set.toFinite _) hsub

/-- **Proposition 4.10 (`\label{P7}`, Table 3 Row 12 — linear inequivalence)**: unconditional for
every $s > 0$ (even when $x \mapsto x^s$ is additive on $\mathbb{F}_{2^m}$). -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row12 {m s s' : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hmod : s' * (2 ^ m + 1) ≡ 1 [MOD 2 ^ (3 * m) - 1])
    {L_t : (GaloisField 2 (3 * m))[X]} (hLt : L_t.IsQLinearized (2 ^ m))
    (b : GaloisField 2 (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m)) ^ s)
      (table3Row12Poly m s' b) := by
  intro hlin
  have hcard := FiniteField.natCard_additiveRadical_eq_of_isLinearlyEquivalent hlin
  rw [additiveRadical_table3Row12Poly hm hs' hmod b, SetLike.coe_sort_coe,
    natCard_baseField_three_mul hm] at hcard
  have hge := q_sq_le_natCard_additiveRadical_cubicTrace hm hs hLt
  have hq2 : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.le_self_pow hm.ne' 2)
  nlinarith only [hcard, hge, hq2]

/-- **Proposition 4.10 (`\label{P7}`, Table 3 Row 13 — linear inequivalence)**: unconditional for
every $s > 0$. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row13 {m s : ℕ}
    (hm : 0 < m) (hs : 0 < s)
    {L_t : (GaloisField 2 (3 * m))[X]} (hLt : L_t.IsQLinearized (2 ^ m))
    (b : GaloisField 2 (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m)) ^ s)
      (table3Row13Poly m (2 ^ (2 * m) + 1) b) := by
  intro hlin
  have hcard := FiniteField.natCard_additiveRadical_eq_of_isLinearlyEquivalent hlin
  rw [additiveRadical_table3Row13Poly hm b, SetLike.coe_sort_coe,
    natCard_baseField_three_mul hm] at hcard
  have hge := q_sq_le_natCard_additiveRadical_cubicTrace hm hs hLt
  have hq2 : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.le_self_pow hm.ne' 2)
  nlinarith only [hcard, hge, hq2]

/-- **Proposition 4.10 (`\label{P7}`, Table 3 Row 14 — linear inequivalence)**: unconditional for
every $s > 0$. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row14 {p m s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hmod : (p ^ m - 1) * s' ≡ 0 [MOD p ^ (3 * m) - 1])
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (b : GaloisField p (3 * m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row14Poly p m s' b) := by
  intro hlin
  have hcard := FiniteField.natCard_additiveRadical_eq_of_isLinearlyEquivalent hlin
  rw [additiveRadical_table3Row14Poly hm hs' hmod b, SetLike.coe_sort_coe,
    natCard_baseField_three_mul hm] at hcard
  have hge := q_sq_le_natCard_additiveRadical_cubicTrace hm hs hLt
  have hq2 : 2 ≤ p ^ m := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow hm.ne' p)
  nlinarith only [hcard, hge, hq2]

private lemma isQLinearized_X_pow_sub_X (E : Type*) [CommRing E] (q r : ℕ) :
    (X ^ (q ^ r) - X : E[X]).IsQLinearized q := by
  rw [sub_eq_add_neg]
  exact Polynomial.IsQLinearized.add
    (by simpa only [map_one, one_mul] using Polynomial.IsQLinearized.C_mul_X_pow q r (1 : E))
    (by simpa only [map_neg, map_one, neg_mul, one_mul] using
      Polynomial.IsQLinearized.C_mul_X q (-1 : E))

/-- **Proposition 4.10 (`\label{P7}`, Table 3 Row 12 — QM-inequivalence)**: unconditional for
every $s > 0$ (even when $x \mapsto x^s$ is additive on $\mathbb{F}_{2^m}$) under Table 3's
congruence condition $s' (2^m + 1) \equiv 1 \pmod{2^{3m} - 1}$ and $b_{\mathrm{row}} \neq 0$. -/
theorem not_isQMEquivalent_cubicTrace_table3Row12 {m s s' : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hmod : s' * (2 ^ m + 1) ≡ 1 [MOD 2 ^ (3 * m) - 1])
    {a b b_row : GaloisField 2 (3 * m)}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hf : (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation)
    (hb_row : b_row ≠ 0) :
    ¬ FiniteField.IsQMEquivalent
      (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
      (table3Row12Poly m s' b_row) := by
  have hab := ne_of_isPermutation_cubicLocalMethod hm hs ha hb hf
  rw [localMethodPoly_cubic_eq, ← relTracePoly_three_mul_eq_localTracePoly_one _ 2 hm] at hf ⊢
  by_cases hdvd : (2 ^ m - 1) ∣ (s - 1)
  · exact fun hqm ↦ false_of_isQMEquivalent_of_additive_of_additiveRadical_eq_baseField hm hs hdvd
      (cubicLinPart_isQLinearized _ a b) hf hqm (additiveRadical_table3Row12Poly hm hs' hmod b_row)
  · rw [table3Row12Poly_def]
    have hg₂ : (X ^ (2 ^ m) + X : (GaloisField 2 (3 * m))[X]).IsQLinearized (2 ^ m) :=
      Polynomial.IsQLinearized.add
        (by simpa only [pow_one] using
          Polynomial.IsQLinearized.X_pow (R := GaloisField 2 (3 * m)) (2 ^ m) 1)
        (Polynomial.IsQLinearized.X (2 ^ m))
    exact not_isQMEquivalent_cubicTrace_of_linear_add_pow hm hs hs' hdvd
      (cubicLinPart_isQLinearized _ a b)
      (cubicLinPart_natDegree_le Nat.one_le_two_pow a b)
      (two_le_support_card_cubicLinPart hm ha hb hab)
      (injective_on_ker_trace_of_isPermutation hm hs (cubicLinPart_isQLinearized _ a b) hf)
      hb_row hg₂

/-- **Proposition 4.10 (`\label{P7}`, Table 3 Row 13 — QM-inequivalence)**: unconditional for
every $s > 0$ when $b_{\mathrm{row}} \neq 0$, any cubic local-method permutation polynomial over
$\mathbb{F}_{2^{3m}}$ is not QM-equivalent to `table3Row13Poly m (2 ^ (2 * m) + 1) b_row`. -/
theorem not_isQMEquivalent_cubicTrace_table3Row13 {m s : ℕ}
    (hm : 0 < m) (hs : 0 < s)
    {a b b_row : GaloisField 2 (3 * m)}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hf : (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation)
    (hb_row : b_row ≠ 0) :
    ¬ FiniteField.IsQMEquivalent
      (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
      (table3Row13Poly m (2 ^ (2 * m) + 1) b_row) := by
  have hab := ne_of_isPermutation_cubicLocalMethod hm hs ha hb hf
  rw [localMethodPoly_cubic_eq, ← relTracePoly_three_mul_eq_localTracePoly_one _ 2 hm] at hf ⊢
  by_cases hdvd : (2 ^ m - 1) ∣ (s - 1)
  · exact fun hqm ↦ false_of_isQMEquivalent_of_additive_of_additiveRadical_eq_baseField hm hs hdvd
      (cubicLinPart_isQLinearized _ a b) hf hqm (additiveRadical_table3Row13Poly hm b_row)
  · rw [table3Row13Poly_def]
    have hg₂ : (X ^ (2 ^ m) + X : (GaloisField 2 (3 * m))[X]).IsQLinearized (2 ^ m) :=
      Polynomial.IsQLinearized.add
        (by simpa only [pow_one] using
          Polynomial.IsQLinearized.X_pow (R := GaloisField 2 (3 * m)) (2 ^ m) 1)
        (Polynomial.IsQLinearized.X (2 ^ m))
    exact not_isQMEquivalent_cubicTrace_of_linear_add_pow hm hs (Nat.succ_pos _) hdvd
      (cubicLinPart_isQLinearized _ a b)
      (cubicLinPart_natDegree_le Nat.one_le_two_pow a b)
      (two_le_support_card_cubicLinPart hm ha hb hab)
      (injective_on_ker_trace_of_isPermutation hm hs (cubicLinPart_isQLinearized _ a b) hf)
      hb_row hg₂

/-- **Proposition 4.10 (`\label{P7}`, Table 3 Row 14 — QM-inequivalence)**: unconditional for
every $s > 0$ under Table 3's congruence condition $(p^m - 1) s' \equiv 0 \pmod{p^{3m} - 1}$ and
$b_{\mathrm{row}} \neq 0$. -/
theorem not_isQMEquivalent_cubicTrace_table3Row14 {p m s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hmod : (p ^ m - 1) * s' ≡ 0 [MOD p ^ (3 * m) - 1])
    {a b b_row : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation)
    (hb_row : b_row ≠ 0) :
    ¬ FiniteField.IsQMEquivalent
      (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
      (table3Row14Poly p m s' b_row) := by
  have hab := ne_of_isPermutation_cubicLocalMethod hm hs ha hb hf
  rw [localMethodPoly_cubic_eq, ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm] at hf ⊢
  by_cases hdvd : (p ^ m - 1) ∣ (s - 1)
  · exact fun hqm ↦ false_of_isQMEquivalent_of_additive_of_additiveRadical_eq_baseField hm hs hdvd
      (cubicLinPart_isQLinearized _ a b) hf hqm (additiveRadical_table3Row14Poly hm hs' hmod b_row)
  · rw [table3Row14Poly_def]
    exact not_isQMEquivalent_cubicTrace_of_linear_add_pow hm hs hs' hdvd
      (cubicLinPart_isQLinearized _ a b)
      (cubicLinPart_natDegree_le (Nat.one_le_pow m p (Fact.out : p.Prime).pos) a b)
      (two_le_support_card_cubicLinPart hm ha hb hab)
      (injective_on_ker_trace_of_isPermutation hm hs (cubicLinPart_isQLinearized _ a b) hf)
      hb_row
      (by simpa only [pow_one] using isQLinearized_X_pow_sub_X (GaloisField p (3 * m)) (p ^ m) 1)

end Prop410Rows12To14

/-! ### 4. Proposition 4.11 (Table 3 Rows 16–18: Collapse, Counterexample, and Sharp Repair) -/

section Prop411Rows16To18

/-- When $3 \mid k$ (forced by $\gcd(3, k) > 1$), the Frobenius power $(p^m)^k$ acts as the
identity on `GaloisField p (3 * m)`. -/
theorem pow_pow_eq_self_of_three_dvd {p m k : ℕ} [Fact p.Prime] (hm : 0 < m) (hk : 3 ∣ k)
    (x : GaloisField p (3 * m)) :
    x ^ ((p ^ m) ^ k) = x := by
  obtain ⟨r, rfl⟩ := hk
  induction r with
  | zero => simp only [mul_zero, pow_zero, pow_one]
  | succ r ihr =>
    rw [Nat.mul_succ, pow_add, pow_mul, ihr, pow_q_cube_eq_self hm]

/-- **Row 16 collapse**: if $L'$ vanishes identically on $E$ and $0 < s'$, then
`table3Row16Poly L L' s'` has the same evaluation function as $L$. -/
theorem eval_table3Row16Poly_eq_of_eval_zero {E : Type*} [CommSemiring E] {L L' : E[X]}
    {s' : ℕ} (hs' : 0 < s') (hL' : ∀ x : E, L'.eval x = 0) (x : E) :
    (table3Row16Poly L L' s').eval x = L.eval x := by
  rw [eval_table3Row16Poly, hL' x, zero_pow hs'.ne', add_zero]

/-- **Additive-$s$ counterexample to literal Proposition 4.11 (`\label{P8}`, linear case)**: over
$\mathbb{F}_{3^3}$ with $s = s' = 3 > 1$ ($s$ additive on $\mathbb{F}_3$), there exists
$a \in \mu_{13} \setminus \{1\}$ such that `permPolyF5 3 1 3 a` is a permutation polynomial and is
linearly equivalent to both the collapsed Row 16 polynomial `table3Row16Poly X 0 3` and the
collapsed Row 17 polynomial `table3Row17Poly (GaloisField 3 (3 * 1)) 3 3 3`. -/
theorem exists_counterexample_prop411_row16_additive :
    ∃ a ∈ unitCircle (GaloisField 3 (3 * 1)) ((3 ^ 1) ^ 2 + 3 ^ 1 + 1),
      a ≠ 1 ∧ (permPolyF5 3 1 3 a).IsPermutation ∧
      FiniteField.IsLinearlyEquivalent (permPolyF5 3 1 3 a)
        (table3Row16Poly (X : (GaloisField 3 (3 * 1))[X]) 0 3) ∧
      FiniteField.IsLinearlyEquivalent (permPolyF5 3 1 3 a)
        (table3Row17Poly (GaloisField 3 (3 * 1)) 3 3 3) := by
  let E := GaloisField 3 (3 * 1)
  have hrc : ringChar E = 3 := by
    rw [← Algebra.ringChar_eq (ZMod 3) E, ZMod.ringChar_zmod_n]
  obtain ⟨a, ha, ha1⟩ := exists_mem_cubicUnitCircle_ne_one 3 zero_lt_one
  have hf_perm : (permPolyF5 3 1 3 a).IsPermutation :=
    (isPermutation_permPolyF5_iff zero_lt_one (by decide) ha).mpr ⟨ha1, by decide⟩
  have hf_lin : (permPolyF5 3 1 3 a).IsQLinearized (ringChar E) := by
    rw [hrc, permPolyF5_def]
    refine (isQLinearized_prime_linPartF5 3 1 a).add ?_
    rw [relTracePoly_three_mul E 3 zero_lt_one, add_pow_char, add_pow_char, ← pow_mul, ← pow_mul]
    have h1 : (X ^ 3 : E[X]).IsQLinearized 3 := by
      simpa only [pow_one, map_one, one_mul] using Polynomial.IsQLinearized.C_mul_X_pow 3 1 (1 : E)
    have h2 : (X ^ (3 ^ 1 * 3) : E[X]).IsQLinearized 3 := by
      rw [show (3 ^ 1 * 3 : ℕ) = 3 ^ 2 by decide]
      simpa only [map_one, one_mul] using Polynomial.IsQLinearized.C_mul_X_pow 3 2 (1 : E)
    have h3 : (X ^ ((3 ^ 1) ^ 2 * 3) : E[X]).IsQLinearized 3 := by
      rw [show ((3 ^ 1) ^ 2 * 3 : ℕ) = 3 ^ 3 by decide]
      simpa only [map_one, one_mul] using Polynomial.IsQLinearized.C_mul_X_pow 3 3 (1 : E)
    exact (h1.add h2).add h3
  have hX_lin : (X : E[X]).IsQLinearized (ringChar E) := by
    simpa only [map_one, one_mul] using Polynomial.IsQLinearized.C_mul_X (ringChar E) (1 : E)
  have hX_perm : (X : E[X]).IsPermutation := Polynomial.isPermutation_X
  have hlin_X : FiniteField.IsLinearlyEquivalent (permPolyF5 3 1 3 a) (X : E[X]) :=
    FiniteField.isLinearlyEquivalent_of_isQLinearized_ringChar hf_lin hf_perm hX_lin hX_perm
  have hrow16_eq : table3Row16Poly (X : E[X]) 0 3 = X := by
    rw [table3Row16Poly_def, zero_pow (by decide : 3 ≠ 0), add_zero]
  have hlin16 : FiniteField.IsLinearlyEquivalent (permPolyF5 3 1 3 a)
      (table3Row16Poly (X : E[X]) 0 3) := by
    rw [hrow16_eq]; exact hlin_X
  have hlin17 : FiniteField.IsLinearlyEquivalent (permPolyF5 3 1 3 a)
      (table3Row17Poly E 3 3 3) := by
    refine hlin_X.trans ?_
    refine FiniteField.isLinearlyEquivalent_iff.mpr ⟨X, X, hX_lin, hX_lin, hX_perm, hX_perm, ?_⟩
    intro x
    dsimp only [E]
    simp only [eval_X]
    rw [eval_table3Row17Poly]
    have hx27 : x ^ 3 ^ 3 = x := pow_card_eq_self_galoisField (p := 3) (m := 1) zero_lt_one x
    rw [hx27, sub_self, zero_pow (by decide : 3 ≠ 0), add_zero]
  exact ⟨a, ha, ha1, hf_perm, hlin16, hlin17⟩

/-- **Additive-$s$ QM-counterexample to literal Proposition 4.11 (`\label{P8}`, Row 18)**: over
$\mathbb{F}_{2^6}$ ($m = 2$, $q = 4$, $k = 3$, $s = 4 > 1$, $s' = 36 > 1$), we have $m \nmid k$
and $(q - 1) \mid (s - 1)$, while $(2^3 - 1) \cdot 36 \equiv 0 \pmod{2^6 - 1}$. Choosing
$a \in \mu_3 \setminus \{1\} \subseteq \mu_{21}$ gives a permutation polynomial `permPolyF5 2 2 4 a`
evaluating to $x^{16}$ that is QM-equivalent (with $d = 2$, $\alpha = \beta = 1$) to the Table 3
Row 18 permutation polynomial `table3Row18Poly E 3 36` evaluating to $x^8$. -/
theorem exists_counterexample_prop411_qm_additive :
    let E := GaloisField 2 (3 * 2)
    (2 ^ 3 - 1) * 36 ≡ 0 [MOD 2 ^ (3 * 2) - 1] ∧
    ∃ a ∈ unitCircle E ((2 ^ 2) ^ 2 + 2 ^ 2 + 1),
      a ≠ 1 ∧
      (permPolyF5 2 2 4 a).IsPermutation ∧
      (table3Row18Poly E 3 36).IsPermutation ∧
      FiniteField.IsQMEquivalent (permPolyF5 2 2 4 a) (table3Row18Poly E 3 36) := by
  let E := GaloisField 2 (3 * 2)
  have hcardE : Nat.card E = 64 := (GaloisField.card 2 (3 * 2) (by decide)).trans (by decide)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = 63 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcardE]
  let u : Eˣ := g ^ 21
  let a : E := (u : E)
  have hu3 : u ^ 3 = 1 := by
    dsimp only [u]; rw [← pow_mul, show 21 * 3 = 63 by decide, ← hord, pow_orderOf_eq_one]
  have ha3 : a ^ 3 = 1 := by
    simpa only [a, ← Units.val_pow_eq_pow_val, hu3] using (Units.val_one : ((1 : Eˣ) : E) = 1)
  have ha_ne1 : a ≠ 1 := fun h ↦ by
    have hdvd : orderOf g ∣ 21 := orderOf_dvd_of_pow_eq_one (Units.ext h : u = 1)
    rw [hord] at hdvd; exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
  have ha_mem : a ∈ unitCircle E ((2 ^ 2) ^ 2 + 2 ^ 2 + 1) := by
    rw [mem_unitCircle, show (2 ^ 2) ^ 2 + 2 ^ 2 + 1 = 3 * 7 by decide, pow_mul, ha3, one_pow]
  have ha_sum : a + a ^ 2 = 1 := by
    have hfac : (a - 1) * (a ^ 2 + a + 1) = 0 := by linear_combination ha3
    have hquad := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ha_ne1)
    have h11 : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
    linear_combination hquad - h11
  have ha17 : a ^ 17 = a ^ 2 := by
    rw [show (17 : ℕ) = 3 * 5 + 2 by decide, pow_add, pow_mul, ha3, one_pow, one_mul]
  have ha34 : a ^ 34 = a := by
    rw [show (34 : ℕ) = 3 * 11 + 1 by decide, pow_add, pow_mul, ha3, one_pow, one_mul, pow_one]
  have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have hf_perm : (permPolyF5 2 2 4 a).IsPermutation :=
    (isPermutation_permPolyF5_iff (p := 2) (m := 2) (s := 4) (by decide) (by decide) ha_mem).mpr
      ⟨ha_ne1, by decide⟩
  have hqm : FiniteField.IsQMEquivalent (permPolyF5 2 2 4 a) (table3Row18Poly E 3 36) := by
    refine ⟨2, by decide, ?_, ?_, 1, one_ne_zero, 1, one_ne_zero, fun x ↦ ?_⟩
    · rw [hcardE]; decide
    · rw [hcardE]; decide
    · have hx64 : x ^ 64 = x :=
        pow_card_eq_self_galoisField (p := 2) (m := 2) (by decide) x
      have hlin : (linPartF5 2 2 a).eval x = x ^ 4 + x := by
        rw [eval_linPartF5, show 2 * (1 + (2 ^ 2) ^ 2) = 34 by decide,
          show 1 + (2 ^ 2) ^ 2 = 17 by decide, show (2 ^ 2 : ℕ) = 4 by decide,
          ha17, ha34, h2, zero_mul, zero_add, ha_sum, add_comm (a ^ 2) a, ha_sum,
          one_mul, one_mul]
      have hTr : ((relTracePoly E 2 2 (3 * 2)).eval x) ^ 4 = x ^ 4 + x ^ 16 + x := by
        change ((relTracePoly E 2 2 (3 * 2)).eval x) ^ (2 ^ 2) = x ^ 4 + x ^ 16 + x
        rw [relTracePoly_three_mul E 2 (by decide)]
        simp only [eval_add, eval_X, eval_pow]
        rw [add_pow_char_pow, add_pow_char_pow, ← pow_mul, ← pow_mul,
          show (2 ^ 2) ^ 2 * 2 ^ 2 = 64 by decide, hx64,
          show 2 ^ 2 * 2 ^ 2 = 16 by decide, show (2 ^ 2 : ℕ) = 4 by decide]
      have hf_eval : (permPolyF5 2 2 4 a).eval x = x ^ 16 := by
        rw [eval_permPolyF5, hlin, hTr]
        linear_combination (CharTwo.add_self_eq_zero (x ^ 4)) + (CharTwo.add_self_eq_zero x)
      have hg_eval : (table3Row18Poly E 3 36).eval (1 * x ^ 2) = x ^ 16 := by
        rw [one_mul, eval_table3Row18Poly, show (2 ^ 3 : ℕ) = 8 by decide]
        set y := x ^ 2
        set w := y ^ 8 + y
        have hy64 : y ^ 64 = y :=
          pow_card_eq_self_galoisField (p := 2) (m := 2) (by decide) y
        have hw8 : w ^ 8 = w := by
          dsimp only [w]
          rw [show (8 : ℕ) = 2 ^ 3 by decide, add_pow_char_pow, ← pow_mul,
            show 2 ^ 3 * 2 ^ 3 = 64 by decide, hy64, add_comm]
        have hw36 : w ^ 36 = w := by
          rw [show (36 : ℕ) = 8 * 4 + 4 by decide, pow_add, pow_mul, hw8, ← pow_add,
            show 4 + 4 = 8 by decide, hw8]
        have hy8 : y ^ 8 = x ^ 16 := by dsimp only [y]; rw [← pow_mul]
        rw [hw36]; dsimp only [w]; rw [hy8]
        linear_combination CharTwo.add_self_eq_zero y
      rw [hf_eval, hg_eval, one_mul]
  exact ⟨by decide, a, ha_mem, ha_ne1, hf_perm, hqm.isPermutation_iff.mp hf_perm, hqm⟩

/-- **Sharp Repaired Proposition 4.11 (Table 3 Row 16 — linear inequivalence)**: when
$x \mapsto x^s$ is non-additive on $\mathbb{F}_q$, $L_t$ is $(p^m)$-linearized, $L$ is
$p$-linearized, and $L'$ vanishes identically on $\mathbb{F}_{p^{3m}}$,
$L_t + \mathrm{Tr}_m^{3m}(X)^s$ is not linearly equivalent to `table3Row16Poly L L' s'`. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row16 {p m s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    {L_t L L' : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (hL : L.IsQLinearized p) (hL' : ∀ x : GaloisField p (3 * m), L'.eval x = 0) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row16Poly L L' s') := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  have hp : p.Prime := Fact.out
  have hrc : ringChar E = p := by rw [← Algebra.ringChar_eq (ZMod p) E, ZMod.ringChar_zmod_n]
  intro hlin
  have hcard := FiniteField.natCard_additiveRadical_eq_of_isLinearlyEquivalent hlin
  have hrad_R : FiniteField.additiveRadical (table3Row16Poly L L' s') = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, FiniteField.mem_additiveRadical,
      eval_table3Row16Poly_eq_of_eval_zero hs' hL']
    intro y
    exact FiniteField.eval_add_of_isQLinearized_ringChar (hrc.symm ▸ hL) x y
  have hLt_add : ∀ x y : E, L_t.eval (x + y) = L_t.eval x + L_t.eval y :=
    FiniteField.eval_add_of_isQLinearized_ringChar
      (hrc.symm ▸ isQLinearized_of_isQLinearized_pow hLt)
  have hcardF : Nat.card F = p ^ m := natCard_baseField_three_mul hm
  have hrad_L : FiniteField.additiveRadical (L_t + Tr ^ s) = {x : E | Tr.eval x = 0} :=
    additiveRadical_add_pow_eq_ker_of_isQLinearized hLt_add
      (hcardF.symm ▸ isQLinearized_relTracePoly E p m (3 * m)) hs hpow
  have heqv : {x : E | Tr.eval x = 0} ≃ LinearMap.ker (Algebra.trace F E) :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [Set.mem_ofPred_eq, LinearMap.mem_ker,
        eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) x,
        ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]
  rw [hrad_L, hrad_R, Nat.card_congr heqv, FiniteField.natCard_ker_trace,
    finrank_baseField_three_mul hm, hcardF, Nat.card_congr (Equiv.Set.univ E),
    GaloisField.card p (3 * m) (by positivity)] at hcard
  have hlt : p ^ (2 * m) < p ^ (3 * m) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
  rw [← pow_mul, show m * (3 - 1) = 2 * m by omega] at hcard
  omega

/-- **Sharp Repaired Proposition 4.11 (Table 3 Row 16 — QM-inequivalence)**: when
$x \mapsto x^s$ is non-additive on $\mathbb{F}_q$, $L_t \neq 0$ is $(p^m)$-linearized of degree
$\le (p^m)^2$, $L$ is $p$-linearized, and $L'$ vanishes identically on $\mathbb{F}_{p^{3m}}$,
$L_t + \mathrm{Tr}_m^{3m}(X)^s$ is not QM-equivalent to `table3Row16Poly L L' s'`. -/
theorem not_isQMEquivalent_cubicTrace_table3Row16 {p m s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    {L_t L L' : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2) (hLt_ne : L_t ≠ 0)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s)
    (hL : L.IsQLinearized p) (hL' : ∀ x : GaloisField p (3 * m), L'.eval x = 0) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row16Poly L L' s') := by
  rintro ⟨d, hd1, hd2, hcop, α, hα, β, hβ, heval⟩
  apply not_isQMEquivalent_cubicTrace_of_isQLinearized_prime hm hs hLt hLt_deg hLt_ne hpow hL
  refine ⟨d, hd1, hd2, hcop, α, hα, β, hβ, fun x ↦ ?_⟩
  rw [heval x, eval_table3Row16Poly_eq_of_eval_zero hs' hL']

/-- **Proposition 4.11 (Table 3 Row 17, arbitrary $k$ — linear inequivalence)**: when
$x \mapsto x^s$ is non-additive on $\mathbb{F}_q$ and $(p^k - 1) s' \equiv 0 \pmod{p^{3m} - 1}$,
$L_t + \mathrm{Tr}_m^{3m}(X)^s$ is not linearly equivalent to
`table3Row17Poly (GaloisField p (3 * m)) p k s'`. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row17 {p m k s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hmod : (p ^ k - 1) * s' ≡ 0 [MOD p ^ (3 * m) - 1])
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row17Poly (GaloisField p (3 * m)) p k s') := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  have hp : p.Prime := Fact.out
  have hrc : ringChar E = p := by rw [← Algebra.ringChar_eq (ZMod p) E, ZMod.ringChar_zmod_n]
  intro hlin
  have hcard := FiniteField.natCard_additiveRadical_eq_of_isLinearlyEquivalent hlin
  have hLt_add : ∀ x y : E, L_t.eval (x + y) = L_t.eval x + L_t.eval y :=
    FiniteField.eval_add_of_isQLinearized_ringChar
      (hrc.symm ▸ isQLinearized_of_isQLinearized_pow hLt)
  have hcardF : Nat.card F = p ^ m := natCard_baseField_three_mul hm
  have hrad_L : FiniteField.additiveRadical (L_t + Tr ^ s) = {x : E | Tr.eval x = 0} :=
    additiveRadical_add_pow_eq_ker_of_isQLinearized hLt_add
      (hcardF.symm ▸ isQLinearized_relTracePoly E p m (3 * m)) hs hpow
  have heqv : {x : E | Tr.eval x = 0} ≃ LinearMap.ker (Algebra.trace F E) :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [Set.mem_ofPred_eq, LinearMap.mem_ker,
        eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) x,
        ← map_zero (algebraMap F E), (algebraMap F E).injective.eq_iff]
  have hcard_L : Nat.card (FiniteField.additiveRadical (L_t + Tr ^ s)) = p ^ (2 * m) := by
    rw [hrad_L, Nat.card_congr heqv, FiniteField.natCard_ker_trace,
      finrank_baseField_three_mul hm, hcardF, ← pow_mul, show m * (3 - 1) = 2 * m by omega]
  have hrow : table3Row17Poly E p k s' = C (1 : E) * X + (X ^ (p ^ k) - X) ^ s' := by
    rw [table3Row17Poly_def, map_one, one_mul]
  rw [hcard_L, hrow] at hcard
  rcases natCard_additiveRadical_linear_add_frobSub_pow hm hs' hmod (1 : E) with hd | h3m
  · rw [hd] at hcard
    have heq : 2 * m = Nat.gcd k (3 * m) := (Nat.pow_right_injective hp.two_le) hcard
    have hdvd : 2 * m ∣ 3 * m := heq ▸ Nat.gcd_dvd_right k (3 * m)
    obtain ⟨t, ht⟩ := hdvd
    have h32 : 3 = 2 * t := Nat.eq_of_mul_eq_mul_left hm (by linear_combination ht)
    omega
  · rw [h3m] at hcard
    have heq : 2 * m = 3 * m := (Nat.pow_right_injective hp.two_le) hcard
    omega

/-- **Proposition 4.11 (Table 3 Row 17, $m \mid k$, $3m \nmid k$ — unconditional linear
inequivalence)**: holds for every $s > 0$ (even additive $s$ on $\mathbb{F}_q$). -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row17_of_dvd {p m k s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s') (hmk : m ∣ k) (hndvd3 : ¬ 3 * m ∣ k)
    (hmod : (p ^ k - 1) * s' ≡ 0 [MOD p ^ (3 * m) - 1])
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
      (table3Row17Poly (GaloisField p (3 * m)) p k s') := by
  have hgcd : Nat.gcd k (3 * m) = m := by
    obtain ⟨r, rfl⟩ := hmk
    rw [show 3 * m = m * 3 by ring, Nat.gcd_mul_left]
    have h3 : ¬ 3 ∣ r := fun ⟨t, ht⟩ ↦ hndvd3 ⟨t, by rw [ht]; ring⟩
    have hcop : Nat.gcd r 3 = 1 :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    rw [hcop, mul_one]
  intro hlin
  have hcard := FiniteField.natCard_additiveRadical_eq_of_isLinearlyEquivalent hlin
  have hrow : table3Row17Poly (GaloisField p (3 * m)) p k s' =
      C (1 : GaloisField p (3 * m)) * X + (X ^ (p ^ k) - X) ^ s' := by
    rw [table3Row17Poly_def, map_one, one_mul]
  rw [hrow, additiveRadical_linear_add_frobSub_pow hm hs' hmod (by rw [hgcd]; omega) 1, hgcd,
    SetLike.coe_sort_coe, natCard_baseField_three_mul hm] at hcard
  have hge := q_sq_le_natCard_additiveRadical_cubicTrace hm hs hLt
  have hq2 : 2 ≤ p ^ m := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow hm.ne' p)
  nlinarith only [hcard, hge, hq2]

/-- **Proposition 4.11 (Table 3 Row 17, $m \mid k$, $3m \nmid k$ — unconditional
QM-inequivalence)**: for $0 < m, s, s'$ with $m \mid k$, $3m \nmid k$, and
$(p^k - 1) s' \equiv 0 \pmod{p^{3m} - 1}$, any cubic local-method permutation polynomial is not
QM-equivalent to `table3Row17Poly (GaloisField p (3 * m)) p k s'`. -/
theorem not_isQMEquivalent_cubicTrace_table3Row17_of_dvd {p m k s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s') (hmk : m ∣ k) (hndvd3 : ¬ 3 * m ∣ k)
    (hmod : (p ^ k - 1) * s' ≡ 0 [MOD p ^ (3 * m) - 1])
    {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation) :
    ¬ FiniteField.IsQMEquivalent
      (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
      (table3Row17Poly (GaloisField p (3 * m)) p k s') := by
  have hab := ne_of_isPermutation_cubicLocalMethod hm hs ha hb hf
  rw [localMethodPoly_cubic_eq, ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm] at hf ⊢
  by_cases hdvd : (p ^ m - 1) ∣ (s - 1)
  · have hgcd : Nat.gcd k (3 * m) = m := by
      obtain ⟨r, rfl⟩ := hmk
      rw [show 3 * m = m * 3 by ring, Nat.gcd_mul_left]
      have h3 : ¬ 3 ∣ r := fun ⟨t, ht⟩ ↦ hndvd3 ⟨t, by rw [ht]; ring⟩
      have hcop : Nat.gcd r 3 = 1 :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
      rw [hcop, mul_one]
    have hrow : table3Row17Poly (GaloisField p (3 * m)) p k s' =
        C (1 : GaloisField p (3 * m)) * X + (X ^ (p ^ k) - X) ^ s' := by
      rw [table3Row17Poly_def, map_one, one_mul]
    have hrad : FiniteField.additiveRadical (table3Row17Poly (GaloisField p (3 * m)) p k s') =
        (baseField p m (3 * m) : Set (GaloisField p (3 * m))) := by
      have h := additiveRadical_linear_add_frobSub_pow hm hs' hmod (by rw [hgcd]; omega) (1 : _)
      rwa [hgcd, ← hrow] at h
    exact fun hqm ↦ false_of_isQMEquivalent_of_additive_of_additiveRadical_eq_baseField hm hs hdvd
      (cubicLinPart_isQLinearized _ a b) hf hqm hrad
  · obtain ⟨r, rfl⟩ := hmk
    have hrow : table3Row17Poly (GaloisField p (3 * m)) p (m * r) s' =
        C (1 : GaloisField p (3 * m)) * X + (X ^ ((p ^ m) ^ r) - X) ^ s' := by
      rw [table3Row17Poly_def, map_one, one_mul, pow_mul]
    rw [hrow]
    exact not_isQMEquivalent_cubicTrace_of_linear_add_pow hm hs hs' hdvd
      (cubicLinPart_isQLinearized _ a b)
      (cubicLinPart_natDegree_le (Nat.one_le_pow m p (Fact.out : p.Prime).pos) a b)
      (two_le_support_card_cubicLinPart hm ha hb hab)
      (injective_on_ker_trace_of_isPermutation hm hs (cubicLinPart_isQLinearized _ a b) hf)
      one_ne_zero (isQLinearized_X_pow_sub_X (GaloisField p (3 * m)) (p ^ m) r)

/-- **Proposition 4.11 (Table 3 Row 17 over $\mathbb{F}_{q^3}$ with $q_0 = p^m$ and $3 \mid k$
— linear and QM-inequivalence)**: when $x \mapsto x^s$ is non-additive on $\mathbb{F}_q$ and
$3 \mid k$, `table3Row17Poly (GaloisField p (3 * m)) (p ^ m) k s'` collapses to $X$ and is
neither linearly nor QM-equivalent to $L_t + \mathrm{Tr}_m^{3m}(X)^s$. -/
theorem not_equiv_cubicTrace_table3Row17_pow_base {p m k s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s') (hk : 3 ∣ k)
    {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2) (hLt_ne : L_t ≠ 0)
    (hpow : ∃ u v : baseField p m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s) :
    ¬ FiniteField.IsLinearlyEquivalent
        (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
        (table3Row17Poly (GaloisField p (3 * m)) (p ^ m) k s') ∧
      ¬ FiniteField.IsQMEquivalent
        (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s)
        (table3Row17Poly (GaloisField p (3 * m)) (p ^ m) k s') := by
  have hrow : table3Row17Poly (GaloisField p (3 * m)) (p ^ m) k s' =
      table3Row16Poly X (X ^ ((p ^ m) ^ k) - X) s' := by
    rw [table3Row17Poly_def, table3Row16Poly_def]
  have hX_lin : (X : (GaloisField p (3 * m))[X]).IsQLinearized p := by
    simpa only [map_one, one_mul] using
      Polynomial.IsQLinearized.C_mul_X p (1 : GaloisField p (3 * m))
  have hL'_zero : ∀ x : GaloisField p (3 * m),
      ((X ^ ((p ^ m) ^ k) - X : (GaloisField p (3 * m))[X])).eval x = 0 := fun x ↦ by
    simp only [eval_sub, eval_pow, eval_X, pow_pow_eq_self_of_three_dvd hm hk x, sub_self]
  rw [hrow]
  exact ⟨not_isLinearlyEquivalent_cubicTrace_table3Row16 hm hs hs' hLt hpow hX_lin hL'_zero,
    not_isQMEquivalent_cubicTrace_table3Row16 hm hs hs' hLt hLt_deg hLt_ne hpow hX_lin hL'_zero⟩

/-- **Proposition 4.11 (Table 3 Row 18, arbitrary $k$ — linear inequivalence)**: when
$x \mapsto x^s$ is non-additive on $\mathbb{F}_{2^m}$ and
$(2^k - 1) s' \equiv 0 \pmod{2^{3m} - 1}$, $L_t + \mathrm{Tr}_m^{3m}(X)^s$ is not linearly
equivalent to `table3Row18Poly (GaloisField 2 (3 * m)) k s'`. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row18 {m k s s' : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hmod : (2 ^ k - 1) * s' ≡ 0 [MOD 2 ^ (3 * m) - 1])
    {L_t : (GaloisField 2 (3 * m))[X]} (hLt : L_t.IsQLinearized (2 ^ m))
    (hpow : ∃ u v : baseField 2 m (3 * m), (u + v) ^ s ≠ u ^ s + v ^ s) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m)) ^ s)
      (table3Row18Poly (GaloisField 2 (3 * m)) k s') := by
  have heq : table3Row18Poly (GaloisField 2 (3 * m)) k s' =
      table3Row17Poly (GaloisField 2 (3 * m)) 2 k s' := by
    rw [table3Row18Poly_def, table3Row17Poly_def, sub_eq_add_neg, CharTwo.neg_eq]
  rw [heq]
  exact not_isLinearlyEquivalent_cubicTrace_table3Row17 hm hs hs' hmod hLt hpow

/-- **Proposition 4.11 (Table 3 Row 18, $m \mid k$, $3m \nmid k$ — unconditional linear
inequivalence)**: holds for every $s > 0$. -/
theorem not_isLinearlyEquivalent_cubicTrace_table3Row18_of_dvd {m k s s' : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s') (hmk : m ∣ k) (hndvd3 : ¬ 3 * m ∣ k)
    (hmod : (2 ^ k - 1) * s' ≡ 0 [MOD 2 ^ (3 * m) - 1])
    {L_t : (GaloisField 2 (3 * m))[X]} (hLt : L_t.IsQLinearized (2 ^ m)) :
    ¬ FiniteField.IsLinearlyEquivalent
      (L_t + (relTracePoly (GaloisField 2 (3 * m)) 2 m (3 * m)) ^ s)
      (table3Row18Poly (GaloisField 2 (3 * m)) k s') := by
  have heq : table3Row18Poly (GaloisField 2 (3 * m)) k s' =
      table3Row17Poly (GaloisField 2 (3 * m)) 2 k s' := by
    rw [table3Row18Poly_def, table3Row17Poly_def, sub_eq_add_neg, CharTwo.neg_eq]
  rw [heq]
  exact not_isLinearlyEquivalent_cubicTrace_table3Row17_of_dvd hm hs hs' hmk hndvd3 hmod hLt

/-- **Proposition 4.11 (Table 3 Row 18, $m \mid k$, $3m \nmid k$ — unconditional
QM-inequivalence)**: for $0 < m, s, s'$ with $m \mid k$, $3m \nmid k$, and
$(2^k - 1) s' \equiv 0 \pmod{2^{3m} - 1}$, any cubic local-method permutation polynomial over
$\mathbb{F}_{2^{3m}}$ is not QM-equivalent to `table3Row18Poly (GaloisField 2 (3 * m)) k s'`. -/
theorem not_isQMEquivalent_cubicTrace_table3Row18_of_dvd {m k s s' : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s') (hmk : m ∣ k) (hndvd3 : ¬ 3 * m ∣ k)
    (hmod : (2 ^ k - 1) * s' ≡ 0 [MOD 2 ^ (3 * m) - 1])
    {a b : GaloisField 2 (3 * m)}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hf : (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation) :
    ¬ FiniteField.IsQMEquivalent
      (FiniteField.localMethodPoly (2 ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
      (table3Row18Poly (GaloisField 2 (3 * m)) k s') := by
  have heq : table3Row18Poly (GaloisField 2 (3 * m)) k s' =
      table3Row17Poly (GaloisField 2 (3 * m)) 2 k s' := by
    rw [table3Row18Poly_def, table3Row17Poly_def, sub_eq_add_neg, CharTwo.neg_eq]
  rw [heq]
  exact not_isQMEquivalent_cubicTrace_table3Row17_of_dvd hm hs hs' hmk hndvd3 hmod ha hb hf

end Prop411Rows16To18

/-! ### 5. Remark on Table 3 Row 15 (`[YD2]`, Thm 3.1) -/

section Row15Remark

/-- **Remark on Table 3 Row 15 (`main.tex`, line 784)**: if $a, b \in \mu_{q^2 + q + 1}$ are
distinct and $a \notin \mathbb{F}_q$ (i.e. $a^q \neq a$), then the coefficients $a + b$ and
$a^{1 + q^2} + b^{1 + q^2}$ of the cubic linear part $L_t$ cannot both lie in
`baseField p m (3 * m)`. -/
theorem not_all_coeffs_in_baseField_cubicLinPart {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hab : a ≠ b) (haq : a ^ (p ^ m) ≠ a) :
    ¬ (a + b ∈ baseField p m (3 * m) ∧
      a ^ (1 + (p ^ m) ^ 2) + b ^ (1 + (p ^ m) ^ 2) ∈ baseField p m (3 * m)) := by
  set q := p ^ m
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have hb0 : b ≠ 0 := ne_zero_of_mem_cubicUnitCircle hb
  have hab_ne0 : a + b ≠ 0 := by
    intro h0
    have hba : b = -a := eq_neg_of_add_eq_zero_right h0
    have hodd : Odd (q ^ 2 + q + 1) := by
      have hev : Even (q ^ 2 + q) := by
        rw [show q ^ 2 + q = q * (q + 1) by ring]
        exact Nat.even_mul_succ_self q
      exact hev.add_odd odd_one
    have hneg1 : (-1 : GaloisField p (3 * m)) = 1 := by
      have h1 : b ^ (q ^ 2 + q + 1) = 1 := mem_unitCircle.mp hb
      rw [hba, hodd.neg_pow, mem_unitCircle.mp ha] at h1
      exact h1
    apply hab
    rw [hba, ← neg_one_mul, hneg1, one_mul]
  rintro ⟨hs₁, hs₂⟩
  have h1 : a ^ q + b ^ q = a + b := by
    have := mem_baseField_iff.mp hs₁
    rwa [add_pow_char_pow] at this
  have hs₂_eq : a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2) = (a + b) / (a * b) ^ q := by
    rw [pow_one_add_sq_eq_inv_pow ha, pow_one_add_sq_eq_inv_pow hb, inv_add_inv
      (pow_ne_zero q ha0) (pow_ne_zero q hb0), mul_pow, h1]
  have hs₂_pow : (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) ^ q = (a + b) / (a * b) ^ (q ^ 2) := by
    rw [hs₂_eq, div_pow, mem_baseField_iff.mp hs₁, ← pow_mul, ← sq]
  have hdiv_eq : (a + b) / (a * b) ^ (q ^ 2) = (a + b) / (a * b) ^ q := by
    rw [← hs₂_pow, ← hs₂_eq, mem_baseField_iff.mp hs₂]
  have hprod_eq : (a * b) ^ (q ^ 2) = (a * b) ^ q := by
    have hmul := congrArg (· * ((a * b) ^ (q ^ 2) * (a * b) ^ q)) hdiv_eq
    have hne1 : (a * b) ^ (q ^ 2) ≠ 0 := pow_ne_zero _ (mul_ne_zero ha0 hb0)
    have hne2 : (a * b) ^ q ≠ 0 := pow_ne_zero _ (mul_ne_zero ha0 hb0)
    field_simp [hne1, hne2] at hmul
    exact hmul.symm
  have hprod_q : a ^ q * b ^ q = a * b := by
    have hcube := congrArg (· ^ q) hprod_eq
    rw [← pow_mul (a * b) (q ^ 2) q, ← pow_mul (a * b) q q,
      show q ^ 2 * q = q ^ 3 by ring, ← sq,
      pow_cube_eq_self (mul_mem_unitCircle ha hb), hprod_eq, mul_pow] at hcube
    exact hcube.symm
  have hquad : (a ^ q - a) * (a ^ q - b) = 0 := by
    calc (a ^ q - a) * (a ^ q - b)
        = a ^ q * (a ^ q - (a + b)) + a * b := by ring
      _ = a ^ q * (a ^ q - (a ^ q + b ^ q)) + a ^ q * b ^ q := by rw [← h1, ← hprod_q]
      _ = 0 := by ring
  have haq_eq_b : a ^ q = b :=
    sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_left (sub_ne_zero.mpr haq))
  have hbq_eq_a : b ^ q = a := by linear_combination h1 - haq_eq_b
  have ha_q2 : a ^ (q ^ 2) = a := by rw [sq, pow_mul, haq_eq_b, hbq_eq_a]
  have ha_q3 : a ^ (q ^ 3) = a ^ q := by rw [show q ^ 3 = q ^ 2 * q by ring, pow_mul, ha_q2]
  exact haq (ha_q3.symm.trans (pow_q_cube_eq_self hm a))

private lemma ne_of_not_mem_baseField_self {p m : ℕ} [Fact p.Prime]
    {a : GaloisField p (3 * m)} (haq : a ^ (p ^ m) ≠ a) : a ≠ 1 := by
  rintro rfl; exact haq (one_pow _)

/-- Specialization of the Row 15 remark to `linPartF1` (over $\mathbb{F}_{2^{3m}}$): if
$a \in \mu_{q^2 + q + 1} \setminus \mathbb{F}_q$ and $a \neq a^{2^k}$, then not all coefficients
of `linPartF1 m k a` lie in `baseField 2 m (3 * m)`. -/
theorem not_all_coeffs_in_baseField_linPartF1 {m k : ℕ} (hm : 0 < m)
    {a : GaloisField 2 (3 * m)}
    (ha : a ∈ unitCircle (GaloisField 2 (3 * m)) ((2 ^ m) ^ 2 + 2 ^ m + 1))
    (hab : a ≠ a ^ (2 ^ k)) (haq : a ^ (2 ^ m) ≠ a) :
    ¬ ∀ i : ℕ, (linPartF1 m k a).coeff i ∈ baseField 2 m (3 * m) := by
  intro hall
  have hq2 : 2 ≤ 2 ^ m := le_trans (by decide) (Nat.le_self_pow hm.ne' 2)
  have hc1 : (linPartF1 m k a).coeff (2 ^ m) = a + a ^ (2 ^ k) := by
    rw [linPartF1_def, coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl, coeff_C_mul_X,
      ite_eq_right (by omega : 2 ^ m ≠ 1), add_zero]
  have hc0 : (linPartF1 m k a).coeff 1 =
      a ^ (1 + (2 ^ m) ^ 2) + (a ^ (2 ^ k)) ^ (1 + (2 ^ m) ^ 2) := by
    rw [linPartF1_def, coeff_add, coeff_C_mul_X_pow,
      ite_eq_right (by omega : (1 : ℕ) ≠ 2 ^ m), coeff_C_mul_X, ite_eq_left rfl,
      zero_add, ← pow_mul a (2 ^ k) (1 + (2 ^ m) ^ 2)]
  exact not_all_coeffs_in_baseField_cubicLinPart hm ha (pow_mem_unitCircle ha (2 ^ k)) hab haq
    ⟨hc1 ▸ hall (2 ^ m), hc0 ▸ hall 1⟩

/-- Specialization of the Row 15 remark to `linPartF2`–`linPartF6`: if
$a \in \mu_{q^2 + q + 1} \setminus \mathbb{F}_q$, then none of `linPartF2`–`linPartF6` has all
coefficients in `baseField p m (3 * m)`. -/
theorem not_all_coeffs_in_baseField_linPartF2_to_F6 {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {a : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (haq : a ^ (p ^ m) ≠ a) :
    (¬ ∀ i : ℕ, (linPartF2 p m a).coeff i ∈ baseField p m (3 * m)) ∧
    (¬ ∀ i : ℕ, (linPartF3 p m a).coeff i ∈ baseField p m (3 * m)) ∧
    (¬ ∀ i : ℕ, (linPartF4 p m a).coeff i ∈ baseField p m (3 * m)) ∧
    (¬ ∀ i : ℕ, (linPartF5 p m a).coeff i ∈ baseField p m (3 * m)) ∧
    (¬ ∀ i : ℕ, (linPartF6 p m a).coeff i ∈ baseField p m (3 * m)) := by
  set q := p ^ m
  have hp : p.Prime := Fact.out
  have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
  have ha1 : a ≠ 1 := ne_of_not_mem_baseField_self haq
  have hcoeff_from_local : ∀ (L : (GaloisField p (3 * m))[X]) (b : GaloisField p (3 * m)),
      L = 2 * X ^ (q ^ 2) + C (a + b) * X ^ q + C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X →
      b ∈ unitCircle (GaloisField p (3 * m)) (q ^ 2 + q + 1) → a ≠ b →
      ¬ ∀ i : ℕ, L.coeff i ∈ baseField p m (3 * m) := by
    intro L b hL hb hab hall
    have hc := cubicLinPart_coeff_eq (R := GaloisField p (3 * m)) hq2 a b
    rw [← hL] at hc
    exact not_all_coeffs_in_baseField_cubicLinPart hm ha hb hab haq
      ⟨hc.2.1 ▸ hall q, hc.2.2 ▸ hall 1⟩
  have hlin_eq : ∀ (L : (GaloisField p (3 * m))[X]) (b : GaloisField p (3 * m)),
      L + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ 1 =
        FiniteField.localMethodPoly q 3 ![a, b, 1] 1 ![1, 1, 1] →
      L = 2 * X ^ (q ^ 2) + C (a + b) * X ^ q + C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X := by
    intro L b h
    rw [localMethodPoly_cubic_eq, ← relTracePoly_three_mul_eq_localTracePoly_one _ p hm] at h
    exact add_right_cancel h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hcoeff_from_local (linPartF2 p m a) (a ^ q)
      (hlin_eq _ _ (by rw [← permPolyF2_def, permPolyF2_eq_localMethodPoly hm 1 ha]))
      (pow_q_mem_cubicUnitCircle ha) haq.symm
  · refine hcoeff_from_local (linPartF3 p m a) (a ^ (2 + q))
      (hlin_eq _ _ (by rw [← permPolyF3_def, permPolyF3_eq_localMethodPoly hm 1 ha]))
      (pow_mem_unitCircle ha (2 + q)) fun heq ↦ ha1 ?_
    have h1 : a ^ (1 + q) = 1 := by
      apply mul_left_cancel₀ ha0
      rw [← pow_succ', show (1 + q) + 1 = 2 + q by ring, ← heq, mul_one]
    have hq2_1 : a ^ (q ^ 2) = 1 := by
      have hm1 : a ^ (q ^ 2 + q + 1) = 1 := mem_unitCircle.mp ha
      rw [show q ^ 2 + q + 1 = q ^ 2 + (1 + q) by ring, pow_add, h1, mul_one] at hm1
      exact hm1
    exact (pow_sq_eq_one_iff ha).mp hq2_1
  · refine hcoeff_from_local (linPartF4 p m a) (a ^ (2 + q ^ 2))
      (hlin_eq _ _ (by rw [← permPolyF4_def, permPolyF4_eq_localMethodPoly hm 1 ha]))
      (pow_mem_unitCircle ha (2 + q ^ 2)) fun heq ↦ ha1 ?_
    have h1 : a ^ (1 + q ^ 2) = 1 := by
      apply mul_left_cancel₀ ha0
      rw [← pow_succ', show (1 + q ^ 2) + 1 = 2 + q ^ 2 by ring, ← heq, mul_one]
    exact (pow_one_add_sq_eq_one_iff ha).mp h1
  · refine hcoeff_from_local (linPartF5 p m a) (a ^ 2)
      (hlin_eq _ _ (by rw [← permPolyF5_def, permPolyF5_eq_localMethodPoly hm 1 a]))
      (pow_mem_unitCircle ha 2) fun heq ↦ ha1 ?_
    exact mul_left_cancel₀ ha0 (by rw [← sq, ← heq, mul_one])
  · refine hcoeff_from_local (linPartF6 p m a) (a ^ (q + q ^ 2))
      (hlin_eq _ _ (by rw [← permPolyF6_def, permPolyF6_eq_localMethodPoly hm 1 ha]))
      (pow_mem_unitCircle ha (q + q ^ 2)) fun heq ↦ haq ?_
    have ha2 : a ^ 2 = 1 := by
      rw [← inv_eq_pow_add_sq ha] at heq
      have := congrArg (a * ·) heq
      rw [mul_inv_cancel₀ ha0, ← sq] at this; exact this
    have h1 : (a - 1) * (a + 1) = 0 := by linear_combination ha2
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h) ha1
    · have ha_neg1 : a = -1 := eq_neg_of_add_eq_zero_left h
      have hodd : Odd (q ^ 2 + q + 1) := by
        have hev : Even (q ^ 2 + q) := by
          rw [show q ^ 2 + q = q * (q + 1) by ring]; exact Nat.even_mul_succ_self q
        exact hev.add_odd odd_one
      have hneg1 : (-1 : GaloisField p (3 * m)) = 1 := by
        have := mem_unitCircle.mp ha
        rwa [ha_neg1, hodd.neg_pow, one_pow] at this
      exact absurd (ha_neg1.trans hneg1) ha1

/-- **Boundary witness for the Row 15 remark**: when $a = 2 \in \mu_{57} \cap \mathbb{F}_7$
(so $a^7 = a$, violating $a \notin \mathbb{F}_q$), every coefficient of `linPartF5 7 1 2` does lie
in `baseField 7 1 (3 * 1)`. -/
theorem exists_linPartF5_all_coeffs_in_baseField :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ a ∈ unitCircle (GaloisField 7 (3 * 1)) ((7 ^ 1) ^ 2 + 7 ^ 1 + 1),
      a ≠ 1 ∧ ∀ i : ℕ, (linPartF5 7 1 a).coeff i ∈ baseField 7 1 (3 * 1) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let E := GaloisField 7 (3 * 1)
  have h7 : (7 : E) = 0 := CharP.cast_eq_zero E 7
  have h2_cube : (2 : E) ^ 3 = 1 := by
    have : (2 : E) ^ 3 - 1 = 7 := by ring
    rw [h7] at this; exact sub_eq_zero.mp this
  have h2_mem : (2 : E) ∈ unitCircle E ((7 ^ 1) ^ 2 + 7 ^ 1 + 1) := by
    rw [mem_unitCircle, show (7 ^ 1) ^ 2 + 7 ^ 1 + 1 = 3 * 19 by decide, pow_mul, h2_cube,
      one_pow]
  have h2_ne : (2 : E) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h : (1 : E) = 0)
  refine ⟨2, h2_mem, h2_ne, fun i ↦ ?_⟩
  have h2_in : (2 : E) ∈ baseField 7 1 (3 * 1) := by
    rw [mem_baseField_iff, show (7 ^ 1 : ℕ) = 3 * 2 + 1 by decide,
      pow_add, pow_mul, h2_cube, one_pow, one_mul, pow_one]
  rw [linPartF5_def, coeff_add, coeff_add]
  have hterm : ∀ (c : E) (n : ℕ), c ∈ baseField 7 1 (3 * 1) →
      (C c * X ^ n).coeff i ∈ baseField 7 1 (3 * 1) := fun c n hc ↦ by
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hc
    · exact zero_mem _
  refine add_mem (add_mem ?_ (hterm _ _ (add_mem h2_in (pow_mem h2_in 2)))) ?_
  · rw [show (2 * X ^ ((7 ^ 1) ^ 2) : E[X]) = C (2 : E) * X ^ ((7 ^ 1) ^ 2) by
      rw [_root_.map_ofNat]]
    exact hterm 2 _ h2_in
  · simpa only [pow_one] using hterm _ 1 (add_mem (pow_mem h2_in _) (pow_mem h2_in _))

end Row15Remark

end Papers.arxiv_2407_12688
