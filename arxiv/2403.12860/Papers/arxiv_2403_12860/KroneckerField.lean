module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2403_12860.KroneckerPoly

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Kronecker Irreducibility Certification and `AdjoinRoot` Field Bridges

Irreducibility certification via `checkIrredPacked_spec`, primitive-element `orderOf`
certification, and `AdjoinRoot` finite-field / `GaloisField 2 2` subfield bridges for
Mark Saaltink, *Mutually orthogoval projective and affine spaces* (`arXiv:2403.12860v1`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.12860».kroneckerModPoly`, `kroneckerModPoly_monic`,
  `kroneckerModPoly_natDegree`, `checkIrredPacked_spec`.
- `Papers.«arxiv-2403.12860».adjoinRoot_fact_irred`, `adjoinRoot_finrank`, `adjoinRoot_natCard`,
  `adjoinRoot_aeval_polyOfPacked_eq`, `adjoinRoot_root_ne_zero`,
  `adjoinRoot_aeval_polyOfPacked_eq_iff`, `adjoinRoot_aeval_powPackedFast`,
  `adjoinRoot_aeval_powFromList`, `adjoinRoot_orderOf_root_eq`,
  `adjoinRoot_exists_algHom_galoisField22`.

## Source correspondence

- Infrastructure supporting `higher-dimensions.tex`, Section 3
  (`\label{thm:big-sets-pg}`, lines 365–395; Lemma at lines 398–405; `\label{thm:lo-pg3-f3}`,
  lines 407–416).

## Formalization notes

None in this bridge module; source discrepancies appear in the example modules.
-/

public section

namespace Papers.arxiv_2403_12860

open scoped Polynomial

/-! ### 4. Irreducibility Certification (`checkIrredPacked_spec`) -/

theorem packFromIndex_spec {p base : ℕ} (hp : 0 < p) (hpb : p ≤ base) :
    ∀ k idx, idx < p ^ k →
      isNormPacked p base k (packFromIndex p base k idx) = true ∧
        indexFromPack p base k (packFromIndex p base k idx) = idx
  | 0, idx, hidx => by
    simp only [pow_zero] at hidx
    simp [packFromIndex_zero_eq, isNormPacked_zero_eq, indexFromPack_zero_eq]
    omega
  | k + 1, idx, hidx => by
    have hb : 0 < base := Nat.lt_of_lt_of_le hp hpb
    have hdiv_lt : idx / p < p ^ k := by
      rw [pow_succ', mul_comm] at hidx; exact (Nat.div_lt_iff_lt_mul hp).mpr hidx
    have ih := packFromIndex_spec hp hpb k (idx / p) hdiv_lt
    have hlt : idx % p < base := Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpb
    simp only [packFromIndex_succ_eq, forceNat_eq, isNormPacked_succ_eq, Bool.and_eq_true,
      decide_eq_true_eq, indexFromPack_succ_eq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hlt, zero_add]
    exact ⟨⟨Nat.mod_lt _ hp, ih.1⟩, by rw [ih.2, add_comm, Nat.div_add_mod]⟩

private lemma exists_packFromIndex_eq {p base : ℕ} (hp : 0 < p) (hpb : p ≤ base) :
    ∀ (k : ℕ) (Q : (ZMod p)[X]), Q.degree < (k : WithBot ℕ) →
      ∃ idx < p ^ k, polyOfPacked p base k (packFromIndex p base k idx) = Q
  | 0, Q, hQ => by
    have h0 : Q = 0 := by
      ext m
      simpa using (Polynomial.degree_lt_iff_coeff_zero Q 0).mp hQ m (Nat.zero_le m)
    exact ⟨0, by norm_num, by simp [packFromIndex_zero_eq, polyOfPacked_zero, h0]⟩
  | k + 1, Q, hQ => by
    have _ : NeZero p := ⟨hp.ne'⟩
    let Q1 : (ZMod p)[X] := Polynomial.divX Q
    have hQ_eq : Q = Polynomial.C (Q.coeff 0) + Polynomial.X * Q1 := by
      ext j; cases j with
      | zero => simp [Q1]
      | succ j => simp [Q1, Polynomial.coeff_divX]
    have hQ1_deg : Q1.degree < (k : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.coeff_divX]
      exact (Polynomial.degree_lt_iff_coeff_zero Q (k + 1)).mp hQ (m + 1) (by omega)
    obtain ⟨idx1, hidx1, hQ1⟩ := exists_packFromIndex_eq hp hpb k Q1 hQ1_deg
    let c0 := (Q.coeff 0).val
    have hc0 : c0 < p := ZMod.val_lt (Q.coeff 0)
    let idx := c0 + p * idx1
    have hidx : idx < p ^ (k + 1) := by
      rw [pow_succ]
      calc c0 + p * idx1 < p + idx1 * p := by rw [mul_comm p idx1]; omega
        _ = (idx1 + 1) * p := by ring
        _ ≤ p ^ k * p := Nat.mul_le_mul_right p hidx1
    refine ⟨idx, hidx, ?_⟩
    have hb : 0 < base := Nat.lt_of_lt_of_le hp hpb
    have hc0_b : c0 < base := Nat.lt_of_lt_of_le hc0 hpb
    have hmod_p : idx % p = c0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
    have hdiv_p : idx / p = idx1 := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hc0, zero_add]
    simp only [packFromIndex_succ_eq, forceNat_eq, hmod_p, hdiv_p, polyOfPacked_succ_eq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0_b,
      Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hc0_b, zero_add, hQ1]
    have hcast : (c0 : ZMod p) = Q.coeff 0 := ZMod.natCast_zmod_val _
    rw [hcast, ← hQ_eq]

/-- Defining monic polynomial `X ^ d - polyOfPacked p base d R` for a Kronecker-packed
irreducible polynomial. -/
noncomputable def kroneckerModPoly (p base d R : ℕ) : (ZMod p)[X] :=
  Polynomial.X ^ d - polyOfPacked p base d R

theorem kroneckerModPoly_def (p base d R : ℕ) :
    kroneckerModPoly p base d R = Polynomial.X ^ d - polyOfPacked p base d R := by rfl

theorem kroneckerModPoly_monic {p base d R : ℕ} :
    (kroneckerModPoly p base d R).Monic :=
  Polynomial.monic_X_pow_sub (by
    have hdeg := polyOfPacked_degree_lt p base d R
    exact lt_of_lt_of_le hdeg (by simp))

theorem kroneckerModPoly_natDegree {p base d R : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    (kroneckerModPoly p base d R).natDegree = d := by
  have _ : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have hlt := polyOfPacked_natDegree_lt (p := p) (base := base) (x := R) hd
  rw [kroneckerModPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simpa [Polynomial.natDegree_X_pow] using hlt

private lemma polyOfPacked_pf_eq {p base d R : ℕ} (hp : 1 < p) (hpb : p ≤ base) :
    polyOfPacked p base (d + 1) (negPackedAux p base d R + base ^ d) =
      kroneckerModPoly p base d R := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hb : 0 < base := Nat.lt_of_lt_of_le hp0 hpb
  have hb1 : 1 < base := lt_of_lt_of_le hp hpb
  have hneg := negPackedAux_spec hp0 hpb d R
  have hns := (isNormPacked_iff hb d (negPackedAux p base d R)).mp hneg.1
  have hbase_lt : ∀ j < d + 1, limb base j (negPackedAux p base d R) +
      limb base j (base ^ d) < base := by
    intro j hj
    have hlim2 : limb base j (base ^ d) = if j = d then 1 else 0 := by
      simp only [limb_def]
      rcases lt_trichotomy j d with hlt | hjd | hgt
      · obtain ⟨t, ht⟩ : ∃ t, d = j + (t + 1) := ⟨d - j - 1, by omega⟩
        rw [ht, pow_add, Nat.mul_div_cancel_left _ (pow_pos hb _), pow_succ,
          Nat.mul_mod_left, ite_eq_right (by omega)]
      · rw [hjd, Nat.div_self (pow_pos hb _), Nat.mod_eq_of_lt hb1, ite_eq_left rfl]
      · omega
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hjd
    · rw [hlim2, ite_eq_right hlt.ne, add_zero]
      exact lt_of_lt_of_le (hns.2 j hlt) hpb
    · have h0 : limb base j (negPackedAux p base d R) = 0 := by
        rw [hjd, limb_def, Nat.div_eq_of_lt hns.1, Nat.zero_mod]
      rw [hlim2, ite_eq_left hjd, h0, zero_add]; exact lt_of_lt_of_le hp hpb
  have hb_pow_lt : base ^ d < base ^ (d + 1) := by
    rw [pow_succ']; exact lt_mul_of_one_lt_left (pow_pos hb _) hb1
  have hneg_lt : negPackedAux p base d R < base ^ (d + 1) :=
    lt_trans hns.1 hb_pow_lt
  have hadd := polyOfPacked_add_of_lt (p := p) hb hneg_lt hb_pow_lt hbase_lt
  rw [hadd.2.2, kroneckerModPoly]
  have hleft : polyOfPacked p base (d + 1) (negPackedAux p base d R) =
      -polyOfPacked p base d R := by
    rw [← hneg.2, polyOfPacked_eq_sum, Finset.sum_range_succ, polyOfPacked_eq_sum]
    have h0 : limb base d (negPackedAux p base d R) = 0 := by
      rw [limb_def, Nat.div_eq_of_lt hns.1, Nat.zero_mod]
    simp [h0]
  have hright : polyOfPacked p base (d + 1) (base ^ d) = Polynomial.X ^ d := by
    rw [polyOfPacked_eq_sum, Finset.sum_range_succ]
    have h0 : ∀ j ∈ Finset.range d, limb base j (base ^ d) = 0 := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      obtain ⟨t, ht⟩ : ∃ t, d = j + (t + 1) := ⟨d - j - 1, by omega⟩
      rw [limb_def, ht, pow_add, Nat.mul_div_cancel_left _ (pow_pos hb _), pow_succ,
        Nat.mul_mod_left]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [h0 j hj, Nat.cast_zero, map_zero, zero_mul],
      Finset.sum_const_zero, zero_add]
    have hd1 : limb base d (base ^ d) = 1 := by
      rw [limb_def, Nat.div_self (pow_pos hb _), Nat.mod_eq_of_lt hb1]
    simp [hd1]
  rw [hleft, hright]; ring

theorem checkIrredPacked_spec {p base d R powPow : ℕ} [Fact p.Prime]
    (hpb : p ≤ base) (hd2 : 2 ≤ d)
    (hpow : p ^ (d / 2) ≤ 2 ^ powPow)
    (hirred_bound : (p - 1) + (d / 2) * (p - 1) ^ 2 < base)
    (hchk : checkIrredPacked p base d R powPow = true) :
    Irreducible (kroneckerModPoly p base d R) := by
  have hp_prime : p.Prime := Fact.out
  have hp0 : 0 < p := hp_prime.pos
  have hp1 : 1 < p := hp_prime.one_lt
  have hb : 0 < base := Nat.lt_of_lt_of_le hp0 hpb
  have hb1 : 1 < base := lt_of_lt_of_le hp1 hpb
  have hd1 : 1 ≤ d := by omega
  have hmon : (kroneckerModPoly p base d R).Monic := kroneckerModPoly_monic
  have hdeg : (kroneckerModPoly p base d R).natDegree = d := kroneckerModPoly_natDegree hd1
  have hne1 : kroneckerModPoly p base d R ≠ 1 := fun h1 ↦ by
    have := congrArg Polynomial.natDegree h1
    rw [hdeg, Polynomial.natDegree_one] at this; omega
  rw [hmon.irreducible_iff_lt_natDegree_lt hne1, hdeg]
  intro Q hQmon hQm hdvd
  rw [Finset.mem_Ioc] at hQm
  set m := Q.natDegree
  have hm1 : 1 ≤ m := hQm.1
  have hm_le : m ≤ d / 2 := hQm.2
  have hQ_sub : (Polynomial.X ^ m - Q).degree < (m : WithBot ℕ) := by
    have hlead : Q.coeff m = 1 := hQmon.coeff_natDegree
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases eq_or_ne j m with rfl | hjm
    · simp [hlead]
    · have h0 : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hjm, h0]
  obtain ⟨idx, hidx, hQ_eq⟩ := exists_packFromIndex_eq hp0 hpb m (Polynomial.X ^ m - Q) hQ_sub
  have hG_spec := packFromIndex_spec hp0 hpb m idx hidx
  have hG_poly : polyOfPacked p base m (packFromIndex p base m idx) = Polynomial.X ^ m - Q := hQ_eq
  have hQ_is : Q = Polynomial.X ^ m - polyOfPacked p base m (packFromIndex p base m idx) := by
    rw [hG_poly]; ring
  have hpf_eq := polyOfPacked_pf_eq (p := p) (base := base) (d := d) (R := R) hp1 hpb
  set pf := negPackedAux p base d R + base ^ d
  have hneg_spec := negPackedAux_spec hp0 hpb d R
  have hns := (isNormPacked_iff hb d (negPackedAux p base d R)).mp hneg_spec.1
  have hpf_lt : pf < base ^ (m + (d - m + 1)) := by
    have hmeq : m + (d - m + 1) = d + 1 := by omega
    rw [hmeq]
    have hb_pow_lt : base ^ d < base ^ (d + 1) := by
      rw [pow_succ']; exact lt_mul_of_one_lt_left (pow_pos hb _) hb1
    calc negPackedAux p base d R + base ^ d < base ^ d + base ^ d :=
          Nat.add_lt_add_right hns.1 _
      _ = 2 * base ^ d := by ring
      _ ≤ base * base ^ d := Nat.mul_le_mul_right _ (by omega)
      _ = base ^ (d + 1) := (pow_succ' base d).symm
  have hpf_limb : ∀ j < d + 1, limb base j pf ≤ p - 1 := fun j hj ↦ by
    have hlimb_d : ∀ k < d + 1, limb base k (base ^ d) = if k = d then 1 else 0 := fun k hk ↦ by
      simp only [limb_def]
      rcases lt_trichotomy k d with hlt | hkd | hgt
      · obtain ⟨t, ht⟩ : ∃ t, d = k + (t + 1) := ⟨d - k - 1, by omega⟩
        rw [ht, pow_add, Nat.mul_div_cancel_left _ (pow_pos hb _), pow_succ,
          Nat.mul_mod_left, ite_eq_right (by omega)]
      · rw [hkd, Nat.div_self (pow_pos hb _), Nat.mod_eq_of_lt hb1, ite_eq_left rfl]
      · omega
    have hadd := polyOfPacked_add_of_lt (p := p) hb
      (lt_trans hns.1 (by rw [pow_succ']; exact lt_mul_of_one_lt_left (pow_pos hb _) hb1))
      (by rw [pow_succ']; exact lt_mul_of_one_lt_left (pow_pos hb _) hb1)
      (fun k hk ↦ by
        rw [hlimb_d k hk]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | hkd
        · rw [ite_eq_right hlt.ne, add_zero]; exact lt_of_lt_of_le (hns.2 k hlt) hpb
        · have h0 : limb base k (negPackedAux p base d R) = 0 := by
            rw [hkd, limb_def, Nat.div_eq_of_lt hns.1, Nat.zero_mod]
          rw [ite_eq_left hkd, h0, zero_add]; exact lt_of_lt_of_le hp1 hpb)
    rw [hadd.2.1 j hj, hlimb_d j hj]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | hjd
    · rw [ite_eq_right hlt.ne, add_zero]; exact Nat.le_pred_of_lt (hns.2 j hlt)
    · have h0 : limb base j (negPackedAux p base d R) = 0 := by
        rw [hjd, limb_def, Nat.div_eq_of_lt hns.1, Nat.zero_mod]
      rw [ite_eq_left hjd, h0, zero_add]; omega
  have hp2_lt : (p - 1) ^ 2 < base := by
    have : 1 ≤ d / 2 := by omega
    calc (p - 1) ^ 2 ≤ (d / 2) * (p - 1) ^ 2 := Nat.le_mul_of_pos_left _ this
      _ ≤ (p - 1) + (d / 2) * (p - 1) ^ 2 := Nat.le_add_left _ _
      _ < base := hirred_bound
  have hred := redDown_spec hp0 hpb hm1 hG_spec.1 hp2_lt (d - m + 1) pf hpf_lt fun j hj ↦ by
    have hj_d : j < d + 1 := by omega
    have hlj := hpf_limb j hj_d
    have hmin_le : min (d - m + 1) (j + 1) - (j + 1 - m) ≤ d / 2 := by omega
    calc limb base j pf + (min (d - m + 1) (j + 1) - (j + 1 - m)) * (p - 1) ^ 2
        ≤ (p - 1) + (d / 2) * (p - 1) ^ 2 := Nat.add_le_add hlj (Nat.mul_le_mul_right _ hmin_le)
      _ < base := hirred_bound
  have hm_eq : m + (d - m + 1) = d + 1 := by omega
  have hs_eq : d - m + 1 - 1 = d - m := by omega
  rw [hm_eq, Nat.add_one_sub_one, hs_eq] at hred
  have hdvd_rem : Q ∣ polyOfPacked p base m
      (redDown p base m (packFromIndex p base m idx) (d - m + 1)
        (base ^ d) (base ^ (d - m)) pf) := by
    rw [← hQ_is] at hred
    rw [hpf_eq] at hred
    have hsub := dvd_sub hdvd hred.2
    simpa using hsub
  have hrem_zero : polyOfPacked p base m
      (redDown p base m (packFromIndex p base m idx) (d - m + 1)
        (base ^ d) (base ^ (d - m)) pf) = 0 := by
    by_contra hnz
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_rem hnz
    have hdeg_lt := polyOfPacked_natDegree_lt (p := p) (base := base)
      (x := redDown p base m (packFromIndex p base m idx) (d - m + 1)
        (base ^ d) (base ^ (d - m)) pf)
      hm1
    exact absurd (hdeg_le.trans_lt hdeg_lt) (lt_irrefl m)
  have hrem_eq0 : redDown p base m (packFromIndex p base m idx) (d - m + 1)
      (base ^ d) (base ^ (d - m)) pf = 0 :=
    polyOfPacked_inj hp0 hpb hred.1 (isNormPacked_zero hp0 base m)
      (hrem_zero.trans (polyOfPacked_zero p base m).symm)
  simp only [checkIrredPacked_def, List.all_eq_true, List.mem_range] at hchk
  have hdeg_chk := hchk (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at hdeg_chk
  have hp_pow : p ^ m ≤ 2 ^ powPow := le_trans (Nat.pow_le_pow_right hp0 hm_le) hpow
  have hidx_chk := allPow2_iff_forall hp_pow hdeg_chk idx hidx
  simp only [forceNat_eq, bne_iff_ne, ne_eq] at hidx_chk
  exact hidx_chk hrem_eq0

/-! ### 5. `AdjoinRoot` Field, Subfield, and Primitive-Element Bridges -/

/-- `Fact (Irreducible (kroneckerModPoly p base d R))` from `checkIrredPacked_spec`, giving
`Field (AdjoinRoot (kroneckerModPoly p base d R))`. -/
theorem adjoinRoot_fact_irred {p base d R powPow : ℕ} [Fact p.Prime]
    (hpb : p ≤ base) (hd2 : 2 ≤ d)
    (hpow : p ^ (d / 2) ≤ 2 ^ powPow)
    (hirred_bound : (p - 1) + (d / 2) * (p - 1) ^ 2 < base)
    (hchk : checkIrredPacked p base d R powPow = true) :
    Fact (Irreducible (kroneckerModPoly p base d R)) :=
  ⟨checkIrredPacked_spec hpb hd2 hpow hirred_bound hchk⟩

/-- Dimension of `AdjoinRoot (kroneckerModPoly p base d R)` over `ZMod p`. -/
theorem adjoinRoot_finrank {p base d R : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    Module.finrank (ZMod p) (AdjoinRoot (kroneckerModPoly p base d R)) = d := by
  have hne : kroneckerModPoly p base d R ≠ 0 := (kroneckerModPoly_monic (p := p)).ne_zero
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux hne), Fintype.card_fin,
    kroneckerModPoly_natDegree hd]

/-- Cardinality `p ^ d` of `AdjoinRoot (kroneckerModPoly p base d R)`. -/
theorem adjoinRoot_natCard {p base d R : ℕ} [Fact p.Prime] (hd : 1 ≤ d) :
    Nat.card (AdjoinRoot (kroneckerModPoly p base d R)) = p ^ d := by
  let L := AdjoinRoot (kroneckerModPoly p base d R)
  have _ : FiniteDimensional (ZMod p) L :=
    Module.Finite.of_basis
      (AdjoinRoot.powerBasisAux (kroneckerModPoly_monic (p := p)).ne_zero)
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := L), Nat.card_zmod p, adjoinRoot_finrank hd]

/-- Evaluation of `polyOfPacked p base d x` at `AdjoinRoot.root` matches modular congruence. -/
theorem adjoinRoot_aeval_polyOfPacked_eq {p base d R : ℕ} [Fact p.Prime]
    (Q₁ Q₂ : (ZMod p)[X])
    (hdvd : kroneckerModPoly p base d R ∣ Q₁ - Q₂) :
    Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R)) Q₁ =
      Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R)) Q₂ := by
  obtain ⟨S, hS⟩ := hdvd
  have hdiff : Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R)) (Q₁ - Q₂) = 0 := by
    rw [hS, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  rwa [map_sub, sub_eq_zero] at hdiff

/-- Nonzero root `AdjoinRoot.root (kroneckerModPoly p base d R) ≠ 0` when `2 ≤ d` and the modulus
is irreducible. -/
theorem adjoinRoot_root_ne_zero {p base d R : ℕ} [Fact p.Prime]
    (hirr : Fact (Irreducible (kroneckerModPoly p base d R))) (hd2 : 2 ≤ d) :
    AdjoinRoot.root (kroneckerModPoly p base d R) ≠ 0 := by
  have hirr : Irreducible (kroneckerModPoly p base d R) := hirr.out
  intro hz
  have h0 : Polynomial.aeval (0 : AdjoinRoot (kroneckerModPoly p base d R))
      (kroneckerModPoly p base d R) = 0 := by
    simpa [hz] using (AdjoinRoot.aeval_eq (kroneckerModPoly p base d R)).trans AdjoinRoot.mk_self
  have hc0 : (kroneckerModPoly p base d R).coeff 0 = 0 := by
    apply RingHom.injective (algebraMap (ZMod p) (AdjoinRoot (kroneckerModPoly p base d R)))
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using h0
  have hdvd : Polynomial.X ∣ kroneckerModPoly p base d R := Polynomial.X_dvd_iff.mpr hc0
  have hunit : IsUnit (Polynomial.X : (ZMod p)[X]) ∨
      IsUnit (kroneckerModPoly p base d R /ₘ Polynomial.X) := by
    rcases hdvd with ⟨q, hq⟩
    rcases hirr.isUnit_or_isUnit hq with hX | hqU
    · exact Or.inl hX
    · exact Or.inr (by rwa [hq, Polynomial.mul_divByMonic_cancel_left _ Polynomial.monic_X])
  have hXnu : ¬ IsUnit (Polynomial.X : (ZMod p)[X]) := Polynomial.not_isUnit_X
  have hqu := hunit.resolve_left hXnu
  rcases hdvd with ⟨q, hq⟩
  have hq' : q = kroneckerModPoly p base d R /ₘ Polynomial.X := by
    rw [hq, Polynomial.mul_divByMonic_cancel_left _ Polynomial.monic_X]
  rw [← hq'] at hqu
  have hdeg_q : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
  have hq0 : q ≠ 0 := hqu.ne_zero
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq0, Polynomial.natDegree_X, hdeg_q,
    kroneckerModPoly_natDegree (by omega)] at hdeg
  omega

/-- `isNormPacked p base d base = true` whenever `1 < p ≤ base` and `2 ≤ d`. -/
theorem isNormPacked_base {p base d : ℕ} (hp : 1 < p) (hpb : p ≤ base) (hd2 : 2 ≤ d) :
    isNormPacked p base d base = true := by
  have hb : 1 < base := lt_of_lt_of_le hp hpb
  cases d with
  | zero => omega
  | succ d' =>
    cases d' with
    | zero => omega
    | succ d'' =>
      simp only [isNormPacked_succ_eq, Nat.mod_self, Nat.div_self (by omega : 0 < base),
        Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hp, isNormPacked_zero (Nat.zero_lt_of_lt hp) base d''⟩

/-- `polyOfPacked p base d base = Polynomial.X` whenever `1 < base` and `2 ≤ d`. -/
theorem polyOfPacked_base {p base d : ℕ} (hb : 1 < base) (hd2 : 2 ≤ d) :
    polyOfPacked p base d base = Polynomial.X := by
  cases d with
  | zero => omega
  | succ d' =>
    cases d' with
    | zero => omega
    | succ d'' =>
      simp [polyOfPacked_succ_eq, Nat.mod_self, Nat.div_self (by omega : 0 < base),
        Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb, polyOfPacked_zero]

/-- Two normalized packed values evaluate to the same element in `AdjoinRoot` iff they are equal. -/
theorem adjoinRoot_aeval_polyOfPacked_eq_iff {p base d R x y : ℕ} [Fact p.Prime]
    (hpb : p ≤ base) (hd1 : 1 ≤ d) (hx : isNormPacked p base d x = true)
    (hy : isNormPacked p base d y = true) :
    Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R)) (polyOfPacked p base d x) =
        Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R)) (polyOfPacked p base d y) ↔
      x = y := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  constructor
  · intro heq
    have hsub : Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
        (polyOfPacked p base d x - polyOfPacked p base d y) = 0 := by
      rw [map_sub, heq, sub_self]
    have hdvd : kroneckerModPoly p base d R ∣
        polyOfPacked p base d x - polyOfPacked p base d y := by
      rwa [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hsub
    have hdiff0 : polyOfPacked p base d x - polyOfPacked p base d y = 0 := by
      by_contra hnz
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hnz
      have hdeg_lt := lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
        (max_lt (polyOfPacked_natDegree_lt (p := p) (base := base) (x := x) hd1)
          (polyOfPacked_natDegree_lt (p := p) (base := base) (x := y) hd1))
      rw [kroneckerModPoly_natDegree hd1] at hdeg_le; omega
    exact polyOfPacked_inj hp0 hpb hx hy (sub_eq_zero.mp hdiff0)
  · rintro rfl; rfl

/-- Evaluation of `powPackedFast` at `AdjoinRoot.root` equals `b ^ e`. -/
theorem adjoinRoot_aeval_powPackedFast {p base d R fuel b e : ℕ} [Fact p.Prime]
    (hpb : p ≤ base) (hd1 : 1 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    (hb : isNormPacked p base d b = true) (he : e < 2 ^ fuel) :
    Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
        (polyOfPacked p base d
          (powPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) fuel b e)) =
      (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
        (polyOfPacked p base d b)) ^ e := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hspec := powPackedFast_spec hp1 hpb hd1 hR hbound_mul hbound_red fuel b e hb he
  have ha := adjoinRoot_aeval_polyOfPacked_eq _ _ hspec.2
  simpa [map_pow] using ha.symm

/-- Evaluation of `powFromList` at `AdjoinRoot.root` equals `z ^ e` when `ps` passes
`checkPow2Arr` starting at `base`. -/
theorem adjoinRoot_aeval_powFromList {p base d R : ℕ} [Fact p.Prime]
    (hpb : p ≤ base) (hd2 : 2 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    {ps : List ℕ}
    (hps : checkPow2Arr p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) base ps = true)
    {e : ℕ} (he : e < 2 ^ ps.length) :
    isNormPacked p base d
        (powFromList p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) ps e 1) = true ∧
      Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d
            (powFromList p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) ps e 1)) =
        (AdjoinRoot.root (kroneckerModPoly p base d R)) ^ e := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hbase1 : 1 < base := lt_of_lt_of_le hp1 hpb
  have hd1 : 1 ≤ d := by omega
  have hspec := powFromList_spec hp1 hpb hd1 hR hbound_mul hbound_red ps base e 1
    (isNormPacked_base hp1 hpb hd2) (isNormPacked_one hp1 hbase1 hd1)
    (checkPow2Arr_spec hp1 hpb hd1 hR hbound_mul hbound_red ps base
      (isNormPacked_base hp1 hpb hd2) hps) he
  refine ⟨hspec.1, ?_⟩
  have ha := adjoinRoot_aeval_polyOfPacked_eq _ _ hspec.2
  rw [polyOfPacked_one hbase1 hd1, polyOfPacked_base hbase1 hd2] at ha
  simpa [map_one, one_mul, map_pow, Polynomial.aeval_X] using ha.symm

private lemma prime_dvd_of_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ l : List (ℕ × ℕ), q ∣ (l.map (fun x ↦ x.1 ^ x.2)).prod →
      ∃ x ∈ l, x.1.Prime → q = x.1
  | [], h => by simp only [List.map_nil, List.prod_nil] at h; exact absurd h hq.not_dvd_one
  | x :: xs, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact ⟨x, List.mem_cons_self, fun hx1 ↦
        (Nat.Prime.dvd_iff_eq hx1 hq.ne_one |>.mp (hq.dvd_of_dvd_pow h1)).symm⟩
    · obtain ⟨y, hy, hyq⟩ := prime_dvd_of_dvd_prod_pow hq xs h2
      exact ⟨y, List.mem_cons_of_mem x hy, hyq⟩

/-- Certifies `orderOf (Units.mk0 (AdjoinRoot.root _) _) = p ^ d - 1` from a verified prime-power
factorization of `p ^ d - 1` and `powPackedFast` primality checks. -/
theorem adjoinRoot_orderOf_root_eq {p base d R fuel : ℕ} [Fact p.Prime]
    (hirr : Fact (Irreducible (kroneckerModPoly p base d R)))
    (hpb : p ≤ base) (hd2 : 2 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    (hfuel : p ^ d - 1 < 2 ^ fuel)
    (pfList : List (ℕ × ℕ))
    (hpf_prime : pfList.all (fun x ↦ decide (x.1.Prime)) = true)
    (hpf_prod : (pfList.map (fun x ↦ x.1 ^ x.2)).prod = p ^ d - 1)
    (hprim : pfList.all (fun x ↦
      powPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2))
        fuel base ((p ^ d - 1) / x.1) != 1) = true) :
    orderOf (Units.mk0 (AdjoinRoot.root (kroneckerModPoly p base d R))
      (adjoinRoot_root_ne_zero hirr hd2)) = p ^ d - 1 := by
  have _ := hirr
  let L := AdjoinRoot (kroneckerModPoly p base d R)
  have _ : Finite L := by
    have _ : FiniteDimensional (ZMod p) L :=
      Module.Finite.of_basis
        (AdjoinRoot.powerBasisAux (kroneckerModPoly_monic (p := p)).ne_zero)
    exact Module.finite_of_finite (ZMod p)
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hb1 : 1 < base := lt_of_lt_of_le hp1 hpb
  have hNpos : 0 < p ^ d - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp1 (by omega))
  let u : Lˣ := Units.mk0 (AdjoinRoot.root (kroneckerModPoly p base d R))
    (adjoinRoot_root_ne_zero hirr hd2)
  have huN : u ^ (p ^ d - 1) = 1 := by
    have _ : Fintype L := Fintype.ofFinite L
    have hcard : Fintype.card L = p ^ d := by
      rw [← Nat.card_eq_fintype_card]; exact adjoinRoot_natCard (by omega)
    ext
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one
      (AdjoinRoot.root (kroneckerModPoly p base d R)) (adjoinRoot_root_ne_zero hirr hd2)
  have hord_dvd : orderOf u ∣ p ^ d - 1 := orderOf_dvd_of_pow_eq_one huN
  refine Nat.dvd_antisymm hord_dvd ?_
  by_contra hnot
  have hord_pos : 0 < orderOf u := orderOf_pos u
  obtain ⟨m, hm⟩ := hord_dvd
  have hm1 : 1 < m := by
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hmgt
    · have : m = 0 := by omega
      subst this; simp only [mul_zero] at hm; omega
    · simp only [mul_one] at hm; exact absurd (hm ▸ dvd_refl _) hnot
    · exact hmgt
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hq_dvd_N : q ∣ p ^ d - 1 := dvd_trans hqm (hm ▸ dvd_mul_left m _)
  have hq_dvd_prod : q ∣ (pfList.map (fun x ↦ x.1 ^ x.2)).prod := hpf_prod ▸ hq_dvd_N
  obtain ⟨x, hxmem, hx_eq⟩ := prime_dvd_of_dvd_prod_pow hq pfList hq_dvd_prod
  simp only [List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hpf_prime hprim
  obtain rfl : q = x.1 := hx_eq (hpf_prime x hxmem)
  have hpow_ne1 : powPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2))
      fuel base ((p ^ d - 1) / x.1) ≠ 1 := hprim x hxmem
  have hord_dvd_div : orderOf u ∣ (p ^ d - 1) / x.1 := by
    obtain ⟨t, ht⟩ := hqm
    refine ⟨t, ?_⟩
    rw [hm, ht, ← mul_assoc, mul_comm (orderOf u) x.1, mul_assoc,
      Nat.mul_div_cancel_left _ hq.pos]
  have hu_div : u ^ ((p ^ d - 1) / x.1) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
  have hz_div : (AdjoinRoot.root (kroneckerModPoly p base d R)) ^ ((p ^ d - 1) / x.1) = 1 := by
    have := congrArg Units.val hu_div
    simpa [u] using this
  have hd_lt : (p ^ d - 1) / x.1 < 2 ^ fuel :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
  have hnorm_b := isNormPacked_base hp1 hpb hd2
  have hspec := powPackedFast_spec hp1 hpb (by omega) hR hbound_mul hbound_red
    fuel base ((p ^ d - 1) / x.1) hnorm_b hd_lt
  have haev := adjoinRoot_aeval_powPackedFast hpb (by omega) hR hbound_mul hbound_red hnorm_b hd_lt
  rw [polyOfPacked_base hb1 hd2, Polynomial.aeval_X, hz_div] at haev
  have haev1 : Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
      (polyOfPacked p base d 1) = 1 := by
    rw [polyOfPacked_one hb1 (by omega), map_one]
  have heq_root := haev.trans haev1.symm
  rw [adjoinRoot_aeval_polyOfPacked_eq_iff hpb (by omega) hspec.1
    (isNormPacked_one hp1 hb1 (by omega))] at heq_root
  exact hpow_ne1 heq_root

/-- Existence of a `ZMod 2`-algebra embedding `GaloisField 2 2 →ₐ[ZMod 2] L` whenever `2 ∣ d`. -/
theorem adjoinRoot_exists_algHom_galoisField22 {base d R : ℕ}
    (hirr : Fact (Irreducible (kroneckerModPoly 2 base d R))) (hd2 : 2 ≤ d) (hd_even : 2 ∣ d) :
    Nonempty (GaloisField 2 2 →ₐ[ZMod 2] AdjoinRoot (kroneckerModPoly 2 base d R)) := by
  have _ := hirr
  let L := AdjoinRoot (kroneckerModPoly 2 base d R)
  have _ : Finite L := by
    have _ : FiniteDimensional (ZMod 2) L :=
      Module.Finite.of_basis
        (AdjoinRoot.powerBasisAux (kroneckerModPoly_monic (p := 2)).ne_zero)
    exact Module.finite_of_finite (ZMod 2)
  exact FiniteField.nonempty_algHom_of_finrank_dvd
      (F := ZMod 2) (K := GaloisField 2 2) (L := L) <| by
    rw [GaloisField.finrank 2 (by omega), adjoinRoot_finrank (by omega)]
    exact hd_even

end Papers.arxiv_2403_12860

end

