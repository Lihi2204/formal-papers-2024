module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v2,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.ComputableAlg2

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Algorithm 2 Dynamic-Programming Driver and Complexity Bounds (`ExecM`)

This module defines the `ExecM`-instrumented Algorithm 2 row builder (`execAlg2RowStep`,
`execAlg2Row`), full `(Q + 1) × (P + 1)` DP table builder (`execAlg2Table`), and discrepancy driver
(`execAlg2Discrepancy`) in `CompSlope R`, proving exact equivalence to `slopeAlg2Table` /
`slopeAlg2Discrepancy` alongside intrinsic `O((P + 1)^3 (Q + 1)^3)` operation and
`O((P + 1)^2 (Q + 1)^2)` space bounds.
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

section ExecAlg2

variable {R : Type*} [CommRing R]

/-- Computable lookup of $D(p, q; 0, 1)$ from a half-range table `rows`. -/
def compLookupD01Half [DecidableEq R] (σ : R →+* R) (rows : Array (Array (CompSlope R)))
    (p : ℕ) (q : ℤ) : ExecM (CompSlope R) :=
  if p ≤ 1 then pure []
  else if p = 2 then
    if q % 2 = 0 then pure [] else pure compUnitSlope
  else
    let c : ℕ := (q % (p : ℤ)).toNat
    if c = 0 then pure []
    else if c ≤ p / 2 then compSlopeTwPow (q / (p : ℤ)) (getAlg2Cell rows c p)
    else do
      let oppRes ← compSlopeOpp σ (getAlg2Cell rows (p - c) p)
      compSlopeTwPow (q / (p : ℤ)) oppRes

theorem evalSlope_compLookupD01Half [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {rows : Array (Array (CompSlope R))} {p : ℕ} {q : ℤ}
    (hrow : ∀ c : ℕ, 1 ≤ c → c ≤ p / 2 →
      evalSlope A (compSlopeToCoords (getAlg2Cell rows c p)) = discrepancy A p c 0 1) :
    evalSlope A (compSlopeToCoords (compLookupD01Half σ rows p q).1) =
      discrepancy A p q 0 1 := by
  rw [compLookupD01Half]
  dsimp only
  split_ifs with h1 h2 h2m hc hchalf
  · rw [execPure_fst, compSlopeToCoords_nil, evalSlope_zero]
    exact (discrepancy_eq_zero_of_le_one_left h1).symm
  · rw [execPure_fst, compSlopeToCoords_nil, evalSlope_zero, h2]
    exact (discrepancy_2_p_eq_zero h2m).symm
  · rw [execPure_fst, compSlopeToCoords_unitSlope, evalSlope_single_C, mtBasisElem_zero_slope,
      pow_zero, one_smul, h2]
    exact (discrepancy_2_p_eq_one h2m).symm
  · rw [execPure_fst, compSlopeToCoords_nil, evalSlope_zero]
    have hp0 : (p : ℤ) ≠ 0 := by omega
    have hmod : q % (p : ℤ) = 0 := by
      have hnn := Int.emod_nonneg q hp0
      omega
    have hdiv : (q / (p : ℤ)) * (p : ℤ) + 0 = q := by
      have := Int.mul_ediv_add_emod q (p : ℤ); linarith
    have htw := tw_zpow_discrepancy_s (R := R) A (q / (p : ℤ)) p 0 1
    rw [hdiv, discrepancy_p_0_0_1, map_zero] at htw; exact htw
  · have hnn := Int.emod_nonneg q (by omega : (p : ℤ) ≠ 0)
    rw [compSlopeToCoords_twPow, evalSlope_slopeTwPow, hrow _ (by omega) hchalf,
      Int.toNat_of_nonneg hnn, tw_zpow_discrepancy_s, mul_comm (q / (p : ℤ)) (p : ℤ),
      Int.mul_ediv_add_emod]
  · have hnn := Int.emod_nonneg q (by omega : (p : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos q (by omega : (0 : ℤ) < (p : ℤ))
    have hc1 : 1 ≤ p - (q % (p : ℤ)).toNat := by omega
    have hcp : p - (q % (p : ℤ)).toNat ≤ p / 2 := by omega
    rw [execBind_fst, compSlopeToCoords_twPow, evalSlope_slopeTwPow,
      compSlopeToCoords_opp_uncond, evalSlope_slopeOpp σ hσA, hrow _ hc1 hcp,
      opp_discrepancy σ hσA,
      show (p : ℤ) - ((p - (q % (p : ℤ)).toNat : ℕ) : ℤ) = q % (p : ℤ) by omega,
      tw_zpow_discrepancy_s, mul_comm (q / (p : ℤ)) (p : ℤ), Int.mul_ediv_add_emod]

theorem compLookupD01Half_props [DecidableEq R] (σ : R →+* R)
    (rows : Array (Array (CompSlope R))) (p : ℕ) (q : ℤ) (B : ℕ) (hB : 1 ≤ B)
    (hrows : ∀ c, 1 ≤ c → c ≤ p / 2 → (getAlg2Cell rows c p).length ≤ B) :
    (compLookupD01Half σ rows p q).1.length ≤ B ∧
      (compLookupD01Half σ rows p q).2.ops ≤ 2 * B + 2 ∧
      (compLookupD01Half σ rows p q).2.space = 0 := by
  rw [compLookupD01Half]
  dsimp only
  split_ifs with h1 h2 h2m hc hchalf
  · simp
  · simp
  · exact ⟨compUnitSlope_length_le.trans hB, by simp, rfl⟩
  · simp
  · have hlen := hrows _ (by omega) hchalf
    rw [compSlopeTwPow_length, compSlopeTwPow_ops, compSlopeTwPow_space]
    exact ⟨hlen, by omega, rfl⟩
  · have hnn := Int.emod_nonneg q (by omega : (p : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos q (by omega : (0 : ℤ) < (p : ℤ))
    have hc1 : 1 ≤ p - (q % (p : ℤ)).toNat := by omega
    have hcp : p - (q % (p : ℤ)).toNat ≤ p / 2 := by omega
    have hlen := hrows _ hc1 hcp
    simp only [execBind_fst, execBind_ops, execBind_space, compSlopeTwPow_length,
      compSlopeTwPow_ops, compSlopeTwPow_space, compSlopeOpp_length, compSlopeOpp_ops,
      compSlopeOpp_space]
    have hlen' : (getAlg2Cell rows (p - (q % (p : ℤ)).toNat) p).length ≤ B := hlen
    exact ⟨hlen', by omega, trivial⟩

private lemma compLookupD01Half_opp_bound (p c yp : ℕ) (yq b : ℤ)
    (hp3 : 3 ≤ p) (hc_pos : c < p) (hc_half : p / 2 < c)
    (hb_eq : (p : ℤ) * (b / (p : ℤ)) + (c : ℤ) = b)
    (hyp_le : yp ≤ p - 2) (hyq_le : yq.natAbs ≤ p - c - 1) :
    ((b / (p : ℤ) + 1) * (yp : ℤ) - yq).natAbs ≤ p + b.natAbs := by
  set t : ℤ := b / (p : ℤ)
  have htri : ((t + 1) * (yp : ℤ) - yq).natAbs ≤
      (t + 1).natAbs * yp + yq.natAbs := by
    calc ((t + 1) * (yp : ℤ) - yq).natAbs
        = ((t + 1) * (yp : ℤ) + (-yq)).natAbs := by ring_nf
      _ ≤ ((t + 1) * (yp : ℤ)).natAbs + (-yq).natAbs := Int.natAbs_add_le _ _
      _ = (t + 1).natAbs * yp + yq.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  have hyp_le_p : yp ≤ p := Nat.le_trans hyp_le (Nat.sub_le p 2)
  by_cases hb0 : 0 ≤ b
  · have ht0 : 0 ≤ t := Int.ediv_nonneg hb0 (by omega)
    have hbn : b.natAbs = t.natAbs * p + c := by
      have : (b.natAbs : ℤ) = ((t.natAbs * p + c : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Int.natAbs_of_nonneg ht0,
          Int.natAbs_of_nonneg hb0]; linarith
      omega
    have ht1_abs : (t + 1).natAbs = t.natAbs + 1 := by omega
    have hmul : t.natAbs * yp ≤ t.natAbs * p := Nat.mul_le_mul_left t.natAbs hyp_le_p
    have hmul' : (t + 1).natAbs * yp = t.natAbs * yp + yp := by
      rw [ht1_abs, add_mul, one_mul]
    calc ((t + 1) * (yp : ℤ) - yq).natAbs
        ≤ (t + 1).natAbs * yp + yq.natAbs := htri
      _ = t.natAbs * yp + yp + yq.natAbs := by rw [hmul']
      _ ≤ t.natAbs * p + (p - 2) + (p - c - 1) :=
          Nat.add_le_add (Nat.add_le_add hmul hyp_le) hyq_le
      _ ≤ p + (t.natAbs * p + c) := by omega
      _ = p + b.natAbs := by rw [hbn]
  · have hbneg : b < 0 := by omega
    have htneg : t ≤ -1 := by
      have : t * (p : ℤ) = b - (c : ℤ) := by linarith
      nlinarith
    have hbn : b.natAbs = (-t - 1).natAbs * p + (p - c) := by
      have h1 : (0 : ℤ) ≤ -t - 1 := by omega
      have hnb : (-b).natAbs = b.natAbs := Int.natAbs_neg b
      have : (b.natAbs : ℤ) = (((-t - 1).natAbs * p + (p - c) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Int.natAbs_of_nonneg h1,
          ← hnb, Int.natAbs_of_nonneg (by omega : 0 ≤ -b)]
        have : ((p - c : ℕ) : ℤ) = (p : ℤ) - (c : ℤ) := by omega
        rw [this]; linarith
      omega
    have ht1_abs : (t + 1).natAbs = (-t - 1).natAbs := by omega
    have hmul : (-t - 1).natAbs * yp ≤ (-t - 1).natAbs * p :=
      Nat.mul_le_mul_left (-t - 1).natAbs hyp_le_p
    calc ((t + 1) * (yp : ℤ) - yq).natAbs
        ≤ (t + 1).natAbs * yp + yq.natAbs := htri
      _ = (-t - 1).natAbs * yp + yq.natAbs := by rw [ht1_abs]
      _ ≤ (-t - 1).natAbs * p + (p - c - 1) := Nat.add_le_add hmul hyq_le
      _ ≤ p + ((-t - 1).natAbs * p + (p - c)) := by omega
      _ = p + b.natAbs := by rw [hbn]

theorem compLookupD01Half_inBox_wide [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q k : ℕ} {rows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q k rows) {p : ℕ} (hpP : p ≤ P) (hpQ : p / 2 < k)
    (b : ℤ) :
    ∀ x ∈ (compLookupD01Half σ rows p b).1, inSlopeBox p (p + b.natAbs) x.1 = true := by
  intro x hx
  rw [compLookupD01Half] at hx
  dsimp only at hx
  split_ifs at hx with h1 h2 h2m hc hchalf
  · rw [execPure_fst] at hx; simp at hx
  · rw [execPure_fst] at hx; simp at hx
  · rw [execPure_fst] at hx
    exact compUnitSlope_inBox p (p + b.natAbs) x hx
  · rw [execPure_fst] at hx; simp at hx
  · have hp3 : 3 ≤ p := by omega
    have hnn := Int.emod_nonneg b (by omega : (p : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < (p : ℤ))
    set c : ℕ := (b % (p : ℤ)).toNat
    have hc_pos : 1 ≤ c := by omega
    have hck : c < k := by omega
    have hcell := alg2TableInv_cell hinv hck hpP
    obtain ⟨y, hy, rfl⟩ := compSlopeTwPow_mem (b / (p : ℤ)) hx
    have hy_supp : y.1 ∈ (slopeAlg2Table A σ c p).support := by
      rw [← hcell.1]
      exact compSlopeClean_mem_support hcell.2 hy
    have hbd : BoundedSlopeCoords (p - 2) (c - 1) (slopeAlg2Table A σ c p) := by
      rw [boundedSlopeCoords_iff_mem_coordSpan A, evalSlope_slopeAlg2Table hσA]
      exact discrepancy_mem_coordSpan_0_1 A p c
    have hy_bd := boundedSlopeCoords_def _ _ _ |>.mp hbd y.1 hy_supp
    obtain ⟨m, hm⟩ := Polynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hy_supp)
    have hyp_le : y.1.p.natAbs ≤ p - 2 := by have := (hy_bd m hm).1; omega
    have hyq_le : y.1.q.natAbs ≤ c - 1 := by have := (hy_bd m hm).2; omega
    have hyp_nn : 0 ≤ y.1.p := halfPlane_p_nonneg y.1
    rw [inSlopeBox_iff]
    set s' := HalfPlane.toHalfPlane y.1.p (y.1.q + b / (p : ℤ) * y.1.p)
    have hx_nn := halfPlane_p_nonneg s'
    obtain ⟨hxp_abs, hxq_abs⟩ := natAbs_toHalfPlane y.1.p (y.1.q + b / (p : ℤ) * y.1.p)
    have hb_eq : (p : ℤ) * (b / (p : ℤ)) + (c : ℤ) = b := by
      rw [show (c : ℤ) = b % (p : ℤ) from Int.toNat_of_nonneg hnn]
      exact Int.mul_ediv_add_emod b (p : ℤ)
    have hq_bound : (y.1.q + b / (p : ℤ) * y.1.p).natAbs ≤ p + b.natAbs := by
      set t : ℤ := b / (p : ℤ)
      have htri : (y.1.q + t * y.1.p).natAbs ≤ y.1.q.natAbs + t.natAbs * y.1.p.natAbs := by
        calc (y.1.q + t * y.1.p).natAbs
            ≤ y.1.q.natAbs + (t * y.1.p).natAbs := Int.natAbs_add_le _ _
          _ = y.1.q.natAbs + t.natAbs * y.1.p.natAbs := by rw [Int.natAbs_mul]
      by_cases hb0 : 0 ≤ b
      · have ht0 : 0 ≤ t := Int.ediv_nonneg hb0 (by omega)
        have hbn : b.natAbs = t.natAbs * p + c := by
          have : (b.natAbs : ℤ) = ((t.natAbs * p + c : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul, Int.natAbs_of_nonneg ht0,
              Int.natAbs_of_nonneg hb0]; linarith
          omega
        have hmul : t.natAbs * y.1.p.natAbs ≤ t.natAbs * p :=
          Nat.mul_le_mul_left t.natAbs (by omega)
        calc (y.1.q + t * y.1.p).natAbs
            ≤ y.1.q.natAbs + t.natAbs * y.1.p.natAbs := htri
          _ ≤ (c - 1) + t.natAbs * p := Nat.add_le_add hyq_le hmul
          _ ≤ p + (t.natAbs * p + c) := by omega
          _ = p + b.natAbs := by rw [hbn]
      · have hbneg : b < 0 := by omega
        have htneg : t ≤ -1 := by
          have : t * (p : ℤ) = b - (c : ℤ) := by linarith
          nlinarith
        have hbn : b.natAbs = (-t - 1).natAbs * p + (p - c) := by
          have h1 : (0 : ℤ) ≤ -t - 1 := by omega
          have hnb : (-b).natAbs = b.natAbs := Int.natAbs_neg b
          have : (b.natAbs : ℤ) = (((-t - 1).natAbs * p + (p - c) : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul, Int.natAbs_of_nonneg h1,
              ← hnb, Int.natAbs_of_nonneg (by omega : 0 ≤ -b)]
            have : ((p - c : ℕ) : ℤ) = (p : ℤ) - (c : ℤ) := by omega
            rw [this]; linarith
          omega
        have ht_abs : t.natAbs = (-t - 1).natAbs + 1 := by omega
        have hmul : (-t - 1).natAbs * y.1.p.natAbs ≤ (-t - 1).natAbs * p :=
          Nat.mul_le_mul_left (-t - 1).natAbs (by omega)
        have hmul' : t.natAbs * y.1.p.natAbs = (-t - 1).natAbs * y.1.p.natAbs + y.1.p.natAbs := by
          rw [ht_abs, add_mul, one_mul]
        calc (y.1.q + t * y.1.p).natAbs
            ≤ y.1.q.natAbs + t.natAbs * y.1.p.natAbs := htri
          _ = y.1.q.natAbs + (-t - 1).natAbs * y.1.p.natAbs + y.1.p.natAbs := by omega
          _ ≤ (c - 1) + (-t - 1).natAbs * p + (p - 2) := by gcongr
          _ ≤ p + ((-t - 1).natAbs * p + (p - c)) := by omega
          _ = p + b.natAbs := by rw [hbn]
    have hs_p : s'.p ≤ (p : ℤ) := by
      have : s'.p.natAbs ≤ p := by rw [hxp_abs]; omega
      omega
    have hs_q1 : -(p + b.natAbs : ℤ) ≤ s'.q := by
      have : s'.q.natAbs ≤ p + b.natAbs := by rw [hxq_abs]; exact hq_bound
      omega
    have hs_q2 : s'.q ≤ (p + b.natAbs : ℤ) := by
      have : s'.q.natAbs ≤ p + b.natAbs := by rw [hxq_abs]; exact hq_bound
      omega
    exact ⟨hx_nn, hs_p, hs_q1, hs_q2⟩
  · have hp3 : 3 ≤ p := by omega
    have hnn := Int.emod_nonneg b (by omega : (p : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < (p : ℤ))
    set c : ℕ := (b % (p : ℤ)).toNat
    have hc_pos : 1 ≤ p - c := by omega
    have hck : p - c < k := by omega
    have hcell := alg2TableInv_cell hinv hck hpP
    rw [execBind_fst] at hx
    obtain ⟨z, hz, rfl⟩ := compSlopeTwPow_mem (b / (p : ℤ)) hx
    obtain ⟨y, hy, rfl⟩ := compSlopeOpp_mem σ hz
    have hy_supp : y.1 ∈ (slopeAlg2Table A σ (p - c) p).support := by
      rw [← hcell.1]
      exact compSlopeClean_mem_support hcell.2 hy
    have hbd : BoundedSlopeCoords (p - 2) (p - c - 1) (slopeAlg2Table A σ (p - c) p) := by
      rw [boundedSlopeCoords_iff_mem_coordSpan A, evalSlope_slopeAlg2Table hσA]
      exact discrepancy_mem_coordSpan_0_1 A p (p - c)
    have hy_bd := boundedSlopeCoords_def _ _ _ |>.mp hbd y.1 hy_supp
    obtain ⟨m, hm⟩ := Polynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hy_supp)
    have hyp_le : y.1.p.natAbs ≤ p - 2 := by have := (hy_bd m hm).1; omega
    have hyq_le : y.1.q.natAbs ≤ p - c - 1 := by have := (hy_bd m hm).2; omega
    have hyp_nn : 0 ≤ y.1.p := halfPlane_p_nonneg y.1
    rw [inSlopeBox_iff]
    set u := HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)
    set s' := HalfPlane.toHalfPlane u.p (u.q + b / (p : ℤ) * u.p)
    have hxp_nn := halfPlane_p_nonneg s'
    obtain ⟨hxp_abs, hxq_abs⟩ := natAbs_toHalfPlane u.p (u.q + b / (p : ℤ) * u.p)
    obtain ⟨hup_abs, huq_abs⟩ := natAbs_toHalfPlane y.1.p (y.1.p - y.1.q)
    have hb_eq : (p : ℤ) * (b / (p : ℤ)) + (c : ℤ) = b := by
      rw [show (c : ℤ) = b % (p : ℤ) from Int.toNat_of_nonneg hnn]
      exact Int.mul_ediv_add_emod b (p : ℤ)
    have hu_cases : u.q + b / (p : ℤ) * u.p = (b / (p : ℤ) + 1) * y.1.p - y.1.q ∨
        u.q + b / (p : ℤ) * u.p = -((b / (p : ℤ) + 1) * y.1.p - y.1.q) := by
      rcases halfPlane_toHalfPlane_cases_cc y.1.p (y.1.p - y.1.q) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]; ring
      · right; rw [h1, h2]; ring
    have hnat_eq : (u.q + b / (p : ℤ) * u.p).natAbs =
        ((b / (p : ℤ) + 1) * y.1.p - y.1.q).natAbs := by
      rcases hu_cases with h | h <;> rw [h]
      exact Int.natAbs_neg _
    have hq_bound : ((b / (p : ℤ) + 1) * y.1.p - y.1.q).natAbs ≤ p + b.natAbs := by
      rw [← Int.natAbs_of_nonneg hyp_nn]
      exact compLookupD01Half_opp_bound p c y.1.p.natAbs y.1.q b hp3
        (by omega) (by omega) hb_eq hyp_le hyq_le
    have hs_p : s'.p ≤ (p : ℤ) := by
      have h1 : s'.p.natAbs = y.1.p.natAbs := hxp_abs.trans hup_abs
      have h2 : s'.p.natAbs ≤ p := h1 ▸ Nat.le_trans hyp_le (Nat.sub_le p 2)
      exact (Int.le_natAbs).trans (Int.ofNat_le.mpr h2)
    have hs_q_abs : s'.q.natAbs ≤ p + b.natAbs := hxq_abs ▸ hnat_eq ▸ hq_bound
    have hcast : (s'.q.natAbs : ℤ) ≤ (p : ℤ) + (b.natAbs : ℤ) := by exact_mod_cast hs_q_abs
    have hs_q1 : -(p + b.natAbs : ℤ) ≤ s'.q := by
      rcases Int.natAbs_eq s'.q with h | h <;> linarith
    have hs_q2 : s'.q ≤ (p + b.natAbs : ℤ) := by
      rcases Int.natAbs_eq s'.q with h | h <;> linarith
    exact ⟨hxp_nn, hs_p, hs_q1, hs_q2⟩

/-- Single step `(n, m)` of the computable Algorithm 2 inner row loop, building row `n` up to
column `P` with box deduplication `[0, P] × [-Q, Q]`. -/
def execAlg2RowStep [DecidableEq R] (A : Rˣ) (σ : R →+* R) (P Q n : ℕ)
    (prevRows : Array (Array (CompSlope R)))
    (st : Array (CompSlope R) × CompSlope R × CompSlope R) (m : ℕ) :
    ExecM (Array (CompSlope R) × CompSlope R × CompSlope R) :=
  if m ≤ 1 then do
    tickCost 1 1
    pure (st.1.push [], [], [])
  else if m = 2 then do
    let v2 : CompSlope R := if n % 2 = 0 then [] else compUnitSlope
    tickCost 1 (v2.length + 1)
    pure (st.1.push v2, v2, [])
  else if m < n then do
    let v ← compLookupD01FromRows prevRows m n
    tickSpace (v.length + 1)
    pure (st.1.push v, v, st.2.1)
  else if m = n then do
    tickCost 1 1
    pure (st.1.push [], [], st.2.1)
  else if m = n + 1 then do
    let raw ←
      if n = 1 then pure compUnitSlope
      else compSlopeOpp σ (getAlg2Cell prevRows 1 (n + 1))
    let v ← dedupSlopeBox P Q raw
    pure (st.1.push v, v, st.2.1)
  else do
    let p : ℕ := m - 1
    let pZ : ℤ := (p : ℤ)
    let nZ : ℤ := (n : ℤ)
    let m1 ← compMulLeft10 A prevRows st.2.1
    let t1 ← compSlopeCSmul (A ^ (-nZ) : Rˣ).val m1
    let t2 ← compSlopeCSmul (-(A ^ (-2 * nZ) : Rˣ).val) st.2.2
    let l3 ← compLookupD10FromRows prevRows pZ (nZ - 1)
    let t3 ← compSlopeCSmul (A ^ (-pZ - nZ) : Rˣ).val l3
    let d10pn ← compLookupD10FromRows prevRows pZ nZ
    let m4 ← compMulRight01Row A σ prevRows d10pn
    let t4 ← compSlopeCSmul (-(A ^ (-nZ) : Rˣ).val) m4
    let l5 ← compLookupExtraPlus1 σ prevRows p n
    let t5 ← compSlopeCSmul (A ^ (pZ - nZ) : Rˣ).val l5
    let v ← dedupSlopeBox P Q (t1 ++ t2 ++ t3 ++ t4 ++ t5)
    pure (st.1.push v, v, st.2.1)

/-- Build row `n` (`0 ≤ m ≤ P`) of the computable Algorithm 2 table from previous rows `< n`. -/
def execAlg2Row [DecidableEq R] (A : Rˣ) (σ : R →+* R) (P Q n : ℕ)
    (prevRows : Array (Array (CompSlope R))) : ExecM (Array (CompSlope R)) :=
  if n = 0 then do
    tickCost (P + 1) (P + 1)
    pure (Array.replicate (P + 1) [])
  else do
    let res ← (List.range (P + 1)).foldlM
      (fun st m ↦ execAlg2RowStep A σ P Q n prevRows st m) (#[], [], [])
    pure res.1

/-- Build the full computable Algorithm 2 DP table over `0 ≤ n ≤ Q`, `0 ≤ m ≤ P`. -/
def execAlg2Table [DecidableEq R] (A : Rˣ) (σ : R →+* R) (P Q : ℕ) :
    ExecM (Array (Array (CompSlope R))) :=
  (List.range (Q + 1)).foldlM (fun rows n ↦ do
    let r ← execAlg2Row A σ P Q n rows
    pure (rows.push r)) #[]

/-- Computable Algorithm 2 computing $D\binom{p\ 0}{q\ 1}$ in `CompSlope R` (cleaned in
`[0, p] × [-q, q]`). -/
def execAlg2Discrepancy [DecidableEq R] (A : Rˣ) (σ : R →+* R) (p q : ℕ) :
    ExecM (CompSlope R) :=
  if q = 0 ∨ p ≤ 1 then do
    tickCost 1 1
    pure []
  else if q ≤ p / 2 then do
    let tab ← execAlg2Table A σ (max p (q + 2)) q
    pure (getAlg2Cell tab q p)
  else do
    let tab ← execAlg2Table A σ (max p (p / 2 + 2)) (p / 2)
    let raw ← compLookupD01Half σ tab p q
    dedupSlopeBox p (p + q) raw

private lemma compMulRight01Row_spec [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q n : ℕ} {prevRows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q n prevRows) (hn1 : 1 ≤ n) (hnQ : n ≤ Q) (_hQP : Q ≤ P)
    {m : ℕ} (hm3 : 3 ≤ m) (hmP : m ≤ P) {u : CompSlope R}
    (hu_clean : CompSlopeClean P Q u)
    (hu_bd : BoundedSlopeCoords (m - 2) (n - 2) (compSlopeToCoords u)) :
    let B := (P + 1) * (2 * Q + 1)
    (∀ x ∈ (compMulRight01Row A σ prevRows u).1, inSlopeBox P Q x.1 = true) ∧
      (compMulRight01Row A σ prevRows u).1.length ≤ B * (B + 2) ∧
      (compMulRight01Row A σ prevRows u).2.ops ≤ B * (5 * B + 13) ∧
      (compMulRight01Row A σ prevRows u).2.space = 0 := by
  intro B
  have hB : 1 ≤ B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  set f : HalfPlane → ExecM (CompSlope R) := fun s ↦
    if s = HalfPlane.zero then pure (compSlopeOfCurve 0 1)
    else do
      let a := s.p; let b := s.q
      let dCoords ←
        if 0 ≤ b then compLookupD01FromRows prevRows a.natAbs b
        else do
          let base ← compLookupD01FromRows prevRows a.natAbs (-b)
          compSlopeRefl σ base
      let t1 ← compSlopeCSmul (A ^ a : Rˣ).val (compSlopeOfCurve a (b + 1))
      let t2 ← compSlopeCSmul (A ^ (-a) : Rˣ).val (compSlopeOfCurve a (b - 1))
      let t3 ← compSlopeMulEta dCoords
      pure (t1 ++ t2 ++ t3)
  have hf_term : ∀ x ∈ u,
      (f x.1).1.length ≤ B + 2 ∧ (f x.1).2.ops ≤ 4 * B + 10 ∧ (f x.1).2.space = 0 ∧
        ∀ y ∈ (f x.1).1, inSlopeBox P Q y.1 = true := by
    intro x hx
    have hx_box := (inSlopeBox_iff _ _ _).mp
      (compSlopeClean_boundedSlopeCoords hu_clean hu_bd x hx).1
    have hx_p : x.1.p.natAbs ≤ m - 2 := by omega
    have hx_q : x.1.q.natAbs ≤ n - 2 := by omega
    dsimp only [f]
    by_cases hs0 : x.1 = HalfPlane.zero
    · rw [ite_eq_left hs0]
      simp only [execPure_fst, execPure_ops, execPure_space, compSlopeOfCurve_length]
      refine ⟨by omega, by omega, trivial, fun y hy ↦ ?_⟩
      rw [compSlopeOfCurve_mem 0 1 hy, inSlopeBox_iff]
      obtain ⟨h1, h2⟩ := natAbs_toHalfPlane 0 1
      have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane 0 1)
      omega
    · rw [ite_eq_right hs0]
      have hterm_tail : ∀ (dM : ExecM (CompSlope R)),
          dM.1.length ≤ B → dM.2.ops ≤ 3 * B + 3 → dM.2.space = 0 →
          (∀ y ∈ dM.1, inSlopeBox P Q y.1 = true) →
          (do
            let dCoords ← dM
            let t1 ← compSlopeCSmul (A ^ x.1.p : Rˣ).val (compSlopeOfCurve x.1.p (x.1.q + 1))
            let t2 ← compSlopeCSmul (A ^ (-x.1.p) : Rˣ).val (compSlopeOfCurve x.1.p (x.1.q - 1))
            let t3 ← compSlopeMulEta dCoords
            pure (t1 ++ t2 ++ t3)).1.length ≤ B + 2 ∧
          (do
            let dCoords ← dM
            let t1 ← compSlopeCSmul (A ^ x.1.p : Rˣ).val (compSlopeOfCurve x.1.p (x.1.q + 1))
            let t2 ← compSlopeCSmul (A ^ (-x.1.p) : Rˣ).val (compSlopeOfCurve x.1.p (x.1.q - 1))
            let t3 ← compSlopeMulEta dCoords
            pure (t1 ++ t2 ++ t3)).2.ops ≤ 4 * B + 10 ∧
          (do
            let dCoords ← dM
            let t1 ← compSlopeCSmul (A ^ x.1.p : Rˣ).val (compSlopeOfCurve x.1.p (x.1.q + 1))
            let t2 ← compSlopeCSmul (A ^ (-x.1.p) : Rˣ).val (compSlopeOfCurve x.1.p (x.1.q - 1))
            let t3 ← compSlopeMulEta dCoords
            pure (t1 ++ t2 ++ t3)).2.space = 0 ∧
          ∀ y ∈ (do
            let dCoords ← dM
            let t1 ← compSlopeCSmul (A ^ x.1.p : Rˣ).val (compSlopeOfCurve x.1.p (x.1.q + 1))
            let t2 ← compSlopeCSmul (A ^ (-x.1.p) : Rˣ).val (compSlopeOfCurve x.1.p (x.1.q - 1))
            let t3 ← compSlopeMulEta dCoords
            pure (t1 ++ t2 ++ t3)).1, inSlopeBox P Q y.1 = true := by
        intro dM hd_l hd_o hd_s hd_in
        have ht1_len := (compSlopeCSmul_length_le (A ^ x.1.p : Rˣ).val
          (compSlopeOfCurve (R := R) x.1.p (x.1.q + 1))).trans (by rw [compSlopeOfCurve_length])
        have ht2_len := (compSlopeCSmul_length_le (A ^ (-x.1.p) : Rˣ).val
          (compSlopeOfCurve (R := R) x.1.p (x.1.q - 1))).trans (by rw [compSlopeOfCurve_length])
        have ht1_ops : (compSlopeCSmul (A ^ x.1.p : Rˣ).val
            (compSlopeOfCurve (R := R) x.1.p (x.1.q + 1))).2.ops = 2 := by
          rw [compSlopeCSmul_ops, compSlopeOfCurve_length]
        have ht2_ops : (compSlopeCSmul (A ^ (-x.1.p) : Rˣ).val
            (compSlopeOfCurve (R := R) x.1.p (x.1.q - 1))).2.ops = 2 := by
          rw [compSlopeCSmul_ops, compSlopeOfCurve_length]
        simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
          execPure_space, compSlopeCSmul_space, compSlopeMulEta_space, compSlopeMulEta_length,
          compSlopeMulEta_ops, List.length_append, add_zero]
        refine ⟨by omega, by omega, by simp [hd_s], fun y hy ↦ ?_⟩
        simp only [List.mem_append] at hy
        rcases hy with (hy | hy) | hy
        · obtain ⟨z, hz, hyz⟩ := compSlopeCSmul_mem_fst _ hy
          rw [hyz, compSlopeOfCurve_mem _ _ hz, inSlopeBox_iff]
          obtain ⟨h1, h2⟩ := natAbs_toHalfPlane x.1.p (x.1.q + 1)
          have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane x.1.p (x.1.q + 1))
          omega
        · obtain ⟨z, hz, hyz⟩ := compSlopeCSmul_mem_fst _ hy
          rw [hyz, compSlopeOfCurve_mem _ _ hz, inSlopeBox_iff]
          obtain ⟨h1, h2⟩ := natAbs_toHalfPlane x.1.p (x.1.q - 1)
          have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane x.1.p (x.1.q - 1))
          omega
        · obtain ⟨z, hz, hyz⟩ := compSlopeMulEta_mem_fst hy
          rw [hyz]
          exact hd_in z hz
      by_cases hqb : 0 ≤ x.1.q
      · rw [ite_eq_left hqb]
        have hc := compLookupD01FromRows_clean hσA hinv (a := x.1.p.natAbs) (b := x.1.q)
          (by omega) hqb (by omega) (Or.inr (by omega))
        have hp := compLookupD01FromRows_props prevRows x.1.p.natAbs x.1.q B hB
          (fun _ _ ↦ compSlopeClean_length_le
            ((alg2TableInv_cell hinv (by
              by_cases hlt : x.1.q < (x.1.p.natAbs : ℤ)
              · rw [Int.emod_eq_of_lt hqb hlt]; omega
              · have := Int.emod_lt_of_pos x.1.q (by omega : (0 : ℤ) < (x.1.p.natAbs : ℤ))
                have := Int.emod_nonneg x.1.q (by omega : (x.1.p.natAbs : ℤ) ≠ 0)
                omega) (by omega)).2))
        exact hterm_tail _ hp.1 (by omega) hp.2.2 (compSlopeClean_inBox hc.1)
      · rw [ite_eq_right hqb]
        have hc := compLookupD01FromRows_clean hσA hinv (a := x.1.p.natAbs) (b := -x.1.q)
          (by omega) (by omega) (by omega) (Or.inr (by omega))
        have hp := compLookupD01FromRows_props prevRows x.1.p.natAbs (-x.1.q) B hB
          (fun _ _ ↦ compSlopeClean_length_le
            ((alg2TableInv_cell hinv (by
              by_cases hlt : -x.1.q < (x.1.p.natAbs : ℤ)
              · rw [Int.emod_eq_of_lt (by omega) hlt]; omega
              · have := Int.emod_lt_of_pos (-x.1.q) (by omega : (0 : ℤ) < (x.1.p.natAbs : ℤ))
                have := Int.emod_nonneg (-x.1.q) (by omega : (x.1.p.natAbs : ℤ) ≠ 0)
                omega) (by omega)).2))
        have htail := hterm_tail (do
          let base ← compLookupD01FromRows prevRows x.1.p.natAbs (-x.1.q)
          compSlopeRefl σ base) ?_ ?_ ?_ ?_
        · have heq :
              (do
                let base ← compLookupD01FromRows prevRows x.1.p.natAbs (-x.1.q)
                let dCoords ← compSlopeRefl σ base
                let t1 ← compSlopeCSmul (A ^ x.1.p : Rˣ).val
                  (compSlopeOfCurve x.1.p (x.1.q + 1))
                let t2 ← compSlopeCSmul (A ^ (-x.1.p) : Rˣ).val
                  (compSlopeOfCurve x.1.p (x.1.q - 1))
                let t3 ← compSlopeMulEta dCoords
                pure (t1 ++ t2 ++ t3)) =
              (do
                let dCoords ← (do
                  let base ← compLookupD01FromRows prevRows x.1.p.natAbs (-x.1.q)
                  compSlopeRefl σ base)
                let t1 ← compSlopeCSmul (A ^ x.1.p : Rˣ).val
                  (compSlopeOfCurve x.1.p (x.1.q + 1))
                let t2 ← compSlopeCSmul (A ^ (-x.1.p) : Rˣ).val
                  (compSlopeOfCurve x.1.p (x.1.q - 1))
                let t3 ← compSlopeMulEta dCoords
                pure (t1 ++ t2 ++ t3)) := by
            refine Prod.ext (by simp only [execBind_fst, execPure_fst]) (ExecCost.ext ?_ ?_)
            · simp only [execBind_ops, execBind_fst, execPure_ops]; omega
            · simp only [execBind_space, execBind_fst, execPure_space]; omega
          rw [heq]
          exact htail
        · rw [execBind_fst, compSlopeRefl_length]; exact hp.1
        · rw [execBind_ops, compSlopeRefl_ops]; omega
        · rw [execBind_space, compSlopeRefl_space, hp.2.2]
        · intro z hz
          rw [execBind_fst] at hz
          obtain ⟨w, hw, hzw⟩ := compSlopeRefl_mem_fst σ hz
          have hw_in := (inSlopeBox_iff _ _ _).mp (compSlopeClean_inBox hc.1 w hw)
          obtain ⟨h1, h2⟩ := natAbs_toHalfPlane w.1.p (-w.1.q)
          rw [inSlopeBox_iff, hzw]
          have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane w.1.p (-w.1.q))
          omega
  have hf_sub : ∀ x ∈ u, (f x.1).1.length ≤ B + 2 ∧ (f x.1).2.ops ≤ 4 * B + 10 ∧
      (f x.1).2.space = 0 := fun x hx ↦ ⟨(hf_term x hx).1, (hf_term x hx).2.1, (hf_term x hx).2.2.1⟩
  have hsum := compSlopeSumScaled_props u f (B + 2) (4 * B + 10) hf_sub
  have hu_len : u.length ≤ B := compSlopeClean_length_le hu_clean
  rw [compMulRight01Row_eq]
  refine ⟨fun y hy ↦ ?_, hsum.1.trans (Nat.mul_le_mul_right (B + 2) hu_len),
    hsum.2.1.trans (by
      calc u.length * (4 * B + 10 + (B + 2) + 1)
          = u.length * (5 * B + 13) := by ring
        _ ≤ B * (5 * B + 13) := Nat.mul_le_mul_right _ hu_len),
    hsum.2.2.1⟩
  obtain ⟨x, hx, z, hz, hyz⟩ := hsum.2.2.2 y hy
  have hz_in := (hf_term x hx).2.2.2 z hz
  rw [inSlopeBox_iff] at hz_in ⊢
  rw [hyz]; exact hz_in

private lemma execAlg2RowStep_spec [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q n : ℕ} {prevRows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q n prevRows) (hn1 : 1 ≤ n) (hnQ : n ≤ Q) (hn1P : n + 1 ≤ P)
    (hQP1 : Q + 1 ≤ P)
    {st : Array (CompSlope R) × CompSlope R × CompSlope R} {m : ℕ} (hmP : m ≤ P)
    (hsz : st.1.size = m)
    (hst : ∀ j (hj : j < st.1.size),
      compSlopeToCoords (st.1[j]'hj) = slopeAlg2Table A σ n j ∧
        CompSlopeClean P Q (st.1[j]'hj))
    (hst1 : m ≥ 2 → compSlopeToCoords st.2.1 = slopeAlg2Table A σ n (m - 1) ∧
      CompSlopeClean P Q st.2.1)
    (hst2 : m ≥ 3 → compSlopeToCoords st.2.2 = slopeAlg2Table A σ n (m - 2) ∧
      CompSlopeClean P Q st.2.2) :
    let B := (P + 1) * (2 * Q + 1)
    let res := execAlg2RowStep A σ P Q n prevRows st m
    res.1.1.size = m + 1 ∧
      (∀ j (hj : j < res.1.1.size),
        compSlopeToCoords (res.1.1[j]'hj) = slopeAlg2Table A σ n j ∧
          CompSlopeClean P Q (res.1.1[j]'hj)) ∧
      (m + 1 ≥ 2 → compSlopeToCoords res.1.2.1 = slopeAlg2Table A σ n m ∧
        CompSlopeClean P Q res.1.2.1) ∧
      (m + 1 ≥ 3 → compSlopeToCoords res.1.2.2 = slopeAlg2Table A σ n (m - 1) ∧
        CompSlopeClean P Q res.1.2.2) ∧
      res.2.ops ≤ 71 * B ^ 2 ∧
      res.2.space ≤ 2 * B := by
  intro B res
  have hB : 1 ≤ B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hQP : Q ≤ P := by omega
  have push_ok : ∀ (v : CompSlope R),
      compSlopeToCoords v = slopeAlg2Table A σ n m → CompSlopeClean P Q v →
      (st.1.push v).size = m + 1 ∧
        ∀ j (hj : j < (st.1.push v).size),
          compSlopeToCoords ((st.1.push v)[j]'hj) = slopeAlg2Table A σ n j ∧
            CompSlopeClean P Q ((st.1.push v)[j]'hj) := by
    intro v hv hc
    refine ⟨by simp [hsz], fun j hj ↦ ?_⟩
    rw [Array.size_push] at hj
    by_cases hjm : j < st.1.size
    · rw [Array.getElem_push_lt hjm]; exact hst j hjm
    · have hjeq : j = st.1.size := by omega
      simp only [hjeq, Array.getElem_push_eq]
      exact ⟨hsz ▸ hv, hc⟩
  have heval_step : ∀ (v : CompSlope R),
      evalSlope A (compSlopeToCoords v) = discrepancy A m n 0 1 →
      compSlopeToCoords v = slopeAlg2Table A σ n m := by
    intro v hv
    apply evalSlope_injective A
    rw [hv, evalSlope_slopeAlg2Table hσA]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  dsimp only [res]
  rw [execAlg2RowStep]
  by_cases hm1 : m ≤ 1
  · rw [ite_eq_left hm1]
    simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, tickCost_ops,
      execBind_space, execPure_space, tickCost_space, add_zero]
    have hv : compSlopeToCoords ([] : CompSlope R) = slopeAlg2Table A σ (n' + 1) m :=
      heval_step [] (by simp [discrepancy_eq_zero_of_le_one_left (by omega)])
    obtain ⟨hsza, ha⟩ := push_ok [] hv (compSlopeClean_nil P Q)
    refine ⟨hsza, ha, fun _ ↦ ⟨hv, compSlopeClean_nil P Q⟩,
      fun h3 ↦ False.elim (by omega), by nlinarith, by omega⟩
  · rw [ite_eq_right hm1]
    by_cases hm2 : m = 2
    · rw [ite_eq_left hm2]
      simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, tickCost_ops,
        execBind_space, execPure_space, tickCost_space, add_zero]
      subst hm2
      set v2 : CompSlope R := if (n' + 1) % 2 = 0 then [] else compUnitSlope
      have hv2_eval : evalSlope A (compSlopeToCoords v2) = discrepancy A 2 (n' + 1) 0 1 := by
        dsimp [v2]; split_ifs with hpar
        · rw [compSlopeToCoords_nil, evalSlope_zero, discrepancy_2_p_eq_zero (by omega)]
        · rw [compSlopeToCoords_unitSlope, evalSlope_single_C, mtBasisElem_zero_slope,
            pow_zero, one_smul, discrepancy_2_p_eq_one (by omega)]
      have hv2 := heval_step v2 hv2_eval
      have hv2_clean : CompSlopeClean P Q v2 := by
        dsimp [v2]; split_ifs
        · exact compSlopeClean_nil P Q
        · exact compUnitSlope_clean P Q
      obtain ⟨hsza, ha⟩ := push_ok v2 hv2 hv2_clean
      have hlen2 : v2.length ≤ 1 := by
        dsimp [v2]; split_ifs
        · simp
        · exact compUnitSlope_length_le
      have hv1 : compSlopeToCoords ([] : CompSlope R) = slopeAlg2Table A σ (n' + 1) 1 := by
        apply evalSlope_injective A
        rw [compSlopeToCoords_nil, evalSlope_zero, evalSlope_slopeAlg2Table hσA,
          Nat.cast_one, discrepancy_one_left]
      refine ⟨hsza, ha, fun _ ↦ ⟨hv2, hv2_clean⟩,
        fun _ ↦ ⟨hv1, compSlopeClean_nil P Q⟩, by nlinarith, by omega⟩
    · rw [ite_eq_right hm2]
      by_cases hmn_lt : m < n' + 1
      · rw [ite_eq_left hmn_lt]
        simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, tickSpace_ops,
          execBind_space, execPure_space, tickSpace_space, add_zero]
        have hm3 : 3 ≤ m := by omega
        have hev_01 : evalSlope A
            (compSlopeToCoords (compLookupD01FromRows prevRows m ((n' + 1 : ℕ) : ℤ)).1) =
            discrepancy A m (n' + 1) 0 1 := by
          apply evalSlope_compLookupD01FromRows
          intro _ hc
          have hc_lt : (((n' + 1 : ℕ) : ℤ) % (m : ℤ)).toNat < n' + 1 := by
            have := Int.emod_lt_of_pos ((n' + 1 : ℕ) : ℤ) (by omega : (0 : ℤ) < (m : ℤ))
            have := Int.emod_nonneg ((n' + 1 : ℕ) : ℤ) (by omega : (m : ℤ) ≠ 0)
            omega
          rw [(alg2TableInv_cell hinv hc_lt hmP).1, evalSlope_slopeAlg2Table hσA,
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
        have h01 := (compLookupD01FromRows_clean hσA hinv (a := m) (b := ((n' + 1 : ℕ) : ℤ))
          hmP (by omega) (by omega) (Or.inl (by omega))).1
        have h01p := compLookupD01FromRows_props prevRows m ((n' + 1 : ℕ) : ℤ) B hB
          (fun _ _ ↦ compSlopeClean_length_le ((alg2TableInv_cell hinv (by
            have := Int.emod_lt_of_pos ((n' + 1 : ℕ) : ℤ) (by omega : (0 : ℤ) < (m : ℤ))
            have := Int.emod_nonneg ((n' + 1 : ℕ) : ℤ) (by omega : (m : ℤ) ≠ 0)
            omega) hmP).2))
        have hv := heval_step _ hev_01
        obtain ⟨hsza, ha⟩ := push_ok _ hv h01
        refine ⟨hsza, ha, fun _ ↦ ⟨hv, h01⟩,
          fun _ ↦ by have := hst1 (by omega); exact ⟨this.1, this.2⟩,
          by nlinarith, by omega⟩
      · rw [ite_eq_right hmn_lt]
        by_cases hmn_eq : m = n' + 1
        · rw [ite_eq_left hmn_eq]
          simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, tickCost_ops,
            execBind_space, execPure_space, tickCost_space, add_zero]
          subst hmn_eq
          have hdiscr_self :
              discrepancy (R := R) A ((n' + 1 : ℕ) : ℤ) ((n' + 1 : ℕ) : ℤ) 0 1 = 0 := by
            have htw := tw_discrepancy (R := R) A (n' + 1) 0
            rw [add_zero, discrepancy_p_0_0_1, map_zero] at htw
            exact htw.symm
          have hv : compSlopeToCoords ([] : CompSlope R) = slopeAlg2Table A σ (n' + 1) (n' + 1) :=
            heval_step [] (by
              rw [compSlopeToCoords_nil, evalSlope_zero]
              simpa using hdiscr_self.symm)
          obtain ⟨hsza, ha⟩ := push_ok [] hv (compSlopeClean_nil P Q)
          refine ⟨hsza, ha, fun _ ↦ ⟨hv, compSlopeClean_nil P Q⟩,
            fun _ ↦ by have := hst1 (by omega); exact ⟨this.1, this.2⟩,
            by nlinarith, by omega⟩
        · rw [ite_eq_right hmn_eq]
          by_cases hmn_plus1 : m = n' + 1 + 1
          · rw [ite_eq_left hmn_plus1]
            subst hmn_plus1
            set rawM :=
              if n' + 1 = 1 then pure (compUnitSlope (R := R))
              else compSlopeOpp σ (getAlg2Cell prevRows 1 (n' + 1 + 1))
            have hraw_box : (∀ x ∈ rawM.1, inSlopeBox P Q x.1 = true) ∧ rawM.1.length ≤ B ∧
                rawM.2.ops ≤ B + 1 ∧ rawM.2.space = 0 := by
              dsimp [rawM]
              by_cases hn1eq : n' + 1 = 1
              · rw [ite_eq_left hn1eq]
                simp only [execPure_fst, execPure_ops, execPure_space]
                exact ⟨compUnitSlope_inBox P Q, compUnitSlope_length_le.trans hB, by omega, trivial⟩
              · rw [ite_eq_right hn1eq]
                have hu := alg2TableInv_cell hinv (c := 1) (m := n' + 1 + 1) (by omega) hmP
                have hu_bd : BoundedSlopeCoords (n' + 1 - 1) 0
                    (compSlopeToCoords (getAlg2Cell prevRows 1 (n' + 1 + 1))) := by
                  rw [boundedSlopeCoords_iff_mem_coordSpan A, hu.1, evalSlope_slopeAlg2Table hσA]
                  simpa using discrepancy_mem_coordSpan_0_1 (R := R) A (n' + 1 + 1) 1
                refine ⟨fun x hx ↦ ?_,
                  (compSlopeOpp_length _ _).le.trans (compSlopeClean_length_le hu.2),
                  by rw [compSlopeOpp_ops]
                     exact Nat.add_le_add_right (compSlopeClean_length_le hu.2) 1,
                  compSlopeOpp_space _ _⟩
                obtain ⟨y, hy, rfl⟩ := compSlopeOpp_mem σ hx
                have hy_box := (inSlopeBox_iff _ _ _).mp
                  (compSlopeClean_boundedSlopeCoords hu.2 hu_bd y hy).1
                obtain ⟨hxp_abs, hxq_abs⟩ := natAbs_toHalfPlane y.1.p (y.1.p - y.1.q)
                set z := HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q)
                have hz_p : z.p ≤ (P : ℤ) := by
                  have : z.p.natAbs ≤ P := by rw [hxp_abs]; omega
                  omega
                have hz_q1 : -(Q : ℤ) ≤ z.q := by
                  have : z.q.natAbs ≤ Q := by rw [hxq_abs]; omega
                  omega
                have hz_q2 : z.q ≤ (Q : ℤ) := by
                  have : z.q.natAbs ≤ Q := by rw [hxq_abs]; omega
                  omega
                rw [inSlopeBox_iff]
                exact ⟨halfPlane_p_nonneg z, hz_p, hz_q1, hz_q2⟩
            obtain ⟨hraw_in, hraw_len, hraw_ops, hraw_sp⟩ := hraw_box
            have hclean := compSlopeClean_dedup hraw_in
            have heval_raw : evalSlope A (compSlopeToCoords rawM.1) =
                discrepancy A ((n' + 1 + 1 : ℕ) : ℤ) (n' + 1 : ℤ) 0 1 := by
              dsimp [rawM]
              by_cases hn1eq : n' + 1 = 1
              · rw [ite_eq_left hn1eq, execPure_fst, compSlopeToCoords_unitSlope,
                  evalSlope_single_C, mtBasisElem_zero_slope, pow_zero, one_smul,
                  show (↑n' + 1 + 1 : ℤ) = 2 by omega,
                  show (↑n' + 1 : ℤ) = 1 by omega]
                exact (discrepancy_2_p_eq_one (by decide)).symm
              · rw [ite_eq_right hn1eq, compSlopeToCoords_opp_uncond, evalSlope_slopeOpp σ hσA,
                  (alg2TableInv_cell hinv (c := 1) (m := n' + 1 + 1) (by omega) hmP).1,
                  evalSlope_slopeAlg2Table hσA, opp_discrepancy σ hσA]
                congr 1; omega
            have hv := heval_step (dedupSlopeBox P Q rawM.1).1 (by
              rw [compSlopeToCoords_dedupSlopeBox]
              simpa only [show ((n' + 1 : ℕ) : ℤ) = (↑n' + 1 : ℤ) by push_cast; ring]
                using heval_raw)
            obtain ⟨hsza, ha⟩ := push_ok _ hv hclean
            have hstep_ops :
                (dedupSlopeBox P Q rawM.1).2.ops ≤ rawM.1.length + B + 1 := by
              rw [dedupSlopeBox_ops]
            have hstep_sp : (dedupSlopeBox P Q rawM.1).2.space = B + 1 :=
              dedupSlopeBox_space P Q rawM.1
            have hstep_eq :
                (do let raw ← rawM; let v ← dedupSlopeBox P Q raw;
                    pure (st.1.push v, v, st.2.1)) =
                  (if n' + 1 = 1 then do
                      let raw ← pure compUnitSlope
                      let v ← dedupSlopeBox P Q raw
                      pure (st.1.push v, v, st.2.1)
                   else do
                      let raw ← compSlopeOpp σ (getAlg2Cell prevRows 1 (n' + 1 + 1))
                      let v ← dedupSlopeBox P Q raw
                      pure (st.1.push v, v, st.2.1)) := by
              dsimp only [rawM]
              split_ifs <;> rfl
            rw [← hstep_eq]
            simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
              execPure_space, add_zero]
            refine ⟨hsza, ha, fun _ ↦ ⟨hv, hclean⟩,
              fun _ ↦ by have := hst1 (by omega); exact ⟨this.1, this.2⟩, ?_, ?_⟩
            · have hle : rawM.2.ops + (dedupSlopeBox P Q rawM.1).2.ops ≤ 3 * B + 2 := by omega
              nlinarith only [hB, hle]
            · omega
          · rw [ite_eq_right hmn_plus1]
            set p : ℕ := m - 1
            set pZ : ℤ := (p : ℤ)
            set nZ : ℤ := ((n' + 1 : ℕ) : ℤ)
            have hm_ge_3 : 3 ≤ m := by omega
            have hB12 : 12 ≤ B := by
              have hP3 : 4 ≤ P + 1 := by omega
              have hQ3 : 3 ≤ 2 * Q + 1 := by omega
              exact (by decide : 12 ≤ 4 * 3).trans (Nat.mul_le_mul hP3 hQ3)
            obtain ⟨hst1_eq, hst1_clean⟩ := hst1 (by omega)
            obtain ⟨hst2_eq, hst2_clean⟩ := hst2 hm_ge_3
            have hst1_bd : BoundedSlopeCoords (m - 3) (n' + 1 - 1) (compSlopeToCoords st.2.1) := by
              rw [boundedSlopeCoords_iff_mem_coordSpan A, hst1_eq, evalSlope_slopeAlg2Table hσA]
              simpa [show m - 1 - 2 = m - 3 by omega] using
                discrepancy_mem_coordSpan_0_1 (R := R) A (m - 1) (n' + 1)
            have hm1_spec := compMulLeft10_spec hσA hinv hn1 hnQ hQP hm_ge_3 hmP
              hst1_clean hst1_bd
            have hl3 := compLookupD10FromRows_clean hσA hinv (a := pZ) (b := nZ - 1)
              (by simp [pZ]) (by simp [pZ]; omega) (by simp [nZ]) hnQ hQP
            have hl3p := compLookupD10FromRows_props prevRows pZ (nZ - 1) B hB
              (fun c m' hc1 hcm hm_eq ↦ compSlopeClean_length_le
                ((alg2TableInv_cell hinv (by simp [nZ] at hcm; omega)
                  (by subst hm_eq; simp [nZ]; omega)).2))
            have hd10 := compLookupD10FromRows_clean hσA hinv (a := pZ) (b := nZ)
              (by simp [pZ]) (by simp [pZ]; omega) (by simp [nZ]; omega) hnQ hQP
            have hd10p := compLookupD10FromRows_props prevRows pZ nZ B hB
              (fun c m' hc1 hcm hm_eq ↦ compSlopeClean_length_le
                ((alg2TableInv_cell hinv (by simp [nZ] at hcm; omega)
                  (by subst hm_eq; simp [nZ]; omega)).2))
            have hd10_bd : BoundedSlopeCoords (m - 2) (n' + 1 - 2)
                (compSlopeToCoords (compLookupD10FromRows prevRows pZ nZ).1) := by
              rw [boundedSlopeCoords_iff_mem_coordSpan A, hd10.2.2, discrepancy_1_0_p_q_eq_rev,
                rev_def]
              exact coordSpan_mono A (by simp [pZ]; omega) (by simp [nZ]; omega)
                (revEquiv_mem_coordSpan A (discrepancy_mem_coordSpan_int A nZ pZ 1))
            have hm4_spec := compMulRight01Row_spec hσA hinv hn1 hnQ hQP hm_ge_3 hmP
              hd10.1 hd10_bd
            have hl5_in := compLookupExtraPlus1_inBox hσA hinv hn1 hnQ hn1P (p := p) (by omega)
            have hl5_props := compLookupExtraPlus1_props σ prevRows p (n' + 1) B hB hn1
              (fun c _ hcn ↦ compSlopeClean_length_le ((alg2TableInv_cell hinv hcn hn1P).2))
            set m1 := compMulLeft10 A prevRows st.2.1
            set t1 := compSlopeCSmul (A ^ (-nZ) : Rˣ).val m1.1
            set t2 := compSlopeCSmul (-(A ^ (-2 * nZ) : Rˣ).val) st.2.2
            set l3 := compLookupD10FromRows prevRows pZ (nZ - 1)
            set t3 := compSlopeCSmul (A ^ (-pZ - nZ) : Rˣ).val l3.1
            set d10pn := compLookupD10FromRows prevRows pZ nZ
            set m4 := compMulRight01Row A σ prevRows d10pn.1
            set t4 := compSlopeCSmul (-(A ^ (-nZ) : Rˣ).val) m4.1
            set l5 := compLookupExtraPlus1 σ prevRows p (n' + 1)
            set t5 := compSlopeCSmul (A ^ (pZ - nZ) : Rˣ).val l5.1
            have hcat_in : ∀ x ∈ (t1.1 ++ t2.1 ++ t3.1 ++ t4.1 ++ t5.1),
                inSlopeBox P Q x.1 = true := by
              intro x hx
              simp only [List.mem_append] at hx
              rcases hx with (((hx1 | hx2) | hx3) | hx4) | hx5
              · exact compSlopeCSmul_inBox _ hm1_spec.1 x hx1
              · exact compSlopeCSmul_inBox _ (compSlopeClean_inBox hst2_clean) x hx2
              · exact compSlopeCSmul_inBox _ (compSlopeClean_inBox hl3.1) x hx3
              · exact compSlopeCSmul_inBox _ hm4_spec.1 x hx4
              · exact compSlopeCSmul_inBox _ hl5_in x hx5
            have hclean := compSlopeClean_dedup hcat_in
            have heval_sum :
                evalSlope A (compSlopeToCoords (t1.1 ++ t2.1 ++ t3.1 ++ t4.1 ++ t5.1)) =
                discrepancy A m (n' + 1) 0 1 := by
              have hm_eq : m = p + 1 := by omega
              have h_m1 : evalSlope A (compSlopeToCoords m1.1) =
                  torusCurve A 1 0 * discrepancy A p (n' + 1) 0 1 := by
                rw [evalSlope_compMulLeft10, hst1_eq, evalSlope_slopeAlg2Table hσA]
                · congr 2
                · intro s hs _ c hc1 hcn
                  have hs_supp := compSlopeClean_mem_support hst1_clean hs
                  have hs_bd := (boundedSlopeCoords_def _ _ _).mp hst1_bd s.1
                    (hst1_eq ▸ hs_supp)
                  obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr
                    (Finsupp.mem_support_iff.mp hs_supp)
                  have hq_lt : c < n' + 1 := lt_trans hcn (by have := (hs_bd k hk).2; omega)
                  have hq_le : s.1.q.natAbs ≤ P := by have := (hs_bd k hk).2; omega
                  rw [(alg2TableInv_cell hinv hq_lt hq_le).1, evalSlope_slopeAlg2Table hσA]
              have h_t2 : evalSlope A (compSlopeToCoords st.2.2) =
                  discrepancy A ((p : ℤ) - 1) (n' + 1) 0 1 := by
                rw [hst2_eq, evalSlope_slopeAlg2Table hσA]; congr 1; omega
              have h_m4 : evalSlope A (compSlopeToCoords m4.1) =
                  discrepancy A 1 0 pZ nZ * torusCurve A 0 1 := by
                rw [evalSlope_compMulRight01Row hσA, hd10.2.2]
                intro s hs _ c hc1 hcle
                have hs_supp := compSlopeClean_mem_support hd10.1 hs
                obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr
                  (Finsupp.mem_support_iff.mp hs_supp)
                have hbd' := (boundedSlopeCoords_def _ _ _).mp hd10_bd s.1 hs_supp k hk
                have hq_lt : c < n' + 1 := by omega
                have hp_le : s.1.p.natAbs ≤ P := by omega
                rw [(alg2TableInv_cell hinv hq_lt hp_le).1, evalSlope_slopeAlg2Table hσA]
              have h_l5 : evalSlope A (compSlopeToCoords l5.1) =
                  discrepancy A 1 0 pZ (nZ + 1) := by
                rw [evalSlope_compLookupExtraPlus1 hσA hn1 (fun c _ hclt ↦ by
                  rw [(alg2TableInv_cell hinv hclt hn1P).1, evalSlope_slopeAlg2Table hσA])]
                congr 1
              dsimp only [t1, t2, t3, t4, t5]
              simp only [compSlopeToCoords_append, evalSlope_add, compSlopeToCoords_CSmul,
                evalSlope_C_smul]
              rw [h_m1, h_t2, hl3.2.2, h_m4, h_l5]
              have hrec := discrepancy_one_recursion (R := R) A p (n' + 1)
              rw [hm_eq, show ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 by push_cast; ring, hrec]
              simp only [pZ, nZ, Nat.cast_add, Nat.cast_one, Units.smul_def, neg_smul,
                sub_eq_add_neg, add_assoc]
            have hv := heval_step
                (dedupSlopeBox P Q (t1.1 ++ t2.1 ++ t3.1 ++ t4.1 ++ t5.1)).1
                (by rw [compSlopeToCoords_dedupSlopeBox]; exact heval_sum)
            obtain ⟨hsza, ha⟩ := push_ok _ hv hclean
            have hm1_l : m1.1.length ≤ B * (B + 2) := hm1_spec.2.1
            have ht1_l : t1.1.length ≤ B * (B + 2) := (compSlopeCSmul_length_le _ _).trans hm1_l
            have ht2_l : t2.1.length ≤ B := (compSlopeCSmul_length_le _ _).trans
              (compSlopeClean_length_le hst2_clean)
            have ht3_l : t3.1.length ≤ B := (compSlopeCSmul_length_le _ _).trans hl3p.1
            have hm4_l : m4.1.length ≤ B * (B + 2) := hm4_spec.2.1
            have ht4_l : t4.1.length ≤ B * (B + 2) := (compSlopeCSmul_length_le _ _).trans hm4_l
            have ht5_l : t5.1.length ≤ B := (compSlopeCSmul_length_le _ _).trans hl5_props.1
            have ht1_o : t1.2.ops ≤ B * (B + 2) + 1 := by rw [compSlopeCSmul_ops]; omega
            have ht2_o : t2.2.ops ≤ B + 1 := by
              rw [compSlopeCSmul_ops]
              exact Nat.add_le_add_right (compSlopeClean_length_le hst2_clean) 1
            have ht3_o : t3.2.ops ≤ B + 1 := by rw [compSlopeCSmul_ops]; omega
            have ht4_o : t4.2.ops ≤ B * (B + 2) + 1 := by rw [compSlopeCSmul_ops]; omega
            have ht5_o : t5.2.ops ≤ B + 1 := by rw [compSlopeCSmul_ops]; omega
            have ht1_s : t1.2.space = 0 := compSlopeCSmul_space _ _
            have ht2_s : t2.2.space = 0 := compSlopeCSmul_space _ _
            have ht3_s : t3.2.space = 0 := compSlopeCSmul_space _ _
            have ht4_s : t4.2.space = 0 := compSlopeCSmul_space _ _
            have ht5_s : t5.2.space = 0 := compSlopeCSmul_space _ _
            simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
              execPure_space, dedupSlopeBox_ops, dedupSlopeBox_space, List.length_append, add_zero]
            refine ⟨hsza, ha, fun _ ↦ ⟨hv, hclean⟩,
              fun _ ↦ ⟨hst1_eq, hst1_clean⟩, ?_, ?_⟩
            · have hm1_o : m1.2.ops ≤ B * (4 * B + 10) := hm1_spec.2.2.1
              have hl3_o : l3.2.ops ≤ 2 * B + 2 := hl3p.2.1
              have hd10_o : d10pn.2.ops ≤ 2 * B + 2 := hd10p.2.1
              have hm4_o : m4.2.ops ≤ B * (5 * B + 13) := hm4_spec.2.2.1
              have hl5_o : l5.2.ops ≤ 3 * B + 3 := hl5_props.2.1
              dsimp only [t1, t2, t3, t4, t5, l3, d10pn, m4, l5, pZ, nZ] at *
              have hpoly :
                  B * (4 * B + 10) + (B * (B + 2) + 1) + (B + 1) + (2 * B + 2) + (B + 1) +
                      (2 * B + 2) + B * (5 * B + 13) + (B * (B + 2) + 1) + (3 * B + 3) + (B + 1) +
                      (B * (B + 2) + B + B + B * (B + 2) + B + B + 1) ≤ 71 * B ^ 2 := by
                have h45 : 45 * B + 13 ≤ 58 * B ^ 2 := by nlinarith only [hB12]
                linarith
              refine Nat.le_trans (by omega : _ ≤
                B * (4 * B + 10) + (B * (B + 2) + 1) + (B + 1) + (2 * B + 2) + (B + 1) +
                  (2 * B + 2) + B * (5 * B + 13) + (B * (B + 2) + 1) + (3 * B + 3) + (B + 1) +
                  (B * (B + 2) + B + B + B * (B + 2) + B + B + 1)) hpoly
            · rw [hm1_spec.2.2.2, ht1_s, ht2_s, hl3p.2.2, ht3_s,
                hd10p.2.2, hm4_spec.2.2.2, ht4_s, hl5_props.2.2, ht5_s]
              omega

/-- Exact specification of `execAlg2Row`: computes row `n` (`0 ≤ m ≤ P`) of `slopeAlg2Table`
with `CompSlopeClean P Q` cells, `ops ≤ 71 * (P + 1) * B ^ 2`, and `space ≤ 2 * (P + 1) * B`. -/
theorem execAlg2Row_spec [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q n : ℕ} {prevRows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q n prevRows) (hnQ : n ≤ Q) (hQP : Q + 1 ≤ P) :
    let B := (P + 1) * (2 * Q + 1)
    let res := execAlg2Row A σ P Q n prevRows
    res.1.size = P + 1 ∧
      (∀ m (hm : m < res.1.size),
        compSlopeToCoords (res.1[m]'hm) = slopeAlg2Table A σ n m ∧
          CompSlopeClean P Q (res.1[m]'hm)) ∧
      res.2.ops ≤ 71 * (P + 1) * B ^ 2 ∧
      res.2.space ≤ 2 * (P + 1) * B := by
  intro B res
  have hB : 1 ≤ B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  by_cases hn0 : n = 0
  · subst hn0
    dsimp only [res]
    simp only [execAlg2Row, ↓reduceIte]
    simp only [execBind_fst, execPure_fst, Array.size_replicate, execBind_ops, execPure_ops,
      tickCost_ops, execBind_space, execPure_space, tickCost_space, add_zero]
    refine ⟨trivial, fun m hm ↦ ?_, ?_, ?_⟩
    · simp only [Array.getElem_replicate, compSlopeToCoords_nil]
      refine ⟨evalSlope_injective A ?_, compSlopeClean_nil P Q⟩
      rw [evalSlope_zero, evalSlope_slopeAlg2Table hσA, Nat.cast_zero, discrepancy_p_0_0_1]
    · have : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B hB
      nlinarith
    · nlinarith
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn1P : n + 1 ≤ P := by omega
    let Inv (k : ℕ) (st : Array (CompSlope R) × CompSlope R × CompSlope R) : Prop :=
      st.1.size = k ∧
        (∀ j (hj : j < st.1.size),
          compSlopeToCoords (st.1[j]'hj) = slopeAlg2Table A σ n j ∧
            CompSlopeClean P Q (st.1[j]'hj)) ∧
        (k ≥ 2 → compSlopeToCoords st.2.1 = slopeAlg2Table A σ n (k - 1) ∧
          CompSlopeClean P Q st.2.1) ∧
        (k ≥ 3 → compSlopeToCoords st.2.2 = slopeAlg2Table A σ n (k - 2) ∧
          CompSlopeClean P Q st.2.2)
    have hfold : ∀ k (hk : k ≤ P + 1),
        let r := (List.range k).foldlM
          (fun st m ↦ execAlg2RowStep A σ P Q n prevRows st m) (#[], [], [])
        Inv k r.1 ∧ r.2.ops ≤ k * (71 * B ^ 2) ∧ r.2.space ≤ k * (2 * B) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [List.range_zero, List.foldlM_nil, execPure_fst, execPure_ops, execPure_space,
          zero_mul]
        refine ⟨⟨rfl, fun _ hj ↦ by simp at hj, fun h2 ↦ by omega, fun h3 ↦ by omega⟩,
          le_rfl, le_rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨ih_inv, ih_ops, ih_sp⟩ := ih (by omega)
        rw [execFoldlM_range_succ]
        dsimp only
        have hstep := execAlg2RowStep_spec hσA hinv hn1 hnQ hn1P hQP (by omega : k ≤ P)
          ih_inv.1 ih_inv.2.1 ih_inv.2.2.1 ih_inv.2.2.2
        simp only [execBind_fst, execBind_ops, execBind_space]
        refine ⟨⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1⟩, ?_, ?_⟩
        · exact (Nat.add_le_add ih_ops hstep.2.2.2.2.1).trans_eq (by ring)
        · exact (Nat.add_le_add ih_sp hstep.2.2.2.2.2).trans_eq (by ring)
    have hf := hfold (P + 1) le_rfl
    dsimp only [res]
    simp only [execAlg2Row, hn0, ↓reduceIte]
    simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
      execPure_space, add_zero]
    refine ⟨hf.1.1, fun m hm ↦ hf.1.2.1 m hm, ?_, ?_⟩
    · exact hf.2.1.trans_eq (by ring)
    · exact hf.2.2.trans_eq (by ring)

/-- Exact specification of `execAlg2Table`: builds `(Q + 1) × (P + 1)` DP table matching
`slopeAlg2Table`, with `CompSlopeClean P Q` cells, `ops ≤ 71 * (P + 1) * (Q + 1) * B ^ 2`, and
`space ≤ 2 * (P + 1) * (Q + 1) * B`. -/
theorem execAlg2Table_spec [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (hσA : σ A.val = (↑A⁻¹ : R)) (P Q : ℕ) (hQP : Q + 1 ≤ P) :
    let B := (P + 1) * (2 * Q + 1)
    let res := execAlg2Table A σ P Q
    Alg2TableInv A σ P Q (Q + 1) res.1 ∧
      res.2.ops ≤ 71 * (P + 1) * (Q + 1) * B ^ 2 ∧
      res.2.space ≤ 2 * (P + 1) * (Q + 1) * B := by
  intro B res
  have hfold : ∀ k (hk : k ≤ Q + 1),
      let r := (List.range k).foldlM
        (fun rows n ↦ do let r ← execAlg2Row A σ P Q n rows; pure (rows.push r)) #[]
      Alg2TableInv A σ P Q k r.1 ∧ r.2.ops ≤ k * (71 * (P + 1) * B ^ 2) ∧
        r.2.space ≤ k * (2 * (P + 1) * B) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldlM_nil, execPure_fst, execPure_ops, execPure_space,
        zero_mul]
      exact ⟨alg2TableInv_zero A σ P Q, le_rfl, le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih_inv, ih_ops, ih_sp⟩ := ih (by omega)
      rw [execFoldlM_range_succ]
      dsimp only
      have hrow := execAlg2Row_spec hσA ih_inv (by omega) hQP
      simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
        execPure_space, add_zero]
      refine ⟨alg2TableInv_push ih_inv hrow.1
        (fun m hm ↦ hrow.2.1 m (hrow.1 ▸ Nat.lt_succ_of_le hm)), ?_, ?_⟩
      · exact (Nat.add_le_add ih_ops hrow.2.2.1).trans_eq (by ring)
      · exact (Nat.add_le_add ih_sp hrow.2.2.2).trans_eq (by ring)
  have hf := hfold (Q + 1) le_rfl
  dsimp only [res, execAlg2Table]
  refine ⟨hf.1, hf.2.1.trans_eq (by ring), hf.2.2.trans_eq (by ring)⟩

/-- Exact correctness and intrinsic cost bounds for computable Algorithm 2
(`execAlg2Discrepancy`). -/
theorem execAlg2Discrepancy_spec [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (hσA : σ A.val = (↑A⁻¹ : R)) (p q : ℕ) :
    let res := execAlg2Discrepancy A σ p q
    evalSlope A (compSlopeToCoords res.1) = discrepancy A p q 0 1 ∧
      compSlopeToCoords res.1 = slopeAlg2Discrepancy A σ p q ∧
      CompSlopeClean p q res.1 ∧
      res.1.length ≤ (p + 1) * (2 * q + 1) ∧
      res.2.ops ≤ 71 * (p + 3) ^ 3 * (q + 1) * (2 * q + 3) ^ 2 + 12 ∧
      res.2.space ≤ 2 * (p + 3) ^ 2 * (q + 1) * (2 * q + 3) + (p + 1) * (2 * q + 1) + 2 := by
  intro res
  have heval_iff : evalSlope A (compSlopeToCoords res.1) = discrepancy A p q 0 1 ↔
      compSlopeToCoords res.1 = slopeAlg2Discrepancy A σ p q := by
    constructor
    · intro h; apply evalSlope_injective A; rw [h, evalSlope_slopeAlg2Discrepancy hσA]
    · intro h; rw [h, evalSlope_slopeAlg2Discrepancy hσA]
  by_cases h0 : q = 0 ∨ p ≤ 1
  · have hres_fst : res.1 = [] := by
      dsimp only [res]; rw [execAlg2Discrepancy, ite_eq_left h0]
      simp only [execBind_fst, execPure_fst]
    have hres_ops : res.2.ops = 1 := by
      dsimp only [res]; rw [execAlg2Discrepancy, ite_eq_left h0]
      simp only [execBind_ops, tickCost_ops, execPure_ops, add_zero]
    have hres_sp : res.2.space = 1 := by
      dsimp only [res]; rw [execAlg2Discrepancy, ite_eq_left h0]
      simp only [execBind_space, tickCost_space, execPure_space, add_zero]
    have hev : evalSlope A (compSlopeToCoords res.1) = discrepancy A p q 0 1 := by
      rw [hres_fst, compSlopeToCoords_nil, evalSlope_zero]
      rcases h0 with rfl | hp1
      · exact (discrepancy_p_0_0_1 A p).symm
      · exact (discrepancy_eq_zero_of_le_one_left hp1).symm
    have heq := heval_iff.mp hev
    exact ⟨hev, heq, hres_fst ▸ compSlopeClean_nil p q, by rw [hres_fst]; simp,
      by rw [hres_ops]; omega, by rw [hres_sp]; omega⟩
  · by_cases hqhalf : q ≤ p / 2
    · have hp2 : 2 ≤ p := by omega
      have hq1 : 1 ≤ q := by omega
      set P := max p (q + 2)
      have hP_le : P ≤ p + 2 := by dsimp [P]; omega
      have hpP : p ≤ P := by dsimp [P]; omega
      have hQP : q + 1 ≤ P := by dsimp [P]; omega
      have htab := execAlg2Table_spec A σ hσA P q hQP
      have hcell := alg2TableInv_cell htab.1 (by omega : q < q + 1) hpP
      have hres_fst : res.1 = getAlg2Cell (execAlg2Table A σ P q).1 q p := by
        dsimp only [res, P]
        rw [execAlg2Discrepancy, ite_eq_right h0, ite_eq_left hqhalf]
        simp only [execBind_fst, execPure_fst]
      have hres_ops : res.2.ops = (execAlg2Table A σ P q).2.ops := by
        dsimp only [res, P]
        rw [execAlg2Discrepancy, ite_eq_right h0, ite_eq_left hqhalf]
        simp only [execBind_ops, execPure_ops, add_zero]
      have hres_sp : res.2.space = (execAlg2Table A σ P q).2.space := by
        dsimp only [res, P]
        rw [execAlg2Discrepancy, ite_eq_right h0, ite_eq_left hqhalf]
        simp only [execBind_space, execPure_space, add_zero]
      have hev : evalSlope A (compSlopeToCoords res.1) = discrepancy A p q 0 1 := by
        rw [hres_fst, hcell.1, evalSlope_slopeAlg2Table hσA]
      have heq := heval_iff.mp hev
      have hbd : BoundedSlopeCoords p q (compSlopeToCoords res.1) := by
        rw [boundedSlopeCoords_iff_mem_coordSpan A, hev]
        exact coordSpan_mono A (by omega) (by omega) (discrepancy_mem_coordSpan_0_1 A p q)
      have hclean := compSlopeClean_of_bounded (hres_fst ▸ hcell.2) hbd
      have hlen := compSlopeClean_length_le hclean
      refine ⟨hev, heq, hclean, hlen, ?_, ?_⟩
      · have ho := htab.2.1
        have hP1 : P + 1 ≤ p + 3 := by omega
        have h2q1 : 2 * q + 1 ≤ 2 * q + 3 := by omega
        have hB : (P + 1) * (2 * q + 1) ≤ (p + 3) * (2 * q + 3) := Nat.mul_le_mul hP1 h2q1
        have hB2 : ((P + 1) * (2 * q + 1)) ^ 2 ≤ ((p + 3) * (2 * q + 3)) ^ 2 :=
          Nat.pow_le_pow_left hB 2
        have ho2 : 71 * (P + 1) * (q + 1) * ((P + 1) * (2 * q + 1)) ^ 2 ≤
            71 * (p + 3) ^ 3 * (q + 1) * (2 * q + 3) ^ 2 := by
          calc 71 * (P + 1) * (q + 1) * ((P + 1) * (2 * q + 1)) ^ 2
              ≤ 71 * (p + 3) * (q + 1) * ((p + 3) * (2 * q + 3)) ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul_right (q + 1) (Nat.mul_le_mul_left 71 hP1)) hB2
            _ = 71 * (p + 3) ^ 3 * (q + 1) * (2 * q + 3) ^ 2 := by ring
        rw [hres_ops]; exact ho.trans (ho2.trans (Nat.le_add_right _ _))
      · have hs := htab.2.2
        have hP1 : P + 1 ≤ p + 3 := by omega
        have h2q1 : 2 * q + 1 ≤ 2 * q + 3 := by omega
        have hB : (P + 1) * (2 * q + 1) ≤ (p + 3) * (2 * q + 3) := Nat.mul_le_mul hP1 h2q1
        have hs2 : 2 * (P + 1) * (q + 1) * ((P + 1) * (2 * q + 1)) ≤
            2 * (p + 3) ^ 2 * (q + 1) * (2 * q + 3) := by
          calc 2 * (P + 1) * (q + 1) * ((P + 1) * (2 * q + 1))
              ≤ 2 * (p + 3) * (q + 1) * ((p + 3) * (2 * q + 3)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right (q + 1) (Nat.mul_le_mul_left 2 hP1)) hB
            _ = 2 * (p + 3) ^ 2 * (q + 1) * (2 * q + 3) := by ring
        rw [hres_sp]; exact hs.trans (hs2.trans (by omega))
    · have hp2 : 2 ≤ p := by omega
      have hq1 : 1 ≤ q := by omega
      have hqp : p / 2 < q := by omega
      set P := max p (p / 2 + 2)
      set Q := p / 2
      set B := (P + 1) * (2 * Q + 1)
      have hB_pos : 1 ≤ B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hpP : p ≤ P := by dsimp [P]; omega
      have hQP : Q + 1 ≤ P := by dsimp [P, Q]; omega
      have htab := execAlg2Table_spec A σ hσA P Q hQP
      set tab := (execAlg2Table A σ P Q).1
      have hrows_len : ∀ c, 1 ≤ c → c ≤ p / 2 → (getAlg2Cell tab c p).length ≤ B := by
        intro c _ hcQ
        exact compSlopeClean_length_le
          ((alg2TableInv_cell htab.1 (by dsimp [Q]; omega) hpP).2)
      have h01 := compLookupD01Half_props σ tab p q B hB_pos hrows_len
      have h01_in : ∀ x ∈ (compLookupD01Half σ tab p q).1, inSlopeBox p (p + q) x.1 = true := by
        simpa using compLookupD01Half_inBox_wide hσA htab.1 hpP (by dsimp [Q]; omega) (q : ℤ)
      have hclean_wide := compSlopeClean_dedup h01_in
      have hres_eq : res = (execAlg2Table A σ P Q >>= fun t ↦
          compLookupD01Half σ t p q >>= fun raw ↦ dedupSlopeBox p (p + q) raw) := by
        dsimp only [res, P, Q]
        rw [execAlg2Discrepancy, ite_eq_right h0, ite_eq_right hqhalf]
      have hev : evalSlope A (compSlopeToCoords res.1) = discrepancy A p q 0 1 := by
        rw [hres_eq]
        simp only [execBind_fst, compSlopeToCoords_dedupSlopeBox]
        apply evalSlope_compLookupD01Half hσA
        intro c _ hcQ
        rw [(alg2TableInv_cell htab.1 (by dsimp [Q]; omega) hpP).1, evalSlope_slopeAlg2Table hσA]
      have hbd : BoundedSlopeCoords p q (compSlopeToCoords res.1) := by
        rw [boundedSlopeCoords_iff_mem_coordSpan A, hev]
        exact coordSpan_mono A (by omega) (by omega) (discrepancy_mem_coordSpan_0_1 A p q)
      have hclean : CompSlopeClean p q res.1 := by
        have hcw : CompSlopeClean p (p + q) res.1 := by
          rw [hres_eq]; simp only [execBind_fst]; exact hclean_wide
        exact compSlopeClean_of_bounded hcw hbd
      have hlen := compSlopeClean_length_le hclean
      have heq := heval_iff.mp hev
      refine ⟨hev, heq, hclean, hlen, ?_, ?_⟩
      · have hP1 : P + 1 ≤ p + 3 := by dsimp [P]; omega
        have h2Q1 : 2 * Q + 1 ≤ 2 * q + 3 := by dsimp [Q]; omega
        have hB_le : B ≤ (p + 3) * (2 * q + 3) := Nat.mul_le_mul hP1 h2Q1
        have hB2_le : B ^ 2 ≤ ((p + 3) * (2 * q + 3)) ^ 2 := Nat.pow_le_pow_left hB_le 2
        have hQ_le : Q + 1 ≤ q := by dsimp [Q]; omega
        have htab_le : 71 * (P + 1) * (Q + 1) * B ^ 2 ≤
            71 * (p + 3) ^ 3 * q * (2 * q + 3) ^ 2 := by
          calc 71 * (P + 1) * (Q + 1) * B ^ 2
              ≤ 71 * (p + 3) * q * ((p + 3) * (2 * q + 3)) ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 71 hP1) hQ_le) hB2_le
            _ = 71 * (p + 3) ^ 3 * q * (2 * q + 3) ^ 2 := by ring
        have hbox_pq : (p + 1) * (2 * (p + q) + 1) ≤ 3 * (p + 3) * (2 * q + 3) := by
          have h1 : p + 1 ≤ p + 3 := by omega
          have h2 : 2 * (p + q) + 1 ≤ 3 * (2 * q + 3) := by omega
          calc (p + 1) * (2 * (p + q) + 1)
              ≤ (p + 3) * (3 * (2 * q + 3)) := Nat.mul_le_mul h1 h2
            _ = 3 * (p + 3) * (2 * q + 3) := by ring
        have hp3 : 5 ≤ p + 3 := by omega
        have hq3 : 5 ≤ 2 * q + 3 := by omega
        have hgap : 6 * (p + 3) * (2 * q + 3) + 3 ≤
            71 * (p + 3) ^ 3 * (2 * q + 3) ^ 2 := by
          have h1 : 6 * (p + 3) * (2 * q + 3) + 3 ≤ 7 * (p + 3) * (2 * q + 3) := by nlinarith
          have hpa : 1 ≤ (p + 3) ^ 2 := by nlinarith
          have h2 : 7 * (p + 3) * (2 * q + 3) ≤ 71 * (p + 3) ^ 3 * (2 * q + 3) ^ 2 := by
            calc 7 * (p + 3) * (2 * q + 3)
                = (7 * 1 * 1) * (p + 3) * (2 * q + 3) := by ring
              _ ≤ (71 * (p + 3) ^ 2 * (2 * q + 3)) * (p + 3) * (2 * q + 3) := by
                  apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
                  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hpa) (by omega)
              _ = 71 * (p + 3) ^ 3 * (2 * q + 3) ^ 2 := by ring
          exact h1.trans h2
        have hsplit : 71 * (p + 3) ^ 3 * (q + 1) * (2 * q + 3) ^ 2 =
            71 * (p + 3) ^ 3 * q * (2 * q + 3) ^ 2 +
              71 * (p + 3) ^ 3 * (2 * q + 3) ^ 2 := by ring
        rw [hres_eq]
        simp only [execBind_ops, dedupSlopeBox_ops]
        refine (Nat.add_le_add htab.2.1 (Nat.add_le_add h01.2.1
          (Nat.add_le_add (Nat.add_le_add h01.1 hbox_pq) le_rfl))).trans ?_
        have htail : 2 * B + 2 + (B + 3 * (p + 3) * (2 * q + 3) + 1) ≤
            71 * (p + 3) ^ 3 * (2 * q + 3) ^ 2 := by
          have h3B : 3 * B ≤ 3 * (p + 3) * (2 * q + 3) := by nlinarith
          have h6 : 2 * B + 2 + (B + 3 * (p + 3) * (2 * q + 3) + 1) ≤
              6 * (p + 3) * (2 * q + 3) + 3 := by linarith
          exact h6.trans hgap
        calc 71 * (P + 1) * (Q + 1) * B ^ 2 + (2 * B + 2 + (B + 3 * (p + 3) * (2 * q + 3) + 1))
            ≤ 71 * (p + 3) ^ 3 * q * (2 * q + 3) ^ 2 +
              71 * (p + 3) ^ 3 * (2 * q + 3) ^ 2 := Nat.add_le_add htab_le htail
          _ ≤ 71 * (p + 3) ^ 3 * (q + 1) * (2 * q + 3) ^ 2 + 12 := by
              rw [hsplit]; exact Nat.le_add_right _ _
      · have hP1 : P + 1 ≤ p + 3 := by dsimp [P]; omega
        have h2Q1 : 2 * Q + 1 ≤ 2 * q + 3 := by dsimp [Q]; omega
        have hB_le : B ≤ (p + 3) * (2 * q + 3) := Nat.mul_le_mul hP1 h2Q1
        have hQ_le : Q + 1 ≤ q := by dsimp [Q]; omega
        have htab_le : 2 * (P + 1) * (Q + 1) * B ≤
            2 * (p + 3) ^ 2 * q * (2 * q + 3) := by
          calc 2 * (P + 1) * (Q + 1) * B
              ≤ 2 * (p + 3) * q * ((p + 3) * (2 * q + 3)) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hP1) hQ_le) hB_le
            _ = 2 * (p + 3) ^ 2 * q * (2 * q + 3) := by ring
        have hbox_pq : (p + 1) * (2 * (p + q) + 1) ≤ 3 * (p + 3) * (2 * q + 3) := by
          have h1 : p + 1 ≤ p + 3 := by omega
          have h2 : 2 * (p + q) + 1 ≤ 3 * (2 * q + 3) := by omega
          calc (p + 1) * (2 * (p + q) + 1)
              ≤ (p + 3) * (3 * (2 * q + 3)) := Nat.mul_le_mul h1 h2
            _ = 3 * (p + 3) * (2 * q + 3) := by ring
        have hp3 : 5 ≤ p + 3 := by omega
        have hq3 : 5 ≤ 2 * q + 3 := by omega
        have hgap : (p + 1) * (2 * (p + q) + 1) + 1 ≤
            2 * (p + 3) ^ 2 * (2 * q + 3) := by
          have h1 : 3 * (p + 3) * (2 * q + 3) + 1 ≤ 2 * (p + 3) ^ 2 * (2 * q + 3) := by nlinarith
          omega
        have hsplit : 2 * (p + 3) ^ 2 * (q + 1) * (2 * q + 3) =
            2 * (p + 3) ^ 2 * q * (2 * q + 3) + 2 * (p + 3) ^ 2 * (2 * q + 3) := by ring
        rw [hres_eq]
        simp only [execBind_space, dedupSlopeBox_space]
        refine (Nat.add_le_add htab.2.2 (Nat.add_le_add (le_of_eq h01.2.2) le_rfl)).trans ?_
        calc 2 * (P + 1) * (Q + 1) * B + (0 + ((p + 1) * (2 * (p + q) + 1) + 1))
            ≤ 2 * (p + 3) ^ 2 * q * (2 * q + 3) + 2 * (p + 3) ^ 2 * (2 * q + 3) :=
              Nat.add_le_add htab_le (by omega)
          _ ≤ 2 * (p + 3) ^ 2 * (q + 1) * (2 * q + 3) + (p + 1) * (2 * q + 1) + 2 := by
              rw [hsplit]; omega

end ExecAlg2

end Papers.arxiv_2405_20159
