module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno De Paula Miranda, Jean Lelis, "On the
   Exceptional Sets of $p$-adic Transcendental Analytic Functions", arXiv:2407.13015v1,
   https://arxiv.org/abs/2407.13015v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13015.Defs
public import TauCeti.NumberTheory.Height.Naive

import PaperLib.NumberTheory.Height.PolyEval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Minpoly.Finite
import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank
import TauCeti.FieldTheory.Minpoly.Primitive
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.Comparison
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.MahlerMeasure
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.RingTheory.Polynomial.GaussNorm
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.RootEnumeration

/-!
# $p$-adic Liouville Inequalities and Height Bounds for `arxiv-2407.13015`

Formalization of the Bugeaud–Kekeç $p$-adic Liouville inequalities (conjugate and non-conjugate
cases) and polynomial/arithmetic height bounds for algebraic numbers in $\mathbb{C}_p$, together
with fixed-degree sum and product height bounds and a uniform fixed-target separation estimate
used in the proof of Theorem 1 of `arXiv:2407.13015`.

## Main declarations

* `Papers.«arxiv-2407.13015».bugeaud_conjugate`,
  `Papers.«arxiv-2407.13015».bugeaud_conjugate_rpow`,
  `Papers.«arxiv-2407.13015».bugeaud_conjugate_pow`: $p$-adic Liouville lower bound for
  distinct algebraic conjugates in $\mathbb{C}_p$.
* `Papers.«arxiv-2407.13015».bugeaud_nonconjugate`: $p$-adic Liouville lower bound for
  non-conjugate algebraic numbers in $\mathbb{C}_p$.
* `Papers.«arxiv-2407.13015».exists_pos_mul_naiveHeight_neg_pow_le_norm_sub`: uniform separation
  estimate $|\xi - \gamma| \ge c\, H(\gamma)^{-l}$ for bounded-degree $\gamma \neq \xi$.
* `Papers.«arxiv-2407.13015».height_pow_le`, `Papers.«arxiv-2407.13015».height_mul_le`,
  `Papers.«arxiv-2407.13015».height_sum_le`: naive height bounds for powers, products, and sums of
  algebraic numbers in $\mathbb{C}_p$.
* `Papers.«arxiv-2407.13015».height_finsetSum_le_of_degree_le`,
  `Papers.«arxiv-2407.13015».height_sum_le_of_degree_le`,
  `Papers.«arxiv-2407.13015».height_finsetProd_le_of_degree_le`,
  `Papers.«arxiv-2407.13015».height_prod_le_of_degree_le`: uniform bounded-degree sum and product
  height bounds with constant depending only on the degree bound.

## Source correspondence

* `main.tex:320-332` (`\label{Bugeaud}`): `bugeaud_conjugate`, `bugeaud_conjugate_rpow`,
  `bugeaud_nonconjugate`.
* `main.tex:336-343` (`\label{HeightPoly}`): `height_pow_le`, `height_mul_le`, `height_sum_le`.
* `main.tex:385-400`: `exists_pos_mul_naiveHeight_neg_pow_le_norm_sub`,
  `height_sum_le_of_degree_le`, `height_prod_le_of_degree_le`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2407_13015

section Auxiliary

private lemma inv_abs_le_norm_intCast {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0) :
    (|(z : ℝ)|)⁻¹ ≤ ‖(z : ℂ_[p])‖ := by
  let m : ℕ := z.natAbs
  have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hz_abs : |(z : ℝ)| = (m : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hnorm_eq : ‖(z : ℂ_[p])‖ = ‖(m : ℂ_[p])‖ := by
    rcases Int.natAbs_eq z with h | h
    · rw [h, Int.cast_natCast]
    · rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
  let a : ℕ := m.divMaxPow p
  let e : ℕ := padicValNat p m
  have hm_fac : a * p ^ e = m := Nat.divMaxPow_mul_pow_padicValNat p m
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm_fac
    exact hm0 hm_fac.symm
  have hndvd : ¬ p ∣ a := Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt hm0
  have ha_padic : ‖(a : ℚ_[p])‖ = 1 := by
    have hndvdZ : ¬ ((p : ℤ) ∣ (a : ℤ)) := fun h ↦ hndvd (Int.ofNat_dvd.mp h)
    have hlt : ¬ ‖((a : ℤ) : ℚ_[p])‖ < 1 := (Padic.norm_intCast_lt_one_iff).not.mpr hndvdZ
    have hle1 : ‖((a : ℤ) : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one (a : ℤ)
    simpa only [Int.cast_natCast] using le_antisymm hle1 (not_lt.mp hlt)
  have ha_cp : ‖(a : ℂ_[p])‖ = 1 := by
    have h := norm_ratCast_eq_padic (p := p) (a : ℚ)
    simpa only [Rat.cast_natCast] using h.trans ha_padic
  have hm_norm : ‖(m : ℂ_[p])‖ = ((p ^ e : ℕ) : ℝ)⁻¹ := by
    rw [← hm_fac, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, ha_cp, one_mul,
      PadicComplex.norm_p, inv_pow, Nat.cast_pow]
  have hpow_le : ((p ^ e : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast hm_fac ▸ Nat.le_mul_of_pos_left (p ^ e) (Nat.pos_of_ne_zero ha0)
  rw [hz_abs, hnorm_eq, hm_norm]
  exact inv_anti₀ (by exact_mod_cast pow_pos (Fact.out : p.Prime).pos e) hpow_le

private lemma sum_ite_Icc_le {N : ℕ} (a w : ℕ) (B : ℝ) (hB : 0 ≤ B) (f : Fin N → ℝ)
    (hf0 : ∀ i : Fin N, ¬ (a ≤ (i : ℕ) ∧ (i : ℕ) ≤ a + w) → f i = 0)
    (hfB : ∀ i : Fin N, f i ≤ B) :
    ∑ i : Fin N, f i ≤ (w + 1 : ℝ) * B := by
  classical
  let s : Finset (Fin N) := univ.filter fun i : Fin N ↦ a ≤ (i : ℕ) ∧ (i : ℕ) ≤ a + w
  have hsum : ∑ i : Fin N, f i = ∑ i ∈ s, f i := by
    rw [← sum_filter_add_sum_filter_not (s := univ)
      (p := fun i : Fin N ↦ a ≤ (i : ℕ) ∧ (i : ℕ) ≤ a + w)]
    have hzero : ∑ i ∈ univ.filter (fun i : Fin N ↦ ¬ (a ≤ (i : ℕ) ∧ (i : ℕ) ≤ a + w)), f i = 0 :=
      sum_eq_zero fun i hi ↦ hf0 i (mem_filter.mp hi).2
    rw [hzero, add_zero]
  have hcard : s.card ≤ w + 1 := by
    have hsub : s.card ≤ (Finset.Icc a (a + w)).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin N ↦ (i : ℕ)) ?_ ?_
      · intro i hi
        have hi' := (mem_filter.mp hi).2
        exact mem_coe.mpr (Finset.mem_Icc.mpr hi')
      · intro i _ j _ hij
        exact Fin.ext hij
    rw [Nat.card_Icc, Nat.add_assoc, Nat.add_sub_cancel_left] at hsub
    exact hsub
  calc ∑ i : Fin N, f i = ∑ i ∈ s, f i := hsum
    _ ≤ ∑ _i ∈ s, B := sum_le_sum fun i _ ↦ hfB i
    _ = (s.card : ℝ) * B := by simp
    _ ≤ (w + 1 : ℝ) * B := by
        gcongr
        exact_mod_cast hcard

private noncomputable def padicComplexAbsVal (p : ℕ) [Fact p.Prime] : AbsoluteValue ℂ_[p] ℝ where
  toFun := Norm.norm
  nonneg' := norm_nonneg
  eq_zero' _ := norm_eq_zero
  add_le' := norm_add_le
  map_mul' := norm_mul

private lemma two_le_natDegree_of_distinct_roots {p : ℕ} [Fact p.Prime] {q : ℚ[X]}
    {α β : ℂ_[p]} (hα : α ∈ q.rootSet ℂ_[p]) (hβ : β ∈ q.rootSet ℂ_[p]) (hne : α ≠ β) :
    2 ≤ q.natDegree := by
  classical
  have hαr : α ∈ (q.map (algebraMap ℚ ℂ_[p])).roots := by
    simpa [mem_rootSet', mem_aroots'] using hα
  have hβr : β ∈ (q.map (algebraMap ℚ ℂ_[p])).roots := by
    simpa [mem_rootSet', mem_aroots'] using hβ
  have hsub : ({α, β} : Finset ℂ_[p]).val ≤ (q.map (algebraMap ℚ ℂ_[p])).roots := by
    rw [Finset.insert_val_of_notMem (by simp [hne]), Finset.singleton_val,
      Multiset.le_iff_subset
        (Multiset.nodup_cons.mpr ⟨by simp [hne], Multiset.nodup_singleton β⟩)]
    intro z hz
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  exact ((Finset.card_pair hne).symm.trans_le (Multiset.card_le_card hsub)).trans
    ((card_roots' _).trans natDegree_map_le)

end Auxiliary

section ConjugateLiouville

private lemma abs_discr_primitiveMinpoly_le {p : ℕ} [Fact p.Prime] {α : ℂ_[p]}
    (hn : 2 ≤ (minpoly ℚ α).natDegree) :
    |((TauCeti.primitiveMinpoly α).discr : ℝ)| ≤
      (2 : ℝ) ^ (3 * (minpoly ℚ α).natDegree) *
        ((minpoly ℚ α).natDegree : ℝ) ^ (5 * (minpoly ℚ α).natDegree) *
        TauCeti.naiveHeight α ^ (4 * (minpoly ℚ α).natDegree) := by
  let P := TauCeti.primitiveMinpoly α
  let n : ℕ := (minpoly ℚ α).natDegree
  let H : ℝ := TauCeti.naiveHeight α
  have hH1 : 1 ≤ H := TauCeti.one_le_naiveHeight α
  have hn0 : n ≠ 0 := by omega
  have hPdeg : P.natDegree = n := TauCeti.natDegree_primitiveMinpoly α
  have hdisc : |(P.discr : ℝ)| = |(P.sylvesterDeriv.det : ℝ)| := by
    rw [Polynomial.discr, Int.cast_mul, abs_mul, Int.cast_pow, abs_pow]
    norm_num
  have hdetZ : |P.sylvesterDeriv.det| ≤
      ∏ j : Fin (P.natDegree - 1 + P.natDegree),
        ∑ i : Fin (P.natDegree - 1 + P.natDegree), |P.sylvesterDeriv i j| :=
    Matrix.abs_det_le_prod_sum_abs' P.sylvesterDeriv
  have hdetR : |(P.sylvesterDeriv.det : ℝ)| ≤
      ∏ j : Fin (P.natDegree - 1 + P.natDegree),
        ∑ i : Fin (P.natDegree - 1 + P.natDegree), |(P.sylvesterDeriv i j : ℝ)| := by
    exact_mod_cast hdetZ
  have hP0 : P.natDegree ≠ 0 := hPdeg.symm ▸ hn0
  have hn_pos : 0 < n := by omega
  have hsd : P.sylvesterDeriv =
      (P.derivative.sylvester P (P.natDegree - 1) P.natDegree).updateRow
        ⟨2 * P.natDegree - 2, by omega⟩
        (fun j ↦ if (j : ℕ) = P.natDegree - 2 then 1 else
          if (j : ℕ) = 2 * P.natDegree - 2 then (P.natDegree : ℤ) else 0) := by
    rw [Polynomial.sylvesterDeriv]
    split_ifs with h
    · exact (hP0 h).elim
    · rfl
  have hleft : ∀ j₁ : Fin (P.natDegree - 1),
      ∑ i : Fin (P.natDegree - 1 + P.natDegree),
        |(P.sylvesterDeriv i (Fin.castAdd P.natDegree j₁) : ℝ)| ≤ ((n : ℝ) + 1) * H := by
    intro j₁
    have hj1_lt : (j₁ : ℕ) < n - 1 := hPdeg ▸ j₁.isLt
    refine sum_ite_Icc_le (j₁ : ℕ) n H (zero_le_one.trans hH1)
      (fun i ↦ |(P.sylvesterDeriv i (Fin.castAdd P.natDegree j₁) : ℝ)|) ?_ ?_
    · intro i hi
      rw [hsd]
      simp only [Matrix.updateRow_apply, Fin.ext_iff, Fin.val_castAdd]
      split_ifs with hrow hj_last hj_bot
      · have hrow' : (i : ℕ) = 2 * n - 2 := by rw [← hPdeg]; exact hrow
        have hj_last' : (j₁ : ℕ) = n - 2 := by rw [← hPdeg]; exact hj_last
        exfalso; omega
      · have hj_bot' : (j₁ : ℕ) = 2 * n - 2 := by rw [← hPdeg]; exact hj_bot
        exfalso; omega
      · simp
      · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc, hPdeg]
        split_ifs with hIcc
        · exact (hi hIcc).elim
        · simp
    · intro i
      rw [hsd]
      simp only [Matrix.updateRow_apply, Fin.ext_iff, Fin.val_castAdd]
      split_ifs with hrow hj_last hj_bot
      · simpa using hH1
      · have hj_bot' : (j₁ : ℕ) = 2 * n - 2 := by rw [← hPdeg]; exact hj_bot
        exfalso; omega
      · simpa using zero_le_one.trans hH1
      · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
        split_ifs
        · simpa only [Int.norm_eq_abs] using
            TauCeti.norm_coeff_primitiveMinpoly_le_naiveHeight α ((i : ℕ) - (j₁ : ℕ))
        · simp only [Int.cast_zero, abs_zero]
          exact zero_le_one.trans hH1
  have hright : ∀ j₁ : Fin P.natDegree,
      ∑ i : Fin (P.natDegree - 1 + P.natDegree),
        |(P.sylvesterDeriv i (Fin.natAdd (P.natDegree - 1) j₁) : ℝ)| ≤ (n : ℝ) ^ 2 * H := by
    intro j₁
    have hj1_lt : (j₁ : ℕ) < n := hPdeg ▸ j₁.isLt
    have hmain := sum_ite_Icc_le (j₁ : ℕ) (n - 1) ((n : ℝ) * H)
      (mul_nonneg (Nat.cast_nonneg n) (zero_le_one.trans hH1))
      (fun i ↦ |(P.sylvesterDeriv i (Fin.natAdd (P.natDegree - 1) j₁) : ℝ)|) ?_ ?_
    · convert hmain using 1
      rw [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by
        rw [Nat.cast_sub hn_pos, Nat.cast_one]; ring]
      ring
    · intro i hi
      rw [hsd]
      simp only [Matrix.updateRow_apply, Fin.ext_iff, Fin.val_natAdd]
      split_ifs with hrow hj_last hj_bot
      · exfalso; omega
      · exfalso; omega
      · simp
      · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc, hPdeg]
        split_ifs with hIcc
        · exact (hi hIcc).elim
        · simp
    · intro i
      rw [hsd]
      simp only [Matrix.updateRow_apply, Fin.ext_iff, Fin.val_natAdd]
      split_ifs with hrow hj_last hj_bot
      · exfalso; omega
      · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), hPdeg]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) hH1
      · simp only [Int.cast_zero, abs_zero]
        exact mul_nonneg (Nat.cast_nonneg n) (zero_le_one.trans hH1)
      · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
        split_ifs with hIcc
        · have hcoeff : |(P.coeff ((i : ℕ) - (j₁ : ℕ) + 1) : ℝ)| ≤ H := by
            simpa only [Int.norm_eq_abs] using
              TauCeti.norm_coeff_primitiveMinpoly_le_naiveHeight α ((i : ℕ) - (j₁ : ℕ) + 1)
          have hk_le : |((((i : ℕ) - (j₁ : ℕ) : ℕ) : ℝ) + 1)| ≤ n := by
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast (show (i : ℕ) - (j₁ : ℕ) + 1 ≤ n by omega)
          calc |(P.derivative.coeff ((i : ℕ) - (j₁ : ℕ)) : ℝ)|
              = |(P.coeff ((i : ℕ) - (j₁ : ℕ) + 1) : ℝ) *
                  ((((i : ℕ) - (j₁ : ℕ) : ℕ) : ℝ) + 1)| := by
                rw [Polynomial.coeff_derivative, Int.cast_mul, Int.cast_add, Int.cast_natCast,
                  Int.cast_one]
            _ = |(P.coeff ((i : ℕ) - (j₁ : ℕ) + 1) : ℝ)| *
                  |((((i : ℕ) - (j₁ : ℕ) : ℕ) : ℝ) + 1)| := abs_mul _ _
            _ ≤ H * n := mul_le_mul hcoeff hk_le (abs_nonneg _) (zero_le_one.trans hH1)
            _ = (n : ℝ) * H := mul_comm _ _
        · simp only [Int.cast_zero, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg n) (zero_le_one.trans hH1)
  have hprod : |(P.discr : ℝ)| ≤ (((n : ℝ) + 1) * H) ^ (n - 1) * ((n : ℝ) ^ 2 * H) ^ n := by
    rw [hdisc]
    refine hdetR.trans ?_
    rw [Fin.prod_univ_add (fun j ↦ ∑ i, |(P.sylvesterDeriv i j : ℝ)|)]
    have hL' : (∏ j₁ : Fin (P.natDegree - 1),
        ∑ i, |(P.sylvesterDeriv i (Fin.castAdd P.natDegree j₁) : ℝ)|) ≤
        (((n : ℝ) + 1) * H) ^ (n - 1) := by
      calc (∏ j₁ : Fin (P.natDegree - 1),
            ∑ i, |(P.sylvesterDeriv i (Fin.castAdd P.natDegree j₁) : ℝ)|)
          ≤ ∏ _j₁ : Fin (P.natDegree - 1), (((n : ℝ) + 1) * H) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
              fun j₁ _ ↦ hleft j₁
        _ = (((n : ℝ) + 1) * H) ^ (P.natDegree - 1) := by simp
        _ = (((n : ℝ) + 1) * H) ^ (n - 1) := by rw [hPdeg]
    have hR' : (∏ j₁ : Fin P.natDegree,
        ∑ i, |(P.sylvesterDeriv i (Fin.natAdd (P.natDegree - 1) j₁) : ℝ)|) ≤
        ((n : ℝ) ^ 2 * H) ^ n := by
      calc (∏ j₁ : Fin P.natDegree,
            ∑ i, |(P.sylvesterDeriv i (Fin.natAdd (P.natDegree - 1) j₁) : ℝ)|)
          ≤ ∏ _j₁ : Fin P.natDegree, ((n : ℝ) ^ 2 * H) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
              fun j₁ _ ↦ hright j₁
        _ = ((n : ℝ) ^ 2 * H) ^ P.natDegree := by simp
        _ = ((n : ℝ) ^ 2 * H) ^ n := by rw [hPdeg]
    have hL'_nn : 0 ≤ (((n : ℝ) + 1) * H) ^ (n - 1) :=
      pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hH1)) (n - 1)
    exact mul_le_mul hL' hR' (prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) hL'_nn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_add : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have h1 : (((n : ℝ) + 1) * H) ^ (n - 1) * ((n : ℝ) ^ 2 * H) ^ n =
      ((n : ℝ) + 1) ^ (n - 1) * (n : ℝ) ^ (2 * n) * H ^ ((n - 1) + n) := by
    rw [mul_pow, mul_pow, ← pow_mul]
    ring
  have h2 : ((n : ℝ) + 1) ^ (n - 1) * (n : ℝ) ^ (2 * n) * H ^ ((n - 1) + n) ≤
      (2 * (n : ℝ)) ^ (n - 1) * (n : ℝ) ^ (2 * n) * H ^ ((n - 1) + n) := by gcongr
  have h3 : (2 * (n : ℝ)) ^ (n - 1) * (n : ℝ) ^ (2 * n) * H ^ ((n - 1) + n) =
      (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((n - 1) + 2 * n) * H ^ ((n - 1) + n) := by
    rw [mul_pow, pow_add]
    ring
  have h4 : (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((n - 1) + 2 * n) * H ^ ((n - 1) + n) ≤
      (2 : ℝ) ^ (3 * n) * (n : ℝ) ^ (5 * n) * H ^ (4 * n) := by
    refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity)) ?_
      (by positivity) (by positivity)
    · exact pow_le_pow_right₀ (by norm_num) (by omega)
    · exact pow_le_pow_right₀ hn1 (by omega)
    · exact pow_le_pow_right₀ hH1 (by omega)
  exact hprod.trans (h1 ▸ h2.trans (h3 ▸ h4))

private lemma prod_prod_Ioi_max_one_sq {n : ℕ} (w : Fin n → ℝ) (hw : ∀ k, 1 ≤ w k) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (w i * w j) ^ 2 = (∏ k : Fin n, w k) ^ (2 * n - 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let W : ℝ := ∏ k : Fin n, w k ^ 2
  let P : ℝ := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (w i ^ 2 * w j ^ 2)
  have hW_pos : 0 < W := prod_pos fun k _ ↦ pow_pos (zero_lt_one.trans_le (hw k)) 2
  have hP_nonneg : 0 ≤ P := prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by positivity
  have hlhs : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (w i * w j) ^ 2 = P := by
    refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
    ring
  have hP_sq : P ^ 2 = ∏ i : Fin n, ∏ j ∈ ({i} : Finset (Fin n))ᶜ, (w j ^ 2 * w i ^ 2) := by
    rw [sq, ← prod_mul_distrib]
    have hinner : ∀ i : Fin n,
        (∏ j ∈ Finset.Ioi i, (w i ^ 2 * w j ^ 2)) *
          (∏ j ∈ Finset.Ioi i, (w i ^ 2 * w j ^ 2)) =
          ∏ j ∈ Finset.Ioi i, (w j ^ 2 * w i ^ 2) * (w i ^ 2 * w j ^ 2) := fun i ↦ by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hinner]
    exact Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun a b ↦ w a ^ 2 * w b ^ 2
  have hW_mul : W * P ^ 2 = W ^ (2 * n - 1) := by
    rw [hP_sq]
    have hstep : ∀ i : Fin n,
        ∏ j ∈ ({i} : Finset (Fin n))ᶜ, (w j ^ 2 * w i ^ 2) =
          (∏ j ∈ univ.erase i, w j ^ 2) * (w i ^ 2) ^ (n - 1) := fun i ↦ by
      rw [compl_eq_univ_sdiff, sdiff_singleton_eq_erase, prod_mul_distrib, prod_const,
        card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp_rw [hstep, prod_mul_distrib]
    have hprod_erase : W * ∏ i : Fin n, ∏ j ∈ univ.erase i, w j ^ 2 = W ^ n := by
      calc W * ∏ i : Fin n, ∏ j ∈ univ.erase i, w j ^ 2
          = (∏ i : Fin n, w i ^ 2) * ∏ i : Fin n, ∏ j ∈ univ.erase i, w j ^ 2 := rfl
        _ = ∏ i : Fin n, (w i ^ 2 * ∏ j ∈ univ.erase i, w j ^ 2) := prod_mul_distrib.symm
        _ = ∏ _i : Fin n, W :=
            prod_congr rfl fun i _ ↦ Finset.mul_prod_erase univ (fun j ↦ w j ^ 2) (mem_univ i)
        _ = W ^ n := by simp
    have hprod_pow : ∏ i : Fin n, (w i ^ 2) ^ (n - 1) = W ^ (n - 1) := by
      rw [← prod_pow]
    rw [← mul_assoc, hprod_erase, hprod_pow, ← pow_add]
    congr 1
    omega
  have hP_sq_eq : P ^ 2 = (W ^ (n - 1)) ^ 2 := by
    apply mul_left_cancel₀ hW_pos.ne'
    rw [hW_mul, ← pow_mul, ← pow_succ']
    congr 1
    omega
  have hP_eq : P = W ^ (n - 1) :=
    (sq_eq_sq₀ hP_nonneg (pow_nonneg hW_pos.le _)).mp hP_sq_eq
  rw [hlhs, hP_eq]
  change (∏ k : Fin n, w k ^ 2) ^ (n - 1) = (∏ k : Fin n, w k) ^ (2 * n - 2)
  rw [prod_pow, ← pow_mul]
  congr 1
  omega

private lemma norm_discr_primitiveMinpoly_le_sq {p : ℕ} [Fact p.Prime] {α β : ℂ_[p]}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hne : α ≠ β)
    (hconj : minpoly ℚ α = minpoly ℚ β) :
    ‖((TauCeti.primitiveMinpoly α).discr : ℂ_[p])‖ ≤ ‖α - β‖ ^ 2 := by
  let P := TauCeti.primitiveMinpoly α
  let n : ℕ := P.natDegree
  have hmap_deg : (P.map (algebraMap ℤ ℂ_[p])).natDegree = Fintype.card (Fin P.natDegree) := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), Fintype.card_fin]
  obtain ⟨r, hr⟩ :=
    (Polynomial.exists_isRootEnumeration_iff_splits (ι := Fin P.natDegree) (R := ℤ) (L := ℂ_[p])
      hmap_deg).mpr (IsAlgClosed.splits _)
  have halg : (algebraMap ℤ ℂ_[p] : ℤ →+* ℂ_[p]) = Int.castRingHom ℂ_[p] :=
    RingHom.ext_int _ _
  have h_eval : ∀ x : ℂ_[p], IsAlgebraic ℚ x →
      eval₂ (Int.castRingHom ℂ_[p]) x (TauCeti.primitiveMinpoly x) = 0 := fun x hx ↦ by
    have hcomp : (algebraMap ℚ ℂ_[p]).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ_[p] :=
      RingHom.ext_int _ _
    calc eval₂ (Int.castRingHom ℂ_[p]) x (TauCeti.primitiveMinpoly x)
        = eval₂ ((algebraMap ℚ ℂ_[p]).comp (Int.castRingHom ℚ)) x
            (TauCeti.primitiveMinpoly x) := by rw [hcomp]
      _ = aeval x ((TauCeti.primitiveMinpoly x).map (Int.castRingHom ℚ)) := by
          rw [← eval₂_map, aeval_def]
      _ = 0 := by rw [TauCeti.map_primitiveMinpoly hx, aeval_mul, minpoly.aeval, mul_zero]
  have hα_mem : α ∈ P.rootSet ℂ_[p] := by
    rw [mem_rootSet, aeval_def, halg]
    exact ⟨TauCeti.primitiveMinpoly_ne_zero α, h_eval α hα⟩
  have hβ_mem : β ∈ P.rootSet ℂ_[p] := by
    have hP_eq : P = TauCeti.primitiveMinpoly β :=
      TauCeti.primitiveMinpoly_eq_of_minpoly_eq hconj
    rw [mem_rootSet, aeval_def, halg, hP_eq]
    exact ⟨TauCeti.primitiveMinpoly_ne_zero β, h_eval β hβ⟩
  have hr_range : Set.range r = P.rootSet ℂ_[p] := hr.range_eq_rootSet
  obtain ⟨i₀, hi₀⟩ := hr_range.symm ▸ hα_mem
  obtain ⟨j₀, hj₀⟩ := hr_range.symm ▸ hβ_mem
  have hij : i₀ ≠ j₀ := fun h ↦ hne (by rw [← hi₀, ← hj₀, h])
  let a : Fin n := min i₀ j₀
  let b : Fin n := max i₀ j₀
  have hab : a < b := by
    rcases lt_or_gt_of_ne hij with h | h
    · simpa [a, b, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [a, b, min_eq_right h.le, max_eq_left h.le] using h
  have hdiff : ‖r a - r b‖ = ‖α - β‖ := by
    rcases lt_or_gt_of_ne hij with h | h
    · simp only [a, b, min_eq_left h.le, max_eq_right h.le, hi₀, hj₀]
    · simp only [a, b, min_eq_right h.le, max_eq_left h.le, hi₀, hj₀, norm_sub_rev]
  let w : Fin n → ℝ := fun k ↦ max 1 ‖r k‖
  have hw1 : ∀ k, 1 ≤ w k := fun k ↦ le_max_left 1 _
  have hpair_le : ∀ i j : Fin n, ‖r i - r j‖ ^ 2 ≤ (w i * w j) ^ 2 := fun i j ↦ by
    have hsub : ‖r i - r j‖ ≤ max ‖r i‖ ‖r j‖ := by
      simpa only [sub_eq_add_neg, norm_neg] using PadicComplex.isNonarchimedean p (r i) (-r j)
    have hmul : max ‖r i‖ ‖r j‖ ≤ w i * w j := by
      refine max_le ?_ ?_
      · exact (le_max_right 1 ‖r i‖).trans
          (le_mul_of_one_le_right (zero_le_one.trans (hw1 i)) (hw1 j))
      · exact (le_max_right 1 ‖r j‖).trans
          (le_mul_of_one_le_left (zero_le_one.trans (hw1 j)) (hw1 i))
    exact pow_le_pow_left₀ (norm_nonneg _) (hsub.trans hmul) 2
  have hpeel :
      (w a * w b) ^ 2 * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖r i - r j‖ ^ 2) ≤
        ‖r a - r b‖ ^ 2 * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (w i * w j) ^ 2) := by
    have hb_mem : b ∈ Finset.Ioi a := Finset.mem_Ioi.mpr hab
    let f : Fin n → Fin n → ℝ := fun i j ↦ ‖r i - r j‖ ^ 2
    let g : Fin n → Fin n → ℝ := fun i j ↦ (w i * w j) ^ 2
    have hfg : ∀ i j, 0 ≤ f i j ∧ f i j ≤ g i j := fun i j ↦ ⟨sq_nonneg _, hpair_le i j⟩
    have hf_prod : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j =
        f a b * ((∏ j ∈ (Finset.Ioi a).erase b, f a j) *
          (∏ i ∈ univ.erase a, ∏ j ∈ Finset.Ioi i, f i j)) := by
      rw [← Finset.mul_prod_erase univ (fun i ↦ ∏ j ∈ Finset.Ioi i, f i j) (mem_univ a),
        ← Finset.mul_prod_erase (Finset.Ioi a) (f a) hb_mem, mul_assoc]
    have hg_prod : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i j =
        g a b * ((∏ j ∈ (Finset.Ioi a).erase b, g a j) *
          (∏ i ∈ univ.erase a, ∏ j ∈ Finset.Ioi i, g i j)) := by
      rw [← Finset.mul_prod_erase univ (fun i ↦ ∏ j ∈ Finset.Ioi i, g i j) (mem_univ a),
        ← Finset.mul_prod_erase (Finset.Ioi a) (g a) hb_mem, mul_assoc]
    have hrest1 : ∏ j ∈ (Finset.Ioi a).erase b, f a j ≤ ∏ j ∈ (Finset.Ioi a).erase b, g a j :=
      Finset.prod_le_prod₀ (fun j _ ↦ (hfg a j).1) fun j _ ↦ (hfg a j).2
    have hrest2 : ∏ i ∈ univ.erase a, ∏ j ∈ Finset.Ioi i, f i j ≤
        ∏ i ∈ univ.erase a, ∏ j ∈ Finset.Ioi i, g i j :=
      Finset.prod_le_prod₀ (fun i _ ↦ prod_nonneg fun j _ ↦ (hfg i j).1) fun i _ ↦
        Finset.prod_le_prod₀ (fun j _ ↦ (hfg i j).1) fun j _ ↦ (hfg i j).2
    have hrest : (∏ j ∈ (Finset.Ioi a).erase b, f a j) *
        (∏ i ∈ univ.erase a, ∏ j ∈ Finset.Ioi i, f i j) ≤
        (∏ j ∈ (Finset.Ioi a).erase b, g a j) *
        (∏ i ∈ univ.erase a, ∏ j ∈ Finset.Ioi i, g i j) :=
      mul_le_mul hrest1 hrest2
        (prod_nonneg fun _ _ ↦ prod_nonneg fun j _ ↦ (hfg _ j).1)
        (prod_nonneg fun j _ ↦ sq_nonneg _)
    calc g a b * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j
        = f a b * (g a b * ((∏ j ∈ (Finset.Ioi a).erase b, f a j) *
            (∏ i ∈ univ.erase a, ∏ j ∈ Finset.Ioi i, f i j))) := by
          rw [hf_prod]; ring
      _ ≤ f a b * (g a b * ((∏ j ∈ (Finset.Ioi a).erase b, g a j) *
            (∏ i ∈ univ.erase a, ∏ j ∈ Finset.Ioi i, g i j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrest (sq_nonneg _)) (hfg a b).1
      _ = f a b * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, g i j := by
          rw [← hg_prod]
  have hgauss : ‖(P.leadingCoeff : ℂ_[p])‖ * (∏ k : Fin n, w k) = 1 := by
    let v := padicComplexAbsVal p
    have hna : IsNonarchimedean v := fun x y ↦ PadicComplex.isNonarchimedean p x y
    have hgn :=
      (TauCeti.isPrimitive_primitiveMinpoly α).leadingCoeff_mul_prod_roots_max_one_eq_one
        hna (IsAlgClosed.splits (P.map (Int.castRingHom ℂ_[p])))
    have hlc : (P.map (Int.castRingHom ℂ_[p])).leadingCoeff = (P.leadingCoeff : ℂ_[p]) := by
      simpa only [halg, Int.coe_castRingHom] using hr.leadingCoeff_map
    have hroots : (P.map (Int.castRingHom ℂ_[p])).roots = univ.val.map r := by
      simpa only [halg] using (Polynomial.isRootEnumeration_iff.mp hr)
    rw [hlc, hroots, Multiset.map_map] at hgn
    simpa [v, padicComplexAbsVal, w, Finset.prod_eq_multiset_prod, Function.comp_def] using hgn
  have hdiscr_norm : ‖(P.discr : ℂ_[p])‖ =
      ‖(P.leadingCoeff : ℂ_[p])‖ ^ (2 * n - 2) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖r i - r j‖ ^ 2 := by
    have hd := Polynomial.discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr
    simp only [halg, Int.coe_castRingHom] at hd
    rw [hd, norm_mul, norm_pow, norm_prod]
    refine congrArg (‖(P.leadingCoeff : ℂ_[p])‖ ^ (2 * n - 2) * ·) ?_
    exact prod_congr rfl fun i _ ↦ by rw [norm_prod]; exact prod_congr rfl fun _ _ ↦ norm_pow _ 2
  have hwab1 : 1 ≤ (w a * w b) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (hw1 a) (hw1 b))
  calc ‖(P.discr : ℂ_[p])‖
      ≤ (w a * w b) ^ 2 * ‖(P.discr : ℂ_[p])‖ := le_mul_of_one_le_left (norm_nonneg _) hwab1
    _ = ‖(P.leadingCoeff : ℂ_[p])‖ ^ (2 * n - 2) *
          ((w a * w b) ^ 2 * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖r i - r j‖ ^ 2) := by
        rw [hdiscr_norm]; ring
    _ ≤ ‖(P.leadingCoeff : ℂ_[p])‖ ^ (2 * n - 2) *
          (‖r a - r b‖ ^ 2 * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (w i * w j) ^ 2) := by
        gcongr
    _ = ‖r a - r b‖ ^ 2 * (‖(P.leadingCoeff : ℂ_[p])‖ * ∏ k : Fin n, w k) ^ (2 * n - 2) := by
        rw [prod_prod_Ioi_max_one_sq w hw1, mul_pow]; ring
    _ = ‖α - β‖ ^ 2 := by rw [hdiff, hgauss, one_pow, mul_one]

/-- Squared natural-power form of Bugeaud–Kekeç's $p$-adic Liouville inequality for distinct
algebraic conjugates (`main.tex:323-326`, `\label{Bugeaud}` (i)). -/
theorem bugeaud_conjugate_pow {p : ℕ} [Fact p.Prime] {α β : ℂ_[p]}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hne : α ≠ β)
    (hconj : minpoly ℚ α = minpoly ℚ β) :
    ((2 : ℝ) ^ (3 * (minpoly ℚ α).natDegree) *
      ((minpoly ℚ α).natDegree : ℝ) ^ (5 * (minpoly ℚ α).natDegree) *
      TauCeti.naiveHeight α ^ (4 * (minpoly ℚ α).natDegree))⁻¹ ≤ ‖α - β‖ ^ 2 := by
  let n : ℕ := (minpoly ℚ α).natDegree
  have hp0 : minpoly ℚ α ≠ 0 := minpoly.ne_zero hα.isIntegral
  have hn2 : 2 ≤ n := two_le_natDegree_of_distinct_roots
    (mem_rootSet.mpr ⟨hp0, minpoly.aeval ℚ α⟩)
    (mem_rootSet.mpr ⟨hp0, hconj ▸ minpoly.aeval ℚ β⟩) hne
  have hdisc_ne : (TauCeti.primitiveMinpoly α).discr ≠ 0 :=
    (TauCeti.irreducible_primitiveMinpoly hα).squarefree.discr_ne_zero
  have harch := abs_discr_primitiveMinpoly_le hn2
  have hinv_arch : ((2 : ℝ) ^ (3 * n) * (n : ℝ) ^ (5 * n) *
      TauCeti.naiveHeight α ^ (4 * n))⁻¹ ≤ |((TauCeti.primitiveMinpoly α).discr : ℝ)|⁻¹ :=
    inv_anti₀ (abs_pos.mpr (Int.cast_ne_zero.mpr hdisc_ne)) harch
  have hpadic := inv_abs_le_norm_intCast (p := p) hdisc_ne
  have hultra := norm_discr_primitiveMinpoly_le_sq hα hβ hne hconj
  exact hinv_arch.trans (hpadic.trans hultra)

/-- Bugeaud–Kekeç's $p$-adic Liouville inequality for distinct algebraic conjugates
(`main.tex:323-326`, `\label{Bugeaud}` (i)). -/
theorem bugeaud_conjugate {p : ℕ} [Fact p.Prime] {α β : ℂ_[p]}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hne : α ≠ β)
    (hconj : minpoly ℚ α = minpoly ℚ β) :
    ((2 : ℝ) ^ ((3 : ℝ) * (minpoly ℚ α).natDegree / 2) *
      ((minpoly ℚ α).natDegree : ℝ) ^ ((5 : ℝ) * (minpoly ℚ α).natDegree / 2) *
      TauCeti.naiveHeight α ^ (2 * (minpoly ℚ α).natDegree))⁻¹ ≤ ‖α - β‖ := by
  let n : ℕ := (minpoly ℚ α).natDegree
  let H : ℝ := TauCeti.naiveHeight α
  let M : ℝ := (2 : ℝ) ^ ((3 : ℝ) * n / 2) * (n : ℝ) ^ ((5 : ℝ) * n / 2) * H ^ (2 * n)
  have hM_sq : M ^ 2 = (2 : ℝ) ^ (3 * n) * (n : ℝ) ^ (5 * n) * H ^ (4 * n) := by
    have h2 : ((2 : ℝ) ^ ((3 : ℝ) * n / 2)) ^ 2 = (2 : ℝ) ^ (3 * n) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
        show ((3 : ℝ) * n / 2) * (2 : ℕ) = ((3 * n : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hn : ((n : ℝ) ^ ((5 : ℝ) * n / 2)) ^ 2 = (n : ℝ) ^ (5 * n) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n),
        show ((5 : ℝ) * n / 2) * (2 : ℕ) = ((5 * n : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hH : (H ^ (2 * n)) ^ 2 = H ^ (4 * n) := by
      rw [← pow_mul]
      congr 1
      omega
    dsimp [M]
    rw [mul_pow, mul_pow, h2, hn, hH]
  have hsq : (M⁻¹) ^ 2 ≤ ‖α - β‖ ^ 2 := by
    rw [inv_pow, hM_sq]
    exact bugeaud_conjugate_pow hα hβ hne hconj
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Real-power (`rpow`) form of `bugeaud_conjugate`:
$|\alpha - \beta| \ge 2^{-3n/2} n^{-5n/2} H^{-2n}$ (`main.tex:325`). -/
theorem bugeaud_conjugate_rpow {p : ℕ} [Fact p.Prime] {α β : ℂ_[p]}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hne : α ≠ β)
    (hconj : minpoly ℚ α = minpoly ℚ β) :
    (2 : ℝ) ^ (-((3 : ℝ) * (minpoly ℚ α).natDegree / 2)) *
      ((minpoly ℚ α).natDegree : ℝ) ^ (-((5 : ℝ) * (minpoly ℚ α).natDegree / 2)) *
      TauCeti.naiveHeight α ^ (-((2 : ℝ) * (minpoly ℚ α).natDegree)) ≤ ‖α - β‖ := by
  let n : ℕ := (minpoly ℚ α).natDegree
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hH_nonneg : 0 ≤ TauCeti.naiveHeight α := zero_le_one.trans (TauCeti.one_le_naiveHeight α)
  have hpowH : TauCeti.naiveHeight α ^ (-((2 : ℝ) * n)) =
      (TauCeti.naiveHeight α ^ (2 * n))⁻¹ := by
    rw [Real.rpow_neg hH_nonneg, show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg hn_nonneg, hpowH, ← mul_inv, ← mul_inv]
  exact bugeaud_conjugate hα hβ hne hconj

end ConjugateLiouville

section NonconjugateLiouville

private lemma primitiveMinpoly_resultant_ne_zero {p : ℕ} [Fact p.Prime] {α β : ℂ_[p]}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hnon : minpoly ℚ α ≠ minpoly ℚ β) :
    (TauCeti.primitiveMinpoly α).resultant (TauCeti.primitiveMinpoly β) ≠ 0 := by
  let P := TauCeti.primitiveMinpoly α
  let Q := TauCeti.primitiveMinpoly β
  have hirrα : Irreducible (minpoly ℚ α) := minpoly.irreducible hα.isIntegral
  have hndvd : ¬ minpoly ℚ α ∣ minpoly ℚ β := fun hdvd ↦
    hnon (eq_of_monic_of_associated (minpoly.monic hα.isIntegral) (minpoly.monic hβ.isIntegral)
      (hirrα.associated_of_dvd (minpoly.irreducible hβ.isIntegral) hdvd))
  have hlcα : (P.leadingCoeff : ℚ) ≠ 0 :=
    by exact_mod_cast (TauCeti.leadingCoeff_primitiveMinpoly_pos α).ne'
  have hlcβ : (Q.leadingCoeff : ℚ) ≠ 0 :=
    by exact_mod_cast (TauCeti.leadingCoeff_primitiveMinpoly_pos β).ne'
  have hresQ_ne : (P.map (Int.castRingHom ℚ)).resultant (Q.map (Int.castRingHom ℚ)) ≠ 0 := by
    rw [TauCeti.map_primitiveMinpoly hα, TauCeti.map_primitiveMinpoly hβ,
      natDegree_C_mul hlcα, natDegree_C_mul hlcβ,
      Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right]
    exact mul_ne_zero (pow_ne_zero _ hlcα) (mul_ne_zero (pow_ne_zero _ hlcβ)
      (Polynomial.resultant_ne_zero _ _ (hirrα.coprime_iff_not_dvd.mpr hndvd)))
  rw [Polynomial.resultant_map_of_natDegree_eq (Int.castRingHom ℚ)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) P)
    (natDegree_map_eq_of_injective (RingHom.injective_int _) Q)] at hresQ_ne
  intro h
  exact hresQ_ne (by rw [show P.resultant Q = 0 from h, map_zero])

private lemma abs_resultant_primitiveMinpoly_le {p : ℕ} [Fact p.Prime] (α β : ℂ_[p]) :
    |((TauCeti.primitiveMinpoly α).resultant (TauCeti.primitiveMinpoly β) : ℝ)| ≤
      ((minpoly ℚ α).natDegree + 1 : ℝ) ^ (minpoly ℚ β).natDegree *
        ((minpoly ℚ β).natDegree + 1 : ℝ) ^ (minpoly ℚ α).natDegree *
        TauCeti.naiveHeight α ^ (minpoly ℚ β).natDegree *
        TauCeti.naiveHeight β ^ (minpoly ℚ α).natDegree := by
  let P := TauCeti.primitiveMinpoly α
  let Q := TauCeti.primitiveMinpoly β
  let n : ℕ := (minpoly ℚ α).natDegree
  let m : ℕ := (minpoly ℚ β).natDegree
  have hPdeg : P.natDegree = n := TauCeti.natDegree_primitiveMinpoly α
  have hQdeg : Q.natDegree = m := TauCeti.natDegree_primitiveMinpoly β
  have hres_det : P.resultant Q = (P.sylvester Q P.natDegree Q.natDegree).det := rfl
  have hdetR : |(P.resultant Q : ℝ)| ≤
      ∏ j : Fin (P.natDegree + Q.natDegree),
        ∑ i : Fin (P.natDegree + Q.natDegree),
          |(P.sylvester Q P.natDegree Q.natDegree i j : ℝ)| := by
    rw [hres_det]
    exact_mod_cast Matrix.abs_det_le_prod_sum_abs' (P.sylvester Q P.natDegree Q.natDegree)
  have hleft : ∀ j₁ : Fin P.natDegree,
      ∑ i : Fin (P.natDegree + Q.natDegree),
        |(P.sylvester Q P.natDegree Q.natDegree i (Fin.castAdd Q.natDegree j₁) : ℝ)| ≤
        ((m : ℝ) + 1) * TauCeti.naiveHeight β := by
    intro j₁
    refine sum_ite_Icc_le (j₁ : ℕ) m (TauCeti.naiveHeight β)
      (zero_le_one.trans (TauCeti.one_le_naiveHeight β)) _ ?_ ?_
    · intro i hi
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc, hQdeg]
      rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim, Int.cast_zero, abs_zero]
    · intro i
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      split_ifs
      · simpa only [Int.norm_eq_abs] using
          TauCeti.norm_coeff_primitiveMinpoly_le_naiveHeight β ((i : ℕ) - (j₁ : ℕ))
      · simp [zero_le_one.trans (TauCeti.one_le_naiveHeight β)]
  have hright : ∀ j₁ : Fin Q.natDegree,
      ∑ i : Fin (P.natDegree + Q.natDegree),
        |(P.sylvester Q P.natDegree Q.natDegree i (Fin.natAdd P.natDegree j₁) : ℝ)| ≤
        ((n : ℝ) + 1) * TauCeti.naiveHeight α := by
    intro j₁
    refine sum_ite_Icc_le (j₁ : ℕ) n (TauCeti.naiveHeight α)
      (zero_le_one.trans (TauCeti.one_le_naiveHeight α)) _ ?_ ?_
    · intro i hi
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc, hPdeg]
      rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim, Int.cast_zero, abs_zero]
    · intro i
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      split_ifs
      · simpa only [Int.norm_eq_abs] using
          TauCeti.norm_coeff_primitiveMinpoly_le_naiveHeight α ((i : ℕ) - (j₁ : ℕ))
      · simp [zero_le_one.trans (TauCeti.one_le_naiveHeight α)]
  refine hdetR.trans ?_
  rw [Fin.prod_univ_add (fun j ↦ ∑ i, |(P.sylvester Q P.natDegree Q.natDegree i j : ℝ)|)]
  have hL : (∏ j₁ : Fin P.natDegree,
      ∑ i, |(P.sylvester Q P.natDegree Q.natDegree i (Fin.castAdd Q.natDegree j₁) : ℝ)|) ≤
      (((m : ℝ) + 1) * TauCeti.naiveHeight β) ^ n := by
    calc (∏ j₁ : Fin P.natDegree,
          ∑ i, |(P.sylvester Q P.natDegree Q.natDegree i (Fin.castAdd Q.natDegree j₁) : ℝ)|)
        ≤ ∏ _j₁ : Fin P.natDegree, (((m : ℝ) + 1) * TauCeti.naiveHeight β) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
            fun j₁ _ ↦ hleft j₁
      _ = (((m : ℝ) + 1) * TauCeti.naiveHeight β) ^ P.natDegree := by simp
      _ = (((m : ℝ) + 1) * TauCeti.naiveHeight β) ^ n := by rw [hPdeg]
  have hR : (∏ j₁ : Fin Q.natDegree,
      ∑ i, |(P.sylvester Q P.natDegree Q.natDegree i (Fin.natAdd P.natDegree j₁) : ℝ)|) ≤
      (((n : ℝ) + 1) * TauCeti.naiveHeight α) ^ m := by
    calc (∏ j₁ : Fin Q.natDegree,
          ∑ i, |(P.sylvester Q P.natDegree Q.natDegree i (Fin.natAdd P.natDegree j₁) : ℝ)|)
        ≤ ∏ _j₁ : Fin Q.natDegree, (((n : ℝ) + 1) * TauCeti.naiveHeight α) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
            fun j₁ _ ↦ hright j₁
      _ = (((n : ℝ) + 1) * TauCeti.naiveHeight α) ^ Q.natDegree := by simp
      _ = (((n : ℝ) + 1) * TauCeti.naiveHeight α) ^ m := by rw [hQdeg]
  have hL_nn : 0 ≤ (((m : ℝ) + 1) * TauCeti.naiveHeight β) ^ n :=
    pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (TauCeti.one_le_naiveHeight β))) n
  calc (∏ j₁ : Fin P.natDegree, _) * (∏ j₁ : Fin Q.natDegree, _)
      ≤ (((m : ℝ) + 1) * TauCeti.naiveHeight β) ^ n *
          (((n : ℝ) + 1) * TauCeti.naiveHeight α) ^ m :=
        mul_le_mul hL hR (prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) hL_nn
    _ = ((n : ℝ) + 1) ^ m * ((m : ℝ) + 1) ^ n *
          TauCeti.naiveHeight α ^ m * TauCeti.naiveHeight β ^ n := by
        rw [mul_pow, mul_pow]
        ring

private lemma multiset_prod_max_product_cp {p : ℕ} [Fact p.Prime] (s t : Multiset ℂ_[p]) :
    ((s ×ˢ t).map fun pq : ℂ_[p] × ℂ_[p] ↦ max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod =
      (s.map fun z ↦ max 1 ‖z‖).prod ^ Multiset.card t *
        (t.map fun w ↦ max 1 ‖w‖).prod ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.prod_add, ih, Multiset.card_cons,
      Multiset.map_cons, Multiset.prod_cons, mul_pow, pow_succ]
    have hhead : ((t.map (Prod.mk a)).map fun pq : ℂ_[p] × ℂ_[p] ↦
        max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod =
        max 1 ‖a‖ ^ Multiset.card t * (t.map fun w ↦ max 1 ‖w‖).prod := by
      rw [Multiset.map_map,
        show (t.map ((fun pq : ℂ_[p] × ℂ_[p] ↦ max 1 ‖pq.1‖ * max 1 ‖pq.2‖) ∘ Prod.mk a)) =
          t.map fun w ↦ max 1 ‖a‖ * max 1 ‖w‖ from rfl,
        Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    rw [hhead]
    ring

private lemma norm_resultant_mul_max_le_norm_sub {p : ℕ} [Fact p.Prime] {α β : ℂ_[p]}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) :
    ‖((TauCeti.primitiveMinpoly α).resultant (TauCeti.primitiveMinpoly β) : ℂ_[p])‖ *
        max 1 ‖α‖ * max 1 ‖β‖ ≤ ‖α - β‖ := by
  classical
  let P := TauCeti.primitiveMinpoly α
  let Q := TauCeti.primitiveMinpoly β
  let f : ℂ_[p][X] := P.map (Int.castRingHom ℂ_[p])
  let g : ℂ_[p][X] := Q.map (Int.castRingHom ℂ_[p])
  have hfdeg : f.natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) P
  have hgdeg : g.natDegree = Q.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) Q
  have hf0 : f ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr
      (TauCeti.primitiveMinpoly_ne_zero α)
  have hg0 : g ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr
      (TauCeti.primitiveMinpoly_ne_zero β)
  have hfc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf0)
  have hgc : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)
  let fm : ℂ_[p][X] := C f.leadingCoeff⁻¹ * f
  let gm : ℂ_[p][X] := C g.leadingCoeff⁻¹ * g
  have hfm : fm.Monic := by
    change (C f.leadingCoeff⁻¹ * f).Monic
    rw [mul_comm]
    exact monic_mul_leadingCoeff_inv hf0
  have hgm : gm.Monic := by
    change (C g.leadingCoeff⁻¹ * g).Monic
    rw [mul_comm]
    exact monic_mul_leadingCoeff_inv hg0
  have hf_eq : f = C f.leadingCoeff * fm := by
    simp [fm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf0)]
  have hg_eq : g = C g.leadingCoeff * gm := by
    simp [gm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg0)]
  have hfm_roots : fm.roots = f.roots := roots_C_mul f hfc
  have hgm_roots : gm.roots = g.roots := roots_C_mul g hgc
  have hres_eq : (P.resultant Q : ℂ_[p]) =
      f.leadingCoeff ^ g.natDegree * g.leadingCoeff ^ f.natDegree *
        ((f.roots ×ˢ g.roots).map fun pq ↦ pq.1 - pq.2).prod := by
    have hres_map : (P.resultant Q : ℂ_[p]) = f.resultant g := by
      change (Int.castRingHom ℂ_[p]) (P.resultant Q) = _
      rw [← Polynomial.resultant_map_of_natDegree_eq (Int.castRingHom ℂ_[p]) hfdeg hgdeg]
    rw [hres_map]
    conv_lhs => rw [hf_eq, hg_eq]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hf0),
      natDegree_C_mul (leadingCoeff_ne_zero.mpr hg0),
      Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right,
      Polynomial.resultant_eq_prod_roots_sub fm gm hfm hgm
        (IsAlgClosed.splits fm) (IsAlgClosed.splits gm),
      natDegree_C_mul hfc, natDegree_C_mul hgc, hfm_roots, hgm_roots]
    ring
  have hf_root : f.IsRoot α := by
    rw [IsRoot.def, ← eval₂_eq_eval_map]
    simpa [aeval_def] using TauCeti.aeval_primitiveMinpoly hα
  have hg_root : g.IsRoot β := by
    rw [IsRoot.def, ← eval₂_eq_eval_map]
    simpa [aeval_def] using TauCeti.aeval_primitiveMinpoly hβ
  let rest := (f.roots ×ˢ g.roots).erase (α, β)
  have hcons : (α, β) ::ₘ rest = f.roots ×ˢ g.roots :=
    Multiset.cons_erase (Multiset.mem_product.mpr ⟨(mem_roots hf0).mpr hf_root,
      (mem_roots hg0).mpr hg_root⟩)
  have hterm : ∀ pq : ℂ_[p] × ℂ_[p], ‖pq.1 - pq.2‖ ≤ max 1 ‖pq.1‖ * max 1 ‖pq.2‖ := fun pq ↦ by
    have h1 : ‖pq.1 - pq.2‖ ≤ max ‖pq.1‖ ‖pq.2‖ := by
      simpa only [sub_eq_add_neg, norm_neg] using PadicComplex.isNonarchimedean p pq.1 (-pq.2)
    refine h1.trans (max_le ?_ ?_)
    · exact (le_max_right 1 ‖pq.1‖).trans
        (le_mul_of_one_le_right (zero_le_one.trans (le_max_left 1 _)) (le_max_left 1 _))
    · exact (le_max_right 1 ‖pq.2‖).trans
        (le_mul_of_one_le_left (zero_le_one.trans (le_max_left 1 _)) (le_max_left 1 _))
  have hrest_le : (rest.map fun pq : ℂ_[p] × ℂ_[p] ↦ ‖pq.1 - pq.2‖).prod ≤
      (rest.map fun pq : ℂ_[p] × ℂ_[p] ↦ max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) fun pq _ ↦ hterm pq
  have hfull := multiset_prod_max_product_cp f.roots g.roots
  rw [← hcons, Multiset.map_cons, Multiset.prod_cons,
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm,
    (IsAlgClosed.splits g).natDegree_eq_card_roots.symm] at hfull
  let v := padicComplexAbsVal p
  have hna : IsNonarchimedean v := fun x y ↦ PadicComplex.isNonarchimedean p x y
  have hgauss_f : ‖f.leadingCoeff‖ * (f.roots.map fun z ↦ max 1 ‖z‖).prod = 1 :=
    (TauCeti.isPrimitive_primitiveMinpoly α).leadingCoeff_mul_prod_roots_max_one_eq_one
      hna (IsAlgClosed.splits f)
  have hgauss_g : ‖g.leadingCoeff‖ * (g.roots.map fun w ↦ max 1 ‖w‖).prod = 1 :=
    (TauCeti.isPrimitive_primitiveMinpoly β).leadingCoeff_mul_prod_roots_max_one_eq_one
      hna (IsAlgClosed.splits g)
  have hnorm_res : ‖(P.resultant Q : ℂ_[p])‖ =
      ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree *
        (‖α - β‖ * (rest.map fun pq : ℂ_[p] × ℂ_[p] ↦ ‖pq.1 - pq.2‖).prod) := by
    rw [hres_eq, ← hcons, Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_mul,
      norm_pow, norm_pow, norm_mul, Multiset.norm_prod_map]
  calc ‖(P.resultant Q : ℂ_[p])‖ * max 1 ‖α‖ * max 1 ‖β‖
      = ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree * ‖α - β‖ *
          (max 1 ‖α‖ * max 1 ‖β‖ *
            (rest.map fun pq : ℂ_[p] × ℂ_[p] ↦ ‖pq.1 - pq.2‖).prod) := by
          rw [hnorm_res]; ring
    _ ≤ ‖f.leadingCoeff‖ ^ g.natDegree * ‖g.leadingCoeff‖ ^ f.natDegree * ‖α - β‖ *
          (max 1 ‖α‖ * max 1 ‖β‖ *
            (rest.map fun pq : ℂ_[p] × ℂ_[p] ↦ max 1 ‖pq.1‖ * max 1 ‖pq.2‖).prod) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrest_le (by positivity)) (by positivity)
    _ = ‖α - β‖ *
          ((‖f.leadingCoeff‖ * (f.roots.map fun z ↦ max 1 ‖z‖).prod) ^ g.natDegree *
            (‖g.leadingCoeff‖ * (g.roots.map fun w ↦ max 1 ‖w‖).prod) ^ f.natDegree) := by
          rw [hfull, mul_pow, mul_pow]; ring
    _ = ‖α - β‖ := by rw [hgauss_f, hgauss_g, one_pow, one_pow, mul_one, mul_one]

/-- Bugeaud–Kekeç's $p$-adic Liouville inequality for non-conjugate algebraic numbers
(`main.tex:327-330`, `\label{Bugeaud}` (ii)). -/
theorem bugeaud_nonconjugate {p : ℕ} [Fact p.Prime] {α β : ℂ_[p]}
    (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β) (hnon : minpoly ℚ α ≠ minpoly ℚ β) :
    (((minpoly ℚ α).natDegree + 1 : ℝ) ^ (minpoly ℚ β).natDegree)⁻¹ *
      (((minpoly ℚ β).natDegree + 1 : ℝ) ^ (minpoly ℚ α).natDegree)⁻¹ *
      (TauCeti.naiveHeight α ^ (minpoly ℚ β).natDegree)⁻¹ *
      (TauCeti.naiveHeight β ^ (minpoly ℚ α).natDegree)⁻¹ *
      max 1 ‖α‖ * max 1 ‖β‖ ≤ ‖α - β‖ := by
  let n : ℕ := (minpoly ℚ α).natDegree
  let m : ℕ := (minpoly ℚ β).natDegree
  have hres_ne : (TauCeti.primitiveMinpoly α).resultant (TauCeti.primitiveMinpoly β) ≠ 0 :=
    primitiveMinpoly_resultant_ne_zero hα hβ hnon
  have harch := abs_resultant_primitiveMinpoly_le α β
  have hinv_arch : (((n + 1 : ℝ) ^ m)⁻¹ * ((m + 1 : ℝ) ^ n)⁻¹ *
      (TauCeti.naiveHeight α ^ m)⁻¹ * (TauCeti.naiveHeight β ^ n)⁻¹) ≤
      |((TauCeti.primitiveMinpoly α).resultant (TauCeti.primitiveMinpoly β) : ℝ)|⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← mul_inv]
    exact inv_anti₀ (abs_pos.mpr (Int.cast_ne_zero.mpr hres_ne)) harch
  have hpadic := inv_abs_le_norm_intCast (p := p) hres_ne
  have hultra := norm_resultant_mul_max_le_norm_sub hα hβ
  calc (((n + 1 : ℝ) ^ m)⁻¹ * ((m + 1 : ℝ) ^ n)⁻¹ *
        (TauCeti.naiveHeight α ^ m)⁻¹ * (TauCeti.naiveHeight β ^ n)⁻¹) *
        max 1 ‖α‖ * max 1 ‖β‖
      ≤ ‖((TauCeti.primitiveMinpoly α).resultant (TauCeti.primitiveMinpoly β) : ℂ_[p])‖ *
          max 1 ‖α‖ * max 1 ‖β‖ := by
          gcongr
          exact hinv_arch.trans hpadic
    _ ≤ ‖α - β‖ := hultra

/-- Uniform fixed-target $p$-adic Liouville separation estimate for bounded-degree algebraic
numbers (`main.tex:391`). -/
theorem exists_pos_mul_naiveHeight_neg_pow_le_norm_sub {p : ℕ} [Fact p.Prime] (r : ℕ)
    {ξ : ℂ_[p]} (hξ : IsAlgebraic ℚ ξ) :
    ∃ c > 0, ∀ γ : ℂ_[p], IsAlgebraic ℚ γ → (minpoly ℚ γ).natDegree ≤ r → γ ≠ ξ →
      c * (TauCeti.naiveHeight γ ^ (minpoly ℚ ξ).natDegree)⁻¹ ≤ ‖ξ - γ‖ := by
  let l : ℕ := (minpoly ℚ ξ).natDegree
  have hl_pos : 0 < l := minpoly.natDegree_pos hξ.isIntegral
  have hHξ1 : 1 ≤ TauCeti.naiveHeight ξ := TauCeti.one_le_naiveHeight ξ
  let c₁ : ℝ := ((2 : ℝ) ^ ((3 : ℝ) * l / 2) * (l : ℝ) ^ ((5 : ℝ) * l / 2) *
    TauCeti.naiveHeight ξ ^ (2 * l))⁻¹
  let c₂ : ℝ := (((l + 1 : ℝ) ^ r) * ((r + 1 : ℝ) ^ l) * TauCeti.naiveHeight ξ ^ r)⁻¹
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun γ hγ hdeg hne ↦ ?_⟩
  have hHγ1 : 1 ≤ TauCeti.naiveHeight γ := TauCeti.one_le_naiveHeight γ
  by_cases hconj : minpoly ℚ ξ = minpoly ℚ γ
  · have hbug := bugeaud_conjugate hξ hγ hne.symm hconj
    have hpow_le : (TauCeti.naiveHeight γ ^ l)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ hHγ1)
    calc min c₁ c₂ * (TauCeti.naiveHeight γ ^ l)⁻¹
        ≤ c₁ * 1 := mul_le_mul (min_le_left c₁ c₂) hpow_le (by positivity) hc₁.le
      _ = c₁ := mul_one _
      _ ≤ ‖ξ - γ‖ := hbug
  · let m : ℕ := (minpoly ℚ γ).natDegree
    have hbug := bugeaud_nonconjugate hξ hγ hconj
    have hl1 : (1 : ℝ) ≤ l + 1 := by exact_mod_cast (by omega : 1 ≤ l + 1)
    have hmr : ((m : ℝ) + 1) ≤ (r : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hdeg
    have hden_le : ((l + 1 : ℝ) ^ m * ((m + 1 : ℝ) ^ l) * TauCeti.naiveHeight ξ ^ m) ≤
        ((l + 1 : ℝ) ^ r * ((r + 1 : ℝ) ^ l) * TauCeti.naiveHeight ξ ^ r) := by
      refine mul_le_mul (mul_le_mul (pow_le_pow_right₀ hl1 hdeg)
        (pow_le_pow_left₀ (by positivity) hmr l) (by positivity) (by positivity))
        (pow_le_pow_right₀ hHξ1 hdeg) (pow_nonneg (zero_le_one.trans hHξ1) m) (by positivity)
    have hc₂_le : c₂ ≤ ((l + 1 : ℝ) ^ m)⁻¹ * ((m + 1 : ℝ) ^ l)⁻¹ *
        (TauCeti.naiveHeight ξ ^ m)⁻¹ := by
      rw [← mul_inv, ← mul_inv]
      have hden_pos : 0 < (l + 1 : ℝ) ^ m * ((m + 1 : ℝ) ^ l) * TauCeti.naiveHeight ξ ^ m :=
        mul_pos (mul_pos (pow_pos (by positivity) m) (pow_pos (by positivity) l))
          (pow_pos (zero_lt_one.trans_le hHξ1) m)
      exact inv_anti₀ hden_pos hden_le
    have hmax1 : 1 ≤ max 1 ‖ξ‖ * max 1 ‖γ‖ :=
      one_le_mul_of_one_le_of_one_le (le_max_left 1 _) (le_max_left 1 _)
    have hHγ_inv_nn : 0 ≤ (TauCeti.naiveHeight γ ^ l)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hHγ1) l)
    have hcoeff_nn : 0 ≤ ((l + 1 : ℝ) ^ m)⁻¹ * ((m + 1 : ℝ) ^ l)⁻¹ *
        (TauCeti.naiveHeight ξ ^ m)⁻¹ * (TauCeti.naiveHeight γ ^ l)⁻¹ :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hHξ1) m)))
        hHγ_inv_nn
    calc min c₁ c₂ * (TauCeti.naiveHeight γ ^ l)⁻¹
        ≤ c₂ * (TauCeti.naiveHeight γ ^ l)⁻¹ :=
          mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hHγ_inv_nn
      _ ≤ (((l + 1 : ℝ) ^ m)⁻¹ * ((m + 1 : ℝ) ^ l)⁻¹ *
            (TauCeti.naiveHeight ξ ^ m)⁻¹ * (TauCeti.naiveHeight γ ^ l)⁻¹) * 1 := by
          rw [mul_one]
          calc c₂ * (TauCeti.naiveHeight γ ^ l)⁻¹
              ≤ (((l + 1 : ℝ) ^ m)⁻¹ * ((m + 1 : ℝ) ^ l)⁻¹ *
                  (TauCeti.naiveHeight ξ ^ m)⁻¹) * (TauCeti.naiveHeight γ ^ l)⁻¹ :=
                mul_le_mul_of_nonneg_right hc₂_le hHγ_inv_nn
            _ = _ := by ring
      _ ≤ (((l + 1 : ℝ) ^ m)⁻¹ * ((m + 1 : ℝ) ^ l)⁻¹ *
            (TauCeti.naiveHeight ξ ^ m)⁻¹ * (TauCeti.naiveHeight γ ^ l)⁻¹) *
            (max 1 ‖ξ‖ * max 1 ‖γ‖) :=
          mul_le_mul_of_nonneg_left hmax1 hcoeff_nn
      _ = ((l + 1 : ℝ) ^ m)⁻¹ * ((m + 1 : ℝ) ^ l)⁻¹ *
            (TauCeti.naiveHeight ξ ^ m)⁻¹ * (TauCeti.naiveHeight γ ^ l)⁻¹ *
            max 1 ‖ξ‖ * max 1 ‖γ‖ := by ring
      _ ≤ ‖ξ - γ‖ := hbug

end NonconjugateLiouville

section HeightBounds

private lemma natDegree_minpoly_le_of_mem_adjoin_range {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] (y : ι → ℂ_[p]) (hy : ∀ i, IsAlgebraic ℚ (y i))
    {x : ℂ_[p]} (hx : x ∈ IntermediateField.adjoin ℚ (Set.range y)) :
    (minpoly ℚ x).natDegree ≤ ∏ i, (minpoly ℚ (y i)).natDegree := by
  let K : IntermediateField ℚ ℂ_[p] := IntermediateField.adjoin ℚ (Set.range y)
  have hfin : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin fun z hz ↦ ?_
    obtain ⟨i, rfl⟩ := hz
    exact (hy i).isIntegral
  have hmin : minpoly ℚ (⟨x, hx⟩ : K) = minpoly ℚ x :=
    (minpoly.algebraMap_eq K.val.injective (⟨x, hx⟩ : K)).symm
  rw [← hmin]
  exact (minpoly.natDegree_le (⟨x, hx⟩ : K)).trans
    (IntermediateField.finrank_adjoin_range_le_prod y)

private lemma absMulHeight₁_le_sqrt_mul_naiveHeight {p : ℕ} [Fact p.Prime] {x : ℂ_[p]}
    (hx : IsAlgebraic ℚ x) {r : ℕ} (hr : (minpoly ℚ x).natDegree ≤ r) :
    NumberField.absMulHeight₁ x ≤ Real.sqrt ((r : ℝ) + 1) * TauCeti.naiveHeight x := by
  have hd_pos : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hx.isIntegral
  have h1 : 1 ≤ NumberField.absMulHeight₁ x := NumberField.one_le_absMulHeight₁ x
  have hpow : NumberField.absMulHeight₁ x ≤
      NumberField.absMulHeight₁ x ^ (minpoly ℚ x).natDegree :=
    le_self_pow₀ h1 (by omega)
  have hm := TauCeti.mahlerMeasure_le_sqrt_natDegree_add_one_mul_naiveHeight x
  rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow] at hm
  have hsqrt : Real.sqrt ((minpoly ℚ x).natDegree + 1) ≤ Real.sqrt ((r : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.succ_le_succ hr
  calc NumberField.absMulHeight₁ x
      ≤ NumberField.absMulHeight₁ x ^ (minpoly ℚ x).natDegree := hpow
    _ ≤ Real.sqrt ((minpoly ℚ x).natDegree + 1) * TauCeti.naiveHeight x := hm
    _ ≤ Real.sqrt ((r : ℝ) + 1) * TauCeti.naiveHeight x := by
        gcongr
        exact zero_le_one.trans (TauCeti.one_le_naiveHeight x)

private lemma absMulHeight₁_finsetSum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) {y : ι → ℂ_[p]} (hy : ∀ i ∈ s, IsAlgebraic ℚ (y i)) :
    NumberField.absMulHeight₁ (∑ i ∈ s, y i) ≤
      (s.card : ℝ) * ∏ i ∈ s, NumberField.absMulHeight₁ (y i) := by
  have hs0 : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hlog := NumberField.absLogHeight₁_finsetSum_le s hy
  have hexp := Real.exp_le_exp.mpr hlog
  have hmul_pos : ∀ i ∈ s, 0 < NumberField.absMulHeight₁ (y i) := fun i _ ↦
    zero_lt_one.trans_le (NumberField.one_le_absMulHeight₁ _)
  have hprod_pos : 0 < ∏ i ∈ s, NumberField.absMulHeight₁ (y i) := prod_pos hmul_pos
  have hexp_lhs : Real.exp (NumberField.absLogHeight₁ (∑ i ∈ s, y i)) =
      NumberField.absMulHeight₁ (∑ i ∈ s, y i) := by
    rw [NumberField.absLogHeight₁]
    exact Real.exp_log (zero_lt_one.trans_le (NumberField.one_le_absMulHeight₁ _))
  have hexp_rhs : Real.exp (Real.log (s.card : ℝ) + ∑ i ∈ s, NumberField.absLogHeight₁ (y i)) =
      (s.card : ℝ) * ∏ i ∈ s, NumberField.absMulHeight₁ (y i) := by
    rw [Real.exp_add, Real.exp_log hs0, Real.exp_sum]
    refine congrArg ((s.card : ℝ) * ·) (prod_congr rfl fun i hi ↦ ?_)
    rw [NumberField.absLogHeight₁]
    exact Real.exp_log (hmul_pos i hi)
  rwa [hexp_lhs, hexp_rhs] at hexp

private lemma absMulHeight₁_finsetProd_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    {y : ι → ℂ_[p]} (hy : ∀ i ∈ s, IsAlgebraic ℚ (y i)) :
    NumberField.absMulHeight₁ (∏ i ∈ s, y i) ≤
      ∏ i ∈ s, NumberField.absMulHeight₁ (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NumberField.absMulHeight₁_one]
  | @insert a s ha ih =>
    have hy_a : IsAlgebraic ℚ (y a) := hy a (mem_insert_self a s)
    have hy_s : ∀ i ∈ s, IsAlgebraic ℚ (y i) := fun i hi ↦ hy i (mem_insert_of_mem hi)
    have hprod_alg : IsAlgebraic ℚ (∏ i ∈ s, y i) :=
      mem_algSubfield.mp ((algSubfield p).prod_mem fun i hi ↦ mem_algSubfield.mpr (hy_s i hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (NumberField.absMulHeight₁_mul_le hy_a hprod_alg).trans
      (mul_le_mul_of_nonneg_left (ih hy_s)
        (zero_le_one.trans (NumberField.one_le_absMulHeight₁ _)))

/-- Naive height bound for powers of an algebraic number in $\mathbb{C}_p$
(`main.tex:339`, `\label{HeightPoly}` (i)). -/
theorem height_pow_le (p : ℕ) [Fact p.Prime] (m₁ : ℕ) (hm₁ : 1 ≤ m₁) :
    ∃ C > 0, ∀ y₁ : ℂ_[p], IsAlgebraic ℚ y₁ → (minpoly ℚ y₁).natDegree = m₁ →
      ∀ n : ℕ, 1 ≤ n →
        TauCeti.naiveHeight (y₁ ^ n) ≤ Real.exp (C * n) * TauCeti.naiveHeight y₁ ^ n := by
  let A : ℝ := (2 : ℝ) ^ m₁ * Real.sqrt ((m₁ : ℝ) + 1)
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m₁ := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm₁
  have hsqrt1 : 1 ≤ Real.sqrt ((m₁ : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((m₁ : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hA1 : 1 < A := by
    have h2 : (2 : ℝ) ≤ A := by
      simpa only [mul_one] using mul_le_mul h2m hsqrt1 zero_le_one (by positivity)
    linarith
  refine ⟨Real.log A, Real.log_pos hA1, fun y₁ hy₁ hdeg n hn ↦ ?_⟩
  let K : IntermediateField ℚ ℂ_[p] := IntermediateField.adjoin ℚ ({y₁} : Set ℂ_[p])
  have hfin : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hy₁.isIntegral
  have hpow_mem : y₁ ^ n ∈ K := K.pow_mem (IntermediateField.subset_adjoin _ _ rfl) n
  have hmin_eq : minpoly ℚ (⟨y₁ ^ n, hpow_mem⟩ : K) = minpoly ℚ (y₁ ^ n) :=
    (minpoly.algebraMap_eq K.val.injective (⟨y₁ ^ n, hpow_mem⟩ : K)).symm
  have hd_le : (minpoly ℚ (y₁ ^ n)).natDegree ≤ m₁ := by
    rw [← hmin_eq]
    calc (minpoly ℚ (⟨y₁ ^ n, hpow_mem⟩ : K)).natDegree
        ≤ Module.finrank ℚ K := minpoly.natDegree_le _
      _ = (minpoly ℚ y₁).natDegree := IntermediateField.adjoin.finrank hy₁.isIntegral
      _ = m₁ := hdeg
  have hmy₁_nn : 0 ≤ NumberField.absMulHeight₁ y₁ :=
    zero_le_one.trans (NumberField.one_le_absMulHeight₁ _)
  have hHy₁_nn : 0 ≤ TauCeti.naiveHeight y₁ :=
    zero_le_one.trans (TauCeti.one_le_naiveHeight y₁)
  have hmul1 : 1 ≤ NumberField.absMulHeight₁ (y₁ ^ n) := NumberField.one_le_absMulHeight₁ _
  have hm_y₁ := TauCeti.mahlerMeasure_le_sqrt_natDegree_add_one_mul_naiveHeight y₁
  rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow, hdeg] at hm_y₁
  have hexp_eq : Real.exp (Real.log A * n) = A ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hA1)]
  rw [hexp_eq]
  calc TauCeti.naiveHeight (y₁ ^ n)
      ≤ 2 ^ (minpoly ℚ (y₁ ^ n)).natDegree * TauCeti.mahlerMeasure (y₁ ^ n) :=
        TauCeti.naiveHeight_le_two_pow_mul_mahlerMeasure (y₁ ^ n)
    _ = 2 ^ (minpoly ℚ (y₁ ^ n)).natDegree *
          NumberField.absMulHeight₁ (y₁ ^ n) ^ (minpoly ℚ (y₁ ^ n)).natDegree := by
        rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow]
    _ ≤ 2 ^ m₁ * NumberField.absMulHeight₁ (y₁ ^ n) ^ m₁ :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hd_le)
          (pow_le_pow_right₀ hmul1 hd_le) (pow_nonneg (zero_le_one.trans hmul1) _) (by positivity)
    _ = 2 ^ m₁ * (NumberField.absMulHeight₁ y₁ ^ m₁) ^ n := by
        rw [NumberField.absMulHeight₁_pow, pow_right_comm]
    _ ≤ 2 ^ m₁ * (Real.sqrt ((m₁ : ℝ) + 1) * TauCeti.naiveHeight y₁) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hmy₁_nn m₁) hm_y₁ n)
          (by positivity)
    _ = 2 ^ m₁ * Real.sqrt ((m₁ : ℝ) + 1) ^ n * TauCeti.naiveHeight y₁ ^ n := by
        rw [mul_pow]; ring
    _ ≤ ((2 : ℝ) ^ m₁) ^ n * Real.sqrt ((m₁ : ℝ) + 1) ^ n * TauCeti.naiveHeight y₁ ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega)) (by positivity))
          (pow_nonneg hHy₁_nn n)
    _ = A ^ n * TauCeti.naiveHeight y₁ ^ n := by dsimp [A]; rw [mul_pow]

/-- Naive height bound for the product of two algebraic numbers in $\mathbb{C}_p$
(`main.tex:340`, `\label{HeightPoly}` (ii)). -/
theorem height_mul_le (p : ℕ) [Fact p.Prime] (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ∃ C > 0, ∀ y₁ y₂ : ℂ_[p], IsAlgebraic ℚ y₁ → IsAlgebraic ℚ y₂ →
      (minpoly ℚ y₁).natDegree = m₁ → (minpoly ℚ y₂).natDegree = m₂ →
      TauCeti.naiveHeight (y₁ * y₂) ≤
        Real.exp C * (TauCeti.naiveHeight y₁ * TauCeti.naiveHeight y₂) ^ (m₁ * m₂) := by
  let A : ℝ := (2 : ℝ) ^ (m₁ * m₂) * Real.sqrt ((m₁ : ℝ) + 1) ^ m₂ *
    Real.sqrt ((m₂ : ℝ) + 1) ^ m₁
  have hm12 : 1 ≤ m₁ * m₂ := Nat.mul_le_mul hm₁ hm₂
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ (m₁ * m₂) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm12
  have hs1 : 1 ≤ Real.sqrt ((m₁ : ℝ) + 1) ^ m₂ := one_le_pow₀ <| by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((m₁ : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hs2 : 1 ≤ Real.sqrt ((m₂ : ℝ) + 1) ^ m₁ := one_le_pow₀ <| by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((m₂ : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hA1 : 1 < A := by
    have h2 : (2 : ℝ) ≤ A := by
      have h12 := mul_le_mul h2m hs1 zero_le_one (by positivity)
      rw [mul_one] at h12
      simpa only [mul_one] using mul_le_mul h12 hs2 zero_le_one (by positivity)
    linarith
  refine ⟨Real.log A, Real.log_pos hA1, fun y₁ y₂ hy₁ hy₂ hd₁ hd₂ ↦ ?_⟩
  let vec : Fin 2 → ℂ_[p] := ![y₁, y₂]
  have hvec_alg : ∀ i : Fin 2, IsAlgebraic ℚ (vec i) := fun i ↦ by
    fin_cases i <;> assumption
  have hmem : y₁ * y₂ ∈ IntermediateField.adjoin ℚ (Set.range vec) := by
    refine (IntermediateField.adjoin ℚ (Set.range vec)).mul_mem ?_ ?_
    · exact IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hd_le : (minpoly ℚ (y₁ * y₂)).natDegree ≤ m₁ * m₂ := by
    have h := natDegree_minpoly_le_of_mem_adjoin_range vec hvec_alg hmem
    simpa [vec, Fin.prod_univ_two, hd₁, hd₂] using h
  have hmul_alg := NumberField.absMulHeight₁_mul_le hy₁ hy₂
  have h1 : 1 ≤ NumberField.absMulHeight₁ (y₁ * y₂) := NumberField.one_le_absMulHeight₁ _
  have hmy₁_nn : 0 ≤ NumberField.absMulHeight₁ y₁ :=
    zero_le_one.trans (NumberField.one_le_absMulHeight₁ _)
  have hmy₂_nn : 0 ≤ NumberField.absMulHeight₁ y₂ :=
    zero_le_one.trans (NumberField.one_le_absMulHeight₁ _)
  have hm_y₁ := TauCeti.mahlerMeasure_le_sqrt_natDegree_add_one_mul_naiveHeight y₁
  have hm_y₂ := TauCeti.mahlerMeasure_le_sqrt_natDegree_add_one_mul_naiveHeight y₂
  rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow, hd₁] at hm_y₁
  rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow, hd₂] at hm_y₂
  have hH1 : 1 ≤ TauCeti.naiveHeight y₁ := TauCeti.one_le_naiveHeight y₁
  have hH2 : 1 ≤ TauCeti.naiveHeight y₂ := TauCeti.one_le_naiveHeight y₂
  have hpowH : TauCeti.naiveHeight y₁ ^ m₂ * TauCeti.naiveHeight y₂ ^ m₁ ≤
      (TauCeti.naiveHeight y₁ * TauCeti.naiveHeight y₂) ^ (m₁ * m₂) := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hH1 (Nat.le_mul_of_pos_left m₂ hm₁))
      (pow_le_pow_right₀ hH2 (Nat.le_mul_of_pos_right m₁ hm₂)) (by positivity) (by positivity)
  rw [Real.exp_log (zero_lt_one.trans hA1)]
  calc TauCeti.naiveHeight (y₁ * y₂)
      ≤ 2 ^ (minpoly ℚ (y₁ * y₂)).natDegree * TauCeti.mahlerMeasure (y₁ * y₂) :=
        TauCeti.naiveHeight_le_two_pow_mul_mahlerMeasure (y₁ * y₂)
    _ = 2 ^ (minpoly ℚ (y₁ * y₂)).natDegree *
          NumberField.absMulHeight₁ (y₁ * y₂) ^ (minpoly ℚ (y₁ * y₂)).natDegree := by
        rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow]
    _ ≤ 2 ^ (m₁ * m₂) * NumberField.absMulHeight₁ (y₁ * y₂) ^ (m₁ * m₂) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hd_le)
          (pow_le_pow_right₀ h1 hd_le) (pow_nonneg (zero_le_one.trans h1) _) (by positivity)
    _ ≤ 2 ^ (m₁ * m₂) *
          (NumberField.absMulHeight₁ y₁ * NumberField.absMulHeight₁ y₂) ^ (m₁ * m₂) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1) hmul_alg _)
          (by positivity)
    _ = 2 ^ (m₁ * m₂) * (NumberField.absMulHeight₁ y₁ ^ m₁) ^ m₂ *
          (NumberField.absMulHeight₁ y₂ ^ m₂) ^ m₁ := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m₂ m₁, mul_assoc]
    _ ≤ 2 ^ (m₁ * m₂) * (Real.sqrt ((m₁ : ℝ) + 1) * TauCeti.naiveHeight y₁) ^ m₂ *
          (Real.sqrt ((m₂ : ℝ) + 1) * TauCeti.naiveHeight y₂) ^ m₁ :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hmy₁_nn m₁) hm_y₁ m₂)
            (by positivity))
          (pow_le_pow_left₀ (pow_nonneg hmy₂_nn m₂) hm_y₂ m₁)
          (pow_nonneg (pow_nonneg hmy₂_nn m₂) m₁) (by positivity)
    _ = A * (TauCeti.naiveHeight y₁ ^ m₂ * TauCeti.naiveHeight y₂ ^ m₁) := by
        dsimp [A]
        rw [mul_pow, mul_pow]
        ring
    _ ≤ A * (TauCeti.naiveHeight y₁ * TauCeti.naiveHeight y₂) ^ (m₁ * m₂) :=
        mul_le_mul_of_nonneg_left hpowH (zero_le_one.trans hA1.le)

/-- Naive height bound for the sum of `k` algebraic numbers in $\mathbb{C}_p$
(`main.tex:341`, `\label{HeightPoly}` (iii)). -/
theorem height_sum_le (p : ℕ) [Fact p.Prime] (k : ℕ) (m : Fin k → ℕ)
    (hk : 1 ≤ k) (hm : ∀ i, 1 ≤ m i) :
    ∃ C > 0, ∀ y : Fin k → ℂ_[p], (∀ i, IsAlgebraic ℚ (y i)) →
      (∀ i, (minpoly ℚ (y i)).natDegree = m i) →
      TauCeti.naiveHeight (∑ i, y i) ≤
        Real.exp (C * k) * (∏ i, TauCeti.naiveHeight (y i)) ^ (∏ i, m i) := by
  let M : ℕ := ∏ i : Fin k, m i
  have hM1 : 1 ≤ M := Finset.one_le_prod₀ fun i _ ↦ hm i
  let A : ℝ := (2 : ℝ) ^ M * (k : ℝ) ^ M * ∏ i : Fin k, Real.sqrt ((m i : ℝ) + 1) ^ M
  have h2M : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hM1
  have hkM : (1 : ℝ) ≤ (k : ℝ) ^ M := one_le_pow₀ (by exact_mod_cast hk)
  have hprod_sqrt1 : 1 ≤ ∏ i : Fin k, Real.sqrt ((m i : ℝ) + 1) ^ M :=
    Finset.one_le_prod₀ fun i _ ↦ one_le_pow₀ <| by
      have hmi : 1 ≤ m i := hm i
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((m i : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hA1 : 1 < A := by
    have h2 : (2 : ℝ) ≤ A := by
      have h1 := mul_le_mul h2M hkM zero_le_one (by positivity)
      rw [mul_one] at h1
      simpa only [mul_one] using mul_le_mul h1 hprod_sqrt1 zero_le_one (by positivity)
    linarith
  refine ⟨Real.log A, Real.log_pos hA1, fun y hy hdeg ↦ ?_⟩
  have hmem : ∑ i, y i ∈ IntermediateField.adjoin ℚ (Set.range y) :=
    (IntermediateField.adjoin ℚ (Set.range y)).sum_mem fun i _ ↦
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hd_le : (minpoly ℚ (∑ i, y i)).natDegree ≤ M := by
    have h := natDegree_minpoly_le_of_mem_adjoin_range y hy hmem
    simpa [M, hdeg] using h
  have hsum_h : NumberField.absMulHeight₁ (∑ i, y i) ≤
      (k : ℝ) * ∏ i, NumberField.absMulHeight₁ (y i) := by
    have huniv : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
    simpa using absMulHeight₁_finsetSum_le univ huniv fun i _ ↦ hy i
  have h1 : 1 ≤ NumberField.absMulHeight₁ (∑ i, y i) := NumberField.one_le_absMulHeight₁ _
  have hterm : ∀ i : Fin k, NumberField.absMulHeight₁ (y i) ^ M ≤
      Real.sqrt ((m i : ℝ) + 1) ^ M * TauCeti.naiveHeight (y i) ^ M := fun i ↦ by
    let Mi : ℕ := ∏ j ∈ univ.erase i, m j
    have hMi_mul : m i * Mi = M := by
      simpa [M, Mi] using Finset.mul_prod_erase univ m (mem_univ i)
    have hMi_le : Mi ≤ M := by
      rw [← hMi_mul]
      exact Nat.le_mul_of_pos_left Mi (hm i)
    have hmy_nn : 0 ≤ NumberField.absMulHeight₁ (y i) :=
      zero_le_one.trans (NumberField.one_le_absMulHeight₁ _)
    have hny_nn : 0 ≤ TauCeti.naiveHeight (y i) :=
      zero_le_one.trans (TauCeti.one_le_naiveHeight _)
    have hm_yi := TauCeti.mahlerMeasure_le_sqrt_natDegree_add_one_mul_naiveHeight (y i)
    rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow, hdeg i] at hm_yi
    have hsqrt1 : 1 ≤ Real.sqrt ((m i : ℝ) + 1) := by
      have hmi : 1 ≤ m i := hm i
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((m i : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    calc NumberField.absMulHeight₁ (y i) ^ M
        = (NumberField.absMulHeight₁ (y i) ^ m i) ^ Mi := by rw [← pow_mul, hMi_mul]
      _ ≤ (Real.sqrt ((m i : ℝ) + 1) * TauCeti.naiveHeight (y i)) ^ Mi :=
          pow_le_pow_left₀ (pow_nonneg hmy_nn _) hm_yi Mi
      _ = Real.sqrt ((m i : ℝ) + 1) ^ Mi * TauCeti.naiveHeight (y i) ^ Mi := mul_pow _ _ Mi
      _ ≤ Real.sqrt ((m i : ℝ) + 1) ^ M * TauCeti.naiveHeight (y i) ^ M :=
          mul_le_mul (pow_le_pow_right₀ hsqrt1 hMi_le)
            (pow_le_pow_right₀ (TauCeti.one_le_naiveHeight (y i)) hMi_le)
            (pow_nonneg hny_nn Mi) (pow_nonneg (zero_le_one.trans hsqrt1) M)
  have hexp_eq : Real.exp (Real.log A * k) = A ^ k := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hA1)]
  have hprod_nn : 0 ≤ (∏ i : Fin k, TauCeti.naiveHeight (y i)) ^ M :=
    pow_nonneg (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (TauCeti.one_le_naiveHeight _)) M
  rw [hexp_eq]
  calc TauCeti.naiveHeight (∑ i, y i)
      ≤ 2 ^ (minpoly ℚ (∑ i, y i)).natDegree * TauCeti.mahlerMeasure (∑ i, y i) :=
        TauCeti.naiveHeight_le_two_pow_mul_mahlerMeasure (∑ i, y i)
    _ = 2 ^ (minpoly ℚ (∑ i, y i)).natDegree *
          NumberField.absMulHeight₁ (∑ i, y i) ^ (minpoly ℚ (∑ i, y i)).natDegree := by
        rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow]
    _ ≤ 2 ^ M * NumberField.absMulHeight₁ (∑ i, y i) ^ M :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hd_le)
          (pow_le_pow_right₀ h1 hd_le) (pow_nonneg (zero_le_one.trans h1) _) (by positivity)
    _ ≤ 2 ^ M * ((k : ℝ) * ∏ i, NumberField.absMulHeight₁ (y i)) ^ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h1) hsum_h M)
          (by positivity)
    _ = 2 ^ M * (k : ℝ) ^ M * ∏ i, NumberField.absMulHeight₁ (y i) ^ M := by
        rw [mul_pow, Finset.prod_pow]; ring
    _ ≤ 2 ^ M * (k : ℝ) ^ M *
          ∏ i, (Real.sqrt ((m i : ℝ) + 1) ^ M * TauCeti.naiveHeight (y i) ^ M) :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀
            (fun i _ ↦ pow_nonneg (zero_le_one.trans (NumberField.one_le_absMulHeight₁ _)) M)
            fun i _ ↦ hterm i)
          (by positivity)
    _ = A * (∏ i, TauCeti.naiveHeight (y i)) ^ M := by
        dsimp [A]
        simp_rw [Finset.prod_mul_distrib, Finset.prod_pow]
        ring
    _ ≤ A ^ k * (∏ i, TauCeti.naiveHeight (y i)) ^ M :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hA1.le (by omega)) hprod_nn

/-- Uniform bounded-degree naive height bound for finite sums in $\mathbb{C}_p$, with the
exponential constant depending only on the degree bound `r`. -/
theorem height_finsetSum_le_of_degree_le (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ∃ C > 0, ∀ {ι : Type*} (s : Finset ι) (y : ι → ℂ_[p]),
      (∀ i ∈ s, IsAlgebraic ℚ (y i)) →
      (∀ i ∈ s, (minpoly ℚ (y i)).natDegree ≤ r) →
      (minpoly ℚ (∑ i ∈ s, y i)).natDegree ≤ r →
      TauCeti.naiveHeight (∑ i ∈ s, y i) ≤
        Real.exp (C * s.card) * (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r := by
  let B : ℝ := 4 * Real.sqrt ((r : ℝ) + 1)
  let C : ℝ := max 1 (r * Real.log B)
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_left 1 _)
  have hB_pos : 0 < B := by positivity
  refine ⟨C, hCpos, fun {ι} s y hy hdeg_y hdeg_sum ↦ ?_⟩
  rcases Nat.eq_zero_or_pos s.card with hk0 | hk_pos
  · obtain rfl := Finset.card_eq_zero.mp hk0
    simp
  have hcard_le : (s.card : ℝ) ≤ (2 : ℝ) ^ s.card := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have hterm : ∀ i ∈ s, NumberField.absMulHeight₁ (y i) ≤
      Real.sqrt ((r : ℝ) + 1) * TauCeti.naiveHeight (y i) := fun i hi ↦
    absMulHeight₁_le_sqrt_mul_naiveHeight (hy i hi) (hdeg_y i hi)
  have hsum_h : NumberField.absMulHeight₁ (∑ i ∈ s, y i) ≤
      (2 * Real.sqrt ((r : ℝ) + 1)) ^ s.card * ∏ i ∈ s, TauCeti.naiveHeight (y i) := by
    calc NumberField.absMulHeight₁ (∑ i ∈ s, y i)
        ≤ (s.card : ℝ) * ∏ i ∈ s, NumberField.absMulHeight₁ (y i) :=
          absMulHeight₁_finsetSum_le s (Finset.card_pos.mp hk_pos) hy
      _ ≤ (2 : ℝ) ^ s.card * ∏ i ∈ s, (Real.sqrt ((r : ℝ) + 1) * TauCeti.naiveHeight (y i)) :=
          mul_le_mul hcard_le (Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans
            (NumberField.one_le_absMulHeight₁ _)) hterm)
            (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (NumberField.one_le_absMulHeight₁ _))
            (by positivity)
      _ = (2 * Real.sqrt ((r : ℝ) + 1)) ^ s.card * ∏ i ∈ s, TauCeti.naiveHeight (y i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
          ring
  have hd_le : (minpoly ℚ (∑ i ∈ s, y i)).natDegree ≤ r := hdeg_sum
  have h1 : 1 ≤ NumberField.absMulHeight₁ (∑ i ∈ s, y i) := NumberField.one_le_absMulHeight₁ _
  have hprodH_nn : 0 ≤ (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r :=
    pow_nonneg
      (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (TauCeti.one_le_naiveHeight (y i))) r
  have h2_pow : (2 : ℝ) ^ r ≤ ((2 : ℝ) ^ r) ^ s.card :=
    le_self_pow₀ (one_le_pow₀ (by norm_num)) hk_pos.ne'
  have hB_exp : B ^ (r * s.card) ≤ Real.exp (C * s.card) := by
    have hlog_le : (r : ℝ) * Real.log B * (s.card : ℝ) ≤ C * s.card := by
      gcongr
      exact le_max_right 1 _
    calc B ^ (r * s.card)
        = (Real.exp (Real.log B)) ^ (r * s.card) := by rw [Real.exp_log hB_pos]
      _ = Real.exp ((r : ℝ) * Real.log B * (s.card : ℝ)) := by
          rw [← Real.exp_nat_mul, Nat.cast_mul]
          ring_nf
      _ ≤ Real.exp (C * s.card) := Real.exp_le_exp.mpr hlog_le
  calc TauCeti.naiveHeight (∑ i ∈ s, y i)
      ≤ 2 ^ (minpoly ℚ (∑ i ∈ s, y i)).natDegree * TauCeti.mahlerMeasure (∑ i ∈ s, y i) :=
        TauCeti.naiveHeight_le_two_pow_mul_mahlerMeasure (∑ i ∈ s, y i)
    _ = 2 ^ (minpoly ℚ (∑ i ∈ s, y i)).natDegree *
          NumberField.absMulHeight₁ (∑ i ∈ s, y i) ^ (minpoly ℚ (∑ i ∈ s, y i)).natDegree := by
        rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow]
    _ ≤ 2 ^ r * NumberField.absMulHeight₁ (∑ i ∈ s, y i) ^ r :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hd_le)
          (pow_le_pow_right₀ h1 hd_le) (pow_nonneg (zero_le_one.trans h1) _) (by positivity)
    _ ≤ 2 ^ r * ((2 * Real.sqrt ((r : ℝ) + 1)) ^ s.card *
          ∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans h1) hsum_h r) (by positivity)
    _ = (2 : ℝ) ^ r * (2 * Real.sqrt ((r : ℝ) + 1)) ^ (r * s.card) *
          (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r := by
        rw [mul_pow, ← pow_mul, mul_comm s.card r]; ring
    _ ≤ ((2 : ℝ) ^ r) ^ s.card * (2 * Real.sqrt ((r : ℝ) + 1)) ^ (r * s.card) *
          (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_pow (by positivity)) hprodH_nn
    _ = B ^ (r * s.card) * (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r := by
        dsimp [B]
        rw [← pow_mul, ← mul_pow]
        ring
    _ ≤ Real.exp (C * s.card) * (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r :=
        mul_le_mul_of_nonneg_right hB_exp hprodH_nn

/-- Fixed-degree naive height bound for `Fin k`-indexed sums in $\mathbb{C}_p$, with exponential
constant depending only on `r`. -/
theorem height_sum_le_of_degree_le (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ∃ C > 0, ∀ (k : ℕ) (y : Fin k → ℂ_[p]),
      (∀ i, IsAlgebraic ℚ (y i)) →
      (∀ i, (minpoly ℚ (y i)).natDegree ≤ r) →
      (minpoly ℚ (∑ i, y i)).natDegree ≤ r →
      TauCeti.naiveHeight (∑ i, y i) ≤
        Real.exp (C * k) * (∏ i, TauCeti.naiveHeight (y i)) ^ r := by
  obtain ⟨C, hCpos, h⟩ := height_finsetSum_le_of_degree_le p r
  refine ⟨C, hCpos, fun k y hy hdeg_y hdeg_sum ↦ ?_⟩
  simpa using h Finset.univ y (fun i _ ↦ hy i) (fun i _ ↦ hdeg_y i) hdeg_sum

/-- Uniform bounded-degree naive height bound for finite products in $\mathbb{C}_p$, with the
exponential constant depending only on the degree bound `r`. -/
theorem height_finsetProd_le_of_degree_le (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ∃ C > 0, ∀ {ι : Type*} (s : Finset ι) (y : ι → ℂ_[p]),
      (∀ i ∈ s, IsAlgebraic ℚ (y i)) →
      (∀ i ∈ s, (minpoly ℚ (y i)).natDegree ≤ r) →
      (minpoly ℚ (∏ i ∈ s, y i)).natDegree ≤ r →
      TauCeti.naiveHeight (∏ i ∈ s, y i) ≤
        Real.exp (C * s.card) * (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r := by
  let B : ℝ := 2 * Real.sqrt ((r : ℝ) + 1)
  let C : ℝ := max 1 (r * Real.log B)
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_left 1 _)
  have hB_pos : 0 < B := by positivity
  refine ⟨C, hCpos, fun {ι} s y hy hdeg_y hdeg_prod ↦ ?_⟩
  rcases Nat.eq_zero_or_pos s.card with hk0 | hk_pos
  · obtain rfl := Finset.card_eq_zero.mp hk0
    simp
  have hterm : ∀ i ∈ s, NumberField.absMulHeight₁ (y i) ≤
      Real.sqrt ((r : ℝ) + 1) * TauCeti.naiveHeight (y i) := fun i hi ↦
    absMulHeight₁_le_sqrt_mul_naiveHeight (hy i hi) (hdeg_y i hi)
  have hprod_h : NumberField.absMulHeight₁ (∏ i ∈ s, y i) ≤
      Real.sqrt ((r : ℝ) + 1) ^ s.card * ∏ i ∈ s, TauCeti.naiveHeight (y i) := by
    calc NumberField.absMulHeight₁ (∏ i ∈ s, y i)
        ≤ ∏ i ∈ s, NumberField.absMulHeight₁ (y i) := absMulHeight₁_finsetProd_le s hy
      _ ≤ ∏ i ∈ s, (Real.sqrt ((r : ℝ) + 1) * TauCeti.naiveHeight (y i)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (NumberField.one_le_absMulHeight₁ _))
            hterm
      _ = Real.sqrt ((r : ℝ) + 1) ^ s.card * ∏ i ∈ s, TauCeti.naiveHeight (y i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hd_le : (minpoly ℚ (∏ i ∈ s, y i)).natDegree ≤ r := hdeg_prod
  have h1 : 1 ≤ NumberField.absMulHeight₁ (∏ i ∈ s, y i) := NumberField.one_le_absMulHeight₁ _
  have hprodH_nn : 0 ≤ (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r :=
    pow_nonneg
      (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (TauCeti.one_le_naiveHeight (y i))) r
  have h2_pow : (2 : ℝ) ^ r ≤ ((2 : ℝ) ^ r) ^ s.card :=
    le_self_pow₀ (one_le_pow₀ (by norm_num)) hk_pos.ne'
  have hB_exp : B ^ (r * s.card) ≤ Real.exp (C * s.card) := by
    have hlog_le : (r : ℝ) * Real.log B * (s.card : ℝ) ≤ C * s.card := by
      gcongr
      exact le_max_right 1 _
    calc B ^ (r * s.card)
        = (Real.exp (Real.log B)) ^ (r * s.card) := by rw [Real.exp_log hB_pos]
      _ = Real.exp ((r : ℝ) * Real.log B * (s.card : ℝ)) := by
          rw [← Real.exp_nat_mul, Nat.cast_mul]
          ring_nf
      _ ≤ Real.exp (C * s.card) := Real.exp_le_exp.mpr hlog_le
  calc TauCeti.naiveHeight (∏ i ∈ s, y i)
      ≤ 2 ^ (minpoly ℚ (∏ i ∈ s, y i)).natDegree * TauCeti.mahlerMeasure (∏ i ∈ s, y i) :=
        TauCeti.naiveHeight_le_two_pow_mul_mahlerMeasure (∏ i ∈ s, y i)
    _ = 2 ^ (minpoly ℚ (∏ i ∈ s, y i)).natDegree *
          NumberField.absMulHeight₁ (∏ i ∈ s, y i) ^ (minpoly ℚ (∏ i ∈ s, y i)).natDegree := by
        rw [TauCeti.mahlerMeasure_eq_absMulHeight₁_pow]
    _ ≤ 2 ^ r * NumberField.absMulHeight₁ (∏ i ∈ s, y i) ^ r :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hd_le)
          (pow_le_pow_right₀ h1 hd_le) (pow_nonneg (zero_le_one.trans h1) _) (by positivity)
    _ ≤ 2 ^ r * (Real.sqrt ((r : ℝ) + 1) ^ s.card * ∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans h1) hprod_h r) (by positivity)
    _ = (2 : ℝ) ^ r * Real.sqrt ((r : ℝ) + 1) ^ (r * s.card) *
          (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r := by
        rw [mul_pow, ← pow_mul, mul_comm s.card r]; ring
    _ ≤ ((2 : ℝ) ^ r) ^ s.card * Real.sqrt ((r : ℝ) + 1) ^ (r * s.card) *
          (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_pow (by positivity)) hprodH_nn
    _ = B ^ (r * s.card) * (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r := by
        dsimp [B]
        rw [← pow_mul, ← mul_pow]
    _ ≤ Real.exp (C * s.card) * (∏ i ∈ s, TauCeti.naiveHeight (y i)) ^ r :=
        mul_le_mul_of_nonneg_right hB_exp hprodH_nn

/-- Fixed-degree naive height bound for `Fin k`-indexed products in $\mathbb{C}_p$, with
exponential constant depending only on `r`. -/
theorem height_prod_le_of_degree_le (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ∃ C > 0, ∀ (k : ℕ) (y : Fin k → ℂ_[p]),
      (∀ i, IsAlgebraic ℚ (y i)) →
      (∀ i, (minpoly ℚ (y i)).natDegree ≤ r) →
      (minpoly ℚ (∏ i, y i)).natDegree ≤ r →
      TauCeti.naiveHeight (∏ i, y i) ≤
        Real.exp (C * k) * (∏ i, TauCeti.naiveHeight (y i)) ^ r := by
  obtain ⟨C, hCpos, h⟩ := height_finsetProd_le_of_degree_le p r
  refine ⟨C, hCpos, fun k y hy hdeg_y hdeg_prod ↦ ?_⟩
  simpa using h Finset.univ y (fun i _ ↦ hy i) (fun i _ ↦ hdeg_y i) hdeg_prod

end HeightBounds

end Papers.arxiv_2407_13015
