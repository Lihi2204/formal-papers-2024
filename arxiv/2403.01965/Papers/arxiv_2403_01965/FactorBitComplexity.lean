module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Varun Ramanathan, Ramprasad
   Saptharishi, Ben Lee Volk, "Towards Deterministic Algorithms for Constant-Depth Factors of
   Constant-Depth Circuits", arXiv:2403.01965, https://arxiv.org/abs/2403.01965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01965.AlgebraPrelims
public import Papers.arxiv_2403_01965.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Complexity Bounds for Monic Rational Factors (`arXiv:2403.01965`)

This module proves Cauchy/Gauss bit-complexity bounds (`polyBitComplexity_monic_factor_le`) for
monic factors in `ℚ[X]` of a monic polynomial `f ∈ ℚ[X]`, used in the analysis of univariate
factorization and Newton-iteration constants in Algorithm 1.
-/

public section

namespace Papers.arxiv_2403_01965

open Finset

/-! ### Bit-complexity bound for monic rational factors -/

private theorem complex_root_norm_le {f : Polynomial ℚ} (hf : f.Monic) {z : ℂ}
    (hz : (f.map (Rat.castHom ℂ)).IsRoot z) :
    ‖z‖ ≤ 1 + ∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖ := by
  by_cases h1 : ‖z‖ ≤ 1
  · exact h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  · push Not at h1
    have hpos : 0 < ‖z‖ := by linarith
    set fC := f.map (Rat.castHom ℂ)
    have hfC_deg : fC.natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Rat.cast_injective f
    have hfC_lc : fC.coeff f.natDegree = 1 := by
      simp [fC, hf.leadingCoeff]
    have hsum : z ^ f.natDegree = -(∑ i ∈ range f.natDegree, (f.coeff i : ℂ) * z ^ i) := by
      have heval := hz.eq_zero
      rw [Polynomial.eval_eq_sum_range, hfC_deg, sum_range_succ, hfC_lc, one_mul] at heval
      have hterms : ∑ i ∈ range f.natDegree, fC.coeff i * z ^ i =
          ∑ i ∈ range f.natDegree, (f.coeff i : ℂ) * z ^ i :=
        sum_congr rfl fun i _ => by simp [fC]
      rw [hterms] at heval
      linear_combination heval
    have hpow : ‖z‖ ^ f.natDegree ≤
        (∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖) * ‖z‖ ^ (f.natDegree - 1) := by
      calc ‖z‖ ^ f.natDegree = ‖z ^ f.natDegree‖ := (norm_pow z _).symm
        _ = ‖-(∑ i ∈ range f.natDegree, (f.coeff i : ℂ) * z ^ i)‖ := by rw [hsum]
        _ = ‖∑ i ∈ range f.natDegree, (f.coeff i : ℂ) * z ^ i‖ := norm_neg _
        _ ≤ ∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ) * z ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖ * ‖z‖ ^ (f.natDegree - 1) := by
            refine sum_le_sum fun i hi => ?_
            rw [norm_mul, norm_pow]
            have hilt : i ≤ f.natDegree - 1 := by have := mem_range.1 hi; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hilt) (norm_nonneg _)
        _ = (∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖) * ‖z‖ ^ (f.natDegree - 1) :=
            (Finset.sum_mul _ _ _).symm
    have hdeg_pos : 1 ≤ f.natDegree := by
      by_contra h0
      have hd0 : f.natDegree = 0 := by omega
      rw [hd0, pow_zero, range_zero, sum_empty, neg_zero] at hsum
      exact one_ne_zero hsum
    have hsplit : ‖z‖ ^ f.natDegree = ‖z‖ * ‖z‖ ^ (f.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hdeg_pos]
    rw [hsplit] at hpow
    have hle : ‖z‖ ≤ ∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖ :=
      le_of_mul_le_mul_right hpow (pow_pos hpos _)
    linarith

private theorem prod_X_sub_C_coeff_norm_le (s : Multiset ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hs : ∀ a ∈ s, ‖a‖ ≤ R) :
    ∀ k, ‖((s.map fun a => Polynomial.X - Polynomial.C a).prod).coeff k‖ ≤ (R + 1) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero,
      Polynomial.coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    intro k
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    set P := (s.map fun b => Polynomial.X - Polynomial.C b).prod
    have hXmul : (Polynomial.X * P).coeff k = if k = 0 then 0 else P.coeff (k - 1) := by
      cases k with
      | zero => simp
      | succ k => simp [Polynomial.coeff_X_mul]
    have hcoeff : ((Polynomial.X - Polynomial.C a) * P).coeff k =
        (if k = 0 then 0 else P.coeff (k - 1)) - a * P.coeff k := by
      rw [sub_mul, Polynomial.coeff_sub, hXmul, Polynomial.coeff_C_mul]
    rw [hcoeff]
    have ha : ‖a‖ ≤ R := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, ‖b‖ ≤ R := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have h1 : ‖if k = 0 then (0 : ℂ) else P.coeff (k - 1)‖ ≤ (R + 1) ^ s.card := by
      split_ifs
      · rw [norm_zero]; positivity
      · exact ih hs' (k - 1)
    have h2 : ‖a * P.coeff k‖ ≤ R * (R + 1) ^ s.card := by
      rw [norm_mul]
      exact mul_le_mul ha (ih hs' k) (norm_nonneg _) hR
    calc ‖(if k = 0 then (0 : ℂ) else P.coeff (k - 1)) - a * P.coeff k‖
        ≤ ‖if k = 0 then (0 : ℂ) else P.coeff (k - 1)‖ + ‖a * P.coeff k‖ := norm_sub_le _ _
      _ ≤ (R + 1) ^ s.card + R * (R + 1) ^ s.card := add_le_add h1 h2
      _ = (R + 1) * (R + 1) ^ s.card := by ring

/-- **Polynomial bit-complexity bound for monic rational factors**:
if `g ∣ f` are monic polynomials in `ℚ[X]` with `f.natDegree ≤ D` and `polyBitComplexity f ≤ B`,
then `polyBitComplexity g ≤ 4 * (D + 1) ^ 2 * (B + D + 2) + 3 * (D + 1)`. -/
theorem polyBitComplexity_monic_factor_le {f g : Polynomial ℚ} (hf : f.Monic) (hg : g.Monic)
    (hdvd : g ∣ f) {D B : ℕ} (hD : f.natDegree ≤ D) (hB : polyBitComplexity f ≤ B) :
    polyBitComplexity g ≤ 4 * (D + 1) ^ 2 * (B + D + 2) + 3 * (D + 1) := by
  classical
  have hgD : g.natDegree ≤ D := (Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero).trans hD
  -- Common denominator clearing all coefficients of `f`.
  let M : ℕ := ∏ i ∈ range (f.natDegree + 1), (f.coeff i).den
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => (f.coeff i).pos
  have hM_le : M ≤ 2 ^ B := by
    have hlog_sum : ∑ i ∈ range (f.natDegree + 1), (Nat.log 2 (f.coeff i).den + 1) ≤ B := by
      calc ∑ i ∈ range (f.natDegree + 1), (Nat.log 2 (f.coeff i).den + 1)
          ≤ ∑ i ∈ range (f.natDegree + 1), ratBitComplexity (f.coeff i) :=
            sum_le_sum fun i _ => by rw [ratBitComplexity_eq_add]; omega
        _ = polyBitComplexity f := rfl
        _ ≤ B := hB
    calc M = ∏ i ∈ range (f.natDegree + 1), (f.coeff i).den := rfl
      _ ≤ ∏ i ∈ range (f.natDegree + 1), 2 ^ (Nat.log 2 (f.coeff i).den + 1) :=
          Finset.prod_le_prod fun i _ =>
            (Nat.lt_pow_succ_log_self one_lt_two _).le
      _ = 2 ^ ∑ i ∈ range (f.natDegree + 1), (Nat.log 2 (f.coeff i).den + 1) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right two_pos hlog_sum
  have hMf_int : ∀ i, ∃ z : ℤ, ((z : ℚ)) = (M : ℚ) * f.coeff i := by
    intro i
    by_cases hi : i < f.natDegree + 1
    · have hdvd_den : (f.coeff i).den ∣ M :=
        Finset.dvd_prod_of_mem (fun j => (f.coeff j).den) (mem_range.2 hi)
      obtain ⟨c, hc⟩ := hdvd_den
      refine ⟨(f.coeff i).num * (c : ℤ), ?_⟩
      have hden0 : ((f.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (f.coeff i).pos.ne'
      have hq : f.coeff i = ((f.coeff i).num : ℚ) / ((f.coeff i).den : ℚ) :=
        (Rat.num_div_den (f.coeff i)).symm
      conv_rhs => rw [hq]
      rw [hc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      field_simp [hden0]
    · refine ⟨0, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, Int.cast_zero]
  let scalePoly (p : Polynomial ℚ) : Polynomial ℚ :=
    ∑ i ∈ range (p.natDegree + 1), Polynomial.monomial i ((M : ℚ) ^ (p.natDegree - i) * p.coeff i)
  have hscale_coeff : ∀ p k, (scalePoly p).coeff k =
      if k ≤ p.natDegree then (M : ℚ) ^ (p.natDegree - k) * p.coeff k else 0 := by
    intro p k
    dsimp only [scalePoly]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k ≤ p.natDegree
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk]
      · intro h; exact absurd (mem_range.2 (Nat.lt_succ_of_le hk)) h
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hlt : b < p.natDegree + 1 := mem_range.1 hb
      have hne : b ≠ k := by omega
      simp [hne]
  have hscale_eval : ∀ (p : Polynomial ℚ),
      scalePoly p = Polynomial.C ((M : ℚ) ^ p.natDegree) *
        p.comp (Polynomial.C ((M : ℚ)⁻¹) * Polynomial.X) := by
    intro p
    have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM_pos.ne'
    ext k
    rw [hscale_coeff, Polynomial.coeff_C_mul]
    have hcomp_coeff : (p.comp (Polynomial.C ((M : ℚ)⁻¹) * Polynomial.X)).coeff k =
        p.coeff k * ((M : ℚ)⁻¹) ^ k := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      rw [Polynomial.sum_comp]
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        mul_pow, ← map_pow, ← mul_assoc,
        Polynomial.finsetSum_coeff, Polynomial.coeff_mul_X_pow', Polynomial.coeff_C_mul]
      by_cases hk : k < p.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk
          by_cases hbk' : b ≤ k
          · simp [Polynomial.coeff_C, show k - b ≠ 0 by omega]
          · simp [hbk']
        · intro h; exact absurd (mem_range.2 hk) h
      · refine (Finset.sum_eq_zero fun b hb => ?_).trans ?_
        · have hblt : b < p.natDegree + 1 := mem_range.1 hb
          have hle : b ≤ k := by omega
          simp [hle, Polynomial.coeff_C, show k - b ≠ 0 by omega]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [hcomp_coeff]
    by_cases hk : k ≤ p.natDegree
    · rw [ite_eq_left hk]
      have hpow : (M : ℚ) ^ p.natDegree * ((M : ℚ)⁻¹) ^ k = (M : ℚ) ^ (p.natDegree - k) := by
        rw [inv_pow]
        conv_lhs => rw [← Nat.sub_add_cancel hk]
        rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hM0), mul_one]
      calc (M : ℚ) ^ (p.natDegree - k) * p.coeff k
          = (M : ℚ) ^ p.natDegree * ((M : ℚ)⁻¹) ^ k * p.coeff k := by rw [hpow]
        _ = (M : ℚ) ^ p.natDegree * (p.coeff k * ((M : ℚ)⁻¹) ^ k) := by ring
    · rw [ite_eq_right hk, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, mul_zero]
  have hf_int_lift : ∃ fZ : Polynomial ℤ, fZ.Monic ∧ fZ.map (Int.castRingHom ℚ) = scalePoly f := by
    choose z hz using hMf_int
    let fZ : Polynomial ℤ :=
      Polynomial.X ^ f.natDegree +
        ∑ i ∈ range f.natDegree, Polynomial.monomial i ((M : ℤ) ^ (f.natDegree - i - 1) * z i)
    refine ⟨fZ, ?_, ?_⟩
    · have hsum_deg : (∑ i ∈ range f.natDegree,
          Polynomial.monomial i ((M : ℤ) ^ (f.natDegree - i - 1) * z i)).degree <
          (Polynomial.X ^ f.natDegree : Polynomial ℤ).degree := by
        rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i hi
        exact (Polynomial.degree_monomial_le i _).trans_lt (WithBot.coe_lt_coe.2 (mem_range.1 hi))
      exact (Polynomial.monic_X_pow f.natDegree).add_of_left hsum_deg
    · ext k
      rw [Polynomial.coeff_map, hscale_coeff]
      simp only [fZ, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial, Finsupp.single_apply, eq_intCast]
      by_cases hkeq : k = f.natDegree
      · subst hkeq
        rw [ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul, hf.coeff_natDegree]
        have hzero : ∑ i ∈ range f.natDegree,
            (if i = f.natDegree then (M : ℤ) ^ (f.natDegree - i - 1) * z i else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hlt : i < f.natDegree := mem_range.1 hi
            simp [show i ≠ f.natDegree by omega]
        rw [hzero]
        simp
      · by_cases hklt : k < f.natDegree
        · rw [ite_eq_left hklt.le, ite_eq_right hkeq, zero_add]
          rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hz k, ← mul_assoc]
            rw [← pow_succ, show f.natDegree - k - 1 + 1 = f.natDegree - k by omega]
          · intro b _ hbk; simp [hbk]
          · intro h; exact absurd (mem_range.2 hklt) h
        · rw [ite_eq_right hkeq, zero_add, ite_eq_right (by omega)]
          have hzero : ∑ i ∈ range f.natDegree,
              (if i = k then (M : ℤ) ^ (f.natDegree - i - 1) * z i else 0) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hlt : i < f.natDegree := mem_range.1 hi
              simp [show i ≠ k by omega]
          rw [hzero, Int.cast_zero]
  obtain ⟨fZ, hfZ_monic, hfZ_map⟩ := hf_int_lift
  have hg_scale_monic : (scalePoly g).Monic := by
    have hdeg_le : (scalePoly g).natDegree ≤ g.natDegree :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
        rw [hscale_coeff, ite_eq_right (by omega)]
    have hcoeff_top : (scalePoly g).coeff g.natDegree = 1 := by
      rw [hscale_coeff, ite_eq_left le_rfl, Nat.sub_self, pow_zero, one_mul, hg.coeff_natDegree]
    have hdeg_eq : (scalePoly g).natDegree = g.natDegree :=
      le_antisymm hdeg_le
        (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_top]
  have hg_scale_dvd : scalePoly g ∣ fZ.map (algebraMap ℤ ℚ) := by
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hf.ne_zero hq
    refine ⟨scalePoly q, ?_⟩
    change fZ.map (Int.castRingHom ℚ) = scalePoly g * scalePoly q
    rw [hfZ_map, hscale_eval f, hscale_eval g, hscale_eval q, hq, Polynomial.mul_comp,
      Polynomial.natDegree_mul hg.ne_zero hq0, pow_add, map_mul]
    ring
  obtain ⟨gZ, hgZ_eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hfZ_monic hg_scale_dvd
  rw [hg_scale_monic.leadingCoeff, map_one, mul_one] at hgZ_eq
  -- Every coefficient `g.coeff k` satisfies `(g.coeff k).den ≤ M ^ g.natDegree`!
  have hden_g_le : ∀ k, (g.coeff k).den ≤ 2 ^ (D * B) := by
    intro k
    by_cases hk : k ≤ g.natDegree
    · have hEq : ((gZ.coeff k : ℚ)) = (M : ℚ) ^ (g.natDegree - k) * g.coeff k := by
        have := congrArg (fun p : Polynomial ℚ => p.coeff k) hgZ_eq
        rw [Polynomial.coeff_map, hscale_coeff, ite_eq_left hk] at this
        exact this
      have hMpow_ne : ((M ^ (g.natDegree - k) : ℕ) : ℤ) ≠ 0 :=
        Int.natCast_ne_zero.2 (pow_ne_zero _ hM_pos.ne')
      have hg_div : g.coeff k = (gZ.coeff k : ℚ) / (((M ^ (g.natDegree - k) : ℕ) : ℤ) : ℚ) := by
        rw [Int.cast_natCast, hEq, Nat.cast_pow]
        have hM0 : (M : ℚ) ^ (g.natDegree - k) ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.2 hM_pos.ne')
        field_simp [hM0]
      have hden_le : (g.coeff k).den ≤ M ^ (g.natDegree - k) := by
        have h1 := (rat_num_den_le_of_div (gZ.coeff k) ((M ^ (g.natDegree - k) : ℕ) : ℤ)
          hMpow_ne).2
        rw [← hg_div] at h1
        simpa using h1
      calc (g.coeff k).den ≤ M ^ (g.natDegree - k) := hden_le
        _ ≤ (2 ^ B) ^ (g.natDegree - k) := Nat.pow_le_pow_left hM_le _
        _ = 2 ^ (B * (g.natDegree - k)) := by rw [← pow_mul]
        _ ≤ 2 ^ (D * B) := Nat.pow_le_pow_right two_pos (by
            rw [mul_comm D B]; exact Nat.mul_le_mul_left B ((Nat.sub_le _ _).trans hgD))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Nat.one_le_two_pow
  -- Bound the complex norm of every coefficient of `g` via Cauchy's root bound!
  have hsum_f_norm : ∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖ ≤ (D : ℝ) * (2 : ℝ) ^ B := by
    have hcoeff_norm : ∀ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖ ≤ (2 : ℝ) ^ B := by
      intro i hi
      have hilt : i < f.natDegree + 1 := Nat.lt_succ_of_lt (mem_range.1 hi)
      have hlog_num : Nat.log 2 (f.coeff i).num.natAbs < B := by
        have hle : ratBitComplexity (f.coeff i) ≤ B :=
          (single_le_sum (f := fun j => ratBitComplexity (f.coeff j))
            (fun _ _ => Nat.zero_le _) (mem_range.2 hilt)).trans hB
        rw [ratBitComplexity_eq_add] at hle
        omega
      have hnum_le : ((f.coeff i).num.natAbs : ℝ) ≤ (2 : ℝ) ^ B := by
        have hlt : (f.coeff i).num.natAbs < 2 ^ (Nat.log 2 (f.coeff i).num.natAbs + 1) :=
          Nat.lt_pow_succ_log_self one_lt_two _
        have hle2 : (f.coeff i).num.natAbs ≤ 2 ^ B :=
          hlt.le.trans (Nat.pow_le_pow_right two_pos (by omega))
        exact_mod_cast hle2
      have hden1 : (1 : ℝ) ≤ ((f.coeff i).den : ℝ) := by exact_mod_cast (f.coeff i).pos
      rw [Complex.norm_ratCast, Rat.cast_def, abs_div,
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact (div_le_self (Nat.cast_nonneg _) hden1).trans hnum_le
    calc ∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖
        ≤ ∑ _i ∈ range f.natDegree, (2 : ℝ) ^ B := sum_le_sum hcoeff_norm
      _ = (f.natDegree : ℝ) * (2 : ℝ) ^ B := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (D : ℝ) * (2 : ℝ) ^ B :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (by positivity)
  let R : ℝ := 1 + ∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖
  have hR_le : R + 1 ≤ (2 : ℝ) ^ (B + D + 2) := by
    have hD2 : (D : ℝ) + 2 ≤ (2 : ℝ) ^ (D + 2) := by
      have : D + 2 ≤ 2 ^ (D + 2) := Nat.lt_two_pow_self.le
      exact_mod_cast this
    have h1 : (2 : ℝ) ≤ 2 * (2 : ℝ) ^ B := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
      linarith
    calc R + 1 = 2 + ∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖ := by ring
      _ ≤ 2 * (2 : ℝ) ^ B + (D : ℝ) * (2 : ℝ) ^ B := by linarith
      _ = ((D : ℝ) + 2) * (2 : ℝ) ^ B := by ring
      _ ≤ (2 : ℝ) ^ (D + 2) * (2 : ℝ) ^ B :=
          mul_le_mul_of_nonneg_right hD2 (by positivity)
      _ = (2 : ℝ) ^ (B + D + 2) := by rw [← pow_add]; congr 1; omega
  have hnum_g_le : ∀ k, (g.coeff k).num.natAbs ≤ 2 ^ (D * (B + D + 2) + D * B) := by
    intro k
    let gC := g.map (Rat.castHom ℂ)
    have hgC_monic : gC.Monic := hg.map _
    have hgC_splits : gC.Splits := IsAlgClosed.splits gC
    have hgC_eq : gC = (gC.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
      simpa [hgC_monic.leadingCoeff] using hgC_splits.eq_prod_roots
    have hroots_bound : ∀ a ∈ gC.roots, ‖a‖ ≤ R := by
      intro a ha
      have hroot_g : gC.IsRoot a := (Polynomial.mem_roots hgC_monic.ne_zero).1 ha
      have hroot_f : (f.map (Rat.castHom ℂ)).IsRoot a := by
        obtain ⟨q, hq⟩ := hdvd
        rw [Polynomial.IsRoot, hq, Polynomial.map_mul, Polynomial.eval_mul]
        change gC.eval a * _ = 0
        rw [hroot_g.eq_zero, zero_mul]
      exact complex_root_norm_le hf hroot_f
    have hcoeff_norm : ‖(g.coeff k : ℂ)‖ ≤ (2 : ℝ) ^ (D * (B + D + 2)) := by
      have h1 : ‖gC.coeff k‖ ≤ (R + 1) ^ gC.roots.card := by
        conv_lhs => rw [hgC_eq]
        exact prod_X_sub_C_coeff_norm_le gC.roots R
          (by positivity : 0 ≤ 1 + ∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖) hroots_bound k
      have hcard : gC.roots.card = g.natDegree := by
        rw [← hgC_splits.natDegree_eq_card_roots,
          Polynomial.natDegree_map_eq_of_injective Rat.cast_injective]
      have hR1_ge : (1 : ℝ) ≤ R + 1 := by
        have : 0 ≤ ∑ i ∈ range f.natDegree, ‖(f.coeff i : ℂ)‖ :=
          Finset.sum_nonneg fun _ _ => norm_nonneg _
        linarith
      calc ‖(g.coeff k : ℂ)‖ = ‖gC.coeff k‖ := by simp [gC]
        _ ≤ (R + 1) ^ g.natDegree := hcard ▸ h1
        _ ≤ ((2 : ℝ) ^ (B + D + 2)) ^ g.natDegree :=
            pow_le_pow_left₀ (by linarith) hR_le _
        _ ≤ ((2 : ℝ) ^ (B + D + 2)) ^ D :=
            pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hgD
        _ = (2 : ℝ) ^ (D * (B + D + 2)) := by rw [← pow_mul, mul_comm]
    have hnum_real : ((g.coeff k).num.natAbs : ℝ) ≤
        ((2 ^ (D * (B + D + 2) + D * B) : ℕ) : ℝ) := by
      have hden_pos : (0 : ℝ) < ((g.coeff k).den : ℝ) := by exact_mod_cast (g.coeff k).pos
      have hnum_eq : ((g.coeff k).num.natAbs : ℝ) = ‖(g.coeff k : ℂ)‖ * ((g.coeff k).den : ℝ) := by
        rw [Complex.norm_ratCast, Rat.cast_def, abs_div,
          abs_of_pos hden_pos, div_mul_cancel₀ _ hden_pos.ne',
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hnum_eq]
      have hden_r : ((g.coeff k).den : ℝ) ≤ (2 : ℝ) ^ (D * B) := by exact_mod_cast hden_g_le k
      calc ‖(g.coeff k : ℂ)‖ * ((g.coeff k).den : ℝ)
          ≤ (2 : ℝ) ^ (D * (B + D + 2)) * (2 : ℝ) ^ (D * B) :=
            mul_le_mul hcoeff_norm hden_r hden_pos.le (by positivity)
        _ = ((2 ^ (D * (B + D + 2) + D * B) : ℕ) : ℝ) := by rw [← pow_add]; push_cast; rfl
    exact_mod_cast hnum_real
  -- Sum bit-complexities across all coefficients of `g`.
  rw [polyBitComplexity_eq_sum]
  have hterm : ∀ k ∈ range (g.natDegree + 1),
      ratBitComplexity (g.coeff k) ≤ 3 * D * (B + D + 2) + 3 := by
    intro k _
    rw [ratBitComplexity_eq_add]
    have h1 : Nat.log 2 (g.coeff k).num.natAbs ≤ D * (B + D + 2) + D * B :=
      (Nat.log_mono_right (hnum_g_le k)).trans (by rw [Nat.log_pow one_lt_two])
    have h2 : Nat.log 2 (g.coeff k).den ≤ D * B :=
      (Nat.log_mono_right (hden_g_le k)).trans (by rw [Nat.log_pow one_lt_two])
    nlinarith
  calc ∑ k ∈ range (g.natDegree + 1), ratBitComplexity (g.coeff k)
      ≤ ∑ _k ∈ range (g.natDegree + 1), (3 * D * (B + D + 2) + 3) := sum_le_sum hterm
    _ = (g.natDegree + 1) * (3 * D * (B + D + 2) + 3) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ (D + 1) * (3 * D * (B + D + 2) + 3) := Nat.mul_le_mul_right _ (Nat.succ_le_succ hgD)
    _ ≤ 4 * (D + 1) ^ 2 * (B + D + 2) + 3 * (D + 1) := by nlinarith

end Papers.arxiv_2403_01965

end
