module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Fast Algorithm for
   Denumerants with Three Variables", arXiv:2406.18955 (v1), https://arxiv.org/abs/2406.18955v1,
   DOI: https://doi.org/10.1016/j.jsc.2024.102414. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Denumerant.ConstantTerm
public import Mathlib.RingTheory.PowerSeries.Expand

import Mathlib.Data.Int.GCD

/-!
# Coprime Parameter Reductions for Three-Variable Denumerants

This module formalizes Section 3.1 of *A Fast Algorithm for Denumerants with Three Variables*
(`arXiv:2406.18955v1`) by Feihu Liu and Guoce Xin.

## Main declarations

- `Papers.arxiv_2406_18955.lemma_abprime`: Lemma 3.1, reducing
  `CT_λ(F(λ^g) λ^{-n} / (1 - λ^c))` to `CT_λ(F(λ) λ^{(-n + tc)/g} / (1 - λ^c))`.
- `Papers.arxiv_2406_18955.denumerant_reduce_gcd_ab`: Equation `\label{PrimeToAB}`, dividing
  `(a, b)` by `g₃ = gcd(a, b)`.
- `Papers.arxiv_2406_18955.denumerant_reduce_pairwise_coprime`: Equation `\label{PireWsiePrime}`,
  iterated reduction from `gcd(a, b, c) = 1` to pairwise coprime weights.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 3.1: `lemma_abprime`.
  - Section 3.1: `denumerant_reduce_gcd_ab`.
  - Section 3.1: `denumerant_reduce_pairwise_coprime`.

## Formalization Notes

None.
-/

public section

open scoped LaurentSeries PowerSeries

namespace Papers.arxiv_2406_18955

section CoprimeReduction

private lemma constTerm_expand_mul_inv_one_sub {K : Type*} [Field K] (F : K⟦X⟧) (n : ℤ)
    {g c : ℕ} (hg : 0 < g) (hc : 0 < c) (hcop : Nat.Coprime g c) {t : ℕ} (ht_lt : t < g)
    (ht_mod : (g : ℤ) ∣ -(n : ℤ) + (t : ℤ) * (c : ℤ)) :
    LaurentSeries.constTerm
        (((PowerSeries.expand g hg.ne' F : K⟦X⟧) : K⸨X⸩) * HahnSeries.single (-n) (1 : K) *
          ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K))⁻¹) =
      LaurentSeries.constTerm
        ((F : K⸨X⸩) * HahnSeries.single ((-(n : ℤ) + (t : ℤ) * (c : ℤ)) / (g : ℤ)) (1 : K) *
          ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K))⁻¹) := by
  let geomC : K⟦X⟧ := PowerSeries.mk fun k : ℕ ↦ if c ∣ k then (1 : K) else 0
  have hgeomC_inv : ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K))⁻¹ = (geomC : K⸨X⸩) := by
    simpa [geomC, one_smul] using LaurentSeries.inv_one_sub_smul_single (K := K) hc (1 : K)
  have hgeom_sum :
      ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K))⁻¹ =
        (∑ r ∈ Finset.range g, HahnSeries.single (r * c : ℤ) (1 : K)) *
          ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K))⁻¹ := by
    have hcg_pos : 0 < c * g := Nat.mul_pos hc hg
    have hne : ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K)) ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) h0
      have hne0 : (0 : ℤ) ≠ (c : ℤ) * (g : ℤ) := by positivity
      simp [hne0] at hc0
    have hmul_geom :
        ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K)) *
          (∑ r ∈ Finset.range g, HahnSeries.single (r * c : ℤ) (1 : K)) =
          (1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K) := by
      have hpow : ∀ r : ℕ, (HahnSeries.single (c : ℤ) (1 : K)) ^ r =
          HahnSeries.single (r * c : ℤ) (1 : K) := fun r ↦ by
        rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, mul_comm]
      simp_rw [← hpow]
      rw [mul_neg_geom_sum]
      congr 1
      rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow, ← Nat.cast_mul, mul_comm g c]
    have hne_c : ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K)) ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) h0
      have hne0 : (0 : ℤ) ≠ (c : ℤ) := by omega
      simp [hne0] at hc0
    calc
      ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K))⁻¹
          = ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K))⁻¹ *
              (((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K)) *
                ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K))⁻¹) := by
            rw [mul_inv_cancel₀ hne, mul_one]
      _ = ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K))⁻¹ *
            ((((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K)) *
              (∑ r ∈ Finset.range g, HahnSeries.single (r * c : ℤ) (1 : K))) *
              ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K))⁻¹) := by
            rw [hmul_geom]
      _ = (((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K))⁻¹ *
            ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K))) *
              (∑ r ∈ Finset.range g, HahnSeries.single (r * c : ℤ) (1 : K)) *
              ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K))⁻¹ := by ring
      _ = (∑ r ∈ Finset.range g, HahnSeries.single (r * c : ℤ) (1 : K)) *
            ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K))⁻¹ := by
            rw [inv_mul_cancel₀ hne_c, one_mul]
  have hexp_inv :
      ((PowerSeries.expand g hg.ne' F : K⟦X⟧) : K⸨X⸩) *
          ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K))⁻¹ =
        ((PowerSeries.expand g hg.ne' (F * geomC) : K⟦X⟧) : K⸨X⸩) := by
    have hgeom_cg : ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K))⁻¹ =
        ((PowerSeries.expand g hg.ne' geomC : K⟦X⟧) : K⸨X⸩) := by
      rw [show ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K))⁻¹ =
          ((PowerSeries.mk fun k : ℕ ↦ if c * g ∣ k then (1 : K) else 0 : K⟦X⟧) : K⸨X⸩) by
        simpa [one_smul] using LaurentSeries.inv_one_sub_smul_single (K := K) (Nat.mul_pos hc hg) 1]
      congr 1
      ext k
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_expand]
      by_cases hgk : g ∣ k
      · rw [ite_eq_left hgk, PowerSeries.coeff_mk]
        rcases hgk with ⟨m, rfl⟩
        rw [Nat.mul_div_cancel_left _ hg]
        by_cases hcm : c ∣ m
        · rw [ite_eq_left hcm, ite_eq_left (by rcases hcm with ⟨q, rfl⟩; exact ⟨q, by ring⟩)]
        · rw [ite_eq_right hcm, ite_eq_right]
          intro hcg
          rcases hcg with ⟨q, hq⟩
          exact hcm ⟨q, Nat.mul_left_cancel hg (by linear_combination hq)⟩
      · rw [ite_eq_right hgk, ite_eq_right]
        intro hcg
        exact hgk (dvd_trans (dvd_mul_left g c) hcg)
    rw [hgeom_cg, ← PowerSeries.coe_mul, ← map_mul]
  conv_lhs => rw [hgeom_sum]
  have hreord : ((PowerSeries.expand g hg.ne' F : K⟦X⟧) : K⸨X⸩) * HahnSeries.single (-n) (1 : K) *
      ((∑ r ∈ Finset.range g, HahnSeries.single (r * c : ℤ) (1 : K)) *
        ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K))⁻¹) =
      ∑ r ∈ Finset.range g,
        HahnSeries.single (-n + (r : ℤ) * (c : ℤ)) (1 : K) *
          ((PowerSeries.expand g hg.ne' (F * geomC) : K⟦X⟧) : K⸨X⸩) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    calc
      ((PowerSeries.expand g hg.ne' F : K⟦X⟧) : K⸨X⸩) * HahnSeries.single (-n) (1 : K) *
          (HahnSeries.single ((r * c : ℕ) : ℤ) (1 : K) *
            ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K))⁻¹)
          = (HahnSeries.single (-n) (1 : K) * HahnSeries.single ((r * c : ℕ) : ℤ) (1 : K)) *
              (((PowerSeries.expand g hg.ne' F : K⟦X⟧) : K⸨X⸩) *
                ((1 : K⸨X⸩) - HahnSeries.single ((c * g : ℕ) : ℤ) (1 : K))⁻¹) := by ring
      _ = HahnSeries.single (-n + (r : ℤ) * (c : ℤ)) (1 : K) *
            ((PowerSeries.expand g hg.ne' (F * geomC) : K⟦X⟧) : K⸨X⸩) := by
          rw [HahnSeries.single_mul_single, one_mul, Nat.cast_mul, hexp_inv]
  rw [hreord]
  simp_rw [LaurentSeries.constTerm_def, HahnSeries.coeff_sum]
  have hsingle_term :
      ∑ r ∈ Finset.range g,
        (HahnSeries.single (-n + (r : ℤ) * (c : ℤ)) (1 : K) *
          ((PowerSeries.expand g hg.ne' (F * geomC) : K⟦X⟧) : K⸨X⸩)).coeff 0 =
        (HahnSeries.single (-n + (t : ℤ) * (c : ℤ)) (1 : K) *
          ((PowerSeries.expand g hg.ne' (F * geomC) : K⟦X⟧) : K⸨X⸩)).coeff 0 := by
    refine Finset.sum_eq_single t ?_ (fun hnt ↦ absurd (Finset.mem_range.mpr ht_lt) hnt)
    intro r hr hrt
    have hr_lt : r < g := Finset.mem_range.mp hr
    rw [HahnSeries.coeff_single_mul, one_mul, zero_sub]
    by_cases hneg : -( -n + (r : ℤ) * (c : ℤ)) < 0
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      intro ⟨m, hm⟩
      simp only [Nat.castOrderEmbedding_apply] at hm
      omega
    · push Not at hneg
      have hnot_dvd : ¬ g ∣ (-( -n + (r : ℤ) * (c : ℤ))).natAbs := by
        intro hd
        have hd_int : (g : ℤ) ∣ -(-( -n + (r : ℤ) * (c : ℤ))) :=
          Int.dvd_neg.mpr (Int.ofNat_dvd_left.mpr hd)
        have hdiff : (g : ℤ) ∣ ((r : ℤ) - (t : ℤ)) * (c : ℤ) := by
          have hs := dvd_sub hd_int ht_mod
          rw [neg_neg, show (-n + (r : ℤ) * (c : ℤ)) - (-n + (t : ℤ) * (c : ℤ)) =
            ((r : ℤ) - (t : ℤ)) * (c : ℤ) by ring] at hs
          exact hs
        have hcop_gc : IsCoprime (g : ℤ) (c : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
        have hdvd_rt : (g : ℤ) ∣ (r : ℤ) - (t : ℤ) := hcop_gc.dvd_of_dvd_mul_right hdiff
        rcases hdvd_rt with ⟨k, hk⟩
        have hk0 : k = 0 := by nlinarith
        subst hk0
        omega
      have heq_nat : -( -n + (r : ℤ) * (c : ℤ)) =
          (((-( -n + (r : ℤ) * (c : ℤ))).natAbs : ℕ) : ℤ) := by
        omega
      rw [heq_nat, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_expand,
        ite_eq_right hnot_dvd]
  rw [hsingle_term, hgeomC_inv]
  have hRHS_eq : ((F : K⸨X⸩) * HahnSeries.single ((-n + (t : ℤ) * (c : ℤ)) / (g : ℤ)) (1 : K) *
      (geomC : K⸨X⸩)) =
      HahnSeries.single ((-n + (t : ℤ) * (c : ℤ)) / (g : ℤ)) (1 : K) *
        ((F * geomC : K⟦X⟧) : K⸨X⸩) := by
    rw [PowerSeries.coe_mul]
    ring
  rw [hRHS_eq, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul, zero_sub,
    zero_sub]
  rcases ht_mod with ⟨q, hq⟩
  have hq_div : (-n + (t : ℤ) * (c : ℤ)) / (g : ℤ) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
  rw [hq_div, hq]
  by_cases hq_pos : 0 < q
  · have h1 : ¬ ∃ m : ℕ, (m : ℤ) = -(g * q) := by
      rintro ⟨m, hm⟩
      have : (0 : ℤ) < (g : ℤ) * q := mul_pos (by omega) hq_pos
      omega
    have h2 : ¬ ∃ m : ℕ, (m : ℤ) = -q := by
      rintro ⟨m, hm⟩
      omega
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range h1, HahnSeries.embDomain_of_notMem_range h2]
  · push Not at hq_pos
    lift -q to ℕ using (by omega) with k hk
    have hk_eq : -q = (k : ℤ) := hk.symm
    have hgk_eq : -(g * q) = ((g * k : ℕ) : ℤ) := by
      rw [Nat.cast_mul, ← hk_eq]
      ring
    rw [hgk_eq, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_expand, ite_eq_left (dvd_mul_right g k), Nat.mul_div_cancel_left _ hg]

/-- Lemma 3.1: for `F : K⟦X⟧`, `n : ℤ`, `g, c > 0` with `gcd(g, c) = 1`,
`c' * c ≡ 1 [ZMOD g]`, `0 ≤ t < g`, and `t ≡ n * c' [ZMOD g]`,
`CT_λ(F(λ^g) * λ^{-n} / (1 - λ^c)) = CT_λ(F(λ) * λ^{(-n + tc)/g} / (1 - λ^c))`. -/
theorem lemma_abprime {K : Type*} [Field K] (F : K⟦X⟧) (n : ℤ) {g c : ℕ} (hg : 0 < g)
    (hc : 0 < c) (hcop : Nat.Coprime g c) (c' : ℤ) (hc' : c' * (c : ℤ) ≡ 1 [ZMOD g]) {t : ℕ}
    (ht_lt : t < g) (ht_mod : (t : ℤ) ≡ n * c' [ZMOD g]) :
    LaurentSeries.constTerm
        (((PowerSeries.expand g hg.ne' F : K⟦X⟧) : K⸨X⸩) * HahnSeries.single (-n) (1 : K) *
          ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K))⁻¹) =
      LaurentSeries.constTerm
        ((F : K⸨X⸩) * HahnSeries.single ((-(n : ℤ) + (t : ℤ) * (c : ℤ)) / (g : ℤ)) (1 : K) *
          ((1 : K⸨X⸩) - HahnSeries.single (c : ℤ) (1 : K))⁻¹) := by
  have hdvd : (g : ℤ) ∣ -n + (t : ℤ) * (c : ℤ) := by
    have htc : (t : ℤ) * (c : ℤ) ≡ (n * c') * (c : ℤ) [ZMOD g] := ht_mod.mul_right _
    have hnc : n * (c' * (c : ℤ)) ≡ n * 1 [ZMOD g] := hc'.mul_left n
    have hfinal : (t : ℤ) * (c : ℤ) ≡ n [ZMOD g] := by
      rw [mul_assoc] at htc
      simpa using htc.trans hnc
    exact (Int.modEq_iff_dvd.mp hfinal.symm).trans (by ring_nf; exact dvd_refl _)
  exact constTerm_expand_mul_inv_one_sub F n hg hc hcop ht_lt hdvd

private lemma denumerant_eq_constTerm_prod_two_plus_one {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (n : ℤ) :
    (Nat.denumerant ![a, b, c] n : ℚ) =
      LaurentSeries.constTerm
        (((((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ a)⁻¹ *
            ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ b)⁻¹ : ℚ⟦X⟧) : ℚ⸨X⸩) *
          HahnSeries.single (-n) (1 : ℚ) *
          ((1 : ℚ⸨X⸩) - HahnSeries.single (c : ℤ) (1 : ℚ))⁻¹) := by
  have hpos : ∀ i : Fin 3, 0 < ![a, b, c] i := fun i ↦ by fin_cases i <;> assumption
  rw [Nat.denumerant_eq_constTerm_laurentSeries ℚ hpos n]
  have hinv : ∀ k : ℕ, 0 < k →
      ((1 : ℚ⸨X⸩) - HahnSeries.single (k : ℤ) (1 : ℚ))⁻¹ =
        ((((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ k)⁻¹ : ℚ⟦X⟧) : ℚ⸨X⸩) := by
    intro k hk
    have hgeom := LaurentSeries.inv_one_sub_smul_single (K := ℚ) hk (1 : ℚ)
    simp only [one_pow, one_smul] at hgeom
    rw [hgeom]
    congr 1
    have hmul := LaurentSeries.one_sub_smul_single_mul_mk (R := ℚ) hk (1 : ℚ)
    simp only [one_pow, one_smul] at hmul
    have hcoe_sub : ((1 : ℚ⸨X⸩) - HahnSeries.single (k : ℤ) (1 : ℚ)) =
        (((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ k : ℚ⟦X⟧) : ℚ⸨X⸩) := by
      rw [PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_pow,
        PowerSeries.coe_X, HahnSeries.single_pow, nsmul_one, one_pow]
    rw [hcoe_sub, ← PowerSeries.coe_mul, ← PowerSeries.coe_one] at hmul
    have h1 : ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ k) *
        (PowerSeries.mk fun n : ℕ ↦ if k ∣ n then (1 : ℚ) else 0) = 1 :=
      HahnSeries.ofPowerSeries_injective hmul
    have hconst : PowerSeries.constantCoeff ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ k) = 1 := by
      rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hk.ne', sub_zero]
    have h2 := PowerSeries.mul_inv_cancel ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ k)
      (by simp [hconst])
    calc
      (PowerSeries.mk fun n : ℕ ↦ if k ∣ n then (1 : ℚ) else 0 : ℚ⟦X⟧)
          = ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ k)⁻¹ *
              ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ k) *
              (PowerSeries.mk fun n : ℕ ↦ if k ∣ n then (1 : ℚ) else 0) := by
            rw [mul_comm _ ((1 : ℚ⟦X⟧) - _), h2, one_mul]
      _ = ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ k)⁻¹ * 1 := by rw [mul_assoc, h1]
      _ = ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ k)⁻¹ := mul_one _
  have hprod : ∏ i : Fin 3, ((1 : ℚ⸨X⸩) - HahnSeries.single ((![a, b, c] i) : ℤ) (1 : ℚ))⁻¹ =
      (((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ a)⁻¹ *
        ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ b)⁻¹ : ℚ⟦X⟧) *
        ((1 : ℚ⸨X⸩) - HahnSeries.single (c : ℤ) (1 : ℚ))⁻¹ := by
    rw [Fin.prod_univ_three]
    change ((1 : ℚ⸨X⸩) - HahnSeries.single (a : ℤ) (1 : ℚ))⁻¹ *
        ((1 : ℚ⸨X⸩) - HahnSeries.single (b : ℤ) (1 : ℚ))⁻¹ *
        ((1 : ℚ⸨X⸩) - HahnSeries.single (c : ℤ) (1 : ℚ))⁻¹ = _
    rw [hinv a ha, hinv b hb, PowerSeries.coe_mul]
  rw [hprod]
  ring_nf

private lemma expand_inv_one_sub_X_pow {g a : ℕ} (hg : 0 < g) (ha : 0 < a) :
    PowerSeries.expand g hg.ne' (((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ a)⁻¹) =
      ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ (a * g))⁻¹ := by
  have hconst : PowerSeries.constantCoeff ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ a) = 1 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow ha.ne', sub_zero]
  have hconst_ag :
      PowerSeries.constantCoeff ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ (a * g)) = 1 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.mul_pos ha hg).ne', sub_zero]
  have hmul := PowerSeries.mul_inv_cancel ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ a)
    (by simp [hconst])
  have hmul_ag := PowerSeries.mul_inv_cancel ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ (a * g))
    (by simp [hconst_ag])
  have hex := congrArg (PowerSeries.expand g hg.ne') hmul
  rw [map_mul, map_one, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
    mul_comm g a] at hex
  calc
    PowerSeries.expand g hg.ne' (((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ a)⁻¹)
        = ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ (a * g))⁻¹ *
            ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ (a * g)) *
            PowerSeries.expand g hg.ne' (((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ a)⁻¹) := by
          rw [mul_comm _ ((1 : ℚ⟦X⟧) - _), hmul_ag, one_mul]
    _ = ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ (a * g))⁻¹ * 1 := by rw [mul_assoc, hex]
    _ = ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ (a * g))⁻¹ := mul_one _

/-- Equation `\label{PrimeToAB}`: reducing `(a, b, c)` by `g₃ = gcd(a, b)` via Lemma 3.1. -/
theorem denumerant_reduce_gcd_ab {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcop_abc : Nat.gcd a (Nat.gcd b c) = 1) (n : ℤ)
    (c₃ : ℤ) (hc₃ : c₃ * (c : ℤ) ≡ 1 [ZMOD Nat.gcd a b])
    {i : ℕ} (hi_lt : i < Nat.gcd a b) (hi_mod : (i : ℤ) ≡ n * c₃ [ZMOD Nat.gcd a b]) :
    Nat.denumerant ![a, b, c] n =
      Nat.denumerant ![a / Nat.gcd a b, b / Nat.gcd a b, c]
        ((n - (i : ℤ) * (c : ℤ)) / (Nat.gcd a b : ℤ)) := by
  let g₃ := Nat.gcd a b
  have hg₃ : 0 < g₃ := Nat.gcd_pos_of_pos_left b ha
  have hga : g₃ ∣ a := Nat.gcd_dvd_left a b
  have hgb : g₃ ∣ b := Nat.gcd_dvd_right a b
  have ha' : 0 < a / g₃ := Nat.div_pos (Nat.le_of_dvd ha hga) hg₃
  have hb' : 0 < b / g₃ := Nat.div_pos (Nat.le_of_dvd hb hgb) hg₃
  have hcop_g3c : Nat.Coprime g₃ c := by
    dsimp [g₃]
    rw [Nat.Coprime, Nat.gcd_assoc]
    exact hcop_abc
  let F : ℚ⟦X⟧ := ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ (a / g₃))⁻¹ *
    ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ (b / g₃))⁻¹
  have hF_exp : PowerSeries.expand g₃ hg₃.ne' F =
      ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ a)⁻¹ *
        ((1 : ℚ⟦X⟧) - (PowerSeries.X : ℚ⟦X⟧) ^ b)⁻¹ := by
    dsimp [F]
    rw [map_mul, expand_inv_one_sub_X_pow hg₃ ha', expand_inv_one_sub_X_pow hg₃ hb',
      Nat.div_mul_cancel hga, Nat.div_mul_cancel hgb]
  have hlem := lemma_abprime F n hg₃ hc hcop_g3c c₃ hc₃ hi_lt hi_mod
  rw [hF_exp] at hlem
  have hcast : ((Nat.denumerant ![a, b, c] n : ℕ) : ℚ) =
      ((Nat.denumerant ![a / g₃, b / g₃, c] ((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ)) : ℕ) : ℚ) := by
    rw [denumerant_eq_constTerm_prod_two_plus_one ha hb hc n,
      denumerant_eq_constTerm_prod_two_plus_one ha' hb' hc ((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ))]
    have hidx : -((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ)) =
        (-n + (i : ℤ) * (c : ℤ)) / (g₃ : ℤ) := by
      have hdvd : (g₃ : ℤ) ∣ n - (i : ℤ) * (c : ℤ) := by
        have hic : (i : ℤ) * (c : ℤ) ≡ n * (c₃ * (c : ℤ)) [ZMOD g₃] := by
          rw [← mul_assoc]; exact hi_mod.mul_right _
        have hnc : n * (c₃ * (c : ℤ)) ≡ n [ZMOD g₃] := by simpa using hc₃.mul_left n
        exact Int.modEq_iff_dvd.mp (hic.trans hnc)
      rw [show -n + (i : ℤ) * (c : ℤ) = -(n - (i : ℤ) * (c : ℤ)) by ring,
        Int.neg_ediv_of_dvd hdvd]
    rw [hidx]
    exact hlem
  exact Nat.cast_injective hcast

/-- Equation `\label{PireWsiePrime}`: two-step and three-step reductions from `gcd(a, b, c) = 1`
to pairwise coprime weights `(a / (g₂ g₃), b / (g₁ g₃), c / (g₁ g₂))`. -/
theorem denumerant_reduce_pairwise_coprime {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcop_abc : Nat.gcd a (Nat.gcd b c) = 1) (n : ℤ)
    (a₁ b₂ c₃ : ℤ)
    (ha₁ : a₁ * (a : ℤ) ≡ 1 [ZMOD Nat.gcd b c])
    (hb₂ : b₂ * (b : ℤ) ≡ 1 [ZMOD Nat.gcd a c])
    (hc₃ : c₃ * (c : ℤ) ≡ 1 [ZMOD Nat.gcd a b])
    {i j k : ℕ}
    (hk_lt : k < Nat.gcd b c) (hk_mod : (k : ℤ) ≡ n * a₁ [ZMOD Nat.gcd b c])
    (hj_lt : j < Nat.gcd a c) (hj_mod : (j : ℤ) ≡ n * b₂ [ZMOD Nat.gcd a c])
    (hi_lt : i < Nat.gcd a b) (hi_mod : (i : ℤ) ≡ n * c₃ [ZMOD Nat.gcd a b]) :
    let g₁ := Nat.gcd b c
    let g₂ := Nat.gcd a c
    let g₃ := Nat.gcd a b
    Nat.denumerant ![a, b, c] n =
      Nat.denumerant ![a / (g₂ * g₃), b / g₃, c / g₂]
        ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ)) ∧
    Nat.denumerant ![a, b, c] n =
      Nat.denumerant ![a / (g₂ * g₃), b / (g₁ * g₃), c / (g₁ * g₂)]
        ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ) - (k : ℤ) * (a : ℤ)) /
          ((g₁ * g₂ * g₃ : ℕ) : ℤ)) ∧
    Nat.Coprime (a / (g₂ * g₃)) (b / (g₁ * g₃)) ∧
    Nat.Coprime (a / (g₂ * g₃)) (c / (g₁ * g₂)) ∧
    Nat.Coprime (b / (g₁ * g₃)) (c / (g₁ * g₂)) := by
  intro g₁ g₂ g₃
  have hg₁ : 0 < g₁ := Nat.gcd_pos_of_pos_left c hb
  have hg₂ : 0 < g₂ := Nat.gcd_pos_of_pos_left c ha
  have hg₃ : 0 < g₃ := Nat.gcd_pos_of_pos_left b ha
  have hg₁₃ : Nat.Coprime g₁ g₃ := by
    dsimp [g₁, g₃]
    have hd : Nat.gcd (Nat.gcd b c) (Nat.gcd a b) ∣ Nat.gcd a (Nat.gcd b c) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_left _ _)
    rw [hcop_abc, Nat.dvd_one] at hd
    exact hd
  have hg₂₃ : Nat.Coprime g₂ g₃ := by
    dsimp [g₂, g₃]
    have hd : Nat.gcd (Nat.gcd a c) (Nat.gcd a b) ∣ Nat.gcd a (Nat.gcd b c) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
          ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
    rw [hcop_abc, Nat.dvd_one] at hd
    exact hd
  have hg₁₂ : Nat.Coprime g₁ g₂ := by
    dsimp [g₁, g₂]
    have hd : Nat.gcd (Nat.gcd b c) (Nat.gcd a c) ∣ Nat.gcd a (Nat.gcd b c) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_left _ _)
    rw [hcop_abc, Nat.dvd_one] at hd
    exact hd
  have h1 := denumerant_reduce_gcd_ab ha hb hc hcop_abc n c₃ hc₃ hi_lt hi_mod
  have hdiv_g₃a : g₃ ∣ a := Nat.gcd_dvd_left a b
  have hdiv_g₃b : g₃ ∣ b := Nat.gcd_dvd_right a b
  have ha' : 0 < a / g₃ := Nat.div_pos (Nat.le_of_dvd ha hdiv_g₃a) hg₃
  have hb' : 0 < b / g₃ := Nat.div_pos (Nat.le_of_dvd hb hdiv_g₃b) hg₃
  have hperm1 : Nat.denumerant ![a / g₃, b / g₃, c] ((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ)) =
      Nat.denumerant ![a / g₃, c, b / g₃] ((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ)) := by
    have hcomp : ![a / g₃, b / g₃, c] = ![a / g₃, c, b / g₃] ∘ ⇑(Equiv.swap (1 : Fin 3) 2) := by
      ext m; fin_cases m <;> rfl
    rw [hcomp]
    exact Nat.denumerant_comp_equiv (Equiv.swap (1 : Fin 3) 2) ![a / g₃, c, b / g₃] _
  have hgcd_ac : Nat.gcd (a / g₃) c = g₂ := by
    dsimp [g₂]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd hdiv_g₃a))
        (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd (hg₂₃.dvd_of_dvd_mul_right (by
        rw [Nat.div_mul_cancel hdiv_g₃a]
        exact Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  have hcop_ab' : Nat.gcd (a / g₃) (b / g₃) = 1 := by
    rw [Nat.gcd_div hdiv_g₃a hdiv_g₃b]
    exact Nat.div_self hg₃
  have hcop2 : Nat.gcd (a / g₃) (Nat.gcd c (b / g₃)) = 1 := by
    have hd : Nat.gcd (a / g₃) (Nat.gcd c (b / g₃)) ∣ Nat.gcd (a / g₃) (b / g₃) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    rw [hcop_ab', Nat.dvd_one] at hd
    exact hd
  let b₂' : ℤ := b₂ * (g₃ : ℤ)
  have hb₂' : b₂' * ((b / g₃ : ℕ) : ℤ) ≡ 1 [ZMOD g₂] := by
    have hbg : (g₃ : ℤ) * ((b / g₃ : ℕ) : ℤ) = (b : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hdiv_g₃b
    change (b₂ * (g₃ : ℤ)) * ((b / g₃ : ℕ) : ℤ) ≡ 1 [ZMOD g₂]
    rwa [mul_assoc, hbg]
  have hdiv_g₃ : (g₃ : ℤ) ∣ n - (i : ℤ) * (c : ℤ) := by
    have hic : (i : ℤ) * (c : ℤ) ≡ n * (c₃ * (c : ℤ)) [ZMOD g₃] := by
      rw [← mul_assoc]; exact hi_mod.mul_right _
    exact Int.modEq_iff_dvd.mp (hic.trans (by simpa using hc₃.mul_left n))
  have hmul_g₃ : (g₃ : ℤ) * ((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ)) = n - (i : ℤ) * (c : ℤ) :=
    Int.mul_ediv_cancel' hdiv_g₃
  have hj_mod' : (j : ℤ) ≡ ((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ)) * b₂' [ZMOD g₂] := by
    have hdiv_g₂c : (g₂ : ℤ) ∣ (c : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a c)
    have hcongr : (g₃ : ℤ) * (j : ℤ) ≡ (g₃ : ℤ) *
        (((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ)) * b₂') [ZMOD g₂] := by
      have h1_eq : (g₃ : ℤ) * (((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ)) * b₂') =
          (n - (i : ℤ) * (c : ℤ)) * (b₂ * (g₃ : ℤ)) := by
        rw [← mul_assoc, hmul_g₃]
      have hic_0 : (n - (i : ℤ) * (c : ℤ)) ≡ n [ZMOD g₂] := by
        refine Int.modEq_iff_dvd.mpr ?_
        rw [show n - (n - (i : ℤ) * (c : ℤ)) = (i : ℤ) * (c : ℤ) by ring]
        exact dvd_mul_of_dvd_right hdiv_g₂c _
      have h2_mod : (n - (i : ℤ) * (c : ℤ)) * (b₂ * (g₃ : ℤ)) ≡
          n * (b₂ * (g₃ : ℤ)) [ZMOD g₂] := hic_0.mul_right _
      have h3_mod : (g₃ : ℤ) * (j : ℤ) ≡ (g₃ : ℤ) * (n * b₂) [ZMOD g₂] :=
        hj_mod.mul_left _
      rw [show (g₃ : ℤ) * (n * b₂) = n * (b₂ * (g₃ : ℤ)) by ring] at h3_mod
      rw [h1_eq]
      exact h3_mod.trans h2_mod.symm
    have hgcd1 : Int.gcd (g₂ : ℤ) (g₃ : ℤ) = 1 := by
      simpa only [Int.gcd, Int.natAbs_natCast] using hg₂₃.gcd_eq_one
    have hcan := hcongr.cancel_left_div_gcd (Nat.cast_pos.mpr hg₂)
    rwa [hgcd1, Nat.cast_one, Int.ediv_one] at hcan
  have h2 := denumerant_reduce_gcd_ab ha' hc hb' hcop2 ((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ))
    b₂' (by rw [hgcd_ac]; exact hb₂') (by rw [hgcd_ac]; exact hj_lt)
    (by rw [hgcd_ac]; exact hj_mod')
  rw [hgcd_ac] at h2
  have h2' : Nat.denumerant ![a / g₃, c, b / g₃] ((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ)) =
      Nat.denumerant ![a / (g₂ * g₃), c / g₂, b / g₃]
        ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ)) := by
    rw [h2, Nat.div_div_eq_div_mul, mul_comm g₃ g₂]
    congr 1
    have hbg : (g₃ : ℤ) * ((b / g₃ : ℕ) : ℤ) = (b : ℤ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdiv_g₃b]
    have hnum_eq : (n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ) - (j : ℤ) * ((b / g₃ : ℕ) : ℤ) =
        (n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / (g₃ : ℤ) := by
      have hrhs : n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ) =
          (g₃ : ℤ) * ((n - (i : ℤ) * (c : ℤ)) / (g₃ : ℤ) - (j : ℤ) * ((b / g₃ : ℕ) : ℤ)) := by
        rw [mul_sub, hmul_g₃, ← mul_assoc, mul_comm (g₃ : ℤ) (j : ℤ), mul_assoc, hbg]
      rw [hrhs, Int.mul_ediv_cancel_left _ (by omega)]
    rw [hnum_eq, Int.ediv_ediv_of_nonneg (by positivity)]
    congr 2
    push_cast
    ring
  have hmid_perm : Nat.denumerant ![a / (g₂ * g₃), c / g₂, b / g₃]
      ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ)) =
      Nat.denumerant ![a / (g₂ * g₃), b / g₃, c / g₂]
        ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ)) := by
    have hcomp : ![a / (g₂ * g₃), c / g₂, b / g₃] =
        ![a / (g₂ * g₃), b / g₃, c / g₂] ∘ ⇑(Equiv.swap (1 : Fin 3) 2) := by
      ext m; fin_cases m <;> rfl
    rw [hcomp]
    exact Nat.denumerant_comp_equiv (Equiv.swap (1 : Fin 3) 2)
      ![a / (g₂ * g₃), b / g₃, c / g₂] _
  have hdiv_g₂a : g₂ ∣ a := Nat.gcd_dvd_left a c
  have hdiv_g₂c : g₂ ∣ c := Nat.gcd_dvd_right a c
  have hdiv_g₁b : g₁ ∣ b := Nat.gcd_dvd_left b c
  have hdiv_g₁c : g₁ ∣ c := Nat.gcd_dvd_right b c
  have hdiv_g₂₃a : g₂ * g₃ ∣ a := hg₂₃.mul_dvd_of_dvd_of_dvd hdiv_g₂a hdiv_g₃a
  have hdiv_g₁₃b : g₁ * g₃ ∣ b := hg₁₃.mul_dvd_of_dvd_of_dvd hdiv_g₁b hdiv_g₃b
  have hdiv_g₁₂c : g₁ * g₂ ∣ c := hg₁₂.mul_dvd_of_dvd_of_dvd hdiv_g₁c hdiv_g₂c
  have ha'' : 0 < a / (g₂ * g₃) := Nat.div_pos (Nat.le_of_dvd ha hdiv_g₂₃a) (Nat.mul_pos hg₂ hg₃)
  have hc' : 0 < c / g₂ := Nat.div_pos (Nat.le_of_dvd hc hdiv_g₂c) hg₂
  have hperm2 : Nat.denumerant ![a / (g₂ * g₃), c / g₂, b / g₃]
      ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ)) =
      Nat.denumerant ![b / g₃, c / g₂, a / (g₂ * g₃)]
        ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ)) := by
    have hcomp : ![a / (g₂ * g₃), c / g₂, b / g₃] =
        ![b / g₃, c / g₂, a / (g₂ * g₃)] ∘ ⇑(Equiv.swap (0 : Fin 3) 2) := by
      ext m; fin_cases m <;> rfl
    rw [hcomp]
    exact Nat.denumerant_comp_equiv (Equiv.swap (0 : Fin 3) 2)
      ![b / g₃, c / g₂, a / (g₂ * g₃)] _
  have hgcd_bc : Nat.gcd (b / g₃) (c / g₂) = g₁ := by
    dsimp [g₁]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd hdiv_g₃b))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.div_dvd_of_dvd hdiv_g₂c))
    · exact Nat.dvd_gcd
        (hg₁₃.dvd_of_dvd_mul_right
          (by rw [Nat.div_mul_cancel hdiv_g₃b]; exact Nat.gcd_dvd_left _ _))
        (hg₁₂.dvd_of_dvd_mul_right
          (by rw [Nat.div_mul_cancel hdiv_g₂c]; exact Nat.gcd_dvd_right _ _))
  have hcop_ca : Nat.gcd (c / g₂) (a / (g₂ * g₃)) = 1 := by
    have hd : Nat.gcd (c / g₂) (a / (g₂ * g₃)) ∣ Nat.gcd (c / g₂) (a / g₂) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (by
          rw [← Nat.div_div_eq_div_mul]
          exact Nat.div_dvd_of_dvd (Nat.dvd_div_of_mul_dvd hdiv_g₂₃a)))
    rw [Nat.gcd_div hdiv_g₂c hdiv_g₂a, Nat.gcd_comm c a, Nat.div_self hg₂, Nat.dvd_one] at hd
    exact hd
  have hcop3 : Nat.gcd (b / g₃) (Nat.gcd (c / g₂) (a / (g₂ * g₃))) = 1 :=
    Nat.dvd_one.mp ((Nat.gcd_dvd_right (b / g₃) _).trans (dvd_of_eq hcop_ca))
  let a₁' : ℤ := a₁ * ((g₂ * g₃ : ℕ) : ℤ)
  have ha₁' : a₁' * ((a / (g₂ * g₃) : ℕ) : ℤ) ≡ 1 [ZMOD g₁] := by
    have hag : ((g₂ * g₃ : ℕ) : ℤ) * ((a / (g₂ * g₃) : ℕ) : ℤ) = (a : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' hdiv_g₂₃a
    change (a₁ * ((g₂ * g₃ : ℕ) : ℤ)) * ((a / (g₂ * g₃) : ℕ) : ℤ) ≡ 1 [ZMOD g₁]
    rwa [mul_assoc, hag]
  have hdiv_g₂₃ : ((g₂ * g₃ : ℕ) : ℤ) ∣ n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ) := by
    have hg₃_int : (g₃ : ℤ) ∣ n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ) := by
      have hic : (i : ℤ) * (c : ℤ) ≡ n * (c₃ * (c : ℤ)) [ZMOD g₃] := by
        rw [← mul_assoc]; exact hi_mod.mul_right _
      have hnc : n - (i : ℤ) * (c : ℤ) ≡ 0 [ZMOD g₃] :=
        Int.modEq_zero_iff_dvd.mpr
          (Int.modEq_iff_dvd.mp (hic.trans (by simpa using hc₃.mul_left n)))
      have hjb : (j : ℤ) * (b : ℤ) ≡ 0 [ZMOD g₃] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hdiv_g₃b) _)
      exact Int.modEq_zero_iff_dvd.mp (by simpa using hnc.sub hjb)
    have hg₂_int : (g₂ : ℤ) ∣ n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ) := by
      have hjb : (j : ℤ) * (b : ℤ) ≡ n * (b₂ * (b : ℤ)) [ZMOD g₂] := by
        rw [← mul_assoc]; exact hj_mod.mul_right _
      have hnj : n - (j : ℤ) * (b : ℤ) ≡ 0 [ZMOD g₂] :=
        Int.modEq_zero_iff_dvd.mpr
          (Int.modEq_iff_dvd.mp (hjb.trans (by simpa using hb₂.mul_left n)))
      have hic : (i : ℤ) * (c : ℤ) ≡ 0 [ZMOD g₂] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hdiv_g₂c) _)
      have hsub : n - (j : ℤ) * (b : ℤ) - (i : ℤ) * (c : ℤ) ≡ 0 [ZMOD g₂] := by
        simpa using hnj.sub hic
      rw [show n - (j : ℤ) * (b : ℤ) - (i : ℤ) * (c : ℤ) =
        n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ) by ring] at hsub
      exact Int.modEq_zero_iff_dvd.mp hsub
    rw [Nat.cast_mul]
    exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hg₂₃)).mul_dvd hg₂_int hg₃_int
  have hmul_g₂₃ : ((g₂ * g₃ : ℕ) : ℤ) *
      ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ)) =
      n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ) := Int.mul_ediv_cancel' hdiv_g₂₃
  have hk_mod' : (k : ℤ) ≡
      ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ)) * a₁'
        [ZMOD g₁] := by
    have hcongr : ((g₂ * g₃ : ℕ) : ℤ) * (k : ℤ) ≡ ((g₂ * g₃ : ℕ) : ℤ) *
        (((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ)) *
          a₁') [ZMOD g₁] := by
      have h1_eq : ((g₂ * g₃ : ℕ) : ℤ) *
          (((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ)) * a₁') =
          (n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) *
            (a₁ * ((g₂ * g₃ : ℕ) : ℤ)) := by
        rw [← mul_assoc, hmul_g₂₃]
      have hic_0 : (n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) ≡ n [ZMOD g₁] := by
        refine Int.modEq_iff_dvd.mpr ?_
        rw [show n - (n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) =
          (i : ℤ) * (c : ℤ) + (j : ℤ) * (b : ℤ) by ring]
        exact dvd_add (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hdiv_g₁c) _)
          (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hdiv_g₁b) _)
      have h2_mod : (n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) *
          (a₁ * ((g₂ * g₃ : ℕ) : ℤ)) ≡ n * (a₁ * ((g₂ * g₃ : ℕ) : ℤ)) [ZMOD g₁] :=
        hic_0.mul_right _
      have h3_mod : ((g₂ * g₃ : ℕ) : ℤ) * (k : ℤ) ≡
          ((g₂ * g₃ : ℕ) : ℤ) * (n * a₁) [ZMOD g₁] := hk_mod.mul_left _
      rw [show ((g₂ * g₃ : ℕ) : ℤ) * (n * a₁) =
        n * (a₁ * ((g₂ * g₃ : ℕ) : ℤ)) by ring] at h3_mod
      rw [h1_eq]
      exact h3_mod.trans h2_mod.symm
    have hcop_g1_g23 : Nat.Coprime g₁ (g₂ * g₃) := hg₁₂.mul_right hg₁₃
    have hgcd1 : Int.gcd (g₁ : ℤ) ((g₂ * g₃ : ℕ) : ℤ) = 1 := by
      simpa only [Int.gcd, Int.natAbs_natCast] using hcop_g1_g23.gcd_eq_one
    have hcan := hcongr.cancel_left_div_gcd (Nat.cast_pos.mpr hg₁)
    rwa [hgcd1, Nat.cast_one, Int.ediv_one] at hcan
  have h3 := denumerant_reduce_gcd_ab hb' hc' ha'' hcop3
    ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ))
    a₁' (by rw [hgcd_bc]; exact ha₁') (by rw [hgcd_bc]; exact hk_lt)
    (by rw [hgcd_bc]; exact hk_mod')
  rw [hgcd_bc] at h3
  have hperm3 :
      Nat.denumerant ![(b / g₃) / g₁, (c / g₂) / g₁, a / (g₂ * g₃)]
        (((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ) -
          (k : ℤ) * (a / (g₂ * g₃) : ℕ)) / (g₁ : ℤ)) =
      Nat.denumerant ![a / (g₂ * g₃), b / (g₁ * g₃), c / (g₁ * g₂)]
        ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ) - (k : ℤ) * (a : ℤ)) /
          ((g₁ * g₂ * g₃ : ℕ) : ℤ)) := by
    have hdiv_b : (b / g₃) / g₁ = b / (g₁ * g₃) := by rw [Nat.div_div_eq_div_mul, mul_comm g₃ g₁]
    have hdiv_c : (c / g₂) / g₁ = c / (g₁ * g₂) := by rw [Nat.div_div_eq_div_mul, mul_comm g₂ g₁]
    rw [hdiv_b, hdiv_c]
    let e : Fin 3 ≃ Fin 3 :=
      ⟨![1, 2, 0], ![2, 0, 1], fun m ↦ by fin_cases m <;> rfl,
        fun m ↦ by fin_cases m <;> rfl⟩
    have hcomp : ![b / (g₁ * g₃), c / (g₁ * g₂), a / (g₂ * g₃)] =
        ![a / (g₂ * g₃), b / (g₁ * g₃), c / (g₁ * g₂)] ∘ ⇑e := by
      ext m; fin_cases m <;> rfl
    rw [hcomp, Nat.denumerant_comp_equiv e ![a / (g₂ * g₃), b / (g₁ * g₃), c / (g₁ * g₂)] _]
    congr 1
    have hag : ((g₂ * g₃ : ℕ) : ℤ) * ((a / (g₂ * g₃) : ℕ) : ℤ) = (a : ℤ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdiv_g₂₃a]
    have hnum_eq :
        (n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ) -
          (k : ℤ) * ((a / (g₂ * g₃) : ℕ) : ℤ) =
          (n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ) - (k : ℤ) * (a : ℤ)) /
            ((g₂ * g₃ : ℕ) : ℤ) := by
      have hrhs : n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ) - (k : ℤ) * (a : ℤ) =
          ((g₂ * g₃ : ℕ) : ℤ) *
            ((n - (i : ℤ) * (c : ℤ) - (j : ℤ) * (b : ℤ)) / ((g₂ * g₃ : ℕ) : ℤ) -
              (k : ℤ) * ((a / (g₂ * g₃) : ℕ) : ℤ)) := by
        rw [mul_sub, hmul_g₂₃, ← mul_assoc, mul_comm ((g₂ * g₃ : ℕ) : ℤ) (k : ℤ), mul_assoc, hag]
      rw [hrhs, Int.mul_ediv_cancel_left _ (by positivity)]
    rw [hnum_eq, Int.ediv_ediv_of_nonneg (by positivity)]
    congr 2
    push_cast
    ring
  have hdvd_a3 : a / (g₂ * g₃) ∣ a / g₃ := by
    rw [mul_comm g₂ g₃, ← Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd (Nat.dvd_div_of_mul_dvd (mul_comm g₂ g₃ ▸ hdiv_g₂₃a))
  have hdvd_b3 : b / (g₁ * g₃) ∣ b / g₃ := by
    rw [mul_comm g₁ g₃, ← Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd (Nat.dvd_div_of_mul_dvd (mul_comm g₁ g₃ ▸ hdiv_g₁₃b))
  have hdvd_c2 : c / (g₁ * g₂) ∣ c / g₂ := by
    rw [mul_comm g₁ g₂, ← Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd (Nat.dvd_div_of_mul_dvd (mul_comm g₁ g₂ ▸ hdiv_g₁₂c))
  have hdvd_b1 : b / (g₁ * g₃) ∣ b / g₁ := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd (Nat.dvd_div_of_mul_dvd hdiv_g₁₃b)
  have hdvd_c1 : c / (g₁ * g₂) ∣ c / g₁ := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd (Nat.dvd_div_of_mul_dvd hdiv_g₁₂c)
  have hcop_pair_ab : Nat.Coprime (a / (g₂ * g₃)) (b / (g₁ * g₃)) := by
    rw [Nat.Coprime]
    exact Nat.dvd_one.mp ((Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hdvd_a3)
      ((Nat.gcd_dvd_right _ _).trans hdvd_b3)).trans (dvd_of_eq hcop_ab'))
  have hcop_pair_ac : Nat.Coprime (a / (g₂ * g₃)) (c / (g₁ * g₂)) := by
    rw [Nat.Coprime]
    exact Nat.dvd_one.mp ((Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans hdvd_c2)
      (Nat.gcd_dvd_left _ _)).trans (dvd_of_eq hcop_ca))
  have hcop_pair_bc : Nat.Coprime (b / (g₁ * g₃)) (c / (g₁ * g₂)) := by
    have hcop_bc' : Nat.gcd (b / g₁) (c / g₁) = 1 := by
      rw [Nat.gcd_div hdiv_g₁b hdiv_g₁c]
      exact Nat.div_self hg₁
    rw [Nat.Coprime]
    exact Nat.dvd_one.mp ((Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hdvd_b1)
      ((Nat.gcd_dvd_right _ _).trans hdvd_c1)).trans (dvd_of_eq hcop_bc'))
  exact ⟨h1.trans (hperm1.trans (h2'.trans hmid_perm)),
    h1.trans (hperm1.trans (h2'.trans (hperm2.trans (h3.trans hperm3)))),
    hcop_pair_ab, hcop_pair_ac, hcop_pair_bc⟩

end CoprimeReduction

end Papers.arxiv_2406_18955
