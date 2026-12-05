module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05279.Transcendence

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Transcendence for Strongly Echoing Words

Proof under standard Lean axioms that for every strongly echoing word `u : ℕ → Fin b` and every
`ℚ`-algebraic complex number `β` with `1 < ‖β‖`, `wordValue u β` is transcendental over `ℚ`,
together with the uniform-non-vanishing and Fibonacci-word transcendence corollaries.

## Main declarations

* `transcendental_of_isStronglyEchoing`: transcendence of `wordValue u β`.
* `transcendental_of_isStronglyEchoingUniform`: corollary for uniformly strongly echoing words.
* `transcendental_wordValue_fibonacciFinWord`: transcendence of `wordValue fibonacciFinWord β`.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* `\label{thm:main2}` (lines 1231–1315), Section 1 & `\label{sec:fib}` (lines 191–205, 418–458).

## Formalization Notes

None.
-/

public section

open AbsoluteValue Finset Height IntermediateField Module NumberField Polynomial
open scoped LaurentPolynomial

namespace Papers.arxiv_2405_05279

/-! ### 1. Waldschmidt Liouville Lower Bound on Mismatch Block Sums -/

private lemma max'_mono_of_le {I : ℕ → Finset ℕ} (hInt : ∀ j, IsNatInterval (I j))
    (hLt : ∀ j, NatIntervalLt (I j) (I (j + 1))) {j q : ℕ} (hjq : j ≤ q) :
    (I j).max' (hInt j).nonempty ≤ (I q).max' (hInt q).nonempty := by
  rcases eq_or_lt_of_le hjq with rfl | hlt
  · exact le_rfl
  · exact (NatIntervalLt.of_chain_lt (fun r ↦ (hInt r).nonempty) hLt hlt _
      ((I j).max'_mem (hInt j).nonempty) _ ((I q).max'_mem (hInt q).nonempty)).le

private lemma ajElem_coe_eq {b : ℕ} (u : ℕ → Fin b) {β : ℂ} {K : IntermediateField ℚ ℂ}
    (bK : K) (hbK_coe : (bK : ℂ) = β) (r s : ℕ) (Jset : Finset ℕ) :
    ((ajElem u bK r s Jset : K) : ℂ) =
      ∑ i ∈ Jset, (((u (i + s) : ℕ) : ℂ) - ((u (i + r) : ℕ) : ℂ)) * (β ^ i)⁻¹ := by
  change algebraMap K ℂ (ajElem u bK r s Jset) = _
  rw [ajElem_def]; simp [hbK_coe, zpow_neg, zpow_natCast]

private lemma l1Length_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℤ[X]) :
    (∑ i ∈ s, g i).l1Length ≤ ∑ i ∈ s, (g i).l1Length := by
  classical
  have hadd (p q : ℤ[X]) : (p + q).l1Length ≤ p.l1Length + q.l1Length := by
    rw [Polynomial.l1Length_eq_sum_of_support_subset (p + q) Polynomial.support_add,
      Polynomial.l1Length_eq_sum_of_support_subset p Finset.subset_union_left,
      Polynomial.l1Length_eq_sum_of_support_subset q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by rw [Polynomial.coeff_add]; omega
  induction s using Finset.induction with
  | empty => simp [Polynomial.l1Length_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (Nat.add_le_add_left ih _)

private lemma waldschmidt_ajElem_lower {b : ℕ} (hb : 0 < b) (u : ℕ → Fin b) {β : ℂ}
    (hβ_alg : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖) {K : IntermediateField ℚ ℂ} (bK : K)
    (hbK_coe : (bK : ℂ) = β) {C_deg : ℕ} (hC_deg : 1 ≤ C_deg) :
    ∃ c_L : ℝ, 0 < c_L ∧ ∀ (r s : ℕ), 1 ≤ s → ∀ (Jset : Finset ℕ) (hne : Jset.Nonempty),
      Jset.max' hne ≤ C_deg * s → ajElem u bK r s Jset ≠ 0 →
        ‖β‖ ^ (-c_L * (s : ℝ)) ≤ ‖((ajElem u bK r s Jset : K) : ℂ)‖ := by
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ_norm
  have hβ_ne : β ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hβ_norm; linarith
  have hlogβ : 0 < Real.log ‖β‖ := Real.log_pos hβ_norm
  let D : ℕ := (minpoly ℚ β).natDegree
  let H_β : ℝ := NumberField.absMulHeight₁ β
  have h2b : 1 ≤ 2 * (b : ℝ) := by linarith [show (1 : ℝ) ≤ b by exact_mod_cast hb]
  let B_L : ℝ := ‖β‖ * H_β ^ D * (2 * (b : ℝ)) ^ (D - 1)
  have hBL_gt : 1 < B_L := by
    have h1 : 1 ≤ H_β ^ D * (2 * (b : ℝ)) ^ (D - 1) := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (NumberField.one_le_absMulHeight₁ β)) (one_le_pow₀ h2b)
    calc (1 : ℝ) < ‖β‖ * 1 := by linarith
      _ ≤ ‖β‖ * (H_β ^ D * (2 * (b : ℝ)) ^ (D - 1)) := mul_le_mul_of_nonneg_left h1 hβ_pos.le
      _ = B_L := by ring
  let c_L : ℝ := (C_deg : ℝ) * Real.log B_L / Real.log ‖β‖
  refine ⟨c_L, div_pos (mul_pos (by exact_mod_cast hC_deg) (Real.log_pos hBL_gt)) hlogβ,
    fun r s hs1 Jset hne hmax haJ_ne ↦ ?_⟩
  let d : ℕ := C_deg * s
  have hd1 : 1 ≤ d := Nat.mul_pos hC_deg hs1
  let M : ℕ := Jset.max' hne
  let c : ℕ → ℤ := fun i ↦ ((u (i + s) : ℕ) : ℤ) - ((u (i + r) : ℕ) : ℤ)
  let f : ℤ[X] := ∑ i ∈ Jset, Polynomial.monomial (M - i) (c i)
  have hdf : f.natDegree ≤ d := (Polynomial.natDegree_sum_le Jset _).trans <|
    Finset.sup_le fun i _ ↦
      (Polynomial.natDegree_monomial_le _).trans (by have : M ≤ d := hmax; omega)
  have haeval : Polynomial.aeval β f = β ^ M * ((ajElem u bK r s Jset : K) : ℂ) := by
    rw [ajElem_coe_eq u bK hbK_coe r s Jset, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiM : i ≤ M := Jset.le_max' i hi
    rw [Polynomial.aeval_monomial, eq_intCast, show ((c i : ℤ) : ℂ) =
      ((u (i + s) : ℕ) : ℂ) - ((u (i + r) : ℕ) : ℂ) by simp [c]]
    have hpow : β ^ M * (β ^ i)⁻¹ = β ^ (M - i) := by
      conv_lhs => rw [show M = (M - i) + i by omega, pow_add]
      rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hβ_ne), mul_one]
    linear_combination (((u (i + s) : ℕ) : ℂ) - ((u (i + r) : ℕ) : ℂ)) * hpow.symm
  have hfeval_ne : Polynomial.aeval β f ≠ 0 :=
    haeval ▸ mul_ne_zero (pow_ne_zero M hβ_ne) fun h0 ↦ haJ_ne (Subtype.ext h0)
  have hl1_le : f.l1Length ≤ (2 * b) ^ d := by
    have hsum_le : f.l1Length ≤ ∑ _ ∈ Jset, b :=
      (l1Length_sum_le Jset _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [Polynomial.l1Length_monomial]
        have := (u (i + s)).isLt; have := (u (i + r)).isLt; dsimp only [c]; omega)
    have hcard_le : Jset.card ≤ d + 1 := by
      simpa using Finset.card_le_card (s := Jset) (t := Finset.range (d + 1)) fun i hi ↦
        Finset.mem_range.mpr (by have := Jset.le_max' i hi; have : M ≤ d := hmax; omega)
    calc f.l1Length ≤ Jset.card * b := by simpa using hsum_le
      _ ≤ (d + 1) * b := Nat.mul_le_mul_right b hcard_le
      _ ≤ 2 ^ d * b ^ d := Nat.mul_le_mul (Nat.succ_le_of_lt d.lt_two_pow_self)
            (Nat.le_self_pow (by omega) b)
      _ = (2 * b) ^ d := (Nat.mul_pow 2 b d).symm
  have hwald := waldschmidt_liouville_lower hβ_alg hdf hfeval_ne
  have hnorm_prod : ‖Polynomial.aeval β f‖ ≤ ‖β‖ ^ d * ‖((ajElem u bK r s Jset : K) : ℂ)‖ := by
    rw [haeval, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ_norm.le hmax) (norm_nonneg _)
  have hH_pos : 0 < H_β := zero_lt_one.trans_le (NumberField.one_le_absMulHeight₁ β)
  have hden_le : (H_β ^ D) ^ d * (f.l1Length : ℝ) ^ (D - 1) ≤
      (H_β ^ D) ^ d * ((2 * (b : ℝ)) ^ (D - 1)) ^ d :=
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast hl1_le : (f.l1Length : ℝ) ≤ (2 * (b : ℝ)) ^ d) (D - 1)).trans_eq
      (pow_right_comm _ _ _)) (by positivity)
  have hBL_pow : ‖β‖ ^ d * ((H_β ^ D) ^ d * ((2 * (b : ℝ)) ^ (D - 1)) ^ d) = B_L ^ d := by
    dsimp only [B_L]; rw [mul_pow, mul_pow]; ring
  have hinv_le : 1 / B_L ^ d ≤ ‖((ajElem u bK r s Jset : K) : ℂ)‖ := by
    have hf0 : f ≠ 0 := fun h0 ↦ hfeval_ne (by rw [h0, map_zero])
    have hL_pos : (0 : ℝ) < f.l1Length := by exact_mod_cast Polynomial.l1Length_pos_of_ne_zero hf0
    have hstep1 := (one_div_le_one_div_of_le (by positivity) hden_le).trans (hwald.trans hnorm_prod)
    rw [div_le_iff₀ (pow_pos (zero_lt_one.trans hBL_gt) d), ← hBL_pow]
    linarith [(div_le_iff₀ (by positivity :
      0 < (H_β ^ D) ^ d * ((2 * (b : ℝ)) ^ (D - 1)) ^ d)).mp hstep1]
  have hpos_eq : ‖β‖ ^ (c_L * (s : ℝ)) = B_L ^ d := by
    rw [← Real.rpow_natCast B_L d, Real.rpow_def_of_pos hβ_pos,
      Real.rpow_def_of_pos (zero_lt_one.trans hBL_gt)]
    congr 1; dsimp only [c_L, d]; push_cast; field_simp [hlogβ.ne']
  rw [show -c_L * (s : ℝ) = -(c_L * (s : ℝ)) by ring, Real.rpow_neg hβ_pos.le, hpos_eq, ← one_div]
  exact hinv_le

/-! ### 2. Laurent Polynomial Gap Peeling on Active Mismatch Blocks -/

private lemma coeff_C_mul_T_apply {K : Type*} [Semiring K] (c : K) (e m : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T e).coeff m = if e = m then c else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]; exact Finsupp.single_apply

private lemma coeff_sub_apply {K : Type*} [Ring K] (p q : K[T;T⁻¹]) (m : ℤ) :
    (p - q).coeff m = p.coeff m - q.coeff m := by
  rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  change p.coeff m + (-q.coeff) m = _; simp [sub_eq_add_neg]

private lemma coeff_finset_sum_apply {K ι : Type*} [Semiring K] (s : Finset ι)
    (F : ι → K[T;T⁻¹]) (m : ℤ) : (∑ x ∈ s, F x).coeff m = ∑ x ∈ s, (F x).coeff m := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      Finset.sum_insert hx]

private lemma exists_of_mem_support_sum_T {K ι : Type*} [Semiring K] {S : Finset ι} {c : ι → K}
    {e : ι → ℤ} {m : ℤ}
    (hm : m ∈ (∑ x ∈ S, LaurentPolynomial.C (c x) * LaurentPolynomial.T (e x)).coeff.support) :
    ∃ x ∈ S, e x = m := by
  have hne := Finsupp.mem_support_iff.mp hm; rw [coeff_finset_sum_apply] at hne
  obtain ⟨x, hx, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [coeff_C_mul_T_apply] at hx_ne
  split_ifs at hx_ne with hxm <;> [exact ⟨x, hx, hxm⟩; exact absurd rfl hx_ne]

private lemma coeff_sum_T_mem {K ι : Type*} [Semiring K] (S : Finset ι) (c : ι → K) (e : ι → ℤ)
    (he : Set.InjOn e S) (Pool : Finset K) (h0 : 0 ∈ Pool) (hc : ∀ x ∈ S, c x ∈ Pool) (m : ℤ) :
    (∑ x ∈ S, LaurentPolynomial.C (c x) * LaurentPolynomial.T (e x)).coeff m ∈ Pool := by
  classical
  rw [coeff_finset_sum_apply]
  by_cases hex : ∃ x ∈ S, e x = m
  · obtain ⟨x₀, hx₀, rfl⟩ := hex; rw [Finset.sum_eq_single x₀]
    · rw [coeff_C_mul_T_apply]; split_ifs with h <;> [exact hc x₀ hx₀; exact absurd rfl h]
    · intro x hx hne; rw [coeff_C_mul_T_apply]
      split_ifs with hxm <;> [exact absurd (he hx hx₀ hxm) hne; rfl]
    · exact fun hnot ↦ absurd hx₀ hnot
  · push Not at hex; rw [Finset.sum_eq_zero fun x hx ↦ ?_]
    · exact h0
    · rw [coeff_C_mul_T_apply]; split_ifs with hxm <;> [exact absurd hxm (hex x hx); rfl]

private lemma laurent_peel_blocks {b : ℕ} (u : ℕ → Fin b) {β : ℂ} (hβ_norm : 1 < ‖β‖)
    {K : IntermediateField ℚ ℂ} [NumberField K] (bK : K) (hbK_coe : (bK : ℂ) = β)
    {r s : ℕ → ℕ} {I : ℕ → ℕ → Finset ℕ} (hrs : ∀ n, r n < s n) (h0 : ∀ n, I n 0 = {0})
    (hInt : ∀ n j, IsNatInterval (I n j)) (hLt : ∀ n j, NatIntervalLt (I n j) (I n (j + 1)))
    (hs : StrictMono s) {δ : ℕ} {c₂ C_t : ℝ} (hc₂ : 0 < c₂) {N_base : ℕ}
    (hn₂ : ∀ n ≥ N_base, ∀ j h₁ h₂, c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ))
    (ht_hi : ∀ n ≥ N_base, (((I n δ).max' (hInt n δ).nonempty : ℕ) : ℝ) ≤ C_t * (s n : ℝ))
    {J : Finset ℕ} (hJ_sub : J ⊆ Finset.Icc 1 δ) {A' : Set ℕ} (hA' : A'.Infinite)
    (hAN : ∀ n ∈ A', N_base ≤ n) (haJ_nz : ∀ n ∈ A', ∀ j ∈ J, ajElem u bK (r n) (s n) (I n j) ≠ 0)
    (γ₁ γ₂ γ₃ : K) (γJ : {j : ℕ // j ∈ J} → K)
    (hrel : ∀ n ∈ A', γ₁ * bK ^ s n + γ₂ * bK ^ r n + γ₃ * a3Elem u bK (r n) (s n) +
      ∑ j : {j : ℕ // j ∈ J}, γJ j * ajElem u bK (r n) (s n) (I n j.1) = 0) :
    ∀ j : {j : ℕ // j ∈ J}, γJ j = 0 := by
  classical
  have hβ_ne : β ≠ 0 := fun h ↦ by rw [h, norm_zero] at hβ_norm; linarith
  have hbK_ne : bK ≠ 0 := fun h ↦ hβ_ne (by rw [← hbK_coe, h]; rfl)
  have hbK_int : IsIntegral ℚ bK := IsIntegral.of_finite ℚ bK
  have hbK_fin : ¬IsOfFinOrder bK := by
    rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨m, hm, hpow⟩
    have hpowC : β ^ m = 1 := by simpa [hbK_coe] using congrArg (algebraMap K ℂ) hpow
    linarith [one_lt_pow₀ hβ_norm hm.ne', show ‖β‖ ^ m = 1 by rw [← norm_pow, hpowC, norm_one]]
  let H_b : ℝ := NumberField.absMulHeight₁ bK
  have hHb : 1 < H_b := NumberField.one_lt_absMulHeight₁ hbK_int hbK_ne hbK_fin
  have hlogHb : 0 < Real.log H_b := Real.log_pos hHb
  let γ : ℕ → K := fun j ↦ if hj : j ∈ J then γJ ⟨j, hj⟩ else 0
  let Q_u (N : ℕ) : K[T;T⁻¹] := ∑ i ∈ Finset.range (N + 1),
    LaurentPolynomial.C (γ₃ * ((u i : ℕ) : K)) * LaurentPolynomial.T ((N - i : ℕ) : ℤ)
  let P_pos (n : ℕ) : K[T;T⁻¹] := LaurentPolynomial.C γ₁ * LaurentPolynomial.T (s n : ℤ) +
    LaurentPolynomial.C γ₂ * LaurentPolynomial.T (r n : ℤ) + Q_u (s n) - Q_u (r n)
  let P_blk (n j : ℕ) : K[T;T⁻¹] := ∑ i ∈ I n j,
    LaurentPolynomial.C (γ j * ((((u (i + s n) : ℕ) : ℤ) - ((u (i + r n) : ℕ) : ℤ)) : K)) *
      LaurentPolynomial.T (-(i : ℤ))
  let f_sub (n : ℕ) (J' : Finset ℕ) : K[T;T⁻¹] := P_pos n + ∑ j ∈ J', P_blk n j
  let S_3 : Finset K := insert 0 ((Finset.range b).image fun d : ℕ ↦ γ₃ * (d : K))
  let Pool_pos : Finset K := (((({0, γ₁} : Finset K) ×ˢ ({0, γ₂} : Finset K)) ×ˢ
    (S_3 ×ˢ S_3)).image fun p ↦ p.1.1 + p.1.2 + p.2.1 - p.2.2)
  let Pool_neg : Finset K := insert 0 (J.biUnion fun j ↦
    (Finset.Icc (-(b : ℤ)) (b : ℤ)).image fun z : ℤ ↦ γ j * (z : K))
  let Pool : Finset K := Pool_pos ∪ Pool_neg
  have hQu_supp (N : ℕ) (m : ℤ) (hm : (Q_u N).coeff m ≠ 0) : 0 ≤ m ∧ m ≤ (N : ℤ) := by
    obtain ⟨i, hi, rfl⟩ := exists_of_mem_support_sum_T (Finsupp.mem_support_iff.mpr hm)
    have := Finset.mem_range.mp hi; omega
  have hQu_mem (N : ℕ) (m : ℤ) : (Q_u N).coeff m ∈ S_3 := coeff_sum_T_mem _ _ _
    (fun _ hi₁ _ hi₂ _ ↦ by simp only [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂; omega) S_3
    (Finset.mem_insert_self 0 _) (fun i _ ↦ Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(u i : ℕ), Finset.mem_range.mpr (u i).isLt, rfl⟩)) m
  have hP_pos_supp (n : ℕ) (m : ℤ) (hm : m ∈ (P_pos n).coeff.support) :
      0 ≤ m ∧ m ≤ (s n : ℤ) := by
    by_contra hout; have hne0 := Finsupp.mem_support_iff.mp hm; dsimp only [P_pos] at hne0
    rw [coeff_sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_C_mul_T_apply, coeff_C_mul_T_apply] at hne0
    have h3 : (Q_u (s n)).coeff m = 0 := by by_contra h; have := hQu_supp (s n) m h; omega
    have h4 : (Q_u (r n)).coeff m = 0 := by
      by_contra h; have := hQu_supp (r n) m h; have := hrs n; omega
    rw [h3, h4] at hne0; have := hrs n
    split_ifs at hne0 <;> [omega; omega; omega; exact hne0 (by ring)]
  have hP_pos_pool (n : ℕ) (m : ℤ) : (P_pos n).coeff m ∈ Pool_pos := by
    have hc1 : (LaurentPolynomial.C γ₁ * LaurentPolynomial.T (s n : ℤ)).coeff m ∈
        ({0, γ₁} : Finset K) := by rw [coeff_C_mul_T_apply]; split_ifs <;> simp
    have hc2 : (LaurentPolynomial.C γ₂ * LaurentPolynomial.T (r n : ℤ)).coeff m ∈
        ({0, γ₂} : Finset K) := by rw [coeff_C_mul_T_apply]; split_ifs <;> simp
    dsimp only [P_pos]; rw [coeff_sub_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Finset.mem_image.mpr ⟨((_, _), (_, _)), Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hc1, hc2⟩, Finset.mem_product.mpr ⟨hQu_mem _ m, hQu_mem _ m⟩⟩, rfl⟩
  have hP_blk_supp (n j : ℕ) (m : ℤ) (hm : m ∈ (P_blk n j).coeff.support) :
      -((I n j).max' (hInt n j).nonempty : ℤ) ≤ m ∧
        m ≤ -((I n j).min' (hInt n j).nonempty : ℤ) := by
    obtain ⟨i, hi, rfl⟩ := exists_of_mem_support_sum_T hm
    have := (I n j).min'_le i hi; have := (I n j).le_max' i hi; omega
  have hf_pool (n : ℕ) {J' : Finset ℕ} (hJ' : J' ⊆ J) (m : ℤ) :
      (f_sub n J').coeff m ∈ Pool := by
    dsimp only [f_sub]; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    by_cases hm0 : 0 ≤ m
    · have hblk0 : (∑ j ∈ J', P_blk n j).coeff m = 0 := by
        rw [coeff_finset_sum_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_; by_contra hj_ne
        obtain ⟨i, hi, rfl⟩ := exists_of_mem_support_sum_T (Finsupp.mem_support_iff.mpr hj_ne)
        have := NatIntervalLt.of_chain_lt (fun q ↦ (hInt n q).nonempty) (hLt n)
          (Finset.mem_Icc.mp (hJ_sub (hJ' hj))).1 0
          (by rw [h0 n]; exact Finset.mem_singleton_self 0) i hi; omega
      rw [hblk0, add_zero]; exact Finset.mem_union_left _ (hP_pos_pool n m)
    · have hpos0 : (P_pos n).coeff m = 0 := by
        by_contra hp; exact hm0 (hP_pos_supp n m (Finsupp.mem_support_iff.mpr hp)).1
      rw [hpos0, zero_add]; refine Finset.mem_union_right _ ?_; rw [coeff_finset_sum_apply]
      by_cases hex : ∃ j ∈ J', (P_blk n j).coeff m ≠ 0
      · obtain ⟨j₀, hj₀, hj₀_ne⟩ := hex; rw [Finset.sum_eq_single j₀]
        · exact coeff_sum_T_mem _ _ _ (fun _ _ _ _ _ ↦ by omega) Pool_neg
            (Finset.mem_insert_self 0 _) (fun i _ ↦ Finset.mem_insert_of_mem <|
              Finset.mem_biUnion.mpr ⟨j₀, hJ' hj₀, Finset.mem_image.mpr
                ⟨((u (i + s n) : ℕ) : ℤ) - ((u (i + r n) : ℕ) : ℤ), Finset.mem_Icc.mpr
                  (by have := (u (i + s n)).isLt; have := (u (i + r n)).isLt; omega),
                  by push_cast; rfl⟩⟩) m
        · intro j _ hne; by_contra hj_ne
          obtain ⟨i₀, hi₀, hm₀⟩ := exists_of_mem_support_sum_T (Finsupp.mem_support_iff.mpr hj₀_ne)
          obtain ⟨i, hi, hm⟩ := exists_of_mem_support_sum_T (Finsupp.mem_support_iff.mpr hj_ne)
          have hii : i = i₀ := by omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Finset.disjoint_left.mp (NatIntervalLt.of_chain_lt
              (fun q ↦ (hInt n q).nonempty) (hLt n) hlt).disjoint hi (hii ▸ hi₀)
          · exact Finset.disjoint_left.mp (NatIntervalLt.of_chain_lt
              (fun q ↦ (hInt n q).nonempty) (hLt n) hgt).disjoint (hii ▸ hi₀) hi
        · exact fun hnot ↦ absurd hj₀ hnot
      · push Not at hex; rw [Finset.sum_eq_zero hex]; exact Finset.mem_insert_self 0 _
  let C_P : ℝ := TauCeti.absoluteProjectiveTupleHeight (Subtype.val : Pool → K)
  have hCP1 : 1 ≤ C_P := TauCeti.one_le_absoluteProjectiveTupleHeight _
  have hf_sub_height (n : ℕ) {J' : Finset ℕ} (hJ' : J' ⊆ J) :
      (f_sub n J').absProjectiveHeight ≤ C_P := by
    rw [LaurentPolynomial.absProjectiveHeight_def]
    exact TauCeti.absoluteProjectiveTupleHeight_comp_le (x := (Subtype.val : Pool → K))
      (fun p ↦ (IsIntegral.of_finite ℚ p.1).isAlgebraic)
      (fun m : (f_sub n J').coeff.support ↦ ⟨(f_sub n J').coeff m.1, hf_pool n hJ' m.1⟩)
  have hf_sub_card (n : ℕ) {J' : Finset ℕ} (hJ' : J' ⊆ J) :
      (f_sub n J').coeff.support.card ≤ (s n + (I n δ).max' (hInt n δ).nonempty) + 1 := by
    refine (Finset.card_le_card (t := Finset.Icc
        (-((I n δ).max' (hInt n δ).nonempty : ℤ)) (s n : ℤ)) fun m hm ↦ ?_).trans
      (by rw [Int.card_Icc]; omega)
    rw [Finset.mem_Icc]; have hne0 := Finsupp.mem_support_iff.mp hm; dsimp only [f_sub] at hne0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_finset_sum_apply] at hne0
    by_cases hpos : (P_pos n).coeff m ≠ 0
    · have := hP_pos_supp n m (Finsupp.mem_support_iff.mpr hpos); omega
    · push Not at hpos; rw [hpos, zero_add] at hne0
      obtain ⟨j, hjJ', hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
      have hbds := hP_blk_supp n j m (Finsupp.mem_support_iff.mpr hj_ne)
      have := max'_mono_of_le (hInt n) (hLt n) (Finset.mem_Icc.mp (hJ_sub (hJ' hjJ'))).2; omega
  let α_exp : ℝ := c₂ * Real.log H_b / 2
  have hα_pos : 0 < α_exp := by positivity
  obtain ⟨n, hnA', hn_gt⟩ := hA'.exists_gt (max N_base (Nat.ceil ((1 + C_t) * C_P / α_exp ^ 2) + 1))
  have hnb : N_base ≤ n := hAN n hnA'
  let t_n : ℕ := (I n δ).max' (hInt n δ).nonempty
  have hgap_master : ((s n + t_n : ℕ) : ℝ) * C_P < H_b ^ (c₂ * (s n : ℝ)) := by
    have hs_id : n ≤ s n := hs.id_le n
    have hs_ge_req : (1 + C_t) * C_P / α_exp ^ 2 ≤ (s n : ℝ) :=
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil ((1 + C_t) * C_P / α_exp ^ 2) ≤ n))).trans (Nat.cast_le.mpr hs_id)
    have hst_le : ((s n + t_n : ℕ) : ℝ) ≤ (1 + C_t) * (s n : ℝ) := by
      have : (t_n : ℝ) ≤ C_t * (s n : ℝ) := ht_hi n hnb; push_cast; linarith
    have hlhs : ((s n + t_n : ℕ) : ℝ) * C_P ≤ (α_exp * (s n : ℝ)) ^ 2 := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hα_pos)).mp hs_ge_req
      have h2 := mul_le_mul_of_nonneg_right hst_le (zero_le_one.trans hCP1)
      nlinarith [Nat.cast_nonneg (α := ℝ) (s n)]
    have hexp_le : (α_exp * (s n : ℝ) + 1) ^ 2 ≤ Real.exp (2 * (α_exp * (s n : ℝ))) :=
      (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2).trans_eq
        (by rw [sq, ← Real.exp_add]; ring_nf)
    have hrpow_eq : H_b ^ (c₂ * (s n : ℝ)) = Real.exp (2 * (α_exp * (s n : ℝ))) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hHb)]; congr 1; dsimp only [α_exp]; ring
    nlinarith [mul_nonneg hα_pos.le (Nat.cast_nonneg (α := ℝ) (s n))]
  have hpeel : ∀ (m_card : ℕ) (J' : Finset ℕ), J' ⊆ J → J'.card = m_card →
      (f_sub n J').evalField bK = 0 → ∀ j ∈ J', γ j = 0 := by
    intro m_card; induction m_card with
    | zero => intro J' _ hcard _ j hj; simp [Finset.card_eq_zero.mp hcard] at hj
    | succ m_card ih =>
      intro J' hJ' hcard hf_eval
      have hJ'_ne : J'.Nonempty := Finset.card_pos.mp (by omega)
      let j_max : ℕ := J'.max' hJ'_ne
      have hj_max_J' : j_max ∈ J' := J'.max'_mem hJ'_ne
      have hj_max_J : j_max ∈ J := hJ' hj_max_J'
      let j_prev : ℕ := j_max - 1
      have hj_succ : j_prev + 1 = j_max :=
        Nat.sub_add_cancel (Finset.mem_Icc.mp (hJ_sub hj_max_J)).1
      let J'' : Finset ℕ := J'.erase j_max
      have hJ''_sub : J'' ⊆ J := (Finset.erase_subset _ _).trans hJ'
      have hf_eq : f_sub n J' = P_blk n j_max + f_sub n J'' := by
        dsimp only [f_sub]; rw [← Finset.add_sum_erase J' (P_blk n) hj_max_J']; abel
      have hprev_lt : (I n j_prev).max' (hInt n j_prev).nonempty <
          (I n j_max).min' (hInt n j_max).nonempty :=
        (natIntervalLt_iff_max_lt_min (hInt n j_prev).nonempty (hInt n j_max).nonempty).mp
          (hj_succ ▸ hLt n j_prev)
      let d₀ : ℤ := -((I n j_max).min' (hInt n j_max).nonempty : ℤ)
      let d₁ : ℤ := -((I n j_prev).max' (hInt n j_prev).nonempty : ℤ)
      have hh_supp (m : ℤ) (hm : m ∈ (f_sub n J'').coeff.support) : d₁ ≤ m := by
        have hne0 := Finsupp.mem_support_iff.mp hm; dsimp only [f_sub] at hne0
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_finset_sum_apply] at hne0
        by_cases hpos : (P_pos n).coeff m ≠ 0
        · have := hP_pos_supp n m (Finsupp.mem_support_iff.mpr hpos); dsimp only [d₁]; omega
        · push Not at hpos; rw [hpos, zero_add] at hne0
          obtain ⟨j, hjJ'', hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
          have hbds := hP_blk_supp n j m (Finsupp.mem_support_iff.mpr hj_ne)
          have hj_lt : j < j_max := lt_of_le_of_ne
            (J'.le_max' j (Finset.mem_of_mem_erase hjJ'')) (Finset.mem_erase.mp hjJ'').1
          have := max'_mono_of_le (hInt n) (hLt n) (by omega : j ≤ j_prev)
          dsimp only [d₁]; omega
      have hgap_step : ((s n + t_n : ℕ) : ℝ) * (f_sub n J').absProjectiveHeight <
          H_b ^ (d₁ - d₀) := by
        let dist : ℕ := natSetDist (I n j_prev) (I n (j_prev + 1))
          (hInt n j_prev).nonempty (hInt n (j_prev + 1)).nonempty
        have hdist_eq : d₁ - d₀ = (dist : ℤ) := by
          have := natSetDist_eq_min_sub_max (hI := (hInt n j_prev).nonempty)
            (hJ := (hInt n (j_prev + 1)).nonempty) (hLt n j_prev)
          have : (I n (j_prev + 1)).min' (hInt n (j_prev + 1)).nonempty =
              (I n j_max).min' (hInt n j_max).nonempty := by simp [hj_succ]
          dsimp only [d₀, d₁, dist] at *; omega
        rw [hdist_eq, zpow_natCast, ← Real.rpow_natCast H_b dist]
        exact ((mul_le_mul_of_nonneg_left (hf_sub_height n hJ') (Nat.cast_nonneg _)).trans_lt
          hgap_master).trans_le (Real.rpow_le_rpow_of_exponent_le hHb.le
            (hn₂ n hnb j_prev (hInt n j_prev).nonempty (hInt n (j_prev + 1)).nonempty))
      have ⟨hg0, hh0⟩ := LaurentPolynomial.evalField_eq_zero_of_gap_mul
        hbK_int.isAlgebraic hbK_ne hf_eq
        (fun m _ ↦ (IsIntegral.of_finite ℚ ((f_sub n J').coeff m)).isAlgebraic)
        (by dsimp only [d₀, d₁]; omega : d₀ < d₁)
        (fun m hm ↦ (hP_blk_supp n j_max m hm).2) hh_supp (hf_sub_card n hJ') hgap_step hf_eval
      have hγ_max : γ j_max = 0 := by
        have hgeval : (P_blk n j_max).evalField bK =
            γ j_max * ajElem u bK (r n) (s n) (I n j_max) := by
          dsimp only [P_blk]; rw [ajElem_def, LaurentPolynomial.evalField_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [LaurentPolynomial.evalField_C_mul_T, mul_assoc]
        exact (mul_eq_zero.mp (hgeval ▸ hg0)).resolve_right (haJ_nz n hnA' j_max hj_max_J)
      intro j hj; by_cases hj_eq : j = j_max
      · exact hj_eq ▸ hγ_max
      · exact ih J'' hJ''_sub (by rw [Finset.card_erase_of_mem hj_max_J', hcard]; rfl) hh0
          j (Finset.mem_erase.mpr ⟨hj_eq, hj⟩)
  have hf_full_eval : (f_sub n J).evalField bK = 0 := by
    dsimp only [f_sub]; rw [LaurentPolynomial.evalField_add, LaurentPolynomial.evalField_sum]
    have hpos_eval : (P_pos n).evalField bK =
        γ₁ * bK ^ s n + γ₂ * bK ^ r n + γ₃ * a3Elem u bK (r n) (s n) := by
      dsimp only [P_pos, Q_u]
      rw [a3Elem_def, LaurentPolynomial.evalField_sub, LaurentPolynomial.evalField_add,
        LaurentPolynomial.evalField_add, LaurentPolynomial.evalField_C_mul_T,
        LaurentPolynomial.evalField_C_mul_T, LaurentPolynomial.evalField_sum,
        LaurentPolynomial.evalField_sum, zpow_natCast, zpow_natCast, mul_sub,
        Finset.mul_sum, Finset.mul_sum]
      simp only [LaurentPolynomial.evalField_C_mul_T, zpow_natCast, mul_assoc]; ring
    have hblk_eval : ∑ j ∈ J, (P_blk n j).evalField bK =
        ∑ j : {j : ℕ // j ∈ J}, γJ j * ajElem u bK (r n) (s n) (I n j.1) := by
      rw [← Finset.sum_attach J]
      refine Finset.sum_congr (rfl : J.attach = Finset.univ) fun j _ ↦ ?_
      dsimp only [P_blk]
      rw [ajElem_def, show γ j.1 = γJ j by simp [γ, j.2], LaurentPolynomial.evalField_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [LaurentPolynomial.evalField_C_mul_T, mul_assoc]
    rw [hpos_eval, hblk_eval]; exact hrel n hnA'
  intro j; simpa [γ, j.2] using hpeel J.card J Subset.rfl rfl hf_full_eval j.1 j.2

/-! ### 3. Single-Form Subspace Step with Distinguished Coordinate `j₀` -/

private noncomputable def prefixCoord {K : Type*} [Ring K] {b : ℕ} (u : ℕ → Fin b) (bK : K)
    (r s : ℕ) (k : ℕ) (i : Fin k) : K :=
  if i.1 = 0 then bK ^ s else if i.1 = 1 then bK ^ r else a3Elem u bK r s

private lemma exists_subspace_rel_of_j0_lower {b : ℕ} (hb_pos : 0 < b) (u : ℕ → Fin b)
    {β : ℂ} (hβ_norm : 1 < ‖β‖) {K : IntermediateField ℚ ℂ} [NumberField K] (bK : K)
    (hbK_coe : (bK : ℂ) = β) (v₀ : InfinitePlace K) (hv₀_apply : ∀ x : K, v₀ x = ‖(x : ℂ)‖)
    (Sfin : Finset (FinitePlace K)) (hSb : ∀ w : FinitePlace K, w ∉ Sfin → w bK = 1)
    {κ : ℝ} (hκ2 : 2 ≤ κ) (hκb : 2 * (b : ℝ) ≤ κ)
    (hκ_inf : ∀ v : InfinitePlace K, v bK ≤ κ ∧ v bK⁻¹ ≤ κ)
    (hκ_fin : ∀ w ∈ Sfin, w bK ≤ κ ∧ w bK⁻¹ ≤ κ)
    {r s : ℕ → ℕ} {I : ℕ → ℕ → Finset ℕ} (hrs : ∀ n, r n < s n) (h0 : ∀ n, I n 0 = {0})
    (hInt : ∀ n j, IsNatInterval (I n j)) (hLt : ∀ n j, NatIntervalLt (I n j) (I n (j + 1)))
    (hs : StrictMono s) {δ : ℕ} (hδ1 : 1 ≤ δ) {c₂ : ℝ} (hc₂ : 0 < c₂) {N_base : ℕ}
    (hn₂ : ∀ n ≥ N_base, ∀ j h₁ h₂, c₂ * (s n : ℝ) ≤ (natSetDist (I n j) (I n (j + 1)) h₁ h₂ : ℝ))
    {t : ℕ → ℕ} (ht_eq : ∀ n, t n = (I n δ).max' (hInt n δ).nonempty)
    (hden_le : ∀ n ≥ N_base, ∀ hne : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty,
      finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hne ≤ (v₀.mult : ℝ) * Real.log ‖β‖ /
        (4 * ((Module.finrank ℚ K + Sfin.card : ℕ) : ℝ) * Real.log κ))
    (ht_ge_ρ : ∀ n ≥ N_base, max 1 ((4 * ((Module.finrank ℚ K + Sfin.card : ℕ) : ℝ) *
      Real.log κ) / ((v₀.mult : ℝ) * Real.log ‖β‖)) * (s n : ℝ) ≤ (t n : ℝ))
    {J : Finset ℕ} (hJ_sub : J ⊆ Finset.Icc 1 δ) {j₀ : ℕ} (hj₀J : j₀ ∈ J)
    {k_left : ℕ} (hk_cases : k_left = 2 ∨ k_left = 3)
    {A : Set ℕ} (hA : A.Infinite) (hAN : ∀ n ∈ A, N_base ≤ n)
    (hj₀_nz : ∀ n ∈ A, ajElem u bK (r n) (s n) (I n j₀) ≠ 0)
    (hj₀_low : ∀ n ∈ A, ‖β‖ ^ (-(t n : ℝ) / 6) ≤ ‖((ajElem u bK (r n) (s n) (I n j₀) : K) : ℂ)‖)
    (L : Module.Dual K ((Fin k_left ⊕ {j : ℕ // j ∈ J}) → K))
    (hL_single : L (Pi.single (Sum.inr ⟨j₀, hj₀J⟩) 1) ≠ 0)
    (hL_approx : ∀ n ∈ A, ‖((L (Sum.elim (prefixCoord u bK (r n) (s n) k_left)
      fun j ↦ ajElem u bK (r n) (s n) (I n j.1)) : K) : ℂ)‖ ≤
        (b : ℝ) / (‖β‖ - 1) * ‖β‖ ^ (-(t n : ℤ))) :
    ∃ (φ : (Fin k_left ⊕ {j : ℕ // j ∈ J}) → K) (A' : Set ℕ),
      φ ≠ 0 ∧ A' ⊆ A ∧ A'.Infinite ∧ ∀ n ∈ A', ∑ i, φ i * (Sum.elim
        (prefixCoord u bK (r n) (s n) k_left)
        (fun j ↦ ajElem u bK (r n) (s n) (I n j.1))) i = 0 := by
  classical
  have hβ_pos : 0 < ‖β‖ := zero_lt_one.trans hβ_norm
  have hβ_ne : β ≠ 0 := fun h ↦ by rw [h, norm_zero] at hβ_norm; linarith
  have hbK_ne : bK ≠ 0 := fun h ↦ hβ_ne (by rw [← hbK_coe, h]; rfl)
  have hlogβ : 0 < Real.log ‖β‖ := Real.log_pos hβ_norm
  have hκ1 : 1 < κ := by linarith
  have hlogκ : 0 < Real.log κ := Real.log_pos hκ1
  have hv₀_mult_pos : (0 : ℝ) < (v₀.mult : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero v₀.mult_ne_zero)
  let W_S : ℕ := Module.finrank ℚ K + Sfin.card
  have hWS_pos : (0 : ℝ) < (W_S : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (Module.finrank_pos (R := ℚ) (M := K)) (Nat.le_add_right _ _)
  have ht_pos (n : ℕ) : 1 ≤ t n := ht_eq n ▸ NatIntervalLt.of_chain_lt
    (fun j ↦ (hInt n j).nonempty) (hLt n) (by omega : 0 < δ) 0
    (by rw [h0 n]; exact Finset.mem_singleton_self 0) _ ((I n δ).max'_mem (hInt n δ).nonempty)
  let ι := Fin k_left ⊕ {j : ℕ // j ∈ J}
  let i₀ : ι := Sum.inr ⟨j₀, hj₀J⟩
  have hι : 2 ≤ Fintype.card ι := by
    rw [Fintype.card_sum, Fintype.card_fin]; rcases hk_cases <;> omega
  let x : ℕ → ι → K := fun n ↦
    Sum.elim (prefixCoord u bK (r n) (s n) k_left) fun j ↦ ajElem u bK (r n) (s n) (I n j.1)
  have hw₀_lo : (v₀.1).LiesOver v₀.1 := ⟨AbsoluteValue.ext fun _ ↦ rfl⟩
  let C₀ : ℝ := (b : ℝ) / (‖β‖ - 1)
  have hC₀_pos : 0 < C₀ := div_pos (by exact_mod_cast hb_pos) (sub_pos.mpr hβ_norm)
  let C_H : ℝ := 3 * (W_S : ℝ) * Real.log κ / Real.log ‖β‖
  have hCH_pos : 0 < C_H := by positivity
  let ε_sub : ℝ := (v₀.mult : ℝ) / (4 * C_H)
  have hε_sub : 0 < ε_sub := by positivity
  obtain ⟨T, hT_prop, hT_cov⟩ :=
    subspace_theorem_one_form hι Sfin v₀ v₀.1 L i₀ hL_single hε_sub
  let C_fac : ℝ := C₀ ^ v₀.mult * κ ^ (W_S * (2 + δ))
  have hC_fac_pos : 0 < C_fac := by positivity
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ n ≥ N₁, N_base ≤ n →
      C_fac ≤ ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 12) := by
    let M_req : ℝ := 12 * Real.log C_fac / ((v₀.mult : ℝ) * Real.log ‖β‖)
    refine ⟨max N_base (Nat.ceil (M_req / c₂) + 1), fun n hn hnb ↦ ?_⟩
    have ht_ge : c₂ * (s n : ℝ) ≤ (t n : ℝ) := by
      have h1 := ht_eq n ▸ max'_ge_mul_c2 (hInt n) (hLt n) (hn₂ n hnb) δ
      have : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ1
      nlinarith [mul_nonneg hc₂.le (Nat.cast_nonneg (α := ℝ) (s n))]
    have hs_id : n ≤ s n := hs.id_le n
    have hM_le : M_req ≤ (t n : ℝ) := by
      have h1 : M_req ≤ (n : ℝ) * c₂ := (div_le_iff₀ hc₂).mp
        ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (M_req / c₂) ≤ n)))
      linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs_id : (n : ℝ) ≤ (s n : ℝ)) hc₂.le]
    rw [← Real.exp_log hC_fac_pos, Real.rpow_def_of_pos hβ_pos]; refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hM_le (mul_nonneg hv₀_mult_pos.le hlogβ.le)
    have heq : (v₀.mult : ℝ) * Real.log ‖β‖ * M_req = 12 * Real.log C_fac := by
      dsimp only [M_req]; field_simp [hv₀_mult_pos.ne', hlogβ.ne']
    linarith
  let A_big : Set ℕ := {n ∈ A | N₁ ≤ n}
  have hA_big : A_big.Infinite := by
    refine fun hfin_big ↦ hA ?_
    have hfin_lt : {n ∈ A | n < N₁}.Finite :=
      (Finset.finite_toSet (Finset.range N₁)).subset fun _ hn ↦ Finset.mem_range.mpr hn.2
    refine (hfin_lt.union hfin_big).subset fun n hn ↦ ?_
    by_cases h : n < N₁ <;> [exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, le_of_not_gt h⟩]
  have hcov_big : ∀ n ∈ A_big, ∃ W ∈ T, x n ∈ W := fun n ⟨hnA, hnN₁⟩ ↦ by
    have hnb : N_base ≤ n := hAN n hnA
    have hs_le_t : s n ≤ t n := Nat.cast_le.mp
      ((le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)).trans (ht_ge_ρ n hnb))
    have hx_ne : x n ≠ 0 := fun h ↦ hj₀_nz n hnA (congrFun h i₀)
    have hx_sInt : ∀ w : FinitePlace K, w ∉ Sfin → ∀ i : ι, w (x n i) ≤ 1 := fun w hw i ↦ by
      rcases i with i | j
      · dsimp only [x, Sum.elim_inl, prefixCoord]
        split_ifs <;> [simp [hSb w hw]; simp [hSb w hw]; exact a3Elem_sInt u (hSb w hw) (r n) (s n)]
      · exact ajElem_sInt u (hSb w hw) (r n) (s n) (I n j.1)
    have hL_pow : (v₀.1 (L fun j ↦ algebraMap K K (x n j))) ^ v₀.mult ≤
        C₀ ^ v₀.mult * ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ)) := by
      change v₀ (L (x n)) ^ v₀.mult ≤ _
      rw [hv₀_apply (L (x n))]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hL_approx n hnA) _).trans_eq ?_
      rw [mul_pow]; congr 1
      rw [← zpow_natCast (‖β‖ ^ (-(t n : ℤ))) v₀.mult, ← zpow_mul, ← Real.rpow_intCast]
      congr 1; push_cast; ring
    have hp_left : ∏ i : Fin k_left, prodS Sfin (prefixCoord u bK (r n) (s n) k_left i) ≤
        κ ^ (W_S * 2) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4) := by
      have hp_pow (m : ℕ) : prodS Sfin (bK ^ m) = 1 := by
        simpa only [zpow_natCast] using prodS_zpow_eq_one Sfin hbK_ne hSb m
      rcases hk_cases with rfl | rfl
      · rw [Fin.prod_univ_two]; change prodS Sfin (bK ^ s n) * prodS Sfin (bK ^ r n) ≤ _
        rw [hp_pow, hp_pow, mul_one]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ1.le)
          (Real.one_le_rpow hβ_norm.le (by positivity))
      · rw [Fin.prod_univ_three]
        change prodS Sfin (bK ^ s n) * prodS Sfin (bK ^ r n) *
          prodS Sfin (a3Elem u bK (r n) (s n)) ≤ _
        rw [hp_pow, hp_pow, one_mul, one_mul]
        have h2 : κ ^ (W_S * s n) ≤ ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4) := by
          rw [← Real.rpow_natCast]; refine rpow_le_rpow_of_log_le hκ1 hβ_norm ?_; push_cast
          have hρ2 := (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Nat.cast_nonneg _)).trans
            (ht_ge_ρ n hnb)
          have hmul := mul_le_mul_of_nonneg_left hρ2 (mul_nonneg hv₀_mult_pos.le hlogβ.le)
          have heq : (v₀.mult : ℝ) * Real.log ‖β‖ *
              ((4 * ((Module.finrank ℚ K + Sfin.card : ℕ) : ℝ) * Real.log κ) /
                ((v₀.mult : ℝ) * Real.log ‖β‖) * (s n : ℝ)) =
              4 * ((W_S : ℝ) * (s n : ℝ) * Real.log κ) := by
            dsimp only [W_S]; field_simp [hv₀_mult_pos.ne', hlogβ.ne']
          dsimp only [W_S] at hmul heq ⊢; push_cast at hmul heq ⊢; linarith
        calc prodS Sfin (a3Elem u bK (r n) (s n)) ≤ κ ^ (W_S * (s n + 2)) :=
              prodS_a3Elem_le u Sfin hκ2 hκb (fun v ↦ (hκ_inf v).1) (fun w hw ↦ (hκ_fin w hw).1)
                (hrs n).le
          _ = κ ^ (W_S * 2) * κ ^ (W_S * s n) := by rw [← pow_add]; congr 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
    have hpJ : ∏ j : {j : ℕ // j ∈ J}, prodS Sfin (ajElem u bK (r n) (s n) (I n j.1)) ≤
        κ ^ (W_S * δ) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4) := by
      have h1 : ∏ j : {j : ℕ // j ∈ J}, prodS Sfin (ajElem u bK (r n) (s n) (I n j.1)) ≤
          ∏ j : {j : ℕ // j ∈ J}, κ ^ (W_S * ((I n j.1).card + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ prodS_nonneg Sfin _) fun j _ ↦ prodS_ajElem_le u Sfin
          hbK_ne hSb hκ2 hκb (fun v ↦ (hκ_inf v).2) (fun w hw ↦ (hκ_fin w hw).2) _ _ (hInt n j.1)
      have h2 : ∏ j : {j : ℕ // j ∈ J}, κ ^ (W_S * ((I n j.1).card + 1)) =
          κ ^ (W_S * J.card) * κ ^ (W_S * ∑ j ∈ J, (I n j).card) := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1
        rw [← Finset.mul_sum, Finset.univ_eq_attach,
          Finset.sum_attach J (fun j ↦ (I n j).card + 1)]
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]; ring
      have h3 : κ ^ (W_S * J.card) ≤ κ ^ (W_S * δ) := pow_le_pow_right₀ hκ1.le
        (Nat.mul_le_mul_left W_S ((Finset.card_le_card hJ_sub).trans (by simp [Nat.card_Icc])))
      have h4 : κ ^ (W_S * ∑ j ∈ J, (I n j).card) ≤ ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4) := by
        rw [← Real.rpow_natCast]; refine rpow_le_rpow_of_log_le hκ1 hβ_norm ?_
        have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 δ : Set ℕ) (I n) := fun q₁ _ q₂ _ hne ↦ by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (NatIntervalLt.of_chain_lt (fun j ↦ (hInt n j).nonempty) (hLt n) hlt).disjoint
          · exact
              (NatIntervalLt.of_chain_lt (fun j ↦ (hInt n j).nonempty) (hLt n) hgt).disjoint.symm
        have hle1 : ∑ j ∈ J, (I n j).card ≤ ((Finset.Icc 1 δ).biUnion (I n)).card := by
          rw [Finset.card_biUnion hdisj]; exact Finset.sum_le_sum_of_subset hJ_sub
        have hneS := biUnion_Icc_one_nonempty (fun j ↦ (hInt n j).nonempty) hδ1
        have hden := hden_le n hnb hneS
        rw [finsetDensity_def, max'_biUnion_Icc_one_eq_max' (fun j ↦ (hInt n j).nonempty)
          (hLt n) hδ1 hneS, ← ht_eq n] at hden
        have hc := (Nat.cast_le.mpr hle1).trans
          ((div_le_iff₀ (by exact_mod_cast ht_pos n : (0 : ℝ) < (t n : ℝ))).mp hden)
        have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg hWS_pos.le hlogκ.le)
        have heq : ((v₀.mult : ℝ) * Real.log ‖β‖ /
            (4 * ((Module.finrank ℚ K + Sfin.card : ℕ) : ℝ) * Real.log κ) * (t n : ℝ)) *
            ((W_S : ℝ) * Real.log κ) = (v₀.mult : ℝ) * (t n : ℝ) / 4 * Real.log ‖β‖ := by
          dsimp only [W_S] at hWS_pos ⊢; field_simp [hWS_pos.ne', hlogκ.ne']
        dsimp only [W_S] at hmul heq ⊢; push_cast at hmul heq ⊢; linarith
      exact h1.trans
        (h2 ▸ mul_le_mul h3 h4 (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    have hprod_all : ∏ i : ι, prodS Sfin (x n i) ≤
        κ ^ (W_S * (2 + δ)) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 2) := by
      rw [Fintype.prod_sum_type]; simp only [x, Sum.elim_inl, Sum.elim_inr]
      calc _ ≤ (κ ^ (W_S * 2) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4)) *
              (κ ^ (W_S * δ) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4)) :=
            mul_le_mul hp_left hpJ
              (Finset.prod_nonneg fun _ _ ↦ prodS_nonneg Sfin _) (by positivity)
        _ = (κ ^ (W_S * 2) * κ ^ (W_S * δ)) * (‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4) *
              ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 4)) := by ring
        _ = κ ^ (W_S * (2 + δ)) * ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 2) := by
            rw [← pow_add, ← Real.rpow_add hβ_pos]; congr 1 <;> [congr 1; congr 1] <;> ring
    have hP_omit_nn : 0 ≤ (∏ i ∈ Finset.univ.erase i₀, v₀ (x n i) ^ v₀.mult) *
        (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, ∏ i : ι, v (x n i) ^ v.mult) *
        (∏ w ∈ Sfin, ∏ i : ι, w (x n i)) :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _))
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)
    have hP_omit_le : (∏ i ∈ Finset.univ.erase i₀, v₀ (x n i) ^ v₀.mult) *
          (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, ∏ i : ι, v (x n i) ^ v.mult) *
          (∏ w ∈ Sfin, ∏ i : ι, w (x n i)) ≤
        κ ^ (W_S * (2 + δ)) * ‖β‖ ^ (2 * (v₀.mult : ℝ) * (t n : ℝ) / 3) := by
      have hv0_i0 : ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 6) ≤ v₀ (x n i₀) ^ v₀.mult := by
        change _ ≤ v₀ (ajElem u bK (r n) (s n) (I n j₀)) ^ v₀.mult
        rw [hv₀_apply, show ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 6) =
          (‖β‖ ^ (-(t n : ℝ) / 6)) ^ v₀.mult by
            rw [← Real.rpow_natCast _ v₀.mult, ← Real.rpow_mul hβ_pos.le]; congr 1; ring]
        exact pow_le_pow_left₀ (by positivity) (hj₀_low n hnA) _
      have hmul1 := (mul_le_mul_of_nonneg_right hv0_i0 hP_omit_nn).trans_eq
        (prodS_omit_eq Sfin v₀ i₀ (x n))
      have hmul2 := mul_le_mul_of_nonneg_left (hmul1.trans hprod_all)
        (Real.rpow_nonneg hβ_pos.le ((v₀.mult : ℝ) * (t n : ℝ) / 6))
      have hcancel (Y : ℝ) : ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 6) *
          (‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 6) * Y) = Y := by
        rw [← mul_assoc, ← Real.rpow_add hβ_pos,
          show (v₀.mult : ℝ) * (t n : ℝ) / 6 + -(v₀.mult : ℝ) * (t n : ℝ) / 6 = 0 by ring,
          Real.rpow_zero, one_mul]
      rw [hcancel] at hmul2; refine hmul2.trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add hβ_pos]; congr 2; ring
    have hH_le : Height.mulHeight (x n) ≤ ‖β‖ ^ (C_H * (t n : ℝ)) := by
      have hrlt := hrs n
      have hmax_bound (j : {j : ℕ // j ∈ J}) (k : ℕ) (hk : k ∈ I n j.1) : k - 0 ≤ t n := by
        rw [Nat.sub_zero, ht_eq n]
        exact ((I n j.1).le_max' k hk).trans
          (max'_mono_of_le (hInt n) (hLt n) (Finset.mem_Icc.mp (hJ_sub j.2)).2)
      have hpow_le (φ : AbsoluteValue K ℝ) (hle : φ bK ≤ κ) {m : ℕ} (hm : m ≤ t n + 2) :
          φ (bK ^ m) ≤ κ ^ (t n + 2) :=
        map_pow φ bK m ▸ (pow_le_pow_left₀ (apply_nonneg φ bK) hle m).trans
          (pow_le_pow_right₀ hκ1.le hm)
      have hlocal_inf (v : InfinitePlace K) (i : ι) : v (x n i) ≤ κ ^ (t n + 2) := by
        rcases i with i | j
        · dsimp only [x, Sum.elim_inl, prefixCoord]
          split_ifs <;> [exact hpow_le v.1 (hκ_inf v).1 (by omega);
            exact hpow_le v.1 (hκ_inf v).1 (by omega);
            exact (infinitePlace_a3Elem_le u hκ2 hκb (hκ_inf v).1 hrlt.le).trans
              (pow_le_pow_right₀ hκ1.le (by omega))]
        · simpa only [x, Sum.elim_inr, Nat.cast_zero, zpow_zero, one_mul] using
            infinitePlace_ajElem_shift_le u hbK_ne hκ2 hκb (hκ_inf v).2 (r n) (s n) 0 (t n)
              (I n j.1) (fun _ _ ↦ Nat.zero_le _) (hmax_bound j)
      have hlocal_fin (w : FinitePlace K) (hw : w ∈ Sfin) (i : ι) :
          w (x n i) ≤ κ ^ (t n + 2) := by
        rcases i with i | j
        · dsimp only [x, Sum.elim_inl, prefixCoord]
          split_ifs <;> [exact hpow_le w.1 (hκ_fin w hw).1 (by omega);
            exact hpow_le w.1 (hκ_fin w hw).1 (by omega);
            exact (finitePlace_a3Elem_le u hκ2 (hκ_fin w hw).1 hrlt.le).trans
              (pow_le_pow_right₀ hκ1.le (by omega))]
        · simpa only [x, Sum.elim_inr, Nat.cast_zero, zpow_zero, one_mul] using
            finitePlace_ajElem_shift_le u hbK_ne hκ2 (hκ_fin w hw).2 (r n) (s n) 0 (t n)
              (I n j.1) (fun _ _ ↦ Nat.zero_le _) (hmax_bound j)
      refine (mulHeight_le_of_local_le Sfin hx_ne hx_sInt (pow_nonneg (by linarith) _)
        hlocal_inf hlocal_fin).trans ?_
      rw [← pow_mul, ← Real.rpow_natCast]; refine rpow_le_rpow_of_log_le hκ1 hβ_norm ?_
      have hle3 : ((t n + 2) * W_S : ℝ) ≤ 3 * (W_S : ℝ) * (t n : ℝ) := by
        have : (1 : ℝ) ≤ t n := by exact_mod_cast ht_pos n
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hle3 hlogκ.le
      have heq : C_H * (t n : ℝ) * Real.log ‖β‖ = 3 * (W_S : ℝ) * (t n : ℝ) * Real.log κ := by
        dsimp only [C_H]; field_simp [hlogβ.ne']
      dsimp only [W_S] at hmul heq ⊢; push_cast at hmul heq ⊢; linarith
    refine hT_cov (x n) hx_ne hx_sInt ?_
    have hreassoc (X B C D : ℝ) : X * B * C * D = X * (B * C * D) := by ring
    rw [hreassoc]
    have hLHS_le : v₀.1 (L fun j ↦ algebraMap K K (x n j)) ^ v₀.mult *
          ((∏ i ∈ Finset.univ.erase i₀, v₀ (x n i) ^ v₀.mult) *
            (∏ v ∈ (Finset.univ : Finset (InfinitePlace K)).erase v₀, ∏ i : ι, v (x n i) ^ v.mult) *
            (∏ w ∈ Sfin, ∏ i : ι, w (x n i))) ≤
        ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 4) := by
      calc _ ≤ (C₀ ^ v₀.mult * ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ))) *
            (κ ^ (W_S * (2 + δ)) * ‖β‖ ^ (2 * (v₀.mult : ℝ) * (t n : ℝ) / 3)) :=
          mul_le_mul hL_pow hP_omit_le hP_omit_nn (by positivity)
        _ = C_fac * (‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ)) *
              ‖β‖ ^ (2 * (v₀.mult : ℝ) * (t n : ℝ) / 3)) := by dsimp only [C_fac]; ring
        _ = C_fac * ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 3) := by
            rw [← Real.rpow_add hβ_pos]; congr 2; ring
        _ ≤ ‖β‖ ^ ((v₀.mult : ℝ) * (t n : ℝ) / 12) * ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (hN₁ n hnN₁ hnb) (Real.rpow_nonneg hβ_pos.le _)
        _ = ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 4) := by rw [← Real.rpow_add hβ_pos]; congr 1; ring
    have hpow_eq : (‖β‖ ^ (C_H * (t n : ℝ))) ^ (-ε_sub) =
        ‖β‖ ^ (-(v₀.mult : ℝ) * (t n : ℝ) / 4) := by
      rw [← Real.rpow_mul hβ_pos.le]; congr 1; dsimp only [ε_sub]; field_simp [hCH_pos.ne']
    rw [← hpow_eq] at hLHS_le
    exact hLHS_le.trans
      (Real.rpow_le_rpow_of_nonpos (Height.mulHeight_pos _) hH_le (neg_nonpos.mpr hε_sub.le))
  obtain ⟨W, hWT, hA'_inf⟩ :=
    exists_infinite_mem_of_finset_cover hA_big T (fun W n ↦ x n ∈ W) hcov_big
  obtain ⟨φ, hφ_ne, hφ_zero⟩ := exists_ne_zero_dual_of_ne_top (hT_prop W hWT)
  exact ⟨φ, {n ∈ A_big | x n ∈ W}, hφ_ne, fun _ hn ↦ hn.1.1, hA'_inf,
    fun n hn ↦ hφ_zero (x n) hn.2⟩

/-! ### 4. Main Transcendence Theorems -/

/-- **Transcendence for strongly echoing words.**
For any strongly echoing infinite word `u : ℕ → Fin b` and any `ℚ`-algebraic complex number `β`
with `1 < ‖β‖`, the base-`β` series `wordValue u β` is transcendental over `ℚ`. -/
theorem transcendental_of_isStronglyEchoing {b : ℕ} {u : ℕ → Fin b}
    (hu : IsStronglyEchoing u) {β : ℂ} (hβ_alg : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖) :
    Transcendental ℚ (wordValue u β) := by
  classical
  have hb_pos : 0 < b := (u 0).pos
  rcases transcendental_or_mem_adjoin_of_isEchoing hu.isEchoing hβ_alg hβ_norm with htr | hmem
  · exact htr
  exfalso
  set α : ℂ := wordValue u β
  have hβ_ne : β ≠ 0 := fun h ↦ by rw [h, norm_zero] at hβ_norm; linarith
  have hlogβ : 0 < Real.log ‖β‖ := Real.log_pos hβ_norm
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({β} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hβ_alg.isIntegral
  have : NumberField K := {}
  let bK : K := ⟨β, IntermediateField.subset_adjoin ℚ {β} (Set.mem_singleton β)⟩
  have hbK_coe : (bK : ℂ) = β := rfl
  have hbK_ne : bK ≠ 0 := fun h ↦ hβ_ne (congrArg Subtype.val h)
  let αK : K := ⟨α, hmem⟩
  let v₀ : InfinitePlace K := InfinitePlace.mk (algebraMap K ℂ)
  have hv₀_apply (x : K) : v₀ x = ‖(x : ℂ)‖ := by simp [v₀]
  have hv₀_mult_pos : (0 : ℝ) < (v₀.mult : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero v₀.mult_ne_zero)
  let Sfin : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport hbK_ne).toFinset
  have hSb : ∀ w : FinitePlace K, w ∉ Sfin → w bK = 1 := fun w hw ↦ by
    by_contra hne; exact hw ((FinitePlace.hasFiniteMulSupport hbK_ne).mem_toFinset.mpr hne)
  let W_S : ℕ := Module.finrank ℚ K + Sfin.card
  have hWS_pos : (0 : ℝ) < (W_S : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (Module.finrank_pos (R := ℚ) (M := K)) (Nat.le_add_right _ _)
  obtain ⟨κ, hκ2, hκb, hκ_inf, hκ_fin⟩ := exists_kappa_bound Sfin b bK
  have hlogκ : 0 < Real.log κ := Real.log_pos (by linarith)
  let ε : ℝ := (v₀.mult : ℝ) * Real.log ‖β‖ / (4 * (W_S : ℝ) * Real.log κ)
  let ρ : ℝ := max 1 ((4 * (W_S : ℝ) * Real.log κ) / ((v₀.mult : ℝ) * Real.log ‖β‖))
  obtain ⟨r, s, I, hrs, h0, hInt, hLt, hcov, ⟨δ₀, hδ₀, n₀, hn₀⟩, hs,
      ⟨c₁, hc₁, n₁, hn₁⟩, ⟨c₂, hc₂, n₂, hn₂⟩, ⟨c₃, hc₃, n₃, hn₃⟩, hnv⟩ :=
    isStronglyEchoing_iff.mp hu (min (1 / 2) ε) (lt_min (by norm_num) (by positivity))
  obtain ⟨j₀, j₁, hj₀_1, hj₀₁, hfreq⟩ := hnv β hβ_alg hβ_norm
  let δ_j0 : ℕ := max δ₀ j₀
  have hδj0_1 : 1 ≤ δ_j0 := hj₀_1.trans (le_max_right _ _)
  let C_deg : ℕ := Nat.ceil (2 * (δ_j0 : ℝ) * c₃) + 1
  obtain ⟨c_L, hcL_pos, hcL_bound⟩ :=
    waldschmidt_ajElem_lower hb_pos u hβ_alg hβ_norm bK hbK_coe (by omega : 1 ≤ C_deg)
  let δ : ℕ := max δ₀ (max j₁ (Nat.ceil ((ρ + 6 * c_L) / c₂) + 1))
  have hδ1 : 1 ≤ δ := hδ₀.trans (le_max_left _ _)
  have hδ_ge : δ₀ ≤ δ := le_max_left _ _
  have hj₀_le_δ : j₀ ≤ δ := hj₀₁.le.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hρc_le : ρ + 6 * c_L ≤ (δ : ℝ) * c₂ := (div_le_iff₀ hc₂).mp <|
    (Nat.le_ceil _).trans (by
      have : Nat.ceil ((ρ + 6 * c_L) / c₂) + 1 ≤ δ := (le_max_right _ _).trans (le_max_right _ _)
      exact_mod_cast (by omega : Nat.ceil ((ρ + 6 * c_L) / c₂) ≤ δ))
  let N_base : ℕ := max 1 (max (max n₀ n₁) (max n₂ n₃))
  have hn_sub (n : ℕ) (hn : N_base ≤ n) : 1 ≤ n ∧ n₀ ≤ n ∧ n₁ ≤ n ∧ n₂ ≤ n ∧ n₃ ≤ n := by
    dsimp only [N_base] at hn; omega
  let t : ℕ → ℕ := fun n ↦ (I n δ).max' (hInt n δ).nonempty
  have ht_ge_ρc (n : ℕ) (hn : N_base ≤ n) : (ρ + 6 * c_L) * (s n : ℝ) ≤ (t n : ℝ) :=
    (mul_le_mul_of_nonneg_right hρc_le (Nat.cast_nonneg _)).trans
      (max'_ge_mul_c2 (hInt n) (hLt n) (hn₂ n (hn_sub n hn).2.2.2.1) δ)
  have ht_ge_ρ (n : ℕ) (hn : N_base ≤ n) : ρ * (s n : ℝ) ≤ (t n : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith : ρ ≤ ρ + 6 * c_L) (Nat.cast_nonneg _)).trans
      (ht_ge_ρc n hn)
  let C_t : ℝ := 2 * (δ : ℝ) * c₃
  have ht_hi (n : ℕ) (hn : N_base ≤ n) : (t n : ℝ) ≤ C_t * (s n : ℝ) := by
    have hneS := biUnion_Icc_one_nonempty (fun j ↦ (hInt n j).nonempty) hδ1
    have hmax_le := max'_biUnion_Icc_le_of_finsetDensity_le_half (h0 n) (hInt n) (hLt n) hδ1 hneS
      ((hn₀ δ hδ_ge n (hn_sub n hn).2.1 hneS).trans (min_le_left _ _))
      (fun j _ ↦ hn₃ n (hn_sub n hn).2.2.2.2 j _ _)
    rw [max'_biUnion_Icc_one_eq_max' (fun j ↦ (hInt n j).nonempty) (hLt n) hδ1 hneS] at hmax_le
    exact hmax_le.trans_eq (by dsimp only [C_t]; ring)
  let a₁ : ℕ → K := fun n ↦ bK ^ s n
  let a₂ : ℕ → K := fun n ↦ bK ^ r n
  let a₃ : ℕ → K := fun n ↦ a3Elem u bK (r n) (s n)
  let aJ : ℕ → ℕ → K := fun n j ↦ ajElem u bK (r n) (s n) (I n j)
  let A₀ : Set ℕ := {n : ℕ | N_base ≤ n ∧ aJ n j₀ ≠ 0 ∧ aJ n j₁ ≠ 0}
  have hA₀_inf : A₀.Infinite := by
    rw [Filter.frequently_atTop] at hfreq; refine Set.infinite_of_forall_exists_gt fun k ↦ ?_
    obtain ⟨n, hn_ge, hnz0, hnz1⟩ := hfreq (max (k + 1) N_base)
    refine ⟨n, ⟨(le_max_right _ _).trans hn_ge, ?_, ?_⟩,
      lt_of_lt_of_le (Nat.lt_succ_self k) ((le_max_left _ _).trans hn_ge)⟩
    · exact fun h0_eq ↦ hnz0 (by rw [← ajElem_coe_eq u bK hbK_coe]; simp [aJ, h0_eq])
    · exact fun h1_eq ↦ hnz1 (by rw [← ajElem_coe_eq u bK hbK_coe]; simp [aJ, h1_eq])
  let J_nz : ℕ → Finset ℕ := fun n ↦ (Finset.Icc 1 δ).filter fun j ↦ aJ n j ≠ 0
  obtain ⟨J, hJ_pow, hA₁_inf⟩ := exists_infinite_mem_of_finset_cover hA₀_inf
    (Finset.Icc 1 δ).powerset (fun J n ↦ J_nz n = J)
    (fun n _ ↦ ⟨J_nz n, Finset.mem_powerset.mpr (Finset.filter_subset _ _), rfl⟩)
  have hJ_sub : J ⊆ Finset.Icc 1 δ := Finset.mem_powerset.mp hJ_pow
  let A₁ : Set ℕ := {n ∈ A₀ | J_nz n = J}
  obtain ⟨n_wit, hn_wit⟩ := hA₁_inf.nonempty
  have hj₀J : j₀ ∈ J := hn_wit.2 ▸ Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hj₀_1, hj₀_le_δ⟩, hn_wit.1.2.1⟩
  have haJ_nz_A₁ (n : ℕ) (hn : n ∈ A₁) (j : ℕ) (hj : j ∈ J) : aJ n j ≠ 0 := by
    have hj' : j ∈ J_nz n := hn.2.symm ▸ hj; exact (Finset.mem_filter.mp hj').2
  have haJ_zero_compl (n : ℕ) (hn : n ∈ A₁) (j : ℕ) (hjI : j ∈ Finset.Icc 1 δ) (hjJ : j ∉ J) :
      aJ n j = 0 := by by_contra hne; exact hjJ (hn.2 ▸ Finset.mem_filter.mpr ⟨hjI, hne⟩)
  have hj₀_low_A₁ (n : ℕ) (hn : n ∈ A₁) : ‖β‖ ^ (-(t n : ℝ) / 6) ≤ ‖((aJ n j₀ : K) : ℂ)‖ := by
    have hnb : N_base ≤ n := hn.1.1
    have hs1 : 1 ≤ s n := (hn_sub n hnb).1.trans (hs.id_le n)
    have hneS0 := biUnion_Icc_one_nonempty (fun j ↦ (hInt n j).nonempty) hδj0_1
    have hmax_δj0 := max'_biUnion_Icc_le_of_finsetDensity_le_half (h0 n) (hInt n) (hLt n) hδj0_1
      hneS0 ((hn₀ δ_j0 (le_max_left _ _) n (hn_sub n hnb).2.1 hneS0).trans (min_le_left _ _))
      (fun j _ ↦ hn₃ n (hn_sub n hnb).2.2.2.2 j _ _)
    rw [max'_biUnion_Icc_one_eq_max' (fun j ↦ (hInt n j).nonempty) (hLt n) hδj0_1 hneS0] at hmax_δj0
    have hmax_Cdeg : (I n j₀).max' (hInt n j₀).nonempty ≤ C_deg * s n := by
      have hC_le : 2 * (δ_j0 : ℝ) * c₃ ≤ (C_deg : ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast (by omega : Nat.ceil (2 * (δ_j0 : ℝ) * c₃) ≤ C_deg))
      refine (Nat.cast_le (α := ℝ)).mp ?_
      have h1 := (Nat.cast_le.mpr (max'_mono_of_le (hInt n) (hLt n) (le_max_right δ₀ j₀))).trans
        hmax_δj0
      have h2 := mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg (s n))
      push_cast; linarith
    have h6cL : 6 * c_L * (s n : ℝ) ≤ (t n : ℝ) := by
      have hρ_nonneg : 0 ≤ ρ := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left 1 _)
      linarith [ht_ge_ρc n hnb, mul_nonneg hρ_nonneg (Nat.cast_nonneg (s n))]
    exact (Real.rpow_le_rpow_of_exponent_le hβ_norm.le (by linarith)).trans
      (hcL_bound (r n) (s n) hs1 (I n j₀) (hInt n j₀).nonempty hmax_Cdeg hn.1.2.1)
  have hpow_rel_zero {B : Set ℕ} (hB : B.Infinite) (hBN : ∀ n ∈ B, N_base ≤ n) (c_1 c_2 : K)
      (hB_rel : ∀ n ∈ B, c_1 * bK ^ s n + c_2 * bK ^ r n + 0 * a3Elem u bK (r n) (s n) +
        ∑ j : {j : ℕ // j ∈ J}, (0 : K) * ajElem u bK (r n) (s n) (I n j.1) = 0) :
      c_1 = 0 ∧ c_2 = 0 := by
    have ⟨hlim, _⟩ := asymptotic_rel_cases hβ_norm bK hbK_coe hrs h0 hInt hLt hs hc₁ hc₂
      (fun n hn ↦ hn₁ n (hn_sub n hn).2.2.1) (fun n hn ↦ hn₂ n (hn_sub n hn).2.2.2.1)
      (fun j hj ↦ (Finset.mem_Icc.mp (hJ_sub hj)).1) hB hBN c_1 c_2 0 (fun _ ↦ 0) hB_rel
    have hc1 : c_1 = 0 := Subtype.ext (by simpa using hlim)
    obtain ⟨n_ex, hn_ex⟩ := hB.nonempty; have h := hB_rel n_ex hn_ex
    simp only [hc1, zero_mul, zero_add, add_zero, Finset.sum_const_zero] at h
    exact ⟨hc1, (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hbK_ne)⟩
  let L₁ : Module.Dual K ((Fin 3 ⊕ {j : ℕ // j ∈ J}) → K) :=
    αK • LinearMap.proj (R := K) (Sum.inl 0) - αK • LinearMap.proj (R := K) (Sum.inl 1) -
      LinearMap.proj (R := K) (Sum.inl 2) -
      ∑ j : {j : ℕ // j ∈ J}, LinearMap.proj (R := K) (Sum.inr j)
  have hL₁_single : L₁ (Pi.single (Sum.inr ⟨j₀, hj₀J⟩) 1) ≠ 0 := by
    rw [show L₁ (Pi.single (Sum.inr ⟨j₀, hj₀J⟩) 1) = -1 by simp [L₁, Pi.single_apply]]
    exact neg_ne_zero.mpr one_ne_zero
  have hL₁_approx (n : ℕ) (hn : n ∈ A₁) :
      ‖((L₁ (Sum.elim (prefixCoord u bK (r n) (s n) 3) fun j ↦ aJ n j.1) : K) : ℂ)‖ ≤
        (b : ℝ) / (‖β‖ - 1) * ‖β‖ ^ (-(t n : ℤ)) := by
    have heq : ((L₁ (Sum.elim (prefixCoord u bK (r n) (s n) 3) fun j ↦ aJ n j.1) : K) : ℂ) =
        α * β ^ s n - α * β ^ r n - ((a₃ n : K) : ℂ) -
          ∑ j ∈ Finset.Icc 1 δ, ((aJ n j : K) : ℂ) := by
      change algebraMap K ℂ (L₁ _) = _
      simp only [L₁, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        LinearMap.sum_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      have hp0 : prefixCoord u bK (r n) (s n) 3 0 = a₁ n := rfl
      have hp1 : prefixCoord u bK (r n) (s n) 3 1 = a₂ n := rfl
      have hp2 : prefixCoord u bK (r n) (s n) 3 2 = a₃ n := rfl
      rw [hp0, hp1, hp2, map_sub, map_sub, map_sub, map_mul, map_mul, map_sum,
        show algebraMap K ℂ (a₁ n) = β ^ s n by simp [a₁, hbK_coe],
        show algebraMap K ℂ (a₂ n) = β ^ r n by simp [a₂, hbK_coe],
        show algebraMap K ℂ αK = α from rfl]; congr 1
      rw [Finset.univ_eq_attach, Finset.sum_attach J (fun j ↦ algebraMap K ℂ (aJ n j))]
      exact Finset.sum_subset hJ_sub fun j hjI hjJ ↦ by rw [haJ_zero_compl n hn j hjI hjJ]; rfl
    rw [heq]; simpa [α, a₃, aJ, t] using wordValue_echo_approx hβ_norm bK hbK_coe (h0 n) (hInt n)
      (hLt n) (hcov n) δ
  have hden_ε (n : ℕ) (hn : N_base ≤ n) (hneS : ((Finset.Icc 1 δ).biUnion (I n)).Nonempty) :
      finsetDensity ((Finset.Icc 1 δ).biUnion (I n)) hneS ≤ ε :=
    (hn₀ δ hδ_ge n (hn_sub n hn).2.1 hneS).trans (min_le_right _ _)
  obtain ⟨φ₁, A', hφ₁_ne, hA'_sub, hA'_inf, hφ₁_rel⟩ :=
    exists_subspace_rel_of_j0_lower hb_pos u hβ_norm bK hbK_coe v₀ hv₀_apply Sfin hSb hκ2 hκb
      hκ_inf hκ_fin hrs h0 hInt hLt hs hδ1 hc₂ (fun n hn ↦ hn₂ n (hn_sub n hn).2.2.2.1)
      (fun _ ↦ rfl) hden_ε ht_ge_ρ hJ_sub hj₀J (Or.inr rfl) hA₁_inf (fun _ hn ↦ hn.1.1)
      (fun _ hn ↦ hn.1.2.1) hj₀_low_A₁ L₁ hL₁_single hL₁_approx
  let α₁ : K := φ₁ (Sum.inl 0); let α₂ : K := φ₁ (Sum.inl 1); let α₃ : K := φ₁ (Sum.inl 2)
  let αJ : {j : ℕ // j ∈ J} → K := fun j ↦ φ₁ (Sum.inr j)
  have hrel₁ (n : ℕ) (hn : n ∈ A') : α₁ * bK ^ s n + α₂ * bK ^ r n +
      α₃ * a3Elem u bK (r n) (s n) +
      ∑ j : {j : ℕ // j ∈ J}, αJ j * ajElem u bK (r n) (s n) (I n j.1) = 0 := by
    have h := hφ₁_rel n hn; rw [Fintype.sum_sum_type, Fin.sum_univ_three] at h; exact h
  have hαJ_zero : ∀ j : {j : ℕ // j ∈ J}, αJ j = 0 :=
    laurent_peel_blocks u hβ_norm bK hbK_coe hrs h0 hInt hLt hs hc₂
      (fun n hn ↦ hn₂ n (hn_sub n hn).2.2.2.1) ht_hi hJ_sub hA'_inf (fun _ hn ↦ (hA'_sub hn).1.1)
      (fun n hn ↦ haJ_nz_A₁ n (hA'_sub hn)) α₁ α₂ α₃ αJ hrel₁
  have hα₃_ne : α₃ ≠ 0 := fun hα₃_0 ↦ by
    obtain ⟨hα₁_0, hα₂_0⟩ := hpow_rel_zero hA'_inf (fun _ hn ↦ (hA'_sub hn).1.1) α₁ α₂
      fun n hn ↦ by simpa [hα₃_0, hαJ_zero] using hrel₁ n hn
    apply hφ₁_ne; funext i; rcases i with i | j
    · fin_cases i <;> [exact hα₁_0; exact hα₂_0; exact hα₃_0]
    · exact hαJ_zero j
  have ha₃_eq (n : ℕ) (hn : n ∈ A') : a₃ n = -(α₃⁻¹ * α₁) * a₁ n - (α₃⁻¹ * α₂) * a₂ n := by
    have h0_rel : α₁ * a₁ n + α₂ * a₂ n + α₃ * a₃ n = 0 := by
      simpa [a₁, a₂, a₃, hαJ_zero] using hrel₁ n hn
    apply mul_left_cancel₀ hα₃_ne
    calc α₃ * a₃ n = -(α₁ * a₁ n + α₂ * a₂ n) := eq_neg_of_add_eq_zero_right h0_rel
      _ = α₃ * (-(α₃⁻¹ * α₁) * a₁ n - (α₃⁻¹ * α₂) * a₂ n) := by
          linear_combination (α₁ * a₁ n + α₂ * a₂ n) * mul_inv_cancel₀ hα₃_ne
  let L₂ : Module.Dual K ((Fin 2 ⊕ {j : ℕ // j ∈ J}) → K) :=
    (αK + α₃⁻¹ * α₁) • LinearMap.proj (R := K) (Sum.inl 0) +
      (-αK + α₃⁻¹ * α₂) • LinearMap.proj (R := K) (Sum.inl 1) -
      ∑ j : {j : ℕ // j ∈ J}, LinearMap.proj (R := K) (Sum.inr j)
  have hL₂_single : L₂ (Pi.single (Sum.inr ⟨j₀, hj₀J⟩) 1) ≠ 0 := by
    rw [show L₂ (Pi.single (Sum.inr ⟨j₀, hj₀J⟩) 1) = -1 by simp [L₂, Pi.single_apply]]
    exact neg_ne_zero.mpr one_ne_zero
  have hL₂_approx (n : ℕ) (hn : n ∈ A') :
      ‖((L₂ (Sum.elim (prefixCoord u bK (r n) (s n) 2) fun j ↦ aJ n j.1) : K) : ℂ)‖ ≤
        (b : ℝ) / (‖β‖ - 1) * ‖β‖ ^ (-(t n : ℤ)) := by
    have hL_eq : L₂ (Sum.elim (prefixCoord u bK (r n) (s n) 2) fun j ↦ aJ n j.1) =
        L₁ (Sum.elim (prefixCoord u bK (r n) (s n) 3) fun j ↦ aJ n j.1) := by
      simp only [L₁, L₂, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, LinearMap.sum_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      have h20 : prefixCoord u bK (r n) (s n) 2 0 = a₁ n := rfl
      have h21 : prefixCoord u bK (r n) (s n) 2 1 = a₂ n := rfl
      have h30 : prefixCoord u bK (r n) (s n) 3 0 = a₁ n := rfl
      have h31 : prefixCoord u bK (r n) (s n) 3 1 = a₂ n := rfl
      have h32 : prefixCoord u bK (r n) (s n) 3 2 = a₃ n := rfl
      rw [h20, h21, h30, h31, h32, ha₃_eq n hn]; ring
    exact hL_eq ▸ hL₁_approx n (hA'_sub hn)
  obtain ⟨φ₂, A'', hφ₂_ne, hA''_sub, hA''_inf, hφ₂_rel⟩ :=
    exists_subspace_rel_of_j0_lower hb_pos u hβ_norm bK hbK_coe v₀ hv₀_apply Sfin hSb hκ2 hκb
      hκ_inf hκ_fin hrs h0 hInt hLt hs hδ1 hc₂ (fun n hn ↦ hn₂ n (hn_sub n hn).2.2.2.1)
      (fun _ ↦ rfl) hden_ε ht_ge_ρ hJ_sub hj₀J (Or.inl rfl) hA'_inf
      (fun _ hn ↦ (hA'_sub hn).1.1) (fun _ hn ↦ (hA'_sub hn).1.2.1)
      (fun n hn ↦ hj₀_low_A₁ n (hA'_sub hn)) L₂ hL₂_single hL₂_approx
  let β₁ : K := φ₂ (Sum.inl 0); let β₂ : K := φ₂ (Sum.inl 1)
  let βJ : {j : ℕ // j ∈ J} → K := fun j ↦ φ₂ (Sum.inr j)
  have hrel₂ (n : ℕ) (hn : n ∈ A'') : β₁ * bK ^ s n + β₂ * bK ^ r n +
      0 * a3Elem u bK (r n) (s n) +
      ∑ j : {j : ℕ // j ∈ J}, βJ j * ajElem u bK (r n) (s n) (I n j.1) = 0 := by
    have h := hφ₂_rel n hn; rw [Fintype.sum_sum_type, Fin.sum_univ_two] at h
    change β₁ * bK ^ s n + β₂ * bK ^ r n +
      ∑ j : {j : ℕ // j ∈ J}, βJ j * ajElem u bK (r n) (s n) (I n j.1) = 0 at h
    simpa only [zero_mul, add_zero] using h
  have hβJ_zero : ∀ j : {j : ℕ // j ∈ J}, βJ j = 0 :=
    laurent_peel_blocks u hβ_norm bK hbK_coe hrs h0 hInt hLt hs hc₂
      (fun n hn ↦ hn₂ n (hn_sub n hn).2.2.2.1) ht_hi hJ_sub hA''_inf
      (fun _ hn ↦ (hA'_sub (hA''_sub hn)).1.1)
      (fun n hn ↦ haJ_nz_A₁ n (hA'_sub (hA''_sub hn))) β₁ β₂ 0 βJ hrel₂
  obtain ⟨hβ₁_0, hβ₂_0⟩ := hpow_rel_zero hA''_inf (fun _ hn ↦ (hA'_sub (hA''_sub hn)).1.1) β₁ β₂
    fun n hn ↦ by simpa [hβJ_zero] using hrel₂ n hn
  apply hφ₂_ne; funext i; rcases i with i | j
  · fin_cases i <;> [exact hβ₁_0; exact hβ₂_0]
  · exact hβJ_zero j

/-- **Transcendence for uniformly strongly echoing words.**
For any uniformly strongly echoing infinite word `u : ℕ → Fin b` and any `ℚ`-algebraic complex
number `β` with `1 < ‖β‖`, `wordValue u β` is transcendental over `ℚ`. -/
theorem transcendental_of_isStronglyEchoingUniform {b : ℕ} {u : ℕ → Fin b}
    (hu : IsStronglyEchoingUniform u) {β : ℂ} (hβ_alg : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖) :
    Transcendental ℚ (wordValue u β) :=
  transcendental_of_isStronglyEchoing hu.isStronglyEchoing hβ_alg hβ_norm

/-- **Transcendence of the Fibonacci word series at algebraic bases.**
For every `ℚ`-algebraic complex number `β` with `1 < ‖β‖`, the base-`β` value
`wordValue fibonacciFinWord β` of the infinite Fibonacci word is transcendental over `ℚ`. -/
theorem transcendental_wordValue_fibonacciFinWord {β : ℂ}
    (hβ_alg : IsAlgebraic ℚ β) (hβ_norm : 1 < ‖β‖) :
    Transcendental ℚ (wordValue fibonacciFinWord β) :=
  transcendental_of_isStronglyEchoing isStronglyEchoing_fibonacciFinWord hβ_alg hβ_norm

end Papers.arxiv_2405_05279
