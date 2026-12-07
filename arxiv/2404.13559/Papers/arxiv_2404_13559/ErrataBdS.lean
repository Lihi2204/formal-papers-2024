module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lior Bary-Soroker, Noam Goldgraber, "Full
   Galois groups of polynomials with slowly growing coefficients", arXiv:2404.13559,
   https://arxiv.org/abs/2404.13559, DOI: https://doi.org/10.1112/blms.70008. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.StickelbergerSwan
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2404_13559.SquarefreeIndicator

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Counterexample to Section 3.3 Inequality in `arXiv:2404.13559`

This module formalizes a compiling counterexample (proved under standard Lean axioms) to
inequality  in Section 3.3 of `arXiv:2404.13559` (*Full Galois groups of
polynomials with slowly growing coefficients*, by Lior Bary-Soroker and Noam Goldgraber), showing
that even when all three hypotheses `(2.1.1)`–`(2.1.3)` of Proposition 2.1 hold at fixed
parameters `α = 2`, `γ = 1`, `c = 1 / 8` together with coefficient independence, `𝔖` need not be
bounded by `∑_{∅ ≠ Q ⊆ P} 2^{-#Q} |𝔼_P(μ_Q)|`.

## Main declarations

* `Papers.arxiv_2404_13559.counterexample_prop_general_result_bd_S`: constructs at fixed
  `α = 2`, `γ = 1`, `c = 1 / 8`, for every `C : ℝ`, a two-prime set `P = {p₁, p₂}` with
  `min P ≥ max C 5`, a genuine infinite product probability space `(ℕ → ℤ, μ)`, an independent
  sequence `ζ : ℕ → Ω → ℤ` at degree `n = 2` (`ζ_1` uniform on `(0, p₁ p₂] ∩ ℤ`, `ζ_0` a mixture
  `(1 - (p₁ p₂)⁻¹) · Unif + (p₁ p₂)⁻¹ · σ` supported on `(0, p₁ p₂] ∩ ℤ`), and `ω(p) = 1`
  satisfying `(2.1.1)`–`(2.1.3)` such that `𝔼_P(μ_Q) = 0` for every `∅ ≠ Q ⊆ P`, while
  `𝔖 = ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1) / (2 * (p₁ : ℝ) ^ 3 * (p₂ : ℝ) ^ 3) > 0`.

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Section 3.3 (Eq. (18), lines 443–446):
  `counterexample_prop_general_result_bd_S`.

## Formalization Notes

Documents and formally witnesses the Section 3.3 step discrepancy at Eq. (18) at
fixed parameters `α = 2`, `γ = 1`, `c = 1 / 8` respecting Proposition 2.1's quantifier order:
a direct proof of Proposition 2.1 cannot pass through Eq. (18).
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal Polynomial

namespace Papers.arxiv_2404_13559

section CounterexampleBdS

private lemma isProbabilityMeasure_infinitePi_int
    (ν : ℕ → Measure ℤ) [∀ k, IsProbabilityMeasure (ν k)] :
    IsProbabilityMeasure (Measure.infinitePi ν) := inferInstance

private lemma isProbabilityMeasure_uniformOfFinset_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top _)

private lemma quad_eq_of_mem_monicPolysOfNatDegree_two {F : Type*} [Field F] [Finite F]
    {f : F[X]} (hf : f ∈ monicPolysOfNatDegree F 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  obtain ⟨hmon, hdeg⟩ := (mem_monicPolysOfNatDegree 2).mp hf
  ext m
  rcases m with _ | _ | _ | m
  · simp
  · simp
  · have hlc : f.coeff 2 = 1 := by
      rw [← hdeg]
      exact hmon.leadingCoeff
    simp [hlc]
  · simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < m + 3)]

private lemma quad_discr_formula {F : Type*} [Field F] (b c : F) :
    (X ^ 2 + C b * X + C c : F[X]).discr = b ^ 2 - 4 * c := by
  have hlt : (C b * X + C c : F[X]).degree < (X ^ 2 : F[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_C_mul_X_le b).trans_lt (by decide)
    · exact degree_C_le.trans_lt (by decide)
  have hdeg2 : (X ^ 2 + C b * X + C c : F[X]).natDegree = 2 := by
    rw [add_assoc, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  have hmon : (X ^ 2 + C b * X + C c : F[X]).Monic := by
    rw [add_assoc]; exact (monic_X_pow 2).add_of_left hlt
  have hdeg' : (X ^ 2 + C b * X + C c : F[X]).degree = 2 := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg2]; rfl
  rw [discr_of_degree_eq_two hdeg']
  have hc0 : (X ^ 2 + C b * X + C c : F[X]).coeff 0 = c := by simp
  have hc1 : (X ^ 2 + C b * X + C c : F[X]).coeff 1 = b := by simp
  have hc2 : (X ^ 2 + C b * X + C c : F[X]).coeff 2 = 1 := by simp
  rw [hc0, hc1, hc2]
  ring

private lemma quad_moebius_eq_quadraticChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (b c : ZMod p) :
    (UniqueFactorizationMonoid.moebius (X ^ 2 + C b * X + C c : (ZMod p)[X]) : ℝ) =
      (quadraticChar (ZMod p) (b ^ 2 - 4 * c) : ℝ) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hlt : (C b * X + C c : (ZMod p)[X]).degree < (X ^ 2 : (ZMod p)[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_C_mul_X_le b).trans_lt (by decide)
    · exact degree_C_le.trans_lt (by decide)
  have hmon : (X ^ 2 + C b * X + C c : (ZMod p)[X]).Monic := by
    rw [add_assoc]; exact (monic_X_pow 2).add_of_left hlt
  have hdeg : (X ^ 2 + C b * X + C c : (ZMod p)[X]).natDegree = 2 := by
    rw [add_assoc, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  have hss := hmon.quadraticChar_discr hchar
  rw [hdeg, quad_discr_formula b c] at hss
  have h1 : UniqueFactorizationMonoid.moebius (X ^ 2 + C b * X + C c : (ZMod p)[X]) =
      quadraticChar (ZMod p) (b ^ 2 - 4 * c) := by
    simpa using hss.symm
  exact_mod_cast h1

private lemma one_add_quadraticChar_eq_card_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a : F) :
    (1 : ℝ) + (quadraticChar F a : ℝ) =
      ((Finset.univ.filter fun y : F ↦ y ^ 2 = a).card : ℝ) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hfilt : Finset.univ.filter (fun y : F ↦ y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [quadraticChar_zero, hfilt, Finset.card_singleton]; norm_num
  · by_cases hsq : IsSquare a
    · obtain ⟨y₀, rfl⟩ := hsq
      have hy₀ : y₀ ≠ 0 := by rintro rfl; exact ha0 (mul_zero 0)
      have h2ne : (2 : F) ≠ 0 := Ring.two_ne_zero hF
      have hne : y₀ ≠ -y₀ := fun h ↦ hy₀ (by
        have h2 : (2 : F) * y₀ = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left h2ne)
      have hfilt : Finset.univ.filter (fun y : F ↦ y ^ 2 = y₀ * y₀) = {y₀, -y₀} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hne, ← sq, quadraticChar_sq_one' hy₀]; norm_num
    · have hfilt : Finset.univ.filter (fun y : F ↦ y ^ 2 = a) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy; exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hfilt, Finset.card_empty, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; norm_num

private lemma sum_b_quad_char {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (c : ZMod p) :
    ∑ b : ZMod p, (quadraticChar (ZMod p) (b ^ 2 - 4 * c) : ℝ) =
      if c = 0 then (p : ℝ) - 1 else -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte, mul_zero, sub_zero]
    have hterm : ∀ b : ZMod p, (quadraticChar (ZMod p) (b ^ 2) : ℝ) = if b = 0 then 0 else 1 := by
      intro b
      by_cases hb : b = 0
      · subst hb; simp
      · simp [hb, quadraticChar_sq_one' hb]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, mul_one, zero_add]
    have hfilt : (Finset.univ.filter fun b : ZMod p ↦ ¬b = 0) = Finset.univ.erase 0 := by
      ext b; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
      Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  · rw [ite_eq_right hc]
    have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
    have h4ne : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
    have hsum1 :
        ∑ b : ZMod p, ((1 : ℝ) + (quadraticChar (ZMod p) (b ^ 2 - 4 * c) : ℝ)) =
          ((Finset.univ.filter fun by_ : ZMod p × ZMod p ↦
            by_.1 ^ 2 - by_.2 ^ 2 = 4 * c).card : ℝ) := by
      simp_rw [one_add_quadraticChar_eq_card_sq hchar]
      norm_cast
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun ⟨b, y⟩ _ ↦ (b, y)) ?_ ?_ ?_
      · rintro ⟨b, y⟩ h
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h ⊢
        linear_combination -h
      · rintro ⟨b₁, y₁⟩ _ ⟨b₂, y₂⟩ _ h
        cases h; rfl
      · rintro ⟨b, y⟩ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        refine ⟨⟨b, y⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        linear_combination -h
    have hcard :
        (Finset.univ.filter fun by_ : ZMod p × ZMod p ↦ by_.1 ^ 2 - by_.2 ^ 2 = 4 * c).card =
          p - 1 := by
      have hbij :
          (Finset.univ.filter fun by_ : ZMod p × ZMod p ↦ by_.1 ^ 2 - by_.2 ^ 2 = 4 * c).card =
            (Finset.univ.erase (0 : ZMod p)).card := by
        refine Finset.card_bij
          (fun by_ _ ↦ by_.1 - by_.2)
          (fun by_ h ↦ ?_)
          (fun by₁ h₁ by₂ h₂ hEq ↦ ?_)
          (fun u hu ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h0
          have hmul : (by_.1 - by_.2) * (by_.1 + by_.2) = 4 * c := by linear_combination h
          rw [h0, zero_mul] at hmul
          exact mul_ne_zero h4ne hc hmul.symm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have hm₁ : (by₁.1 - by₁.2) * (by₁.1 + by₁.2) = 4 * c := by linear_combination h₁
          have hm₂ : (by₂.1 - by₂.2) * (by₂.1 + by₂.2) = 4 * c := by linear_combination h₂
          have hu0 : by₁.1 - by₁.2 ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hm₁; exact mul_ne_zero h4ne hc hm₁.symm
          have hsum_eq : by₁.1 + by₁.2 = by₂.1 + by₂.2 := by
            apply mul_left_cancel₀ hu0
            rw [hm₁, ← hm₂, hEq]
          ext
          · apply mul_left_cancel₀ h2ne; linear_combination hEq + hsum_eq
          · apply mul_left_cancel₀ h2ne; linear_combination hsum_eq - hEq
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
          let v : ZMod p := (4 * c) * u⁻¹
          let b : ZMod p := (u + v) * (2 : ZMod p)⁻¹
          let y : ZMod p := (v - u) * (2 : ZMod p)⁻¹
          refine ⟨(b, y), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, b, y, v]
            field_simp [h2ne, hu]
            ring
          · dsimp only [b, y]; field_simp [h2ne]; ring
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one] at hsum1
    rw [hcard, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one] at hsum1
    linarith

private lemma sum_b_quad_ind {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (c : ZMod p) :
    ∑ b : ZMod p,
        (if quadraticChar (ZMod p) (b ^ 2 - 4 * c) = 0 then (1 : ℝ) else 0) =
      if c = 0 then 1 else if IsSquare c then 2 else 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
  have h0_iff : ∀ b : ZMod p, quadraticChar (ZMod p) (b ^ 2 - 4 * c) = 0 ↔ b ^ 2 - 4 * c = 0 :=
    fun _ ↦ quadraticChar_eq_zero_iff
  simp_rw [h0_iff]
  by_cases hc : c = 0
  · subst hc
    rw [ite_eq_left rfl]
    have heq : ∀ b : ZMod p, (b ^ 2 - 4 * 0 = 0) ↔ b = 0 := fun b ↦ by
      rw [mul_zero, sub_zero, sq_eq_zero_iff]
    simp_rw [heq]
    simp
  · rw [ite_eq_right hc]
    by_cases hsq : IsSquare c
    · rw [ite_eq_left hsq]
      obtain ⟨r, rfl⟩ := hsq
      have hr : r ≠ 0 := by rintro rfl; exact hc (mul_zero 0)
      have h2r : (2 * r) ≠ -(2 * r) := fun h ↦ by
        have h4 : (4 : ZMod p) * r = 0 := by linear_combination h
        have h4ne : (4 : ZMod p) ≠ 0 := by
          rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
        exact hr ((mul_eq_zero.mp h4).resolve_left h4ne)
      have heq : ∀ b : ZMod p, (b ^ 2 - 4 * (r * r) = 0) ↔ b = 2 * r ∨ b = -(2 * r) := by
        intro b
        have h1 : b ^ 2 - 4 * (r * r) = 0 ↔ b ^ 2 = (2 * r) ^ 2 := by
          constructor <;> intro h <;> linear_combination h
        rw [h1, sq_eq_sq_iff_eq_or_eq_neg]
      have hfilt : (Finset.univ.filter fun b : ZMod p ↦ b ^ 2 - 4 * (r * r) = 0) =
          {2 * r, -(2 * r)} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq, Finset.mem_insert,
          Finset.mem_singleton]
      rw [← Finset.sum_filter, hfilt, Finset.sum_pair h2r]; norm_num
    · rw [ite_eq_right hsq]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [ite_eq_right]
      intro h0
      apply hsq
      refine ⟨b * (2 : ZMod p)⁻¹, ?_⟩
      field_simp [h2ne]
      linear_combination -h0

private lemma sum_zmod_quad_moebius {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (c : ZMod p) :
    ∑ b : ZMod p,
        (UniqueFactorizationMonoid.moebius (X ^ 2 + C b * X + C c : (ZMod p)[X]) : ℝ) =
      if c = 0 then (p : ℝ) - 1 else -1 := by
  simp_rw [quad_moebius_eq_quadraticChar hp]
  exact sum_b_quad_char hp c

private lemma sum_zmod_quad_nonSqFreeInd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (c : ZMod p) :
    ∑ b : ZMod p,
        (if UniqueFactorizationMonoid.moebius
            (X ^ 2 + C b * X + C c : (ZMod p)[X]) = 0 then (1 : ℝ) else 0) =
      if c = 0 then 1 else if IsSquare c then 2 else 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hlt : ∀ b : ZMod p, (C b * X + C c : (ZMod p)[X]).degree < (X ^ 2 : (ZMod p)[X]).degree :=
    fun b ↦ by
      rw [degree_X_pow]
      exact (degree_add_le _ _).trans_lt
        (max_lt ((degree_C_mul_X_le b).trans_lt (by decide)) (degree_C_le.trans_lt (by decide)))
  have hss : ∀ b : ZMod p,
      UniqueFactorizationMonoid.moebius (X ^ 2 + C b * X + C c : (ZMod p)[X]) = 0 ↔
        quadraticChar (ZMod p) (b ^ 2 - 4 * c) = 0 := by
    intro b
    have hmon : (X ^ 2 + C b * X + C c : (ZMod p)[X]).Monic := by
      rw [add_assoc]; exact (monic_X_pow 2).add_of_left (hlt b)
    have hdeg : (X ^ 2 + C b * X + C c : (ZMod p)[X]).natDegree = 2 := by
      rw [add_assoc, natDegree_add_eq_left_of_degree_lt (hlt b), natDegree_X_pow]
    have h := hmon.quadraticChar_discr hchar
    rw [hdeg, quad_discr_formula b c] at h
    have h1 : UniqueFactorizationMonoid.moebius (X ^ 2 + C b * X + C c : (ZMod p)[X]) =
        quadraticChar (ZMod p) (b ^ 2 - 4 * c) := by
      simpa using h.symm
    rw [h1]
  simp_rw [hss]
  exact sum_b_quad_ind hp c

private lemma card_Ioc_filter_mod {p₁ p₂ : ℕ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hcop : Nat.Coprime p₁ p₂) (a₁ : ZMod p₁) (a₂ : ZMod p₂) :
    ((Finset.Ioc (0 : ℤ) ((p₁ * p₂ : ℕ) : ℤ)).filter
      fun k : ℤ ↦ (k : ZMod p₁) = a₁ ∧ (k : ZMod p₂) = a₂).card = 1 := by
  classical
  have _ : NeZero p₁ := ⟨hp₁⟩
  have _ : NeZero p₂ := ⟨hp₂⟩
  let M : ℕ := p₁ * p₂
  let φ : {k : ℤ // k ∈ Finset.Ioc (0 : ℤ) (M : ℤ)} → ZMod p₁ × ZMod p₂ :=
    fun k ↦ ((k.1 : ZMod p₁), (k.1 : ZMod p₂))
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ hEq
    apply Subtype.ext
    have h1 : (k₁.1 : ZMod p₁) = (k₂.1 : ZMod p₁) := congrArg Prod.fst hEq
    have h2 : (k₁.1 : ZMod p₂) = (k₂.1 : ZMod p₂) := congrArg Prod.snd hEq
    have hdvd1 : (p₁ : ℤ) ∣ k₁.1 - k₂.1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (k₁.1 - k₂.1) p₁).mp
        (by push_cast; exact sub_eq_zero.mpr h1)
    have hdvd2 : (p₂ : ℤ) ∣ k₁.1 - k₂.1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (k₁.1 - k₂.1) p₂).mp
        (by push_cast; exact sub_eq_zero.mpr h2)
    have hcopZ : IsCoprime (p₁ : ℤ) (p₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hdvdM : (M : ℤ) ∣ k₁.1 - k₂.1 := by
      simpa [M, Nat.cast_mul] using hcopZ.mul_dvd hdvd1 hdvd2
    have hk₁ := Finset.mem_Ioc.mp k₁.2
    have hk₂ := Finset.mem_Ioc.mp k₂.2
    obtain ⟨m, hm⟩ := hdvdM
    have hMpos : (0 : ℤ) < (M : ℤ) := by
      exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hp₁) (Nat.pos_of_ne_zero hp₂)
    have hm0 : m = 0 := by
      by_contra hmne
      rcases lt_or_gt_of_ne hmne with hneg | hpos
      · have : (M : ℤ) * m ≤ -(M : ℤ) := by nlinarith
        omega
      · have : (M : ℤ) ≤ (M : ℤ) * m := by nlinarith
        omega
    rw [hm0, mul_zero] at hm
    omega
  have hdom : Fintype.card {k : ℤ // k ∈ Finset.Ioc (0 : ℤ) (M : ℤ)} = M := by
    rw [Fintype.card_coe, Int.card_Ioc]
    omega
  have hcod : Fintype.card (ZMod p₁ × ZMod p₂) = M := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hdom.trans hcod.symm⟩
  obtain ⟨k₀, hk₀⟩ := hφ_bij.2 (a₁, a₂)
  have hfilt : (Finset.Ioc (0 : ℤ) (M : ℤ)).filter
      (fun k : ℤ ↦ (k : ZMod p₁) = a₁ ∧ (k : ZMod p₂) = a₂) = {k₀.1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hkIoc, h1, h2⟩
      have hEq : φ ⟨k, hkIoc⟩ = φ k₀ := by
        rw [hk₀]; exact Prod.ext h1 h2
      exact congrArg Subtype.val (hφ_inj hEq)
    · rintro rfl
      exact ⟨k₀.2, congrArg Prod.fst hk₀, congrArg Prod.snd hk₀⟩
  rw [hfilt, Finset.card_singleton]

private lemma sum_prod_curry {α β γ : Type*} [Fintype α] [Fintype β] [AddCommMonoid γ]
    (g : α → β → γ) :
    (∑ x : α × β, g x.1 x.2) = ∑ a : α, ∑ b : β, g a b :=
  Fintype.sum_prod_type (fun x : α × β ↦ g x.1 x.2)

private def castZModPoly {a b : ℕ} (h : a = b) (f : (ZMod a)[X]) : (ZMod b)[X] := h ▸ f

private lemma castZModPoly_inj {a b : ℕ} (h : a = b) {f g : (ZMod a)[X]}
    (hfg : castZModPoly h f = castZModPoly h g) : f = g := by
  subst h; exact hfg

private lemma monic_natDegree_castZModPoly {a b : ℕ} (h : a = b) (f : (ZMod a)[X]) :
    ((castZModPoly h f).Monic ∧ (castZModPoly h f).natDegree = 2) ↔
      (f.Monic ∧ f.natDegree = 2) := by
  subst h; rfl

private lemma castZModPoly_quad_reconstruct {a b : ℕ} (h : b = a) (P' : (ZMod b)[X])
    (hP' : P' = X ^ 2 + C (P'.coeff 1) * X + C (P'.coeff 0)) :
    castZModPoly h.symm
        (X ^ 2 + C ((castZModPoly h P').coeff 1) * X + C ((castZModPoly h P').coeff 0)) =
      P' := by
  subst h; exact hP'.symm

private noncomputable def mkPairTuple {p₁ p₂ : ℕ}
    {P : Finset Nat.Primes} (hmem : ∀ p : P, (p.1 : ℕ) = p₁ ∨ (p.1 : ℕ) = p₂)
    (x₁ : ZMod p₁ × ZMod p₁) (x₂ : ZMod p₂ × ZMod p₂) :
    ∀ p : P, (ZMod (p.1 : ℕ))[X] :=
  fun p ↦
    if hp : (p.1 : ℕ) = p₁
    then castZModPoly hp.symm (X ^ 2 + C x₁.1 * X + C x₁.2)
    else castZModPoly ((hmem p).resolve_left hp).symm (X ^ 2 + C x₂.1 * X + C x₂.2)

private lemma mkPairTuple_r1 {p₁ p₂ : ℕ}
    {P : Finset Nat.Primes} (hmem : ∀ p : P, (p.1 : ℕ) = p₁ ∨ (p.1 : ℕ) = p₂)
    (r₁ : P) (hr1 : (r₁.1 : ℕ) = p₁)
    (x₁ : ZMod p₁ × ZMod p₁) (x₂ : ZMod p₂ × ZMod p₂) :
    mkPairTuple hmem x₁ x₂ r₁ = castZModPoly hr1.symm (X ^ 2 + C x₁.1 * X + C x₁.2) := by
  dsimp only [mkPairTuple]
  exact dite_eq_left hr1

private lemma mkPairTuple_r2 {p₁ p₂ : ℕ}
    {P : Finset Nat.Primes} (hmem : ∀ p : P, (p.1 : ℕ) = p₁ ∨ (p.1 : ℕ) = p₂)
    (hp12 : p₁ ≠ p₂) (r₂ : P) (hr2 : (r₂.1 : ℕ) = p₂)
    (x₁ : ZMod p₁ × ZMod p₁) (x₂ : ZMod p₂ × ZMod p₂) :
    mkPairTuple hmem x₁ x₂ r₂ = castZModPoly hr2.symm (X ^ 2 + C x₂.1 * X + C x₂.2) := by
  dsimp only [mkPairTuple]
  have hne : (r₂.1 : ℕ) ≠ p₁ := by rw [hr2]; exact hp12.symm
  exact dite_eq_right hne

private lemma multiMonicPolys_two_sum_eq {p₁ p₂ : ℕ} [Fact p₁.Prime] [Fact p₂.Prime]
    (hp12 : p₁ ≠ p₂) {P : Finset Nat.Primes}
    (hmem : ∀ p : P, (p.1 : ℕ) = p₁ ∨ (p.1 : ℕ) = p₂)
    (r₁ r₂ : P) (hr1 : (r₁.1 : ℕ) = p₁) (hr2 : (r₂.1 : ℕ) = p₂)
    {α : Type*} [AddCommMonoid α]
    (g : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → α) :
    ∑ F ∈ multiMonicPolys P 2, g F =
      ∑ x₁ : ZMod p₁ × ZMod p₁, ∑ x₂ : ZMod p₂ × ZMod p₂,
        g (mkPairTuple hmem x₁ x₂) := by
  classical
  have hmem2 : ∀ {q : ℕ} [Fact q.Prime] (b c : ZMod q),
      (X ^ 2 + C b * X + C c : (ZMod q)[X]).Monic ∧
        (X ^ 2 + C b * X + C c : (ZMod q)[X]).natDegree = 2 := by
    intro q _ b c
    have hlt : (C b * X + C c : (ZMod q)[X]).degree < (X ^ 2 : (ZMod q)[X]).degree := by
      rw [degree_X_pow]
      refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_mul_X_le b).trans_lt (by decide)
      · exact degree_C_le.trans_lt (by decide)
    exact ⟨by rw [add_assoc]; exact (monic_X_pow 2).add_of_left hlt,
      by rw [add_assoc, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]⟩
  have hbij : ∑ F ∈ multiMonicPolys P 2, g F =
      ∑ x : (ZMod p₁ × ZMod p₁) × (ZMod p₂ × ZMod p₂), g (mkPairTuple hmem x.1 x.2) := by
    symm
    refine Finset.sum_bij (fun x _ ↦ mkPairTuple hmem x.1 x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x _
      rw [mem_multiMonicPolys]
      intro p
      dsimp only [mkPairTuple]
      split_ifs with hp
      · exact (monic_natDegree_castZModPoly hp.symm _).mpr (hmem2 x.1.1 x.1.2)
      · exact (monic_natDegree_castZModPoly ((hmem p).resolve_left hp).symm _).mpr
          (hmem2 x.2.1 x.2.2)
    · intro x₁ _ x₂ _ hEq
      have hr1_eq := congrFun hEq r₁
      have hr2_eq := congrFun hEq r₂
      rw [mkPairTuple_r1 hmem r₁ hr1, mkPairTuple_r1 hmem r₁ hr1] at hr1_eq
      rw [mkPairTuple_r2 hmem hp12 r₂ hr2, mkPairTuple_r2 hmem hp12 r₂ hr2] at hr2_eq
      have h1' := castZModPoly_inj hr1.symm hr1_eq
      have h2' := castZModPoly_inj hr2.symm hr2_eq
      have h11 : x₁.1.1 = x₂.1.1 := by
        simpa using congrArg (fun q : (ZMod p₁)[X] ↦ q.coeff 1) h1'
      have h12 : x₁.1.2 = x₂.1.2 := by
        simpa using congrArg (fun q : (ZMod p₁)[X] ↦ q.coeff 0) h1'
      have h21 : x₁.2.1 = x₂.2.1 := by
        simpa using congrArg (fun q : (ZMod p₂)[X] ↦ q.coeff 1) h2'
      have h22 : x₁.2.2 = x₂.2.2 := by
        simpa using congrArg (fun q : (ZMod p₂)[X] ↦ q.coeff 0) h2'
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
    · intro F hF
      have hFm := (mem_multiMonicPolys P 2).mp hF
      have hr1_eq := quad_eq_of_mem_monicPolysOfNatDegree_two
        ((mem_monicPolysOfNatDegree 2).mpr (hFm r₁))
      have hr2_eq := quad_eq_of_mem_monicPolysOfNatDegree_two
        ((mem_monicPolysOfNatDegree 2).mpr (hFm r₂))
      let b₁ : ZMod p₁ := (castZModPoly hr1 (F r₁)).coeff 1
      let c₁ : ZMod p₁ := (castZModPoly hr1 (F r₁)).coeff 0
      let b₂ : ZMod p₂ := (castZModPoly hr2 (F r₂)).coeff 1
      let c₂ : ZMod p₂ := (castZModPoly hr2 (F r₂)).coeff 0
      refine ⟨((b₁, c₁), (b₂, c₂)), Finset.mem_univ _, ?_⟩
      funext p
      rcases hmem p with hp | hp
      · have hpr : p = r₁ := Subtype.ext (Subtype.ext (hp.trans hr1.symm))
        subst p
        rw [mkPairTuple_r1 hmem r₁ hr1]
        exact castZModPoly_quad_reconstruct hr1 (F r₁) hr1_eq
      · have hpr : p = r₂ := Subtype.ext (Subtype.ext (hp.trans hr2.symm))
        subst p
        rw [mkPairTuple_r2 hmem hp12 r₂ hr2]
        exact castZModPoly_quad_reconstruct hr2 (F r₂) hr2_eq
  rw [hbij, Fintype.sum_prod_type]

private lemma resInf_shiftPoly_quad {q : ℕ} [Fact q.Prime] (b₁ c₁ b₂ c₂ : ZMod q) :
    LaurentSeries.resInf (LaurentSeries.shiftPoly 2 (X ^ 2 + C b₁ * X + C c₁) *
      LaurentSeries.polyToLaurentInf (ZMod q) (X ^ 2 + C b₂ * X + C c₂)) =
        b₁ * c₂ + c₁ * b₂ := by
  rw [LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm,
    LaurentSeries.resInf_shiftPoly_mul_eq_sum]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h10 : (X ^ 2 + C b₁ * X + C c₁ : (ZMod q)[X]).coeff 0 = c₁ := by simp
  have h11 : (X ^ 2 + C b₁ * X + C c₁ : (ZMod q)[X]).coeff 1 = b₁ := by simp
  have h20 : (X ^ 2 + C b₂ * X + C c₂ : (ZMod q)[X]).coeff 0 = c₂ := by simp
  have h21 : (X ^ 2 + C b₂ * X + C c₂ : (ZMod q)[X]).coeff 1 = b₂ := by simp
  simp only [Nat.reduceSub, h10, h11, h20, h21]
  ring

/-- **Counterexample to the cross-term expectation triangle inequality at `α = 2`, `γ = 1`,
`c = 1 / 8`.**
For every threshold `C₀ : ℝ`, there exist a two-prime set `P = {p₁, p₂}` with `min P ≥ max C₀ 5`,
a genuine infinite product probability space `(ℕ → ℤ, μ)`, an independent sequence `ζ : ℕ → Ω → ℤ`
(`ζ_1` uniform on `(0, p₁ p₂] ∩ ℤ` and `ζ_0` the mixture `(1 - (p₁ p₂)⁻¹) · Unif + (p₁ p₂)⁻¹ · σ`),
and `ω(p) = 1` positive on `P` satisfying the prime lower bound, Fourier `L¹` bound, and
square-divisor alternating-sum bounds at `α = 2`, `γ = 1`, `c = 1 / 8`, and `n = 2`, such that
`𝔼_P(μ_Q) = 0` for all `∅ ≠ Q ⊆ P` while `𝔖 > 0`. -/
theorem counterexample_prop_general_result_bd_S (C₀ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ζ : ℕ → Ω → ℤ) (P : Finset Nat.Primes) (ω : Nat.Primes → ℝ),
      iIndepFun ζ μ ∧ (∀ k : ℕ, Measurable (ζ k)) ∧
      P.Nonempty ∧ (∀ p ∈ P, C₀ ≤ (p : ℝ) ∧ (p : ℕ) ≠ 2) ∧ (∀ p ∈ P, 0 < ω p) ∧
      (∑ G ∈ multiMonicPolys P 2,
        ‖multiMonicFourier P 2
          (fun F ↦ (pushforwardProb μ (fun ω' ↦ monicOfCoeffs 2 (fun k ↦ ζ k ω')) P F : ℂ))
          (fun p ↦ LaurentSeries.shiftPoly 2 (G p))‖ ^ (1 : ℝ) ≤
        (2 : ℝ) ^ ((1 : ℝ) * (2 : ℕ))) ∧
      (∀ Q : Finset P,
        |nonSqFreeAlternatingSum μ (fun ω' ↦ monicOfCoeffs 2 (fun k ↦ ζ k ω')) P Q 2| ≤
          ∏ p ∈ Q, (ω p.1)⁻¹) ∧
      (∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
          ((2 : ℝ) ^ Q.card)⁻¹ *
            |pushforwardExpect μ (fun ω' ↦ monicOfCoeffs 2 (fun k ↦ ζ k ω')) P 2
              (multiMoebius Q)| <
        ((2 : ℝ) ^ P.card)⁻¹ *
          |∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
            (-1 : ℝ) ^ (2 * Q.card) *
              pushforwardExpect μ (fun ω' ↦ monicOfCoeffs 2 (fun k ↦ ζ k ω')) P 2
                (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)|) := by
  classical
  obtain ⟨p₁, hp₁_ge, hp₁_pr⟩ := Nat.exists_infinite_primes (max (Nat.ceil C₀) 5)
  obtain ⟨p₂, hp₂_ge, hp₂_pr⟩ := Nat.exists_infinite_primes (p₁ + 1)
  have _ : Fact p₁.Prime := ⟨hp₁_pr⟩
  have _ : Fact p₂.Prime := ⟨hp₂_pr⟩
  have hp₁_5 : 5 ≤ p₁ := le_trans (le_max_right _ _) hp₁_ge
  have hp₂_5 : 5 ≤ p₂ := by omega
  have hp12_ne : p₁ ≠ p₂ := by omega
  have hchar1 : ringChar (ZMod p₁) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hchar2 : ringChar (ZMod p₂) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨u₂, hu₂⟩ := FiniteField.exists_nonsquare (F := ZMod p₂) hchar2
  have hu₂_ne : u₂ ≠ 0 := by rintro rfl; exact hu₂ IsSquare.zero
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁_pr hp₂_pr).mpr hp12_ne
  let M : ℕ := p₁ * p₂
  have hM_pos : 0 < M := Nat.mul_pos hp₁_pr.pos hp₂_pr.pos
  let lift : ZMod p₁ × ZMod p₂ → ℤ := fun ab ↦
    ((Nat.chineseRemainder hcop ab.1.val ab.2.val).1 : ℤ)
  have hlift_1 : ∀ ab : ZMod p₁ × ZMod p₂, (lift ab : ZMod p₁) = ab.1 := fun ab ↦ by
    have h := (ZMod.natCast_eq_natCast_iff
      (Nat.chineseRemainder hcop ab.1.val ab.2.val).1 ab.1.val p₁).mpr
      (Nat.chineseRemainder hcop ab.1.val ab.2.val).2.1
    rw [Int.cast_natCast, h, ZMod.natCast_zmod_val]
  have hlift_2 : ∀ ab : ZMod p₁ × ZMod p₂, (lift ab : ZMod p₂) = ab.2 := fun ab ↦ by
    have h := (ZMod.natCast_eq_natCast_iff
      (Nat.chineseRemainder hcop ab.1.val ab.2.val).1 ab.2.val p₂).mpr
      (Nat.chineseRemainder hcop ab.1.val ab.2.val).2.2
    rw [Int.cast_natCast, h, ZMod.natCast_zmod_val]
  let φ : ZMod p₁ × ZMod p₂ → ZMod p₁ × ZMod p₂ := fun ab ↦
    (if ab.1 = 0 then 0 else 1, if ab.2 = 0 then 0 else if ab.1 = 0 then 1 else u₂)
  let box : Finset ℤ := Finset.Ioc (0 : ℤ) (M : ℤ)
  have hbox_ne : box.Nonempty := ⟨1, Finset.mem_Ioc.mpr ⟨by norm_num, by exact_mod_cast hM_pos⟩⟩
  have hbox_card : box.card = M := by simp only [box, Int.card_Ioc]; omega
  let unif : Measure ℤ := Measure.uniformOfFinset box
  have hunif_prob : IsProbabilityMeasure unif :=
    isProbabilityMeasure_uniformOfFinset_finset box hbox_ne
  let prodZ : Finset (ZMod p₁ × ZMod p₂) := Finset.univ
  have hprodZ_ne : prodZ.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  let uPair : Measure (ZMod p₁ × ZMod p₂) := Measure.uniformOfFinset prodZ
  have huPair_prob : IsProbabilityMeasure uPair :=
    isProbabilityMeasure_uniformOfFinset_finset prodZ hprodZ_ne
  let σ : Measure ℤ := uPair.map (fun ab ↦ lift (φ ab))
  have hσ_prob : IsProbabilityMeasure σ :=
    ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let ν₀ : Measure ℤ := ((1 - (M : ℝ≥0∞)⁻¹) • unif) + ((M : ℝ≥0∞)⁻¹ • σ)
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    constructor
    simp only [ν₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [tsub_add_cancel_of_le]
    rw [ENNReal.inv_le_one]
    exact_mod_cast (by omega : 1 ≤ M)
  let ν : ℕ → Measure ℤ := fun k ↦ if k = 0 then ν₀ else unif
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ by
    dsimp only [ν]; split_ifs <;> infer_instance
  let μ : Measure (ℕ → ℤ) := Measure.infinitePi ν
  have hμ_prob : IsProbabilityMeasure μ := @isProbabilityMeasure_infinitePi_int ν hν_prob
  let ζ : ℕ → (ℕ → ℤ) → ℤ := fun k ω' ↦ ω' k
  let q₁ : Nat.Primes := ⟨p₁, hp₁_pr⟩
  let q₂ : Nat.Primes := ⟨p₂, hp₂_pr⟩
  let P : Finset Nat.Primes := {q₁, q₂}
  have hq12 : q₁ ≠ q₂ := fun h ↦ hp12_ne (congrArg Subtype.val h)
  have hP_card : P.card = 2 := Finset.card_pair hq12
  have hP_ge : ∀ p ∈ P, C₀ ≤ (p : ℝ) ∧ (p : ℕ) ≠ 2 := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · refine ⟨(Nat.le_ceil C₀).trans ?_, ?_⟩
      · exact_mod_cast le_trans (le_max_left _ _) hp₁_ge
      · dsimp only [q₁]; omega
    · refine ⟨(Nat.le_ceil C₀).trans ?_, ?_⟩
      · exact_mod_cast le_trans (le_max_left _ _) (by omega : max (Nat.ceil C₀) 5 ≤ p₂)
      · dsimp only [q₂]; omega
  let r₁ : P := ⟨q₁, Finset.mem_insert_self _ _⟩
  let r₂ : P := ⟨q₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hr12 : r₁ ≠ r₂ := fun h ↦ hq12 (congrArg Subtype.val h)
  have hr1_val : (r₁.1 : ℕ) = p₁ := rfl
  have hr2_val : (r₂.1 : ℕ) = p₂ := rfl
  have hP_univ : (Finset.univ : Finset P) = {r₁, r₂} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hp2 := p.2
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp2
    rcases hp2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hP_mem_nat : ∀ p : P, (p.1 : ℕ) = p₁ ∨ (p.1 : ℕ) = p₂ := fun p ↦ by
    have h2 := p.2
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  let ω : Nat.Primes → ℝ := fun _ ↦ 1
  let f : (ℕ → ℤ) → ℤ[X] := fun ω' ↦ monicOfCoeffs 2 (fun k ↦ ζ k ω')
  have hmem_f : ∀ ω', multiReduce P (f ω') ∈ multiMonicPolys P 2 := fun ω' ↦
    multiReduce_monicOfCoeffs_mem P 2 _
  have hmeas_f : ∀ F ∈ multiMonicPolys P 2, MeasurableSet {ω' | multiReduce P (f ω') = F} :=
    fun F hF ↦ measurableSet_multiReduce_monicOfCoeffs_eq P 2 ζ
      (fun k _ ↦ measurable_pi_apply k) F hF
  have hunif_mod : ∀ a₁ : ZMod p₁, ∀ a₂ : ZMod p₂,
      unif.real {z : ℤ | (z : ZMod p₁) = a₁ ∧ (z : ZMod p₂) = a₂} = (M : ℝ)⁻¹ := by
    intro a₁ a₂
    rw [measureReal_def, Measure.uniformOfFinset_apply, hbox_card, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← one_div (M : ℝ)]
    congr 1
    norm_cast
    dsimp only [box, M]
    convert card_Ioc_filter_mod hp₁_pr.ne_zero hp₂_pr.ne_zero hcop a₁ a₂
  have hσ_mod : ∀ a₁ : ZMod p₁, ∀ a₂ : ZMod p₂,
      σ.real {z : ℤ | (z : ZMod p₁) = a₁ ∧ (z : ZMod p₂) = a₂} =
        ((prodZ.filter fun ab : ZMod p₁ × ZMod p₂ ↦ φ ab = (a₁, a₂)).card : ℝ) / (M : ℝ) := by
    intro a₁ a₂
    rw [measureReal_def]
    dsimp only [σ]
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
    dsimp only [uPair]
    rw [Measure.uniformOfFinset_apply]
    have hcard_pZ : prodZ.card = M := by
      simp only [prodZ, Finset.card_univ, Fintype.card_prod, ZMod.card]; rfl
    rw [hcard_pZ, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    congr 2
    refine Finset.card_bij (fun ab _ ↦ ab) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro ab hab
      simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_ofPred_eq,
        hlift_1, hlift_2] at hab ⊢
      exact ⟨hab.1, Prod.ext hab.2.1 hab.2.2⟩
    · intro ab hab
      simp only [Finset.mem_filter, Prod.ext_iff] at hab
      exact ⟨ab, by simp [hab.1, hab.2, hlift_1, hlift_2], rfl⟩
  have hν₀_mod : ∀ a₁ : ZMod p₁, ∀ a₂ : ZMod p₂,
      ν₀.real {z : ℤ | (z : ZMod p₁) = a₁ ∧ (z : ZMod p₂) = a₂} =
        (1 - (M : ℝ)⁻¹) * (M : ℝ)⁻¹ +
          (M : ℝ)⁻¹ * σ.real {z : ℤ | (z : ZMod p₁) = a₁ ∧ (z : ZMod p₂) = a₂} := by
    intro a₁ a₂
    let S : Set ℤ := {z : ℤ | (z : ZMod p₁) = a₁ ∧ (z : ZMod p₂) = a₂}
    have hcomb : ν₀.real S = (1 - (M : ℝ)⁻¹) * unif.real S + (M : ℝ)⁻¹ * σ.real S := by
      simp only [ν₀, measureReal_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by finiteness) (measure_ne_top unif S))
          (ENNReal.mul_ne_top (by finiteness) (measure_ne_top σ S)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le _ ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [ENNReal.inv_le_one]
      exact_mod_cast (by omega : 1 ≤ M)
    rw [hcomb, hunif_mod a₁ a₂]
  have hpush_mkF : ∀ (b₁ c₁ : ZMod p₁) (b₂ c₂ : ZMod p₂),
      pushforwardProb μ f P (mkPairTuple hP_mem_nat (b₁, c₁) (b₂, c₂)) =
        ν₀.real {z : ℤ | (z : ZMod p₁) = c₁ ∧ (z : ZMod p₂) = c₂} * (M : ℝ)⁻¹ := by
    intro b₁ c₁ b₂ c₂
    have hmk1 : mkPairTuple hP_mem_nat (b₁, c₁) (b₂, c₂) r₁ = X ^ 2 + C b₁ * X + C c₁ :=
      mkPairTuple_r1 hP_mem_nat r₁ hr1_val (b₁, c₁) (b₂, c₂)
    have hmk2 : mkPairTuple hP_mem_nat (b₁, c₁) (b₂, c₂) r₂ = X ^ 2 + C b₂ * X + C c₂ :=
      mkPairTuple_r2 hP_mem_nat hp12_ne r₂ hr2_val (b₁, c₁) (b₂, c₂)
    have hset :
        {ω' : ℕ → ℤ | multiReduce P (f ω') = mkPairTuple hP_mem_nat (b₁, c₁) (b₂, c₂)} =
          (Finset.range 2 : Set ℕ).pi fun k ↦
            if k = 0 then {z : ℤ | (z : ZMod p₁) = c₁ ∧ (z : ZMod p₂) = c₂}
            else {z : ℤ | (z : ZMod p₁) = b₁ ∧ (z : ZMod p₂) = b₂} := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro hEq k hk
        have hr1 := congrFun hEq r₁
        have hr2 := congrFun hEq r₂
        rw [hmk1] at hr1
        rw [hmk2] at hr2
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · simp only [↓reduceIte, Set.mem_ofPred_eq]
          have h1 : (ζ 0 ω' : ZMod p₁) = c₁ := by
            simpa [f, multiReduce_monicOfCoeffs_apply, coeff_monicOfCoeffs, ζ] using
              congrArg (fun g : (ZMod p₁)[X] ↦ g.coeff 0) hr1
          have h2 : (ζ 0 ω' : ZMod p₂) = c₂ := by
            simpa [f, multiReduce_monicOfCoeffs_apply, coeff_monicOfCoeffs, ζ] using
              congrArg (fun g : (ZMod p₂)[X] ↦ g.coeff 0) hr2
          exact ⟨h1, h2⟩
        · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Set.mem_ofPred_eq]
          have h1 : (ζ 1 ω' : ZMod p₁) = b₁ := by
            simpa [f, multiReduce_monicOfCoeffs_apply, coeff_monicOfCoeffs, ζ] using
              congrArg (fun g : (ZMod p₁)[X] ↦ g.coeff 1) hr1
          have h2 : (ζ 1 ω' : ZMod p₂) = b₂ := by
            simpa [f, multiReduce_monicOfCoeffs_apply, coeff_monicOfCoeffs, ζ] using
              congrArg (fun g : (ZMod p₂)[X] ↦ g.coeff 1) hr2
          exact ⟨h1, h2⟩
      · intro hcoeff
        have hc0 := hcoeff 0 (by omega)
        have hc1 := hcoeff 1 (by omega)
        simp only [↓reduceIte, Set.mem_ofPred_eq] at hc0
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Set.mem_ofPred_eq] at hc1
        funext p
        have hp_cases : p = r₁ ∨ p = r₂ := by
          have hp2 := p.2
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp2
          rcases hp2 with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
        rcases hp_cases with rfl | rfl
        · rw [hmk1, multiReduce_monicOfCoeffs_apply]
          ext k
          rw [coeff_monicOfCoeffs]
          rcases k with _ | _ | _ | k
          · simp [ζ, hc0.1]
          · simp [ζ, hc1.1]
          · simp
          · simp [show ¬(k + 3 < 2) by omega, show k + 3 ≠ 2 by omega]
        · rw [hmk2, multiReduce_monicOfCoeffs_apply]
          ext k
          rw [coeff_monicOfCoeffs]
          rcases k with _ | _ | _ | k
          · simp [ζ, hc0.2]
          · simp [ζ, hc1.2]
          · simp
          · simp [show ¬(k + 3 < 2) by omega, show k + 3 ≠ 2 by omega]
    rw [pushforwardProb_def, hset, measureReal_def,
      @Measure.infinitePi_pi _ _ _ ν hν_prob _ _ (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_range_succ, Finset.prod_range_one, ENNReal.toReal_mul]
    simp only [ν, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
    rw [← measureReal_def, ← measureReal_def, hunif_mod b₁ b₂]
  refine ⟨ℕ → ℤ, inferInstance, μ, hμ_prob, ζ, P, ω,
    iIndepFun_infinitePi (P := ν) (X := fun _ (z : ℤ) ↦ z) (fun _ ↦ measurable_id),
    fun k ↦ measurable_pi_apply k, ⟨q₁, Finset.mem_insert_self _ _⟩, hP_ge,
    fun _ _ ↦ by norm_num [ω], ?_, ?_, ?_⟩
  · -- Condition (2.1.2): Fourier L¹ norm ≤ 2 ≤ 4
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hM_neC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have heval : ∀ G ∈ multiMonicPolys P 2,
        multiMonicFourier P 2 (fun F ↦ (pushforwardProb μ f P F : ℂ))
          (fun p ↦ LaurentSeries.shiftPoly 2 (G p)) =
        (if (G r₁).coeff 0 = 0 ∧ (G r₂).coeff 0 = 0 then (1 : ℂ) else 0) *
          ((if (G r₁).coeff 1 = 0 ∧ (G r₂).coeff 1 = 0 then (1 - (M : ℂ)⁻¹) else 0) +
            (M : ℂ)⁻¹ *
              (∑ c₀ : ZMod p₁ × ZMod p₂,
                (σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} : ℂ) *
                  LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * c₀.1)) *
                  LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * c₀.2)))) := by
      intro G hG
      rw [multiMonicFourier_def]
      have hG1 : G r₁ = X ^ 2 + C ((G r₁).coeff 1) * X + C ((G r₁).coeff 0) :=
        quad_eq_of_mem_monicPolysOfNatDegree_two
          ((mem_monicPolysOfNatDegree 2).mpr ((mem_multiMonicPolys P 2).mp hG r₁))
      have hG2 : G r₂ = X ^ 2 + C ((G r₂).coeff 1) * X + C ((G r₂).coeff 0) :=
        quad_eq_of_mem_monicPolysOfNatDegree_two
          ((mem_monicPolysOfNatDegree 2).mpr ((mem_multiMonicPolys P 2).mp hG r₂))
      rw [multiMonicPolys_two_sum_eq hp12_ne hP_mem_nat r₁ r₂ hr1_val hr2_val]
      have hterm :
          ∑ x₁ : ZMod p₁ × ZMod p₁, ∑ x₂ : ZMod p₂ × ZMod p₂,
              (pushforwardProb μ f P (mkPairTuple hP_mem_nat x₁ x₂) : ℂ) *
                multiAddChar P (fun p ↦ LaurentSeries.shiftPoly 2 (G p) *
                  LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ))
                    (mkPairTuple hP_mem_nat x₁ x₂ p)) =
            ∑ c₀ : ZMod p₁ × ZMod p₂, ∑ b₁ : ZMod p₁ × ZMod p₂,
              ((ν₀.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} : ℂ) * (M : ℂ)⁻¹) *
                ((LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * c₀.1)) *
                  LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * c₀.2))) *
                  (LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 0 * b₁.1)) *
                    LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 0 * b₁.2)))) := by
        let eBC : ((ZMod p₁ × ZMod p₁) × (ZMod p₂ × ZMod p₂)) ≃
            ((ZMod p₁ × ZMod p₂) × (ZMod p₁ × ZMod p₂)) :=
          { toFun := fun x ↦ ((x.1.2, x.2.2), (x.1.1, x.2.1))
            invFun := fun y ↦ ((y.2.1, y.1.1), (y.2.2, y.1.2))
            left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
        conv_lhs => rw [← sum_prod_curry]
        conv_rhs => rw [← sum_prod_curry]
        refine Fintype.sum_equiv eBC _ _ fun x ↦ ?_
        have hpr := hpush_mkF x.1.1 x.1.2 x.2.1 x.2.2
        have hx1 : x.1 = (x.1.1, x.1.2) := rfl
        have hx2 : x.2 = (x.2.1, x.2.2) := rfl
        rw [hx1, hx2, hpr, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
        congr 1
        have hmulti : multiAddChar P
            (fun p ↦ LaurentSeries.shiftPoly 2 (G p) *
              LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (mkPairTuple hP_mem_nat x.1 x.2 p)) =
            LaurentSeries.ffAddChar (LaurentSeries.shiftPoly 2 (G r₁) *
              LaurentSeries.polyToLaurentInf (ZMod p₁) (mkPairTuple hP_mem_nat x.1 x.2 r₁)) *
            LaurentSeries.ffAddChar (LaurentSeries.shiftPoly 2 (G r₂) *
              LaurentSeries.polyToLaurentInf (ZMod p₂) (mkPairTuple hP_mem_nat x.1 x.2 r₂)) := by
          rw [multiAddChar_def, hP_univ, Finset.prod_pair hr12]
        rw [hmulti, mkPairTuple_r1 hP_mem_nat r₁ hr1_val,
          mkPairTuple_r2 hP_mem_nat hp12_ne r₂ hr2_val]
        change LaurentSeries.ffAddChar (LaurentSeries.shiftPoly 2 (G r₁) *
              LaurentSeries.polyToLaurentInf (ZMod p₁) (X ^ 2 + C x.1.1 * X + C x.1.2)) *
            LaurentSeries.ffAddChar (LaurentSeries.shiftPoly 2 (G r₂) *
              LaurentSeries.polyToLaurentInf (ZMod p₂) (X ^ 2 + C x.2.1 * X + C x.2.2)) = _
        conv_lhs =>
          lhs
          rw [LaurentSeries.ffAddChar_eq_single_one, hG1, resInf_shiftPoly_quad]
        conv_lhs =>
          rhs
          rw [LaurentSeries.ffAddChar_eq_single_one, hG2, resInf_shiftPoly_quad]
        simp only [eBC, Equiv.coe_fn_mk]
        rw [HahnSeries.single_add, HahnSeries.single_add, LaurentSeries.ffAddChar_add,
          LaurentSeries.ffAddChar_add]
        ring
      rw [hterm]
      have hfactor_b : ∀ c₀ : ZMod p₁ × ZMod p₂,
          ∑ b₁ : ZMod p₁ × ZMod p₂,
            ((ν₀.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} : ℂ) *
              (M : ℂ)⁻¹) *
              ((LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * c₀.1)) *
                LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * c₀.2))) *
                (LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 0 * b₁.1)) *
                  LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 0 * b₁.2)))) =
            (if (G r₁).coeff 0 = 0 ∧ (G r₂).coeff 0 = 0 then (1 : ℂ) else 0) *
              ((ν₀.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} : ℂ) *
                (LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * c₀.1)) *
                  LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * c₀.2)))) := by
        intro c₀
        rw [← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
        have hsum_b1 :
            ∑ x_1 : ZMod p₁, ∑ x_2 : ZMod p₂,
                LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 0 * x_1)) *
                  LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 0 * x_2)) =
              if (G r₁).coeff 0 = 0 ∧ (G r₂).coeff 0 = 0 then (M : ℂ) else 0 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, LaurentSeries.sum_ffAddChar_single_one,
            Nat.card_zmod]
          by_cases h01 : (G r₁).coeff 0 = 0 <;> by_cases h02 : (G r₂).coeff 0 = 0 <;>
            simp [h01, h02, M]
        rw [hsum_b1]
        split_ifs
        · rw [mul_mul_mul_comm, inv_mul_cancel₀ hM_neC, mul_one, one_mul]
        · simp
      simp_rw [hfactor_b, ← Finset.mul_sum]
      congr 1
      have hdecomp : ∀ c₀ : ZMod p₁ × ZMod p₂,
          (ν₀.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} : ℂ) *
            (LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * c₀.1)) *
              LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * c₀.2))) =
          (1 - (M : ℂ)⁻¹) * (M : ℂ)⁻¹ *
            (LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * c₀.1)) *
              LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * c₀.2))) +
          (M : ℂ)⁻¹ *
            ((σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} : ℂ) *
              LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * c₀.1)) *
              LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * c₀.2))) := by
        intro c₀
        rw [hν₀_mod c₀.1 c₀.2]
        push_cast
        ring
      simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      have hsum_c1 :
          ∑ x_1 : ZMod p₁, ∑ x_2 : ZMod p₂,
              LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * x_1)) *
                LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * x_2)) =
            if (G r₁).coeff 1 = 0 ∧ (G r₂).coeff 1 = 0 then (M : ℂ) else 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, LaurentSeries.sum_ffAddChar_single_one,
          Nat.card_zmod]
        by_cases h11 : (G r₁).coeff 1 = 0 <;> by_cases h12 : (G r₂).coeff 1 = 0 <;>
          simp [h11, h12, M]
      rw [hsum_c1]
      split_ifs
      · rw [mul_assoc, inv_mul_cancel₀ hM_neC, mul_one]
      · simp
    have hnorm_G : ∀ G ∈ multiMonicPolys P 2,
        ‖multiMonicFourier P 2 (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly 2 (G p))‖ ^ (1 : ℝ) ≤
          if (G r₁).coeff 0 = 0 ∧ (G r₂).coeff 0 = 0 then
            (if (G r₁).coeff 1 = 0 ∧ (G r₂).coeff 1 = 0 then (1 : ℝ) else (M : ℝ)⁻¹)
          else 0 := by
      intro G hG
      rw [Real.rpow_one, heval G hG, norm_mul]
      by_cases hg0 : (G r₁).coeff 0 = 0 ∧ (G r₂).coeff 0 = 0
      · rw [ite_eq_left hg0, ite_eq_left hg0, norm_one, one_mul]
        have hsumσ :
            ∑ c₀ : ZMod p₁ × ZMod p₂,
                σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} = 1 := by
          have hunion : (Set.univ : Set ℤ) = ⋃ c₀ ∈ (Finset.univ : Finset (ZMod p₁ × ZMod p₂)),
              {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} := by ext z; simp
          have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod p₁ × ZMod p₂)))
              (fun c₀ : ZMod p₁ × ZMod p₂ ↦
                {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2}) := by
            intro c₁ _ c₂ _ hne
            rw [Function.onFun, Set.disjoint_left]
            intro z h1' h2'
            exact hne (Prod.ext (h1'.1.symm.trans h2'.1) (h1'.2.symm.trans h2'.2))
          have hm := measureReal_biUnion_finset (μ := σ) hdisj
            (fun _ _ ↦ MeasurableSet.of_discrete)
          rw [← hunion, probReal_univ] at hm
          exact hm.symm
        by_cases hg1 : (G r₁).coeff 1 = 0 ∧ (G r₂).coeff 1 = 0
        · rw [ite_eq_left hg1, ite_eq_left hg1]
          have h1 : ∀ c₀ : ZMod p₁ × ZMod p₂,
              LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * c₀.1)) = 1 ∧
              LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * c₀.2)) = 1 := by
            intro c₀
            have hs1 : HahnSeries.single (1 : ℤ) ((G r₁).coeff 1 * c₀.1) = 0 := by
              ext m; simp [hg1.1]
            have hs2 : HahnSeries.single (1 : ℤ) ((G r₂).coeff 1 * c₀.2) = 0 := by
              ext m; simp [hg1.2]
            rw [hs1, hs2]
            exact ⟨LaurentSeries.ffAddChar_zero, LaurentSeries.ffAddChar_zero⟩
          have hcongr :
              ∑ c₀ : ZMod p₁ × ZMod p₂,
                  (σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} : ℂ) *
                    LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * c₀.1)) *
                    LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * c₀.2)) =
                ((∑ c₀ : ZMod p₁ × ZMod p₂,
                  σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            exact Finset.sum_congr rfl fun c₀ _ ↦ by rw [(h1 c₀).1, (h1 c₀).2, mul_one, mul_one]
          rw [hcongr, hsumσ, Complex.ofReal_one, mul_one, sub_add_cancel, norm_one]
        · rw [ite_eq_right hg1, ite_eq_right hg1, zero_add, norm_mul, norm_inv,
            Complex.norm_natCast]
          have htri :
              ‖∑ c₀ : ZMod p₁ × ZMod p₂,
                (σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} : ℂ) *
                  LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * c₀.1)) *
                  LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * c₀.2))‖ ≤ 1 := by
            calc _ ≤ ∑ c₀ : ZMod p₁ × ZMod p₂,
                    ‖(σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} : ℂ) *
                      LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₁).coeff 1 * c₀.1)) *
                      LaurentSeries.ffAddChar (HahnSeries.single 1 ((G r₂).coeff 1 * c₀.2))‖ :=
                  norm_sum_le _ _
              _ = ∑ c₀ : ZMod p₁ × ZMod p₂,
                    σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} := by
                  refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
                  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_nonneg measureReal_nonneg, LaurentSeries.norm_ffAddChar,
                    LaurentSeries.norm_ffAddChar, mul_one, mul_one]
              _ = 1 := hsumσ
          calc (M : ℝ)⁻¹ * ‖_‖ ≤ (M : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left htri (by positivity)
            _ = (M : ℝ)⁻¹ := mul_one _
      · rw [ite_eq_right hg0, ite_eq_right hg0, norm_zero, zero_mul]
    have hsum_rhs :
        ∑ G ∈ multiMonicPolys P 2,
            (if (G r₁).coeff 0 = 0 ∧ (G r₂).coeff 0 = 0 then
              (if (G r₁).coeff 1 = 0 ∧ (G r₂).coeff 1 = 0 then (1 : ℝ) else (M : ℝ)⁻¹)
            else 0) =
          ∑ c₀ : ZMod p₁ × ZMod p₂, if c₀ = (0, 0) then (1 : ℝ) else (M : ℝ)⁻¹ := by
      rw [multiMonicPolys_two_sum_eq hp12_ne hP_mem_nat r₁ r₂ hr1_val hr2_val]
      have hbody : ∀ (x₁ : ZMod p₁ × ZMod p₁) (x₂ : ZMod p₂ × ZMod p₂),
          (if (mkPairTuple hP_mem_nat x₁ x₂ r₁).coeff 0 = 0 ∧
              (mkPairTuple hP_mem_nat x₁ x₂ r₂).coeff 0 = 0 then
            (if (mkPairTuple hP_mem_nat x₁ x₂ r₁).coeff 1 = 0 ∧
                (mkPairTuple hP_mem_nat x₁ x₂ r₂).coeff 1 = 0 then (1 : ℝ) else (M : ℝ)⁻¹)
          else 0) =
          (if x₁.2 = 0 ∧ x₂.2 = 0 then
            (if x₁.1 = 0 ∧ x₂.1 = 0 then (1 : ℝ) else (M : ℝ)⁻¹)
          else 0) := fun x₁ x₂ ↦ by
        rw [show mkPairTuple hP_mem_nat x₁ x₂ r₁ = X ^ 2 + C x₁.1 * X + C x₁.2 from
            mkPairTuple_r1 hP_mem_nat r₁ hr1_val x₁ x₂,
          show mkPairTuple hP_mem_nat x₁ x₂ r₂ = X ^ 2 + C x₂.1 * X + C x₂.2 from
            mkPairTuple_r2 hP_mem_nat hp12_ne r₂ hr2_val x₁ x₂]
        simp
      simp_rw [hbody]
      rw [← sum_prod_curry]
      let eBC : ((ZMod p₁ × ZMod p₁) × (ZMod p₂ × ZMod p₂)) ≃
          ((ZMod p₁ × ZMod p₂) × (ZMod p₁ × ZMod p₂)) :=
        { toFun := fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))
          invFun := fun y ↦ ((y.1.1, y.2.1), (y.1.2, y.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      rw [Fintype.sum_equiv eBC _
        (fun y : (ZMod p₁ × ZMod p₂) × (ZMod p₁ × ZMod p₂) ↦
          if y.2 = (0, 0) then (if y.1 = (0, 0) then (1 : ℝ) else (M : ℝ)⁻¹) else 0)
        fun x ↦ by simp only [eBC, Equiv.coe_fn_mk, Prod.ext_iff]]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c₀ _ ↦ by
        by_cases hc : c₀ = (0, 0)
        · subst hc; simp
        · simp [hc]
    calc ∑ G ∈ multiMonicPolys P 2,
            ‖multiMonicFourier P 2 (fun F ↦ (pushforwardProb μ f P F : ℂ))
              (fun p ↦ LaurentSeries.shiftPoly 2 (G p))‖ ^ (1 : ℝ)
        ≤ ∑ G ∈ multiMonicPolys P 2,
            if (G r₁).coeff 0 = 0 ∧ (G r₂).coeff 0 = 0 then
              (if (G r₁).coeff 1 = 0 ∧ (G r₂).coeff 1 = 0 then (1 : ℝ) else (M : ℝ)⁻¹)
            else 0 := Finset.sum_le_sum hnorm_G
      _ = ∑ c₀ : ZMod p₁ × ZMod p₂, if c₀ = (0, 0) then (1 : ℝ) else (M : ℝ)⁻¹ := hsum_rhs
      _ ≤ ∑ _c₀ : ZMod p₁ × ZMod p₂, ((1 : ℝ) / (M : ℝ)) + 1 := by
          have h00 : ((0 : ZMod p₁), (0 : ZMod p₂)) ∈ (Finset.univ : Finset (ZMod p₁ × ZMod p₂)) :=
            Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ h00, ite_eq_left rfl]
          have hrest : ∑ c₀ ∈ (Finset.univ : Finset (ZMod p₁ × ZMod p₂)).erase (0, 0),
                (if c₀ = (0, 0) then (1 : ℝ) else (M : ℝ)⁻¹) ≤
              ∑ _c₀ : ZMod p₁ × ZMod p₂, (1 : ℝ) / (M : ℝ) := by
            have hcongr : ∑ c₀ ∈ (Finset.univ : Finset (ZMod p₁ × ZMod p₂)).erase (0, 0),
                  (if c₀ = (0, 0) then (1 : ℝ) else (M : ℝ)⁻¹) =
                ∑ _c₀ ∈ (Finset.univ : Finset (ZMod p₁ × ZMod p₂)).erase (0, 0),
                  (1 : ℝ) / (M : ℝ) :=
              Finset.sum_congr rfl fun c₀ hc₀ ↦ by
                rw [ite_eq_right (Finset.mem_erase.mp hc₀).1, one_div]
            rw [hcongr]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ ↦ by positivity
          linarith
      _ = 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card,
            nsmul_eq_mul, show p₁ * p₂ = M from rfl, mul_one_div_cancel hM_ne]
          norm_num
      _ ≤ (2 : ℝ) ^ ((1 : ℝ) * (2 : ℕ)) := by norm_num
  · -- Condition (2.1.3): for all Q ⊆ P, |nonSqFreeAlternatingSum| = E_P(η_Q) ≤ 1 = ∏ p ∈ Q, 1⁻¹
    intro Q
    rw [← abs_pushforwardExpect_multiNonSqFreeInd_eq f P Q 2 hmem_f hmeas_f]
    have hle1 : pushforwardExpect μ f P 2 (multiNonSqFreeInd Q) ≤ 1 := by
      have ha := abs_pushforwardExpect_le (μ := μ) f P 2 hmem_f hmeas_f
        (η := multiNonSqFreeInd Q) (M := 1) fun F _ ↦ by
          rw [abs_of_nonneg (multiNonSqFreeInd_nonneg Q F)]
          exact multiNonSqFreeInd_le_one Q F
      exact (le_abs_self _).trans ha
    have hprod1 : (∏ p ∈ Q, (ω p.1)⁻¹) = 1 := Finset.prod_eq_one fun _ _ ↦ by norm_num [ω]
    rwa [hprod1]
  · -- Exact evaluation of all 𝔼_P(μ_Q) = 0 and 𝔖 > 0
    have hexp_eval : ∀ (g₁ : (ZMod p₁)[X] → ℝ) (g₂ : (ZMod p₂)[X] → ℝ),
        pushforwardExpect μ f P 2 (fun F ↦ g₁ (F r₁) * g₂ (F r₂)) =
          (1 - (M : ℝ)⁻¹) * ((p₁ : ℝ) * (p₂ : ℝ))⁻¹ ^ 2 *
            (∑ c₁ : ZMod p₁, ∑ b₁ : ZMod p₁, g₁ (X ^ 2 + C b₁ * X + C c₁)) *
            (∑ c₂ : ZMod p₂, ∑ b₂ : ZMod p₂, g₂ (X ^ 2 + C b₂ * X + C c₂)) +
          (M : ℝ)⁻¹ * (M : ℝ)⁻¹ *
            (∑ c₀ : ZMod p₁ × ZMod p₂,
              σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} *
                (∑ b₁ : ZMod p₁, g₁ (X ^ 2 + C b₁ * X + C c₀.1)) *
                (∑ b₂ : ZMod p₂, g₂ (X ^ 2 + C b₂ * X + C c₀.2))) := by
      intro g₁ g₂
      rw [pushforwardExpect_def]
      rw [multiMonicPolys_two_sum_eq hp12_ne hP_mem_nat r₁ r₂ hr1_val hr2_val]
      have h1 :
          ∑ x₁ : ZMod p₁ × ZMod p₁, ∑ x₂ : ZMod p₂ × ZMod p₂,
              pushforwardProb μ f P (mkPairTuple hP_mem_nat x₁ x₂) *
                (g₁ (mkPairTuple hP_mem_nat x₁ x₂ r₁) * g₂ (mkPairTuple hP_mem_nat x₁ x₂ r₂)) =
            ∑ y : (ZMod p₁ × ZMod p₂) × (ZMod p₁ × ZMod p₂),
              (((1 - (M : ℝ)⁻¹) * (M : ℝ)⁻¹ ^ 2) *
                  (g₁ (X ^ 2 + C y.2.1 * X + C y.1.1) * g₂ (X ^ 2 + C y.2.2 * X + C y.1.2)) +
                ((M : ℝ)⁻¹ * (M : ℝ)⁻¹) *
                  (σ.real {z : ℤ | (z : ZMod p₁) = y.1.1 ∧ (z : ZMod p₂) = y.1.2} *
                    (g₁ (X ^ 2 + C y.2.1 * X + C y.1.1) *
                      g₂ (X ^ 2 + C y.2.2 * X + C y.1.2)))) := by
        rw [← sum_prod_curry]
        let eProd : (ZMod p₁ × ZMod p₁) × (ZMod p₂ × ZMod p₂) ≃
            (ZMod p₁ × ZMod p₂) × (ZMod p₁ × ZMod p₂) :=
          { toFun := fun x ↦ ((x.1.2, x.2.2), (x.1.1, x.2.1))
            invFun := fun y ↦ ((y.2.1, y.1.1), (y.2.2, y.1.2))
            left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
        refine Fintype.sum_equiv eProd _ _ fun x ↦ ?_
        have hx1 : x.1 = (x.1.1, x.1.2) := rfl
        have hx2 : x.2 = (x.2.1, x.2.2) := rfl
        rw [hx1, hx2, hpush_mkF,
          show mkPairTuple hP_mem_nat x.1 x.2 r₁ = X ^ 2 + C x.1.1 * X + C x.1.2 from
            mkPairTuple_r1 hP_mem_nat r₁ hr1_val x.1 x.2,
          show mkPairTuple hP_mem_nat x.1 x.2 r₂ = X ^ 2 + C x.2.1 * X + C x.2.2 from
            mkPairTuple_r2 hP_mem_nat hp12_ne r₂ hr2_val x.1 x.2,
          hν₀_mod]
        simp only [eProd, Equiv.coe_fn_mk]
        ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hM_eq : (M : ℝ) = (p₁ : ℝ) * (p₂ : ℝ) := by dsimp only [M]; push_cast; rfl
      congr 1
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hL :
            ∑ x_1 : ZMod p₁, ∑ x_2 : ZMod p₂, ∑ b : ZMod p₁ × ZMod p₂,
                g₁ (X ^ 2 + C b.1 * X + C x_1) * g₂ (X ^ 2 + C b.2 * X + C x_2) =
              (∑ c₁ : ZMod p₁, ∑ b₁ : ZMod p₁, g₁ (X ^ 2 + C b₁ * X + C c₁)) *
                (∑ c₂ : ZMod p₂, ∑ b₂ : ZMod p₂, g₂ (X ^ 2 + C b₂ * X + C c₂)) := by
          simp_rw [Fintype.sum_prod_type]
          have h12 : ∀ x₁ : ZMod p₁, ∀ x₂ : ZMod p₂,
              ∑ b₁ : ZMod p₁, ∑ b₂ : ZMod p₂,
                  g₁ (X ^ 2 + C b₁ * X + C x₁) * g₂ (X ^ 2 + C b₂ * X + C x₂) =
                (∑ b₁ : ZMod p₁, g₁ (X ^ 2 + C b₁ * X + C x₁)) *
                  (∑ b₂ : ZMod p₂, g₂ (X ^ 2 + C b₂ * X + C x₂)) := fun x₁ x₂ ↦ by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
          simp_rw [h12]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hM_eq, hL]; ring
      · rw [Fintype.sum_prod_type]
        congr 1
        refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
        rw [Fintype.sum_prod_type]
        simp_rw [← mul_assoc, ← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hσ_00 : σ.real {z : ℤ | (z : ZMod p₁) = 0 ∧ (z : ZMod p₂) = 0} = 1 / (M : ℝ) := by
      rw [hσ_mod]
      have hfilt : prodZ.filter (fun ab : ZMod p₁ × ZMod p₂ ↦ φ ab = (0, 0)) = {(0, 0)} := by
        ext ab
        simp only [prodZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.ext_iff, φ]
        constructor
        · rintro ⟨h1, h2⟩
          have ha : ab.1 = 0 := by by_contra hne; simp [hne] at h1
          have hb : ab.2 = 0 := by by_contra hne; simp [ha, hne] at h2
          exact ⟨ha, hb⟩
        · rintro ⟨h1, h2⟩; simp [h1, h2]
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    have hσ_10 : σ.real {z : ℤ | (z : ZMod p₁) = 1 ∧ (z : ZMod p₂) = 0} =
        ((p₁ : ℝ) - 1) / (M : ℝ) := by
      rw [hσ_mod]
      have hfilt : prodZ.filter (fun ab : ZMod p₁ × ZMod p₂ ↦ φ ab = (1, 0)) =
          (Finset.univ.erase (0 : ZMod p₁)).image (fun a : ZMod p₁ ↦ (a, (0 : ZMod p₂))) := by
        ext ab
        simp only [prodZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, ne_eq, and_true, Prod.ext_iff, φ]
        constructor
        · rintro ⟨h1, h2⟩
          have ha : ab.1 ≠ 0 := fun h0 ↦ by simp [h0] at h1
          have hb : ab.2 = 0 := by by_contra hne; simp [ha, hne, hu₂_ne] at h2
          exact ⟨ab.1, ha, rfl, hb.symm⟩
        · rintro ⟨a, ha, h1, h2⟩; rw [← h1, ← h2]; simp [ha]
      rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
        Nat.cast_sub hp₁_pr.pos, Nat.cast_one]
    have hσ_01 : σ.real {z : ℤ | (z : ZMod p₁) = 0 ∧ (z : ZMod p₂) = 1} =
        ((p₂ : ℝ) - 1) / (M : ℝ) := by
      rw [hσ_mod]
      have hfilt : prodZ.filter (fun ab : ZMod p₁ × ZMod p₂ ↦ φ ab = (0, 1)) =
          (Finset.univ.erase (0 : ZMod p₂)).image (fun b : ZMod p₂ ↦ ((0 : ZMod p₁), b)) := by
        ext ab
        simp only [prodZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_erase, ne_eq, and_true, Prod.ext_iff, φ]
        constructor
        · rintro ⟨h1, h2⟩
          have ha : ab.1 = 0 := by by_contra hne; simp [hne] at h1
          have hb : ab.2 ≠ 0 := fun h0 ↦ by simp [h0] at h2
          exact ⟨ab.2, hb, ha.symm, rfl⟩
        · rintro ⟨b, hb, h1, h2⟩; rw [← h1, ← h2]; simp [hb]
      rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card,
        Nat.cast_sub hp₂_pr.pos, Nat.cast_one]
    have hσ_1u : σ.real {z : ℤ | (z : ZMod p₁) = 1 ∧ (z : ZMod p₂) = u₂} =
        (((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) / (M : ℝ) := by
      rw [hσ_mod]
      have hfilt : prodZ.filter (fun ab : ZMod p₁ × ZMod p₂ ↦ φ ab = (1, u₂)) =
          (Finset.univ.erase (0 : ZMod p₁)) ×ˢ (Finset.univ.erase (0 : ZMod p₂)) := by
        ext ab
        simp only [prodZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_erase, ne_eq, Prod.ext_iff, φ]
        constructor
        · rintro ⟨h1, h2⟩
          have ha : ab.1 ≠ 0 := fun h0 ↦ by simp [h0] at h1
          have hb : ab.2 ≠ 0 := fun h0 ↦ by simp [h0, hu₂_ne.symm] at h2
          exact ⟨⟨ha, trivial⟩, ⟨hb, trivial⟩⟩
        · rintro ⟨⟨ha, _⟩, ⟨hb, _⟩⟩; simp [ha, hb]
      rw [hfilt, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Finset.card_univ,
        ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_sub hp₁_pr.pos, Nat.cast_sub hp₂_pr.pos,
        Nat.cast_one]
    have h10_01_ne : (1 : ZMod p₁) ≠ 0 := one_ne_zero
    have h01_02_ne : (1 : ZMod p₂) ≠ 0 := one_ne_zero
    have hsupp_σ : ∀ c₀ : ZMod p₁ × ZMod p₂,
        c₀ ≠ (0, 0) → c₀ ≠ (1, 0) → c₀ ≠ (0, 1) → c₀ ≠ (1, u₂) →
          σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} = 0 := by
      intro c₀ h00 h10 h01 h1u
      rw [hσ_mod]
      have hfilt : prodZ.filter (fun ab : ZMod p₁ × ZMod p₂ ↦ φ ab = c₀) = ∅ := by
        ext ab
        simp only [prodZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hEq
        by_cases ha : ab.1 = 0 <;> by_cases hb : ab.2 = 0
        · apply h00; rw [← hEq]; simp [φ, ha, hb]
        · apply h01; rw [← hEq]; simp [φ, ha, hb]
        · apply h10; rw [← hEq]; simp [φ, ha, hb]
        · apply h1u; rw [← hEq]; simp [φ, ha, hb]
      rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
    have hσ_sum4 : ∀ f0 : ZMod p₁ × ZMod p₂ → ℝ,
        (∑ c₀ : ZMod p₁ × ZMod p₂,
            σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} * f0 c₀) =
          (1 / (M : ℝ)) * f0 (0, 0) +
          (((p₁ : ℝ) - 1) / (M : ℝ)) * f0 (1, 0) +
          (((p₂ : ℝ) - 1) / (M : ℝ)) * f0 (0, 1) +
          ((((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) / (M : ℝ)) * f0 (1, u₂) := by
      intro f0
      let S4 : Finset (ZMod p₁ × ZMod p₂) := {(0, 0), (1, 0), (0, 1), (1, u₂)}
      have hn00_10 : ((0 : ZMod p₁), (0 : ZMod p₂)) ≠ (1, 0) := fun h ↦
        h10_01_ne (congrArg Prod.fst h).symm
      have hn00_01 : ((0 : ZMod p₁), (0 : ZMod p₂)) ≠ (0, 1) := fun h ↦
        h01_02_ne (congrArg Prod.snd h).symm
      have hn00_1u : ((0 : ZMod p₁), (0 : ZMod p₂)) ≠ (1, u₂) := fun h ↦
        h10_01_ne (congrArg Prod.fst h).symm
      have hn10_01 : ((1 : ZMod p₁), (0 : ZMod p₂)) ≠ (0, 1) := fun h ↦
        h10_01_ne (congrArg Prod.fst h)
      have hn10_1u : ((1 : ZMod p₁), (0 : ZMod p₂)) ≠ (1, u₂) := fun h ↦
        hu₂_ne (congrArg Prod.snd h).symm
      have hn01_1u : ((0 : ZMod p₁), (1 : ZMod p₂)) ≠ (1, u₂) := fun h ↦
        h10_01_ne (congrArg Prod.fst h).symm
      rw [← Finset.sum_subset (Finset.subset_univ S4) (fun c₀ _ hc₀ ↦ by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hc₀
        rw [hsupp_σ c₀ hc₀.1 hc₀.2.1 hc₀.2.2.1 hc₀.2.2.2, zero_mul])]
      dsimp only [S4]
      rw [Finset.sum_insert (by simp [hn00_10, hn00_01, hn00_1u]),
        Finset.sum_insert (by simp [hn10_01, hn10_1u]),
        Finset.sum_insert (by simp [hn01_1u]),
        Finset.sum_singleton, hσ_00, hσ_10, hσ_01, hσ_1u]
      ring
    have hσ_sum4_mul : ∀ (u₁ : ZMod p₁ → ℝ) (u₂' : ZMod p₂ → ℝ),
        (∑ c₀ : ZMod p₁ × ZMod p₂,
            σ.real {z : ℤ | (z : ZMod p₁) = c₀.1 ∧ (z : ZMod p₂) = c₀.2} *
              u₁ c₀.1 * u₂' c₀.2) =
          (1 / (M : ℝ)) * (u₁ 0 * u₂' 0) +
          (((p₁ : ℝ) - 1) / (M : ℝ)) * (u₁ 1 * u₂' 0) +
          (((p₂ : ℝ) - 1) / (M : ℝ)) * (u₁ 0 * u₂' 1) +
          ((((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) / (M : ℝ)) * (u₁ 1 * u₂' u₂) := fun u₁ u₂' ↦ by
      simp_rw [mul_assoc]
      exact hσ_sum4 fun c₀ ↦ u₁ c₀.1 * u₂' c₀.2
    let μ₁ : (ZMod p₁)[X] → ℝ := fun g ↦ (UniqueFactorizationMonoid.moebius g : ℝ)
    let μ₂ : (ZMod p₂)[X] → ℝ := fun g ↦ (UniqueFactorizationMonoid.moebius g : ℝ)
    let η₁ : (ZMod p₁)[X] → ℝ := fun g ↦
      1 + if UniqueFactorizationMonoid.moebius g = 0 then (1 : ℝ) else 0
    let η₂ : (ZMod p₂)[X] → ℝ := fun g ↦
      1 + if UniqueFactorizationMonoid.moebius g = 0 then (1 : ℝ) else 0
    have hm₁_sum : ∀ c : ZMod p₁,
        ∑ b : ZMod p₁, μ₁ (X ^ 2 + C b * X + C c) = if c = 0 then (p₁ : ℝ) - 1 else -1 :=
      sum_zmod_quad_moebius (by omega)
    have hm₂_sum : ∀ c : ZMod p₂,
        ∑ b : ZMod p₂, μ₂ (X ^ 2 + C b * X + C c) = if c = 0 then (p₂ : ℝ) - 1 else -1 :=
      sum_zmod_quad_moebius (by omega)
    have hm₁_tot : ∑ c : ZMod p₁, ∑ b : ZMod p₁, μ₁ (X ^ 2 + C b * X + C c) = 0 := by
      simp_rw [hm₁_sum, Finset.sum_ite, Finset.sum_const]
      have hf0 : (Finset.univ.filter fun c : ZMod p₁ ↦ c = 0) = {0} := by ext c; simp
      have hfne : (Finset.univ.filter fun c : ZMod p₁ ↦ ¬c = 0) = Finset.univ.erase 0 := by
        ext c; simp
      rw [hf0, hfne, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_one,
        Nat.cast_sub hp₁_pr.pos, Nat.cast_one]; ring
    have hm₂_tot : ∑ c : ZMod p₂, ∑ b : ZMod p₂, μ₂ (X ^ 2 + C b * X + C c) = 0 := by
      simp_rw [hm₂_sum, Finset.sum_ite, Finset.sum_const]
      have hf0 : (Finset.univ.filter fun c : ZMod p₂ ↦ c = 0) = {0} := by ext c; simp
      have hfne : (Finset.univ.filter fun c : ZMod p₂ ↦ ¬c = 0) = Finset.univ.erase 0 := by
        ext c; simp
      rw [hf0, hfne, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_one,
        Nat.cast_sub hp₂_pr.pos, Nat.cast_one]; ring
    have hη₁_sum : ∀ c : ZMod p₁,
        ∑ b : ZMod p₁, η₁ (X ^ 2 + C b * X + C c) =
          (p₁ : ℝ) + if c = 0 then 1 else if IsSquare c then 2 else 0 := fun c ↦ by
      simp only [η₁, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, sum_zmod_quad_nonSqFreeInd (by omega) c]
    have hη₂_sum : ∀ c : ZMod p₂,
        ∑ b : ZMod p₂, η₂ (X ^ 2 + C b * X + C c) =
          (p₂ : ℝ) + if c = 0 then 1 else if IsSquare c then 2 else 0 := fun c ↦ by
      simp only [η₂, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, sum_zmod_quad_nonSqFreeInd (by omega) c]
    let Q₁ : Finset P := {r₁}
    let Q₂ : Finset P := {r₂}
    have hQ12 : Q₁ ≠ Q₂ := fun h ↦ hr12 <| by
      have hm := (Finset.ext_iff.mp h r₁).mp (Finset.mem_singleton_self r₁)
      exact Finset.mem_singleton.mp hm
    have hQ1U : Q₁ ≠ Finset.univ := fun h ↦ hr12 <| by
      have hm := (Finset.ext_iff.mp h r₂).mpr (Finset.mem_univ r₂)
      exact (Finset.mem_singleton.mp hm).symm
    have hQ2U : Q₂ ≠ Finset.univ := fun h ↦ hr12 <| by
      have hm := (Finset.ext_iff.mp h r₁).mpr (Finset.mem_univ r₁)
      exact Finset.mem_singleton.mp hm
    have herase_eq : (Finset.univ : Finset (Finset P)).erase ∅ = {Q₁, Q₂, Finset.univ} := by
      ext Q
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hQ
        have hne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ
        by_cases h1 : r₁ ∈ Q <;> by_cases h2 : r₂ ∈ Q
        · right; right; ext p
          simp only [Finset.mem_univ, iff_true]
          rcases Finset.mem_insert.mp (hP_univ ▸ Finset.mem_univ p) with rfl | h'
          · exact h1
          · rw [Finset.mem_singleton.mp h']; exact h2
        · left; ext p; simp only [Q₁, Finset.mem_singleton]
          refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ h1⟩
          rcases Finset.mem_insert.mp (hP_univ ▸ Finset.mem_univ p) with rfl | h'
          · rfl
          · exact absurd ((Finset.mem_singleton.mp h') ▸ hp) h2
        · right; left; ext p; simp only [Q₂, Finset.mem_singleton]
          refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ h2⟩
          rcases Finset.mem_insert.mp (hP_univ ▸ Finset.mem_univ p) with rfl | h'
          · exact absurd hp h1
          · exact Finset.mem_singleton.mp h'
        · exfalso; obtain ⟨p, hp⟩ := hne
          rcases Finset.mem_insert.mp (hP_univ ▸ Finset.mem_univ p) with rfl | h'
          · exact h1 hp
          · exact h2 ((Finset.mem_singleton.mp h') ▸ hp)
      · rintro (rfl | rfl | rfl)
        · exact Finset.singleton_ne_empty r₁
        · exact Finset.singleton_ne_empty r₂
        · exact Finset.Nonempty.ne_empty ⟨r₁, Finset.mem_univ r₁⟩
    have hE_Q1 : pushforwardExpect μ f P 2 (multiMoebius Q₁) = 0 := by
      let one₂ : (ZMod p₂)[X] → ℝ := fun _ ↦ 1
      have hfun : multiMoebius Q₁ = fun F ↦ μ₁ (F r₁) * one₂ (F r₂) := by
        funext F; rw [multiMoebius_singleton]; dsimp only [one₂]; rw [mul_one]
      rw [hfun, hexp_eval μ₁ one₂, hm₁_tot]
      simp only [zero_mul, mul_zero, zero_add]
      rw [hσ_sum4_mul (fun c₁ ↦ ∑ b₁ : ZMod p₁, μ₁ (X ^ 2 + C b₁ * X + C c₁))
        (fun c₂ ↦ ∑ b₂ : ZMod p₂, one₂ (X ^ 2 + C b₂ * X + C c₂))]
      simp only [hm₁_sum, one₂, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, ↓reduceIte, h10_01_ne]; ring
    have hE_Q2 : pushforwardExpect μ f P 2 (multiMoebius Q₂) = 0 := by
      let one₁ : (ZMod p₁)[X] → ℝ := fun _ ↦ 1
      have hfun : multiMoebius Q₂ = fun F ↦ one₁ (F r₁) * μ₂ (F r₂) := by
        funext F; rw [multiMoebius_singleton]; dsimp only [one₁]; rw [one_mul]
      rw [hfun, hexp_eval one₁ μ₂, hm₂_tot]
      simp only [mul_zero, zero_add]
      rw [hσ_sum4_mul (fun c₁ ↦ ∑ b₁ : ZMod p₁, one₁ (X ^ 2 + C b₁ * X + C c₁))
        (fun c₂ ↦ ∑ b₂ : ZMod p₂, μ₂ (X ^ 2 + C b₂ * X + C c₂))]
      simp only [hm₂_sum, one₁, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, ↓reduceIte, h01_02_ne, hu₂_ne]; ring
    have hE_U : pushforwardExpect μ f P 2 (multiMoebius (Finset.univ : Finset P)) = 0 := by
      have hfun : multiMoebius (Finset.univ : Finset P) = fun F ↦ μ₁ (F r₁) * μ₂ (F r₂) := by
        funext F; rw [multiMoebius_def, hP_univ, Finset.prod_pair hr12]
      rw [hfun, hexp_eval, hm₁_tot]
      simp only [zero_mul, mul_zero, zero_add]
      rw [hσ_sum4_mul (fun c₁ ↦ ∑ b₁ : ZMod p₁, μ₁ (X ^ 2 + C b₁ * X + C c₁))
        (fun c₂ ↦ ∑ b₂ : ZMod p₂, μ₂ (X ^ 2 + C b₂ * X + C c₂))]
      simp only [hm₁_sum, hm₂_sum, ↓reduceIte, h10_01_ne, h01_02_ne, hu₂_ne]; ring
    have hQ1_not : Q₁ ∉ ({Q₂, Finset.univ} : Finset (Finset P)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hQ12, hQ1U⟩
    have hQ2_not : Q₂ ∉ ({Finset.univ} : Finset (Finset P)) := by
      simp only [Finset.mem_singleton]; exact hQ2U
    have hlhs : ∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
        ((2 : ℝ) ^ Q.card)⁻¹ * |pushforwardExpect μ f P 2 (multiMoebius Q)| = 0 := by
      rw [herase_eq, Finset.sum_insert hQ1_not, Finset.sum_insert hQ2_not, Finset.sum_singleton,
        hE_Q1, hE_Q2, hE_U]; norm_num
    have hQ1c : Q₁ᶜ = Q₂ := by
      ext p; simp only [Finset.mem_compl, Q₁, Q₂, Finset.mem_singleton]
      rcases Finset.mem_insert.mp (hP_univ ▸ Finset.mem_univ p) with rfl | h'
      · simp [hr12]
      · simp [Finset.mem_singleton.mp h', hr12.symm]
    have hQ2c : Q₂ᶜ = Q₁ := by
      ext p; simp only [Finset.mem_compl, Q₁, Q₂, Finset.mem_singleton]
      rcases Finset.mem_insert.mp (hP_univ ▸ Finset.mem_univ p) with rfl | h'
      · simp [hr12]
      · simp [Finset.mem_singleton.mp h', hr12.symm]
    have hpow_Q2 : Q₂.powerset = {∅, Q₂} := by
      ext R; simp only [Finset.mem_powerset, Q₂, Finset.subset_singleton_iff, Finset.mem_insert,
        Finset.mem_singleton]
    have hpow_Q1 : Q₁.powerset = {∅, Q₁} := by
      ext R; simp only [Finset.mem_powerset, Q₁, Finset.subset_singleton_iff, Finset.mem_insert,
        Finset.mem_singleton]
    have hS_Q1 : pushforwardExpect μ f P 2
        (fun F ↦ multiMoebius Q₁ F * ∑ R ∈ Q₁ᶜ.powerset, multiNonSqFreeInd R F) =
          ((2 : ℝ) * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) / ((p₁ : ℝ) ^ 3 * (p₂ : ℝ) ^ 3) := by
      have hfun : (fun F ↦ multiMoebius Q₁ F * ∑ R ∈ Q₁ᶜ.powerset, multiNonSqFreeInd R F) =
          fun F ↦ μ₁ (F r₁) * η₂ (F r₂) := by
        funext F
        rw [hQ1c, hpow_Q2, Finset.sum_pair (Finset.singleton_ne_empty r₂).symm,
          multiNonSqFreeInd_empty, multiNonSqFreeInd_singleton, multiMoebius_singleton]
      rw [hfun, hexp_eval, hm₁_tot]
      simp only [zero_mul, mul_zero, zero_add]
      rw [hσ_sum4_mul (fun c₁ ↦ ∑ b₁ : ZMod p₁, μ₁ (X ^ 2 + C b₁ * X + C c₁))
        (fun c₂ ↦ ∑ b₂ : ZMod p₂, η₂ (X ^ 2 + C b₂ * X + C c₂))]
      simp only [hm₁_sum, hη₂_sum, ↓reduceIte, h10_01_ne, h01_02_ne, hu₂_ne, IsSquare.one, hu₂]
      have hM_eq : (M : ℝ) = (p₁ : ℝ) * (p₂ : ℝ) := by dsimp only [M]; push_cast; rfl
      rw [hM_eq]
      have hp1ne : (p₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₁_pr.ne_zero
      have hp2ne : (p₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂_pr.ne_zero
      field_simp [hp1ne, hp2ne]; ring
    have hS_Q2 : pushforwardExpect μ f P 2
        (fun F ↦ multiMoebius Q₂ F * ∑ R ∈ Q₂ᶜ.powerset, multiNonSqFreeInd R F) = 0 := by
      have hfun : (fun F ↦ multiMoebius Q₂ F * ∑ R ∈ Q₂ᶜ.powerset, multiNonSqFreeInd R F) =
          fun F ↦ η₁ (F r₁) * μ₂ (F r₂) := by
        funext F
        rw [hQ2c, hpow_Q1, Finset.sum_pair (Finset.singleton_ne_empty r₁).symm,
          multiNonSqFreeInd_empty, multiNonSqFreeInd_singleton, multiMoebius_singleton]; ring
      rw [hfun, hexp_eval, hm₂_tot]
      simp only [mul_zero, zero_add]
      rw [hσ_sum4_mul (fun c₁ ↦ ∑ b₁ : ZMod p₁, η₁ (X ^ 2 + C b₁ * X + C c₁))
        (fun c₂ ↦ ∑ b₂ : ZMod p₂, μ₂ (X ^ 2 + C b₂ * X + C c₂))]
      simp only [hη₁_sum, hm₂_sum, ↓reduceIte, h10_01_ne, h01_02_ne, hu₂_ne, IsSquare.one]; ring
    have hS_U : pushforwardExpect μ f P 2
        (fun F ↦ multiMoebius (Finset.univ : Finset P) F *
          ∑ R ∈ (Finset.univ : Finset P)ᶜ.powerset, multiNonSqFreeInd R F) = 0 := by
      have heq0 : (fun F : ∀ p : P, (ZMod (p.1 : ℕ))[X] ↦
          multiMoebius (Finset.univ : Finset P) F *
            ∑ R ∈ (Finset.univ : Finset P)ᶜ.powerset, multiNonSqFreeInd R F) =
          multiMoebius Finset.univ := by
        funext F
        rw [Finset.compl_univ, Finset.powerset_empty, Finset.sum_singleton,
          multiNonSqFreeInd_empty, mul_one]
      rw [heq0, hE_U]
    have hpos : 0 < ((2 : ℝ) ^ P.card)⁻¹ *
        |∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
          (-1 : ℝ) ^ (2 * Q.card) *
            pushforwardExpect μ f P 2
              (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)| := by
      rw [hP_card, herase_eq, Finset.sum_insert hQ1_not, Finset.sum_insert hQ2_not,
        Finset.sum_singleton, hS_Q1, hS_Q2, hS_U]
      have hcard1 : Q₁.card = 1 := Finset.card_singleton r₁
      have hcard2 : Q₂.card = 1 := Finset.card_singleton r₂
      have hcardU : (Finset.univ : Finset P).card = 2 := by
        rw [Finset.card_univ, Fintype.card_coe]; exact hP_card
      rw [hcard1, hcard2, hcardU]
      have hp1_gt1 : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : 1 < p₁)
      have hp2_gt1 : (1 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (by omega : 1 < p₂)
      have hval : 0 < ((2 : ℝ) * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) /
          ((p₁ : ℝ) ^ 3 * (p₂ : ℝ) ^ 3) := by positivity
      have hsign : (-1 : ℝ) ^ (2 * 1) *
            (((2 : ℝ) * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) / ((p₁ : ℝ) ^ 3 * (p₂ : ℝ) ^ 3)) +
          ((-1 : ℝ) ^ (2 * 1) * 0 + (-1 : ℝ) ^ (2 * 2) * 0) =
          ((2 : ℝ) * ((p₁ : ℝ) - 1) * ((p₂ : ℝ) - 1)) / ((p₁ : ℝ) ^ 3 * (p₂ : ℝ) ^ 3) := by
        norm_num
      rw [hsign, abs_of_pos hval]
      positivity
    linarith

end CounterexampleBdS

end Papers.arxiv_2404_13559
