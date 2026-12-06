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

public import Papers.arxiv_2404_13559.MultiPrimeFourier
public import Papers.arxiv_2404_13559.SquarefreeIndicator
public import Papers.arxiv_2404_13559.UniformBoxGalois

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Probability.Distributions.Uniform
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Statement Discrepancies and Intended-Domain Witnesses for `arXiv:2404.13559`

This module formalizes compiling counterexamples on genuine probability spaces and finite fields
(proved under standard Lean axioms) for three statement discrepancies in the compiled preprint
`arXiv:2404.13559` (*Full Galois groups of polynomials with slowly growing coefficients*), together
with joint intended-domain non-vacuity witnesses:

1. **Theorem 2.2 at degree `n = 1`**:
   `counterexample_thm_mu_exp_sum_deg_one` and `not_thm_mu_exp_sum_all_pos_deg` show that the
   Möbius exponential-sum bound `‖moebiusFourier F n ξ‖ ≤ |F|^((3/4 + ε) n)` fails at `n = 1`
   (`ξ = 0`) for every `ε < 1/4` and arbitrarily large prime fields `ZMod p`, because every monic
   linear polynomial is irreducible (`‖moebiusFourier F 1 0‖ = |F|`).
2. **Proposition 2.1 at degree `n = 1`**:
   `counterexample_prop_general_result_deg_one` constructs for every threshold `C : ℝ` a three-prime
   set `P` with `min P ≥ C`, an infinite product probability space `(ℕ → ℤ, μ)` with i.i.d. uniform
   integer coefficients on `(0, ∏ p ∈ P, p] ∩ ℤ`, and `ω(p) = 100` satisfying all three hypotheses
   of Proposition 2.1 at `α = 2`, `γ = 1`, `c = 1/8`, `n = 1`, while `μ.real {IsSquare discr} = 1`
   strictly exceeds the stated upper bound.
3. **Proposition 2.3 — three independent missing hypotheses**:
   - **Characteristic `2`** (`counterexample_prop_result_over_Fq_char_two`): over
     `GaloisField 2 k` with `2^k ≥ max C 2^16` at degree `n = 2`, every polynomial has square
     discriminant (`|ℙ(discr = □) - 1/2| = 1/2`) while both conditions hold (even with absolute
     value in Condition 2).
   - **Degree `n = 1` in odd characteristic** (`counterexample_prop_result_over_Fq_deg_one`): over
     `ZMod p` for arbitrarily large odd primes `p`, degree-`1` monic polynomials always have
     discriminant `1 = 1^2`, violating the conclusion while satisfying both conditions (even with
     absolute value).
   - **Missing absolute value in Condition 2** (`counterexample_prop_result_over_Fq_missing_abs`):
     over `ZMod p` for arbitrarily large odd primes `p` at degree `n = 2p ≥ 2`, taking
     `ζ_0 = ζ_1 = 0` almost surely and `ζ_2, …, ζ_{n-1}` i.i.d. uniform on `ZMod p` forces
     `X^2 ∣ f` almost surely, so Condition 1 holds (`L¹` Fourier norm `p^2 ≤ 2^(2p)`), literal
     Condition 2 without absolute value equals `-1 ≤ 100⁻¹`, yet `ℙ(discr = □) = 1`, violating the
     conclusion.
4. **Joint intended-domain non-vacuity witnesses**:
   `intended_domain_uniform_box_witness` and `intended_domain_slow_growth_witness` realize the exact
   symmetric box `[-L, L] ∩ ℤ` on `ℕ → ℤ` via `Measure.infinitePi` for all `n ≥ 9`, `L ≥ 1`, and
   verify joint satisfaction of the slow-growth regime inequalities (`n > 8`,
   `33730 ≤ 2 L + 1 < n ^ 7`, `L + 1 ≤ (1/2) exp(n^(1/3))`).

## Main declarations

* `Papers.arxiv_2404_13559.counterexample_thm_mu_exp_sum_deg_one`,
  `Papers.arxiv_2404_13559.not_thm_mu_exp_sum_all_pos_deg`.
* `Papers.arxiv_2404_13559.counterexample_prop_general_result_deg_one`.
* `Papers.arxiv_2404_13559.counterexample_prop_result_over_Fq_char_two`,
  `Papers.arxiv_2404_13559.counterexample_prop_result_over_Fq_deg_one`,
  `Papers.arxiv_2404_13559.counterexample_prop_result_over_Fq_missing_abs`.
* `Papers.arxiv_2404_13559.intended_domain_uniform_box_witness`,
  `Papers.arxiv_2404_13559.intended_domain_slow_growth_witness`.

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Theorem 2.2: `counterexample_thm_mu_exp_sum_deg_one`,
  `not_thm_mu_exp_sum_all_pos_deg`.
* Proposition 2.1:
  `counterexample_prop_general_result_deg_one`.
* Proposition 2.3:
  `counterexample_prop_result_over_Fq_char_two`,
  `counterexample_prop_result_over_Fq_deg_one`,
  `counterexample_prop_result_over_Fq_missing_abs`.
* Theorems 1.1, 1.2, and 4.1: `intended_domain_uniform_box_witness`,
  `intended_domain_slow_growth_witness`.

## Formalization Notes

Documents and formally witnesses three statement discrepancies in `arXiv:2404.13559`:
(1) Theorem 2.2 omits `n ≥ 2`; (2) Proposition 2.1 omits `n ≥ 2`;
(3) Proposition 2.3 omits odd characteristic (`ringChar F ≠ 2`), `n ≥ 2`, and the absolute value
bars around the square-divisor sum in Condition 2.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal Polynomial

namespace Papers.arxiv_2404_13559

/-! ### Private Helpers -/

section Helpers

private lemma discr_monicOfCoeffs_one {R : Type*} [CommRing R] (c : ℕ → R) :
    (monicOfCoeffs 1 c).discr = 1 := by
  have h : monicOfCoeffs 1 c = X ^ 1 - C (-c 0) := by
    rw [monicOfCoeffs_def]
    simp [sub_eq_add_neg]
  rw [h, discr_X_pow_sub_C]
  simp

private lemma isProbabilityMeasure_uniformOfFinset_univ {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  constructor
  simp [Measure.uniformOfFinset, Finset.sum_const, nsmul_eq_mul,
    ENNReal.mul_inv_cancel, Fintype.card_ne_zero]

private lemma isProbabilityMeasure_infinitePi_of {F : Type} [MeasurableSpace F]
    (ν : ℕ → Measure F) [∀ k, IsProbabilityMeasure (ν k)] :
    IsProbabilityMeasure (Measure.infinitePi ν) := inferInstance

private lemma iIndepFun_infinitePi_eval {F : Type} [MeasurableSpace F]
    (ν : ℕ → Measure F) [∀ k, IsProbabilityMeasure (ν k)] :
    iIndepFun (fun k (ω : ℕ → F) ↦ ω k) (Measure.infinitePi ν) :=
  iIndepFun_infinitePi (P := ν) (X := fun _ (x : F) ↦ x) (fun _ ↦ measurable_id)

private lemma monicOfCoeffs_eq_iff_mem_pi {F : Type*} [Field F] [Finite F] {n : ℕ}
    {G : F[X]} (hG : G ∈ monicPolysOfNatDegree F n) (ω : ℕ → F) :
    monicOfCoeffs n (fun k ↦ ω k) = G ↔
      ω ∈ (Finset.range n : Set ℕ).pi (fun k ↦ {G.coeff k}) := by
  obtain ⟨hGm, hGdeg⟩ := (mem_monicPolysOfNatDegree n).mp hG
  simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_singleton_iff]
  constructor
  · intro hEq k hk
    have hc := congrArg (fun p : F[X] ↦ p.coeff k) hEq
    simpa [coeff_monicOfCoeffs, hk] using hc
  · intro hcoeff
    ext m
    rw [coeff_monicOfCoeffs]
    split_ifs with hlt heq
    · exact hcoeff m hlt
    · subst heq
      have hlc : G.coeff m = 1 := by rw [← hGdeg]; exact hGm.leadingCoeff
      exact hlc.symm
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma fieldPushforwardProb_infinitePi_monicOfCoeffs {F : Type} [Field F] [Finite F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] (ν : ℕ → Measure F)
    [hν : ∀ k, IsProbabilityMeasure (ν k)] {n : ℕ} {G : F[X]}
    (hG : G ∈ monicPolysOfNatDegree F n) :
    fieldPushforwardProb (Measure.infinitePi ν) (fun ω ↦ monicOfCoeffs n (fun k ↦ ω k)) G =
      ∏ k ∈ Finset.range n, (ν k {G.coeff k}).toReal := by
  rw [fieldPushforwardProb_def, measureReal_def]
  have hset : {ω : ℕ → F | monicOfCoeffs n (fun k ↦ ω k) = G} =
      (Finset.range n : Set ℕ).pi (fun k ↦ {G.coeff k}) := by
    ext ω
    exact monicOfCoeffs_eq_iff_mem_pi hG ω
  rw [hset, @Measure.infinitePi_pi _ _ _ ν hν _ _ (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_prod]

private lemma measurableSet_infinitePi_monicOfCoeffs_eq {F : Type} [Field F] [Finite F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] {n : ℕ} {G : F[X]}
    (hG : G ∈ monicPolysOfNatDegree F n) :
    MeasurableSet {ω : ℕ → F | monicOfCoeffs n (fun k ↦ ω k) = G} := by
  have hset : {ω : ℕ → F | monicOfCoeffs n (fun k ↦ ω k) = G} =
      (Finset.range n : Set ℕ).pi (fun k ↦ {G.coeff k}) := by
    ext ω
    exact monicOfCoeffs_eq_iff_mem_pi hG ω
  rw [hset]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

private lemma monicFourier_eq_sum_polyToLaurentInf {F : Type*} [Field F] [Finite F]
    (n : ℕ) (η : F[X] → ℂ) (ξ : LaurentSeries F) :
    monicFourier n η ξ =
      ∑ H ∈ monicPolysOfNatDegree F n,
        η H * LaurentSeries.ffAddChar (ξ * LaurentSeries.polyToLaurentInf F H) := by
  rw [monicFourier_eq_sum_toLaurentInf]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [LaurentSeries.polyToLaurentInf_eq_toLaurentInf]

private lemma monicFourier_const_shiftPoly {F : Type*} [Field F] [Finite F]
    {n : ℕ} (c : ℂ) {G : F[X]} (hG : G ∈ monicPolysOfNatDegree F n) [Decidable (G = X ^ n)] :
    monicFourier n (fun _ ↦ c) (LaurentSeries.shiftPoly n G) =
      if G = X ^ n then c * (Nat.card F : ℂ) ^ n else 0 := by
  rw [monicFourier_eq_sum_polyToLaurentInf, ← Finset.mul_sum,
    sum_monicPolysOfNatDegree_ffAddChar_shiftPoly_of_mem hG]
  split_ifs <;> simp

private lemma l1_norm_uniform_field_eq_one {F : Type} [Field F] [Fintype F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F] (n : ℕ) :
    let ν : ℕ → Measure F := fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset F)
    ∑ G ∈ monicPolysOfNatDegree F n,
      ‖monicFourier n (fun H ↦
        (fieldPushforwardProb (Measure.infinitePi ν)
          (fun ω ↦ monicOfCoeffs n (fun k ↦ ω k)) H : ℂ))
        (LaurentSeries.shiftPoly n G)‖ ^ (1 : ℝ) = 1 := by
  classical
  intro ν
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) :=
    fun _ ↦ isProbabilityMeasure_uniformOfFinset_univ
  have hprob : ∀ H ∈ monicPolysOfNatDegree F n,
      (fieldPushforwardProb (Measure.infinitePi ν)
        (fun ω ↦ monicOfCoeffs n (fun k ↦ ω k)) H : ℂ) =
        ((Nat.card F : ℂ) ^ n)⁻¹ := by
    intro H hH
    rw [@fieldPushforwardProb_infinitePi_monicOfCoeffs F _ _ _ _ ν hν_prob n H hH]
    have hcard : (Finset.univ : Finset F).card = Nat.card F := by
      rw [Finset.card_univ, Nat.card_eq_fintype_card]
    have hterm : ∀ k ∈ Finset.range n, (ν k {H.coeff k}).toReal = (Nat.card F : ℝ)⁻¹ := by
      intro k _
      simp [ν, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), hcard]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range, ← inv_pow]
    push_cast
    rfl
  have hfourier : ∀ G ∈ monicPolysOfNatDegree F n,
      monicFourier n (fun H ↦
        (fieldPushforwardProb (Measure.infinitePi ν)
          (fun ω ↦ monicOfCoeffs n (fun k ↦ ω k)) H : ℂ))
        (LaurentSeries.shiftPoly n G) =
        if G = X ^ n then (1 : ℂ) else 0 := by
    intro G hG
    have heq :
        monicFourier n (fun H ↦
          (fieldPushforwardProb (Measure.infinitePi ν)
            (fun ω ↦ monicOfCoeffs n (fun k ↦ ω k)) H : ℂ))
          (LaurentSeries.shiftPoly n G) =
        monicFourier n (fun _ ↦ ((Nat.card F : ℂ) ^ n)⁻¹) (LaurentSeries.shiftPoly n G) := by
      rw [monicFourier_eq_sum_polyToLaurentInf, monicFourier_eq_sum_polyToLaurentInf]
      exact Finset.sum_congr rfl fun H hH ↦ by rw [hprob H hH]
    rw [heq, monicFourier_const_shiftPoly _ hG]
    have hqne : ((Nat.card F : ℂ) ^ n) ≠ 0 :=
      pow_ne_zero n (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    split_ifs
    · exact inv_mul_cancel₀ hqne
    · rfl
  have hXn_mem : (X ^ n : F[X]) ∈ monicPolysOfNatDegree F n := by
    rw [mem_monicPolysOfNatDegree]
    exact ⟨monic_X_pow n, natDegree_X_pow n⟩
  have hsum :
      ∑ G ∈ monicPolysOfNatDegree F n,
        ‖monicFourier n (fun H ↦
          (fieldPushforwardProb (Measure.infinitePi ν)
            (fun ω ↦ monicOfCoeffs n (fun k ↦ ω k)) H : ℂ))
          (LaurentSeries.shiftPoly n G)‖ ^ (1 : ℝ) =
      ∑ G ∈ monicPolysOfNatDegree F n, if G = X ^ n then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    rw [hfourier G hG, Real.rpow_one]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq' (monicPolysOfNatDegree F n) (X ^ n), ite_eq_left hXn_mem]

private lemma card_Ioc_filter_multiMod_eq_one (P : Finset Nat.Primes)
    (a : ∀ p : P, ZMod (p.1 : ℕ)) :
    let L : ℕ := ∏ p ∈ P, (p : ℕ)
    ((Finset.Ioc (0 : ℤ) (L : ℤ)).filter
      (fun k ↦ ∀ p : P, (k : ZMod (p.1 : ℕ)) = a p)).card = 1 := by
  classical
  intro L
  let φ : {k : ℤ // k ∈ Finset.Ioc (0 : ℤ) (L : ℤ)} → (∀ p : P, ZMod (p.1 : ℕ)) :=
    fun k p ↦ (k.1 : ZMod (p.1 : ℕ))
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ hEq
    apply Subtype.ext
    have hdvd_each : ∀ p ∈ P, ((p : ℕ) : ℤ) ∣ k₁.1 - k₂.1 := by
      intro p hp
      have hpEq : (k₁.1 : ZMod (p : ℕ)) = (k₂.1 : ZMod (p : ℕ)) :=
        congrFun hEq ⟨p, hp⟩
      have hsub : ((k₁.1 - k₂.1 : ℤ) : ZMod (p : ℕ)) = 0 := by
        push_cast
        exact sub_eq_zero.mpr hpEq
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k₁.1 - k₂.1) (p : ℕ)).mp hsub
    have hcop : (P : Set Nat.Primes).Pairwise
        (fun p q ↦ IsCoprime ((p : ℕ) : ℤ) ((q : ℕ) : ℤ)) := by
      intro p _ q _ hpq
      have hne : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Subtype.ext h)
      exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes p.2 q.2).mpr hne)
    have hdvd_prod : (∏ p ∈ P, ((p : ℕ) : ℤ)) ∣ k₁.1 - k₂.1 :=
      Finset.prod_dvd_of_coprime hcop hdvd_each
    have hL_eq : (∏ p ∈ P, ((p : ℕ) : ℤ)) = (L : ℤ) := by
      simp [L, Nat.cast_prod]
    rw [hL_eq] at hdvd_prod
    have hk₁ := Finset.mem_Ioc.mp k₁.2
    have hk₂ := Finset.mem_Ioc.mp k₂.2
    obtain ⟨m, hm⟩ := hdvd_prod
    have hm0 : m = 0 := by
      by_contra hmne
      rcases lt_or_gt_of_ne hmne with hneg | hpos
      · have : (L : ℤ) * m ≤ -(L : ℤ) := by nlinarith
        omega
      · have : (L : ℤ) ≤ (L : ℤ) * m := by nlinarith
        omega
    rw [hm0, mul_zero] at hm
    omega
  have hcard_dom : Fintype.card {k : ℤ // k ∈ Finset.Ioc (0 : ℤ) (L : ℤ)} = L := by
    rw [Fintype.card_coe, Int.card_Ioc]
    omega
  have hcard_cod : Fintype.card (∀ p : P, ZMod (p.1 : ℕ)) = L := by
    rw [Fintype.card_pi]
    have h1 : (∏ p : P, Fintype.card (ZMod (p.1 : ℕ))) = ∏ p : P, (p.1 : ℕ) :=
      Finset.prod_congr rfl fun p _ ↦ ZMod.card (p.1 : ℕ)
    rw [h1]
    exact Finset.prod_coe_sort P (fun p : Nat.Primes ↦ (p : ℕ))
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_dom.trans hcard_cod.symm⟩
  obtain ⟨k₀, hk₀⟩ := hφ_bij.2 a
  have hfilt :
      (Finset.Ioc (0 : ℤ) (L : ℤ)).filter (fun k ↦ ∀ p : P, (k : ZMod (p.1 : ℕ)) = a p) =
        {k₀.1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hkIoc, hka⟩
      have hEq : φ ⟨k, hkIoc⟩ = φ k₀ := by
        funext p
        rw [hk₀]
        exact hka p
      exact congrArg Subtype.val (hφ_inj hEq)
    · rintro rfl
      exact ⟨k₀.2, fun p ↦ congrFun hk₀ p⟩
  rw [hfilt, Finset.card_singleton]

private lemma X_sq_dvd_monicOfCoeffs_of_coeff_zero_one {F : Type*} [Field F] {n : ℕ}
    (hn : 2 ≤ n) {c : ℕ → F} (hc0 : c 0 = 0) (hc1 : c 1 = 0) :
    (X ^ 2 : F[X]) ∣ monicOfCoeffs n c := by
  refine ⟨monicOfCoeffs (n - 2) (fun j ↦ c (j + 2)), ?_⟩
  ext m
  rw [coeff_monicOfCoeffs, coeff_X_pow_mul']
  by_cases hm2 : 2 ≤ m
  · rw [ite_eq_left hm2, coeff_monicOfCoeffs]
    by_cases hlt : m < n
    · have hm2lt : m - 2 < n - 2 := by omega
      rw [ite_eq_left hlt, ite_eq_left hm2lt, show m - 2 + 2 = m by omega]
    · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ m - 2 < n - 2)]
      by_cases heq : m = n
      · rw [ite_eq_left heq, ite_eq_left (by omega : m - 2 = n - 2)]
      · rw [ite_eq_right heq, ite_eq_right (by omega : m - 2 ≠ n - 2)]
  · rw [ite_eq_right hm2, ite_eq_left (by omega : m < n)]
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact hc0
    · exact hc1

private lemma discr_eq_zero_of_X_sq_dvd_monic {F : Type*} [Field F] {f : F[X]}
    (hmon : f.Monic) (hdvd : (X ^ 2 : F[X]) ∣ f) : f.discr = 0 := by
  have hnsf : ¬ Squarefree f := by
    intro hsf
    exact not_isUnit_X (hsf X (by simpa [sq] using hdvd))
  have hnsep : ¬ f.Separable := fun hsep ↦ hnsf hsep.squarefree
  by_contra hne
  exact hnsep (hmon.discr_ne_zero_iff.mp hne)

private lemma dirac01_fieldPushforwardProb {p : ℕ} [Fact p.Prime] {n : ℕ} (hn2 : 2 ≤ n) :
    let ν : ℕ → Measure (ZMod p) := fun k ↦
      if k < 2 then Measure.dirac (0 : ZMod p)
      else Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))
    ∀ H ∈ monicPolysOfNatDegree (ZMod p) n,
      (fieldPushforwardProb (Measure.infinitePi ν)
        (fun ω' ↦ monicOfCoeffs n (fun k ↦ ω' k)) H : ℂ) =
        if H.coeff 0 = 0 ∧ H.coeff 1 = 0 then ((p : ℂ) ^ (n - 2))⁻¹ else 0 := by
  classical
  intro ν H hH
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ by
    dsimp only [ν]
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_uniformOfFinset_univ
  rw [@fieldPushforwardProb_infinitePi_monicOfCoeffs (ZMod p) _ _ _ _ ν hν_prob n H hH]
  have hcardF : (Finset.univ : Finset (ZMod p)).card = p := by
    rw [Finset.card_univ, ZMod.card]
  by_cases h01 : H.coeff 0 = 0 ∧ H.coeff 1 = 0
  · rw [ite_eq_left h01]
    have hsplit : Finset.range n = Finset.range 2 ∪ Finset.Ico 2 n := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hleft : ∏ k ∈ Finset.range 2, (ν k {H.coeff k}).toReal = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hk2 : k < 2 := Finset.mem_range.mp hk
      have hck : H.coeff k = 0 := by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact h01.1
        · exact h01.2
      dsimp only [ν]
      rw [ite_eq_left hk2, hck]
      simp
    have hright : ∏ k ∈ Finset.Ico 2 n, (ν k {H.coeff k}).toReal = ((p : ℝ) ^ (n - 2))⁻¹ := by
      have hterm : ∀ k ∈ Finset.Ico 2 n, (ν k {H.coeff k}).toReal = (p : ℝ)⁻¹ := by
        intro k hk
        have hnot2 : ¬ k < 2 := by have := (Finset.mem_Ico.mp hk).1; omega
        dsimp only [ν]
        rw [ite_eq_right hnot2,
          Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), hcardF,
          ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Ico, inv_pow]
    rw [hleft, one_mul, hright]
    push_cast
    rfl
  · rw [ite_eq_right h01]
    have hzero_fac : ∃ k ∈ Finset.range n, (ν k {H.coeff k}).toReal = 0 := by
      by_cases h0 : H.coeff 0 = 0
      · have h1 : H.coeff 1 ≠ 0 := fun h1 ↦ h01 ⟨h0, h1⟩
        refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [ν]
        rw [ite_eq_left (by omega : 1 < 2), Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [Set.indicator, Ne.symm h1]
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [ν]
        rw [ite_eq_left (by omega : 0 < 2), Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [Set.indicator, Ne.symm h0]
    obtain ⟨k₀, hk₀, hzero⟩ := hzero_fac
    rw [Finset.prod_eq_zero hk₀ hzero, Complex.ofReal_zero]

private lemma dirac01_fourier_eval {p : ℕ} [Fact p.Prime] {n : ℕ} (hn2 : 2 ≤ n)
    (G : (ZMod p)[X]) :
    let ν : ℕ → Measure (ZMod p) := fun k ↦
      if k < 2 then Measure.dirac (0 : ZMod p)
      else Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))
    monicFourier n
      (fun H ↦ (fieldPushforwardProb (Measure.infinitePi ν)
        (fun ω' ↦ monicOfCoeffs n (fun k ↦ ω' k)) H : ℂ))
      (LaurentSeries.shiftPoly n G) =
      if ∀ m < n - 2, G.coeff m = 0 then (1 : ℂ) else 0 := by
  classical
  intro ν
  have hprob := dirac01_fieldPushforwardProb (p := p) hn2
  rw [monicFourier_eq_sum_polyToLaurentInf]
  have hfilt_sum :
      ∑ H ∈ monicPolysOfNatDegree (ZMod p) n,
        (fieldPushforwardProb (Measure.infinitePi ν)
          (fun ω' ↦ monicOfCoeffs n (fun k ↦ ω' k)) H : ℂ) *
          LaurentSeries.ffAddChar
            (LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf (ZMod p) H) =
      ((p : ℂ) ^ (n - 2))⁻¹ *
        ∑ H ∈ (monicPolysOfNatDegree (ZMod p) n).filter
            (fun H ↦ H.coeff 0 = 0 ∧ H.coeff 1 = 0),
          LaurentSeries.ffAddChar
            (LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf (ZMod p) H) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun H hH ↦ ?_
    rw [hprob H hH]
    split_ifs <;> simp
  rw [hfilt_sum]
  let eH : {H : (ZMod p)[X] // H ∈ (monicPolysOfNatDegree (ZMod p) n).filter
      (fun H ↦ H.coeff 0 = 0 ∧ H.coeff 1 = 0)} ≃ (Fin (n - 2) → ZMod p) :=
    { toFun := fun H j ↦ H.1.coeff (j.1 + 2)
      invFun := fun v ↦
        ⟨monicOfCoeffs n (fun k ↦ if h : 2 ≤ k ∧ k < n then v ⟨k - 2, by omega⟩ else 0), by
          rw [Finset.mem_filter, mem_monicPolysOfNatDegree]
          refine ⟨⟨monicOfCoeffs_monic n _, natDegree_monicOfCoeffs n _⟩, ?_, ?_⟩
          · simp [coeff_monicOfCoeffs, show 0 < n by omega]
          · simp [coeff_monicOfCoeffs, show 1 < n by omega]⟩
      left_inv := fun H ↦ Subtype.ext <| by
        obtain ⟨hHm, hH01⟩ := Finset.mem_filter.mp H.2
        obtain ⟨hHmon, hHdeg⟩ := (mem_monicPolysOfNatDegree n).mp hHm
        ext m
        rw [coeff_monicOfCoeffs]
        split_ifs with hlt h2 heq
        · dsimp only
          rw [show m - 2 + 2 = m by omega]
        · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
          · exact hH01.1.symm
          · exact hH01.2.symm
        · have hlc : H.1.coeff H.1.natDegree = 1 := hHmon.leadingCoeff
          rw [heq]
          rw [hHdeg] at hlc
          exact hlc.symm
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      right_inv := fun v ↦ by
        ext j
        have hj : j.1 + 2 < n := by omega
        have hj2 : 2 ≤ j.1 + 2 := by omega
        simp [coeff_monicOfCoeffs, hj, hj2] }
  have hstep1 :
      ∑ H ∈ (monicPolysOfNatDegree (ZMod p) n).filter (fun H ↦ H.coeff 0 = 0 ∧ H.coeff 1 = 0),
        LaurentSeries.ffAddChar
          (LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf (ZMod p) H) =
      ∑ v : Fin (n - 2) → ZMod p,
        ∏ j : Fin (n - 2),
          LaurentSeries.ffAddChar (HahnSeries.single 1 (G.coeff (n - 3 - j.1) * v j)) := by
    rw [← Finset.sum_coe_sort]
    refine Fintype.sum_equiv eH _ _ fun H ↦ ?_
    have hH01 := (Finset.mem_filter.mp H.2).2
    rw [LaurentSeries.ffAddChar_eq_single_one,
      LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm,
      LaurentSeries.resInf_shiftPoly_mul_eq_sum]
    have hsum_eq :
        (∑ i ∈ Finset.range n, H.1.coeff i * G.coeff (n - 1 - i)) =
          ∑ j : Fin (n - 2), G.coeff (n - 3 - j.1) * eH H j := by
      have hsplit : Finset.range n = Finset.range 2 ∪ Finset.Ico 2 n := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 n) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have h01_zero : ∑ i ∈ Finset.range 2, H.1.coeff i * G.coeff (n - 1 - i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi2 : i < 2 := Finset.mem_range.mp hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp [hH01.1]
        · simp [hH01.2]
      rw [h01_zero, zero_add]
      refine Finset.sum_bij (fun i hi ↦ (⟨i - 2, by
          have := Finset.mem_Ico.mp hi; omega⟩ : Fin (n - 2))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ hEq
        have h1 := (Finset.mem_Ico.mp hi₁).1
        have h2 := (Finset.mem_Ico.mp hi₂).1
        have hv := congrArg Fin.val hEq
        dsimp only at hv; omega
      · intro j _
        refine ⟨j.1 + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        ext; simp
      · intro i hi
        have hi1 := (Finset.mem_Ico.mp hi).1
        have hidx1 : n - 1 - i = n - 3 - (i - 2) := by omega
        have hidx2 : i - 2 + 2 = i := by omega
        simp only [eH, Equiv.coe_fn_mk, hidx1, hidx2, mul_comm]
    have hsingle_sum : ∀ (s : Finset (Fin (n - 2))) (g : Fin (n - 2) → ZMod p),
        HahnSeries.single (1 : ℤ) (∑ j ∈ s, g j) =
          ∑ j ∈ s, HahnSeries.single (1 : ℤ) (g j) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, HahnSeries.single_add, ih, Finset.sum_insert ha]
    rw [hsum_eq, hsingle_sum, LaurentSeries.ffAddChar_sum]
  have hfactor :
      (∑ v : Fin (n - 2) → ZMod p,
        ∏ j : Fin (n - 2),
          LaurentSeries.ffAddChar (HahnSeries.single 1 (G.coeff (n - 3 - j.1) * v j))) =
      ∏ j : Fin (n - 2), ∑ g : ZMod p,
        LaurentSeries.ffAddChar (HahnSeries.single 1 (G.coeff (n - 3 - j.1) * g)) := by
    simpa using (Finset.prod_univ_sum (fun _ : Fin (n - 2) ↦ (Finset.univ : Finset (ZMod p)))
      (fun (j : Fin (n - 2)) (g : ZMod p) ↦
        LaurentSeries.ffAddChar (HahnSeries.single 1 (G.coeff (n - 3 - j.1) * g)))).symm
  rw [hstep1, hfactor]
  have hinner :
      ∏ j : Fin (n - 2), ∑ g : ZMod p,
        LaurentSeries.ffAddChar (HahnSeries.single 1 (G.coeff (n - 3 - j.1) * g)) =
      ∏ j : Fin (n - 2), if G.coeff (n - 3 - j.1) = 0 then (p : ℂ) else 0 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [LaurentSeries.sum_ffAddChar_single_one, Nat.card_zmod]
  rw [hinner]
  have hchar_sum :
      (∏ j : Fin (n - 2), if G.coeff (n - 3 - j.1) = 0 then (p : ℂ) else 0) =
        if ∀ m < n - 2, G.coeff m = 0 then (p : ℂ) ^ (n - 2) else 0 := by
    split_ifs with hzero
    · have hconst :
          ∏ j : Fin (n - 2), (if G.coeff (n - 3 - j.1) = 0 then (p : ℂ) else 0) =
            ∏ _j : Fin (n - 2), (p : ℂ) :=
        Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hzero _ (by omega))
      rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · push Not at hzero
      obtain ⟨m, hmlt, hmne⟩ := hzero
      refine Finset.prod_eq_zero (i := ⟨n - 3 - m, by omega⟩) (Finset.mem_univ _) ?_
      have hidx : n - 3 - (n - 3 - m) = m := by omega
      rw [hidx, ite_eq_right hmne]
  rw [hchar_sum]
  have hpne : ((p : ℂ) ^ (n - 2)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  split_ifs
  · exact inv_mul_cancel₀ hpne
  · rw [mul_zero]

private lemma l1_norm_dirac01_field {p : ℕ} [Fact p.Prime] {n : ℕ} (hn2 : 2 ≤ n) :
    let ν : ℕ → Measure (ZMod p) := fun k ↦
      if k < 2 then Measure.dirac (0 : ZMod p)
      else Measure.uniformOfFinset (Finset.univ : Finset (ZMod p))
    ∑ G ∈ monicPolysOfNatDegree (ZMod p) n,
      ‖monicFourier n
        (fun H ↦ (fieldPushforwardProb (Measure.infinitePi ν)
          (fun ω' ↦ monicOfCoeffs n (fun k ↦ ω' k)) H : ℂ))
        (LaurentSeries.shiftPoly n G)‖ ^ (1 : ℝ) = (p : ℝ) ^ 2 := by
  classical
  intro ν
  let eG : {G : (ZMod p)[X] // G ∈ (monicPolysOfNatDegree (ZMod p) n).filter
      (fun G ↦ ∀ m < n - 2, G.coeff m = 0)} ≃ ZMod p × ZMod p :=
    { toFun := fun G ↦ (G.1.coeff (n - 2), G.1.coeff (n - 1))
      invFun := fun ab ↦
        ⟨monicOfCoeffs n (fun k ↦
            if k = n - 2 then ab.1 else if k = n - 1 then ab.2 else 0), by
          rw [Finset.mem_filter, mem_monicPolysOfNatDegree]
          refine ⟨⟨monicOfCoeffs_monic n _, natDegree_monicOfCoeffs n _⟩, fun m hm ↦ ?_⟩
          rw [coeff_monicOfCoeffs]
          have hlt : m < n := by omega
          have hne1 : m ≠ n - 2 := by omega
          have hne2 : m ≠ n - 1 := by omega
          simp [hlt, hne1, hne2]⟩
      left_inv := fun G ↦ Subtype.ext <| by
        obtain ⟨hGm, hGzero⟩ := Finset.mem_filter.mp G.2
        obtain ⟨hGmon, hGdeg⟩ := (mem_monicPolysOfNatDegree n).mp hGm
        ext m
        rw [coeff_monicOfCoeffs]
        split_ifs with hlt heq1 heq2 heqn
        · subst heq1; rfl
        · subst heq2; rfl
        · exact (hGzero m (by omega)).symm
        · have hlc : G.1.coeff G.1.natDegree = 1 := hGmon.leadingCoeff
          rw [heqn]
          rw [hGdeg] at hlc
          exact hlc.symm
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      right_inv := fun ab ↦ by
        ext <;> simp [coeff_monicOfCoeffs, show n - 2 < n by omega,
          show n - 1 < n by omega, show n - 1 ≠ n - 2 by omega] }
  have h1 :
      ∑ G ∈ monicPolysOfNatDegree (ZMod p) n,
        ‖monicFourier n
          (fun H ↦ (fieldPushforwardProb (Measure.infinitePi ν)
            (fun ω' ↦ monicOfCoeffs n (fun k ↦ ω' k)) H : ℂ))
          (LaurentSeries.shiftPoly n G)‖ ^ (1 : ℝ) =
      ∑ G ∈ monicPolysOfNatDegree (ZMod p) n,
        if ∀ m < n - 2, G.coeff m = 0 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [dirac01_fourier_eval hn2 G, Real.rpow_one]
    split_ifs <;> simp
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard :
      ((monicPolysOfNatDegree (ZMod p) n).filter (fun G ↦ ∀ m < n - 2, G.coeff m = 0)).card =
        p ^ 2 := by
    rw [← Fintype.card_coe, Fintype.card_congr eG, Fintype.card_prod, ZMod.card, sq]
  rw [hcard]
  push_cast
  rfl

end Helpers

/-! ### 1. Counterexample to Theorem 2.2 at Degree `n = 1` -/

section CounterexampleThm22

/-- **Degree-`1` counterexample to the all-positive-degree polynomial Möbius Fourier bound.**
For every `ε < 1 / 4` and every threshold `q₀ : ℕ`, there exist a finite field `F` with
`q₀ ≤ Nat.card F` (namely `ZMod p` for a prime `p ≥ max q₀ 2`) and a frequency
`ξ ∈ LaurentSeries F` (`ξ = 0`) such that
`(Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * (1 : ℕ)) < ‖moebiusFourier F 1 ξ‖`. -/
theorem counterexample_thm_mu_exp_sum_deg_one {ε : ℝ} (hε4 : ε < 1 / 4) (q₀ : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), q₀ ≤ Nat.card F ∧
      ∃ ξ : LaurentSeries F,
        (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * (1 : ℕ)) < ‖moebiusFourier F 1 ξ‖ := by
  obtain ⟨p, hp_ge, hp_pr⟩ := Nat.exists_infinite_primes (max q₀ 2)
  have _ : Fact p.Prime := ⟨hp_pr⟩
  refine ⟨ZMod p, inferInstance, inferInstance, ?_, 0, ?_⟩
  · rw [Nat.card_zmod]
    exact le_trans (le_max_left q₀ 2) hp_ge
  · rw [norm_moebiusFourier_one_zero, Nat.card_zmod, Nat.cast_one, mul_one]
    have hp2 : 2 ≤ p := le_trans (le_max_right q₀ 2) hp_ge
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    calc (p : ℝ) ^ ((3 : ℝ) / 4 + ε)
        < (p : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
      _ = (p : ℝ) := Real.rpow_one (p : ℝ)

/-- **Refutation of the all-`n ≥ 1` polynomial Möbius exponential-sum bound.**
For every `ε < 1 / 4`, no threshold `q₀ : ℕ` can make `‖moebiusFourier F n ξ‖ ≤ |F|^((3/4 + ε) n)`
hold for all finite fields `F` with `q₀ ≤ |F|`, all `n ≥ 1`, and all `ξ ∈ LaurentSeries F`. -/
theorem not_thm_mu_exp_sum_all_pos_deg {ε : ℝ} (hε4 : ε < 1 / 4) :
    ¬ ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Finite F], q₀ ≤ Nat.card F →
      ∀ (n : ℕ), 1 ≤ n → ∀ (ξ : LaurentSeries F),
        ‖moebiusFourier F n ξ‖ ≤ (Nat.card F : ℝ) ^ (((3 : ℝ) / 4 + ε) * n) := by
  rintro ⟨q₀, hq₀⟩
  obtain ⟨F, _, _, hcard, ξ, hlt⟩ := counterexample_thm_mu_exp_sum_deg_one hε4 q₀
  exact (hq₀ F hcard 1 le_rfl ξ).not_gt hlt

end CounterexampleThm22

/-! ### 2. Counterexample to Proposition 2.1 at Degree `n = 1` -/

section CounterexampleProp21

private lemma l1_norm_multiPrime_deg_one_eq_one (P : Finset Nat.Primes)
    {μ : Measure (ℕ → ℤ)} (hunif : IsUniformIntIoc μ (fun ω' ↦ ω' 0) 0 (∏ p ∈ P, (p : ℕ))) :
    ∑ G ∈ multiMonicPolys P 1,
      ‖multiMonicFourier P 1
        (fun F ↦ (pushforwardProb μ (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ω' k)) P F : ℂ))
        (fun p ↦ LaurentSeries.shiftPoly 1 (G p))‖ ^ (1 : ℝ) = 1 := by
  classical
  let L : ℕ := ∏ p ∈ P, (p : ℕ)
  have hL_pos : 0 < L := Finset.prod_pos fun p _ ↦ p.2.pos
  have hprob : ∀ F ∈ multiMonicPolys P 1,
      (pushforwardProb μ (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ω' k)) P F : ℂ) =
        ∏ p : P, ((p.1 : ℕ) : ℂ)⁻¹ := by
    intro F hF
    have hFm := (mem_multiMonicPolys P 1).mp hF
    have hset :
        {ω' : ℕ → ℤ | multiReduce P (monicOfCoeffs 1 (fun k ↦ ω' k)) = F} =
          (fun ω' : ℕ → ℤ ↦ ω' 0) ⁻¹'
            {k : ℤ | ∀ p : P, (k : ZMod (p.1 : ℕ)) = (F p).coeff 0} := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · intro hEq p
        have hp := congrFun hEq p
        have hc := congrArg (fun g : (ZMod (p.1 : ℕ))[X] ↦ g.coeff 0) hp
        simpa [multiReduce_monicOfCoeffs_apply, coeff_monicOfCoeffs] using hc
      · intro hcoeff
        funext p
        rw [multiReduce_monicOfCoeffs_apply]
        obtain ⟨hFpm, hFpdeg⟩ := hFm p
        ext m
        rw [coeff_monicOfCoeffs]
        split_ifs with hlt heq
        · have hm0 : m = 0 := by omega
          subst hm0
          exact hcoeff p
        · have hlc : (F p).coeff m = 1 := by rw [heq, ← hFpdeg]; exact hFpm.leadingCoeff
          exact hlc.symm
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    rw [pushforwardProb_def, hset, hunif.measureReal_preimage_eq, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hcard := card_Ioc_filter_multiMod_eq_one P (fun p ↦ (F p).coeff 0)
    have hIoc0 : (0 : ℤ) + ((∏ p ∈ P, (p : ℕ) : ℕ) : ℤ) = ((∏ p ∈ P, (p : ℕ) : ℕ) : ℤ) :=
      zero_add _
    rw [hIoc0]
    have hcard' :
        ((Finset.Ioc (0 : ℤ) ((∏ p ∈ P, (p : ℕ) : ℕ) : ℤ)).filter
          (· ∈ {k : ℤ | ∀ p : P, (k : ZMod (p.1 : ℕ)) = (F p).coeff 0})).card = 1 := by
      simpa [Set.mem_ofPred_eq] using hcard
    rw [hcard', Nat.cast_one, one_div]
    have hL_prod : ((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) = ∏ p : P, ((p.1 : ℕ) : ℂ) := by
      rw [Nat.cast_prod]
      exact (Finset.prod_coe_sort P (fun p : Nat.Primes ↦ ((p : ℕ) : ℂ))).symm
    rw [hL_prod, Finset.prod_inv_distrib]
  have hfourier : ∀ G ∈ multiMonicPolys P 1,
      multiMonicFourier P 1
        (fun F ↦ (pushforwardProb μ (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ω' k)) P F : ℂ))
        (fun p ↦ LaurentSeries.shiftPoly 1 (G p)) =
      if ∀ p : P, G p = X ^ 1 then (1 : ℂ) else 0 := by
    intro G hG
    have hGmem := (mem_multiMonicPolys P 1).mp hG
    let w : ∀ p : P, (ZMod (p.1 : ℕ))[X] → ℂ := fun p _ ↦ ((p.1 : ℕ) : ℂ)⁻¹
    have hcongr :
        multiMonicFourier P 1
          (fun F ↦ (pushforwardProb μ (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ω' k)) P F : ℂ))
          (fun p ↦ LaurentSeries.shiftPoly 1 (G p)) =
        multiMonicFourier P 1 (fun F ↦ ∏ p : P, w p (F p))
          (fun p ↦ LaurentSeries.shiftPoly 1 (G p)) := by
      rw [multiMonicFourier_def, multiMonicFourier_def]
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      dsimp only [w]
      rw [hprob F hF]
    rw [hcongr, multiMonicFourier_prod P 1 w (fun p ↦ LaurentSeries.shiftPoly 1 (G p))]
    dsimp only [w]
    have hfac : ∀ p : P,
        monicFourier 1 (fun _ ↦ ((p.1 : ℕ) : ℂ)⁻¹) (LaurentSeries.shiftPoly 1 (G p)) =
          if G p = X ^ 1 then (1 : ℂ) else 0 := by
      intro p
      have hGp : G p ∈ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) 1 :=
        (mem_monicPolysOfNatDegree 1).mpr (hGmem p)
      rw [monicFourier_const_shiftPoly _ hGp, Nat.card_zmod, pow_one]
      have hpne : ((p.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.2.ne_zero
      split_ifs
      · rw [pow_one]
        exact inv_mul_cancel₀ hpne
      · rfl
    rw [Finset.prod_congr rfl fun p _ ↦ hfac p]
    split_ifs with hall
    · exact Finset.prod_eq_one fun p _ ↦ ite_eq_left (hall p)
    · push Not at hall
      obtain ⟨p₀, hp₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ p₀) (ite_eq_right hp₀)
  let Xtuple : ∀ p : P, (ZMod (p.1 : ℕ))[X] := fun _ ↦ X ^ 1
  have hXtuple_mem : Xtuple ∈ multiMonicPolys P 1 := by
    rw [mem_multiMonicPolys]
    intro p
    exact ⟨monic_X_pow 1, natDegree_X_pow 1⟩
  have h1 :
      ∑ G ∈ multiMonicPolys P 1,
        ‖multiMonicFourier P 1
          (fun F ↦ (pushforwardProb μ (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ω' k)) P F : ℂ))
          (fun p ↦ LaurentSeries.shiftPoly 1 (G p))‖ ^ (1 : ℝ) =
      ∑ G ∈ multiMonicPolys P 1, if G = Xtuple then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    rw [hfourier G hG, Real.rpow_one]
    have hiff : (∀ p : P, G p = X ^ 1) ↔ G = Xtuple := by
      constructor
      · intro h; funext p; exact h p
      · intro h p; exact congrFun h p
    by_cases h : G = Xtuple
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, norm_one]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, norm_zero]
  rw [h1, Finset.sum_ite_eq' (multiMonicPolys P 1) Xtuple, ite_eq_left hXtuple_mem]

/-- **Degree-`1` counterexample to the multi-prime square-discriminant bound.**
At parameters `α = 2`, `γ = 1`, `c = 1 / 8`, for every threshold `C : ℝ` there exist a genuine
probability space `(Ω, μ)` (`Ω = ℕ → ℤ`), an i.i.d. uniform sequence `ζ : ℕ → Ω → ℤ` on
`Finset.Ioc 0 L`, a nonempty three-prime set `P` with `∀ p ∈ P, C ≤ p`, and `ω : Nat.Primes → ℝ`
positive on `P` such that the prime lower bound, Fourier `L¹` bound, and square-divisor
alternating-sum bounds all hold at degree `n = 1`, yet the upper-bound inequality fails strictly
(`RHS < 1 = μ.real {IsSquare discr}`). -/
theorem counterexample_prop_general_result_deg_one (C : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ζ : ℕ → Ω → ℤ) (L : ℕ) (P : Finset Nat.Primes) (ω : Nat.Primes → ℝ),
      0 < L ∧ iIndepFun ζ μ ∧ (∀ k : ℕ, IsUniformIntIoc μ (ζ k) 0 L) ∧
      P.Nonempty ∧ (∀ p ∈ P, C ≤ (p : ℝ)) ∧ (∀ p ∈ P, 0 < ω p) ∧
      (∑ G ∈ multiMonicPolys P 1,
        ‖multiMonicFourier P 1
          (fun F ↦ (pushforwardProb μ (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ζ k ω')) P F : ℂ))
          (fun p ↦ LaurentSeries.shiftPoly 1 (G p))‖ ^ (1 : ℝ) ≤
        (2 : ℝ) ^ ((1 : ℝ) * (1 : ℕ))) ∧
      (∀ Q : Finset P,
        |nonSqFreeAlternatingSum μ (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ζ k ω')) P Q 1| ≤
          ∏ p ∈ Q, (ω p.1)⁻¹) ∧
      ((∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (((1 : ℝ) / 8) * (1 : ℕ)))) - 1) +
          (1 / (2 : ℝ) ^ P.card) * ∏ p ∈ P, (1 + (ω p)⁻¹) <
        μ.real {ω' | IsSquare (monicOfCoeffs 1 (fun k ↦ ζ k ω')).discr}) := by
  classical
  obtain ⟨p₁, hp₁_ge, hp₁_pr⟩ := Nat.exists_infinite_primes (max (Nat.ceil C) (10 ^ 8))
  obtain ⟨p₂, hp₂_ge, hp₂_pr⟩ := Nat.exists_infinite_primes (p₁ + 1)
  obtain ⟨p₃, hp₃_ge, hp₃_pr⟩ := Nat.exists_infinite_primes (p₂ + 1)
  let q₁ : Nat.Primes := ⟨p₁, hp₁_pr⟩
  let q₂ : Nat.Primes := ⟨p₂, hp₂_pr⟩
  let q₃ : Nat.Primes := ⟨p₃, hp₃_pr⟩
  let P : Finset Nat.Primes := {q₁, q₂, q₃}
  have h12 : q₁ ≠ q₂ := fun h ↦ by have : p₁ = p₂ := congrArg Subtype.val h; omega
  have h13 : q₁ ≠ q₃ := fun h ↦ by have : p₁ = p₃ := congrArg Subtype.val h; omega
  have h23 : q₂ ≠ q₃ := fun h ↦ by have : p₂ = p₃ := congrArg Subtype.val h; omega
  have hP_card : P.card = 3 := by simp [P, h12, h13, h23]
  have hP_nonempty : P.Nonempty := ⟨q₁, by simp [P]⟩
  have hP_ge_nat : ∀ p ∈ P, max (Nat.ceil C) (10 ^ 8) ≤ (p : ℕ) := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp only [q₁, q₂, q₃] <;> omega
  have hP_ge_C : ∀ p ∈ P, C ≤ (p : ℝ) := fun p hp ↦
    (Nat.le_ceil C).trans (by exact_mod_cast le_trans (le_max_left _ _) (hP_ge_nat p hp))
  have hP_ge_10e8 : ∀ p ∈ P, (10 ^ 8 : ℕ) ≤ (p : ℕ) := fun p hp ↦
    le_trans (le_max_right _ _) (hP_ge_nat p hp)
  let L : ℕ := ∏ p ∈ P, (p : ℕ)
  have hL_pos : 0 < L := Finset.prod_pos fun p _ ↦ p.2.pos
  obtain ⟨μ, hμ_prob, hind, hunif⟩ := exists_iIndepFun_isUniformIntIoc 0 L hL_pos
  let ζ : ℕ → (ℕ → ℤ) → ℤ := fun k ω' ↦ ω' k
  let ω : Nat.Primes → ℝ := fun _ ↦ 100
  refine ⟨ℕ → ℤ, inferInstance, μ, hμ_prob, ζ, L, P, ω,
    hL_pos, hind, hunif, hP_nonempty, hP_ge_C, fun _ _ ↦ by norm_num [ω], ?_, ?_, ?_⟩
  · -- Condition (2.1.2): exact uniform pushforward modulo P gives L¹ Fourier norm = 1 ≤ 2
    dsimp only [ζ]
    rw [l1_norm_multiPrime_deg_one_eq_one P (hunif 0)]
    norm_num
  · -- Condition (2.1.3): by abs_pushforwardExpect_multiNonSqFreeInd_eq, every linear poly is irr.
    intro Q
    by_cases hQ : Q = ∅
    · subst hQ
      rw [nonSqFreeAlternatingSum_empty, probReal_univ, Finset.prod_empty]
      norm_num
    · have hne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ
      obtain ⟨q₀, hq₀⟩ := hne
      have hmem : ∀ ω' : ℕ → ℤ,
          multiReduce P (monicOfCoeffs 1 (fun k ↦ ζ k ω')) ∈ multiMonicPolys P 1 :=
        fun ω' ↦ multiReduce_monicOfCoeffs_mem P 1 _
      have hmeas : ∀ F ∈ multiMonicPolys P 1,
          MeasurableSet {ω' : ℕ → ℤ | multiReduce P (monicOfCoeffs 1 (fun k ↦ ζ k ω')) = F} :=
        fun F hF ↦ measurableSet_multiReduce_monicOfCoeffs_eq P 1 ζ
          (fun k _ ↦ (hunif k).measurable) F hF
      rw [← abs_pushforwardExpect_multiNonSqFreeInd_eq
        (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ζ k ω')) P Q 1 hmem hmeas]
      have hzero : pushforwardExpect μ (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ζ k ω')) P 1
          (multiNonSqFreeInd Q) = 0 := by
        have hindQ :
            pushforwardExpect μ (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ζ k ω')) P 1
              (multiNonSqFreeInd Q) =
            pushforwardExpect μ (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ζ k ω')) P 1
              (fun F ↦ if ∀ p ∈ Q, UniqueFactorizationMonoid.moebius (F p) = 0
                then (1 : ℝ) else 0) :=
          by
            rw [pushforwardExpect_def, pushforwardExpect_def]
            exact Finset.sum_congr rfl fun F _ ↦ by rw [multiNonSqFreeInd_eq_indicator]
        rw [hindQ, pushforwardExpect_indicator _ P 1 hmem hmeas]
        have hempty : {ω' : ℕ → ℤ | ∀ p ∈ Q,
            UniqueFactorizationMonoid.moebius
              (multiReduce P (monicOfCoeffs 1 (fun k ↦ ζ k ω')) p) = 0} = ∅ := by
          ext ω'
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hall
          have hq := hall q₀ hq₀
          have hdeg1 : (multiReduce P (monicOfCoeffs 1 (fun k ↦ ζ k ω')) q₀).natDegree = 1 :=
            ((mem_multiMonicPolys P 1).mp (hmem ω') q₀).2
          have hirr : Irreducible (multiReduce P (monicOfCoeffs 1 (fun k ↦ ζ k ω')) q₀) :=
            Polynomial.irreducible_of_degree_eq_one
              ((Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hdeg1)
          rw [hirr.moebius_eq] at hq
          omega
        rw [hempty, measureReal_empty]
      rw [hzero]
      exact Finset.prod_nonneg fun _ _ ↦ by norm_num [ω]
  · -- Failure of conclusion: discr = 1 is always a square, while RHS < 1
    have hprob_one : μ.real {ω' | IsSquare (monicOfCoeffs 1 (fun k ↦ ζ k ω')).discr} = 1 := by
      have huniv : {ω' | IsSquare (monicOfCoeffs 1 (fun k ↦ ζ k ω')).discr} = Set.univ := by
        ext ω'
        simp [discr_monicOfCoeffs_one]
      rw [huniv, probReal_univ]
    rw [hprob_one]
    have hterm1 : ∀ p ∈ P,
        1 + 1 / (2 * (p : ℝ) ^ (((1 : ℝ) / 8) * (1 : ℕ))) ≤ (21 : ℝ) / 20 := by
      intro p hp
      have hp_ge : (10 : ℝ) ^ (8 : ℕ) ≤ (p : ℝ) := by exact_mod_cast hP_ge_10e8 p hp
      have hp_rpow : (10 : ℝ) ≤ (p : ℝ) ^ (((1 : ℝ) / 8) * (1 : ℕ)) := by
        have h10 : ((10 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) = 10 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [Nat.cast_one, mul_one, ← h10]
        exact Real.rpow_le_rpow (by positivity) hp_ge (by norm_num)
      have hdiv : 1 / (2 * (p : ℝ) ^ (((1 : ℝ) / 8) * (1 : ℕ))) ≤ 1 / 20 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hprod1 :
        ∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (((1 : ℝ) / 8) * (1 : ℕ)))) ≤
          ((21 : ℝ) / 20) ^ 3 := by
      calc ∏ p ∈ P, (1 + 1 / (2 * (p : ℝ) ^ (((1 : ℝ) / 8) * (1 : ℕ))))
          ≤ ∏ _p ∈ P, ((21 : ℝ) / 20) := by
            gcongr with p hp
            exact hterm1 p hp
        _ = ((21 : ℝ) / 20) ^ 3 := by rw [Finset.prod_const, hP_card]
    have hprod2 : ∏ p ∈ P, (1 + (ω p)⁻¹) = ((101 : ℝ) / 100) ^ 3 := by
      have hconst : ∀ p ∈ P, 1 + (ω p)⁻¹ = (101 : ℝ) / 100 := fun _ _ ↦ by norm_num [ω]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hP_card]
    rw [hP_card, hprod2]
    linarith

end CounterexampleProp21

/-! ### 3. Counterexamples to Proposition 2.3 -/

section CounterexampleProp23

/-- **Characteristic-`2` counterexample to the finite-field square-discriminant bound.**
Over `F = GaloisField 2 k` (`ringChar F = 2`, `|F| = 2 ^ k ≥ max C 2^16`) at degree `n = 2`, the
uniform random monic quadratic satisfies both the `L¹` Fourier norm bound (`= 1 ≤ 4`) and the
absolute square-divisor alternating-sum bound (`|…| = |F|⁻¹ = ωq⁻¹`), yet every discriminant in
characteristic `2` is a square (`|ℙ(discr = □) - 1/2| = 1/2`), violating the upper bound. -/
theorem counterexample_prop_result_over_Fq_char_two (C : ℝ) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : MeasurableSpace F)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ζ : ℕ → Ω → F) (ωq : ℝ),
      ringChar F = 2 ∧ C ≤ (Nat.card F : ℝ) ∧ 0 < ωq ∧
      iIndepFun ζ μ ∧ (∀ k : ℕ, Measurable (ζ k)) ∧
      (∑ G ∈ monicPolysOfNatDegree F 2,
        ‖monicFourier 2
          (fun H ↦ (fieldPushforwardProb μ (fun ω' ↦ monicOfCoeffs 2 (fun k ↦ ζ k ω')) H : ℂ))
          (LaurentSeries.shiftPoly 2 G)‖ ^ (1 : ℝ) ≤
        (2 : ℝ) ^ ((1 : ℝ) * (2 : ℕ))) ∧
      (|∑ i ∈ Finset.Icc 1 (2 / 2),
          ∑ D ∈ monicPolysOfNatDegree F i,
            (UniqueFactorizationMonoid.moebius D : ℝ) *
              μ.real {ω' | D ^ 2 ∣ monicOfCoeffs 2 (fun k ↦ ζ k ω')}| ≤ ωq⁻¹) ∧
      (1 / (2 * (Nat.card F : ℝ) ^ (((1 : ℝ) / 8) * (2 : ℕ))) + 1 / (2 * ωq) <
        |μ.real {ω' | IsSquare (monicOfCoeffs 2 (fun k ↦ ζ k ω')).discr} - 1 / 2|) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k : ℕ := max (Nat.ceil C) 16
  have hk_ne : k ≠ 0 := by omega
  let F : Type := GaloisField 2 k
  let _ : MeasurableSpace F := ⊤
  let _ : DiscreteMeasurableSpace F := ⟨fun _ ↦ trivial⟩
  let _ : Fintype F := Fintype.ofFinite F
  have hFcard : Nat.card F = 2 ^ k := GaloisField.card 2 k hk_ne
  have hFchar : ringChar F = 2 := ringChar.eq F 2
  have hF_ge_C : C ≤ (Nat.card F : ℝ) := by
    rw [hFcard]
    have h1 : Nat.ceil C ≤ k := le_max_left _ _
    have h2 : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
    exact (Nat.le_ceil C).trans (by exact_mod_cast le_trans h1 h2)
  have hF_ge_2p16 : (2 ^ 16 : ℕ) ≤ Nat.card F := by
    rw [hFcard]
    exact Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  let ν : ℕ → Measure F := fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset F)
  have hν_prob : ∀ m, IsProbabilityMeasure (ν m) :=
    fun _ ↦ isProbabilityMeasure_uniformOfFinset_univ
  let μ : Measure (ℕ → F) := Measure.infinitePi ν
  have hμ_prob : IsProbabilityMeasure μ := @isProbabilityMeasure_infinitePi_of F _ ν hν_prob
  let ζ : ℕ → (ℕ → F) → F := fun m ω' ↦ ω' m
  let ωq : ℝ := (Nat.card F : ℝ)
  have hωq_pos : 0 < ωq := Nat.cast_pos.mpr Nat.card_pos
  refine ⟨F, inferInstance, inferInstance, inferInstance,
    ℕ → F, inferInstance, μ, hμ_prob, ζ, ωq,
    hFchar, hF_ge_C, hωq_pos,
    @iIndepFun_infinitePi_eval F _ ν hν_prob,
    fun m ↦ measurable_pi_apply m, ?_, ?_, ?_⟩
  · -- Condition 1: L¹ Fourier norm = 1 ≤ 4
    have h1 := l1_norm_uniform_field_eq_one (F := F) 2
    dsimp only [μ, ζ, ν]
    rw [h1]
    norm_num
  · -- Condition 2 (with absolute value): exact sum equals -(Nat.card F)⁻¹
    have hIcc : Finset.Icc 1 (2 / 2) = {1} := by decide
    rw [hIcc, Finset.sum_singleton]
    have hterm : ∀ D ∈ monicPolysOfNatDegree F 1,
        (UniqueFactorizationMonoid.moebius D : ℝ) *
          μ.real {ω' | D ^ 2 ∣ monicOfCoeffs 2 (fun m ↦ ζ m ω')} =
        -((Nat.card F : ℝ) ^ 2)⁻¹ := by
      intro D hD
      obtain ⟨hDm, hDdeg⟩ := (mem_monicPolysOfNatDegree 1).mp hD
      have hDirr : Irreducible D :=
        Polynomial.irreducible_of_degree_eq_one
          ((Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hDdeg)
      have hD2_mem : D ^ 2 ∈ monicPolysOfNatDegree F 2 := by
        rw [mem_monicPolysOfNatDegree]
        exact ⟨hDm.pow 2, by rw [hDm.natDegree_pow, hDdeg]⟩
      have hdvd_eq :
          {ω' : ℕ → F | D ^ 2 ∣ monicOfCoeffs 2 (fun m ↦ ζ m ω')} =
            {ω' : ℕ → F | monicOfCoeffs 2 (fun m ↦ ζ m ω') = D ^ 2} := by
        ext ω'
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q, hq⟩
          have hfm : (monicOfCoeffs 2 (fun m ↦ ζ m ω')).Monic := monicOfCoeffs_monic 2 _
          have hfdeg : (monicOfCoeffs 2 (fun m ↦ ζ m ω')).natDegree = 2 :=
            natDegree_monicOfCoeffs 2 _
          have hD2m : (D ^ 2).Monic := hDm.pow 2
          have hD2deg : (D ^ 2).natDegree = 2 := by rw [hDm.natDegree_pow, hDdeg]
          have hq_ne : q ≠ 0 := fun hq0 ↦ hfm.ne_zero (by rw [hq, hq0, mul_zero])
          have hq_deg : q.natDegree = 0 := by
            have hadd := Polynomial.natDegree_mul hD2m.ne_zero hq_ne
            rw [← hq, hfdeg, hD2deg] at hadd
            omega
          have hq_lc : q.leadingCoeff = 1 := by
            have hlc := congrArg Polynomial.leadingCoeff hq
            rw [hfm.leadingCoeff, leadingCoeff_mul, hD2m.leadingCoeff, one_mul] at hlc
            exact hlc.symm
          rw [hq, eq_one_of_monic_natDegree_zero hq_lc hq_deg, mul_one]
        · intro hEq; rw [hEq]
      rw [hDirr.moebius_eq, Int.cast_neg, Int.cast_one, neg_one_mul, hdvd_eq]
      have hprob := @fieldPushforwardProb_infinitePi_monicOfCoeffs F _ _ _ _ ν hν_prob 2 (D ^ 2)
        hD2_mem
      have hprob' : μ.real {ω' : ℕ → F | monicOfCoeffs 2 (fun m ↦ ζ m ω') = D ^ 2} =
          ∏ m ∈ Finset.range 2, (ν m {(D ^ 2).coeff m}).toReal := by
        dsimp only [ζ]
        rw [← fieldPushforwardProb_def (μ := μ)]
        exact hprob
      rw [hprob']
      have hcard_univ : (Finset.univ : Finset F).card = Nat.card F := by
        rw [Finset.card_univ, Nat.card_eq_fintype_card]
      have hprod : ∏ m ∈ Finset.range 2, (ν m {(D ^ 2).coeff m}).toReal =
          ((Nat.card F : ℝ) ^ 2)⁻¹ := by
        have h1 : ∀ m ∈ Finset.range 2, (ν m {(D ^ 2).coeff m}).toReal = (Nat.card F : ℝ)⁻¹ :=
          fun _ _ ↦ by
            simp [ν, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
              hcard_univ]
        rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range, inv_pow]
      rw [hprod]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicPolysOfNatDegree, pow_one,
      nsmul_eq_mul, mul_neg, abs_neg, abs_of_nonneg (by positivity)]
    have hq_ne : (Nat.card F : ℝ) ≠ 0 := hωq_pos.ne'
    have hsimp : (Nat.card F : ℝ) * ((Nat.card F : ℝ) ^ 2)⁻¹ = ωq⁻¹ := by
      dsimp only [ωq]
      field_simp [hq_ne]
    rw [hsimp]
  · -- Conclusion failure: in char 2 every discriminant is a square, so LHS = 1/2
    have hprob_one :
        μ.real {ω' | IsSquare (monicOfCoeffs 2 (fun m ↦ ζ m ω')).discr} = 1 := by
      have huniv : {ω' | IsSquare (monicOfCoeffs 2 (fun m ↦ ζ m ω')).discr} = Set.univ := by
        ext ω'
        simp [Polynomial.isSquare_discr_of_char_two hFchar]
      rw [huniv, probReal_univ]
    rw [hprob_one]
    have hq_ge : (2 : ℝ) ^ (16 : ℕ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hF_ge_2p16
    have hq_rpow : (16 : ℝ) ≤ (Nat.card F : ℝ) ^ (((1 : ℝ) / 8) * (2 : ℕ)) := by
      have h16 : ((2 : ℝ) ^ (16 : ℕ)) ^ ((1 : ℝ) / 4) = 16 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hexp : ((1 : ℝ) / 8) * ((2 : ℕ) : ℝ) = (1 : ℝ) / 4 := by norm_num
      rw [hexp, ← h16]
      exact Real.rpow_le_rpow (by positivity) hq_ge (by norm_num)
    have hterm1 : 1 / (2 * (Nat.card F : ℝ) ^ (((1 : ℝ) / 8) * (2 : ℕ))) ≤ 1 / 32 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hterm2 : 1 / (2 * ωq) ≤ 1 / 32 :=
      one_div_le_one_div_of_le (by norm_num) (by dsimp only [ωq]; linarith)
    have hhalf : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [hhalf]
    linarith

/-- **Degree-`1` counterexample to the odd-characteristic finite-field square-discriminant bound.**
For every `C : ℝ`, taking an odd prime `p ≥ max ⌈C⌉₊ 10^8` and the uniform random linear
polynomial `X + ζ_0` over `ZMod p` satisfies the `L¹` Fourier bound and absolute square-divisor
bound, while `discr(X + ζ_0) = 1 = 1^2` gives `|ℙ(discr = □) - 1/2| = 1/2`, strictly exceeding
the upper bound. -/
theorem counterexample_prop_result_over_Fq_deg_one (C : ℝ) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : MeasurableSpace F)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ζ : ℕ → Ω → F) (ωq : ℝ),
      ringChar F ≠ 2 ∧ C ≤ (Nat.card F : ℝ) ∧ 0 < ωq ∧
      iIndepFun ζ μ ∧ (∀ k : ℕ, Measurable (ζ k)) ∧
      (∑ G ∈ monicPolysOfNatDegree F 1,
        ‖monicFourier 1
          (fun H ↦ (fieldPushforwardProb μ (fun ω' ↦ monicOfCoeffs 1 (fun k ↦ ζ k ω')) H : ℂ))
          (LaurentSeries.shiftPoly 1 G)‖ ^ (1 : ℝ) ≤
        (2 : ℝ) ^ ((1 : ℝ) * (1 : ℕ))) ∧
      (|∑ i ∈ Finset.Icc 1 (1 / 2),
          ∑ D ∈ monicPolysOfNatDegree F i,
            (UniqueFactorizationMonoid.moebius D : ℝ) *
              μ.real {ω' | D ^ 2 ∣ monicOfCoeffs 1 (fun k ↦ ζ k ω')}| ≤ ωq⁻¹) ∧
      (1 / (2 * (Nat.card F : ℝ) ^ (((1 : ℝ) / 8) * (1 : ℕ))) + 1 / (2 * ωq) <
        |μ.real {ω' | IsSquare (monicOfCoeffs 1 (fun k ↦ ζ k ω')).discr} - 1 / 2|) := by
  classical
  obtain ⟨p, hp_ge, hp_pr⟩ := Nat.exists_infinite_primes (max (Nat.ceil C) (10 ^ 8))
  have _ : Fact p.Prime := ⟨hp_pr⟩
  let F : Type := ZMod p
  have hp_ge_10e8 : (10 ^ 8 : ℕ) ≤ p := le_trans (le_max_right _ _) hp_ge
  have hp_ge_C : C ≤ (Nat.card F : ℝ) := by
    rw [Nat.card_zmod]
    exact (Nat.le_ceil C).trans (by exact_mod_cast le_trans (le_max_left _ _) hp_ge)
  have hchar : ringChar F ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  let ν : ℕ → Measure F := fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset F)
  have hν_prob : ∀ m, IsProbabilityMeasure (ν m) :=
    fun _ ↦ isProbabilityMeasure_uniformOfFinset_univ
  let μ : Measure (ℕ → F) := Measure.infinitePi ν
  have hμ_prob : IsProbabilityMeasure μ := @isProbabilityMeasure_infinitePi_of F _ ν hν_prob
  let ζ : ℕ → (ℕ → F) → F := fun m ω' ↦ ω' m
  refine ⟨F, inferInstance, inferInstance, inferInstance,
    ℕ → F, inferInstance, μ, hμ_prob, ζ, 100,
    hchar, hp_ge_C, by norm_num,
    @iIndepFun_infinitePi_eval F _ ν hν_prob,
    fun m ↦ measurable_pi_apply m, ?_, ?_, ?_⟩
  · -- Condition 1: L¹ Fourier norm = 1 ≤ 2
    have h1 := l1_norm_uniform_field_eq_one (F := F) 1
    dsimp only [μ, ζ, ν]
    rw [h1]
    norm_num
  · -- Condition 2: Icc 1 (1 / 2) = ∅ so sum = 0
    have hIcc : Finset.Icc 1 (1 / 2) = ∅ := by decide
    rw [hIcc, Finset.sum_empty, abs_zero]
    norm_num
  · -- Conclusion failure: discr = 1 is always a square, while RHS ≤ 1/20 + 1/200 < 1/2
    have hprob_one :
        μ.real {ω' | IsSquare (monicOfCoeffs 1 (fun m ↦ ζ m ω')).discr} = 1 := by
      have huniv : {ω' | IsSquare (monicOfCoeffs 1 (fun m ↦ ζ m ω')).discr} = Set.univ := by
        ext ω'
        simp [discr_monicOfCoeffs_one]
      rw [huniv, probReal_univ]
    rw [hprob_one, Nat.card_zmod]
    have hp_rpow : (10 : ℝ) ≤ (p : ℝ) ^ (((1 : ℝ) / 8) * (1 : ℕ)) := by
      have hp_geR : (10 : ℝ) ^ (8 : ℕ) ≤ (p : ℝ) := by exact_mod_cast hp_ge_10e8
      have h10 : ((10 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) = 10 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [Nat.cast_one, mul_one, ← h10]
      exact Real.rpow_le_rpow (by positivity) hp_geR (by norm_num)
    have hterm1 : 1 / (2 * (p : ℝ) ^ (((1 : ℝ) / 8) * (1 : ℕ))) ≤ 1 / 20 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hhalf : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [hhalf]
    linarith

/-- **Counterexample without absolute value in the finite-field square-divisor hypothesis
(odd characteristic, `2 ≤ n`).**
For every `C : ℝ`, taking an odd prime `p ≥ max ⌈C⌉₊ 256`, degree `n = 2p ≥ 2`, `ζ_0 = ζ_1 = 0`
almost surely (Dirac at `0`) and `ζ_k` (`k ≥ 2`) i.i.d. uniform on `ZMod p`, and `ωq = 100`:
every almost-sure realization is divisible by `X ^ 2` (so `discr = 0 = 0^2` and
`|ℙ(discr = □) - 1/2| = 1/2`), the `L¹` Fourier norm equals `p^2 ≤ 2^(2p)`, and the un-absoluted
square-divisor alternating sum equals `-1 ≤ 100⁻¹`, yet the stated upper bound fails strictly. -/
theorem counterexample_prop_result_over_Fq_missing_abs (C : ℝ) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : MeasurableSpace F) (n : ℕ)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ζ : ℕ → Ω → F) (ωq : ℝ),
      ringChar F ≠ 2 ∧ 2 ≤ n ∧ C ≤ (Nat.card F : ℝ) ∧ 0 < ωq ∧
      iIndepFun ζ μ ∧ (∀ k : ℕ, Measurable (ζ k)) ∧
      (∑ G ∈ monicPolysOfNatDegree F n,
        ‖monicFourier n
          (fun H ↦ (fieldPushforwardProb μ (fun ω' ↦ monicOfCoeffs n (fun k ↦ ζ k ω')) H : ℂ))
          (LaurentSeries.shiftPoly n G)‖ ^ (1 : ℝ) ≤
        (2 : ℝ) ^ ((1 : ℝ) * (n : ℕ))) ∧
      (∑ i ∈ Finset.Icc 1 (n / 2),
          ∑ D ∈ monicPolysOfNatDegree F i,
            (UniqueFactorizationMonoid.moebius D : ℝ) *
              μ.real {ω' | D ^ 2 ∣ monicOfCoeffs n (fun k ↦ ζ k ω')} ≤ ωq⁻¹) ∧
      (1 / (2 * (Nat.card F : ℝ) ^ (((1 : ℝ) / 8) * (n : ℕ))) + 1 / (2 * ωq) <
        |μ.real {ω' | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω')).discr} - 1 / 2|) := by
  classical
  obtain ⟨p, hp_ge, hp_pr⟩ := Nat.exists_infinite_primes (max (Nat.ceil C) 256)
  have _ : Fact p.Prime := ⟨hp_pr⟩
  let F : Type := ZMod p
  have hp_ge_256 : 256 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hp_ge_C : C ≤ (Nat.card F : ℝ) := by
    rw [Nat.card_zmod]
    exact (Nat.le_ceil C).trans (by exact_mod_cast le_trans (le_max_left _ _) hp_ge)
  have hchar : ringChar F ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  let n : ℕ := 2 * p
  have hn2 : 2 ≤ n := by omega
  let ν : ℕ → Measure F := fun k ↦
    if k < 2 then Measure.dirac (0 : F) else Measure.uniformOfFinset (Finset.univ : Finset F)
  have hν_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ by
    dsimp only [ν]
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_uniformOfFinset_univ
  let μ : Measure (ℕ → F) := Measure.infinitePi ν
  have hμ_prob : IsProbabilityMeasure μ := @isProbabilityMeasure_infinitePi_of F _ ν hν_prob
  let ζ : ℕ → (ℕ → F) → F := fun k ω' ↦ ω' k
  have hzero01_prob : μ {ω' : ℕ → F | ω' 0 = 0 ∧ ω' 1 = 0} = 1 := by
    have hset : {ω' : ℕ → F | ω' 0 = 0 ∧ ω' 1 = 0} =
        (Finset.range 2 : Set ℕ).pi (fun _ ↦ {(0 : F)}) := by
      ext ω'
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
        Set.mem_singleton_iff]
      constructor
      · intro ⟨h0, h1⟩ k hk
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> assumption
      · intro h
        exact ⟨h 0 (by omega), h 1 (by omega)⟩
    rw [hset, @Measure.infinitePi_pi _ _ _ ν hν_prob _ _ (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hprod : ∏ k ∈ Finset.range 2, ν k {(0 : F)} = ∏ _k ∈ Finset.range 2, (1 : ℝ≥0∞) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk2 : k < 2 := Finset.mem_range.mp hk
      dsimp only [ν]
      rw [ite_eq_left hk2]
      simp
    rw [hprod, Finset.prod_const_one]
  refine ⟨F, inferInstance, inferInstance, inferInstance, n,
    ℕ → F, inferInstance, μ, hμ_prob, ζ, 100,
    hchar, hn2, hp_ge_C, by norm_num,
    @iIndepFun_infinitePi_eval F _ ν hν_prob,
    fun m ↦ measurable_pi_apply m, ?_, ?_, ?_⟩
  · -- Condition 1: exact L¹ Fourier norm equals p ^ 2 ≤ 2 ^ (2 * p)
    have hsum_eq := l1_norm_dirac01_field (p := p) hn2
    dsimp only [μ, ζ, ν]
    rw [hsum_eq, one_mul, Real.rpow_natCast]
    have hp_lt_2p : p ≤ 2 ^ p := le_of_lt Nat.lt_two_pow_self
    have hp_sq_le : (p ^ 2 : ℕ) ≤ 2 ^ n := by
      calc p ^ 2 ≤ (2 ^ p) ^ 2 := Nat.pow_le_pow_left hp_lt_2p 2
        _ = 2 ^ (p * 2) := (pow_mul 2 p 2).symm
        _ = 2 ^ n := by rw [mul_comm]
    exact_mod_cast hp_sq_le
  · -- Condition 2 (literal, without absolute value): equals -1 ≤ 100⁻¹
    have hmoeb_prob :
        μ.real {ω' : ℕ → F |
          UniqueFactorizationMonoid.moebius (monicOfCoeffs n (fun k ↦ ζ k ω')) = 0} = 1 := by
      have hsub : {ω' : ℕ → F | ω' 0 = 0 ∧ ω' 1 = 0} ⊆
          {ω' : ℕ → F |
            UniqueFactorizationMonoid.moebius (monicOfCoeffs n (fun k ↦ ζ k ω')) = 0} := by
        intro ω' ⟨h0, h1⟩
        rw [Set.mem_ofPred_eq, moebius_eq_zero_iff_not_squarefree]
        intro hsf
        have hdvd := X_sq_dvd_monicOfCoeffs_of_coeff_zero_one (F := F) hn2 h0 h1
        exact not_isUnit_X (hsf X (by simpa [sq] using hdvd))
      have heq1 : μ {ω' : ℕ → F |
          UniqueFactorizationMonoid.moebius (monicOfCoeffs n (fun k ↦ ζ k ω')) = 0} = 1 :=
        le_antisymm prob_le_one (hzero01_prob ▸ measure_mono hsub)
      rw [measureReal_def, heq1, ENNReal.toReal_one]
    have hformula := measureReal_inter_moebius_eq_zero (F := F) (μ := μ)
      (fun ω' ↦ monicOfCoeffs n (fun k ↦ ζ k ω'))
      (fun ω' ↦ monicOfCoeffs_mem_monicPolysOfNatDegree n _)
      (fun P hP ↦ measurableSet_infinitePi_monicOfCoeffs_eq hP)
      MeasurableSet.univ
    simp only [Set.univ_inter] at hformula
    rw [hmoeb_prob] at hformula
    linarith
  · -- Conclusion failure: X^2 ∣ f a.s. ⇒ discr = 0 a.s. ⇒ |ℙ(discr = □) - 1/2| = 1/2
    have hdiscr_prob :
        μ.real {ω' : ℕ → F | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω')).discr} = 1 := by
      have hsub : {ω' : ℕ → F | ω' 0 = 0 ∧ ω' 1 = 0} ⊆
          {ω' : ℕ → F | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω')).discr} := by
        intro ω' ⟨h0, h1⟩
        rw [Set.mem_ofPred_eq]
        have hdvd := X_sq_dvd_monicOfCoeffs_of_coeff_zero_one (F := F) hn2 h0 h1
        rw [discr_eq_zero_of_X_sq_dvd_monic (monicOfCoeffs_monic n _) hdvd]
        exact IsSquare.zero
      have heq1 : μ {ω' : ℕ → F | IsSquare (monicOfCoeffs n (fun k ↦ ζ k ω')).discr} = 1 :=
        le_antisymm prob_le_one (hzero01_prob ▸ measure_mono hsub)
      rw [measureReal_def, heq1, ENNReal.toReal_one]
    rw [hdiscr_prob, Nat.card_zmod]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hexp_ge1 : (1 : ℝ) ≤ ((1 : ℝ) / 8) * (n : ℕ) := by
      have hn_ge : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 8 ≤ n)
      linarith
    have hp_rpow : (256 : ℝ) ≤ (p : ℝ) ^ (((1 : ℝ) / 8) * (n : ℕ)) := by
      calc (256 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge_256
        _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ (((1 : ℝ) / 8) * (n : ℕ)) :=
          Real.rpow_le_rpow_of_exponent_le hp1 hexp_ge1
    have hterm1 : 1 / (2 * (p : ℝ) ^ (((1 : ℝ) / 8) * (n : ℕ))) ≤ 1 / 512 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hhalf : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [hhalf]
    linarith

end CounterexampleProp23

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

section IntendedDomainWitnesses

/-- **Joint intended-domain non-vacuity witness for the symmetric integer box model.**
For every degree `n ≥ 9` and every box radius `L ≥ 1`, there exist a genuine probability space
`(Ω, μ)` (`Ω = ℕ → ℤ`) and an infinite sequence `ζ : ℕ → Ω → ℤ` of mutually independent random
variables uniformly distributed on `[-L, L] ∩ ℤ = Finset.Ioc (-L - 1) (-L - 1 + (2 * L + 1))`
(of length `2 * L + 1 ≥ 3`), such that every realization `monicOfCoeffs n (fun k ↦ ζ k ω)` is
monic of exact degree `n > 8`. -/
theorem intended_domain_uniform_box_witness (n : ℕ) (hn : 9 ≤ n) (L : ℕ) (hL : 1 ≤ L) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ζ : ℕ → Ω → ℤ),
      8 < n ∧ 3 ≤ 2 * L + 1 ∧ iIndepFun ζ μ ∧
      (∀ k : ℕ, IsUniformIntIoc μ (ζ k) (-(L : ℤ) - 1) (2 * L + 1)) ∧
      (∀ k : ℕ, ∀ z : ℤ,
        μ (ζ k ⁻¹' {z}) =
          if z ∈ Finset.Icc (-(L : ℤ)) L then ((2 * L + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) ∧
      (∀ ω : Ω,
        (monicOfCoeffs n (fun k ↦ ζ k ω)).Monic ∧
          (monicOfCoeffs n (fun k ↦ ζ k ω)).natDegree = n) := by
  have hlen3 : 3 ≤ 2 * L + 1 := by omega
  have hlen : 0 < 2 * L + 1 := by omega
  obtain ⟨μ, hμ_prob, hind, hunif⟩ :=
    exists_iIndepFun_isUniformIntIoc (-(L : ℤ) - 1) (2 * L + 1) hlen
  refine ⟨ℕ → ℤ, inferInstance, μ, hμ_prob, fun k ω ↦ ω k,
    by omega, hlen3, hind, hunif, fun k z ↦ (hunif k).symmetric_box z,
    fun ω ↦ ⟨monicOfCoeffs_monic n _, natDegree_monicOfCoeffs n _⟩⟩

/-- **Joint intended-domain witness in the slow-growth regime (`L < n ^ 7`).**
At `n = 4096` and `L = 100000`, the symmetric box `[-L, L] ∩ ℤ` (of length `2 * L + 1 = 200001`
and shift `a = -100001`) simultaneously satisfies `8 < n`, `33730 ≤ 2 * L + 1 < n ^ 7`,
`|(a : ℝ)| ≤ (1 / 2) * Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3))`, and is realized by a genuine
infinite product probability space with i.i.d. uniform integer coefficients. -/
theorem intended_domain_slow_growth_witness :
    ∃ (n L : ℕ) (a : ℤ)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ζ : ℕ → Ω → ℤ),
      8 < n ∧ 33730 ≤ 2 * L + 1 ∧ 2 * L + 1 < n ^ 7 ∧
      |(a : ℝ)| ≤ (1 / 2 : ℝ) * Real.exp ((n : ℝ) ^ ((1 : ℝ) / 3)) ∧
      iIndepFun ζ μ ∧
      (∀ k : ℕ, IsUniformIntIoc μ (ζ k) a (2 * L + 1)) := by
  obtain ⟨Ω, _, μ, hμ_prob, ζ, hn8, _, hind, hunif, _, _⟩ :=
    intended_domain_uniform_box_witness 4096 (by norm_num) 100000 (by norm_num)
  refine ⟨4096, 100000, -(100000 : ℤ) - 1, Ω, inferInstance, μ, hμ_prob, ζ,
    hn8, by norm_num, by norm_num, ?_, hind, hunif⟩
  have h16 : ((4096 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = 16 := by
    have h4096 : ((4096 : ℕ) : ℝ) = (16 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h4096, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have he25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have he16_big : (200002 : ℝ) ≤ Real.exp 16 := by
    have h1 : (Real.exp 1) ^ (16 : ℕ) = Real.exp 16 := by
      rw [← Real.exp_nat_mul]
      norm_num
    calc (200002 : ℝ) ≤ (5 / 2 : ℝ) ^ (16 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (16 : ℕ) := pow_le_pow_left₀ (by norm_num) he25 16
      _ = Real.exp 16 := h1
  rw [h16]
  have habs : |((-(100000 : ℤ) - 1 : ℤ) : ℝ)| = 100001 := by norm_num
  rw [habs]
  linarith

end IntendedDomainWitnesses

end Papers.arxiv_2404_13559
