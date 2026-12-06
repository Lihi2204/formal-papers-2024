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

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2404_13559.SquarefreeIndicator

import Mathlib.Tactic.Positivity

/-!
# Parseval–Hölder Bounds and Finite-Field Discriminant Expansions

This module formalizes the pillar-free Fourier, Parseval, and Hölder estimates of Sections 3.3
and 3.4 of Lior Bary-Soroker and Noam Goldgraber, *Full Galois groups of polynomials with slowly
growing coefficients* (`arXiv:2404.13559`), strictly under standard Lean axioms:

1. **Multi-prime non-squarefree sum**: bounds
   `|∑_{Q ⊆ P} 𝔼_P(η_Q)| = ∑_{Q ⊆ P} 𝔼_P(η_Q) ≤ ∏_{p ∈ P} (1 + ω(p)⁻¹)` under the
   square-divisor alternating-sum condition.
2. **Parseval–Hölder evaluation of `𝔼_P(μ_Q)`**: expresses `𝔼_P(μ_Q)` via
   multi-prime Parseval on the subset-supported filter `{G ∈ 𝕄_{P, n} | ∀ p ∉ Q, G_p = X^n}`
   (of cardinality `(∏_{p ∈ Q} p)^n`) and derives the conjugate Hölder bound for `1 < γ`
   (`δ = γ / (γ - 1)`) as well as the `γ = 1` (`L¹`–`L^∞`) endpoint.
3. **Single-field expansion and Hölder estimate**:
   formalizes `ℙ(disc(f) = □) = 1/2 + (-1)^n / 2 · 𝔼_F(μ_F) + 1/2 · ℙ(μ_F(f) = 0)` over odd
   finite fields, the single-field Parseval–Hölder bound on `|𝔼_F(μ_F)|`, and the alternating
   square-divisor identity for `ℙ(μ_F(f) = 0)`.

## Main declarations

* `Papers.arxiv_2404_13559.sum_prod_inv_eq_prod_one_add`,
  `Papers.arxiv_2404_13559.abs_sum_pushforwardExpect_multiNonSqFreeInd_eq`,
  `Papers.arxiv_2404_13559.sum_pushforwardExpect_multiNonSqFreeInd_le_prod`,
  `Papers.arxiv_2404_13559.abs_sum_pushforwardExpect_multiNonSqFreeInd_le_prod`.
* `Papers.arxiv_2404_13559.pushforwardExpect_multiMoebius_eq_parseval`,
  `Papers.arxiv_2404_13559.multiMonicFourier_multiMoebius_subset`,
  `Papers.arxiv_2404_13559.pushforwardExpect_multiMoebius_eq_subset_sum`,
  `Papers.arxiv_2404_13559.card_filter_multiMonicPolys_eq_prod_pow`.
* `Papers.arxiv_2404_13559.abs_pushforwardExpect_multiMoebius_le_holder`,
  `Papers.arxiv_2404_13559.abs_pushforwardExpect_multiMoebius_le_of_sup`,
  `Papers.arxiv_2404_13559.abs_pushforwardExpect_multiMoebius_le_one`.
* `Papers.arxiv_2404_13559.fieldPushforwardExpect_isSquare_discr_eq`,
  `Papers.arxiv_2404_13559.abs_fieldPushforwardExpect_isSquare_discr_sub_half_le`,
  `Papers.arxiv_2404_13559.fieldPushforwardExpect_moebius_eq_parseval`,
  `Papers.arxiv_2404_13559.abs_fieldPushforwardExpect_moebius_le_holder`,
  `Papers.arxiv_2404_13559.abs_fieldPushforwardExpect_moebius_le_of_sup`,
  `Papers.arxiv_2404_13559.abs_fieldPushforwardExpect_moebius_le_one`,
  `Papers.arxiv_2404_13559.abs_measureReal_moebius_eq_zero_eq`.

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Section 3.3: `abs_sum_pushforwardExpect_multiNonSqFreeInd_eq`,
  `sum_pushforwardExpect_multiNonSqFreeInd_le_prod`,
  `abs_sum_pushforwardExpect_multiNonSqFreeInd_le_prod`.
* Section 3.3:
  `pushforwardExpect_multiMoebius_eq_parseval`,
  `pushforwardExpect_multiMoebius_eq_subset_sum`.
* Section 3.3: `card_filter_multiMonicPolys_eq_prod_pow`,
  `abs_pushforwardExpect_multiMoebius_le_holder`, `abs_pushforwardExpect_multiMoebius_le_of_sup`,
  `abs_pushforwardExpect_multiMoebius_le_one`.
* Section 3.4:
  `fieldPushforwardExpect_isSquare_discr_eq`,
  `abs_fieldPushforwardExpect_isSquare_discr_sub_half_le`,
  `fieldPushforwardExpect_moebius_eq_parseval`,
  `abs_fieldPushforwardExpect_moebius_le_holder`,
  `abs_fieldPushforwardExpect_moebius_le_one`, `abs_measureReal_moebius_eq_zero_eq`.

## Formalization Notes

None (avoids `\label{eq:bd_S}`, documented in `README.md#formalization-notes`).
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped Polynomial LaurentSeries ENNReal

namespace Papers.arxiv_2404_13559

/-! ### 1. Section 3.3 Non-Squarefree Subset Sum -/

section BoundOnEta

/-- Algebraic identity: `∑_{Q ⊆ P} ∏_{p ∈ Q} (ω p)⁻¹ = ∏_{p ∈ P} (1 + (ω p)⁻¹)`. -/
theorem sum_prod_inv_eq_prod_one_add (P : Finset Nat.Primes) (ω : Nat.Primes → ℝ) :
    (∑ Q : Finset P, ∏ p ∈ Q, (ω p.1)⁻¹) = ∏ p ∈ P, (1 + (ω p)⁻¹) := by
  have h1 : (∏ p : P, ((1 : ℝ) + (ω p.1)⁻¹)) = ∑ Q : Finset P, ∏ p ∈ Q, (ω p.1)⁻¹ := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  rw [← h1]
  exact Finset.prod_coe_sort P (fun p : Nat.Primes ↦ 1 + (ω p)⁻¹)

/-- Nonnegativity identity (`\label{eq:boundoneta}` left equality):
`|∑_{Q ⊆ P} 𝔼_P(η_Q)| = ∑_{Q ⊆ P} 𝔼_P(η_Q)`. -/
theorem abs_sum_pushforwardExpect_multiNonSqFreeInd_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (n : ℕ) :
    |∑ Q : Finset P, pushforwardExpect μ f P n (multiNonSqFreeInd Q)| =
      ∑ Q : Finset P, pushforwardExpect μ f P n (multiNonSqFreeInd Q) := by
  refine abs_of_nonneg (Finset.sum_nonneg fun Q _ ↦ ?_)
  rw [pushforwardExpect_def]
  exact Finset.sum_nonneg fun F _ ↦
    mul_nonneg (pushforwardProb_nonneg μ f P F) (multiNonSqFreeInd_nonneg Q F)

/-- Upper bound: under the square-divisor alternating-sum condition
`|nonSqFreeAlternatingSum μ f P Q n| ≤ ∏ p ∈ Q, (ω p)⁻¹`,
`∑_{Q ⊆ P} 𝔼_P(η_Q) ≤ ∏_{p ∈ P} (1 + (ω p)⁻¹)`. -/
theorem sum_pushforwardExpect_multiNonSqFreeInd_le_prod {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (n : ℕ)
    (hmem : ∀ ω, multiReduce P (f ω) ∈ multiMonicPolys P n)
    (hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω | multiReduce P (f ω) = F})
    (ω : Nat.Primes → ℝ)
    (hcond3 : ∀ Q : Finset P, |nonSqFreeAlternatingSum μ f P Q n| ≤ ∏ p ∈ Q, (ω p.1)⁻¹) :
    ∑ Q : Finset P, pushforwardExpect μ f P n (multiNonSqFreeInd Q) ≤
      ∏ p ∈ P, (1 + (ω p)⁻¹) := by
  calc ∑ Q : Finset P, pushforwardExpect μ f P n (multiNonSqFreeInd Q)
      = ∑ Q : Finset P, |nonSqFreeAlternatingSum μ f P Q n| :=
        Finset.sum_congr rfl fun Q _ ↦ abs_pushforwardExpect_multiNonSqFreeInd_eq f P Q n hmem hmeas
    _ ≤ ∑ Q : Finset P, ∏ p ∈ Q, (ω p.1)⁻¹ := Finset.sum_le_sum fun Q _ ↦ hcond3 Q
    _ = ∏ p ∈ P, (1 + (ω p)⁻¹) := sum_prod_inv_eq_prod_one_add P ω

/-- Absolute-value form of `\label{eq:boundoneta}`:
`|∑_{Q ⊆ P} 𝔼_P(η_Q)| ≤ ∏_{p ∈ P} (1 + (ω p)⁻¹)`. -/
theorem abs_sum_pushforwardExpect_multiNonSqFreeInd_le_prod {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (n : ℕ)
    (hmem : ∀ ω, multiReduce P (f ω) ∈ multiMonicPolys P n)
    (hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω | multiReduce P (f ω) = F})
    (ω : Nat.Primes → ℝ)
    (hcond3 : ∀ Q : Finset P, |nonSqFreeAlternatingSum μ f P Q n| ≤ ∏ p ∈ Q, (ω p.1)⁻¹) :
    |∑ Q : Finset P, pushforwardExpect μ f P n (multiNonSqFreeInd Q)| ≤
      ∏ p ∈ P, (1 + (ω p)⁻¹) := by
  rw [abs_sum_pushforwardExpect_multiNonSqFreeInd_eq]
  exact sum_pushforwardExpect_multiNonSqFreeInd_le_prod f P n hmem hmeas ω hcond3

end BoundOnEta

/-! ### 2. Multi-Prime Parseval and Subset-Filter Evaluation -/

section MultiPrimeParseval

private lemma prod_primes_pos_aux (P : Finset Nat.Primes) :
    0 < ∏ p ∈ P, (p : ℕ) :=
  Finset.prod_pos fun p _ ↦ p.2.pos

private lemma prod_primes_coe_pos (Q : Finset Nat.Primes) (S : Finset Q) :
    0 < ∏ p ∈ S, (p.1 : ℕ) :=
  Finset.prod_pos fun p _ ↦ p.1.2.pos

/-- **Section 3.3 Parseval identity**:
`𝔼_P(μ_Q) = P⁻ⁿ ∑_{G ∈ 𝕄_{P, n}} ℙ̂_P(T⁻ⁿ G) · μ̂_Q(-T⁻ⁿ G)`. -/
theorem pushforwardExpect_multiMoebius_eq_parseval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (Q : Finset P) (n : ℕ) :
    ((pushforwardExpect μ f P n (multiMoebius Q) : ℝ) : ℂ) =
      (((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n)⁻¹ *
        ∑ G ∈ multiMonicPolys P n,
          multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
            multiMonicFourier P n (fun F ↦ (multiMoebius Q F : ℂ))
              (fun p ↦ -LaurentSeries.shiftPoly n (G p)) := by
  have hlhs :
      ((pushforwardExpect μ f P n (multiMoebius Q) : ℝ) : ℂ) =
        ∑ F ∈ multiMonicPolys P n,
          (pushforwardProb μ f P F : ℂ) * (multiMoebius Q F : ℂ) := by
    rw [pushforwardExpect_def]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hlhs, multiMonicFourier_parseval P n]

/-- Factorization of the multi-prime Fourier transform of `μ_Q` at `-T⁻ⁿ G` (`main.tex:454-456`):
vanishes unless `G_p = X^n` for all `p ∉ Q`, in which case it equals
`(∏_{p ∈ P \ Q} p)^n · ∏_{p ∈ Q} moebiusFourier (ZMod p) n (-T⁻ⁿ G_p)`. -/
theorem multiMonicFourier_multiMoebius_subset {P : Finset Nat.Primes} (Q : Finset P) {n : ℕ}
    {G : ∀ p : P, (ZMod (p.1 : ℕ))[X]} (hG : G ∈ multiMonicPolys P n)
    [Decidable (∀ p : P, p ∉ Q → G p = X ^ n)] :
    multiMonicFourier P n (fun F ↦ (multiMoebius Q F : ℂ))
        (fun p ↦ -LaurentSeries.shiftPoly n (G p)) =
      if ∀ p : P, p ∉ Q → G p = X ^ n then
        (((∏ p ∈ P \ Q.image Subtype.val, (p : ℕ) : ℕ) : ℂ) ^ n) *
          ∏ p ∈ Q, moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))
      else 0 := by
  classical
  let Q' : Finset Nat.Primes := Q.image Subtype.val
  have hQ' : Q' ⊆ P := Finset.image_subset_iff.mpr fun p _ ↦ p.2
  let η : ∀ p : Nat.Primes, (ZMod (p : ℕ))[X] → ℂ :=
    fun _ f ↦ (UniqueFactorizationMonoid.moebius f : ℂ)
  have hweight :
      (fun F : ∀ p : P, (ZMod (p.1 : ℕ))[X] ↦ (multiMoebius Q F : ℂ)) =
        fun F ↦ ∏ p ∈ Q'.attach, η p.1 (F ⟨p.1, hQ' p.2⟩) := by
    funext F
    simp only [multiMoebius_def, Complex.ofReal_prod, η]
    symm
    refine Finset.prod_bij (fun p _ ↦ (⟨p.1, hQ' p.2⟩ : P))
      (fun p _ ↦ by
        obtain ⟨q, hqQ, hqeq⟩ := Finset.mem_image.mp p.2
        have hsub : (⟨p.1, hQ' p.2⟩ : P) = q := Subtype.ext hqeq.symm
        rw [hsub]
        exact hqQ)
      (fun _ _ _ _ hab ↦ Subtype.ext (congrArg (fun x : P ↦ x.1) hab))
      (fun q hqQ ↦ ⟨⟨q.1, Finset.mem_image.mpr ⟨q, hqQ, rfl⟩⟩, Finset.mem_attach _ _,
        Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hweight, multiMonicFourier_subset_prod_neg_shiftPoly hQ' η hG]
  have hiff : (∀ p : P, p.1 ∉ Q' → G p = X ^ n) ↔ ∀ p : P, p ∉ Q → G p = X ^ n := by
    constructor
    · intro h p hpQ
      exact h p fun hpQ' ↦ by
        obtain ⟨q, hqQ, hqeq⟩ := Finset.mem_image.mp hpQ'
        have hsub : q = p := Subtype.ext hqeq
        exact hpQ (hsub ▸ hqQ)
    · intro h p hpQ'
      exact h p fun hpQ ↦ hpQ' (Finset.mem_image.mpr ⟨p, hpQ, rfl⟩)
  by_cases hcond : ∀ p : P, p ∉ Q → G p = X ^ n
  · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
    congr 1
    refine Finset.prod_bij (fun p _ ↦ (⟨p.1, hQ' p.2⟩ : P))
      (fun p _ ↦ by
        obtain ⟨q, hqQ, hqeq⟩ := Finset.mem_image.mp p.2
        have hsub : (⟨p.1, hQ' p.2⟩ : P) = q := Subtype.ext hqeq.symm
        rw [hsub]
        exact hqQ)
      (fun _ _ _ _ hab ↦ Subtype.ext (congrArg (fun x : P ↦ x.1) hab))
      (fun q hqQ ↦ ⟨⟨q.1, Finset.mem_image.mpr ⟨q, hqQ, rfl⟩⟩, Finset.mem_attach _ _,
        Subtype.ext rfl⟩)
      (fun _ _ ↦ (moebiusFourier_def _ _ _).symm)
  · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]

private lemma prod_sdiff_mul_prod_coe_eq (P : Finset Nat.Primes) (Q : Finset P) :
    (∏ p ∈ P \ Q.image Subtype.val, (p : ℕ)) * (∏ p ∈ Q, (p.1 : ℕ)) =
      ∏ p ∈ P, (p : ℕ) := by
  let Q' : Finset Nat.Primes := Q.image Subtype.val
  have hQ' : Q' ⊆ P := Finset.image_subset_iff.mpr fun p _ ↦ p.2
  have hQ_eq : ∏ p ∈ Q, (p.1 : ℕ) = ∏ p ∈ Q', (p : ℕ) := by
    symm
    refine Finset.prod_image fun a _ b _ hab ↦ Subtype.ext hab
  rw [hQ_eq, Finset.prod_sdiff hQ']

/-- **Section 3.3 subset-supported Parseval evaluation**:
`𝔼_P(μ_Q) = Q_prod⁻ⁿ ∑_{G ∈ 𝕄_{P, n}, ∀ p ∉ Q, G_p = X^n} ℙ̂_P(T⁻ⁿ G) ∏_{p ∈ Q} μ̂_p(-T⁻ⁿ G_p)`. -/
theorem pushforwardExpect_multiMoebius_eq_subset_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (Q : Finset P) (n : ℕ)
    [DecidablePred (fun G : ∀ p : P, (ZMod (p.1 : ℕ))[X] ↦ ∀ p : P, p ∉ Q → G p = X ^ n)] :
    ((pushforwardExpect μ f P n (multiMoebius Q) : ℝ) : ℂ) =
      (((∏ p ∈ Q, (p.1 : ℕ) : ℕ) : ℂ) ^ n)⁻¹ *
        ∑ G ∈ (multiMonicPolys P n).filter (fun G ↦ ∀ p : P, p ∉ Q → G p = X ^ n),
          multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
            ∏ p ∈ Q, moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p)) := by
  classical
  rw [pushforwardExpect_multiMoebius_eq_parseval]
  let Q' : Finset Nat.Primes := Q.image Subtype.val
  let S : Finset (∀ p : P, (ZMod (p.1 : ℕ))[X]) :=
    (multiMonicPolys P n).filter (fun G ↦ ∀ p : P, p ∉ Q → G p = X ^ n)
  let cP : ℂ := ((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n
  let cPQ : ℂ := ((∏ p ∈ P \ Q', (p : ℕ) : ℕ) : ℂ) ^ n
  let cQ : ℂ := ((∏ p ∈ Q, (p.1 : ℕ) : ℕ) : ℂ) ^ n
  have hcP_ne : cP ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (prod_primes_pos_aux P).ne')
  have hcQ_ne : cQ ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (prod_primes_coe_pos P Q).ne')
  have hmul : cPQ * cQ = cP := by
    dsimp only [cPQ, cQ, cP, Q']
    rw [← mul_pow, ← Nat.cast_mul, prod_sdiff_mul_prod_coe_eq]
  have hterm :
      ∀ G ∈ multiMonicPolys P n,
        multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
          multiMonicFourier P n (fun F ↦ (multiMoebius Q F : ℂ))
            (fun p ↦ -LaurentSeries.shiftPoly n (G p)) =
          if ∀ p : P, p ∉ Q → G p = X ^ n then
            cPQ * (multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
              (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
              ∏ p ∈ Q, moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p)))
          else 0 := by
    intro G hG
    rw [multiMonicFourier_multiMoebius_subset Q hG]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  have hc_eq : cP⁻¹ * cPQ = cQ⁻¹ := by
    rw [← hmul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hcPQ_ne_aux, mul_one]
  · rw [← mul_assoc, hc_eq]
  where
    hcPQ_ne_aux : (((∏ p ∈ P \ Q.image Subtype.val, (p : ℕ) : ℕ) : ℂ) ^ n) ≠ 0 :=
      pow_ne_zero n (Nat.cast_ne_zero.mpr (prod_primes_pos_aux (P \ Q.image Subtype.val)).ne')

end MultiPrimeParseval

/-! ### 3. Subset-Filter Cardinality and Hölder Estimates -/

section HolderBounds

/-- Exact cardinality of the subset-supported Fourier slice:
`#{G ∈ 𝕄_{P, n} | ∀ p ∉ Q, G_p = X^n} = (∏_{p ∈ Q} p)^n`. -/
theorem card_filter_multiMonicPolys_eq_prod_pow (P : Finset Nat.Primes) (Q : Finset P) (n : ℕ)
    [DecidablePred (fun G : ∀ p : P, (ZMod (p.1 : ℕ))[X] ↦ ∀ p : P, p ∉ Q → G p = X ^ n)] :
    ((multiMonicPolys P n).filter (fun G ↦ ∀ p : P, p ∉ Q → G p = X ^ n)).card =
      (∏ p ∈ Q, (p.1 : ℕ)) ^ n := by
  classical
  let SQ := (multiMonicPolys P n).filter (fun G ↦ ∀ p : P, p ∉ Q → G p = X ^ n)
  let TQ : Finset (∀ q : Q, (ZMod (q.1.1 : ℕ))[X]) :=
    Fintype.piFinset fun q : Q ↦ monicPolysOfNatDegree (ZMod (q.1.1 : ℕ)) n
  let e : {G // G ∈ SQ} ≃ {H // H ∈ TQ} :=
    { toFun := fun G ↦
        ⟨fun q ↦ G.1 q.1, by
          have hmem := (mem_multiMonicPolys P n).mp (Finset.mem_filter.mp G.2).1
          rw [Fintype.mem_piFinset]
          intro q
          exact (mem_monicPolysOfNatDegree n).mpr (hmem q.1)⟩
      invFun := fun H ↦
        ⟨fun p ↦ if hp : p ∈ Q then H.1 ⟨p, hp⟩ else X ^ n, by
          rw [Finset.mem_filter, mem_multiMonicPolys]
          refine ⟨fun p ↦ ?_, fun p hp ↦ ?_⟩
          · by_cases hp : p ∈ Q
            · simp only [dite_eq_left hp]
              exact (mem_monicPolysOfNatDegree n).mp ((Fintype.mem_piFinset.mp H.2) ⟨p, hp⟩)
            · simp only [dite_eq_right hp]
              exact ⟨monic_X_pow n, natDegree_X_pow n⟩
          · simp only [dite_eq_right hp]⟩
      left_inv := fun G ↦ Subtype.ext <| funext fun p ↦ by
        by_cases hp : p ∈ Q
        · simp only [dite_eq_left hp]
        · simp only [dite_eq_right hp]
          exact ((Finset.mem_filter.mp G.2).2 p hp).symm
      right_inv := fun H ↦ Subtype.ext <| funext fun q ↦ by
        simp only [dite_eq_left q.2] }
  have hcard : SQ.card = TQ.card := by
    rw [← Fintype.card_coe SQ, ← Fintype.card_coe TQ]
    exact Fintype.card_congr e
  change SQ.card = (∏ p ∈ Q, (p.1 : ℕ)) ^ n
  rw [hcard]
  have hTQ : TQ.card = ∏ q : Q, (monicPolysOfNatDegree (ZMod (q.1.1 : ℕ)) n).card :=
    Fintype.card_piFinset _
  rw [hTQ]
  have h1 :
      (∏ q : Q, (monicPolysOfNatDegree (ZMod (q.1.1 : ℕ)) n).card) =
        ∏ q : Q, (q.1.1 : ℕ) ^ n :=
    Finset.prod_congr rfl fun q _ ↦ by rw [card_monicPolysOfNatDegree, Nat.card_zmod]
  rw [h1, Finset.prod_pow Finset.univ n (fun q : Q ↦ (q.1.1 : ℕ))]
  exact congrArg (· ^ n) (Finset.prod_coe_sort Q (fun q : P ↦ (q.1 : ℕ)))

/-- **Multi-prime Hölder bound (`1 < γ`)**:
with conjugate exponent `δ = γ / (γ - 1)`,
`|𝔼_P(μ_Q)| ≤ Q_prod⁻ⁿ · (∑_{G ∈ S_Q} ‖ℙ̂_P(T⁻ⁿ G)‖^γ)^(1/γ) ·`
`(∑_{G ∈ S_Q} (∏_{p ∈ Q} ‖μ̂_p(-T⁻ⁿ G_p)‖)^δ)^(1/δ)`. -/
theorem abs_pushforwardExpect_multiMoebius_le_holder {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (Q : Finset P) (n : ℕ)
    {γ : ℝ} (hγ : 1 < γ)
    [DecidablePred (fun G : ∀ p : P, (ZMod (p.1 : ℕ))[X] ↦ ∀ p : P, p ∉ Q → G p = X ^ n)] :
    let δ : ℝ := γ / (γ - 1)
    let SQ := (multiMonicPolys P n).filter (fun G ↦ ∀ p : P, p ∉ Q → G p = X ^ n)
    |pushforwardExpect μ f P n (multiMoebius Q)| ≤
      (((∏ p ∈ Q, (p.1 : ℕ) : ℝ) ^ n))⁻¹ *
        (∑ G ∈ SQ,
          ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ γ) ^ (1 / γ) *
        (∑ G ∈ SQ,
          (∏ p ∈ Q, ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖) ^ δ) ^
          (1 / δ) := by
  classical
  intro δ SQ
  have hconj : Real.HolderConjugate γ δ :=
    (Real.holderConjugate_iff_eq_conjExponent hγ).mpr rfl
  have hnorm_eq :
      |pushforwardExpect μ f P n (multiMoebius Q)| =
        ‖((pushforwardExpect μ f P n (multiMoebius Q) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, pushforwardExpect_multiMoebius_eq_subset_sum μ f P Q n]
  have hQ_cast :
      ‖(((∏ p ∈ Q, (p.1 : ℕ) : ℕ) : ℂ) ^ n)⁻¹‖ = ((∏ p ∈ Q, (p.1 : ℕ) : ℝ) ^ n)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast, Nat.cast_prod]
  rw [norm_mul, hQ_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htri :
      ‖∑ G ∈ SQ,
          multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
          ∏ p ∈ Q, moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖ ≤
        ∑ G ∈ SQ,
          ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ *
          ∏ p ∈ Q, ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun G _ ↦ ?_)
    rw [norm_mul, norm_prod]
  exact htri.trans (Real.inner_le_Lp_mul_Lq_of_nonneg SQ hconj
    (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- **Multi-prime `L^γ`–`L^∞` estimate (`1 < γ`, `main.tex:474`)**: if `B : Nat.Primes → ℝ` bounds
`‖moebiusFourier (ZMod p) n (-T⁻ⁿ G)‖ ≤ B p` uniformly on `G ∈ 𝕄_{F_p, n}` (`0 ≤ B p`) and
`∑_{G ∈ 𝕄_{P, n}} ‖ℙ̂_P(T⁻ⁿ G)‖^γ ≤ α ^ (γ * n)` with `0 ≤ α`, then with `δ = γ / (γ - 1)`,
`|𝔼_P(μ_Q)| ≤ ((∏_{p ∈ Q} p)^n) ^ (1 / δ - 1) * α ^ n * ∏_{p ∈ Q} B p`. -/
theorem abs_pushforwardExpect_multiMoebius_le_of_sup {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (Q : Finset P) (n : ℕ)
    {γ α : ℝ} (hγ : 1 < γ) (hα : 0 ≤ α)
    (hLgamma :
      ∑ G ∈ multiMonicPolys P n,
        ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
          (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ γ ≤
        α ^ (γ * (n : ℝ)))
    (B : Nat.Primes → ℝ) (hB_nn : ∀ p ∈ Q, 0 ≤ B p.1)
    (hB : ∀ p ∈ Q, ∀ G ∈ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n,
      ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n G)‖ ≤ B p.1) :
    let δ : ℝ := γ / (γ - 1)
    |pushforwardExpect μ f P n (multiMoebius Q)| ≤
      (((∏ p ∈ Q, (p.1 : ℕ) : ℝ) ^ n) ^ (1 / δ - 1)) * α ^ n * ∏ p ∈ Q, B p.1 := by
  classical
  intro δ
  set SQ := (multiMonicPolys P n).filter (fun G ↦ ∀ p : P, p ∉ Q → G p = X ^ n)
  set Qprod : ℝ := (∏ p ∈ Q, (p.1 : ℕ) : ℝ)
  have hQprod_pos : 0 < Qprod := by
    dsimp only [Qprod]
    exact_mod_cast prod_primes_coe_pos P Q
  have hQpow_pos : 0 < Qprod ^ n := pow_pos hQprod_pos n
  have hconj : Real.HolderConjugate γ δ :=
    (Real.holderConjugate_iff_eq_conjExponent hγ).mpr rfl
  have h1 :
      (∑ G ∈ SQ,
          ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ γ) ^ (1 / γ) ≤ α ^ n := by
    have hsub :
        ∑ G ∈ SQ,
            ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
              (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ γ ≤
          ∑ G ∈ multiMonicPolys P n,
            ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
              (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ γ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
    calc (∑ G ∈ SQ,
            ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
              (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ γ) ^ (1 / γ)
        ≤ (α ^ (γ * (n : ℝ))) ^ (1 / γ) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (hsub.trans hLgamma) hconj.one_div_nonneg
      _ = α ^ n := by
          rw [← Real.rpow_mul hα, mul_one_div, mul_div_cancel_left₀ (n : ℝ) hconj.ne_zero,
            Real.rpow_natCast]
  have h2 :
      (∑ G ∈ SQ,
          (∏ p ∈ Q, ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖) ^ δ) ^
          (1 / δ) ≤
        (Qprod ^ n) ^ (1 / δ) * ∏ p ∈ Q, B p.1 := by
    have hpt :
        ∀ G ∈ SQ,
          (∏ p ∈ Q, ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖) ^ δ ≤
            (∏ p ∈ Q, B p.1) ^ δ := by
      intro G hG
      have hGmem := (mem_multiMonicPolys P n).mp (Finset.mem_filter.mp hG).1
      have hprod_le :
          ∏ p ∈ Q, ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖ ≤
            ∏ p ∈ Q, B p.1 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
          hB p hp (G p) ((mem_monicPolysOfNatDegree n).mpr (hGmem p))
      exact Real.rpow_le_rpow
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hprod_le hconj.symm.nonneg
    have hsum2 :
        ∑ G ∈ SQ,
            (∏ p ∈ Q, ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖) ^ δ ≤
          (Qprod ^ n) * (∏ p ∈ Q, B p.1) ^ δ := by
      calc ∑ G ∈ SQ,
              (∏ p ∈ Q, ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖) ^ δ
          ≤ ∑ _ ∈ SQ, (∏ p ∈ Q, B p.1) ^ δ := Finset.sum_le_sum hpt
        _ = (SQ.card : ℝ) * (∏ p ∈ Q, B p.1) ^ δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Qprod ^ n) * (∏ p ∈ Q, B p.1) ^ δ := by
            rw [card_filter_multiMonicPolys_eq_prod_pow P Q n]
            push_cast [Qprod]
            rfl
    have hBprod_nn : 0 ≤ ∏ p ∈ Q, B p.1 := Finset.prod_nonneg hB_nn
    calc (∑ G ∈ SQ,
            (∏ p ∈ Q, ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖) ^ δ) ^
            (1 / δ)
        ≤ ((Qprod ^ n) * (∏ p ∈ Q, B p.1) ^ δ) ^ (1 / δ) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦
              Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _)
            hsum2 hconj.symm.one_div_nonneg
      _ = (Qprod ^ n) ^ (1 / δ) * ((∏ p ∈ Q, B p.1) ^ δ) ^ (1 / δ) :=
          Real.mul_rpow hQpow_pos.le (Real.rpow_nonneg hBprod_nn _)
      _ = (Qprod ^ n) ^ (1 / δ) * ∏ p ∈ Q, B p.1 := by
          rw [← Real.rpow_mul hBprod_nn, mul_one_div, div_self hconj.symm.ne_zero, Real.rpow_one]
  have hhold := abs_pushforwardExpect_multiMoebius_le_holder μ f P Q n hγ
  have hQpow_eq : (∏ p ∈ Q, (p.1 : ℕ) : ℝ) ^ n = Qprod ^ n := by
    simp [Qprod]
  have hexp_eq : (Qprod ^ n)⁻¹ * (Qprod ^ n) ^ (1 / δ) = (Qprod ^ n) ^ (1 / δ - 1) := by
    rw [Real.rpow_sub hQpow_pos, Real.rpow_one, div_eq_mul_inv ((Qprod ^ n) ^ (1 / δ)), mul_comm]
  calc |pushforwardExpect μ f P n (multiMoebius Q)|
      ≤ (Qprod ^ n)⁻¹ *
          (∑ G ∈ SQ,
            ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
              (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ ^ γ) ^ (1 / γ) *
          (∑ G ∈ SQ,
            (∏ p ∈ Q, ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖) ^
              δ) ^ (1 / δ) := by
          simpa only [Nat.cast_prod] using hhold
    _ ≤ (Qprod ^ n)⁻¹ * α ^ n * ((Qprod ^ n) ^ (1 / δ) * ∏ p ∈ Q, B p.1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
          (Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ ↦
              Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) _) _)
          (by positivity)
    _ = ((Qprod ^ n)⁻¹ * (Qprod ^ n) ^ (1 / δ)) * α ^ n * ∏ p ∈ Q, B p.1 := by ring
    _ = ((Qprod ^ n) ^ (1 / δ - 1)) * α ^ n * ∏ p ∈ Q, B p.1 := by rw [hexp_eq]
    _ = (((∏ p ∈ Q, (p.1 : ℕ) : ℝ) ^ n) ^ (1 / δ - 1)) * α ^ n * ∏ p ∈ Q, B p.1 := by
        rw [hQpow_eq]

/-- **Multi-prime `L¹`–`L^∞` endpoint (`γ = 1`)**: if `B : Nat.Primes → ℝ` bounds
`‖moebiusFourier (ZMod p) n (-T⁻ⁿ G)‖ ≤ B p` uniformly on `G ∈ 𝕄_{F_p, n}` (`0 ≤ B p`), then
`|𝔼_P(μ_Q)| ≤ ((∏_{p ∈ Q} p)^n)⁻¹ · (∑_{G ∈ S_Q} ‖ℙ̂_P(T⁻ⁿ G)‖) · ∏_{p ∈ Q} B p`. -/
theorem abs_pushforwardExpect_multiMoebius_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (Q : Finset P) (n : ℕ)
    (B : Nat.Primes → ℝ) (hB_nn : ∀ p ∈ Q, 0 ≤ B p.1)
    (hB : ∀ p ∈ Q, ∀ G ∈ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n,
      ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n G)‖ ≤ B p.1)
    [DecidablePred (fun G : ∀ p : P, (ZMod (p.1 : ℕ))[X] ↦ ∀ p : P, p ∉ Q → G p = X ^ n)] :
    let SQ := (multiMonicPolys P n).filter (fun G ↦ ∀ p : P, p ∉ Q → G p = X ^ n)
    |pushforwardExpect μ f P n (multiMoebius Q)| ≤
      (((∏ p ∈ Q, (p.1 : ℕ) : ℝ) ^ n))⁻¹ *
        (∑ G ∈ SQ,
          ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p))‖) *
        ∏ p ∈ Q, B p.1 := by
  classical
  intro SQ
  have hnorm_eq :
      |pushforwardExpect μ f P n (multiMoebius Q)| =
        ‖((pushforwardExpect μ f P n (multiMoebius Q) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, pushforwardExpect_multiMoebius_eq_subset_sum μ f P Q n]
  have hQ_cast :
      ‖(((∏ p ∈ Q, (p.1 : ℕ) : ℕ) : ℂ) ^ n)⁻¹‖ = ((∏ p ∈ Q, (p.1 : ℕ) : ℝ) ^ n)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast, Nat.cast_prod]
  rw [norm_mul, hQ_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hBprod_nn : 0 ≤ ∏ p ∈ Q, B p.1 := Finset.prod_nonneg hB_nn
  calc ‖∑ G ∈ SQ,
          multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
          ∏ p ∈ Q, moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖
      ≤ ∑ G ∈ SQ,
          ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ *
          ∏ p ∈ Q, ‖moebiusFourier (ZMod (p.1 : ℕ)) n (-LaurentSeries.shiftPoly n (G p))‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun G _ ↦ ?_)
        rw [norm_mul, norm_prod]
    _ ≤ ∑ G ∈ SQ,
          ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p))‖ *
          ∏ p ∈ Q, B p.1 := by
        refine Finset.sum_le_sum fun G hG ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hGmem := (mem_multiMonicPolys P n).mp (Finset.mem_filter.mp hG).1
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦
          hB p hp (G p) ((mem_monicPolysOfNatDegree n).mpr (hGmem p))
    _ = (∑ G ∈ SQ,
          ‖multiMonicFourier P n (fun F ↦ (pushforwardProb μ f P F : ℂ))
            (fun p ↦ LaurentSeries.shiftPoly n (G p))‖) * ∏ p ∈ Q, B p.1 := by
        rw [← Finset.sum_mul]

end HolderBounds

/-! ### 4. Section 3.4 Finite-Field Expansion and Parseval–Hölder Estimate -/

section FiniteFieldBounds

/-- **Finite-field square-discriminant identity**:
over any finite field `F` of odd characteristic,
`ℙ(disc(f) = □) = 1/2 + (-1)^n / 2 · 𝔼_F(μ_F) + 1/2 · ℙ(μ_F(f) = 0)`. -/
theorem fieldPushforwardExpect_isSquare_discr_eq {F : Type*} [Field F] [Finite F]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → F[X]) (n : ℕ) (hchar : ringChar F ≠ 2)
    (hmem : ∀ ω, f ω ∈ monicPolysOfNatDegree F n)
    (hmeas : ∀ G ∈ monicPolysOfNatDegree F n, MeasurableSet {ω | f ω = G}) :
    μ.real {ω | IsSquare (f ω).discr} =
      1 / 2 + (-1 : ℝ) ^ n / 2 *
          fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ)) +
        1 / 2 * μ.real {ω | UniqueFactorizationMonoid.moebius (f ω) = 0} := by
  classical
  have hpoint :
      ∀ G ∈ monicPolysOfNatDegree F n,
        (if IsSquare G.discr then (1 : ℝ) else 0) =
          1 / 2 + (-1 : ℝ) ^ n / 2 * (UniqueFactorizationMonoid.moebius G : ℝ) +
            1 / 2 * (if UniqueFactorizationMonoid.moebius G = 0 then (1 : ℝ) else 0) := by
    intro G hG
    obtain ⟨hGm, hGdeg⟩ := (mem_monicPolysOfNatDegree n).mp hG
    have hss := indicator_isSquare_discr_eq hchar hGm.ne_zero
    rw [hGdeg] at hss
    rw [hss]
    ring
  calc μ.real {ω | IsSquare (f ω).discr}
      = fieldPushforwardExpect μ f n (fun G ↦ if IsSquare G.discr then (1 : ℝ) else 0) :=
        (fieldPushforwardExpect_indicator f n hmem hmeas (fun G ↦ IsSquare G.discr)).symm
    _ = fieldPushforwardExpect μ f n
          (fun G ↦ 1 / 2 + (-1 : ℝ) ^ n / 2 * (UniqueFactorizationMonoid.moebius G : ℝ) +
            1 / 2 * (if UniqueFactorizationMonoid.moebius G = 0 then (1 : ℝ) else 0)) :=
        by
          rw [fieldPushforwardExpect_def, fieldPushforwardExpect_def]
          exact Finset.sum_congr rfl fun G hG ↦
            congrArg (fieldPushforwardProb μ f G * ·) (hpoint G hG)
    _ = fieldPushforwardExpect μ f n (fun _ ↦ 1 / 2) +
          fieldPushforwardExpect μ f n
            (fun G ↦ (-1 : ℝ) ^ n / 2 * (UniqueFactorizationMonoid.moebius G : ℝ)) +
          fieldPushforwardExpect μ f n
            (fun G ↦ 1 / 2 * (if UniqueFactorizationMonoid.moebius G = 0 then (1 : ℝ) else 0)) := by
        rw [fieldPushforwardExpect_add, fieldPushforwardExpect_add]
    _ = 1 / 2 + (-1 : ℝ) ^ n / 2 *
          fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ)) +
          1 / 2 * μ.real {ω | UniqueFactorizationMonoid.moebius (f ω) = 0} := by
        have hconst : fieldPushforwardExpect μ f n (fun _ ↦ (1 / 2 : ℝ)) = 1 / 2 := by
          rw [fieldPushforwardExpect_def, ← Finset.sum_mul,
            sum_fieldPushforwardProb_eq_one f n hmem hmeas, one_mul]
        rw [hconst, fieldPushforwardExpect_const_mul, fieldPushforwardExpect_const_mul,
          fieldPushforwardExpect_indicator f n hmem hmeas]

/-- Centered deviation bound from `\label{eq:bound_prob_finite_field}`:
`|ℙ(disc(f) = □) - 1/2| ≤ 1/2 · |𝔼_F(μ_F)| + 1/2 · ℙ(μ_F(f) = 0)`. -/
theorem abs_fieldPushforwardExpect_isSquare_discr_sub_half_le {F : Type*} [Field F] [Finite F]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → F[X]) (n : ℕ) (hchar : ringChar F ≠ 2)
    (hmem : ∀ ω, f ω ∈ monicPolysOfNatDegree F n)
    (hmeas : ∀ G ∈ monicPolysOfNatDegree F n, MeasurableSet {ω | f ω = G}) :
    |μ.real {ω | IsSquare (f ω).discr} - 1 / 2| ≤
      1 / 2 * |fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ))| +
        1 / 2 * μ.real {ω | UniqueFactorizationMonoid.moebius (f ω) = 0} := by
  rw [fieldPushforwardExpect_isSquare_discr_eq f n hchar hmem hmeas]
  have hsub :
      1 / 2 + (-1 : ℝ) ^ n / 2 *
          fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ)) +
        1 / 2 * μ.real {ω | UniqueFactorizationMonoid.moebius (f ω) = 0} - 1 / 2 =
      (-1 : ℝ) ^ n / 2 *
          fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ)) +
        1 / 2 * μ.real {ω | UniqueFactorizationMonoid.moebius (f ω) = 0} := by ring
  rw [hsub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (mul_nonneg (by norm_num) measureReal_nonneg)]

/-- Single-field Parseval identity for `𝔼_F(μ_F)`:
`𝔼_F(μ_F) = |F|⁻ⁿ ∑_{G ∈ 𝕄_{F, n}} ℙ̂(T⁻ⁿ G) · μ̂_F(-T⁻ⁿ G)`. -/
theorem fieldPushforwardExpect_moebius_eq_parseval {F : Type*} [Field F] [Finite F]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → F[X]) (n : ℕ) :
    ((fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ)) : ℝ) :
        ℂ) =
      ((Nat.card F : ℂ) ^ n)⁻¹ *
        ∑ G ∈ monicPolysOfNatDegree F n,
          monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
              (LaurentSeries.shiftPoly n G) *
            moebiusFourier F n (-LaurentSeries.shiftPoly n G) := by
  have hlhs :
      ((fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ)) : ℝ) :
          ℂ) =
        ∑ G ∈ monicPolysOfNatDegree F n,
          (fieldPushforwardProb μ f G : ℂ) * (UniqueFactorizationMonoid.moebius G : ℂ) := by
    rw [fieldPushforwardExpect_def]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [hlhs, monicFourier_parseval (F := F) n]
  congr 1
  exact Finset.sum_congr rfl fun G _ ↦ by rw [moebiusFourier_def]

/-- Single-field Hölder estimate (`1 < γ`, Section 3.4): with `δ = γ / (γ - 1)`,
`|𝔼_F(μ_F)| ≤ |F|⁻ⁿ · (∑_G ‖ℙ̂(T⁻ⁿ G)‖^γ)^(1/γ) · (∑_G ‖μ̂_F(-T⁻ⁿ G)‖^δ)^(1/δ)`. -/
theorem abs_fieldPushforwardExpect_moebius_le_holder {F : Type*} [Field F] [Finite F]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → F[X]) (n : ℕ)
    {γ : ℝ} (hγ : 1 < γ) :
    let δ : ℝ := γ / (γ - 1)
    |fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ))| ≤
      ((Nat.card F : ℝ) ^ n)⁻¹ *
        (∑ G ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
            (LaurentSeries.shiftPoly n G)‖ ^ γ) ^ (1 / γ) *
        (∑ G ∈ monicPolysOfNatDegree F n,
          ‖moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖ ^ δ) ^ (1 / δ) := by
  intro δ
  have hconj : Real.HolderConjugate γ δ :=
    (Real.holderConjugate_iff_eq_conjExponent hγ).mpr rfl
  have hnorm_eq :
      |fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ))| =
        ‖((fieldPushforwardExpect μ f n
          (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ)) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, fieldPushforwardExpect_moebius_eq_parseval μ f n, norm_mul, norm_inv, norm_pow,
    Complex.norm_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htri :
      ‖∑ G ∈ monicPolysOfNatDegree F n,
          monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
              (LaurentSeries.shiftPoly n G) *
            moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖ ≤
        ∑ G ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
              (LaurentSeries.shiftPoly n G)‖ *
            ‖moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun G _ ↦ ?_)
    exact norm_mul _ _
  exact htri.trans (Real.inner_le_Lp_mul_Lq_of_nonneg (monicPolysOfNatDegree F n) hconj
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _))

/-- Single-field `L^γ`–`L^∞` estimate (`1 < γ`, Section 3.4): if
`∑_G ‖ℙ̂(T⁻ⁿ G)‖^γ ≤ α ^ (γ * n)` and `‖μ̂_F(-T⁻ⁿ G)‖ ≤ B` on `𝕄_{F, n}` (`0 ≤ α, B`), then
`|𝔼_F(μ_F)| ≤ (|F|^n) ^ (1 / δ - 1) * α^n * B`. -/
theorem abs_fieldPushforwardExpect_moebius_le_of_sup {F : Type*} [Field F] [Finite F]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → F[X]) (n : ℕ)
    {γ α B : ℝ} (hγ : 1 < γ) (hα : 0 ≤ α) (hB_nn : 0 ≤ B)
    (hLgamma :
      ∑ G ∈ monicPolysOfNatDegree F n,
        ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
          (LaurentSeries.shiftPoly n G)‖ ^ γ ≤
        α ^ (γ * (n : ℝ)))
    (hB : ∀ G ∈ monicPolysOfNatDegree F n,
      ‖moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖ ≤ B) :
    let δ : ℝ := γ / (γ - 1)
    |fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ))| ≤
      ((Nat.card F : ℝ) ^ n) ^ (1 / δ - 1) * α ^ n * B := by
  intro δ
  set qn : ℝ := (Nat.card F : ℝ) ^ n
  have hqn_pos : 0 < qn := pow_pos (Nat.cast_pos.mpr Nat.card_pos) n
  have hconj : Real.HolderConjugate γ δ :=
    (Real.holderConjugate_iff_eq_conjExponent hγ).mpr rfl
  have h1 :
      (∑ G ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
            (LaurentSeries.shiftPoly n G)‖ ^ γ) ^ (1 / γ) ≤ α ^ n := by
    calc (∑ G ∈ monicPolysOfNatDegree F n,
            ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
              (LaurentSeries.shiftPoly n G)‖ ^ γ) ^ (1 / γ)
        ≤ (α ^ (γ * (n : ℝ))) ^ (1 / γ) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hLgamma hconj.one_div_nonneg
      _ = α ^ n := by
          rw [← Real.rpow_mul hα, mul_one_div, mul_div_cancel_left₀ (n : ℝ) hconj.ne_zero,
            Real.rpow_natCast]
  have h2 :
      (∑ G ∈ monicPolysOfNatDegree F n,
          ‖moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖ ^ δ) ^ (1 / δ) ≤
        qn ^ (1 / δ) * B := by
    have hsum2 :
        ∑ G ∈ monicPolysOfNatDegree F n,
            ‖moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖ ^ δ ≤ qn * B ^ δ := by
      calc ∑ G ∈ monicPolysOfNatDegree F n,
              ‖moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖ ^ δ
          ≤ ∑ _ ∈ monicPolysOfNatDegree F n, B ^ δ :=
            Finset.sum_le_sum fun G hG ↦
              Real.rpow_le_rpow (norm_nonneg _) (hB G hG) hconj.symm.nonneg
        _ = ((monicPolysOfNatDegree F n).card : ℝ) * B ^ δ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = qn * B ^ δ := by rw [card_monicPolysOfNatDegree, Nat.cast_pow]
    calc (∑ G ∈ monicPolysOfNatDegree F n,
            ‖moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖ ^ δ) ^ (1 / δ)
        ≤ (qn * B ^ δ) ^ (1 / δ) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum2 hconj.symm.one_div_nonneg
      _ = qn ^ (1 / δ) * (B ^ δ) ^ (1 / δ) :=
          Real.mul_rpow hqn_pos.le (Real.rpow_nonneg hB_nn _)
      _ = qn ^ (1 / δ) * B := by
          rw [← Real.rpow_mul hB_nn, mul_one_div, div_self hconj.symm.ne_zero, Real.rpow_one]
  have hexp_eq : qn⁻¹ * qn ^ (1 / δ) = qn ^ (1 / δ - 1) := by
    rw [Real.rpow_sub hqn_pos, Real.rpow_one, div_eq_mul_inv (qn ^ (1 / δ)), mul_comm]
  calc |fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ))|
      ≤ qn⁻¹ *
          (∑ G ∈ monicPolysOfNatDegree F n,
            ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
              (LaurentSeries.shiftPoly n G)‖ ^ γ) ^ (1 / γ) *
          (∑ G ∈ monicPolysOfNatDegree F n,
            ‖moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖ ^ δ) ^ (1 / δ) :=
          abs_fieldPushforwardExpect_moebius_le_holder μ f n hγ
    _ ≤ qn⁻¹ * α ^ n * (qn ^ (1 / δ) * B) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
          (Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          (by positivity)
    _ = (qn⁻¹ * qn ^ (1 / δ)) * α ^ n * B := by ring
    _ = qn ^ (1 / δ - 1) * α ^ n * B := by rw [hexp_eq]

/-- Single-field `L¹`–`L^∞` endpoint (`γ = 1`): if `‖μ̂_F(-T⁻ⁿ G)‖ ≤ B` on `𝕄_{F, n}`, then
`|𝔼_F(μ_F)| ≤ |F|⁻ⁿ · (∑_G ‖ℙ̂(T⁻ⁿ G)‖) · B`. -/
theorem abs_fieldPushforwardExpect_moebius_le_one {F : Type*} [Field F] [Finite F]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → F[X]) (n : ℕ)
    {B : ℝ} (hB : ∀ G ∈ monicPolysOfNatDegree F n,
      ‖moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖ ≤ B) :
    |fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ))| ≤
      ((Nat.card F : ℝ) ^ n)⁻¹ *
        (∑ G ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
            (LaurentSeries.shiftPoly n G)‖) * B := by
  have hnorm_eq :
      |fieldPushforwardExpect μ f n (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ))| =
        ‖((fieldPushforwardExpect μ f n
          (fun G ↦ (UniqueFactorizationMonoid.moebius G : ℝ)) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, fieldPushforwardExpect_moebius_eq_parseval μ f n, norm_mul, norm_inv, norm_pow,
    Complex.norm_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ G ∈ monicPolysOfNatDegree F n,
          monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
              (LaurentSeries.shiftPoly n G) *
            moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖
      ≤ ∑ G ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
              (LaurentSeries.shiftPoly n G)‖ *
            ‖moebiusFourier F n (-LaurentSeries.shiftPoly n G)‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun G _ ↦ ?_)
        exact norm_mul _ _
    _ ≤ ∑ G ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
              (LaurentSeries.shiftPoly n G)‖ * B :=
        Finset.sum_le_sum fun G hG ↦ mul_le_mul_of_nonneg_left (hB G hG) (norm_nonneg _)
    _ = (∑ G ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n (fun H ↦ (fieldPushforwardProb μ f H : ℂ))
            (LaurentSeries.shiftPoly n G)‖) * B := by
        rw [← Finset.sum_mul]

/-- Section 3.4 rewrite of `ℙ(μ_F(f) = 0)` (`main.tex:516-519`):
`ℙ(μ_F(f) = 0) = |∑_{i = 1}^{⌊n/2⌋} ∑_{D ∈ 𝕄_{F, i}} μ_F(D) · ℙ(D^2 ∣ f)|`. -/
theorem abs_measureReal_moebius_eq_zero_eq {F : Type*} [Field F] [Finite F]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Ω → F[X]) (n : ℕ)
    (hmem : ∀ ω, f ω ∈ monicPolysOfNatDegree F n)
    (hmeas : ∀ G ∈ monicPolysOfNatDegree F n, MeasurableSet {ω | f ω = G}) :
    μ.real {ω | UniqueFactorizationMonoid.moebius (f ω) = 0} =
      |∑ i ∈ Finset.Icc 1 (n / 2), ∑ D ∈ monicPolysOfNatDegree F i,
        (UniqueFactorizationMonoid.moebius D : ℝ) * μ.real {ω | D ^ 2 ∣ f ω}| := by
  have h := measureReal_inter_moebius_eq_zero (F := F) (μ := μ) f hmem hmeas MeasurableSet.univ
  simp only [Set.univ_inter] at h
  have hpos : 0 ≤ μ.real {ω | UniqueFactorizationMonoid.moebius (f ω) = 0} := measureReal_nonneg
  rw [← abs_of_nonneg hpos, h, abs_neg]

end FiniteFieldBounds

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete witness for the subset-filter cardinality over `P = {3, 5}` (`Q = {3}`) at `n = 2`:
`#{G ∈ 𝕄_{{3, 5}, 2} | G_5 = X^2} = 9`. -/
theorem card_filter_multiMonicPolys_three_five_witness :
    let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
    let p5 : Nat.Primes := ⟨5, by decide⟩
    let P : Finset Nat.Primes := {p3, p5}
    let Q : Finset P := {⟨p3, by simp [P]⟩}
    ((multiMonicPolys P 2).filter (fun G ↦ ∀ p : P, p ∉ Q → G p = X ^ 2)).card = 9 := by
  intro p3 p5 P Q
  rw [card_filter_multiMonicPolys_eq_prod_pow P Q 2, Finset.prod_singleton]
  rfl

end Witness

end Papers.arxiv_2404_13559
