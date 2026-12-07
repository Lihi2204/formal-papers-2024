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

public import PaperLib.FieldTheory.GaloisGroups.Alternating
public import PaperLib.NumberTheory.FunctionField.FourierAnalysis
public import PaperLib.NumberTheory.FunctionField.StickelbergerSwan
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2404_13559.MultiPrimeFourier

/-!
# Pushforward Expectations, Non-Squarefree Indicators, and Discriminant Expansion

This module formalizes the finite-field pushforward probability and expectation framework,
multiplicative Möbius and non-squarefree indicators, square-divisor alternating-sum formulas,
and the algebraic product expansion of square-discriminant indicators used in
`arXiv:2404.13559`.

1. **Multi-prime and single-field pushforwards (`multiReduce`, `pushforwardProb`,
   `pushforwardExpect`, `fieldPushforwardProb`, `fieldPushforwardExpect`)**: defines the
   pushforward probability mass function and expectation operator on `Polynomial.multiMonicPolys`
   and `Polynomial.monicPolysOfNatDegree`, proving nonnegativity, total mass `1`, indicator
   identities, linearity, and supremum bounds.
2. **Multiplicative Möbius and non-squarefree indicators (`multiMoebius`, `multiNonSqFreeInd`)**:
   extends the polynomial Möbius function and the indicator of non-squarefree polynomials
   multiplicatively over any subset `Q : Finset P` of primes, with indicator equivalence, `[0, 1]`
   bounds, and degree-sliced Möbius expansion.
3. **Single-prime and multi-prime non-squarefree expectations
   (`measureReal_inter_moebius_eq_zero`, `nonSqFreeAlternatingSum`,
   `pushforwardExpect_multiNonSqFreeInd`)**: evaluates the probability that a random monic
   polynomial is non-squarefree simultaneously modulo all primes in `Q` as an alternating
   square-divisor sum.
4. **Square-discriminant algebraic expansion (`prod_one_add_signed_moebius_add_ind_eq`,
   `sum_sdiff_multiNonSqFreeInd_le`, `measureReal_isSquare_discr_le_pushforwardExpect`)**:
   expands the product of Stickelberger–Swan square-discriminant indicators across odd primes `P`
   into the non-squarefree main sum and the signed Möbius cross-terms, together with the subset-sum
   bound.
5. **Concrete witnesses**: verifies `multiReduce`, `multiMoebius`, `multiNonSqFreeInd`, and the
   product expansion over `P = {3, 5}` at `n = 2`.

## Main declarations

* `Papers.arxiv_2404_13559.multiReduce`,
  `Papers.arxiv_2404_13559.multiReduce_mem_multiMonicPolys`,
  `Papers.arxiv_2404_13559.multiReduce_monicOfCoeffs_mem`.
* `Papers.arxiv_2404_13559.pushforwardProb`, `Papers.arxiv_2404_13559.pushforwardExpect`,
  `Papers.arxiv_2404_13559.pushforwardProb_nonneg`,
  `Papers.arxiv_2404_13559.sum_pushforwardProb_eq_one`,
  `Papers.arxiv_2404_13559.pushforwardExpect_indicator`,
  `Papers.arxiv_2404_13559.pushforwardExpect_add`,
  `Papers.arxiv_2404_13559.pushforwardExpect_const_mul`,
  `Papers.arxiv_2404_13559.pushforwardExpect_sum`,
  `Papers.arxiv_2404_13559.abs_pushforwardExpect_le`.
* `Papers.arxiv_2404_13559.fieldPushforwardProb`,
  `Papers.arxiv_2404_13559.fieldPushforwardExpect`,
  `Papers.arxiv_2404_13559.sum_fieldPushforwardProb_eq_one`,
  `Papers.arxiv_2404_13559.fieldPushforwardExpect_indicator`,
  `Papers.arxiv_2404_13559.fieldPushforwardExpect_add`,
  `Papers.arxiv_2404_13559.fieldPushforwardExpect_const_mul`,
  `Papers.arxiv_2404_13559.abs_fieldPushforwardExpect_le`.
* `Papers.arxiv_2404_13559.multiMoebius`, `Papers.arxiv_2404_13559.multiNonSqFreeInd`,
  `Papers.arxiv_2404_13559.multiNonSqFreeInd_eq_indicator`,
  `Papers.arxiv_2404_13559.multiNonSqFreeInd_nonneg`,
  `Papers.arxiv_2404_13559.multiNonSqFreeInd_le_one`,
  `Papers.arxiv_2404_13559.multiMoebius_subset_eq_attach`.
* `Papers.arxiv_2404_13559.measureReal_inter_moebius_eq_zero`,
  `Papers.arxiv_2404_13559.nonSqFreeAlternatingSum`,
  `Papers.arxiv_2404_13559.pushforwardExpect_multiNonSqFreeInd`,
  `Papers.arxiv_2404_13559.abs_pushforwardExpect_multiNonSqFreeInd_eq`.
* `Papers.arxiv_2404_13559.prod_one_add_signed_moebius_add_ind_eq`,
  `Papers.arxiv_2404_13559.sum_sdiff_multiNonSqFreeInd_le`,
  `Papers.arxiv_2404_13559.pushforwardExpect_prod_isSquare_discr`,
  `Papers.arxiv_2404_13559.measureReal_isSquare_discr_le_pushforwardExpect`.

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Section 2.2: `multiReduce`, `pushforwardProb`, `pushforwardExpect`,
  `fieldPushforwardProb`, `fieldPushforwardExpect`, `pushforwardExpect_indicator`.
* Section 3.2: `multiMoebius`,
  `multiNonSqFreeInd`, `multiNonSqFreeInd_eq_indicator`.
* Section 3.2: `measureReal_inter_moebius_eq_zero`.
* Section 3.2: `nonSqFreeAlternatingSum`,
  `pushforwardExpect_multiNonSqFreeInd`, `abs_pushforwardExpect_multiNonSqFreeInd_eq`.
* Section 3.3: `prod_one_add_signed_moebius_add_ind_eq`,
  `sum_sdiff_multiNonSqFreeInd_le`, `pushforwardExpect_prod_isSquare_discr`,
  `measureReal_isSquare_discr_le_pushforwardExpect`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Polynomial
open scoped Polynomial

namespace Papers.arxiv_2404_13559

/-! ### 1. Multi-Prime Reduction and Pushforward Probability / Expectation -/

section MultiReduce

/-- Reduction of an integral polynomial `f : ℤ[X]` modulo every prime `p ∈ P`. -/
noncomputable def multiReduce (P : Finset Nat.Primes) (f : ℤ[X]) :
    ∀ p : P, (ZMod (p.1 : ℕ))[X] :=
  fun p ↦ f.map (Int.castRingHom (ZMod (p.1 : ℕ)))

/-- Definitional unfolding of `multiReduce`. -/
theorem multiReduce_apply (P : Finset Nat.Primes) (f : ℤ[X]) (p : P) :
    multiReduce P f p = f.map (Int.castRingHom (ZMod (p.1 : ℕ))) := by
  unfold multiReduce; rfl

/-- Any monic integral polynomial of degree `n` reduces to an element of `multiMonicPolys P n`. -/
theorem multiReduce_mem_multiMonicPolys (P : Finset Nat.Primes) {n : ℕ} {f : ℤ[X]}
    (hf : f.Monic) (hdeg : f.natDegree = n) :
    multiReduce P f ∈ multiMonicPolys P n := by
  rw [mem_multiMonicPolys]
  intro p
  refine ⟨hf.map (Int.castRingHom (ZMod (p.1 : ℕ))), ?_⟩
  rw [multiReduce_apply, hf.natDegree_map, hdeg]

/-- Reduction of `monicOfCoeffs n c` modulo `P` lies in `multiMonicPolys P n`. -/
theorem multiReduce_monicOfCoeffs_mem (P : Finset Nat.Primes) (n : ℕ) (c : ℕ → ℤ) :
    multiReduce P (monicOfCoeffs n c) ∈ multiMonicPolys P n :=
  multiReduce_mem_multiMonicPolys P (monicOfCoeffs_monic n c) (natDegree_monicOfCoeffs n c)

/-- Reduction of `monicOfCoeffs n c` modulo `p ∈ P` acts coefficientwise. -/
theorem multiReduce_monicOfCoeffs_apply (P : Finset Nat.Primes) (n : ℕ) (c : ℕ → ℤ) (p : P) :
    multiReduce P (monicOfCoeffs n c) p =
      monicOfCoeffs n (fun k ↦ (c k : ZMod (p.1 : ℕ))) := by
  rw [multiReduce_apply, monicOfCoeffs_map]
  rfl

end MultiReduce

section Pushforward

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The pushforward probability mass function `ℙ_P(F) = μ.real {ω | multiReduce P (f ω) = F}`
on tuples of polynomials modulo `P`. -/
noncomputable def pushforwardProb (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) : ℝ :=
  μ.real {ω | multiReduce P (f ω) = F}

/-- The pushforward expectation `𝔼_P(η) = ∑_{F ∈ 𝕄_{P, n}} ℙ_P(F) · η(F)` on
`multiMonicPolys P n`. -/
noncomputable def pushforwardExpect (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes)
    (n : ℕ) (η : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℝ) : ℝ :=
  ∑ F ∈ multiMonicPolys P n, pushforwardProb μ f P F * η F

/-- Definitional unfolding of `pushforwardProb`. -/
theorem pushforwardProb_def (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    pushforwardProb μ f P F = μ.real {ω | multiReduce P (f ω) = F} := by
  unfold pushforwardProb; rfl

/-- Definitional unfolding of `pushforwardExpect`. -/
theorem pushforwardExpect_def (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes)
    (n : ℕ) (η : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℝ) :
    pushforwardExpect μ f P n η =
      ∑ F ∈ multiMonicPolys P n, pushforwardProb μ f P F * η F := by
  unfold pushforwardExpect; rfl

/-- `pushforwardProb` is always nonnegative. -/
theorem pushforwardProb_nonneg (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    0 ≤ pushforwardProb μ f P F :=
  measureReal_nonneg

/-- For a measurable predicate `R` on `multiMonicPolys P n`, `pushforwardExpect` of its
`0`/`1`-indicator equals `μ.real {ω | R (multiReduce P (f ω))}`. -/
theorem pushforwardExpect_indicator {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℤ[X])
    (P : Finset Nat.Primes) (n : ℕ)
    (hmem : ∀ ω, multiReduce P (f ω) ∈ multiMonicPolys P n)
    (hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω | multiReduce P (f ω) = F})
    (R : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → Prop) [DecidablePred R] :
    pushforwardExpect μ f P n (fun F ↦ if R F then (1 : ℝ) else 0) =
      μ.real {ω | R (multiReduce P (f ω))} := by
  classical
  have hsum :
      pushforwardExpect μ f P n (fun F ↦ if R F then (1 : ℝ) else 0) =
        ∑ F ∈ (multiMonicPolys P n).filter R, pushforwardProb μ f P F := by
    simp only [pushforwardExpect, mul_ite, mul_one, mul_zero]
    exact (Finset.sum_filter R (fun F ↦ pushforwardProb μ f P F)).symm
  rw [hsum]
  have hunion :
      {ω | R (multiReduce P (f ω))} =
        ⋃ F ∈ (multiMonicPolys P n).filter R, {ω | multiReduce P (f ω) = F} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
    refine ⟨fun hR ↦ ⟨multiReduce P (f ω), ⟨hmem ω, hR⟩, rfl⟩, ?_⟩
    rintro ⟨F, ⟨_, hRF⟩, hEq⟩
    rwa [hEq]
  have hdisj :
      Set.PairwiseDisjoint (↑((multiMonicPolys P n).filter R))
        (fun F ↦ {ω | multiReduce P (f ω) = F}) := by
    intro F₁ _ F₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [hunion, measureReal_biUnion_finset hdisj (fun F hF ↦ hmeas F (Finset.mem_filter.mp hF).1)]
  rfl

/-- Total mass of `pushforwardProb` over `multiMonicPolys P n` equals `1` on a probability space. -/
theorem sum_pushforwardProb_eq_one {μ : Measure Ω} [IsProbabilityMeasure μ] (f : Ω → ℤ[X])
    (P : Finset Nat.Primes) (n : ℕ)
    (hmem : ∀ ω, multiReduce P (f ω) ∈ multiMonicPolys P n)
    (hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω | multiReduce P (f ω) = F}) :
    ∑ F ∈ multiMonicPolys P n, pushforwardProb μ f P F = 1 := by
  have h := pushforwardExpect_indicator (μ := μ) f P n hmem hmeas (fun _ ↦ True)
  simp only [pushforwardExpect, ↓reduceIte, mul_one, Set.ofPred_true, probReal_univ] at h
  exact h

/-- Additivity of `pushforwardExpect`. -/
theorem pushforwardExpect_add (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (n : ℕ)
    (η₁ η₂ : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℝ) :
    pushforwardExpect μ f P n (fun F ↦ η₁ F + η₂ F) =
      pushforwardExpect μ f P n η₁ + pushforwardExpect μ f P n η₂ := by
  simp only [pushforwardExpect, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `pushforwardExpect`. -/
theorem pushforwardExpect_const_mul (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes)
    (n : ℕ) (c : ℝ) (η : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℝ) :
    pushforwardExpect μ f P n (fun F ↦ c * η F) = c * pushforwardExpect μ f P n η := by
  simp only [pushforwardExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `pushforwardExpect` commutes with finite sums. -/
theorem pushforwardExpect_sum {ι : Type*} (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes)
    (n : ℕ) (s : Finset ι) (η : ι → (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℝ) :
    pushforwardExpect μ f P n (fun F ↦ ∑ i ∈ s, η i F) =
      ∑ i ∈ s, pushforwardExpect μ f P n (η i) := by
  simp only [pushforwardExpect, Finset.mul_sum]
  exact Finset.sum_comm

/-- Monotonicity of `pushforwardExpect`. -/
theorem pushforwardExpect_mono (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (n : ℕ)
    {η₁ η₂ : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℝ}
    (h : ∀ F ∈ multiMonicPolys P n, η₁ F ≤ η₂ F) :
    pushforwardExpect μ f P n η₁ ≤ pushforwardExpect μ f P n η₂ :=
  Finset.sum_le_sum fun F hF ↦ mul_le_mul_of_nonneg_left (h F hF) (pushforwardProb_nonneg μ f P F)

/-- Triangle inequality for `pushforwardExpect`: `|𝔼_P(η)| ≤ 𝔼_P(|η|)`. -/
theorem abs_pushforwardExpect_le_expect_abs (μ : Measure Ω) (f : Ω → ℤ[X])
    (P : Finset Nat.Primes) (n : ℕ) (η : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℝ) :
    |pushforwardExpect μ f P n η| ≤ pushforwardExpect μ f P n (fun F ↦ |η F|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (pushforwardProb_nonneg μ f P F)]

/-- Uniform bound for `pushforwardExpect`: if `|η F| ≤ M` on `𝕄_{P, n}`, then `|𝔼_P(η)| ≤ M`. -/
theorem abs_pushforwardExpect_le {μ : Measure Ω} [IsProbabilityMeasure μ] (f : Ω → ℤ[X])
    (P : Finset Nat.Primes) (n : ℕ)
    (hmem : ∀ ω, multiReduce P (f ω) ∈ multiMonicPolys P n)
    (hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω | multiReduce P (f ω) = F})
    {η : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℝ} {M : ℝ}
    (hM : ∀ F ∈ multiMonicPolys P n, |η F| ≤ M) :
    |pushforwardExpect μ f P n η| ≤ M := by
  calc |pushforwardExpect μ f P n η|
      ≤ pushforwardExpect μ f P n (fun F ↦ |η F|) :=
        abs_pushforwardExpect_le_expect_abs μ f P n η
    _ ≤ pushforwardExpect μ f P n (fun _ ↦ M) := pushforwardExpect_mono μ f P n hM
    _ = M := by
        simp only [pushforwardExpect, ← Finset.sum_mul,
          sum_pushforwardProb_eq_one f P n hmem hmeas, one_mul]

/-- The pushforward probability mass function `ℙ_F(G) = μ.real {ω | f ω = G}` over a
field `F`. -/
noncomputable def fieldPushforwardProb {F : Type*} [Field F]
    (μ : Measure Ω) (f : Ω → F[X]) (G : F[X]) : ℝ :=
  μ.real {ω | f ω = G}

/-- The pushforward expectation `𝔼_F(η) = ∑_{G ∈ 𝕄_{F, n}} ℙ_F(G) · η(G)` over a single finite
field `F`. -/
noncomputable def fieldPushforwardExpect {F : Type*} [Field F] [Finite F]
    (μ : Measure Ω) (f : Ω → F[X]) (n : ℕ) (η : F[X] → ℝ) : ℝ :=
  ∑ G ∈ monicPolysOfNatDegree F n, fieldPushforwardProb μ f G * η G

/-- Definitional unfolding of `fieldPushforwardProb`. -/
theorem fieldPushforwardProb_def {F : Type*} [Field F]
    (μ : Measure Ω) (f : Ω → F[X]) (G : F[X]) :
    fieldPushforwardProb μ f G = μ.real {ω | f ω = G} := by
  unfold fieldPushforwardProb; rfl

/-- Definitional unfolding of `fieldPushforwardExpect`. -/
theorem fieldPushforwardExpect_def {F : Type*} [Field F] [Finite F]
    (μ : Measure Ω) (f : Ω → F[X]) (n : ℕ) (η : F[X] → ℝ) :
    fieldPushforwardExpect μ f n η =
      ∑ G ∈ monicPolysOfNatDegree F n, fieldPushforwardProb μ f G * η G := by
  unfold fieldPushforwardExpect; rfl

/-- `fieldPushforwardProb` is nonnegative. -/
theorem fieldPushforwardProb_nonneg {F : Type*} [Field F]
    (μ : Measure Ω) (f : Ω → F[X]) (G : F[X]) :
    0 ≤ fieldPushforwardProb μ f G :=
  measureReal_nonneg

/-- Indicator identity for `fieldPushforwardExpect`. -/
theorem fieldPushforwardExpect_indicator {F : Type*} [Field F] [Finite F]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Ω → F[X]) (n : ℕ) (hmem : ∀ ω, f ω ∈ monicPolysOfNatDegree F n)
    (hmeas : ∀ G ∈ monicPolysOfNatDegree F n, MeasurableSet {ω | f ω = G})
    (R : F[X] → Prop) [DecidablePred R] :
    fieldPushforwardExpect μ f n (fun G ↦ if R G then (1 : ℝ) else 0) =
      μ.real {ω | R (f ω)} := by
  classical
  have hsum :
      fieldPushforwardExpect μ f n (fun G ↦ if R G then (1 : ℝ) else 0) =
        ∑ G ∈ (monicPolysOfNatDegree F n).filter R, fieldPushforwardProb μ f G := by
    simp only [fieldPushforwardExpect, mul_ite, mul_one, mul_zero]
    exact (Finset.sum_filter R (fun G ↦ fieldPushforwardProb μ f G)).symm
  rw [hsum]
  have hunion :
      {ω | R (f ω)} = ⋃ G ∈ (monicPolysOfNatDegree F n).filter R, {ω | f ω = G} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
    refine ⟨fun hR ↦ ⟨f ω, ⟨hmem ω, hR⟩, rfl⟩, ?_⟩
    rintro ⟨G, ⟨_, hRG⟩, hEq⟩
    rwa [hEq]
  have hdisj :
      Set.PairwiseDisjoint (↑((monicPolysOfNatDegree F n).filter R))
        (fun G ↦ {ω | f ω = G}) := by
    intro G₁ _ G₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [hunion, measureReal_biUnion_finset hdisj (fun G hG ↦ hmeas G (Finset.mem_filter.mp hG).1)]
  rfl

/-- Total mass of `fieldPushforwardProb` over `monicPolysOfNatDegree F n` equals `1`. -/
theorem sum_fieldPushforwardProb_eq_one {F : Type*} [Field F] [Finite F]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → F[X]) (n : ℕ) (hmem : ∀ ω, f ω ∈ monicPolysOfNatDegree F n)
    (hmeas : ∀ G ∈ monicPolysOfNatDegree F n, MeasurableSet {ω | f ω = G}) :
    ∑ G ∈ monicPolysOfNatDegree F n, fieldPushforwardProb μ f G = 1 := by
  have h := fieldPushforwardExpect_indicator (μ := μ) f n hmem hmeas (fun _ ↦ True)
  simp only [fieldPushforwardExpect, ↓reduceIte, mul_one, Set.ofPred_true, probReal_univ] at h
  exact h

/-- Additivity of `fieldPushforwardExpect`. -/
theorem fieldPushforwardExpect_add {F : Type*} [Field F] [Finite F]
    (μ : Measure Ω) (f : Ω → F[X]) (n : ℕ) (η₁ η₂ : F[X] → ℝ) :
    fieldPushforwardExpect μ f n (fun G ↦ η₁ G + η₂ G) =
      fieldPushforwardExpect μ f n η₁ + fieldPushforwardExpect μ f n η₂ := by
  simp only [fieldPushforwardExpect, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `fieldPushforwardExpect`. -/
theorem fieldPushforwardExpect_const_mul {F : Type*} [Field F] [Finite F]
    (μ : Measure Ω) (f : Ω → F[X]) (n : ℕ) (c : ℝ) (η : F[X] → ℝ) :
    fieldPushforwardExpect μ f n (fun G ↦ c * η G) = c * fieldPushforwardExpect μ f n η := by
  simp only [fieldPushforwardExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Uniform bound for `fieldPushforwardExpect`. -/
theorem abs_fieldPushforwardExpect_le {F : Type*} [Field F] [Finite F]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → F[X]) (n : ℕ) (hmem : ∀ ω, f ω ∈ monicPolysOfNatDegree F n)
    (hmeas : ∀ G ∈ monicPolysOfNatDegree F n, MeasurableSet {ω | f ω = G})
    {η : F[X] → ℝ} {M : ℝ} (hM : ∀ G ∈ monicPolysOfNatDegree F n, |η G| ≤ M) :
    |fieldPushforwardExpect μ f n η| ≤ M := by
  calc |fieldPushforwardExpect μ f n η|
      ≤ ∑ G ∈ monicPolysOfNatDegree F n, |fieldPushforwardProb μ f G * η G| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ G ∈ monicPolysOfNatDegree F n, fieldPushforwardProb μ f G * M :=
        Finset.sum_le_sum fun G hG ↦ by
          rw [abs_mul, abs_of_nonneg (fieldPushforwardProb_nonneg μ f G)]
          exact mul_le_mul_of_nonneg_left (hM G hG) (fieldPushforwardProb_nonneg μ f G)
    _ = M := by
        rw [← Finset.sum_mul, sum_fieldPushforwardProb_eq_one f n hmem hmeas, one_mul]

/-- Measurability helper: if the first `n` integer coefficient random variables are measurable,
then every reduction fiber `{ω | multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) = F}` is
measurable. -/
theorem measurableSet_multiReduce_monicOfCoeffs_eq (P : Finset Nat.Primes) (n : ℕ)
    (ζ : ℕ → Ω → ℤ) (hζ : ∀ k < n, Measurable (ζ k)) (F : ∀ p : P, (ZMod (p.1 : ℕ))[X])
    (hF : F ∈ multiMonicPolys P n) :
    MeasurableSet {ω | multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) = F} := by
  have hFmem := (mem_multiMonicPolys P n).mp hF
  have hset :
      {ω | multiReduce P (monicOfCoeffs n (fun k ↦ ζ k ω)) = F} =
        ⋂ p : P, ⋂ k : Fin n,
          {ω | (ζ k.1 ω : ZMod (p.1 : ℕ)) = (F p).coeff k.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hEq p k
      have hp := congrFun hEq p
      have hc := congrArg (fun g : (ZMod (p.1 : ℕ))[X] ↦ g.coeff k.1) hp
      simpa [multiReduce_monicOfCoeffs_apply, coeff_monicOfCoeffs, k.2] using hc
    · intro hcoeff
      funext p
      rw [multiReduce_monicOfCoeffs_apply]
      obtain ⟨hFm, hFdeg⟩ := hFmem p
      ext m
      rw [coeff_monicOfCoeffs]
      split_ifs with hlt heq
      · exact hcoeff p ⟨m, hlt⟩
      · subst heq
        have hlc : (F p).coeff m = 1 := by rw [← hFdeg]; exact hFm.leadingCoeff
        exact hlc.symm
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  rw [hset]
  refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun k ↦ ?_
  have hcast : Measurable (fun ω ↦ (ζ k.1 ω : ZMod (p.1 : ℕ))) :=
    (measurable_of_countable (Int.cast : ℤ → ZMod (p.1 : ℕ))).comp (hζ k.1 k.2)
  exact hcast (measurableSet_singleton ((F p).coeff k.1))

end Pushforward

/-! ### 2. Multiplicative Möbius and Non-Squarefree Indicators -/

section MultiIndicators

/-- The multiplicative Möbius function `μ_Q(F) = ∏_{p ∈ Q} μ_p(F_p)` on tuples of polynomials
over a prime set `P`, indexed by a subset `Q : Finset P`. -/
noncomputable def multiMoebius {P : Finset Nat.Primes} (Q : Finset P)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) : ℝ :=
  ∏ p ∈ Q, (UniqueFactorizationMonoid.moebius (F p) : ℝ)

/-- The multiplicative non-squarefree indicator `η_Q(F) = ∏_{p ∈ Q} 1_{μ_p(F_p) = 0}` on tuples of
polynomials over `P`, indexed by a subset `Q : Finset P`. -/
noncomputable def multiNonSqFreeInd {P : Finset Nat.Primes} (Q : Finset P)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) : ℝ :=
  ∏ p ∈ Q, if UniqueFactorizationMonoid.moebius (F p) = 0 then (1 : ℝ) else 0

/-- Definitional unfolding of `multiMoebius`. -/
theorem multiMoebius_def {P : Finset Nat.Primes} (Q : Finset P)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    multiMoebius Q F = ∏ p ∈ Q, (UniqueFactorizationMonoid.moebius (F p) : ℝ) := by
  unfold multiMoebius; rfl

/-- Definitional unfolding of `multiNonSqFreeInd`. -/
theorem multiNonSqFreeInd_def {P : Finset Nat.Primes} (Q : Finset P)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    multiNonSqFreeInd Q F =
      ∏ p ∈ Q, if UniqueFactorizationMonoid.moebius (F p) = 0 then (1 : ℝ) else 0 := by
  unfold multiNonSqFreeInd; rfl

@[simp, grind =] theorem multiMoebius_empty {P : Finset Nat.Primes}
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    multiMoebius (∅ : Finset P) F = 1 := by
  simp [multiMoebius]

@[simp, grind =] theorem multiNonSqFreeInd_empty {P : Finset Nat.Primes}
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    multiNonSqFreeInd (∅ : Finset P) F = 1 := by
  simp [multiNonSqFreeInd]

/-- Evaluation of `multiMoebius` on a singleton prime subset `{p}`. -/
theorem multiMoebius_singleton {P : Finset Nat.Primes} (p : P)
    (F : ∀ q : P, (ZMod (q.1 : ℕ))[X]) :
    multiMoebius ({p} : Finset P) F = (UniqueFactorizationMonoid.moebius (F p) : ℝ) := by
  rw [multiMoebius_def, Finset.prod_singleton]

/-- Evaluation of `multiNonSqFreeInd` on a singleton prime subset `{p}`. -/
theorem multiNonSqFreeInd_singleton {P : Finset Nat.Primes} (p : P)
    (F : ∀ q : P, (ZMod (q.1 : ℕ))[X]) :
    multiNonSqFreeInd ({p} : Finset P) F =
      if UniqueFactorizationMonoid.moebius (F p) = 0 then (1 : ℝ) else 0 := by
  rw [multiNonSqFreeInd_def, Finset.prod_singleton]

/-- `multiNonSqFreeInd Q F` is the `0`/`1`-indicator that `μ_p(F_p) = 0` for every `p ∈ Q`. -/
theorem multiNonSqFreeInd_eq_indicator {P : Finset Nat.Primes} (Q : Finset P)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    multiNonSqFreeInd Q F =
      if ∀ p ∈ Q, UniqueFactorizationMonoid.moebius (F p) = 0 then (1 : ℝ) else 0 := by
  classical
  by_cases h : ∀ p ∈ Q, UniqueFactorizationMonoid.moebius (F p) = 0
  · rw [ite_eq_left h, multiNonSqFreeInd]
    exact Finset.prod_eq_one fun p hp ↦ ite_eq_left (h p hp)
  · rw [ite_eq_right h, multiNonSqFreeInd]
    push Not at h
    obtain ⟨p, hpQ, hpne⟩ := h
    exact Finset.prod_eq_zero hpQ (ite_eq_right hpne)

/-- `multiNonSqFreeInd Q F` is nonnegative. -/
theorem multiNonSqFreeInd_nonneg {P : Finset Nat.Primes} (Q : Finset P)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    0 ≤ multiNonSqFreeInd Q F := by
  rw [multiNonSqFreeInd_eq_indicator]
  split_ifs <;> norm_num

/-- `multiNonSqFreeInd Q F` is at most `1`. -/
theorem multiNonSqFreeInd_le_one {P : Finset Nat.Primes} (Q : Finset P)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    multiNonSqFreeInd Q F ≤ 1 := by
  rw [multiNonSqFreeInd_eq_indicator]
  split_ifs <;> norm_num

/-- `|multiMoebius Q F| ≤ 1` for every `Q : Finset P` and tuple `F`. -/
theorem abs_multiMoebius_le_one {P : Finset Nat.Primes} (Q : Finset P)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    |multiMoebius Q F| ≤ 1 := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [multiMoebius, Finset.prod_insert ha, abs_mul]
    have ha1 : |(UniqueFactorizationMonoid.moebius (F a) : ℝ)| ≤ 1 := by
      by_cases hsf : Squarefree (F a)
      · rw [hsf.moebius_eq]; push_cast; simp
      · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hsf]; norm_num
    calc |(UniqueFactorizationMonoid.moebius (F a) : ℝ)| * |multiMoebius S F|
        ≤ 1 * 1 := mul_le_mul ha1 ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Bridge between `Q : Finset P` and `Q' : Finset Nat.Primes` with `hQ' : Q' ⊆ P` for
`multiMoebius`, matching the `Q'.attach` convention of
`multiMonicFourier_subset_prod_neg_shiftPoly`. -/
theorem multiMoebius_subset_eq_attach {P Q' : Finset Nat.Primes} (hQ' : Q' ⊆ P)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    (multiMoebius (Finset.univ.filter (fun p : P ↦ p.1 ∈ Q')) F : ℂ) =
      ∏ p ∈ Q'.attach, (UniqueFactorizationMonoid.moebius (F ⟨p.1, hQ' p.2⟩) : ℂ) := by
  rw [multiMoebius, Complex.ofReal_prod]
  refine Finset.prod_bij (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2⟩ : Q')) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_attach _ _
  · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x : Q' ↦ x.1) h)
  · intro p _; exact ⟨⟨p.1, hQ' p.2⟩, by simp [p.2], Subtype.ext rfl⟩
  · intro _ _; simp

end MultiIndicators

/-! ### 3. Single-Prime and Multi-Prime Non-Squarefree Expectations -/

section NonSqFreeFormula

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Single-prime non-squarefree formula**: for any finite field `F`, finite measure `μ`,
measurable event `E`, and random polynomial `G : Ω → F[X]` taking values in
`monicPolysOfNatDegree F n` with measurable fibers,
`μ.real (E ∩ {ω | μ(G ω) = 0}) =`
`- ∑_{i=1}^{⌊n/2⌋} ∑_{D ∈ 𝕄_{F, i}} μ(D) · μ.real (E ∩ {ω | D^2 ∣ G ω})`. -/
theorem measureReal_inter_moebius_eq_zero {F : Type*} [Field F] [Finite F]
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} (G : Ω → F[X])
    (hG : ∀ ω, G ω ∈ monicPolysOfNatDegree F n)
    (hmeas : ∀ P ∈ monicPolysOfNatDegree F n, MeasurableSet {ω | G ω = P})
    {E : Set Ω} (hE : MeasurableSet E) :
    μ.real (E ∩ {ω | UniqueFactorizationMonoid.moebius (G ω) = 0}) =
      - ∑ i ∈ Finset.Icc 1 (n / 2),
          ∑ D ∈ monicPolysOfNatDegree F i,
            (UniqueFactorizationMonoid.moebius D : ℝ) * μ.real (E ∩ {ω | D ^ 2 ∣ G ω}) := by
  classical
  have hfiber : ∀ (R : F[X] → Prop) [DecidablePred R],
      μ.real (E ∩ {ω | R (G ω)}) =
        ∑ P ∈ monicPolysOfNatDegree F n,
          μ.real (E ∩ {ω | G ω = P}) * (if R P then (1 : ℝ) else 0) := by
    intro R _
    have hsum :
        ∑ P ∈ monicPolysOfNatDegree F n,
            μ.real (E ∩ {ω | G ω = P}) * (if R P then (1 : ℝ) else 0) =
          ∑ P ∈ (monicPolysOfNatDegree F n).filter R, μ.real (E ∩ {ω | G ω = P}) := by
      simp only [mul_ite, mul_one, mul_zero]
      exact (Finset.sum_filter R (fun P ↦ μ.real (E ∩ {ω | G ω = P}))).symm
    rw [hsum]
    have hunion :
        E ∩ {ω | R (G ω)} =
          ⋃ P ∈ (monicPolysOfNatDegree F n).filter R, (E ∩ {ω | G ω = P}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
      refine ⟨fun ⟨hωE, hR⟩ ↦ ⟨G ω, ⟨hG ω, hR⟩, hωE, rfl⟩, ?_⟩
      rintro ⟨P, ⟨_, hRP⟩, hωE, hEq⟩
      exact ⟨hωE, hEq ▸ hRP⟩
    have hdisj :
        Set.PairwiseDisjoint (↑((monicPolysOfNatDegree F n).filter R))
          (fun P ↦ E ∩ {ω | G ω = P}) := by
      intro P₁ _ P₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
    rw [hunion, measureReal_biUnion_finset hdisj
      (fun P hP ↦ hE.inter (hmeas P (Finset.mem_filter.mp hP).1))]
  rw [hfiber (fun P ↦ UniqueFactorizationMonoid.moebius P = 0)]
  have hpoint :
      ∀ P ∈ monicPolysOfNatDegree F n,
        μ.real (E ∩ {ω | G ω = P}) *
            (if UniqueFactorizationMonoid.moebius P = 0 then (1 : ℝ) else 0) =
          - ∑ i ∈ Finset.Icc 1 (n / 2),
              ∑ D ∈ monicPolysOfNatDegree F i,
                (UniqueFactorizationMonoid.moebius D : ℝ) *
                  (μ.real (E ∩ {ω | G ω = P}) * (if D ^ 2 ∣ P then (1 : ℝ) else 0)) := by
    intro P hP
    obtain ⟨hPm, hPdeg⟩ := (mem_monicPolysOfNatDegree n).mp hP
    have hind :
        (if UniqueFactorizationMonoid.moebius P = 0 then (1 : ℝ) else 0) =
          if ¬ Squarefree P then (1 : ℝ) else 0 := by
      simp only [moebius_eq_zero_iff_not_squarefree]
    rw [hind, ite_not_squarefree_eq_neg_sum_monicPolysOfNatDegree_real hPm.ne_zero, hPdeg,
      mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    by_cases hdvd : D ^ 2 ∣ P <;> simp [hdvd, mul_comm]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [← Finset.mul_sum, ← hfiber (fun P ↦ D ^ 2 ∣ P)]

/-- The alternating square-divisor sum over all degree tuples `i : Q → Finset.Icc 1 (n / 2)` and
monic divisor tuples `D : ∀ p : Q, 𝕄_{p, i p}`:
`∑_{i} ∑_{D} (∏_{p ∈ Q} μ_p(D_p)) · μ.real {ω | ∀ p ∈ Q, D_p^2 ∣ f_p(ω)}`. -/
noncomputable def nonSqFreeAlternatingSum (μ : Measure Ω) (f : Ω → ℤ[X])
    (P : Finset Nat.Primes) (Q : Finset P) (n : ℕ) : ℝ :=
  ∑ degs ∈ Fintype.piFinset (fun _ : Q ↦ Finset.Icc 1 (n / 2)),
    ∑ D ∈ Fintype.piFinset (fun p : Q ↦ monicPolysOfNatDegree (ZMod (p.1.1 : ℕ)) (degs p)),
      (∏ p : Q, (UniqueFactorizationMonoid.moebius (D p) : ℝ)) *
        μ.real {ω | ∀ p : Q, (D p) ^ 2 ∣ multiReduce P (f ω) p.1}

/-- Definitional unfolding of `nonSqFreeAlternatingSum`. -/
theorem nonSqFreeAlternatingSum_def (μ : Measure Ω) (f : Ω → ℤ[X])
    (P : Finset Nat.Primes) (Q : Finset P) (n : ℕ) :
    nonSqFreeAlternatingSum μ f P Q n =
      ∑ degs ∈ Fintype.piFinset (fun _ : Q ↦ Finset.Icc 1 (n / 2)),
        ∑ D ∈ Fintype.piFinset
            (fun p : Q ↦ monicPolysOfNatDegree (ZMod (p.1.1 : ℕ)) (degs p)),
          (∏ p : Q, (UniqueFactorizationMonoid.moebius (D p) : ℝ)) *
            μ.real {ω | ∀ p : Q, (D p) ^ 2 ∣ multiReduce P (f ω) p.1} := by
  unfold nonSqFreeAlternatingSum; rfl

/-- When `Q = ∅`, `nonSqFreeAlternatingSum` equals `μ.real Set.univ` (hence `1` for a probability
measure). -/
@[simp] theorem nonSqFreeAlternatingSum_empty (μ : Measure Ω) (f : Ω → ℤ[X])
    (P : Finset Nat.Primes) (n : ℕ) :
    nonSqFreeAlternatingSum μ f P (∅ : Finset P) n = μ.real Set.univ := by
  simp [nonSqFreeAlternatingSum]

private theorem measurableSet_multiReduce_coord_eq (P : Finset Nat.Primes) (n : ℕ) (f : Ω → ℤ[X])
    (hmem : ∀ ω, multiReduce P (f ω) ∈ multiMonicPolys P n)
    (hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω | multiReduce P (f ω) = F})
    (q : P) (g : (ZMod (q.1 : ℕ))[X]) :
    MeasurableSet {ω | multiReduce P (f ω) q = g} := by
  classical
  have hunion :
      {ω | multiReduce P (f ω) q = g} =
        ⋃ F ∈ (multiMonicPolys P n).filter (fun F ↦ F q = g),
          {ω | multiReduce P (f ω) = F} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
    refine ⟨fun hEq ↦ ⟨multiReduce P (f ω), ⟨hmem ω, hEq⟩, rfl⟩, ?_⟩
    rintro ⟨F, ⟨_, hFq⟩, hEq⟩
    exact (congrFun hEq q).trans hFq
  rw [hunion]
  exact Finset.measurableSet_biUnion _ fun F hF ↦ hmeas F (Finset.mem_filter.mp hF).1

private theorem measurableSet_multiReduce_dvd (P : Finset Nat.Primes) (n : ℕ) (f : Ω → ℤ[X])
    (hmem : ∀ ω, multiReduce P (f ω) ∈ multiMonicPolys P n)
    (hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω | multiReduce P (f ω) = F})
    (q : P) (D : (ZMod (q.1 : ℕ))[X]) :
    MeasurableSet {ω | D ^ 2 ∣ multiReduce P (f ω) q} := by
  classical
  have hunion :
      {ω | D ^ 2 ∣ multiReduce P (f ω) q} =
        ⋃ F ∈ (multiMonicPolys P n).filter (fun F ↦ D ^ 2 ∣ F q),
          {ω | multiReduce P (f ω) = F} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
    refine ⟨fun hdvd ↦ ⟨multiReduce P (f ω), ⟨hmem ω, hdvd⟩, rfl⟩, ?_⟩
    rintro ⟨F, ⟨_, hdvd⟩, hEq⟩
    exact (congrFun hEq q) ▸ hdvd
  rw [hunion]
  exact Finset.measurableSet_biUnion _ fun F hF ↦ hmeas F (Finset.mem_filter.mp hF).1

private theorem measureReal_inter_forall_moebius_eq_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (n : ℕ)
    (hmem : ∀ ω, multiReduce P (f ω) ∈ multiMonicPolys P n)
    (hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω | multiReduce P (f ω) = F})
    (Q : Finset P) :
    ∀ {E : Set Ω}, MeasurableSet E →
      μ.real (E ∩ {ω | ∀ p ∈ Q, UniqueFactorizationMonoid.moebius (multiReduce P (f ω) p) = 0}) =
        (-1 : ℝ) ^ Q.card *
          ∑ degs ∈ Fintype.piFinset (fun _ : Q ↦ Finset.Icc 1 (n / 2)),
            ∑ D ∈ Fintype.piFinset
                (fun p : Q ↦ monicPolysOfNatDegree (ZMod (p.1.1 : ℕ)) (degs p)),
              (∏ p : Q, (UniqueFactorizationMonoid.moebius (D p) : ℝ)) *
                μ.real (E ∩ {ω | ∀ p : Q, (D p) ^ 2 ∣ multiReduce P (f ω) p.1}) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    intro E _
    simp
  | insert a S ha ih =>
    intro E hE
    have hsplit_set :
        E ∩ {ω | ∀ p ∈ insert a S,
            UniqueFactorizationMonoid.moebius (multiReduce P (f ω) p) = 0} =
          (E ∩ {ω | ∀ p ∈ S,
            UniqueFactorizationMonoid.moebius (multiReduce P (f ω) p) = 0}) ∩
            {ω | UniqueFactorizationMonoid.moebius (multiReduce P (f ω) a) = 0} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
      tauto
    have hE_S : MeasurableSet
        (E ∩ {ω | ∀ p ∈ S, UniqueFactorizationMonoid.moebius (multiReduce P (f ω) p) = 0}) := by
      have hS_set :
          {ω | ∀ p ∈ S, UniqueFactorizationMonoid.moebius (multiReduce P (f ω) p) = 0} =
            ⋃ F ∈ (multiMonicPolys P n).filter
                (fun F ↦ ∀ p ∈ S, UniqueFactorizationMonoid.moebius (F p) = 0),
              {ω | multiReduce P (f ω) = F} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
        refine ⟨fun h ↦ ⟨multiReduce P (f ω), ⟨hmem ω, h⟩, rfl⟩, ?_⟩
        rintro ⟨F, ⟨_, hF⟩, hEq⟩
        rwa [hEq]
      rw [hS_set]
      exact hE.inter (Finset.measurableSet_biUnion _ fun F hF ↦ hmeas F (Finset.mem_filter.mp hF).1)
    rw [hsplit_set,
      measureReal_inter_moebius_eq_zero (fun ω ↦ multiReduce P (f ω) a)
        (fun ω ↦ (mem_monicPolysOfNatDegree n).mpr (((mem_multiMonicPolys P n).mp (hmem ω)) a))
        (fun g _ ↦ measurableSet_multiReduce_coord_eq P n f hmem hmeas a g) hE_S]
    have hswap :
        ∀ (i : ℕ) (Da : (ZMod (a.1 : ℕ))[X]),
          (E ∩ {ω | ∀ p ∈ S,
              UniqueFactorizationMonoid.moebius (multiReduce P (f ω) p) = 0}) ∩
            {ω | Da ^ 2 ∣ multiReduce P (f ω) a} =
          (E ∩ {ω | Da ^ 2 ∣ multiReduce P (f ω) a}) ∩
            {ω | ∀ p ∈ S, UniqueFactorizationMonoid.moebius (multiReduce P (f ω) p) = 0} := by
      intro i Da; ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    have hinner :
        ∀ i ∈ Finset.Icc 1 (n / 2),
          ∑ Da ∈ monicPolysOfNatDegree (ZMod (a.1 : ℕ)) i,
            (UniqueFactorizationMonoid.moebius Da : ℝ) *
              μ.real ((E ∩ {ω | ∀ p ∈ S,
                UniqueFactorizationMonoid.moebius (multiReduce P (f ω) p) = 0}) ∩
                {ω | Da ^ 2 ∣ multiReduce P (f ω) a}) =
          (-1 : ℝ) ^ S.card *
            ∑ degs ∈ Fintype.piFinset (fun _ : S ↦ Finset.Icc 1 (n / 2)),
              ∑ Da ∈ monicPolysOfNatDegree (ZMod (a.1 : ℕ)) i,
                ∑ D ∈ Fintype.piFinset
                    (fun p : S ↦ monicPolysOfNatDegree (ZMod (p.1.1 : ℕ)) (degs p)),
                  ((UniqueFactorizationMonoid.moebius Da : ℝ) *
                    ∏ p : S, (UniqueFactorizationMonoid.moebius (D p) : ℝ)) *
                    μ.real ((E ∩ {ω | Da ^ 2 ∣ multiReduce P (f ω) a}) ∩
                      {ω | ∀ p : S, (D p) ^ 2 ∣ multiReduce P (f ω) p.1}) := by
      intro i _
      have hterm :
          ∀ Da ∈ monicPolysOfNatDegree (ZMod (a.1 : ℕ)) i,
            (UniqueFactorizationMonoid.moebius Da : ℝ) *
              μ.real ((E ∩ {ω | ∀ p ∈ S,
                UniqueFactorizationMonoid.moebius (multiReduce P (f ω) p) = 0}) ∩
                {ω | Da ^ 2 ∣ multiReduce P (f ω) a}) =
            (-1 : ℝ) ^ S.card *
              ∑ degs ∈ Fintype.piFinset (fun _ : S ↦ Finset.Icc 1 (n / 2)),
                ∑ D ∈ Fintype.piFinset
                    (fun p : S ↦ monicPolysOfNatDegree (ZMod (p.1.1 : ℕ)) (degs p)),
                  ((UniqueFactorizationMonoid.moebius Da : ℝ) *
                    ∏ p : S, (UniqueFactorizationMonoid.moebius (D p) : ℝ)) *
                    μ.real ((E ∩ {ω | Da ^ 2 ∣ multiReduce P (f ω) a}) ∩
                      {ω | ∀ p : S, (D p) ^ 2 ∣ multiReduce P (f ω) p.1}) := by
        intro Da _
        rw [hswap i Da, ih (hE.inter (measurableSet_multiReduce_dvd P n f hmem hmeas a Da)),
          ← mul_assoc, mul_comm (UniqueFactorizationMonoid.moebius Da : ℝ) ((-1 : ℝ) ^ S.card),
          mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun degs _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun D _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← neg_mul,
      show -((-1 : ℝ) ^ S.card) = (-1 : ℝ) ^ (insert a S).card by
        rw [Finset.card_insert_of_notMem ha, pow_succ']; ring]
    congr 1
    let eDeg : (ℕ × (↥S → ℕ)) ≃ (↥(insert a S) → ℕ) :=
      { toFun := fun x p ↦
          if hp : p.1 = a then x.1 else x.2 ⟨p.1, (Finset.mem_insert.mp p.2).resolve_left hp⟩
        invFun := fun d' ↦ (d' ⟨a, Finset.mem_insert_self a S⟩,
          fun p ↦ d' ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
        left_inv := fun ⟨i, d⟩ ↦ by
          refine Prod.ext (by simp) ?_
          funext p
          have hne : p.1 ≠ a := fun h ↦ ha (h ▸ p.2)
          simp [hne]
        right_inv := fun d' ↦ by
          funext ⟨q, hq⟩
          by_cases hp : q = a
          · subst hp; simp
          · simp [hp] }
    have hprodDeg := (Finset.sum_product' (Finset.Icc 1 (n / 2))
      (Fintype.piFinset (fun _ : S ↦ Finset.Icc 1 (n / 2)))
      (fun i degs ↦
        ∑ Da ∈ monicPolysOfNatDegree (ZMod (a.1 : ℕ)) i,
          ∑ D ∈ Fintype.piFinset
              (fun p : S ↦ monicPolysOfNatDegree (ZMod (p.1.1 : ℕ)) (degs p)),
            ((UniqueFactorizationMonoid.moebius Da : ℝ) *
              ∏ p : S, (UniqueFactorizationMonoid.moebius (D p) : ℝ)) *
              μ.real ((E ∩ {ω | Da ^ 2 ∣ multiReduce P (f ω) a}) ∩
                {ω | ∀ p : S, (D p) ^ 2 ∣ multiReduce P (f ω) p.1}))).symm
    refine hprodDeg.trans (Finset.sum_bij (fun x _ ↦ eDeg x) ?_ ?_ ?_ ?_)
    · rintro ⟨i, degs⟩ hx
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hx ⊢
      intro p
      by_cases hp : p.1 = a
      · simp [eDeg, hp, hx.1]
      · simp [eDeg, hp, hx.2]
    · intro _ _ _ _ h; exact eDeg.injective h
    · intro d' hd'
      refine ⟨eDeg.symm d', ?_, eDeg.apply_symm_apply d'⟩
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hd' ⊢
      exact ⟨hd' ⟨a, Finset.mem_insert_self a S⟩, fun p ↦ hd' ⟨p.1, Finset.mem_insert_of_mem p.2⟩⟩
    · rintro ⟨i, degs⟩ _
      dsimp only
      let eD :
          ((ZMod (a.1 : ℕ))[X] × (∀ p : S, (ZMod (p.1.1 : ℕ))[X])) ≃
            (∀ p : ↥(insert a S), (ZMod (p.1.1 : ℕ))[X]) :=
        { toFun := fun x ⟨q, hq⟩ ↦
            if hp : q = a then hp.symm ▸ x.1
            else x.2 ⟨q, (Finset.mem_insert.mp hq).resolve_left hp⟩
          invFun := fun D' ↦ (D' ⟨a, Finset.mem_insert_self a S⟩,
            fun p ↦ D' ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
          left_inv := fun ⟨Da, D⟩ ↦ by
            refine Prod.ext (by simp) ?_
            funext p
            have hne : p.1 ≠ a := fun h ↦ ha (h ▸ p.2)
            simp [hne]
          right_inv := fun D' ↦ by
            funext ⟨q, hq⟩
            by_cases hp : q = a
            · subst hp; simp
            · simp [hp] }
      have hprodD := (Finset.sum_product' (monicPolysOfNatDegree (ZMod (a.1 : ℕ)) i)
        (Fintype.piFinset (fun p : S ↦ monicPolysOfNatDegree (ZMod (p.1.1 : ℕ)) (degs p)))
        (fun Da D ↦
          ((UniqueFactorizationMonoid.moebius Da : ℝ) *
            ∏ p : S, (UniqueFactorizationMonoid.moebius (D p) : ℝ)) *
            μ.real ((E ∩ {ω | Da ^ 2 ∣ multiReduce P (f ω) a}) ∩
              {ω | ∀ p : S, (D p) ^ 2 ∣ multiReduce P (f ω) p.1}))).symm
      refine hprodD.trans (Finset.sum_bij (fun x _ ↦ eD x) ?_ ?_ ?_ ?_)
      · rintro ⟨Da, D⟩ hx
        simp only [Finset.mem_product, Fintype.mem_piFinset] at hx ⊢
        intro ⟨q, hq⟩
        by_cases hp : q = a
        · subst hp; simpa [eD, eDeg] using hx.1
        · simpa [eD, eDeg, hp] using hx.2 ⟨q, (Finset.mem_insert.mp hq).resolve_left hp⟩
      · intro _ _ _ _ h; exact eD.injective h
      · intro D' hD'
        refine ⟨eD.symm D', ?_, eD.apply_symm_apply D'⟩
        simp only [Finset.mem_product, Fintype.mem_piFinset] at hD' ⊢
        refine ⟨by simpa [eD, eDeg] using hD' ⟨a, Finset.mem_insert_self a S⟩, fun p ↦ ?_⟩
        have hne : p.1 ≠ a := fun h ↦ ha (h ▸ p.2)
        simpa [eD, eDeg, hne] using hD' ⟨p.1, Finset.mem_insert_of_mem p.2⟩
      · rintro ⟨Da, D⟩ _
        dsimp only
        congr 1
        · have ha_mem : (⟨a, Finset.mem_insert_self a S⟩ : ↥(insert a S)) ∈ Finset.univ :=
            Finset.mem_univ _
          rw [← Finset.mul_prod_erase _ _ ha_mem]
          congr 1
          · simp [eD]
          · refine Finset.prod_bij (fun p _ ↦ ⟨p.1, Finset.mem_insert_of_mem p.2⟩) ?_ ?_ ?_ ?_
            · intro p _
              have hne : p.1 ≠ a := fun h ↦ ha (h ▸ p.2)
              exact Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), Finset.mem_univ _⟩
            · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun x : ↥(insert a S) ↦ x.1) h)
            · intro ⟨q, hq⟩ hq_er
              have hne : q ≠ a := by
                intro hEq; subst hEq; simp at hq_er
              exact ⟨⟨q, (Finset.mem_insert.mp hq).resolve_left hne⟩, Finset.mem_univ _, rfl⟩
            · intro p _
              have hne : p.1 ≠ a := fun h ↦ ha (h ▸ p.2)
              simp [eD, hne]
        · congr 1
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨hωE, hDa⟩, hDS⟩
            refine ⟨hωE, fun ⟨q, hq⟩ ↦ ?_⟩
            by_cases hp : q = a
            · subst hp; simpa [eD] using hDa
            · simpa [eD, hp] using hDS ⟨q, (Finset.mem_insert.mp hq).resolve_left hp⟩
          · rintro ⟨hωE, hall⟩
            refine ⟨⟨hωE, by simpa [eD] using hall ⟨a, Finset.mem_insert_self a S⟩⟩, fun p ↦ ?_⟩
            have hne : p.1 ≠ a := fun h ↦ ha (h ▸ p.2)
            simpa [eD, hne] using hall ⟨p.1, Finset.mem_insert_of_mem p.2⟩

/-- **Multi-prime non-squarefree expectation formula**: for any finite measure `μ`,
`𝔼_P(η_Q) = (-1)^|Q| · nonSqFreeAlternatingSum μ f P Q n`. -/
theorem pushforwardExpect_multiNonSqFreeInd {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℤ[X])
    (P : Finset Nat.Primes) (Q : Finset P) (n : ℕ)
    (hmem : ∀ ω, multiReduce P (f ω) ∈ multiMonicPolys P n)
    (hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω | multiReduce P (f ω) = F}) :
    pushforwardExpect μ f P n (multiNonSqFreeInd Q) =
      (-1 : ℝ) ^ Q.card * nonSqFreeAlternatingSum μ f P Q n := by
  have hind :
      pushforwardExpect μ f P n (multiNonSqFreeInd Q) =
        μ.real (Set.univ ∩
          {ω | ∀ p ∈ Q, UniqueFactorizationMonoid.moebius (multiReduce P (f ω) p) = 0}) := by
    rw [Set.univ_inter]
    calc pushforwardExpect μ f P n (multiNonSqFreeInd Q)
        = pushforwardExpect μ f P n
            (fun F ↦ if ∀ p ∈ Q, UniqueFactorizationMonoid.moebius (F p) = 0 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun F _ ↦ by rw [multiNonSqFreeInd_eq_indicator]
      _ = μ.real {ω | ∀ p ∈ Q, UniqueFactorizationMonoid.moebius (multiReduce P (f ω) p) = 0} :=
          pushforwardExpect_indicator f P n hmem hmeas _
  rw [hind, measureReal_inter_forall_moebius_eq_zero f P n hmem hmeas Q MeasurableSet.univ]
  simp only [Set.univ_inter, nonSqFreeAlternatingSum]

/-- Absolute value form of the multi-prime non-squarefree expectation formula:
`𝔼_P(η_Q) = |nonSqFreeAlternatingSum μ f P Q n|`. -/
theorem abs_pushforwardExpect_multiNonSqFreeInd_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (Q : Finset P) (n : ℕ)
    (hmem : ∀ ω, multiReduce P (f ω) ∈ multiMonicPolys P n)
    (hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω | multiReduce P (f ω) = F}) :
    pushforwardExpect μ f P n (multiNonSqFreeInd Q) =
      |nonSqFreeAlternatingSum μ f P Q n| := by
  have hnonneg : 0 ≤ pushforwardExpect μ f P n (multiNonSqFreeInd Q) :=
    Finset.sum_nonneg fun F _ ↦
      mul_nonneg (pushforwardProb_nonneg μ f P F) (multiNonSqFreeInd_nonneg Q F)
  rw [← abs_of_nonneg hnonneg, pushforwardExpect_multiNonSqFreeInd f P Q n hmem hmeas,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

end NonSqFreeFormula

/-! ### 4. Algebraic Product Expansion of Square-Discriminant Indicators -/

section ProductExpansion

/-- **Algebraic expansion identity**: for any prime set `P`, degree `n`, and polynomial tuple `F`,
`∏_{p ∈ P} (1 + (-1)^n μ_p(F_p) + 1_{μ_p(F_p) = 0})` expands as
`∑_{Q ⊆ P} η_Q(F) + ∑_{∅ ≠ Q ⊆ P} (-1)^{n |Q|} μ_Q(F) ∑_{R ⊆ P \ Q} η_R(F)`. -/
theorem prod_one_add_signed_moebius_add_ind_eq (P : Finset Nat.Primes) (n : ℕ)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    ∏ p : P, (1 + (-1 : ℝ) ^ n * (UniqueFactorizationMonoid.moebius (F p) : ℝ) +
        (if UniqueFactorizationMonoid.moebius (F p) = 0 then (1 : ℝ) else 0)) =
      (∑ Q : Finset P, multiNonSqFreeInd Q F) +
        ∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
          (-1 : ℝ) ^ (n * Q.card) * multiMoebius Q F *
            ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F := by
  classical
  let a : P → ℝ := fun p ↦ (-1 : ℝ) ^ n * (UniqueFactorizationMonoid.moebius (F p) : ℝ)
  let b : P → ℝ := fun p ↦ if UniqueFactorizationMonoid.moebius (F p) = 0 then (1 : ℝ) else 0
  have h1 :
      (∏ p : P, (1 + a p + b p)) =
        ∑ Q : Finset P, (∏ p ∈ Q, a p) * ∏ p ∈ Qᶜ, (1 + b p) := by
    have hre : ∀ p : P, 1 + a p + b p = a p + (1 + b p) := fun p ↦ by ring
    simp_rw [hre]
    exact Fintype.prod_add a (fun p ↦ 1 + b p)
  have h2 :
      ∀ Q : Finset P,
        (∏ p ∈ Q, a p) * ∏ p ∈ Qᶜ, (1 + b p) =
          (-1 : ℝ) ^ (n * Q.card) * multiMoebius Q F *
            ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F := by
    intro Q
    have hQ : ∏ p ∈ Q, a p = (-1 : ℝ) ^ (n * Q.card) * multiMoebius Q F := by
      simp only [a, multiMoebius, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
    have hQc : ∏ p ∈ Qᶜ, (1 + b p) = ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F := by
      rw [Finset.prod_one_add]
      rfl
    rw [hQ, hQc]
  rw [h1, Finset.sum_congr rfl fun Q _ ↦ h2 Q,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset P))]
  congr 1
  simp only [Finset.card_empty, mul_zero, pow_zero, multiMoebius_empty, mul_one, one_mul,
    Finset.compl_empty, Finset.powerset_univ]

/-- Complement subset-sum bound: for every `Q : Finset P` and tuple `F`,
`0 ≤ ∑_{R ⊆ Qᶜ} η_R(F) ≤ 2 ^ (P.card - Q.card)`. -/
theorem sum_sdiff_multiNonSqFreeInd_le {P : Finset Nat.Primes} (Q : Finset P)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    0 ≤ ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F ∧
      ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F ≤ (2 : ℝ) ^ (P.card - Q.card) := by
  refine ⟨Finset.sum_nonneg fun R _ ↦ multiNonSqFreeInd_nonneg R F, ?_⟩
  calc ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F
      ≤ ∑ _R ∈ Qᶜ.powerset, (1 : ℝ) := Finset.sum_le_sum fun R _ ↦ multiNonSqFreeInd_le_one R F
    _ = ((Qᶜ.powerset).card : ℝ) := by simp
    _ = (2 : ℝ) ^ Qᶜ.card := by rw [Finset.card_powerset]; push_cast; rfl
    _ = (2 : ℝ) ^ (P.card - Q.card) := by
        congr 1
        rw [Finset.card_compl, Fintype.card_coe]

/-- Exact Stickelberger–Swan expansion of the pushforward expectation of the simultaneous
square-discriminant indicator across a finite set of odd primes `P`:
`𝔼_P(∏_{p ∈ P} 1_{disc(F_p) = □}) =`
`2^{-|P|} (∑_{Q ⊆ P} 𝔼_P(η_Q) + ∑_{∅ ≠ Q ⊆ P} (-1)^{n |Q|} 𝔼_P(μ_Q · ∑_{R ⊆ Qᶜ} η_R))`. -/
theorem pushforwardExpect_prod_isSquare_discr {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (n : ℕ)
    (hodd : ∀ p ∈ P, (p : ℕ) ≠ 2) :
    pushforwardExpect μ f P n
        (fun F ↦ ∏ p : P, if IsSquare (F p).discr then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ P.card)⁻¹ *
        ((∑ Q : Finset P, pushforwardExpect μ f P n (multiNonSqFreeInd Q)) +
          ∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
            (-1 : ℝ) ^ (n * Q.card) *
              pushforwardExpect μ f P n
                (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)) := by
  classical
  have hpoint :
      ∀ F ∈ multiMonicPolys P n,
        (∏ p : P, if IsSquare (F p).discr then (1 : ℝ) else 0) =
          ((2 : ℝ) ^ P.card)⁻¹ *
            ((∑ Q : Finset P, multiNonSqFreeInd Q F) +
              ∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
                (-1 : ℝ) ^ (n * Q.card) *
                  (multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)) := by
    intro F hF
    have hFmem := (mem_multiMonicPolys P n).mp hF
    have hprod :
        (∏ p : P, if IsSquare (F p).discr then (1 : ℝ) else 0) =
          ∏ p : P,
            ((1 + (-1 : ℝ) ^ n * (UniqueFactorizationMonoid.moebius (F p) : ℝ) +
              (if UniqueFactorizationMonoid.moebius (F p) = 0 then (1 : ℝ) else 0)) / 2) := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      obtain ⟨hFm, hFdeg⟩ := hFmem p
      have hchar : ringChar (ZMod (p.1 : ℕ)) ≠ 2 := by
        rw [ZMod.ringChar_zmod_n]; exact hodd p.1 p.2
      simpa only [hFdeg] using indicator_isSquare_discr_eq hchar hFm.ne_zero
    rw [hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      div_eq_inv_mul, prod_one_add_signed_moebius_add_ind_eq]
    congr 2
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc pushforwardExpect μ f P n
          (fun F ↦ ∏ p : P, if IsSquare (F p).discr then (1 : ℝ) else 0)
      = pushforwardExpect μ f P n
          (fun F ↦ ((2 : ℝ) ^ P.card)⁻¹ *
            ((∑ Q : Finset P, multiNonSqFreeInd Q F) +
              ∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
                (-1 : ℝ) ^ (n * Q.card) *
                  (multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F))) :=
        Finset.sum_congr rfl fun F hF ↦ congrArg (pushforwardProb μ f P F * ·) (hpoint F hF)
    _ = ((2 : ℝ) ^ P.card)⁻¹ *
          ((∑ Q : Finset P, pushforwardExpect μ f P n (multiNonSqFreeInd Q)) +
            ∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
              (-1 : ℝ) ^ (n * Q.card) *
                pushforwardExpect μ f P n
                  (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)) := by
        rw [pushforwardExpect_const_mul, pushforwardExpect_add, pushforwardExpect_sum,
          pushforwardExpect_sum]
        congr 2
        exact Finset.sum_congr rfl fun Q _ ↦ pushforwardExpect_const_mul μ f P n _ _

/-- **Square-discriminant probability upper bound**: for a random monic integral polynomial `f` of
degree `n` and a finite set of odd primes `P`, `μ.real {ω | IsSquare (f ω).discr}` is bounded above
by `2^{-|P|} (∑_{Q ⊆ P} 𝔼_P(η_Q) + ∑_{∅ ≠ Q ⊆ P} (-1)^{n |Q|} 𝔼_P(μ_Q · ∑_{R ⊆ Qᶜ} η_R))`. -/
theorem measureReal_isSquare_discr_le_pushforwardExpect {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℤ[X]) (P : Finset Nat.Primes) (n : ℕ)
    (hmon : ∀ ω, (f ω).Monic ∧ (f ω).natDegree = n)
    (hmeas : ∀ F ∈ multiMonicPolys P n, MeasurableSet {ω | multiReduce P (f ω) = F})
    (hodd : ∀ p ∈ P, (p : ℕ) ≠ 2) :
    μ.real {ω | IsSquare (f ω).discr} ≤
      ((2 : ℝ) ^ P.card)⁻¹ *
        ((∑ Q : Finset P, pushforwardExpect μ f P n (multiNonSqFreeInd Q)) +
          ∑ Q ∈ (Finset.univ : Finset (Finset P)).erase ∅,
            (-1 : ℝ) ^ (n * Q.card) *
              pushforwardExpect μ f P n
                (fun F ↦ multiMoebius Q F * ∑ R ∈ Qᶜ.powerset, multiNonSqFreeInd R F)) := by
  classical
  have hmem : ∀ ω, multiReduce P (f ω) ∈ multiMonicPolys P n :=
    fun ω ↦ multiReduce_mem_multiMonicPolys P (hmon ω).1 (hmon ω).2
  have hsub :
      {ω | IsSquare (f ω).discr} ⊆ {ω | ∀ p : P, IsSquare (multiReduce P (f ω) p).discr} := by
    intro ω hsq p
    exact isSquare_discr_map_zmod_of_isSquare (hmon ω).1 (p.1 : ℕ) hsq
  have hind :
      (fun F : ∀ p : P, (ZMod (p.1 : ℕ))[X] ↦
        ∏ p : P, if IsSquare (F p).discr then (1 : ℝ) else 0) =
      (fun F ↦ if ∀ p : P, IsSquare (F p).discr then (1 : ℝ) else 0) := by
    funext F
    by_cases h : ∀ p : P, IsSquare (F p).discr
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun p _ ↦ ite_eq_left (h p)
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨p, hp⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)
  calc μ.real {ω | IsSquare (f ω).discr}
      ≤ μ.real {ω | ∀ p : P, IsSquare (multiReduce P (f ω) p).discr} :=
        measureReal_mono hsub
    _ = pushforwardExpect μ f P n
          (fun F ↦ if ∀ p : P, IsSquare (F p).discr then (1 : ℝ) else 0) :=
        (pushforwardExpect_indicator (μ := μ) f P n hmem hmeas
          (fun F ↦ ∀ p : P, IsSquare (F p).discr)).symm
    _ = pushforwardExpect μ f P n
          (fun F ↦ ∏ p : P, if IsSquare (F p).discr then (1 : ℝ) else 0) := by
        rw [hind]
    _ = _ := pushforwardExpect_prod_isSquare_discr μ f P n hodd

end ProductExpansion

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete witness for `multiReduce_monicOfCoeffs_mem` over `{3, 5}` at degree `2`:
`X^2 + 1` reduces into `multiMonicPolys {3, 5} 2`. -/
theorem multiReduce_X_sq_add_one_mem_witness :
    let P : Finset Nat.Primes := {⟨3, Nat.prime_three⟩, ⟨5, by decide⟩}
    multiReduce P (X ^ 2 + 1 : ℤ[X]) ∈ multiMonicPolys P 2 := by
  intro P
  have hlt : (1 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
    rw [degree_one, degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by decide)
  exact multiReduce_mem_multiMonicPolys P ((monic_X_pow 2).add_of_left hlt)
    (by rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt), natDegree_X_pow])

/-- Concrete witness for `multiNonSqFreeInd` at `X^2` over `{3}`: `η_{{3}}(X^2) = 1`. -/
theorem multiNonSqFreeInd_X_sq_zmod_three_witness :
    let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
    let P : Finset Nat.Primes := {p3}
    multiNonSqFreeInd (P := P) Finset.univ (fun p ↦ (X ^ 2 : (ZMod (p.1 : ℕ))[X])) = 1 := by
  intro p3 P
  rw [multiNonSqFreeInd_eq_indicator, ite_eq_left]
  intro p _
  rw [moebius_eq_zero_iff_not_squarefree]
  intro hsf
  exact Polynomial.irreducible_X.not_isUnit (hsf X (by rw [sq]))

/-- Concrete witness for `prod_one_add_signed_moebius_add_ind_eq` at `X^2` over `{3}`:
both sides evaluate to `2`. -/
theorem prod_one_add_signed_moebius_add_ind_witness_zmod_three :
    let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
    let P : Finset Nat.Primes := {p3}
    (∏ p : P, (1 + (-1 : ℝ) ^ 2 *
        (UniqueFactorizationMonoid.moebius (X ^ 2 : (ZMod (p.1 : ℕ))[X]) : ℝ) +
        (if UniqueFactorizationMonoid.moebius (X ^ 2 : (ZMod (p.1 : ℕ))[X]) = 0
          then (1 : ℝ) else 0))) = 2 := by
  intro p3 P
  have hμ : ∀ p : P, UniqueFactorizationMonoid.moebius (X ^ 2 : (ZMod (p.1 : ℕ))[X]) = 0 := by
    intro p
    rw [moebius_eq_zero_iff_not_squarefree]
    intro hsf
    exact Polynomial.irreducible_X.not_isUnit (hsf X (by rw [sq]))
  have hterm :
      (∏ p : P, (1 + (-1 : ℝ) ^ 2 *
          (UniqueFactorizationMonoid.moebius (X ^ 2 : (ZMod (p.1 : ℕ))[X]) : ℝ) +
          (if UniqueFactorizationMonoid.moebius (X ^ 2 : (ZMod (p.1 : ℕ))[X]) = 0
            then (1 : ℝ) else 0))) =
        ∏ _p : P, (2 : ℝ) :=
    Finset.prod_congr rfl fun p _ ↦ by rw [hμ p]; norm_num
  rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  simp [P]

end Witnesses

end Papers.arxiv_2404_13559
