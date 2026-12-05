module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, and Kijung Shin, "Tackling Prevalent
Conditions in Unsupervised Combinatorial Optimization: Cardinality, Minimum, Covering, and More",
arXiv:2405.08424 (v1), https://arxiv.org/abs/2405.08424. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.Distributions.PoissonBinomialCond
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2405_08424.Defs

/-!
# Tight Upper Bounds, Probabilistic Objectives, and Incremental Differences for Prevalent Conditions

Formalization of Section 4 and Appendices A, B.3, and C.1 of `arXiv:2405.08424v1`, constructing
tight upper bounds (TUBs), closed-form independent Bernoulli expectations, and single-coordinate
incremental differences (IDs) for four combinatorial condition families:

1. **Cardinality constraints**: minimum distance `cardViolationDist` to a nonempty target set `Cc`,
   tight upper bound `cardTightUB`, Poisson–binomial expectation `cardProbObj`, DFT formula
   `poissonBinomialElemPoly_dft` (and real part `poissonBinomialElemPoly_dft_re`), leave-one-out
   recurrences `poissonBinomialElemPoly_rec_zero` and `poissonBinomialElemPoly_rec_succ`, inversions
   `poissonBinomialElemPoly_leaveOneOut_eq_of_ne_one` and
   `poissonBinomialElemPoly_leaveOneOut_eq_of_ne_zero`, and IDs `cardIncreZero_eq`,
   `cardIncreOne_eq`.
2. **Minimum with respect to a chosen subset**: subset minimum `minWrtSubsetObj`, tight upper bound
   `minWrtSubset_tightUB`, ordered expectation `minWrtSubsetProbObj` and
   `minWrtSubsetProbObj_eq_bernoulliExp`, IDs `minWrtSubsetIncreZero_eq` (and
   `minWrtSubsetIncreZero_eq_noDiv`), counterexample `minWrtSubsetIncreOne_literal_counterexample`,
   and repaired identity `minWrtSubsetIncreOne_eq`.
3. **Neighborhood covering**: uncovered indicator `coverViolation`, tight upper bound
   `cover_tightUB`, uncovered probability `coverProbObj`, counterexample
   `coverObj_literal_counterexample`, repaired identities `coverProbObj_eq_bernoulliExp` and
   `bernoulliEventProb_covered_eq`, IDs `coverIncre_not_adj`, `coverIncreZero_eq`,
   `coverIncreOne_eq`, sign counterexample `coverIncre_literal_counterexample`, and Weierstrass
   lower bounds `one_sub_sum_le_prod_one_sub` and `max_zero_one_sub_sum_le_prod_one_sub`.
4. **Cliques**: non-edge pair count `cliqueViolationCount`, tight upper bound `clique_tightUB`,
   quadratic expectation `cliqueProbObj` and `cliqueProbObj_eq_bernoulliExp`, and IDs
   `cliqueIncreZero_eq` and `cliqueIncreOne_eq`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2405_08424`:

- `cardViolationDist`, `cardTightUB`,
  `cardProbObj`, `cardProbObj_eq_bernoulliExp`,
  `poissonBinomialElemPoly_dft`,
  `poissonBinomialElemPoly_dft_re`,
  `poissonBinomialElemPoly_rec_zero`,
  `poissonBinomialElemPoly_rec_succ`,
  `poissonBinomialElemPoly_leaveOneOut_eq_of_ne_one`,
  `poissonBinomialElemPoly_leaveOneOut_eq_of_ne_zero`,
  `cardIncreZero_eq`, `cardIncreOne_eq`.
- `minWrtSubsetObj`, `minWrtSubset_tightUB`,
  `minWrtSubsetProbObj`,
  `minWrtSubsetProbObj_eq_bernoulliExp`,
  `minWrtSubsetIncreZero_eq_noDiv`,
  `minWrtSubsetIncreZero_eq`,
  `minWrtSubsetIncreOne_literal_counterexample`,
  `minWrtSubsetIncreOne_eq`.
- `coverViolation`, `cover_tightUB`,
  `coverProbObj`, `coverObj_literal_counterexample`,
  `coverProbObj_eq_bernoulliExp`,
  `bernoulliEventProb_covered_eq`, `coverIncre_not_adj`,
  `coverIncreZero_eq`, `coverIncreOne_eq`,
  `coverIncre_literal_counterexample`,
  `one_sub_sum_le_prod_one_sub`,
  `max_zero_one_sub_sum_le_prod_one_sub`.
- `cliqueViolationCount`, `clique_tightUB`,
  `cliqueProbObj`, `cliqueProbObj_eq_bernoulliExp`,
  `cliqueIncreZero_eq`, `cliqueIncreOne_eq`.

## Source correspondence

- `040anlys.tex`,
  `A01proof.tex`, and `A03tcncl.tex`.
- `040anlys.tex` and `A01proof.tex`.
- `040anlys.tex`, `A01proof.tex`, and `A02bkgrd.tex`.
- `040anlys.tex` and `A01proof.tex`.

## Formalization Notes

1. `040anlys.tex` (`\label{lem:opt_incre}`, second equation): setting $p_{v_j} \gets 1$ omits the
   all-unselected boundary term $+\left(\prod_{k=1}^n (1 - p_{v_k})\right) d_j$
   (`minWrtSubsetIncreOne_literal_counterexample`, repaired in `minWrtSubsetIncreOne_eq`).
2. `040anlys.tex`: $\prod_{v \in N_i} (1 - p_v)$ is the uncovered
   probability $\mathbb{E}[\hat{f}_{\mathrm{cv}}]$, not the covered event probability
   (`coverObj_literal_counterexample`, repaired in `coverProbObj_eq_bernoulliExp` and
   `bernoulliEventProb_covered_eq`).
3. `040anlys.tex` (`\label{lem:cover_incre}`, first equation): the product factor in
   $\Delta \tilde{f}_{\mathrm{cv}}(j, 0, p; i)$ is written $(p_v - 1)$ instead of $(1 - p_v)$
   (`coverIncre_literal_counterexample`, repaired in `coverIncreZero_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2405_08424

/-! ### Section 4.1: Cardinality Constraints and Fourier Poisson–Binomial Formula -/

section Cardinality

/-- Minimum $\ell_1$ distance $\min_{k \in C_c} \lvert \lvert V_X \rvert - k \rvert$ from the
cardinality of `chosenSet X` to a nonempty finite target set `Cc : Finset ℕ`. -/
def cardViolationDist {V : Type*} [Fintype V] (Cc : Finset ℕ) (hCc : Cc.Nonempty)
    (X : V → Bool) : ℕ :=
  (Cc.image (fun k ↦ Nat.dist (chosenSet X).card k)).min' (hCc.image _)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.cardViolationDist`. -/
lemma cardViolationDist_def {V : Type*} [Fintype V] (Cc : Finset ℕ) (hCc : Cc.Nonempty)
    (X : V → Bool) :
    cardViolationDist Cc hCc X =
      (Cc.image (fun k ↦ Nat.dist (chosenSet X).card k)).min' (hCc.image _) := rfl

/-- `cardViolationDist Cc hCc X` vanishes if and only if `(chosenSet X).card ∈ Cc`. -/
@[simp, grind =]
lemma cardViolationDist_eq_zero_iff {V : Type*} [Fintype V] (Cc : Finset ℕ) (hCc : Cc.Nonempty)
    (X : V → Bool) :
    cardViolationDist Cc hCc X = 0 ↔ (chosenSet X).card ∈ Cc := by
  rw [cardViolationDist_def]
  refine ⟨fun h0 ↦ ?_, fun hmem ↦ ?_⟩
  · have hmin := Finset.min'_mem
      (Cc.image (fun k ↦ Nat.dist (chosenSet X).card k)) (hCc.image _)
    rw [h0] at hmin
    obtain ⟨k, hkCc, hkdist⟩ := Finset.mem_image.mp hmin
    rwa [Nat.eq_of_dist_eq_zero hkdist]
  · exact Nat.eq_zero_of_le_zero (Finset.min'_le _ _
      (Finset.mem_image.mpr ⟨(chosenSet X).card, hmem, Nat.dist_self _⟩))

/-- When `(chosenSet X).card ∉ Cc`, `cardViolationDist Cc hCc X` is at least `1`. -/
@[simp]
lemma one_le_cardViolationDist_of_notMem {V : Type*} [Fintype V] {Cc : Finset ℕ}
    (hCc : Cc.Nonempty) {X : V → Bool} (hX : (chosenSet X).card ∉ Cc) :
    1 ≤ cardViolationDist Cc hCc X := by
  have hne : cardViolationDist Cc hCc X ≠ 0 :=
    mt (cardViolationDist_eq_zero_iff Cc hCc X).mp hX
  omega

/-- `cardViolationDist` is a tight upper bound of the cardinality-constraint violation indicator
whenever at least one cardinality in `Cc` is achievable on `V`. -/
theorem cardTightUB {V : Type*} [Fintype V] [DecidableEq V]
    (Cc : Finset ℕ) (hCc : Cc.Nonempty) (hfeas : ∃ k ∈ Cc, k ≤ Fintype.card V) :
    IsTightUB
      (fun X : V → Bool ↦ if (chosenSet X).card ∉ Cc then (1 : ℝ) else 0)
      (fun X ↦ (cardViolationDist Cc hCc X : ℝ)) := by
  classical
  let C : Set (V → Bool) := {X | (chosenSet X).card ∈ Cc}
  have hC : C.Nonempty := by
    obtain ⟨k, hkCc, hkCard⟩ := hfeas
    obtain ⟨S, -, hScard⟩ :=
      Finset.exists_subset_card_eq (by simpa using hkCard : k ≤ (Finset.univ : Finset V).card)
    let X₀ : V → Bool := fun v ↦ decide (v ∈ S)
    have hchosen : chosenSet X₀ = S := by ext v; simp [X₀]
    exact ⟨X₀, by simp [C, hchosen, hScard, hkCc]⟩
  refine (isTightUB_indicator_iff hC _).mpr ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · exact_mod_cast one_le_cardViolationDist_of_notMem hCc hX
  · have hmem : (chosenSet X).card ∈ Cc := hX
    simp [hmem]

/-- Closed-form Poisson–binomial probabilistic objective
$\tilde{f}_{\mathrm{card}}(p; C_c) = \sum_{t = 0}^{|V|} q_t(p) \min_{k \in C_c} |t - k|$. -/
noncomputable def cardProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (Cc : Finset ℕ) (hCc : Cc.Nonempty) (p : V → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (Fintype.card V + 1),
    ProbabilityTheory.poissonBinomialElemPoly t p *
      ((Cc.image (fun k ↦ Nat.dist t k)).min' (hCc.image _) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.cardProbObj`. -/
lemma cardProbObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (Cc : Finset ℕ) (hCc : Cc.Nonempty) (p : V → ℝ) :
    cardProbObj Cc hCc p =
      ∑ t ∈ Finset.range (Fintype.card V + 1),
        ProbabilityTheory.poissonBinomialElemPoly t p *
          ((Cc.image (fun k ↦ Nat.dist t k)).min' (hCc.image _) : ℝ) := rfl

private lemma min_dist_eq_zero_of_mem (Cc : Finset ℕ) (hCc : Cc.Nonempty) {t : ℕ} (ht : t ∈ Cc) :
    (Cc.image (fun k ↦ Nat.dist t k)).min' (hCc.image _) = 0 :=
  Nat.eq_zero_of_le_zero
    (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨t, ht, Nat.dist_self t⟩))

/-- Filtering `cardProbObj` to cardinalities `t ∉ Cc` leaves the sum unchanged because terms with
`t ∈ Cc` have zero distance to `Cc`. -/
lemma cardProbObj_eq_filter_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (Cc : Finset ℕ) (hCc : Cc.Nonempty) (p : V → ℝ) :
    cardProbObj Cc hCc p =
      ∑ t ∈ (Finset.range (Fintype.card V + 1)).filter (· ∉ Cc),
        ProbabilityTheory.poissonBinomialElemPoly t p *
          ((Cc.image (fun k ↦ Nat.dist t k)).min' (hCc.image _) : ℝ) := by
  rw [cardProbObj_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : t ∈ Cc
  · rw [ite_eq_right (fun h ↦ False.elim (h ht)), min_dist_eq_zero_of_mem Cc hCc ht,
      Nat.cast_zero, mul_zero]
  · rw [ite_eq_left ht]

/-- The Bernoulli expectation of `cardViolationDist` equals `cardProbObj`. -/
theorem cardProbObj_eq_bernoulliExp {V : Type*} [Fintype V] [DecidableEq V]
    (Cc : Finset ℕ) (hCc : Cc.Nonempty) (p : V → ℝ) :
    bernoulliExp (fun X ↦ (cardViolationDist Cc hCc X : ℝ)) p = cardProbObj Cc hCc p := by
  rw [bernoulliExp_def, cardProbObj_def]
  let e : (V → Bool) ≃ Finset V :=
    { toFun := chosenSet
      invFun := fun A v ↦ decide (v ∈ A)
      left_inv := fun X ↦ by ext v; by_cases hv : X v <;> simp [hv]
      right_inv := fun A ↦ by ext v; simp }
  have hsum_finset :
      ∑ X : V → Bool, bernoulliProb p X * (cardViolationDist Cc hCc X : ℝ) =
        ∑ A : Finset V, ((∏ v ∈ A, p v) * ∏ u ∈ Aᶜ, (1 - p u)) *
          ((Cc.image (fun k ↦ Nat.dist A.card k)).min' (hCc.image _) : ℝ) :=
    Fintype.sum_equiv e _ _ fun X ↦ by rw [bernoulliProb_def, cardViolationDist_def]; rfl
  have hpow (t : ℕ) : (Finset.univ : Finset V).powersetCard t =
      (Finset.univ : Finset (Finset V)).filter (fun A ↦ A.card = t) := by
    ext A; simp [Finset.mem_powersetCard]
  rw [hsum_finset]
  have hfib :
      ∑ A : Finset V, ((∏ v ∈ A, p v) * ∏ u ∈ Aᶜ, (1 - p u)) *
          ((Cc.image (fun k ↦ Nat.dist A.card k)).min' (hCc.image _) : ℝ) =
        ∑ t ∈ Finset.range (Fintype.card V + 1),
          ∑ A ∈ Finset.univ.powersetCard t, ((∏ v ∈ A, p v) * ∏ u ∈ Aᶜ, (1 - p u)) *
            ((Cc.image (fun k ↦ Nat.dist A.card k)).min' (hCc.image _) : ℝ) := by
    simp_rw [hpow]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le A.card_le_univ)) _).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ProbabilityTheory.poissonBinomialElemPoly_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]

/-- Discrete Fourier transform representation of the Poisson–binomial elementary symmetric
polynomial `poissonBinomialElemPoly t p` for `t ≤ n`. -/
theorem poissonBinomialElemPoly_dft {n t : ℕ} (ht : t ≤ n) (p : Fin n → ℝ) :
    (ProbabilityTheory.poissonBinomialElemPoly t p : ℂ) =
      (1 / ((n : ℂ) + 1)) *
        ∑ s ∈ Finset.range (n + 1),
          Complex.exp (-Complex.I * (2 * Real.pi / (n + 1)) * s * t) *
            ∏ j : Fin n,
              (1 - (p j : ℂ) +
                (p j : ℂ) * Complex.exp (Complex.I * (2 * Real.pi / (n + 1)) * s)) := by
  let ω : ℂ := 2 * Real.pi / (n + 1)
  change (ProbabilityTheory.poissonBinomialElemPoly t p : ℂ) =
    (1 / ((n : ℂ) + 1)) *
      ∑ s ∈ Finset.range (n + 1),
        Complex.exp (-Complex.I * ω * s * t) *
          ∏ j : Fin n, (1 - (p j : ℂ) + (p j : ℂ) * Complex.exp (Complex.I * ω * s))
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hω : ω * ((n : ℂ) + 1) = 2 * Real.pi := by dsimp [ω]; field_simp [hn1_ne]
  have hprod : ∀ s : ℕ,
      (∏ j : Fin n, (1 - (p j : ℂ) + (p j : ℂ) * Complex.exp (Complex.I * ω * s))) =
        ∑ A : Finset (Fin n),
          ((∏ j ∈ A, (p j : ℂ)) * ∏ j ∈ Aᶜ, (1 - (p j : ℂ))) *
            Complex.exp (Complex.I * ω * s * A.card) := by
    intro s
    have hadd :
        (∏ j : Fin n, (1 - (p j : ℂ) + (p j : ℂ) * Complex.exp (Complex.I * ω * s))) =
          ∏ j : Fin n, ((p j : ℂ) * Complex.exp (Complex.I * ω * s) + (1 - (p j : ℂ))) :=
      Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hadd, Fintype.prod_add]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.exp_nat_mul]
    have hexp :
        (A.card : ℂ) * (Complex.I * ω * (s : ℂ)) = Complex.I * ω * (s : ℂ) * (A.card : ℂ) := by
      ring
    rw [hexp]; ring
  simp_rw [hprod]
  conv_rhs => arg 2; arg 2; ext s; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ A : Finset (Fin n),
      (∑ s ∈ Finset.range (n + 1),
        Complex.exp (-Complex.I * ω * s * t) *
          (((∏ j ∈ A, (p j : ℂ)) * ∏ j ∈ Aᶜ, (1 - (p j : ℂ))) *
            Complex.exp (Complex.I * ω * s * A.card))) =
        ((∏ j ∈ A, (p j : ℂ)) * ∏ j ∈ Aᶜ, (1 - (p j : ℂ))) *
          (if A.card = t then (n : ℂ) + 1 else 0) := by
    intro A
    let z : ℂ := Complex.exp (Complex.I * ω * ((A.card : ℤ) - (t : ℤ)))
    have hrewrite :
        (∑ s ∈ Finset.range (n + 1),
          Complex.exp (-Complex.I * ω * s * t) *
            (((∏ j ∈ A, (p j : ℂ)) * ∏ j ∈ Aᶜ, (1 - (p j : ℂ))) *
              Complex.exp (Complex.I * ω * s * A.card))) =
          ((∏ j ∈ A, (p j : ℂ)) * ∏ j ∈ Aᶜ, (1 - (p j : ℂ))) *
            ∑ s ∈ Finset.range (n + 1), z ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hmul : Complex.exp (-Complex.I * ω * s * t) *
          Complex.exp (Complex.I * ω * s * A.card) = z ^ s := by
        rw [← Complex.exp_add, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [← hmul]; ring
    rw [hrewrite]
    congr 1
    by_cases hAt : A.card = t
    · have hz1 : z = 1 := by dsimp [z]; rw [hAt]; simp
      simp [hz1, hAt]
    · simp only [hAt, ↓reduceIte]
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hz_ne : z ≠ 1 := by
        intro hz1
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hz1
        have hmul_eq :
            (((A.card : ℤ) - (t : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
              ((m * ((n : ℤ) + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          calc (((A.card : ℤ) - (t : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
              = Complex.I * (ω * ((n : ℂ) + 1)) * ((A.card : ℤ) - (t : ℤ)) := by
                rw [hω]; push_cast; ring
            _ = (Complex.I * ω * ((A.card : ℤ) - (t : ℤ))) * ((n : ℂ) + 1) := by ring
            _ = ((m * ((n : ℤ) + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
                rw [hm]; push_cast; ring
        have hint : (A.card : ℤ) - (t : ℤ) = m * ((n : ℤ) + 1) := by
          exact_mod_cast mul_right_cancel₀ h2pi_ne hmul_eq
        have hA_le : A.card ≤ n := by simpa using A.card_le_univ
        have hdiff_ne : (A.card : ℤ) - (t : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hAt)
        have hm_ne : m ≠ 0 := by rintro rfl; simp only [zero_mul] at hint; exact hdiff_ne hint
        have habs_m : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
        have habs_prod : (n : ℤ) + 1 ≤ |m * ((n : ℤ) + 1)| := by
          rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (n : ℤ) + 1)]; nlinarith
        have habs_diff : |(A.card : ℤ) - (t : ℤ)| ≤ n := by rw [abs_le]; omega
        rw [← hint] at habs_prod
        omega
      have hz_pow : z ^ (n + 1) = 1 := by
        have hexp :
            ((n + 1 : ℕ) : ℂ) * (Complex.I * ω * ((A.card : ℤ) - (t : ℤ))) =
              (((A.card : ℤ) - (t : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          calc ((n + 1 : ℕ) : ℂ) * (Complex.I * ω * ((A.card : ℤ) - (t : ℤ)))
              = Complex.I * (ω * ((n : ℂ) + 1)) * ((A.card : ℤ) - (t : ℤ)) := by
                push_cast; ring
            _ = (((A.card : ℤ) - (t : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
                rw [hω]; push_cast; ring
        dsimp [z]
        rw [← Complex.exp_nat_mul, hexp]
        exact Complex.exp_int_mul_two_pi_mul_I ((A.card : ℤ) - (t : ℤ))
      have hgeom := geom_sum_mul z (n + 1)
      rw [hz_pow, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)
  rw [Finset.sum_congr rfl (fun A _ ↦ hterm A), Finset.mul_sum]
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard t =
      (Finset.univ : Finset (Finset (Fin n))).filter (fun A ↦ A.card = t) := by
    ext A; simp [Finset.mem_powersetCard]
  rw [ProbabilityTheory.poissonBinomialElemPoly_def]
  push_cast
  rw [hpow, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hAt : A.card = t
  · simp only [hAt, ↓reduceIte]; field_simp [hn1_ne]
  · simp [hAt]

/-- Real-part form of the discrete Fourier transform representation of `poissonBinomialElemPoly t p`
for `t ≤ n`. -/
theorem poissonBinomialElemPoly_dft_re {n t : ℕ} (ht : t ≤ n) (p : Fin n → ℝ) :
    ProbabilityTheory.poissonBinomialElemPoly t p =
      (1 / ((n : ℝ) + 1)) *
        ∑ s ∈ Finset.range (n + 1),
          (Complex.exp (-Complex.I * (2 * Real.pi / (n + 1)) * s * t) *
            ∏ j : Fin n,
              (1 - (p j : ℂ) +
                (p j : ℂ) * Complex.exp (Complex.I * (2 * Real.pi / (n + 1)) * s))).re := by
  have hdft := congrArg Complex.re (poissonBinomialElemPoly_dft ht p)
  rw [Complex.ofReal_re] at hdft
  have hcoe : (1 / ((n : ℂ) + 1)) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
  rwa [hcoe, Complex.re_ofReal_mul, Complex.re_sum] at hdft

/-- Base-case leave-one-out recurrence `q_0(p) = (1 - p_i) q'_0(p)` for the Poisson–binomial
elementary symmetric polynomial. -/
theorem poissonBinomialElemPoly_rec_zero {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (p : V → ℝ) :
    ProbabilityTheory.poissonBinomialElemPoly 0 p =
      (1 - p i) *
        ProbabilityTheory.poissonBinomialElemPoly 0 (fun k : {k : V // k ≠ i} ↦ p k) := by
  rw [ProbabilityTheory.poissonBinomialElemPoly_zero,
    ProbabilityTheory.poissonBinomialElemPoly_zero,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ 1 - p k) (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase i) (p := (· ≠ i))
    (fun _ ↦ by simp) (fun k ↦ 1 - p k)

/-- Inductive leave-one-out recurrence `q_{t+1}(p) = (1 - p_i) q'_{t+1}(p) + p_i q'_t(p)` for the
Poisson–binomial elementary symmetric polynomial. -/
theorem poissonBinomialElemPoly_rec_succ {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (t : ℕ) (p : V → ℝ) :
    ProbabilityTheory.poissonBinomialElemPoly (t + 1) p =
      (1 - p i) *
          ProbabilityTheory.poissonBinomialElemPoly (t + 1) (fun k : {k : V // k ≠ i} ↦ p k) +
        p i *
          ProbabilityTheory.poissonBinomialElemPoly t (fun k : {k : V // k ≠ i} ↦ p k) := by
  rw [ProbabilityTheory.poissonBinomialElemPoly_def (t + 1) p,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.powersetCard (t + 1)) (i ∈ ·),
    add_comm]
  congr 1
  · rw [ProbabilityTheory.poissonBinomialElemPoly_def (t + 1) (fun k : {k : V // k ≠ i} ↦ p k),
      Finset.mul_sum]
    let emb : {k : V // k ≠ i} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    refine Finset.sum_bij' (fun A _ ↦ A.subtype (· ≠ i)) (fun B _ ↦ B.map emb) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hsub : A.filter (· ≠ i) = A :=
        Finset.filter_true_of_mem fun (k : V) hk (hki : k = i) ↦ hA.2 (hki ▸ hk)
      rw [Finset.card_subtype, hsub, hA.1]
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨by rw [Finset.card_map, hB.2], by simp [emb]⟩
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
      ext k
      simp only [Finset.mem_map, Finset.mem_subtype, emb, Function.Embedding.coeFn_mk,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨fun hki ↦ hA.2 (hki ▸ hk), hk⟩⟩
    · intro B _
      ext ⟨k, hk⟩
      simp [emb, hk]
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
      have hsub : A.filter (· ≠ i) = A :=
        Finset.filter_true_of_mem fun (k : V) hk (hki : k = i) ↦ hA.2 (hki ▸ hk)
      have hprodA : ∏ k ∈ A, p k = ∏ k ∈ A.subtype (· ≠ i), p k.1 := by
        rw [Finset.prod_subtype_eq_prod_filter]
        exact Finset.prod_congr hsub.symm fun _ _ ↦ rfl
      have hprodAc :
          ∏ k ∈ Aᶜ, (1 - p k) = (1 - p i) * ∏ k ∈ (A.subtype (· ≠ i))ᶜ, (1 - p k.1) := by
        rw [← Finset.mul_prod_erase Aᶜ (fun k ↦ 1 - p k) (Finset.mem_compl.mpr hA.2)]
        congr 1
        refine Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_erase, Finset.mem_compl] at hk
          simp [hk.2]
        · exact fun _ _ _ _ h ↦ congrArg Subtype.val h
        · intro ⟨k, hki⟩ hk
          have hk_not : k ∉ A :=
            fun hkA ↦ (Finset.mem_compl.mp hk) (Finset.mem_subtype.mpr hkA)
          exact ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_compl.mpr hk_not⟩, rfl⟩
        · exact fun _ _ ↦ rfl
      rw [hprodA, hprodAc]; ring
  · exact ProbabilityTheory.sum_filter_mem_poissonBinomialElemPoly i (Nat.succ_pos t) p

/-- Leave-one-out Poisson–binomial polynomial formula when `p i ≠ 1`:
$q'_t = (1 - p_i)^{-1} \sum_{s = 0}^t q_s (p_i / (p_i - 1))^{t - s}$. -/
theorem poissonBinomialElemPoly_leaveOneOut_eq_of_ne_one
    {V : Type*} [Fintype V] [DecidableEq V] (i : V) (t : ℕ)
    {p : V → ℝ} (hpi : p i ≠ 1) :
    ProbabilityTheory.poissonBinomialElemPoly t (fun k : {k : V // k ≠ i} ↦ p k) =
      (1 - p i)⁻¹ *
        ∑ s ∈ Finset.range (t + 1),
          ProbabilityTheory.poissonBinomialElemPoly s p * (p i / (p i - 1)) ^ (t - s) := by
  have h1pi : 1 - p i ≠ 0 := sub_ne_zero.mpr hpi.symm
  induction t with
  | zero =>
    rw [Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one,
      poissonBinomialElemPoly_rec_zero i p, inv_mul_cancel_left₀ h1pi]
  | succ t ih =>
    have hrec := poissonBinomialElemPoly_rec_succ i t p
    have hstep :
        ProbabilityTheory.poissonBinomialElemPoly (t + 1) (fun k : {k : V // k ≠ i} ↦ p k) =
          (1 - p i)⁻¹ * (ProbabilityTheory.poissonBinomialElemPoly (t + 1) p -
            p i * ProbabilityTheory.poissonBinomialElemPoly t (fun k : {k : V // k ≠ i} ↦ p k)) :=
      (eq_inv_mul_iff_mul_eq₀ h1pi).mpr (by linarith)
    rw [hstep, ih]
    congr 1
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    rw [Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hratio : -(p i * (1 - p i)⁻¹) = p i / (p i - 1) := by
      field_simp [h1pi, sub_ne_zero.mpr hpi]; ring
    rw [(by omega : t + 1 - s = (t - s) + 1), pow_succ]
    calc
      -(p i * ((1 - p i)⁻¹ *
          (ProbabilityTheory.poissonBinomialElemPoly s p * (p i / (p i - 1)) ^ (t - s))))
        = ProbabilityTheory.poissonBinomialElemPoly s p *
            ((p i / (p i - 1)) ^ (t - s) * (-(p i * (1 - p i)⁻¹))) := by ring
      _ = ProbabilityTheory.poissonBinomialElemPoly s p *
            ((p i / (p i - 1)) ^ (t - s) * (p i / (p i - 1))) := by rw [hratio]

private lemma poissonBinomialElemPoly_leaveOneOut_eq_of_ne_zero_aux
    {V : Type*} [Fintype V] [DecidableEq V] (i : V)
    {p : V → ℝ} (hpi : p i ≠ 0) :
    ∀ d : ℕ, d ≤ Fintype.card V →
      ProbabilityTheory.poissonBinomialElemPoly (Fintype.card V - d)
          (fun k : {k : V // k ≠ i} ↦ p k) =
        (p i)⁻¹ *
          ∑ s ∈ Finset.range d,
            ProbabilityTheory.poissonBinomialElemPoly (Fintype.card V - d + s + 1) p *
              ((p i - 1) / p i) ^ s := by
  intro d
  induction d with
  | zero =>
    intro _
    have hcard : Fintype.card {k : V // k ≠ i} < Fintype.card V - 0 := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
      simp only [Fintype.card_subtype_compl, Fintype.card_unique, Nat.sub_zero]; omega
    rw [ProbabilityTheory.poissonBinomialElemPoly_eq_zero_of_card_lt hcard,
      Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ d ih =>
    intro hd
    have ihd := ih (by omega)
    let t := Fintype.card V - (d + 1)
    have ht_succ : t + 1 = Fintype.card V - d := by omega
    rw [← ht_succ] at ihd
    have hrec := poissonBinomialElemPoly_rec_succ i t p
    have hstep :
        ProbabilityTheory.poissonBinomialElemPoly t (fun k : {k : V // k ≠ i} ↦ p k) =
          (p i)⁻¹ * (ProbabilityTheory.poissonBinomialElemPoly (t + 1) p -
            (1 - p i) *
              ProbabilityTheory.poissonBinomialElemPoly (t + 1) (fun k : {k : V // k ≠ i} ↦ p k)) :=
      (eq_inv_mul_iff_mul_eq₀ hpi).mpr (by linarith)
    change ProbabilityTheory.poissonBinomialElemPoly t (fun k : {k : V // k ≠ i} ↦ p k) =
      (p i)⁻¹ * ∑ s ∈ Finset.range (d + 1),
        ProbabilityTheory.poissonBinomialElemPoly (t + s + 1) p * ((p i - 1) / p i) ^ s
    rw [hstep, ihd, Finset.sum_range_succ', Nat.add_zero, pow_zero, mul_one]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hratio : -((1 - p i) * (p i)⁻¹) = (p i - 1) / p i := by field_simp [hpi]; ring
    rw [(by omega : t + 1 + s + 1 = t + (s + 1) + 1), pow_succ]
    calc
      -((1 - p i) * ((p i)⁻¹ *
          (ProbabilityTheory.poissonBinomialElemPoly (t + (s + 1) + 1) p *
            ((p i - 1) / p i) ^ s)))
        = ProbabilityTheory.poissonBinomialElemPoly (t + (s + 1) + 1) p *
            (((p i - 1) / p i) ^ s * (-((1 - p i) * (p i)⁻¹))) := by ring
      _ = ProbabilityTheory.poissonBinomialElemPoly (t + (s + 1) + 1) p *
            (((p i - 1) / p i) ^ s * ((p i - 1) / p i)) := by rw [hratio]

/-- Leave-one-out Poisson–binomial polynomial formula when `p i ≠ 0` and `t ≤ Fintype.card V`:
$q'_t = p_i^{-1} \sum_{s = 0}^{|V| - t - 1} q_{t + s + 1} ((p_i - 1) / p_i)^s$. -/
theorem poissonBinomialElemPoly_leaveOneOut_eq_of_ne_zero
    {V : Type*} [Fintype V] [DecidableEq V] (i : V) {t : ℕ} (ht : t ≤ Fintype.card V)
    {p : V → ℝ} (hpi : p i ≠ 0) :
    ProbabilityTheory.poissonBinomialElemPoly t (fun k : {k : V // k ≠ i} ↦ p k) =
      (p i)⁻¹ *
        ∑ s ∈ Finset.range (Fintype.card V - t),
          ProbabilityTheory.poissonBinomialElemPoly (t + s + 1) p * ((p i - 1) / p i) ^ s := by
  have hmain := poissonBinomialElemPoly_leaveOneOut_eq_of_ne_zero_aux i hpi
    (Fintype.card V - t) (Nat.sub_le _ _)
  rwa [Nat.sub_sub_self ht] at hmain

@[simp]
private lemma poissonBinomialElemPoly_localDer_false {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (t : ℕ) (p : V → ℝ) :
    ProbabilityTheory.poissonBinomialElemPoly t (localDer i false p) =
      ProbabilityTheory.poissonBinomialElemPoly t (fun k : {k : V // k ≠ i} ↦ p k) := by
  have hsub : (fun k : {k : V // k ≠ i} ↦ localDer i false p k.1) =
      fun k : {k : V // k ≠ i} ↦ p k.1 :=
    funext fun k ↦ localDer_ne i false p k.2
  cases t with
  | zero =>
    rw [poissonBinomialElemPoly_rec_zero i (localDer i false p), localDer_self,
      ite_eq_right (by decide), sub_zero, one_mul, hsub]
  | succ t =>
    rw [poissonBinomialElemPoly_rec_succ i t (localDer i false p), localDer_self,
      ite_eq_right (by decide), sub_zero, one_mul, zero_mul, add_zero, hsub]

@[simp]
private lemma poissonBinomialElemPoly_localDer_true {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (t : ℕ) (p : V → ℝ) :
    ProbabilityTheory.poissonBinomialElemPoly t (localDer i true p) =
      if 1 ≤ t then
        ProbabilityTheory.poissonBinomialElemPoly (t - 1) (fun k : {k : V // k ≠ i} ↦ p k)
      else 0 := by
  have hsub : (fun k : {k : V // k ≠ i} ↦ localDer i true p k.1) =
      fun k : {k : V // k ≠ i} ↦ p k.1 :=
    funext fun k ↦ localDer_ne i true p k.2
  cases t with
  | zero =>
    rw [poissonBinomialElemPoly_rec_zero i (localDer i true p), localDer_self, ite_eq_left rfl,
      sub_self, zero_mul]
    simp
  | succ t =>
    rw [poissonBinomialElemPoly_rec_succ i t (localDer i true p), localDer_self, ite_eq_left rfl,
      sub_self, zero_mul, zero_add, one_mul, hsub]
    simp

/-- Exact incremental difference for setting entry `i` of `p` to `0` (`false`) in `cardProbObj`. -/
theorem cardIncreZero_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Cc : Finset ℕ) (hCc : Cc.Nonempty) (i : V) (p : V → ℝ) :
    cardProbObj Cc hCc (localDer i false p) - cardProbObj Cc hCc p =
      ∑ t ∈ (Finset.range (Fintype.card V + 1)).filter (· ∉ Cc),
        (ProbabilityTheory.poissonBinomialElemPoly t (fun k : {k : V // k ≠ i} ↦ p k) -
          ProbabilityTheory.poissonBinomialElemPoly t p) *
          ((Cc.image (fun k ↦ Nat.dist t k)).min' (hCc.image _) : ℝ) := by
  rw [cardProbObj_eq_filter_notMem Cc hCc (localDer i false p),
    cardProbObj_eq_filter_notMem Cc hCc p, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [poissonBinomialElemPoly_localDer_false, sub_mul]

/-- Exact incremental difference for setting entry `i` of `p` to `1` (`true`) in `cardProbObj`,
using `0` at `t = 0` for the out-of-range leave-one-out index `t - 1`. -/
theorem cardIncreOne_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Cc : Finset ℕ) (hCc : Cc.Nonempty) (i : V) (p : V → ℝ) :
    cardProbObj Cc hCc (localDer i true p) - cardProbObj Cc hCc p =
      ∑ t ∈ (Finset.range (Fintype.card V + 1)).filter (· ∉ Cc),
        ((if 1 ≤ t then
            ProbabilityTheory.poissonBinomialElemPoly (t - 1) (fun k : {k : V // k ≠ i} ↦ p k)
          else 0) -
          ProbabilityTheory.poissonBinomialElemPoly t p) *
          ((Cc.image (fun k ↦ Nat.dist t k)).min' (hCc.image _) : ℝ) := by
  rw [cardProbObj_eq_filter_notMem Cc hCc (localDer i true p),
    cardProbObj_eq_filter_notMem Cc hCc p, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [poissonBinomialElemPoly_localDer_true, sub_mul]

end Cardinality

/-! ### Section 4.2: Minimum with Respect to a Subset -/

section MinWrtSubset

/-- Minimum pairwise score $\min_{v_X \in V_X} h(i, v_X)$ over the chosen subset `chosenSet X`
(taking the value `0` when `chosenSet X = ∅`). -/
noncomputable def minWrtSubsetObj {V : Type*} [Fintype V]
    (h : V → V → ℝ) (i : V) (X : V → Bool) : ℝ :=
  if hne : (chosenSet X).Nonempty then ((chosenSet X).image (h i)).min' (hne.image _) else 0

/-- Definitional unfolding of `Papers.arxiv_2405_08424.minWrtSubsetObj`. -/
lemma minWrtSubsetObj_def {V : Type*} [Fintype V] (h : V → V → ℝ) (i : V) (X : V → Bool) :
    minWrtSubsetObj h i X =
      if hne : (chosenSet X).Nonempty then ((chosenSet X).image (h i)).min' (hne.image _)
      else 0 := rfl

/-- `minWrtSubsetObj` is a tight upper bound of itself. -/
theorem minWrtSubset_tightUB {V : Type*} [Fintype V] [DecidableEq V] (h : V → V → ℝ) (i : V) :
    IsTightUB (minWrtSubsetObj h i) (minWrtSubsetObj h i) :=
  isTightUB_self (minWrtSubsetObj h i)

/-- Ordered probabilistic objective
$\tilde{f}_{\mathrm{ms}}(p; i, h) = \sum_{j = 0}^{n - 1}
\left(\prod_{k < j} (1 - p_{v_k})\right) p_{v_j} h(i, v_j)$
with respect to an ordering `v : Fin n ≃ V`. -/
noncomputable def minWrtSubsetProbObj {V : Type*} {n : ℕ} (v : Fin n ≃ V) (h : V → V → ℝ) (i : V)
    (p : V → ℝ) : ℝ :=
  ∑ j : Fin n, (∏ k ∈ Finset.univ.filter (· < j), (1 - p (v k))) * p (v j) * h i (v j)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.minWrtSubsetProbObj`. -/
lemma minWrtSubsetProbObj_def {V : Type*} {n : ℕ} (v : Fin n ≃ V) (h : V → V → ℝ) (i : V)
    (p : V → ℝ) :
    minWrtSubsetProbObj v h i p =
      ∑ j : Fin n,
        (∏ k ∈ Finset.univ.filter (· < j), (1 - p (v k))) * p (v j) * h i (v j) := rfl

private lemma fin_univ_split_at {n : ℕ} (j : Fin n) :
    (Finset.univ : Finset (Fin n)) =
      insert j (Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·)) := by
  ext m
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and,
    true_iff]
  rcases lt_trichotomy m j with hlt | rfl | hgt
  · exact Or.inr (Or.inl hlt)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hgt)

private lemma disjoint_filter_lt_gt {n : ℕ} (j : Fin n) :
    Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
  exact lt_asymm hm1 hm2

private lemma prod_fin_split_at {M : Type*} [CommMonoid M] {n : ℕ} (j : Fin n) (f : Fin n → M) :
    (∏ m : Fin n, f m) =
      f j * ((∏ m ∈ Finset.univ.filter (· < j), f m) *
        ∏ m ∈ Finset.univ.filter (j < ·), f m) := by
  have hnot : j ∉ Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) := by simp
  nth_rw 1 [fin_univ_split_at j]
  rw [Finset.prod_insert hnot, Finset.prod_union (disjoint_filter_lt_gt j)]

private lemma sum_fin_split_at {M : Type*} [AddCommMonoid M] {n : ℕ} (j : Fin n) (f : Fin n → M) :
    (∑ m : Fin n, f m) =
      f j + ((∑ m ∈ Finset.univ.filter (· < j), f m) +
        ∑ m ∈ Finset.univ.filter (j < ·), f m) := by
  have hnot : j ∉ Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) := by simp
  nth_rw 1 [fin_univ_split_at j]
  rw [Finset.sum_insert hnot, Finset.sum_union (disjoint_filter_lt_gt j)]

private lemma prod_lt_mul_eq_sum_bernoulliProb {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (v : Fin n ≃ V) (p : V → ℝ) (j : Fin n) :
    (∏ k ∈ Finset.univ.filter (· < j), (1 - p (v k))) * p (v j) =
      ∑ X : V → Bool,
        if (∀ k : Fin n, k < j → X (v k) = false) ∧ X (v j) = true then
          bernoulliProb p X
        else 0 := by
  have hterm : ∀ X : V → Bool,
      (if (∀ k : Fin n, k < j → X (v k) = false) ∧ X (v j) = true then
        bernoulliProb p X
      else 0) =
        ∏ m : Fin n,
          if X (v m) then (if m < j then 0 else p (v m))
          else (if m = j then 0 else 1 - p (v m)) := by
    intro X
    rw [bernoulliProb_eq_prod, ← Fintype.prod_equiv v
      (fun m ↦ if X (v m) then p (v m) else 1 - p (v m))
      (fun u ↦ if X u then p u else 1 - p u) (fun _ ↦ rfl)]
    by_cases hcond : (∀ k : Fin n, k < j → X (v k) = false) ∧ X (v j) = true
    · rw [ite_eq_left hcond]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rcases lt_trichotomy m j with hlt | rfl | hgt
      · simp [ne_of_lt hlt, hcond.1 m hlt]
      · simp [hcond.2]
      · simp [ne_of_gt hgt, not_lt_of_gt hgt]
    · rw [ite_eq_right hcond]
      symm
      by_cases hXj : X (v j) = true
      · have hex : ∃ k : Fin n, k < j ∧ X (v k) ≠ false := by
          by_contra! hall; exact hcond ⟨hall, hXj⟩
        obtain ⟨k, hkj, hXk⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ k)
          (by simp [Bool.eq_true_of_not_eq_false hXk, hkj])
      · exact Finset.prod_eq_zero (Finset.mem_univ j)
          (by simp [Bool.eq_false_of_not_eq_true hXj])
  simp_rw [hterm]
  let eBool : (Fin n → Bool) ≃ (V → Bool) :=
    { toFun := fun Y u ↦ Y (v.symm u)
      invFun := fun X m ↦ X (v m)
      left_inv := fun Y ↦ by ext m; simp
      right_inv := fun X ↦ by ext u; simp }
  have hsum_eq :
      (∑ X : V → Bool, ∏ m : Fin n,
        if X (v m) then (if m < j then (0 : ℝ) else p (v m))
        else (if m = j then 0 else 1 - p (v m))) =
      ∑ Y : Fin n → Bool, ∏ m : Fin n,
        if Y m then (if m < j then (0 : ℝ) else p (v m))
        else (if m = j then 0 else 1 - p (v m)) :=
    Fintype.sum_equiv eBool.symm _ _ fun X ↦ by simp [eBool]
  rw [hsum_eq, ← Fintype.prod_sum (fun m (b : Bool) ↦
    if b then (if m < j then (0 : ℝ) else p (v m)) else (if m = j then 0 else 1 - p (v m)))]
  simp only [Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true]
  rw [prod_fin_split_at j]
  have hj_val : ((if j < j then (0 : ℝ) else p (v j)) +
      (if j = j then 0 else 1 - p (v j))) = p (v j) := by simp
  have hlt_val :
      (∏ m ∈ Finset.univ.filter (· < j),
        ((if m < j then (0 : ℝ) else p (v m)) + (if m = j then 0 else 1 - p (v m)))) =
        ∏ k ∈ Finset.univ.filter (· < j), (1 - p (v k)) :=
    Finset.prod_congr rfl fun m hm ↦ by
      have hmj := (Finset.mem_filter.mp hm).2; simp [hmj, ne_of_lt hmj]
  have hgt_val :
      (∏ m ∈ Finset.univ.filter (j < ·),
        ((if m < j then (0 : ℝ) else p (v m)) + (if m = j then 0 else 1 - p (v m)))) = 1 :=
    Finset.prod_eq_one fun m hm ↦ by
      have hjm := (Finset.mem_filter.mp hm).2; simp [not_lt_of_gt hjm, ne_of_gt hjm]
  rw [hj_val, hlt_val, hgt_val, mul_one, mul_comm]

/-- When `j ↦ h i (v j)` is monotone, the Bernoulli expectation of `minWrtSubsetObj h i` equals
`minWrtSubsetProbObj v h i p`. -/
theorem minWrtSubsetProbObj_eq_bernoulliExp {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (v : Fin n ≃ V) (h : V → V → ℝ) (i : V)
    (hmono : Monotone (fun j : Fin n ↦ h i (v j))) (p : V → ℝ) :
    bernoulliExp (minWrtSubsetObj h i) p = minWrtSubsetProbObj v h i p := by
  rw [minWrtSubsetProbObj_def, bernoulliExp_def]
  simp_rw [prod_lt_mul_eq_sum_bernoulliProb v p, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  symm
  by_cases hne : (chosenSet X).Nonempty
  · let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ X (v j) = true)
    have hS : S.Nonempty := by
      obtain ⟨u, hu⟩ := hne
      exact ⟨v.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩⟩
    let j₀ := S.min' hS
    have hj₀_true : X (v j₀) = true := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hj₀_lt : ∀ k : Fin n, k < j₀ → X (v k) = false := by
      intro k hkj₀
      have hk_not : k ∉ S := fun hkS ↦ absurd (Finset.min'_le S k hkS) (not_le_of_gt hkj₀)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk_not
      exact Bool.eq_false_of_not_eq_true hk_not
    have hsum_single :
        (∑ j : Fin n,
          (if (∀ k : Fin n, k < j → X (v k) = false) ∧ X (v j) = true then
            bernoulliProb p X
          else 0) * h i (v j)) = bernoulliProb p X * h i (v j₀) := by
      rw [Finset.sum_eq_single j₀]
      · rw [ite_eq_left ⟨hj₀_lt, hj₀_true⟩]
      · intro j _ hjj₀
        have hnot : ¬ ((∀ k : Fin n, k < j → X (v k) = false) ∧ X (v j) = true) := by
          rintro ⟨hlt, hXj⟩
          rcases lt_trichotomy j j₀ with hlt₀ | rfl | hgt₀
          · exact Bool.false_ne_true (hXj ▸ hj₀_lt j hlt₀).symm
          · exact hjj₀ rfl
          · exact Bool.false_ne_true (hj₀_true ▸ hlt j₀ hgt₀).symm
        simp [hnot]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j₀))
    have hmin_eq : minWrtSubsetObj h i X = h i (v j₀) := by
      rw [minWrtSubsetObj_def, dite_eq_left hne]
      refine le_antisymm
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v j₀, mem_chosenSet_iff.mpr hj₀_true, rfl⟩))
        ((Finset.le_min'_iff _ _).mpr fun y hy ↦ ?_)
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      have huS : v.symm u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩
      simpa using hmono (Finset.min'_le S (v.symm u) huS)
    rw [hsum_single, hmin_eq]
  · have hzero_sum :
        (∑ j : Fin n,
          (if (∀ k : Fin n, k < j → X (v k) = false) ∧ X (v j) = true then
            bernoulliProb p X
          else 0) * h i (v j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hXj : X (v j) = false := by
        by_contra htrue
        exact hne ⟨v j, mem_chosenSet_iff.mpr (Bool.eq_true_of_not_eq_false htrue)⟩
      simp [hXj]
    rw [hzero_sum, minWrtSubsetObj_def, dite_eq_right hne, mul_zero]

private lemma prod_filter_lt_localDer {V : Type*} [DecidableEq V]
    {n : ℕ} (v : Fin n ≃ V) (j : Fin n) (b : Bool) (p : V → ℝ) (m : Fin n) :
    (∏ k ∈ Finset.univ.filter (· < m), (1 - localDer (v j) b p (v k))) =
      if m ≤ j then
        ∏ k ∈ Finset.univ.filter (· < m), (1 - p (v k))
      else if b then 0 else
        ∏ k ∈ (Finset.univ.filter (· < m)).erase j, (1 - p (v k)) := by
  by_cases hmj : m ≤ j
  · rw [ite_eq_left hmj]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkm : k < m := (Finset.mem_filter.mp hk).2
    rw [localDer_ne (v j) b p (v.injective.ne (ne_of_lt (lt_of_lt_of_le hkm hmj)))]
  · rw [ite_eq_right hmj]
    have hjmem : j ∈ Finset.univ.filter (· < m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hmj⟩
    rw [← Finset.mul_prod_erase (Finset.univ.filter (· < m))
      (fun k ↦ 1 - localDer (v j) b p (v k)) hjmem, localDer_self]
    have hrest :
        (∏ k ∈ (Finset.univ.filter (· < m)).erase j, (1 - localDer (v j) b p (v k))) =
          ∏ k ∈ (Finset.univ.filter (· < m)).erase j, (1 - p (v k)) :=
      Finset.prod_congr rfl fun k hk ↦
        by rw [localDer_ne (v j) b p (v.injective.ne (Finset.ne_of_mem_erase hk))]
    rw [hrest]
    cases b <;> simp

private lemma minWrtSubset_lt_sum_zero {V : Type*} [DecidableEq V]
    {n : ℕ} (v : Fin n ≃ V) (h : V → V → ℝ) (i : V) (j : Fin n) (b : Bool) (p : V → ℝ) :
    (∑ m ∈ Finset.univ.filter (· < j),
      ((∏ k ∈ Finset.univ.filter (· < m), (1 - localDer (v j) b p (v k))) *
          localDer (v j) b p (v m) * h i (v m) -
        (∏ k ∈ Finset.univ.filter (· < m), (1 - p (v k))) * p (v m) * h i (v m))) = 0 := by
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmj : m < j := (Finset.mem_filter.mp hm).2
  rw [prod_filter_lt_localDer v j b p m, ite_eq_left (le_of_lt hmj),
    localDer_ne (v j) b p (v.injective.ne (ne_of_lt hmj)), sub_self]

/-- Denominator-free incremental difference for setting `p (v j)` to `0` (`false`) in
`minWrtSubsetProbObj`, valid for all `p : V → ℝ`. -/
theorem minWrtSubsetIncreZero_eq_noDiv {V : Type*} [DecidableEq V]
    {n : ℕ} (v : Fin n ≃ V) (h : V → V → ℝ) (i : V) (j : Fin n) (p : V → ℝ) :
    minWrtSubsetProbObj v h i (localDer (v j) false p) - minWrtSubsetProbObj v h i p =
      - ((∏ k ∈ Finset.univ.filter (· < j), (1 - p (v k))) * p (v j) * h i (v j)) +
        p (v j) * ∑ j' ∈ Finset.univ.filter (j < ·),
          (∏ k ∈ (Finset.univ.filter (· < j')).erase j, (1 - p (v k))) * p (v j') * h i (v j') := by
  rw [minWrtSubsetProbObj_def, minWrtSubsetProbObj_def, ← Finset.sum_sub_distrib,
    sum_fin_split_at j, minWrtSubset_lt_sum_zero]
  have hj_term :
      (∏ k ∈ Finset.univ.filter (· < j), (1 - localDer (v j) false p (v k))) *
          localDer (v j) false p (v j) * h i (v j) -
        (∏ k ∈ Finset.univ.filter (· < j), (1 - p (v k))) * p (v j) * h i (v j) =
        - ((∏ k ∈ Finset.univ.filter (· < j), (1 - p (v k))) * p (v j) * h i (v j)) := by
    rw [localDer_self, ite_eq_right (by decide)]; ring
  have hgt_sum :
      (∑ j' ∈ Finset.univ.filter (j < ·),
        ((∏ k ∈ Finset.univ.filter (· < j'), (1 - localDer (v j) false p (v k))) *
            localDer (v j) false p (v j') * h i (v j') -
          (∏ k ∈ Finset.univ.filter (· < j'), (1 - p (v k))) * p (v j') * h i (v j'))) =
        p (v j) * ∑ j' ∈ Finset.univ.filter (j < ·),
          (∏ k ∈ (Finset.univ.filter (· < j')).erase j, (1 - p (v k))) *
            p (v j') * h i (v j') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hjj' : j < j' := (Finset.mem_filter.mp hj').2
    have hjmem : j ∈ Finset.univ.filter (· < j') := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjj'⟩
    rw [prod_filter_lt_localDer v j false p j', ite_eq_right (not_le_of_gt hjj'),
      localDer_ne (v j) false p (v.injective.ne (ne_of_gt hjj'))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.mul_prod_erase (Finset.univ.filter (· < j')) (fun k ↦ 1 - p (v k)) hjmem]
    ring
  rw [hj_term, hgt_sum, zero_add]

/-- Incremental difference for setting `p (v j)` to `0` (`false`) in `minWrtSubsetProbObj` when
`p (v j) ≠ 1`. -/
theorem minWrtSubsetIncreZero_eq {V : Type*} [DecidableEq V]
    {n : ℕ} (v : Fin n ≃ V) (h : V → V → ℝ) (i : V) (j : Fin n)
    {p : V → ℝ} (hpj : p (v j) ≠ 1) :
    minWrtSubsetProbObj v h i (localDer (v j) false p) - minWrtSubsetProbObj v h i p =
      - ((∏ k ∈ Finset.univ.filter (· < j), (1 - p (v k))) * p (v j) * h i (v j)) +
        (p (v j) / (1 - p (v j))) * ∑ j' ∈ Finset.univ.filter (j < ·),
          (∏ k ∈ Finset.univ.filter (· < j'), (1 - p (v k))) * p (v j') * h i (v j') := by
  rw [minWrtSubsetIncreZero_eq_noDiv]
  congr 1
  have h1pj : 1 - p (v j) ≠ 0 := sub_ne_zero.mpr hpj.symm
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' hj' ↦ ?_
  have hjmem : j ∈ Finset.univ.filter (· < j') :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj').2⟩
  rw [← Finset.mul_prod_erase (Finset.univ.filter (· < j')) (fun k ↦ 1 - p (v k)) hjmem]
  field_simp [h1pj]

private def natPrefProd {n : ℕ} (f : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∏ k : Fin n, if (k : ℕ) < m then 1 - f k else 1

private lemma prod_filter_lt_eq_natPrefProd {n : ℕ} (f : Fin n → ℝ) (j : Fin n) :
    (∏ k ∈ Finset.univ.filter (· < j), (1 - f k)) = natPrefProd f j := by
  dsimp [natPrefProd]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· < j)]
  have h1 : (∏ k ∈ Finset.univ.filter (· < j), if (k : ℕ) < j then 1 - f k else 1) =
      ∏ k ∈ Finset.univ.filter (· < j), (1 - f k) :=
    Finset.prod_congr rfl fun k hk ↦ by
      have hkj : (k : ℕ) < j := (Finset.mem_filter.mp hk).2; simp [hkj]
  have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ k < j),
      if (k : ℕ) < j then 1 - f k else 1) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      have hkj : ¬ (k : ℕ) < j := (Finset.mem_filter.mp hk).2; simp [hkj]
  rw [h1, h2, mul_one]

private lemma natPrefProd_succ {n : ℕ} (f : Fin n → ℝ) (k : Fin n) :
    natPrefProd f (k + 1) = (1 - f k) * natPrefProd f k := by
  dsimp [natPrefProd]
  rw [← Finset.mul_prod_erase Finset.univ (fun m : Fin n ↦ if (m : ℕ) < k + 1 then 1 - f m else 1)
    (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun m : Fin n ↦ if (m : ℕ) < k then 1 - f m else 1)
      (Finset.mem_univ k)]
  simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hmk : (m : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hm)
  have hiff : (m : ℕ) < (k : ℕ) + 1 ↔ (m : ℕ) < (k : ℕ) := by omega
  simp [hiff]

private lemma sum_gt_natPrefProd_mul {n : ℕ} (f : Fin n → ℝ) (j : Fin n) :
    (∑ j' ∈ Finset.univ.filter (j < ·),
      (∏ k ∈ Finset.univ.filter (· < j'), (1 - f k)) * f j') =
      natPrefProd f (j + 1) - natPrefProd f n := by
  have hsub : ∀ j' : Fin n,
      (∏ k ∈ Finset.univ.filter (· < j'), (1 - f k)) * f j' =
        natPrefProd f j' - natPrefProd f (j' + 1) := fun j' ↦ by
    rw [natPrefProd_succ f j', prod_filter_lt_eq_natPrefProd f j']; ring
  simp_rw [hsub]
  have hico :
      (∑ j' ∈ Finset.univ.filter (j < ·), (natPrefProd f j' - natPrefProd f (j' + 1))) =
        ∑ m ∈ Finset.Ico ((j : ℕ) + 1) n, (natPrefProd f m - natPrefProd f (m + 1)) := by
    refine Finset.sum_bij (fun j' _ ↦ (j' : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
    · intro j' hj'
      have hjj' := (Finset.mem_filter.mp hj').2
      rw [Fin.lt_def] at hjj'
      exact Finset.mem_Ico.mpr ⟨by omega, j'.isLt⟩
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.lt_def]; exact hm.1⟩, rfl⟩
  rw [hico]
  have htele : ∀ b : ℕ, (j : ℕ) + 1 ≤ b →
      (∑ m ∈ Finset.Ico ((j : ℕ) + 1) b, (natPrefProd f m - natPrefProd f (m + 1))) =
        natPrefProd f ((j : ℕ) + 1) - natPrefProd f b := by
    intro b hb
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hjb : (j : ℕ) + 1 ≤ b
      · rw [Finset.sum_Ico_succ_top hjb, ih hjb]; ring
      · have heq : (j : ℕ) + 1 = b + 1 := by omega
        rw [heq]; simp
  exact htele n j.isLt

/-- Repaired incremental difference for setting `p (v j)` to `1` (`true`) in
`minWrtSubsetProbObj`, including the all-unselected boundary term
`+ (∏ k : Fin n, (1 - p (v k))) * h i (v j)`. -/
theorem minWrtSubsetIncreOne_eq {V : Type*} [DecidableEq V]
    {n : ℕ} (v : Fin n ≃ V) (h : V → V → ℝ) (i : V) (j : Fin n) (p : V → ℝ) :
    minWrtSubsetProbObj v h i (localDer (v j) true p) - minWrtSubsetProbObj v h i p =
      (∑ j' ∈ Finset.univ.filter (j < ·),
        ((∏ k ∈ Finset.univ.filter (· < j'), (1 - p (v k))) * p (v j')) *
          (h i (v j) - h i (v j'))) +
        (∏ k : Fin n, (1 - p (v k))) * h i (v j) := by
  rw [minWrtSubsetProbObj_def, minWrtSubsetProbObj_def, ← Finset.sum_sub_distrib,
    sum_fin_split_at j, minWrtSubset_lt_sum_zero]
  have hj_term :
      (∏ k ∈ Finset.univ.filter (· < j), (1 - localDer (v j) true p (v k))) *
          localDer (v j) true p (v j) * h i (v j) -
        (∏ k ∈ Finset.univ.filter (· < j), (1 - p (v k))) * p (v j) * h i (v j) =
        natPrefProd (fun k ↦ p (v k)) (j + 1) * h i (v j) := by
    rw [prod_filter_lt_localDer v j true p j, ite_eq_left le_rfl, localDer_self,
      ite_eq_left rfl, mul_one, natPrefProd_succ (fun k ↦ p (v k)) j,
      prod_filter_lt_eq_natPrefProd (fun k ↦ p (v k)) j]
    ring
  have hgt_sum :
      (∑ j' ∈ Finset.univ.filter (j < ·),
        ((∏ k ∈ Finset.univ.filter (· < j'), (1 - localDer (v j) true p (v k))) *
            localDer (v j) true p (v j') * h i (v j') -
          (∏ k ∈ Finset.univ.filter (· < j'), (1 - p (v k))) * p (v j') * h i (v j'))) =
        - ∑ j' ∈ Finset.univ.filter (j < ·),
          ((∏ k ∈ Finset.univ.filter (· < j'), (1 - p (v k))) * p (v j')) * h i (v j') := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j' hj' ↦ ?_
    have hjj' : j < j' := (Finset.mem_filter.mp hj').2
    rw [prod_filter_lt_localDer v j true p j', ite_eq_right (not_le_of_gt hjj')]
    simp only [↓reduceIte, zero_mul, zero_sub]
  rw [hj_term, hgt_sum, zero_add]
  have htele := sum_gt_natPrefProd_mul (fun k ↦ p (v k)) j
  have hfull : natPrefProd (fun k ↦ p (v k)) n = ∏ k : Fin n, (1 - p (v k)) := by
    dsimp [natPrefProd]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [k.isLt]
  rw [hfull] at htele
  have hsplit_rhs :
      (∑ j' ∈ Finset.univ.filter (j < ·),
        ((∏ k ∈ Finset.univ.filter (· < j'), (1 - p (v k))) * p (v j')) *
          (h i (v j) - h i (v j'))) =
        (∑ j' ∈ Finset.univ.filter (j < ·),
          (∏ k ∈ Finset.univ.filter (· < j'), (1 - p (v k))) * p (v j')) * h i (v j) -
          ∑ j' ∈ Finset.univ.filter (j < ·),
            ((∏ k ∈ Finset.univ.filter (· < j'), (1 - p (v k))) * p (v j')) * h i (v j') := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j' _ ↦ by ring
  rw [hsplit_rhs, htele]; ring

/-- Counterexample refuting the literal second identity of `lem:opt_incre` in `040anlys.tex`:
when `n = 2`, `j = 0`, `p = (1/2, 1/2)`, and `d = (10, 20)`, the true increment is `0`, whereas
the literal formula gives `-5/2` because it omits `(∏ k, (1 - p (v k))) * d j`. -/
theorem minWrtSubsetIncreOne_literal_counterexample :
    ∃ (V : Type) (instD : DecidableEq V) (n : ℕ) (v : Fin n ≃ V)
      (h : V → V → ℝ) (i : V) (j : Fin n) (p : V → ℝ),
      (∀ u, p u ∈ Set.Icc (0 : ℝ) 1) ∧
      Monotone (fun k : Fin n ↦ h i (v k)) ∧
      minWrtSubsetProbObj v h i (@localDer V instD (v j) true p) -
          minWrtSubsetProbObj v h i p ≠
        ∑ j' ∈ Finset.univ.filter (j < ·),
          ((∏ k ∈ Finset.univ.filter (· < j'), (1 - p (v k))) * p (v j')) *
            (h i (v j) - h i (v j')) := by
  refine ⟨Fin 2, inferInstance, 2, Equiv.refl (Fin 2),
    (fun _ k ↦ if k = 0 then 10 else 20), 0, 0, (fun _ ↦ 1 / 2), ?_, ?_, ?_⟩
  · intro u; norm_num
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · norm_num
    · exact absurd hab (by decide)
    · exact le_rfl
  · change minWrtSubsetProbObj (Equiv.refl (Fin 2)) (fun _ k ↦ if k = 0 then 10 else 20) 0
        (localDer ((Equiv.refl (Fin 2)) 0) true (fun _ ↦ 1 / 2)) -
      minWrtSubsetProbObj (Equiv.refl (Fin 2)) (fun _ k ↦ if k = 0 then 10 else 20) 0
        (fun _ ↦ 1 / 2) ≠ _
    rw [minWrtSubsetIncreOne_eq]
    simp; norm_num

end MinWrtSubset

/-! ### Section 4.3: Neighborhood Covering -/

section Covering

/-- Uncovered indicator $\hat{f}_{\mathrm{cv}}(X; i) = \mathbb{1}[V_X \cap N_G(i) = \emptyset]$,
evaluating to `0` if at least one neighbor of `i` is chosen and `1` otherwise. -/
noncomputable def coverViolation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (X : V → Bool) : ℝ :=
  if (chosenSet X ∩ G.neighborFinset i).Nonempty then 0 else 1

/-- Definitional unfolding of `Papers.arxiv_2405_08424.coverViolation`. -/
lemma coverViolation_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (X : V → Bool) :
    coverViolation G i X =
      if (chosenSet X ∩ G.neighborFinset i).Nonempty then 0 else 1 := rfl

/-- `coverViolation G i` is a tight upper bound of the uncovered-vertex indicator
$\mathbb{1}[V_X \cap N_G(i) = \emptyset]$. -/
theorem cover_tightUB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    IsTightUB
      (fun X : V → Bool ↦ if ¬ (chosenSet X ∩ G.neighborFinset i).Nonempty then (1 : ℝ) else 0)
      (coverViolation G i) := by
  have heq :
      (fun X : V → Bool ↦ if ¬ (chosenSet X ∩ G.neighborFinset i).Nonempty then (1 : ℝ) else 0) =
        coverViolation G i := by
    ext X
    by_cases h : (chosenSet X ∩ G.neighborFinset i).Nonempty <;> simp [coverViolation_def, h]
  rw [heq]
  exact isTightUB_self (coverViolation G i)

/-- Closed-form probability $\tilde{f}_{\mathrm{cv}}(p; i) = \prod_{v \in N_G(i)} (1 - p_v)$
that vertex `i` has no chosen neighbor under independent Bernoulli trials `p`. -/
noncomputable def coverProbObj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (p : V → ℝ) : ℝ :=
  ∏ v ∈ G.neighborFinset i, (1 - p v)

/-- Definitional unfolding of `Papers.arxiv_2405_08424.coverProbObj`. -/
lemma coverProbObj_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (p : V → ℝ) :
    coverProbObj G i p = ∏ v ∈ G.neighborFinset i, (1 - p v) := rfl

/-- The Bernoulli expectation of `coverViolation G i` equals `coverProbObj G i p`. -/
theorem coverProbObj_eq_bernoulliExp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (p : V → ℝ) :
    bernoulliExp (coverViolation G i) p = coverProbObj G i p := by
  rw [bernoulliExp_def, coverProbObj_def]
  let N := G.neighborFinset i
  have hterm : ∀ X : V → Bool,
      bernoulliProb p X * coverViolation G i X =
        ∏ v : V, if X v then (if v ∈ N then 0 else p v) else 1 - p v := by
    intro X
    rw [bernoulliProb_eq_prod, coverViolation_def]
    by_cases hne : (chosenSet X ∩ N).Nonempty
    · rw [ite_eq_left hne, mul_zero]
      obtain ⟨v₀, hv₀⟩ := hne
      rw [Finset.mem_inter, mem_chosenSet_iff] at hv₀
      exact (Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀.1, hv₀.2])).symm
    · rw [ite_eq_right hne, mul_one]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hXv : X v = true
      · have hvN : v ∉ N := fun hv ↦ hne ⟨v, Finset.mem_inter.mpr ⟨mem_chosenSet_iff.mpr hXv, hv⟩⟩
        simp [hXv, hvN]
      · simp [Bool.eq_false_of_not_eq_true hXv]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun v (b : Bool) ↦
    if b then (if v ∈ N then (0 : ℝ) else p v) else 1 - p v),
    ← Finset.prod_mul_prod_compl N]
  simp only [Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true]
  have h1 : (∏ v ∈ N, ((if v ∈ N then (0 : ℝ) else p v) + (1 - p v))) =
      ∏ v ∈ N, (1 - p v) := Finset.prod_congr rfl fun v hv ↦ by simp [hv]
  have h2 : (∏ v ∈ Nᶜ, ((if v ∈ N then (0 : ℝ) else p v) + (1 - p v))) = 1 :=
    Finset.prod_eq_one fun v hv ↦ by simp [Finset.mem_compl.mp hv]
  rw [h1, h2, mul_one]

/-- The Bernoulli event probability that `i` is covered by at least one chosen neighbor equals
`1 - coverProbObj G i p`. -/
theorem bernoulliEventProb_covered_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (p : V → ℝ) :
    bernoulliEventProb (fun X : V → Bool ↦ (chosenSet X ∩ G.neighborFinset i).Nonempty) p =
      1 - coverProbObj G i p := by
  rw [bernoulliEventProb_eq_bernoulliExp, ← coverProbObj_eq_bernoulliExp]
  have hind :
      (fun X : V → Bool ↦ if (chosenSet X ∩ G.neighborFinset i).Nonempty then (1 : ℝ) else 0) =
        (fun _ : V → Bool ↦ 1) - coverViolation G i := by
    ext X
    simp only [Pi.sub_apply, coverViolation_def]
    split_ifs <;> norm_num
  rw [hind, bernoulliExp_sub, bernoulliExp_const]

/-- Counterexample refuting the literal event-probability equation in `lem:cover_obj` of
`040anlys.tex`: on an edge `(0, 1)` at `p = 0`, the covered event probability is `0`, whereas
`coverProbObj` is `1`. -/
theorem coverObj_literal_counterexample :
    ∃ (V : Type) (instF : Fintype V) (instD : DecidableEq V)
      (G : SimpleGraph V) (instR : DecidableRel G.Adj) (i : V) (p : V → ℝ),
      (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      @bernoulliEventProb V instF instD
          (fun X : V → Bool ↦
            (@chosenSet V instF X ∩
              @SimpleGraph.neighborFinset V G i
                (@Subtype.fintype V (· ∈ G.neighborSet i)
                  (fun w ↦ instR i w) instF)).Nonempty)
          (fun _ ↦ inferInstance) p ≠
        @coverProbObj V instF G instR i p := by
  refine ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance, 0, (fun _ ↦ 0), ?_, ?_⟩
  · intro v; norm_num
  · change bernoulliEventProb
        (fun X : Fin 2 → Bool ↦
          (chosenSet X ∩ (⊤ : SimpleGraph (Fin 2)).neighborFinset 0).Nonempty)
        (fun _ ↦ 0) ≠
      coverProbObj (⊤ : SimpleGraph (Fin 2)) 0 (fun _ ↦ 0)
    rw [bernoulliEventProb_covered_eq]
    have hcov : coverProbObj (⊤ : SimpleGraph (Fin 2)) 0 (fun _ ↦ 0) = 1 := by
      simp [coverProbObj_def]
    rw [hcov]; norm_num

/-- Incremental differences of `coverProbObj G i` vanish at any vertex `j` not adjacent to `i`. -/
theorem coverIncre_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) (hij : ¬ G.Adj i j) (p : V → ℝ) :
    coverProbObj G i (localDer j false p) - coverProbObj G i p = 0 ∧
      coverProbObj G i (localDer j true p) - coverProbObj G i p = 0 := by
  have hjN : j ∉ G.neighborFinset i := by rw [SimpleGraph.mem_neighborFinset]; exact hij
  have hsame : ∀ b : Bool, coverProbObj G i (localDer j b p) = coverProbObj G i p := fun b ↦ by
    rw [coverProbObj_def, coverProbObj_def]
    exact Finset.prod_congr rfl fun v hv ↦ by rw [localDer_ne j b p (fun h ↦ hjN (h ▸ hv))]
  simp [hsame false, hsame true]

/-- Exact incremental difference for setting `p j` to `0` (`false`) in `coverProbObj G i` when
`G.Adj i j`. -/
theorem coverIncreZero_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) (hij : G.Adj i j) (p : V → ℝ) :
    coverProbObj G i (localDer j false p) - coverProbObj G i p =
      p j * ∏ v ∈ (G.neighborFinset i).erase j, (1 - p v) := by
  have hjN : j ∈ G.neighborFinset i := (SimpleGraph.mem_neighborFinset G i j).mpr hij
  rw [coverProbObj_def, coverProbObj_def,
    ← Finset.mul_prod_erase (G.neighborFinset i) (fun v ↦ 1 - localDer j false p v) hjN,
    ← Finset.mul_prod_erase (G.neighborFinset i) (fun v ↦ 1 - p v) hjN,
    localDer_self, ite_eq_right (by decide), sub_zero, one_mul]
  have hrest :
      (∏ v ∈ (G.neighborFinset i).erase j, (1 - localDer j false p v)) =
        ∏ v ∈ (G.neighborFinset i).erase j, (1 - p v) :=
    Finset.prod_congr rfl fun v hv ↦ by rw [localDer_ne j false p (Finset.ne_of_mem_erase hv)]
  rw [hrest]; ring

/-- Exact incremental difference for setting `p j` to `1` (`true`) in `coverProbObj G i` when
`G.Adj i j`. -/
theorem coverIncreOne_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) (hij : G.Adj i j) (p : V → ℝ) :
    coverProbObj G i (localDer j true p) - coverProbObj G i p = - coverProbObj G i p := by
  have hjN : j ∈ G.neighborFinset i := (SimpleGraph.mem_neighborFinset G i j).mpr hij
  have hzero : coverProbObj G i (localDer j true p) = 0 := by
    rw [coverProbObj_def]
    exact Finset.prod_eq_zero hjN (by simp [localDer_self])
  rw [hzero, zero_sub]

/-- Counterexample refuting the `(p v - 1)` sign in the first equation of `lem:cover_incre` in
`040anlys.tex`: on a 2-neighbor star with `p ≡ 1/2`, the true increment is `1/4`, whereas the
literal formula gives `-1/4`. -/
theorem coverIncre_literal_counterexample :
    ∃ (V : Type) (instF : Fintype V) (instD : DecidableEq V)
      (G : SimpleGraph V) (instR : DecidableRel G.Adj) (i j : V) (p : V → ℝ),
      (∀ v, p v ∈ Set.Icc (0 : ℝ) 1) ∧
      G.Adj i j ∧
      @coverProbObj V instF G instR i (@localDer V instD j false p) -
          @coverProbObj V instF G instR i p ≠
        p j * ∏ v ∈ (@SimpleGraph.neighborFinset V G i
          (@Subtype.fintype V (· ∈ G.neighborSet i) (fun w ↦ instR i w) instF)).erase j,
          (p v - 1) := by
  refine ⟨Fin 3, inferInstance, inferInstance, ⊤, inferInstance, 0, 1, (fun _ ↦ 1 / 2),
    ?_, by decide, ?_⟩
  · intro v; norm_num
  · have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    change coverProbObj (⊤ : SimpleGraph (Fin 3)) 0 (localDer 1 false (fun _ ↦ 1 / 2)) -
        coverProbObj (⊤ : SimpleGraph (Fin 3)) 0 (fun _ ↦ 1 / 2) ≠
      (1 / 2 : ℝ) * ∏ v ∈ ((⊤ : SimpleGraph (Fin 3)).neighborFinset 0).erase 1, ((1 / 2 : ℝ) - 1)
    rw [coverIncreZero_eq (⊤ : SimpleGraph (Fin 3)) 0 1 hadj (fun _ ↦ 1 / 2)]
    have hN : ((⊤ : SimpleGraph (Fin 3)).neighborFinset 0).erase 1 = {2} := by decide
    rw [hN]; norm_num

/-- Weierstrass product inequality: for `p_v ∈ [0, 1]` on a finite set `s`,
$1 - \sum_{v \in s} p_v \le \prod_{v \in s} (1 - p_v)$. -/
theorem one_sub_sum_le_prod_one_sub {V : Type*}
    (s : Finset V) {p : V → ℝ} (hp : ∀ v ∈ s, p v ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∑ v ∈ s, p v ≤ ∏ v ∈ s, (1 - p v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have ha0 : 0 ≤ p a := (hp a ha_mem).1
    have ha1 : 0 ≤ 1 - p a := sub_nonneg.mpr (hp a ha_mem).2
    have hs_mem : ∀ v ∈ s, p v ∈ Set.Icc (0 : ℝ) 1 :=
      fun v hv ↦ hp v (Finset.mem_insert_of_mem hv)
    have ihs := ih hs_mem
    have hsum_nonneg : 0 ≤ ∑ v ∈ s, p v := Finset.sum_nonneg fun v hv ↦ (hs_mem v hv).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith

/-- Clamped Weierstrass product lower bound: for `p_v ∈ [0, 1]` on a finite set `s`,
$\max(0, 1 - \sum_{v \in s} p_v) \le \prod_{v \in s} (1 - p_v)$. -/
theorem max_zero_one_sub_sum_le_prod_one_sub {V : Type*}
    (s : Finset V) {p : V → ℝ} (hp : ∀ v ∈ s, p v ∈ Set.Icc (0 : ℝ) 1) :
    max 0 (1 - ∑ v ∈ s, p v) ≤ ∏ v ∈ s, (1 - p v) :=
  max_le (Finset.prod_nonneg fun v hv ↦ sub_nonneg.mpr (hp v hv).2)
    (one_sub_sum_le_prod_one_sub s hp)

end Covering

/-! ### Section 4.4: Cliques -/

section Cliques

/-- Number of non-edge 2-element subsets of `chosenSet X`, counting pairwise clique violations. -/
def cliqueViolationCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → Bool) : ℕ :=
  (((chosenSet X).powersetCard 2).filter (fun U : Finset V ↦ ¬ G.IsClique (U : Set V))).card

/-- Definitional unfolding of `Papers.arxiv_2405_08424.cliqueViolationCount`. -/
lemma cliqueViolationCount_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : V → Bool) :
    cliqueViolationCount G X =
      (((chosenSet X).powersetCard 2).filter
        (fun U : Finset V ↦ ¬ G.IsClique (U : Set V))).card := rfl

/-- `cliqueViolationCount G` is a tight upper bound of the non-clique indicator
$\mathbb{1}[\neg G.\mathrm{IsClique}(V_X)]$. -/
theorem clique_tightUB {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTightUB
      (fun X : V → Bool ↦ if ¬ G.IsClique (chosenSet X : Set V) then (1 : ℝ) else 0)
      (fun X ↦ (cliqueViolationCount G X : ℝ)) := by
  classical
  let C : Set (V → Bool) := {X | G.IsClique (chosenSet X : Set V)}
  have hC : C.Nonempty := ⟨fun _ ↦ false, by simp [C]⟩
  refine (isTightUB_indicator_iff hC _).mpr ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · have hnot : ¬ G.IsClique (chosenSet X : Set V) := hX
    rw [SimpleGraph.isClique_iff, Set.Pairwise] at hnot
    push Not at hnot
    obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hnot
    have hU_mem : ({u, v} : Finset V) ∈
        ((chosenSet X).powersetCard 2).filter (fun U : Finset V ↦ ¬ G.IsClique (U : Set V)) := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩,
        Finset.card_pair huv⟩, fun hcliq ↦ hnadj (hcliq (by simp) (by simp) huv)⟩
    have hpos : 1 ≤ cliqueViolationCount G X := by
      rw [cliqueViolationCount_def]
      exact Finset.card_pos.mpr ⟨{u, v}, hU_mem⟩
    exact_mod_cast hpos
  · have hcliq : G.IsClique (chosenSet X : Set V) := hX
    have hempty :
        (((chosenSet X).powersetCard 2).filter
          (fun U : Finset V ↦ ¬ G.IsClique (U : Set V))) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun U hU ↦
        not_not.mpr (hcliq.subset (Finset.mem_powersetCard.mp hU).1)
    simp [cliqueViolationCount_def, hempty]

/-- Quadratic probabilistic objective
$\tilde{f}_{\mathrm{cq}}(p) = \sum_{\{u, v\} \in \binom{V}{2} \setminus E} p_u p_v$
for clique constraints. -/
noncomputable def cliqueProbObj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) : ℝ :=
  ∑ U ∈ ((Finset.univ : Finset V).powersetCard 2).filter
      (fun U : Finset V ↦ ¬ G.IsClique (U : Set V)),
    ∏ v ∈ U, p v

/-- Definitional unfolding of `Papers.arxiv_2405_08424.cliqueProbObj`. -/
lemma cliqueProbObj_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) :
    cliqueProbObj G p =
      ∑ U ∈ ((Finset.univ : Finset V).powersetCard 2).filter
          (fun U : Finset V ↦ ¬ G.IsClique (U : Set V)),
        ∏ v ∈ U, p v := rfl

/-- The Bernoulli expectation of `cliqueViolationCount G` equals `cliqueProbObj G p`. -/
theorem cliqueProbObj_eq_bernoulliExp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) :
    bernoulliExp (fun X ↦ (cliqueViolationCount G X : ℝ)) p = cliqueProbObj G p := by
  rw [bernoulliExp_def, cliqueProbObj_def]
  let nonEdges : Finset (Finset V) :=
    ((Finset.univ : Finset V).powersetCard 2).filter (fun U : Finset V ↦ ¬ G.IsClique (U : Set V))
  have hcount : ∀ X : V → Bool,
      (cliqueViolationCount G X : ℝ) =
        ∑ U ∈ nonEdges, if U ⊆ chosenSet X then (1 : ℝ) else 0 := by
    intro X
    have hflt :
        (((chosenSet X).powersetCard 2).filter (fun U : Finset V ↦ ¬ G.IsClique (U : Set V))) =
          nonEdges.filter (fun U ↦ U ⊆ chosenSet X) := by
      ext U
      simp only [nonEdges, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      tauto
    rw [cliqueViolationCount_def, hflt, Finset.card_filter]
    push_cast; rfl
  simp_rw [hcount, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hterm : ∀ X : V → Bool,
      bernoulliProb p X * (if U ⊆ chosenSet X then (1 : ℝ) else 0) =
        ∏ v : V, if X v then p v else (if v ∈ U then 0 else 1 - p v) := by
    intro X
    rw [bernoulliProb_eq_prod]
    by_cases hsub : U ⊆ chosenSet X
    · rw [ite_eq_left hsub, mul_one]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hXv : X v = true
      · simp [hXv]
      · have hvU : v ∉ U := fun hv ↦ hXv (mem_chosenSet_iff.mp (hsub hv))
        simp [Bool.eq_false_of_not_eq_true hXv, hvU]
    · rw [ite_eq_right hsub, mul_zero]
      obtain ⟨v₀, hv₀U, hv₀Not⟩ := Finset.not_subset.mp hsub
      exact (Finset.prod_eq_zero (Finset.mem_univ v₀)
        (by simp [Bool.eq_false_of_not_eq_true (mt mem_chosenSet_iff.mpr hv₀Not), hv₀U])).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun v (b : Bool) ↦ if b then p v else (if v ∈ U then (0 : ℝ) else 1 - p v)),
    ← Finset.prod_mul_prod_compl U]
  simp only [Fintype.sum_bool, ite_true, ite_false, Bool.false_eq_true]
  have h1 : (∏ v ∈ U, (p v + if v ∈ U then (0 : ℝ) else 1 - p v)) = ∏ v ∈ U, p v :=
    Finset.prod_congr rfl fun v hv ↦ by simp [hv]
  have h2 : (∏ v ∈ Uᶜ, (p v + if v ∈ U then (0 : ℝ) else 1 - p v)) = 1 :=
    Finset.prod_eq_one fun v hv ↦ by simp [Finset.mem_compl.mp hv]
  rw [h1, h2, mul_one]

private lemma exists_pair_of_card_two {V : Type*} [DecidableEq V]
    {i : V} {U : Finset V} (hU : U.card = 2) (hi : i ∈ U) :
    ∃ j : V, j ≠ i ∧ U = {i, j} := by
  have herase : (U.erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, hU]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp herase
  have hj_mem : j ∈ U.erase i := hj ▸ Finset.mem_singleton_self j
  exact ⟨j, (Finset.mem_erase.mp hj_mem).1, by rw [← Finset.insert_erase hi, hj]⟩

private lemma cliqueProbObj_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (p : V → ℝ) :
    cliqueProbObj G p =
      (∑ U ∈ (((Finset.univ : Finset V).powersetCard 2).filter
        (fun U : Finset V ↦ ¬ G.IsClique (U : Set V))).filter (i ∉ ·), ∏ v ∈ U, p v) +
        p i * ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), p j := by
  rw [cliqueProbObj_def, ← Finset.sum_filter_add_sum_filter_not _ (i ∈ ·), add_comm]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun j _ ↦ {i, j}) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_insert, true_or, and_true]
    exact ⟨Finset.card_pair hj.1.symm, fun hcliq ↦ hj.2 (hcliq (by simp) (by simp) hj.1.symm)⟩
  · intro j₁ hj₁ j₂ hj₂ h
    have hj₁_ne : j₁ ≠ i := (Finset.mem_filter.mp hj₁).2.1
    have hmem : j₁ ∈ ({i, j₂} : Finset V) := by rw [← h]; simp
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact absurd h1 hj₁_ne
    · exact Finset.mem_singleton.mp h1
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hU
    obtain ⟨⟨hU2, hncliq⟩, hiU⟩ := hU
    obtain ⟨j, hji, rfl⟩ := exists_pair_of_card_two hU2 hiU
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, fun hadj ↦ hncliq ?_⟩, rfl⟩
    rw [SimpleGraph.isClique_iff]
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hxy
  · intro j hj
    rw [Finset.prod_pair (Finset.mem_filter.mp hj).2.1.symm]

private lemma cliqueProbObj_localDer_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (b : Bool) (p : V → ℝ) :
    cliqueProbObj G (localDer i b p) - cliqueProbObj G p =
      ((if b then (1 : ℝ) else 0) - p i) *
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), p j := by
  rw [cliqueProbObj_decomp G i (localDer i b p), cliqueProbObj_decomp G i p, localDer_self]
  have h1 :
      (∑ U ∈ (((Finset.univ : Finset V).powersetCard 2).filter
          (fun U : Finset V ↦ ¬ G.IsClique (U : Set V))).filter (i ∉ ·),
        ∏ v ∈ U, localDer i b p v) =
        ∑ U ∈ (((Finset.univ : Finset V).powersetCard 2).filter
          (fun U : Finset V ↦ ¬ G.IsClique (U : Set V))).filter (i ∉ ·),
          ∏ v ∈ U, p v :=
    Finset.sum_congr rfl fun U hU ↦ Finset.prod_congr rfl fun v hv ↦
      localDer_ne i b p (fun h ↦ (Finset.mem_filter.mp hU).2 (h ▸ hv))
  have h2 :
      (∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), localDer i b p j) =
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), p j :=
    Finset.sum_congr rfl fun j hj ↦ localDer_ne i b p (Finset.mem_filter.mp hj).2.1
  rw [h1, h2]; ring

/-- Exact incremental difference for setting `p i` to `0` (`false`) in `cliqueProbObj G`. -/
theorem cliqueIncreZero_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (p : V → ℝ) :
    cliqueProbObj G (localDer i false p) - cliqueProbObj G p =
      - p i * ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), p j := by
  rw [cliqueProbObj_localDer_sub, ite_eq_right (by decide), zero_sub]

/-- Exact incremental difference for setting `p i` to `1` (`true`) in `cliqueProbObj G`. -/
theorem cliqueIncreOne_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (p : V → ℝ) :
    cliqueProbObj G (localDer i true p) - cliqueProbObj G p =
      (1 - p i) * ∑ j ∈ Finset.univ.filter (fun j : V ↦ j ≠ i ∧ ¬ G.Adj i j), p j := by
  rw [cliqueProbObj_localDer_sub, ite_eq_left rfl]

end Cliques

end Papers.arxiv_2405_08424
