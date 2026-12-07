module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Maria Montanucci, Ferdinando
   Zullo, "The Geometry of Codes for Random Access in DNA Storage", arXiv:2411.08924 (v2),
   https://arxiv.org/abs/2411.08924v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2411_08924.BinomialAsymptotics
public import Papers.arxiv_2411_08924.Expectation
public import Papers.arxiv_2411_08924.RateHalfNonFundamental

import Mathlib.Tactic

/-!
# Rate-$1/2$ Expectation Gap, Example, and Asymptotic Proof of Conjecture 5.5

Specialization of Lemma 5.2 (`\label{lem:delta}`, `main.tex:885-911`) to $\mathcal{G}_k$,
exact verification of Example 5.3 (`\label{ex:lines}`, `main.tex:915-933`), the 10-step difference
unrolling and asymptotic lower bound
$\liminf_{k \to \infty} \delta_k / k \ge 4045443 / 37182145$
in Theorem 5.8 (`\label{thm:bb}`, `main.tex:1133-1198`), and the resulting upper bound
$\limsup_{k \to \infty} \mathbb{E}[\tau_F(\mathcal{G}_k)] / k \le 70318847 / 74364290 < 0.9456$
in Corollary 5.9 (`\label{cor:proof}`, `main.tex:1202-1216`) resolving the asymptotic statement of
Conjecture 5.5 (`\label{con:daniella}`, `main.tex:948-953`) of Anina Gruica, Maria Montanucci,
and Ferdinando Zullo, *The Geometry of Codes for Random Access in DNA Storage*
(`arXiv:2411.08924v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08924.randomAccessExpectation_rateHalfFamily_eq`,
  `Papers.arxiv_2411_08924.maxFundamentalExpectation_rateHalfFamily_eq`:
  $\mathbb{E}[\tau_{E_i}(\mathcal{G}_k)] = k - \delta_k / 2$ for $k \ge 3$.
* `Papers.arxiv_2411_08924.alphaNRateHalf_four`,
  `Papers.arxiv_2411_08924.alphaFRateHalf_four`,
  `Papers.arxiv_2411_08924.deltaRateHalf_four`,
  `Papers.arxiv_2411_08924.randomAccessExpectation_rateHalf_four`,
  `Papers.arxiv_2411_08924.maxFundamentalExpectation_rateHalf_four`: exact recovery counts,
  $\delta_4 = 34 / 105$, and expectation $403 / 105 < 4$ over $\mathbb{F}_2$.
* `Papers.arxiv_2411_08924.diffBeta`,
  `Papers.arxiv_2411_08924.diffBeta_three_eq_zero`,
  `Papers.arxiv_2411_08924.diffBeta_step_le`,
  `Papers.arxiv_2411_08924.betaFRateHalf_le_betaNRateHalf`,
  `Papers.arxiv_2411_08924.alphaNRateHalf_le_alphaFRateHalf`,
  `Papers.arxiv_2411_08924.diffBeta_unroll_ten`,
  `Papers.arxiv_2411_08924.eventually_deltaRateHalf_div_ge`,
  `Papers.arxiv_2411_08924.liminf_deltaRateHalf_div_ge`: 10-step recurrence unrolling and
  asymptotic lower bound $\liminf_{k \to \infty} \delta_k / k \ge 4045443 / 37182145$.
* `Papers.arxiv_2411_08924.eventually_rateHalf_expectation_div_le`,
  `Papers.arxiv_2411_08924.eventually_maxFundamentalExpectation_rateHalf_div_le`,
  `Papers.arxiv_2411_08924.limsup_rateHalf_expectation_div_le`,
  `Papers.arxiv_2411_08924.eventually_rateHalf_expectation_div_lt_conjecture`,
  `Papers.arxiv_2411_08924.limsup_rateHalf_expectation_div_lt_conjecture`,
  `Papers.arxiv_2411_08924.BarLevConjectureAsymptotic`,
  `Papers.arxiv_2411_08924.barLevConjectureAsymptotic_holds`,
  `Papers.arxiv_2411_08924.BarLevConjectureMonotonicity`: upper bound
  $\limsup_{k \to \infty} \mathbb{E}[\tau_F(\mathcal{G}_k)] / k \le 70318847 / 74364290 < 0.9456$.

## Source correspondence

* Section 5: Lemma 5.2 (`\label{lem:delta}`, `main.tex:885-911`),
  Example 5.3 (`\label{ex:lines}`, `main.tex:915-933`), Definition 5.4 (`\label{def:daniella}`,
  `main.tex:938-958`), Conjecture 5.5 (`\label{con:daniella}`, `main.tex:948-953`),
  Theorem 5.8 (`\label{thm:bb}`, `main.tex:1133-1198`), Claim B (`\label{cl:est}`,
  `main.tex:1156-1167`), and Corollary 5.9 (`\label{cor:proof}`, `main.tex:1202-1216`). Note that
  `BarLevConjectureMonotonicity` (the decreasing-ratio remark in Conjecture 5.5) is stated on the
  rate-$1/2$ domain $k \ge 3$ as a `Prop` definition without proof, as it is not proved in the
  source paper (for $k = 1, 2$, the indexed tuple `rateHalfFamily` repeats points and gives
  expectation ratio $7/6 > 1$ at $k = 2$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08924

section ExpectationSpecialization

private lemma randomAccessExpectation_nonneg {k n : ℕ} {F : Type*} [DivisionRing F]
    (G : Fin n → PG k F) (P : PG k F) : 0 ≤ randomAccessExpectation G P := by
  classical
  rw [randomAccessExpectation_def]
  refine tsum_nonneg fun t ↦ ?_
  rw [tailProb_def]
  split_ifs <;> positivity

/-- For $k \ge 3$ and every fundamental point $E_i$, the random access expectation of $E_i$ in
$\mathcal{G}_k$ equals $k - \delta_k / 2$. -/
theorem randomAccessExpectation_rateHalfFamily_eq {F : Type*} [Field F]
    {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    randomAccessExpectation (rateHalfFamily F k) (fundamentalPoint F i) =
      (k : ℝ) - deltaRateHalf F k / 2 := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hInj : Function.Injective (rateHalfFamily F k) := rateHalfFamily_injective hk
  have hRank : HasFullProjectiveRank (rateHalfFamily F k) :=
    hasFullProjectiveRank_rateHalfFamily F k
  have hFund : ∀ m : Fin k, fundamentalPoint F m ∈ Set.range (rateHalfFamily F k) := fun m ↦
    ⟨fundIdx m, rateHalfFamily_fundIdx m⟩
  have hBalF : IsFundamentalBalanced (rateHalfFamily F k) :=
    isFundamentalBalanced_rateHalfFamily F k
  have hBalN : IsNonFundamentalBalanced (rateHalfFamily F k) :=
    isNonFundamentalBalanced_rateHalfFamily F hk2
  let j₀ : Fin (2 * k) := cycIdx ⟨0, by omega⟩
  have hj₀ : IsNonFundamentalPoint (rateHalfFamily F k j₀) := by
    rw [show rateHalfFamily F k j₀ = cyclicSumPoint F ⟨0, by omega⟩ from
      rateHalfFamily_cycIdx ⟨0, by omega⟩]
    exact isNonFundamentalPoint_cyclicSumPoint hk2 ⟨0, by omega⟩
  have h := randomAccessExpectation_eq_sub_delta hInj hRank hFund hBalF hBalN
    (isFundamentalPoint_fundamentalPoint i) hj₀
  rw [h, hammingMinDist_codeOfPoints_rateHalfFamily F hk, deltaRateHalf_def]
  have hhalf : (((2 * k : ℕ) : ℝ) - (k : ℝ)) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < k).ne'
    push_cast
    field_simp
    ring
  rw [hhalf]
  have hsum :
      (∑ s ∈ Finset.Icc 1 (2 * k - 3),
        ((alpha (rateHalfFamily F k) (fundamentalPoint F i) s : ℝ) -
          (alpha (rateHalfFamily F k) (rateHalfFamily F k j₀) s : ℝ)) /
          (Nat.choose (2 * k - 1) s : ℝ)) =
      ∑ s ∈ Finset.Icc 1 (2 * k - 3),
        ((alphaFRateHalf F k s : ℝ) - (alphaNRateHalf F k s : ℝ)) /
          (Nat.choose (2 * k - 1) s : ℝ) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [alpha_rateHalfFamily_fundamentalPoint_eq i s,
      show rateHalfFamily F k j₀ = cyclicSumPoint F ⟨0, by omega⟩ from
        rateHalfFamily_cycIdx ⟨0, by omega⟩,
      alpha_rateHalfFamily_cyclicSumPoint_eq ⟨0, by omega⟩ s]
  rw [hsum]
  ring

/-- For $k \ge 3$, the worst-case fundamental random access expectation of $\mathcal{G}_k$ equals
$k - \delta_k / 2$. -/
theorem maxFundamentalExpectation_rateHalfFamily_eq {F : Type*} [Field F]
    {k : ℕ} (hk : 3 ≤ k) :
    maxFundamentalExpectation (rateHalfFamily F k) = (k : ℝ) - deltaRateHalf F k / 2 := by
  refine maxFundamentalExpectation_eq_of_forall_eq (rateHalfFamily F k) _
    ⟨fundIdx ⟨0, by omega⟩, by
      rw [rateHalfFamily_fundIdx]
      exact isFundamentalPoint_fundamentalPoint _⟩
    fun j hj ↦ ?_
  rcases isFundamentalPoint_iff.mp hj with ⟨i, hi⟩
  rw [hi]
  exact randomAccessExpectation_rateHalfFamily_eq hk i

end ExpectationSpecialization

section ExampleFour

private lemma alphaFRateHalf_le_choose {k : ℕ} (s : ℕ) :
    alphaFRateHalf (ZMod 2) k s ≤ Nat.choose (2 * k) s := by
  by_cases hk : 0 < k
  · rw [alphaFRateHalf_of_pos hk]; exact alpha_le_choose _ _ _
  · have hk0 : k = 0 := by omega
    subst hk0; rw [alphaFRateHalf_zero]; exact Nat.zero_le _

private lemma alphaNRateHalf_le_choose {k : ℕ} (s : ℕ) :
    alphaNRateHalf (ZMod 2) k s ≤ Nat.choose (2 * k) s := by
  by_cases hk : 0 < k
  · rw [alphaNRateHalf_of_pos hk]; exact alpha_le_choose _ _ _
  · have hk0 : k = 0 := by omega
    subst hk0; rw [alphaNRateHalf_zero]; exact Nat.zero_le _

private lemma alphaFRateHalf_eq_choose_sub_beta {k : ℕ} (s : ℕ) :
    alphaFRateHalf (ZMod 2) k s = Nat.choose (2 * k) s - betaFRateHalf (ZMod 2) k s := by
  rw [betaFRateHalf_def, Nat.sub_sub_self (alphaFRateHalf_le_choose s)]

private lemma alphaNRateHalf_eq_choose_sub_beta {k : ℕ} (s : ℕ) :
    alphaNRateHalf (ZMod 2) k s = Nat.choose (2 * k) s - betaNRateHalf (ZMod 2) k s := by
  rw [betaNRateHalf_def, Nat.sub_sub_self (alphaNRateHalf_le_choose s)]

private lemma betaFRateHalf_four_vals :
    (betaFRateHalf (ZMod 2) 4 1, betaFRateHalf (ZMod 2) 4 2, betaFRateHalf (ZMod 2) 4 3,
      betaFRateHalf (ZMod 2) 4 4, betaFRateHalf (ZMod 2) 4 5, betaFRateHalf (ZMod 2) 4 6,
      betaFRateHalf (ZMod 2) 4 7) = (7, 19, 23, 8, 1, 0, 0) := by
  have h1 : betaFRateHalf (ZMod 2) 4 1 = 7 := by rw [betaFRateHalf_s_one (by norm_num)]
  have h21 : betaFRateHalf (ZMod 2) 2 1 = 3 := by rw [betaFRateHalf_s_one (by norm_num)]
  have h31 : betaFRateHalf (ZMod 2) 3 1 = 5 := by rw [betaFRateHalf_s_one (by norm_num)]
  have h32 : betaFRateHalf (ZMod 2) 3 2 = 8 := by
    rw [betaFRateHalf_rec (by norm_num) (by norm_num), h21]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, chooseSub_def]
    decide
  have h33 : betaFRateHalf (ZMod 2) 3 3 = 2 := by
    rw [betaFRateHalf_rec (by norm_num) (by norm_num), betaFRateHalf_two_two]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, chooseSub_def]
    decide
  have h34 : betaFRateHalf (ZMod 2) 3 4 = 0 := betaFRateHalf_of_ge (by norm_num) (by norm_num)
  have h2 : betaFRateHalf (ZMod 2) 4 2 = 19 := by
    rw [betaFRateHalf_rec (by norm_num) (by norm_num), h31]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, chooseSub_def]
    decide
  have h3 : betaFRateHalf (ZMod 2) 4 3 = 23 := by
    rw [betaFRateHalf_rec (by norm_num) (by norm_num), h32]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, chooseSub_def]
    decide
  have h4 : betaFRateHalf (ZMod 2) 4 4 = 8 := by
    rw [betaFRateHalf_rec (by norm_num) (by norm_num), h33]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, chooseSub_def]
    decide
  have h5 : betaFRateHalf (ZMod 2) 4 5 = 1 := by
    rw [betaFRateHalf_rec (by norm_num) (by norm_num), h34]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, chooseSub_def]
    decide
  have h6 : betaFRateHalf (ZMod 2) 4 6 = 0 := betaFRateHalf_of_ge (by norm_num) (by norm_num)
  have h7 : betaFRateHalf (ZMod 2) 4 7 = 0 := betaFRateHalf_of_ge (by norm_num) (by norm_num)
  simp [h1, h2, h3, h4, h5, h6, h7]

private lemma betaNRateHalf_four_eq_card_finset (s : ℕ) :
    betaNRateHalf (ZMod 2) 4 s =
      ((Finset.univ.powersetCard s).filter (fun S : Finset (Fin 8) ↦
        (4 : Fin 8) ∉ S ∧
        ((5 : Fin 8) ∉ S ∨ (6 : Fin 8) ∉ S ∨ (7 : Fin 8) ∉ S) ∧
        ¬(((0 : Fin 8) ∈ S ∨ ((2 : Fin 8) ∈ S ∧ (6 : Fin 8) ∈ S ∧ (7 : Fin 8) ∈ S) ∨
            ((3 : Fin 8) ∈ S ∧ (7 : Fin 8) ∈ S)) ∧
          ((1 : Fin 8) ∈ S ∨ ((2 : Fin 8) ∈ S ∧ (5 : Fin 8) ∈ S) ∨
            ((3 : Fin 8) ∈ S ∧ (5 : Fin 8) ∈ S ∧ (6 : Fin 8) ∈ S))))).card := by
  classical
  rw [betaNRateHalf_zmod2_eq_card_filter (by norm_num : 0 < 4)]
  refine congr_arg Finset.card (Finset.ext fun S ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine and_congr_right fun _ ↦ ?_
  by_cases hc0 : cycIdx (⟨0, by norm_num⟩ : Fin 4) ∈ S
  · have h4 : (4 : Fin 8) ∈ S := by simpa [cycIdx_def] using hc0
    refine ⟨fun h ↦ absurd (Submodule.subset_span (Set.mem_image_of_mem _ hc0)) h,
      fun h ↦ absurd h4 h.1⟩
  · have h4 : (4 : Fin 8) ∉ S := by simpa [cycIdx_def] using hc0
    rw [not_mem_span_e12_iff_sharp (k := 4) (by norm_num) hc0]
    simp only [h4, not_false_eq_true, true_and]
    refine and_congr ?_ (not_congr (and_congr ?_ ?_))
    · constructor
      · rintro ⟨r, hr, hrS⟩; fin_cases r
        · simp at hr
        · exact Or.inl (by simpa [cycIdx_def] using hrS)
        · exact Or.inr (Or.inl (by simpa [cycIdx_def] using hrS))
        · exact Or.inr (Or.inr (by simpa [cycIdx_def] using hrS))
      · rintro (h5 | h6 | h7)
        · exact ⟨1, by decide, by simpa [cycIdx_def] using h5⟩
        · exact ⟨2, by decide, by simpa [cycIdx_def] using h6⟩
        · exact ⟨3, by decide, by simpa [cycIdx_def] using h7⟩
    · rw [reachE0_def]; constructor
      · rintro (⟨_, hf0⟩ | ⟨m, hm2, hfm, hall⟩)
        · left; simpa [fundIdx_def] using hf0
        · fin_cases m
          · simp at hm2
          · simp at hm2
          · right; left
            refine ⟨by simpa [fundIdx_def] using hfm,
              by simpa [cycIdx_def] using hall 2 (by decide),
              by simpa [cycIdx_def] using hall 3 (by decide)⟩
          · right; right
            exact ⟨by simpa [fundIdx_def] using hfm,
              by simpa [cycIdx_def] using hall 3 (by decide)⟩
      · rintro (h0 | ⟨h2, h6, h7⟩ | ⟨h3, h7⟩)
        · exact Or.inl ⟨by norm_num, by simpa [fundIdx_def] using h0⟩
        · refine Or.inr ⟨2, by decide, by simpa [fundIdx_def] using h2, fun t ht ↦ ?_⟩
          fin_cases t
          · simp at ht
          · simp at ht
          · simpa [cycIdx_def] using h6
          · simpa [cycIdx_def] using h7
        · refine Or.inr ⟨3, by decide, by simpa [fundIdx_def] using h3, fun t ht ↦ ?_⟩
          fin_cases t <;> simp_all [cycIdx_def]
    · rw [reachE1_def]; constructor
      · rintro (⟨_, hf1⟩ | ⟨m, hm2, hfm, hall⟩)
        · left; simpa [fundIdx_def] using hf1
        · fin_cases m
          · simp at hm2
          · simp at hm2
          · right; left
            exact ⟨by simpa [fundIdx_def] using hfm,
              by simpa [cycIdx_def] using hall 1 (by decide) (by decide)⟩
          · right; right
            refine ⟨by simpa [fundIdx_def] using hfm,
              by simpa [cycIdx_def] using hall 1 (by decide) (by decide),
              by simpa [cycIdx_def] using hall 2 (by decide) (by decide)⟩
      · rintro (h1 | ⟨h2, h5⟩ | ⟨h3, h5, h6⟩)
        · exact Or.inl ⟨by norm_num, by simpa [fundIdx_def] using h1⟩
        · refine Or.inr ⟨2, by decide, by simpa [fundIdx_def] using h2, fun t ht1 ht2 ↦ ?_⟩
          fin_cases t <;> simp_all [cycIdx_def]
        · refine Or.inr ⟨3, by decide, by simpa [fundIdx_def] using h3, fun t ht1 ht2 ↦ ?_⟩
          fin_cases t
          · simp at ht1
          · simpa [cycIdx_def] using h5
          · simpa [cycIdx_def] using h6
          · simp at ht2

private def sumBool (f : Bool → ℕ) : ℕ := f true + f false

private def avoid4Bool (s : ℕ) (b0 b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat == s) &&
    !(b4 && b5 && b6) &&
    !((b0 || (b2 && b5 && b6) || (b3 && b6)) && (b1 || (b2 && b4) || (b3 && b4 && b5)))

private def countAvoid4Bool (s : ℕ) : ℕ :=
  sumBool fun b0 ↦ sumBool fun b1 ↦ sumBool fun b2 ↦ sumBool fun b3 ↦
  sumBool fun b4 ↦ sumBool fun b5 ↦ sumBool fun b6 ↦
    (avoid4Bool s b0 b1 b2 b3 b4 b5 b6).toNat

private def toFinset7 (b0 b1 b2 b3 b4 b5 b6 : Bool) : Finset (Fin 8) :=
  Finset.univ.filter fun i : Fin 8 ↦
    (if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2
     else if i = 3 then b3 else if i = 4 then false else if i = 5 then b4
     else if i = 6 then b5 else b6) = true

private lemma card_toFinset7 (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    (toFinset7 b0 b1 b2 b3 b4 b5 b6).card =
      b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat := by
  have hb (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  rw [toFinset7, Finset.card_filter, Fin.sum_univ_eight]
  simp [hb, add_assoc]

private lemma mem_toFinset7 (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    ((0 : Fin 8) ∈ toFinset7 b0 b1 b2 b3 b4 b5 b6 ↔ b0 = true) ∧
    ((1 : Fin 8) ∈ toFinset7 b0 b1 b2 b3 b4 b5 b6 ↔ b1 = true) ∧
    ((2 : Fin 8) ∈ toFinset7 b0 b1 b2 b3 b4 b5 b6 ↔ b2 = true) ∧
    ((3 : Fin 8) ∈ toFinset7 b0 b1 b2 b3 b4 b5 b6 ↔ b3 = true) ∧
    (4 : Fin 8) ∉ toFinset7 b0 b1 b2 b3 b4 b5 b6 ∧
    ((5 : Fin 8) ∈ toFinset7 b0 b1 b2 b3 b4 b5 b6 ↔ b4 = true) ∧
    ((6 : Fin 8) ∈ toFinset7 b0 b1 b2 b3 b4 b5 b6 ↔ b5 = true) ∧
    ((7 : Fin 8) ∈ toFinset7 b0 b1 b2 b3 b4 b5 b6 ↔ b6 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [toFinset7]

private lemma avoid4_part1 (b4 b5 b6 : Bool) :
    (!(b4 && b5 && b6)) = true ↔ (b4 = false ∨ b5 = false ∨ b6 = false) := by
  cases b4 <;> cases b5 <;> cases b6 <;> decide

private lemma avoid4_part2 (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    (!((b0 || (b2 && b5 && b6) || (b3 && b6)) &&
       (b1 || (b2 && b4) || (b3 && b4 && b5)))) = true ↔
      ¬((b0 = true ∨ (b2 = true ∧ b5 = true ∧ b6 = true) ∨ (b3 = true ∧ b6 = true)) ∧
        (b1 = true ∨ (b2 = true ∧ b4 = true) ∨ (b3 = true ∧ b4 = true ∧ b5 = true))) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    decide

private lemma avoid4Bool_eq_true_iff (s : ℕ) (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    avoid4Bool s b0 b1 b2 b3 b4 b5 b6 = true ↔
      b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat = s ∧
      (b4 = false ∨ b5 = false ∨ b6 = false) ∧
      ¬((b0 = true ∨ (b2 = true ∧ b5 = true ∧ b6 = true) ∨ (b3 = true ∧ b6 = true)) ∧
        (b1 = true ∨ (b2 = true ∧ b4 = true) ∨ (b3 = true ∧ b4 = true ∧ b5 = true))) := by
  simp only [avoid4Bool, Bool.and_eq_true, beq_iff_eq, avoid4_part1, avoid4_part2, and_assoc]

private lemma betaNRateHalf_four_eq_countAvoid4Bool (s : ℕ) :
    betaNRateHalf (ZMod 2) 4 s = countAvoid4Bool s := by
  rw [betaNRateHalf_four_eq_card_finset]
  let pack : Finset (Fin 8) → Bool × Bool × Bool × Bool × Bool × Bool × Bool := fun S ↦
    (decide ((0 : Fin 8) ∈ S), decide ((1 : Fin 8) ∈ S), decide ((2 : Fin 8) ∈ S),
     decide ((3 : Fin 8) ∈ S), decide ((5 : Fin 8) ∈ S), decide ((6 : Fin 8) ∈ S),
     decide ((7 : Fin 8) ∈ S))
  have hbij :
      ((Finset.univ.powersetCard s).filter (fun S : Finset (Fin 8) ↦
        (4 : Fin 8) ∉ S ∧
        ((5 : Fin 8) ∉ S ∨ (6 : Fin 8) ∉ S ∨ (7 : Fin 8) ∉ S) ∧
        ¬(((0 : Fin 8) ∈ S ∨ ((2 : Fin 8) ∈ S ∧ (6 : Fin 8) ∈ S ∧ (7 : Fin 8) ∈ S) ∨
            ((3 : Fin 8) ∈ S ∧ (7 : Fin 8) ∈ S)) ∧
          ((1 : Fin 8) ∈ S ∨ ((2 : Fin 8) ∈ S ∧ (5 : Fin 8) ∈ S) ∨
            ((3 : Fin 8) ∈ S ∧ (5 : Fin 8) ∈ S ∧ (6 : Fin 8) ∈ S))))).card =
      ((Finset.univ : Finset (Bool × Bool × Bool × Bool × Bool × Bool × Bool)).filter (fun x ↦
        avoid4Bool s x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 =
          true)).card := by
    refine Finset.card_bij (fun S _ ↦ pack S) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        Finset.mem_univ, true_and] at hS ⊢
      rcases hS with ⟨hcard, h4, h567, hreach⟩
      have heqS : S = toFinset7 (decide ((0 : Fin 8) ∈ S)) (decide ((1 : Fin 8) ∈ S))
          (decide ((2 : Fin 8) ∈ S)) (decide ((3 : Fin 8) ∈ S)) (decide ((5 : Fin 8) ∈ S))
          (decide ((6 : Fin 8) ∈ S)) (decide ((7 : Fin 8) ∈ S)) := by
        have hm := mem_toFinset7 (decide ((0 : Fin 8) ∈ S)) (decide ((1 : Fin 8) ∈ S))
          (decide ((2 : Fin 8) ∈ S)) (decide ((3 : Fin 8) ∈ S)) (decide ((5 : Fin 8) ∈ S))
          (decide ((6 : Fin 8) ∈ S)) (decide ((7 : Fin 8) ∈ S))
        ext i; fin_cases i
        · exact (decide_eq_true_iff.symm.trans hm.1.symm)
        · exact (decide_eq_true_iff.symm.trans hm.2.1.symm)
        · exact (decide_eq_true_iff.symm.trans hm.2.2.1.symm)
        · exact (decide_eq_true_iff.symm.trans hm.2.2.2.1.symm)
        · exact ⟨fun h ↦ absurd h h4, fun h ↦ absurd h hm.2.2.2.2.1⟩
        · exact (decide_eq_true_iff.symm.trans hm.2.2.2.2.2.1.symm)
        · exact (decide_eq_true_iff.symm.trans hm.2.2.2.2.2.2.1.symm)
        · exact (decide_eq_true_iff.symm.trans hm.2.2.2.2.2.2.2.symm)
      have hsum : (decide ((0 : Fin 8) ∈ S)).toNat + (decide ((1 : Fin 8) ∈ S)).toNat +
          (decide ((2 : Fin 8) ∈ S)).toNat + (decide ((3 : Fin 8) ∈ S)).toNat +
          (decide ((5 : Fin 8) ∈ S)).toNat + (decide ((6 : Fin 8) ∈ S)).toNat +
          (decide ((7 : Fin 8) ∈ S)).toNat = s := by
        rw [← card_toFinset7, ← heqS, hcard]
      dsimp only [pack]
      rw [avoid4Bool_eq_true_iff]
      simp only [decide_eq_false_iff_not, decide_eq_true_eq]
      exact ⟨hsum, h567, hreach⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h41 : (4 : Fin 8) ∉ S₁ := (Finset.mem_filter.mp hS₁).2.1
      have h42 : (4 : Fin 8) ∉ S₂ := (Finset.mem_filter.mp hS₂).2.1
      have h0 := congr_arg Prod.fst hEq
      have h1 := congr_arg (fun p : Bool × Bool × Bool × Bool × Bool × Bool × Bool ↦ p.2.1) hEq
      have h2 := congr_arg (fun p : Bool × Bool × Bool × Bool × Bool × Bool × Bool ↦ p.2.2.1) hEq
      have h3 := congr_arg
        (fun p : Bool × Bool × Bool × Bool × Bool × Bool × Bool ↦ p.2.2.2.1) hEq
      have h5 := congr_arg
        (fun p : Bool × Bool × Bool × Bool × Bool × Bool × Bool ↦ p.2.2.2.2.1) hEq
      have h6 := congr_arg
        (fun p : Bool × Bool × Bool × Bool × Bool × Bool × Bool ↦ p.2.2.2.2.2.1) hEq
      have h7 := congr_arg
        (fun p : Bool × Bool × Bool × Bool × Bool × Bool × Bool ↦ p.2.2.2.2.2.2) hEq
      simp only [pack, decide_eq_decide] at h0 h1 h2 h3 h5 h6 h7
      ext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact ⟨fun h ↦ absurd h h41, fun h ↦ absurd h h42⟩
      · exact h5
      · exact h6
      · exact h7
    · rintro ⟨b0, b1, b2, b3, b4, b5, b6⟩ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, avoid4Bool_eq_true_iff] at hx
      rcases hx with ⟨hsum, h567, hreach⟩
      let S := toFinset7 b0 b1 b2 b3 b4 b5 b6
      have hm := mem_toFinset7 b0 b1 b2 b3 b4 b5 b6
      refine ⟨S, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          S, card_toFinset7, hsum, hm.2.2.2.2.1, not_false_eq_true,
          hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.2]
        refine ⟨?_, hreach⟩
        rcases h567 with h | h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr (by simp [h]))
      · simp [pack, S, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.2]
  have hb (b : Bool) : (if b = true then 1 else 0) = b.toNat := by cases b <;> rfl
  rw [hbij, Finset.card_filter]
  simp only [hb, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private lemma countAvoid4Bool_vals :
    (countAvoid4Bool 2, countAvoid4Bool 3, countAvoid4Bool 4, countAvoid4Bool 5) =
      (20, 27, 12, 2) := by
  decide

private lemma betaNRateHalf_four_vals :
    (betaNRateHalf (ZMod 2) 4 1, betaNRateHalf (ZMod 2) 4 2, betaNRateHalf (ZMod 2) 4 3,
      betaNRateHalf (ZMod 2) 4 4, betaNRateHalf (ZMod 2) 4 5, betaNRateHalf (ZMod 2) 4 6,
      betaNRateHalf (ZMod 2) 4 7) = (7, 20, 27, 12, 2, 0, 0) := by
  have h1 : betaNRateHalf (ZMod 2) 4 1 = 7 := by rw [betaNRateHalf_s_one (by norm_num)]
  have h25 := countAvoid4Bool_vals
  have h2 : betaNRateHalf (ZMod 2) 4 2 = 20 := by
    rw [betaNRateHalf_four_eq_countAvoid4Bool,
      show countAvoid4Bool 2 = 20 from congr_arg Prod.fst h25]
  have h3 : betaNRateHalf (ZMod 2) 4 3 = 27 := by
    rw [betaNRateHalf_four_eq_countAvoid4Bool,
      show countAvoid4Bool 3 = 27 from congr_arg (fun p ↦ p.2.1) h25]
  have h4 : betaNRateHalf (ZMod 2) 4 4 = 12 := by
    rw [betaNRateHalf_four_eq_countAvoid4Bool,
      show countAvoid4Bool 4 = 12 from congr_arg (fun p ↦ p.2.2.1) h25]
  have h5 : betaNRateHalf (ZMod 2) 4 5 = 2 := by
    rw [betaNRateHalf_four_eq_countAvoid4Bool,
      show countAvoid4Bool 5 = 2 from congr_arg (fun p ↦ p.2.2.2) h25]
  have h6 : betaNRateHalf (ZMod 2) 4 6 = 0 := betaNRateHalf_of_ge (by norm_num) (by norm_num)
  have h7 : betaNRateHalf (ZMod 2) 4 7 = 0 := betaNRateHalf_of_ge (by norm_num) (by norm_num)
  simp [h1, h2, h3, h4, h5, h6, h7]

/-- Exact non-fundamental recovery counts
$(\alpha_N(\mathcal{G}_4, 1), \dots, \alpha_N(\mathcal{G}_4, 7)) =
(1, 8, 29, 58, 54, 28, 8)$ over $\mathbb{F}_2$. -/
theorem alphaNRateHalf_four :
    (alphaNRateHalf (ZMod 2) 4 1, alphaNRateHalf (ZMod 2) 4 2, alphaNRateHalf (ZMod 2) 4 3,
      alphaNRateHalf (ZMod 2) 4 4, alphaNRateHalf (ZMod 2) 4 5, alphaNRateHalf (ZMod 2) 4 6,
      alphaNRateHalf (ZMod 2) 4 7) = (1, 8, 29, 58, 54, 28, 8) := by
  simp_rw [alphaNRateHalf_eq_choose_sub_beta (k := 4)]
  have h := betaNRateHalf_four_vals
  have h1 : betaNRateHalf (ZMod 2) 4 1 = 7 := by rw [Prod.ext_iff] at h; exact h.1
  have h2 : betaNRateHalf (ZMod 2) 4 2 = 20 := by
    rw [Prod.ext_iff] at h; exact congr_arg Prod.fst h.2
  have h3 : betaNRateHalf (ZMod 2) 4 3 = 27 := by
    rw [Prod.ext_iff] at h; exact congr_arg (fun p ↦ p.2.1) h.2
  have h4 : betaNRateHalf (ZMod 2) 4 4 = 12 := by
    rw [Prod.ext_iff] at h; exact congr_arg (fun p ↦ p.2.2.1) h.2
  have h5 : betaNRateHalf (ZMod 2) 4 5 = 2 := by
    rw [Prod.ext_iff] at h; exact congr_arg (fun p ↦ p.2.2.2.1) h.2
  have h6 : betaNRateHalf (ZMod 2) 4 6 = 0 := by
    rw [Prod.ext_iff] at h; exact congr_arg (fun p ↦ p.2.2.2.2.1) h.2
  have h7 : betaNRateHalf (ZMod 2) 4 7 = 0 := by
    rw [Prod.ext_iff] at h; exact congr_arg (fun p ↦ p.2.2.2.2.2) h.2
  rw [h1, h2, h3, h4, h5, h6, h7]
  decide

/-- Exact fundamental recovery counts
$(\alpha_F(\mathcal{G}_4, 1), \dots, \alpha_F(\mathcal{G}_4, 7)) =
(1, 9, 33, 62, 55, 28, 8)$ over $\mathbb{F}_2$. -/
theorem alphaFRateHalf_four :
    (alphaFRateHalf (ZMod 2) 4 1, alphaFRateHalf (ZMod 2) 4 2, alphaFRateHalf (ZMod 2) 4 3,
      alphaFRateHalf (ZMod 2) 4 4, alphaFRateHalf (ZMod 2) 4 5, alphaFRateHalf (ZMod 2) 4 6,
      alphaFRateHalf (ZMod 2) 4 7) = (1, 9, 33, 62, 55, 28, 8) := by
  simp_rw [alphaFRateHalf_eq_choose_sub_beta (k := 4)]
  have h := betaFRateHalf_four_vals
  have h1 : betaFRateHalf (ZMod 2) 4 1 = 7 := by rw [Prod.ext_iff] at h; exact h.1
  have h2 : betaFRateHalf (ZMod 2) 4 2 = 19 := by
    rw [Prod.ext_iff] at h; exact congr_arg Prod.fst h.2
  have h3 : betaFRateHalf (ZMod 2) 4 3 = 23 := by
    rw [Prod.ext_iff] at h; exact congr_arg (fun p ↦ p.2.1) h.2
  have h4 : betaFRateHalf (ZMod 2) 4 4 = 8 := by
    rw [Prod.ext_iff] at h; exact congr_arg (fun p ↦ p.2.2.1) h.2
  have h5 : betaFRateHalf (ZMod 2) 4 5 = 1 := by
    rw [Prod.ext_iff] at h; exact congr_arg (fun p ↦ p.2.2.2.1) h.2
  have h6 : betaFRateHalf (ZMod 2) 4 6 = 0 := by
    rw [Prod.ext_iff] at h; exact congr_arg (fun p ↦ p.2.2.2.2.1) h.2
  have h7 : betaFRateHalf (ZMod 2) 4 7 = 0 := by
    rw [Prod.ext_iff] at h; exact congr_arg (fun p ↦ p.2.2.2.2.2) h.2
  rw [h1, h2, h3, h4, h5, h6, h7]
  decide

/-- Exact recovery gap $\delta_4 = 34 / 105$ for $\mathcal{G}_4$ over $\mathbb{F}_2$. -/
theorem deltaRateHalf_four : deltaRateHalf (ZMod 2) 4 = 34 / 105 := by
  rw [deltaRateHalf_def]
  have hIcc : Finset.Icc 1 (2 * 4 - 3) = {1, 2, 3, 4, 5} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  have hF := alphaFRateHalf_four
  have hN := alphaNRateHalf_four
  have hF1 : alphaFRateHalf (ZMod 2) 4 1 = 1 := congr_arg Prod.fst hF
  have hF2 : alphaFRateHalf (ZMod 2) 4 2 = 9 := congr_arg (fun p ↦ p.2.1) hF
  have hF3 : alphaFRateHalf (ZMod 2) 4 3 = 33 := congr_arg (fun p ↦ p.2.2.1) hF
  have hF4 : alphaFRateHalf (ZMod 2) 4 4 = 62 := congr_arg (fun p ↦ p.2.2.2.1) hF
  have hF5 : alphaFRateHalf (ZMod 2) 4 5 = 55 := congr_arg (fun p ↦ p.2.2.2.2.1) hF
  have hN1 : alphaNRateHalf (ZMod 2) 4 1 = 1 := congr_arg Prod.fst hN
  have hN2 : alphaNRateHalf (ZMod 2) 4 2 = 8 := congr_arg (fun p ↦ p.2.1) hN
  have hN3 : alphaNRateHalf (ZMod 2) 4 3 = 29 := congr_arg (fun p ↦ p.2.2.1) hN
  have hN4 : alphaNRateHalf (ZMod 2) 4 4 = 58 := congr_arg (fun p ↦ p.2.2.2.1) hN
  have hN5 : alphaNRateHalf (ZMod 2) 4 5 = 54 := congr_arg (fun p ↦ p.2.2.2.2.1) hN
  rw [hF1, hF2, hF3, hF4, hF5, hN1, hN2, hN3, hN4, hN5]
  norm_num [Nat.choose]

/-- Exact fundamental random access expectation $\mathbb{E}[\tau_{E_i}(\mathcal{G}_4)] = 403 / 105$
over $\mathbb{F}_2$. -/
theorem randomAccessExpectation_rateHalf_four (i : Fin 4) :
    randomAccessExpectation (rateHalfFamily (ZMod 2) 4) (fundamentalPoint (ZMod 2) i) =
      403 / 105 := by
  rw [randomAccessExpectation_rateHalfFamily_eq (by norm_num) i, deltaRateHalf_four]
  norm_num

/-- For $\mathcal{G}_4$ over $\mathbb{F}_2$, every fundamental point has random access expectation
strictly less than $4$. -/
theorem randomAccessExpectation_rateHalf_four_lt (i : Fin 4) :
    randomAccessExpectation (rateHalfFamily (ZMod 2) 4) (fundamentalPoint (ZMod 2) i) < 4 := by
  rw [randomAccessExpectation_rateHalf_four i]; norm_num

/-- Exact worst-case fundamental random access expectation
$\mathbb{E}[\tau_F(\mathcal{G}_4)] = 403 / 105$ over $\mathbb{F}_2$. -/
theorem maxFundamentalExpectation_rateHalf_four :
    maxFundamentalExpectation (rateHalfFamily (ZMod 2) 4) = 403 / 105 := by
  rw [maxFundamentalExpectation_rateHalfFamily_eq (by norm_num), deltaRateHalf_four]
  norm_num

/-- For $\mathcal{G}_4$ over $\mathbb{F}_2$, the worst-case fundamental random access expectation
is strictly less than $4$. -/
theorem maxFundamentalExpectation_rateHalf_four_lt :
    maxFundamentalExpectation (rateHalfFamily (ZMod 2) 4) < 4 := by
  rw [maxFundamentalExpectation_rateHalf_four]; norm_num

end ExampleFour

section TheoremBB

/-- Integer difference $\beta_N(\mathcal{G}_k, s) - \beta_F(\mathcal{G}_k, s)$ over
$\mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def diffBeta (k s : ℕ) : ℤ :=
  (betaNRateHalf (ZMod 2) k s : ℤ) - (betaFRateHalf (ZMod 2) k s : ℤ)

theorem diffBeta_def (k s : ℕ) :
    diffBeta k s = (betaNRateHalf (ZMod 2) k s : ℤ) - (betaFRateHalf (ZMod 2) k s : ℤ) := by
  rfl

private lemma alpha_sub_eq_diffBeta (k s : ℕ) :
    (alphaFRateHalf (ZMod 2) k s : ℝ) - (alphaNRateHalf (ZMod 2) k s : ℝ) =
      (diffBeta k s : ℝ) := by
  rw [diffBeta_def, betaNRateHalf_def, betaFRateHalf_def,
    Nat.cast_sub (alphaNRateHalf_le_choose s), Nat.cast_sub (alphaFRateHalf_le_choose s)]
  push_cast
  ring

private lemma diffBeta_zero {k : ℕ} (hk : 1 ≤ k) : diffBeta k 0 = 0 := by
  rw [diffBeta_def, betaNRateHalf_def, betaFRateHalf_def,
    alphaNRateHalf_of_pos hk, alphaFRateHalf_of_pos hk, alpha_zero, alpha_zero, sub_self]

/-- For $k = 3$ and all $s \in \mathbb{N}$, $\beta_N(\mathcal{G}_3, s) = \beta_F(\mathcal{G}_3, s)$
over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem diffBeta_three_eq_zero (s : ℕ) : diffBeta 3 s = 0 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · exact diffBeta_zero (by norm_num)
  · rcases eq_or_ne s 1 with rfl | hs1
    · rw [diffBeta_def, betaNRateHalf_s_one (by norm_num), betaFRateHalf_s_one (by norm_num)]
      norm_num
    · rcases eq_or_ne s 2 with rfl | hs2
      · have hb21 : betaFRateHalf (ZMod 2) 2 1 = 3 := by rw [betaFRateHalf_s_one (by norm_num)]
        have hbF32 : betaFRateHalf (ZMod 2) 3 2 = 8 := by
          rw [betaFRateHalf_rec (by norm_num) (by norm_num), hb21]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, chooseSub_def]
          decide
        rw [diffBeta_def, betaNRateHalf_three_two, hbF32, sub_self]
      · rcases eq_or_ne s 3 with rfl | hs3
        · have hbF33 : betaFRateHalf (ZMod 2) 3 3 = 2 := by
            rw [betaFRateHalf_rec (by norm_num) (by norm_num), betaFRateHalf_two_two]
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, chooseSub_def]
            decide
          rw [diffBeta_def, betaNRateHalf_three_three, hbF33, sub_self]
        · rw [diffBeta_def, betaNRateHalf_of_ge (by norm_num) (by omega),
            betaFRateHalf_of_ge (by norm_num) (by omega), sub_self]

/-- Single-step difference recurrence lower bound for all $k \ge 4$ and $s \in \mathbb{N}$ over
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem diffBeta_step_le {k : ℕ} (hk : 4 ≤ k) (s : ℕ) :
    diffBeta (k - 1) (s - 1) +
        ∑ j ∈ Finset.range (s - 3), (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℤ) ≤
      diffBeta k s := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [diffBeta_zero (by omega : 1 ≤ k - 1), diffBeta_zero (by omega : 1 ≤ k)]
  · rcases eq_or_ne s 1 with rfl | hs1
    · simp [diffBeta_zero (by omega : 1 ≤ k - 1), diffBeta_def,
        betaNRateHalf_s_one (by omega : 3 ≤ k), betaFRateHalf_s_one (by omega : 1 < k)]
    · have hs2 : 2 ≤ s := by omega
      have hN : (chooseSub (2 * k) 3 s : ℤ) +
          (betaNRateHalf (ZMod 2) (k - 1) (s - 1) : ℤ) +
          (∑ j ∈ Finset.range s, (chooseSub (2 * k) (2 * j + 5) (s - j - 1) : ℤ)) +
          (∑ j ∈ Finset.range (s - 1), (chooseSub (2 * k) (2 * j + 7) (s - j - 2) : ℤ)) +
          2 * (∑ j ∈ Finset.range (s - 2), (chooseSub (2 * k) (2 * j + 7) (s - j - 3) : ℤ)) +
          (∑ j ∈ Finset.range (s - 3), (chooseSub (2 * k) (2 * j + 7) (s - j - 4) : ℤ)) ≤
          (betaNRateHalf (ZMod 2) k s : ℤ) := by
        exact_mod_cast betaNRateHalf_rec_ge hk hs2
      have hF : (betaFRateHalf (ZMod 2) k s : ℤ) =
          (betaFRateHalf (ZMod 2) (k - 1) (s - 1) : ℤ) +
          (∑ j ∈ Finset.range (s + 1), (chooseSub (2 * k) (2 * j + 3) (s - j) : ℤ)) +
          (if s = k - 1 then (1 : ℤ) else 0) := by
        have hFnat := betaFRateHalf_rec (k := k) (s := s) (by omega) (by omega)
        have hFint : (betaFRateHalf (ZMod 2) k s : ℤ) =
            (betaFRateHalf (ZMod 2) (k - 1) (s - 1) : ℤ) +
            (∑ j ∈ Finset.range (s + 1), (chooseSub (2 * k) (2 * j + 3) (s - j) : ℤ)) +
            ((if s = k - 1 then 1 else 0 : ℕ) : ℤ) := by exact_mod_cast hFnat
        rw [hFint]; split_ifs <;> simp
      have hP := rateHalf_chooseSub_pascal_reduction k s hk
      rw [diffBeta_def, diffBeta_def]
      linarith

/-- Nonnegativity of $\beta_N(\mathcal{G}_k, s) - \beta_F(\mathcal{G}_k, s)$ over
$\mathbb{Z}/2\mathbb{Z}$ for all $k \ge 3$ and $s \in \mathbb{N}$. -/
theorem diffBeta_nonneg {k : ℕ} (hk : 3 ≤ k) (s : ℕ) : 0 ≤ diffBeta k s := by
  induction k, hk using Nat.le_induction generalizing s with
  | base => rw [diffBeta_three_eq_zero]
  | succ k hk ih =>
    have hstep := diffBeta_step_le (k := k + 1) (by omega) s
    have hprev : 0 ≤ diffBeta k (s - 1) := ih (s - 1)
    have hsum : 0 ≤ ∑ j ∈ Finset.range (s - 3),
        (Nat.choose (2 * (k + 1) - 2 * j - 5) (s - j - 2) : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [show k + 1 - 1 = k by omega] at hstep
    linarith

/-- For $k \ge 3$ and all $s \in \mathbb{N}$ over $\mathbb{Z}/2\mathbb{Z}$,
$\beta_F(\mathcal{G}_k, s) \le \beta_N(\mathcal{G}_k, s)$. -/
theorem betaFRateHalf_le_betaNRateHalf {k s : ℕ} (hk : 3 ≤ k) :
    betaFRateHalf (ZMod 2) k s ≤ betaNRateHalf (ZMod 2) k s := by
  have h := diffBeta_nonneg hk s
  rw [diffBeta_def] at h
  omega

/-- For $k \ge 3$ and all $s \in \mathbb{N}$ over $\mathbb{Z}/2\mathbb{Z}$,
$\alpha_N(\mathcal{G}_k, s) \le \alpha_F(\mathcal{G}_k, s)$. -/
theorem alphaNRateHalf_le_alphaFRateHalf {k s : ℕ} (hk : 3 ≤ k) :
    alphaNRateHalf (ZMod 2) k s ≤ alphaFRateHalf (ZMod 2) k s := by
  rw [alphaNRateHalf_eq_choose_sub_beta, alphaFRateHalf_eq_choose_sub_beta]
  exact Nat.sub_le_sub_left (betaFRateHalf_le_betaNRateHalf hk) _

/-- Ten-step unrolled lower bound on `diffBeta k s` for $k \ge 13$ and $s \ge 13$. -/
theorem diffBeta_unroll_ten {k s : ℕ} (hk : 13 ≤ k) (hs : 13 ≤ s) :
    ∑ ℓ ∈ Finset.range 10,
        ((ℓ : ℤ) + 1) * (Nat.choose (2 * k - 2 * ℓ - 5) (s - ℓ - 2) : ℤ) ≤
      diffBeta k s := by
  let f : ℕ → ℤ := fun ℓ ↦ (Nat.choose (2 * k - 2 * ℓ - 5) (s - ℓ - 2) : ℤ)
  have hinv : ∀ m : ℕ, m ≤ 10 →
      (∑ ℓ ∈ Finset.range m, ((ℓ : ℤ) + 1) * f ℓ) +
        (m : ℤ) * (∑ ℓ ∈ Finset.Ico m 10, f ℓ) + diffBeta (k - m) (s - m) ≤
      diffBeta k s := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have ih' := ih (by omega)
      have hstep := diffBeta_step_le (k := k - m) (by omega) (s - m)
      have hsub : Finset.range (10 - m) ⊆ Finset.range (s - m - 3) :=
        Finset.range_mono (by omega)
      have hsum_le :
          ∑ j ∈ Finset.range (10 - m),
            (Nat.choose (2 * (k - m) - 2 * j - 5) (s - m - j - 2) : ℤ) ≤
          ∑ j ∈ Finset.range (s - m - 3),
            (Nat.choose (2 * (k - m) - 2 * j - 5) (s - m - j - 2) : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have hshift :
          ∑ j ∈ Finset.range (10 - m),
            (Nat.choose (2 * (k - m) - 2 * j - 5) (s - m - j - 2) : ℤ) =
          ∑ ℓ ∈ Finset.Ico m 10, f ℓ := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        dsimp [f]
        have h1 : 2 * (k - m) - 2 * j - 5 = 2 * k - 2 * (m + j) - 5 := by omega
        have h2 : s - m - j - 2 = s - (m + j) - 2 := by omega
        rw [h1, h2]
      have hIco : ∑ ℓ ∈ Finset.Ico m 10, f ℓ =
          f m + ∑ ℓ ∈ Finset.Ico (m + 1) 10, f ℓ :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) f
      have hk1 : k - m - 1 = k - (m + 1) := by omega
      have hs1 : s - m - 1 = s - (m + 1) := by omega
      rw [hk1, hs1] at hstep
      rw [hIco] at ih' hshift
      have hcomb :
          (m : ℤ) * (f m + ∑ ℓ ∈ Finset.Ico (m + 1) 10, f ℓ) +
            (f m + ∑ ℓ ∈ Finset.Ico (m + 1) 10, f ℓ) =
          ((m : ℤ) + 1) * f m + ((m : ℤ) + 1) * ∑ ℓ ∈ Finset.Ico (m + 1) 10, f ℓ := by ring
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have h10 := hinv 10 le_rfl
  simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero] at h10
  have hnonneg : 0 ≤ diffBeta (k - 10) (s - 10) := diffBeta_nonneg (by omega) (s - 10)
  linarith

/-- Nonnegativity of the recovery gap $\delta_k$ over $\mathbb{F}_2$ for $k \ge 3$. -/
theorem deltaRateHalf_nonneg {k : ℕ} (hk : 3 ≤ k) : 0 ≤ deltaRateHalf (ZMod 2) k := by
  rw [deltaRateHalf_def]
  refine Finset.sum_nonneg fun s _ ↦ div_nonneg ?_ (Nat.cast_nonneg _)
  have hle : (alphaNRateHalf (ZMod 2) k s : ℝ) ≤ (alphaFRateHalf (ZMod 2) k s : ℝ) := by
    exact_mod_cast alphaNRateHalf_le_alphaFRateHalf hk
  linarith

/-- Trivial upper bound $\delta_k / k \le 2$ over $\mathbb{F}_2$ for $k \ge 3$. -/
theorem deltaRateHalf_div_le_two {k : ℕ} (hk : 3 ≤ k) :
    deltaRateHalf (ZMod 2) k / (k : ℝ) ≤ 2 := by
  have h0 : 0 ≤ randomAccessExpectation (rateHalfFamily (ZMod 2) k)
      (fundamentalPoint (ZMod 2) ⟨0, by omega⟩) :=
    randomAccessExpectation_nonneg _ _
  rw [randomAccessExpectation_rateHalfFamily_eq hk ⟨0, by omega⟩] at h0
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [div_le_iff₀ hkpos]
  linarith

/-- Ten-step unrolled binomial lower bound for $\delta_k$ over $\mathbb{F}_2$ when $k \ge 13$. -/
theorem deltaRateHalf_ge_unroll_ten {k : ℕ} (hk : 13 ≤ k) :
    ∑ ℓ ∈ Finset.range 10, ((ℓ : ℝ) + 1) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
        (Nat.choose (2 * k - 2 * ℓ - 5) (s - ℓ - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) ≤
      deltaRateHalf (ZMod 2) k := by
  rw [deltaRateHalf_def]
  simp_rw [alpha_sub_eq_diffBeta k]
  have hsub : Finset.Icc 13 (2 * k - 3) ⊆ Finset.Icc 1 (2 * k - 3) :=
    Finset.Icc_subset_Icc_left (by norm_num)
  have hdrop :
      ∑ s ∈ Finset.Icc 13 (2 * k - 3), (diffBeta k s : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 (2 * k - 3), (diffBeta k s : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦
      div_nonneg (by exact_mod_cast diffBeta_nonneg (by omega) s) (Nat.cast_nonneg _)
  have hinner :
      ∑ s ∈ Finset.Icc 13 (2 * k - 3),
        (∑ ℓ ∈ Finset.range 10, ((ℓ : ℝ) + 1) *
          ((Nat.choose (2 * k - 2 * ℓ - 5) (s - ℓ - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))) ≤
      ∑ s ∈ Finset.Icc 13 (2 * k - 3), (diffBeta k s : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs13 : 13 ≤ s := (Finset.mem_Icc.mp hs).1
    have hdiff :
        ∑ ℓ ∈ Finset.range 10, ((ℓ : ℝ) + 1) * (Nat.choose (2 * k - 2 * ℓ - 5) (s - ℓ - 2) : ℝ) ≤
          (diffBeta k s : ℝ) := by
      exact_mod_cast diffBeta_unroll_ten hk hs13
    have hdiv := div_le_div_of_nonneg_right hdiff (Nat.cast_nonneg (Nat.choose (2 * k - 1) s))
    simpa only [Finset.sum_div, mul_div_assoc] using hdiv
  have hswap :
      ∑ ℓ ∈ Finset.range 10, ((ℓ : ℝ) + 1) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
          (Nat.choose (2 * k - 2 * ℓ - 5) (s - ℓ - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) =
      ∑ s ∈ Finset.Icc 13 (2 * k - 3),
        ∑ ℓ ∈ Finset.range 10, ((ℓ : ℝ) + 1) *
          ((Nat.choose (2 * k - 2 * ℓ - 5) (s - ℓ - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
  linarith

private noncomputable def unrollEstTen (k : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range 10, ((ℓ : ℝ) + 1) *
    ((1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 2 * ℓ - 5) (s - ℓ - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))

private lemma tendsto_unrollEstTen :
    Filter.Tendsto unrollEstTen Filter.atTop (nhds ((4045443 : ℝ) / 37182145)) := by
  have hterm (ℓ a b : ℕ) (ha : a = 2 * ℓ + 5) (hb : b = ℓ + 2) {c : ℝ}
      (ht : Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
        (Nat.choose (2 * k - a) (s - b) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
        Filter.atTop (nhds c)) :
      Filter.Tendsto (fun k : ℕ ↦ ((ℓ : ℝ) + 1) *
        ((1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
          (Nat.choose (2 * k - 2 * ℓ - 5) (s - ℓ - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ)))
        Filter.atTop (nhds (((ℓ : ℝ) + 1) * c)) := by
    refine (ht.const_mul ((ℓ : ℝ) + 1)).congr fun k ↦ ?_
    subst ha hb; simp only [Nat.sub_sub]
  have h0 := hterm 0 5 2 rfl rfl tendsto_claim_est_zero
  have h1 := hterm 1 7 3 rfl rfl tendsto_claim_est_one
  have h2 := hterm 2 9 4 rfl rfl tendsto_claim_est_two
  have h3 := hterm 3 11 5 rfl rfl tendsto_claim_est_three
  have h4 := hterm 4 13 6 rfl rfl tendsto_claim_est_four
  have h5 := hterm 5 15 7 rfl rfl tendsto_claim_est_five
  have h6 := hterm 6 17 8 rfl rfl tendsto_claim_est_six
  have h7 := hterm 7 19 9 rfl rfl tendsto_claim_est_seven
  have h8 := hterm 8 21 10 rfl rfl tendsto_claim_est_eight
  have h9 := hterm 9 23 11 rfl rfl tendsto_claim_est_nine
  have hsum := (((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9)
  have hconst :
      (((0 : ℕ) : ℝ) + 1) * ((1 : ℝ) / 15) + (((1 : ℕ) : ℝ) + 1) * (1 / 70) +
        (((2 : ℕ) : ℝ) + 1) * (1 / 315) + (((3 : ℕ) : ℝ) + 1) * (1 / 1386) +
        (((4 : ℕ) : ℝ) + 1) * (1 / 6006) + (((5 : ℕ) : ℝ) + 1) * (1 / 25740) +
        (((6 : ℕ) : ℝ) + 1) * (1 / 109395) + (((7 : ℕ) : ℝ) + 1) * (1 / 461890) +
        (((8 : ℕ) : ℝ) + 1) * (1 / 1939938) + (((9 : ℕ) : ℝ) + 1) * (1 / 8112468) =
      (4045443 : ℝ) / 37182145 := by
    linear_combination rateHalf_weighted_constants_sum
  rw [hconst] at hsum
  refine hsum.congr fun k ↦ ?_
  dsimp [unrollEstTen]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [Nat.cast_zero, Nat.cast_ofNat, mul_zero, Nat.sub_zero]

/-- Eventually for large $k$, $\delta_k / k \ge 4045443 / 37182145 - \varepsilon$. -/
theorem eventually_deltaRateHalf_div_ge (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop,
      (4045443 : ℝ) / 37182145 - ε ≤ deltaRateHalf (ZMod 2) k / (k : ℝ) := by
  have hlt := (tendsto_order.1 tendsto_unrollEstTen).1 ((4045443 : ℝ) / 37182145 - ε) (by linarith)
  filter_upwards [Filter.eventually_ge_atTop 13, hlt] with k hk hEst
  have hge := deltaRateHalf_ge_unroll_ten hk
  have hdiv := div_le_div_of_nonneg_right hge (Nat.cast_nonneg k)
  have h1 : unrollEstTen k ≤ deltaRateHalf (ZMod 2) k / (k : ℝ) := by
    refine le_trans ?_ hdiv
    dsimp [unrollEstTen]
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    ring_nf; rfl
  linarith

/-- Asymptotic lower bound $\liminf_{k \to \infty} \delta_k / k \ge 4045443 / 37182145$
for $\mathcal{G}_k$ over $\mathbb{F}_2$. -/
theorem liminf_deltaRateHalf_div_ge :
    (4045443 : ℝ) / 37182145 ≤
      Filter.liminf (fun k : ℕ ↦ deltaRateHalf (ZMod 2) k / (k : ℝ)) Filter.atTop := by
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ deltaRateHalf (ZMod 2) k / (k : ℝ)) := by
    refine Filter.isBoundedUnder_of_eventually_le (a := (2 : ℝ)) ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with k hk
    exact deltaRateHalf_div_le_two hk
  have hcob := hbdd.isCoboundedUnder_flip
  by_contra hlt
  push Not at hlt
  have hε : 0 < ((4045443 : ℝ) / 37182145 -
      Filter.liminf (fun k : ℕ ↦ deltaRateHalf (ZMod 2) k / (k : ℝ)) Filter.atTop) / 2 := by
    linarith
  have hlim := Filter.le_liminf_of_le hcob (eventually_deltaRateHalf_div_ge _ hε)
  linarith

end TheoremBB

section CorollaryAndConjecture

/-- Eventually for large $k$, every fundamental point of $\mathcal{G}_k$ over $\mathbb{F}_2$
has normalized random access expectation at most $70318847 / 74364290 + \varepsilon$. -/
theorem eventually_rateHalf_expectation_div_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop, ∀ i : Fin k,
      randomAccessExpectation (rateHalfFamily (ZMod 2) k) (fundamentalPoint (ZMod 2) i) /
        (k : ℝ) ≤ (70318847 : ℝ) / 74364290 + ε := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_deltaRateHalf_div_ge (2 * ε) (by linarith)] with k hk hdelta i
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [randomAccessExpectation_rateHalfFamily_eq hk i, sub_div, div_self hkpos.ne']
  have hdiv : (deltaRateHalf (ZMod 2) k / 2) / (k : ℝ) =
      (deltaRateHalf (ZMod 2) k / (k : ℝ)) / 2 := by ring
  rw [hdiv, ← rateHalf_upper_bound_const_eq]
  linarith

/-- Eventually for large $k$, the normalized worst-case fundamental random access expectation of
$\mathcal{G}_k$ over $\mathbb{F}_2$ is at most $70318847 / 74364290 + \varepsilon$. -/
theorem eventually_maxFundamentalExpectation_rateHalf_div_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop,
      maxFundamentalExpectation (rateHalfFamily (ZMod 2) k) / (k : ℝ) ≤
        (70318847 : ℝ) / 74364290 + ε := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_rateHalf_expectation_div_le ε hε] with k hk hfor
  rw [maxFundamentalExpectation_rateHalfFamily_eq hk]
  have h0 := hfor ⟨0, by omega⟩
  rw [randomAccessExpectation_rateHalfFamily_eq hk ⟨0, by omega⟩] at h0
  exact h0

/-- Asymptotic upper bound
$\limsup_{k \to \infty} \mathbb{E}[\tau_F(\mathcal{G}_k)] / k \le 70318847 / 74364290$
over $\mathbb{F}_2$. -/
theorem limsup_rateHalf_expectation_div_le :
    Filter.limsup
      (fun k : ℕ ↦ maxFundamentalExpectation (rateHalfFamily (ZMod 2) k) / (k : ℝ))
      Filter.atTop ≤ (70318847 : ℝ) / 74364290 := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ maxFundamentalExpectation (rateHalfFamily (ZMod 2) k) / (k : ℝ)) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := (0 : ℝ)) ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with k hk
    rw [maxFundamentalExpectation_rateHalfFamily_eq hk,
      ← randomAccessExpectation_rateHalfFamily_eq hk ⟨0, by omega⟩]
    exact div_nonneg (randomAccessExpectation_nonneg _ _) (Nat.cast_nonneg k)
  by_contra hgt
  push Not at hgt
  have hε : 0 < (Filter.limsup
      (fun k : ℕ ↦ maxFundamentalExpectation (rateHalfFamily (ZMod 2) k) / (k : ℝ))
      Filter.atTop - (70318847 : ℝ) / 74364290) / 2 := by
    linarith
  have hlim := Filter.limsup_le_of_le hcob
    (eventually_maxFundamentalExpectation_rateHalf_div_le _ hε)
  linarith

/-- Eventually for large $k$, $\mathbb{E}[\tau_F(\mathcal{G}_k)] / k < 9456 / 10000$ over
$\mathbb{F}_2$. -/
theorem eventually_rateHalf_expectation_div_lt_conjecture :
    ∀ᶠ k in Filter.atTop,
      maxFundamentalExpectation (rateHalfFamily (ZMod 2) k) / (k : ℝ) < (9456 : ℝ) / 10000 := by
  have hε : 0 < ((9456 : ℝ) / 10000 - (70318847 : ℝ) / 74364290) / 2 := by
    linarith [rateHalf_upper_bound_const_lt]
  filter_upwards [eventually_maxFundamentalExpectation_rateHalf_div_le _ hε] with k hk
  linarith [rateHalf_upper_bound_const_lt]

/-- Strict asymptotic bound
$\limsup_{k \to \infty} \mathbb{E}[\tau_F(\mathcal{G}_k)] / k < 9456 / 10000$
over $\mathbb{F}_2$. -/
theorem limsup_rateHalf_expectation_div_lt_conjecture :
    Filter.limsup
      (fun k : ℕ ↦ maxFundamentalExpectation (rateHalfFamily (ZMod 2) k) / (k : ℝ))
      Filter.atTop < (9456 : ℝ) / 10000 :=
  limsup_rateHalf_expectation_div_le.trans_lt rateHalf_upper_bound_const_lt

/-- Asymptotic statement of the rate-$1/2$ conjecture over $\mathbb{F}_2$:
$\limsup_{k \to \infty} \mathbb{E}[\tau_F(\mathcal{G}_k)] / k < 0.9456$. -/
def BarLevConjectureAsymptotic : Prop :=
  Filter.limsup
    (fun k : ℕ ↦ maxFundamentalExpectation (rateHalfFamily (ZMod 2) k) / (k : ℝ))
    Filter.atTop < (9456 : ℝ) / 10000

theorem barLevConjectureAsymptotic_def :
    BarLevConjectureAsymptotic ↔
      Filter.limsup
        (fun k : ℕ ↦ maxFundamentalExpectation (rateHalfFamily (ZMod 2) k) / (k : ℝ))
        Filter.atTop < (9456 : ℝ) / 10000 := by
  rfl

/-- Proof of the asymptotic statement of the rate-$1/2$ conjecture over $\mathbb{F}_2$. -/
theorem barLevConjectureAsymptotic_holds : BarLevConjectureAsymptotic :=
  limsup_rateHalf_expectation_div_lt_conjecture

/-- Monotonicity statement of the rate-$1/2$ conjecture on the rate-$1/2$ domain $k \ge 3$: the
normalized worst-case fundamental expectation $\mathbb{E}[\tau_F(\mathcal{G}_k)] / k$ over
$\mathbb{F}_2$ decreases monotonically with $k$. -/
def BarLevConjectureMonotonicity : Prop :=
  AntitoneOn
    (fun k : ℕ ↦ maxFundamentalExpectation (rateHalfFamily (ZMod 2) k) / (k : ℝ))
    {k : ℕ | 3 ≤ k}

theorem barLevConjectureMonotonicity_def :
    BarLevConjectureMonotonicity ↔
      AntitoneOn
        (fun k : ℕ ↦ maxFundamentalExpectation (rateHalfFamily (ZMod 2) k) / (k : ℝ))
        {k : ℕ | 3 ≤ k} := by
  rfl

end CorollaryAndConjecture

end Papers.arxiv_2411_08924

end
