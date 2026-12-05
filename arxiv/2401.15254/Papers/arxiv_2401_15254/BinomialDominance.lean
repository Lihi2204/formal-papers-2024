module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Eugene Ndiaye,
   "Finite Sample Confidence Regions for Linear Regression Parameters Using Arbitrary
   Predictors", arXiv:2401.15254 (v1), https://arxiv.org/abs/2401.15254. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Binomial.Tail

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Binomial Tail Bounds and Poisson–Binomial Stochastic Dominance

This module develops the binomial upper-tail function, the multilinear Poisson–Binomial survival
polynomial, stochastic dominance under marginal lower bounds, and the confidence-level threshold
selection used in finite-sample residual-interval inference, proved in Lean under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2401_15254.binomTail`: the binomial upper-tail sum `S_m(k, b)`.
* `Papers.arxiv_2401_15254.binomTail_def`, `Papers.arxiv_2401_15254.binomTail_zero_left`,
  `Papers.arxiv_2401_15254.binomTail_of_gt`, `Papers.arxiv_2401_15254.binomTail_self`,
  `Papers.arxiv_2401_15254.binomTail_nonneg`, `Papers.arxiv_2401_15254.binomTail_le_one`,
  `Papers.arxiv_2401_15254.binomTail_antitone_left`,
  `Papers.arxiv_2401_15254.binomTail_succ_succ`,
  `Papers.arxiv_2401_15254.binomTail_monotone_right`,
  `Papers.arxiv_2401_15254.binomTail_one_eq`,
  `Papers.arxiv_2401_15254.binomTail_eq_regularizedIncompleteBeta`: algebraic, monotonicity,
  Pascal recurrence, and regularized incomplete beta identities for `binomTail`.
* `Papers.arxiv_2401_15254.poissonBinomSurvival`: multilinear Poisson–Binomial survival
  polynomial.
* `Papers.arxiv_2401_15254.poissonBinomSurvival_zero_left`,
  `Papers.arxiv_2401_15254.poissonBinomSurvival_zero_succ`,
  `Papers.arxiv_2401_15254.poissonBinomSurvival_succ_succ`,
  `Papers.arxiv_2401_15254.poissonBinomSurvival_of_gt`,
  `Papers.arxiv_2401_15254.poissonBinomSurvival_nonneg`,
  `Papers.arxiv_2401_15254.poissonBinomSurvival_le_one`,
  `Papers.arxiv_2401_15254.poissonBinomSurvival_antitone_left`,
  `Papers.arxiv_2401_15254.poissonBinomSurvival_monotone`,
  `Papers.arxiv_2401_15254.poissonBinomSurvival_const`,
  `Papers.arxiv_2401_15254.poissonBinomSurvival_pi_bernoulli_eq`,
  `Papers.arxiv_2401_15254.poissonBinomSurvival_pi_bernoulli`,
  `Papers.arxiv_2401_15254.integral_poissonBinomSurvival_eq`,
  `Papers.arxiv_2401_15254.binomTail_le_integral_poissonBinomSurvival`: monotonicity,
  product-Bernoulli identity, and expectation factorization for independent random variables.
* `Papers.arxiv_2401_15254.kThreshold`, `Papers.arxiv_2401_15254.kThresholdPositive`,
  `Papers.arxiv_2401_15254.kThreshold_def`, `Papers.arxiv_2401_15254.kThresholdPositive_def`,
  `Papers.arxiv_2401_15254.kThreshold_le`,
  `Papers.arxiv_2401_15254.one_sub_le_binomTail_kThreshold`,
  `Papers.arxiv_2401_15254.kThresholdPositive_nonempty_of_le`,
  `Papers.arxiv_2401_15254.kThresholdPositive_eq_kThreshold_of_le`,
  `Papers.arxiv_2401_15254.kThresholdPositive_empty_example`,
  `Papers.arxiv_2401_15254.kThresholdPositive_empty_of_zero`: confidence-level threshold
  definitions, coverage guarantees, equivalence conditions, and empty-set counterexamples.

## Source correspondence

* `binomTail` formalizes $S_{n_{\mathrm{te}}}(k, b)$ in Section 4.2 of Guille-Escuret and Ndiaye
  (`arXiv:2401.15254v1`).
* `poissonBinomSurvival`, `poissonBinomSurvival_pi_bernoulli`, `integral_poissonBinomSurvival_eq`,
  and `binomTail_le_integral_poissonBinomSurvival` formalize the inductive Poisson–Binomial
  dominance argument underlying Theorem 1 / Eq. (8) and Appendix A.2 of `arXiv:2401.15254v1`.
* `kThresholdPositive` formalizes $k_{n_{\mathrm{te}}}(\alpha, b)$ in Eq. (9) of
  `arXiv:2401.15254v1` (Section 4.2) over $[n_{\mathrm{te}}] = \{1, \dots, n_{\mathrm{te}}\}$, while
  `kThreshold` extends the candidate set to $\{0, \dots, n_{\mathrm{te}}\}$.

## Formalization notes

* In Eq. (9) of `arXiv:2401.15254v1` (Section 4.2), the threshold
  $k_{n_{\mathrm{te}}}(\alpha, b) = \max\{k \in [n_{\mathrm{te}}] : S_{n_{\mathrm{te}}}(k, b) \ge
  1 - \alpha\}$ is taken over $[n_{\mathrm{te}}] = \{1, \dots, n_{\mathrm{te}}\}$. When
  $(1 - b)^{n_{\mathrm{te}}} > \alpha$ for $\alpha \in (0, 1)$, we have
  $S_{n_{\mathrm{te}}}(k, b) \le S_{n_{\mathrm{te}}}(1, b) = 1 - (1 - b)^{n_{\mathrm{te}}} <
  1 - \alpha$ for all $k \ge 1$, so the set in Eq. (9) is empty (see
  `kThresholdPositive_empty_example` at $n_{\mathrm{te}} = 3$, $b = 1/2$, $\alpha = 1/10$, and
  `kThresholdPositive_empty_of_zero` at $b = 0$). Including $k = 0$ via `kThreshold` ensures
  nonemptiness for all $\alpha \ge 0$ and agrees with `kThresholdPositive` whenever
  $(1 - b)^{n_{\mathrm{te}}} \le \alpha$ and $n_{\mathrm{te}} \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2401_15254

open Finset MeasureTheory ProbabilityTheory

private lemma convex_comb_mono {a c u₁ u₂ v₁ v₂ : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (huv : u₁ ≤ v₁) :
    (1 - a) * u₁ + a * v₁ ≤ (1 - c) * u₂ + c * v₂ := by
  have h1 : 0 ≤ (1 - c) * (u₂ - u₁) := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu)
  have h2 : 0 ≤ c * (v₂ - v₁) := mul_nonneg (ha.trans hac) (sub_nonneg.mpr hv)
  have h3 : 0 ≤ (c - a) * (v₁ - u₁) := mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr huv)
  have hid : (1 - c) * u₂ + c * v₂ - ((1 - a) * u₁ + a * v₁) =
      (1 - c) * (u₂ - u₁) + c * (v₂ - v₁) + (c - a) * (v₁ - u₁) := by ring
  linarith

private lemma convex_comb_nonneg {a u v : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ (1 - a) * u + a * v :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ha1) hu) (mul_nonneg ha0 hv)

private lemma convex_comb_le_one {a u v : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hu : u ≤ 1) (hv : v ≤ 1) :
    (1 - a) * u + a * v ≤ 1 := by
  have h1 : (1 - a) * u ≤ 1 - a := mul_le_of_le_one_right (sub_nonneg.mpr ha1) hu
  have h2 : a * v ≤ a := mul_le_of_le_one_right ha0 hv
  linarith

/-! ### Binomial Upper-Tail Function -/

/-- The binomial upper-tail survival sum
`S_m(k, b) = ∑ j ∈ [k, m], choose m j * b ^ j * (1 - b) ^ (m - j)`. -/
noncomputable def binomTail (m k : ℕ) (b : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc k m, (m.choose j : ℝ) * b ^ j * (1 - b) ^ (m - j)

/-- Definitional unfolding lemma for `binomTail`. -/
theorem binomTail_def (m k : ℕ) (b : ℝ) :
    binomTail m k b =
      ∑ j ∈ Finset.Icc k m, (m.choose j : ℝ) * b ^ j * (1 - b) ^ (m - j) :=
  rfl

/-- At threshold `k = 0`, the binomial upper tail equals `1`. -/
@[simp]
theorem binomTail_zero_left (m : ℕ) (b : ℝ) :
    binomTail m 0 b = 1 := by
  rw [binomTail_def]
  have hIcc : Finset.Icc 0 m = Finset.range (m + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hIcc]
  have hpow := add_pow b (1 - b) m
  have hsum_eq :
      (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * b ^ j * (1 - b) ^ (m - j)) =
        ∑ j ∈ Finset.range (m + 1), b ^ j * (1 - b) ^ (m - j) * (m.choose j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum_eq, ← hpow, add_sub_cancel, one_pow]

/-- When the threshold `k` exceeds the sample size `m`, `binomTail m k b = 0`. -/
@[simp]
theorem binomTail_of_gt {m k : ℕ} {b : ℝ} (h : m < k) : binomTail m k b = 0 := by
  rw [binomTail_def, Finset.Icc_eq_empty (not_le_of_gt h), Finset.sum_empty]

/-- At threshold `k = m`, `binomTail m m b = b ^ m`. -/
theorem binomTail_self (m : ℕ) (b : ℝ) : binomTail m m b = b ^ m := by
  rw [binomTail_def, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.sub_self, pow_zero, mul_one]

/-- Every binomial upper tail with `b ∈ [0, 1]` is nonnegative. -/
theorem binomTail_nonneg (m k : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ binomTail m k b := by
  rw [binomTail_def]
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 j))
    (pow_nonneg (sub_nonneg.mpr hb1) (m - j))

/-- For `b ∈ [0, 1]`, `binomTail m k b` is antitone in the threshold `k`. -/
theorem binomTail_antitone_left (m : ℕ) {k₁ k₂ : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hk : k₁ ≤ k₂) : binomTail m k₂ b ≤ binomTail m k₁ b := by
  rw [binomTail_def, binomTail_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hk) fun j _ _ => ?_
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 j))
    (pow_nonneg (sub_nonneg.mpr hb1) (m - j))

/-- Every binomial upper tail with `b ∈ [0, 1]` is at most `1`. -/
theorem binomTail_le_one (m k : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    binomTail m k b ≤ 1 :=
  (binomTail_antitone_left m hb0 hb1 (Nat.zero_le k)).trans_eq (binomTail_zero_left m b)

/-- Pascal recurrence for `binomTail` at `(m + 1, k + 1)`. -/
theorem binomTail_succ_succ (m k : ℕ) (b : ℝ) :
    binomTail (m + 1) (k + 1) b =
      (1 - b) * binomTail m (k + 1) b + b * binomTail m k b := by
  rcases lt_or_ge m k with hmk | hkm
  · rw [binomTail_of_gt (by omega), binomTail_of_gt (by omega), binomTail_of_gt hmk,
      mul_zero, mul_zero, add_zero]
  · rw [binomTail_def, binomTail_def, binomTail_def]
    have hIcc_succ : Finset.Icc (k + 1) (m + 1) = (Finset.Icc k m).image (· + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro ⟨hj1, hj2⟩
        refine ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
        omega
    rw [hIcc_succ, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    have hsplit :
        (∑ i ∈ Finset.Icc k m,
          (((m + 1).choose (i + 1) : ℝ) * b ^ (i + 1) * (1 - b) ^ (m + 1 - (i + 1)))) =
          (∑ i ∈ Finset.Icc k m,
            (m.choose (i + 1) : ℝ) * b ^ (i + 1) * (1 - b) ^ (m - i)) +
          ∑ i ∈ Finset.Icc k m,
            b * ((m.choose i : ℝ) * b ^ i * (1 - b) ^ (m - i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      have hsub : m + 1 - (i + 1) = m - i := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsplit, ← Finset.mul_sum]
    congr 1
    rw [← Finset.insert_right_Ico hkm, Finset.sum_insert Finset.right_notMem_Ico,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, zero_add]
    have hIco_succ : (Finset.Ico k m).image (· + 1) = Finset.Icc (k + 1) m := by
      ext j
      simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_Icc]
      constructor
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
        omega
      · intro ⟨hj1, hj2⟩
        exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
    rw [← hIco_succ, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := (Finset.mem_Ico.mp hi).2
    have hsub : m - i = (m - (i + 1)) + 1 := by omega
    rw [hsub, pow_succ]
    ring

/-- For fixed `m` and `k`, `binomTail m k b` is monotone in `b ∈ [0, 1]`. -/
theorem binomTail_monotone_right (m k : ℕ) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂)
    (hb₂ : b₂ ≤ 1) : binomTail m k b₁ ≤ binomTail m k b₂ := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [binomTail_zero_left 0 b₁, binomTail_zero_left 0 b₂]
    | succ k =>
      rw [binomTail_of_gt (Nat.zero_lt_succ k), binomTail_of_gt (Nat.zero_lt_succ k)]
  | succ m ih =>
    cases k with
    | zero =>
      rw [binomTail_zero_left (m + 1) b₁, binomTail_zero_left (m + 1) b₂]
    | succ k =>
      rw [binomTail_succ_succ, binomTail_succ_succ]
      exact convex_comb_mono hb₁ hb hb₂ (ih (k + 1)) (ih k)
        (binomTail_antitone_left m hb₁ (hb.trans hb₂) (Nat.le_succ k))

/-- Closed-form expression for `binomTail m 1 b` when `1 ≤ m`. -/
theorem binomTail_one_eq {m : ℕ} (hm : 1 ≤ m) (b : ℝ) :
    binomTail m 1 b = 1 - (1 - b) ^ m := by
  cases m with
  | zero => omega
  | succ n =>
    have hfull := binomTail_zero_left (n + 1) b
    rw [binomTail_def] at hfull ⊢
    have hsplit : Finset.Icc 0 (n + 1) = insert 0 (Finset.Icc 1 (n + 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 (n + 1) := by
      simp only [Finset.mem_Icc, not_and]
      omega
    rw [hsplit, Finset.sum_insert hnot, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
      one_mul, Nat.sub_zero] at hfull
    linarith

/-- Bridge between `binomTail` and `TauCeti.regularizedIncompleteBeta` for `p : unitInterval`. -/
theorem binomTail_eq_regularizedIncompleteBeta (m k : ℕ) (p : unitInterval) :
    binomTail m k (p : ℝ) = TauCeti.regularizedIncompleteBeta k ((m : ℝ) - k + 1) (p : ℝ) :=
  TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta (m := k) (n := m) p

/-! ### Multilinear Poisson–Binomial Survival Polynomial -/

/-- Multilinear Poisson–Binomial survival polynomial: for independent Bernoulli trials with
success probabilities `p 0, ..., p (m - 1)`, `poissonBinomSurvival m k p` equals the probability
that at least `k` trials succeed. -/
noncomputable def poissonBinomSurvival : (m : ℕ) → ℕ → (Fin m → ℝ) → ℝ
  | 0, 0, _ => 1
  | 0, _ + 1, _ => 0
  | _ + 1, 0, _ => 1
  | m + 1, k + 1, p =>
    (1 - p (Fin.last m)) * poissonBinomSurvival m (k + 1) (fun i => p i.castSucc) +
      p (Fin.last m) * poissonBinomSurvival m k (fun i => p i.castSucc)

/-- At threshold `k = 0`, `poissonBinomSurvival m 0 p = 1`. -/
@[simp]
theorem poissonBinomSurvival_zero_left (m : ℕ) (p : Fin m → ℝ) :
    poissonBinomSurvival m 0 p = 1 := by
  cases m <;> rfl

/-- When `m = 0` and the threshold is `k + 1`, `poissonBinomSurvival 0 (k + 1) p = 0`. -/
@[simp]
theorem poissonBinomSurvival_zero_succ (k : ℕ) (p : Fin 0 → ℝ) :
    poissonBinomSurvival 0 (k + 1) p = 0 :=
  rfl

/-- Recursive step for `poissonBinomSurvival` at `(m + 1, k + 1)`. -/
theorem poissonBinomSurvival_succ_succ (m k : ℕ) (p : Fin (m + 1) → ℝ) :
    poissonBinomSurvival (m + 1) (k + 1) p =
      (1 - p (Fin.last m)) * poissonBinomSurvival m (k + 1) (fun i => p i.castSucc) +
        p (Fin.last m) * poissonBinomSurvival m k (fun i => p i.castSucc) :=
  rfl

/-- When the threshold `k` exceeds `m`, `poissonBinomSurvival m k p = 0`. -/
@[simp]
theorem poissonBinomSurvival_of_gt {m k : ℕ} {p : Fin m → ℝ} (h : m < k) :
    poissonBinomSurvival m k p = 0 := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [poissonBinomSurvival_succ_succ, ih (by omega), ih (by omega), mul_zero, mul_zero,
        add_zero]

/-- For `p` taking values in `[0, 1]`, `poissonBinomSurvival m k p` is nonnegative. -/
theorem poissonBinomSurvival_nonneg (m k : ℕ) {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ poissonBinomSurvival m k p := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [poissonBinomSurvival_succ_succ]
      exact convex_comb_nonneg (hp (Fin.last m)).1 (hp (Fin.last m)).2
        (ih (k + 1) fun i => hp i.castSucc) (ih k fun i => hp i.castSucc)

/-- For `p` taking values in `[0, 1]`, `poissonBinomSurvival m k p` is antitone in `k`. -/
theorem poissonBinomSurvival_antitone_left (m : ℕ) {k₁ k₂ : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hk : k₁ ≤ k₂) :
    poissonBinomSurvival m k₂ p ≤ poissonBinomSurvival m k₁ p := by
  induction m generalizing k₁ k₂ with
  | zero =>
    cases k₁ with
    | zero =>
      cases k₂ <;> simp
    | succ k₁ =>
      cases k₂ with
      | zero => omega
      | succ _ => simp
  | succ m ih =>
    cases k₁ with
    | zero =>
      rw [poissonBinomSurvival_zero_left]
      cases k₂ with
      | zero => simp
      | succ k₂ =>
        rw [poissonBinomSurvival_succ_succ]
        have h1 : poissonBinomSurvival m (k₂ + 1) (fun i => p i.castSucc) ≤ 1 :=
          (ih (fun i => hp i.castSucc) (Nat.zero_le (k₂ + 1))).trans_eq
            (poissonBinomSurvival_zero_left m _)
        have h2 : poissonBinomSurvival m k₂ (fun i => p i.castSucc) ≤ 1 :=
          (ih (fun i => hp i.castSucc) (Nat.zero_le k₂)).trans_eq
            (poissonBinomSurvival_zero_left m _)
        exact convex_comb_le_one (hp (Fin.last m)).1 (hp (Fin.last m)).2 h1 h2
    | succ k₁ =>
      cases k₂ with
      | zero => omega
      | succ k₂' =>
        rw [poissonBinomSurvival_succ_succ, poissonBinomSurvival_succ_succ]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (ih (fun i => hp i.castSucc) (by omega))
            (sub_nonneg.mpr (hp (Fin.last m)).2))
          (mul_le_mul_of_nonneg_left (ih (fun i => hp i.castSucc) (by omega))
            (hp (Fin.last m)).1)

/-- For `p` taking values in `[0, 1]`, `poissonBinomSurvival m k p ≤ 1`. -/
theorem poissonBinomSurvival_le_one (m k : ℕ) {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    poissonBinomSurvival m k p ≤ 1 :=
  (poissonBinomSurvival_antitone_left m hp (Nat.zero_le k)).trans_eq
    (poissonBinomSurvival_zero_left m p)

/-- Coordinatewise monotonicity of `poissonBinomSurvival m k` on `[0, 1] ^ m`. -/
theorem poissonBinomSurvival_monotone (m k : ℕ) {p q : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hpq : ∀ i, p i ≤ q i) :
    poissonBinomSurvival m k p ≤ poissonBinomSurvival m k q := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [poissonBinomSurvival_succ_succ, poissonBinomSurvival_succ_succ]
      exact convex_comb_mono (hp (Fin.last m)).1 (hpq (Fin.last m)) (hq (Fin.last m)).2
        (ih (k + 1) (fun i => hp i.castSucc) (fun i => hq i.castSucc) (fun i => hpq i.castSucc))
        (ih k (fun i => hp i.castSucc) (fun i => hq i.castSucc) (fun i => hpq i.castSucc))
        (poissonBinomSurvival_antitone_left m (fun i => hp i.castSucc) (Nat.le_succ k))

/-- On constant probability vectors `fun _ => b`, `poissonBinomSurvival` reduces to `binomTail`. -/
theorem poissonBinomSurvival_const (m k : ℕ) (b : ℝ) :
    poissonBinomSurvival m k (fun _ => b) = binomTail m k b := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [binomTail_def]
    | succ k => simp
  | succ m ih =>
    cases k with
    | zero =>
      rw [poissonBinomSurvival_zero_left, binomTail_zero_left (m + 1) b]
    | succ k =>
      rw [poissonBinomSurvival_succ_succ, ih (k + 1), ih k, binomTail_succ_succ]

private lemma measurable_poissonBinomSurvival (m k : ℕ) :
    Measurable (poissonBinomSurvival m k) := by
  induction m generalizing k with
  | zero =>
    cases k <;> exact measurable_const
  | succ m ih =>
    cases k with
    | zero => exact measurable_const
    | succ k =>
      have hcast : Measurable (fun p : Fin (m + 1) → ℝ => fun i : Fin m => p i.castSucc) :=
        Measurable.of_eval fun i => measurable_pi_apply i.castSucc
      exact Measurable.add
        ((measurable_const.sub (measurable_pi_apply (Fin.last m))).mul ((ih (k + 1)).comp hcast))
        ((measurable_pi_apply (Fin.last m)).mul ((ih k).comp hcast))

private lemma integral_pi_poissonBinomSurvival {α : Type*} [MeasurableSpace α]
    (m k : ℕ) (ν : Fin m → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (g : Fin m → α → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_mem : ∀ i x, 0 ≤ g i x ∧ g i x ≤ 1) :
    ∫ x : Fin m → α, poissonBinomSurvival m k (fun i => g i (x i)) ∂(Measure.pi ν) =
      poissonBinomSurvival m k (fun i => ∫ x, g i x ∂(ν i)) := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      set ν' : Fin m → Measure α := fun i => ν i.castSucc
      set g' : Fin m → α → ℝ := fun i => g i.castSucc
      have hmp := (measurePreserving_piFinSuccAbove ν (Fin.last m)).symm
      rw [← hmp.integral_comp']
      have hν' : (fun j : Fin m => ν ((Fin.last m).succAbove j)) = ν' :=
        funext fun j => by rw [Fin.succAbove_last]
      rw [hν']
      let Φ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m)).symm
      have hsimp :
          (fun z : α × (Fin m → α) =>
            poissonBinomSurvival (m + 1) (k + 1) (fun i => g i (Φ z i))) =
            fun z : α × (Fin m → α) =>
              (1 - g (Fin.last m) z.1) *
                poissonBinomSurvival m (k + 1) (fun i => g' i (z.2 i)) +
              g (Fin.last m) z.1 *
                poissonBinomSurvival m k (fun i => g' i (z.2 i)) := by
        ext ⟨y, f⟩
        rw [poissonBinomSurvival_succ_succ]
        have hlast : Φ (y, f) (Fin.last m) = y := by
          simp [Φ, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hcast : ∀ i : Fin m, Φ (y, f) i.castSucc = f i := by
          intro i
          simp [Φ, MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp_rw [hlast, hcast, g']
      rw [hsimp]
      have hg'_meas : ∀ i, Measurable (g' i) := fun i => hg_meas i.castSucc
      have hg'_mem : ∀ i x, 0 ≤ g' i x ∧ g' i x ≤ 1 := fun i x => hg_mem i.castSucc x
      have hmeas_last : Measurable (g (Fin.last m)) := hg_meas (Fin.last m)
      have hmeas_surv : ∀ r : ℕ, Measurable (fun f : Fin m → α =>
          poissonBinomSurvival m r (fun i => g' i (f i))) := fun r =>
        (measurable_poissonBinomSurvival m r).comp
          (Measurable.of_eval fun i => (hg'_meas i).comp (measurable_pi_apply i))
      have hint1 : Integrable (fun z : α × (Fin m → α) =>
          (1 - g (Fin.last m) z.1) *
            poissonBinomSurvival m (k + 1) (fun i => g' i (z.2 i)))
          ((ν (Fin.last m)).prod (Measure.pi ν')) := by
        refine Integrable.of_bound
          (((measurable_const.sub hmeas_last).comp measurable_fst).mul
            ((hmeas_surv (k + 1)).comp measurable_snd)).aestronglyMeasurable 1
          (ae_of_all _ fun ⟨y, f⟩ => ?_)
        have ha0 := (hg_mem (Fin.last m) y).1
        have ha1 := (hg_mem (Fin.last m) y).2
        have hb0 := poissonBinomSurvival_nonneg m (k + 1) (fun i => hg'_mem i (f i))
        have hb1 := poissonBinomSurvival_le_one m (k + 1) (fun i => hg'_mem i (f i))
        rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr ha1) hb0)]
        exact (mul_le_of_le_one_left hb0 (by linarith)).trans hb1
      have hint2 : Integrable (fun z : α × (Fin m → α) =>
          g (Fin.last m) z.1 * poissonBinomSurvival m k (fun i => g' i (z.2 i)))
          ((ν (Fin.last m)).prod (Measure.pi ν')) := by
        refine Integrable.of_bound
          ((hmeas_last.comp measurable_fst).mul
            ((hmeas_surv k).comp measurable_snd)).aestronglyMeasurable 1
          (ae_of_all _ fun ⟨y, f⟩ => ?_)
        have ha0 := (hg_mem (Fin.last m) y).1
        have ha1 := (hg_mem (Fin.last m) y).2
        have hb0 := poissonBinomSurvival_nonneg m k (fun i => hg'_mem i (f i))
        have hb1 := poissonBinomSurvival_le_one m k (fun i => hg'_mem i (f i))
        rw [Real.norm_of_nonneg (mul_nonneg ha0 hb0)]
        exact (mul_le_of_le_one_left hb0 ha1).trans hb1
      rw [integral_add hint1 hint2,
        integral_prod_mul (fun y : α => 1 - g (Fin.last m) y)
          (fun f : Fin m → α => poissonBinomSurvival m (k + 1) (fun i => g' i (f i))),
        integral_prod_mul (fun y : α => g (Fin.last m) y)
          (fun f : Fin m → α => poissonBinomSurvival m k (fun i => g' i (f i)))]
      have hint_last : Integrable (g (Fin.last m)) (ν (Fin.last m)) :=
        Integrable.of_bound hmeas_last.aestronglyMeasurable 1
          (ae_of_all _ fun y => by
            rw [Real.norm_of_nonneg (hg_mem (Fin.last m) y).1]
            exact (hg_mem (Fin.last m) y).2)
      rw [integral_sub (integrable_const 1) hint_last, integral_const, probReal_univ, one_smul]
      have ih1 := ih (k + 1) ν' g' hg'_meas hg'_mem
      have ih2 := ih k ν' g' hg'_meas hg'_mem
      simp only [ν', g'] at ih1 ih2
      rw [ih1, ih2, poissonBinomSurvival_succ_succ]

/-- Expectation of `poissonBinomSurvival` applied to bounded measurable functions of mutually
independent random variables factors as `poissonBinomSurvival` of the marginal expectations. -/
theorem integral_poissonBinomSurvival_eq
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {m : ℕ} (k : ℕ) {X : Fin m → Ω → α}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    {g : Fin m → α → ℝ} (hg_meas : ∀ i, Measurable (g i))
    (hg_mem : ∀ i x, 0 ≤ g i x ∧ g i x ≤ 1) :
    ∫ ω, poissonBinomSurvival m k (fun i => g i (X i ω)) ∂P =
      poissonBinomSurvival m k (fun i => ∫ ω, g i (X i ω) ∂P) := by
  have hP_prob : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have hpi : P.map (fun ω i => X i ω) = Measure.pi (fun i => P.map (X i)) :=
    hX_indep.map_fun_eq_pi_map fun i => (hX_meas i).aemeasurable
  have hF_meas : Measurable (fun x : Fin m → α =>
      poissonBinomSurvival m k (fun i => g i (x i))) :=
    (measurable_poissonBinomSurvival m k).comp
      (Measurable.of_eval fun i => (hg_meas i).comp (measurable_pi_apply i))
  have hX_tuple : Measurable (fun ω i => X i ω) := Measurable.of_eval hX_meas
  change ∫ ω, (fun x : Fin m → α => poissonBinomSurvival m k (fun i => g i (x i)))
    (fun i => X i ω) ∂P = _
  rw [← integral_map hX_tuple.aemeasurable hF_meas.aestronglyMeasurable, hpi,
    integral_pi_poissonBinomSurvival m k (fun i => P.map (X i)) g hg_meas hg_mem]
  congr 1 with i
  rw [integral_map (hX_meas i).aemeasurable (hg_meas i).aestronglyMeasurable]

/-- Binomial stochastic dominance: if `X` is a family of mutually independent random variables and
each marginal expectation `∫ ω, g i (X i ω) ∂P` is at least `b ∈ [0, 1]`, then the expectation of
`poissonBinomSurvival m k (fun i => g i (X i ω))` is at least `binomTail m k b`. -/
theorem binomTail_le_integral_poissonBinomSurvival
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {m : ℕ} (k : ℕ) {X : Fin m → Ω → α}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    {g : Fin m → α → ℝ} (hg_meas : ∀ i, Measurable (g i))
    (hg_mem : ∀ i x, 0 ≤ g i x ∧ g i x ≤ 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hb_le : ∀ i, b ≤ ∫ ω, g i (X i ω) ∂P) :
    binomTail m k b ≤ ∫ ω, poissonBinomSurvival m k (fun i => g i (X i ω)) ∂P := by
  have hP_prob : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  rw [integral_poissonBinomSurvival_eq k hX_indep hX_meas hg_meas hg_mem,
    ← poissonBinomSurvival_const m k b]
  refine poissonBinomSurvival_monotone m k (fun _ => ⟨hb0, hb1⟩) (fun i => ⟨?_, ?_⟩) hb_le
  · exact hb0.trans (hb_le i)
  · have hint : Integrable (fun ω => g i (X i ω)) P :=
      Integrable.of_bound ((hg_meas i).comp (hX_meas i)).aestronglyMeasurable 1
        (ae_of_all P fun ω => by
          rw [Real.norm_of_nonneg (hg_mem i (X i ω)).1]
          exact (hg_mem i (X i ω)).2)
    have hle : ∫ ω, g i (X i ω) ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
      integral_mono_ae hint (integrable_const 1) (ae_of_all P fun ω => (hg_mem i (X i ω)).2)
    simpa using hle

section BernoulliPi

attribute [local instance] Classical.propDecidable

private lemma poissonBinomSurvival_indicator_eq (m k : ℕ) (P : Fin m → Prop) :
    poissonBinomSurvival m k (fun i => if P i then (1 : ℝ) else 0) =
      if k ≤ #{i : Fin m | P i} then 1 else 0 := by
  induction m generalizing k with
  | zero =>
    have hcard : #{i : Fin 0 | P i} = 0 := by simp
    rw [hcard]
    cases k with
    | zero => simp
    | succ k => simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [poissonBinomSurvival_succ_succ, ih (k + 1) (fun i => P i.castSucc),
        ih k (fun i => P i.castSucc)]
      have hcard :
          #{i : Fin (m + 1) | P i} =
            #{i : Fin m | P i.castSucc} + if P (Fin.last m) then 1 else 0 := by
        simp only [Finset.card_filter, Fin.sum_univ_castSucc]
      rw [hcard]
      by_cases hlast : P (Fin.last m)
      · simp [hlast]
      · simp [hlast]

/-- Exact product-Bernoulli identity: on `(Fin m → ℝ, Measure.pi μ)`, `poissonBinomSurvival` at
the marginal probabilities `(μ i).real (B i)` equals the probability that at least `k`
coordinates fall in `B i`. -/
theorem poissonBinomSurvival_pi_bernoulli_eq
    {m : ℕ} (k : ℕ) (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {B : Fin m → Set ℝ} (hB : ∀ i, MeasurableSet (B i)) :
    poissonBinomSurvival m k (fun i => (μ i).real (B i)) =
      (Measure.pi μ).real {e : Fin m → ℝ | k ≤ #{i : Fin m | e i ∈ B i}} := by
  let g : Fin m → ℝ → ℝ := fun i x => (B i).indicator (fun _ => (1 : ℝ)) x
  have hg_meas : ∀ i, Measurable (g i) := fun i => measurable_one.indicator (hB i)
  have hg_mem : ∀ i x, 0 ≤ g i x ∧ g i x ≤ 1 := by
    intro i x
    by_cases hx : x ∈ B i <;> simp [g, hx]
  have hint := integral_pi_poissonBinomSurvival m k μ g hg_meas hg_mem
  have hmarg : (fun i => ∫ x, g i x ∂(μ i)) = fun i => (μ i).real (B i) := by
    ext i
    exact integral_indicator_one (hB i)
  rw [hmarg] at hint
  rw [← hint]
  have hset : {e : Fin m → ℝ | k ≤ #{i : Fin m | e i ∈ B i}} =
      (fun e : Fin m → ℝ => poissonBinomSurvival m k (fun i => g i (e i))) ⁻¹' {1} := by
    ext e
    have hind : (fun i => g i (e i)) = fun i => if e i ∈ B i then (1 : ℝ) else 0 := by
      ext i
      by_cases h : e i ∈ B i <;> simp [g, h]
    rw [Set.mem_preimage, Set.mem_singleton_iff, hind, poissonBinomSurvival_indicator_eq]
    by_cases hk : k ≤ #{i : Fin m | e i ∈ B i} <;> simp [hk]
  have hmeas_fn : Measurable (fun e : Fin m → ℝ =>
      poissonBinomSurvival m k (fun i => g i (e i))) :=
    (measurable_poissonBinomSurvival m k).comp
      (Measurable.of_eval fun i => (hg_meas i).comp (measurable_pi_apply i))
  have hmeas_set : MeasurableSet {e : Fin m → ℝ | k ≤ #{i : Fin m | e i ∈ B i}} := by
    rw [hset]
    exact (measurableSet_singleton 1).preimage hmeas_fn
  rw [← integral_indicator_one hmeas_set]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  have hind : (fun i => g i (e i)) = fun i => if e i ∈ B i then (1 : ℝ) else 0 := by
    ext i
    by_cases h : e i ∈ B i <;> simp [g, h]
  dsimp only
  rw [hind, poissonBinomSurvival_indicator_eq]
  by_cases hk : k ≤ #{i : Fin m | e i ∈ B i} <;> simp [hk]

/-- Product-Bernoulli survival bound on `Measure.pi μ`. -/
theorem poissonBinomSurvival_pi_bernoulli
    {m : ℕ} (k : ℕ) (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {B : Fin m → Set ℝ} (hB : ∀ i, MeasurableSet (B i)) :
    poissonBinomSurvival m k (fun i => (μ i).real (B i)) ≤
      (Measure.pi μ).real {e : Fin m → ℝ | k ≤ #{i : Fin m | e i ∈ B i}} :=
  (poissonBinomSurvival_pi_bernoulli_eq k μ hB).le

end BernoulliPi

/-! ### Confidence Level Thresholds and Empty-Set Counterexamples -/

/-- Largest integer `k ∈ {0, ..., n}` with `1 - α ≤ binomTail n k b`. -/
noncomputable def kThreshold (n : ℕ) (α b : ℝ) : ℕ :=
  sSup {k : ℕ | k ≤ n ∧ 1 - α ≤ binomTail n k b}

/-- Largest positive integer `k ∈ {1, ..., n}` with `1 - α ≤ binomTail n k b`, returning `0`
when the candidate set is empty. -/
noncomputable def kThresholdPositive (n : ℕ) (α b : ℝ) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ 1 - α ≤ binomTail n k b}

/-- Definitional unfolding lemma for `kThreshold`. -/
theorem kThreshold_def (n : ℕ) (α b : ℝ) :
    kThreshold n α b = sSup {k : ℕ | k ≤ n ∧ 1 - α ≤ binomTail n k b} :=
  rfl

/-- Definitional unfolding lemma for `kThresholdPositive`. -/
theorem kThresholdPositive_def (n : ℕ) (α b : ℝ) :
    kThresholdPositive n α b = sSup {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ 1 - α ≤ binomTail n k b} :=
  rfl

/-- `kThreshold n α b` is always at most `n`. -/
theorem kThreshold_le (n : ℕ) (α b : ℝ) : kThreshold n α b ≤ n := by
  rw [kThreshold_def]
  exact csSup_le' fun _ hk => hk.1

/-- For `0 ≤ α` and any `b : ℝ`, `kThreshold n α b` achieves coverage at least `1 - α`. -/
theorem one_sub_le_binomTail_kThreshold (n : ℕ) {α : ℝ} (hα : 0 ≤ α) (b : ℝ) :
    1 - α ≤ binomTail n (kThreshold n α b) b := by
  let S : Set ℕ := {k : ℕ | k ≤ n ∧ 1 - α ≤ binomTail n k b}
  have h0 : 0 ∈ S := by
    refine ⟨Nat.zero_le n, ?_⟩
    rw [binomTail_zero_left n b]
    linarith
  have hbdd : BddAbove S := ⟨n, fun _ hk => hk.1⟩
  exact (Nat.sSup_mem ⟨0, h0⟩ hbdd).2

/-- When `1 ≤ n` and `(1 - b) ^ n ≤ α`, the positive threshold set
`{k | 1 ≤ k ∧ k ≤ n ∧ 1 - α ≤ binomTail n k b}` is nonempty. -/
theorem kThresholdPositive_nonempty_of_le {n : ℕ} (hn : 1 ≤ n) {α b : ℝ}
    (hα : (1 - b) ^ n ≤ α) :
    {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ 1 - α ≤ binomTail n k b}.Nonempty := by
  refine ⟨1, le_rfl, hn, ?_⟩
  rw [binomTail_one_eq hn b]
  linarith

/-- When `1 ≤ n` and `(1 - b) ^ n ≤ α`, `kThresholdPositive` agrees with `kThreshold`. -/
theorem kThresholdPositive_eq_kThreshold_of_le {n : ℕ} (hn : 1 ≤ n) {α b : ℝ}
    (hα : (1 - b) ^ n ≤ α) :
    kThresholdPositive n α b = kThreshold n α b := by
  let S : Set ℕ := {k : ℕ | k ≤ n ∧ 1 - α ≤ binomTail n k b}
  let Spos : Set ℕ := {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ 1 - α ≤ binomTail n k b}
  have hSpos : Spos.Nonempty := kThresholdPositive_nonempty_of_le hn hα
  have hS : S.Nonempty := ⟨hSpos.some, (hSpos.some_mem).2⟩
  have hbddS : BddAbove S := ⟨n, fun _ hk => hk.1⟩
  have hbddSpos : BddAbove Spos := ⟨n, fun _ hk => hk.2.1⟩
  rw [kThresholdPositive_def, kThreshold_def]
  refine le_antisymm (csSup_le_csSup hbddS hSpos fun _ hk => hk.2) ?_
  refine csSup_le hS fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Nat.zero_le _
  · exact le_csSup hbddSpos ⟨hkpos, hk⟩

/-- Counterexample showing that the positive-index threshold set can be empty for valid parameters
`n = 3`, `b = 1 / 2`, `α = 1 / 10`. -/
theorem kThresholdPositive_empty_example :
    {k : ℕ | 1 ≤ k ∧ k ≤ 3 ∧ 1 - (1 / 10 : ℝ) ≤ binomTail 3 k (1 / 2)} = ∅ := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  intro hk1 _
  have h1 : binomTail 3 k (1 / 2) ≤ binomTail 3 1 (1 / 2) :=
    binomTail_antitone_left 3 (by norm_num) (by norm_num) hk1
  have h2 : binomTail 3 1 (1 / 2) = 1 - (1 - (1 / 2 : ℝ)) ^ 3 :=
    binomTail_one_eq (by omega) (1 / 2)
  linarith

/-- At `b = 0`, the positive-index threshold set is empty for all `n ≥ 1` and `α ∈ (0, 1)`. -/
theorem kThresholdPositive_empty_of_zero (n : ℕ) (hn : 1 ≤ n) (α : ℝ) :
    0 < α → α < 1 → {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ 1 - α ≤ binomTail n k 0} = ∅ := by
  intro _ hα1
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  intro hk1 _
  have h1 : binomTail n k 0 ≤ binomTail n 1 0 :=
    binomTail_antitone_left n (by norm_num) (by norm_num) hk1
  have h2 : binomTail n 1 0 = 1 - (1 - (0 : ℝ)) ^ n :=
    binomTail_one_eq hn 0
  rw [sub_zero, one_pow, sub_self] at h2
  linarith

end Papers.arxiv_2401_15254
