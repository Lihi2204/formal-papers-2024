module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Hardy, "Bounds for Exponential Sums
   With Random Multiplicative Coefficients", arXiv:2401.16256, https://arxiv.org/abs/2401.16256,
   DOI: https://doi.org/10.1093/imrn/rnae234. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Multiplicative.RandomMultiplicative.MomentBound
public import Papers.arxiv_2401_16256.LowerBound.VarianceCovariance

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Moment Lemma and Smooth-Rough Decomposition (`arXiv:2401.16256`, Sections 1.3 & 2.1)

This module formalizes Lemma 1, the smooth/rough decomposition of
`randomTrigPoly` at $N^{6/7}$, and the high-probability cardinality bound for the smooth-filtered
frequency subset $\tilde{\mathcal{A}} \subseteq \mathcal{A}$ in Seth Hardy, *Bounds for exponential
sums with random multiplicative coefficients* (`arXiv:2401.16256`).

## Main declarations

- `Papers.arxiv_2401_16256.divisorTupleCount`, `divisorTupleCount_eq_card`,
  `lemma_expectation_steinhaus`, `lemma_expectation_rademacher`, `lemma_expectation`:
  Lemma 1 (`\label{L:Expectation}`, `main.tex:110-113`).
- `Papers.arxiv_2401_16256.smallPrimesLB`, `steinhausSmoothSeq`, `rademacherSmoothSeq`,
  `smoothTrigPolyLB`, `randomTrigPoly_eq_rough_add_smooth`:
  smooth/rough decomposition at $N^{6/7}$ (`main.tex:178`).
- `Papers.arxiv_2401_16256.tildeFreqSetA`, `probReal_card_tildeFreqSetA_ge`,
  `tendsto_probReal_card_tildeFreqSetA_lt_zero`:
  high-probability bound $|\tilde{\mathcal{A}}| \ge 0.99 |\mathcal{A}|$ (`main.tex:180-185`).

## Source correspondence

`main.tex` (`arXiv:2401.16256`):
- `\label{L:Expectation}` (`main.tex:110-116`): `divisorTupleCount`, `lemma_expectation`.
- Section 2.1 (`main.tex:178-185`): `smoothTrigPolyLB`, `tildeFreqSetA`,
  `probReal_card_tildeFreqSetA_ge`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.RandomMultiplicative Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2401_16256

/-! ### 1. Lemma 1 (`\label{L:Expectation}`, `main.tex:110-113`) -/

/-- Ordered $k$-divisor tuple count $\tau_k(n) = (\zeta^k)(n)$ (`main.tex:112`). -/
noncomputable def divisorTupleCount (k n : ℕ) : ℕ :=
  (ArithmeticFunction.zeta ^ k) n

theorem divisorTupleCount_def (k n : ℕ) :
    divisorTupleCount k n = (ArithmeticFunction.zeta ^ k) n := by rfl

/-- Ordered tuple-cardinality formula $\tau_k(n) = \#\{(b_1, \dots, b_k) \in [1, n]^k :
b_1 \cdots b_k = n\}$ for $n \ge 1$ (`main.tex:112`). -/
theorem divisorTupleCount_eq_card (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    divisorTupleCount k n =
      ((Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter (fun b ↦ ∏ i, b i = n)).card := by
  rw [divisorTupleCount_def, ← PaperLib.ArithmeticFunction.zeta_pow_apply_eq_card_Icc k hn]

/-- **Lemma 1 (Steinhaus case)** (`\label{L:Expectation}`, `main.tex:110-113`). -/
theorem lemma_expectation_steinhaus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {k : ℝ} (hk : 1 ≤ k)
    (N : ℕ) (a : ℕ → ℂ) :
    ∫ ω, ‖∑ n ∈ Finset.Icc 1 N, a n * f n ω‖ ^ (2 * k) ∂P ≤
      (∑ n ∈ Finset.Icc 1 N, (divisorTupleCount (2 * ⌈k⌉₊ - 1) n : ℝ) * ‖a n‖ ^ 2) ^ k := by
  simp_rw [divisorTupleCount_def]; exact hf.integral_norm_sum_rpow_two_mul_le hk N a

/-- **Lemma 1 (Rademacher case)** (`\label{L:Expectation}`, `main.tex:110-113`). -/
theorem lemma_expectation_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P) {k : ℝ} (hk : 1 ≤ k)
    (N : ℕ) (a : ℕ → ℂ) :
    ∫ ω, ‖∑ n ∈ Finset.Icc 1 N, a n * f n ω‖ ^ (2 * k) ∂P ≤
      (∑ n ∈ Finset.Icc 1 N, (divisorTupleCount (2 * ⌈k⌉₊ - 1) n : ℝ) * ‖a n‖ ^ 2) ^ k := by
  simp_rw [divisorTupleCount_def]; exact hf.integral_norm_sum_rpow_two_mul_le hk N a

/-- **Lemma 1** (`\label{L:Expectation}`, `main.tex:110-113`): fractional even moment upper bound
for Rademacher or Steinhaus random multiplicative functions. -/
theorem lemma_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P) {k : ℝ} (hk : 1 ≤ k)
    (N : ℕ) (a : ℕ → ℂ) :
    ∫ ω, ‖∑ n ∈ Finset.Icc 1 N, a n * f n ω‖ ^ (2 * k) ∂P ≤
      (∑ n ∈ Finset.Icc 1 N, (divisorTupleCount (2 * ⌈k⌉₊ - 1) n : ℝ) * ‖a n‖ ^ 2) ^ k :=
  hf.elim (fun h ↦ lemma_expectation_rademacher h hk N a)
    (fun h ↦ lemma_expectation_steinhaus h hk N a)

/-! ### 2. Small primes, deterministic smooth reconstruction, and smooth/rough split -/

/-- Primes $p \in [1, N]$ satisfying $p \le N^{6/7}$ (`main.tex:185`). -/
noncomputable def smallPrimesLB (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ))

theorem smallPrimesLB_def (N : ℕ) :
    smallPrimesLB N =
      (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ)) := by rfl

theorem disjoint_smallPrimesLB_roughPrimesLB (N : ℕ) :
    Disjoint (smallPrimesLB N) (roughPrimesLB N) := by
  rw [smallPrimesLB_def, roughPrimesLB_def, Finset.disjoint_left]
  exact fun p hp₁ hp₂ ↦ not_lt_of_ge (Finset.mem_filter.mp hp₁).2.2 (Finset.mem_filter.mp hp₂).2.2

/-- Deterministic Steinhaus extension of a tuple of prime values on `smallPrimesLB N`. -/
noncomputable def steinhausSmoothSeq {N : ℕ} (u : smallPrimesLB N → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors,
    (if hp : p ∈ smallPrimesLB N then u ⟨p, hp⟩ else 1) ^ (n.factorization p)

theorem steinhausSmoothSeq_def {N : ℕ} (u : smallPrimesLB N → ℂ) (n : ℕ) :
    steinhausSmoothSeq u n =
      if n = 0 then 0
      else ∏ p ∈ n.primeFactors,
        (if hp : p ∈ smallPrimesLB N then u ⟨p, hp⟩ else 1) ^ (n.factorization p) := by rfl

/-- Deterministic Rademacher extension of a tuple of prime values on `smallPrimesLB N`. -/
noncomputable def rademacherSmoothSeq {N : ℕ} (u : smallPrimesLB N → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else if Squarefree n then
    ∏ p ∈ n.primeFactors, (if hp : p ∈ smallPrimesLB N then u ⟨p, hp⟩ else 1)
  else 0

theorem rademacherSmoothSeq_def {N : ℕ} (u : smallPrimesLB N → ℂ) (n : ℕ) :
    rademacherSmoothSeq u n =
      if n = 0 then 0
      else if Squarefree n then
        ∏ p ∈ n.primeFactors, (if hp : p ∈ smallPrimesLB N then u ⟨p, hp⟩ else 1)
      else 0 := by rfl

theorem continuous_steinhausSmoothSeq (N n : ℕ) :
    Continuous (fun u : smallPrimesLB N → ℂ ↦ steinhausSmoothSeq u n) := by
  rw [show (fun u : smallPrimesLB N → ℂ ↦ steinhausSmoothSeq u n) = _ from
    funext fun u ↦ steinhausSmoothSeq_def u n]
  split_ifs
  · exact continuous_const
  · exact continuous_finsetProd _ fun p _ ↦ by split_ifs <;> fun_prop

theorem continuous_rademacherSmoothSeq (N n : ℕ) :
    Continuous (fun u : smallPrimesLB N → ℂ ↦ rademacherSmoothSeq u n) := by
  rw [show (fun u : smallPrimesLB N → ℂ ↦ rademacherSmoothSeq u n) = _ from
    funext fun u ↦ rademacherSmoothSeq_def u n]
  split_ifs
  · exact continuous_const
  · exact continuous_finsetProd _ fun p _ ↦ by split_ifs <;> fun_prop
  · exact continuous_const

theorem norm_steinhausSmoothSeq_eq_one {N : ℕ} {u : smallPrimesLB N → ℂ}
    (hu : ∀ q : smallPrimesLB N, ‖u q‖ = 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖steinhausSmoothSeq u m‖ = 1 := by
  rw [steinhausSmoothSeq_def, ite_eq_right (by omega), norm_prod]
  exact Finset.prod_eq_one fun p _ ↦ by rw [norm_pow]; split_ifs <;> simp [hu]

theorem im_and_norm_rademacherSmoothSeq {N : ℕ} {u : smallPrimesLB N → ℂ}
    (hu : ∀ q : smallPrimesLB N, u q = 1 ∨ u q = -1) {m : ℕ} (hm : 1 ≤ m) :
    (rademacherSmoothSeq u m).im = 0 ∧
      ‖rademacherSmoothSeq u m‖ = if Squarefree m then 1 else 0 := by
  rw [rademacherSmoothSeq_def, ite_eq_right (by omega)]
  by_cases hsq : Squarefree m
  · rw [ite_eq_left hsq, ite_eq_left hsq]
    have hpm : ∀ s : Finset ℕ,
        (∏ p ∈ s, (if hp : p ∈ smallPrimesLB N then u ⟨p, hp⟩ else (1 : ℂ))) = 1 ∨
          (∏ p ∈ s, (if hp : p ∈ smallPrimesLB N then u ⟨p, hp⟩ else (1 : ℂ))) = -1 := by
      intro s; induction s using Finset.induction_on with
      | empty => exact Or.inl (by simp)
      | @insert p s hps ih =>
        rw [Finset.prod_insert hps]
        have hpv : (if hp : p ∈ smallPrimesLB N then u ⟨p, hp⟩ else (1 : ℂ)) = 1 ∨
            (if hp : p ∈ smallPrimesLB N then u ⟨p, hp⟩ else (1 : ℂ)) = -1 := by
          split_ifs with hp
          · exact hu ⟨p, hp⟩
          · exact Or.inl rfl
        rcases hpv with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
    rcases hpm m.primeFactors with h1 | h1 <;> simp [h1]
  · simp [hsq]

private lemma mem_smallPrimesLB_of_primeFactors {N n p : ℕ} (hn : n ∈ Finset.Icc 1 N)
    (hsmooth : (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ)) (hp : p ∈ n.primeFactors) :
    p ∈ smallPrimesLB N := by
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [smallPrimesLB_def]
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le,
    (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp)).trans hnN⟩, hpp,
    (Nat.cast_le.mpr (Nat.le_maxPrimeFac (by omega) hpp (Nat.dvd_of_mem_primeFactors hp))).trans
      hsmooth⟩

theorem steinhausSmoothSeq_eq_of_maxPrimeFac_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {N n : ℕ} (hn : n ∈ Finset.Icc 1 N)
    (hsmooth : (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ)) (ω : Ω) :
    steinhausSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω) n = f n ω := by
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [steinhausSmoothSeq_def, ite_eq_right hn0, hf.eq_prod_primeFactors ω hn0]
  exact Finset.prod_congr rfl fun p hp ↦ by
    rw [dite_eq_left (mem_smallPrimesLB_of_primeFactors hn hsmooth hp)]

theorem rademacherSmoothSeq_eq_of_maxPrimeFac_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P) {N n : ℕ} (hn : n ∈ Finset.Icc 1 N)
    (hsmooth : (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ)) (ω : Ω) :
    rademacherSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω) n = f n ω := by
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [rademacherSmoothSeq_def, ite_eq_right hn0, hf.eq_ite_prod_primeFactors ω hn0]
  split_ifs with hsq
  · exact Finset.prod_congr rfl fun p hp ↦ by
      rw [dite_eq_left (mem_smallPrimesLB_of_primeFactors hn hsmooth hp)]
  · rfl

private lemma lt_rpow_six_seven_of_roughPrime {N p m : ℕ} (hp : p ∈ roughPrimesLB N)
    (hm : m ∈ Finset.Icc 1 (N / p)) :
    m ∈ Finset.Icc 1 N ∧ (m : ℝ) < (N : ℝ) ^ (6 / 7 : ℝ) := by
  rw [roughPrimesLB_def] at hp; rcases Finset.mem_filter.mp hp with ⟨hpI, hpp, hp_gt⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hm_hi⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast ((Finset.mem_Icc.mp hpI).1.trans (Finset.mem_Icc.mp hpI).2)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hmp : (m : ℝ) * (p : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le hpp.pos).mp hm_hi
  have hsplit : (N : ℝ) = (N : ℝ) ^ (1 / 7 : ℝ) * (N : ℝ) ^ (6 / 7 : ℝ) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have hm_lt17 : (m : ℝ) < (N : ℝ) ^ (1 / 7 : ℝ) :=
    lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left hp_gt (Nat.cast_pos.mpr hm1)).trans_le
      (hmp.trans_eq hsplit)) (Real.rpow_nonneg hN_pos.le _)
  exact ⟨Finset.mem_Icc.mpr ⟨hm1, hm_hi.trans (Nat.div_le_self N p)⟩,
    hm_lt17.trans_le (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))⟩

theorem steinhausSmoothSeq_eq_of_roughPrime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {N p m : ℕ} (hp : p ∈ roughPrimesLB N)
    (hm : m ∈ Finset.Icc 1 (N / p)) (ω : Ω) :
    steinhausSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω) m = f m ω :=
  let ⟨hmI, hm_lt⟩ := lt_rpow_six_seven_of_roughPrime hp hm
  steinhausSmoothSeq_eq_of_maxPrimeFac_le hf hmI
    ((Nat.cast_le.mpr Nat.maxPrimeFac_le).trans hm_lt.le) ω

theorem rademacherSmoothSeq_eq_of_roughPrime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P) {N p m : ℕ} (hp : p ∈ roughPrimesLB N)
    (hm : m ∈ Finset.Icc 1 (N / p)) (ω : Ω) :
    rademacherSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω) m = f m ω :=
  let ⟨hmI, hm_lt⟩ := lt_rpow_six_seven_of_roughPrime hp hm
  rademacherSmoothSeq_eq_of_maxPrimeFac_le hf hmI
    ((Nat.cast_le.mpr Nat.maxPrimeFac_le).trans hm_lt.le) ω

/-- Deterministic $N^{6/7}$-smooth trigonometric polynomial associated to a sequence $w$. -/
noncomputable def smoothTrigPolyLBOf (w : ℕ → ℂ) (N : ℕ) (θ : ℝ) : ℂ :=
  ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ)),
      w n * CircleMethod.stdExp ((n : ℝ) * θ)

theorem smoothTrigPolyLBOf_def (w : ℕ → ℂ) (N : ℕ) (θ : ℝ) :
    smoothTrigPolyLBOf w N θ =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ)),
          w n * CircleMethod.stdExp ((n : ℝ) * θ) := by rfl

/-- The $N^{6/7}$-smooth part $\frac{1}{\sqrt{N}} \sum_{1 \le n \le N,\, P(n) \le N^{6/7}}
f(n; \omega) e(n\theta)$ in `main.tex:178`. -/
noncomputable def smoothTrigPolyLB {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (θ : ℝ) : ℂ :=
  smoothTrigPolyLBOf (fun n ↦ f n ω) N θ

theorem smoothTrigPolyLB_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (θ : ℝ) :
    smoothTrigPolyLB f N ω θ =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ)),
          f n ω * CircleMethod.stdExp ((n : ℝ) * θ) := by rfl

theorem smoothTrigPolyLB_eq_of_steinhaus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) (N : ℕ) (ω : Ω) (θ : ℝ) :
    smoothTrigPolyLB f N ω θ =
      smoothTrigPolyLBOf (steinhausSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω)) N θ := by
  rw [smoothTrigPolyLB_def, smoothTrigPolyLBOf_def]; congr 1
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [steinhausSmoothSeq_eq_of_maxPrimeFac_le hf (Finset.mem_filter.mp hn).1
      (Finset.mem_filter.mp hn).2 ω]

theorem smoothTrigPolyLB_eq_of_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P) (N : ℕ) (ω : Ω) (θ : ℝ) :
    smoothTrigPolyLB f N ω θ =
      smoothTrigPolyLBOf (rademacherSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω)) N θ := by
  rw [smoothTrigPolyLB_def, smoothTrigPolyLBOf_def]; congr 1
  exact Finset.sum_congr rfl fun n hn ↦ by
    rw [rademacherSmoothSeq_eq_of_maxPrimeFac_le hf (Finset.mem_filter.mp hn).1
      (Finset.mem_filter.mp hn).2 ω]

private lemma sum_rough_part_eq {N : ℕ} (hN : 1 ≤ N) {g : ℕ → ℂ}
    (hg_mul : ∀ {m p : ℕ}, 1 ≤ m → p.Prime → Nat.Coprime m p → g (m * p) = g m * g p) (θ : ℝ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ ¬ (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ)),
        g n * CircleMethod.stdExp ((n : ℝ) * θ) =
      ∑ p ∈ roughPrimesLB N, g p *
        ∑ m ∈ Finset.Icc 1 (N / p), g m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ) := by
  have h1_le_67 : (1 : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  symm; simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma' (roughPrimesLB N) (fun p ↦ Finset.Icc 1 (N / p))
    (fun p m ↦ g p * (g m * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)))]
  refine Finset.sum_bij (fun (pm : Σ _ : ℕ, ℕ) _ ↦ pm.2 * pm.1) ?_ ?_ ?_ ?_
  · rintro ⟨p, m⟩ hpm
    rcases Finset.mem_sigma.mp hpm with ⟨hpR, hmI⟩
    obtain ⟨_, hm_lt⟩ := lt_rpow_six_seven_of_roughPrime hpR hmI
    rw [roughPrimesLB_def] at hpR; rcases Finset.mem_filter.mp hpR with ⟨_, hpp, hp_gt⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm1, hm_div⟩
    have hm_lt_p : m < p := by exact_mod_cast hm_lt.trans hp_gt
    have hmax : (m * p).maxPrimeFac = p := by
      rw [Nat.maxPrimeFac_mul (Nat.ne_of_gt hm1) hpp.ne_zero, hpp.maxPrimeFac_eq_self]
      exact max_eq_right (Nat.maxPrimeFac_le.trans hm_lt_p.le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hpp.pos,
      (Nat.le_div_iff_mul_le hpp.pos).mp hm_div⟩, by rw [hmax]; exact not_le.mpr hp_gt⟩
  · rintro ⟨p₁, m₁⟩ h₁ ⟨p₂, m₂⟩ h₂ heq; dsimp only at heq
    rcases Finset.mem_sigma.mp h₁ with ⟨hp₁R, hm₁I⟩
    rcases Finset.mem_sigma.mp h₂ with ⟨hp₂R, _⟩
    obtain ⟨_, hm₁_lt⟩ := lt_rpow_six_seven_of_roughPrime hp₁R hm₁I
    rw [roughPrimesLB_def] at hp₁R hp₂R
    have hpp₁ := (Finset.mem_filter.mp hp₁R).2.1; have hpp₂ := (Finset.mem_filter.mp hp₂R).2.1
    have hm₁_lt_p₂ : m₁ < p₂ := by exact_mod_cast hm₁_lt.trans (Finset.mem_filter.mp hp₂R).2.2
    have hndvd : ¬ (p₂ ∣ m₁) := fun hd ↦
      (not_le_of_gt hm₁_lt_p₂) (Nat.le_of_dvd (Finset.mem_Icc.mp hm₁I).1 hd)
    have hp_eq : p₁ = p₂ := ((Nat.dvd_prime hpp₁).mp
      ((hpp₂.dvd_mul.mp ⟨m₂, by linarith⟩).resolve_left hndvd)).resolve_left hpp₂.ne_one |>.symm
    subst hp_eq; exact Sigma.ext rfl (heq_of_eq (Nat.mul_right_cancel hpp₁.pos heq))
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnot⟩
    have hp_gt : (N : ℝ) ^ (6 / 7 : ℝ) < (n.maxPrimeFac : ℝ) := not_le.mp hnot
    have hpp : n.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt
      (Nat.one_lt_maxPrimeFac_iff.mp (by exact_mod_cast h1_le_67.trans_lt hp_gt))
    refine ⟨⟨n.maxPrimeFac, n / n.maxPrimeFac⟩, Finset.mem_sigma.mpr ⟨?_,
      Finset.mem_Icc.mpr ⟨Nat.div_pos Nat.maxPrimeFac_le hpp.pos,
        Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩⟩, Nat.div_mul_cancel Nat.maxPrimeFac_dvd⟩
    rw [roughPrimesLB_def]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le,
      Nat.maxPrimeFac_le.trans (Finset.mem_Icc.mp hnI).2⟩, hpp, hp_gt⟩
  · rintro ⟨p, m⟩ hpm
    rcases Finset.mem_sigma.mp hpm with ⟨hpR, hmI⟩
    obtain ⟨_, hm_lt⟩ := lt_rpow_six_seven_of_roughPrime hpR hmI
    rw [roughPrimesLB_def] at hpR; rcases Finset.mem_filter.mp hpR with ⟨_, hpp, hp_gt⟩
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
    have hm_lt_p : m < p := by exact_mod_cast hm_lt.trans hp_gt
    have hcop : Nat.Coprime m p :=
      (hpp.coprime_iff_not_dvd.mpr fun hd ↦ (not_le_of_gt hm_lt_p) (Nat.le_of_dvd hm1 hd)).symm
    dsimp only; rw [hg_mul hm1 hpp hcop, Nat.cast_mul]; ring

/-- **Smooth/rough decomposition at $N^{6/7}$** (`main.tex:178`) for Rademacher or Steinhaus
random multiplicative functions. -/
theorem randomTrigPoly_eq_rough_add_smooth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P) {N : ℕ} (hN : 4 ≤ N)
    (ω : Ω) (θ : ℝ) :
    randomTrigPoly f N ω θ =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        (∑ p ∈ roughPrimesLB N, f p ω *
          (∑ m ∈ Finset.Icc 1 (N / p), f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ))) +
        smoothTrigPolyLB f N ω θ := by
  have hg_mul : ∀ {m p : ℕ}, 1 ≤ m → p.Prime → Nat.Coprime m p →
      f (m * p) ω = f m ω * f p ω := fun hm hpp hcop ↦
    hf.elim (fun hr ↦ hr.map_mul_of_coprime ω hm hpp.one_le hcop)
      (fun hs ↦ hs.map_mul ω hm hpp.one_le)
  rw [randomTrigPoly_def, smoothTrigPolyLB_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
      (fun n : ℕ ↦ (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ)),
    sum_rough_part_eq (by omega) hg_mul θ, mul_add, add_comm]

theorem randomTrigPoly_eq_rough_add_smooth_steinhaus {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {N : ℕ} (hN : 4 ≤ N) (ω : Ω)
    (θ : ℝ) :
    randomTrigPoly f N ω θ =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        (∑ p ∈ roughPrimesLB N, f p ω *
          (∑ m ∈ Finset.Icc 1 (N / p), f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ))) +
        smoothTrigPolyLB f N ω θ :=
  randomTrigPoly_eq_rough_add_smooth (Or.inr hf) hN ω θ

theorem randomTrigPoly_eq_rough_add_smooth_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P) {N : ℕ} (hN : 4 ≤ N) (ω : Ω)
    (θ : ℝ) :
    randomTrigPoly f N ω θ =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        (∑ p ∈ roughPrimesLB N, f p ω *
          (∑ m ∈ Finset.Icc 1 (N / p), f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ))) +
        smoothTrigPolyLB f N ω θ :=
  randomTrigPoly_eq_rough_add_smooth (Or.inl hf) hN ω θ

/-! ### 3. High-probability event for `tildeFreqSetA` (`main.tex:180-185`) -/

/-- Deterministic filtered frequency subset $\tilde{\mathcal{A}}(w)$ of $\theta \in \mathcal{A}$
where $|\mathrm{smoothTrigPolyLBOf}(w, N, \theta)| < (\log N)^{1/10}$. -/
noncomputable def tildeFreqSetAOf (w : ℕ → ℂ) (N : ℕ) : Finset ℝ :=
  (freqSetA N).filter (fun θ : ℝ ↦
    ‖smoothTrigPolyLBOf w N θ‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ))

theorem tildeFreqSetAOf_def (w : ℕ → ℂ) (N : ℕ) :
    tildeFreqSetAOf w N =
      (freqSetA N).filter (fun θ : ℝ ↦
        ‖smoothTrigPolyLBOf w N θ‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) := by rfl

theorem tildeFreqSetAOf_subset (w : ℕ → ℂ) (N : ℕ) : tildeFreqSetAOf w N ⊆ freqSetA N :=
  Finset.filter_subset _ _

/-- Random filtered frequency subset $\tilde{\mathcal{A}} \subseteq \mathcal{A}$ (`main.tex:181`),
determined entirely by $(f(q))_{q \le N^{6/7}}$. -/
noncomputable def tildeFreqSetA {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) : Finset ℝ :=
  (freqSetA N).filter (fun θ : ℝ ↦
    ‖smoothTrigPolyLB f N ω θ‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ))

theorem tildeFreqSetA_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    tildeFreqSetA f N ω =
      (freqSetA N).filter (fun θ : ℝ ↦
        ‖smoothTrigPolyLB f N ω θ‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) := by rfl

theorem tildeFreqSetA_subset {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    tildeFreqSetA f N ω ⊆ freqSetA N :=
  Finset.filter_subset _ _

theorem tildeFreqSetA_eq_of_steinhaus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) (N : ℕ) (ω : Ω) :
    tildeFreqSetA f N ω =
      tildeFreqSetAOf (steinhausSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω)) N := by
  rw [tildeFreqSetA_def, tildeFreqSetAOf_def]
  congr 1; funext θ; rw [smoothTrigPolyLB_eq_of_steinhaus hf N ω θ]

theorem tildeFreqSetA_eq_of_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P) (N : ℕ) (ω : Ω) :
    tildeFreqSetA f N ω =
      tildeFreqSetAOf (rademacherSmoothSeq (fun q : smallPrimesLB N ↦ f q.1 ω)) N := by
  rw [tildeFreqSetA_def, tildeFreqSetAOf_def]
  congr 1; funext θ; rw [smoothTrigPolyLB_eq_of_rademacher hf N ω θ]

private lemma aemeasurable_and_ae_le_norm_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P) (S : Finset ℕ)
    (c : ℕ → ℂ) (hc : ∀ n ∈ S, ‖c n‖ ≤ 1) :
    AEMeasurable (fun ω ↦ ‖∑ n ∈ S, f n ω * c n‖) P ∧
      ∀ᵐ ω ∂P, ‖∑ n ∈ S, f n ω * c n‖ ≤ (S.card : ℝ) := by
  obtain ⟨hmeas, hbd⟩ : (∀ n, AEMeasurable (f n) P) ∧ (∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ 1) :=
    hf.elim (fun hr ↦ ⟨hr.aemeasurable, hr.ae_norm_le_one⟩)
      (fun hs ↦ ⟨hs.aemeasurable, hs.ae_norm_le_one⟩)
  refine ⟨continuous_norm.measurable.comp_aemeasurable
    (Finset.aemeasurable_fun_sum _ fun n _ ↦ (hmeas n).mul_const _), ?_⟩
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr fun n _ ↦ hbd n] with ω hω
  exact (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul S _ (1 : ℝ) fun n hn ↦ by
    rw [norm_mul]
    exact (mul_le_mul (hω n hn) (hc n hn) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)).trans_eq (by simp [nsmul_eq_mul]))

private lemma integrable_of_aemeasurable_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℝ} (hg : AEMeasurable g P) {C : ℝ}
    (hnn : ∀ ω, 0 ≤ g ω) (hbd : ∀ᵐ ω ∂P, g ω ≤ C) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable C (hbd.mono fun ω hω ↦ by
    rwa [Real.norm_of_nonneg (hnn ω)])

private lemma probReal_gt_le_div_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {t : ℝ} (ht : 0 < t)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P) :
    P.real {ω | t < X ω} ≤ (∫ ω, X ω ∂P) / t := by
  have hE_null : NullMeasurableSet {ω | t < X ω} P :=
    hX_int.aemeasurable.nullMeasurable measurableSet_Ioi
  have hle : ∫ ω, ({ω | t < X ω}).indicator (fun _ ↦ t) ω ∂P ≤ ∫ ω, X ω ∂P :=
    integral_mono ((integrable_const t).indicator₀ hE_null) hX_int fun ω ↦ by
      by_cases hω : t < X ω
      · rw [Set.indicator_of_mem hω]; exact hω.le
      · rw [Set.indicator_of_notMem hω]; exact hX_nn ω
  rw [integral_indicator₀ hE_null, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul] at hle
  rwa [le_div_iff₀ ht]

/-- **High-probability lower bound for $|\tilde{\mathcal{A}}|$** (`main.tex:180-184`):
for $N \ge 2$ with $\mathcal{A} \ne \emptyset$,
$\mathbb{P}(|\tilde{\mathcal{A}}| \ge 0.99 |\mathcal{A}|) \ge 1 - 100 / (\log N)^{1/5}$. -/
theorem probReal_card_tildeFreqSetA_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P)
    {N : ℕ} (hN : 2 ≤ N) (hA : (freqSetA N).Nonempty) :
    1 - 100 / (Real.log (N : ℝ)) ^ (1 / 5 : ℝ) ≤
      P.real {ω | (0.99 : ℝ) * ((freqSetA N).card : ℝ) ≤ ((tildeFreqSetA f N ω).card : ℝ)} := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hL5_pos : 0 < (Real.log (N : ℝ)) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hlog_pos _
  have hcard_pos : (0 : ℝ) < ((freqSetA N).card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  let S_sm := (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ (6 / 7 : ℝ))
  let X : Ω → ℝ := fun ω ↦ ∑ θ ∈ freqSetA N, ‖smoothTrigPolyLB f N ω θ‖ ^ 2
  have hS_card : (S_sm.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [Nat.card_Icc])
  have hθ_mb (θ : ℝ) := aemeasurable_and_ae_le_norm_sum hf S_sm
    (fun n ↦ CircleMethod.stdExp ((n : ℝ) * θ)) (fun _ _ ↦ (CircleMethod.norm_stdExp _).le)
  have hθ_meas (θ : ℝ) : AEMeasurable (fun ω ↦ ‖smoothTrigPolyLB f N ω θ‖) P := by
    rw [show (fun ω ↦ ‖smoothTrigPolyLB f N ω θ‖) = fun ω ↦ (1 / Real.sqrt (N : ℝ)) *
      ‖∑ n ∈ S_sm, f n ω * CircleMethod.stdExp ((n : ℝ) * θ)‖ from funext fun ω ↦ by
        rw [smoothTrigPolyLB_def, norm_mul, Complex.norm_of_nonneg (by positivity)]]
    exact (hθ_mb θ).1.const_mul _
  have hθ_int (θ : ℝ) : Integrable (fun ω ↦ ‖smoothTrigPolyLB f N ω θ‖ ^ 2) P :=
    integrable_of_aemeasurable_ae_le ((continuous_pow 2).measurable.comp_aemeasurable (hθ_meas θ))
      (fun _ ↦ sq_nonneg _) ((hθ_mb θ).2.mono fun ω hω ↦ by
        rw [smoothTrigPolyLB_def, norm_mul, Complex.norm_of_nonneg (by positivity), mul_pow,
          div_pow, one_pow, Real.sq_sqrt hN_pos.le]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hω.trans hS_card) 2)
          (by positivity)).trans_eq (by field_simp [hN_pos.ne']))
  have hθ_exp (θ : ℝ) : ∫ ω, ‖smoothTrigPolyLB f N ω θ‖ ^ 2 ∂P ≤ 1 := by
    have hsum_comm (ω : Ω) :
        ∑ n ∈ S_sm, f n ω * CircleMethod.stdExp ((n : ℝ) * θ) =
          ∑ n ∈ S_sm, CircleMethod.stdExp ((n : ℝ) * θ) * f n ω :=
      Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
    rw [show (fun ω ↦ ‖smoothTrigPolyLB f N ω θ‖ ^ 2) = fun ω ↦ (1 / (N : ℝ)) *
      ‖∑ n ∈ S_sm, CircleMethod.stdExp ((n : ℝ) * θ) * f n ω‖ ^ 2 from funext fun ω ↦ by
        rw [smoothTrigPolyLB_def, hsum_comm ω, norm_mul, Complex.norm_of_nonneg (by positivity),
          mul_pow, div_pow, one_pow, Real.sq_sqrt hN_pos.le], integral_const_mul]
    have hS1 : ∀ n ∈ S_sm, 1 ≤ n := fun n hn ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hparseval : ∫ ω, ‖∑ n ∈ S_sm, CircleMethod.stdExp ((n : ℝ) * θ) * f n ω‖ ^ 2 ∂P ≤
        (N : ℝ) := by
      rcases hf with hrad | hst
      · rw [hrad.integral_norm_sq_sum S_sm hS1]
        exact ((Finset.sum_le_card_nsmul S_sm _ (1 : ℝ) fun n _ ↦ by
          split_ifs <;> simp [CircleMethod.norm_stdExp]).trans_eq (by simp [nsmul_eq_mul])).trans
            hS_card
      · rw [hst.integral_norm_sq_sum S_sm hS1]
        exact ((Finset.sum_le_card_nsmul S_sm _ (1 : ℝ) fun n _ ↦ by
          simp [CircleMethod.norm_stdExp]).trans_eq (by simp [nsmul_eq_mul])).trans hS_card
    exact (mul_le_mul_of_nonneg_left hparseval (by positivity)).trans_eq
      (one_div_mul_cancel hN_pos.ne')
  have hX_int : Integrable X P := integrable_finsetSum _ fun θ _ ↦ hθ_int θ
  have hX_exp : ∫ ω, X ω ∂P ≤ ((freqSetA N).card : ℝ) := by
    rw [integral_finsetSum _ fun θ _ ↦ hθ_int θ]
    exact (Finset.sum_le_card_nsmul _ _ 1 fun θ _ ↦ hθ_exp θ).trans_eq (by simp)
  let G : Set Ω := {ω | (0.99 : ℝ) * ((freqSetA N).card : ℝ) ≤ ((tildeFreqSetA f N ω).card : ℝ)}
  have hcard_meas : AEMeasurable (fun ω ↦ ((tildeFreqSetA f N ω).card : ℝ)) P := by
    rw [show (fun ω ↦ ((tildeFreqSetA f N ω).card : ℝ)) = fun ω ↦
      ∑ θ ∈ freqSetA N, Set.indicator (Set.Iio ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ)))
        (fun _ ↦ (1 : ℝ)) (‖smoothTrigPolyLB f N ω θ‖) from funext fun ω ↦ by
      rw [tildeFreqSetA_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun θ _ ↦ by
        by_cases hlt : ‖smoothTrigPolyLB f N ω θ‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)
        · rw [ite_eq_left hlt, Nat.cast_one, Set.indicator_of_mem hlt]
        · rw [ite_eq_right hlt, Nat.cast_zero, Set.indicator_of_notMem hlt]]
    exact Finset.aemeasurable_fun_sum _ fun θ _ ↦
      (measurable_const.indicator measurableSet_Iio).comp_aemeasurable (hθ_meas θ)
  have hG_null : NullMeasurableSet G P := hcard_meas.nullMeasurable measurableSet_Ici
  have hsub : Gᶜ ⊆ {ω | (0.01 : ℝ) * ((freqSetA N).card : ℝ) *
      (Real.log (N : ℝ)) ^ (1 / 5 : ℝ) < X ω} := fun ω hω ↦ by
    have hlt_card : ((tildeFreqSetA f N ω).card : ℝ) < (0.99 : ℝ) * ((freqSetA N).card : ℝ) :=
      not_le.mp hω
    let bad := (freqSetA N).filter (fun θ : ℝ ↦
      ¬ ‖smoothTrigPolyLB f N ω θ‖ < (Real.log (N : ℝ)) ^ (1 / 10 : ℝ))
    have hpart_nat : (tildeFreqSetA f N ω).card + bad.card = (freqSetA N).card := by
      rw [tildeFreqSetA_def]; exact Finset.card_filter_add_card_filter_not _
    have hpart : ((tildeFreqSetA f N ω).card : ℝ) + (bad.card : ℝ) = ((freqSetA N).card : ℝ) := by
      exact_mod_cast hpart_nat
    have hpt : ∀ θ ∈ bad, (Real.log (N : ℝ)) ^ (1 / 5 : ℝ) ≤ ‖smoothTrigPolyLB f N ω θ‖ ^ 2 :=
      fun θ hθ ↦ by
        have hge := not_lt.mp (Finset.mem_filter.mp hθ).2
        calc (Real.log (N : ℝ)) ^ (1 / 5 : ℝ) = ((Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
          _ ≤ ‖smoothTrigPolyLB f N ω θ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
    have hsum_bad : (bad.card : ℝ) * (Real.log (N : ℝ)) ^ (1 / 5 : ℝ) ≤
        ∑ θ ∈ bad, ‖smoothTrigPolyLB f N ω θ‖ ^ 2 := by
      simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum bad _ _ hpt
    exact (mul_lt_mul_of_pos_right (by linarith : (0.01 : ℝ) * ((freqSetA N).card : ℝ) < bad.card)
      hL5_pos).trans_le (hsum_bad.trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _))
  have hGc_le : P.real Gᶜ ≤ 100 / (Real.log (N : ℝ)) ^ (1 / 5 : ℝ) := by
    refine (measureReal_mono hsub).trans ((probReal_gt_le_div_of_integrable (by positivity)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hX_int).trans ?_)
    exact (div_le_div_of_nonneg_right hX_exp (by positivity)).trans_eq
      (by field_simp [hcard_pos.ne', hL5_pos.ne']; ring)
  change 1 - 100 / (Real.log (N : ℝ)) ^ (1 / 5 : ℝ) ≤ P.real G
  linarith [probReal_compl_eq_one_sub₀ hG_null]

theorem tendsto_probReal_card_tildeFreqSetA_lt_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ}
    (hf : IsRademacherRMF f P ∨ IsSteinhausRMF f P) :
    Tendsto (fun N : ℕ ↦
      1 - P.real {ω | (0.99 : ℝ) * ((freqSetA N).card : ℝ) ≤ ((tildeFreqSetA f N ω).card : ℝ)})
      atTop (nhds 0) := by
  have ht18 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hub : Tendsto (fun N : ℕ ↦ 100 / (Real.log (N : ℝ)) ^ (1 / 5 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero' (Eventually.of_forall fun N ↦ sub_nonneg.mpr
    ((measureReal_mono (μ := P) (Set.subset_univ _)).trans_eq probReal_univ)) ?_ hub
  filter_upwards [eventually_ge_atTop 2, ht18.eventually_ge_atTop 1] with N hN2 h18
  linarith [probReal_card_tildeFreqSetA_ge hf hN2
    (Finset.card_pos.mp (by rw [card_freqSetA]; exact Nat.floor_pos.mpr h18))]

end Papers.arxiv_2401_16256
