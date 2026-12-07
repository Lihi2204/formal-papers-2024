module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Aymone, "On the positivity of some
   weighted partial sums of a random multiplicative function", arXiv:2408.15589 (v3),
   https://arxiv.org/abs/2408.15589, DOI: https://doi.org/10.1007/s00209-025-03842-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Definitions and Basic Properties of Rademacher Random Multiplicative Functions

This module defines Rademacher random multiplicative functions, their weighted partial sums,
tail series, prime Dirichlet series, and the critical truncation scale studied in
`arXiv:2408.15589v3`, and establishes their algebraic, measurability, moment, orthogonality,
and canonical existence properties.

## Main declarations

- `Papers.arxiv_2408_15589.IsRademacherRMF`: predicate characterizing a Rademacher random
  multiplicative function on a measurable space equipped with a measure.
- `Papers.arxiv_2408_15589.partialSum`: weighted partial sum
  `\sum_{1 \le n \le x} f(n) n^{-\sigma}`.
- `Papers.arxiv_2408_15589.tailSum`: weighted tail series `\sum_{n > y} f(n) n^{-\sigma}`.
- `Papers.arxiv_2408_15589.dirichletSeries`: full random Dirichlet series
  `\sum_{n \ge 1} f(n) n^{-\sigma}`.
- `Papers.arxiv_2408_15589.primeDirichletSeries`: prime Dirichlet series
  `\sum_p f(p) p^{-\sigma}`.
- `Papers.arxiv_2408_15589.criticalScale`: critical truncation point
  `x = \exp((\sigma - 1/2)^{-1/\theta})`.
- `Papers.arxiv_2408_15589.canonicalRademacherMeasure` and
  `Papers.arxiv_2408_15589.canonicalRademacherRMF`: explicit product-space construction
  witnessing `IsRademacherRMF`.

## Source correspondence

- `sign_changes_III_revision.tex` (`arXiv:2408.15589v3`), Section 1.1 (Eq. (1), Theorem 1.1) and
  Section 2.1 (`Notation`).
-/

public section

namespace Papers.arxiv_2408_15589

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

section CoreDefinitions

/-- A real-valued stochastic process `f : ℕ → Ω → ℝ` is a *Rademacher random multiplicative
function* with respect to a measure `μ` on `Ω` if `(f p)_{p prime}` are measurable,
`{-1, 1}`-valued, symmetric (`μ {ω | f p ω = 1} = 1 / 2`), mutually independent over primes,
and extended multiplicatively to all natural numbers via `f n = μ(n)^2 ∏_{p ∣ n} f p`. -/
structure IsRademacherRMF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) : Prop where
  /-- Each prime evaluation `f p` is measurable. -/
  prime_measurable : ∀ p : ℕ, p.Prime → Measurable (f p)
  /-- Each prime evaluation takes values in `{-1, 1}`. -/
  prime_sign : ∀ p : ℕ, p.Prime → ∀ ω : Ω, f p ω = 1 ∨ f p ω = -1
  /-- Each prime evaluation equals `1` with probability `1 / 2`. -/
  prime_prob_one : ∀ p : ℕ, p.Prime → μ {ω : Ω | f p ω = 1} = (1 / 2 : ℝ≥0∞)
  /-- The prime evaluations `(f p)_{p prime}` are mutually independent under `μ`. -/
  prime_indep : iIndepFun (fun p : Nat.Primes => f p.1) μ
  /-- Extension to all `n : ℕ` via the squared Möbius function and product over prime factors. -/
  mul_formula : ∀ n : ℕ, ∀ ω : Ω,
    f n ω = (ArithmeticFunction.moebius n : ℝ) ^ 2 * ∏ p ∈ n.primeFactors, f p ω

/-- Weighted partial sum `\sum_{1 \le n \le x} f(n, \omega) n^{-\sigma}`. -/
noncomputable def partialSum {Ω : Type*} (f : ℕ → Ω → ℝ) (σ x : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ω / (n : ℝ) ^ σ

/-- Weighted tail sum `\sum_{n > y} f(n, \omega) n^{-\sigma}` written as an unconditional `tsum`
over `ℕ` (non-degenerate for `\sigma > 1`; for `\sigma \in (1/2, 1]`, the series is only
conditionally convergent a.s. and theorems use `partialSum` with `Filter.Tendsto`). -/
noncomputable def tailSum {Ω : Type*} (f : ℕ → Ω → ℝ) (σ y : ℝ) (ω : Ω) : ℝ :=
  ∑' n : ℕ, if y < (n : ℝ) then f n ω / (n : ℝ) ^ σ else 0

/-- Full random Dirichlet series `\sum_{n \ge 1} f(n, \omega) n^{-\sigma}` written as an
unconditional `tsum` (non-degenerate for `\sigma > 1`; theorems for `\sigma \in (1/2, 1]` use
ordered limits of `partialSum`). -/
noncomputable def dirichletSeries {Ω : Type*} (f : ℕ → Ω → ℝ) (σ : ℝ) (ω : Ω) : ℝ :=
  ∑' n : ℕ, if 1 ≤ n then f n ω / (n : ℝ) ^ σ else 0

/-- Prime random Dirichlet series `\sum_p f(p, \omega) p^{-\sigma}` written as an unconditional
`tsum` over `Nat.Primes` (non-degenerate for `\sigma > 1`; theorems for `\sigma \in (1/2, 1]` use
ordered prime partial sums with `Filter.Tendsto`). -/
noncomputable def primeDirichletSeries {Ω : Type*} (f : ℕ → Ω → ℝ) (σ : ℝ) (ω : Ω) : ℝ :=
  ∑' p : Nat.Primes, f p.1 ω / (p.1 : ℝ) ^ σ

/-- Critical truncation point `x = \exp((\sigma - 1/2)^{-1/\theta})` satisfying
`\log x = (\sigma - 1/2)^{-1/\theta}` for `\sigma > 1/2` and `\theta > 0`. -/
noncomputable def criticalScale (θ σ : ℝ) : ℝ :=
  Real.exp ((σ - 1 / 2) ^ (-(1 / θ)))

lemma partialSum_def {Ω : Type*} (f : ℕ → Ω → ℝ) (σ x : ℝ) (ω : Ω) :
    partialSum f σ x ω = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ω / (n : ℝ) ^ σ := by rfl

lemma tailSum_def {Ω : Type*} (f : ℕ → Ω → ℝ) (σ y : ℝ) (ω : Ω) :
    tailSum f σ y ω = ∑' n : ℕ, if y < (n : ℝ) then f n ω / (n : ℝ) ^ σ else 0 := by rfl

lemma dirichletSeries_def {Ω : Type*} (f : ℕ → Ω → ℝ) (σ : ℝ) (ω : Ω) :
    dirichletSeries f σ ω = ∑' n : ℕ, if 1 ≤ n then f n ω / (n : ℝ) ^ σ else 0 := by rfl

lemma primeDirichletSeries_def {Ω : Type*} (f : ℕ → Ω → ℝ) (σ : ℝ) (ω : Ω) :
    primeDirichletSeries f σ ω = ∑' p : Nat.Primes, f p.1 ω / (p.1 : ℝ) ^ σ := by rfl

lemma criticalScale_def (θ σ : ℝ) :
    criticalScale θ σ = Real.exp ((σ - 1 / 2) ^ (-(1 / θ))) := by rfl

/-- The logarithm of `criticalScale θ σ` equals `(σ - 1/2)^{-1/θ}`. -/
@[simp]
theorem log_criticalScale (θ σ : ℝ) :
    Real.log (criticalScale θ σ) = (σ - 1 / 2) ^ (-(1 / θ)) := by
  simp [criticalScale]

/-- For `σ > 1/2`, `criticalScale θ σ` is strictly greater than `1`. -/
theorem one_lt_criticalScale {θ σ : ℝ} (hσ : 1 / 2 < σ) :
    1 < criticalScale θ σ := by
  rw [criticalScale, Real.one_lt_exp_iff]
  exact Real.rpow_pos_of_pos (sub_pos.mpr hσ) _

/-- For `σ > 1/2`, `1 ≤ criticalScale θ σ`. -/
theorem one_le_criticalScale {θ σ : ℝ} (hσ : 1 / 2 < σ) :
    1 ≤ criticalScale θ σ :=
  (one_lt_criticalScale hσ).le

end CoreDefinitions

section BasicProperties

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ}

/-- At `n = 0`, any Rademacher random multiplicative function vanishes identically. -/
theorem IsRademacherRMF.apply_zero (hf : IsRademacherRMF μ f) (ω : Ω) :
    f 0 ω = 0 := by
  simp [hf.mul_formula 0 ω]

/-- At `n = 1`, any Rademacher random multiplicative function equals `1`. -/
theorem IsRademacherRMF.apply_one (hf : IsRademacherRMF μ f) (ω : Ω) :
    f 1 ω = 1 := by
  simp [hf.mul_formula 1 ω]

/-- At a non-squarefree natural number, `f n ω = 0`. -/
theorem IsRademacherRMF.apply_of_not_squarefree (hf : IsRademacherRMF μ f)
    {n : ℕ} (hn : ¬ Squarefree n) (ω : Ω) :
    f n ω = 0 := by
  rw [hf.mul_formula, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
  simp

/-- At a squarefree natural number, `f n ω = ∏ p ∈ n.primeFactors, f p ω`. -/
theorem IsRademacherRMF.apply_of_squarefree (hf : IsRademacherRMF μ f)
    {n : ℕ} (hn : Squarefree n) (ω : Ω) :
    f n ω = ∏ p ∈ n.primeFactors, f p ω := by
  rw [hf.mul_formula]
  have hμ : |(ArithmeticFunction.moebius n : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hn
  have hsq : (ArithmeticFunction.moebius n : ℝ) ^ 2 = 1 := by
    rw [← sq_abs, hμ, one_pow]
  rw [hsq, one_mul]

/-- At a squarefree natural number, `f n ω` takes values in `{-1, 1}`. -/
theorem IsRademacherRMF.sign_of_squarefree (hf : IsRademacherRMF μ f)
    {n : ℕ} (hn : Squarefree n) (ω : Ω) :
    f n ω = 1 ∨ f n ω = -1 := by
  rw [hf.apply_of_squarefree hn]
  have hprime : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  revert hprime
  refine Finset.induction_on n.primeFactors ?_ ?_
  · intro _; simp
  · intro p s hp ih hprime
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hprime p (Finset.mem_insert_self p s)
    have hps : ∀ q ∈ s, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    rcases hf.prime_sign p hp_prime ω with h1 | h1 <;> rcases ih hps with h2 | h2
    · left; rw [h1, h2, mul_one]
    · right; rw [h1, h2, one_mul]
    · right; rw [h1, h2, mul_one]
    · left; rw [h1, h2]; norm_num

/-- At a squarefree natural number, `f n ω ^ 2 = 1`. -/
theorem IsRademacherRMF.sq_of_squarefree (hf : IsRademacherRMF μ f)
    {n : ℕ} (hn : Squarefree n) (ω : Ω) :
    f n ω ^ 2 = 1 := by
  rcases hf.sign_of_squarefree hn ω with h | h <;> simp [h]

/-- For every `n : ℕ` and `ω : Ω`, `|f n ω| ≤ 1`. -/
theorem IsRademacherRMF.abs_le_one (hf : IsRademacherRMF μ f) (n : ℕ) (ω : Ω) :
    |f n ω| ≤ 1 := by
  by_cases hn : Squarefree n
  · rcases hf.sign_of_squarefree hn ω with h | h <;> simp [h]
  · simp [hf.apply_of_not_squarefree hn ω]

/-- Multiplicativity on coprime natural numbers: `f (m * n) ω = f m ω * f n ω`. -/
theorem IsRademacherRMF.mul_coprime (hf : IsRademacherRMF μ f)
    {m n : ℕ} (hmn : Nat.Coprime m n) (ω : Ω) :
    f (m * n) ω = f m ω * f n ω := by
  by_cases hm0 : m = 0
  · subst hm0; simp [hf.apply_zero]
  by_cases hn0 : n = 0
  · subst hn0; simp [hf.apply_zero]
  rw [hf.mul_formula (m * n), hf.mul_formula m, hf.mul_formula n]
  have hμ : (ArithmeticFunction.moebius (m * n) : ℝ) =
      (ArithmeticFunction.moebius m : ℝ) * (ArithmeticFunction.moebius n : ℝ) := by
    exact_mod_cast ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hmn
  have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm0 hn0
  have hdisj : Disjoint m.primeFactors n.primeFactors :=
    Nat.Coprime.disjoint_primeFactors hmn
  rw [hμ, mul_pow, hpf, Finset.prod_union hdisj]
  ring

/-- Every evaluation `f n` is measurable. -/
theorem IsRademacherRMF.measurable (hf : IsRademacherRMF μ f) (n : ℕ) :
    Measurable (f n) := by
  have h_eq : f n = fun ω => (ArithmeticFunction.moebius n : ℝ) ^ 2 * ∏ p ∈ n.primeFactors, f p ω :=
    funext (hf.mul_formula n)
  rw [h_eq]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_prod n.primeFactors fun p hp => ?_
  exact hf.prime_measurable p (Nat.prime_of_mem_primeFactors hp)

/-- Under a probability measure, each prime evaluation `f p` has law
`TauCeti.Probability.rademacherMeasure`. -/
theorem IsRademacherRMF.hasLaw_prime [IsProbabilityMeasure μ]
    (hf : IsRademacherRMF μ f) {p : ℕ} (hp : p.Prime) :
    HasLaw (f p) TauCeti.Probability.rademacherMeasure μ where
  aemeasurable := (hf.prime_measurable p hp).aemeasurable
  map_eq := by
    classical
    have hm : Measurable (f p) := hf.prime_measurable p hp
    have h_compl : {ω : Ω | f p ω = -1} = {ω : Ω | f p ω = 1}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      rcases hf.prime_sign p hp ω with h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
    have h_pre_one : {ω : Ω | f p ω = 1} = f p ⁻¹' {(1 : ℝ)} := rfl
    have h_neg_one : μ {ω : Ω | f p ω = -1} = (1 / 2 : ℝ≥0∞) := by
      rw [h_compl, h_pre_one, measure_compl (hm (measurableSet_singleton 1)) (measure_ne_top μ _),
        measure_univ, ← h_pre_one, hf.prime_prob_one p hp]
      norm_num
    rw [TauCeti.Probability.rademacherMeasure_eq]
    ext s hs
    rw [Measure.map_apply hm hs, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    let A : Set Ω := if (-1 : ℝ) ∈ s then {ω : Ω | f p ω = -1} else ∅
    let B : Set Ω := if (1 : ℝ) ∈ s then {ω : Ω | f p ω = 1} else ∅
    have hsplit : f p ⁻¹' s = A ∪ B := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, A, B]
      rcases hf.prime_sign p hp ω with h | h <;> by_cases hm1 : (-1 : ℝ) ∈ s <;>
        by_cases hp1 : (1 : ℝ) ∈ s <;> simp [h, hm1, hp1] <;> norm_num at *
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      by_cases hm1 : (-1 : ℝ) ∈ s <;> by_cases hp1 : (1 : ℝ) ∈ s <;>
        simp [A, B, hm1, hp1] at h1 h2
      linarith
    have hmB : MeasurableSet B := by
      by_cases hp1 : (1 : ℝ) ∈ s
      · simp only [B, hp1, ↓reduceIte]
        exact hm (measurableSet_singleton 1)
      · simp only [B, hp1, ↓reduceIte]
        exact MeasurableSet.empty
    rw [hsplit, measure_union hdisj hmB]
    by_cases hm1 : (-1 : ℝ) ∈ s <;> by_cases hp1 : (1 : ℝ) ∈ s <;>
      simp [A, B, hm1, hp1, h_neg_one, hf.prime_prob_one p hp]

/-- Under a probability measure, each `f n` is integrable. -/
theorem IsRademacherRMF.integrable [IsProbabilityMeasure μ]
    (hf : IsRademacherRMF μ f) (n : ℕ) :
    Integrable (f n) μ :=
  Integrable.of_bound (hf.measurable n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hf.abs_le_one n ω)

/-- For distinct primes `p_1, \dots, p_k`, the expectation of `∏ p ∈ S, f p` is `1` if `S = ∅`
and `0` otherwise. -/
theorem IsRademacherRMF.integral_prod_primes [IsProbabilityMeasure μ]
    (hf : IsRademacherRMF μ f) (S : Finset Nat.Primes) :
    ∫ ω, ∏ p ∈ S, f p.1 ω ∂μ = if S = ∅ then 1 else 0 := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro p s hp _
    simp only [Finset.insert_ne_empty, ↓reduceIte]
    have hdisj : Disjoint ({p} : Finset Nat.Primes) s := Finset.disjoint_singleton_left.mpr hp
    have hind_tuple :
        IndepFun (fun ω (i : ({p} : Finset Nat.Primes)) => f i.1.1 ω)
          (fun ω (i : s) => f i.1.1 ω) μ :=
      hf.prime_indep.indepFun_finset {p} s hdisj (fun q => hf.prime_measurable q.1 q.2)
    have hmeas_left : Measurable (fun x : ({p} : Finset Nat.Primes) → ℝ =>
        x ⟨p, Finset.mem_singleton_self p⟩) := measurable_pi_apply _
    have hmeas_right : Measurable (fun x : s → ℝ => ∏ q : s, x q) :=
      Finset.measurable_prod Finset.univ fun q _ => measurable_pi_apply q
    have hind : IndepFun (f p.1) (fun ω => ∏ q ∈ s, f q.1 ω) μ := by
      have hright_eq : (fun ω => ∏ q ∈ s, f q.1 ω) =
          (fun x : s → ℝ => ∏ q : s, x q) ∘ (fun ω (i : s) => f i.1.1 ω) := by
        ext ω
        exact (Finset.prod_coe_sort s (fun q => f q.1 ω)).symm
      rw [hright_eq]
      exact hind_tuple.comp hmeas_left hmeas_right
    have hmeas_s : Measurable (fun ω => ∏ q ∈ s, f q.1 ω) :=
      Finset.measurable_prod s fun q _ => hf.prime_measurable q.1 q.2
    have hprod_eq : (fun ω => ∏ q ∈ insert p s, f q.1 ω) =
        fun ω => f p.1 ω * ∏ q ∈ s, f q.1 ω := by
      ext ω
      exact Finset.prod_insert hp
    rw [hprod_eq,
      hind.integral_fun_mul_eq_mul_integral (hf.prime_measurable p.1 p.2).aestronglyMeasurable
        hmeas_s.aestronglyMeasurable]
    have hmean_p : ∫ ω, f p.1 ω ∂μ = 0 := by
      rw [(hf.hasLaw_prime p.2).integral_eq]
      exact TauCeti.Probability.integral_id_rademacherMeasure
    simp [hmean_p]

/-- Expectation of `f n`: equals `1` if `n = 1` and `0` for all `n ≠ 1`. -/
theorem IsRademacherRMF.integral_eq [IsProbabilityMeasure μ]
    (hf : IsRademacherRMF μ f) (n : ℕ) :
    ∫ ω, f n ω ∂μ = if n = 1 then 1 else 0 := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    simp [hf.apply_one]
  · simp only [hn1, ↓reduceIte]
    by_cases hsq : Squarefree n
    · have h_eq : f n = fun ω => ∏ p ∈ n.primeFactors, f p ω :=
        funext (hf.apply_of_squarefree hsq)
      rw [h_eq]
      let emb : {p : ℕ // p ∈ n.primeFactors} ↪ Nat.Primes :=
        ⟨fun x => ⟨x.1, Nat.prime_of_mem_primeFactors x.2⟩,
         fun x y hxy => Subtype.ext (Subtype.mk.inj hxy)⟩
      let S : Finset Nat.Primes := n.primeFactors.attach.map emb
      have hprod : ∀ ω, ∏ p ∈ n.primeFactors, f p ω = ∏ p ∈ S, f p.1 ω := by
        intro ω
        rw [Finset.prod_map, ← Finset.prod_attach n.primeFactors (fun p => f p ω)]
        rfl
      simp_rw [hprod]
      rw [hf.integral_prod_primes S, ite_eq_right_iff]
      intro hS_empty
      exfalso
      have hpf_empty : n.primeFactors = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp
        have hmem : emb ⟨p, hp⟩ ∈ S := Finset.mem_map_of_mem emb (Finset.mem_attach _ ⟨p, hp⟩)
        rw [hS_empty] at hmem
        exact Finset.notMem_empty _ hmem
      have hn0 : n ≠ 0 := hsq.ne_zero
      have h_le_one : n ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hgt.ne'
        have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hn0⟩
        rw [hpf_empty] at hp_mem
        exact Finset.notMem_empty _ hp_mem
      omega
    · have h_eq : f n = fun _ => 0 := funext (hf.apply_of_not_squarefree hsq)
      rw [h_eq, integral_zero]

/-- Orthogonality in `L^2(μ)`: `∫ ω, f m ω * f n ω ∂μ = if m = n ∧ Squarefree n then 1 else 0`. -/
theorem IsRademacherRMF.integral_mul [IsProbabilityMeasure μ]
    (hf : IsRademacherRMF μ f) (m n : ℕ) :
    ∫ ω, f m ω * f n ω ∂μ = if m = n ∧ Squarefree n then 1 else 0 := by
  classical
  by_cases hmn : m = n
  · subst hmn
    by_cases hsq : Squarefree m
    · simp only [hsq, and_self, ↓reduceIte]
      have h_eq : (fun ω => f m ω * f m ω) = fun _ => 1 := by
        ext ω
        rw [← sq, hf.sq_of_squarefree hsq ω]
      rw [h_eq, integral_const]
      simp
    · simp only [hsq, and_false, ↓reduceIte]
      have h_eq : (fun ω => f m ω * f m ω) = fun _ => 0 := by
        ext ω
        simp [hf.apply_of_not_squarefree hsq ω]
      rw [h_eq, integral_zero]
  · simp only [hmn, false_and, ↓reduceIte]
    by_cases hsqm : Squarefree m
    · by_cases hsqn : Squarefree n
      · let embm : {p : ℕ // p ∈ m.primeFactors} ↪ Nat.Primes :=
          ⟨fun x => ⟨x.1, Nat.prime_of_mem_primeFactors x.2⟩,
           fun x y hxy => Subtype.ext (Subtype.mk.inj hxy)⟩
        let embn : {p : ℕ // p ∈ n.primeFactors} ↪ Nat.Primes :=
          ⟨fun x => ⟨x.1, Nat.prime_of_mem_primeFactors x.2⟩,
           fun x y hxy => Subtype.ext (Subtype.mk.inj hxy)⟩
        let Sm : Finset Nat.Primes := m.primeFactors.attach.map embm
        let Sn : Finset Nat.Primes := n.primeFactors.attach.map embn
        have h_eq : (fun ω => f m ω * f n ω) = fun ω => ∏ p ∈ symmDiff Sm Sn, f p.1 ω := by
          ext ω
          rw [hf.apply_of_squarefree hsqm ω, hf.apply_of_squarefree hsqn ω]
          have hm_prod : ∏ p ∈ m.primeFactors, f p ω = ∏ p ∈ Sm, f p.1 ω := by
            rw [Finset.prod_map, ← Finset.prod_attach m.primeFactors (fun p => f p ω)]
            rfl
          have hn_prod : ∏ p ∈ n.primeFactors, f p ω = ∏ p ∈ Sn, f p.1 ω := by
            rw [Finset.prod_map, ← Finset.prod_attach n.primeFactors (fun p => f p ω)]
            rfl
          rw [hm_prod, hn_prod]
          have h_union : Sm ∪ Sn = symmDiff Sm Sn ∪ (Sm ∩ Sn) := by
            ext x; simp
          have h_disj : Disjoint (symmDiff Sm Sn) (Sm ∩ Sn) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [mem_symmDiff, Finset.mem_inter] at hx1 hx2
            tauto
          calc (∏ p ∈ Sm, f p.1 ω) * (∏ p ∈ Sn, f p.1 ω)
              = (∏ p ∈ Sm ∪ Sn, f p.1 ω) * (∏ p ∈ Sm ∩ Sn, f p.1 ω) :=
                  (Finset.prod_union_inter).symm
            _ = (∏ p ∈ symmDiff Sm Sn, f p.1 ω) *
                  ((∏ p ∈ Sm ∩ Sn, f p.1 ω) * (∏ p ∈ Sm ∩ Sn, f p.1 ω)) := by
                  rw [h_union, Finset.prod_union h_disj, mul_assoc]
            _ = ∏ p ∈ symmDiff Sm Sn, f p.1 ω := by
                  have h_sq_inter :
                      (∏ p ∈ Sm ∩ Sn, f p.1 ω) * (∏ p ∈ Sm ∩ Sn, f p.1 ω) = 1 := by
                    rw [← Finset.prod_mul_distrib]
                    refine Finset.prod_eq_one fun p _ => ?_
                    rw [← sq]
                    exact hf.sq_of_squarefree p.2.squarefree ω
                  rw [h_sq_inter, mul_one]
        rw [h_eq, hf.integral_prod_primes (symmDiff Sm Sn), ite_eq_right_iff]
        intro hsymm
        exfalso
        have hSmSn : Sm = Sn := symmDiff_eq_bot.mp hsymm
        have hpf_eq : m.primeFactors = n.primeFactors := by
          ext p
          simp only [Nat.mem_primeFactors, ne_eq]
          constructor
          · rintro ⟨hp, hdvd, hm0⟩
            have hmem : embm ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩⟩ ∈ Sm :=
              Finset.mem_map_of_mem embm (Finset.mem_attach _ _)
            rw [hSmSn] at hmem
            simp only [Sn, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
              embm, embn] at hmem
            obtain ⟨q, hq_mem, hqp⟩ := hmem
            have hqp_val : q = p := congrArg Subtype.val hqp
            subst hqp_val
            exact Nat.mem_primeFactors.mp hq_mem
          · rintro ⟨hp, hdvd, hn0⟩
            have hmem : embn ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩⟩ ∈ Sn :=
              Finset.mem_map_of_mem embn (Finset.mem_attach _ _)
            rw [← hSmSn] at hmem
            simp only [Sm, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
              embm, embn] at hmem
            obtain ⟨q, hq_mem, hqp⟩ := hmem
            have hqp_val : q = p := congrArg Subtype.val hqp
            subst hqp_val
            exact Nat.mem_primeFactors.mp hq_mem
        apply hmn
        rw [← Nat.prod_primeFactors_of_squarefree hsqm,
            ← Nat.prod_primeFactors_of_squarefree hsqn, hpf_eq]
      · have h_eq : (fun ω => f m ω * f n ω) = fun _ => 0 := by
          ext ω; simp [hf.apply_of_not_squarefree hsqn ω]
        rw [h_eq, integral_zero]
    · have h_eq : (fun ω => f m ω * f n ω) = fun _ => 0 := by
        ext ω; simp [hf.apply_of_not_squarefree hsqm ω]
      rw [h_eq, integral_zero]

end BasicProperties

section CanonicalConstruction

/-- Canonical product sample space `Nat.Primes → ℝ` for Rademacher random multiplicative
functions. -/
abbrev CanonicalRademacherSpace : Type := Nat.Primes → ℝ

/-- Canonical infinite product Rademacher probability measure on `CanonicalRademacherSpace`. -/
@[expose] noncomputable def canonicalRademacherMeasure : Measure CanonicalRademacherSpace :=
  Measure.infinitePi (fun _ : Nat.Primes => TauCeti.Probability.rademacherMeasure)

/-- Canonical Rademacher random multiplicative function on `CanonicalRademacherSpace`,
mapping `n` and `ω` to `μ(n)^2 ∏_{p ∣ n} sign(ω p)`. -/
noncomputable def canonicalRademacherRMF (n : ℕ) (ω : CanonicalRademacherSpace) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) ^ 2 *
    ∏ p ∈ n.primeFactors, if hp : p.Prime then (if ω ⟨p, hp⟩ = 1 then 1 else -1) else 1

/-- Evaluation of `canonicalRademacherRMF` at a prime `p` simplifies to
`if ω ⟨p, hp⟩ = 1 then 1 else -1`. -/
private lemma canonicalRademacherRMF_prime {p : ℕ} (hp : p.Prime)
    (ω : CanonicalRademacherSpace) :
    canonicalRademacherRMF p ω = if ω (⟨p, hp⟩ : Nat.Primes) = 1 then 1 else -1 := by
  have hμ : |(ArithmeticFunction.moebius p : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hp.squarefree
  have hsq : (ArithmeticFunction.moebius p : ℝ) ^ 2 = 1 := by
    rw [← sq_abs, hμ, one_pow]
  simp [canonicalRademacherRMF, hsq, hp]

/-- The canonical construction satisfies `IsRademacherRMF`, establishing that the hypotheses of
Theorem 1.1 are jointly inhabited on a genuine infinite-dimensional probability space. -/
theorem isRademacherRMF_canonical :
    IsRademacherRMF canonicalRademacherMeasure canonicalRademacherRMF where
  prime_measurable p hp := by
    have h_eq : canonicalRademacherRMF p = fun ω : CanonicalRademacherSpace =>
        if ω (⟨p, hp⟩ : Nat.Primes) = 1 then (1 : ℝ) else -1 :=
      funext (canonicalRademacherRMF_prime hp)
    rw [h_eq]
    have hproj : Measurable (fun ω : CanonicalRademacherSpace => ω (⟨p, hp⟩ : Nat.Primes)) :=
      measurable_pi_apply (⟨p, hp⟩ : Nat.Primes)
    exact Measurable.ite (measurableSet_eq_fun hproj measurable_const)
      measurable_const measurable_const
  prime_sign p hp ω := by
    rw [canonicalRademacherRMF_prime hp]
    by_cases h : ω (⟨p, hp⟩ : Nat.Primes) = 1 <;> simp [h]
  prime_prob_one p hp := by
    let q : Nat.Primes := ⟨p, hp⟩
    have h_set : {ω : CanonicalRademacherSpace | canonicalRademacherRMF p ω = 1} =
        {ω : CanonicalRademacherSpace | ω q = 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, canonicalRademacherRMF_prime hp]
      change (if ω q = 1 then (1 : ℝ) else -1) = 1 ↔ ω q = 1
      by_cases h : ω q = 1
      · simp [h]
      · simp [h]; norm_num
    rw [h_set]
    have heval : canonicalRademacherMeasure.map (fun ω : CanonicalRademacherSpace => ω q) =
        TauCeti.Probability.rademacherMeasure :=
      Measure.infinitePi_map_eval
        (μ := fun _ : Nat.Primes => TauCeti.Probability.rademacherMeasure) q
    have h_pre : {ω : CanonicalRademacherSpace | ω q = 1} =
        (fun ω : CanonicalRademacherSpace => ω q) ⁻¹' {(1 : ℝ)} := rfl
    have hproj : Measurable (fun ω : CanonicalRademacherSpace => ω q) := measurable_pi_apply q
    rw [h_pre, ← Measure.map_apply hproj (measurableSet_singleton 1),
      heval, TauCeti.Probability.rademacherMeasure_singleton]
    simp
  prime_indep := by
    have h_eq : (fun p : Nat.Primes => canonicalRademacherRMF p.1) =
        fun (p : Nat.Primes) (ω : CanonicalRademacherSpace) =>
          if ω p = 1 then (1 : ℝ) else -1 := by
      ext p ω
      exact canonicalRademacherRMF_prime p.2 ω
    rw [h_eq]
    refine iIndepFun_infinitePi
      (P := fun _ : Nat.Primes => TauCeti.Probability.rademacherMeasure)
      (X := fun (_ : Nat.Primes) (x : ℝ) => if x = 1 then (1 : ℝ) else -1) fun _ => ?_
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  mul_formula n ω := by
    simp only [canonicalRademacherRMF]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    simp only [hp_prime, ↓reduceDIte]
    exact (canonicalRademacherRMF_prime hp_prime ω).symm

end CanonicalConstruction

end Papers.arxiv_2408_15589
end
