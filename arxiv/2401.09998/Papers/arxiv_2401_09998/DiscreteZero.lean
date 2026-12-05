module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, and Yuan Tan,
   "On the anti-concentration functions of some familiar families of distributions",
   arXiv:2401.09998 (2024-01-18), https://arxiv.org/abs/2401.09998.
   Original paper copyright (c) 2024 Ze-Chun Hu, Renming Song, and Yuan Tan, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2401_09998.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Vanishing Anti-Concentration Functions of Discrete Distribution Families

Vanishing anti-concentration functions for the binomial, Poisson, negative binomial, and
hypergeometric distribution families studied in Ze-Chun Hu, Renming Song, and Yuan Tan, *On the
anti-concentration functions of some familiar families of distributions* (`arXiv:2401.09998`,
staged at `main.tex`, dated `2024-01-18`).

## Main declarations

- `Papers.arxiv_2401_09998.antiConcFun_binomialMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_binomial`: vanishing of the anti-concentration function of
  binomial distributions `Bin(ℝ, n, p)` with `0 < n` and `0 < p ≤ 1` for `y > 0`.
- `Papers.arxiv_2401_09998.antiConcFun_poissonMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_poisson`: vanishing of the anti-concentration function of
  Poisson distributions `Po(ℝ, r)` with `0 < r` for `y > 0`.
- `Papers.arxiv_2401_09998.antiConcFun_negativeBinomialMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_negativeBinomial`: vanishing of the anti-concentration
  function of negative binomial distributions with shape `0 < r` and `0 < p ≤ 1` for `y > 0`.
- `Papers.arxiv_2401_09998.antiConcFun_hypergeometricMeasure`,
  `Papers.arxiv_2401_09998.antiConcFun_hypergeometric`: vanishing of the anti-concentration function
  of hypergeometric distributions with positive parameters `M, N, n` (`M ≤ N`, `n ≤ N`) for
  `y > 0`.

## Source correspondence

- `main.tex`, Sections 3.1–3.4 (`lines 357-466`):
  - Section 3.1 (`\label{thmbin}`): `antiConcFun_binomialMeasure`, `antiConcFun_binomial`.
  - Section 3.2 (`\label{thmpoi2}`): `antiConcFun_poissonMeasure`, `antiConcFun_poisson`.
  - Section 3.3 (`\label{thmneg}`): `antiConcFun_negativeBinomialMeasure`,
    `antiConcFun_negativeBinomial`.
  - Section 3.4 (`\label{thmhyper}`): `antiConcFun_hypergeometricMeasure`,
    `antiConcFun_hypergeometric`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2401_09998

/-! ### Helper Lemma for Singleton Containment -/

private lemma antiConcProb_map_natCast_le_one_sub_singleton (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (a : ℕ) (y : ℝ)
    (hlow : ∫ x, x ∂μ.map (Nat.cast : ℕ → ℝ) - y * √Var[id; μ.map (Nat.cast : ℕ → ℝ)] < a)
    (hhigh : (a : ℝ) <
      ∫ x, x ∂μ.map (Nat.cast : ℕ → ℝ) + y * √Var[id; μ.map (Nat.cast : ℕ → ℝ)]) :
    antiConcProb (μ.map (Nat.cast : ℕ → ℝ)) id y ≤ 1 - μ.real {a} := by
  set ν := μ.map (Nat.cast : ℕ → ℝ)
  set m := ∫ x, x ∂ν
  set r := y * √Var[id; ν]
  have hle : 1 - ν.real (Ioo (m - r) (m + r)) ≤ 1 - μ.real {a} := by
    refine sub_le_sub_left ?_ 1
    have ha : μ.real {a} ≤ ν.real {(a : ℝ)} := by
      rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton (a : ℝ))]
      refine measureReal_mono ?_
      intro k hk
      simp_all
    have hmem : (a : ℝ) ∈ Ioo (m - r) (m + r) := ⟨hlow, hhigh⟩
    exact ha.trans (measureReal_mono (singleton_subset_iff.mpr hmem))
  rw [antiConcProb_eq_one_sub_measureReal_Ioo ν y]
  simpa [ν, m, r] using hle

/-! ### Binomial Distribution -/

section Binomial

private lemma binomial_seq_param (k : ℕ) :
    (0 : ℝ) < 1 / ((k : ℝ) + 2) ∧ 1 / ((k : ℝ) + 2) ≤ 1 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
  exact ⟨one_div_pos.mpr (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

private def binomialSeq (k : ℕ) : {p : unitInterval // 0 < (p : ℝ)} :=
  ⟨⟨1 / ((k : ℝ) + 2), (binomial_seq_param k).1.le, (binomial_seq_param k).2⟩,
    (binomial_seq_param k).1⟩

private lemma tendsto_binomialSeq_coe :
    Tendsto (fun k : ℕ ↦ ((binomialSeq k).1 : ℝ)) atTop (𝓝 0) := by
  have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa [binomialSeq] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden

/-- The anti-concentration function of the canonical family of binomial distributions `Bin(ℝ, n, p)`
with `0 < n` and `0 < p ≤ 1` vanishes for every `y > 0`. -/
theorem antiConcFun_binomialMeasure {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    antiConcFun (fun p : {p : unitInterval // 0 < (p : ℝ)} ↦ Bin(ℝ, n, p.1))
      (fun _ ↦ id) y = 0 := by
  have hbound :
      ∀ᶠ k : ℕ in atTop,
        antiConcProb Bin(ℝ, n, (binomialSeq k).1) id y ≤
          1 - (1 - ((binomialSeq k).1 : ℝ)) ^ n := by
    have hev : ∀ᶠ k : ℕ in atTop,
        ((binomialSeq k).1 : ℝ) < y ^ 2 / ((n : ℝ) + y ^ 2) := by
      have hpos : 0 < y ^ 2 / ((n : ℝ) + y ^ 2) := by positivity
      exact tendsto_binomialSeq_coe.eventually_lt_const hpos
    filter_upwards [hev] with k hk
    set p : unitInterval := (binomialSeq k).1
    have hppos : 0 < (p : ℝ) := (binomialSeq k).2
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    have hmean : ∫ x, x ∂Bin(ℝ, n, p) = (p : ℝ) * n :=
      integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, n, p)))
    have hvar : Var[id; Bin(ℝ, n, p)] = (p : ℝ) * (1 - p) * n :=
      variance_id_map_cast_binomial n p
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlow : ∫ x, x ∂Bin(ℝ, n, p) - y * √Var[id; Bin(ℝ, n, p)] < 0 := by
      rw [hmean, hvar]
      have hsq : ((p : ℝ) * n) ^ 2 < (y * √((p : ℝ) * (1 - p) * n)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hlt : (p : ℝ) * ((n : ℝ) + y ^ 2) < y ^ 2 := by
          have hden : 0 < (n : ℝ) + y ^ 2 := by positivity
          exact (lt_div_iff₀ hden).mp hk
        nlinarith [mul_pos hppos hnpos]
      nlinarith [mul_nonneg hy.le (Real.sqrt_nonneg ((p : ℝ) * (1 - p) * n))]
    have hhigh : 0 < ∫ x, x ∂Bin(ℝ, n, p) + y * √Var[id; Bin(ℝ, n, p)] := by
      rw [hmean, hvar]
      positivity
    calc
      antiConcProb Bin(ℝ, n, p) id y ≤ 1 - Bin(n, p).real {0} :=
        antiConcProb_map_natCast_le_one_sub_zero Bin(n, p) y hlow hhigh
      _ = 1 - (1 - (p : ℝ)) ^ n := by rw [binomial_real_zero]
  have hlim : Tendsto (fun k : ℕ ↦ 1 - (1 - ((binomialSeq k).1 : ℝ)) ^ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 - ((binomialSeq k).1 : ℝ)) ^ n) atTop (𝓝 ((1 - 0) ^ n)) :=
      ((tendsto_const_nhds.sub tendsto_binomialSeq_coe).pow n)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  exact antiConcFun_eq_zero_of_le_tendsto _ _ y hbound hlim

/-- The anti-concentration function of any family of binomial random variables `Bin(ℝ, n, p)`
with `0 < n` and `0 < p ≤ 1` vanishes for every `y > 0`. -/
theorem antiConcFun_binomial {n : ℕ} (hn : 0 < n)
    {Ω : {p : unitInterval // 0 < (p : ℝ)} → Type*} [∀ p, MeasurableSpace (Ω p)]
    (P : ∀ p, Measure (Ω p)) (B : ∀ p, Ω p → ℝ)
    (hB : ∀ p, HasLaw (B p) Bin(ℝ, n, p.1) (P p)) {y : ℝ} (hy : 0 < y) :
    antiConcFun P B y = 0 := by
  rw [antiConcFun_congr_law hB, antiConcFun_binomialMeasure hn hy]

end Binomial

/-! ### Poisson Distribution -/

section Poisson

private def poissonSeq (k : ℕ) : {r : ℝ≥0 // 0 < r} :=
  ⟨1 / ((k : ℝ≥0) + 1), one_div_pos.mpr (by positivity)⟩

private lemma tendsto_poissonSeq_coe :
    Tendsto (fun k : ℕ ↦ ((poissonSeq k).1 : ℝ)) atTop (𝓝 0) := by
  have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa [poissonSeq] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden

/-- The anti-concentration function of the canonical family of positive-rate Poisson distributions
`Po(ℝ, r)` vanishes for every `y > 0`. -/
theorem antiConcFun_poissonMeasure {y : ℝ} (hy : 0 < y) :
    antiConcFun (fun r : {r : ℝ≥0 // 0 < r} ↦ Po(ℝ, r.1)) (fun _ ↦ id) y = 0 := by
  have hbound :
      ∀ᶠ k : ℕ in atTop,
        antiConcProb Po(ℝ, (poissonSeq k).1) id y ≤
          1 - Real.exp (-((poissonSeq k).1 : ℝ)) := by
    have hev : ∀ᶠ k : ℕ in atTop, ((poissonSeq k).1 : ℝ) < y ^ 2 :=
      tendsto_poissonSeq_coe.eventually_lt_const (sq_pos_of_pos hy)
    filter_upwards [hev] with k hk
    set r : ℝ≥0 := (poissonSeq k).1
    have hrpos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (poissonSeq k).2
    have hlow : ∫ x, x ∂Po(ℝ, r) - y * √Var[id; Po(ℝ, r)] < 0 := by
      rw [integral_id_map_cast_poissonMeasure, variance_id_map_cast_poissonMeasure]
      have hsq : (r : ℝ) ^ 2 < (y * √(r : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrpos.le]
        nlinarith
      nlinarith [mul_nonneg hy.le (Real.sqrt_nonneg (r : ℝ))]
    have hhigh : 0 < ∫ x, x ∂Po(ℝ, r) + y * √Var[id; Po(ℝ, r)] := by
      rw [integral_id_map_cast_poissonMeasure, variance_id_map_cast_poissonMeasure]
      positivity
    calc
      antiConcProb Po(ℝ, r) id y ≤ 1 - Po(r).real {0} :=
        antiConcProb_map_natCast_le_one_sub_zero Po(r) y hlow hhigh
      _ = 1 - Real.exp (-(r : ℝ)) := by rw [poissonMeasure_real_singleton_zero]
  have hlim : Tendsto (fun k : ℕ ↦ 1 - Real.exp (-((poissonSeq k).1 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ Real.exp (-((poissonSeq k).1 : ℝ))) atTop (𝓝 (Real.exp (-0))) :=
      (Real.continuous_exp.tendsto (-0)).comp tendsto_poissonSeq_coe.neg
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  exact antiConcFun_eq_zero_of_le_tendsto _ _ y hbound hlim

/-- The anti-concentration function of any family of positive-rate Poisson random variables
`Po(ℝ, r)` vanishes for every `y > 0`. -/
theorem antiConcFun_poisson {Ω : {r : ℝ≥0 // 0 < r} → Type*}
    [∀ r, MeasurableSpace (Ω r)] (P : ∀ r, Measure (Ω r)) (N : ∀ r, Ω r → ℝ)
    (hN : ∀ r, HasLaw (N r) Po(ℝ, r.1) (P r)) {y : ℝ} (hy : 0 < y) :
    antiConcFun P N y = 0 := by
  rw [antiConcFun_congr_law hN, antiConcFun_poissonMeasure hy]

end Poisson

/-! ### Negative Binomial Distribution -/

section NegativeBinomial

private lemma negBinom_seq_param (k : ℕ) :
    (0 : ℝ) < 1 - 1 / ((k : ℝ) + 2) ∧ 1 - 1 / ((k : ℝ) + 2) ≤ 1 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
  have hdiv_pos : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr (by linarith)
  have hdiv_lt : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact ⟨sub_pos.mpr hdiv_lt, sub_le_self 1 hdiv_pos.le⟩

private def negBinomSeq (k : ℕ) : {p : ℝ // 0 < p ∧ p ≤ 1} :=
  ⟨1 - 1 / ((k : ℝ) + 2), negBinom_seq_param k⟩

private lemma tendsto_negBinomSeq :
    Tendsto (fun k : ℕ ↦ (negBinomSeq k).1) atTop (𝓝 1) := by
  have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
  simpa [negBinomSeq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv

/-- The anti-concentration function of the canonical family of negative binomial distributions with
positive shape `r` and success probability `0 < p ≤ 1` vanishes for every `y > 0`. -/
theorem antiConcFun_negativeBinomialMeasure {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 < y) :
    antiConcFun
        (fun p : {p : ℝ // 0 < p ∧ p ≤ 1} ↦
          (negativeBinomialMeasure r p.1).map (Nat.cast : ℕ → ℝ))
        (fun _ ↦ id) y = 0 := by
  have hbound :
      ∀ᶠ k : ℕ in atTop,
        antiConcProb ((negativeBinomialMeasure r (negBinomSeq k).1).map (Nat.cast : ℕ → ℝ))
            id y ≤
          1 - ((negBinomSeq k).1 : ℝ) ^ r := by
    have hev : ∀ᶠ k : ℕ in atTop, 1 - y ^ 2 / r < (negBinomSeq k).1 := by
      have hlt : 1 - y ^ 2 / r < 1 := sub_lt_self 1 (div_pos (sq_pos_of_pos hy) hr)
      exact tendsto_negBinomSeq.eventually_const_lt hlt
    filter_upwards [hev] with k hk
    set p : ℝ := (negBinomSeq k).1
    have hppos : 0 < p := (negBinomSeq k).2.1
    have hp1 : p ≤ 1 := (negBinomSeq k).2.2
    have hprob : IsProbabilityMeasure (negativeBinomialMeasure r p) :=
      isProbabilityMeasure_negativeBinomialMeasure hr.le hppos hp1
    have hmean :
        ∫ x, x ∂((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) = r * (1 - p) / p :=
      integral_id_map_cast_negativeBinomialMeasure hr.le hppos hp1
    have hvar :
        Var[id; (negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)] = r * (1 - p) / p ^ 2 :=
      variance_id_map_cast_negativeBinomialMeasure hr.le hppos hp1
    have hlow :
        ∫ x, x ∂((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) -
          y * √Var[id; (negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)] < 0 := by
      rw [hmean, hvar]
      have hsq : (r * (1 - p) / p) ^ 2 < (y * √(r * (1 - p) / p ^ 2)) ^ 2 := by
        have h1p : 0 < 1 - p := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
          have : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr (by linarith)
          simpa [p, negBinomSeq] using this
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hr1p : r * (1 - p) < y ^ 2 := by
          have : 1 - p < y ^ 2 / r := by linarith
          exact (lt_div_iff₀' hr).mp this
        have hlt : (r * (1 - p)) ^ 2 / p ^ 2 < y ^ 2 * (r * (1 - p)) / p ^ 2 := by
          refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hppos)
          nlinarith [mul_pos hr h1p]
        nlinarith [show (r * (1 - p) / p) ^ 2 = (r * (1 - p)) ^ 2 / p ^ 2 by ring,
          show y ^ 2 * (r * (1 - p) / p ^ 2) = y ^ 2 * (r * (1 - p)) / p ^ 2 by ring]
      nlinarith [div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hp1)) hppos.le,
        mul_nonneg hy.le (Real.sqrt_nonneg (r * (1 - p) / p ^ 2))]
    have hhigh :
        0 < ∫ x, x ∂((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) +
          y * √Var[id; (negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)] := by
      rw [hmean, hvar]
      have hnonneg : 0 ≤ r * (1 - p) / p :=
        div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hp1)) hppos.le
      have hpos_var : 0 < y * √(r * (1 - p) / p ^ 2) := by
        have h1p : 0 < 1 - p := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
          simpa [p, negBinomSeq] using one_div_pos.mpr (by linarith : (0 : ℝ) < (k : ℝ) + 2)
        exact mul_pos hy (Real.sqrt_pos.mpr (div_pos (mul_pos hr h1p) (sq_pos_of_pos hppos)))
      linarith
    calc
      antiConcProb ((negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) id y ≤
          1 - (negativeBinomialMeasure r p).real {0} :=
        antiConcProb_map_natCast_le_one_sub_zero (negativeBinomialMeasure r p) y hlow hhigh
      _ = 1 - p ^ r := by rw [negativeBinomialMeasure_real_singleton_zero hr.le hppos hp1]
  have hlim : Tendsto (fun k : ℕ ↦ 1 - ((negBinomSeq k).1 : ℝ) ^ r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((negBinomSeq k).1 : ℝ) ^ r) atTop (𝓝 ((1 : ℝ) ^ r)) :=
      tendsto_negBinomSeq.rpow_const (Or.inl one_ne_zero)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  exact antiConcFun_eq_zero_of_le_tendsto _ _ y hbound hlim

/-- The anti-concentration function of any family of negative binomial random variables with
positive shape `r` and success probability `0 < p ≤ 1` vanishes for every `y > 0`. -/
theorem antiConcFun_negativeBinomial {r : ℝ} (hr : 0 < r)
    {Ω : {p : ℝ // 0 < p ∧ p ≤ 1} → Type*} [∀ p, MeasurableSpace (Ω p)]
    (P : ∀ p, Measure (Ω p)) (X : ∀ p, Ω p → ℝ)
    (hX : ∀ p, HasLaw (X p) ((negativeBinomialMeasure r p.1).map (Nat.cast : ℕ → ℝ)) (P p))
    {y : ℝ} (hy : 0 < y) :
    antiConcFun P X y = 0 := by
  rw [antiConcFun_congr_law hX, antiConcFun_negativeBinomialMeasure hr hy]

end NegativeBinomial

/-! ### Hypergeometric Distribution -/

section Hypergeometric

private def hypergeomSeq (k : ℕ) :
    {q : ℕ × ℕ × ℕ // 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧ q.1 ≤ q.2.1 ∧ q.2.2 ≤ q.2.1} :=
  ⟨(k + 1, k + 2, 1), Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _,
    Nat.le_succ _, Nat.le_add_left _ _⟩

private lemma tendsto_one_div_add_two :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
  have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden

/-- The anti-concentration function of the canonical family of hypergeometric distributions with
positive parameters `M, N, n` satisfying `M ≤ N` and `n ≤ N` vanishes for every `y > 0`. -/
theorem antiConcFun_hypergeometricMeasure {y : ℝ} (hy : 0 < y) :
    antiConcFun
        (fun q : {q : ℕ × ℕ × ℕ //
            0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧ q.1 ≤ q.2.1 ∧ q.2.2 ≤ q.2.1} ↦
          (hypergeometricMeasure q.1.2.1 q.1.1 q.1.2.2).map (Nat.cast : ℕ → ℝ))
        (fun _ ↦ id) y = 0 := by
  have hbound :
      ∀ᶠ k : ℕ in atTop,
        antiConcProb
            ((hypergeometricMeasure (hypergeomSeq k).1.2.1 (hypergeomSeq k).1.1
              (hypergeomSeq k).1.2.2).map (Nat.cast : ℕ → ℝ)) id y ≤
          1 / ((k : ℝ) + 2) := by
    have hev : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / y ^ 2 < (k : ℝ) + 1 := by
      have hinf : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact hinf.eventually_gt_atTop (1 / y ^ 2)
    filter_upwards [hev] with k hk
    set M := k + 1
    set N := k + 2
    have hM : M ≤ N := by omega
    have hn : (1 : ℕ) ≤ N := by omega
    have hprob : IsProbabilityMeasure (hypergeometricMeasure N M 1) :=
      isProbabilityMeasure_hypergeometricMeasure hM hn
    have hmean :
        ∫ x, x ∂((hypergeometricMeasure N M 1).map (Nat.cast : ℕ → ℝ)) =
          ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      rw [integral_id_map_cast_hypergeometricMeasure hM hn]
      simp [M, N]
    have hvar :
        Var[id; (hypergeometricMeasure N M 1).map (Nat.cast : ℕ → ℝ)] =
          ((k : ℝ) + 1) / ((k : ℝ) + 2) ^ 2 := by
      rw [variance_id_map_cast_hypergeometricMeasure hM hn]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hN1 : (k : ℝ) + 2 - 1 ≠ 0 := by linarith
      have hk2_ne : (k : ℝ) + 2 ≠ 0 := by linarith
      simp only [M, N, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat]
      field_simp [hN1, hk2_ne]
      ring
    have hsqrt :
        √Var[id; (hypergeometricMeasure N M 1).map (Nat.cast : ℕ → ℝ)] =
          √((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      rw [hvar, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hlow :
        ∫ x, x ∂((hypergeometricMeasure N M 1).map (Nat.cast : ℕ → ℝ)) -
          y * √Var[id; (hypergeometricMeasure N M 1).map (Nat.cast : ℕ → ℝ)] < (1 : ℕ) := by
      rw [hmean, hsqrt]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hnum : ((k : ℝ) + 1) - y * √((k : ℝ) + 1) < (k : ℝ) + 2 := by
        have hpos : 0 < y * √((k : ℝ) + 1) := mul_pos hy (Real.sqrt_pos.mpr hk1)
        linarith
      have hdiv : (((k : ℝ) + 1) - y * √((k : ℝ) + 1)) / ((k : ℝ) + 2) < 1 :=
        (div_lt_one hk2).mpr hnum
      rw [Nat.cast_one]
      linarith [show ((k : ℝ) + 1) / ((k : ℝ) + 2) - y * (√((k : ℝ) + 1) / ((k : ℝ) + 2)) =
          (((k : ℝ) + 1) - y * √((k : ℝ) + 1)) / ((k : ℝ) + 2) by ring]
    have hhigh :
        ((1 : ℕ) : ℝ) <
          ∫ x, x ∂((hypergeometricMeasure N M 1).map (Nat.cast : ℕ → ℝ)) +
            y * √Var[id; (hypergeometricMeasure N M 1).map (Nat.cast : ℕ → ℝ)] := by
      rw [hmean, hsqrt]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hlt : (1 : ℝ) < y * √((k : ℝ) + 1) := by
        have hsq : 1 < y ^ 2 * ((k : ℝ) + 1) := by
          have hmul := (div_lt_iff₀' (sq_pos_of_pos hy)).mp hk
          linarith
        nlinarith [Real.sq_sqrt hk1.le, mul_pow y √((k : ℝ) + 1) 2,
          mul_nonneg hy.le (Real.sqrt_nonneg ((k : ℝ) + 1))]
      have hnum : (k : ℝ) + 2 < ((k : ℝ) + 1) + y * √((k : ℝ) + 1) := by linarith
      have hdiv : 1 < (((k : ℝ) + 1) + y * √((k : ℝ) + 1)) / ((k : ℝ) + 2) :=
        (one_lt_div hk2).mpr hnum
      rw [Nat.cast_one]
      linarith [show ((k : ℝ) + 1) / ((k : ℝ) + 2) + y * (√((k : ℝ) + 1) / ((k : ℝ) + 2)) =
          (((k : ℝ) + 1) + y * √((k : ℝ) + 1)) / ((k : ℝ) + 2) by ring]
    have hsing : (hypergeometricMeasure N M 1).real {1} = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      rw [hypergeometricMeasure_real_singleton hM]
      simp [M, N]
    calc
      antiConcProb
          ((hypergeometricMeasure (hypergeomSeq k).1.2.1 (hypergeomSeq k).1.1
            (hypergeomSeq k).1.2.2).map (Nat.cast : ℕ → ℝ)) id y
        ≤ 1 - (hypergeometricMeasure N M 1).real {1} :=
          antiConcProb_map_natCast_le_one_sub_singleton (hypergeometricMeasure N M 1) 1 y hlow hhigh
      _ = 1 / ((k : ℝ) + 2) := by
          rw [hsing]
          have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hk2]
          ring
  exact antiConcFun_eq_zero_of_le_tendsto _ _ y hbound tendsto_one_div_add_two

/-- The anti-concentration function of any family of hypergeometric random variables with positive
parameters `M, N, n` satisfying `M ≤ N` and `n ≤ N` vanishes for every `y > 0`. -/
theorem antiConcFun_hypergeometric
    {Ω : {q : ℕ × ℕ × ℕ //
      0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧ q.1 ≤ q.2.1 ∧ q.2.2 ≤ q.2.1} → Type*}
    [∀ q, MeasurableSpace (Ω q)] (P : ∀ q, Measure (Ω q)) (X : ∀ q, Ω q → ℝ)
    (hX : ∀ q, HasLaw (X q)
      ((hypergeometricMeasure q.1.2.1 q.1.1 q.1.2.2).map (Nat.cast : ℕ → ℝ)) (P q))
    {y : ℝ} (hy : 0 < y) :
    antiConcFun P X y = 0 := by
  rw [antiConcFun_congr_law hX, antiConcFun_hypergeometricMeasure hy]

end Hypergeometric

end Papers.arxiv_2401_09998

end
