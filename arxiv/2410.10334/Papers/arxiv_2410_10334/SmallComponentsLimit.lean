module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.PoissonGaussianLimit
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2410_10334.MagicSquareGenerating

import PaperLib.Probability.Distributions.CountConvergence
import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Papers.arxiv_2410_10334.MagicSquareAsymptotics
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Small Component Limits, Weak Convergence (`r = 2`), and Irreducibility (`r ≥ 3`)

Formalizes the asymptotic component-spectrum theorems of Section 2 (`main.tex` L223–329) of Souvik
Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares* (`arXiv:2410.10334v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Joint falling-factorial moment limits (`\label{res1}`, L258–263)**: combines
   `integral_prod_descPochhammer_componentCount` with
   `tendsto_magicSquareCount_div_shift` (L256) and `irreducibleCount_two` to evaluate
   $\lim_{n \to \infty} \mathbb{E}_n[\prod_{i=1}^k (\chi_i(\mathcal{A}_n))_{(m_i)}]$ for all
   `2 ≤ r`.
   *Minor edge case note (`main.tex` L258–263)*: when `3 ≤ r` and every exponent `m i = 0`, the
   empty falling-factorial product is identically `1`, so its limit is `1` rather than `0` (whereas
   `main.tex` L261 writes `0`, implicitly assuming at least one positive exponent). We state the
   unconditional `if r = 2 ∨ ∀ i ∈ Finset.Icc 1 k, m i = 0 then ... else 0` formula alongside the
   `0`-limit corollary `tendsto_integral_prod_descPochhammer_componentCount_of_three_le` under
   `∃ i ∈ Finset.Icc 1 k, 0 < m i`.
2. **Joint small-component weak convergence (`\label{ascomp}`, L223–231)**: for `r = 2`, both the
   finite prefixes and the full sequence $(\chi_1(\mathcal{A}_n), \chi_2(\mathcal{A}_n), \ldots)$
   in `ℕ → ℕ` (with product topology) converge in distribution to independent `Poisson(1)` and
   `Poisson(1 / (2i))` (`i ≥ 2`) variables; for `3 ≤ r`, they converge in distribution to `0`.
3. **Smallest-component limit law for `r = 2` (`\label{assmall2}`, L270–277)**: defines
   `smallestComponentPMF` and `smallestComponentLimitMeasure` via Mathlib's `harmonic` numbers,
   proves total mass `1` by telescoping partial sums, and deduces weak convergence of
   `smallestComponentSize` to `smallestComponentLimitMeasure`.
4. **Typical irreducibility for `r ≥ 3` (`\label{rgeq3}`, L291–328)**: bounds
   $\mathbb{E}_n[\chi_i(\mathcal{A}_n)]$ via `\label{frac}` and
   `magicSquareCount_div_sq_factorial_isEquivalent`, proves $\mathbb{P}_n(S_n \le n/2) \to 0$ and
   $\mathbb{P}_n(S_n = n) \to 1$, and deduces $\mathbb{P}_n(\mathrm{IsIrreducible}) \to 1$,
   $f(n, r) / H(n, r) \to 1$ (Remark L321–323), and $C_n \to 1$ in probability (L326–328).
   (In `main.tex` L306, $(i/n)^{i(r-2)}(1 - i/n)^{(n-i)(r-2)} \le (\max(i/n, 1-i/n))^{n(r-2)}$
   holds identically and gives $(1 - i/n)^{n(r-2)} \le e^{-i(r-2)}$ for $i \le n / 2$.)

## Main declarations

* `\label{res1}`: `MagicSquare.tendsto_integral_prod_descPochhammer_componentCount`,
  `MagicSquare.tendsto_integral_prod_descPochhammer_componentCount_two`,
  `MagicSquare.tendsto_integral_prod_descPochhammer_componentCount_of_three_le`,
  `MagicSquare.tendsto_integral_componentCount`.
* `\label{ascomp}`: `MagicSquare.tendsto_uniformMagicSquare_two_real_forall_componentCount_eq`,
  `MagicSquare.tendstoInDistribution_componentCount_fin_two_real`,
  `MagicSquare.tendstoInDistribution_componentCount_fin_two`,
  `MagicSquare.tendstoInDistribution_componentCount_two`,
  `MagicSquare.tendsto_uniformMagicSquare_real_forall_componentCount_eq_zero`,
  `MagicSquare.tendstoInDistribution_componentCount_fin_of_three_le`,
  `MagicSquare.tendstoInDistribution_componentCount_of_three_le`.
* `\label{assmall2}`: `MagicSquare.smallestComponentPMF`,
  `MagicSquare.smallestComponentPMF_nonneg`, `MagicSquare.hasSum_smallestComponentPMF`,
  `MagicSquare.smallestComponentLimitMeasure`,
  `MagicSquare.isProbabilityMeasure_smallestComponentLimitMeasure`,
  `MagicSquare.tendsto_probReal_smallestComponentSize_gt_two`,
  `MagicSquare.tendsto_probReal_smallestComponentSize_eq_two`,
  `MagicSquare.tendstoInDistribution_smallestComponentSize_two`.
* `\label{rgeq3}` & corollaries: `MagicSquare.irreducibleCount_le_magicSquareCount`,
  `MagicSquare.tendsto_probReal_smallestComponentSize_le_half_zero`,
  `MagicSquare.tendsto_probReal_smallestComponentSize_eq_n`,
  `MagicSquare.tendsto_probReal_isIrreducible`,
  `MagicSquare.tendsto_irreducibleCount_div_magicSquareCount`,
  `MagicSquare.irreducibleCount_isEquivalent_magicSquareCount`,
  `MagicSquare.tendsto_mul_irreducibleCount_mul_pow_div_sq_factorial`,
  `MagicSquare.tendsto_pnat_mul_irreducibleCount_mul_pow_div_sq_factorial`,
  `MagicSquare.tendsto_prob_totalComponents_eq_one`,
  `MagicSquare.tendsto_probReal_abs_totalComponents_sub_one_ge`,
  `MagicSquare.tendstoInDistribution_totalComponents_of_three_le`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 2):

* Equation `\label{res1}` (L258–263): `tendsto_integral_prod_descPochhammer_componentCount`,
  `tendsto_integral_prod_descPochhammer_componentCount_two`,
  `tendsto_integral_prod_descPochhammer_componentCount_of_three_le`.
* Logarithmic-condition failure (L207):
  `tendsto_mul_irreducibleCount_mul_pow_div_sq_factorial`,
  `tendsto_pnat_mul_irreducibleCount_mul_pow_div_sq_factorial`.
* Theorem `\label{ascomp}` (L223–231): `tendstoInDistribution_componentCount_fin_two`,
  `tendstoInDistribution_componentCount_two`,
  `tendstoInDistribution_componentCount_fin_of_three_le`,
  `tendstoInDistribution_componentCount_of_three_le`.
* Corollary `\label{assmall2}` (L270–277): `smallestComponentPMF`,
  `smallestComponentLimitMeasure`, `tendstoInDistribution_smallestComponentSize_two`.
* Theorem `\label{rgeq3}` (L291–319), Remark (L321–323), Paragraph (L326–328):
  `tendsto_probReal_smallestComponentSize_eq_n`, `tendsto_probReal_isIrreducible`,
  `tendsto_irreducibleCount_div_magicSquareCount`, `tendsto_prob_totalComponents_eq_one`,
  `tendsto_probReal_abs_totalComponents_sub_one_ge`.

## Formalization Notes

* **`main.tex` L258–263 (`\label{res1}`, `arXiv:2410.10334v1`)**: When `r ≥ 3` and all
  exponents `r_1 = ... = r_k = 0`, the empty product of descending Pochhammers is `1`, so the
  limiting expectation is `1` rather than `0` (implicitly assuming `∃ i, 0 < r_i`). Both the exact
  formula with `r = 2 ∨ ∀ i ∈ Icc 1 k, m i = 0` and the `0`-limit corollary under
  `∃ i ∈ Icc 1 k, 0 < m i` are formalized.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped BigOperators ENNReal NNReal Nat Topology

namespace Papers.arxiv_2410_10334.MagicSquare

/-! ### 1. Joint Falling-Factorial Moment Limits -/

section FactorialMomentLimit

private lemma measurable_of_ms {n r : ℕ} {β : Type*} [MeasurableSpace β]
    (f : MagicSquare n r → β) : Measurable f :=
  fun _ _ ↦ trivial

private lemma irreducibleCount_two_div_sq_factorial {i : ℕ} (hi : 1 ≤ i) :
    (irreducibleCount i 2 : ℝ) / ((i ! : ℝ) ^ 2) =
      if i = 1 then (1 : ℝ) else 1 / (2 * (i : ℝ)) := by
  by_cases hi1 : i = 1
  · subst hi1; simp [irreducibleCount_one]
  · have hi2 : 2 ≤ i := by omega
    rw [ite_eq_right hi1]
    have htwo : (2 : ℝ) * (irreducibleCount i 2 : ℝ) =
        (i ! : ℝ) * ((i - 1)! : ℝ) := by
      exact_mod_cast two_mul_irreducibleCount_two hi2
    have hfac : (i ! : ℝ) = (i : ℝ) * ((i - 1)! : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : i ≠ 0)).symm
    have h1 : ((i - 1)! : ℝ) ≠ 0 := by positivity
    have hi0 : (i : ℝ) ≠ 0 := by positivity
    rw [hfac] at htwo ⊢
    field_simp [h1, hi0]
    linarith

/-- **Equation `\label{res1}`**: for `2 ≤ r`, `k : ℕ`, and `m : ℕ → ℕ`, the joint falling-factorial
moment $\mathbb{E}_n[\prod_{i=1}^k (\chi_i(\mathcal{A}_n))_{(m_i)}]$ converges as $n \to \infty$ to
$\prod_{i=1}^k (1_{\{i=1\}} + 1_{\{i \ge 2\}} (2i)^{-1})^{m_i}$ when `r = 2` or all
`m i = 0` (`i ∈ Icc 1 k`), and to `0` when `3 ≤ r` and at least one `m i > 0`. -/
theorem tendsto_integral_prod_descPochhammer_componentCount
    {r : ℕ} (hr : 2 ≤ r) (k : ℕ) (m : ℕ → ℕ) :
    Tendsto (fun n : ℕ ↦
        ∫ A, (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval (componentCount A i : ℝ))
          ∂uniformMagicSquare n r)
      atTop
      (𝓝 (if r = 2 ∨ ∀ i ∈ Finset.Icc 1 k, m i = 0 then
        ∏ i ∈ Finset.Icc 1 k, (if i = 1 then (1 : ℝ) else 1 / (2 * (i : ℝ))) ^ m i
      else 0)) := by
  by_cases hm0 : ∀ i ∈ Finset.Icc 1 k, m i = 0
  · rw [ite_eq_left (Or.inr hm0)]
    have hprod1 : ∏ i ∈ Finset.Icc 1 k,
        (if i = 1 then (1 : ℝ) else 1 / (2 * (i : ℝ))) ^ m i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by rw [hm0 i hi, pow_zero]
    rw [hprod1]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hint : ∀ A : MagicSquare n r,
        ∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval (componentCount A i : ℝ) = 1 :=
      fun A ↦ Finset.prod_eq_one fun i hi ↦ by rw [hm0 i hi]; simp
    simp only [hint, integral_const, probReal_univ, smul_eq_mul, mul_one]
  · push Not at hm0
    obtain ⟨i₀, hi₀, hmi₀⟩ := hm0
    let M : ℕ := ∑ i ∈ Finset.Icc 1 k, i * m i
    have hM_def : ∑ i ∈ Finset.Icc 1 k, i * m i = M := rfl
    have hM_pos : 0 < M := lt_of_lt_of_le
      (Nat.mul_pos (Finset.mem_Icc.mp hi₀).1 (Nat.pos_of_ne_zero hmi₀))
      (Finset.single_le_sum (f := fun i ↦ i * m i) (fun _ _ ↦ Nat.zero_le _) hi₀)
    let P : ℝ := ∏ i ∈ Finset.Icc 1 k, ((irreducibleCount i r : ℝ) / ((i ! : ℝ) ^ 2)) ^ m i
    let cm : ℝ := (r : ℝ) ^ (M * r) / (((r ! : ℕ) : ℝ) ^ (2 * M))
    have hcm_pos : 0 < cm := by dsimp only [cm]; positivity
    let Q (n : ℕ) : ℝ :=
      ((magicSquareCount n r : ℝ) / (((n ! : ℕ) : ℝ) ^ 2)) /
        (((magicSquareCount (n - M) r : ℝ) / ((((n - M)! : ℕ) : ℝ) ^ 2)) *
          cm * (n : ℝ) ^ ((M : ℝ) * ((r : ℝ) - 2)))
    have hQ_lim : Tendsto Q atTop (𝓝 1) := tendsto_magicSquareCount_div_shift hr M
    have hrewrite : ∀ᶠ n : ℕ in atTop,
        ∫ A, (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval (componentCount A i : ℝ))
          ∂uniformMagicSquare n r =
          P * (Q n * cm)⁻¹ * ((n : ℝ) ^ ((M : ℝ) * ((r : ℝ) - 2)))⁻¹ := by
      filter_upwards [eventually_ge_atTop (max M 1)] with n hn
      have hMn : M ≤ n := (le_max_left M 1).trans hn
      have hn1 : 1 ≤ n := (le_max_right M 1).trans hn
      rw [integral_prod_descPochhammer_componentCount (by omega : 1 ≤ r) n k m,
        hM_def, ite_eq_left hMn]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hHn : (magicSquareCount n r : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (magicSquareCount_pos n r)).ne'
      have hHnm : (magicSquareCount (n - M) r : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (magicSquareCount_pos (n - M) r)).ne'
      have hnfac : ((n ! : ℕ) : ℝ) ≠ 0 := by positivity
      have hnmfac : (((n - M)! : ℕ) : ℝ) ≠ 0 := by positivity
      have hrpow : (n : ℝ) ^ ((M : ℝ) * ((r : ℝ) - 2)) ≠ 0 :=
        (Real.rpow_pos_of_pos hn_pos _).ne'
      dsimp only [P, Q, cm]
      field_simp [hHn, hHnm, hnfac, hnmfac, hrpow, hcm_pos.ne']
    rcases eq_or_lt_of_le hr with rfl | hr3
    · rw [ite_eq_left (Or.inl rfl)]
      have hP_eq : P = ∏ i ∈ Finset.Icc 1 k,
          (if i = 1 then (1 : ℝ) else 1 / (2 * (i : ℝ))) ^ m i :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [irreducibleCount_two_div_sq_factorial (Finset.mem_Icc.mp hi).1]
      have hcm_eq : cm = 1 := by
        dsimp only [cm]; simp [Nat.factorial_two, mul_comm]
      have hQinv : Tendsto (fun n : ℕ ↦ (Q n * cm)⁻¹) atTop (𝓝 (1 * cm)⁻¹) :=
        (hQ_lim.mul_const cm).inv₀ (by positivity)
      have hrp : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((M : ℝ) * ((2 : ℝ) - 2)))⁻¹) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by simp)
      have hinv : Tendsto (fun n : ℕ ↦
          P * (Q n * cm)⁻¹ * ((n : ℝ) ^ ((M : ℝ) * ((2 : ℝ) - 2)))⁻¹)
          atTop (𝓝 (P * (1 * cm)⁻¹ * 1)) :=
        (tendsto_const_nhds.mul hQinv).mul hrp
      have hlim_eq : P * (1 * cm)⁻¹ * 1 =
          ∏ i ∈ Finset.Icc 1 k, (if i = 1 then (1 : ℝ) else 1 / (2 * (i : ℝ))) ^ m i := by
        rw [hP_eq, hcm_eq]; norm_num
      rw [hlim_eq] at hinv
      exact hinv.congr' (hrewrite.mono fun _ h ↦ h.symm)
    · have hnot : ¬ (r = 2 ∨ ∀ i ∈ Finset.Icc 1 k, m i = 0) := by
        rintro (rfl | h)
        · omega
        · exact hmi₀ (h i₀ hi₀)
      rw [ite_eq_right hnot]
      have hexp_pos : 0 < (M : ℝ) * ((r : ℝ) - 2) := by
        have : (3 : ℝ) ≤ r := by exact_mod_cast hr3
        exact mul_pos (Nat.cast_pos.mpr hM_pos) (by linarith)
      have hQinv : Tendsto (fun n : ℕ ↦ P * (Q n * cm)⁻¹) atTop (𝓝 (P * (1 * cm)⁻¹)) :=
        tendsto_const_nhds.mul ((hQ_lim.mul_const cm).inv₀ (by positivity))
      have hpow0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((M : ℝ) * ((r : ℝ) - 2)))⁻¹)
          atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
      have hmul0 := hQinv.mul hpow0
      rw [mul_zero] at hmul0
      exact hmul0.congr' (hrewrite.mono fun _ h ↦ h.symm)

/-- **Equation `\label{res1}` (`r = 2`)**: limit of joint falling-factorial moments in the
$m = 2, \ldots, k$ product form of `main.tex` L260. -/
theorem tendsto_integral_prod_descPochhammer_componentCount_two (k : ℕ) (m : ℕ → ℕ) :
    Tendsto (fun n : ℕ ↦
        ∫ A, (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval (componentCount A i : ℝ))
          ∂uniformMagicSquare n 2)
      atTop (𝓝 (∏ i ∈ Finset.Icc 2 k, (1 / (2 * (i : ℝ))) ^ m i)) := by
  have h := tendsto_integral_prod_descPochhammer_componentCount (r := 2) (by decide) k m
  rw [ite_eq_left (Or.inl rfl)] at h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty,
      Finset.Icc_eq_empty (by decide : ¬ 2 ≤ 0)] at h ⊢
    exact h
  · have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hlim_eq : ∏ i ∈ Finset.Icc 1 k, (if i = 1 then (1 : ℝ) else 1 / (2 * (i : ℝ))) ^ m i =
        ∏ i ∈ Finset.Icc 2 k, (1 / (2 * (i : ℝ))) ^ m i := by
      rw [hsplit, Finset.prod_insert (by simp), ite_eq_left rfl, one_pow, one_mul]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi1 : i ≠ 1 := by have := (Finset.mem_Icc.mp hi).1; omega
      rw [ite_eq_right hi1]
    rwa [hlim_eq] at h

/-- **Equation `\label{res1}` (`3 ≤ r`)**: when `3 ≤ r` and some exponent `m i` (`1 ≤ i ≤ k`)
is positive, the joint falling-factorial moment converges to `0`. -/
theorem tendsto_integral_prod_descPochhammer_componentCount_of_three_le
    {r : ℕ} (hr : 3 ≤ r) {k : ℕ} {m : ℕ → ℕ} (hm : ∃ i ∈ Finset.Icc 1 k, 0 < m i) :
    Tendsto (fun n : ℕ ↦
        ∫ A, (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval (componentCount A i : ℝ))
          ∂uniformMagicSquare n r)
      atTop (𝓝 0) := by
  have h := tendsto_integral_prod_descPochhammer_componentCount (by omega : 2 ≤ r) k m
  have hnot : ¬ (r = 2 ∨ ∀ i ∈ Finset.Icc 1 k, m i = 0) := by
    rintro (rfl | hall)
    · omega
    · obtain ⟨i, hi, hpos⟩ := hm; exact hpos.ne' (hall i hi)
  rwa [ite_eq_right hnot] at h

/-- First-moment limit for a fixed component size `i ≥ 1`: $\mathbb{E}_n[\chi_i(\mathcal{A}_n)] \to
1$ (`r = 2, i = 1`), $1/(2i)$ (`r = 2, i ≥ 2`), and $0$ (`r ≥ 3`). -/
theorem tendsto_integral_componentCount {r : ℕ} (hr : 2 ≤ r) {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun n : ℕ ↦ ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r)
      atTop (𝓝 (if r = 2 then (if i = 1 then (1 : ℝ) else 1 / (2 * (i : ℝ))) else 0)) := by
  let m : ℕ → ℕ := fun j ↦ if j = i then 1 else 0
  have hres := tendsto_integral_prod_descPochhammer_componentCount hr i m
  have hnot0 : ¬ ∀ j ∈ Finset.Icc 1 i, m j = 0 := fun h ↦ by
    have := h i (Finset.mem_Icc.mpr ⟨hi, le_rfl⟩)
    simp [m] at this
  have hlhs (n : ℕ) :
      ∫ A, (∏ j ∈ Finset.Icc 1 i, (descPochhammer ℝ (m j)).eval (componentCount A j : ℝ))
        ∂uniformMagicSquare n r =
      ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r := by
    refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
    dsimp only
    rw [Finset.prod_eq_single i
      (fun j _ hji ↦ by dsimp only [m]; rw [ite_eq_right hji]; simp)
      (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hi, le_rfl⟩) hnot)]
    simp [m]
  simp_rw [hlhs] at hres
  by_cases hr2 : r = 2
  · subst hr2
    simp only [↓reduceIte, true_or] at hres ⊢
    rw [Finset.prod_eq_single i
      (fun j _ hji ↦ by dsimp only [m]; rw [ite_eq_right hji, pow_zero])
      (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hi, le_rfl⟩) hnot)] at hres
    simpa [m] using hres
  · rw [ite_eq_right hr2]
    rw [ite_eq_right (fun h ↦ h.elim hr2 hnot0)] at hres
    exact hres

end FactorialMomentLimit

/-! ### 2. Asymptotic Component Spectrum -/

section AsymptoticComponents

private lemma sum_fin_eq_sum_Icc {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ j : Fin k, f (j.1 + 1) = ∑ i ∈ Finset.Icc 1 k, f i :=
  Finset.sum_bij (fun (j : Fin k) _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _, by
      have := Finset.mem_Icc.mp hi; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma prod_fin_eq_prod_Icc {M : Type*} [CommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∏ j : Fin k, f (j.1 + 1) = ∏ i ∈ Finset.Icc 1 k, f i :=
  Finset.prod_bij (fun (j : Fin k) _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _, by
      have := Finset.mem_Icc.mp hi; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma tendsto_joint_factorialMoment_two (k : ℕ) (q : Fin k → ℕ) :
    Tendsto (fun n : ℕ ↦
        ∫ A, (∏ j : Fin k,
            (descPochhammer ℝ (q j)).eval (componentCount A (j.1 + 1) : ℝ))
          ∂uniformMagicSquare n 2)
      atTop
      (𝓝 (∏ j : Fin k, (Real.toNNReal (if j.1 = 0 then (1 : ℝ) else
        1 / (2 * ((j.1 : ℝ) + 1))) : ℝ) ^ q j)) := by
  let m : ℕ → ℕ := fun i ↦ if h : 1 ≤ i ∧ i ≤ k then q ⟨i - 1, by omega⟩ else 0
  have hint (n : ℕ) :
      ∫ A, (∏ j : Fin k, (descPochhammer ℝ (q j)).eval (componentCount A (j.1 + 1) : ℝ))
          ∂uniformMagicSquare n 2 =
        ∫ A, (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval (componentCount A i : ℝ))
          ∂uniformMagicSquare n 2 := by
    refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
    dsimp only; rw [← prod_fin_eq_prod_Icc]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [m]; rw [dite_eq_left ⟨by omega, by omega⟩]; rfl
  have hlim : ∏ j : Fin k, (Real.toNNReal (if j.1 = 0 then (1 : ℝ) else
        1 / (2 * ((j.1 : ℝ) + 1))) : ℝ) ^ q j =
      ∏ i ∈ Finset.Icc 1 k, (if i = 1 then (1 : ℝ) else 1 / (2 * (i : ℝ))) ^ m i := by
    rw [← prod_fin_eq_prod_Icc]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnn : 0 ≤ (if j.1 = 0 then (1 : ℝ) else 1 / (2 * ((j.1 : ℝ) + 1))) := by
      split_ifs <;> positivity
    rw [Real.coe_toNNReal _ hnn]
    dsimp only [m]; rw [dite_eq_left ⟨by omega, by omega⟩]
    by_cases h0 : j.1 = 0 <;> simp [h0]
  simp_rw [hint, hlim]
  have hres := tendsto_integral_prod_descPochhammer_componentCount (r := 2) (by decide) k m
  rwa [ite_eq_left (Or.inl rfl)] at hres

/-- **Theorem `\label{ascomp}` (`r = 2`, joint PMF convergence)**: for every `k : ℕ` and
`q : Fin k → ℕ`, $\mathbb{P}_n(\forall j,\, \chi_{j+1}(\mathcal{A}_n) = q_j) \to
\mathrm{Poisson}(1)\{q_0\} \prod_{j=1}^{k-1} \mathrm{Poisson}(1/(2(j+1)))\{q_j\}$. -/
theorem tendsto_uniformMagicSquare_two_real_forall_componentCount_eq (k : ℕ) (q : Fin k → ℕ) :
    Tendsto (fun n : ℕ ↦ (uniformMagicSquare n 2).real
        {A | ∀ j : Fin k, componentCount A (j.1 + 1) = q j}) atTop
      (𝓝 (∏ j : Fin k, (poissonMeasure (Real.toNNReal (if j.1 = 0 then (1 : ℝ) else
        1 / (2 * ((j.1 : ℝ) + 1))))).real {q j})) := by
  have h := tendsto_probReal_forall_eq_of_tendsto_joint_factorialMoment (κ := Fin k) Finset.univ
    (Z := fun n j A ↦ componentCount A (j.1 + 1))
    (y := fun j ↦ Real.toNNReal (if j.1 = 0 then (1 : ℝ) else 1 / (2 * ((j.1 : ℝ) + 1))))
    (fun _ _ _ ↦ (measurable_of_ms _).aemeasurable)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (fun r _ ↦ tendsto_joint_factorialMoment_two k r) q
  simpa only [Finset.mem_univ, forall_true_left] using h

/-- **Theorem `\label{ascomp}` (`r = 2`, finite prefixes in `Fin k → ℝ`)**:
$(\chi_1(\mathcal{A}_n), \ldots, \chi_k(\mathcal{A}_n)) \xrightarrow{d}
\mathrm{Poisson}(1) \otimes \bigotimes_{i=2}^k \mathrm{Poisson}(1/(2i))$. -/
theorem tendstoInDistribution_componentCount_fin_two_real (k : ℕ) :
    TendstoInDistribution
      (fun (n : ℕ) (A : MagicSquare n 2) (j : Fin k) ↦ (componentCount A (j.1 + 1) : ℝ))
      atTop id (fun n ↦ uniformMagicSquare n 2)
      (Measure.pi fun j : Fin k ↦
        (poissonMeasure (Real.toNNReal (if j.1 = 0 then (1 : ℝ) else
          1 / (2 * ((j.1 : ℝ) + 1))))).map Nat.cast) :=
  tendstoInDistribution_pi_poissonMeasure_of_tendsto_joint_factorialMoment
    (fun _ ↦ (measurable_of_ms _).aemeasurable)
    (fun _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite)
    (fun r ↦ tendsto_joint_factorialMoment_two k r)

private lemma tendstoInDistribution_discrete_of_forall_tendsto_singleton
    {α : Type*} [TopologicalSpace α] [DiscreteTopology α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSingletonClass α]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : (n : ℕ) → Ω n → α} (hX : ∀ n, Measurable (X n))
    {ν : Measure α} [IsProbabilityMeasure ν]
    (hpmf : ∀ q : α, Tendsto (fun n ↦ (μ n).real {ω | X n ω = q}) atTop (𝓝 (ν.real {q}))) :
    TendstoInDistribution X atTop id μ ν := by
  let laws : ℕ → ProbabilityMeasure α := fun n ↦
    ⟨(μ n).map (X n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
  let lawν : ProbabilityMeasure α :=
    ⟨ν.map id, (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩
  let S : Set (Set α) := Set.range fun q : α ↦ ({q} : Set α)
  have hS : IsPiSystem S := by
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ ⟨x, hx₁, hx₂⟩
    have h1 : x = q₁ := hx₁
    have h2 : x = q₂ := hx₂
    subst h1; subst h2; exact ⟨x, by simp⟩
  refine ⟨fun n ↦ (hX n).aemeasurable, aemeasurable_id,
    hS.tendsto_probabilityMeasure_of_tendsto_of_mem
      (by rintro _ ⟨q, rfl⟩; exact measurableSet_singleton q)
      (fun u _ x hx ↦ ⟨{x}, ⟨x, rfl⟩, (isOpen_discrete _).mem_nhds rfl,
        Set.singleton_subset_iff.mpr hx⟩) ?_⟩
  rintro _ ⟨q, rfl⟩; rw [← NNReal.tendsto_coe]
  have hcoe_n (n : ℕ) : ((laws n {q} : ℝ≥0) : ℝ) = (μ n).real {ω | X n ω = q} := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    change ((μ n).map (X n)).real {q} = _
    rw [MeasureTheory.map_measureReal_apply_of_aemeasurable (hX n).aemeasurable
      (measurableSet_singleton q), Set.preimage_singleton]
  have hcoe_ν : ((lawν {q} : ℝ≥0) : ℝ) = ν.real {q} := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]; change (ν.map id).real {q} = _; simp
  change Tendsto (fun n ↦ ((laws n {q} : ℝ≥0) : ℝ)) atTop (𝓝 ((lawν {q} : ℝ≥0) : ℝ))
  simp_rw [hcoe_n, hcoe_ν]; exact hpmf q

/-- **Theorem `\label{ascomp}` (`r = 2`, finite prefixes in `Fin k → ℕ`)**:
$(\chi_1(\mathcal{A}_n), \ldots, \chi_k(\mathcal{A}_n)) \xrightarrow{d}
\mathrm{Poisson}(1) \otimes \bigotimes_{i=2}^k \mathrm{Poisson}(1/(2i))$ on `Fin k → ℕ`. -/
theorem tendstoInDistribution_componentCount_fin_two (k : ℕ) :
    TendstoInDistribution
      (fun (n : ℕ) (A : MagicSquare n 2) (j : Fin k) ↦ componentCount A (j.1 + 1))
      atTop id (fun n ↦ uniformMagicSquare n 2)
      (Measure.pi fun j : Fin k ↦
        poissonMeasure (Real.toNNReal (if j.1 = 0 then (1 : ℝ) else
          1 / (2 * ((j.1 : ℝ) + 1))))) := by
  let ν : Measure (Fin k → ℕ) := Measure.pi fun j : Fin k ↦
    poissonMeasure (Real.toNNReal (if j.1 = 0 then (1 : ℝ) else 1 / (2 * ((j.1 : ℝ) + 1))))
  refine tendstoInDistribution_discrete_of_forall_tendsto_singleton
    (fun _ ↦ measurable_of_ms _) fun q ↦ ?_
  have hν_eq : ν.real {q} = ∏ j : Fin k,
      (poissonMeasure (Real.toNNReal (if j.1 = 0 then (1 : ℝ) else
        1 / (2 * ((j.1 : ℝ) + 1))))).real {q j} := by
    have hsing : ({q} : Set (Fin k → ℕ)) = Set.univ.pi fun j ↦ {q j} := by
      ext x; simp [funext_iff]
    rw [Measure.real, hsing, Measure.pi_pi, ENNReal.toReal_prod]; rfl
  rw [hν_eq]
  simpa only [funext_iff] using tendsto_uniformMagicSquare_two_real_forall_componentCount_eq k q

private lemma tendstoInDistribution_natSeq_of_forall_tendsto_prefix
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : (n : ℕ) → Ω n → (ℕ → ℕ)} (hX : ∀ n, Measurable (X n))
    {ν : Measure (ℕ → ℕ)} [IsProbabilityMeasure ν]
    (hpref : ∀ (k : ℕ) (q : Fin k → ℕ),
      Tendsto (fun n ↦ (μ n).real {ω | ∀ j : Fin k, X n ω j.1 = q j})
        atTop (𝓝 (ν.real {x | ∀ j : Fin k, x j.1 = q j}))) :
    TendstoInDistribution X atTop id μ ν := by
  let laws : ℕ → ProbabilityMeasure (ℕ → ℕ) := fun n ↦
    ⟨(μ n).map (X n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
  let lawν : ProbabilityMeasure (ℕ → ℕ) :=
    ⟨ν.map id, (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩
  let S : Set (Set (ℕ → ℕ)) :=
    {t | ∃ (k : ℕ) (q : Fin k → ℕ), t = {x : ℕ → ℕ | ∀ j : Fin k, x j.1 = q j}}
  have hS : IsPiSystem S := by
    rintro _ ⟨k₁, q₁, rfl⟩ _ ⟨k₂, q₂, rfl⟩ ⟨y, hy₁, hy₂⟩
    refine ⟨max k₁ k₂, fun j ↦ y j.1, ?_⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx₁, hx₂⟩ j ↦ ?_, fun hx ↦ ⟨fun j ↦ (hx ⟨j.1, by omega⟩).trans (hy₁ j),
      fun j ↦ (hx ⟨j.1, by omega⟩).trans (hy₂ j)⟩⟩
    rcases lt_or_ge j.1 k₁ with h₁ | h₁
    · exact (hx₁ ⟨j.1, h₁⟩).trans (hy₁ ⟨j.1, h₁⟩).symm
    · have h₂ : j.1 < k₂ := by have := j.2; omega
      exact (hx₂ ⟨j.1, h₂⟩).trans (hy₂ ⟨j.1, h₂⟩).symm
  have hS_meas : ∀ s ∈ S, MeasurableSet s := by
    rintro _ ⟨k, q, rfl⟩
    rw [show {x : ℕ → ℕ | ∀ j : Fin k, x j.1 = q j} =
        ⋂ j : Fin k, (fun x : ℕ → ℕ ↦ x j.1) ⁻¹' {q j} by ext x; simp]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j.1) (measurableSet_singleton _)
  refine ⟨fun n ↦ (hX n).aemeasurable, aemeasurable_id,
    hS.tendsto_probabilityMeasure_of_tendsto_of_mem hS_meas ?_ ?_⟩
  · intro u hu x hx
    obtain ⟨I, V, hV, hIu⟩ := isOpen_pi_iff.mp hu x hx
    let k : ℕ := I.sup (· + 1); let q : Fin k → ℕ := fun j ↦ x j.1
    let s : Set (ℕ → ℕ) := {y | ∀ j : Fin k, y j.1 = q j}
    have hs_eq : s = (Finset.range k : Set ℕ).pi (fun i ↦ {x i}) := by
      ext y; simp only [s, q, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range,
        Set.mem_singleton_iff]
      exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h j ↦ h j.1 j.2⟩
    refine ⟨s, ⟨k, q, rfl⟩, ?_, fun y hy ↦ hIu fun i hi ↦ ?_⟩
    · rw [hs_eq]
      exact (isOpen_set_pi (Finset.finite_toSet _) fun i _ ↦ isOpen_discrete _).mem_nhds
        fun _ _ ↦ rfl
    · have hik : i < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
        (Finset.le_sup (f := fun m : ℕ ↦ m + 1) hi)
      simpa only [s, q, Set.mem_ofPred_eq] using (hy ⟨i, hik⟩).symm ▸ (hV i hi).2
  · rintro _ ⟨k, q, rfl⟩; rw [← NNReal.tendsto_coe]
    have hcoe_n (n : ℕ) : ((laws n {x | ∀ j : Fin k, x j.1 = q j} : ℝ≥0) : ℝ) =
        (μ n).real {ω | ∀ j : Fin k, X n ω j.1 = q j} := by
      rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
      change ((μ n).map (X n)).real {x | ∀ j : Fin k, x j.1 = q j} = _
      rw [MeasureTheory.map_measureReal_apply_of_aemeasurable (hX n).aemeasurable
        (hS_meas _ ⟨k, q, rfl⟩)]; rfl
    have hcoe_ν : ((lawν {x | ∀ j : Fin k, x j.1 = q j} : ℝ≥0) : ℝ) =
        ν.real {x | ∀ j : Fin k, x j.1 = q j} := by
      rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
      change (ν.map id).real {x | ∀ j : Fin k, x j.1 = q j} = _; rw [Measure.map_id]
    change Tendsto (fun n ↦ ((laws n {x | ∀ j : Fin k, x j.1 = q j} : ℝ≥0) : ℝ)) atTop
      (𝓝 ((lawν {x | ∀ j : Fin k, x j.1 = q j} : ℝ≥0) : ℝ))
    simp_rw [hcoe_n, hcoe_ν]; exact hpref k q

/-- **Theorem `\label{ascomp}` (`r = 2`, full sequence on `ℕ → ℕ`)**: the infinite component
spectrum $(\chi_{i+1}(\mathcal{A}_n))_{i \in \mathbb{N}}$ converges in distribution on `ℕ → ℕ`
(product topology) to independent `Poisson(1)` (`i = 0`) and `Poisson(1/(2(i+1)))` (`i ≥ 1`)
coordinates. -/
theorem tendstoInDistribution_componentCount_two :
    TendstoInDistribution
      (fun (n : ℕ) (A : MagicSquare n 2) (i : ℕ) ↦ componentCount A (i + 1))
      atTop id (fun n ↦ uniformMagicSquare n 2)
      (Measure.infinitePi fun i : ℕ ↦
        poissonMeasure (Real.toNNReal (if i = 0 then (1 : ℝ) else
          1 / (2 * ((i : ℝ) + 1))))) := by
  let lam : ℕ → ℝ≥0 := fun i ↦
    Real.toNNReal (if i = 0 then (1 : ℝ) else 1 / (2 * ((i : ℝ) + 1)))
  let ν : Measure (ℕ → ℕ) := Measure.infinitePi fun i : ℕ ↦ poissonMeasure (lam i)
  refine tendstoInDistribution_natSeq_of_forall_tendsto_prefix (fun _ ↦ measurable_of_ms _)
    fun k q ↦ ?_
  have hν_eq : ν.real {x | ∀ j : Fin k, x j.1 = q j} =
      ∏ j : Fin k, (poissonMeasure (lam j.1)).real {q j} := by
    let t : ℕ → Set ℕ := fun i ↦ if hi : i < k then {q ⟨i, hi⟩} else Set.univ
    have hpre : {x : ℕ → ℕ | ∀ j : Fin k, x j.1 = q j} =
        Set.pi (Finset.range k : Set ℕ) t := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
      refine ⟨fun h i hi ↦ ?_, fun h j ↦ ?_⟩
      · rw [dite_eq_left hi]; exact h ⟨i, hi⟩
      · have hj := h j.1 j.2; rwa [dite_eq_left j.2] at hj
    have hprod_eq : ∏ i ∈ Finset.range k, poissonMeasure (lam i) (t i) =
        ∏ j : Fin k, poissonMeasure (lam j.1) {q j} := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only [t]; rw [dite_eq_left j.2]
    rw [Measure.real, hpre, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
      hprod_eq, ENNReal.toReal_prod]; rfl
  rw [hν_eq]; exact tendsto_uniformMagicSquare_two_real_forall_componentCount_eq k q

/-- **Theorem `\label{ascomp}` (`3 ≤ r`, joint prefix PMF convergence)**: for every `3 ≤ r`,
`k : ℕ`, and `q : Fin k → ℕ`,
$\mathbb{P}_n(\forall j,\, \chi_{j+1}(\mathcal{A}_n) = q_j) \to 1_{\{q = 0\}}$. -/
theorem tendsto_uniformMagicSquare_real_forall_componentCount_eq_zero
    {r : ℕ} (hr : 3 ≤ r) (k : ℕ) (q : Fin k → ℕ) :
    Tendsto (fun n : ℕ ↦ (uniformMagicSquare n r).real
        {A | ∀ j : Fin k, componentCount A (j.1 + 1) = q j}) atTop
      (𝓝 ((Measure.dirac (0 : Fin k → ℕ)).real {q})) := by
  have h1_zero (j : Fin k) :
      Tendsto (fun n : ℕ ↦ (uniformMagicSquare n r).real
          {A | 1 ≤ componentCount A (j.1 + 1)}) atTop (𝓝 0) := by
    have hle (n : ℕ) : (uniformMagicSquare n r).real {A | 1 ≤ componentCount A (j.1 + 1)} ≤
        ∫ A, (componentCount A (j.1 + 1) : ℝ) ∂uniformMagicSquare n r := by
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := uniformMagicSquare n r)
        (f := fun A ↦ (componentCount A (j.1 + 1) : ℝ))
        (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) Integrable.of_finite 1
      simpa only [one_mul, Nat.one_le_cast] using hm
    have hlim : Tendsto (fun n : ℕ ↦
        ∫ A, (componentCount A (j.1 + 1) : ℝ) ∂uniformMagicSquare n r) atTop (𝓝 0) := by
      have h := tendsto_integral_componentCount (by omega : 2 ≤ r) (i := j.1 + 1) (by omega)
      rwa [ite_eq_right (by omega : r ≠ 2)] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ measureReal_nonneg) hle
  by_cases hq0 : q = 0
  · subst hq0
    have hdir : (Measure.dirac (0 : Fin k → ℕ)).real {0} = 1 := by
      simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [hdir]
    have hcompl (n : ℕ) :
        (uniformMagicSquare n r).real {A | ∀ j : Fin k, componentCount A (j.1 + 1) = 0} =
          1 - (uniformMagicSquare n r).real
            {A | ∃ j : Fin k, 1 ≤ componentCount A (j.1 + 1)} := by
      have hset : ({A : MagicSquare n r | ∀ j : Fin k, componentCount A (j.1 + 1) = 0})ᶜ =
          {A | ∃ j : Fin k, 1 ≤ componentCount A (j.1 + 1)} := by
        ext A; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, Nat.pos_of_ne_zero hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, by omega⟩⟩
      have hadd := measureReal_add_measureReal_compl (μ := uniformMagicSquare n r)
        (MeasurableSet.of_discrete (s := {A : MagicSquare n r |
          ∀ j : Fin k, componentCount A (j.1 + 1) = 0}))
      rw [probReal_univ, hset] at hadd; linarith
    have huni0 : Tendsto (fun n : ℕ ↦ (uniformMagicSquare n r).real
        {A | ∃ j : Fin k, 1 ≤ componentCount A (j.1 + 1)}) atTop (𝓝 0) := by
      have hle (n : ℕ) : (uniformMagicSquare n r).real
            {A | ∃ j : Fin k, 1 ≤ componentCount A (j.1 + 1)} ≤
          ∑ j : Fin k, (uniformMagicSquare n r).real {A | 1 ≤ componentCount A (j.1 + 1)} := by
        rw [show {A : MagicSquare n r | ∃ j : Fin k, 1 ≤ componentCount A (j.1 + 1)} =
            ⋃ j ∈ (Finset.univ : Finset (Fin k)), {A | 1 ≤ componentCount A (j.1 + 1)} by
          ext A; simp]
        exact measureReal_biUnion_finset_le _ _
      have hsum0 : Tendsto (fun n : ℕ ↦ ∑ j : Fin k,
          (uniformMagicSquare n r).real {A | 1 ≤ componentCount A (j.1 + 1)}) atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ ↦ h1_zero j
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0
        (fun _ ↦ measureReal_nonneg) hle
    have hsub : Tendsto (fun n : ℕ ↦
        1 - (uniformMagicSquare n r).real {A | ∃ j : Fin k, 1 ≤ componentCount A (j.1 + 1)})
        atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub huni0
    exact hsub.congr fun n ↦ (hcompl n).symm
  · have hdir : (Measure.dirac (0 : Fin k → ℕ)).real {q} = 0 := by
      rw [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simpa [eq_comm] using hq0)]
      simp
    rw [hdir]
    obtain ⟨j, hj⟩ : ∃ j : Fin k, q j ≠ 0 := by
      by_contra h; push Not at h; exact hq0 (funext h)
    have hle (n : ℕ) : (uniformMagicSquare n r).real
          {A | ∀ u : Fin k, componentCount A (u.1 + 1) = q u} ≤
        (uniformMagicSquare n r).real {A | 1 ≤ componentCount A (j.1 + 1)} :=
      measureReal_mono fun A hA ↦
        Nat.pos_of_ne_zero (by rw [show componentCount A (j.1 + 1) = q j from hA j]; exact hj)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1_zero j)
      (fun _ ↦ measureReal_nonneg) hle

/-- **Theorem `\label{ascomp}` (`3 ≤ r`, finite prefixes in `Fin k → ℕ`)**:
$(\chi_1(\mathcal{A}_n), \ldots, \chi_k(\mathcal{A}_n)) \xrightarrow{d} 0$ on `Fin k → ℕ`. -/
theorem tendstoInDistribution_componentCount_fin_of_three_le {r : ℕ} (hr : 3 ≤ r) (k : ℕ) :
    TendstoInDistribution
      (fun (n : ℕ) (A : MagicSquare n r) (j : Fin k) ↦ componentCount A (j.1 + 1))
      atTop id (fun n ↦ uniformMagicSquare n r) (Measure.dirac (0 : Fin k → ℕ)) := by
  refine tendstoInDistribution_discrete_of_forall_tendsto_singleton
    (fun _ ↦ measurable_of_ms _) fun q ↦ ?_
  simpa only [funext_iff] using
    tendsto_uniformMagicSquare_real_forall_componentCount_eq_zero hr k q

/-- **Theorem `\label{ascomp}` (`3 ≤ r`, full sequence on `ℕ → ℕ`)**:
$(\chi_1(\mathcal{A}_n), \chi_2(\mathcal{A}_n), \ldots) \xrightarrow{d} 0$ on `ℕ → ℕ`
(product topology). -/
theorem tendstoInDistribution_componentCount_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    TendstoInDistribution
      (fun (n : ℕ) (A : MagicSquare n r) (i : ℕ) ↦ componentCount A (i + 1))
      atTop id (fun n ↦ uniformMagicSquare n r) (Measure.dirac (0 : ℕ → ℕ)) := by
  refine tendstoInDistribution_natSeq_of_forall_tendsto_prefix (fun _ ↦ measurable_of_ms _)
    fun k q ↦ ?_
  have hms1 : MeasurableSet {x : ℕ → ℕ | ∀ j : Fin k, x j.1 = q j} := by
    rw [show {x : ℕ → ℕ | ∀ j : Fin k, x j.1 = q j} =
        ⋂ j : Fin k, (fun x : ℕ → ℕ ↦ x j.1) ⁻¹' {q j} by ext x; simp]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j.1) (measurableSet_singleton _)
  have hdir : (Measure.dirac (0 : ℕ → ℕ)).real {x : ℕ → ℕ | ∀ j : Fin k, x j.1 = q j} =
      (Measure.dirac (0 : Fin k → ℕ)).real {q} := by
    rw [Measure.real, Measure.real, Measure.dirac_apply' _ hms1,
      Measure.dirac_apply' _ (measurableSet_singleton q)]
    by_cases hq : q = 0
    · subst hq; simp
    · rw [Set.indicator_of_notMem (fun h ↦ hq (funext fun j ↦ (h j).symm)),
        Set.indicator_of_notMem (by simpa [eq_comm] using hq)]
  rw [hdir]; exact tendsto_uniformMagicSquare_real_forall_componentCount_eq_zero hr k q

end AsymptoticComponents

/-! ### 3. Smallest Component Limit Law for `r = 2` -/

section SmallestComponentTwo

/-- Limiting probability mass function (`\label{assmall2}`, `main.tex` L272–276) of
$S_n = \mathrm{smallestComponentSize}(\mathcal{A}_n)$ for `r = 2`: `0` at `m = 0`,
`1 - e^{-1}` at `m = 1`, and `exp(-1/2 - H_{m-1}/2)(1 - e^{-1/(2m)})` for `2 ≤ m`. -/
noncomputable def smallestComponentPMF (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if m = 1 then 1 - Real.exp (-1)
  else Real.exp (-1 / 2 - (harmonic (m - 1) : ℝ) / 2) * (1 - Real.exp (-1 / (2 * (m : ℝ))))

/-- Definitional unfolding of `smallestComponentPMF`. -/
theorem smallestComponentPMF_def (m : ℕ) :
    smallestComponentPMF m =
      if m = 0 then 0
      else if m = 1 then 1 - Real.exp (-1)
      else Real.exp (-1 / 2 - (harmonic (m - 1) : ℝ) / 2) *
        (1 - Real.exp (-1 / (2 * (m : ℝ)))) := by
  rfl

@[simp]
theorem smallestComponentPMF_zero : smallestComponentPMF 0 = 0 := by
  rw [smallestComponentPMF_def, ite_eq_left rfl]

@[simp]
theorem smallestComponentPMF_one : smallestComponentPMF 1 = 1 - Real.exp (-1) := by
  rw [smallestComponentPMF_def, ite_eq_right one_ne_zero, ite_eq_left rfl]

/-- Evaluation of `smallestComponentPMF` at `2 ≤ m`. -/
theorem smallestComponentPMF_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    smallestComponentPMF m =
      Real.exp (-1 / 2 - (harmonic (m - 1) : ℝ) / 2) * (1 - Real.exp (-1 / (2 * (m : ℝ)))) := by
  rw [smallestComponentPMF_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `smallestComponentPMF` is everywhere nonnegative. -/
theorem smallestComponentPMF_nonneg (m : ℕ) : 0 ≤ smallestComponentPMF m := by
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · obtain rfl : m = 0 := by omega
    simp
  · rw [smallestComponentPMF_one]
    have h : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  · rw [smallestComponentPMF_of_two_le hm2]
    have hexp : Real.exp (-1 / (2 * (m : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hexp)

/-- Telescoping partial sums of `smallestComponentPMF`: for `1 ≤ M`,
$\sum_{m=0}^M p_\infty(m) = 1 - \exp(-1/2 - H_M / 2)$. -/
theorem sum_range_succ_smallestComponentPMF {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.range (M + 1), smallestComponentPMF m =
      1 - Real.exp (-1 / 2 - (harmonic M : ℝ) / 2) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, smallestComponentPMF_zero,
      smallestComponentPMF_one, zero_add]
    have hhar1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic_succ]
    rw [hhar1]
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ih, smallestComponentPMF_of_two_le (by omega), Nat.add_sub_cancel]
    have hhar : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + ((k : ℝ) + 1)⁻¹ := by
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    have hexp_mul : Real.exp (-1 / 2 - (harmonic k : ℝ) / 2) *
          Real.exp (-1 / (2 * ((k + 1 : ℕ) : ℝ))) =
        Real.exp (-1 / 2 - (harmonic (k + 1) : ℝ) / 2) := by
      rw [← Real.exp_add, hhar, Nat.cast_add, Nat.cast_one]
      congr 1; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
    rw [mul_sub, hexp_mul]; ring

/-- `smallestComponentPMF` sums to `1` over `ℕ`. -/
theorem hasSum_smallestComponentPMF : HasSum smallestComponentPMF 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg smallestComponentPMF_nonneg 1]
  have hlog : Tendsto (fun N : ℕ ↦ (harmonic (N - 1) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp only [Function.comp_def]
    simpa only [Nat.sub_add_cancel hN] using log_add_one_le_harmonic (N - 1)
  have hexp0 : Tendsto (fun N : ℕ ↦ Real.exp (-1 / 2 - (harmonic (N - 1) : ℝ) / 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (harmonic (N - 1) : ℝ) / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hlog (2 * b)
        exact ⟨N, fun n hn ↦ by linarith [hN n hn]⟩
    have h2 : Tendsto (fun N : ℕ ↦ (-1 / 2 : ℝ) + -((harmonic (N - 1) : ℝ) / 2)) atTop atBot :=
      tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp h1)
    exact Real.tendsto_exp_atBot.comp (h2.congr fun N ↦ by ring)
  have hlim : Tendsto (fun N : ℕ ↦ 1 - Real.exp (-1 / 2 - (harmonic (N - 1) : ℝ) / 2))
      atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp0
  refine hlim.congr' ((eventually_ge_atTop 2).mono fun N hN ↦ ?_)
  dsimp only
  rw [← show N - 1 + 1 = N by omega]
  exact (sum_range_succ_smallestComponentPMF (by omega : 1 ≤ N - 1)).symm

private noncomputable def smallestComponentLimitPMF : PMF ℕ :=
  ⟨fun m ↦ ENNReal.ofReal (smallestComponentPMF m), by
    have htsum : ∑' m : ℕ, ENNReal.ofReal (smallestComponentPMF m) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg smallestComponentPMF_nonneg
        hasSum_smallestComponentPMF.summable, hasSum_smallestComponentPMF.tsum_eq,
        ENNReal.ofReal_one]
    exact htsum ▸ CompleteLattice.summable.hasSum⟩

/-- Limiting probability distribution of $S_n = \mathrm{smallestComponentSize}(\mathcal{A}_n)$ for
`r = 2`. -/
noncomputable def smallestComponentLimitMeasure : Measure ℕ :=
  smallestComponentLimitPMF.toMeasure

/-- `smallestComponentLimitMeasure` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_smallestComponentLimitMeasure :
    IsProbabilityMeasure smallestComponentLimitMeasure :=
  PMF.toMeasure.isProbabilityMeasure smallestComponentLimitPMF

/-- Extended-real singleton probability under `smallestComponentLimitMeasure`. -/
@[simp]
theorem smallestComponentLimitMeasure_singleton (m : ℕ) :
    smallestComponentLimitMeasure {m} = ENNReal.ofReal (smallestComponentPMF m) := by
  rw [smallestComponentLimitMeasure,
    PMF.toMeasure_apply_singleton _ m (measurableSet_singleton m)]
  rfl

/-- Real-valued singleton probability under `smallestComponentLimitMeasure`. -/
@[simp]
theorem smallestComponentLimitMeasure_real_singleton (m : ℕ) :
    smallestComponentLimitMeasure.real {m} = smallestComponentPMF m := by
  rw [Measure.real, smallestComponentLimitMeasure_singleton,
    ENNReal.toReal_ofReal (smallestComponentPMF_nonneg m)]

/-- Tail probability $\mathbb{P}(S_\infty > M)$ under `smallestComponentLimitMeasure`:
`1` at `M = 0`, and $\exp(-1/2 - H_M / 2)$ for `1 ≤ M`. -/
theorem smallestComponentLimitMeasure_real_Ioi (M : ℕ) :
    smallestComponentLimitMeasure.real (Set.Ioi M) =
      if M = 0 then 1 else Real.exp (-1 / 2 - (harmonic M : ℝ) / 2) := by
  have hcompl : (Finset.range (M + 1) : Set ℕ)ᶜ = Set.Ioi M := by
    ext m; simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, Set.mem_Ioi]; omega
  have hadd := measureReal_add_measureReal_compl (μ := smallestComponentLimitMeasure)
    (Finset.measurableSet (Finset.range (M + 1)))
  rw [probReal_univ, hcompl, ← sum_measureReal_singleton] at hadd
  simp_rw [smallestComponentLimitMeasure_real_singleton] at hadd
  by_cases hM : M = 0
  · subst hM; simp only [zero_add, Finset.sum_range_one, smallestComponentPMF_zero, zero_add,
      ↓reduceIte] at hadd ⊢
    exact hadd
  · rw [ite_eq_right hM]
    rw [sum_range_succ_smallestComponentPMF (Nat.pos_of_ne_zero hM)] at hadd
    linarith

private lemma componentCount_smallestComponentSize_pos {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : MagicSquare n r) :
    1 ≤ smallestComponentSize A ∧ 0 < componentCount A (smallestComponentSize A) := by
  have hne : { k : ℕ | 1 ≤ k ∧ 0 < componentCount A k }.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ k ∈ Finset.Icc 1 n, componentCount A k = 0 := fun k hk ↦ by
      by_contra hpos
      have hm : k ∈ ({ k : ℕ | 1 ≤ k ∧ 0 < componentCount A k } : Set ℕ) :=
        ⟨(Finset.mem_Icc.mp hk).1, Nat.pos_of_ne_zero hpos⟩
      rw [hemp] at hm; exact hm
    have hsum := sum_mul_componentCount_eq hr A
    have hsum0 : ∑ k ∈ Finset.Icc 1 n, k * componentCount A k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, mul_zero]
    omega
  exact Nat.sInf_mem hne

/-- For `1 ≤ n` and `1 ≤ r`, `M < smallestComponentSize A` if and only if `A` has no
irreducible components of size `1, ..., M`. -/
theorem smallestComponentSize_gt_iff {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : MagicSquare n r) (M : ℕ) :
    M < smallestComponentSize A ↔ ∀ i ∈ Finset.Icc 1 M, componentCount A i = 0 := by
  constructor
  · intro hlt i hi; by_contra hpos
    have hle : smallestComponentSize A ≤ i :=
      Nat.sInf_le ⟨(Finset.mem_Icc.mp hi).1, Nat.pos_of_ne_zero hpos⟩
    have hiM := (Finset.mem_Icc.mp hi).2; omega
  · intro hzero; obtain ⟨h1, hpos⟩ := componentCount_smallestComponentSize_pos hn hr A
    by_contra hle
    have hz := hzero (smallestComponentSize A) (Finset.mem_Icc.mpr ⟨h1, by omega⟩); omega

/-- **Tail convergence**: for `r = 2` and every `M : ℕ`,
$\mathbb{P}_n(S_n > M) \to \mathbb{P}(S_\infty > M)$. -/
theorem tendsto_probReal_smallestComponentSize_gt_two (M : ℕ) :
    Tendsto (fun n : ℕ ↦ (uniformMagicSquare n 2).real {A | M < smallestComponentSize A})
      atTop (𝓝 (if M = 0 then 1 else Real.exp (-1 / 2 - (harmonic M : ℝ) / 2))) := by
  by_cases hM : M = 0
  · subst hM; rw [ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have huniv : {A : MagicSquare n 2 | 0 < smallestComponentSize A} = Set.univ := by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact one_le_smallestComponentSize hn (by decide) A
    dsimp only; rw [huniv, probReal_univ]
  · rw [ite_eq_right hM]
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have heq_set : ∀ᶠ n : ℕ in atTop,
        (uniformMagicSquare n 2).real {A | M < smallestComponentSize A} =
          (uniformMagicSquare n 2).real {A | ∀ j : Fin M, componentCount A (j.1 + 1) = 0} := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      congr 1; ext A
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, smallestComponentSize_gt_iff hn (by decide) A M]
      refine ⟨fun h j ↦ h (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), fun h i hi ↦ ?_⟩
      obtain ⟨hi1, hiM⟩ := Finset.mem_Icc.mp hi
      simpa [Nat.sub_add_cancel hi1] using h ⟨i - 1, by omega⟩
    have hlim := tendsto_uniformMagicSquare_two_real_forall_componentCount_eq M 0
    let rj : Fin M → ℝ := fun j ↦
      if j.1 = 0 then (1 : ℝ) else 1 / (2 * ((j.1 : ℝ) + 1))
    have hterm (j : Fin M) :
        (poissonMeasure (Real.toNNReal (rj j))).real {(0 : Fin M → ℕ) j} = Real.exp (-rj j) := by
      have hnn : 0 ≤ rj j := by dsimp only [rj]; split_ifs <;> positivity
      simp only [Pi.zero_apply, poissonMeasure_real_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one, Real.coe_toNNReal _ hnn]
    have hsum : ∑ j : Fin M, rj j = 1 / 2 + (harmonic M : ℝ) / 2 := by
      have hIcc : ∑ j : Fin M, rj j =
          ∑ i ∈ Finset.Icc 1 M, (if i = 1 then (1 : ℝ) else 1 / (2 * (i : ℝ))) := by
        rw [← sum_fin_eq_sum_Icc]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj1 : j.1 + 1 = 1 ↔ j.1 = 0 := by omega
        simp only [rj, hj1, Nat.cast_add, Nat.cast_one]
      have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum_har : (harmonic M : ℝ) = 1 + ∑ i ∈ Finset.Icc 2 M, (i : ℝ)⁻¹ := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum, hsplit, Finset.sum_insert (by simp)]; simp
      rw [hIcc, hsplit, Finset.sum_insert (by simp), ite_eq_left rfl]
      have hrest : ∑ i ∈ Finset.Icc 2 M, (if i = 1 then (1 : ℝ) else 1 / (2 * (i : ℝ))) =
          ∑ i ∈ Finset.Icc 2 M, (1 / 2 : ℝ) * (i : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [ite_eq_right (by have := (Finset.mem_Icc.mp hi).1; omega : i ≠ 1)]; ring
      rw [hrest, ← Finset.mul_sum, hsum_har]; ring
    have hprod_eq : (∏ j : Fin M, (poissonMeasure (Real.toNNReal (rj j))).real
          {(0 : Fin M → ℕ) j}) = Real.exp (-1 / 2 - (harmonic M : ℝ) / 2) := by
      rw [Finset.prod_congr rfl fun j _ ↦ hterm j, ← Real.exp_sum,
        Finset.sum_neg_distrib, hsum]; congr 1; ring
    dsimp only [rj] at hprod_eq; rw [hprod_eq] at hlim
    exact hlim.congr' (heq_set.mono fun _ h ↦ h.symm)

/-- **Pointwise PMF convergence**: for `r = 2` and every `m : ℕ`,
$\mathbb{P}_n(S_n = m) \to p_\infty(m)$. -/
theorem tendsto_probReal_smallestComponentSize_eq_two (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (uniformMagicSquare n 2).real {A | smallestComponentSize A = m})
      atTop (𝓝 (smallestComponentPMF m)) := by
  have heq_sub (n : ℕ) :
      (uniformMagicSquare n 2).real {A | smallestComponentSize A = m} =
        (uniformMagicSquare n 2).real {A | m ≤ smallestComponentSize A} -
          (uniformMagicSquare n 2).real {A | m < smallestComponentSize A} := by
    have hsub : {A : MagicSquare n 2 | m < smallestComponentSize A} ⊆
        {A | m ≤ smallestComponentSize A} := fun _ h ↦ Nat.le_of_lt h
    have hdiff : {A : MagicSquare n 2 | m ≤ smallestComponentSize A} \
        {A | m < smallestComponentSize A} = {A | smallestComponentSize A = m} := by
      ext A; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; omega
    rw [← hdiff, measureReal_sdiff hsub (MeasurableSet.of_discrete)]
  have hlim_ge (k : ℕ) :
      Tendsto (fun n : ℕ ↦ (uniformMagicSquare n 2).real {A | k ≤ smallestComponentSize A})
        atTop (𝓝 (smallestComponentLimitMeasure.real (Set.Ici k))) := by
    cases k with
    | zero =>
      simp_rw [show ∀ n, {A : MagicSquare n 2 | 0 ≤ smallestComponentSize A} = Set.univ from
        fun n ↦ Set.ext fun _ ↦ by simp,
        show Set.Ici (0 : ℕ) = Set.univ from Set.ext fun _ ↦ by simp, probReal_univ]
      exact tendsto_const_nhds
    | succ M =>
      simp_rw [show ∀ n, {A : MagicSquare n 2 | M + 1 ≤ smallestComponentSize A} =
        {A | M < smallestComponentSize A} from fun _ ↦ Set.ext fun _ ↦ by
          simp only [Set.mem_ofPred_eq]; omega,
        show (Set.Ici (M + 1) : Set ℕ) = Set.Ioi M from Set.ext fun _ ↦ by
          simp only [Set.mem_Ici, Set.mem_Ioi]; omega, smallestComponentLimitMeasure_real_Ioi]
      exact tendsto_probReal_smallestComponentSize_gt_two M
  have hlim_gt :
      Tendsto (fun n : ℕ ↦ (uniformMagicSquare n 2).real {A | m < smallestComponentSize A})
        atTop (𝓝 (smallestComponentLimitMeasure.real (Set.Ioi m))) := by
    rw [smallestComponentLimitMeasure_real_Ioi]
    exact tendsto_probReal_smallestComponentSize_gt_two m
  have hdiff_lim : smallestComponentLimitMeasure.real (Set.Ici m) -
      smallestComponentLimitMeasure.real (Set.Ioi m) = smallestComponentPMF m := by
    rw [← measureReal_sdiff (fun _ h ↦ Nat.le_of_lt h) measurableSet_Ioi,
      show (Set.Ici m \ Set.Ioi m : Set ℕ) = {m} from Set.ext fun x ↦ by
        simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi, Set.mem_singleton_iff]; omega,
      smallestComponentLimitMeasure_real_singleton]
  simp_rw [heq_sub, ← hdiff_lim]; exact (hlim_ge m).sub hlim_gt

/-- **Corollary `\label{assmall2}`**: for `r = 2`, the smallest component size
$S_n = \mathrm{smallestComponentSize}(\mathcal{A}_n)$ converges in distribution on `ℕ` to
`smallestComponentLimitMeasure`. -/
theorem tendstoInDistribution_smallestComponentSize_two :
    TendstoInDistribution
      (fun (n : ℕ) (A : MagicSquare n 2) ↦ smallestComponentSize A)
      atTop id (fun n ↦ uniformMagicSquare n 2) smallestComponentLimitMeasure := by
  rw [tendstoInDistribution_nat_iff_forall_tendsto_probReal_singleton
    (fun _ ↦ (measurable_of_ms _).aemeasurable) aemeasurable_id]
  intro m
  change Tendsto (fun n : ℕ ↦ (uniformMagicSquare n 2).real {A | smallestComponentSize A = m})
    atTop (𝓝 (smallestComponentLimitMeasure.real {m}))
  rw [smallestComponentLimitMeasure_real_singleton]
  exact tendsto_probReal_smallestComponentSize_eq_two m

end SmallestComponentTwo

/-! ### 4. Typical Irreducibility and $C_n \to 1$ for `r ≥ 3` -/

section IrreducibleThreeLe

/-- There are at most as many irreducible magical squares as magical squares:
$f(n, r) \le H(n, r)$. -/
theorem irreducibleCount_le_magicSquareCount (n r : ℕ) :
    irreducibleCount n r ≤ magicSquareCount n r := by
  rw [irreducibleCount_def, magicSquareCount_def]
  exact Fintype.card_subtype_le (fun A : MagicSquare n r ↦ IsIrreducible A)

private lemma integral_componentCount_le_ratio {r : ℕ} (hr : 1 ≤ r) {n i : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) :
    ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r ≤
      ((magicSquareCount i r : ℝ) / ((i ! : ℝ) ^ 2)) *
        ((magicSquareCount (n - i) r : ℝ) / (((n - i)! : ℝ) ^ 2)) /
        ((magicSquareCount n r : ℝ) / ((n ! : ℝ) ^ 2)) := by
  let m : ℕ → ℕ := fun j ↦ if j = i then 1 else 0
  have hfrac := integral_prod_descPochhammer_componentCount hr n i m
  have hlhs : ∫ A, (∏ j ∈ Finset.Icc 1 i,
        (descPochhammer ℝ (m j)).eval (componentCount A j : ℝ)) ∂uniformMagicSquare n r =
      ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r := by
    refine integral_congr_ae (ae_of_all _ fun A ↦ ?_)
    dsimp only
    rw [Finset.prod_eq_single i
      (fun j _ hji ↦ by dsimp only [m]; rw [ite_eq_right hji]; simp)
      (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hi, le_rfl⟩) hnot)]
    simp [m]
  have hsum : ∑ j ∈ Finset.Icc 1 i, j * m j = i := by
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by dsimp only [m]; rw [ite_eq_right hji, mul_zero])
      (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hi, le_rfl⟩) hnot)]
    simp [m]
  have hprod : ∏ j ∈ Finset.Icc 1 i, ((irreducibleCount j r : ℝ) / ((j ! : ℝ) ^ 2)) ^ m j =
      (irreducibleCount i r : ℝ) / ((i ! : ℝ) ^ 2) := by
    rw [Finset.prod_eq_single i
      (fun j _ hji ↦ by dsimp only [m]; rw [ite_eq_right hji, pow_zero])
      (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hi, le_rfl⟩) hnot)]
    simp [m]
  rw [hlhs, hsum, hprod, ite_eq_left hin] at hfrac
  rw [hfrac]
  have hirred_le : (irreducibleCount i r : ℝ) ≤ (magicSquareCount i r : ℝ) :=
    Nat.cast_le.mpr (irreducibleCount_le_magicSquareCount i r)
  have hHn : (magicSquareCount n r : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (magicSquareCount_pos n r)).ne'
  have hnfac : (n ! : ℝ) ≠ 0 := by positivity
  calc ((irreducibleCount i r : ℝ) / ((i ! : ℝ) ^ 2)) *
        (((n ! : ℝ) ^ 2) / (magicSquareCount n r : ℝ)) *
        ((magicSquareCount (n - i) r : ℝ) / (((n - i)! : ℝ) ^ 2))
      ≤ ((magicSquareCount i r : ℝ) / ((i ! : ℝ) ^ 2)) *
        (((n ! : ℝ) ^ 2) / (magicSquareCount n r : ℝ)) *
        ((magicSquareCount (n - i) r : ℝ) / (((n - i)! : ℝ) ^ 2)) := by gcongr
    _ = ((magicSquareCount i r : ℝ) / ((i ! : ℝ) ^ 2)) *
          ((magicSquareCount (n - i) r : ℝ) / (((n - i)! : ℝ) ^ 2)) /
          ((magicSquareCount n r : ℝ) / ((n ! : ℝ) ^ 2)) := by
        field_simp [hHn, hnfac]

private lemma exists_uniform_bound_integral_componentCount {r : ℕ} (hr : 3 ≤ r) :
    ∃ (K : ℕ) (C : ℝ), 1 ≤ K ∧ 0 < C ∧ ∀ n i : ℕ, K ≤ i → i ≤ n / 2 →
      ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r ≤
        C * (Real.exp (-((r : ℝ) - 2))) ^ i := by
  let r2 : ℝ := (r : ℝ) - 2
  let C0 : ℝ := Real.sqrt r * Real.exp (((r : ℝ) - 1) ^ 2 / 2) / Real.sqrt (2 * Real.pi)
  let a (m : ℕ) : ℝ := (magicSquareCount m r : ℝ) / (((m ! : ℕ) : ℝ) ^ 2)
  let g (m : ℕ) : ℝ :=
    (r : ℝ) ^ ((m : ℝ) * r + 1 / 2) * (m : ℝ) ^ ((m : ℝ) * r2 - 1 / 2) *
      Real.exp (((r : ℝ) - 1) ^ 2 / 2) /
      (Real.sqrt (2 * Real.pi) * ((r ! : ℕ) : ℝ) ^ (2 * m) * Real.exp ((m : ℝ) * r2))
  have hg_pos : ∀ᶠ m : ℕ in atTop, 0 < g m := (eventually_ge_atTop 1).mono fun m hm ↦ by
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    dsimp only [g]; positivity
  have hquot_one : Tendsto (fun m : ℕ ↦ a m / g m) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hg_pos.mono fun _ h ↦ h.ne')).mp
      (magicSquareCount_div_sq_factorial_isEquivalent (by omega : 2 ≤ r))
  have hbound : ∀ᶠ m : ℕ in atTop, (4 / 5 : ℝ) * g m ≤ a m ∧ a m ≤ (6 / 5 : ℝ) * g m := by
    have hlt := (tendsto_order.mp hquot_one).2 (6 / 5) (by norm_num)
    have hgt := (tendsto_order.mp hquot_one).1 (4 / 5) (by norm_num)
    filter_upwards [hg_pos, hlt, hgt] with m hgm h1 h2
    rw [div_lt_iff₀ hgm] at h1; rw [lt_div_iff₀ hgm] at h2; exact ⟨h2.le, h1.le⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hbound
  let K : ℕ := max K₀ 1
  let C : ℝ := 2 * Real.sqrt r * Real.exp (((r : ℝ) - 1) ^ 2 / 2) / Real.sqrt Real.pi
  refine ⟨K, C, le_max_right K₀ 1, by dsimp only [C]; positivity, fun n i hiK hin2 ↦ ?_⟩
  have hi1 : 1 ≤ i := le_trans (le_max_right K₀ 1) hiK
  have hniK : K ≤ n - i := by omega
  have hni1 : 1 ≤ n - i := le_trans (le_max_right K₀ 1) hniK
  have hin : i ≤ n := by omega
  have ha_i := (hK₀ i (le_trans (le_max_left K₀ 1) hiK)).2
  have ha_ni := (hK₀ (n - i) (le_trans (le_max_left K₀ 1) hniK)).2
  have ha_n := (hK₀ n (le_trans (le_max_left K₀ 1) (by omega : K ≤ n))).1
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
  have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr hni1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega : 1 ≤ n)
  have hgi_pos : 0 < g i := by dsimp only [g]; positivity
  have hgni_pos : 0 < g (n - i) := by dsimp only [g]; positivity
  have hgn_pos : 0 < g n := by dsimp only [g]; positivity
  have hratio_le : a i * a (n - i) / a n ≤ 2 * (g i * g (n - i) / g n) := by
    have hnum : a i * a (n - i) ≤ (6 / 5 * g i) * (6 / 5 * g (n - i)) :=
      mul_le_mul ha_i ha_ni (by dsimp only [a]; positivity) (by positivity)
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) ha_n
    linarith [show (6 / 5 * g i) * (6 / 5 * g (n - i)) / (4 / 5 * g n) =
        (9 / 5 : ℝ) * (g i * g (n - i) / g n) by ring,
      show (0 : ℝ) ≤ g i * g (n - i) / g n by positivity]
  have hni_cast : ((n - i : ℕ) : ℝ) = (n : ℝ) - i := Nat.cast_sub hin
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr2_nn : 0 ≤ r2 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    dsimp only [r2]; linarith
  have hg_simpl : g i * g (n - i) / g n =
      C0 * ((i : ℝ) / (n : ℝ)) ^ ((i : ℝ) * r2) *
        (((n - i : ℕ) : ℝ) / (n : ℝ)) ^ (((n - i : ℕ) : ℝ) * r2) *
        Real.sqrt ((n : ℝ) / ((i : ℝ) * ((n - i : ℕ) : ℝ))) := by
    have hr_exp : (r : ℝ) ^ ((i : ℝ) * r + 1 / 2) *
          (r : ℝ) ^ (((n - i : ℕ) : ℝ) * r + 1 / 2) /
          (r : ℝ) ^ ((n : ℝ) * r + 1 / 2) = Real.sqrt r := by
      rw [← Real.rpow_add hr_pos, ← Real.rpow_sub hr_pos, hni_cast, Real.sqrt_eq_rpow]
      congr 1; ring
    have hrfac_exp : ((r ! : ℕ) : ℝ) ^ (2 * n) /
          (((r ! : ℕ) : ℝ) ^ (2 * i) * ((r ! : ℕ) : ℝ) ^ (2 * (n - i))) = 1 := by
      rw [← pow_add, show 2 * i + 2 * (n - i) = 2 * n by omega,
        div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)))]
    have hexp_n : Real.exp ((n : ℝ) * r2) /
          (Real.exp ((i : ℝ) * r2) * Real.exp (((n - i : ℕ) : ℝ) * r2)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_sub, hni_cast,
        show (n : ℝ) * r2 - ((i : ℝ) * r2 + ((n - i) : ℝ) * r2) = 0 by ring, Real.exp_zero]
    have hpi_sqrt : Real.sqrt (2 * Real.pi) /
          (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) = 1 / Real.sqrt (2 * Real.pi) := by
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    have hn_base : (i : ℝ) ^ ((i : ℝ) * r2 - 1 / 2) *
          ((n - i : ℕ) : ℝ) ^ (((n - i : ℕ) : ℝ) * r2 - 1 / 2) /
          (n : ℝ) ^ ((n : ℝ) * r2 - 1 / 2) =
        ((i : ℝ) / (n : ℝ)) ^ ((i : ℝ) * r2) *
          (((n - i : ℕ) : ℝ) / (n : ℝ)) ^ (((n - i : ℕ) : ℝ) * r2) *
          Real.sqrt ((n : ℝ) / ((i : ℝ) * ((n - i : ℕ) : ℝ))) := by
      rw [Real.div_rpow hi_pos.le hn_pos.le, Real.div_rpow hni_pos.le hn_pos.le,
        Real.rpow_sub hi_pos, Real.rpow_sub hni_pos, Real.rpow_sub hn_pos,
        ← Real.sqrt_eq_rpow (i : ℝ), ← Real.sqrt_eq_rpow ((n - i : ℕ) : ℝ),
        ← Real.sqrt_eq_rpow (n : ℝ), Real.sqrt_div hn_pos.le, Real.sqrt_mul hi_pos.le,
        show (n : ℝ) ^ ((n : ℝ) * r2) = (n : ℝ) ^ ((i : ℝ) * r2) *
          (n : ℝ) ^ (((n - i : ℕ) : ℝ) * r2) by
            rw [← Real.rpow_add hn_pos, hni_cast]; congr 1; ring]
      field_simp [(Real.rpow_pos_of_pos hn_pos _).ne', (Real.sqrt_pos.mpr hi_pos).ne',
        (Real.sqrt_pos.mpr hni_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
    have hexp_r : Real.exp (((r : ℝ) - 1) ^ 2 / 2) * Real.exp (((r : ℝ) - 1) ^ 2 / 2) /
          Real.exp (((r : ℝ) - 1) ^ 2 / 2) = Real.exp (((r : ℝ) - 1) ^ 2 / 2) :=
      mul_div_cancel_right₀ _ (Real.exp_ne_zero _)
    have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hrf : ∀ k : ℕ, ((r ! : ℕ) : ℝ) ^ (2 * k) ≠ 0 := fun k ↦ pow_ne_zero _ (by positivity)
    rw [show g i * g (n - i) / g n =
        ((r : ℝ) ^ ((i : ℝ) * r + 1 / 2) * (r : ℝ) ^ (((n - i : ℕ) : ℝ) * r + 1 / 2) /
          (r : ℝ) ^ ((n : ℝ) * r + 1 / 2)) *
        (((r ! : ℕ) : ℝ) ^ (2 * n) /
          (((r ! : ℕ) : ℝ) ^ (2 * i) * ((r ! : ℕ) : ℝ) ^ (2 * (n - i)))) *
        (Real.exp ((n : ℝ) * r2) /
          (Real.exp ((i : ℝ) * r2) * Real.exp (((n - i : ℕ) : ℝ) * r2))) *
        (Real.exp (((r : ℝ) - 1) ^ 2 / 2) * Real.exp (((r : ℝ) - 1) ^ 2 / 2) /
          Real.exp (((r : ℝ) - 1) ^ 2 / 2)) *
        (Real.sqrt (2 * Real.pi) / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))) *
        ((i : ℝ) ^ ((i : ℝ) * r2 - 1 / 2) *
          ((n - i : ℕ) : ℝ) ^ (((n - i : ℕ) : ℝ) * r2 - 1 / 2) /
          (n : ℝ) ^ ((n : ℝ) * r2 - 1 / 2)) by
        dsimp only [g]
        field_simp [hs, hrf i, hrf (n - i), hrf n, Real.exp_ne_zero _,
          (Real.rpow_pos_of_pos hr_pos _).ne', (Real.rpow_pos_of_pos hn_pos _).ne'],
      hr_exp, hrfac_exp, hexp_n, hexp_r, hpi_sqrt, hn_base]
    dsimp only [C0]; ring
  have hsqrt_le : Real.sqrt ((n : ℝ) / ((i : ℝ) * ((n - i : ℕ) : ℝ))) ≤ Real.sqrt 2 := by
    refine Real.sqrt_le_sqrt ((div_le_iff₀ (mul_pos hi_pos hni_pos)).mpr ?_)
    have h2ni : (n : ℝ) ≤ 2 * ((n - i : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - i))
    exact h2ni.trans (by gcongr; exact le_mul_of_one_le_left hni_pos.le (by exact_mod_cast hi1))
  have hpows_le : ((i : ℝ) / (n : ℝ)) ^ ((i : ℝ) * r2) *
        (((n - i : ℕ) : ℝ) / (n : ℝ)) ^ (((n - i : ℕ) : ℝ) * r2) ≤ (Real.exp (-r2)) ^ i := by
    have hp_le_q : (i : ℝ) / (n : ℝ) ≤ ((n - i : ℕ) : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i ≤ n - i)) hn_pos.le
    have hp1 := Real.rpow_le_rpow (by positivity) hp_le_q (mul_nonneg hi_pos.le hr2_nn)
    have hq_exp : (((n - i : ℕ) : ℝ) / (n : ℝ)) ≤ Real.exp (-(i : ℝ) / (n : ℝ)) := by
      have hexp := Real.add_one_le_exp (-(i : ℝ) / (n : ℝ))
      rwa [show -(i : ℝ) / (n : ℝ) + 1 = ((n - i : ℕ) : ℝ) / (n : ℝ) by
        rw [hni_cast]; field_simp [hn_pos.ne']; ring] at hexp
    have hmul_pow : (((n - i : ℕ) : ℝ) / (n : ℝ)) ^ ((i : ℝ) * r2) *
          (((n - i : ℕ) : ℝ) / (n : ℝ)) ^ (((n - i : ℕ) : ℝ) * r2) =
        (((n - i : ℕ) : ℝ) / (n : ℝ)) ^ ((n : ℝ) * r2) := by
      rw [← Real.rpow_add (div_pos hni_pos hn_pos), hni_cast]; congr 1; ring
    have hexp_pow : (Real.exp (-(i : ℝ) / (n : ℝ))) ^ ((n : ℝ) * r2) = (Real.exp (-r2)) ^ i := by
      rw [← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
    calc ((i : ℝ) / (n : ℝ)) ^ ((i : ℝ) * r2) *
          (((n - i : ℕ) : ℝ) / (n : ℝ)) ^ (((n - i : ℕ) : ℝ) * r2)
        ≤ (((n - i : ℕ) : ℝ) / (n : ℝ)) ^ ((n : ℝ) * r2) := by rw [← hmul_pow]; gcongr
      _ ≤ (Real.exp (-r2)) ^ i :=
          (Real.rpow_le_rpow (by positivity) hq_exp (mul_nonneg hn_pos.le hr2_nn)).trans_eq
            hexp_pow
  have hpi2 : Real.sqrt 2 / Real.sqrt (2 * Real.pi) = 1 / Real.sqrt Real.pi := by
    rw [Real.sqrt_mul zero_le_two Real.pi]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have hC0_nn : 0 ≤ C0 := by dsimp only [C0]; positivity
  calc ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r
      ≤ a i * a (n - i) / a n := integral_componentCount_le_ratio (by omega : 1 ≤ r) hi1 hin
    _ ≤ 2 * (g i * g (n - i) / g n) := hratio_le
    _ ≤ 2 * (C0 * (Real.exp (-r2)) ^ i * Real.sqrt 2) := by
        rw [hg_simpl]
        have h_prod := mul_le_mul hpows_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
        have h_scaled := mul_le_mul_of_nonneg_left h_prod hC0_nn
        linarith
    _ = C * (Real.exp (-((r : ℝ) - 2))) ^ i := by
        dsimp only [C, C0, r2]
        calc 2 * (Real.sqrt r * Real.exp (((r : ℝ) - 1) ^ 2 / 2) / Real.sqrt (2 * Real.pi) *
              (Real.exp (-((r : ℝ) - 2))) ^ i * Real.sqrt 2)
            = 2 * Real.sqrt r * Real.exp (((r : ℝ) - 1) ^ 2 / 2) *
                (Real.sqrt 2 / Real.sqrt (2 * Real.pi)) * (Real.exp (-((r : ℝ) - 2))) ^ i := by
              ring
          _ = _ := by rw [hpi2]; ring

/-- For `3 ≤ r`, the probability of having a small component of size at most `n / 2` tends to
`0`: $\mathbb{P}_n(S_n \le n / 2) \to 0$. -/
theorem tendsto_probReal_smallestComponentSize_le_half_zero {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ ↦ (uniformMagicSquare n r).real {A | smallestComponentSize A ≤ n / 2})
      atTop (𝓝 0) := by
  obtain ⟨K, C, hK1, hC_pos, hbound⟩ := exists_uniform_bound_integral_componentCount hr
  let q : ℝ := Real.exp (-((r : ℝ) - 2))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith)
  have hmarkov (n : ℕ) (hn : 1 ≤ n) :
      (uniformMagicSquare n r).real {A | smallestComponentSize A ≤ n / 2} ≤
        ∑ i ∈ Finset.Icc 1 (n / 2), ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r := by
    have hpt (A : MagicSquare n r) :
        ({A : MagicSquare n r | smallestComponentSize A ≤ n / 2}).indicator (fun _ ↦ (1 : ℝ)) A ≤
          ∑ i ∈ Finset.Icc 1 (n / 2), (componentCount A i : ℝ) := by
      by_cases hA : smallestComponentSize A ≤ n / 2
      · rw [Set.indicator_of_mem hA]
        obtain ⟨h1, hpos⟩ := componentCount_smallestComponentSize_pos hn (by omega) A
        exact (Nat.one_le_cast.mpr hpos).trans (Finset.single_le_sum
          (f := fun i ↦ (componentCount A i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
          (Finset.mem_Icc.mpr ⟨h1, hA⟩))
      · rw [Set.indicator_of_notMem hA]
        exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hint_mono := integral_mono ((integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete)
      (Integrable.of_finite (μ := uniformMagicSquare n r)) hpt
    rw [show (fun _ : MagicSquare n r ↦ (1 : ℝ)) = 1 from rfl,
      integral_indicator_one MeasurableSet.of_discrete,
      integral_finsetSum _ fun _ _ ↦ Integrable.of_finite (μ := uniformMagicSquare n r)]
      at hint_mono
    exact hint_mono
  rw [Metric.tendsto_nhds]; intro ε hε
  have hq_lim : Tendsto (fun l : ℕ ↦ C * q ^ (l + 1) / (1 - q)) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun l : ℕ ↦ q ^ (l + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).comp (tendsto_add_atTop_nat 1)
    simpa only [mul_zero, zero_div] using (hpow0.const_mul C).div_const (1 - q)
  obtain ⟨l, hlK, hl_small⟩ := ((eventually_ge_atTop K).and
    ((tendsto_order.mp hq_lim).2 (ε / 2) (half_pos hε))).exists
  have hhead_lim : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 l,
      ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r) atTop (𝓝 0) := by
    have h0 : (∑ _i ∈ Finset.Icc 1 l, (0 : ℝ)) = 0 := by simp
    refine h0 ▸ tendsto_finsetSum (Finset.Icc 1 l) fun i hi ↦ ?_
    have hres := tendsto_integral_componentCount (by omega : 2 ≤ r) (Finset.mem_Icc.mp hi).1
    rwa [ite_eq_right (by omega : r ≠ 2)] at hres
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hhead_lim).2 (ε / 2) (half_pos hε)]
    with n hn1 hn_head
  have hsplit : ∑ i ∈ Finset.Icc 1 (n / 2),
        ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r ≤
      (∑ i ∈ Finset.Icc 1 l, ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r) +
        C * q ^ (l + 1) / (1 - q) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (n / 2)) (· ≤ l)]
    have hle1 : ∑ i ∈ (Finset.Icc 1 (n / 2)).filter (· ≤ l),
          ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r ≤
        ∑ i ∈ Finset.Icc 1 l, ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1,
          (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    have hgeom : ∑ j ∈ Finset.range (n / 2 + 1), q ^ j ≤ 1 / (1 - q) := by
      rw [geom_sum_eq hq_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right
        (sub_le_self 1 (pow_nonneg hq_pos.le _)) (sub_pos.mpr hq_lt1).le
    have hle2 : ∑ i ∈ (Finset.Icc 1 (n / 2)).filter (fun i ↦ ¬ i ≤ l),
          ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r ≤
        C * q ^ (l + 1) / (1 - q) := by
      calc ∑ i ∈ (Finset.Icc 1 (n / 2)).filter (fun i ↦ ¬ i ≤ l),
              ∫ A, (componentCount A i : ℝ) ∂uniformMagicSquare n r
          ≤ ∑ i ∈ (Finset.Icc 1 (n / 2)).filter (fun i ↦ ¬ i ≤ l), C * q ^ i :=
            Finset.sum_le_sum fun i hi ↦ hbound n i (by
              have := (Finset.mem_filter.mp hi).2; omega)
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
        _ ≤ ∑ i ∈ (Finset.range (n / 2 + 1)).image (l + 1 + ·), C * q ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_image.mpr ⟨i - (l + 1),
              Finset.mem_range.mpr (by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2; omega),
              by have := (Finset.mem_filter.mp hi).2; omega⟩) (fun _ _ _ ↦ by positivity)
        _ = C * q ^ (l + 1) * ∑ j ∈ Finset.range (n / 2 + 1), q ^ j := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
        _ ≤ C * q ^ (l + 1) / (1 - q) :=
            (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
    exact add_le_add hle1 hle2
  have hlt_ε : (uniformMagicSquare n r).real {A | smallestComponentSize A ≤ n / 2} < ε :=
    lt_of_le_of_lt ((hmarkov n hn1).trans hsplit)
      ((add_lt_add hn_head hl_small).trans_eq (add_halves ε))
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]

private lemma smallestComponentSize_eq_n_or_le_half {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (A : MagicSquare n r) :
    smallestComponentSize A = n ∨ smallestComponentSize A ≤ n / 2 := by
  by_contra h; push Not at h; obtain ⟨hne_n, hgt_half⟩ := h
  let s := smallestComponentSize A
  obtain ⟨hs1, hs_pos⟩ := componentCount_smallestComponentSize_pos hn hr A
  have hs_le := smallestComponentSize_le hn hr A
  have hsum := sum_mul_componentCount_eq hr A
  have hs_mem : s ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hs1, hs_le⟩
  have hs_mul_le : s * componentCount A s ≤ n :=
    (Finset.single_le_sum (f := fun k ↦ k * componentCount A k) (fun _ _ ↦ Nat.zero_le _)
      hs_mem).trans hsum.le
  have hcs1 : componentCount A s = 1 := by
    have hcs_pos : 0 < componentCount A s := hs_pos
    by_contra hne1
    have h2s : 2 * s ≤ n :=
      (Nat.mul_le_mul_left s (by omega : 2 ≤ componentCount A s)).trans hs_mul_le |>.trans_eq'
        (mul_comm s 2)
    omega
  have hrest_pos : 0 < ∑ k ∈ (Finset.Icc 1 n).erase s, k * componentCount A k := by
    have hsplit := Finset.add_sum_erase (Finset.Icc 1 n) (fun k ↦ k * componentCount A k) hs_mem
    rw [hcs1, mul_one, hsum] at hsplit; omega
  obtain ⟨k, hk_mem, hk_pos⟩ : ∃ k ∈ (Finset.Icc 1 n).erase s, 0 < k * componentCount A k := by
    by_contra hzero; push Not at hzero
    have : ∑ k ∈ (Finset.Icc 1 n).erase s, k * componentCount A k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ Nat.eq_zero_of_le_zero (hzero k hk)
    omega
  have hk_ne : k ≠ s := (Finset.mem_erase.mp hk_mem).1
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_erase.mp hk_mem).2).1
  have hk_cnt : 0 < componentCount A k := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hk_pos
  have hs_le_k : s ≤ k := Nat.sInf_le ⟨hk1, hk_cnt⟩
  have hsk_le : s * componentCount A s + k * componentCount A k ≤ n := by
    have h1 := Finset.add_sum_erase (Finset.Icc 1 n) (fun j ↦ j * componentCount A j) hs_mem
    have h2 := Finset.add_sum_erase ((Finset.Icc 1 n).erase s)
      (fun j ↦ j * componentCount A j) hk_mem
    omega
  rw [hcs1, mul_one] at hsk_le
  have hk_mul_ge : k ≤ k * componentCount A k := Nat.le_mul_of_pos_right k hk_cnt
  omega

/-- **Theorem `\label{rgeq3}`**: for `3 ≤ r`, $\mathbb{P}_n(S_n = n) \to 1$ as $n \to \infty$. -/
theorem tendsto_probReal_smallestComponentSize_eq_n {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ ↦ (uniformMagicSquare n r).real {A | smallestComponentSize A = n})
      atTop (𝓝 1) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (uniformMagicSquare n r).real {A | smallestComponentSize A = n} =
        1 - (uniformMagicSquare n r).real {A | smallestComponentSize A ≤ n / 2} := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcompl : ({A : MagicSquare n r | smallestComponentSize A = n})ᶜ =
        {A | smallestComponentSize A ≤ n / 2} := by
      ext A; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact ⟨fun hne ↦ (smallestComponentSize_eq_n_or_le_half hn (by omega) A).resolve_left hne,
        fun hle heq_n ↦ by have := heq_n ▸ hle; omega⟩
    have hadd := measureReal_add_measureReal_compl (μ := uniformMagicSquare n r)
      (MeasurableSet.of_discrete (s := {A : MagicSquare n r | smallestComponentSize A = n}))
    rw [probReal_univ, hcompl] at hadd
    linarith
  have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    (tendsto_probReal_smallestComponentSize_le_half_zero hr)
  rw [sub_zero] at hlim
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-- **Theorem `\label{rgeq3}` (irreducibility probability)**: for `3 ≤ r`,
$\mathbb{P}_n(\mathcal{A}_n \text{ is irreducible}) \to 1$ as $n \to \infty$. -/
theorem tendsto_probReal_isIrreducible {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ ↦ (uniformMagicSquare n r).real {A | IsIrreducible A}) atTop (𝓝 1) := by
  refine (tendsto_probReal_smallestComponentSize_eq_n hr).congr'
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  congr 1; ext A
  exact smallestComponentSize_eq_n_iff_isIrreducible hn (by omega) A

/-- **Remark (`main.tex` L321–323)**: for `3 ≤ r`, $f(n, r) / H(n, r) \to 1$ as $n \to \infty$. -/
theorem tendsto_irreducibleCount_div_magicSquareCount {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ ↦ (irreducibleCount n r : ℝ) / (magicSquareCount n r : ℝ))
      atTop (𝓝 1) := by
  refine (tendsto_probReal_isIrreducible hr).congr fun n ↦ ?_
  rw [uniformMagicSquare_real_apply, irreducibleCount_def, ← Nat.card_eq_fintype_card,
    Set.ncard_def]
  rfl

/-- **Remark (`main.tex` L321–323, asymptotic equivalence)**: for `3 ≤ r`,
$f(n, r) \sim H(n, r)$ as $n \to \infty$. -/
theorem irreducibleCount_isEquivalent_magicSquareCount {r : ℕ} (hr : 3 ≤ r) :
    (fun n : ℕ ↦ (irreducibleCount n r : ℝ)) ~[atTop]
      fun n : ℕ ↦ (magicSquareCount n r : ℝ) :=
  (isEquivalent_iff_tendsto_one (Eventually.of_forall fun n ↦
    (Nat.cast_pos.mpr (magicSquareCount_pos n r)).ne')).mpr
    (tendsto_irreducibleCount_div_magicSquareCount hr)

/-- **Logarithmic-condition failure for `r ≥ 3` (`main.tex` L207)**: for `3 ≤ r` and `0 < x`,
$i \cdot \frac{f(i, r) x^i}{(i!)^2} \to \infty$ as $i \to \infty$. -/
theorem tendsto_mul_irreducibleCount_mul_pow_div_sq_factorial {r : ℕ} (hr : 3 ≤ r)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i : ℕ ↦
        (i : ℝ) * ((irreducibleCount i r : ℝ) * x ^ i / (((i ! : ℕ) : ℝ) ^ 2)))
      atTop atTop := by
  have hratio := (tendsto_order.mp (tendsto_irreducibleCount_div_magicSquareCount hr)).1
    (1 / 2) (by norm_num)
  have hf_half : ∀ᶠ i : ℕ in atTop,
      (magicSquareCount i r : ℝ) / 2 ≤ (irreducibleCount i r : ℝ) := by
    filter_upwards [hratio] with i hi
    have hH : (0 : ℝ) < magicSquareCount i r := Nat.cast_pos.mpr (magicSquareCount_pos i r)
    rw [lt_div_iff₀ hH] at hi; linarith
  have hexp_gt := eventually_exp_lt_magicSquareCount_div_sq_factorial hr (|Real.log x| + 1)
  have hlb : ∀ᶠ i : ℕ in atTop, (i : ℝ) / 2 ≤
      (i : ℝ) * ((irreducibleCount i r : ℝ) * x ^ i / (((i ! : ℕ) : ℝ) ^ 2)) := by
    filter_upwards [hf_half, hexp_gt] with i hfi hHi
    have hpow : Real.exp (-|Real.log x| * (i : ℝ)) ≤ x ^ i := by
      calc Real.exp (-|Real.log x| * (i : ℝ)) = (Real.exp (-|Real.log x|)) ^ i := by
            rw [mul_comm, Real.exp_nat_mul]
        _ ≤ (Real.exp (Real.log x)) ^ i :=
            pow_le_pow_left₀ (Real.exp_pos _).le
              (Real.exp_le_exp.mpr (neg_abs_le (Real.log x))) i
        _ = x ^ i := by rw [Real.exp_log hx]
    have hterm1 : Real.exp (i : ℝ) / 2 ≤
        (irreducibleCount i r : ℝ) * x ^ i / (((i ! : ℕ) : ℝ) ^ 2) := by
      have hexp_prod : Real.exp ((|Real.log x| + 1) * (i : ℝ)) *
            Real.exp (-|Real.log x| * (i : ℝ)) = Real.exp (i : ℝ) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (i : ℝ) / 2
          = (Real.exp ((|Real.log x| + 1) * (i : ℝ)) / 2) *
              Real.exp (-|Real.log x| * (i : ℝ)) := by rw [← hexp_prod]; ring
        _ ≤ ((magicSquareCount i r : ℝ) / (((i ! : ℕ) : ℝ) ^ 2)) / 2 * x ^ i :=
            mul_le_mul (div_le_div_of_nonneg_right hHi.le zero_le_two) hpow
              (Real.exp_pos _).le (by positivity)
        _ = ((magicSquareCount i r : ℝ) / 2) * x ^ i / (((i ! : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ (irreducibleCount i r : ℝ) * x ^ i / (((i ! : ℕ) : ℝ) ^ 2) := by gcongr
    have h1 : (1 : ℝ) ≤ Real.exp (i : ℝ) := Real.one_le_exp (Nat.cast_nonneg i)
    calc (i : ℝ) / 2 = (i : ℝ) * (1 / 2) := by ring
      _ ≤ (i : ℝ) * (Real.exp (i : ℝ) / 2) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm1 (Nat.cast_nonneg i)
  exact tendsto_atTop_mono' atTop hlb (tendsto_natCast_atTop_atTop.atTop_div_const zero_lt_two)

/-- **Logarithmic-condition failure for `r ≥ 3` on `ℕ+` (`main.tex` L207)**: for `3 ≤ r` and
`0 < x`, $i \cdot \frac{f(i, r) x^i}{(i!)^2} \to \infty$ as $i \to \infty$ in `ℕ+`. -/
theorem tendsto_pnat_mul_irreducibleCount_mul_pow_div_sq_factorial {r : ℕ} (hr : 3 ≤ r)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i : ℕ+ ↦
        (i : ℝ) * ((irreducibleCount i r : ℝ) * x ^ (i : ℕ) / (((i : ℕ)! : ℝ) ^ 2)))
      atTop atTop :=
  (tendsto_mul_irreducibleCount_mul_pow_div_sq_factorial hr hx).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 1, by positivity⟩, fun _ hi ↦
      le_trans (le_max_left b 1) hi⟩)

/-- **Paragraph (`main.tex` L326–328)**: for `3 ≤ r`, $\mathbb{P}_n(C(\mathcal{A}_n) = 1) \to 1$
as $n \to \infty$. -/
theorem tendsto_prob_totalComponents_eq_one {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ ↦ (uniformMagicSquare n r).real {A | totalComponents A = 1})
      atTop (𝓝 1) := by
  refine (tendsto_probReal_isIrreducible hr).congr fun n ↦ ?_
  congr 1; ext A
  exact isIrreducible_iff_totalComponents_eq_one (by omega) A

private lemma tendsto_probReal_totalComponents_ne_one {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ ↦ (uniformMagicSquare n r).real ({A | totalComponents A = 1}ᶜ))
      atTop (𝓝 0) := by
  have hcompl (n : ℕ) : (uniformMagicSquare n r).real ({A | totalComponents A = 1}ᶜ) =
      1 - (uniformMagicSquare n r).real {A | totalComponents A = 1} := by
    have hadd := measureReal_add_measureReal_compl (μ := uniformMagicSquare n r)
      (MeasurableSet.of_discrete (s := {A : MagicSquare n r | totalComponents A = 1}))
    rw [probReal_univ] at hadd; linarith
  simp_rw [hcompl]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_prob_totalComponents_eq_one hr)

/-- **Convergence in probability (`main.tex` L326–328)**: for `3 ≤ r` and any `ε > 0`,
$\mathbb{P}_n(|C(\mathcal{A}_n) - 1| \ge \varepsilon) \to 0$ as $n \to \infty$. -/
theorem tendsto_probReal_abs_totalComponents_sub_one_ge {r : ℕ} (hr : 3 ≤ r) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        (uniformMagicSquare n r).real {A | ε ≤ |(totalComponents A : ℝ) - 1|})
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_probReal_totalComponents_ne_one hr) (fun _ ↦ measureReal_nonneg) fun _ ↦
    measureReal_mono fun _ hA heq ↦ by
      rw [Set.mem_ofPred_eq, heq, Nat.cast_one, sub_self, abs_zero] at hA; linarith

/-- **Weak convergence of total components (`main.tex` L326–328)**: for `3 ≤ r`,
$C(\mathcal{A}_n) \xrightarrow{d} 1$ on `ℕ`. -/
theorem tendstoInDistribution_totalComponents_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    TendstoInDistribution
      (fun (n : ℕ) (A : MagicSquare n r) ↦ totalComponents A)
      atTop id (fun n ↦ uniformMagicSquare n r) (Measure.dirac 1) := by
  refine tendstoInDistribution_discrete_of_forall_tendsto_singleton
    (fun _ ↦ measurable_of_ms _) fun m ↦ ?_
  by_cases hm : m = 1
  · subst hm
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, ENNReal.toReal_one]
    exact tendsto_prob_totalComponents_eq_one hr
  · rw [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simpa [eq_comm] using hm), ENNReal.toReal_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_probReal_totalComponents_ne_one hr) (fun _ ↦ measureReal_nonneg) fun _ ↦
      measureReal_mono fun _ hA heq ↦ hm (hA.symm.trans heq)

end IrreducibleThreeLe

end Papers.arxiv_2410_10334.MagicSquare
