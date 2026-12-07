module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guangping Liang, Yu Zhang, and Haode Zuo, "Additive and subtractive bases of Z_m in average",
arXiv:2407.02344 (v1, 2024-07-02), https://arxiv.org/abs/2407.02344. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes

/-!
# Prime Number Theorem and Asymptotic Interval Prime Extraction

This module formalizes the Prime Number Theorem for the integer-floor prime counting function
$\pi(\lfloor x \rfloor_+)$ and derives asymptotic prime-extraction lemmas in open intervals
$(\alpha x, \beta x)$ and $(\alpha \sqrt{m}, \beta \sqrt{m})$ for $0 < \alpha < \beta$.

## Main declarations

* `Papers.arxiv_2407_02344.primeCounting_floor_isEquivalent_div_log_paper`
* `Papers.arxiv_2407_02344.tendsto_primeCounting_div_div_log_paper`
* `Papers.arxiv_2407_02344.eventually_exists_prime_between_mul`
* `Papers.arxiv_2407_02344.exists_prime_between_mul`
* `Papers.arxiv_2407_02344.eventually_exists_prime_between_mul_sqrt`

## Source correspondence

* `main.tex` (`arXiv:2407.02344v2`):
  * Section 2, Lemma 2.2 (lines 199–205):
    `Papers.arxiv_2407_02344.primeCounting_floor_isEquivalent_div_log_paper`,
    `Papers.arxiv_2407_02344.tendsto_primeCounting_div_div_log_paper`.
  * Section 2 (lines 346–353) and Section 3 (lines 453–460), interval prime extraction from the
    Prime Number Theorem:
    `Papers.arxiv_2407_02344.eventually_exists_prime_between_mul`,
    `Papers.arxiv_2407_02344.exists_prime_between_mul`,
    `Papers.arxiv_2407_02344.eventually_exists_prime_between_mul_sqrt`.
-/

@[expose] public section

open scoped Asymptotics

namespace Papers.arxiv_2407_02344

/-- **The Prime Number Theorem**: the prime counting function $\pi(\lfloor x \rfloor_+)$ is
asymptotically equivalent to $x / \log x$ as $x \to \infty$. -/
theorem primeCounting_floor_isEquivalent_div_log_paper :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[Filter.atTop]
      (fun x : ℝ ↦ x / Real.log x) := by
  have hne : ∀ᶠ x : ℝ in Filter.atTop, x / Real.log x ≠ 0 :=
    (Filter.eventually_ge_atTop (2 : ℝ)).mono fun x hx ↦
      (_root_.div_pos (by linarith) (Real.log_pos (by linarith))).ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr
    Nat.tendsto_primeCounting_floor_div_div_log

/-- **The Prime Number Theorem (limit form)**: $\frac{\pi(\lfloor x \rfloor_+)}{x / \log x} \to 1$
as $x \to \infty$. -/
theorem tendsto_primeCounting_div_div_log_paper :
    Filter.Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      Filter.atTop (nhds 1) :=
  Nat.tendsto_primeCounting_floor_div_div_log

private lemma eventually_two_le_and_two_le_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, (2 : ℝ) ≤ x ∧ (2 : ℝ) ≤ c * x := by
  filter_upwards [Filter.eventually_ge_atTop (max 2 (2 / c))] with x hx
  refine ⟨(le_max_left _ _).trans hx, ?_⟩
  have hdiv : 2 / c ≤ x := (le_max_right _ _).trans hx
  calc (2 : ℝ) = c * (2 / c) := by field_simp [hc.ne']
    _ ≤ c * x := mul_le_mul_of_nonneg_left hdiv hc.le

private lemma tendsto_log_div_log_mul_left {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ ↦ Real.log x / Real.log (c * x)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun x : ℝ ↦ Real.log c * (Real.log x)⁻¹ + 1)
      Filter.atTop (nhds (Real.log c * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero
  rw [inv_one] at hinv2
  refine hinv2.congr' ?_
  filter_upwards [eventually_two_le_and_two_le_mul hc] with x ⟨hx2, _⟩
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.log_mul hc.ne' hx0.ne']
  field_simp [hlogx]

private lemma tendsto_primeCounting_floor_mul_div_div_log {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (x / Real.log x))
      Filter.atTop (nhds c) := by
  have hPNTc :
      Filter.Tendsto
        (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / ((c * x) / Real.log (c * x)))
        Filter.atTop (nhds 1) :=
    Nat.tendsto_primeCounting_floor_div_div_log.comp (Filter.tendsto_id.const_mul_atTop hc)
  have hprod := (hPNTc.mul (tendsto_log_div_log_mul_left hc)).const_mul c
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_two_le_and_two_le_mul hc] with x ⟨hx2, hcx2⟩
  have hx0 : x ≠ 0 := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [hc.ne', hx0, hlogx, hlogcx]

/-- For any real numbers $0 < \alpha < \beta$, eventually as $x \to \infty$ there exists a prime
$p$ with $\alpha x < p < \beta x$. -/
theorem eventually_exists_prime_between_mul {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∀ᶠ x : ℝ in Filter.atTop, ∃ p : ℕ, Nat.Prime p ∧ α * x < (p : ℝ) ∧ (p : ℝ) < β * x := by
  let α' : ℝ := (2 * α + β) / 3
  let β' : ℝ := (α + 2 * β) / 3
  have hα' : α < α' := by dsimp only [α']; linarith
  have hα'_pos : 0 < α' := hα.trans hα'
  have hα'β' : α' < β' := by dsimp only [α', β']; linarith
  have hβ' : β' < β := by dsimp only [β']; linarith
  have hβ'_pos : 0 < β' := hα'_pos.trans hα'β'
  have hdiff :
      Filter.Tendsto
        (fun x : ℝ ↦
          ((Nat.primeCounting ⌊β' * x⌋₊ : ℝ) - (Nat.primeCounting ⌊α' * x⌋₊ : ℝ)) /
            (x / Real.log x))
        Filter.atTop (nhds (β' - α')) := by
    have hsub :=
      (tendsto_primeCounting_floor_mul_div_div_log hβ'_pos).sub
        (tendsto_primeCounting_floor_mul_div_div_log hα'_pos)
    exact hsub.congr fun x ↦ (sub_div _ _ _).symm
  have hpos_ev :
      ∀ᶠ x : ℝ in Filter.atTop,
        0 < ((Nat.primeCounting ⌊β' * x⌋₊ : ℝ) - (Nat.primeCounting ⌊α' * x⌋₊ : ℝ)) /
          (x / Real.log x) :=
    hdiff.eventually (Ioi_mem_nhds (_root_.sub_pos.mpr hα'β'))
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hpos_ev] with x hx2 hpos
  have hx_pos : 0 < x := by linarith
  have hquot_pos : 0 < x / Real.log x := _root_.div_pos hx_pos (Real.log_pos (by linarith))
  have hy_nn : 0 ≤ (β' - α') * x := mul_nonneg (sub_nonneg.mpr hα'β'.le) hx_pos.le
  have hsum_eq : α' * x + (β' - α') * x = β' * x := by ring
  have hcard_pos_real :
      0 < (((Finset.Ioc ⌊α' * x⌋₊ ⌊β' * x⌋₊).filter Nat.Prime).card : ℝ) := by
    have hcard_eq := Nat.cast_card_primes_Ioc_floor_eq_primeCounting_sub (α' * x) hy_nn
    rw [hsum_eq] at hcard_eq
    rw [hcard_eq]
    exact (div_pos_iff_of_pos_right hquot_pos).mp hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos_real)
  rw [← hsum_eq] at hp
  have hmem := (Nat.mem_primes_Ioc_floor_iff (mul_nonneg hα'_pos.le hx_pos.le) hy_nn).mp hp
  rw [hsum_eq] at hmem
  exact ⟨p, hmem.1, (mul_lt_mul_of_pos_right hα' hx_pos).trans hmem.2.1,
    hmem.2.2.trans_lt (mul_lt_mul_of_pos_right hβ' hx_pos)⟩

/-- For any real numbers $0 < \alpha < \beta$, there exists $X_0 > 0$ such that for every real
$x \ge X_0$, there exists a prime $p$ with $\alpha x < p < \beta x$. -/
theorem exists_prime_between_mul {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ α * x < (p : ℝ) ∧ (p : ℝ) < β * x := by
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (eventually_exists_prime_between_mul hα hαβ)
  exact ⟨max X₁ 1, lt_max_of_lt_right zero_lt_one, fun x hx ↦ hX₁ x ((le_max_left X₁ 1).trans hx)⟩

/-- For any real numbers $0 < \alpha < \beta$, eventually as $m \to \infty$ over $\mathbb{N}$ there
exists a prime $p$ with $\alpha \sqrt{m} < p < \beta \sqrt{m}$. -/
theorem eventually_exists_prime_between_mul_sqrt {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ p : ℕ, Nat.Prime p ∧
        α * Real.sqrt (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < β * Real.sqrt (m : ℝ) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_exists_prime_between_mul hα hαβ)

end Papers.arxiv_2407_02344
