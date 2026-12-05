module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Segert, "A proof that HT is more
   likely to outnumber HH than vice versa in a sequence of n coin flips", arXiv:2405.16660,
   https://arxiv.org/abs/2405.16660v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_16660.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First Proof of Positivity via Strictly Absolutely Monotonic Functions

This module formalizes the analytic positivity argument from Simon Segert's preprint
`arXiv:2405.16660v1` (*"A proof that HT is more likely to outnumber HH than vice versa in a
sequence of n coin flips"*):

1. **`k`-samo and samo functions**: `IsKSamo g k` (`g` is real-analytic at `0`, with
   `iteratedDeriv i g 0 ≥ 0` for `i < k` and `iteratedDeriv i g 0 > 0` for `i ≥ k`) and
   `IsSamo g := IsKSamo g 0`.
2. **Closure properties**: stability of `k`-samo under addition, positive scalar scaling,
   subtracting `f 0`, multiplication (`(k₁ + k₂)`-samo), composition with `Real.exp` (via Faà di
   Bruno's formula), lifting from `Real.log ∘ f` to `f` when `f` is positive near `0`, and
   integration `∫ t in 0..x, f t` (`(k + 1)`-samo).
3. **Logarithmic derivative reduction**: the auxiliary rational function `samoAuxH`, the
   logarithmic derivative identity for `log √((1 - t) / ((1 - 2t)(2t² + t + 1)))`, and
   reduction of `IsKSamo genFuncReal 3` to `IsSamo samoAuxH`.
4. **Taylor coefficients of `samoAuxH`**: explicit evaluation `2 * (samoPhi ^ n).re + 2 ^ n`
   where `samoPhi = (-1 + √(-7)) / 2`, strict positivity for all `n : ℕ`, and the resulting
   `IsKSamo genFuncReal 3` and Taylor-coefficient positivity for all `n ≥ 3`.

## Main declarations

- `Papers.arxiv_2405_16660.IsKSamo`, `Papers.arxiv_2405_16660.IsSamo`
- `Papers.arxiv_2405_16660.IsKSamo.add`, `Papers.arxiv_2405_16660.IsKSamo.const_smul`,
  `Papers.arxiv_2405_16660.IsKSamo.sub_const_zero`, `Papers.arxiv_2405_16660.IsKSamo.mul`,
  `Papers.arxiv_2405_16660.IsKSamo.of_log_comp`, `Papers.arxiv_2405_16660.IsKSamo.integral`
- `Papers.arxiv_2405_16660.samoAuxH`, `Papers.arxiv_2405_16660.hasDerivAt_log_sqrt_rat`,
  `Papers.arxiv_2405_16660.isKSamo_genFuncReal_of_isSamo_samoAuxH`
- `Papers.arxiv_2405_16660.samoPhi`, `Papers.arxiv_2405_16660.taylorCoeff_samoAuxH`,
  `Papers.arxiv_2405_16660.samoAuxH_coeff_pos`, `Papers.arxiv_2405_16660.isSamo_samoAuxH`
- `Papers.arxiv_2405_16660.isKSamo_genFuncReal_three`,
  `Papers.arxiv_2405_16660.forall_ge_three_iteratedDeriv_genFuncReal_pos`,
  `Papers.arxiv_2405_16660.forall_ge_three_taylorCoeff_genFuncReal_pos`

## Source correspondence

- `main.tex` (`arXiv:2405.16660v1`):
  - Section 3.2 (First proof of positivity): `IsKSamo`, `IsSamo`, closure properties,
    `samoAuxH`, `isKSamo_genFuncReal_of_isSamo_samoAuxH`, `samoPhi`, `taylorCoeff_samoAuxH`,
    `isSamo_samoAuxH`, `isKSamo_genFuncReal_three`,
    `forall_ge_three_taylorCoeff_genFuncReal_pos`.
  - Section 5.3 (Appendix — logarithmic derivative): `hasDerivAt_log_sqrt_rat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_16660

open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal Nat Topology

section SamoDefinition

/-- A real function `g : ℝ → ℝ` is `k`-samo (`k`-strictly absolutely monotonic at the origin) if
it is real-analytic at `0`, its derivatives of order `i < k` at `0` are nonnegative, and its
derivatives of order `i ≥ k` at `0` are strictly positive. -/
def IsKSamo (g : ℝ → ℝ) (k : ℕ) : Prop :=
  AnalyticAt ℝ g 0 ∧ (∀ i < k, 0 ≤ iteratedDeriv i g 0) ∧ (∀ i ≥ k, 0 < iteratedDeriv i g 0)

/-- A real function `g : ℝ → ℝ` is samo (strictly absolutely monotonic at the origin) if it is
`0`-samo, i.e., real-analytic at `0` with strictly positive derivatives of all orders at `0`. -/
def IsSamo (g : ℝ → ℝ) : Prop :=
  IsKSamo g 0

/-- Definitional unfolding of `IsKSamo`. -/
theorem isKSamo_def (g : ℝ → ℝ) (k : ℕ) :
    IsKSamo g k ↔
      AnalyticAt ℝ g 0 ∧ (∀ i < k, 0 ≤ iteratedDeriv i g 0) ∧
        (∀ i ≥ k, 0 < iteratedDeriv i g 0) :=
  Iff.rfl

/-- Definitional unfolding of `IsSamo`. -/
theorem isSamo_def (g : ℝ → ℝ) : IsSamo g ↔ IsKSamo g 0 := Iff.rfl

/-- Characterization of `IsSamo` in terms of analyticity and strict positivity of all iterated
derivatives at `0`. -/
@[simp]
theorem isSamo_iff (g : ℝ → ℝ) :
    IsSamo g ↔ AnalyticAt ℝ g 0 ∧ ∀ i : ℕ, 0 < iteratedDeriv i g 0 := by
  rw [isSamo_def, isKSamo_def]
  constructor
  · rintro ⟨ha, -, hpos⟩
    exact ⟨ha, fun i ↦ hpos i (Nat.zero_le i)⟩
  · rintro ⟨ha, hpos⟩
    exact ⟨ha, fun i hi ↦ False.elim (Nat.not_lt_zero i hi), fun i _ ↦ hpos i⟩

/-- A `k`-samo function is real-analytic at `0`. -/
theorem IsKSamo.analyticAt {g : ℝ → ℝ} {k : ℕ} (hg : IsKSamo g k) : AnalyticAt ℝ g 0 :=
  hg.1

/-- A `k`-samo function is smooth of any order `n` at `0`. -/
theorem IsKSamo.contDiffAt {g : ℝ → ℝ} {k : ℕ} (hg : IsKSamo g k) {n : ℕ∞ω} :
    ContDiffAt ℝ n g 0 :=
  hg.1.contDiffAt

/-- For `i < k`, the `i`-th derivative of a `k`-samo function at `0` is nonnegative. -/
theorem IsKSamo.nonneg_of_lt {g : ℝ → ℝ} {k : ℕ} (hg : IsKSamo g k) {i : ℕ} (hi : i < k) :
    0 ≤ iteratedDeriv i g 0 :=
  hg.2.1 i hi

/-- For `k ≤ i`, the `i`-th derivative of a `k`-samo function at `0` is strictly positive. -/
theorem IsKSamo.pos {g : ℝ → ℝ} {k : ℕ} (hg : IsKSamo g k) {i : ℕ} (hi : k ≤ i) :
    0 < iteratedDeriv i g 0 :=
  hg.2.2 i hi

/-- Every iterated derivative at `0` of a `k`-samo function is nonnegative. -/
theorem IsKSamo.nonneg {g : ℝ → ℝ} {k : ℕ} (hg : IsKSamo g k) (i : ℕ) :
    0 ≤ iteratedDeriv i g 0 := by
  rcases lt_or_ge i k with hi | hi
  · exact hg.nonneg_of_lt hi
  · exact (hg.pos hi).le

/-- Monotonicity of `IsKSamo` in the threshold index `k`. -/
theorem isKSamo_mono {g : ℝ → ℝ} {k₁ k₂ : ℕ} (hg : IsKSamo g k₁) (h : k₁ ≤ k₂) :
    IsKSamo g k₂ :=
  ⟨hg.1, fun _ _ ↦ hg.nonneg _, fun _ hi ↦ hg.pos (h.trans hi)⟩

/-- Local equality around `0` preserves `IsKSamo`. -/
theorem IsKSamo.congr {f g : ℝ → ℝ} {k : ℕ} (hf : IsKSamo f k) (hfg : f =ᶠ[𝓝 0] g) :
    IsKSamo g k := by
  have heq : ∀ i : ℕ, iteratedDeriv i g 0 = iteratedDeriv i f 0 :=
    fun i ↦ (hfg.symm.iteratedDeriv i).eq_of_nhds
  refine ⟨hf.1.congr hfg, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [heq i]; exact hf.nonneg_of_lt hi
  · rw [heq i]; exact hf.pos hi

/-- The `n`-th iterated derivative at `0` of a function with power series `p` on a ball equals
`n! * p.coeff n`. -/
private theorem hasFPowerSeriesOnBall_iteratedDeriv_zero_eq {g : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall g p 0 r)
    (n : ℕ) : iteratedDeriv n g 0 = (n.factorial : ℝ) * p.coeff n := by
  have h := hp.factorial_smul (1 : ℝ) n
  simp only [nsmul_eq_mul] at h
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have hcoeff : p.coeff n = p n (fun _ ↦ 1) := rfl
  rw [hcoeff, ← h]

/-- The Taylor coefficient `iteratedDeriv n g 0 / n!` of a function with power series `p` at `0`
equals `p.coeff n`. -/
private theorem hasFPowerSeriesAt_taylorCoeff_eq {g : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt g p 0) (n : ℕ) :
    iteratedDeriv n g 0 / (n.factorial : ℝ) = p.coeff n := by
  obtain ⟨r, hr⟩ := hp
  rw [hasFPowerSeriesOnBall_iteratedDeriv_zero_eq hr n]
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hne]

/-- Characterization of `IsKSamo g k` in terms of a convergent power series expansion around `0`
with nonnegative coefficients below `k` and strictly positive coefficients from `k` onward. -/
theorem isKSamo_iff_exists_powerSeries (g : ℝ → ℝ) (k : ℕ) :
    IsKSamo g k ↔
      ∃ (c : ℕ → ℝ) (r : ℝ), 0 < r ∧
        (∀ x : ℝ, |x| < r → HasSum (fun n ↦ c n * x ^ n) (g x)) ∧
        (∀ i < k, 0 ≤ c i) ∧ (∀ i ≥ k, 0 < c i) := by
  constructor
  · rintro ⟨⟨p, r, hp⟩, hnn, hpos⟩
    obtain ⟨r', _, hr'₀, hr'r⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp.r_pos
    have hr'_pos : 0 < r' := ENNReal.ofReal_pos.mp hr'₀
    refine ⟨p.coeff, r', hr'_pos, fun x hx ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hx_eb : x ∈ Metric.eball (0 : ℝ) r := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
        exact ((ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr hx).trans hr'r
      have hsum := hp.hasSum hx_eb
      simpa [zero_add, smul_eq_mul, mul_comm] using hsum
    · have hder := hasFPowerSeriesOnBall_iteratedDeriv_zero_eq hp i
      have hfac : (0 : ℝ) < i.factorial := Nat.cast_pos.mpr i.factorial_pos
      have hi_nn : 0 ≤ (i.factorial : ℝ) * p.coeff i := hder ▸ hnn i hi
      exact nonneg_of_mul_nonneg_right hi_nn hfac
    · have hder := hasFPowerSeriesOnBall_iteratedDeriv_zero_eq hp i
      have hfac : (0 : ℝ) < i.factorial := Nat.cast_pos.mpr i.factorial_pos
      have hi_pos : 0 < (i.factorial : ℝ) * p.coeff i := hder ▸ hpos i hi
      exact pos_of_mul_pos_right hi_pos hfac.le
  · rintro ⟨c, r, hr, hsum, hnn, hpos⟩
    let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
    have hp : HasFPowerSeriesAt g p 0 := by
      rw [hasFPowerSeriesAt_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
      have hax : |x| < r := by simpa [Real.dist_eq] using hx
      have hx_sum := hsum x hax
      simpa [p, zero_add, smul_eq_mul, mul_comm] using hx_sum
    obtain ⟨R, hR⟩ := hp
    refine ⟨hR.analyticAt, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hasFPowerSeriesOnBall_iteratedDeriv_zero_eq hR i, FormalMultilinearSeries.coeff_ofScalars]
      exact mul_nonneg (Nat.cast_nonneg _) (hnn i hi)
    · rw [hasFPowerSeriesOnBall_iteratedDeriv_zero_eq hR i, FormalMultilinearSeries.coeff_ofScalars]
      exact mul_pos (Nat.cast_pos.mpr i.factorial_pos) (hpos i hi)

/-- For `k ≤ n`, the `n`-th Taylor coefficient of a `k`-samo function at `0` is strictly positive.
-/
theorem IsKSamo.taylorCoeff_pos {g : ℝ → ℝ} {k n : ℕ} (hg : IsKSamo g k) (hn : k ≤ n) :
    0 < iteratedDeriv n g 0 / (n.factorial : ℝ) :=
  div_pos (hg.pos hn) (Nat.cast_pos.mpr n.factorial_pos)

end SamoDefinition

section ClosureProperties

/-- The sum of two `k`-samo functions is `k`-samo. -/
theorem IsKSamo.add {f g : ℝ → ℝ} {k : ℕ} (hf : IsKSamo f k) (hg : IsKSamo g k) :
    IsKSamo (f + g) k := by
  refine ⟨hf.analyticAt.add hg.analyticAt, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt]
    exact add_nonneg (hf.nonneg_of_lt hi) (hg.nonneg_of_lt hi)
  · rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt]
    exact add_pos (hf.pos hi) (hg.pos hi)

/-- A positive scalar multiple `c * f t` of a `k`-samo function is `k`-samo. -/
theorem IsKSamo.const_smul {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} {k : ℕ} (hf : IsKSamo f k) :
    IsKSamo (fun t ↦ c * f t) k := by
  refine ⟨analyticAt_const.mul hf.analyticAt, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [iteratedDeriv_const_mul_field c f]
    exact mul_nonneg hc.le (hf.nonneg_of_lt hi)
  · rw [iteratedDeriv_const_mul_field c f]
    exact mul_pos hc (hf.pos hi)

/-- A positive scalar multiple `c • f` of a `k`-samo function is `k`-samo. -/
theorem IsKSamo.smul {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} {k : ℕ} (hf : IsKSamo f k) :
    IsKSamo (c • f) k :=
  hf.const_smul hc

/-- If `f` is `k`-samo, then `fun t ↦ f t - f 0` is `max k 1`-samo. -/
theorem IsKSamo.sub_const_zero {f : ℝ → ℝ} {k : ℕ} (hf : IsKSamo f k) :
    IsKSamo (fun t ↦ f t - f 0) (max k 1) := by
  refine ⟨hf.analyticAt.sub analyticAt_const, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [iteratedDeriv_fun_sub hf.contDiffAt analyticAt_const.contDiffAt]
    rcases i with _ | j
    · simp
    · have hc : iteratedDeriv (j + 1) (fun _ : ℝ ↦ f 0) 0 = 0 := by simp [iteratedDeriv_const]
      rw [hc, sub_zero]
      exact hf.nonneg (j + 1)
  · have hi1 : 1 ≤ i := (le_max_right k 1).trans hi
    have hik : k ≤ i := (le_max_left k 1).trans hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    rw [iteratedDeriv_fun_sub hf.contDiffAt analyticAt_const.contDiffAt]
    have hc : iteratedDeriv (j + 1) (fun _ : ℝ ↦ f 0) 0 = 0 := by simp [iteratedDeriv_const]
    rw [hc, sub_zero]
    exact hf.pos hik

/-- The product of a `k₁`-samo function and a `k₂`-samo function is `(k₁ + k₂)`-samo. -/
theorem IsKSamo.mul {f g : ℝ → ℝ} {k₁ k₂ : ℕ} (hf : IsKSamo f k₁) (hg : IsKSamo g k₂) :
    IsKSamo (f * g) (k₁ + k₂) := by
  refine ⟨hf.analyticAt.mul hg.analyticAt, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf.nonneg i)) (hg.nonneg (m - i))
  · rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨k₁, Finset.mem_range.mpr (by omega), ?_⟩
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf.nonneg i)) (hg.nonneg (m - i))
    · have hc : (0 : ℝ) < m.choose k₁ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      exact mul_pos (mul_pos hc (hf.pos le_rfl)) (hg.pos (by omega))

/-- The indiscrete ordered finpartition of `Fin m` (`m > 0`) into a single part of size `m`. -/
private def indiscreteFinpartition (m : ℕ) (hm : 0 < m) : OrderedFinpartition m where
  length := 1
  partSize _ := m
  partSize_pos _ := hm
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint _ _ _ _ h := False.elim (h (Subsingleton.elim _ _))
  cover x := ⟨0, x, rfl⟩

private theorem iteratedDeriv_rexp_eq (l : ℕ) (x : ℝ) :
    iteratedDeriv l Real.exp x = Real.exp x := by
  have h := congrFun (iteratedDeriv_exp_const_mul l 1) x
  simpa using h

/-- If `g` is `k`-samo, then `Real.exp ∘ g` is `k`-samo. -/
theorem IsKSamo.rexp {g : ℝ → ℝ} {k : ℕ} (hg : IsKSamo g k) : IsKSamo (Real.exp ∘ g) k := by
  refine ⟨hg.analyticAt.rexp, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rcases m with _ | m
    · simp [(Real.exp_pos _).le]
    · rw [iteratedDeriv_comp_eq_sum_orderedFinpartition analyticAt_rexp.contDiffAt hg.contDiffAt
        le_top]
      refine Finset.sum_nonneg fun c _ ↦ ?_
      rw [iteratedDeriv_rexp_eq]
      refine mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ ↦ hg.nonneg (c.partSize j))
  · rcases m with _ | m
    · simp [Real.exp_pos]
    · rw [iteratedDeriv_comp_eq_sum_orderedFinpartition analyticAt_rexp.contDiffAt hg.contDiffAt
        le_top]
      have hterm_nonneg : ∀ c : OrderedFinpartition (m + 1),
          0 ≤ iteratedDeriv c.length Real.exp (g 0) *
            ∏ j : Fin c.length, iteratedDeriv (c.partSize j) g 0 := fun c ↦ by
        rw [iteratedDeriv_rexp_eq]
        exact mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg fun j _ ↦ hg.nonneg (c.partSize j))
      refine Finset.sum_pos' (fun c _ ↦ hterm_nonneg c)
        ⟨indiscreteFinpartition (m + 1) (Nat.succ_pos m), Finset.mem_univ _, ?_⟩
      rw [iteratedDeriv_rexp_eq]
      have hprod : (∏ j : Fin (indiscreteFinpartition (m + 1) (Nat.succ_pos m)).length,
          iteratedDeriv ((indiscreteFinpartition (m + 1) (Nat.succ_pos m)).partSize j) g 0) =
          iteratedDeriv (m + 1) g 0 := by
        have hpart : ∀ j, (indiscreteFinpartition (m + 1) (Nat.succ_pos m)).partSize j = m + 1 :=
          fun _ ↦ rfl
        simp_rw [hpart]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        change iteratedDeriv (m + 1) g 0 ^ 1 = iteratedDeriv (m + 1) g 0
        rw [pow_one]
      rw [hprod]
      exact mul_pos (Real.exp_pos _) (hg.pos hm)

/-- If `f` is strictly positive in a neighborhood of `0` and `Real.log ∘ f` is `k`-samo, then `f`
is `k`-samo. -/
theorem IsKSamo.of_log_comp_eventuallyPos {f : ℝ → ℝ} {k : ℕ}
    (hf_pos : ∀ᶠ t in 𝓝 0, 0 < f t) (hlog : IsKSamo (Real.log ∘ f) k) : IsKSamo f k := by
  have heq : Real.exp ∘ (Real.log ∘ f) =ᶠ[𝓝 0] f := by
    filter_upwards [hf_pos] with t ht
    exact Real.exp_log ht
  exact hlog.rexp.congr heq

/-- If `f` is continuous at `0`, strictly positive at `0`, and `Real.log ∘ f` is `k`-samo, then
`f` is `k`-samo. -/
theorem IsKSamo.of_log_comp {f : ℝ → ℝ} {k : ℕ}
    (hf_cont : ContinuousAt f 0) (hf0 : 0 < f 0) (hlog : IsKSamo (Real.log ∘ f) k) :
    IsKSamo f k :=
  hlog.of_log_comp_eventuallyPos (hf_cont.eventually (eventually_gt_nhds hf0))

private theorem radius_le_integral_ofScalars (p : FormalMultilinearSeries ℝ ℝ ℝ) :
    p.radius ≤
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n ↦ match n with | 0 => 0 | k + 1 => p.coeff k / (k + 1 : ℝ))).radius := by
  set b : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | k + 1 => p.coeff k / (k + 1 : ℝ)
  set q : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ b
  refine ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_
  have hs : Summable (fun n ↦ ‖p n‖ * (r' : ℝ) ^ n) := p.summable_norm_mul_pow hr'
  have hs_mul : Summable (fun n ↦ (r' : ℝ) * (‖p n‖ * (r' : ℝ) ^ n)) := hs.mul_left (r' : ℝ)
  have hle : ∀ n : ℕ, ‖q (n + 1)‖ * (r' : ℝ) ^ (n + 1) ≤ (r' : ℝ) * (‖p n‖ * (r' : ℝ) ^ n) := by
    intro n
    have hcoeff : ‖p.coeff n‖ ≤ ‖p n‖ := by
      have h1 := (p n).le_opNorm (fun _ : Fin n ↦ (1 : ℝ))
      have h2 : p.coeff n = p n (fun _ ↦ 1) := rfl
      rw [h2]
      simpa only [norm_one, Finset.prod_const_one, mul_one] using h1
    have hbn : ‖b (n + 1)‖ ≤ ‖p n‖ := by
      have hpos : (0 : ℝ) < n + 1 := by positivity
      calc ‖b (n + 1)‖ = ‖p.coeff n‖ / (n + 1 : ℝ) := by
            simp [b, Real.norm_eq_abs, abs_of_pos hpos]
        _ ≤ ‖p.coeff n‖ := div_le_self (norm_nonneg _) (by linarith)
        _ ≤ ‖p n‖ := hcoeff
    have hqn : ‖q (n + 1)‖ ≤ ‖p n‖ := by
      simpa [q, FormalMultilinearSeries.ofScalars_norm] using hbn
    calc ‖q (n + 1)‖ * (r' : ℝ) ^ (n + 1)
        ≤ ‖p n‖ * (r' : ℝ) ^ (n + 1) := by gcongr
      _ = (r' : ℝ) * (‖p n‖ * (r' : ℝ) ^ n) := by ring
  have hs_shift : Summable (fun n ↦ ‖q (n + 1)‖ * (r' : ℝ) ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r'.2 _)) hle hs_mul
  have hs_q : Summable (fun n ↦ ‖q n‖ * (r' : ℝ) ^ n) := (summable_nat_add_iff 1).mp hs_shift
  exact q.le_radius_of_summable_norm hs_q

/-- If `f` is `k`-samo, then `fun x ↦ ∫ t in (0 : ℝ)..x, f t` is `(k + 1)`-samo. -/
theorem IsKSamo.integral {f : ℝ → ℝ} {k : ℕ} (hf : IsKSamo f k) :
    IsKSamo (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) (k + 1) := by
  obtain ⟨p, r, hp⟩ := hf.analyticAt
  let b : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | m + 1 => p.coeff m / (m + 1 : ℝ)
  let q : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ b
  have hpr_le : p.radius ≤ q.radius := radius_le_integral_ofScalars p
  have hq_pos : 0 < q.radius := lt_of_lt_of_le hp.radius_pos hpr_le
  let G : ℝ → ℝ := q.sum
  have hG_ps : HasFPowerSeriesOnBall G q 0 q.radius := q.hasFPowerSeriesOnBall hq_pos
  have hG_ana : AnalyticAt ℝ G 0 := hG_ps.analyticAt
  have hderiv_G : ∀ x ∈ Metric.eball (0 : ℝ) r, HasDerivAt G (f x) x := by
    intro x hx
    have hxr : ‖x‖ₑ < p.radius := by
      have hx' : ‖x‖ₑ < r := by simpa [Metric.mem_eball, edist_zero_right] using hx
      exact lt_of_lt_of_le hx' hp.r_le
    have hxq : ‖x‖ₑ < q.radius := lt_of_lt_of_le hxr hpr_le
    have hFDeriv : HasFDerivAt G (q.derivSeries.sum x) x :=
      FormalMultilinearSeries.hasFDerivAt_sum hxq
    have hDeriv : HasDerivAt G ((q.derivSeries.sum x) 1) x := hFDeriv.hasDerivAt
    have hxq_deriv : ‖x‖ₑ < q.derivSeries.radius :=
      lt_of_lt_of_le hxq q.radius_le_radius_derivSeries
    have hsum_deriv : HasSum (fun n ↦ q.derivSeries n (fun _ ↦ x)) (q.derivSeries.sum x) :=
      q.derivSeries.hasSum (by simpa [Metric.mem_eball, edist_zero_right] using hxq_deriv)
    have hsum_eval : HasSum (fun n ↦ (q.derivSeries n (fun _ ↦ x)) 1) ((q.derivSeries.sum x) 1) :=
      hsum_deriv.map (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (ContinuousLinearMap.continuous _)
    have hsum_f : HasSum (fun n ↦ p n (fun _ ↦ x)) (f x) := by
      simpa [zero_add] using hp.hasSum hx
    have hterm_eq : ∀ n : ℕ, (q.derivSeries n (fun _ ↦ x)) 1 = p n (fun _ ↦ x) := by
      intro n
      have h1 : (q.derivSeries n (fun _ ↦ x)) 1 = x ^ n * q.derivSeries.coeff n 1 := by
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_apply, smul_eq_mul]
      have h2 : q.derivSeries.coeff n 1 = p.coeff n := by
        rw [FormalMultilinearSeries.derivSeries_coeff_one]
        have hq_coeff : q.coeff (n + 1) = b (n + 1) := FormalMultilinearSeries.coeff_ofScalars
        rw [hq_coeff, nsmul_eq_mul]
        have hne : (n + 1 : ℝ) ≠ 0 := by positivity
        dsimp [b]
        push_cast
        field_simp [hne]
      have h3 : p n (fun _ ↦ x) = x ^ n * p.coeff n := by
        rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
      rw [h1, h2, h3]
    have heval : (q.derivSeries.sum x) 1 = f x := by
      refine hsum_eval.unique ?_
      convert hsum_f using 1
      ext n
      exact hterm_eq n
    rwa [heval] at hDeriv
  have hG0 : G 0 = 0 := by
    have h0 := hG_ps.coeff_zero (fun _ ↦ 0)
    simpa [G, q, b, FormalMultilinearSeries.ofScalars_apply_zero] using h0.symm
  have hint_eq : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) =ᶠ[𝓝 0] G := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hp.r_pos] with x hx
    have huIcc : ∀ t ∈ Set.uIcc 0 x, t ∈ Metric.eball (0 : ℝ) r := by
      intro t ht
      have hxt : ‖t‖ₑ ≤ ‖x‖ₑ := by
        rcases Set.mem_uIcc.mp ht with ⟨ht0, htx⟩ | ⟨htx, ht0⟩
        · have habs : |t| ≤ |x| := by
            rw [abs_of_nonneg ht0, abs_of_nonneg (ht0.trans htx)]
            exact htx
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal habs
        · have habs : |t| ≤ |x| := by
            rw [abs_of_nonpos ht0, abs_of_nonpos (htx.trans ht0)]
            linarith
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal habs
      have hx' : ‖x‖ₑ < r := by simpa [Metric.mem_eball, edist_zero_right] using hx
      simpa [Metric.mem_eball, edist_zero_right] using lt_of_le_of_lt hxt hx'
    have hcont : ContinuousOn f (Set.uIcc 0 x) := hp.continuousOn.mono huIcc
    have hint : IntervalIntegrable f volume 0 x := hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hderiv_G t (huIcc t ht)) hint,
      hG0, sub_zero]
  have hF_ana : AnalyticAt ℝ (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) 0 := hG_ana.congr hint_eq.symm
  have hderiv_F : deriv (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) =ᶠ[𝓝 0] f := by
    have hderiv_Gf : deriv G =ᶠ[𝓝 0] f := by
      filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hp.r_pos] with x hx
      exact (hderiv_G x hx).deriv
    exact (hint_eq.deriv).trans hderiv_Gf
  refine ⟨hF_ana, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases i with _ | j
    · simp
    · rw [iteratedDeriv_succ', (hderiv_F.iteratedDeriv j).eq_of_nhds]
      exact hf.nonneg_of_lt (Nat.succ_lt_succ_iff.mp hi)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 k) hi)
    rw [iteratedDeriv_succ', (hderiv_F.iteratedDeriv j).eq_of_nhds]
    exact hf.pos (Nat.succ_le_succ_iff.mp hi)

end ClosureProperties

section Reduction

/-- Auxiliary rational function `h(t) = (t + 2) / (2t² + t + 1) + 1 / (1 - 2t)` appearing in the
logarithmic derivative reduction. -/
noncomputable def samoAuxH (t : ℝ) : ℝ :=
  (t + 2) / (2 * t ^ 2 + t + 1) + 1 / (1 - 2 * t)

/-- Definitional unfolding of `samoAuxH`. -/
theorem samoAuxH_def (t : ℝ) :
    samoAuxH t = (t + 2) / (2 * t ^ 2 + t + 1) + 1 / (1 - 2 * t) := rfl

private lemma one_sub_pos_of_abs_lt_half {t : ℝ} (ht : |t| < 1 / 2) : 0 < 1 - t := by
  linarith [(abs_lt.mp ht).2]

private lemma one_sub_two_mul_pos_of_abs_lt_half {t : ℝ} (ht : |t| < 1 / 2) : 0 < 1 - 2 * t := by
  linarith [(abs_lt.mp ht).2]

private lemma quad_pos_for_all_real (t : ℝ) : 0 < 2 * t ^ 2 + t + 1 := by
  nlinarith

/-- Logarithmic derivative identity for `log √((1 - t) / ((1 - 2t)(2t² + t + 1)))` on `|t| < 1 / 2`.
-/
theorem hasDerivAt_log_sqrt_rat {t : ℝ} (ht : |t| < 1 / 2) :
    HasDerivAt
      (fun x ↦ Real.log (Real.sqrt ((1 - x) / ((1 - 2 * x) * (2 * x ^ 2 + x + 1)))))
      ((2 * t ^ 2 / (1 - t)) * samoAuxH t) t := by
  let g : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) * (Real.log (1 - x) - Real.log (1 - 2 * x) - Real.log (2 * x ^ 2 + x + 1))
  have heq :
      (fun x ↦ Real.log (Real.sqrt ((1 - x) / ((1 - 2 * x) * (2 * x ^ 2 + x + 1))))) =ᶠ[𝓝 t]
        g := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with x hx
    have hx1 : 0 < 1 - x := one_sub_pos_of_abs_lt_half hx
    have hx2 : 0 < 1 - 2 * x := one_sub_two_mul_pos_of_abs_lt_half hx
    have hx3 : 0 < 2 * x ^ 2 + x + 1 := quad_pos_for_all_real x
    have hden : 0 < (1 - 2 * x) * (2 * x ^ 2 + x + 1) := mul_pos hx2 hx3
    have hrat : 0 < (1 - x) / ((1 - 2 * x) * (2 * x ^ 2 + x + 1)) := div_pos hx1 hden
    rw [Real.sqrt_eq_rpow, Real.log_rpow hrat, Real.log_div hx1.ne' hden.ne',
      Real.log_mul hx2.ne' hx3.ne']
    dsimp [g]
    ring
  have ht1 : 1 - t ≠ 0 := (one_sub_pos_of_abs_lt_half ht).ne'
  have ht2 : 1 - 2 * t ≠ 0 := (one_sub_two_mul_pos_of_abs_lt_half ht).ne'
  have ht3 : 2 * t ^ 2 + t + 1 ≠ 0 := (quad_pos_for_all_real t).ne'
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul 2)
  have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 + x + 1) (4 * t + 1) t := by
    have hp : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (2 : ℝ) using 1
      ring
    have hsum := (hp.fun_add (hasDerivAt_id' t)).fun_add (hasDerivAt_const t (1 : ℝ))
    convert hsum using 1
    ring
  have hg : HasDerivAt g
      ((1 / 2 : ℝ) * ((-1) / (1 - t) - (-2) / (1 - 2 * t) - (4 * t + 1) / (2 * t ^ 2 + t + 1)))
      t := by
    have hl1 := hd1.log ht1
    have hl2 := hd2.log ht2
    have hl3 := hd3.log ht3
    exact ((hl1.sub hl2).sub hl3).const_mul (1 / 2 : ℝ)
  have hid :
      (1 / 2 : ℝ) * ((-1) / (1 - t) - (-2) / (1 - 2 * t) - (4 * t + 1) / (2 * t ^ 2 + t + 1)) =
        (2 * t ^ 2 / (1 - t)) * samoAuxH t := by
    rw [samoAuxH_def]
    have h12 : (-1 : ℝ) / (1 - t) - (-2) / (1 - 2 * t) = 1 / ((1 - t) * (1 - 2 * t)) := by
      rw [div_sub_div _ _ ht1 ht2]
      congr 1
      ring
    have hlhs :
        (1 / 2 : ℝ) * ((-1) / (1 - t) - (-2) / (1 - 2 * t) - (4 * t + 1) / (2 * t ^ 2 + t + 1)) =
          (12 * t ^ 2 - 8 * t ^ 3) / (2 * (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1)) := by
      rw [h12, div_sub_div _ _ (mul_ne_zero ht1 ht2) ht3, div_mul_div_comm]
      rw [div_eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero ht1 ht2) ht3))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht1) ht2) ht3)]
      ring
    have hrhs :
        (2 * t ^ 2 / (1 - t)) * ((t + 2) / (2 * t ^ 2 + t + 1) + 1 / (1 - 2 * t)) =
          (12 * t ^ 2 - 8 * t ^ 3) / (2 * (1 - t) * (1 - 2 * t) * (2 * t ^ 2 + t + 1)) := by
      rw [div_add_div _ _ ht3 ht2, div_mul_div_comm]
      rw [div_eq_div_iff (mul_ne_zero ht1 (mul_ne_zero ht3 ht2))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht1) ht2) ht3)]
      ring
    exact hlhs.trans hrhs.symm
  rw [hid] at hg
  exact hg.congr_of_eventuallyEq heq

/-- Integral representation of `log √((1 - t) / ((1 - 2t)(2t² + t + 1)))` on `|t| < 1 / 2`. -/
theorem log_sqrt_rat_eq_integral {t : ℝ} (ht : |t| < 1 / 2) :
    Real.log (Real.sqrt ((1 - t) / ((1 - 2 * t) * (2 * t ^ 2 + t + 1)))) =
      ∫ u in (0 : ℝ)..t, (2 * u ^ 2 / (1 - u)) * samoAuxH u := by
  have huIcc : ∀ u ∈ Set.uIcc 0 t, |u| < 1 / 2 := by
    intro u hu
    rcases Set.mem_uIcc.mp hu with ⟨hu0, hut⟩ | ⟨hut, hu0⟩
    · have habs : |u| ≤ |t| := by
        rw [abs_of_nonneg hu0, abs_of_nonneg (hu0.trans hut)]
        exact hut
      exact habs.trans_lt ht
    · have habs : |u| ≤ |t| := by
        rw [abs_of_nonpos hu0, abs_of_nonpos (hut.trans hu0)]
        linarith
      exact habs.trans_lt ht
  have hcont : ContinuousOn (fun u ↦ (2 * u ^ 2 / (1 - u)) * samoAuxH u) (Set.uIcc 0 t) := by
    intro u hu
    have hlt : |u| < 1 / 2 := huIcc u hu
    have h1 : 1 - u ≠ 0 := (one_sub_pos_of_abs_lt_half hlt).ne'
    have h2 : 1 - 2 * u ≠ 0 := (one_sub_two_mul_pos_of_abs_lt_half hlt).ne'
    have h3 : 2 * u ^ 2 + u + 1 ≠ 0 := (quad_pos_for_all_real u).ne'
    have hca : ContinuousAt (fun x ↦ (2 * x ^ 2 / (1 - x)) * samoAuxH x) u := by
      simp only [samoAuxH]
      fun_prop (disch := first | exact h1 | exact h2 | exact h3)
    exact hca.continuousWithinAt
  have h0 : Real.log (Real.sqrt ((1 - (0 : ℝ)) / ((1 - 2 * 0) * (2 * 0 ^ 2 + 0 + 1)))) = 0 := by
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hasDerivAt_log_sqrt_rat (huIcc u hu)) hcont.intervalIntegrable, h0, sub_zero]

/-- On `|t| < 1 / 2`, `genFuncReal t` factors as
`(1 / (2 * (1 - t))) * (√((1 - t) / ((1 - 2t)(2t² + t + 1))) - 1)`. -/
theorem genFuncReal_eq_mul_sqrt_sub_one {t : ℝ} (ht : |t| < 1 / 2) :
    genFuncReal t =
      (1 / (2 * (1 - t))) *
        (Real.sqrt ((1 - t) / ((1 - 2 * t) * (2 * t ^ 2 + t + 1))) - 1) := by
  have h1 : 0 < 1 - t := one_sub_pos_of_abs_lt_half ht
  have h2 : 0 < (1 - 2 * t) * (2 * t ^ 2 + t + 1) :=
    mul_pos (one_sub_two_mul_pos_of_abs_lt_half ht) (quad_pos_for_all_real t)
  rw [genFuncReal_def, mul_assoc (1 - t), Real.sqrt_div h1.le, Real.sqrt_mul h1.le]
  have hsq : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t := Real.mul_self_sqrt h1.le
  have hsq_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1
  have hb_pos : 0 < Real.sqrt ((1 - 2 * t) * (2 * t ^ 2 + t + 1)) := Real.sqrt_pos.mpr h2
  have hterm :
      1 / (2 * (Real.sqrt (1 - t) * Real.sqrt ((1 - 2 * t) * (2 * t ^ 2 + t + 1)))) =
        (1 / (2 * (1 - t))) *
          (Real.sqrt (1 - t) / Real.sqrt ((1 - 2 * t) * (2 * t ^ 2 + t + 1))) := by
    rw [div_mul_div_comm, one_mul, div_eq_div_iff
      (mul_ne_zero two_ne_zero (mul_ne_zero hsq_pos.ne' hb_pos.ne'))
      (mul_ne_zero (mul_ne_zero two_ne_zero h1.ne') hb_pos.ne')]
    calc 1 * (2 * (1 - t) * Real.sqrt ((1 - 2 * t) * (2 * t ^ 2 + t + 1)))
        = 2 * (Real.sqrt (1 - t) * Real.sqrt (1 - t)) *
            Real.sqrt ((1 - 2 * t) * (2 * t ^ 2 + t + 1)) := by rw [hsq]; ring
      _ = Real.sqrt (1 - t) *
            (2 * (Real.sqrt (1 - t) * Real.sqrt ((1 - 2 * t) * (2 * t ^ 2 + t + 1)))) := by
            ring
  rw [hterm]
  ring

/-- The function `t ↦ 1 / (1 - t)` is samo. -/
theorem isSamo_inv_one_sub : IsSamo (fun t : ℝ ↦ 1 / (1 - t)) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ (fun _ ↦ 1)
  have hp : HasFPowerSeriesAt (fun t : ℝ ↦ 1 / (1 - t)) p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have hlt : |t| < 1 := by simpa [Real.dist_eq] using ht
    have hsum := hasSum_geometric_of_abs_lt_one hlt
    simpa [p, zero_add, one_div, smul_eq_mul] using hsum
  rw [isSamo_iff]
  refine ⟨hp.analyticAt, fun i ↦ ?_⟩
  obtain ⟨r, hr⟩ := hp
  rw [hasFPowerSeriesOnBall_iteratedDeriv_zero_eq hr i]
  have hc : p.coeff i = 1 := FormalMultilinearSeries.coeff_ofScalars
  rw [hc, mul_one]
  exact Nat.cast_pos.mpr i.factorial_pos

/-- The function `t ↦ 2 * t ^ 2 / (1 - t)` is `2`-samo. -/
theorem isKSamo_two_mul_sq_div_one_sub : IsKSamo (fun t : ℝ ↦ 2 * t ^ 2 / (1 - t)) 2 := by
  let c : ℕ → ℝ := fun n ↦ if 2 ≤ n then 2 else 0
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hp : HasFPowerSeriesAt (fun t : ℝ ↦ 2 * t ^ 2 / (1 - t)) p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have hlt : |t| < 1 := by simpa [Real.dist_eq] using ht
    have hgeom : HasSum (fun n : ℕ ↦ 2 * t ^ 2 * t ^ n) (2 * t ^ 2 / (1 - t)) := by
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hlt).mul_left (2 * t ^ 2)
    have hshift : HasSum (fun n : ℕ ↦ c n * t ^ n) (2 * t ^ 2 / (1 - t)) := by
      rw [← hasSum_nat_add_iff' 2]
      · simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
        dsimp only [c]
        norm_num
        convert hgeom using 1
        ext n
        simp only [pow_add]
        ring
    simpa [p, zero_add, smul_eq_mul, mul_comm] using hshift
  refine ⟨hp.analyticAt, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hp
    rw [hasFPowerSeriesOnBall_iteratedDeriv_zero_eq hr i]
    have hc : p.coeff i = c i := FormalMultilinearSeries.coeff_ofScalars
    rw [hc]
    simp [c, Nat.not_le.mpr hi]
  · obtain ⟨r, hr⟩ := hp
    rw [hasFPowerSeriesOnBall_iteratedDeriv_zero_eq hr i]
    have hc : p.coeff i = c i := FormalMultilinearSeries.coeff_ofScalars
    rw [hc]
    simp only [c, hi, ↓reduceIte]
    exact mul_pos (Nat.cast_pos.mpr i.factorial_pos) (by norm_num)

/-- Reduction of `IsKSamo genFuncReal 3` to `IsSamo samoAuxH`. -/
theorem isKSamo_genFuncReal_of_isSamo_samoAuxH (hh : IsSamo samoAuxH) :
    IsKSamo genFuncReal 3 := by
  have hprod : IsKSamo (fun t : ℝ ↦ (2 * t ^ 2 / (1 - t)) * samoAuxH t) 2 := by
    simpa [Pi.mul_def, add_zero] using isKSamo_two_mul_sq_div_one_sub.mul hh
  have hint :
      IsKSamo (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, (2 * u ^ 2 / (1 - u)) * samoAuxH u) 3 :=
    hprod.integral
  let qSqrt : ℝ → ℝ := fun t ↦ Real.sqrt ((1 - t) / ((1 - 2 * t) * (2 * t ^ 2 + t + 1)))
  have hlog_eq :
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, (2 * u ^ 2 / (1 - u)) * samoAuxH u) =ᶠ[𝓝 0]
        (Real.log ∘ qSqrt) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hlt : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
    exact (log_sqrt_rat_eq_integral hlt).symm
  have hlog : IsKSamo (Real.log ∘ qSqrt) 3 := hint.congr hlog_eq
  have hq_cont : ContinuousAt qSqrt 0 := by
    have hden : ((1 - 2 * (0 : ℝ)) * (2 * 0 ^ 2 + 0 + 1)) ≠ 0 := by norm_num
    have hrat_cont : ContinuousAt
        (fun t : ℝ ↦ (1 - t) / ((1 - 2 * t) * (2 * t ^ 2 + t + 1))) 0 := by
      fun_prop (disch := exact hden)
    exact Real.continuous_sqrt.continuousAt.comp hrat_cont
  have hq0 : 0 < qSqrt 0 := by norm_num [qSqrt]
  have hq : IsKSamo qSqrt 3 := hlog.of_log_comp hq_cont hq0
  have hsub : IsKSamo (fun t : ℝ ↦ qSqrt t - 1) 3 := by
    have h0 : qSqrt 0 = 1 := by norm_num [qSqrt]
    simpa [h0, show max 3 1 = 3 by decide] using hq.sub_const_zero
  have hhalf : IsSamo (fun t : ℝ ↦ 1 / (2 * (1 - t))) := by
    have hs := isSamo_inv_one_sub.const_smul (by norm_num : (0 : ℝ) < 1 / 2)
    rw [isSamo_def]
    convert hs using 1
    ext t
    rw [one_div, one_div, one_div, ← mul_inv_rev]
    congr 1
    ring
  have hfull : IsKSamo (fun t : ℝ ↦ (1 / (2 * (1 - t))) * (qSqrt t - 1)) 3 := by
    simpa [Pi.mul_def, zero_add] using hhalf.mul hsub
  have heq : (fun t : ℝ ↦ (1 / (2 * (1 - t))) * (qSqrt t - 1)) =ᶠ[𝓝 0] genFuncReal := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hlt : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
    exact (genFuncReal_eq_mul_sqrt_sub_one hlt).symm
  exact hfull.congr heq

end Reduction

section CoefficientsAndPositivity

open scoped ComplexOrder

/-- Complex conjugate pair root `φ = (-1 + √(-7)) / 2` governing the Taylor coefficients of
`samoAuxH`. -/
noncomputable def samoPhi : ℂ :=
  (-1 + Complex.sqrt (-7)) / 2

/-- Definitional unfolding of `samoPhi`. -/
theorem samoPhi_def : samoPhi = (-1 + Complex.sqrt (-7)) / 2 := rfl

/-- Explicit real-imaginary representation `samoPhi = (-1 + √7 * i) / 2`. -/
theorem samoPhi_eq : samoPhi = (-1 + (Real.sqrt 7 : ℂ) * Complex.I) / 2 := by
  rw [samoPhi_def]
  have h7 : (0 : ℂ) ≤ 7 := by
    rw [Complex.le_def]
    norm_num
  have hsq : Complex.sqrt (-7 : ℂ) = (Real.sqrt 7 : ℂ) * Complex.I := by
    rw [Complex.sqrt_neg_of_nonneg h7, Complex.sqrt_of_nonneg h7]
    simp [mul_comm]
  rw [hsq]

private theorem samoPhi_eq_mk : samoPhi = ⟨-1 / 2, Real.sqrt 7 / 2⟩ := by
  rw [samoPhi_eq]
  apply mul_right_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [div_mul_cancel₀ _ two_ne_zero]
  apply Complex.ext <;> simp

private theorem samoPhi_re : samoPhi.re = -1 / 2 := by
  rw [samoPhi_eq_mk]

private theorem samoPhi_im : samoPhi.im = Real.sqrt 7 / 2 := by
  rw [samoPhi_eq_mk]

/-- Quadratic equation `samoPhi ^ 2 = -samoPhi - 2` satisfied by `samoPhi`. -/
theorem samoPhi_sq : samoPhi ^ 2 = -samoPhi - 2 := by
  rw [samoPhi_eq_mk]
  have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [pow_two] <;> linarith

/-- Norm `‖samoPhi‖ = √2`. -/
theorem norm_samoPhi : ‖samoPhi‖ = Real.sqrt 2 := by
  have hsq : ‖samoPhi‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, samoPhi_re, samoPhi_im]
    have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hpos : 0 ≤ ‖samoPhi‖ := norm_nonneg _
  rw [← Real.sqrt_sq hpos, hsq]

private theorem samoPhi_add_conj : samoPhi + star samoPhi = -1 := by
  apply Complex.ext
  · simp [samoPhi_re]
  · simp

private theorem samoPhi_mul_conj : samoPhi * star samoPhi = 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_samoPhi]
  norm_cast
  exact Real.sq_sqrt (by norm_num)

/-- Geometric series representation of `samoAuxH t` for `|t| < 1 / 2`. -/
theorem hasSum_samoAuxH {t : ℝ} (ht : |t| < 1 / 2) :
    HasSum (fun n : ℕ ↦ (2 * (samoPhi ^ n).re + (2 : ℝ) ^ n) * t ^ n) (samoAuxH t) := by
  have hsqrt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hnorm1 : ‖(t : ℂ) * samoPhi‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_samoPhi]
    nlinarith [abs_nonneg t]
  have hnorm2 : ‖(t : ℂ) * star samoPhi‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_samoPhi]
    nlinarith [abs_nonneg t]
  have hg1 : HasSum (fun n : ℕ ↦ ((t : ℂ) * samoPhi) ^ n) (1 - (t : ℂ) * samoPhi)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm1
  have hg2 : HasSum (fun n : ℕ ↦ ((t : ℂ) * star samoPhi) ^ n)
      (1 - (t : ℂ) * star samoPhi)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm2
  have hsum_c := hg1.add hg2
  have hsum_r := hsum_c.map Complex.reCLM Complex.reCLM.continuous
  have hre_term : ∀ n : ℕ,
      Complex.reCLM (((t : ℂ) * samoPhi) ^ n + ((t : ℂ) * star samoPhi) ^ n) =
        2 * (samoPhi ^ n).re * t ^ n := by
    intro n
    simp only [Complex.reCLM_apply, Complex.add_re, mul_pow, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, Complex.star_def, ← map_pow, Complex.conj_re]
    ring
  have hdenom1 : (1 - (t : ℂ) * samoPhi) ≠ 0 := by
    intro h0
    have heq : (t : ℂ) * samoPhi = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖(t : ℂ) * samoPhi‖ = 1 := by rw [heq, norm_one]
    linarith
  have hdenom2 : (1 - (t : ℂ) * star samoPhi) ≠ 0 := by
    intro h0
    have heq : (t : ℂ) * star samoPhi = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖(t : ℂ) * star samoPhi‖ = 1 := by rw [heq, norm_one]
    linarith
  have hquad_pos : 2 * t ^ 2 + t + 1 ≠ 0 := (quad_pos_for_all_real t).ne'
  have hre_sum :
      Complex.reCLM ((1 - (t : ℂ) * samoPhi)⁻¹ + (1 - (t : ℂ) * star samoPhi)⁻¹) =
        (t + 2) / (2 * t ^ 2 + t + 1) := by
    have halg : (1 - (t : ℂ) * samoPhi)⁻¹ + (1 - (t : ℂ) * star samoPhi)⁻¹ =
        (((t + 2) / (2 * t ^ 2 + t + 1) : ℝ) : ℂ) := by
      have hprod : (1 - (t : ℂ) * samoPhi) * (1 - (t : ℂ) * star samoPhi) =
          ((2 * t ^ 2 + t + 1 : ℝ) : ℂ) := by
        calc (1 - (t : ℂ) * samoPhi) * (1 - (t : ℂ) * star samoPhi)
            = 1 - (t : ℂ) * (samoPhi + star samoPhi) +
                (t : ℂ) ^ 2 * (samoPhi * star samoPhi) := by ring
          _ = 1 - (t : ℂ) * (-1) + (t : ℂ) ^ 2 * 2 := by
                rw [samoPhi_add_conj, samoPhi_mul_conj]
          _ = ((2 * t ^ 2 + t + 1 : ℝ) : ℂ) := by push_cast; ring
      have hnum : (1 - (t : ℂ) * star samoPhi) + (1 - (t : ℂ) * samoPhi) =
          ((t + 2 : ℝ) : ℂ) := by
        calc (1 - (t : ℂ) * star samoPhi) + (1 - (t : ℂ) * samoPhi)
            = 2 - (t : ℂ) * (samoPhi + star samoPhi) := by ring
          _ = 2 - (t : ℂ) * (-1) := by rw [samoPhi_add_conj]
          _ = ((t + 2 : ℝ) : ℂ) := by push_cast; ring
      have hc_quad : (2 * (t : ℂ) ^ 2 + t + 1) ≠ 0 := by exact_mod_cast hquad_pos
      rw [← one_div, ← one_div, div_add_div _ _ hdenom1 hdenom2,
        div_eq_iff (mul_ne_zero hdenom1 hdenom2)]
      rw [one_mul, mul_one, hprod, hnum]
      push_cast
      rw [div_mul_cancel₀ _ hc_quad]
    rw [halg, Complex.reCLM_apply, Complex.ofReal_re]
  have hpart1 :
      HasSum (fun n : ℕ ↦ 2 * (samoPhi ^ n).re * t ^ n) ((t + 2) / (2 * t ^ 2 + t + 1)) := by
    rw [← hre_sum]
    convert hsum_r using 1
    ext n
    exact (hre_term n).symm
  have h2t : |2 * t| < 1 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    linarith
  have hpart2 : HasSum (fun n : ℕ ↦ (2 : ℝ) ^ n * t ^ n) (1 / (1 - 2 * t)) := by
    simpa [mul_pow, one_div] using hasSum_geometric_of_abs_lt_one h2t
  have htot := hpart1.add hpart2
  rw [← samoAuxH_def] at htot
  convert htot using 1
  ext n
  ring

/-- Formal power series expansion of `samoAuxH` at `0`. -/
theorem hasFPowerSeriesAt_samoAuxH :
    HasFPowerSeriesAt samoAuxH
      (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ 2 * (samoPhi ^ n).re + (2 : ℝ) ^ n)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have hlt : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
  simpa [zero_add, smul_eq_mul, mul_comm] using hasSum_samoAuxH hlt

/-- `samoAuxH` is real-analytic at `0`. -/
theorem analyticAt_samoAuxH : AnalyticAt ℝ samoAuxH 0 :=
  hasFPowerSeriesAt_samoAuxH.analyticAt

/-- The `n`-th iterated derivative of `samoAuxH` at `0` equals
`n! * (2 * (samoPhi ^ n).re + 2 ^ n)`. -/
theorem iteratedDeriv_samoAuxH_zero (n : ℕ) :
    iteratedDeriv n samoAuxH 0 = (n.factorial : ℝ) * (2 * (samoPhi ^ n).re + (2 : ℝ) ^ n) := by
  obtain ⟨r, hr⟩ := hasFPowerSeriesAt_samoAuxH
  rw [hasFPowerSeriesOnBall_iteratedDeriv_zero_eq hr n, FormalMultilinearSeries.coeff_ofScalars]

/-- The `n`-th Taylor coefficient of `samoAuxH` at `0` equals `2 * (samoPhi ^ n).re + 2 ^ n`. -/
theorem taylorCoeff_samoAuxH (n : ℕ) :
    iteratedDeriv n samoAuxH 0 / (n.factorial : ℝ) = 2 * (samoPhi ^ n).re + (2 : ℝ) ^ n := by
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    hasFPowerSeriesAt_taylorCoeff_eq hasFPowerSeriesAt_samoAuxH n

/-- Strict positivity of every Taylor coefficient `2 * (samoPhi ^ n).re + 2 ^ n` of `samoAuxH`. -/
theorem samoAuxH_coeff_pos (n : ℕ) : 0 < 2 * (samoPhi ^ n).re + (2 : ℝ) ^ n := by
  rcases n with _ | _ | _ | n
  · simp; norm_num
  · simp [samoPhi_re]; norm_num
  · have h2 : (samoPhi ^ 2).re = -3 / 2 := by
      rw [samoPhi_sq]
      simp [samoPhi_re]
      norm_num
    rw [h2]
    norm_num
  · set m := n + 3
    have hre : -(Real.sqrt 2) ^ m ≤ (samoPhi ^ m).re := by
      have h1 : |(samoPhi ^ m).re| ≤ ‖samoPhi ^ m‖ := Complex.abs_re_le_norm (samoPhi ^ m)
      have h2 : ‖samoPhi ^ m‖ = (Real.sqrt 2) ^ m := by rw [norm_pow, norm_samoPhi]
      linarith [(abs_le.mp (h1.trans_eq h2)).1]
    have hlhs_pos : 0 ≤ 2 * (Real.sqrt 2) ^ m := by positivity
    have hrhs_pos : 0 ≤ (2 : ℝ) ^ m := by positivity
    have hsq_lt : (2 * (Real.sqrt 2) ^ m) ^ 2 < ((2 : ℝ) ^ m) ^ 2 := by
      have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hm_lt : m + 2 < 2 * m := by omega
      calc (2 * (Real.sqrt 2) ^ m) ^ 2
          = 4 * ((Real.sqrt 2) ^ 2) ^ m := by ring
        _ = (2 : ℝ) ^ 2 * (2 : ℝ) ^ m := by rw [hsqrt2_sq]; norm_num
        _ = (2 : ℝ) ^ (m + 2) := by rw [← pow_add, add_comm]
        _ < (2 : ℝ) ^ (2 * m) := pow_lt_pow_right₀ (by norm_num) hm_lt
        _ = ((2 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    have hlt : 2 * (Real.sqrt 2) ^ m < (2 : ℝ) ^ m := by
      nlinarith [hlhs_pos, hrhs_pos]
    linarith

/-- The auxiliary function `samoAuxH` is samo (all derivatives at `0` are strictly positive). -/
theorem isSamo_samoAuxH : IsSamo samoAuxH := by
  rw [isSamo_iff]
  refine ⟨analyticAt_samoAuxH, fun n ↦ ?_⟩
  rw [iteratedDeriv_samoAuxH_zero n]
  exact mul_pos (Nat.cast_pos.mpr n.factorial_pos) (samoAuxH_coeff_pos n)

/-- The generating function `genFuncReal` is `3`-samo. -/
theorem isKSamo_genFuncReal_three : IsKSamo genFuncReal 3 :=
  isKSamo_genFuncReal_of_isSamo_samoAuxH isSamo_samoAuxH

/-- Every `n`-th derivative of `genFuncReal` at `0` for `n ≥ 3` is strictly positive. -/
theorem forall_ge_three_iteratedDeriv_genFuncReal_pos (n : ℕ) (hn : 3 ≤ n) :
    0 < iteratedDeriv n genFuncReal 0 :=
  isKSamo_genFuncReal_three.pos hn

/-- Every `n`-th Taylor coefficient of `genFuncReal` at `0` for `n ≥ 3` is strictly positive. -/
theorem forall_ge_three_taylorCoeff_genFuncReal_pos (n : ℕ) (hn : 3 ≤ n) :
    0 < iteratedDeriv n genFuncReal 0 / (n.factorial : ℝ) :=
  isKSamo_genFuncReal_three.taylorCoeff_pos hn

end CoefficientsAndPositivity

end Papers.arxiv_2405_16660
