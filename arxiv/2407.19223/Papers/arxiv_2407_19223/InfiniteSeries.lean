module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iaroslav V. Blagouchine, "On a
   generalization of Watson's trigonometric sum (on Dowker's sum of order one half)",
   arXiv:2407.19223, https://arxiv.org/abs/2407.19223, DOI:
   https://doi.org/10.5281/zenodo.15091086. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2407_19223.Defs
public import Papers.arxiv_2407_19223.FiniteSeriesAndLaplace
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.GaussDigamma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2407_19223.IntegralRepresentations

/-!
# Infinite Digamma Series Representation for Generalized Watson Sums (Theorem 3)

This module formalizes Section IV, Theorem 3 of
Blagouchine's paper on generalized Watson trigonometric sums (Dowker sums of order one half):
the infinite digamma series representation of $C_n(\nu)$ together with the Poisson-sine expansion
of $(\cosh x - \cos\theta)^{-1}$, absolute convergence of the series, and the $-n / l^2$
asymptotic decay of its coefficients.

## Main declarations

* `sum_exp_neg_mul_sin_eq`, `hasSum_exp_neg_mul_sin`: closed partial sum and infinite series
  identity $(\cosh x - \cos\theta)^{-1} = (2 / \sin\theta) \sum_{l=1}^\infty e^{-x l}
  \sin(\theta l)$ for $x > 0$ and $\sin\theta \neq 0$.
* `summable_norm_genWatsonSum_digamma_series`, `genWatsonSum_digamma_coeff_isEquivalent`:
  absolute summability of the Theorem 3 digamma series and asymptotic equivalence
  $\psi((l-1)/(2n)) - \psi((l+1)/(2n)) - \psi((l-1)/n) + \psi((l+1)/n) \sim -n / l^2$ as
  $l \to \infty$.
* `hasSum_genWatsonSum_digamma_series`, `genWatsonSum_eq_tsum_digamma`: Theorem 3, expressing
  $C_n(\nu)$ for $n \ge 2$, $1 \le \nu < n$, $2\nu \neq n$
  via $\ln(2\sin(\pi\nu/n))$, $\psi(2/n) - \psi(1/n)$, and the absolutely convergent digamma-sine
  series.

## Source correspondence

* `article.tex`:
  - Section IV (`article.tex:992-993`): `sum_exp_neg_mul_sin_eq`, `hasSum_exp_neg_mul_sin`.
  - Theorem 3 (`\label{iuoyh9}`, `article.tex:970-1060`):
    `summable_norm_genWatsonSum_digamma_series`, `genWatsonSum_digamma_coeff_isEquivalent`,
    `hasSum_genWatsonSum_digamma_series`, `genWatsonSum_eq_tsum_digamma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19223

open Filter MeasureTheory Set
open scoped Topology

/-! ### Poisson-sine partial-sum identity and infinite series -/

private lemma cosh_sub_cos_pos_of_pos {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    0 < Real.cosh x - Real.cos θ := by
  have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hexp_mul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq_pos : 0 < (Real.exp x - 1) ^ 2 * Real.exp (-x) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hexp_gt)) (Real.exp_pos (-x))
  have hcosh_gt : 1 < Real.cosh x := by
    rw [Real.cosh_eq]
    have hdiff : Real.exp x + Real.exp (-x) - 2 = (Real.exp x - 1) ^ 2 * Real.exp (-x) := by
      calc
        Real.exp x + Real.exp (-x) - 2
            = Real.exp x * (Real.exp x * Real.exp (-x)) - 2 * (Real.exp x * Real.exp (-x)) +
                Real.exp (-x) := by rw [hexp_mul]; ring
        _ = (Real.exp x - 1) ^ 2 * Real.exp (-x) := by ring
    linarith
  linarith [Real.cos_le_one θ]

/-- Closed partial-sum identity for the exponentially damped sine series (`article.tex:992-993`):
for `x > 0`, `θ : ℝ`, and `L : ℕ`,
`∑_{l=1}^L e^{-x l} sin (θ l) = sin θ / (2 (cosh x - cos θ)) -
e^{-x L} (sin (θ (L + 1)) - e^{-x} sin (θ L)) / (2 (cosh x - cos θ))`. -/
theorem sum_exp_neg_mul_sin_eq {x : ℝ} (hx : 0 < x) (θ : ℝ) (L : ℕ) :
    ∑ l ∈ Finset.Icc 1 L, Real.exp (-x * (l : ℝ)) * Real.sin (θ * (l : ℝ)) =
      Real.sin θ / (2 * (Real.cosh x - Real.cos θ)) -
        Real.exp (-x * (L : ℝ)) *
          (Real.sin (θ * ((L + 1 : ℕ) : ℝ)) - Real.exp (-x) * Real.sin (θ * (L : ℝ))) /
            (2 * (Real.cosh x - Real.cos θ)) := by
  have hden_pos : 0 < 2 * (Real.cosh x - Real.cos θ) := by
    linarith [cosh_sub_cos_pos_of_pos hx θ]
  have hden_ne : 2 * (Real.cosh x - Real.cos θ) ≠ 0 := hden_pos.ne'
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1), ih]
    have hcosh : 2 * (Real.cosh x - Real.cos θ) = Real.exp x + Real.exp (-x) - 2 * Real.cos θ := by
      rw [Real.cosh_eq]; ring
    have he1 : Real.exp x * Real.exp (-x * ((L + 1 : ℕ) : ℝ)) = Real.exp (-x * (L : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have he2 : Real.exp (-x * (L : ℝ)) * Real.exp (-x) = Real.exp (-x * ((L + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have htrig :
        Real.sin (θ * ((L + 1 + 1 : ℕ) : ℝ)) + Real.sin (θ * (L : ℝ)) =
          2 * Real.sin (θ * ((L + 1 : ℕ) : ℝ)) * Real.cos θ := by
      have h1 := Real.sin_add (θ * ((L + 1 : ℕ) : ℝ)) θ
      have h2 := Real.sin_sub (θ * ((L + 1 : ℕ) : ℝ)) θ
      rw [show θ * ((L + 1 : ℕ) : ℝ) + θ = θ * ((L + 1 + 1 : ℕ) : ℝ) by push_cast; ring] at h1
      rw [show θ * ((L + 1 : ℕ) : ℝ) - θ = θ * (L : ℝ) by push_cast; ring] at h2
      linarith
    have hcc_ne : Real.cosh x - Real.cos θ ≠ 0 := (cosh_sub_cos_pos_of_pos hx θ).ne'
    have hcalc :
        Real.sin θ -
              Real.exp (-x * (L : ℝ)) *
                (Real.sin (θ * ((L + 1 : ℕ) : ℝ)) - Real.exp (-x) * Real.sin (θ * (L : ℝ))) +
            (Real.exp (-x * ((L + 1 : ℕ) : ℝ)) * Real.sin (θ * ((L + 1 : ℕ) : ℝ))) *
              (2 * (Real.cosh x - Real.cos θ)) =
          Real.sin θ -
            Real.exp (-x * ((L + 1 : ℕ) : ℝ)) *
              (Real.sin (θ * ((L + 1 + 1 : ℕ) : ℝ)) -
                Real.exp (-x) * Real.sin (θ * ((L + 1 : ℕ) : ℝ))) := by
      calc
        Real.sin θ -
              Real.exp (-x * (L : ℝ)) *
                (Real.sin (θ * ((L + 1 : ℕ) : ℝ)) - Real.exp (-x) * Real.sin (θ * (L : ℝ))) +
            (Real.exp (-x * ((L + 1 : ℕ) : ℝ)) * Real.sin (θ * ((L + 1 : ℕ) : ℝ))) *
              (2 * (Real.cosh x - Real.cos θ))
            = Real.sin θ -
                Real.exp (-x * (L : ℝ)) * Real.sin (θ * ((L + 1 : ℕ) : ℝ)) +
                (Real.exp (-x * (L : ℝ)) * Real.exp (-x)) * Real.sin (θ * (L : ℝ)) +
                (Real.exp x * Real.exp (-x * ((L + 1 : ℕ) : ℝ))) *
                  Real.sin (θ * ((L + 1 : ℕ) : ℝ)) +
                Real.exp (-x * ((L + 1 : ℕ) : ℝ)) * Real.exp (-x) *
                  Real.sin (θ * ((L + 1 : ℕ) : ℝ)) -
                Real.exp (-x * ((L + 1 : ℕ) : ℝ)) *
                  (2 * Real.sin (θ * ((L + 1 : ℕ) : ℝ)) * Real.cos θ) := by
              rw [hcosh]; ring
        _ = Real.sin θ -
              Real.exp (-x * ((L + 1 : ℕ) : ℝ)) *
                (Real.sin (θ * ((L + 1 + 1 : ℕ) : ℝ)) -
                  Real.exp (-x) * Real.sin (θ * ((L + 1 : ℕ) : ℝ))) := by
              rw [he1, he2, ← htrig]; ring
    have hdiv (a b c : ℝ) :
        a / (2 * (Real.cosh x - Real.cos θ)) - b / (2 * (Real.cosh x - Real.cos θ)) + c =
          (a - b + c * (2 * (Real.cosh x - Real.cos θ))) / (2 * (Real.cosh x - Real.cos θ)) := by
      field_simp [hden_ne]
    rw [hdiv, hcalc, sub_div]

private lemma abs_sum_exp_neg_mul_sin_le {x : ℝ} (hx : 0 < x) (θ : ℝ) (L : ℕ) :
    |∑ l ∈ Finset.Icc 1 L, Real.exp (-x * (l : ℝ)) * Real.sin (θ * (l : ℝ))| ≤
      3 / (2 * (Real.cosh x - Real.cos θ)) := by
  have hden_pos : 0 < 2 * (Real.cosh x - Real.cos θ) := by
    linarith [cosh_sub_cos_pos_of_pos hx θ]
  have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexpL : Real.exp (-x * (L : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) L])
  have hnum :
      |Real.sin θ -
          Real.exp (-x * (L : ℝ)) *
            (Real.sin (θ * ((L + 1 : ℕ) : ℝ)) - Real.exp (-x) * Real.sin (θ * (L : ℝ)))| ≤
        3 := by
    have hinner :
        |Real.sin (θ * ((L + 1 : ℕ) : ℝ)) - Real.exp (-x) * Real.sin (θ * (L : ℝ))| ≤ 2 := by
      calc
        |Real.sin (θ * ((L + 1 : ℕ) : ℝ)) - Real.exp (-x) * Real.sin (θ * (L : ℝ))|
            ≤ |Real.sin (θ * ((L + 1 : ℕ) : ℝ))| +
                |Real.exp (-x) * Real.sin (θ * (L : ℝ))| := abs_sub _ _
        _ = |Real.sin (θ * ((L + 1 : ℕ) : ℝ))| +
              Real.exp (-x) * |Real.sin (θ * (L : ℝ))| := by
              rw [abs_mul, abs_of_pos (Real.exp_pos (-x))]
        _ ≤ 1 + 1 * 1 :=
              add_le_add (Real.abs_sin_le_one _)
                (mul_le_mul hexp1 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    calc
      |Real.sin θ -
          Real.exp (-x * (L : ℝ)) *
            (Real.sin (θ * ((L + 1 : ℕ) : ℝ)) - Real.exp (-x) * Real.sin (θ * (L : ℝ)))|
          ≤ |Real.sin θ| +
              |Real.exp (-x * (L : ℝ)) *
                (Real.sin (θ * ((L + 1 : ℕ) : ℝ)) -
                  Real.exp (-x) * Real.sin (θ * (L : ℝ)))| := abs_sub _ _
      _ = |Real.sin θ| +
            Real.exp (-x * (L : ℝ)) *
              |Real.sin (θ * ((L + 1 : ℕ) : ℝ)) -
                Real.exp (-x) * Real.sin (θ * (L : ℝ))| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 + 1 * 2 :=
            add_le_add (Real.abs_sin_le_one _)
              (mul_le_mul hexpL hinner (abs_nonneg _) zero_le_one)
      _ = 3 := by norm_num
  rw [sum_exp_neg_mul_sin_eq hx θ L, ← sub_div, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_right hnum hden_pos.le

private lemma tendsto_sum_exp_neg_mul_sin {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    Filter.Tendsto
      (fun L : ℕ ↦ ∑ l ∈ Finset.Icc 1 L, Real.exp (-x * (l : ℝ)) * Real.sin (θ * (l : ℝ)))
      Filter.atTop
      (nhds (Real.sin θ / (2 * (Real.cosh x - Real.cos θ)))) := by
  have hden_pos : 0 < 2 * (Real.cosh x - Real.cos θ) := by
    linarith [cosh_sub_cos_pos_of_pos hx θ]
  have hexp_lt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmaj :
      Filter.Tendsto
        (fun L : ℕ ↦ (2 / (2 * (Real.cosh x - Real.cos θ))) * Real.exp (-x) ^ L)
        Filter.atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg (-x)) hexp_lt1
    simpa only [mul_zero] using hpow.const_mul (2 / (2 * (Real.cosh x - Real.cos θ)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun L ↦ ?_) hmaj
  have hdiff :
      (∑ l ∈ Finset.Icc 1 L, Real.exp (-x * (l : ℝ)) * Real.sin (θ * (l : ℝ))) -
          Real.sin θ / (2 * (Real.cosh x - Real.cos θ)) =
        -(Real.exp (-x * (L : ℝ)) *
          (Real.sin (θ * ((L + 1 : ℕ) : ℝ)) - Real.exp (-x) * Real.sin (θ * (L : ℝ))) /
            (2 * (Real.cosh x - Real.cos θ))) := by
    rw [sum_exp_neg_mul_sin_eq hx θ L]; ring
  have hpow_eq : Real.exp (-x * (L : ℝ)) = Real.exp (-x) ^ L := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hinner :
      |Real.sin (θ * ((L + 1 : ℕ) : ℝ)) - Real.exp (-x) * Real.sin (θ * (L : ℝ))| ≤ 2 := by
    calc
      |Real.sin (θ * ((L + 1 : ℕ) : ℝ)) - Real.exp (-x) * Real.sin (θ * (L : ℝ))|
          ≤ |Real.sin (θ * ((L + 1 : ℕ) : ℝ))| +
              |Real.exp (-x) * Real.sin (θ * (L : ℝ))| := abs_sub _ _
      _ = |Real.sin (θ * ((L + 1 : ℕ) : ℝ))| +
            Real.exp (-x) * |Real.sin (θ * (L : ℝ))| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos (-x))]
      _ ≤ 1 + 1 * 1 :=
            add_le_add (Real.abs_sin_le_one _)
              (mul_le_mul hexp_lt1.le (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one)
      _ = 2 := by norm_num
  rw [hdiff, Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos hden_pos, hpow_eq]
  calc
    Real.exp (-x) ^ L *
          |Real.sin (θ * ((L + 1 : ℕ) : ℝ)) - Real.exp (-x) * Real.sin (θ * (L : ℝ))| /
        (2 * (Real.cosh x - Real.cos θ))
        ≤ Real.exp (-x) ^ L * 2 / (2 * (Real.cosh x - Real.cos θ)) := by
          gcongr
    _ = 2 / (2 * (Real.cosh x - Real.cos θ)) * Real.exp (-x) ^ L := by ring

/-- **Poisson-sine infinite series expansion** (`article.tex:992-993`): for `x > 0` and
`sin θ ≠ 0`,
`(2 / sin θ) ∑'_{l=0}^∞ e^{-x (l + 1)} sin (θ (l + 1)) = (cosh x - cos θ)⁻¹`. -/
theorem hasSum_exp_neg_mul_sin {x : ℝ} (hx : 0 < x) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    HasSum
      (fun l : ℕ ↦
        (2 / Real.sin θ) * Real.exp (-x * ((l + 1 : ℕ) : ℝ)) * Real.sin (θ * ((l + 1 : ℕ) : ℝ)))
      (Real.cosh x - Real.cos θ)⁻¹ := by
  let f : ℕ → ℝ := fun l ↦
    (2 / Real.sin θ) * Real.exp (-x * ((l + 1 : ℕ) : ℝ)) * Real.sin (θ * ((l + 1 : ℕ) : ℝ))
  have hexp_lt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsumm : Summable f := by
    have hgeom : Summable fun l : ℕ ↦ |2 / Real.sin θ| * Real.exp (-x) * Real.exp (-x) ^ l :=
      (summable_geometric_of_lt_one (Real.exp_nonneg (-x)) hexp_lt1).mul_left
        (|2 / Real.sin θ| * Real.exp (-x))
    refine Summable.of_norm_bounded hgeom fun l ↦ ?_
    dsimp only [f]
    have hexp_eq : Real.exp (-x * ((l + 1 : ℕ) : ℝ)) = Real.exp (-x) * Real.exp (-x) ^ l := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hexp_eq, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hpart (L : ℕ) :
      ∑ l ∈ Finset.range L, f l =
        (2 / Real.sin θ) *
          ∑ j ∈ Finset.Icc 1 L, Real.exp (-x * (j : ℝ)) * Real.sin (θ * (j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun l _ ↦ l + 1)
      (fun l hl ↦ Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_range] at hl; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        obtain ⟨h1, hL⟩ := Finset.mem_Icc.mp hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun l _ ↦ by dsimp only [f]; ring)
  have hlim :
      Filter.Tendsto (fun L : ℕ ↦ ∑ l ∈ Finset.range L, f l) Filter.atTop
        (nhds (Real.cosh x - Real.cos θ)⁻¹) := by
    have hcc : Real.cosh x - Real.cos θ ≠ 0 := (cosh_sub_cos_pos_of_pos hx θ).ne'
    have h1 := ((tendsto_sum_exp_neg_mul_sin hx θ).const_mul (2 / Real.sin θ)).congr fun L ↦
      (hpart L).symm
    have hval :
        (2 / Real.sin θ) * (Real.sin θ / (2 * (Real.cosh x - Real.cos θ))) =
          (Real.cosh x - Real.cos θ)⁻¹ := by
      field_simp [hsin, hcc]
    rw [hval] at h1
    exact h1
  have hs := hsumm.hasSum
  rw [tendsto_nhds_unique hs.tendsto_sum_nat hlim] at hs
  exact hs

/-! ### Digamma identities and term-by-term Laplace evaluation -/

private lemma digamma_one_sub_digamma_half :
    Real.digamma 1 - Real.digamma (1 / 2) = 2 * Real.log 2 := by
  have hdup := Real.digamma_two_mul (x := (1 / 2 : ℝ)) fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hdup
  linarith

private lemma integral_exp_neg_mul_cosh_div_cosh_one {n : ℕ} (hn : 2 ≤ n) :
    ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(1 : ℝ) * t) *
          (Real.cosh (((n : ℝ) / 2 - 1) * t) / Real.cosh (((n : ℝ) / 2) * t)) =
      (1 / (n : ℝ)) * (Real.digamma (2 / (n : ℝ)) - Real.digamma (1 / (n : ℝ))) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hb : (0 : ℝ) < (n : ℝ) / 2 := by linarith
  have h1 : (0 : ℝ) < 1 + (n : ℝ) / 2 - ((n : ℝ) / 2 - 1) := by linarith
  have h2 : (0 : ℝ) < 1 + (n : ℝ) / 2 + ((n : ℝ) / 2 - 1) := by linarith
  have hint := integral_exp_neg_mul_cosh_div_cosh_real hb h1 h2
  have ha1 : 3 / 4 + (1 + ((n : ℝ) / 2 - 1)) / (4 * ((n : ℝ) / 2)) = 1 := by
    field_simp [hn_pos.ne']; ring
  have ha2 : 1 / 4 + (1 - ((n : ℝ) / 2 - 1)) / (4 * ((n : ℝ) / 2)) = 1 / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  have ha3 : 3 / 4 + (1 - ((n : ℝ) / 2 - 1)) / (4 * ((n : ℝ) / 2)) = 1 / (n : ℝ) + 1 / 2 := by
    field_simp [hn_pos.ne']; ring
  have ha4 : 1 / 4 + (1 + ((n : ℝ) / 2 - 1)) / (4 * ((n : ℝ) / 2)) = 1 / 2 := by
    field_simp [hn_pos.ne']; ring
  have hdup := Real.digamma_two_mul (x := 1 / (n : ℝ)) fun m hm ↦ by
    have hpos : (0 : ℝ) < 2 * (1 / (n : ℝ)) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show 2 * (1 / (n : ℝ)) = 2 / (n : ℝ) by ring] at hdup
  rw [hint, ha1, ha2, ha3, ha4]
  have hbr :
      Real.digamma 1 - Real.digamma (1 / (n : ℝ)) + Real.digamma (1 / (n : ℝ) + 1 / 2) -
          Real.digamma (1 / 2) =
        2 * (Real.digamma (2 / (n : ℝ)) - Real.digamma (1 / (n : ℝ))) := by
    linarith [digamma_one_sub_digamma_half, hdup]
  rw [hbr]
  field_simp [hn_pos.ne']
  ring

private lemma integral_exp_neg_mul_cosh_div_cosh_ge_two {n l : ℕ} (hn : 2 ≤ n) (hl : 2 ≤ l) :
    ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(l : ℝ) * t) *
          (Real.cosh (((n : ℝ) / 2 - 1) * t) / Real.cosh (((n : ℝ) / 2) * t)) =
      1 / ((l : ℝ) - 1) + (1 / (n : ℝ)) * digammaDiffTerm n l := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hn_pos : (0 : ℝ) < n := by linarith
  have hb : (0 : ℝ) < (n : ℝ) / 2 := by linarith
  have h1 : (0 : ℝ) < (l : ℝ) + (n : ℝ) / 2 - ((n : ℝ) / 2 - 1) := by linarith
  have h2 : (0 : ℝ) < (l : ℝ) + (n : ℝ) / 2 + ((n : ℝ) / 2 - 1) := by linarith
  have hint := integral_exp_neg_mul_cosh_div_cosh_real hb h1 h2
  have hl_sub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  have hl_add : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
  let a : ℝ := ((l - 1 : ℕ) : ℝ) / (2 * (n : ℝ))
  let c : ℝ := ((l + 1 : ℕ) : ℝ) / (2 * (n : ℝ))
  have ha_pos : 0 < a := by
    dsimp only [a]; rw [hl_sub]; exact div_pos (by linarith) (by positivity)
  have hc_pos : 0 < c := by dsimp only [c]; rw [hl_add]; positivity
  have ha1 : 3 / 4 + ((l : ℝ) + ((n : ℝ) / 2 - 1)) / (4 * ((n : ℝ) / 2)) = a + 1 := by
    dsimp only [a]; rw [hl_sub]; field_simp [hn_pos.ne']; ring
  have ha2 : 1 / 4 + ((l : ℝ) - ((n : ℝ) / 2 - 1)) / (4 * ((n : ℝ) / 2)) = c := by
    dsimp only [c]; rw [hl_add]; field_simp [hn_pos.ne']; ring
  have ha3 : 3 / 4 + ((l : ℝ) - ((n : ℝ) / 2 - 1)) / (4 * ((n : ℝ) / 2)) = c + 1 / 2 := by
    dsimp only [c]; rw [hl_add]; field_simp [hn_pos.ne']; ring
  have ha4 : 1 / 4 + ((l : ℝ) + ((n : ℝ) / 2 - 1)) / (4 * ((n : ℝ) / 2)) = a + 1 / 2 := by
    dsimp only [a]; rw [hl_sub]; field_simp [hn_pos.ne']; ring
  have hshift := Real.digamma_apply_add_one (x := a) fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdup_a := Real.digamma_two_mul (x := a) fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdup_c := Real.digamma_two_mul (x := c) fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2a : 2 * a = ((l - 1 : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [a]; field_simp [hn_pos.ne']
  have h2c : 2 * c = ((l + 1 : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [c]; field_simp [hn_pos.ne']
  have hinv_a : 1 / a = 2 * (n : ℝ) / ((l : ℝ) - 1) := by
    dsimp only [a]; rw [hl_sub]; field_simp [hn_pos.ne', (show (l : ℝ) - 1 ≠ 0 by linarith)]
  rw [h2a] at hdup_a
  rw [h2c] at hdup_c
  rw [hinv_a] at hshift
  rw [hint, ha1, ha2, ha3, ha4]
  have hbr :
      Real.digamma (a + 1) - Real.digamma c + Real.digamma (c + 1 / 2) - Real.digamma (a + 1 / 2) =
        2 * (n : ℝ) / ((l : ℝ) - 1) + 2 * digammaDiffTerm n l := by
    rw [digammaDiffTerm_def]
    dsimp only [a, c] at hshift hdup_a hdup_c ⊢
    linarith
  rw [hbr]
  field_simp [hn_pos.ne', (show (l : ℝ) - 1 ≠ 0 by linarith)]
  ring

/-! ### Dominated convergence for the hyperbolic kernel integral -/

private lemma tendsto_sum_sin_mul_integral_cosh {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν)
    (hνn : ν < n) :
    Filter.Tendsto
      (fun L : ℕ ↦
        ∑ l ∈ Finset.Icc 1 L,
          Real.sin (2 * Real.pi * (ν : ℝ) / (n : ℝ) * (l : ℝ)) *
            ∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-(l : ℝ) * t) *
                (Real.cosh (((n : ℝ) / 2 - 1) * t) / Real.cosh (((n : ℝ) / 2) * t)))
      Filter.atTop
      (nhds
        ((Real.sin (2 * Real.pi * (ν : ℝ) / (n : ℝ)) / 2) *
          ∫ t in Set.Ioi (0 : ℝ),
            Real.cosh (t * ((n : ℝ) / 2 - 1)) /
              (Real.cosh (t * (n : ℝ) / 2) *
                (Real.cosh t - Real.cos (2 * Real.pi * (ν : ℝ) / (n : ℝ)))))) := by
  let θ : ℝ := 2 * Real.pi * (ν : ℝ) / (n : ℝ)
  let K : ℝ → ℝ := fun t ↦
    Real.cosh (t * ((n : ℝ) / 2 - 1)) /
      (Real.cosh (t * (n : ℝ) / 2) * (Real.cosh t - Real.cos θ))
  let F : ℕ → ℝ → ℝ := fun L t ↦
    (∑ l ∈ Finset.Icc 1 L, Real.exp (-t * (l : ℝ)) * Real.sin (θ * (l : ℝ))) *
      (Real.cosh (t * ((n : ℝ) / 2 - 1)) / Real.cosh (t * (n : ℝ) / 2))
  have hK_int : IntegrableOn K (Set.Ioi 0) :=
    integrableOn_cosh_div_cosh_mul_cosh_sub_cos hn hν1 hνn
  have hdom :
      Filter.Tendsto (fun L : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), F L t) Filter.atTop
        (nhds (∫ t in Set.Ioi (0 : ℝ), (Real.sin θ / 2) * K t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ (3 / 2 : ℝ) * K t) ?_
      (hK_int.const_mul (3 / 2 : ℝ)) ?_ ?_
    · intro L
      have hcont : Continuous (F L) := by
        dsimp only [F]
        refine Continuous.mul (continuous_finsetSum _ fun l _ ↦ by fun_prop) ?_
        exact Continuous.div (by fun_prop) (by fun_prop) fun t ↦ (Real.cosh_pos _).ne'
      exact hcont.aestronglyMeasurable
    · intro L
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hcc_pos : 0 < Real.cosh t - Real.cos θ := cosh_sub_cos_pos_of_pos ht θ
      have hratio_nn : 0 ≤ Real.cosh (t * ((n : ℝ) / 2 - 1)) / Real.cosh (t * (n : ℝ) / 2) :=
        div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le
      dsimp only [F, K]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hratio_nn]
      calc
        |∑ l ∈ Finset.Icc 1 L, Real.exp (-t * (l : ℝ)) * Real.sin (θ * (l : ℝ))| *
              (Real.cosh (t * ((n : ℝ) / 2 - 1)) / Real.cosh (t * (n : ℝ) / 2))
            ≤ (3 / (2 * (Real.cosh t - Real.cos θ))) *
                (Real.cosh (t * ((n : ℝ) / 2 - 1)) / Real.cosh (t * (n : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (abs_sum_exp_neg_mul_sin_le ht θ L) hratio_nn
        _ = (3 / 2 : ℝ) *
              (Real.cosh (t * ((n : ℝ) / 2 - 1)) /
                (Real.cosh (t * (n : ℝ) / 2) * (Real.cosh t - Real.cos θ))) := by
              field_simp [(Real.cosh_pos _).ne', hcc_pos.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hcc_pos : 0 < Real.cosh t - Real.cos θ := cosh_sub_cos_pos_of_pos ht θ
      have hpt := (tendsto_sum_exp_neg_mul_sin ht θ).mul_const
        (Real.cosh (t * ((n : ℝ) / 2 - 1)) / Real.cosh (t * (n : ℝ) / 2))
      have heq :
          (Real.sin θ / (2 * (Real.cosh t - Real.cos θ))) *
              (Real.cosh (t * ((n : ℝ) / 2 - 1)) / Real.cosh (t * (n : ℝ) / 2)) =
            (Real.sin θ / 2) * K t := by
        dsimp only [K]
        field_simp [(Real.cosh_pos _).ne', hcc_pos.ne']
      rw [heq] at hpt
      exact hpt
  rw [integral_const_mul] at hdom
  refine hdom.congr fun L ↦ ?_
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hrew :
      ∫ t in Set.Ioi (0 : ℝ), F L t =
        ∫ t in Set.Ioi (0 : ℝ),
          ∑ l ∈ Finset.Icc 1 L,
            Real.sin (θ * (l : ℝ)) *
              (Real.exp (-(l : ℝ) * t) *
                (Real.cosh (((n : ℝ) / 2 - 1) * t) / Real.cosh (((n : ℝ) / 2) * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [F]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show -t * (l : ℝ) = -(l : ℝ) * t by ring,
      show t * ((n : ℝ) / 2 - 1) = ((n : ℝ) / 2 - 1) * t by ring,
      show t * (n : ℝ) / 2 = ((n : ℝ) / 2) * t by ring]
    ring
  rw [hrew, integral_finsetSum]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [θ]
    exact integral_const_mul _ _
  · intro l hl
    obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
    have hl_nn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hb : (0 : ℝ) < (n : ℝ) / 2 := by linarith
    have h1 : (0 : ℝ) < (l : ℝ) + (n : ℝ) / 2 - ((n : ℝ) / 2 - 1) := by linarith
    have h2 : (0 : ℝ) < (l : ℝ) + (n : ℝ) / 2 + ((n : ℝ) / 2 - 1) := by linarith
    exact (Real.integrableOn_exp_neg_mul_cosh_div_cosh hb h1 h2).const_mul _

/-! ### Theorem 3: Infinite digamma series representation and convergence rate -/

private lemma sin_two_pi_mul_div_ne_zero {n ν : ℕ} (hν1 : 1 ≤ ν) (hνn : ν < n)
    (h2ν : 2 * ν ≠ n) :
    Real.sin (2 * Real.pi * (ν : ℝ) / (n : ℝ)) ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hν_lt : (ν : ℝ) < n := by exact_mod_cast hνn
  let θ : ℝ := 2 * Real.pi * (ν : ℝ) / (n : ℝ)
  have hθ0 : 0 < θ := by dsimp only [θ]; positivity
  have hθ2 : θ < 2 * Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hθπ : θ ≠ Real.pi := by
    intro h
    dsimp only [θ] at h
    have hmul : 2 * Real.pi * (ν : ℝ) = Real.pi * (n : ℝ) := (div_eq_iff hn_pos.ne').mp h
    have hR : 2 * (ν : ℝ) = (n : ℝ) := by nlinarith [Real.pi_pos]
    exact h2ν (by exact_mod_cast hR)
  rcases lt_or_gt_of_ne hθπ with hlt | hgt
  · exact (Real.sin_pos_of_pos_of_lt_pi hθ0 hlt).ne'
  · have hpos : 0 < Real.sin (θ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hpos
    linarith

/-- Absolute summability of the Theorem 3 digamma-sine series for every `n ≥ 2` and `ν : ℕ`. -/
theorem summable_norm_genWatsonSum_digamma_series {n ν : ℕ} (hn : 2 ≤ n) :
    Summable
      (fun k : ℕ ↦
        ‖(Real.digamma (((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) -
          Real.digamma (((k + 3 : ℕ) : ℝ) / (2 * (n : ℝ))) -
          Real.digamma (((k + 1 : ℕ) : ℝ) / (n : ℝ)) +
          Real.digamma (((k + 3 : ℕ) : ℝ) / (n : ℝ))) *
          Real.sin (2 * Real.pi * (ν : ℝ) * ((k + 2 : ℕ) : ℝ) / (n : ℝ))‖) := by
  have hs :=
    summable_abs_digammaDiffTerm_mul_sin (n := n) (by omega) (2 * Real.pi * (ν : ℝ) / (n : ℝ))
  refine hs.congr fun k ↦ ?_
  rw [Real.norm_eq_abs, digammaDiffTerm_def]
  congr 3
  ring

/-- **Convergence rate of Theorem 3**: for `n ≥ 2`, the `l`-th digamma
coefficient satisfies
`ψ((l - 1)/(2 n)) - ψ((l + 1)/(2 n)) - ψ((l - 1)/n) + ψ((l + 1)/n) ~ -n / l²` as `l → ∞`. -/
theorem genWatsonSum_digamma_coeff_isEquivalent {n : ℕ} (hn : 2 ≤ n) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun l : ℕ ↦
        Real.digamma (((l - 1 : ℕ) : ℝ) / (2 * (n : ℝ))) -
          Real.digamma (((l + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) -
          Real.digamma (((l - 1 : ℕ) : ℝ) / (n : ℝ)) +
          Real.digamma (((l + 1 : ℕ) : ℝ) / (n : ℝ)))
      (fun l : ℕ ↦ -(n : ℝ) / (l : ℝ) ^ 2) := by
  simpa only [digammaDiffTerm_def] using digammaDiffTerm_isEquivalent (n := n) (by omega)

/-- **Theorem 3, `HasSum` form**: for `n ≥ 2`,
`1 ≤ ν < n`, and `2 ν ≠ n`, the digamma-sine series converges to
`(π / 2) sin (2 π ν / n) * ((2 n / π) log (2 sin (π ν / n)) -
(2 / π) (ψ(2 / n) - ψ(1 / n)) - C_n(ν))`. -/
theorem hasSum_genWatsonSum_digamma_series {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hνn : ν < n)
    (h2ν : 2 * ν ≠ n) :
    HasSum
      (fun k : ℕ ↦
        (Real.digamma (((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) -
          Real.digamma (((k + 3 : ℕ) : ℝ) / (2 * (n : ℝ))) -
          Real.digamma (((k + 1 : ℕ) : ℝ) / (n : ℝ)) +
          Real.digamma (((k + 3 : ℕ) : ℝ) / (n : ℝ))) *
          Real.sin (2 * Real.pi * (ν : ℝ) * ((k + 2 : ℕ) : ℝ) / (n : ℝ)))
      (((Real.pi / 2) * Real.sin (2 * Real.pi * (ν : ℝ) / (n : ℝ))) *
        ((2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
          (2 / Real.pi) * (Real.digamma (2 / (n : ℝ)) - Real.digamma (1 / (n : ℝ))) -
          genWatsonSum n (ν : ℤ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hν_lt : (ν : ℝ) < n := by exact_mod_cast hνn
  let θ : ℝ := 2 * Real.pi * (ν : ℝ) / (n : ℝ)
  have hθ0 : 0 < θ := by dsimp only [θ]; positivity
  have hθ2 : θ < 2 * Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ hn_pos]
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin θ ≠ 0 := sin_two_pi_mul_div_ne_zero hν1 hνn h2ν
  let f : ℕ → ℝ := fun k ↦ digammaDiffTerm n (k + 2) * Real.sin (θ * ((k + 2 : ℕ) : ℝ))
  have hsumm : Summable f := (summable_abs_digammaDiffTerm_mul_sin (n := n) (by omega) θ).of_abs
  let S : ℝ := ∑' k : ℕ, f k
  let I : ℝ :=
    ∫ t in Set.Ioi (0 : ℝ),
      Real.cosh (t * ((n : ℝ) / 2 - 1)) /
        (Real.cosh (t * (n : ℝ) / 2) * (Real.cosh t - Real.cos θ))
  have hsplit (L : ℕ) :
      ∑ l ∈ Finset.Icc 1 (L + 1),
          Real.sin (θ * (l : ℝ)) *
            ∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-(l : ℝ) * t) *
                (Real.cosh (((n : ℝ) / 2 - 1) * t) / Real.cosh (((n : ℝ) / 2) * t)) =
        (Real.sin θ / (n : ℝ)) * (Real.digamma (2 / (n : ℝ)) - Real.digamma (1 / (n : ℝ))) +
          (∑ l ∈ Finset.Icc 2 (L + 1), Real.sin (θ * (l : ℝ)) / ((l : ℝ) - 1)) +
          (1 / (n : ℝ)) * ∑ k ∈ Finset.range L, f k := by
    have hins : Finset.Icc 1 (L + 1) = insert 1 (Finset.Icc 2 (L + 1)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : 1 ∉ Finset.Icc 2 (L + 1) := by simp
    rw [hins, Finset.sum_insert hnotmem, Nat.cast_one, mul_one,
      integral_exp_neg_mul_cosh_div_cosh_one hn]
    have htail :
        ∑ l ∈ Finset.Icc 2 (L + 1),
            Real.sin (θ * (l : ℝ)) *
              ∫ t in Set.Ioi (0 : ℝ),
                Real.exp (-(l : ℝ) * t) *
                  (Real.cosh (((n : ℝ) / 2 - 1) * t) / Real.cosh (((n : ℝ) / 2) * t)) =
          (∑ l ∈ Finset.Icc 2 (L + 1), Real.sin (θ * (l : ℝ)) / ((l : ℝ) - 1)) +
            (1 / (n : ℝ)) * ∑ k ∈ Finset.range L, f k := by
      have hterm :
          ∑ l ∈ Finset.Icc 2 (L + 1),
              Real.sin (θ * (l : ℝ)) *
                ∫ t in Set.Ioi (0 : ℝ),
                  Real.exp (-(l : ℝ) * t) *
                    (Real.cosh (((n : ℝ) / 2 - 1) * t) / Real.cosh (((n : ℝ) / 2) * t)) =
            ∑ l ∈ Finset.Icc 2 (L + 1),
              (Real.sin (θ * (l : ℝ)) / ((l : ℝ) - 1) +
                (1 / (n : ℝ)) * (digammaDiffTerm n l * Real.sin (θ * (l : ℝ)))) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        obtain ⟨hl2, _⟩ := Finset.mem_Icc.mp hl
        rw [integral_exp_neg_mul_cosh_div_cosh_ge_two hn hl2]
        ring
      rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      symm
      refine Finset.sum_bij (fun k _ ↦ k + 2)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun l hl ↦ by
          obtain ⟨h2, hL⟩ := Finset.mem_Icc.mp hl
          exact ⟨l - 2, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ ↦ rfl)
    rw [htail]
    ring
  have hlim1 :
      Filter.Tendsto
        (fun L : ℕ ↦
          ∑ l ∈ Finset.Icc 1 (L + 1),
            Real.sin (θ * (l : ℝ)) *
              ∫ t in Set.Ioi (0 : ℝ),
                Real.exp (-(l : ℝ) * t) *
                  (Real.cosh (((n : ℝ) / 2 - 1) * t) / Real.cosh (((n : ℝ) / 2) * t)))
        Filter.atTop (nhds ((Real.sin θ / 2) * I)) :=
    (tendsto_sum_sin_mul_integral_cosh hn hν1 hνn).comp (tendsto_add_atTop_nat 1)
  have hlim2 :
      Filter.Tendsto
        (fun L : ℕ ↦
          (Real.sin θ / (n : ℝ)) * (Real.digamma (2 / (n : ℝ)) - Real.digamma (1 / (n : ℝ))) +
            (∑ l ∈ Finset.Icc 2 (L + 1), Real.sin (θ * (l : ℝ)) / ((l : ℝ) - 1)) +
            (1 / (n : ℝ)) * ∑ k ∈ Finset.range L, f k)
        Filter.atTop
        (nhds
          ((Real.sin θ / (n : ℝ)) * (Real.digamma (2 / (n : ℝ)) - Real.digamma (1 / (n : ℝ))) +
            ((Real.pi - θ) / 2 * Real.cos θ - Real.sin θ * Real.log (2 * Real.sin (θ / 2))) +
            (1 / (n : ℝ)) * S)) :=
    ((tendsto_const_nhds.add (tendsto_sum_sin_div_sub_one hθ0 hθ2)).add
      (hsumm.hasSum.tendsto_sum_nat.const_mul (1 / (n : ℝ))))
  have heq_lim :
      (Real.sin θ / 2) * I =
        (Real.sin θ / (n : ℝ)) * (Real.digamma (2 / (n : ℝ)) - Real.digamma (1 / (n : ℝ))) +
          ((Real.pi - θ) / 2 * Real.cos θ - Real.sin θ * Real.log (2 * Real.sin (θ / 2))) +
          (1 / (n : ℝ)) * S :=
    tendsto_nhds_unique hlim1 (hlim2.congr fun L ↦ (hsplit L).symm)
  have hC : genWatsonSum n (ν : ℤ) =
      ((n : ℝ) - 2 * (ν : ℝ)) * Real.cot θ - ((n : ℝ) / Real.pi) * I :=
    genWatsonSum_eq_cot_sub_integral_cosh hn hν1 hνn h2ν
  have hhalf : θ / 2 = Real.pi * (ν : ℝ) / (n : ℝ) := by dsimp only [θ]; ring
  have hS_eq :
      S =
        ((Real.pi / 2) * Real.sin θ) *
          ((2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
            (2 / Real.pi) * (Real.digamma (2 / (n : ℝ)) - Real.digamma (1 / (n : ℝ))) -
            genWatsonSum n (ν : ℤ)) := by
    rw [hC, Real.cot_eq_cos_div_sin, ← hhalf]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hθ_rel : (n : ℝ) - 2 * (ν : ℝ) = (n : ℝ) * (Real.pi - θ) / Real.pi := by
      dsimp only [θ]; field_simp [hn_pos.ne', hpi_ne]
    have hI_eq :
        I =
          (2 / Real.sin θ) *
            ((Real.sin θ / (n : ℝ)) * (Real.digamma (2 / (n : ℝ)) - Real.digamma (1 / (n : ℝ))) +
              ((Real.pi - θ) / 2 * Real.cos θ - Real.sin θ * Real.log (2 * Real.sin (θ / 2))) +
              (1 / (n : ℝ)) * S) := by
      field_simp [hsin_ne] at heq_lim ⊢
      linarith
    rw [hI_eq, hθ_rel]
    field_simp [hn_pos.ne', hpi_ne, hsin_ne]
    ring
  have hs := hsumm.hasSum
  rw [show (∑' k : ℕ, f k) = S from rfl, hS_eq] at hs
  refine hs.congr_fun fun k ↦ ?_
  dsimp only [f, θ]
  rw [digammaDiffTerm_def]
  congr 3
  ring

/-- **Theorem 3**: for `n ≥ 2`, `1 ≤ ν < n`, and
`2 ν ≠ n`,
`C_n(ν) = (2 n / π) log (2 sin (π ν / n)) - (2 / π) (ψ(2 / n) - ψ(1 / n)) -
(2 / π) csc (2 π ν / n) ∑'_{k=0}^∞ (ψ((k + 1)/(2 n)) - ψ((k + 3)/(2 n)) -
ψ((k + 1)/n) + ψ((k + 3)/n)) sin (2 π ν (k + 2) / n)`. -/
theorem genWatsonSum_eq_tsum_digamma {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hνn : ν < n)
    (h2ν : 2 * ν ≠ n) :
    genWatsonSum n (ν : ℤ) =
      (2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
        (2 / Real.pi) * (Real.digamma (2 / (n : ℝ)) - Real.digamma (1 / (n : ℝ))) -
        (2 / Real.pi) * (Real.sin (2 * Real.pi * (ν : ℝ) / (n : ℝ)))⁻¹ *
          ∑' k : ℕ,
            (Real.digamma (((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) -
              Real.digamma (((k + 3 : ℕ) : ℝ) / (2 * (n : ℝ))) -
              Real.digamma (((k + 1 : ℕ) : ℝ) / (n : ℝ)) +
              Real.digamma (((k + 3 : ℕ) : ℝ) / (n : ℝ))) *
              Real.sin (2 * Real.pi * (ν : ℝ) * ((k + 2 : ℕ) : ℝ) / (n : ℝ)) := by
  have htsum := (hasSum_genWatsonSum_digamma_series hn hν1 hνn h2ν).tsum_eq
  have hsin_ne : Real.sin (2 * Real.pi * (ν : ℝ) / (n : ℝ)) ≠ 0 :=
    sin_two_pi_mul_div_ne_zero hν1 hνn h2ν
  rw [htsum]
  field_simp [Real.pi_ne_zero, hsin_ne]
  ring

end Papers.arxiv_2407_19223
