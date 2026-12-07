module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07123.Defs
public import Papers.arxiv_2403_07123.HarmonicZetaMellin
public import Papers.arxiv_2403_07123.HurwitzZetaPos

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Analytic Continuation, Laurent Series, and Special Values of $\zeta_H(s, a, b)$ and $\zeta_H$

Formalizes $M$-independence, Dirichlet series, meromorphicity, shift relation Eq. (33), Laurent
expansion Eq. (3) at $s = 1$, poles/residues at $s = 0$ and $s = 1 - 2j$, and negative-even
evaluations of $\zeta_H(s, a, b)$, $\zeta_H(s, a)$, and $S_{1,s}^{++}(a, b)$ from
`C_H_Zeta.tex` (§1, §4–§5).

## Main declarations

- `zetaH3With_eq_of_le`, `zetaH3_eq_zetaH3With`, `zetaH3_eq_gamma_inv_integral`,
  `zetaH3_eq_gamma_inv_integral_hurwitzLerchPhi`, `hasSum_zetaH3`, `hasSum_zetaH`,
  `hasSum_paramEulerSumPP`: $M$-independence, Mellin representations on $\mathrm{Re}(s) > 1$,
  and Dirichlet series (`C_H_Zeta.tex`, Eqs. (2), (37), `[KDCC, Eq. (14)]`).
- `analyticOnNhd_zetaH3`, `analyticOnNhd_zetaH`, `analyticOnNhd_paramEulerSumPP_half`:
  meromorphic analyticity resolving removable singularities at $-n$ where $B_{n+1}(1+a-b) = 0$.
- `zetaH_add_one`, `exists_analyticAt_zetaH_one`, `hasSum_zetaH_laurent_at_one`,
  `exists_analyticAt_zetaH_zero`, `tendsto_zetaH_zero_residue`, `tendsto_zetaH_sub_half_div_zero`,
  `tendsto_zetaH_residue_one_sub_two_mul`, `zetaH_neg_two_mul`, `zetaH_neg_two_mul_one`,
  `zetaH_neg_two_mul_half`, `paramEulerSumPP_zero_zero_half`,
  `paramEulerSumPP_neg_two_mul_zero_half`: shift Eq. (33), Laurent expansion Eq. (3) at $1$,
  residues at $0$ and $1 - 2j$, and negative-even values (`C_H_Zeta.tex` L1738–1740,
  Corollaries 5.3–5.4).
-/

public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology

namespace Papers.arxiv_2403_07123

private noncomputable def zetaH3RationalReg (M : ℕ) (a b : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (M + 1),
    ((realBernoulliEval n (1 + a - b) : ℂ) / (n.factorial : ℂ)) *
      ((if n = m then 0 else ((s + (n : ℂ) - 1) ^ 2)⁻¹ + (tailConst a : ℂ) / (s + (n : ℂ) - 1)) -
        ∑ j ∈ Finset.Ico 1 (M + 1), if n + j = m then 0
          else ((realBernoulliEval j (1 - a) : ℂ) / ((j.factorial : ℂ) * (j : ℂ))) /
            (s + (n : ℂ) + (j : ℂ) - 1))

private lemma analyticAt_zetaH3RationalReg (M : ℕ) (a b : ℝ) (m : ℕ) {s : ℂ}
    (hs : ∀ k : ℕ, k ≠ m → s ≠ 1 - (k : ℂ)) :
    AnalyticAt ℂ (zetaH3RationalReg M a b m) s := by
  refine Finset.analyticAt_fun_sum _ fun n _ ↦ analyticAt_const.mul (AnalyticAt.sub ?_ ?_)
  · by_cases hnm : n = m
    · simp only [hnm, ↓reduceIte]; exact analyticAt_const
    · simp only [hnm, ↓reduceIte]
      have hne : s + (n : ℂ) - 1 ≠ 0 := fun h ↦ hs n hnm (by linear_combination h)
      exact ((analyticAt_id.add analyticAt_const).sub analyticAt_const |>.pow 2 |>.inv
        (pow_ne_zero 2 hne)).add (analyticAt_const.div
          ((analyticAt_id.add analyticAt_const).sub analyticAt_const) hne)
  · refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
    by_cases hnj : n + j = m
    · simp only [hnj, ↓reduceIte]; exact analyticAt_const
    · simp only [hnj, ↓reduceIte]
      have hne : s + (n : ℂ) + (j : ℂ) - 1 ≠ 0 := fun h ↦
        hs (n + j) hnj (by push_cast; linear_combination h)
      exact analyticAt_const.div
        (((analyticAt_id.add analyticAt_const).add analyticAt_const).sub analyticAt_const) hne

private lemma zetaH3RationalPart_decomp (M : ℕ) (a b : ℝ) {m : ℕ} (hm : m ≤ M) (s : ℂ) :
    zetaH3RationalPart M a b s =
      ((realBernoulliEval m (1 + a - b) : ℂ) / (m.factorial : ℂ)) / (s - (1 - (m : ℂ))) ^ 2 +
      (((realBernoulliEval m (1 + a - b) : ℂ) / (m.factorial : ℂ)) * (tailConst a : ℂ) -
        ∑ k ∈ Finset.range m,
          ((realBernoulliEval k (1 + a - b) : ℂ) / (k.factorial : ℂ)) *
            ((realBernoulliEval (m - k) (1 - a) : ℂ) /
              (((m - k).factorial : ℂ) * ((m - k : ℕ) : ℂ)))) / (s - (1 - (m : ℂ))) +
      zetaH3RationalReg M a b m s := by
  have hm_mem : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  let c : ℕ → ℂ := fun n ↦ (realBernoulliEval n (1 + a - b) : ℂ) / (n.factorial : ℂ)
  let d : ℕ → ℂ := fun j ↦ (realBernoulliEval j (1 - a) : ℂ) / ((j.factorial : ℂ) * (j : ℂ))
  have hden : ∀ k : ℕ, s + (k : ℂ) - 1 = s - (1 - (k : ℂ)) := fun _ ↦ by ring
  have h1 : ∑ n ∈ Finset.range (M + 1), c n *
        ((if n = m then 0 else ((s + (n : ℂ) - 1) ^ 2)⁻¹ +
            (tailConst a : ℂ) / (s + (n : ℂ) - 1)) -
          (((s + (n : ℂ) - 1) ^ 2)⁻¹ + (tailConst a : ℂ) / (s + (n : ℂ) - 1))) =
      -(c m / (s - (1 - (m : ℂ))) ^ 2 + c m * (tailConst a : ℂ) / (s - (1 - (m : ℂ)))) := by
    rw [Finset.sum_eq_single m]
    · simp [hden m, div_eq_mul_inv]; ring
    · intro n _ hnm; simp [hnm]
    · intro h; exact absurd hm_mem h
  have h2 : ∑ n ∈ Finset.range (M + 1), c n * ∑ j ∈ Finset.Ico 1 (M + 1),
        (d j / (s + (n : ℂ) + (j : ℂ) - 1) -
          if n + j = m then 0 else d j / (s + (n : ℂ) + (j : ℂ) - 1)) =
      (∑ k ∈ Finset.range m, c k * d (m - k)) / (s - (1 - (m : ℂ))) := by
    have hsplit : Finset.range (M + 1) = Finset.range m ∪ Finset.Ico m (M + 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m (M + 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhi : ∑ n ∈ Finset.Ico m (M + 1), c n * ∑ j ∈ Finset.Ico 1 (M + 1),
          (d j / (s + (n : ℂ) + (j : ℂ) - 1) -
            if n + j = m then 0 else d j / (s + (n : ℂ) + (j : ℂ) - 1)) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      rw [Finset.sum_eq_zero fun j hj ↦ ?_, mul_zero]
      rw [Finset.mem_Ico] at hj
      have hne : n + j ≠ m := by omega
      simp [hne]
    rw [hhi, add_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hjk : m - k ∈ Finset.Ico 1 (M + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (m - k)]
    · have hadd : k + (m - k) = m := by omega
      simp only [hadd, ↓reduceIte, sub_zero]
      rw [show s + (k : ℂ) + ((m - k : ℕ) : ℂ) - 1 = s - (1 - (m : ℂ)) by
        push_cast [Nat.cast_sub hk.le]; ring]; ring
    · intro j _ hjn
      have hne : k + j ≠ m := by omega
      simp [hne]
    · intro hnot; exact absurd hjk hnot
  have hdiff : zetaH3RationalReg M a b m s - zetaH3RationalPart M a b s =
      ∑ n ∈ Finset.range (M + 1), c n *
        ((if n = m then 0 else ((s + (n : ℂ) - 1) ^ 2)⁻¹ +
            (tailConst a : ℂ) / (s + (n : ℂ) - 1)) -
          (((s + (n : ℂ) - 1) ^ 2)⁻¹ + (tailConst a : ℂ) / (s + (n : ℂ) - 1))) +
      ∑ n ∈ Finset.range (M + 1), c n * ∑ j ∈ Finset.Ico 1 (M + 1),
        (d j / (s + (n : ℂ) + (j : ℂ) - 1) -
          if n + j = m then 0 else d j / (s + (n : ℂ) + (j : ℂ) - 1)) := by
    rw [zetaH3RationalReg, zetaH3RationalPart_def, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change c n * _ - c n * _ = _; rw [Finset.sum_sub_distrib]; ring
  rw [h1, h2] at hdiff
  change zetaH3RationalPart M a b s =
    c m / (s - (1 - (m : ℂ))) ^ 2 + (c m * (tailConst a : ℂ) -
      ∑ k ∈ Finset.range m, c k * d (m - k)) / (s - (1 - (m : ℂ))) +
    zetaH3RationalReg M a b m s
  linear_combination -hdiff

private noncomputable def zetaH3RegCore (M : ℕ) (a b : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  (∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) *
      ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
        kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ)) +
    (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) *
      ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x : ℝ) : ℂ)) +
    zetaH3RationalReg M a b m s

private lemma analyticAt_zetaH3RegCore {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M m : ℕ) {s : ℂ}
    (hs_re : -(M : ℝ) < s.re) (hs : ∀ k : ℕ, k ≠ m → s ≠ 1 - (k : ℂ)) :
    AnalyticAt ℂ (zetaH3RegCore M a b m) s :=
  ((analyticOnNhd_zetaH3_Ioo_integral ha M s hs_re).add
    ((differentiable_zetaH3_Ioi_integral ha hb).analyticAt s)).add
    (analyticAt_zetaH3RationalReg M a b m hs)

private lemma analyticOnNhd_zetaH3With_away {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ zetaH3With M s a b)
      ({s : ℂ | -(M : ℝ) < s.re} \ {s : ℂ | ∃ k : ℕ, s = 1 - (k : ℂ)}) := by
  intro s₀ ⟨hs₀_re, hs₀_not⟩
  have hev : (fun s : ℂ ↦ zetaH3With M s a b) =ᶠ[𝓝 s₀] fun s : ℂ ↦
      (Complex.Gamma s)⁻¹ *
        ((∫ x in Set.Ioo (0 : ℝ) 1, (x : ℂ) ^ (s - 1) *
            ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x -
              kernelSingularPoly (a - b) M x * tailSingularPoly a M x : ℝ) : ℂ)) +
          (∫ x in Set.Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) *
            ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x : ℝ) : ℂ)) +
          zetaH3RationalPart M a b s) := by
    have hs_open : IsOpen ({s : ℂ | ∃ n : ℕ, n < M ∧ s = -(n : ℂ) ∧
        realBernoulliEval (n + 1) (1 + a - b) = 0}ᶜ) :=
      isOpen_compl_of_subset_one_sub_nat fun _ ⟨n, _, h1, _⟩ ↦
        ⟨n + 1, by rw [h1]; push_cast; ring⟩
    filter_upwards [hs_open.mem_nhds fun ⟨n, _, h1, _⟩ ↦
      hs₀_not ⟨n + 1, by rw [h1]; push_cast; ring⟩] with s hs
    exact zetaH3With_eq_of_not_neg_nat hs
  have hrat : AnalyticAt ℂ (zetaH3RationalPart M a b) s₀ := by
    rw [show zetaH3RationalPart M a b = fun s ↦ ∑ n ∈ Finset.range (M + 1),
        ((realBernoulliEval n (1 + a - b) : ℂ) / (n.factorial : ℂ)) *
          (((s + (n : ℂ) - 1) ^ 2)⁻¹ + (tailConst a : ℂ) / (s + (n : ℂ) - 1) -
            ∑ j ∈ Finset.Ico 1 (M + 1),
              ((realBernoulliEval j (1 - a) : ℂ) / ((j.factorial : ℂ) * (j : ℂ))) /
                (s + (n : ℂ) + (j : ℂ) - 1)) from funext (zetaH3RationalPart_def M a b)]
    refine Finset.analyticAt_fun_sum _ fun n _ ↦ analyticAt_const.mul (AnalyticAt.sub ?_ ?_)
    · have hne : s₀ + (n : ℂ) - 1 ≠ 0 := fun h ↦ hs₀_not ⟨n, by linear_combination h⟩
      exact ((analyticAt_id.add analyticAt_const).sub analyticAt_const |>.pow 2 |>.inv
        (pow_ne_zero 2 hne)).add (analyticAt_const.div
          ((analyticAt_id.add analyticAt_const).sub analyticAt_const) hne)
    · refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
      have hne : s₀ + (n : ℂ) + (j : ℂ) - 1 ≠ 0 := fun h ↦
        hs₀_not ⟨n + j, by push_cast; linear_combination h⟩
      exact analyticAt_const.div
        (((analyticAt_id.add analyticAt_const).add analyticAt_const).sub analyticAt_const) hne
  exact ((Complex.differentiable_one_div_Gamma.analyticAt s₀).mul
    (((analyticOnNhd_zetaH3_Ioo_integral ha M s₀ hs₀_re).add
      ((differentiable_zetaH3_Ioi_integral ha hb).analyticAt s₀)).add hrat)).congr hev.symm

/-- $M$-independence of `zetaH3With`: for `a, b > 0`, `M₁ ≤ M₂`, and `-(M₁ : ℝ) < s.re`,
`zetaH3With M₁ s a b = zetaH3With M₂ s a b`. -/
theorem zetaH3With_eq_of_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    {s : ℂ} (hs : -(M₁ : ℝ) < s.re) :
    zetaH3With M₁ s a b = zetaH3With M₂ s a b := by
  have hM_cast : (M₁ : ℝ) ≤ M₂ := by exact_mod_cast hM
  have heq_away : ∀ z : ℂ, -(M₁ : ℝ) < z.re → (∀ k : ℕ, z ≠ 1 - (k : ℂ)) →
      zetaH3With M₁ z a b = zetaH3With M₂ z a b := fun z hz hzk ↦ by
    have h1 := analyticOnNhd_zetaH3With_away ha hb M₁
    have h2 := (analyticOnNhd_zetaH3With_away ha hb M₂).mono
      (s := {w : ℂ | -(M₁ : ℝ) < w.re} \ {w : ℂ | ∃ k : ℕ, w = 1 - (k : ℂ)}) fun w hw ↦
      ⟨by have hw1 : -(M₁ : ℝ) < w.re := hw.1; change -(M₂ : ℝ) < w.re; linarith, hw.2⟩
    have hev : (fun w ↦ zetaH3With M₁ w a b) =ᶠ[𝓝 (2 : ℂ)] (fun w ↦ zetaH3With M₂ w a b) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (1 : ℝ) < (2 : ℂ).re)] with w hw
      rw [zetaH3With_eq_gamma_inv_integral ha hb M₁ hw,
        zetaH3With_eq_gamma_inv_integral ha hb M₂ hw]
    have h2_mem : (2 : ℂ) ∈ {w : ℂ | -(M₁ : ℝ) < w.re} \ {w : ℂ | ∃ k : ℕ, w = 1 - (k : ℂ)} := by
      refine ⟨by simp; linarith [Nat.cast_nonneg (α := ℝ) M₁], fun ⟨k, hk⟩ ↦ ?_⟩
      have := congrArg Complex.re hk; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact h1.eqOn_of_preconnected_of_eventuallyEq h2
      (isPreconnected_re_gt_sdiff_of_subset_one_sub_nat _ fun _ h ↦ h) h2_mem hev
      ⟨hz, fun ⟨k, hk⟩ ↦ hzk k hk⟩
  by_cases hzk : ∀ k : ℕ, s ≠ 1 - (k : ℂ)
  · exact heq_away s hs hzk
  · push Not at hzk; obtain ⟨k, rfl⟩ := hzk
    cases k with
    | zero =>
      simp only [Nat.cast_zero, sub_zero]
      let q : ℂ → ℂ := fun z ↦ (Complex.Gamma z)⁻¹
      let f : ℕ → ℂ → ℂ := fun M z ↦ q z * zetaH3RegCore M a b 0 z
      have hf_cont : ∀ M : ℕ, ContinuousAt (f M) 1 := fun M ↦
        ((Complex.differentiable_one_div_Gamma.analyticAt 1).mul
          (analyticAt_zetaH3RegCore ha hb M 0 (by simp; linarith [Nat.cast_nonneg (α := ℝ) M])
            fun j hj heq ↦ by
              have hre := congrArg Complex.re heq; simp at hre
              have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj
              linarith)).continuousAt
      have hf_eq : ∀ M : ℕ, f M 1 = zetaH3With M 1 a b := fun M ↦ by
        rw [zetaH3With_eq_of_re_pos M (by simp)]
        have hrat1 : zetaH3RationalReg M a b 0 1 = zetaH3RationalPart M a b 1 := by
          rw [zetaH3RationalReg, zetaH3RationalPart_def]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          cases n with
          | zero =>
            simp only [↓reduceIte, CharP.cast_eq_zero, add_zero, sub_self,
              zero_pow two_ne_zero, inv_zero, div_zero, zero_add]
            congr 1; refine congrArg (_ - ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
            have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
            simp only [show j ≠ 0 by omega, ↓reduceIte]
          | succ n =>
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            congr 1; refine congrArg (_ - ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
            simp only [show n + 1 + j ≠ 0 by omega, ↓reduceIte]
        dsimp only [f, q, zetaH3RegCore]; rw [hrat1]
      have hball : ∀ᶠ z in 𝓝[≠] (1 : ℂ), z ∈ Metric.ball (1 : ℂ) (1 / 2) \ {1} :=
        inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 (by norm_num))) self_mem_nhdsWithin
      have hf_ev : f M₁ =ᶠ[𝓝[≠] (1 : ℂ)] f M₂ := by
        filter_upwards [hball] with z ⟨hzb, hz1⟩
        have hz_re : 0 < z.re := by
          have := (Complex.abs_re_le_norm (z - 1)).trans_lt (by simpa [dist_eq_norm] using hzb)
          rw [Complex.sub_re, Complex.one_re] at this; linarith [(abs_lt.mp this).1]
        have hzk' : ∀ j : ℕ, z ≠ 1 - (j : ℂ) := fun j hzj ↦ by
          cases j with
          | zero => exact hz1 (by simpa using hzj)
          | succ j =>
            have := congrArg Complex.re hzj; simp at this
            linarith [Nat.cast_nonneg (α := ℝ) j]
        have hsub := heq_away z (by linarith [Nat.cast_nonneg (α := ℝ) M₁]) hzk'
        rw [zetaH3With_eq_of_re_pos M₁ hz_re, zetaH3With_eq_of_re_pos M₂ hz_re] at hsub
        have hdecomp (M : ℕ) : zetaH3RationalPart M a b z =
            (1 : ℂ) / (z - 1) ^ 2 + (tailConst a : ℂ) / (z - 1) +
            zetaH3RationalReg M a b 0 z := by
          simpa [realBernoulliEval_zero] using zetaH3RationalPart_decomp M a b (Nat.zero_le M) z
        have h1' : f M₁ z + q z * (1 / (z - 1) ^ 2 + (tailConst a : ℂ) / (z - 1)) =
            f M₂ z + q z * (1 / (z - 1) ^ 2 + (tailConst a : ℂ) / (z - 1)) := by
          have := hsub; rw [hdecomp M₁, hdecomp M₂] at this
          dsimp only [f, q, zetaH3RegCore] at *; linear_combination this
        exact add_right_cancel h1'
      rw [← hf_eq M₁, ← hf_eq M₂]
      exact tendsto_nhds_unique ((hf_cont M₁).continuousWithinAt.tendsto.congr' hf_ev)
        (hf_cont M₂).continuousWithinAt.tendsto
    | succ n =>
      have hs_eq : 1 - ((n + 1 : ℕ) : ℂ) = -(n : ℂ) := by push_cast; ring
      rw [hs_eq] at hs ⊢
      have hnM₁ : n < M₁ := by
        simp only [Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff] at hs; exact_mod_cast hs
      have hnM₂ : n < M₂ := lt_of_lt_of_le hnM₁ hM
      by_cases hB : realBernoulliEval (n + 1) (1 + a - b) = 0
      · rw [zetaH3With_neg_nat hnM₁ hB, zetaH3With_neg_nat hnM₂ hB]
      · have hnot : ∀ M, ¬∃ m : ℕ, m < M ∧ -(n : ℂ) = -(m : ℂ) ∧
            realBernoulliEval (m + 1) (1 + a - b) = 0 := fun M ⟨m, _, hm, hBm⟩ ↦ by
          have hmn : n = m := by
            have hre := congrArg Complex.re hm
            simp only [Complex.neg_re, Complex.natCast_re, neg_inj] at hre
            exact_mod_cast hre
          exact hB (hmn ▸ hBm)
        rw [zetaH3With_eq_of_not_neg_nat (hnot M₁), zetaH3With_eq_of_not_neg_nat (hnot M₂),
          Complex.Gamma_neg_nat_eq_zero, inv_zero, zero_mul, zero_mul]

/-- Consistency of `zetaH3 s a b` with `zetaH3With M s a b` whenever `-(M : ℝ) < s.re`. -/
theorem zetaH3_eq_zetaH3With {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) {s : ℂ}
    (hs : -(M : ℝ) < s.re) :
    zetaH3 s a b = zetaH3With M s a b := by
  let M₀ : ℕ := Nat.floor (max 1 (2 - s.re))
  have hM₀ : -(M₀ : ℝ) < s.re := by
    have h1 : 2 - s.re ≤ max 1 (2 - s.re) := le_max_right _ _
    have h2 : max 1 (2 - s.re) < (M₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  rw [zetaH3_def]
  exact (zetaH3With_eq_of_le ha hb (le_max_left M₀ M) hM₀).trans
    (zetaH3With_eq_of_le ha hb (le_max_right M₀ M) hs).symm

/-- Mellin integral representation of `zetaH3 s a b` on $\mathrm{Re}(s) > 1$
via `upperMellinTail`. -/
theorem zetaH3_eq_gamma_inv_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : ℂ} (hs : 1 < s.re) :
    zetaH3 s a b =
      (Complex.Gamma s)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
        ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x : ℝ) : ℂ) := by
  rw [zetaH3_eq_zetaH3With ha hb 0 (by simp; linarith),
    zetaH3With_eq_gamma_inv_integral ha hb 0 hs]

/-- Mellin–Hurwitz–Lerch integral representation (`[KDCC, Eq. (14)]`) on $\mathrm{Re}(s) > 1$:
$$\zeta_H(s, a, b) = \frac{1}{\Gamma(s)} \int_0^\infty \frac{x^{s-1} e^{-b x}}{1 - e^{-x}}
  \Phi(e^{-x}, 1; a)\,dx.$$ -/
theorem zetaH3_eq_gamma_inv_integral_hurwitzLerchPhi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : ℂ}
    (hs : 1 < s.re) :
    zetaH3 s a b =
      (Complex.Gamma s)⁻¹ * ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) / (1 - Complex.exp (-(x : ℂ))) * Complex.exp (-(b : ℂ) * x) *
          Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ) := by
  rw [zetaH3_eq_gamma_inv_integral ha hb hs]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_sub,
    upperMellinTail_eq_exp_mul_hurwitzLerchPhi ha hx]
  have hneg : ((-(x : ℝ) : ℝ) : ℂ) = -(x : ℂ) := by push_cast; rfl
  have hexp : Complex.exp (((a : ℂ) - (b : ℂ)) * (x : ℂ)) * Complex.exp (-(a : ℂ) * (x : ℂ)) =
      Complex.exp (-(b : ℂ) * (x : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  rw [hneg]
  calc (x : ℂ) ^ (s - 1) * (Complex.exp (((a : ℂ) - b) * x) / (1 - Complex.exp (-x)) *
        (Complex.exp (-(a : ℂ) * x) * Complex.hurwitzLerchPhi (Complex.exp (-x)) 1 a))
      = (x : ℂ) ^ (s - 1) / (1 - Complex.exp (-x)) *
          (Complex.exp (((a : ℂ) - b) * x) * Complex.exp (-(a : ℂ) * x)) *
          Complex.hurwitzLerchPhi (Complex.exp (-x)) 1 a := by ring
    _ = _ := by rw [hexp]

private lemma summable_norm_shiftedHarmonic_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ‖shiftedHarmonic n (a : ℂ) / ((n : ℂ) + (b : ℂ)) ^ s‖ := by
  let δ : ℝ := min (1 / 2) ((s.re - 1) / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδs : δ ≤ (s.re - 1) / 2 := min_le_right _ _
  have hsum_rpow : ∀ r : ℝ, 1 < r → Summable fun n : ℕ ↦ 1 / ((n : ℝ) + b) ^ r := fun r hr ↦ by
    refine (summable_nat_add_iff 1).mp (((Real.summable_one_div_nat_rpow.mpr hr).comp_injective
      (add_left_injective 1)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_)
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith))
  refine (((hsum_rpow s.re hs).mul_left a⁻¹).add
    ((hsum_rpow (s.re - δ) (by linarith)).mul_left δ⁻¹)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hnb : 0 < (n : ℝ) + b := by positivity
  have hsh : ‖shiftedHarmonic n (a : ℂ)‖ ≤ a⁻¹ + Harmonic.genHarmonic n 1 := by
    rw [shiftedHarmonic_def, Finset.sum_range_succ', add_comm]
    simp only [Nat.cast_zero, zero_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
    · refine (norm_sum_le _ _).trans ?_
      rw [Harmonic.genHarmonic_eq_sum_range]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.rpow_neg_one]
      exact inv_anti₀ (by positivity) (by push_cast; linarith)
  have hgh : Harmonic.genHarmonic n 1 ≤ ((n : ℝ) + b) ^ δ / δ :=
    calc Harmonic.genHarmonic n 1 ≤ Harmonic.genHarmonic n (1 - δ) :=
          Harmonic.genHarmonic_anti_right n
            (by linarith [min_le_left (1 / 2 : ℝ) ((s.re - 1) / 2)])
      _ ≤ (n : ℝ) ^ (1 - (1 - δ)) / (1 - (1 - δ)) :=
          Harmonic.genHarmonic_le_rpow_div_one_sub n
            (by linarith [min_le_left (1 / 2 : ℝ) ((s.re - 1) / 2)]) (by linarith)
      _ = (n : ℝ) ^ δ / δ := by ring_nf
      _ ≤ ((n : ℝ) + b) ^ δ / δ :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) hδ0.le)
            hδ0.le
  have hnorm_den : ‖((n : ℂ) + (b : ℂ)) ^ s‖ = ((n : ℝ) + b) ^ s.re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_cpow_eq_rpow_re_of_pos hnb]
  rw [norm_div, hnorm_den]
  calc ‖shiftedHarmonic n (a : ℂ)‖ / ((n : ℝ) + b) ^ s.re
      ≤ (a⁻¹ + ((n : ℝ) + b) ^ δ / δ) / ((n : ℝ) + b) ^ s.re :=
        div_le_div_of_nonneg_right (hsh.trans (add_le_add le_rfl hgh)) (by positivity)
    _ = a⁻¹ * (1 / ((n : ℝ) + b) ^ s.re) + δ⁻¹ * (1 / ((n : ℝ) + b) ^ (s.re - δ)) := by
        rw [add_div, div_div, div_eq_mul_inv, div_eq_mul_inv, Real.rpow_sub hnb]
        have h1 : ((n : ℝ) + b) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hnb _).ne'
        have h2 : ((n : ℝ) + b) ^ s.re ≠ 0 := (Real.rpow_pos_of_pos hnb _).ne'
        have hδne : δ ≠ 0 := hδ0.ne'
        field_simp [h1, h2, hδne]

/-- Dirichlet series representation of `zetaH3 s a b` for `a, b > 0` and `1 < s.re`:
$$\zeta_H(s, a, b) = \sum_{n=0}^\infty \frac{H_n(a)}{(n + b)^s}.$$ -/
theorem hasSum_zetaH3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ shiftedHarmonic n (a : ℂ) / ((n : ℂ) + (b : ℂ)) ^ s) (zetaH3 s a b) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hpoint : ∀ x ∈ Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
        ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x : ℝ) : ℂ) =
      ∑' n : ℕ, (x : ℂ) ^ (s - 1) *
        (shiftedHarmonic n (a : ℂ) * Complex.exp (-(((n : ℝ) + b : ℝ) : ℂ) * (x : ℂ))) := by
    intro x (hx : 0 < x)
    let u : ℂ := Complex.exp (-(x : ℂ))
    have hu : ‖u‖ < 1 := by
      rw [show u = Complex.exp ((-(x : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp_ofReal]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    let f : ℕ → ℂ := fun k ↦ ((k : ℂ) + (a : ℂ))⁻¹ * u ^ k
    let g : ℕ → ℂ := fun m ↦ u ^ m
    have hf_sum : HasSum f (Complex.exp ((a : ℂ) * x) * (upperMellinTail a x : ℂ)) := by
      have h1 : HasSum (fun k : ℕ ↦ ((Real.exp (a * x) *
            (Real.exp (-((k : ℝ) + a) * x) / ((k : ℝ) + a)) : ℝ) : ℂ))
          (Complex.exp ((a : ℂ) * x) * (upperMellinTail a x : ℂ)) := by
        simpa [Complex.ofReal_exp] using
          Complex.ofRealCLM.hasSum ((hasSum_upperMellinTail ha hx).mul_left (Real.exp (a * x)))
      refine h1.congr_fun fun k ↦ ?_
      dsimp only [f, u]
      rw [← Complex.exp_nat_mul, mul_comm, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_exp, Complex.ofReal_exp,
        div_eq_mul_inv, ← mul_assoc, ← Complex.exp_add]
      congr 1; push_cast; ring_nf
    have hf_norm : Summable (fun k ↦ ‖f k‖) := by
      refine ((summable_geometric_of_lt_one (norm_nonneg u) hu).mul_left a⁻¹).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      dsimp only [f]
      rw [norm_mul, norm_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_pow, mul_comm, mul_comm a⁻¹]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ ha (by linarith [Nat.cast_nonneg (α := ℝ) k] : a ≤ (k : ℝ) + a))
        (pow_nonneg (norm_nonneg u) k)
    have hg_sum : HasSum g (1 - u)⁻¹ := hasSum_geometric_of_norm_lt_one hu
    have hg_norm : Summable (fun m ↦ ‖g m‖) :=
      (summable_geometric_of_lt_one (norm_nonneg u) hu).congr fun m ↦ (norm_pow u m).symm
    have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [hf_sum.tsum_eq, hg_sum.tsum_eq] at hprod
    have hprod2 : HasSum
        (fun n : ℕ ↦ shiftedHarmonic n (a : ℂ) * Complex.exp (-(((n : ℝ) + b : ℝ) : ℂ) * x))
        (Complex.exp (-(b : ℂ) * x) *
          (Complex.exp ((a : ℂ) * x) * (upperMellinTail a x : ℂ) * (1 - u)⁻¹)) := by
      refine (hprod.mul_left (Complex.exp (-(b : ℂ) * x))).congr_fun fun n ↦ ?_
      have hsum : ∑ k ∈ Finset.range (n + 1), f k * g (n - k) =
          shiftedHarmonic n (a : ℂ) * u ^ n := by
        rw [shiftedHarmonic_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [f, g]
        rw [mul_assoc, ← pow_add,
          Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      dsimp only [u] at hsum ⊢
      rw [hsum, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hrhs : Complex.exp (-(b : ℂ) * x) *
          (Complex.exp ((a : ℂ) * x) * (upperMellinTail a x : ℂ) * (1 - u)⁻¹) =
        ((Real.exp ((a - b) * x) / (1 - Real.exp (-x)) * upperMellinTail a x : ℝ) : ℂ) := by
      dsimp only [u]
      rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, div_eq_mul_inv]
      push_cast [Complex.ofReal_exp]
      rw [show -(b : ℂ) * x + (a : ℂ) * x = ((a : ℂ) - b) * x by ring]; ring
    rw [hrhs] at hprod2; rw [← hprod2.tsum_eq, ← tsum_mul_left]
  let F : ℕ → ℝ → ℂ := fun n x ↦
    (x : ℂ) ^ (s - 1) * (shiftedHarmonic n (a : ℂ) * Complex.exp (-(((n : ℝ) + b : ℝ) : ℂ) * x))
  have hF_norm : ∀ (n : ℕ) {x : ℝ}, 0 < x →
      ‖F n x‖ = ‖shiftedHarmonic n (a : ℂ)‖ *
        (x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + b) * x))) :=
    fun n {x} hx ↦ by
      have hre : (-(((n : ℝ) + b : ℝ) : ℂ) * (x : ℂ)).re = -(((n : ℝ) + b) * x) := by
        simp [Complex.mul_re]; ring
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
        Complex.sub_re, Complex.one_re, hre]; ring
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦ by
    refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0
      (by positivity : 0 < (n : ℝ) + b)).const_mul ‖shiftedHarmonic n (a : ℂ)‖).mono'
      (ContinuousOn.aestronglyMeasurable (fun x (hx : 0 < x) ↦
        ((Complex.continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx.ne')).mul
          (by fun_prop)).continuousWithinAt) measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hF_norm n hx).le)
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖) := by
    have hEq : (fun n : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖) =
        fun n : ℕ ↦ Real.Gamma s.re * ‖shiftedHarmonic n (a : ℂ) / ((n : ℂ) + (b : ℂ)) ^ s‖ :=
      funext fun n ↦ by
        have hnb : 0 < (n : ℝ) + b := by positivity
        have hcongr : ∫ x in Set.Ioi (0 : ℝ), ‖F n x‖ = ∫ x in Set.Ioi (0 : ℝ),
              ‖shiftedHarmonic n (a : ℂ)‖ * (x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + b) * x))) :=
          setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hF_norm n hx
        have hden : ‖((n : ℂ) + (b : ℂ)) ^ s‖ = ((n : ℝ) + b) ^ s.re := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_add,
            Complex.norm_cpow_eq_rpow_re_of_pos hnb]
        rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hnb,
          Real.div_rpow zero_le_one hnb.le, Real.one_rpow, norm_div, hden]; ring
    rw [hEq]; exact (summable_norm_shiftedHarmonic_div_cpow ha hb hs).mul_left _
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hF_eval : ∀ n : ℕ, (Complex.Gamma s)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), F n x =
        shiftedHarmonic n (a : ℂ) / ((n : ℂ) + (b : ℂ)) ^ s := fun n ↦ by
    have hnb : 0 < (n : ℝ) + b := by positivity
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), F n x = shiftedHarmonic n (a : ℂ) *
        ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
          Complex.exp (-((((n : ℝ) + b : ℝ) : ℂ) * (x : ℂ))) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        dsimp only [F]; rw [neg_mul]; ring
    rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi hs0 hnb]
    have hnb_ne : (((n : ℝ) + b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnb.ne'
    have hpow_ne : (((n : ℝ) + b : ℝ) : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hnb_ne)
    have h1_div : (1 / (((n : ℝ) + b : ℝ) : ℂ)) ^ s = ((((n : ℝ) + b : ℝ) : ℂ) ^ s)⁻¹ := by
      have hmul : (1 / (((n : ℝ) + b : ℝ) : ℂ)) ^ s * (((n : ℝ) + b : ℝ) : ℂ) ^ s = 1 := by
        rw [one_div, ← Complex.ofReal_inv,
          ← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hnb.le) hnb.le s,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hnb.ne', Complex.ofReal_one, Complex.one_cpow]
      exact mul_right_cancel₀ hpow_ne (hmul.trans (inv_mul_cancel₀ hpow_ne).symm)
    rw [h1_div]; push_cast; field_simp [Complex.Gamma_ne_zero_of_re_pos hs0]
  rw [zetaH3_eq_gamma_inv_integral ha hb hs,
    setIntegral_congr_fun measurableSet_Ioi hpoint, ← htsum]
  have htsum_eq : (Complex.Gamma s)⁻¹ * ∑' n : ℕ, ∫ x in Set.Ioi (0 : ℝ), F n x =
      ∑' n : ℕ, shiftedHarmonic n (a : ℂ) / ((n : ℂ) + (b : ℂ)) ^ s := by
    rw [← tsum_mul_left]; exact tsum_congr hF_eval
  rw [htsum_eq]
  exact ((summable_norm_shiftedHarmonic_div_cpow ha hb hs).of_norm).hasSum

/-- Dirichlet series representation of `zetaH s a` (`C_H_Zeta.tex`, Eq. (2)) for `a > 0` and
`1 < s.re`: $\zeta_H(s, a) = \sum_{n=0}^\infty \frac{H_n(a)}{(n + a)^s}$. -/
theorem hasSum_zetaH {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ shiftedHarmonic n (a : ℂ) / ((n : ℂ) + (a : ℂ)) ^ s) (zetaH s a) := by
  rw [zetaH_def]; exact hasSum_zetaH3 ha ha hs

/-- Dirichlet series representation of `paramEulerSumPP s a b` (`C_H_Zeta.tex`, Eq. (37)) for
`a > -1`, `b > -1`, and `1 < s.re`:
$$S_{1,s}^{++}(a, b) = \sum_{n=1}^\infty \frac{\mathcal{H}_n^{(1)}(a)}{(n + b)^s}.$$ -/
theorem hasSum_paramEulerSumPP {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ paramHarmonic (n + 1) (a : ℂ) / (((n + 1 : ℕ) : ℂ) + (b : ℂ)) ^ s)
      (paramEulerSumPP s a b) := by
  rw [paramEulerSumPP_def]
  refine (hasSum_zetaH3 (a := a + 1) (b := b + 1) (by linarith) (by linarith) hs).congr_fun
    fun n ↦ ?_
  rw [paramHarmonic_succ_eq_shiftedHarmonic, show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by
    push_cast; rfl]
  push_cast
  rw [add_assoc (n : ℂ) 1 (b : ℂ), add_comm (1 : ℂ) (b : ℂ)]

/-! ### 4. Analyticity and Removable Singularities of `zetaH3`, `zetaH`, and `paramEulerSumPP` -/

private lemma tendsto_inv_Gamma_div_sub_neg_nat (n : ℕ) :
    Tendsto (fun s : ℂ ↦ (Complex.Gamma s)⁻¹ / (s - -(n : ℂ))) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1 : ℂ) ^ n * (n.factorial : ℂ))) := by
  have ht := hasDerivAt_iff_tendsto_slope.mp (Complex.hasDerivAt_inv_Gamma_neg_nat n)
  refine ht.congr' (Eventually.of_forall fun s ↦ ?_)
  simp [slope_def_field, Complex.Gamma_neg_nat_eq_zero]

private lemma analyticAt_zetaH3With_neg_nat {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {M n : ℕ}
    (hnM : n < M) (hB : realBernoulliEval (n + 1) (1 + a - b) = 0) :
    AnalyticAt ℂ (fun s : ℂ ↦ zetaH3With M s a b) (-(n : ℂ)) := by
  let s₀ : ℂ := -(n : ℂ)
  let q : ℂ → ℂ := fun s ↦ (Complex.Gamma s)⁻¹
  let C : ℂ := ∑ k ∈ Finset.range (n + 1),
    ((realBernoulliEval k (1 + a - b) : ℂ) / (k.factorial : ℂ)) *
      ((realBernoulliEval (n + 1 - k) (1 - a) : ℂ) /
        (((n + 1 - k).factorial : ℂ) * ((n + 1 - k : ℕ) : ℂ)))
  have hball_sub : ∀ s ∈ Metric.ball s₀ (1 / 2),
      -(M : ℝ) < s.re ∧ (s ≠ s₀ → ∀ k : ℕ, s ≠ 1 - (k : ℂ)) := fun s hsb ↦ by
    have hnorm : ‖s - s₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hsb
    have hre := (Complex.abs_re_le_norm (s - s₀)).trans_lt hnorm
    rw [Complex.sub_re, show s₀.re = -(n : ℝ) by simp [s₀]] at hre
    have hMn : (n : ℝ) + 1 ≤ M := by exact_mod_cast hnM
    refine ⟨by linarith [(abs_lt.mp hre).1], fun hss₀ k hsk ↦ ?_⟩
    rcases eq_or_ne k (n + 1) with rfl | hkn
    · exact hss₀ (by rw [hsk]; dsimp [s₀]; push_cast; ring)
    · have hdist : ‖s - s₀‖ = |(n + 1 : ℝ) - k| := by
        rw [hsk, show (1 - (k : ℂ)) - s₀ = (((n + 1 : ℝ) - (k : ℝ) : ℝ) : ℂ) by
          dsimp [s₀]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
      have hge1 : (1 : ℝ) ≤ |(n + 1 : ℝ) - k| := by
        rcases lt_or_gt_of_ne hkn with hlt | hgt
        · have : (k : ℝ) + 1 ≤ (n + 1 : ℝ) := by exact_mod_cast hlt
          linarith [le_abs_self ((n + 1 : ℝ) - k)]
        · have : (n + 1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
          linarith [neg_le_abs ((n + 1 : ℝ) - k)]
      linarith
  have hd_punc : ∀ᶠ s in 𝓝[≠] s₀, DifferentiableAt ℂ (fun z : ℂ ↦ zetaH3With M z a b) s := by
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀
      (by norm_num : (0 : ℝ) < 1 / 2))) self_mem_nhdsWithin] with s ⟨hsb, hss₀⟩
    have ⟨hs_re, hsk⟩ := hball_sub s hsb
    exact (analyticOnNhd_zetaH3With_away ha hb M s
      ⟨hs_re, fun ⟨k, hk⟩ ↦ hsk hss₀ k hk⟩).differentiableAt
  have hcont_at : ContinuousAt (fun s : ℂ ↦ zetaH3With M s a b) s₀ := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have hq_lim : Tendsto (fun s : ℂ ↦ q s * (-C / (s - s₀))) (𝓝[≠] s₀)
        (𝓝 (-((-1 : ℂ) ^ n * (n.factorial : ℂ)) * C)) := by
      have h := (tendsto_inv_Gamma_div_sub_neg_nat n).const_mul (-C)
      rw [show (-C) * ((-1 : ℂ) ^ n * (n.factorial : ℂ)) =
          -((-1 : ℂ) ^ n * (n.factorial : ℂ)) * C by ring] at h
      exact h.congr' (Eventually.of_forall fun s ↦ by dsimp [q, s₀]; ring)
    have hreg_lim : Tendsto (fun s : ℂ ↦ q s * zetaH3RegCore M a b (n + 1) s)
        (𝓝[≠] s₀) (𝓝 0) := by
      have hq0 : ContinuousAt q s₀ := (Complex.differentiable_one_div_Gamma s₀).continuousAt
      have hq_val : q s₀ = 0 := by simp [q, s₀, Complex.Gamma_neg_nat_eq_zero]
      have hcore : ContinuousAt (zetaH3RegCore M a b (n + 1)) s₀ :=
        (analyticAt_zetaH3RegCore ha hb M (n + 1)
          (by simp only [s₀, Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff]
              exact_mod_cast hnM)
          fun k hk heq ↦ by
            have := congrArg Complex.re heq
            simp only [s₀, Complex.neg_re, Complex.natCast_re, Complex.sub_re,
              Complex.one_re] at this
            exact hk (by exact_mod_cast (by linarith : (k : ℝ) = (n + 1 : ℝ)))).continuousAt
      simpa [hq_val] using hq0.continuousWithinAt.tendsto.mul hcore.continuousWithinAt.tendsto
    have hsum := hreg_lim.add hq_lim
    rw [zero_add, ← zetaH3With_neg_nat hnM hB] at hsum
    refine hsum.congr' ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀
      (by norm_num : (0 : ℝ) < 1 / 2))) self_mem_nhdsWithin] with s ⟨hsb, hss₀⟩
    have ⟨_, hsk⟩ := hball_sub s hsb
    have hnot : ¬∃ m : ℕ, m < M ∧ s = -(m : ℂ) ∧
        realBernoulliEval (m + 1) (1 + a - b) = 0 := fun ⟨m, _, hm, _⟩ ↦
      hsk hss₀ (m + 1) (by rw [hm]; push_cast; ring)
    rw [zetaH3With_eq_of_not_neg_nat hnot, zetaH3RationalPart_decomp M a b hnM s,
      hB, Complex.ofReal_zero, zero_div, zero_div, zero_mul, zero_sub, zero_add,
      show 1 - ((n + 1 : ℕ) : ℂ) = s₀ by dsimp [s₀]; push_cast; ring]
    change q s * zetaH3RegCore M a b (n + 1) s + q s * (-C / (s - s₀)) =
      q s * (_ + _ + (-C / (s - s₀) + zetaH3RationalReg M a b (n + 1) s))
    dsimp only [zetaH3RegCore]; ring
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd_punc hcont_at

/-- Meromorphic analyticity of `zetaH3 · a b` away from $s = 1$ and the non-positive integers
$s = -n$ where $B_{n+1}(1 + a - b) \neq 0$ (all $-n$ with $B_{n+1}(1 + a - b) = 0$ are removable
singularities). -/
theorem analyticOnNhd_zetaH3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ zetaH3 s a b)
      ({(1 : ℂ)} ∪ {s : ℂ | ∃ n : ℕ, s = -(n : ℂ) ∧
        realBernoulliEval (n + 1) (1 + a - b) ≠ 0})ᶜ := by
  intro s₀ hs₀
  let M : ℕ := Nat.floor (max 1 (2 - s₀.re)) + 2
  have hev : (fun s : ℂ ↦ zetaH3 s a b) =ᶠ[𝓝 s₀] (fun s : ℂ ↦ zetaH3With M s a b) := by
    filter_upwards [Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1 / 2)] with s hsb
    have hre : -(M : ℝ) < s.re := by
      have h1 : ‖s - s₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hsb
      have h2 := (Complex.abs_re_le_norm (s - s₀)).trans_lt h1
      rw [Complex.sub_re] at h2
      have hle : 2 - s₀.re ≤ max 1 (2 - s₀.re) := le_max_right _ _
      have hlt : max 1 (2 - s₀.re) < (Nat.floor (max 1 (2 - s₀.re)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      dsimp [M]; push_cast; linarith [(abs_lt.mp h2).1]
    exact zetaH3_eq_zetaH3With ha hb M hre
  have hM_re : -(M : ℝ) < s₀.re := by
    have h1 : 2 - s₀.re ≤ max 1 (2 - s₀.re) := le_max_right _ _
    have h2 : max 1 (2 - s₀.re) < (Nat.floor (max 1 (2 - s₀.re)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    dsimp [M]; push_cast; linarith
  by_cases hzk : ∃ k : ℕ, s₀ = 1 - (k : ℂ)
  · obtain ⟨k, hk⟩ := hzk
    cases k with
    | zero => exact absurd (by simpa using hk) (fun h ↦ hs₀ (Or.inl h))
    | succ n =>
      have hs₀_eq : s₀ = -(n : ℂ) := by rw [hk]; push_cast; ring
      have hB : realBernoulliEval (n + 1) (1 + a - b) = 0 := by
        by_contra hne; exact hs₀ (Or.inr ⟨n, hs₀_eq, hne⟩)
      have hnM : n < M := by
        rw [hs₀_eq] at hM_re
        simp only [Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff] at hM_re
        exact_mod_cast hM_re
      exact (hs₀_eq.symm ▸ analyticAt_zetaH3With_neg_nat ha hb hnM hB).congr hev.symm
  · exact (analyticOnNhd_zetaH3With_away ha hb M s₀ ⟨hM_re, hzk⟩).congr hev.symm

/-- Vanishing of `realBernoulliEval (2 * m + 1) 1` for $m \ge 1$. -/
theorem realBernoulliEval_two_mul_add_one_one {m : ℕ} (hm : 1 ≤ m) :
    realBernoulliEval (2 * m + 1) 1 = 0 := by
  rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, realBernoulliEval_ratCast,
    Polynomial.bernoulli_eval_one, bernoulli'_eq_zero_of_odd ⟨m, rfl⟩ (by omega), Rat.cast_zero]

/-- Vanishing of `realBernoulliEval (2 * m + 1) (1 / 2)` for all $m \in \mathbb{N}$. -/
theorem realBernoulliEval_two_mul_add_one_half (m : ℕ) :
    realBernoulliEval (2 * m + 1) (1 / 2) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [realBernoulliEval_one]
  · have hdup := bernoulliFun_duplication (2 * m + 1) 0
    have hb0 : bernoulliFun (2 * m + 1) 0 = 0 := by
      rw [bernoulliFun_eval_zero, bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega), Rat.cast_zero]
    rw [zero_div, zero_add, hb0, zero_add, mul_zero, mul_eq_zero] at hdup
    rcases hdup with hpow | hval
    · exact absurd hpow (pow_ne_zero _ two_ne_zero)
    · rwa [realBernoulliEval_def, Polynomial.eval_map_algebraMap, ← bernoulliFun_eq_aeval]

/-- Analyticity of `zetaH · a` away from $\{1, 0\} \cup \{1 - 2j : j \ge 1\}$ (`C_H_Zeta.tex`
L201–203) for `a > 0`; in particular `zetaH · a` is analytic at $-2m$ for all $m \ge 1$. -/
theorem analyticOnNhd_zetaH {a : ℝ} (ha : 0 < a) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ zetaH s a)
      ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))ᶜ := by
  rw [show (fun s : ℂ ↦ zetaH s a) = fun s ↦ zetaH3 s a a from funext fun s ↦ zetaH_def s a]
  refine (analyticOnNhd_zetaH3 ha ha).mono fun s hs ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range, not_or, not_exists, Set.mem_ofPred_eq] at hs ⊢
  refine ⟨hs.1.1, fun n ↦ ?_⟩
  rintro ⟨hn, hB⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases eq_or_ne m 0 with rfl | hm
    · exact hs.1.2 (by simpa using hn)
    · rw [show (m + m + 1 : ℕ) = 2 * m + 1 by omega, add_sub_cancel_right] at hB
      exact hB (realBernoulliEval_two_mul_add_one_one (Nat.pos_of_ne_zero hm))
  · exact hs.2 m (by rw [hn]; push_cast; ring)

/-- Analyticity of `paramEulerSumPP · 0 (1 / 2)` away from $\{1\} \cup \{1 - 2j : j \ge 1\}$;
unlike `zetaH`, $s = 0$ is a removable singularity. -/
theorem analyticOnNhd_paramEulerSumPP_half :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ paramEulerSumPP s 0 (1 / 2))
      ({(1 : ℂ)} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))ᶜ := by
  rw [show (fun s : ℂ ↦ paramEulerSumPP s 0 (1 / 2)) =
      fun s ↦ zetaH3 s (0 + 1) (1 / 2 + 1) from funext fun s ↦ paramEulerSumPP_def s 0 (1 / 2)]
  refine (analyticOnNhd_zetaH3 (by norm_num) (by norm_num)).mono fun s hs ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
    not_or, not_exists, Set.mem_ofPred_eq] at hs ⊢
  refine ⟨hs.1, fun n ↦ ?_⟩
  rintro ⟨hn, hB⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (1 + (0 + 1) - (1 / 2 + 1) : ℝ) = 1 / 2 by norm_num,
      show m + m + 1 = 2 * m + 1 by omega] at hB
    exact hB (realBernoulliEval_two_mul_add_one_half m)
  · exact hs.2 m (by rw [hn]; push_cast; ring)

/-! ### 5. Shift Relation Eq. (33), Laurent Series at `1`, Residues, and `-2m` Values -/

/-- Shift relation (`C_H_Zeta.tex`, Eq. (33)): for $a > 0$ and
$s \notin \{1, 0\} \cup \{1 - 2j : j \ge 1\}$,
$$\zeta_H(s, a + 1) = \zeta_H(s, a) - \frac{1}{a} \zeta(s, a).$$ -/
theorem zetaH_add_one {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : s ∉ ({(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ)))) :
    zetaH s (a + 1) = zetaH s a - (a : ℂ)⁻¹ * hurwitzZetaPos a s := by
  let S : Set ℂ := {(1 : ℂ), 0} ∪ Set.range (fun j : ℕ ↦ 1 - 2 * ((j + 1 : ℕ) : ℂ))
  let α : ℝ := min 0 (s.re - 1)
  let U : Set ℂ := {w : ℂ | α < w.re} \ S
  have hpre : IsPreconnected U := isPreconnected_re_gt_sdiff_of_subset_one_sub_nat α fun w hw ↦ by
    rcases hw with (rfl | rfl) | ⟨j, rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2 * (j + 1), by push_cast; ring⟩
  have hLHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ zetaH z (a + 1)) U :=
    (analyticOnNhd_zetaH (by linarith)).mono (fun _ (hw : _ ∈ {w : ℂ | α < w.re} \ S) ↦ hw.2)
  have hRHS : AnalyticOnNhd ℂ (fun z : ℂ ↦ zetaH z a - (a : ℂ)⁻¹ * hurwitzZetaPos a z) U :=
    ((analyticOnNhd_zetaH ha).mono (fun _ (hw : _ ∈ {w : ℂ | α < w.re} \ S) ↦ hw.2)).sub
      (analyticOnNhd_const.mul ((analyticOnNhd_hurwitzZetaPos ha).mono
        (fun w (hw : w ∈ {w : ℂ | α < w.re} \ S) (h1 : w = 1) ↦ hw.2 (Or.inl (Or.inl h1)))))
  have hev : (fun z : ℂ ↦ zetaH z (a + 1)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ ↦ zetaH z a - (a : ℂ)⁻¹ * hurwitzZetaPos a z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have h1 := (hasSum_zetaH (by linarith : 0 < a + 1) hz).congr_fun
      (g := fun n ↦ (shiftedHarmonic (n + 1) (a : ℂ) - (a : ℂ)⁻¹) /
        (((n + 1 : ℕ) : ℂ) + (a : ℂ)) ^ z) fun n ↦ by
        have hsh : shiftedHarmonic n ((a + 1 : ℝ) : ℂ) =
            shiftedHarmonic (n + 1) (a : ℂ) - (a : ℂ)⁻¹ := by
          rw [shiftedHarmonic_def, shiftedHarmonic_def]
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_add]
          have : ∑ k ∈ Finset.range (n + 1), ((k : ℂ) + ((a + 1 : ℝ) : ℂ))⁻¹ =
              ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℂ) + (a : ℂ))⁻¹ :=
            Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
          rw [this]; ring
        rw [hsh]; push_cast; ring_nf
    have h2 := ((hasSum_nat_add_iff' 1).mpr (hasSum_zetaH ha hz)).sub
      (((hasSum_nat_add_iff' 1).mpr (hasSum_one_div_hurwitzZetaPos ha hz)).mul_left (a : ℂ)⁻¹)
    simp only [Finset.sum_range_one, shiftedHarmonic_zero, Nat.cast_zero, zero_add, one_div] at h2
    have hhead : (a : ℂ)⁻¹ / (a : ℂ) ^ z - (a : ℂ)⁻¹ * ((a : ℂ) ^ z)⁻¹ = 0 := by ring
    rw [show zetaH z a - (a : ℂ)⁻¹ / (a : ℂ) ^ z -
        (a : ℂ)⁻¹ * (hurwitzZetaPos a z - ((a : ℂ) ^ z)⁻¹) =
        zetaH z a - (a : ℂ)⁻¹ * hurwitzZetaPos a z by linear_combination -hhead] at h2
    exact h1.unique (h2.congr_fun fun n ↦ by ring)
  have h2_mem : (2 : ℂ) ∈ U := by
    refine ⟨by dsimp [α]; linarith [min_le_left (0 : ℝ) (s.re - 1)], ?_⟩
    simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      not_or, not_exists]
    refine ⟨⟨by norm_num, by norm_num⟩, fun j heq ↦ ?_⟩
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hs_mem : s ∈ U := ⟨by dsimp [α]; linarith [min_le_right (0 : ℝ) (s.re - 1)], hs⟩
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS hpre h2_mem hev hs_mem

/-- Shift relation Eq. (33) specialized to negative even integers $-2m$ ($m \ge 1$). -/
theorem zetaH_add_one_neg_two_mul {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 1 ≤ m) :
    zetaH (-2 * (m : ℂ)) (a + 1) =
      zetaH (-2 * (m : ℂ)) a - (a : ℂ)⁻¹ * hurwitzZetaPos a (-2 * (m : ℂ)) := by
  refine zetaH_add_one ha ?_
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, not_or,
    not_exists]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun j hj ↦ ?_⟩
  · have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.zero_re] at hre
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · have hre := congrArg Complex.re hj
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Complex.sub_re,
      Complex.one_re] at hre
    have hZ : 1 - 2 * ((j : ℤ) + 1) = -2 * (m : ℤ) := by exact_mod_cast hre
    omega

private lemma zetaH_one_decomp {a : ℝ} (ha : 0 < a) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball (1 : ℂ) 1) ∧
      ∀ s ∈ Metric.ball (1 : ℂ) 1 \ {(1 : ℂ)},
        zetaH s a - 1 / (s - 1) ^ 2 - stieltjesConst 0 a / (s - 1) = h s := by
  let q : ℂ → ℂ := fun s ↦ (Complex.Gamma s)⁻¹
  let q₁ : ℂ → ℂ := dslope q 1
  let q₂ : ℂ → ℂ := dslope q₁ 1
  have hq_diff : DifferentiableOn ℂ q Set.univ :=
    Complex.differentiable_one_div_Gamma.differentiableOn
  have hq1_diff : DifferentiableOn ℂ q₁ Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hq_diff
  have hq2_diff : DifferentiableOn ℂ q₂ Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hq1_diff
  have hball_re : ∀ s ∈ Metric.ball (1 : ℂ) 1, 0 < s.re := fun s hsb ↦ by
    have h1 : ‖s - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hsb
    have h2 := (Complex.abs_re_le_norm (s - 1)).trans_lt h1
    rw [Complex.sub_re, Complex.one_re] at h2; linarith [(abs_lt.mp h2).1]
  let h : ℂ → ℂ := fun s ↦ q₂ s + (tailConst a : ℂ) * q₁ s + q s * zetaH3RegCore 1 a a 0 s
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball 1 1) := by
    refine ((hq2_diff.analyticOnNhd isOpen_univ).mono (Set.subset_univ _) |>.add
      (analyticOnNhd_const.mul ((hq1_diff.analyticOnNhd isOpen_univ).mono
        (Set.subset_univ _)))).add
      (((hq_diff.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)).mul fun s hs ↦ ?_)
    refine analyticAt_zetaH3RegCore ha ha 1 0 (by linarith [hball_re s hs]) fun k hk heq ↦ ?_
    have hre : s.re = 1 - (k : ℝ) := by simpa using congrArg Complex.re heq
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
    linarith [hball_re s hs]
  refine ⟨h, hh_an, fun s ⟨hsb, hs1⟩ ↦ ?_⟩
  have hs_re : 0 < s.re := hball_re s hsb
  have hzw : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hq1_val : q₁ 1 = (Real.eulerMascheroniConstant : ℂ) := by
    have hd : deriv q 1 = (Real.eulerMascheroniConstant : ℂ) := by
      simpa [q, invGammaDerivAtOne_def, iteratedDeriv_one] using invGammaDerivAtOne_one
    rw [show q₁ 1 = dslope q 1 1 from rfl, dslope_same, hd]
  have hq_rel : q s = 1 + (s - 1) * q₁ s := by
    have h1 : (s - 1) * q₁ s = q s - 1 := by
      simpa [q, q₁, smul_eq_mul] using sub_smul_dslope q 1 s
    linear_combination -h1
  have hq1_rel : q₁ s = (Real.eulerMascheroniConstant : ℂ) + (s - 1) * q₂ s := by
    have h1 : (s - 1) * q₂ s = q₁ s - (Real.eulerMascheroniConstant : ℂ) := by
      simpa [q₂, hq1_val, smul_eq_mul] using sub_smul_dslope q₁ 1 s
    linear_combination -h1
  have hq_exp : q s = 1 + (Real.eulerMascheroniConstant : ℂ) * (s - 1) + (s - 1) ^ 2 * q₂ s := by
    rw [hq_rel, hq1_rel]; ring
  have hrat := zetaH3RationalPart_decomp 1 a a (m := 0) (Nat.zero_le 1) s
  rw [Nat.cast_zero, sub_zero, Finset.range_zero, Finset.sum_empty, sub_zero,
    add_sub_cancel_right, realBernoulliEval_zero, Nat.factorial_zero, Nat.cast_one,
    Complex.ofReal_one, div_one, one_mul] at hrat
  rw [zetaH_def, zetaH3_eq_zetaH3With ha ha 1 (by linarith),
    zetaH3With_eq_of_re_pos 1 hs_re, hrat]
  have hsing : q s * (1 / (s - 1) ^ 2 + (tailConst a : ℂ) / (s - 1)) -
      1 / (s - 1) ^ 2 - stieltjesConst 0 a / (s - 1) = q₂ s + (tailConst a : ℂ) * q₁ s := by
    rw [tailConst_eq_stieltjesConst_sub ha]
    calc q s * (1 / (s - 1) ^ 2 + (stieltjesConst 0 a - Real.eulerMascheroniConstant) / (s - 1)) -
          1 / (s - 1) ^ 2 - stieltjesConst 0 a / (s - 1)
        = (q s - 1 - (Real.eulerMascheroniConstant : ℂ) * (s - 1)) / (s - 1) ^ 2 +
          (stieltjesConst 0 a - Real.eulerMascheroniConstant) * ((q s - 1) / (s - 1)) := by
          field_simp [hzw]; ring
      _ = q₂ s + (stieltjesConst 0 a - Real.eulerMascheroniConstant) * q₁ s := by
          rw [show q s - 1 - (Real.eulerMascheroniConstant : ℂ) * (s - 1) = (s - 1) ^ 2 * q₂ s by
              linear_combination hq_exp,
            mul_div_cancel_left₀ _ (pow_ne_zero 2 hzw),
            show q s - 1 = (s - 1) * q₁ s by linear_combination hq_rel,
            mul_div_cancel_left₀ _ hzw]
  change q s * (_ + _ + (1 / (s - 1) ^ 2 + (tailConst a : ℂ) / (s - 1) +
    zetaH3RationalReg 1 a a 0 s)) - 1 / (s - 1) ^ 2 - stieltjesConst 0 a / (s - 1) = h s
  dsimp only [h, zetaH3RegCore]; linear_combination hsing

/-- Regularity decomposition of `zetaH · a` at $s = 1$ (`C_H_Zeta.tex`, Eq. (3))
for `a > 0`. -/
theorem exists_analyticAt_zetaH_one {a : ℝ} (ha : 0 < a) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 1 ∧
      (fun s : ℂ ↦ zetaH s a - 1 / (s - 1) ^ 2 - stieltjesConst 0 a / (s - 1)) =ᶠ[𝓝[≠] (1 : ℂ)]
        h := by
  obtain ⟨h, hh_an, h_eq⟩ := zetaH_one_decomp ha
  refine ⟨h, hh_an 1 (Metric.mem_ball_self one_pos), ?_⟩
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 one_pos))
    self_mem_nhdsWithin] with s hs
  exact h_eq s hs

/-- Identification of `laurentCoeffAtOne` of `zetaH · a` with `gammaH · a`. -/
theorem laurentCoeffAtOne_zetaH {a : ℝ} (_ha : 0 < a) (m : ℕ) :
    laurentCoeffAtOne (fun s ↦ zetaH s a) 1 (stieltjesConst 0 a) m = gammaH m a :=
  (gammaH_def m a).symm

/-- Local Laurent series expansion of $\zeta_H(s, a)$ around $s = 1$
(`C_H_Zeta.tex`, Eq. (3)):
for $a > 0$ and $0 < \|s - 1\| < 1$,
$$\zeta_H(s, a) - \frac{1}{(s - 1)^2} - \frac{\gamma(0, a)}{s - 1}
  = \sum_{m=0}^\infty (-1)^m \frac{\gamma_H(m, a)}{m!} (s - 1)^m.$$ -/
theorem hasSum_zetaH_laurent_at_one {a : ℝ} (ha : 0 < a) {s : ℂ} (hs0 : 0 < ‖s - 1‖)
    (hs1 : ‖s - 1‖ < 1) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m * gammaH m a / (m.factorial : ℂ) * (s - 1) ^ m)
      (zetaH s a - 1 / (s - 1) ^ 2 - stieltjesConst 0 a / (s - 1)) := by
  obtain ⟨h, hh_an, hh_eq⟩ := zetaH_one_decomp ha
  have hs_mem : s ∈ Metric.ball (1 : ℂ) 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs1
  have hs_ne : s ≠ 1 := fun h1 ↦ by simp [h1] at hs0
  have hts := Complex.hasSum_taylorSeries_on_ball hh_an.differentiableOn hs_mem
  have hh_ev : (fun z : ℂ ↦ zetaH z a - 1 / (z - 1) ^ 2 - stieltjesConst 0 a / (z - 1)) =ᶠ[
      𝓝[≠] (1 : ℂ)] h := by
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos))
      self_mem_nhdsWithin] with z hz
    exact hh_eq z hz
  have hgammaH : ∀ m : ℕ, (-1 : ℂ) ^ m * gammaH m a = iteratedDeriv m h 1 := fun m ↦ by
    have hcoeff : gammaH m a = (-1 : ℂ) ^ m * iteratedDeriv m h 1 := by
      rw [gammaH_def,
        laurentCoeffAtOne_eq_of_analyticAt m (hh_an 1 (Metric.mem_ball_self one_pos))
        hh_ev]
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hcoeff, ← mul_assoc, hsign, one_mul]
  rw [← hh_eq s ⟨hs_mem, hs_ne⟩] at hts
  refine hts.congr_fun fun m ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, ← hgammaH m, div_eq_mul_inv]; ring

/-- Regularity decomposition of `zetaH · a` at the simple pole $s = 0$ for `a > 0`:
$\zeta_H(s, a) - \frac{1}{2s}$ agrees on `𝓝[≠] 0` with an analytic function at $0$ whose value at
$0$ is $-\frac{1}{2}\psi(a) + a - \frac{1}{2}$. -/
theorem exists_analyticAt_zetaH_zero {a : ℝ} (ha : 0 < a) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      (fun s : ℂ ↦ zetaH s a - (1 / 2 : ℂ) / s) =ᶠ[𝓝[≠] (0 : ℂ)] h ∧
      h 0 = -(1 / 2 : ℂ) * Complex.digamma (a : ℂ) + (a : ℂ) - 1 / 2 := by
  let q : ℂ → ℂ := fun s ↦ (Complex.Gamma s)⁻¹
  let q₁ : ℂ → ℂ := fun s ↦ (Complex.Gamma (s + 1))⁻¹
  let q₂ : ℂ → ℂ := dslope q₁ 0
  have hq_diff : DifferentiableOn ℂ q Set.univ :=
    Complex.differentiable_one_div_Gamma.differentiableOn
  have hq1_diff : DifferentiableOn ℂ q₁ Set.univ :=
    (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)).differentiableOn
  have hq2_diff : DifferentiableOn ℂ q₂ Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hq1_diff
  have hq1_0 : q₁ 0 = 1 := by simp [q₁]
  have hq2_0 : q₂ 0 = (Real.eulerMascheroniConstant : ℂ) := by
    have hcomp : deriv q₁ 0 = deriv q 1 := by
      have hd := (Complex.differentiable_one_div_Gamma ((0 : ℂ) + 1)).hasDerivAt.comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).add_const 1)
      convert hd.deriv using 1
      · rfl
      · simp [q]
    have hq_1 : deriv q 1 = (Real.eulerMascheroniConstant : ℂ) := by
      simpa [q, invGammaDerivAtOne_def, iteratedDeriv_one] using invGammaDerivAtOne_one
    rw [show q₂ 0 = dslope q₁ 0 0 from rfl, dslope_same, hcomp, hq_1]
  let C₁ : ℂ := (1 / 2 : ℂ) * (tailConst a : ℂ) - (1 / 2 - (a : ℂ))
  let h : ℂ → ℂ := fun s ↦ (1 / 2 : ℂ) * q₂ s + C₁ * q₁ s + q s * zetaH3RegCore 1 a a 1 s
  have hh_an : AnalyticAt ℂ h 0 := by
    have hcore := analyticAt_zetaH3RegCore (s := (0 : ℂ)) ha ha 1 1 (by simp) fun k hk heq ↦ by
      have hre : (0 : ℝ) = 1 - (k : ℝ) := by simpa using congrArg Complex.re heq
      exact hk (by exact_mod_cast (by linarith : (k : ℝ) = 1))
    exact ((analyticAt_const.mul (hq2_diff.analyticOnNhd isOpen_univ 0 (Set.mem_univ _))).add
      (analyticAt_const.mul (hq1_diff.analyticOnNhd isOpen_univ 0 (Set.mem_univ _)))).add
      ((hq_diff.analyticOnNhd isOpen_univ 0 (Set.mem_univ _)).mul hcore)
  have hev : (fun s : ℂ ↦ zetaH s a - (1 / 2 : ℂ) / s) =ᶠ[𝓝[≠] (0 : ℂ)] h := by
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ)
      (by norm_num : (0 : ℝ) < 1 / 2))) self_mem_nhdsWithin] with s ⟨hsb, hs0⟩
    have hs_ne : s ≠ 0 := hs0
    have hnorm : ‖s‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hsb
    have hs_re : -(1 : ℝ) < s.re := by
      have := (Complex.abs_re_le_norm s).trans_lt hnorm; linarith [(abs_lt.mp this).1]
    have hnot : ¬∃ m : ℕ, m < 1 ∧ s = -(m : ℂ) ∧
        realBernoulliEval (m + 1) (1 + a - a) = 0 := by
      rintro ⟨m, hm1, rfl, _⟩; exact hs_ne (by simp [show m = 0 by omega])
    have hrat := zetaH3RationalPart_decomp 1 a a (m := 1) le_rfl s
    simp only [Finset.sum_range_one, add_sub_cancel_right, realBernoulliEval_zero,
      realBernoulliEval_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
      Complex.ofReal_one, one_mul, tsub_zero, sub_self, sub_zero, mul_one] at hrat
    have hrat' : zetaH3RationalPart 1 a a s = (1 / 2 : ℂ) / s ^ 2 + C₁ / s +
        zetaH3RationalReg 1 a a 1 s := by
      rw [hrat]; dsimp only [C₁]; push_cast; ring
    have hq_eq : q s = s * q₁ s := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s
    have hq1_eq : q₁ s = 1 + s * q₂ s := by
      have h1 : s * q₂ s = q₁ s - 1 := by
        simpa [q₂, hq1_0, sub_zero, smul_eq_mul] using sub_smul_dslope q₁ 0 s
      linear_combination -h1
    rw [zetaH_def, zetaH3_eq_zetaH3With ha ha 1 (by simpa using hs_re),
      zetaH3With_eq_of_not_neg_nat hnot, hrat']
    have hsing : q s * ((1 / 2 : ℂ) / s ^ 2 + C₁ / s) - (1 / 2 : ℂ) / s =
        (1 / 2 : ℂ) * q₂ s + C₁ * q₁ s := by
      rw [hq_eq]
      calc (s * q₁ s) * ((1 / 2 : ℂ) / s ^ 2 + C₁ / s) - (1 / 2 : ℂ) / s
          = (1 / 2 : ℂ) * ((q₁ s - 1) / s) + C₁ * q₁ s := by field_simp [hs_ne]; ring
        _ = (1 / 2 : ℂ) * q₂ s + C₁ * q₁ s := by
            rw [hq1_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ hs_ne]
    change q s * (_ + _ + ((1 / 2 : ℂ) / s ^ 2 + C₁ / s + zetaH3RationalReg 1 a a 1 s)) -
      (1 / 2 : ℂ) / s = h s
    dsimp only [h, zetaH3RegCore]; linear_combination hsing
  refine ⟨h, hh_an, hev, ?_⟩
  have hq0 : q 0 = 0 := by simp [q]
  dsimp only [h, C₁]
  rw [hq0, zero_mul, add_zero, hq2_0, hq1_0, mul_one, ofReal_tailConst ha]; ring

/-- Residue of `zetaH · a` at the simple pole $s = 0$ for `a > 0`:
$\mathrm{Res}(\zeta_H(\cdot, a), s = 0) = \frac{1}{2}$. -/
theorem tendsto_zetaH_zero_residue {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℂ ↦ s * zetaH s a) (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2 : ℂ)) := by
  obtain ⟨h, hh_an, hev, _⟩ := exists_analyticAt_zetaH_zero ha
  have hlim : Tendsto (fun s : ℂ ↦ 1 / 2 + s * h s) (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2 : ℂ)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
        hh_an.continuousAt.continuousWithinAt.tendsto)
  refine hlim.congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with s hzs (hs0 : s ≠ 0)
  have hs_eq : zetaH s a = h s + (1 / 2 : ℂ) / s := by linear_combination hzs
  rw [hs_eq]; field_simp [hs0]; ring

/-- Punctured limit of $\zeta_H(s, a) - \frac{1}{2s}$ at $s = 0$ (`C_H_Zeta.tex`, Eq. (1)):
$-\frac{1}{2}\psi(a) + a - \frac{1}{2}$. -/
theorem tendsto_zetaH_sub_half_div_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℂ ↦ zetaH s a - (1 / 2 : ℂ) / s) (𝓝[≠] (0 : ℂ))
      (𝓝 (-(1 / 2 : ℂ) * Complex.digamma (a : ℂ) + (a : ℂ) - 1 / 2)) := by
  obtain ⟨h, hh_an, hev, hval⟩ := exists_analyticAt_zetaH_zero ha
  exact (hval ▸ hh_an.continuousAt.continuousWithinAt.tendsto).congr' hev.symm

/-- Residue of `zetaH · a` at $s = 1 - 2j$ ($j \ge 1$, `C_H_Zeta.tex` L1738–1740):
$$\mathrm{Res}(\zeta_H(\cdot, a), s = 1 - 2j) = \zeta(1 - 2j).$$ -/
theorem tendsto_zetaH_residue_one_sub_two_mul {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun s : ℂ ↦ (s - (1 - 2 * (j : ℂ))) * zetaH s a) (𝓝[≠] (1 - 2 * (j : ℂ)))
      (𝓝 (riemannZeta (1 - 2 * (j : ℂ)))) := by
  let s₀ : ℂ := 1 - 2 * (j : ℂ)
  let M : ℕ := 2 * j
  have hs₀_neg : s₀ = -((2 * j - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; dsimp [s₀]; ring
  let q : ℂ → ℂ := fun s ↦ (Complex.Gamma s)⁻¹
  have hslope : Tendsto (fun s : ℂ ↦ q s / (s - s₀)) (𝓝[≠] s₀)
      (𝓝 ((-1 : ℂ) ^ (2 * j - 1) * ((2 * j - 1).factorial : ℂ))) := by
    simpa [q, ← hs₀_neg] using tendsto_inv_Gamma_div_sub_neg_nat (2 * j - 1)
  have hB2j : (realBernoulliEval (2 * j) 1 : ℂ) = ((bernoulli (2 * j) : ℚ) : ℂ) := by
    rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, realBernoulliEval_ratCast,
      Polynomial.bernoulli_eval_one, bernoulli_eq_bernoulli'_of_ne_one (by omega)]
    rfl
  have hres_val : ((realBernoulliEval (2 * j) 1 : ℂ) / ((2 * j).factorial : ℂ)) *
        ((-1 : ℂ) ^ (2 * j - 1) * ((2 * j - 1).factorial : ℂ)) = riemannZeta s₀ := by
    have hneg := riemannZeta_neg_nat_eq_bernoulli (2 * j - 1)
    rw [← hs₀_neg, Nat.sub_add_cancel (by omega : 1 ≤ 2 * j)] at hneg
    have hfact : ((2 * j).factorial : ℂ) = (2 * (j : ℂ)) * ((2 * j - 1).factorial : ℂ) := by
      have h1 : 2 * j = (2 * j - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ]
      push_cast; rw [show ((2 * j - 1 : ℕ) : ℂ) + 1 = 2 * (j : ℂ) by exact_mod_cast h1.symm]
    have hfact_ne : ((2 * j - 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj_ne : (2 * (j : ℂ)) ≠ 0 := by exact_mod_cast (by omega : 2 * j ≠ 0)
    rw [hB2j, hneg, hfact, show ((2 * j - 1 : ℕ) : ℂ) + 1 = 2 * (j : ℂ) by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ 2 * j)]
    field_simp [hfact_ne, hj_ne]
  let C : ℂ := ((realBernoulliEval (2 * j) 1 : ℂ) / ((2 * j).factorial : ℂ)) * (tailConst a : ℂ) -
    ∑ k ∈ Finset.range (2 * j), ((realBernoulliEval k 1 : ℂ) / (k.factorial : ℂ)) *
      ((realBernoulliEval (2 * j - k) (1 - a) : ℂ) /
        (((2 * j - k).factorial : ℂ) * ((2 * j - k : ℕ) : ℂ)))
  have hq0_lim : Tendsto q (𝓝[≠] s₀) (𝓝 0) := by
    have hc : ContinuousAt q s₀ := (Complex.differentiable_one_div_Gamma s₀).continuousAt
    have hq0 : q s₀ = 0 := by simp [q, hs₀_neg, Complex.Gamma_neg_nat_eq_zero]
    exact hq0 ▸ hc.continuousWithinAt.tendsto
  have hreg_lim : Tendsto (fun s : ℂ ↦ (s - s₀) * q s * zetaH3RegCore M a a (2 * j) s)
      (𝓝[≠] s₀) (𝓝 0) := by
    have hsub0 : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[≠] s₀) (𝓝 0) :=
      (sub_self s₀) ▸ (continuousAt_id.sub continuousAt_const).continuousWithinAt.tendsto
    have hcore : ContinuousAt (zetaH3RegCore M a a (2 * j)) s₀ :=
      (analyticAt_zetaH3RegCore ha ha M (2 * j) (by simp [s₀, M]) fun k hk heq ↦ by
        have hre : s₀.re = 1 - (k : ℝ) := by simpa using congrArg Complex.re heq
        simp only [s₀, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hre
        exact hk (by exact_mod_cast (by linarith : (k : ℝ) = 2 * j))).continuousAt
    simpa using (hsub0.mul hq0_lim).mul hcore.continuousWithinAt.tendsto
  have hcomb := (((hslope.const_mul
      ((realBernoulliEval (2 * j) 1 : ℂ) / ((2 * j).factorial : ℂ))).add
    (hq0_lim.const_mul C)).add hreg_lim)
  rw [mul_zero, add_zero, add_zero, hres_val] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀
    (by norm_num : (0 : ℝ) < 1 / 2))) self_mem_nhdsWithin] with s ⟨hsb, hss₀⟩
  have hnorm : ‖s - s₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hsb
  have hs_re : -(M : ℝ) < s.re := by
    have hre := (Complex.abs_re_le_norm (s - s₀)).trans_lt hnorm
    rw [Complex.sub_re, show s₀.re = 1 - 2 * (j : ℝ) by simp [s₀]] at hre
    dsimp [M]; push_cast; linarith [(abs_lt.mp hre).1]
  have hnot : ¬∃ m : ℕ, m < M ∧ s = -(m : ℂ) ∧
      realBernoulliEval (m + 1) (1 + a - a) = 0 := by
    rintro ⟨m, _, rfl, _⟩
    have hne : m ≠ 2 * j - 1 := fun heq ↦ hss₀ (show -(m : ℂ) = s₀ by rw [hs₀_neg, heq])
    have hdist : ‖-(m : ℂ) - s₀‖ = |(2 * j - 1 : ℝ) - m| := by
      rw [hs₀_neg, show -(m : ℂ) - -((2 * j - 1 : ℕ) : ℂ) =
          ((((2 * j - 1 : ℕ) : ℝ) - (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, Nat.cast_sub (by omega : 1 ≤ 2 * j)]; push_cast; rfl
    have hge1 : (1 : ℝ) ≤ |(2 * j - 1 : ℝ) - m| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (m : ℝ) + 1 ≤ ((2 * j - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)] at hle; push_cast at hle
        linarith [le_abs_self ((2 * j - 1 : ℝ) - m)]
      · have hle : ((2 * j - 1 : ℕ) : ℝ) + 1 ≤ m := by
          exact_mod_cast (by omega : 2 * j - 1 + 1 ≤ m)
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)] at hle; push_cast at hle
        linarith [neg_le_abs ((2 * j - 1 : ℝ) - m)]
    linarith
  have hrat := zetaH3RationalPart_decomp M a a (m := 2 * j) (by dsimp [M]; omega) s
  rw [add_sub_cancel_right] at hrat
  rw [zetaH_def, zetaH3_eq_zetaH3With ha ha M hs_re, zetaH3With_eq_of_not_neg_nat hnot, hrat]
  have hs0_cast : (1 - ((2 * j : ℕ) : ℂ)) = s₀ := by dsimp [s₀]; push_cast; ring
  have hzw : s - s₀ ≠ 0 := sub_ne_zero.mpr hss₀
  change ((realBernoulliEval (2 * j) 1 : ℂ) / ((2 * j).factorial : ℂ)) * (q s / (s - s₀)) +
      C * q s + (s - s₀) * q s * zetaH3RegCore M a a (2 * j) s =
    (s - s₀) * (q s * (_ + _ + (_ / (s - (1 - ((2 * j : ℕ) : ℂ))) ^ 2 +
      C / (s - (1 - ((2 * j : ℕ) : ℂ))) + zetaH3RationalReg M a a (2 * j) s)))
  dsimp only [zetaH3RegCore]; rw [hs0_cast]; field_simp [hzw]; ring

private lemma sum_range_two_mul_add_one_even {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), (if Even k then f k else 0) =
      ∑ r ∈ Finset.range (m + 1), f (2 * r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ (fun r ↦ f (2 * r)) (m + 1),
      show 2 * (m + 1) = 2 * m + 2 by omega]
    have hev : Even (2 * m + 2) := ⟨m + 1, by ring⟩
    have hodd : ¬ Even (2 * m + 1) := fun ⟨k, hk⟩ ↦ by omega
    simp only [hev, ↓reduceIte, hodd, add_zero]

/-- Special value of `zetaH s a` at negative even integers $-2m$ ($m \ge 1$) for $a > 0$:
$$\zeta_H(-2m, a) = -\frac{B_{2m}(1 - a)}{4m}
  - \sum_{r=0}^m \binom{2m}{2r}\frac{B_{2r} B_{2m+1-2r}(1 - a)}{(2m + 1 - 2r)^2}.$$ -/
theorem zetaH_neg_two_mul {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 1 ≤ m) :
    zetaH (-2 * (m : ℂ)) a =
      -(realBernoulliEval (2 * m) (1 - a) : ℂ) / (4 * (m : ℂ)) -
        ∑ r ∈ Finset.range (m + 1),
          ((2 * m).choose (2 * r) : ℂ) * ((bernoulli (2 * r) : ℚ) : ℂ) *
            (realBernoulliEval (2 * m + 1 - 2 * r) (1 - a) : ℂ) /
            ((2 * (m : ℂ) + 1 - 2 * (r : ℂ)) ^ 2) := by
  have hs_eq : -2 * (m : ℂ) = -((2 * m : ℕ) : ℂ) := by push_cast; ring
  have hB : realBernoulliEval (2 * m + 1) (1 + a - a) = 0 := by
    rw [add_sub_cancel_right]; exact realBernoulliEval_two_mul_add_one_one hm
  rw [zetaH_def, hs_eq, zetaH3_eq_zetaH3With ha ha (2 * m + 1) (by simp),
    zetaH3With_neg_nat (by omega) hB, add_sub_cancel_right]
  have hpow : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  let f : ℕ → ℂ := fun k ↦
    ((realBernoulliEval k 1 : ℂ) / (k.factorial : ℂ)) *
      ((realBernoulliEval (2 * m + 1 - k) (1 - a) : ℂ) /
        (((2 * m + 1 - k).factorial : ℂ) * ((2 * m + 1 - k : ℕ) : ℂ)))
  have h1_mem : 1 ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
  have hsplit : ∑ k ∈ Finset.range (2 * m + 1), f k =
      f 1 + ∑ k ∈ (Finset.range (2 * m + 1)).erase 1, f k :=
    (Finset.add_sum_erase _ f h1_mem).symm
  have herase : ∑ k ∈ (Finset.range (2 * m + 1)).erase 1, f k =
      ∑ k ∈ Finset.range (2 * m + 1), (if Even k then f k else 0) := by
    rw [← Finset.sum_erase_add _ (fun k ↦ if Even k then f k else 0) h1_mem,
      ite_eq_right (by decide : ¬ Even 1), add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : k ≠ 1 := (Finset.mem_erase.mp hk).1
    by_cases hev : Even k
    · simp [hev]
    · obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hev
      have hj1 : 1 ≤ j := by omega
      simp [f, realBernoulliEval_two_mul_add_one_one hj1, hev]
  have hf1 : -((2 * m).factorial : ℂ) * f 1 =
      -(realBernoulliEval (2 * m) (1 - a) : ℂ) / (4 * (m : ℂ)) := by
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [f]; simp only [Nat.add_sub_cancel, realBernoulliEval_one, Nat.factorial_one,
      Nat.cast_one, div_one]; push_cast; field_simp [hm_ne, hfac_ne]; ring
  have hterm : ∀ r ∈ Finset.range (m + 1), -((2 * m).factorial : ℂ) * f (2 * r) =
      -(((2 * m).choose (2 * r) : ℂ) * ((bernoulli (2 * r) : ℚ) : ℂ) *
        (realBernoulliEval (2 * m + 1 - 2 * r) (1 - a) : ℂ) /
        ((2 * (m : ℂ) + 1 - 2 * (r : ℂ)) ^ 2)) := fun r hr ↦ by
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h2r_le : 2 * r ≤ 2 * m := by omega
    have hB2r : (realBernoulliEval (2 * r) 1 : ℂ) = ((bernoulli (2 * r) : ℚ) : ℂ) := by
      rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num, realBernoulliEval_ratCast,
        Polynomial.bernoulli_eval_one, bernoulli_eq_bernoulli'_of_ne_one (by omega)]; rfl
    have hfac_sub : (2 * m + 1 - 2 * r).factorial =
        (2 * m + 1 - 2 * r) * (2 * m - 2 * r).factorial := by
      have h1 : 2 * m + 1 - 2 * r = (2 * m - 2 * r) + 1 := by omega
      conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
    have hchoose := Nat.choose_mul_factorial_mul_factorial h2r_le
    have hcast_sub : ((2 * m + 1 - 2 * r : ℕ) : ℂ) = 2 * (m : ℂ) + 1 - 2 * (r : ℂ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hfac1 : ((2 * r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((2 * m - 2 * r).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden : ((2 * m + 1 - 2 * r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [f]; rw [hB2r, hfac_sub, ← hchoose]
    push_cast; rw [← hcast_sub]; field_simp [hfac1, hfac2, hden]
  change -((-1 : ℂ) ^ (2 * m) * ((2 * m).factorial : ℂ)) * ∑ k ∈ Finset.range (2 * m + 1), f k = _
  rw [hpow, one_mul, hsplit, herase, sum_range_two_mul_add_one_even, mul_add, hf1, Finset.mul_sum,
    Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]; ring

/-- Value of `zetaH s 1` at negative even integers $-2m$ ($m \ge 1$):
$$\zeta_H(-2m, 1) = \frac{2m - 1}{4m} B_{2m}.$$ -/
theorem zetaH_neg_two_mul_one {m : ℕ} (hm : 1 ≤ m) :
    zetaH (-2 * (m : ℂ)) 1 =
      (2 * (m : ℂ) - 1) / (4 * (m : ℂ)) * ((bernoulli (2 * m) : ℚ) : ℂ) := by
  rw [zetaH_neg_two_mul zero_lt_one hm, sub_self]
  have hB0 : ∀ n : ℕ, (realBernoulliEval n 0 : ℂ) = ((bernoulli n : ℚ) : ℂ) := fun n ↦ by
    rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num, realBernoulliEval_ratCast,
      Polynomial.bernoulli_eval_zero]; rfl
  have hsum : ∑ r ∈ Finset.range (m + 1),
      ((2 * m).choose (2 * r) : ℂ) * ((bernoulli (2 * r) : ℚ) : ℂ) *
        (realBernoulliEval (2 * m + 1 - 2 * r) 0 : ℂ) /
        ((2 * (m : ℂ) + 1 - 2 * (r : ℂ)) ^ 2) = -((bernoulli (2 * m) : ℚ) : ℂ) / 2 := by
    rw [Finset.sum_eq_single m]
    · rw [Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, one_mul, hB0 1, bernoulli_one]
      have hcast : 2 * (m : ℂ) + 1 - 2 * (m : ℂ) = 1 := by ring
      rw [hcast]; push_cast; ring
    · intro r hr hrm
      have hr_lt : r < m := by have := Finset.mem_range.mp hr; omega
      have hodd : Odd (2 * m + 1 - 2 * r) := ⟨m - r, by omega⟩
      rw [hB0, bernoulli_eq_zero_of_odd hodd (by omega)]; simp
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hB0 (2 * m), hsum]; field_simp [hm_ne]; ring

private lemma realBernoulliEval_two_mul_half (m : ℕ) :
    (realBernoulliEval (2 * m) (1 / 2) : ℂ) =
      (2 / (2 : ℂ) ^ (2 * m) - 1) * ((bernoulli (2 * m) : ℚ) : ℂ) := by
  have hdup := bernoulliFun_duplication (2 * m) 0
  rw [zero_div, zero_add, bernoulliFun_eval_zero, bernoulliFun_eq_aeval,
    ← Polynomial.eval_map_algebraMap, ← realBernoulliEval_def] at hdup
  have heq : (2 : ℝ) ^ (2 * m) * realBernoulliEval (2 * m) (1 / 2) =
      (2 - (2 : ℝ) ^ (2 * m)) * ((bernoulli (2 * m) : ℚ) : ℝ) := by linarith
  have h2pow : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have heqC := congrArg (algebraMap ℝ ℂ) heq
  push_cast at heqC
  field_simp [h2pow]; linear_combination heqC

/-- Value of `zetaH s (1 / 2)` at negative even integers $-2m$ ($m \ge 1$):
$$\zeta_H(-2m, 1 / 2) = \frac{1 - 2 / 2^{2m}}{4m} B_{2m}.$$ -/
theorem zetaH_neg_two_mul_half {m : ℕ} (hm : 1 ≤ m) :
    zetaH (-2 * (m : ℂ)) (1 / 2) =
      (1 - 2 / (2 : ℂ) ^ (2 * m)) / (4 * (m : ℂ)) * ((bernoulli (2 * m) : ℚ) : ℂ) := by
  rw [zetaH_neg_two_mul (by norm_num) hm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hsum : ∑ r ∈ Finset.range (m + 1),
      ((2 * m).choose (2 * r) : ℂ) * ((bernoulli (2 * r) : ℚ) : ℂ) *
        (realBernoulliEval (2 * m + 1 - 2 * r) (1 / 2) : ℂ) /
        ((2 * (m : ℂ) + 1 - 2 * (r : ℂ)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show 2 * m + 1 - 2 * r = 2 * (m - r) + 1 by omega,
      realBernoulliEval_two_mul_add_one_half (m - r)]
    simp
  rw [hsum, sub_zero, realBernoulliEval_two_mul_half m]; ring

/-- Value $S_{1,0}^{++}(0, 1/2) = \frac{1}{2}$ (correcting printed Corollary 5.3 in
`C_H_Zeta.tex`). -/
theorem paramEulerSumPP_zero_zero_half : paramEulerSumPP 0 0 (1 / 2) = 1 / 2 := by
  rw [paramEulerSumPP_def, zetaH3_eq_zetaH3With (by norm_num) (by norm_num) 1 (by simp)]
  have hB : realBernoulliEval (0 + 1) (1 + (0 + 1) - (1 / 2 + 1)) = 0 := by
    rw [show 1 + (0 + 1) - (1 / 2 + 1) = (1 / 2 : ℝ) by norm_num]
    exact realBernoulliEval_two_mul_add_one_half 0
  rw [← neg_zero, ← Nat.cast_zero, zetaH3With_neg_nat (M := 1) (n := 0) zero_lt_one hB,
    show 1 + (0 + 1) - (1 / 2 + 1) = (1 / 2 : ℝ) by norm_num,
    show (1 - (0 + 1) : ℝ) = 0 by norm_num]
  simp [realBernoulliEval_zero, realBernoulliEval_one]

/-- Value of `paramEulerSumPP s 0 (1 / 2)` at negative even integers $-2m$ ($m \ge 1$):
$$S_{1,-2m}^{++}(0, 1/2) = \frac{(1 - 2^{2m-1}) B_{2m}}{2^{2m}}.$$ -/
theorem paramEulerSumPP_neg_two_mul_zero_half {m : ℕ} (hm : 1 ≤ m) :
    paramEulerSumPP (-2 * (m : ℂ)) 0 (1 / 2) =
      (1 - (2 : ℂ) ^ (2 * m - 1)) * ((bernoulli (2 * m) : ℚ) : ℂ) / (2 : ℂ) ^ (2 * m) := by
  have hs_eq : -2 * (m : ℂ) = -((2 * m : ℕ) : ℂ) := by push_cast; ring
  have hB : realBernoulliEval (2 * m + 1) (1 + (0 + 1) - (1 / 2 + 1)) = 0 := by
    rw [show 1 + (0 + 1) - (1 / 2 + 1) = (1 / 2 : ℝ) by norm_num]
    exact realBernoulliEval_two_mul_add_one_half m
  rw [paramEulerSumPP_def, hs_eq, zetaH3_eq_zetaH3With (by norm_num) (by norm_num) (2 * m + 1)
    (by simp), zetaH3With_neg_nat (by omega) hB,
    show 1 + (0 + 1) - (1 / 2 + 1) = (1 / 2 : ℝ) by norm_num,
    show (1 - (0 + 1) : ℝ) = 0 by norm_num]
  have hpow : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have hsum : ∑ k ∈ Finset.range (2 * m + 1),
      ((realBernoulliEval k (1 / 2) : ℂ) / (k.factorial : ℂ)) *
        ((realBernoulliEval (2 * m + 1 - k) 0 : ℂ) /
          (((2 * m + 1 - k).factorial : ℂ) * ((2 * m + 1 - k : ℕ) : ℂ))) =
      ((realBernoulliEval (2 * m) (1 / 2) : ℂ) / ((2 * m).factorial : ℂ)) * (-1 / 2 : ℂ) := by
    rw [Finset.sum_eq_single (2 * m)]
    · rw [Nat.add_sub_cancel_left, realBernoulliEval_one, Nat.factorial_one, Nat.cast_one]
      norm_num
    · intro k hk hne
      have hk_lt : k < 2 * m := by have := Finset.mem_range.mp hk; omega
      rcases Nat.even_or_odd k with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · have hodd : Odd (2 * m + 1 - (s + s)) := ⟨m - s, by omega⟩
        have hB0 : realBernoulliEval (2 * m + 1 - (s + s)) 0 = 0 := by
          rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num, realBernoulliEval_ratCast,
            Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd hodd (by omega),
            Rat.cast_zero]
        rw [hB0]; simp
      · rw [realBernoulliEval_two_mul_add_one_half s]; simp
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hfac_ne : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2pow_split : (2 : ℂ) ^ (2 * m) = 2 * (2 : ℂ) ^ (2 * m - 1) := by
    have h1 : 2 * m = (2 * m - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ']
  rw [hpow, one_mul, hsum, realBernoulliEval_two_mul_half m, h2pow_split]
  have h2pow_ne : (2 : ℂ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [hfac_ne, h2pow_ne]

end Papers.arxiv_2403_07123
