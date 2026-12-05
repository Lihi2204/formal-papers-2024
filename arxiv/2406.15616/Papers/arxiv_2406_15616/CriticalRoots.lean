module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "An Optimal Selection
   Problem Associated with the Poisson Process", arXiv:2406.15616,
   https://arxiv.org/abs/2406.15616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15616.PoissonPrior
public import Papers.arxiv_2406_15616.Inhomogeneous

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotonicity of Critical Roots and Optimal Myopic Stopping

This module formalizes Theorem 5 (`\label{main.Poi}`, `\eqref{zabczyk.inequality}`,
`CZ_20240918v1.tex` lines 312–325) and the Karamata–Stirling inhomogeneous threshold corollary from
Section 5 (lines 340–353) of Zakaria Derbazi, *An Optimal Selection Problem Associated with the
Poisson Process* (`arXiv:2406.15616v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_15616.kummerLogDerivRatio_succ_lt`,
  `Papers.arxiv_2406_15616.kummerCriticalRoot_lt_succ`,
  `Papers.arxiv_2406_15616.kummerCriticalRoot_strictMono`:
  strict index monotonicity `\gamma_1 < \gamma_2 < \cdots` of the critical roots.
* `Papers.arxiv_2406_15616.antitone_myopicCutoff_poissonPrior_karamataStirling`,
  `Papers.arxiv_2406_15616.isClosedStoppingSet_poissonPrior_karamataStirling`,
  `Papers.arxiv_2406_15616.poissonPrior_optimal_stopping_iff`:
  Theorem 5, establishing antitonicity of the cutoffs `a_k`, closure of
  the myopic stopping set, and optimality of stopping at `(t, k)^\circ` iff
  `(1 - t) \lambda \le \gamma_k`.
* `Papers.arxiv_2406_15616.inhomogeneous_karamataStirling_optimal_stopping_iff`:
  Theorem 6 (`\eqref{zabczyk.inequality2}`), inhomogeneous Poisson threshold equivalence
  `\Lambda(1) - \Lambda(t) \le \gamma_k`.

## Source correspondence

* `CZ_20240918v1.tex` (`arXiv:2406.15616v1`, lines 312–353):
  - Theorem 5 (`\label{main.Poi}`, `\eqref{zabczyk.inequality}`): `kummerLogDerivRatio_succ_lt`,
    `kummerCriticalRoot_lt_succ`, `kummerCriticalRoot_strictMono`,
    `antitone_myopicCutoff_poissonPrior_karamataStirling`,
    `isClosedStoppingSet_poissonPrior_karamataStirling`, `poissonPrior_optimal_stopping_iff`.
  - Theorem 6 (`\eqref{zabczyk.inequality2}`):
    `inhomogeneous_karamataStirling_optimal_stopping_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_15616

open Filter Finset Polynomial Set
open scoped Nat Topology

/-! ### Theorem 5 and Theorem 6 (Inhomogeneous Corollary) -/

private theorem pochhammer_ratio_log_convex_step {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (j : ℕ) :
    let c : ℕ → ℝ := fun m ↦
      (ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval (a + theta)
    c (j + 1) ^ 2 < c j * c (j + 2) := by
  intro c
  have hc : 0 < a + theta := by linarith
  have hcj_pos : 0 < c j :=
    div_pos (ascPochhammer_pos j a ha) (ascPochhammer_pos j (a + theta) hc)
  have h1 : c (j + 1) = c j * ((a + j) / (a + theta + j)) := by
    dsimp [c]
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hpc_ne : (ascPochhammer ℝ j).eval (a + theta) ≠ 0 :=
      (ascPochhammer_pos j (a + theta) hc).ne'
    have hden_ne : a + theta + (j : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    field_simp [hpc_ne, hden_ne]
  have h2 : c (j + 2) = c (j + 1) * ((a + (j + 1 : ℕ)) / (a + theta + (j + 1 : ℕ))) := by
    have hnum : (ascPochhammer ℝ (j + 2)).eval a =
        (ascPochhammer ℝ (j + 1)).eval a * (a + ((j + 1 : ℕ) : ℝ)) := by
      simpa [Nat.add_assoc] using ascPochhammer_succ_eval (j + 1) a
    have hden : (ascPochhammer ℝ (j + 2)).eval (a + theta) =
        (ascPochhammer ℝ (j + 1)).eval (a + theta) * (a + theta + ((j + 1 : ℕ) : ℝ)) := by
      simpa [Nat.add_assoc] using ascPochhammer_succ_eval (j + 1) (a + theta)
    dsimp [c]
    rw [hnum, hden]
    have hpc_ne : (ascPochhammer ℝ (j + 1)).eval (a + theta) ≠ 0 :=
      (ascPochhammer_pos (j + 1) (a + theta) hc).ne'
    have hden_ne : a + theta + ((j + 1 : ℕ) : ℝ) ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) (j + 1)]
    field_simp [hpc_ne, hden_ne]
  have hcj1_pos : 0 < c (j + 1) :=
    div_pos (ascPochhammer_pos (j + 1) a ha) (ascPochhammer_pos (j + 1) (a + theta) hc)
  have hd1 : 0 < a + theta + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hd2 : 0 < a + theta + ((j + 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)]
  have hratio_lt :
      (a + (j : ℝ)) / (a + theta + (j : ℝ)) <
        (a + ((j + 1 : ℕ) : ℝ)) / (a + theta + ((j + 1 : ℕ) : ℝ)) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    push_cast
    nlinarith
  have hrhs :
      c j * (c j * ((a + (j : ℝ)) / (a + theta + (j : ℝ))) *
        ((a + ((j + 1 : ℕ) : ℝ)) / (a + theta + ((j + 1 : ℕ) : ℝ)))) =
      (c j * c j) *
        (((a + (j : ℝ)) / (a + theta + (j : ℝ))) *
          ((a + ((j + 1 : ℕ) : ℝ)) / (a + theta + ((j + 1 : ℕ) : ℝ)))) := by ring
  have hlhs :
      (c j * ((a + (j : ℝ)) / (a + theta + (j : ℝ)))) ^ 2 =
      (c j * c j) *
        (((a + (j : ℝ)) / (a + theta + (j : ℝ))) *
          ((a + (j : ℝ)) / (a + theta + (j : ℝ)))) := by ring
  rw [h2, h1, hrhs, hlhs]
  have hnonneg : 0 ≤ (a + (j : ℝ)) / (a + theta + (j : ℝ)) := div_nonneg (by positivity) hd1.le
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · exfalso
    have : 0 < (a + (j : ℝ)) / (a + theta + (j : ℝ)) := div_pos (by positivity) hd1
    linarith
  · exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hratio_lt hpos) (mul_pos hcj_pos hcj_pos)

private theorem pochhammer_ratio_log_convex {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    {n m : ℕ} (hnm : n < m) :
    let c : ℕ → ℝ := fun r ↦
      (ascPochhammer ℝ r).eval a / (ascPochhammer ℝ r).eval (a + theta)
    c (n + 1) * c m < c n * c (m + 1) := by
  intro c
  have hc : 0 < a + theta := by linarith
  have hc_pos : ∀ r : ℕ, 0 < c r := fun r ↦
    div_pos (ascPochhammer_pos r a ha) (ascPochhammer_pos r (a + theta) hc)
  induction m, hnm using Nat.le_induction with
  | base =>
    have hstep := pochhammer_ratio_log_convex_step ha htheta n
    dsimp only at hstep
    simpa [sq, Nat.add_assoc] using hstep
  | succ m _ ih =>
    have hstep := pochhammer_ratio_log_convex_step ha htheta m
    dsimp only at hstep
    have h1 : c (n + 1) * c m < c n * c (m + 1) := ih
    have h2 : c (m + 1) * c (m + 1) < c m * c (m + 2) := by simpa [sq] using hstep
    have hprod : (c (n + 1) * c m) * (c (m + 1) * c (m + 1)) <
        (c n * c (m + 1)) * (c m * c (m + 2)) :=
      mul_lt_mul'' h1 h2 (mul_pos (hc_pos _) (hc_pos _)).le (mul_pos (hc_pos _) (hc_pos _)).le
    have hcancel : 0 < c m * c (m + 1) := mul_pos (hc_pos m) (hc_pos (m + 1))
    have hrearr1 : (c (n + 1) * c m) * (c (m + 1) * c (m + 1)) =
        (c m * c (m + 1)) * (c (n + 1) * c (m + 1)) := by ring
    have hrearr2 : (c n * c (m + 1)) * (c m * c (m + 2)) =
        (c m * c (m + 1)) * (c n * c (m + 2)) := by ring
    rw [hrearr1, hrearr2] at hprod
    exact lt_of_mul_lt_mul_left hprod hcancel.le

private theorem pochhammer_ratio_shift {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta) (j : ℕ) :
    (ascPochhammer ℝ j).eval (a + 1) / (ascPochhammer ℝ j).eval (a + 1 + theta) =
      ((a + theta) / a) *
        ((ascPochhammer ℝ (j + 1)).eval a / (ascPochhammer ℝ (j + 1)).eval (a + theta)) := by
  have hc : 0 < a + theta := by linarith
  have h1 : (ascPochhammer ℝ (j + 1)).eval a = a * (ascPochhammer ℝ j).eval (a + 1) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
  have h2 : (ascPochhammer ℝ (j + 1)).eval (a + theta) =
      (a + theta) * (ascPochhammer ℝ j).eval (a + theta + 1) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
  rw [h1, h2, show a + 1 + theta = a + theta + 1 by ring]
  have hden_ne : (ascPochhammer ℝ j).eval (a + theta + 1) ≠ 0 :=
    (ascPochhammer_pos j (a + theta + 1) (by linarith)).ne'
  field_simp [ha.ne', hc.ne', hden_ne]

private theorem kummerM_succ_div_monotoneOn {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta) :
    MonotoneOn
      (fun x : ℝ ↦ Real.kummerM (a + 1) (a + 1 + theta) x / Real.kummerM a (a + theta) x)
      (Set.Ici (0 : ℝ)) := by
  intro t ht s hs hts
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact le_rfl
  have ht0 : 0 ≤ t := ht
  have hs0 : 0 ≤ s := hs
  have hc : 0 < a + theta := by linarith
  have hc1 : 0 < a + 1 + theta := by linarith
  have hMt : 0 < Real.kummerM a (a + theta) t := Real.kummerM_pos_of_nonneg ha.le hc ht0
  have hMs : 0 < Real.kummerM a (a + theta) s := Real.kummerM_pos_of_nonneg ha.le hc hs0
  rw [div_le_div_iff₀ hMt hMs]
  let c : ℕ → ℝ := fun r ↦
    (ascPochhammer ℝ r).eval a / (ascPochhammer ℝ r).eval (a + theta)
  have hc_pos : ∀ r : ℕ, 0 < c r := fun r ↦
    div_pos (ascPochhammer_pos r a ha) (ascPochhammer_pos r (a + theta) hc)
  let p : ℕ → ℝ := fun n ↦ (c n / (n ! : ℝ)) * s ^ n
  let q : ℕ → ℝ := fun n ↦ (c n / (n ! : ℝ)) * t ^ n
  let H : ℕ → ℝ := fun n ↦ c (n + 1) / c n
  have hp_sum : Summable p := by
    have hs' := Real.hasSum_kummerM_of_pos a hc s
    refine hs'.summable.congr fun n ↦ ?_; dsimp [p, c]; ring
  have hq_sum : Summable q := by
    have ht' := Real.hasSum_kummerM_of_pos a hc t
    refine ht'.summable.congr fun n ↦ ?_; dsimp [q, c]; ring
  have hpH_sum : Summable (fun n ↦ p n * H n) := by
    have hs' := (Real.hasSum_kummerM_of_pos (a + 1) hc1 s).summable.mul_left (a / (a + theta))
    refine hs'.congr fun n ↦ ?_
    dsimp [p, H, c]
    have hpa : (ascPochhammer ℝ n).eval a ≠ 0 := (ascPochhammer_pos n a ha).ne'
    have hpc : (ascPochhammer ℝ n).eval (a + theta) ≠ 0 :=
      (ascPochhammer_pos n (a + theta) hc).ne'
    rw [div_mul_eq_div_div, pochhammer_ratio_shift ha htheta n]
    field_simp [ha.ne', hc.ne', hpa, hpc]
  have hqH_sum : Summable (fun n ↦ q n * H n) := by
    have ht' := (Real.hasSum_kummerM_of_pos (a + 1) hc1 t).summable.mul_left (a / (a + theta))
    refine ht'.congr fun n ↦ ?_
    dsimp [q, H, c]
    have hpa : (ascPochhammer ℝ n).eval a ≠ 0 := (ascPochhammer_pos n a ha).ne'
    have hpc : (ascPochhammer ℝ n).eval (a + theta) ≠ 0 :=
      (ascPochhammer_pos n (a + theta) hc).ne'
    rw [div_mul_eq_div_div, pochhammer_ratio_shift ha htheta n]
    field_simp [ha.ne', hc.ne', hpa, hpc]
  let S : ℕ → ℝ := fun N ↦
    (∑ n ∈ Finset.range N, p n * H n) * (∑ m ∈ Finset.range N, q m) -
      (∑ n ∈ Finset.range N, p n) * (∑ m ∈ Finset.range N, q m * H m)
  have hS_lim : Tendsto S atTop (𝓝 ((∑' n, p n * H n) * (∑' m, q m) -
      (∑' n, p n) * (∑' m, q m * H m))) :=
    (hpH_sum.hasSum.tendsto_sum_nat.mul hq_sum.hasSum.tendsto_sum_nat).sub
      (hp_sum.hasSum.tendsto_sum_nat.mul hqH_sum.hasSum.tendsto_sum_nat)
  have hS_nn : ∀ N : ℕ, 0 ≤ S N := by
    intro N
    dsimp [S]
    rw [Real.sum_mul_sub_sum_mul_eq_sum_range_lt]
    refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m hm ↦ ?_
    have hmn : m < n := Finset.mem_range.mp hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
    have hpow : s ^ (m + d) * t ^ m - s ^ m * t ^ (m + d) =
        (t * s) ^ m * (s ^ d - t ^ d) := by
      rw [pow_add, pow_add, mul_pow]; ring
    have hnum : 0 ≤ p (m + d) * q m - p m * q (m + d) := by
      have heq : p (m + d) * q m - p m * q (m + d) =
          (c (m + d) * c m / (((m + d)! : ℝ) * (m ! : ℝ))) *
            ((t * s) ^ m * (s ^ d - t ^ d)) := by
        dsimp [p, q]; rw [← hpow]; ring
      rw [heq]
      refine mul_nonneg (div_nonneg (mul_pos (hc_pos _) (hc_pos _)).le (by positivity))
        (mul_nonneg (by positivity) ?_)
      exact sub_nonneg.mpr (pow_le_pow_left₀ ht0 hlt.le d)
    have hcross := pochhammer_ratio_log_convex ha htheta hmn
    dsimp only at hcross
    have hH_nn : 0 ≤ H (m + d) - H m := by
      dsimp [H]
      rw [div_sub_div _ _ (hc_pos (m + d)).ne' (hc_pos m).ne']
      refine div_nonneg ?_ (mul_pos (hc_pos (m + d)) (hc_pos m)).le
      linarith
    exact mul_nonneg hnum hH_nn
  have hlim_nn : 0 ≤ (∑' n, p n * H n) * (∑' m, q m) - (∑' n, p n) * (∑' m, q m * H m) :=
    ge_of_tendsto hS_lim (Eventually.of_forall hS_nn)
  have hMs_eq : Real.kummerM a (a + theta) s = ∑' m, p m := by
    rw [Real.kummerM_eq_tsum_of_pos a hc s]
    refine tsum_congr fun m ↦ ?_; dsimp [p, c]; ring
  have hMt_eq : Real.kummerM a (a + theta) t = ∑' m, q m := by
    rw [Real.kummerM_eq_tsum_of_pos a hc t]
    refine tsum_congr fun m ↦ ?_; dsimp [q, c]; ring
  have hMs1_eq : Real.kummerM (a + 1) (a + 1 + theta) s = ((a + theta) / a) * ∑' n, p n * H n := by
    rw [Real.kummerM_eq_tsum_of_pos (a + 1) hc1 s, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp [p, H, c]
    have hpa : (ascPochhammer ℝ n).eval a ≠ 0 := (ascPochhammer_pos n a ha).ne'
    have hpc : (ascPochhammer ℝ n).eval (a + theta) ≠ 0 :=
      (ascPochhammer_pos n (a + theta) hc).ne'
    rw [div_mul_eq_div_div, pochhammer_ratio_shift ha htheta n]
    field_simp [ha.ne', hc.ne', hpa, hpc]
  have hMt1_eq : Real.kummerM (a + 1) (a + 1 + theta) t = ((a + theta) / a) * ∑' n, q n * H n := by
    rw [Real.kummerM_eq_tsum_of_pos (a + 1) hc1 t, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp [q, H, c]
    have hpa : (ascPochhammer ℝ n).eval a ≠ 0 := (ascPochhammer_pos n a ha).ne'
    have hpc : (ascPochhammer ℝ n).eval (a + theta) ≠ 0 :=
      (ascPochhammer_pos n (a + theta) hc).ne'
    rw [div_mul_eq_div_div, pochhammer_ratio_shift ha htheta n]
    field_simp [ha.ne', hc.ne', hpa, hpc]
  rw [hMt1_eq, hMs_eq, hMs1_eq, hMt_eq]
  have hpref : 0 < (a + theta) / a := div_pos hc ha
  nlinarith

private theorem hasDerivAt_powerSeries_tsum {b : ℕ → ℝ} (hb_nn : ∀ n : ℕ, 0 ≤ b n)
    {R : ℝ} (hR1 : 1 ≤ R) (hsum : Summable (fun n : ℕ ↦ b n * (2 * R) ^ n))
    {x : ℝ} (hx : x ∈ Set.Ioo (-R) R) :
    HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, b n * t ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * b (n + 1) * x ^ n) x := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  let g : ℕ → ℝ → ℝ := fun n t ↦ b n * t ^ n
  let g' : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) * b n) * t ^ (n - 1)
  let maj : ℕ → ℝ := fun n ↦ b n * (2 * R) ^ n
  have hsum_t : ∀ t ∈ Set.Ioo (-R) R, Summable (fun n : ℕ ↦ g n t) := by
    intro t ht
    refine Summable.of_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have htr : |t| ≤ 2 * R := by
      have : |t| ≤ R := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      linarith
    dsimp [g, maj]
    rw [abs_mul, abs_of_nonneg (hb_nn n), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) htr n) (hb_nn n)
  have hg_deriv : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioo (-R) R → HasDerivAt (g n) (g' n t) t := by
    intro n t _
    have hd := (hasDerivAt_pow n t).const_mul (b n)
    refine hd.congr_deriv ?_
    dsimp [g']; ring
  have hg_bound : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Ioo (-R) R → ‖g' n t‖ ≤ maj n := by
    intro n t ht
    have htr : |t| ≤ R := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hpow1 : |t| ^ (n - 1) ≤ R ^ (n - 1) := pow_le_pow_left₀ (abs_nonneg t) htr (n - 1)
    have hpow2 : R ^ (n - 1) ≤ R ^ n := pow_le_pow_right₀ hR1 (Nat.sub_le n 1)
    dsimp [g', maj]
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (hb_nn n), abs_pow, mul_pow]
    calc (n : ℝ) * b n * |t| ^ (n - 1)
        ≤ (2 : ℝ) ^ n * b n * R ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn2 (hb_nn n)) (hpow1.trans hpow2)
            (pow_nonneg (abs_nonneg t) _) (mul_nonneg (by positivity) (hb_nn n))
      _ = b n * ((2 : ℝ) ^ n * R ^ n) := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo isPreconnected_Ioo hg_deriv
    hg_bound hx (hsum_t x hx) hx
  have hg'_sum : Summable (fun n : ℕ ↦ g' n x) :=
    Summable.of_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hg_bound n x hx)
  have hshift : (∑' n : ℕ, g' n x) = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * b (n + 1) * x ^ n := by
    rw [hg'_sum.tsum_eq_zero_add]
    simp [g']
  rwa [hshift] at htsum

private theorem deriv_kummerM_fst_ode {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (x : ℝ) :
    let D : ℝ → ℝ := fun t ↦ deriv (fun u ↦ Real.kummerM u c t) a
    HasDerivAt D (deriv D x) x ∧
      HasDerivAt (deriv D) (deriv (deriv D) x) x ∧
      x * deriv (deriv D) x + (c - x) * deriv D x - a * D x = Real.kummerM a c x := by
  intro D
  let w : ℕ → ℝ := fun n ↦
    (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c * (n ! : ℝ))
  let H : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, (a + j)⁻¹
  let b₀ : ℕ → ℝ := fun n ↦ w n * H n
  let b₁ : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)
  let b₂ : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * b₁ (n + 1)
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦
    div_pos (ascPochhammer_pos n a ha)
      (mul_pos (ascPochhammer_pos n c hc) (Nat.cast_pos.mpr n.factorial_pos))
  have hH_nn : ∀ n : ℕ, 0 ≤ H n := fun n ↦
    Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hb₀_nn : ∀ n : ℕ, 0 ≤ b₀ n := fun n ↦ mul_nonneg (hw_pos n).le (hH_nn n)
  have hb₁_nn : ∀ n : ℕ, 0 ≤ b₁ n := fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hb₀_nn (n + 1))
  have hb₂_nn : ∀ n : ℕ, 0 ≤ b₂ n := fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hb₁_nn (n + 1))
  have hb₀_sum : ∀ y : ℝ, 0 ≤ y → Summable (fun n : ℕ ↦ b₀ n * y ^ n) := by
    intro y hy
    have hs := Real.summable_abs_kummerM_deriv_fst ha hc y
    refine hs.congr fun n ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (hb₀_nn n) (pow_nonneg hy n))]
  have hb₁_sum : ∀ y : ℝ, 1 ≤ y → Summable (fun n : ℕ ↦ b₁ n * y ^ n) := by
    intro y hy1
    have hy : 0 ≤ y := zero_le_one.trans hy1
    have hs := (hb₀_sum (2 * y) (by linarith)).comp_injective (add_left_injective 1)
    refine hs.of_nonneg_of_le (fun n ↦ mul_nonneg (hb₁_nn n) (pow_nonneg hy n)) fun n ↦ ?_
    have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
    dsimp [b₁]
    rw [mul_pow]
    calc ((n + 1 : ℕ) : ℝ) * b₀ (n + 1) * y ^ n
        ≤ (2 : ℝ) ^ (n + 1) * b₀ (n + 1) * y ^ (n + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn2 (hb₀_nn (n + 1)))
            (pow_le_pow_right₀ hy1 (Nat.le_succ n))
            (pow_nonneg hy n) (mul_nonneg (by positivity) (hb₀_nn (n + 1)))
      _ = b₀ (n + 1) * ((2 : ℝ) ^ (n + 1) * y ^ (n + 1)) := by ring
  let R : ℝ := max (|x| + 1) 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hxR : x ∈ Set.Ioo (-R) R := by
    have h1 : |x| + 1 ≤ R := le_max_left _ _
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hD_eq : D = fun t : ℝ ↦ ∑' n : ℕ, b₀ n * t ^ n := by
    ext t; dsimp [D, b₀, w, H]; rw [Real.deriv_kummerM_fst ha hc t]
  have hd1_all : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt D (∑' n : ℕ, b₁ n * t ^ n) t := by
    intro t ht
    rw [hD_eq]
    exact hasDerivAt_powerSeries_tsum hb₀_nn hR1 (hb₀_sum (2 * R) (by linarith)) ht
  have hd1 : HasDerivAt D (∑' n : ℕ, b₁ n * x ^ n) x := hd1_all x hxR
  have hD'_eq : deriv D =ᶠ[𝓝 x] fun t : ℝ ↦ ∑' n : ℕ, b₁ n * t ^ n := by
    filter_upwards [isOpen_Ioo.mem_nhds hxR] with t ht
    exact (hd1_all t ht).deriv
  have hd2_raw := hasDerivAt_powerSeries_tsum hb₁_nn hR1 (hb₁_sum (2 * R) (by linarith)) hxR
  have hd2 : HasDerivAt (deriv D) (∑' n : ℕ, b₂ n * x ^ n) x :=
    hd2_raw.congr_of_eventuallyEq hD'_eq
  refine ⟨hd1.deriv ▸ hd1, hd2.deriv ▸ hd2, ?_⟩
  rw [hd1.deriv, hd2.deriv, hD_eq, Real.kummerM_eq_tsum_of_pos a hc x]
  have hsum_x : Summable (fun n : ℕ ↦ b₀ n * x ^ n) := by
    refine Summable.of_norm ((hb₀_sum |x| (abs_nonneg x)).congr fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb₀_nn n), abs_pow]
  have hsum_x1 : Summable (fun n : ℕ ↦ b₁ n * x ^ n) := by
    refine Summable.of_norm ((hb₁_sum (|x| + 1) (by linarith [abs_nonneg x])).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb₁_nn n), abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg x) (by linarith) n) (hb₁_nn n)
  have hsum_x2 : Summable (fun n : ℕ ↦ b₂ n * x ^ n) := by
    have y1 : 1 ≤ 2 * (|x| + 1) := by linarith [abs_nonneg x]
    have hs := (hb₁_sum (2 * (|x| + 1)) y1).comp_injective (add_left_injective 1)
    refine Summable.of_norm (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb₂_nn n), abs_pow]
    dsimp [b₂]
    calc ((n + 1 : ℕ) : ℝ) * b₁ (n + 1) * |x| ^ n
        ≤ (2 : ℝ) ^ (n + 1) * b₁ (n + 1) * (|x| + 1) ^ (n + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn2 (hb₁_nn (n + 1)))
            (pow_le_pow_left₀ (abs_nonneg x) (by linarith) n |>.trans
              (pow_le_pow_right₀ (by linarith [abs_nonneg x]) (Nat.le_succ n)))
            (pow_nonneg (abs_nonneg x) n) (mul_nonneg (by positivity) (hb₁_nn (n + 1)))
      _ = b₁ (n + 1) * (2 * (|x| + 1)) ^ (n + 1) := by rw [mul_pow]; dsimp [b₁]; ring
  have hs_a : Summable (fun n : ℕ ↦ ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n) := by
    refine (summable_nat_add_iff 1).mp ((hsum_x2.mul_left x).congr fun n ↦ ?_)
    dsimp [b₂, b₁]; rw [pow_succ']; ring
  have hs_b : Summable (fun n : ℕ ↦ (c * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n) := by
    refine (hsum_x1.mul_left c).congr fun n ↦ ?_; dsimp [b₁]; ring
  have hs_c : Summable (fun n : ℕ ↦ ((n : ℝ) * b₀ n) * x ^ n) := by
    refine (summable_nat_add_iff 1).mp ((hsum_x1.mul_left x).congr fun n ↦ ?_)
    dsimp [b₁]; rw [pow_succ']; ring
  have hs_d : Summable (fun n : ℕ ↦ (a * b₀ n) * x ^ n) :=
    (hsum_x.mul_left a).congr fun n ↦ by ring
  have hx_d2 : x * (∑' n : ℕ, b₂ n * x ^ n) =
      ∑' n : ℕ, ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n := by
    rw [hs_a.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_add]
    refine tsum_congr fun n ↦ ?_
    dsimp [b₂, b₁]
    rw [pow_succ']
    ring
  have hc_d1 : c * (∑' n : ℕ, b₁ n * x ^ n) =
      ∑' n : ℕ, (c * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; dsimp [b₁]; ring
  have hnegx_d1 : x * (∑' n : ℕ, b₁ n * x ^ n) =
      ∑' n : ℕ, ((n : ℝ) * b₀ n) * x ^ n := by
    rw [hs_c.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one, zero_add]
    refine tsum_congr fun n ↦ ?_
    dsimp [b₁]
    rw [pow_succ']
    ring
  have ha_d0 : a * (∑' n : ℕ, b₀ n * x ^ n) =
      ∑' n : ℕ, (a * b₀ n) * x ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; ring
  have h_sum_lhs :
      (∑' n : ℕ, ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n) +
          ((∑' n : ℕ, (c * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n) -
            (∑' n : ℕ, ((n : ℝ) * b₀ n) * x ^ n)) -
        (∑' n : ℕ, (a * b₀ n) * x ^ n) =
      ∑' n : ℕ,
        (((n : ℝ) * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n +
            (c * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n -
          ((n : ℝ) * b₀ n) * x ^ n - (a * b₀ n) * x ^ n) := by
    calc
      (∑' n : ℕ, ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n) +
          ((∑' n : ℕ, (c * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n) -
            (∑' n : ℕ, ((n : ℝ) * b₀ n) * x ^ n)) -
        (∑' n : ℕ, (a * b₀ n) * x ^ n)
        = ((∑' n : ℕ, ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n) +
              (∑' n : ℕ, (c * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n)) -
            (∑' n : ℕ, ((n : ℝ) * b₀ n) * x ^ n) -
          (∑' n : ℕ, (a * b₀ n) * x ^ n) := by ring
      _ = (∑' n : ℕ, (((n : ℝ) * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n +
              (c * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n)) -
            (∑' n : ℕ, ((n : ℝ) * b₀ n) * x ^ n) -
          (∑' n : ℕ, (a * b₀ n) * x ^ n) := by rw [← hs_a.tsum_add hs_b]
      _ = (∑' n : ℕ, (((n : ℝ) * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n +
              (c * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n -
            ((n : ℝ) * b₀ n) * x ^ n)) -
          (∑' n : ℕ, (a * b₀ n) * x ^ n) := by rw [← (hs_a.add hs_b).tsum_sub hs_c]
      _ = ∑' n : ℕ,
            (((n : ℝ) * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n +
                (c * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n -
              ((n : ℝ) * b₀ n) * x ^ n - (a * b₀ n) * x ^ n) := by
          rw [← ((hs_a.add hs_b).sub hs_c).tsum_sub hs_d]
  rw [sub_mul, hx_d2, hc_d1, hnegx_d1, ha_d0, h_sum_lhs]
  refine tsum_congr fun n ↦ ?_
  have hrec : ((n + 1 : ℕ) : ℝ) * w (n + 1) = w n * (a + n) / (c + n) := by
    dsimp [w]
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hcn_ne : c + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpc_ne : (ascPochhammer ℝ n).eval c ≠ 0 := (ascPochhammer_pos n c hc).ne'
    have hnf_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hn1_ne, hcn_ne, hpc_ne, hnf_ne]
  have hH_succ : H (n + 1) = H n + (a + n)⁻¹ := by
    dsimp [H]; rw [Finset.sum_range_succ]
  have han_ne : a + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcn_ne : c + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n +
        (c * ((n + 1 : ℕ) : ℝ) * b₀ (n + 1)) * x ^ n -
      ((n : ℝ) * b₀ n) * x ^ n - (a * b₀ n) * x ^ n
      = ((c + (n : ℝ)) * (((n + 1 : ℕ) : ℝ) * w (n + 1)) * H (n + 1) -
          (a + (n : ℝ)) * w n * H n) * x ^ n := by dsimp [b₀]; ring
    _ = ((c + (n : ℝ)) * (w n * (a + n) / (c + n)) * (H n + (a + n)⁻¹) -
          (a + (n : ℝ)) * w n * H n) * x ^ n := by rw [hrec, hH_succ]
    _ = w n * x ^ n := by field_simp [han_ne, hcn_ne]; ring

private theorem deriv_kummerLogDerivRatio_eq_integral {k : ℕ} (hk : 1 ≤ k) {theta x : ℝ}
    (htheta : 0 < theta) (hx : 0 < x) :
    HasDerivAt (kummerLogDerivRatio k theta)
      ((∫ t in (0 : ℝ)..x,
        t ^ (theta + (k : ℝ) - 1) * Real.exp (-t) *
          Real.kummerM (k : ℝ) (theta + (k : ℝ)) t ^ 2) /
        (x ^ (theta + (k : ℝ)) * Real.exp (-x) *
          Real.kummerM (k : ℝ) (theta + (k : ℝ)) x ^ 2)) x := by
  let a : ℝ := (k : ℝ)
  let c : ℝ := theta + (k : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hk
  have hc1 : 1 < c := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    dsimp [c]; linarith
  have hc : 0 < c := zero_lt_one.trans hc1
  have hb : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  let M : ℝ → ℝ := Real.kummerM a c
  let D : ℝ → ℝ := fun t ↦ deriv (fun u ↦ Real.kummerM u c t) a
  let W : ℝ → ℝ := fun t ↦ deriv D t * M t - D t * deriv M t
  let Φ : ℝ → ℝ := fun t ↦ t ^ c * Real.exp (-t) * W t
  have hW_deriv : ∀ t : ℝ, HasDerivAt W (deriv (deriv D) t * M t - D t * deriv (deriv M) t) t := by
    intro t
    obtain ⟨hD1, hD2, _⟩ := deriv_kummerM_fst_ode ha hc t
    have hM1 : HasDerivAt M (deriv M t) t := by
      have h := Real.hasDerivAt_kummerM a hb t
      rwa [← Real.deriv_kummerM a hb t] at h
    have hM2 : HasDerivAt (deriv M) (deriv (deriv M) t) t := by
      have heq : deriv M = fun s : ℝ ↦ a / c * Real.kummerM (a + 1) (c + 1) s :=
        funext (Real.deriv_kummerM a hb)
      have h := ((Real.hasDerivAt_kummerM (a + 1) hb1 t).const_mul (a / c))
      rw [heq, h.deriv]
      exact h
    refine ((hD2.mul hM1).sub (hD1.mul hM2)).congr_deriv ?_
    ring
  have hΦ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt Φ (t ^ (c - 1) * Real.exp (-t) * M t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx.le] at ht
    have ht0 : 0 ≤ t := ht.1
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ c) (c * t ^ (c - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inr hc1.le)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have hcomp : (Real.exp ∘ Neg.neg : ℝ → ℝ) = fun s : ℝ ↦ Real.exp (-s) := rfl
      rw [← hcomp]
      convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) using 1
      ring
    have hprod := (hpow.mul hexp).mul (hW_deriv t)
    refine hprod.congr_deriv ?_
    obtain ⟨_, _, hodeD⟩ := deriv_kummerM_fst_ode ha hc t
    have hodeM := Real.kummerM_ode a hb t
    have ht_pow : t ^ c = t ^ (c - 1) * t := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · rw [Real.zero_rpow hc.ne', mul_zero]
      · rw [← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
    have hW_ode : t * (deriv (deriv D) t * M t - D t * deriv (deriv M) t) + (c - t) * W t =
        M t ^ 2 := by
      dsimp [W]
      linear_combination M t * hodeD - D t * hodeM
    calc
      (c * t ^ (c - 1) * Real.exp (-t) + t ^ c * -Real.exp (-t)) * W t +
          t ^ c * Real.exp (-t) * (deriv (deriv D) t * M t - D t * deriv (deriv M) t)
        = (c * t ^ (c - 1) * Real.exp (-t) + (t ^ (c - 1) * t) * -Real.exp (-t)) * W t +
            (t ^ (c - 1) * t) * Real.exp (-t) *
              (deriv (deriv D) t * M t - D t * deriv (deriv M) t) := by rw [ht_pow]
      _ = t ^ (c - 1) * Real.exp (-t) *
            (t * (deriv (deriv D) t * M t - D t * deriv (deriv M) t) + (c - t) * W t) := by ring
      _ = t ^ (c - 1) * Real.exp (-t) * M t ^ 2 := by rw [hW_ode]
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (c - 1) * Real.exp (-t) * M t ^ 2) MeasureTheory.volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    have hcont_pow : Continuous (fun t : ℝ ↦ t ^ (c - 1)) :=
      Real.continuous_rpow_const (by linarith)
    have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (-t)) :=
      Real.continuous_exp.comp continuous_neg
    have hcont_M : Continuous M := Real.continuous_kummerM a hb
    exact ((hcont_pow.mul hcont_exp).mul (hcont_M.pow 2)).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hint
  have hΦ0 : Φ 0 = 0 := by
    dsimp [Φ]
    rw [Real.zero_rpow hc.ne', zero_mul, zero_mul]
  rw [hΦ0, sub_zero] at hftc
  have hMx_pos : 0 < M x := Real.kummerM_pos_of_nonneg ha.le hc hx.le
  obtain ⟨hDx, _, _⟩ := deriv_kummerM_fst_ode ha hc x
  have hMx : HasDerivAt M (deriv M x) x := by
    have h := Real.hasDerivAt_kummerM a hb x
    rwa [← Real.deriv_kummerM a hb x] at h
  have hdiv := hDx.div hMx hMx_pos.ne'
  have hfun : kummerLogDerivRatio k theta = fun t : ℝ ↦ D t / M t := rfl
  rw [hfun, hftc]
  refine hdiv.congr_deriv ?_
  dsimp [Φ, W, M, D, c, a]
  have hden1 : x ^ c * Real.exp (-x) ≠ 0 := by positivity
  have hden2 : M x ≠ 0 := hMx_pos.ne'
  field_simp [hden1, hden2]

/-- Strict index monotonicity of the logarithmic parameter-derivative ratio: for `1 ≤ k`,
`0 < theta`, and `0 < x`,
`kummerLogDerivRatio (k + 1) theta x < kummerLogDerivRatio k theta x`. -/
theorem kummerLogDerivRatio_succ_lt {k : ℕ} (hk : 1 ≤ k) {theta x : ℝ} (htheta : 0 < theta)
    (hx : 0 < x) :
    kummerLogDerivRatio (k + 1) theta x < kummerLogDerivRatio k theta x := by
  have hk1 : 1 ≤ k + 1 := by omega
  have hderiv_lt : ∀ s : ℝ, 0 < s →
      deriv (kummerLogDerivRatio (k + 1) theta) s < deriv (kummerLogDerivRatio k theta) s := by
    intro s hs
    rw [(deriv_kummerLogDerivRatio_eq_integral hk1 htheta hs).deriv,
      (deriv_kummerLogDerivRatio_eq_integral hk htheta hs).deriv]
    let M₀ : ℝ → ℝ := fun t ↦ Real.kummerM (k : ℝ) (theta + (k : ℝ)) t
    let M₁ : ℝ → ℝ := fun t ↦
      Real.kummerM ((k + 1 : ℕ) : ℝ) (theta + ((k + 1 : ℕ) : ℝ)) t
    have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have ha1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1
    have hM₀_pos : ∀ t ≥ 0, 0 < M₀ t := fun t ht ↦
      Real.kummerM_pos_of_nonneg ha.le (by linarith) ht
    have hM₁_pos : ∀ t ≥ 0, 0 < M₁ t := fun t ht ↦
      Real.kummerM_pos_of_nonneg ha1.le (by linarith) ht
    let K : ℝ := s * (M₁ s / M₀ s) ^ 2
    have hK_pos : 0 < K := mul_pos hs (sq_pos_of_pos (div_pos (hM₁_pos s hs.le) (hM₀_pos s hs.le)))
    let f₀ : ℝ → ℝ := fun t ↦ t ^ (theta + (k : ℝ) - 1) * Real.exp (-t) * M₀ t ^ 2
    let f₁ : ℝ → ℝ := fun t ↦
      t ^ (theta + ((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-t) * M₁ t ^ 2
    have hmono := kummerM_succ_div_monotoneOn ha htheta
    have hratio_le : ∀ t ∈ Set.Icc (0 : ℝ) s, M₁ t / M₀ t ≤ M₁ s / M₀ s := by
      intro t ht
      have hm := hmono ht.1 hs.le ht.2
      dsimp only at hm
      have h1 : Real.kummerM ((k : ℝ) + 1) ((k : ℝ) + 1 + theta) t /
          Real.kummerM (k : ℝ) ((k : ℝ) + theta) t = M₁ t / M₀ t := by
        dsimp [M₁, M₀]; push_cast; ring_nf
      have h2 : Real.kummerM ((k : ℝ) + 1) ((k : ℝ) + 1 + theta) s /
          Real.kummerM (k : ℝ) ((k : ℝ) + theta) s = M₁ s / M₀ s := by
        dsimp [M₁, M₀]; push_cast; ring_nf
      rw [h1, h2] at hm
      exact hm
    have hf₁_eq : ∀ t ∈ Set.Icc (0 : ℝ) s, f₁ t = (t * (M₁ t / M₀ t) ^ 2) * f₀ t := by
      intro t ht
      have hM₀_ne : M₀ t ≠ 0 := (hM₀_pos t ht.1).ne'
      dsimp [f₁, f₀]
      have hpow : t ^ (theta + ((k + 1 : ℕ) : ℝ) - 1) =
          t * t ^ (theta + (k : ℝ) - 1) := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · have he1 : theta + ((k + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
          rw [Real.zero_rpow he1, zero_mul]
        · rw [← Real.rpow_one_add' ht_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])]
          congr 1; push_cast; ring
      rw [hpow]
      field_simp [hM₀_ne]
    have hcont₀ : ContinuousOn f₀ (Set.Icc 0 s) := by
      have h1 : Continuous (fun t : ℝ ↦ t ^ (theta + (k : ℝ) - 1)) :=
        Real.continuous_rpow_const (by
          have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
          linarith)
      have h2 : Continuous (fun t : ℝ ↦ Real.exp (-t)) := Real.continuous_exp.comp continuous_neg
      have h3 : Continuous M₀ :=
        Real.continuous_kummerM (k : ℝ) fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ((h1.mul h2).mul (h3.pow 2)).continuousOn
    have hcont₁ : ContinuousOn f₁ (Set.Icc 0 s) := by
      have h1 : Continuous (fun t : ℝ ↦ t ^ (theta + ((k + 1 : ℕ) : ℝ) - 1)) :=
        Real.continuous_rpow_const (by
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hk1
          linarith)
      have h2 : Continuous (fun t : ℝ ↦ Real.exp (-t)) := Real.continuous_exp.comp continuous_neg
      have h3 : Continuous M₁ :=
        Real.continuous_kummerM ((k + 1 : ℕ) : ℝ) fun n ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ((h1.mul h2).mul (h3.pow 2)).continuousOn
    have hint_lt : (∫ t in (0 : ℝ)..s, f₁ t) < K * ∫ t in (0 : ℝ)..s, f₀ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs hcont₁
        (hcont₀.const_mul K) (fun t ht ↦ ?_) ⟨s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      · have ht' : t ∈ Set.Icc (0 : ℝ) s := Set.Ioc_subset_Icc_self ht
        rw [hf₁_eq t ht']
        have hf₀_nn : 0 ≤ f₀ t := mul_nonneg
          (mul_nonneg (Real.rpow_nonneg ht'.1 _) (Real.exp_pos _).le) (sq_nonneg _)
        have hsq_le : (M₁ t / M₀ t) ^ 2 ≤ (M₁ s / M₀ s) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_pos (div_pos (hM₁_pos t ht'.1) (hM₀_pos t ht'.1)),
              abs_of_pos (div_pos (hM₁_pos s hs.le) (hM₀_pos s hs.le))]
            exact hratio_le t ht')
        have hk_le : t * (M₁ t / M₀ t) ^ 2 ≤ K :=
          mul_le_mul ht'.2 hsq_le (sq_nonneg _) hs.le
        exact mul_le_mul_of_nonneg_right hk_le hf₀_nn
      · have hs2_mem : s / 2 ∈ Set.Icc (0 : ℝ) s := ⟨by linarith, by linarith⟩
        rw [hf₁_eq (s / 2) hs2_mem]
        have hf₀_pos : 0 < f₀ (s / 2) := mul_pos
          (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _))
          (sq_pos_of_pos (hM₀_pos (s / 2) (by linarith)))
        have hsq_le : (M₁ (s / 2) / M₀ (s / 2)) ^ 2 ≤ (M₁ s / M₀ s) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_pos
                (div_pos (hM₁_pos (s / 2) (by linarith)) (hM₀_pos (s / 2) (by linarith))),
              abs_of_pos (div_pos (hM₁_pos s hs.le) (hM₀_pos s hs.le))]
            exact hratio_le (s / 2) hs2_mem)
        have hk_lt : (s / 2) * (M₁ (s / 2) / M₀ (s / 2)) ^ 2 < K :=
          mul_lt_mul_of_nonneg_of_pos (by linarith) hsq_le (by linarith)
            (sq_pos_of_pos (div_pos (hM₁_pos s hs.le) (hM₀_pos s hs.le)))
        exact mul_lt_mul_of_pos_right hk_lt hf₀_pos
    have hden_eq :
        s ^ (theta + ((k + 1 : ℕ) : ℝ)) * Real.exp (-s) * M₁ s ^ 2 =
          K * (s ^ (theta + (k : ℝ)) * Real.exp (-s) * M₀ s ^ 2) := by
      have hpow : s ^ (theta + ((k + 1 : ℕ) : ℝ)) = s * s ^ (theta + (k : ℝ)) := by
        rw [← Real.rpow_one_add' hs.le (by linarith [Nat.cast_nonneg (α := ℝ) k])]
        congr 1; push_cast; ring
      have hM₀_ne : M₀ s ≠ 0 := (hM₀_pos s hs.le).ne'
      dsimp [K]
      rw [hpow]
      field_simp [hM₀_ne]
    have hden0_pos : 0 < s ^ (theta + (k : ℝ)) * Real.exp (-s) * M₀ s ^ 2 :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _))
        (sq_pos_of_pos (hM₀_pos s hs.le))
    change (∫ t in (0 : ℝ)..s, f₁ t) /
        (s ^ (theta + ((k + 1 : ℕ) : ℝ)) * Real.exp (-s) * M₁ s ^ 2) <
      (∫ t in (0 : ℝ)..s, f₀ t) / (s ^ (theta + (k : ℝ)) * Real.exp (-s) * M₀ s ^ 2)
    rw [hden_eq, div_lt_div_iff₀ (mul_pos hK_pos hden0_pos) hden0_pos]
    nlinarith [hint_lt, hK_pos, hden0_pos]
  let g : ℝ → ℝ := fun s ↦ kummerLogDerivRatio k theta s - kummerLogDerivRatio (k + 1) theta s
  have hg_mono : StrictMonoOn g (Set.Ici (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      ((continuousOn_kummerLogDerivRatio hk htheta).sub
        (continuousOn_kummerLogDerivRatio hk1 htheta)) fun s hs ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hs
    have hd₀ := deriv_kummerLogDerivRatio_eq_integral hk htheta hs
    have hd₁ := deriv_kummerLogDerivRatio_eq_integral hk1 htheta hs
    have hd_sub : HasDerivAt g
        (deriv (kummerLogDerivRatio k theta) s - deriv (kummerLogDerivRatio (k + 1) theta) s) s :=
      (hd₀.deriv ▸ hd₀).sub (hd₁.deriv ▸ hd₁)
    rw [hd_sub.deriv]
    linarith [hderiv_lt s hs]
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [kummerLogDerivRatio_zero k theta hk htheta,
      kummerLogDerivRatio_zero (k + 1) theta hk1 htheta, sub_self]
  have hgx : g 0 < g x := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  rw [hg0] at hgx
  dsimp [g] at hgx
  linarith

/-- Theorem 5, strict root monotonicity step:
`kummerCriticalRoot k theta < kummerCriticalRoot (k + 1) theta` for `1 ≤ k` and `0 < theta`. -/
theorem kummerCriticalRoot_lt_succ {k : ℕ} (hk : 1 ≤ k) {theta : ℝ} (htheta : 0 < theta) :
    kummerCriticalRoot k theta < kummerCriticalRoot (k + 1) theta := by
  by_contra hle
  push Not at hle
  have hk1 : 1 ≤ k + 1 := by omega
  have hpos_k : 0 < kummerCriticalRoot k theta := kummerCriticalRoot_pos hk htheta
  have hpos_k1 : 0 < kummerCriticalRoot (k + 1) theta := kummerCriticalRoot_pos hk1 htheta
  have hmono := (strictMonoOn_kummerLogDerivRatio hk htheta).monotoneOn hpos_k1.le hpos_k.le hle
  have hlt := kummerLogDerivRatio_succ_lt hk htheta hpos_k1
  rw [kummerLogDerivRatio_kummerCriticalRoot hk htheta] at hmono
  rw [kummerLogDerivRatio_kummerCriticalRoot hk1 htheta] at hlt
  linarith

/-- Theorem 5: the sequence `k ↦ kummerCriticalRoot k theta` is strictly
increasing on `{k : ℕ | 1 ≤ k}` for `0 < theta`. -/
theorem kummerCriticalRoot_strictMono {theta : ℝ} (htheta : 0 < theta) :
    StrictMonoOn (fun k : ℕ ↦ kummerCriticalRoot k theta) (Set.Ici 1) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  induction k₂, hlt using Nat.le_induction with
  | base => exact kummerCriticalRoot_lt_succ hk₁ htheta
  | succ m hm ih =>
    have hm1 : 1 ≤ m := le_trans hk₁ (Nat.le_of_lt hm)
    exact (ih hm1).trans (kummerCriticalRoot_lt_succ hm1 htheta)

/-- Antitonicity of the myopic cutoffs `a_k = \max(0, 1 - \gamma_k / \lambda)` for `k \ge 1`. -/
theorem antitone_myopicCutoff_poissonPrior_karamataStirling {lam theta : ℝ} (hlam : 0 < lam)
    (htheta : 0 < theta) :
    AntitoneOn (myopicCutoff (poissonPrior lam) (karamataStirlingProfile theta)) (Set.Ici 1) := by
  intro k₁ hk₁ k₂ hk₂ hle
  rw [myopicCutoff_poissonPrior_karamataStirling hlam htheta hk₁,
    myopicCutoff_poissonPrior_karamataStirling hlam htheta hk₂]
  have hroot : kummerCriticalRoot k₁ theta ≤ kummerCriticalRoot k₂ theta :=
    (kummerCriticalRoot_strictMono htheta).monotoneOn hk₁ hk₂ hle
  refine max_le_max_left 0 ?_
  have hdiv : kummerCriticalRoot k₁ theta / lam ≤ kummerCriticalRoot k₂ theta / lam :=
    div_le_div_of_nonneg_right hroot hlam.le
  linarith

/-- Closure of the myopic stopping set under future success transitions (monotone case of
optimal stopping) for a Poisson prior and Karamata–Stirling profile. -/
theorem isClosedStoppingSet_poissonPrior_karamataStirling {lam theta : ℝ} (hlam : 0 < lam)
    (htheta : 0 < theta) :
    IsClosedStoppingSet
      (myopicStoppingSet (myopicCutoff (poissonPrior lam) (karamataStirlingProfile theta))) := by
  refine (isClosedStoppingSet_myopicStoppingSet_iff ?_).mpr
    (antitone_myopicCutoff_poissonPrior_karamataStirling hlam htheta)
  intro k hk
  rw [myopicCutoff_poissonPrior_karamataStirling hlam htheta hk, max_lt_iff]
  refine ⟨zero_lt_one, ?_⟩
  have : 0 < kummerCriticalRoot k theta / lam :=
    div_pos (kummerCriticalRoot_pos hk htheta) hlam
  linarith

/-- Theorem 5 (`\label{main.Poi}`, `\eqref{zabczyk.inequality}`): stopping at state `(t, k)^\circ`
is myopically optimal (`\mathcal{S}_1(t, k) \le \mathcal{S}_0(t, k)`) if and only if
`(1 - t) \lambda \le \gamma_k`. -/
theorem poissonPrior_optimal_stopping_iff {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    condOneSuccess (poissonPrior lam) (karamataStirlingProfile theta) t k ≤
        condZeroSuccess (poissonPrior lam) (karamataStirlingProfile theta) t k ↔
      (1 - t) * lam ≤ kummerCriticalRoot k theta := by
  have ha : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : 0 < theta + (k : ℝ) := by linarith
  let x : ℝ := (1 - t) * lam
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr ht.2) hlam.le
  have hMx : 0 < Real.kummerM (k : ℝ) (theta + (k : ℝ)) x :=
    Real.kummerM_pos_of_nonneg ha.le hc hx
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  rw [condOneSuccess_poissonPrior_karamataStirling hlam htheta ht hk,
    condZeroSuccess_poissonPrior_karamataStirling hlam htheta ht k]
  change theta * Real.exp (-x) * deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) ≤
    Real.exp (-x) * Real.kummerM (k : ℝ) (theta + (k : ℝ)) x ↔ x ≤ kummerCriticalRoot k theta
  have hstep1 :
      theta * Real.exp (-x) * deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) ≤
        Real.exp (-x) * Real.kummerM (k : ℝ) (theta + (k : ℝ)) x ↔
      kummerLogDerivRatio k theta x ≤ 1 / theta := by
    rw [kummerLogDerivRatio_def, div_le_iff₀ hMx, one_div]
    constructor
    · intro h
      have h1 : theta * deriv (fun u ↦ Real.kummerM u (theta + (k : ℝ)) x) (k : ℝ) ≤
          Real.kummerM (k : ℝ) (theta + (k : ℝ)) x := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr htheta.le)
      rwa [← mul_assoc, inv_mul_cancel₀ htheta.ne', one_mul] at h2
    · intro h
      have h1 := mul_le_mul_of_nonneg_left h htheta.le
      rw [← mul_assoc, mul_inv_cancel₀ htheta.ne', one_mul] at h1
      nlinarith
  rw [hstep1, ← kummerLogDerivRatio_kummerCriticalRoot hk htheta]
  exact (strictMonoOn_kummerLogDerivRatio hk htheta).le_iff_le hx
    (kummerCriticalRoot_pos hk htheta).le

/-- Theorem 6 (`\eqref{zabczyk.inequality2}`): inhomogeneous Poisson threshold equivalence under
the Karamata–Stirling profile, equating the time-changed homogeneous stopping condition
`(1 - F(t)) \Lambda(1) \le \gamma_k` with `\Lambda(1) - \Lambda(t) \le \gamma_k`. -/
theorem inhomogeneous_karamataStirling_optimal_stopping_iff {lam : ℝ → ℝ}
    (h1 : cumIntensity lam 1 ≠ 0) (theta t : ℝ) (k : ℕ) :
    (1 - arrivalTimeDist lam t) * cumIntensity lam 1 ≤ kummerCriticalRoot k theta ↔
      cumIntensity lam 1 - cumIntensity lam t ≤ kummerCriticalRoot k theta :=
  inhomogeneous_optimal_threshold_iff h1 t (kummerCriticalRoot k theta)

end Papers.arxiv_2406_15616

end
end
