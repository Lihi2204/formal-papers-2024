module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Bonetto, "Bounds and Phase
   Transitions for Phonons in Complex Network Structures", arXiv:2407.17919 (v1),
   https://arxiv.org/abs/2407.17919. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Analytical Bounds for Bose--Einstein and Einstein Thermodynamic Functions

This module formalizes Appendix D (`appendix/bounds_functions.tex`) of Riccardo Bonetto,
*Bounds and Phase Transitions for Phonons in Complex Network Structures* (`arXiv:2407.17919v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_17919.alphaN`, `Papers.arxiv_2407_17919.boseMaxPoint`: optimal scaling
  constant $\alpha_{\mathrm{N}}(k) = -W_0(-k e^{-k}) (W_0(-k e^{-k}) + k)^{k-1}$ and unique
  positive maximizer $x_* = W_0(-k e^{-k}) + k$ of $x^k / (e^x - 1)$ for integers $k \ge 2$.
* `Papers.arxiv_2407_17919.bose_occupation_bound`: global bound
  $(e^x - 1)^{-1} \le \alpha_{\mathrm{N}}(k) / x^k$ for all $k \ge 2$ and $x > 0$.
* `Papers.arxiv_2407_17919.alphaN_two_bounds`, `alphaN_three_bounds`, `alphaN_four_bounds`,
  `alphaN_five_bounds`: rational enclosures $0.647 < \alpha_{\mathrm{N}}(2) < 0.649$,
  $1.420 < \alpha_{\mathrm{N}}(3) < 1.422$, $4.779 < \alpha_{\mathrm{N}}(4) < 4.781$, and
  $21.197 < \alpha_{\mathrm{N}}(5) < 21.204$.
* `Papers.arxiv_2407_17919.einsteinFunction`, `Papers.arxiv_2407_17919.einsteinAuxPoly`:
  the Einstein specific-heat function $x^2 e^x / (e^x - 1)^2$ and the auxiliary function
  $g(x) = x + 2 + (x + 4) x^2 + e^x (x^3 - 4 x^2 + x - 2)$.
* `Papers.arxiv_2407_17919.existsUnique_einsteinMaxPoint`,
  `Papers.arxiv_2407_17919.einsteinMaxPoint`,
  `Papers.arxiv_2407_17919.three_lt_einsteinMaxPoint`:
  existence, uniqueness, and localization $3 < x_* < 4$ of the positive root of $g(x) = 0$ via
  the four-derivative cascade $g'''' \to g''' \to g'' \to g' \to g$.
* `Papers.arxiv_2407_17919.alphaE`, `Papers.arxiv_2407_17919.alphaE_eq_rational_maxPoint`,
  `Papers.arxiv_2407_17919.alphaE_bounds`,
  `Papers.arxiv_2407_17919.einstein_function_bound`,
  `Papers.arxiv_2407_17919.einstein_function_lt_of_ne`: sharp global upper bound
  $x^2 e^x / (e^x - 1)^2 \le \alpha_{\mathrm{E}} / (x^2 + 1)$ for $x > 0$, rational enclosure
  $5.22 < \alpha_{\mathrm{E}} < 5.24$, and strict inequality for $x \ne x_*$.

## Source correspondence

* Appendix D (`appendix/bounds_functions.tex`), Proposition 1: `alphaN`, `boseMaxPoint`,
  `boseMaxPoint_eq_alphaN`,
  `bose_occupation_bound`.
* Appendix D (`appendix/bounds_functions.tex`), Remark 1: `alphaN_two_bounds`,
  `alphaN_three_bounds`, `alphaN_four_bounds`, `alphaN_five_bounds`.
* Appendix D (`appendix/bounds_functions.tex`), Proposition 2: `einsteinFunction`,
  `einsteinAuxPoly`,
  `existsUnique_einsteinMaxPoint`, `einsteinMaxPoint`, `alphaE`, `alphaE_eq_rational_maxPoint`,
  `alphaE_bounds`, `einstein_function_bound`, `einstein_function_lt_of_ne`,
  `einstein_function_eq_at_maxPoint`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2407_17919

/-! ### Part 1: Bose--Einstein occupation bound -/

/-- The optimal scaling constant $\alpha_{\mathrm{N}}(k)$ in the Bose--Einstein occupation bound
$(e^x - 1)^{-1} \le \alpha_{\mathrm{N}}(k) / x^k$, given in terms of the principal Lambert $W$
branch by $\alpha_{\mathrm{N}}(k) = -W_0(-k e^{-k}) (W_0(-k e^{-k}) + k)^{k-1}$. -/
def alphaN (k : ℕ) : ℝ :=
  -Real.lambertW (-Real.exp (-(k : ℝ)) * (k : ℝ)) *
    (Real.lambertW (-Real.exp (-(k : ℝ)) * (k : ℝ)) + (k : ℝ)) ^ (k - 1)

/-- Definitional unfolding of `alphaN`. -/
theorem alphaN_def (k : ℕ) :
    alphaN k = -Real.lambertW (-Real.exp (-(k : ℝ)) * (k : ℝ)) *
      (Real.lambertW (-Real.exp (-(k : ℝ)) * (k : ℝ)) + (k : ℝ)) ^ (k - 1) :=
  rfl

/-- The positive maximizer $x_* = W_0(-k e^{-k}) + k$ of $x^k / (e^x - 1)$ on $(0, \infty)$. -/
def boseMaxPoint (k : ℕ) : ℝ :=
  Real.lambertW (-Real.exp (-(k : ℝ)) * (k : ℝ)) + (k : ℝ)

/-- Definitional unfolding of `boseMaxPoint`. -/
theorem boseMaxPoint_def (k : ℕ) :
    boseMaxPoint k = Real.lambertW (-Real.exp (-(k : ℝ)) * (k : ℝ)) + (k : ℝ) :=
  rfl

/-- For every $k \ge 2$, the Lambert $W$ argument $-k e^{-k}$ lies strictly above the branch
point $-e^{-1}$. -/
theorem neg_exp_neg_one_lt_neg_mul_exp {k : ℕ} (hk : 2 ≤ k) :
    -Real.exp (-1) < -Real.exp (-(k : ℝ)) * (k : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hlt : (k : ℝ) < Real.exp ((k : ℝ) - 1) := by
    linarith [Real.add_one_lt_exp hne]
  have hrew : Real.exp ((k : ℝ) - 1) = Real.exp (k : ℝ) * Real.exp (-1) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hmul : Real.exp (-(k : ℝ)) * (k : ℝ) < Real.exp (-1) := by
    calc Real.exp (-(k : ℝ)) * (k : ℝ)
        < Real.exp (-(k : ℝ)) * Real.exp ((k : ℝ) - 1) :=
          mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
      _ = (Real.exp (-(k : ℝ)) * Real.exp (k : ℝ)) * Real.exp (-1) := by
          rw [hrew]; ring
      _ = Real.exp (-1) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

/-- For every $k \ge 2$, $-k e^{-k} < 0$. -/
theorem neg_mul_exp_lt_zero {k : ℕ} (hk : 2 ≤ k) :
    -Real.exp (-(k : ℝ)) * (k : ℝ) < 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hk)
  have hpos : 0 < Real.exp (-(k : ℝ)) * (k : ℝ) := mul_pos (Real.exp_pos _) hk_pos
  linarith

/-- For every $k \ge 2$, $k - 1 < W_0(-k e^{-k}) + k$. -/
theorem boseMaxPoint_gt_sub_one {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) - 1 < boseMaxPoint k := by
  have hW := Real.lambertW_neg_one_lt (neg_exp_neg_one_lt_neg_mul_exp hk)
  rw [boseMaxPoint_def]
  linarith

/-- For every $k \ge 2$, the maximizer `boseMaxPoint k` is strictly positive. -/
theorem boseMaxPoint_pos {k : ℕ} (hk : 2 ≤ k) : 0 < boseMaxPoint k := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  linarith [boseMaxPoint_gt_sub_one hk]

/-- For every $k \ge 2$, `boseMaxPoint k < k`. -/
theorem boseMaxPoint_lt_self {k : ℕ} (hk : 2 ≤ k) : boseMaxPoint k < (k : ℝ) := by
  have hge : -Real.exp (-1) ≤ -Real.exp (-(k : ℝ)) * (k : ℝ) :=
    (neg_exp_neg_one_lt_neg_mul_exp hk).le
  have hlt0 : -Real.exp (-(k : ℝ)) * (k : ℝ) < 0 := neg_mul_exp_lt_zero hk
  have hW : Real.lambertW (-Real.exp (-(k : ℝ)) * (k : ℝ)) < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn hge (le_trans hge hlt0.le) hlt0
  rw [boseMaxPoint_def]
  linarith

/-- At $x_* = W_0(-k e^{-k}) + k$, the objective $x^k / (e^x - 1)$ evaluates to
$\alpha_{\mathrm{N}}(k)$. -/
theorem boseMaxPoint_eq_alphaN {k : ℕ} (hk : 2 ≤ k) :
    (boseMaxPoint k) ^ k / (Real.exp (boseMaxPoint k) - 1) = alphaN k := by
  set w : ℝ := Real.lambertW (-Real.exp (-(k : ℝ)) * (k : ℝ))
  have hge : -Real.exp (-1) ≤ -Real.exp (-(k : ℝ)) * (k : ℝ) :=
    (neg_exp_neg_one_lt_neg_mul_exp hk).le
  have hw_exp : w * Real.exp w = -Real.exp (-(k : ℝ)) * (k : ℝ) :=
    Real.lambertW_mul_exp hge
  have hx_eq : boseMaxPoint k = w + (k : ℝ) := rfl
  have hw_exp_x : w * Real.exp (boseMaxPoint k) = -(k : ℝ) := by
    rw [hx_eq, Real.exp_add]
    calc w * (Real.exp w * Real.exp (k : ℝ))
        = (w * Real.exp w) * Real.exp (k : ℝ) := by ring
      _ = (-Real.exp (-(k : ℝ)) * (k : ℝ)) * Real.exp (k : ℝ) := by rw [hw_exp]
      _ = -(k : ℝ) * (Real.exp (-(k : ℝ)) * Real.exp (k : ℝ)) := by ring
      _ = -(k : ℝ) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hx_fac : boseMaxPoint k = -w * (Real.exp (boseMaxPoint k) - 1) := by
    rw [hx_eq] at hw_exp_x ⊢
    linarith
  have hexp_sub_ne : Real.exp (boseMaxPoint k) - 1 ≠ 0 := by
    have h1 : 1 < Real.exp (boseMaxPoint k) := Real.one_lt_exp_iff.mpr (boseMaxPoint_pos hk)
    linarith
  have hk_pow : (boseMaxPoint k) ^ k = boseMaxPoint k * (boseMaxPoint k) ^ (k - 1) := by
    have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (le_trans (by norm_num) hk)
    conv_lhs => arg 2; rw [← hk1]
    rw [pow_succ']
  calc (boseMaxPoint k) ^ k / (Real.exp (boseMaxPoint k) - 1)
      = (boseMaxPoint k * (boseMaxPoint k) ^ (k - 1)) / (Real.exp (boseMaxPoint k) - 1) := by
          rw [hk_pow]
    _ = (-w * (Real.exp (boseMaxPoint k) - 1) * (boseMaxPoint k) ^ (k - 1)) /
          (Real.exp (boseMaxPoint k) - 1) := by
          nth_rw 1 [hx_fac]
    _ = -w * (boseMaxPoint k) ^ (k - 1) := by
          field_simp [hexp_sub_ne]
    _ = alphaN k := rfl

/-- For every $k \ge 2$, $\alpha_{\mathrm{N}}(k) > 0$. -/
theorem alphaN_pos {k : ℕ} (hk : 2 ≤ k) : 0 < alphaN k := by
  rw [← boseMaxPoint_eq_alphaN hk]
  have hx : 0 < boseMaxPoint k := boseMaxPoint_pos hk
  have he : 0 < Real.exp (boseMaxPoint k) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr hx]
  exact div_pos (pow_pos hx k) he

private lemma hasDerivAt_boseAux (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((k : ℝ) - t) * Real.exp t - (k : ℝ))
      (((k : ℝ) - 1 - x) * Real.exp x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℝ) - t) (-1) x := by
    convert (hasDerivAt_const x (k : ℝ)).sub (hasDerivAt_id x) using 1
    · ext t; simp only [Pi.sub_apply, id_eq]
    · ring
  have h2 := (h1.mul (Real.hasDerivAt_exp x)).sub (hasDerivAt_const x (k : ℝ))
  convert h2 using 1
  ring

private lemma hasDerivAt_boseObj {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t ^ k / (Real.exp t - 1))
      (x ^ (k - 1) * (((k : ℝ) - x) * Real.exp x - (k : ℝ)) / (Real.exp x - 1) ^ 2) x := by
  have hexp_ne : Real.exp x - 1 ≠ 0 := by
    intro h
    exact hx (Real.exp_injective (by simpa [sub_eq_zero] using h))
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * x ^ (k - 1)) x := by
    simpa using hasDerivAt_pow k x
  have hden : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1) (Real.exp x) x := by
    convert (Real.hasDerivAt_exp x).sub (hasDerivAt_const x (1 : ℝ)) using 1
    ring
  have hdiv := hnum.div hden hexp_ne
  have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (le_trans (by norm_num) hk)
  convert hdiv using 1
  have hxpow : x ^ k = x * x ^ (k - 1) := by
    conv_lhs => arg 2; rw [← hk1]
    rw [pow_succ']
  rw [hxpow]
  ring

/-- For every integer $k \ge 2$ and every $x > 0$, the Bose--Einstein occupation factor satisfies
$(e^x - 1)^{-1} \le \alpha_{\mathrm{N}}(k) / x^k$. -/
theorem bose_occupation_bound {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    (Real.exp x - 1)⁻¹ ≤ alphaN k / x ^ k := by
  set φ : ℝ → ℝ := fun t ↦ ((k : ℝ) - t) * Real.exp t - (k : ℝ)
  set h : ℝ → ℝ := fun t ↦ t ^ k / (Real.exp t - 1)
  set xs : ℝ := boseMaxPoint k
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hxs_gt : (k : ℝ) - 1 < xs := boseMaxPoint_gt_sub_one hk
  have hxs_pos : 0 < xs := boseMaxPoint_pos hk
  have hφ_cont : Continuous φ :=
    ((continuous_const.sub continuous_id).mul Real.continuous_exp).sub continuous_const
  have hφ_mono1 : StrictMonoOn φ (Icc 0 ((k : ℝ) - 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ((k : ℝ) - 1)) hφ_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_boseAux k t).deriv]
    exact mul_pos (by linarith [ht.2]) (Real.exp_pos t)
  have hφ_anti2 : StrictAntiOn φ (Ici ((k : ℝ) - 1)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici ((k : ℝ) - 1)) hφ_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hasDerivAt_boseAux k t).deriv]
    exact mul_neg_of_neg_of_pos (by linarith [mem_Ioi.mp ht]) (Real.exp_pos t)
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_xs : φ xs = 0 := by
    set w : ℝ := Real.lambertW (-Real.exp (-(k : ℝ)) * (k : ℝ))
    have hge : -Real.exp (-1) ≤ -Real.exp (-(k : ℝ)) * (k : ℝ) :=
      (neg_exp_neg_one_lt_neg_mul_exp hk).le
    have hw_exp : w * Real.exp w = -Real.exp (-(k : ℝ)) * (k : ℝ) := Real.lambertW_mul_exp hge
    have hw_exp_x : w * Real.exp xs = -(k : ℝ) := by
      change w * Real.exp (w + (k : ℝ)) = -(k : ℝ)
      rw [Real.exp_add]
      calc w * (Real.exp w * Real.exp (k : ℝ))
          = (w * Real.exp w) * Real.exp (k : ℝ) := by ring
        _ = (-Real.exp (-(k : ℝ)) * (k : ℝ)) * Real.exp (k : ℝ) := by rw [hw_exp]
        _ = -(k : ℝ) * (Real.exp (-(k : ℝ)) * Real.exp (k : ℝ)) := by ring
        _ = -(k : ℝ) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hsub : (k : ℝ) - xs = -w := by
      change (k : ℝ) - (w + (k : ℝ)) = -w
      ring
    simp only [φ, hsub]
    linarith
  have hφ_pos_on : ∀ t ∈ Ioo 0 xs, 0 < φ t := by
    intro t ht
    by_cases ht1 : t ≤ (k : ℝ) - 1
    · rw [← hφ_zero]
      exact hφ_mono1 ⟨le_rfl, by linarith⟩ ⟨ht.1.le, ht1⟩ ht.1
    · push Not at ht1
      rw [← hφ_xs]
      exact hφ_anti2 ht1.le hxs_gt.le ht.2
  have hφ_neg_on : ∀ t ∈ Ioi xs, φ t < 0 := by
    intro t ht
    rw [← hφ_xs]
    exact hφ_anti2 hxs_gt.le (le_trans hxs_gt.le (mem_Ioi.mp ht).le) ht
  have hh_cont : ContinuousOn h (Ioi 0) := by
    refine (continuous_pow k).continuousOn.div
      (Real.continuous_exp.sub continuous_const).continuousOn fun t ht ↦ ?_
    have : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    linarith
  have hh_mono : StrictMonoOn h (Ioc 0 xs) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 xs)
      (hh_cont.mono Ioc_subset_Ioi_self) fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    rw [(hasDerivAt_boseObj hk ht.1.ne').deriv]
    have hden : 0 < (Real.exp t - 1) ^ 2 := by
      have : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht.1]
      positivity
    exact div_pos (mul_pos (pow_pos ht.1 _) (hφ_pos_on t ht)) hden
  have hh_anti : StrictAntiOn h (Ici xs) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici xs)
      (hh_cont.mono (Ici_subset_Ioi.mpr hxs_pos)) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 < t := lt_trans hxs_pos ht
    rw [(hasDerivAt_boseObj hk ht0.ne').deriv]
    have hden : 0 < (Real.exp t - 1) ^ 2 := by
      have : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht0]
      positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos ht0 _) (hφ_neg_on t ht)) hden
  have hh_le : h x ≤ h xs := by
    by_cases hle : x ≤ xs
    · exact hh_mono.monotoneOn ⟨hx, hle⟩ ⟨hxs_pos, le_rfl⟩ hle
    · push Not at hle
      exact hh_anti.antitoneOn le_rfl hle.le hle.le
  have hh_xs : h xs = alphaN k := boseMaxPoint_eq_alphaN hk
  have hexp_pos : 0 < Real.exp x - 1 := by linarith [Real.one_lt_exp_iff.mpr hx]
  have hxpow_pos : 0 < x ^ k := pow_pos hx k
  have h1 : x ^ k / (Real.exp x - 1) ≤ alphaN k := by
    calc x ^ k / (Real.exp x - 1) = h x := rfl
      _ ≤ h xs := hh_le
      _ = alphaN k := hh_xs
  rw [div_le_iff₀ hexp_pos] at h1
  rw [inv_eq_one_div, div_le_div_iff₀ hexp_pos hxpow_pos]
  nlinarith

/-- Rational enclosure $0.647 < \alpha_{\mathrm{N}}(2) < 0.649$. -/
theorem alphaN_two_bounds : (647 / 1000 : ℝ) < alphaN 2 ∧ alphaN 2 < (649 / 1000 : ℝ) := by
  set w : ℝ := Real.lambertW (-Real.exp (-2) * 2)
  have hge : -Real.exp (-1) ≤ -Real.exp (-2) * 2 := by
    simpa using (neg_exp_neg_one_lt_neg_mul_exp (k := 2) le_rfl).le
  have hexp_low : (2000 / 407 : ℝ) < Real.exp (1593 / 1000) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1593 / 1000 : ℝ)) (by norm_num) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hexp_half : Real.exp (797 / 1000) ≤ (22193 / 10000 : ℝ) := by
    have hb := Real.exp_bound' (x := (797 / 1000 : ℝ)) (by norm_num) (by norm_num) (n := 6)
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have hexp_high : Real.exp (1594 / 1000) < (1000 / 203 : ℝ) := by
    have heq : Real.exp (1594 / 1000) = (Real.exp (797 / 1000)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    have hpos : 0 ≤ Real.exp (797 / 1000) := (Real.exp_pos _).le
    nlinarith
  have hlo_arg : (-407 / 1000 : ℝ) * Real.exp (-407 / 1000) < -Real.exp (-2) * 2 := by
    have h1 : 2 < (407 / 1000 : ℝ) * Real.exp (1593 / 1000) := by nlinarith
    have hmul : 2 * Real.exp (-2) < (407 / 1000 : ℝ) * Real.exp (-407 / 1000) := by
      have hexp_split : Real.exp (-407 / 1000) = Real.exp (1593 / 1000) * Real.exp (-2) := by
        rw [← Real.exp_add]
        norm_num
      rw [hexp_split]
      nlinarith [Real.exp_pos (-2)]
    linarith
  have hhi_arg : -Real.exp (-2) * 2 < (-406 / 1000 : ℝ) * Real.exp (-406 / 1000) := by
    have h1 : (406 / 1000 : ℝ) * Real.exp (1594 / 1000) < 2 := by nlinarith
    have hmul : (406 / 1000 : ℝ) * Real.exp (-406 / 1000) < 2 * Real.exp (-2) := by
      have hexp_split : Real.exp (-406 / 1000) = Real.exp (1594 / 1000) * Real.exp (-2) := by
        rw [← Real.exp_add]
        norm_num
      rw [hexp_split]
      nlinarith [Real.exp_pos (-2)]
    linarith
  have hw_lo : (-407 / 1000 : ℝ) < w := by
    have hge_lo : -Real.exp (-1) ≤ (-407 / 1000 : ℝ) * Real.exp (-407 / 1000) := by
      have hexp_pos_bound : (1407 / 1000 : ℝ) ≤ Real.exp (407 / 1000) := by
        linarith [Real.add_one_le_exp (407 / 1000 : ℝ)]
      have hexp_neg_bound : Real.exp (-407 / 1000) ≤ (1000 / 1407 : ℝ) := by
        have hrew : Real.exp (-407 / 1000) = (Real.exp (407 / 1000))⁻¹ := by
          rw [← Real.exp_neg]
          norm_num
        rw [hrew]
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1407 / 1000) hexp_pos_bound
        norm_num at hinv
        exact hinv
      have he1_ub : Real.exp 1 ≤ (19 / 6 : ℝ) := by
        have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        linarith
      have heneg1_lb : (6 / 19 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg]
        have hinv := inv_anti₀ (Real.exp_pos 1) he1_ub
        norm_num at hinv
        exact hinv
      linarith
    rw [← Real.lambertW_mul_exp_self (w := (-407 / 1000 : ℝ)) (by norm_num)]
    exact Real.lambertW_strictMonoOn hge_lo hge hlo_arg
  have hw_hi : w < (-406 / 1000 : ℝ) := by
    have hge_hi : -Real.exp (-1) ≤ (-406 / 1000 : ℝ) * Real.exp (-406 / 1000) :=
      le_trans hge hhi_arg.le
    rw [← Real.lambertW_mul_exp_self (w := (-406 / 1000 : ℝ)) (by norm_num)]
    exact Real.lambertW_strictMonoOn hge hge_hi hhi_arg
  have halpha_eq : alphaN 2 = 1 - (w + 1) ^ 2 := by
    rw [alphaN_def]
    change -w * (w + (2 : ℕ)) ^ (2 - 1) = 1 - (w + 1) ^ 2
    norm_num
    ring
  rw [halpha_eq]
  constructor <;> nlinarith

private lemma alphaN_enclosure_of_exp {k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 0)
    (hlo : (k : ℝ) < (-a) * Real.exp ((k : ℝ) + a))
    (hhi : (-b) * Real.exp ((k : ℝ) + b) < (k : ℝ)) :
    -b * (b + (k : ℝ)) ^ (k - 1) < alphaN k ∧
      alphaN k < -a * (a + (k : ℝ)) ^ (k - 1) := by
  have hmono_we : StrictMonoOn (fun t : ℝ ↦ t * Real.exp t) (Ici (-1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (-1))
      (continuous_id.mul Real.continuous_exp).continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ s * Real.exp s) ((t + 1) * Real.exp t) t := by
      convert (hasDerivAt_id t).mul (Real.hasDerivAt_exp t) using 1
      · ext s; simp
      · simp only [id_eq]; ring
    rw [hd.deriv]
    exact mul_pos (by linarith [mem_Ioi.mp ht]) (Real.exp_pos t)
  have hge_a : -Real.exp (-1) ≤ a * Real.exp a := by
    have h0 : (-1 : ℝ) * Real.exp (-1) = -Real.exp (-1) := by ring
    rw [← h0]
    exact hmono_we.monotoneOn le_rfl ha ha
  have hge_k : -Real.exp (-1) ≤ -Real.exp (-(k : ℝ)) * (k : ℝ) :=
    (neg_exp_neg_one_lt_neg_mul_exp hk).le
  have hlo_arg : a * Real.exp a < -Real.exp (-(k : ℝ)) * (k : ℝ) := by
    have hsplit : Real.exp a = Real.exp ((k : ℝ) + a) * Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    nlinarith [Real.exp_pos (-(k : ℝ))]
  have hhi_arg : -Real.exp (-(k : ℝ)) * (k : ℝ) < b * Real.exp b := by
    have hsplit : Real.exp b = Real.exp ((k : ℝ) + b) * Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    nlinarith [Real.exp_pos (-(k : ℝ))]
  have hge_b : -Real.exp (-1) ≤ b * Real.exp b := le_trans hge_k hhi_arg.le
  set w : ℝ := Real.lambertW (-Real.exp (-(k : ℝ)) * (k : ℝ))
  have hw_lo : a < w := by
    rw [← Real.lambertW_mul_exp_self ha]
    exact Real.lambertW_strictMonoOn hge_a hge_k hlo_arg
  have hw_hi : w < b := by
    rw [← Real.lambertW_mul_exp_self (le_trans ha hab.le)]
    exact Real.lambertW_strictMonoOn hge_k hge_b hhi_arg
  have hanti : StrictAntiOn (fun t : ℝ ↦ -t * (t + (k : ℝ)) ^ (k - 1)) (Icc (-1) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 0)
      (continuous_neg.mul ((continuous_id.add continuous_const).pow (k - 1))).continuousOn
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hk1 : (k - 2) + 1 = k - 1 := by omega
    have hpow_d : HasDerivAt (fun s : ℝ ↦ (s + (k : ℝ)) ^ (k - 1))
        (((k - 1 : ℕ) : ℝ) * (t + (k : ℝ)) ^ (k - 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s + (k : ℝ)) 1 t := by
        simpa using (hasDerivAt_id t).add_const (k : ℝ)
      convert hlin.pow (k - 1) using 1
      have hk2 : k - 1 - 1 = k - 2 := by omega
      rw [hk2]; ring
    have hd : HasDerivAt (fun s : ℝ ↦ -s * (s + (k : ℝ)) ^ (k - 1))
        (-(t + (k : ℝ)) ^ (k - 2) * ((k : ℝ) * (t + 1))) t := by
      have hmul := (hasDerivAt_id t).neg.mul hpow_d
      convert hmul using 1
      · ext s; rfl
      · change -(t + (k : ℝ)) ^ (k - 2) * ((k : ℝ) * (t + 1)) =
          -1 * (t + (k : ℝ)) ^ (k - 1) + -t * (((k - 1 : ℕ) : ℝ) * (t + (k : ℝ)) ^ (k - 2))
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
        have htk : (t + (k : ℝ)) ^ (k - 1) = (t + (k : ℝ)) * (t + (k : ℝ)) ^ (k - 2) := by
          conv_lhs => arg 2; rw [← hk1]
          rw [pow_succ']
        rw [htk, hcast]; ring
    rw [hd.deriv]
    have htk_pos : 0 < t + (k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith [ht.1]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hk)
    have ht1_pos : 0 < t + 1 := by linarith [ht.1]
    have hp_pos : 0 < (t + (k : ℝ)) ^ (k - 2) * ((k : ℝ) * (t + 1)) := by positivity
    linarith
  have hw_mem : w ∈ Icc (-1) 0 := ⟨le_trans ha hw_lo.le, le_trans hw_hi.le hb⟩
  exact ⟨hanti hw_mem ⟨le_trans ha hab.le, hb⟩ hw_hi, hanti ⟨ha, le_trans hab.le hb⟩ hw_mem hw_lo⟩

/-- Rational enclosure $1.420 < \alpha_{\mathrm{N}}(3) < 1.422$. -/
theorem alphaN_three_bounds : (1420 / 1000 : ℝ) < alphaN 3 ∧ alphaN 3 < (1422 / 1000 : ℝ) := by
  have hlo : ((3 : ℕ) : ℝ) < -(-893 / 5000 : ℝ) * Real.exp (((3 : ℕ) : ℝ) + (-893 / 5000)) := by
    have he1 := Real.sum_le_exp_of_nonneg (x := (14107 / 15000 : ℝ)) (by norm_num) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at he1
    have he3 : Real.exp (((3 : ℕ) : ℝ) + (-893 / 5000)) = (Real.exp (14107 / 15000)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hp : (256117 / 100000 : ℝ) ^ 3 ≤ (Real.exp (14107 / 15000)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [he3]; norm_num at hp ⊢; linarith
  have hhi : -(-357 / 2000 : ℝ) * Real.exp (((3 : ℕ) : ℝ) + (-357 / 2000)) < ((3 : ℕ) : ℝ) := by
    have hb := Real.exp_bound' (x := (1881 / 2000 : ℝ)) (by norm_num) (by norm_num)
      (n := 8) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have he3 : Real.exp (((3 : ℕ) : ℝ) + (-357 / 2000)) = (Real.exp (1881 / 2000)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hp : (Real.exp (1881 / 2000)) ^ 3 ≤ (256127 / 100000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 3
    rw [he3]; norm_num at hp ⊢; linarith
  obtain ⟨h1, h2⟩ := alphaN_enclosure_of_exp (k := 3) (by omega)
    (a := -893 / 5000) (b := -357 / 2000) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Rational enclosure $4.779 < \alpha_{\mathrm{N}}(4) < 4.781$. -/
theorem alphaN_four_bounds : (4779 / 1000 : ℝ) < alphaN 4 ∧ alphaN 4 < (4781 / 1000 : ℝ) := by
  have hlo : ((4 : ℕ) : ℝ) < -(-1983 / 25000 : ℝ) * Real.exp (((4 : ℕ) : ℝ) + (-1983 / 25000)) := by
    have he1 := Real.sum_le_exp_of_nonneg (x := (98017 / 100000 : ℝ)) (by norm_num) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at he1
    have he4 : Real.exp (((4 : ℕ) : ℝ) + (-1983 / 25000)) = (Real.exp (98017 / 100000)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hp : (266490 / 100000 : ℝ) ^ 4 ≤ (Real.exp (98017 / 100000)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    rw [he4]; norm_num at hp ⊢; linarith
  have hhi : -(-793 / 10000 : ℝ) * Real.exp (((4 : ℕ) : ℝ) + (-793 / 10000)) < ((4 : ℕ) : ℝ) := by
    have hb := Real.exp_bound' (x := (39207 / 40000 : ℝ)) (by norm_num) (by norm_num)
      (n := 8) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have he4 : Real.exp (((4 : ℕ) : ℝ) + (-793 / 10000)) = (Real.exp (39207 / 40000)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hp : (Real.exp (39207 / 40000)) ^ 4 ≤ (266493 / 100000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    rw [he4]; norm_num at hp ⊢; linarith
  obtain ⟨h1, h2⟩ := alphaN_enclosure_of_exp (k := 4) (by omega)
    (a := -1983 / 25000) (b := -793 / 10000) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Rational enclosure $21.197 < \alpha_{\mathrm{N}}(5) < 21.204$. -/
theorem alphaN_five_bounds : (21197 / 1000 : ℝ) < alphaN 5 ∧ alphaN 5 < (21204 / 1000 : ℝ) := by
  have hlo : ((5 : ℕ) : ℝ) <
      -(-3489 / 100000 : ℝ) * Real.exp (((5 : ℕ) : ℝ) + (-3489 / 100000)) := by
    have he1 := Real.sum_le_exp_of_nonneg (x := (496511 / 500000 : ℝ)) (by norm_num) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at he1
    have he5 : Real.exp (((5 : ℕ) : ℝ) + (-3489 / 100000)) = (Real.exp (496511 / 500000)) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hp : (269937 / 100000 : ℝ) ^ 5 ≤ (Real.exp (496511 / 500000)) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 5
    rw [he5]; norm_num at hp ⊢; linarith
  have hhi : -(-109 / 3125 : ℝ) * Real.exp (((5 : ℕ) : ℝ) + (-109 / 3125)) < ((5 : ℕ) : ℝ) := by
    have hb := Real.exp_bound' (x := (15516 / 15625 : ℝ)) (by norm_num) (by norm_num)
      (n := 8) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have he5 : Real.exp (((5 : ℕ) : ℝ) + (-109 / 3125)) = (Real.exp (15516 / 15625)) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hp : (Real.exp (15516 / 15625)) ^ 5 ≤ (269939 / 100000 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 5
    rw [he5]; norm_num at hp ⊢; linarith
  obtain ⟨h1, h2⟩ := alphaN_enclosure_of_exp (k := 5) (by omega)
    (a := -3489 / 100000) (b := -109 / 3125) (by norm_num) (by norm_num) (by norm_num) hlo hhi
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

/-! ### Part 2: Einstein specific-heat function bound -/

/-- The Einstein specific-heat function $f_{\mathrm{E}}(x) = x^2 e^x / (e^x - 1)^2$. -/
def einsteinFunction (x : ℝ) : ℝ :=
  x ^ 2 * Real.exp x / (Real.exp x - 1) ^ 2

/-- Definitional unfolding of `einsteinFunction`. -/
theorem einsteinFunction_def (x : ℝ) :
    einsteinFunction x = x ^ 2 * Real.exp x / (Real.exp x - 1) ^ 2 :=
  rfl

/-- For every $x > 0$, `einsteinFunction x > 0`. -/
theorem einsteinFunction_pos {x : ℝ} (hx : 0 < x) : 0 < einsteinFunction x := by
  rw [einsteinFunction_def]
  have he : 0 < Real.exp x - 1 := by linarith [Real.one_lt_exp_iff.mpr hx]
  positivity

/-- The auxiliary function $g(x) = x + 2 + (x + 4) x^2 + e^x (x^3 - 4 x^2 + x - 2)$ whose unique
positive root determines the optimal constant $\alpha_{\mathrm{E}}$ in the Einstein function
bound. -/
def einsteinAuxPoly (x : ℝ) : ℝ :=
  x + 2 + (x + 4) * x ^ 2 + Real.exp x * (x ^ 3 - 4 * x ^ 2 + x - 2)

/-- Definitional unfolding of `einsteinAuxPoly`. -/
theorem einsteinAuxPoly_def (x : ℝ) :
    einsteinAuxPoly x = x + 2 + (x + 4) * x ^ 2 + Real.exp x * (x ^ 3 - 4 * x ^ 2 + x - 2) :=
  rfl

private def einsteinAuxD1 (x : ℝ) : ℝ :=
  3 * x ^ 2 + 8 * x + 1 + Real.exp x * (x ^ 3 - x ^ 2 - 7 * x - 1)

private def einsteinAuxD2 (x : ℝ) : ℝ :=
  6 * x + 8 + Real.exp x * (x ^ 3 + 2 * x ^ 2 - 9 * x - 8)

private def einsteinAuxD3 (x : ℝ) : ℝ :=
  6 + Real.exp x * (x ^ 3 + 5 * x ^ 2 - 5 * x - 17)

private def einsteinAuxD4 (x : ℝ) : ℝ :=
  Real.exp x * (x ^ 3 + 8 * x ^ 2 + 5 * x - 22)

private lemma hasDerivAt_poly3 (a b c d x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t ^ 3 + b * t ^ 2 + c * t + d)
      (3 * a * x ^ 2 + 2 * b * x + c) x := by
  have h3 : HasDerivAt (fun t : ℝ ↦ a * t ^ 3) (a * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul a
  have h2 : HasDerivAt (fun t : ℝ ↦ b * t ^ 2) (b * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul b
  have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  convert ((h3.add h2).add h1).add (hasDerivAt_const x d) using 1
  ring

private lemma hasDerivAt_poly_mul_exp (a b c d x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp t * (a * t ^ 3 + b * t ^ 2 + c * t + d))
      (Real.exp x * (a * x ^ 3 + (b + 3 * a) * x ^ 2 + (c + 2 * b) * x + (d + c))) x := by
  convert (Real.hasDerivAt_exp x).mul (hasDerivAt_poly3 a b c d x) using 1
  ring

private lemma hasDerivAt_einsteinAuxPoly (x : ℝ) :
    HasDerivAt einsteinAuxPoly (einsteinAuxD1 x) x := by
  have hpoly := hasDerivAt_poly3 1 4 1 2 x
  have hexp := hasDerivAt_poly_mul_exp 1 (-4) 1 (-2) x
  convert hpoly.add hexp using 1
  · ext t; simp only [einsteinAuxPoly_def, Pi.add_apply]; ring
  · simp only [einsteinAuxD1]; ring

private lemma hasDerivAt_einsteinAuxD1 (x : ℝ) :
    HasDerivAt einsteinAuxD1 (einsteinAuxD2 x) x := by
  have hpoly := hasDerivAt_poly3 0 3 8 1 x
  have hexp := hasDerivAt_poly_mul_exp 1 (-1) (-7) (-1) x
  convert hpoly.add hexp using 1
  · ext t; simp only [einsteinAuxD1, Pi.add_apply]; ring
  · simp only [einsteinAuxD2]; ring

private lemma hasDerivAt_einsteinAuxD2 (x : ℝ) :
    HasDerivAt einsteinAuxD2 (einsteinAuxD3 x) x := by
  have hpoly := hasDerivAt_poly3 0 0 6 8 x
  have hexp := hasDerivAt_poly_mul_exp 1 2 (-9) (-8) x
  convert hpoly.add hexp using 1
  · ext t; simp only [einsteinAuxD2, Pi.add_apply]; ring
  · simp only [einsteinAuxD3]; ring

private lemma hasDerivAt_einsteinAuxD3 (x : ℝ) :
    HasDerivAt einsteinAuxD3 (einsteinAuxD4 x) x := by
  have hexp := hasDerivAt_poly_mul_exp 1 5 (-5) (-17) x
  convert (hasDerivAt_const x (6 : ℝ)).add hexp using 1
  · ext t; simp only [einsteinAuxD3, Pi.add_apply]; ring
  · simp only [einsteinAuxD4]; ring

private lemma existsUnique_root_of_deriv_sign {f f' : ℝ → ℝ} (c b : ℝ)
    (hc : 0 < c) (hcb : c < b)
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_deriv : ∀ x ∈ Ioi 0, HasDerivAt f (f' x) x)
    (hf0 : f 0 ≤ 0)
    (hneg : ∀ x ∈ Ioo 0 c, f' x < 0)
    (hpos : ∀ x ∈ Ioi c, 0 < f' x)
    (hfb : 0 < f b) :
    (∃ s : ℝ, 0 < s ∧ f s = 0 ∧ s < b ∧
      (∀ x ∈ Ioo 0 s, f x < 0) ∧ (∀ x ∈ Ioi s, 0 < f x)) ∧
    (∀ x y : ℝ, 0 < x → f x = 0 → 0 < y → f y = 0 → x = y) := by
  have hanti : StrictAntiOn f (Icc 0 c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 c)
      (hf_cont.mono Icc_subset_Ici_self) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hf_deriv x hx.1).deriv]
    exact hneg x hx
  have hmono : StrictMonoOn f (Ici c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici c)
      (hf_cont.mono ((Ici_subset_Ioi.mpr hc).trans Ioi_subset_Ici_self)) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hf_deriv x (lt_trans hc hx)).deriv]
    exact hpos x hx
  have hfc : f c < 0 := lt_of_lt_of_le (hanti ⟨le_rfl, hc.le⟩ ⟨hc.le, le_rfl⟩ hc) hf0
  have hmem : (0 : ℝ) ∈ Icc (f c) (f b) := ⟨hfc.le, hfb.le⟩
  obtain ⟨s, hs_mem, hfs⟩ := intermediate_value_Icc hcb.le
    (hf_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hc.le))) hmem
  have hs_gt_c : c < s := by
    refine lt_of_le_of_ne hs_mem.1 ?_
    rintro rfl
    linarith
  have hs_lt_b : s < b := by
    refine lt_of_le_of_ne hs_mem.2 ?_
    rintro rfl
    linarith
  have hs_pos : 0 < s := lt_trans hc hs_gt_c
  have hneg_s : ∀ x ∈ Ioo 0 s, f x < 0 := by
    intro x hx
    by_cases hxc : x ≤ c
    · exact lt_of_lt_of_le (hanti ⟨le_rfl, hc.le⟩ ⟨hx.1.le, hxc⟩ hx.1) hf0
    · push Not at hxc
      rw [← hfs]
      exact hmono hxc.le (le_trans hxc.le hx.2.le) hx.2
  have hpos_s : ∀ x ∈ Ioi s, 0 < f x := by
    intro x hx
    rw [← hfs]
    exact hmono hs_gt_c.le (le_trans hs_gt_c.le (mem_Ioi.mp hx).le) hx
  refine ⟨⟨s, hs_pos, hfs, hs_lt_b, hneg_s, hpos_s⟩, ?_⟩
  have huniq : ∀ z : ℝ, 0 < z → f z = 0 → z = s := by
    intro z hz fz
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hneg_s z ⟨hz, hlt⟩]
    · linarith [hpos_s z hgt]
  intro x y hx fx hy fy
  rw [huniq x hx fx, huniq y hy fy]

private lemma einsteinAuxD4_root :
    ∃ s4 : ℝ, 1 < s4 ∧ s4 < 2 ∧
      (∀ x ∈ Ioo 0 s4, einsteinAuxD4 x < 0) ∧
      (∀ x ∈ Ioi s4, 0 < einsteinAuxD4 x) := by
  let p : ℝ → ℝ := fun x ↦ x ^ 3 + 8 * x ^ 2 + 5 * x - 22
  have hp_deriv : ∀ x : ℝ, HasDerivAt p (3 * x ^ 2 + 16 * x + 5) x := by
    intro x
    convert hasDerivAt_poly3 1 8 5 (-22) x using 1
    · ext t; dsimp [p]; ring
    · ring
  have hp_cont : Continuous p := by unfold p; continuity
  have hp_mono : StrictMonoOn p (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hp_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hp_deriv x).deriv]
    have hx0 : 0 < x := mem_Ioi.mp hx
    nlinarith
  have hp1 : p 1 < 0 := by norm_num [p]
  have hp2 : 0 < p 2 := by norm_num [p]
  obtain ⟨s4, hs4_mem, hps4⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    hp_cont.continuousOn ⟨hp1.le, hp2.le⟩
  have hs4_gt : 1 < s4 := by
    refine lt_of_le_of_ne hs4_mem.1 ?_
    rintro rfl
    linarith
  have hs4_lt : s4 < 2 := by
    refine lt_of_le_of_ne hs4_mem.2 ?_
    rintro rfl
    linarith
  refine ⟨s4, hs4_gt, hs4_lt, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨hx0, hxs4⟩
    have hpx : p x < 0 := by
      rw [← hps4]
      exact hp_mono hx0.le (show (0 : ℝ) ≤ s4 by linarith) hxs4
    exact mul_neg_of_pos_of_neg (Real.exp_pos x) hpx
  · intro x hx
    have hxs4 : s4 < x := mem_Ioi.mp hx
    have hpx : 0 < p x := by
      rw [← hps4]
      exact hp_mono (show (0 : ℝ) ≤ s4 by linarith) (show (0 : ℝ) ≤ x by linarith) hxs4
    exact mul_pos (Real.exp_pos x) hpx

private lemma einsteinAux_cascade :
    (∃ xs : ℝ, 0 < xs ∧ einsteinAuxPoly xs = 0 ∧ xs < 4 ∧
      (∀ x ∈ Ioo 0 xs, einsteinAuxPoly x < 0) ∧
      (∀ x ∈ Ioi xs, 0 < einsteinAuxPoly x)) ∧
    (∀ x y : ℝ, 0 < x → einsteinAuxPoly x = 0 → 0 < y → einsteinAuxPoly y = 0 → x = y) := by
  obtain ⟨s4, hs4_gt, hs4_lt, hD4_neg, hD4_pos⟩ := einsteinAuxD4_root
  have hD3_cont : Continuous einsteinAuxD3 := by unfold einsteinAuxD3; continuity
  have hD2_cont : Continuous einsteinAuxD2 := by unfold einsteinAuxD2; continuity
  have hD1_cont : Continuous einsteinAuxD1 := by unfold einsteinAuxD1; continuity
  have hg_cont : Continuous einsteinAuxPoly := by unfold einsteinAuxPoly; continuity
  obtain ⟨⟨s3, hs3_pos, _, hs3_lt, hD3_neg, hD3_pos⟩, _⟩ :=
    existsUnique_root_of_deriv_sign s4 2 (by linarith) hs4_lt hD3_cont.continuousOn
      (fun x _ ↦ hasDerivAt_einsteinAuxD3 x) (by norm_num [einsteinAuxD3]) hD4_neg hD4_pos
      (by
        have hv : einsteinAuxD3 2 = 6 + Real.exp 2 := by norm_num [einsteinAuxD3]
        linarith [Real.exp_pos 2])
  obtain ⟨⟨s2, hs2_pos, _, hs2_lt, hD2_neg, hD2_pos⟩, _⟩ :=
    existsUnique_root_of_deriv_sign s3 3 hs3_pos (by linarith) hD2_cont.continuousOn
      (fun x _ ↦ hasDerivAt_einsteinAuxD2 x) (by norm_num [einsteinAuxD2]) hD3_neg hD3_pos
      (by
        have hv : einsteinAuxD2 3 = 26 + 10 * Real.exp 3 := by norm_num [einsteinAuxD2]; ring
        linarith [Real.exp_pos 3])
  obtain ⟨⟨s1, hs1_pos, _, hs1_lt, hD1_neg, hD1_pos⟩, _⟩ :=
    existsUnique_root_of_deriv_sign s2 4 hs2_pos (by linarith) hD1_cont.continuousOn
      (fun x _ ↦ hasDerivAt_einsteinAuxD1 x) (by norm_num [einsteinAuxD1]) hD2_neg hD2_pos
      (by
        have hv : einsteinAuxD1 4 = 81 + 19 * Real.exp 4 := by norm_num [einsteinAuxD1]; ring
        linarith [Real.exp_pos 4])
  exact existsUnique_root_of_deriv_sign s1 4 hs1_pos hs1_lt hg_cont.continuousOn
    (fun x _ ↦ hasDerivAt_einsteinAuxPoly x) (by norm_num [einsteinAuxPoly]) hD1_neg hD1_pos
    (by
      have hv : einsteinAuxPoly 4 = 134 + 2 * Real.exp 4 := by norm_num [einsteinAuxPoly]; ring
      linarith [Real.exp_pos 4])

/-- The auxiliary equation $x + 2 + (x + 4) x^2 + e^x (x^3 - 4 x^2 + x - 2) = 0$ has a unique
strictly positive root. -/
theorem existsUnique_einsteinMaxPoint :
    ∃! x : ℝ, 0 < x ∧ einsteinAuxPoly x = 0 := by
  obtain ⟨⟨xs, hxs_pos, hgxs, _, _, _⟩, huniq⟩ := einsteinAux_cascade
  exact ⟨xs, ⟨hxs_pos, hgxs⟩, fun y ⟨hy_pos, hgy⟩ ↦ huniq y xs hy_pos hgy hxs_pos hgxs⟩

/-- The unique positive root $x_*$ of `einsteinAuxPoly x = 0`, maximizing
$(x^2 + 1) x^2 e^x / (e^x - 1)^2$ on $(0, \infty)$. -/
def einsteinMaxPoint : ℝ :=
  Classical.choose existsUnique_einsteinMaxPoint.exists

/-- The positive root `einsteinMaxPoint` satisfies $0 < x_*$. -/
theorem einsteinMaxPoint_pos : 0 < einsteinMaxPoint :=
  (Classical.choose_spec existsUnique_einsteinMaxPoint.exists).1

/-- The positive root `einsteinMaxPoint` satisfies `einsteinAuxPoly einsteinMaxPoint = 0`. -/
theorem einsteinAuxPoly_einsteinMaxPoint : einsteinAuxPoly einsteinMaxPoint = 0 :=
  (Classical.choose_spec existsUnique_einsteinMaxPoint.exists).2

/-- Uniqueness of the positive root `einsteinMaxPoint`: any $x > 0$ with
`einsteinAuxPoly x = 0` equals `einsteinMaxPoint`. -/
theorem einsteinMaxPoint_unique {x : ℝ} (hx : 0 < x) (hg : einsteinAuxPoly x = 0) :
    x = einsteinMaxPoint :=
  existsUnique_einsteinMaxPoint.unique ⟨hx, hg⟩
    ⟨einsteinMaxPoint_pos, einsteinAuxPoly_einsteinMaxPoint⟩

/-- For every $x \in (0, x_*)$, `einsteinAuxPoly x < 0`. -/
theorem einsteinAuxPoly_neg_of_lt {x : ℝ} (hx0 : 0 < x) (hx : x < einsteinMaxPoint) :
    einsteinAuxPoly x < 0 := by
  obtain ⟨xs, hxs_pos, hgxs, _, hg_neg, _⟩ := einsteinAux_cascade.1
  have hxs_eq : xs = einsteinMaxPoint := einsteinMaxPoint_unique hxs_pos hgxs
  exact hg_neg x ⟨hx0, hxs_eq ▸ hx⟩

/-- For every $x > x_*$, `0 < einsteinAuxPoly x`. -/
theorem einsteinAuxPoly_pos_of_gt {x : ℝ} (hx : einsteinMaxPoint < x) :
    0 < einsteinAuxPoly x := by
  obtain ⟨xs, hxs_pos, hgxs, _, _, hg_pos⟩ := einsteinAux_cascade.1
  have hxs_eq : xs = einsteinMaxPoint := einsteinMaxPoint_unique hxs_pos hgxs
  exact hg_pos x (hxs_eq ▸ hx)

/-- Lower localization bound $3 < x_*$ for the positive maximizer `einsteinMaxPoint`. -/
theorem three_lt_einsteinMaxPoint : 3 < einsteinMaxPoint := by
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have he3 : (125 / 8 : ℝ) ≤ Real.exp 3 := by
    have heq : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : (5 / 2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) he1 3
    norm_num at hpow
    linarith
  have hg3 : einsteinAuxPoly 3 < 0 := by
    have hv : einsteinAuxPoly 3 = 68 - 8 * Real.exp 3 := by
      norm_num [einsteinAuxPoly]
      ring
    linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hzero := einsteinAuxPoly_einsteinMaxPoint
    rw [heq] at hzero
    linarith
  · linarith [einsteinAuxPoly_pos_of_gt hlt]

/-- Upper localization bound $x_* < 4$ for the positive maximizer `einsteinMaxPoint`. -/
theorem einsteinMaxPoint_lt_four : einsteinMaxPoint < 4 := by
  have hg4 : 0 < einsteinAuxPoly 4 := by
    have hv : einsteinAuxPoly 4 = 134 + 2 * Real.exp 4 := by
      norm_num [einsteinAuxPoly]
      ring
    linarith [Real.exp_pos 4]
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hzero := einsteinAuxPoly_einsteinMaxPoint
    rw [← heq] at hzero
    linarith
  · linarith [einsteinAuxPoly_neg_of_lt (by norm_num) hlt]

/-- The optimal constant $\alpha_{\mathrm{E}} = (x_*^2 + 1) x_*^2 e^{x_*} / (e^{x_*} - 1)^2$
in the global upper bound on the Einstein function. -/
def alphaE : ℝ :=
  (einsteinMaxPoint ^ 2 + 1) * einsteinFunction einsteinMaxPoint

/-- Definitional unfolding of `alphaE`. -/
theorem alphaE_def :
    alphaE = (einsteinMaxPoint ^ 2 + 1) * einsteinFunction einsteinMaxPoint :=
  rfl

/-- The optimal Einstein bound constant `alphaE` is strictly positive. -/
theorem alphaE_pos : 0 < alphaE := by
  rw [alphaE_def]
  exact mul_pos (by positivity) (einsteinFunction_pos einsteinMaxPoint_pos)

private lemma hasDerivAt_einsteinScaled {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) * einsteinFunction t)
      (-x * Real.exp x * einsteinAuxPoly x / (Real.exp x - 1) ^ 3) x := by
  have hexp_ne : Real.exp x - 1 ≠ 0 := by
    intro h
    exact hx (Real.exp_injective (by simpa [sub_eq_zero] using h))
  have hnum : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) * t ^ 2 * Real.exp t)
      ((4 * x ^ 3 + 2 * x) * Real.exp x + (x ^ 2 + 1) * x ^ 2 * Real.exp x) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) * t ^ 2) (4 * x ^ 3 + 2 * x) x := by
      have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
        simpa using hasDerivAt_pow 4 x
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert h4.add h2 using 1
      ext t; simp only [Pi.add_apply]; ring
    exact hp.mul (Real.hasDerivAt_exp x)
  have hden : HasDerivAt (fun t : ℝ ↦ (Real.exp t - 1) ^ 2)
      (2 * (Real.exp x - 1) * Real.exp x) x := by
    have he1 : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1) (Real.exp x) x := by
      convert (Real.hasDerivAt_exp x).sub (hasDerivAt_const x (1 : ℝ)) using 1
      ring
    convert he1.pow 2 using 1
    ring
  have hdiv := hnum.div hden (pow_ne_zero 2 hexp_ne)
  convert hdiv using 1
  · ext t
    simp only [einsteinFunction_def, Pi.div_apply]
    ring
  · simp only [einsteinAuxPoly_def]
    field_simp [hexp_ne]
    ring

/-- Strict global upper bound on the Einstein specific-heat function: for every $x > 0$ with
$x \ne x_*$, $x^2 e^x / (e^x - 1)^2 < \alpha_{\mathrm{E}} / (x^2 + 1)$. -/
theorem einstein_function_lt_of_ne {x : ℝ} (hx : 0 < x) (hne : x ≠ einsteinMaxPoint) :
    einsteinFunction x < alphaE / (x ^ 2 + 1) := by
  set H : ℝ → ℝ := fun t ↦ (t ^ 2 + 1) * einsteinFunction t
  set xs : ℝ := einsteinMaxPoint
  have hxs_pos : 0 < xs := einsteinMaxPoint_pos
  have hH_cont : ContinuousOn H (Ioi 0) := by
    refine ((continuous_pow 2).add continuous_const).continuousOn.mul ?_
    refine ((continuous_pow 2).mul Real.continuous_exp).continuousOn.div
      ((Real.continuous_exp.sub continuous_const).pow 2).continuousOn fun t ht ↦ ?_
    have : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    positivity
  have hH_mono : StrictMonoOn H (Ioc 0 xs) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 xs)
      (hH_cont.mono Ioc_subset_Ioi_self) fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    rw [(hasDerivAt_einsteinScaled ht.1.ne').deriv]
    have hg_neg : einsteinAuxPoly t < 0 := einsteinAuxPoly_neg_of_lt ht.1 ht.2
    have hden : 0 < (Real.exp t - 1) ^ 3 := by
      have : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht.1]
      positivity
    have hnum : 0 < -t * Real.exp t * einsteinAuxPoly t := by
      have hneg_prod : t * Real.exp t * einsteinAuxPoly t < 0 :=
        mul_neg_of_pos_of_neg (mul_pos ht.1 (Real.exp_pos t)) hg_neg
      linarith
    exact div_pos hnum hden
  have hH_anti : StrictAntiOn H (Ici xs) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici xs)
      (hH_cont.mono (Ici_subset_Ioi.mpr hxs_pos)) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 < t := lt_trans hxs_pos ht
    rw [(hasDerivAt_einsteinScaled ht0.ne').deriv]
    have hg_pos : 0 < einsteinAuxPoly t := einsteinAuxPoly_pos_of_gt ht
    have hden : 0 < (Real.exp t - 1) ^ 3 := by
      have : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht0]
      positivity
    have hnum : -t * Real.exp t * einsteinAuxPoly t < 0 := by
      have hpos_prod : 0 < t * Real.exp t * einsteinAuxPoly t :=
        mul_pos (mul_pos ht0 (Real.exp_pos t)) hg_pos
      linarith
    exact div_neg_of_neg_of_pos hnum hden
  have hH_lt : H x < alphaE := by
    rw [alphaE_def]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hH_mono ⟨hx, hlt.le⟩ ⟨hxs_pos, le_rfl⟩ hlt
    · exact hH_anti le_rfl hgt.le hgt
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- Equality holds in the Einstein function bound at $x = x_*$:
$f_{\mathrm{E}}(x_*) = \alpha_{\mathrm{E}} / (x_*^2 + 1)$. -/
theorem einstein_function_eq_at_maxPoint :
    einsteinFunction einsteinMaxPoint = alphaE / (einsteinMaxPoint ^ 2 + 1) := by
  rw [alphaE_def]
  have hpos : 0 < einsteinMaxPoint ^ 2 + 1 := by positivity
  field_simp [hpos.ne']

/-- Global upper bound on the Einstein specific-heat function: for every $x > 0$,
$x^2 e^x / (e^x - 1)^2 \le \alpha_{\mathrm{E}} / (x^2 + 1)$. -/
theorem einstein_function_bound {x : ℝ} (hx : 0 < x) :
    einsteinFunction x ≤ alphaE / (x ^ 2 + 1) := by
  by_cases hne : x = einsteinMaxPoint
  · rw [hne]
    exact einstein_function_eq_at_maxPoint.le
  · exact (einstein_function_lt_of_ne hx hne).le

/-- Rational identity expressing $\alpha_{\mathrm{E}}$ purely as a rational function of
$x_* = \mathrm{einsteinMaxPoint}$ via $g(x_*) = 0$. -/
theorem alphaE_eq_rational_maxPoint :
    alphaE =
      (15 * einsteinMaxPoint ^ 2 - einsteinMaxPoint ^ 4) / 4 +
        1 / (einsteinMaxPoint ^ 2 + 1) := by
  set x : ℝ := einsteinMaxPoint
  have hx_pos : 0 < x := einsteinMaxPoint_pos
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx2_ne : x ^ 2 + 1 ≠ 0 := by positivity
  have hg := einsteinAuxPoly_einsteinMaxPoint
  rw [einsteinAuxPoly_def] at hg
  set p : ℝ := -(x + 2 + (x + 4) * x ^ 2)
  set q : ℝ := x ^ 3 - 4 * x ^ 2 + x - 2
  have hden_ne : q ≠ 0 := by
    intro h0
    have hpos_poly : 0 < x + 2 + (x + 4) * x ^ 2 := by positivity
    change x + 2 + (x + 4) * x ^ 2 + Real.exp x * q = 0 at hg
    rw [h0, mul_zero, add_zero] at hg
    linarith
  have hexp_eq : Real.exp x = p / q := by
    rw [eq_div_iff hden_ne]
    dsimp only [p, q]
    linarith
  have hexp_sub : Real.exp x - 1 = (-2 * x * (x ^ 2 + 1)) / q := by
    rw [hexp_eq, div_sub_one hden_ne]
    congr 1
    dsimp only [p, q]
    ring
  rw [alphaE_def, einsteinFunction_def]
  change (x ^ 2 + 1) * (x ^ 2 * Real.exp x / (Real.exp x - 1) ^ 2) =
    (15 * x ^ 2 - x ^ 4) / 4 + 1 / (x ^ 2 + 1)
  rw [hexp_sub, hexp_eq]
  field_simp [hden_ne, hx_ne, hx2_ne]
  dsimp only [p, q]
  ring

/-- Rational enclosure $5.22 < \alpha_{\mathrm{E}} < 5.24$ confirming
$\alpha_{\mathrm{E}} \simeq 5.23$. -/
theorem alphaE_bounds : (522 / 100 : ℝ) < alphaE ∧ alphaE < (524 / 100 : ℝ) := by
  have hx_lo : (7339 / 2000 : ℝ) < einsteinMaxPoint := by
    have he1 := Real.sum_le_exp_of_nonneg (x := (7339 / 8000 : ℝ)) (by norm_num) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at he1
    have he4 : Real.exp (7339 / 2000) = (Real.exp (7339 / 8000)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hp : (250269 / 100000 : ℝ) ^ 4 ≤ (Real.exp (7339 / 8000)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hg_neg : einsteinAuxPoly (7339 / 2000) < 0 := by
      rw [einsteinAuxPoly_def, he4]
      norm_num at hp ⊢
      linarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hz := einsteinAuxPoly_einsteinMaxPoint; rw [heq] at hz; linarith
    · linarith [einsteinAuxPoly_pos_of_gt hlt]
  have hx_hi : einsteinMaxPoint < (367 / 100 : ℝ) := by
    have hb := Real.exp_bound' (x := (367 / 400 : ℝ)) (by norm_num) (by norm_num)
      (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    have he4 : Real.exp (367 / 100) = (Real.exp (367 / 400)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hp : (Real.exp (367 / 400)) ^ 4 ≤ (25031 / 10000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    have hg_pos : 0 < einsteinAuxPoly (367 / 100) := by
      rw [einsteinAuxPoly_def, he4]
      norm_num at hp ⊢
      linarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hz := einsteinAuxPoly_einsteinMaxPoint; rw [← heq] at hz; linarith
    · linarith [einsteinAuxPoly_neg_of_lt (by norm_num) hlt]
  rw [alphaE_eq_rational_maxPoint]
  set u : ℝ := einsteinMaxPoint ^ 2
  have hu2 : einsteinMaxPoint ^ 4 = u ^ 2 := by dsimp only [u]; ring
  rw [hu2]
  have hu_lo : (53860921 / 4000000 : ℝ) < u := by
    have hsq : (7339 / 2000 : ℝ) ^ 2 < einsteinMaxPoint ^ 2 :=
      pow_lt_pow_left₀ hx_lo (by norm_num) (by omega)
    norm_num at hsq
    exact hsq
  have hu_hi : u < (134689 / 10000 : ℝ) := by
    have hsq : einsteinMaxPoint ^ 2 < (367 / 100 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hx_hi einsteinMaxPoint_pos.le (by omega)
    norm_num at hsq
    exact hsq
  have hinv_lo : (10000 / 144689 : ℝ) < 1 / (u + 1) := by
    have h := one_div_lt_one_div_of_lt (by positivity) (show u + 1 < 144689 / 10000 by linarith)
    norm_num at h
    simpa [one_div] using h
  have hinv_hi : 1 / (u + 1) < (4000000 / 57860921 : ℝ) := by
    have h := one_div_lt_one_div_of_lt (by norm_num)
      (show (57860921 / 4000000 : ℝ) < u + 1 by linarith)
    norm_num at h
    simpa [one_div] using h
  have hq_lo : 0 < (134689 / 10000 - u) * (u + 134689 / 10000 - 15) :=
    mul_pos (by linarith) (by linarith)
  have hq_hi : 0 < (u - 53860921 / 4000000) * (u + 53860921 / 4000000 - 15) :=
    mul_pos (by linarith) (by linarith)
  have hpoly_lo : (15 * (134689 / 10000 : ℝ) - (134689 / 10000 : ℝ) ^ 2) / 4 <
      (15 * u - u ^ 2) / 4 := by
    have hid : (15 * u - u ^ 2) - (15 * (134689 / 10000 : ℝ) - (134689 / 10000 : ℝ) ^ 2) =
        (134689 / 10000 - u) * (u + 134689 / 10000 - 15) := by ring
    linarith
  have hpoly_hi : (15 * u - u ^ 2) / 4 <
      (15 * (53860921 / 4000000 : ℝ) - (53860921 / 4000000 : ℝ) ^ 2) / 4 := by
    have hid : (15 * (53860921 / 4000000 : ℝ) - (53860921 / 4000000 : ℝ) ^ 2) -
        (15 * u - u ^ 2) =
        (u - 53860921 / 4000000) * (u + 53860921 / 4000000 - 15) := by ring
    linarith
  norm_num at hpoly_lo hpoly_hi
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2407_17919
