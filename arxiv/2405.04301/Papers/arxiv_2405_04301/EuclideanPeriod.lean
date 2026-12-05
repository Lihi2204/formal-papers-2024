module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haizhong Li, Yao Wan, "Classification of
   solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane",
   arXiv:2405.04301, https://arxiv.org/abs/2405.04301, DOI: https://doi.org/10.1063/5.0264813.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euclidean Limiting Period Functions and Boundary Asymptotics

Limiting period functions $\hat{\Theta}_p$, $\hat{\Theta}_{p,q}$ and rescaled period kernels
$\hat{J}_p$, $\hat{J}_{p,q}$ for the isotropic horospherical $p$-Minkowski and $q$-weighted
$p$-Minkowski problems in $\mathbb{H}^2$ (`arXiv:2405.04301v1`), together with positivity,
integrability, change-of-variables representations on $[-1, 1]$, continuity on $(1, \infty)$, and
boundary limits as $r \to 1^+$ and $r \to +\infty$ (Propositions 4.5 and 6.10) under standard Lean
axioms.

## Main declarations

* `hatRadicandP`, `hatThetaP`, `hatJP`, `hatRadicandPQ`, `hatThetaPQ`, `hatJPQ`: Euclidean
  limiting period radicands, half-period functions, and rescaled kernels, with `_def` equations
  and `q = 1` specialization identities `hatRadicandPQ_one_eq_hatRadicandP`, `hatThetaPQ_one`,
  `hatJPQ_one`.
* `hatRadicandPQ_pos`, `hatRadicandP_pos`, `hatJPQ_pos`, `hatJP_pos`,
  `intervalIntegrable_inv_sqrt_hatRadicandPQ`, `intervalIntegrable_inv_sqrt_hatRadicandP`,
  `intervalIntegrable_inv_sqrt_hatJPQ`, `intervalIntegrable_inv_sqrt_hatJP`,
  `hatThetaPQ_eq_integral_hatJPQ`, `hatThetaP_eq_integral_hatJP`: positivity, integrability,
  and change-of-variables representations on $[-1, 1]$.
* `continuousOn_hatThetaPQ`, `tendsto_hatThetaPQ_atTop`, `tendsto_hatThetaPQ_nhdsGT_one`,
  `prop_6_10`, `continuousOn_hatThetaP`, `tendsto_hatThetaP_atTop`,
  `tendsto_hatThetaP_nhdsGT_one`, `prop_4_5`: continuity on $(1, \infty)$ and limits at
  $1^+$ and $+\infty$.

## Source correspondence

* `main.tex` (`arXiv:2405.04301v1`) — $\hat{\Theta}_p$, $\hat{J}_p$
  (lines 674–685), `\label{Prop4.5}` (`prop_4_5`, Eqs. (4.6)–(4.7)), $\hat{\Theta}_{p,q}$,
  $\hat{J}_{p,q}$ (lines 1091–1104), `\label{Prop6.10}` (`prop_6_10`, Eqs. (6.19)–(6.20)).

## Formalization Notes

None in this module (Proposition 6.11 and its kernel-derivative counterexample are formalized in
`AndrewsMonotonicity.lean`).
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology Interval

namespace Papers.arxiv_2405_04301

/-! ### Section 1: Definitions, `q = 1` Specialization, Positivity, and Integrability -/

/-- Radicand inside the Euclidean limiting period integral $\hat{\Theta}_p(r)$. -/
noncomputable def hatRadicandP (p r s : ℝ) : ℝ :=
  (s ^ (2 * p) - 1) / (r ^ (2 * p) - 1) * (r ^ 2 - 1) - (s ^ 2 - 1)

/-- Unfolding equation for `hatRadicandP`. -/
theorem hatRadicandP_def (p r s : ℝ) :
    hatRadicandP p r s = (s ^ (2 * p) - 1) / (r ^ (2 * p) - 1) * (r ^ 2 - 1) - (s ^ 2 - 1) := rfl

/-- Euclidean limiting period function $\hat{\Theta}_p(r)$ for the horospherical $p$-Minkowski
problem. -/
noncomputable def hatThetaP (p r : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..r, (Real.sqrt (hatRadicandP p r s))⁻¹

/-- Unfolding equation for `hatThetaP`. -/
theorem hatThetaP_def (p r : ℝ) :
    hatThetaP p r = ∫ s in (1 : ℝ)..r, (Real.sqrt (hatRadicandP p r s))⁻¹ := rfl

/-- Rescaled period kernel $\hat{J}_p(r, z)$ in the $s^\beta = x$ parametrization with
$\beta = (4 - 2p) / 3$. -/
noncomputable def hatJP (p r z : ℝ) : ℝ :=
  let β := (4 - 2 * p) / 3
  let x := (r ^ β - 1) / 2 * z + (r ^ β + 1) / 2
  4 * β ^ 2 / (r ^ β - 1) ^ 2 *
    ((r ^ 2 - r ^ (2 * p)) / (1 - r ^ (2 * p)) * x ^ (2 * (β - 1) / β) - x ^ 2 -
      (r ^ 2 - 1) / (1 - r ^ (2 * p)) * x ^ (2 * (β - 1 + p) / β))

/-- Unfolding equation for `hatJP`. -/
theorem hatJP_def (p r z : ℝ) :
    hatJP p r z =
      let β := (4 - 2 * p) / 3
      let x := (r ^ β - 1) / 2 * z + (r ^ β + 1) / 2
      4 * β ^ 2 / (r ^ β - 1) ^ 2 *
        ((r ^ 2 - r ^ (2 * p)) / (1 - r ^ (2 * p)) * x ^ (2 * (β - 1) / β) - x ^ 2 -
          (r ^ 2 - 1) / (1 - r ^ (2 * p)) * x ^ (2 * (β - 1 + p) / β)) := rfl

/-- Radicand inside the Euclidean limiting period integral $\hat{\Theta}_{p,q}(r)$. -/
noncomputable def hatRadicandPQ (p q r s : ℝ) : ℝ :=
  ((1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
    (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p))) ^ (1 / q) - s ^ 2

/-- Unfolding equation for `hatRadicandPQ`. -/
theorem hatRadicandPQ_def (p q r s : ℝ) :
    hatRadicandPQ p q r s =
      ((1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
        (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p))) ^ (1 / q) - s ^ 2 := rfl

/-- Euclidean limiting period function $\hat{\Theta}_{p,q}(r)$ for the horospherical
$(p, q)$-Minkowski problem. -/
noncomputable def hatThetaPQ (p q r : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..r, (Real.sqrt (hatRadicandPQ p q r s))⁻¹

/-- Unfolding equation for `hatThetaPQ`. -/
theorem hatThetaPQ_def (p q r : ℝ) :
    hatThetaPQ p q r = ∫ s in (1 : ℝ)..r, (Real.sqrt (hatRadicandPQ p q r s))⁻¹ := rfl

/-- Rescaled period kernel $\hat{J}_{p,q}(r, z)$ in the $s^\beta = x$ parametrization with
$\beta = (4q - 2p) / 3$. -/
noncomputable def hatJPQ (p q r z : ℝ) : ℝ :=
  let β := (4 * q - 2 * p) / 3
  let x := (r ^ β - 1) / 2 * z + (r ^ β + 1) / 2
  4 * β ^ 2 / (r ^ β - 1) ^ 2 *
    (x ^ (2 * (β - 1) / β) *
      ((r ^ (2 * q) - r ^ (2 * p)) / (1 - r ^ (2 * p)) +
        (1 - r ^ (2 * q)) / (1 - r ^ (2 * p)) * x ^ (2 * p / β)) ^ (1 / q) - x ^ 2)

/-- Unfolding equation for `hatJPQ`. -/
theorem hatJPQ_def (p q r z : ℝ) :
    hatJPQ p q r z =
      let β := (4 * q - 2 * p) / 3
      let x := (r ^ β - 1) / 2 * z + (r ^ β + 1) / 2
      4 * β ^ 2 / (r ^ β - 1) ^ 2 *
        (x ^ (2 * (β - 1) / β) *
          ((r ^ (2 * q) - r ^ (2 * p)) / (1 - r ^ (2 * p)) +
            (1 - r ^ (2 * q)) / (1 - r ^ (2 * p)) * x ^ (2 * p / β)) ^ (1 / q) - x ^ 2) := rfl

private lemma one_sub_rpow_ne_zero {a r : ℝ} (ha : a ≠ 0) (hr : 1 < r) : 1 - r ^ a ≠ 0 := by
  intro h
  have h1 : r ^ a = 1 := by linarith
  linarith [Real.rpow_left_injOn ha (zero_lt_one.trans hr).le zero_le_one (by simpa using h1)]

private lemma hatRadicandPQ_one_of_ne {p r : ℝ} (hp : p ≠ 0) (hr : 1 < r) (s : ℝ) :
    hatRadicandPQ p 1 r s = hatRadicandP p r s := by
  have h1 : 1 - r ^ (2 * p) ≠ 0 := one_sub_rpow_ne_zero (mul_ne_zero two_ne_zero hp) hr
  have h2 : r ^ (2 * p) - 1 ≠ 0 := fun h ↦ h1 (by linarith)
  rw [hatRadicandPQ_def, hatRadicandP_def, mul_one, div_one, Real.rpow_one,
    ← Real.rpow_natCast r 2]
  push_cast
  calc (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 : ℝ) +
        (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) - s ^ 2
      = ((s ^ (2 * p) - 1) * (r ^ (2 : ℝ) - 1)) / (r ^ (2 * p) - 1) - (s ^ 2 - 1) := by
        field_simp [h1, h2]; ring
    _ = (s ^ (2 * p) - 1) / (r ^ (2 * p) - 1) * (r ^ (2 : ℝ) - 1) - (s ^ 2 - 1) := by ring

/-- At $q = 1$, `hatRadicandPQ p 1 r s` equals `hatRadicandP p r s` whenever $p \le -1$ and
$1 < r$. -/
theorem hatRadicandPQ_one_eq_hatRadicandP {p r : ℝ} (hp : p ≤ -1) (hr : 1 < r) (s : ℝ) :
    hatRadicandPQ p 1 r s = hatRadicandP p r s :=
  hatRadicandPQ_one_of_ne (by linarith) hr s

/-- Specialization `hatThetaPQ p 1 r = hatThetaP p r` for $p \le -1$ and $1 < r$. -/
theorem hatThetaPQ_one {p r : ℝ} (hp : p ≤ -1) (hr : 1 < r) :
    hatThetaPQ p 1 r = hatThetaP p r := by
  rw [hatThetaPQ_def, hatThetaP_def]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [hatRadicandPQ_one_eq_hatRadicandP hp hr s]

private lemma midX_pos {β r z : ℝ} (hr : 0 < r) (hz : z ∈ Icc (-1 : ℝ) 1) :
    0 < (r ^ β - 1) / 2 * z + (r ^ β + 1) / 2 := by
  have hrβ : 0 < r ^ β := Real.rpow_pos_of_pos hr β
  rw [show (r ^ β - 1) / 2 * z + (r ^ β + 1) / 2 = (1 - z) / 2 * 1 + (1 + z) / 2 * r ^ β by ring]
  rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
  · linarith
  · linarith [hz.2, mul_pos (by linarith : 0 < (1 + z) / 2) hrβ]

private lemma hatJPQ_one_of_neg {p r z : ℝ} (hp : p < 0) (hr : 1 < r) (hz : z ∈ Icc (-1 : ℝ) 1) :
    hatJPQ p 1 r z = hatJP p r z := by
  rw [hatJPQ_def, hatJP_def]; dsimp only
  have hβ_eq : (4 * (1 : ℝ) - 2 * p) / 3 = (4 - 2 * p) / 3 := by ring
  set β : ℝ := (4 - 2 * p) / 3
  have hβ_ne : β ≠ 0 := by dsimp [β]; linarith
  set x : ℝ := (r ^ β - 1) / 2 * z + (r ^ β + 1) / 2
  have hx_pos : 0 < x := midX_pos (zero_lt_one.trans hr) hz
  rw [hβ_eq]
  change 4 * β ^ 2 / (r ^ β - 1) ^ 2 * (x ^ (2 * (β - 1) / β) *
    ((r ^ (2 * (1 : ℝ)) - r ^ (2 * p)) / (1 - r ^ (2 * p)) +
      (1 - r ^ (2 * (1 : ℝ))) / (1 - r ^ (2 * p)) * x ^ (2 * p / β)) ^ (1 / (1 : ℝ)) -
    x ^ 2) = _
  have hexp : 2 * (β - 1) / β + 2 * p / β = 2 * (β - 1 + p) / β := by
    field_simp [hβ_ne]
  rw [mul_one, div_one, Real.rpow_one, Real.rpow_two, mul_add, ← mul_assoc,
    mul_comm (x ^ (2 * (β - 1) / β)) ((1 - r ^ 2) / (1 - r ^ (2 * p))), mul_assoc,
    ← Real.rpow_add hx_pos, hexp]
  ring

/-- Specialization `hatJPQ p 1 r z = hatJP p r z` for $p \le -1$, $1 < r$, and
$z \in (-1, 1)$. -/
theorem hatJPQ_one {p r z : ℝ} (hp : p ≤ -1) (hr : 1 < r) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    hatJPQ p 1 r z = hatJP p r z :=
  hatJPQ_one_of_neg (by linarith) hr (Ioo_subset_Icc_self hz)

private lemma hatRadicandPQ_at_one {p q r : ℝ} (hp : p < 0) (hr : 1 < r) :
    hatRadicandPQ p q r 1 = 0 := by
  have h1 : 1 - r ^ (2 * p) ≠ 0 := one_sub_rpow_ne_zero (mul_ne_zero two_ne_zero hp.ne) hr
  rw [hatRadicandPQ_def, Real.one_rpow, sub_self, zero_div, zero_mul, zero_add, div_self h1,
    Real.one_rpow, one_pow, sub_self]

private lemma hatRadicandPQ_at_right {p q r : ℝ} (hp : p < 0) (hq : q ≠ 0) (hr : 1 < r) :
    hatRadicandPQ p q r r = 0 := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  have h1 : 1 - r ^ (2 * p) ≠ 0 := one_sub_rpow_ne_zero (mul_ne_zero two_ne_zero hp.ne) hr
  rw [hatRadicandPQ_def, sub_self, zero_div, add_zero, div_self h1, one_mul,
    ← Real.rpow_mul hrpos.le, show 2 * q * (1 / q) = (2 : ℕ) by push_cast; field_simp [hq],
    Real.rpow_natCast, sub_self]

private lemma hatBase_pos {p q r s : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r)
    (hs : s ∈ Icc 1 r) :
    0 < (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) := by
  have hden : 0 < 1 - r ^ (2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))
  have hr2p_le : r ^ (2 * p) ≤ s ^ (2 * p) :=
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hs.1) hs.2 (by linarith)
  have hs2p_le : s ^ (2 * p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.1 (by linarith)
  have ha0 : 0 ≤ (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) := div_nonneg (by linarith) hden.le
  have h1a0 : 0 ≤ (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) :=
    div_nonneg (by linarith) hden.le
  have hsum : (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
  have hr2q : 1 < r ^ (2 * q) := Real.one_lt_rpow hr (by linarith)
  nlinarith

private lemma hatRadicandPQ_hasDerivAt {p q r s : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r)
    (hs : s ∈ Icc 1 r) :
    let α := (-2 * p / q) * ((r ^ (2 * q) - 1) / (1 - r ^ (2 * p)))
    let U := (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p))
    HasDerivAt (hatRadicandPQ p q r) (α * s ^ (2 * p - 1) * U ^ (1 / q - 1) - 2 * s) s := by
  have hspos : 0 < s := zero_lt_one.trans_le hs.1
  have hden : 1 - r ^ (2 * p) ≠ 0 := one_sub_rpow_ne_zero (mul_ne_zero two_ne_zero hp.ne) hr
  have hU_pos := hatBase_pos hp hq hr hs
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * p)) (2 * p * s ^ (2 * p - 1)) s := by
    simpa [mul_comm] using (hasDerivAt_id' s).rpow_const (p := 2 * p) (Or.inl hspos.ne')
  have hd_U : HasDerivAt
      (fun t : ℝ ↦ (1 - t ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
        (t ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)))
      ((-2 * p * s ^ (2 * p - 1)) / (1 - r ^ (2 * p)) * (r ^ (2 * q) - 1)) s := by
    have h1 := (((hasDerivAt_const s (1 : ℝ)).sub hd_pow).div_const (1 - r ^ (2 * p))).mul_const
      (r ^ (2 * q))
    have h2 := (hd_pow.sub_const (r ^ (2 * p))).div_const (1 - r ^ (2 * p))
    convert h1.add h2 using 1; ring
  have hd_sub := (hd_U.rpow_const (p := 1 / q) (Or.inl hU_pos.ne')).sub (hasDerivAt_pow 2 s)
  refine hd_sub.congr_deriv ?_
  ring

private lemma alpha_ratio_eq_rpow {p q r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    ∃ ξ ∈ Ioo 1 r,
      (-2 * p / q) * ((r ^ (2 * q) - 1) / (1 - r ^ (2 * p))) = 2 * ξ ^ (2 * q - 2 * p) := by
  have hd : ∀ (a x : ℝ), x ∈ Ioo 1 r →
      HasDerivAt (fun t : ℝ ↦ t ^ a) (a * x ^ (a - 1)) x := fun a x hx ↦ by
    simpa [mul_comm] using (hasDerivAt_id' x).rpow_const (p := a)
      (Or.inl (zero_lt_one.trans hx.1).ne')
  have hc : ∀ (a : ℝ), ContinuousOn (fun t : ℝ ↦ t ^ a) (Icc 1 r) := fun a ↦
    ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (zero_lt_one.trans_le hx.1).ne'
  obtain ⟨ξ, hξ, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hr (hc (2 * q))
    (fun x hx ↦ hd (2 * q) x hx) _ _ (hc (2 * p)) (fun x hx ↦ hd (2 * p) x hx)
  simp only [Real.one_rpow] at hcmv
  have hξpos : 0 < ξ := zero_lt_one.trans hξ.1
  have hden : 1 - r ^ (2 * p) ≠ 0 := one_sub_rpow_ne_zero (mul_ne_zero two_ne_zero hp.ne) hr
  have hξ2p_ne : ξ ^ (2 * p - 1) ≠ 0 := (Real.rpow_pos_of_pos hξpos _).ne'
  refine ⟨ξ, hξ, ?_⟩
  have hmul : (r ^ (2 * q) - 1) * (-2 * p * ξ ^ (2 * p - 1)) =
      (1 - r ^ (2 * p)) * (2 * q * ξ ^ (2 * q - 1)) := by linear_combination -hcmv.symm
  have hdiv : (-2 * p / q) * ((r ^ (2 * q) - 1) / (1 - r ^ (2 * p))) =
      2 * (ξ ^ (2 * q - 1) / ξ ^ (2 * p - 1)) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hq.ne' hden) hξ2p_ne)
    calc (-2 * p / q) * ((r ^ (2 * q) - 1) / (1 - r ^ (2 * p))) *
          (q * (1 - r ^ (2 * p)) * ξ ^ (2 * p - 1))
        = (r ^ (2 * q) - 1) * (-2 * p * ξ ^ (2 * p - 1)) := by field_simp [hq.ne', hden]
      _ = (1 - r ^ (2 * p)) * (2 * q * ξ ^ (2 * q - 1)) := hmul
      _ = 2 * (ξ ^ (2 * q - 1) / ξ ^ (2 * p - 1)) *
          (q * (1 - r ^ (2 * p)) * ξ ^ (2 * p - 1)) := by field_simp [hξ2p_ne]
  rw [hdiv, ← Real.rpow_sub hξpos]; congr 2; ring

private lemma deriv2_sign_aux {a b : ℝ} {g g' g'' : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc a b))
    (hg'_hd : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hg''_hd : ∀ s ∈ Ioo a b, HasDerivAt g' (g'' s) s)
    (hga : g a = 0) (hgb : g b = 0) {s : ℝ} (hsa : a < s) (hsb : s < b) :
    ∃ η₁ η₂ η₃, η₁ ∈ Ioo a s ∧ η₂ ∈ Ioo s b ∧ η₃ ∈ Ioo η₁ η₂ ∧
      g' η₁ = g s / (s - a) ∧ g' η₂ = -g s / (b - s) ∧
      g'' η₃ * (η₂ - η₁) = g' η₂ - g' η₁ := by
  obtain ⟨η₁, hη₁, hmv₁⟩ := exists_hasDerivAt_eq_slope g (f' := g') hsa
    (hg_cont.mono (Icc_subset_Icc le_rfl hsb.le))
    fun t ht ↦ hg'_hd t ⟨ht.1.le, ht.2.le.trans hsb.le⟩
  obtain ⟨η₂, hη₂, hmv₂⟩ := exists_hasDerivAt_eq_slope g (f' := g') hsb
    (hg_cont.mono (Icc_subset_Icc hsa.le le_rfl))
    fun t ht ↦ hg'_hd t ⟨hsa.le.trans ht.1.le, ht.2.le⟩
  have hη12 : η₁ < η₂ := hη₁.2.trans hη₂.1
  have hg'_cont : ContinuousOn g' (Icc η₁ η₂) := fun t ht ↦
    (hg''_hd t ⟨hη₁.1.trans_le ht.1, ht.2.trans_lt hη₂.2⟩).continuousAt.continuousWithinAt
  obtain ⟨η₃, hη₃, hmv₃⟩ := exists_hasDerivAt_eq_slope g' (f' := g'') hη12 hg'_cont
    fun t ht ↦ hg''_hd t ⟨hη₁.1.trans ht.1, ht.2.trans hη₂.2⟩
  rw [hga, sub_zero] at hmv₁; rw [hgb, zero_sub] at hmv₂
  refine ⟨η₁, η₂, η₃, hη₁, hη₂, hη₃, hmv₁, hmv₂, ?_⟩
  rw [hmv₃, div_mul_cancel₀ _ (sub_pos.mpr hη12).ne']

private lemma nonneg_of_deriv2_nonpos {a b : ℝ} (_hab : a < b) {g g' g'' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hg'_hd : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hg''_hd : ∀ s ∈ Ioo a b, HasDerivAt g' (g'' s) s) (hga : g a = 0) (hgb : g b = 0)
    (hg''_le : ∀ s ∈ Ioo a b, g'' s ≤ 0) : ∀ s ∈ Icc a b, 0 ≤ g s := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hsa; · exact hga.symm.le
  rcases eq_or_lt_of_le hs.2 with rfl | hsb; · exact hgb.symm.le
  obtain ⟨η₁, η₂, η₃, hη₁, hη₂, hη₃, h1, h2, h3⟩ :=
    deriv2_sign_aux hg_cont hg'_hd hg''_hd hga hgb hsa hsb
  have hmul : g'' η₃ * (η₂ - η₁) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hg''_le η₃ ⟨hη₁.1.trans hη₃.1, hη₃.2.trans hη₂.2⟩)
      (sub_pos.mpr (hη₁.2.trans hη₂.1)).le
  by_contra hlt; push Not at hlt
  have ha : g s / (s - a) < 0 := div_neg_of_neg_of_pos hlt (sub_pos.mpr hsa)
  have hb : 0 < -g s / (b - s) := div_pos (neg_pos.mpr hlt) (sub_pos.mpr hsb)
  linarith

private lemma pos_of_deriv2_neg {a b : ℝ} (_hab : a < b) {g g' g'' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hg'_hd : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hg''_hd : ∀ s ∈ Ioo a b, HasDerivAt g' (g'' s) s) (hga : g a = 0) (hgb : g b = 0)
    (hg''_lt : ∀ s ∈ Ioo a b, g'' s < 0) : ∀ s ∈ Ioo a b, 0 < g s := by
  intro s hs
  obtain ⟨η₁, η₂, η₃, hη₁, hη₂, hη₃, h1, h2, h3⟩ :=
    deriv2_sign_aux hg_cont hg'_hd hg''_hd hga hgb hs.1 hs.2
  have hmul : g'' η₃ * (η₂ - η₁) < 0 :=
    mul_neg_of_neg_of_pos (hg''_lt η₃ ⟨hη₁.1.trans hη₃.1, hη₃.2.trans hη₂.2⟩)
      (sub_pos.mpr (hη₁.2.trans hη₂.1))
  by_contra hle; push Not at hle
  have ha : g s / (s - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (sub_pos.mpr hs.1).le
  have hb : 0 ≤ -g s / (b - s) := div_nonneg (neg_nonneg.mpr hle) (sub_pos.mpr hs.2).le
  linarith

private lemma hatRadicandPQ_linear_lower_bound {p q r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    ∃ c > 0, ∀ s ∈ Icc 1 r, c * (r - s) * (s - 1) ≤ hatRadicandPQ p q r s := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hr2p_pos : 0 < r ^ (2 * p) := Real.rpow_pos_of_pos hrpos _
  have hr2p_lt1 : r ^ (2 * p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith)
  have hden : 0 < 1 - r ^ (2 * p) := sub_pos.mpr hr2p_lt1
  set γ : ℝ := q / p
  have hγ_neg : γ < 0 := div_neg_of_pos_of_neg hq hp
  set m : ℝ := γ * (γ - 1) / 2
  have hm_pos : 0 < m := half_pos (mul_pos_of_neg_of_neg hγ_neg (by linarith))
  set Uu : ℝ → ℝ := fun u ↦ (1 - u) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
    (u - r ^ (2 * p)) / (1 - r ^ (2 * p))
  set g : ℝ → ℝ := fun u ↦ Uu u - u ^ γ - m * (1 - u) * (u - r ^ (2 * p))
  set g' : ℝ → ℝ := fun u ↦ (1 - r ^ (2 * q)) / (1 - r ^ (2 * p)) -
    γ * u ^ (γ - 1) - m * (1 + r ^ (2 * p) - 2 * u)
  set g'' : ℝ → ℝ := fun u ↦ -γ * (γ - 1) * u ^ (γ - 2) + 2 * m
  have hg'_hd : ∀ u ∈ Icc (r ^ (2 * p)) 1, HasDerivAt g (g' u) u := fun u hu ↦ by
    have hupos : 0 < u := hr2p_pos.trans_le hu.1
    have hUu : HasDerivAt Uu ((1 - r ^ (2 * q)) / (1 - r ^ (2 * p))) u := by
      have h1 := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).div_const
        (1 - r ^ (2 * p))).mul_const (r ^ (2 * q))
      have h2 := ((hasDerivAt_id' u).sub_const (r ^ (2 * p))).div_const (1 - r ^ (2 * p))
      refine (h1.fun_add h2).congr_deriv ?_; field_simp [hden.ne']; ring
    have hq_hd := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).const_mul m).fun_mul
      ((hasDerivAt_id' u).sub_const (r ^ (2 * p)))
    have huγ : HasDerivAt (fun t ↦ t ^ γ) (γ * u ^ (γ - 1)) u := by
      simpa [mul_comm] using (hasDerivAt_id' u).rpow_const (p := γ) (Or.inl hupos.ne')
    refine ((hUu.fun_sub huγ).fun_sub hq_hd).congr_deriv ?_; dsimp [g']; ring
  have hg''_hd : ∀ u ∈ Ioo (r ^ (2 * p)) 1, HasDerivAt g' (g'' u) u := fun u hu ↦ by
    have huγ1 := ((hasDerivAt_id' u).rpow_const (p := γ - 1)
      (Or.inl (hr2p_pos.trans hu.1).ne')).const_mul γ
    have hq_hd := ((hasDerivAt_const u (1 + r ^ (2 * p))).fun_sub
      ((hasDerivAt_id' u).const_mul 2)).const_mul m
    refine (((hasDerivAt_const u _).fun_sub huγ1).fun_sub hq_hd).congr_deriv ?_
    rw [show γ - 1 - 1 = γ - 2 by ring]; dsimp [g'']; ring
  have hga : g (r ^ (2 * p)) = 0 := by
    have hexp : 2 * p * γ = 2 * q := by dsimp [γ]; field_simp [hp.ne]
    dsimp [g, Uu]; rw [sub_self, zero_div, mul_zero, add_zero, div_self hden.ne', one_mul,
      ← Real.rpow_mul hrpos.le, hexp]; ring
  have hgb : g 1 = 0 := by
    dsimp [g, Uu]
    rw [sub_self, zero_div, zero_mul, zero_add, div_self hden.ne', Real.one_rpow]; ring
  have hg_nn := nonneg_of_deriv2_nonpos hr2p_lt1
    (fun u hu ↦ (hg'_hd u hu).continuousAt.continuousWithinAt) hg'_hd hg''_hd hga hgb fun u hu ↦ by
      have hmul : γ * (γ - 1) ≤ γ * (γ - 1) * u ^ (γ - 2) := le_mul_of_one_le_right
        (mul_pos_of_neg_of_neg hγ_neg (by linarith)).le
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hr2p_pos.trans hu.1) hu.2.le (by linarith))
      dsimp [g'', m]; linarith
  set d₁ : ℝ := (-2 * p) * r ^ (2 * p - 1)
  have hd₁_pos : 0 < d₁ := mul_pos (by linarith) (Real.rpow_pos_of_pos hrpos _)
  set d₂ : ℝ := (1 / q) * min 1 ((r ^ (2 * q)) ^ (1 / q - 1))
  have hd₂_pos : 0 < d₂ := mul_pos (one_div_pos.mpr hq)
    (lt_min one_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hrpos _) _))
  refine ⟨m * d₁ ^ 2 * d₂, by positivity, fun s hs ↦ ?_⟩
  have hspos : 0 < s := zero_lt_one.trans_le hs.1
  have hu_mem : s ^ (2 * p) ∈ Icc (r ^ (2 * p)) 1 :=
    ⟨Real.rpow_le_rpow_of_nonpos hspos hs.2 (by linarith),
      Real.rpow_le_one_of_one_le_of_nonpos hs.1 (by linarith)⟩
  have hs2q : (s ^ (2 * p)) ^ γ = s ^ (2 * q) := by
    have hexp : 2 * p * γ = 2 * q := by dsimp [γ]; field_simp [hp.ne]
    rw [← Real.rpow_mul hspos.le, hexp]
  have hgu := hg_nn (s ^ (2 * p)) hu_mem
  have hU_ge : s ^ (2 * q) ≤ Uu (s ^ (2 * p)) := by
    have hsub := sub_nonneg.mp hgu; rw [hs2q] at hsub
    linarith [mul_nonneg (mul_nonneg hm_pos.le (sub_nonneg.mpr hu_mem.2)) (sub_nonneg.mpr hu_mem.1)]
  have hU_le : Uu (s ^ (2 * p)) ≤ r ^ (2 * q) := by
    have ha0 : 0 ≤ (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) :=
      div_nonneg (by linarith [hu_mem.2]) hden.le
    have h1a0 : 0 ≤ (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) :=
      div_nonneg (by linarith [hu_mem.1]) hden.le
    have hr2q_ge1 : 1 ≤ r ^ (2 * q) := Real.one_le_rpow hr.le (by linarith)
    have hsum : (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) +
        (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
    dsimp [Uu]; nlinarith
  have hs2q_ge1 : 1 ≤ s ^ (2 * q) := Real.one_le_rpow hs.1 (by linarith)
  have hrad_ge : d₂ * (Uu (s ^ (2 * p)) - s ^ (2 * q)) ≤ hatRadicandPQ p q r s := by
    have hs2_eq : s ^ 2 = (s ^ (2 * q)) ^ (1 / q) := by
      have hexp : 2 * q * (1 / q) = ((2 : ℕ) : ℝ) := by push_cast; field_simp [hq.ne']
      rw [← Real.rpow_mul hspos.le, hexp, Real.rpow_natCast]
    rw [hatRadicandPQ_def]; change d₂ * (Uu (s ^ (2 * p)) - s ^ (2 * q)) ≤ _ ; rw [hs2_eq]
    rcases eq_or_lt_of_le hU_ge with h_eq | h_lt
    · change d₂ * (Uu (s ^ (2 * p)) - s ^ (2 * q)) ≤
        (Uu (s ^ (2 * p))) ^ (1 / q) - (s ^ (2 * q)) ^ (1 / q)
      rw [← h_eq, sub_self, mul_zero, sub_self]
    · obtain ⟨η, hη, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 / q))
        (f' := fun x : ℝ ↦ (1 / q) * x ^ (1 / q - 1)) h_lt
        (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦
          Or.inl ((zero_lt_one.trans_le hs2q_ge1).trans_le hx.1).ne') fun x hx ↦ by
          simpa [mul_comm] using (hasDerivAt_id' x).rpow_const (p := 1 / q)
            (Or.inl ((zero_lt_one.trans_le hs2q_ge1).trans hx.1).ne')
      have hmin : min 1 ((r ^ (2 * q)) ^ (1 / q - 1)) ≤ η ^ (1 / q - 1) := by
        rcases le_or_gt (1 / q - 1) 0 with hq1 | hq1
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos
            ((zero_lt_one.trans_le hs2q_ge1).trans hη.1) (hη.2.le.trans hU_le) hq1)
        · exact (min_le_left _ _).trans (Real.one_le_rpow (hs2q_ge1.trans hη.1.le) hq1.le)
      have hslope : d₂ ≤ (Uu (s ^ (2 * p)) ^ (1 / q) - (s ^ (2 * q)) ^ (1 / q)) /
          (Uu (s ^ (2 * p)) - s ^ (2 * q)) := by
        rw [← hmv]; exact mul_le_mul_of_nonneg_left hmin (one_div_pos.mpr hq).le
      exact (le_div_iff₀ (sub_pos.mpr h_lt)).mp hslope
  have hmvt_s2p : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ r →
      d₁ * (b - a) ≤ a ^ (2 * p) - b ^ (2 * p) := fun a b ha hab hb ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt; · simp
    obtain ⟨η, hη, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (2 * p))
      (f' := fun t : ℝ ↦ 2 * p * t ^ (2 * p - 1)) hlt
      (ContinuousOn.rpow_const continuousOn_id fun _ hx ↦
        Or.inl ((zero_lt_one.trans_le ha).trans_le hx.1).ne') fun t ht ↦ by
        simpa [mul_comm] using (hasDerivAt_id' t).rpow_const (p := 2 * p)
          (Or.inl ((zero_lt_one.trans_le ha).trans ht.1).ne')
    have hbd : 2 * p * η ^ (2 * p - 1) ≤ -d₁ := by
      have hrpow : r ^ (2 * p - 1) ≤ η ^ (2 * p - 1) :=
        Real.rpow_le_rpow_of_nonpos ((zero_lt_one.trans_le ha).trans hη.1)
          (hη.2.le.trans hb) (by linarith)
      dsimp [d₁]; nlinarith [hp, hrpow]
    rw [hmv, div_le_iff₀ (sub_pos.mpr hlt)] at hbd; linarith
  have h1s : d₁ * (s - 1) ≤ 1 - s ^ (2 * p) := by
    simpa [Real.one_rpow] using hmvt_s2p 1 s le_rfl hs.1 hs.2
  have hsr : d₁ * (r - s) ≤ s ^ (2 * p) - r ^ (2 * p) := hmvt_s2p s r hs.1 hs.2 le_rfl
  have hprod : d₁ ^ 2 * (r - s) * (s - 1) ≤ (1 - s ^ (2 * p)) * (s ^ (2 * p) - r ^ (2 * p)) := by
    nlinarith [mul_le_mul hsr h1s (mul_nonneg hd₁_pos.le (sub_nonneg.mpr hs.1))
      (sub_nonneg.mpr hu_mem.1)]
  have hgu' : m * (1 - s ^ (2 * p)) * (s ^ (2 * p) - r ^ (2 * p)) ≤
      Uu (s ^ (2 * p)) - s ^ (2 * q) := by rw [← hs2q]; exact sub_nonneg.mp hgu
  have := mul_le_mul_of_nonneg_left (by nlinarith [hm_pos, hprod] :
    m * (d₁ ^ 2 * (r - s) * (s - 1)) ≤
      m * (1 - s ^ (2 * p)) * (s ^ (2 * p) - r ^ (2 * p))) hd₂_pos.le
  linarith [mul_le_mul_of_nonneg_left hgu' hd₂_pos.le]

/-- Strict positivity of `hatRadicandPQ p q r s` for $p < 0 < q$, $1 < r$, and
$s \in (1, r)$. -/
theorem hatRadicandPQ_pos {p q r s : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r)
    (hs : s ∈ Ioo 1 r) : 0 < hatRadicandPQ p q r s := by
  obtain ⟨c, hc, hbd⟩ := hatRadicandPQ_linear_lower_bound hp hq hr
  exact (mul_pos (mul_pos hc (sub_pos.mpr hs.2)) (sub_pos.mpr hs.1)).trans_le
    (hbd s (Ioo_subset_Icc_self hs))

/-- Strict positivity of `hatRadicandP p r s` for $p < 0$, $1 < r$, and $s \in (1, r)$. -/
theorem hatRadicandP_pos {p r s : ℝ} (hp : p < 0) (hr : 1 < r) (hs : s ∈ Ioo 1 r) :
    0 < hatRadicandP p r s := by
  rw [← hatRadicandPQ_one_of_ne hp.ne hr s]
  exact hatRadicandPQ_pos hp one_pos hr hs

private lemma intervalIntegrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun z : ℝ ↦ (Real.sqrt (1 - z ^ 2))⁻¹) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine intervalIntegral.integrableOn_deriv_of_nonneg Real.continuous_arcsin.continuousOn
    (fun x hx ↦ ?_) (fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
  simpa [one_div] using Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne

private lemma integral_inv_sqrt_one_sub_sq :
    ∫ z in (-1 : ℝ)..1, (Real.sqrt (1 - z ^ 2))⁻¹ = Real.pi := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    Real.continuous_arcsin.continuousOn
    (fun z hz ↦ by simpa [one_div] using Real.hasDerivAt_arcsin hz.1.ne' hz.2.ne)
    intervalIntegrable_inv_sqrt_one_sub_sq
  rw [h, Real.arcsin_one, Real.arcsin_neg, Real.arcsin_one]; ring

private lemma intervalIntegrable_inv_sqrt_sub_mul_sub {r : ℝ} (hr : 1 < r) :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt ((r - s) * (s - 1)))⁻¹) volume 1 r ∧
      ∫ s in (1 : ℝ)..r, (Real.sqrt ((r - s) * (s - 1)))⁻¹ = Real.pi := by
  have hr2 : 0 < (r - 1) / 2 := by linarith
  have hcont : ContinuousOn (fun z : ℝ ↦ (r - 1) / 2 * z + (r + 1) / 2) (uIcc (-1) 1) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hderiv : ∀ z ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      HasDerivAt (fun z ↦ (r - 1) / 2 * z + (r + 1) / 2) ((r - 1) / 2) z := fun z _ ↦ by
    simpa using (((hasDerivAt_id' z).const_mul ((r - 1) / 2)).add_const ((r + 1) / 2))
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := fun s : ℝ ↦ (Real.sqrt ((r - s) * (s - 1)))⁻¹) hcont hderiv (fun _ _ ↦ hr2.le)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun s : ℝ ↦ (Real.sqrt ((r - s) * (s - 1)))⁻¹) hcont hderiv (fun _ _ ↦ hr2.le)
  rw [show (r - 1) / 2 * (-1) + (r + 1) / 2 = 1 by ring,
    show (r - 1) / 2 * 1 + (r + 1) / 2 = r by ring] at hiff hsub
  have hmatch : ∀ z ∈ Ioc (-1 : ℝ) 1,
      (Real.sqrt ((r - ((r - 1) / 2 * z + (r + 1) / 2)) *
        (((r - 1) / 2 * z + (r + 1) / 2) - 1)))⁻¹ * ((r - 1) / 2) =
      (Real.sqrt (1 - z ^ 2))⁻¹ := fun z hz ↦ by
    rcases eq_or_lt_of_le hz.2 with rfl | hz_lt
    · rw [show (r - 1) / 2 * 1 + (r + 1) / 2 = r by ring, sub_self, zero_mul, Real.sqrt_zero,
        inv_zero, zero_mul, show (1 : ℝ) - 1 ^ 2 = 0 by ring, Real.sqrt_zero, inv_zero]
    · have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz_lt]
      have halg : (r - ((r - 1) / 2 * z + (r + 1) / 2)) *
          (((r - 1) / 2 * z + (r + 1) / 2) - 1) = ((r - 1) / 2) ^ 2 * (1 - z ^ 2) := by ring
      rw [halg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr2.le]
      field_simp [hr2.ne', (Real.sqrt_pos.mpr h1z).ne']
  refine ⟨hiff.mp (intervalIntegrable_inv_sqrt_one_sub_sq.congr fun z hz ↦ ?_), ?_⟩
  · rw [uIoc_of_le (by norm_num)] at hz; exact (hmatch z hz).symm
  · rw [← integral_inv_sqrt_one_sub_sq, ← hsub, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ hmatch z hz

/-- Interval integrability of $(hatRadicandPQ(p, q, r, s))^{-1/2}$ on $[1, r]$ for
$p < 0 < q$ and $1 < r$. -/
theorem intervalIntegrable_inv_sqrt_hatRadicandPQ {p q r : ℝ} (hp : p < 0) (hq : 0 < q)
    (hr : 1 < r) :
    IntervalIntegrable (fun s ↦ (Real.sqrt (hatRadicandPQ p q r s))⁻¹) volume 1 r := by
  obtain ⟨c, hc, hbd⟩ := hatRadicandPQ_linear_lower_bound hp hq hr
  have hdom : IntervalIntegrable (fun s ↦ (Real.sqrt c)⁻¹ * (Real.sqrt ((r - s) * (s - 1)))⁻¹)
      volume 1 r := (intervalIntegrable_inv_sqrt_sub_mul_sub hr).1.const_mul (Real.sqrt c)⁻¹
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hdom ⊢
  refine hdom.mono' ?_ ?_
  · have hmeas : Measurable (fun s ↦ (Real.sqrt (hatRadicandPQ p q r s))⁻¹) := by
      unfold hatRadicandPQ; measurability
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · simp [hatRadicandPQ_at_right hp hq.ne' hr]
    · have hpos : 0 < c * (r - s) * (s - 1) :=
        mul_pos (mul_pos hc (sub_pos.mpr hs_lt)) (sub_pos.mpr hs.1)
      have hle := inv_anti₀ (Real.sqrt_pos.mpr hpos)
        (Real.sqrt_le_sqrt (hbd s (Ioc_subset_Icc_self hs)))
      rwa [mul_assoc c, Real.sqrt_mul hc.le, mul_inv] at hle

/-- Interval integrability of $(hatRadicandP(p, r, s))^{-1/2}$ on $[1, r]$ for $p < 0$ and
$1 < r$. -/
theorem intervalIntegrable_inv_sqrt_hatRadicandP {p r : ℝ} (hp : p < 0) (hr : 1 < r) :
    IntervalIntegrable (fun s ↦ (Real.sqrt (hatRadicandP p r s))⁻¹) volume 1 r := by
  refine (intervalIntegrable_inv_sqrt_hatRadicandPQ hp one_pos hr).congr fun s _ ↦ ?_
  rw [hatRadicandPQ_one_of_ne hp.ne hr s]

private lemma hatJPQ_eq_mul_hatRadicandPQ {p q r z : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    let β := (4 * q - 2 * p) / 3
    let x := (r ^ β - 1) / 2 * z + (r ^ β + 1) / 2
    hatJPQ p q r z = 4 * β ^ 2 / (r ^ β - 1) ^ 2 * x ^ (2 * (β - 1) / β) *
      hatRadicandPQ p q r (x ^ (1 / β)) := by
  set β : ℝ := (4 * q - 2 * p) / 3
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  set x : ℝ := (r ^ β - 1) / 2 * z + (r ^ β + 1) / 2
  have hx_pos : 0 < x := midX_pos (zero_lt_one.trans hr) hz
  have hden : 1 - r ^ (2 * p) ≠ 0 := one_sub_rpow_ne_zero (mul_ne_zero two_ne_zero hp.ne) hr
  have hx_2p : (x ^ (1 / β)) ^ (2 * p) = x ^ (2 * p / β) := by
    rw [← Real.rpow_mul hx_pos.le, one_div_mul_eq_div]
  have hx_2 : (x ^ (1 / β)) ^ 2 = x ^ (2 / β) := by
    rw [← Real.rpow_natCast (x ^ (1 / β)) 2, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
  have hbase : (1 - (x ^ (1 / β)) ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
      ((x ^ (1 / β)) ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) =
      (r ^ (2 * q) - r ^ (2 * p)) / (1 - r ^ (2 * p)) +
        (1 - r ^ (2 * q)) / (1 - r ^ (2 * p)) * x ^ (2 * p / β) := by
    rw [hx_2p]; field_simp [hden]; ring
  have hpow_sum : x ^ (2 * (β - 1) / β) * x ^ (2 / β) = x ^ 2 := by
    have hexp : 2 * (β - 1) / β + 2 / β = ((2 : ℕ) : ℝ) := by
      push_cast; field_simp [hβ_pos.ne']; ring
    rw [← Real.rpow_add hx_pos, hexp, Real.rpow_natCast]
  dsimp only; rw [hatJPQ_def, hatRadicandPQ_def, hbase, hx_2, mul_sub]
  rw [← hpow_sum]; dsimp only [β, x]; ring

private lemma midX_rpow_mem_Ioo {β r z : ℝ} (hβ : 0 < β) (hr : 1 < r) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    ((r ^ β - 1) / 2 * z + (r ^ β + 1) / 2) ^ (1 / β) ∈ Ioo 1 r := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hrβ_gt1 : 1 < r ^ β := Real.one_lt_rpow hr hβ
  have hx_pos : 0 < (r ^ β - 1) / 2 * z + (r ^ β + 1) / 2 := midX_pos hrpos (Ioo_subset_Icc_self hz)
  have hrβ_eq : (r ^ β) ^ (1 / β) = r := by
    rw [← Real.rpow_mul hrpos.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
  refine ⟨Real.one_lt_rpow (by nlinarith [hz.1]) (one_div_pos.mpr hβ), ?_⟩
  calc ((r ^ β - 1) / 2 * z + (r ^ β + 1) / 2) ^ (1 / β)
      < (r ^ β) ^ (1 / β) := Real.rpow_lt_rpow hx_pos.le (by nlinarith [hz.2]) (one_div_pos.mpr hβ)
    _ = r := hrβ_eq

/-- Strict positivity of `hatJPQ p q r z` for $p < 0 < q$, $1 < r$, and $z \in (-1, 1)$. -/
theorem hatJPQ_pos {p q r z : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r)
    (hz : z ∈ Ioo (-1 : ℝ) 1) : 0 < hatJPQ p q r z := by
  set β : ℝ := (4 * q - 2 * p) / 3
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_ne : r ^ β - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow hr hβ_pos).ne'
  have hx_pos := midX_pos (β := β) (zero_lt_one.trans hr) (Ioo_subset_Icc_self hz)
  rw [hatJPQ_eq_mul_hatRadicandPQ hp hq hr (Ioo_subset_Icc_self hz)]
  exact mul_pos (mul_pos (div_pos (by positivity) (sq_pos_of_ne_zero hβ_ne))
    (Real.rpow_pos_of_pos hx_pos _))
    (hatRadicandPQ_pos hp hq hr (midX_rpow_mem_Ioo hβ_pos hr hz))

/-- Strict positivity of `hatJP p r z` for $p < 0$, $1 < r$, and $z \in (-1, 1)$. -/
theorem hatJP_pos {p r z : ℝ} (hp : p < 0) (hr : 1 < r) (hz : z ∈ Ioo (-1 : ℝ) 1) :
    0 < hatJP p r z := by
  rw [← hatJPQ_one_of_neg hp hr (Ioo_subset_Icc_self hz)]
  exact hatJPQ_pos hp one_pos hr hz

private lemma hatThetaPQ_eq_integral_hatJPQ_aux {p q r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    IntervalIntegrable (fun z ↦ (Real.sqrt (hatJPQ p q r z))⁻¹) volume (-1) 1 ∧
      hatThetaPQ p q r = ∫ z in (-1 : ℝ)..1, (Real.sqrt (hatJPQ p q r z))⁻¹ := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  set β : ℝ := (4 * q - 2 * p) / 3
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hrβ_pos : 0 < r ^ β - 1 := sub_pos.mpr (Real.one_lt_rpow hr hβ_pos)
  set x : ℝ → ℝ := fun z ↦ (r ^ β - 1) / 2 * z + (r ^ β + 1) / 2
  set ψ : ℝ → ℝ := fun z ↦ x z ^ (1 / β)
  set ψ' : ℝ → ℝ := fun z ↦ (r ^ β - 1) / (2 * β) * x z ^ (1 / β - 1)
  have hψ_m1 : ψ (-1) = 1 := by
    dsimp [ψ, x]; rw [show (r ^ β - 1) / 2 * (-1) + (r ^ β + 1) / 2 = 1 by ring, Real.one_rpow]
  have hψ_p1 : ψ 1 = r := by
    dsimp [ψ, x]; rw [show (r ^ β - 1) / 2 * 1 + (r ^ β + 1) / 2 = r ^ β by ring,
      ← Real.rpow_mul hrpos.le, mul_one_div_cancel hβ_pos.ne', Real.rpow_one]
  have hψ_deriv : ∀ z ∈ Icc (-1 : ℝ) 1, HasDerivAt ψ (ψ' z) z := fun z hz ↦ by
    have hdx : HasDerivAt x ((r ^ β - 1) / 2 * 1) z :=
      ((hasDerivAt_id' z).const_mul ((r ^ β - 1) / 2)).add_const ((r ^ β + 1) / 2)
    refine (hdx.rpow_const (p := 1 / β) (Or.inl (midX_pos hrpos hz).ne')).congr_deriv ?_
    dsimp [ψ']; ring_nf
  have hψ_cont : ContinuousOn ψ (uIcc (-1) 1) := by
    rw [uIcc_of_le (by norm_num)]; exact fun z hz ↦ (hψ_deriv z hz).continuousAt.continuousWithinAt
  have hψ'_nn : ∀ z ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), 0 ≤ ψ' z := fun z hz ↦ by
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hz
    exact mul_nonneg (div_nonneg hrβ_pos.le (by positivity))
      (Real.rpow_nonneg (midX_pos hrpos (Ioo_subset_Icc_self hz)).le _)
  have hψ_d : ∀ z ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1), HasDerivAt ψ (ψ' z) z := fun z hz ↦ by
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hz
    exact hψ_deriv z (Ioo_subset_Icc_self hz)
  have hmatch : ∀ z ∈ Ioc (-1 : ℝ) 1,
      (Real.sqrt (hatRadicandPQ p q r (ψ z)))⁻¹ * ψ' z = (Real.sqrt (hatJPQ p q r z))⁻¹ := by
    intro z hz
    rcases eq_or_lt_of_le hz.2 with rfl | hz_lt
    · have hj1 : hatJPQ p q r 1 = 0 := by
        rw [hatJPQ_eq_mul_hatRadicandPQ hp hq hr (right_mem_Icc.mpr (by norm_num))]
        change _ * hatRadicandPQ p q r (ψ 1) = 0
        rw [hψ_p1, hatRadicandPQ_at_right hp hq.ne' hr, mul_zero]
      rw [hψ_p1, hatRadicandPQ_at_right hp hq.ne' hr, hj1]; simp
    · have hz_oo : z ∈ Ioo (-1 : ℝ) 1 := ⟨hz.1, hz_lt⟩
      have hxz : 0 < x z := midX_pos hrpos (Ioo_subset_Icc_self hz_oo)
      have hrad_pos := hatRadicandPQ_pos hp hq hr (midX_rpow_mem_Ioo hβ_pos hr hz_oo)
      have hψ'_pos : 0 < ψ' z :=
        mul_pos (div_pos hrβ_pos (by positivity)) (Real.rpow_pos_of_pos hxz _)
      have hx_pow : (x z ^ (1 / β - 1)) ^ 2 * x z ^ (2 * (β - 1) / β) = 1 := by
        rw [← Real.rpow_natCast (x z ^ (1 / β - 1)) 2, ← Real.rpow_mul hxz.le, ← Real.rpow_add hxz,
          show (1 / β - 1) * (2 : ℕ) + 2 * (β - 1) / β = 0 by
            push_cast; field_simp [hβ_pos.ne']; ring,
          Real.rpow_zero]
      have hpref : 4 * β ^ 2 / (r ^ β - 1) ^ 2 * x z ^ (2 * (β - 1) / β) = (ψ' z)⁻¹ ^ 2 := by
        apply mul_right_cancel₀ (sq_pos_of_pos hψ'_pos).ne'
        calc 4 * β ^ 2 / (r ^ β - 1) ^ 2 * x z ^ (2 * (β - 1) / β) * ψ' z ^ 2
            = (4 * β ^ 2 / (r ^ β - 1) ^ 2 * ((r ^ β - 1) / (2 * β)) ^ 2) *
                ((x z ^ (1 / β - 1)) ^ 2 * x z ^ (2 * (β - 1) / β)) := by dsimp [ψ']; ring
          _ = 1 := by rw [hx_pow, mul_one]; field_simp [hβ_pos.ne', hrβ_pos.ne']; ring
          _ = (ψ' z)⁻¹ ^ 2 * ψ' z ^ 2 := by
              field_simp [hψ'_pos.ne']
      have hj_eq : hatJPQ p q r z = (ψ' z)⁻¹ ^ 2 * hatRadicandPQ p q r (ψ z) := by
        rw [hatJPQ_eq_mul_hatRadicandPQ hp hq hr (Ioo_subset_Icc_self hz_oo)]
        dsimp [x, ψ] at hpref ⊢; rw [hpref]
      rw [hj_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hψ'_pos).le]
      field_simp [hψ'_pos.ne', (Real.sqrt_pos.mpr hrad_pos).ne']
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (f := ψ) (f' := ψ') (g := fun s ↦ (Real.sqrt (hatRadicandPQ p q r s))⁻¹) (a := -1) (b := 1)
    hψ_cont hψ_d hψ'_nn
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := ψ) (f' := ψ') (g := fun s ↦ (Real.sqrt (hatRadicandPQ p q r s))⁻¹) (a := -1) (b := 1)
    hψ_cont hψ_d hψ'_nn
  rw [hψ_m1, hψ_p1] at hiff hsub
  refine ⟨(hiff.mpr (intervalIntegrable_inv_sqrt_hatRadicandPQ hp hq hr)).congr fun z hz ↦ ?_, ?_⟩
  · rw [uIoc_of_le (by norm_num)] at hz; exact hmatch z hz
  · rw [hatThetaPQ_def, ← hsub, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ hmatch z hz

/-- Interval integrability of $(\hat{J}_{p,q}(r, z))^{-1/2}$ on $[-1, 1]$ for $p < 0 < q$ and
$1 < r$. -/
theorem intervalIntegrable_inv_sqrt_hatJPQ {p q r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    IntervalIntegrable (fun z ↦ (Real.sqrt (hatJPQ p q r z))⁻¹) volume (-1) 1 :=
  (hatThetaPQ_eq_integral_hatJPQ_aux hp hq hr).1

/-- Interval integrability of $(\hat{J}_p(r, z))^{-1/2}$ on $[-1, 1]$ for $p < 0$ and $1 < r$. -/
theorem intervalIntegrable_inv_sqrt_hatJP {p r : ℝ} (hp : p < 0) (hr : 1 < r) :
    IntervalIntegrable (fun z ↦ (Real.sqrt (hatJP p r z))⁻¹) volume (-1) 1 := by
  refine (intervalIntegrable_inv_sqrt_hatJPQ hp one_pos hr).congr fun z hz ↦ ?_
  rw [uIoc_of_le (by norm_num)] at hz
  rw [hatJPQ_one_of_neg hp hr (Ioc_subset_Icc_self hz)]

/-- Change-of-variables representation
$\hat{\Theta}_{p,q}(r) = \int_{-1}^1 \hat{J}_{p,q}(r, z)^{-1/2}\,dz$ for $p \le -1$, $q \ge 1$,
and $r > 1$. -/
theorem hatThetaPQ_eq_integral_hatJPQ {p q r : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) (hr : 1 < r) :
    hatThetaPQ p q r = ∫ z in (-1 : ℝ)..1, (Real.sqrt (hatJPQ p q r z))⁻¹ :=
  (hatThetaPQ_eq_integral_hatJPQ_aux (by linarith) (by linarith) hr).2

/-- Change-of-variables representation $\hat{\Theta}_p(r) = \int_{-1}^1 \hat{J}_p(r, z)^{-1/2}\,dz$
for $p \le -1$ and $r > 1$. -/
theorem hatThetaP_eq_integral_hatJP {p r : ℝ} (hp : p ≤ -1) (hr : 1 < r) :
    hatThetaP p r = ∫ z in (-1 : ℝ)..1, (Real.sqrt (hatJP p r z))⁻¹ := by
  rw [← hatThetaPQ_one hp hr, hatThetaPQ_eq_integral_hatJPQ hp le_rfl hr]
  exact intervalIntegral.integral_congr fun z hz ↦ by
    rw [uIcc_of_le (by norm_num)] at hz
    rw [hatJPQ_one_of_neg (by linarith) hr hz]

/-! ### Section 2: Continuity and Boundary Limits (Propositions 6.10 and 4.5) -/

private noncomputable def rescaledHatRad (p q r y : ℝ) : ℝ :=
  hatRadicandPQ p q r (1 + (r - 1) * y) / (r - 1) ^ 2

private lemma hatThetaPQ_eq_rescaled_integral {p q r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    hatThetaPQ p q r = ∫ y in (0 : ℝ)..1, (Real.sqrt (rescaledHatRad p q r y))⁻¹ := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hcomp := intervalIntegral.smul_integral_comp_add_mul
    (fun s : ℝ ↦ (Real.sqrt (hatRadicandPQ p q r s))⁻¹) (r - 1) 1 (a := 0) (b := 1)
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hcomp
  rw [hatThetaPQ_def, ← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le zero_le_one] at hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [rescaledHatRad, hatRadicandPQ_at_one hp hr]
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · simp [rescaledHatRad, hatRadicandPQ_at_right hp hq.ne' hr]
    · have hs_oo : 1 + (r - 1) * y ∈ Ioo 1 r := ⟨by nlinarith, by nlinarith⟩
      have hrad : 0 < hatRadicandPQ p q r (1 + (r - 1) * y) :=
        hatRadicandPQ_pos hp hq hr hs_oo
      dsimp only [rescaledHatRad]
      rw [Real.sqrt_div hrad.le, Real.sqrt_sq hr1.le]
      field_simp [(Real.sqrt_pos.mpr hrad).ne', hr1.ne']

private lemma hatRadicandPQ_le_q {p q r s : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hr : 1 < r)
    (hs : s ∈ Icc 1 r) : hatRadicandPQ p 1 r s ≤ hatRadicandPQ p q r s := by
  have hden : 0 < 1 - r ^ (2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))
  have hr2p_le : r ^ (2 * p) ≤ s ^ (2 * p) :=
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hs.1) hs.2 (by linarith)
  have hs2p_le : s ^ (2 * p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.1 (by linarith)
  set a : ℝ := (1 - s ^ (2 * p)) / (1 - r ^ (2 * p))
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hden.le
  have ha1 : a ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h1a_eq : 1 - a = (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) := by
    dsimp [a]; field_simp [hden.ne']; ring
  have hq_pos : 0 < q := by linarith
  have hjensen := (convexOn_rpow hq).2 (zero_le_one : (1 : ℝ) ∈ Ici 0)
    (sq_nonneg r : r ^ 2 ∈ Ici 0) (sub_nonneg.mpr ha1) ha0 (by ring)
  simp only [smul_eq_mul, Real.one_rpow] at hjensen
  have hr2q : (r ^ 2) ^ q = r ^ (2 * q) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (zero_lt_one.trans hr).le]; push_cast; ring
  rw [hr2q] at hjensen
  have hconv_nn : 0 ≤ (1 - a) * 1 + a * r ^ 2 := by positivity
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hconv_nn q) hjensen (one_div_pos.mpr hq_pos).le
  rw [← Real.rpow_mul hconv_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow
  rw [hatRadicandPQ_def, hatRadicandPQ_def, mul_one, div_one, Real.rpow_one, Real.rpow_two]
  have hbase_eq : (1 - a) * 1 + a * r ^ (2 * q) =
      (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
        (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) := by rw [h1a_eq]; dsimp [a]; ring
  have h1_eq : (1 - a) * 1 + a * r ^ 2 = (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ 2 +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) := by rw [h1a_eq]; dsimp [a]; ring
  rw [← hbase_eq, ← h1_eq]; linarith

private lemma aWeight_neg_one_le {p r s : ℝ} (hp : p ≤ -1) (hr : 1 < r) (hs : s ∈ Icc 1 r) :
    (1 - s ^ (-2 : ℝ)) / (1 - r ^ (-2 : ℝ)) ≤
      (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hspos : 0 < s := zero_lt_one.trans_le hs.1
  set y₀ : ℝ := r ^ (-2 : ℝ)
  set x : ℝ := s ^ (-2 : ℝ)
  set k : ℝ := -p
  have hk : 1 ≤ k := by dsimp [k]; linarith
  have hy0_pos : 0 < y₀ := Real.rpow_pos_of_pos hrpos _
  have hy0_lt1 : y₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr (by norm_num)
  have hx_mem : x ∈ Icc y₀ 1 :=
    ⟨Real.rpow_le_rpow_of_nonpos hspos hs.2 (by norm_num),
      Real.rpow_le_one_of_one_le_of_nonpos hs.1 (by norm_num)⟩
  have hs2p : s ^ (2 * p) = x ^ k := by dsimp [x, k]; rw [← Real.rpow_mul hspos.le]; congr 1; ring
  have hr2p : r ^ (2 * p) = y₀ ^ k := by dsimp [y₀, k]; rw [← Real.rpow_mul hrpos.le]; congr 1; ring
  have hy0k_lt1 : y₀ ^ k < 1 := Real.rpow_lt_one hy0_pos.le hy0_lt1 (by linarith)
  rw [hs2p, hr2p]
  set f : ℝ → ℝ := fun u ↦ (1 - u ^ k) / (1 - y₀ ^ k) - (1 - u) / (1 - y₀)
  set f' : ℝ → ℝ := fun u ↦ -k * u ^ (k - 1) / (1 - y₀ ^ k) + 1 / (1 - y₀)
  set f'' : ℝ → ℝ := fun u ↦ -k * (k - 1) * u ^ (k - 2) / (1 - y₀ ^ k)
  have hf'_hd : ∀ u ∈ Icc y₀ 1, HasDerivAt f (f' u) u := fun u hu ↦ by
    have h1 := ((hasDerivAt_const u (1 : ℝ)).sub
      ((hasDerivAt_id' u).rpow_const (p := k) (Or.inl (hy0_pos.trans_le hu.1).ne'))).div_const
      (1 - y₀ ^ k)
    refine (h1.sub (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).div_const
      (1 - y₀))).congr_deriv ?_; dsimp [f']; ring
  have hf''_hd : ∀ u ∈ Ioo y₀ 1, HasDerivAt f' (f'' u) u := fun u hu ↦ by
    have h1 := (((hasDerivAt_id' u).rpow_const (p := k - 1)
      (Or.inl (hy0_pos.trans hu.1).ne')).const_mul (-k)).div_const (1 - y₀ ^ k)
    refine (h1.add_const _).congr_deriv ?_; rw [show k - 1 - 1 = k - 2 by ring]; dsimp [f'']; ring
  exact sub_nonneg.mp (nonneg_of_deriv2_nonpos hy0_lt1
    (fun u hu ↦ (hf'_hd u hu).continuousAt.continuousWithinAt) hf'_hd hf''_hd
    (by dsimp [f]; rw [div_self (sub_ne_zero.mpr hy0k_lt1.ne'),
      div_self (sub_ne_zero.mpr hy0_lt1.ne'), sub_self])
    (by dsimp [f]; rw [Real.one_rpow, sub_self, zero_div, zero_div, sub_self])
    (fun u hu ↦ div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hk))
      (Real.rpow_nonneg (hy0_pos.trans hu.1).le _)) (sub_pos.mpr hy0k_lt1).le) x hx_mem)

private lemma two_mul_y_one_sub_le_rescaledHatRad {p q r y : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q)
    (hr : 1 < r) (hy : y ∈ Ioo (0 : ℝ) 1) : 2 * y * (1 - y) ≤ rescaledHatRad p q r y := by
  have hp_neg : p < 0 := by linarith
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  set s : ℝ := 1 + (r - 1) * y
  have hs_mem : s ∈ Icc 1 r := ⟨by dsimp [s]; nlinarith [hy.1], by dsimp [s]; nlinarith [hy.2]⟩
  have hs_gt1 : 1 < s := by dsimp [s]; nlinarith [hy.1]
  have hs_ltr : s < r := by dsimp [s]; nlinarith [hy.2]
  have h1 := hatRadicandPQ_le_q hp_neg hq hr hs_mem
  have h2 : hatRadicandPQ (-1) 1 r s ≤ hatRadicandPQ p 1 r s := by
    rw [hatRadicandPQ_def, hatRadicandPQ_def, show 2 * (-1 : ℝ) = -2 by norm_num]
    simp only [mul_one, div_one, Real.rpow_one, Real.rpow_two]
    have hden1 : 1 - r ^ (-2 : ℝ) ≠ 0 := one_sub_rpow_ne_zero (by norm_num) hr
    have hdenp : 1 - r ^ (2 * p) ≠ 0 := one_sub_rpow_ne_zero (by linarith) hr
    have hrew : ∀ (α : ℝ), (1 - α ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ 2 +
        (α ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) =
        1 + (1 - α ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ 2 - 1) := fun α ↦ by
      field_simp [hdenp]; ring
    have hrew1 : (1 - s ^ (-2 : ℝ)) / (1 - r ^ (-2 : ℝ)) * r ^ 2 +
        (s ^ (-2 : ℝ) - r ^ (-2 : ℝ)) / (1 - r ^ (-2 : ℝ)) =
        1 + (1 - s ^ (-2 : ℝ)) / (1 - r ^ (-2 : ℝ)) * (r ^ 2 - 1) := by
      field_simp [hden1]; ring
    rw [hrew1, hrew s]
    have hr21 : 0 ≤ r ^ 2 - 1 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right (aWeight_neg_one_le hp hr hs_mem) hr21]
  have hneg1 : hatRadicandPQ (-1) 1 r s = (s ^ 2 - 1) * (r ^ 2 - s ^ 2) / s ^ 2 := by
    rw [hatRadicandPQ_def, mul_one, div_one, Real.rpow_one, show 2 * (-1 : ℝ) = -2 by norm_num,
      Real.rpow_two]
    have hsne : s ≠ 0 := (zero_lt_one.trans hs_gt1).ne'
    have hrne : r ≠ 0 := (zero_lt_one.trans hr).ne'
    have hden1 : r ^ 2 - 1 ≠ 0 := by nlinarith
    have h1r : 1 - (r ^ 2)⁻¹ = (r ^ 2 - 1) / r ^ 2 := by field_simp [hrne]
    rw [Real.rpow_neg (zero_lt_one.trans hs_gt1).le, Real.rpow_two,
      Real.rpow_neg (zero_lt_one.trans hr).le, Real.rpow_two, h1r]
    field_simp [hsne, hden1]; ring
  have hprod : (s ^ 2 - 1) * (r ^ 2 - s ^ 2) / s ^ 2 =
      (r - 1) ^ 2 * y * (1 - y) * (((s + 1) / s) * ((r + s) / s)) := by
    have hs1 : s - 1 = (r - 1) * y := by dsimp [s]; ring
    have hrs : r - s = (r - 1) * (1 - y) := by dsimp [s]; ring
    calc (s ^ 2 - 1) * (r ^ 2 - s ^ 2) / s ^ 2
        = ((s - 1) * (r - s)) * ((s + 1) * (r + s)) / s ^ 2 := by ring
      _ = ((r - 1) ^ 2 * y * (1 - y)) * (((s + 1) / s) * ((r + s) / s)) := by
          rw [hs1, hrs]; field_simp [(zero_lt_one.trans hs_gt1).ne']
  have hfac1 : 1 < (s + 1) / s := (one_lt_div (zero_lt_one.trans hs_gt1)).mpr (by linarith)
  have hfac2 : 2 < (r + s) / s := (lt_div_iff₀ (zero_lt_one.trans hs_gt1)).mpr (by linarith)
  have hfac : 2 ≤ ((s + 1) / s) * ((r + s) / s) := by nlinarith
  have hquad_nn : 0 ≤ (r - 1) ^ 2 * y * (1 - y) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hy.1.le) (sub_nonneg.mpr hy.2.le)
  have hlower : 2 * (r - 1) ^ 2 * y * (1 - y) ≤ hatRadicandPQ p q r s := by
    have hle := mul_le_mul_of_nonneg_left hfac hquad_nn
    rw [← hprod, ← hneg1] at hle; linarith
  rw [rescaledHatRad, le_div_iff₀ (sq_pos_of_pos hr1)]; linarith

private lemma intervalIntegrable_inv_sqrt_two_y_one_sub_y :
    IntervalIntegrable (fun y : ℝ ↦ (Real.sqrt (2 * y * (1 - y)))⁻¹) volume 0 1 := by
  have h01 : IntervalIntegrable (fun y : ℝ ↦ (Real.sqrt (y * (1 - y)))⁻¹) volume 0 1 := by
    have hcomp := (intervalIntegrable_inv_sqrt_sub_mul_sub one_lt_two).1.comp_add_right (1 : ℝ)
    norm_num at hcomp
    exact hcomp.congr fun y _ ↦ by rw [show (2 - (y + 1)) * y = y * (1 - y) by ring]
  refine (h01.const_mul (Real.sqrt 2)⁻¹).congr fun y hy ↦ ?_
  rw [uIoc_of_le zero_le_one] at hy
  have hy_nn : 0 ≤ y * (1 - y) := mul_nonneg hy.1.le (sub_nonneg.mpr hy.2)
  rw [mul_assoc 2, Real.sqrt_mul zero_le_two, mul_inv]

private lemma rescaledHatRad_continuousAt_r {p q r₀ y : ℝ} (hp : p < 0) (hq : 0 < q)
    (hr₀ : 1 < r₀) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun r ↦ rescaledHatRad p q r y) r₀ := by
  set s₀ : ℝ := 1 + (r₀ - 1) * y
  have hs₀_mem : s₀ ∈ Icc 1 r₀ := ⟨by dsimp [s₀]; nlinarith [hy.1], by dsimp [s₀]; nlinarith [hy.2]⟩
  have hden₀ : 1 - r₀ ^ (2 * p) ≠ 0 := one_sub_rpow_ne_zero (mul_ne_zero two_ne_zero hp.ne) hr₀
  have hc_s : ContinuousAt (fun r : ℝ ↦ 1 + (r - 1) * y) r₀ := by fun_prop
  have hc_s2p : ContinuousAt (fun r : ℝ ↦ (1 + (r - 1) * y) ^ (2 * p)) r₀ :=
    hc_s.rpow continuousAt_const (Or.inl (zero_lt_one.trans_le hs₀_mem.1).ne')
  have hc_r2p : ContinuousAt (fun r : ℝ ↦ r ^ (2 * p)) r₀ :=
    continuousAt_id.rpow continuousAt_const (Or.inl (zero_lt_one.trans hr₀).ne')
  have hc_r2q : ContinuousAt (fun r : ℝ ↦ r ^ (2 * q)) r₀ :=
    continuousAt_id.rpow continuousAt_const (Or.inl (zero_lt_one.trans hr₀).ne')
  have hc1 : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) r₀ := continuousAt_const
  have hc_U := (((hc1.sub hc_s2p).div (hc1.sub hc_r2p) hden₀).mul
    hc_r2q).add ((hc_s2p.sub hc_r2p).div (hc1.sub hc_r2p) hden₀)
  exact ((hc_U.rpow continuousAt_const (Or.inl (hatBase_pos hp hq hr₀ hs₀_mem).ne')).sub
    (hc_s.pow 2)).div ((continuousAt_id.sub hc1).pow 2)
    (pow_ne_zero 2 (sub_pos.mpr hr₀).ne')

private lemma ae_ne_one_volume : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by
  rw [ae_iff]; simp [measure_singleton (1 : ℝ)]

private lemma rescaledHatRad_meas (p q r : ℝ) :
    AEStronglyMeasurable (fun y ↦ (Real.sqrt (rescaledHatRad p q r y))⁻¹) volume := by
  have h : Measurable (fun y ↦ (Real.sqrt (rescaledHatRad p q r y))⁻¹) := by
    unfold rescaledHatRad hatRadicandPQ; measurability
  exact h.aestronglyMeasurable

private lemma rescaledHatRad_bound {p q r : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) (hr : 1 < r) :
    ∀ᵐ y ∂volume, y ∈ Ι (0 : ℝ) 1 →
      ‖(Real.sqrt (rescaledHatRad p q r y))⁻¹‖ ≤ (Real.sqrt (2 * y * (1 - y)))⁻¹ := by
  filter_upwards [ae_ne_one_volume] with y hy1 hy
  rw [uIoc_of_le zero_le_one] at hy
  have hy_oo : y ∈ Ioo 0 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hy_oo.1) (sub_pos.mpr hy_oo.2)))
    (Real.sqrt_le_sqrt (two_mul_y_one_sub_le_rescaledHatRad hp hq hr hy_oo))

/-- Continuity of $\hat{\Theta}_{p,q}$ on $(1, \infty)$ for $p \le -1$ and $q \ge 1$. -/
theorem continuousOn_hatThetaPQ {p q : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) :
    ContinuousOn (hatThetaPQ p q) (Ioi 1) := by
  intro r₀ hr₀
  refine ContinuousAt.continuousWithinAt ?_
  have hr₀' : 1 < r₀ := hr₀
  have heq : ∀ᶠ r in 𝓝 r₀,
      hatThetaPQ p q r = ∫ y in (0 : ℝ)..1, (Real.sqrt (rescaledHatRad p q r y))⁻¹ :=
    Filter.Eventually.mono (Ioi_mem_nhds hr₀') fun r hr ↦
      hatThetaPQ_eq_rescaled_integral (by linarith) (by linarith) hr
  rw [continuousAt_congr heq]
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun y ↦ (Real.sqrt (2 * y * (1 - y)))⁻¹) (F := fun r y ↦
      (Real.sqrt (rescaledHatRad p q r y))⁻¹) (a := 0) (b := 1) (x₀ := r₀)
    (Filter.Eventually.mono (Ioi_mem_nhds hr₀') fun r _ ↦ (rescaledHatRad_meas p q r).restrict)
    (Filter.Eventually.mono (Ioi_mem_nhds hr₀') fun r hr ↦ rescaledHatRad_bound hp hq hr)
    intervalIntegrable_inv_sqrt_two_y_one_sub_y ?_
  filter_upwards [ae_ne_one_volume] with y hy1 hy
  rw [uIoc_of_le zero_le_one] at hy
  have hy_oo : y ∈ Ioo 0 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
  have hrad_pos : 0 < rescaledHatRad p q r₀ y :=
    (mul_pos (mul_pos two_pos hy_oo.1) (sub_pos.mpr hy_oo.2)).trans_le
      (two_mul_y_one_sub_le_rescaledHatRad hp hq hr₀' hy_oo)
  exact ((rescaledHatRad_continuousAt_r (by linarith) (by linarith) hr₀' hy_oo).sqrt).inv₀
    (Real.sqrt_pos.mpr hrad_pos).ne'

/-- Limit $\lim_{r \to \infty} \hat{\Theta}_{p,q}(r) = \pi / 2$ for $p \le -1$ and $q \ge 1$. -/
theorem tendsto_hatThetaPQ_atTop {p q : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) :
    Tendsto (hatThetaPQ p q) atTop (𝓝 (Real.pi / 2)) := by
  have heq : hatThetaPQ p q =ᶠ[atTop]
      fun r ↦ ∫ y in (0 : ℝ)..1, (Real.sqrt (rescaledHatRad p q r y))⁻¹ :=
    Filter.Eventually.mono (Ioi_mem_atTop 1) fun r hr ↦
      hatThetaPQ_eq_rescaled_integral (by linarith) (by linarith) hr
  rw [tendsto_congr' heq]
  have hint_lim : ∫ y in (0 : ℝ)..1, (Real.sqrt (1 - y ^ 2))⁻¹ = Real.pi / 2 := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      Real.continuous_arcsin.continuousOn
      (fun x hx ↦ by simpa [one_div] using Real.hasDerivAt_arcsin (by linarith [hx.1]) hx.2.ne)
      (intervalIntegrable_inv_sqrt_one_sub_sq.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc (by norm_num) le_rfl))
    rw [hsub, Real.arcsin_one, Real.arcsin_zero, sub_zero]
  rw [← hint_lim]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun y ↦ (Real.sqrt (2 * y * (1 - y)))⁻¹)
    (F := fun r y ↦ (Real.sqrt (rescaledHatRad p q r y))⁻¹)
    (f := fun y ↦ (Real.sqrt (1 - y ^ 2))⁻¹) (a := 0) (b := 1) (l := atTop)
    (Filter.Eventually.mono (Ioi_mem_atTop 1) fun r _ ↦ (rescaledHatRad_meas p q r).restrict)
    (Filter.Eventually.mono (Ioi_mem_atTop 1) fun r hr ↦ rescaledHatRad_bound hp hq hr)
    intervalIntegrable_inv_sqrt_two_y_one_sub_y ?_
  filter_upwards [ae_ne_one_volume] with y hy1 hy
  rw [uIoc_of_le zero_le_one] at hy
  have hy_oo : y ∈ Ioo 0 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
  have hp_neg : p < 0 := by linarith
  have hq_pos : 0 < q := by linarith
  have hrew : (fun r ↦ rescaledHatRad p q r y) =ᶠ[atTop] fun r ↦
      (r / (r - 1)) ^ 2 *
        ((1 - (1 + (r - 1) * y) ^ (2 * p)) / (1 - r ^ (2 * p)) +
          ((1 + (r - 1) * y) ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) *
            r ^ (-2 * q)) ^ (1 / q) - ((1 + (r - 1) * y) / (r - 1)) ^ 2 := by
    refine Filter.Eventually.mono (Ioi_mem_atTop 1) fun r hr ↦ ?_
    have hrpos : 0 < r := zero_lt_one.trans hr
    set s : ℝ := 1 + (r - 1) * y
    have hs_def : s = 1 + (r - 1) * y := rfl
    have hfac : (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
        (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) = r ^ (2 * q) *
        ((1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) +
          (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (-2 * q)) := by
      have hrr : r ^ (2 * q) * r ^ (-2 * q) = 1 := by
        rw [← Real.rpow_add hrpos, show 2 * q + -2 * q = 0 by ring, Real.rpow_zero]
      calc (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
            (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p))
          = (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
            (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ (2 * q) * r ^ (-2 * q)) := by
              rw [hrr, mul_one]
        _ = _ := by ring
    have hbase_nn : 0 ≤ (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) +
        (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (-2 * q) := by
      have hs_mem : s ∈ Icc 1 r := ⟨by nlinarith [hs_def, hy_oo.1, hr],
        by nlinarith [hs_def, hy_oo.2, hr]⟩
      have hb := hatBase_pos hp_neg hq_pos hr hs_mem
      rw [hfac] at hb
      exact (div_pos hb (Real.rpow_pos_of_pos hrpos _)).le.trans_eq
        (mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hrpos _).ne')
    have hr2q_pow : (r ^ (2 * q)) ^ (1 / q) = r ^ 2 := by
      rw [← Real.rpow_mul hrpos.le, show 2 * q * (1 / q) = ((2 : ℕ) : ℝ) by
        push_cast; field_simp [hq_pos.ne'], Real.rpow_natCast]
    change hatRadicandPQ p q r s / (r - 1) ^ 2 = _
    rw [hatRadicandPQ_def, hfac,
      Real.mul_rpow (Real.rpow_pos_of_pos hrpos _).le hbase_nn, hr2q_pow, hs_def]
    field_simp [(sub_pos.mpr hr).ne']
  have hlim_rad : Tendsto (fun r ↦ rescaledHatRad p q r y) atTop (𝓝 (1 - y ^ 2)) := by
    rw [tendsto_congr' hrew]
    have ht_inv : Tendsto (fun r : ℝ ↦ (r - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    have ht_r1 : Tendsto (fun r : ℝ ↦ r / (r - 1)) atTop (𝓝 1) := by
      have h : (fun r : ℝ ↦ r / (r - 1)) =ᶠ[atTop] fun r : ℝ ↦ 1 + (r - 1)⁻¹ :=
        Filter.Eventually.mono (Ioi_mem_atTop 1) fun r hr ↦ by
          field_simp [(sub_pos.mpr hr).ne']; ring
      simpa using (tendsto_const_nhds.add ht_inv).congr' h.symm
    have ht_s : Tendsto (fun r : ℝ ↦ 1 + (r - 1) * y) atTop atTop :=
      ((tendsto_atTop_add_const_left atTop 1 ((tendsto_id.atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const hy_oo.1)).congr fun r ↦ by
          simp only [id]; ring)
    have ht_s2p : Tendsto (fun r : ℝ ↦ (1 + (r - 1) * y) ^ (2 * p)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * p))).comp ht_s |>.congr fun r ↦ by
        simp [neg_neg]
    have ht_r2p : Tendsto (fun r : ℝ ↦ r ^ (2 * p)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * p))).congr fun r ↦ by simp [neg_neg]
    have ht_r2q : Tendsto (fun r : ℝ ↦ r ^ (-2 * q)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * q)).congr fun r ↦ by congr 1; ring
    have ht_sy : Tendsto (fun r : ℝ ↦ (1 + (r - 1) * y) / (r - 1)) atTop (𝓝 y) := by
      have h : (fun r : ℝ ↦ (1 + (r - 1) * y) / (r - 1)) =ᶠ[atTop] fun r ↦ (r - 1)⁻¹ + y :=
        Filter.Eventually.mono (Ioi_mem_atTop 1) fun r hr ↦ by field_simp [(sub_pos.mpr hr).ne']
      simpa using (ht_inv.add tendsto_const_nhds).congr' h.symm
    have ht_den : Tendsto (fun r : ℝ ↦ 1 - r ^ (2 * p)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ht_r2p
    have ht_inner : Tendsto (fun r : ℝ ↦
        (1 - (1 + (r - 1) * y) ^ (2 * p)) / (1 - r ^ (2 * p)) +
          ((1 + (r - 1) * y) ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (-2 * q))
        atTop (𝓝 1) := by
      have h1 := (by simpa using tendsto_const_nhds.sub ht_s2p :
        Tendsto (fun r ↦ 1 - (1 + (r - 1) * y) ^ (2 * p)) atTop (𝓝 1)).div ht_den one_ne_zero
      have h2 := ((by simpa using ht_s2p.sub ht_r2p :
        Tendsto (fun r ↦ (1 + (r - 1) * y) ^ (2 * p) - r ^ (2 * p)) atTop (𝓝 0)).div ht_den
          one_ne_zero).mul ht_r2q
      rw [div_one] at h1 h2; rw [zero_mul] at h2
      simpa using h1.add h2
    have ht_pow := ht_inner.rpow (tendsto_const_nhds (x := 1 / q)) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at ht_pow
    simpa using ((ht_r1.pow 2).mul ht_pow).sub (ht_sy.pow 2)
  exact (hlim_rad.sqrt).inv₀ (Real.sqrt_pos.mpr (by nlinarith [hy_oo.1, hy_oo.2])).ne'

private lemma concave_sandwich_of_deriv2_bounds {a b m₁ m₂ : ℝ} (hab : a < b) {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf'_hd : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hf''_hd : ∀ s ∈ Ioo a b, HasDerivAt f' (f'' s) s) (ha0 : f a = 0) (hb0 : f b = 0)
    (hlo : ∀ s ∈ Ioo a b, -2 * m₂ ≤ f'' s) (hhi : ∀ s ∈ Ioo a b, f'' s ≤ -2 * m₁) :
    ∀ s ∈ Icc a b, m₁ * (b - s) * (s - a) ≤ f s ∧ f s ≤ m₂ * (b - s) * (s - a) := by
  intro s hs
  have hdq : ∀ m (t : ℝ), HasDerivAt (fun u ↦ m * (b - u) * (u - a)) (m * (b + a - 2 * t)) t :=
    fun m t ↦ ((((hasDerivAt_const t b).fun_sub (hasDerivAt_id' t)).const_mul m).fun_mul
      ((hasDerivAt_id' t).sub_const a)).congr_deriv (by ring)
  have hdq2 : ∀ m (t : ℝ), HasDerivAt (fun u ↦ m * (b + a - 2 * u)) (-2 * m) t := fun m t ↦
    (((hasDerivAt_const t (b + a)).fun_sub ((hasDerivAt_id' t).const_mul 2)).const_mul
      m).congr_deriv (by ring)
  have h1 := nonneg_of_deriv2_nonpos (g := fun t ↦ f t - m₁ * (b - t) * (t - a))
    (g' := fun t ↦ f' t - m₁ * (b + a - 2 * t)) (g'' := fun t ↦ f'' t + 2 * m₁) hab
    (hf_cont.sub (Continuous.continuousOn (by fun_prop)))
    (fun t ht ↦ (hf'_hd t ht).fun_sub (hdq m₁ t))
    (fun t ht ↦ ((hf''_hd t ht).fun_sub (hdq2 m₁ t)).congr_deriv (by ring))
    (by simp [ha0]) (by simp [hb0]) (fun t ht ↦ by linarith [hhi t ht]) s hs
  have h2 := nonneg_of_deriv2_nonpos (g := fun t ↦ m₂ * (b - t) * (t - a) - f t)
    (g' := fun t ↦ m₂ * (b + a - 2 * t) - f' t) (g'' := fun t ↦ -2 * m₂ - f'' t) hab
    ((Continuous.continuousOn (by fun_prop)).sub hf_cont)
    (fun t ht ↦ (hdq m₂ t).fun_sub (hf'_hd t ht))
    (fun t ht ↦ ((hdq2 m₂ t).fun_sub (hf''_hd t ht)).congr_deriv (by ring))
    (by simp [ha0]) (by simp [hb0]) (fun t ht ↦ by linarith [hlo t ht]) s hs
  exact ⟨sub_nonneg.mp h1, sub_nonneg.mp h2⟩

/-- Limit $\lim_{r \to 1^+} \hat{\Theta}_{p,q}(r) = \pi / \sqrt{2q - 2p}$ for $p \le -1$ and
$q \ge 1$. -/
theorem tendsto_hatThetaPQ_nhdsGT_one {p q : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) :
    Tendsto (hatThetaPQ p q) (𝓝[>] 1) (𝓝 (Real.pi / Real.sqrt (2 * q - 2 * p))) := by
  have hp_neg : p < 0 := by linarith
  have hq_pos : 0 < q := by linarith
  set A : ℝ := 2 * q - 2 * p
  have hA_pos : 0 < A := by dsimp [A]; linarith
  set Φ : ℝ × ℝ × ℝ → ℝ := fun w ↦
    w.1 * (2 * p - 1) * w.2.1 ^ (2 * p - 2) * w.2.2 ^ (1 / q - 1) +
      (1 - q) * w.1 ^ 2 * w.2.1 ^ (4 * p - 2) * w.2.2 ^ (1 / q - 2) - 2
  have hΦ_val : Φ (2, 1, 1) = -2 * A := by dsimp [Φ, A]; simp; ring
  have hΦ_cont : ContinuousAt Φ (2, 1, 1) :=
    (((((continuousAt_fst.mul continuousAt_const).mul
      (continuousAt_snd.fst.rpow continuousAt_const (Or.inl one_ne_zero))).mul
      (continuousAt_snd.snd.rpow continuousAt_const (Or.inl one_ne_zero))).add
      ((((continuousAt_const.mul (continuousAt_fst.pow 2)).mul
        (continuousAt_snd.fst.rpow continuousAt_const (Or.inl one_ne_zero))).mul
        (continuousAt_snd.snd.rpow continuousAt_const (Or.inl one_ne_zero))))).sub
      continuousAt_const)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ_lim, hδ_lim, hb_lim⟩ := Metric.continuousAt_iff.mp
    (continuousAt_const.div continuousAt_id.sqrt (Real.sqrt_pos.mpr hA_pos).ne' :
      ContinuousAt (fun x : ℝ ↦ Real.pi / Real.sqrt x) A) ε hε
  set η : ℝ := min (A / 2) (δ_lim / 2)
  have hη_pos : 0 < η := lt_min (half_pos hA_pos) (half_pos hδ_lim)
  obtain ⟨δ_Φ, hδ_Φ, hb_Φ⟩ := Metric.continuousAt_iff.mp hΦ_cont (2 * η) (by linarith)
  have ht_rpow : ∀ e : ℝ, Tendsto (fun r : ℝ ↦ r ^ e) (𝓝[>] 1) (𝓝 1) := fun e ↦ by
    simpa using (continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero)).tendsto.mono_left
      nhdsWithin_le_nhds
  have ht_2r : Tendsto (fun r : ℝ ↦ 2 * r ^ (2 * q - 2 * p)) (𝓝[>] 1) (𝓝 2) := by
    simpa using tendsto_const_nhds.mul (ht_rpow (2 * q - 2 * p))
  have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r ∧ dist r 1 < δ_Φ ∧
      dist (r ^ (2 * q)) 1 < δ_Φ ∧ dist (2 * r ^ (2 * q - 2 * p)) 2 < δ_Φ :=
    (eventually_mem_nhdsWithin).and
      ((tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id.tendsto |>.eventually
          (Metric.ball_mem_nhds 1 hδ_Φ)).and
        (((ht_rpow (2 * q)).eventually (Metric.ball_mem_nhds 1 hδ_Φ)).and
          (ht_2r.eventually (Metric.ball_mem_nhds 2 hδ_Φ))))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_spec⟩ := hev
  refine ⟨δ, hδ, fun r hr_gt hr_dist ↦ ?_⟩
  obtain ⟨hr, hr_d, hr2q_d, hr2qp_d⟩ := hδ_spec hr_dist hr_gt
  set α : ℝ := (-2 * p / q) * ((r ^ (2 * q) - 1) / (1 - r ^ (2 * p)))
  obtain ⟨ξ, hξ, hα_eq⟩ := alpha_ratio_eq_rpow hp_neg hq_pos hr
  have hα_lo : 2 ≤ α := by
    dsimp [α]; rw [hα_eq]; linarith [Real.one_lt_rpow hξ.1 (by linarith : 0 < 2 * q - 2 * p)]
  have hα_hi : α ≤ 2 * r ^ (2 * q - 2 * p) := by
    dsimp [α]; rw [hα_eq]; exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_lt_one.trans hξ.1).le hξ.2.le (by linarith)) zero_le_two
  set U : ℝ → ℝ := fun s ↦ (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * r ^ (2 * q) +
    (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p))
  set f' : ℝ → ℝ := fun s ↦ α * s ^ (2 * p - 1) * U s ^ (1 / q - 1) - 2 * s
  set f'' : ℝ → ℝ := fun s ↦ Φ (α, s, U s)
  have hf'_hd : ∀ s ∈ Icc 1 r, HasDerivAt (hatRadicandPQ p q r) (f' s) s :=
    fun s hs ↦ hatRadicandPQ_hasDerivAt hp_neg hq_pos hr hs
  have hf''_hd : ∀ s ∈ Ioo 1 r, HasDerivAt f' (f'' s) s := fun s hs ↦ by
    have hspos : 0 < s := zero_lt_one.trans hs.1
    have hUpos := hatBase_pos hp_neg hq_pos hr (Ioo_subset_Icc_self hs)
    have hden : 1 - r ^ (2 * p) ≠ 0 := one_sub_rpow_ne_zero (mul_ne_zero two_ne_zero hp_neg.ne) hr
    have hd_s2p : HasDerivAt (fun t : ℝ ↦ t ^ (2 * p)) (2 * p * s ^ (2 * p - 1)) s := by
      simpa [mul_comm] using (hasDerivAt_id' s).rpow_const (p := 2 * p) (Or.inl hspos.ne')
    have hd_U : HasDerivAt U (q * α * s ^ (2 * p - 1)) s := by
      have h1 := (((hasDerivAt_const s (1 : ℝ)).sub hd_s2p).div_const (1 - r ^ (2 * p))).mul_const
        (r ^ (2 * q))
      have h2 := (hd_s2p.sub_const (r ^ (2 * p))).div_const (1 - r ^ (2 * p))
      convert h1.add h2 using 1; dsimp [α]; field_simp [hq_pos.ne', hden]; ring
    have hd_s2p1 : HasDerivAt (fun t : ℝ ↦ t ^ (2 * p - 1)) ((2 * p - 1) * s ^ (2 * p - 2)) s := by
      refine (hasDerivAt_id' s).rpow_const (p := 2 * p - 1) (Or.inl hspos.ne') |>.congr_deriv ?_
      rw [show 2 * p - 1 - 1 = 2 * p - 2 by ring]; ring
    have hd_Uq : HasDerivAt (fun t : ℝ ↦ U t ^ (1 / q - 1))
        ((1 / q - 1) * U s ^ (1 / q - 2) * (q * α * s ^ (2 * p - 1))) s := by
      refine hd_U.rpow_const (p := 1 / q - 1) (Or.inl hUpos.ne') |>.congr_deriv ?_
      rw [show 1 / q - 1 - 1 = 1 / q - 2 by ring]; ring
    refine (((hd_s2p1.const_mul α).mul hd_Uq).sub ((hasDerivAt_id' s).const_mul 2)).congr_deriv ?_
    have hs_pow : s ^ (2 * p - 1) * s ^ (2 * p - 1) = s ^ (4 * p - 2) := by
      rw [← Real.rpow_add hspos]; congr 1; ring
    have hcoeff : (1 / q - 1) * q = 1 - q := by field_simp [hq_pos.ne']
    dsimp [f'', Φ]; rw [← hs_pow, ← hcoeff]; ring
  have hΦ_bound : ∀ s ∈ Ioo 1 r, -2 * (A + η) ≤ f'' s ∧ f'' s ≤ -2 * (A - η) := fun s hs ↦ by
    have hden : 0 < 1 - r ^ (2 * p) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))
    have hr2p_le : r ^ (2 * p) ≤ s ^ (2 * p) :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hs.1) hs.2.le (by linarith)
    have hs2p_le : s ^ (2 * p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.1.le (by linarith)
    have ha0 : 0 ≤ (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) := div_nonneg (by linarith) hden.le
    have h1a0 : 0 ≤ (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) :=
      div_nonneg (by linarith) hden.le
    have hsum : (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) +
        (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
    have hr2q : 1 ≤ r ^ (2 * q) := Real.one_le_rpow hr.le (by linarith)
    have hU_lo : 1 ≤ U s := by dsimp [U]; nlinarith
    have hU_hi : U s ≤ r ^ (2 * q) := by dsimp [U]; nlinarith
    have hd1 : dist α 2 < δ_Φ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      have h2 : dist (2 * r ^ (2 * q - 2 * p)) 2 = 2 * r ^ (2 * q - 2 * p) - 2 := by
        rw [Real.dist_eq, abs_of_nonneg]
        linarith [Real.one_le_rpow hr.le (by linarith : 0 ≤ 2 * q - 2 * p)]
      linarith
    have hd2 : dist s 1 < δ_Φ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      have h2 : dist r 1 = r - 1 := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr)]
      linarith [hs.2]
    have hd3 : dist (U s) 1 < δ_Φ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      have h2 : dist (r ^ (2 * q)) 1 = r ^ (2 * q) - 1 := by
        rw [Real.dist_eq, abs_of_nonneg]
        linarith [Real.one_le_rpow hr.le (by linarith : 0 ≤ 2 * q)]
      linarith
    have hdist_w : dist (α, s, U s) (2, 1, 1) < δ_Φ := max_lt hd1 (max_lt hd2 hd3)
    have hbd := hb_Φ hdist_w
    rw [hΦ_val, Real.dist_eq] at hbd
    exact ⟨by linarith [(abs_lt.mp hbd).1], by linarith [(abs_lt.mp hbd).2]⟩
  have hsand := concave_sandwich_of_deriv2_bounds hr
    (fun s hs ↦ (hf'_hd s hs).continuousAt.continuousWithinAt) hf'_hd hf''_hd
    (hatRadicandPQ_at_one hp_neg hr) (hatRadicandPQ_at_right hp_neg hq_pos.ne' hr)
    (fun s hs ↦ (hΦ_bound s hs).1) (fun s hs ↦ (hΦ_bound s hs).2)
  have hm1_pos : 0 < A - η := by linarith [min_le_left (A / 2) (δ_lim / 2)]
  have hm2_pos : 0 < A + η := by linarith
  have hconst_int : ∀ m > 0, Real.pi / Real.sqrt m =
      ∫ s in (1 : ℝ)..r, (Real.sqrt m)⁻¹ * (Real.sqrt ((r - s) * (s - 1)))⁻¹ := fun m _ ↦ by
    rw [intervalIntegral.integral_const_mul, (intervalIntegrable_inv_sqrt_sub_mul_sub hr).2,
      div_eq_inv_mul, mul_comm]
  have hth_lo : Real.pi / Real.sqrt (A + η) ≤ hatThetaPQ p q r := by
    rw [hatThetaPQ_def, hconst_int (A + η) hm2_pos]
    refine intervalIntegral.integral_mono_on hr.le
      ((intervalIntegrable_inv_sqrt_sub_mul_sub hr).1.const_mul _)
      (intervalIntegrable_inv_sqrt_hatRadicandPQ hp_neg hq_pos hr) fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hs1; · simp [hatRadicandPQ_at_one hp_neg hr]
    rcases eq_or_lt_of_le hs.2 with rfl | hsr; · simp [hatRadicandPQ_at_right hp_neg hq_pos.ne' hr]
    rw [← mul_inv, ← Real.sqrt_mul hm2_pos.le]
    exact inv_anti₀ (Real.sqrt_pos.mpr (hatRadicandPQ_pos hp_neg hq_pos hr ⟨hs1, hsr⟩))
      (Real.sqrt_le_sqrt (by linarith [(hsand s hs).2]))
  have hth_hi : hatThetaPQ p q r ≤ Real.pi / Real.sqrt (A - η) := by
    rw [hatThetaPQ_def, hconst_int (A - η) hm1_pos]
    refine intervalIntegral.integral_mono_on hr.le
      (intervalIntegrable_inv_sqrt_hatRadicandPQ hp_neg hq_pos hr)
      ((intervalIntegrable_inv_sqrt_sub_mul_sub hr).1.const_mul _) fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.1 with rfl | hs1; · simp [hatRadicandPQ_at_one hp_neg hr]
    rcases eq_or_lt_of_le hs.2 with rfl | hsr; · simp [hatRadicandPQ_at_right hp_neg hq_pos.ne' hr]
    have hprod_pos : 0 < (r - s) * (s - 1) := mul_pos (sub_pos.mpr hsr) (sub_pos.mpr hs1)
    rw [← mul_inv, ← Real.sqrt_mul hm1_pos.le]
    exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hm1_pos hprod_pos))
      (Real.sqrt_le_sqrt (by linarith [(hsand s hs).1]))
  have hη_lt : η < δ_lim := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_lim)
  have hb1 := hb_lim (by rw [Real.dist_eq, show A - η - A = -η by ring, abs_neg,
    abs_of_nonneg hη_pos.le]; exact hη_lt)
  have hb2 := hb_lim (by rw [Real.dist_eq, show A + η - A = η by ring,
    abs_of_nonneg hη_pos.le]; exact hη_lt)
  dsimp only [Pi.div_apply] at hb1 hb2
  rw [Real.dist_eq, abs_lt] at hb1 hb2 ⊢; exact ⟨by linarith, by linarith⟩

/-- Continuity and boundary limits of $\hat{\Theta}_{p,q}$ for $p \le -1$ and $q \ge 1$. -/
theorem prop_6_10 {p q : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) :
    ContinuousOn (hatThetaPQ p q) (Ioi 1) ∧
      Tendsto (hatThetaPQ p q) atTop (𝓝 (Real.pi / 2)) ∧
      Tendsto (hatThetaPQ p q) (𝓝[>] 1) (𝓝 (Real.pi / Real.sqrt (2 * q - 2 * p))) :=
  ⟨continuousOn_hatThetaPQ hp hq, tendsto_hatThetaPQ_atTop hp hq,
    tendsto_hatThetaPQ_nhdsGT_one hp hq⟩

/-- Continuity of $\hat{\Theta}_p$ on $(1, \infty)$ for $p \le -1$. -/
theorem continuousOn_hatThetaP {p : ℝ} (hp : p ≤ -1) : ContinuousOn (hatThetaP p) (Ioi 1) :=
  (continuousOn_hatThetaPQ hp le_rfl).congr fun _ hr ↦ (hatThetaPQ_one hp hr).symm

/-- Limit $\lim_{r \to \infty} \hat{\Theta}_p(r) = \pi / 2$ for $p \le -1$. -/
theorem tendsto_hatThetaP_atTop {p : ℝ} (hp : p ≤ -1) :
    Tendsto (hatThetaP p) atTop (𝓝 (Real.pi / 2)) :=
  (tendsto_hatThetaPQ_atTop hp le_rfl).congr'
    (Filter.Eventually.mono (Ioi_mem_atTop 1) fun _ hr ↦ hatThetaPQ_one hp hr)

/-- Limit $\lim_{r \to 1^+} \hat{\Theta}_p(r) = \pi / \sqrt{2 - 2p}$ for $p \le -1$. -/
theorem tendsto_hatThetaP_nhdsGT_one {p : ℝ} (hp : p ≤ -1) :
    Tendsto (hatThetaP p) (𝓝[>] 1) (𝓝 (Real.pi / Real.sqrt (2 - 2 * p))) := by
  have h := tendsto_hatThetaPQ_nhdsGT_one hp le_rfl
  rw [mul_one] at h
  exact h.congr' (Filter.Eventually.mono eventually_mem_nhdsWithin fun _ hr ↦
    hatThetaPQ_one hp hr)

/-- Continuity and boundary limits of $\hat{\Theta}_p$ for $p \le -1$. -/
theorem prop_4_5 {p : ℝ} (hp : p ≤ -1) :
    ContinuousOn (hatThetaP p) (Ioi 1) ∧
      Tendsto (hatThetaP p) atTop (𝓝 (Real.pi / 2)) ∧
      Tendsto (hatThetaP p) (𝓝[>] 1) (𝓝 (Real.pi / Real.sqrt (2 - 2 * p))) :=
  ⟨continuousOn_hatThetaP hp, tendsto_hatThetaP_atTop hp, tendsto_hatThetaP_nhdsGT_one hp⟩

end Papers.arxiv_2405_04301
