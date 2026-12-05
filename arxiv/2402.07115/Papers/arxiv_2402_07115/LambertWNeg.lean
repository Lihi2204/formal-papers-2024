module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Simple error bounds for an
   asymptotic expansion of the partition function", arXiv:2402.07115,
   https://arxiv.org/abs/2402.07115, DOI: https://doi.org/10.1007/s11139-024-00958-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lower Real Branch $W_{-1}$ of the Lambert $W$ Function

This module defines the lower real branch `Papers.arxiv_2402_07115.lambertWNeg` ($W_{-1}$) of
the Lambert $W$ function as the inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$,
and establishes its functional equations, strict anti-monotonicity, order equivalences, logarithmic
asymptotic $W_{-1}(x) \sim \ln(-x)$ as $x \to 0^{-}$, and lower domain boundary sharpness.

## Main declarations

* `Papers.arxiv_2402_07115.lambertWNeg`, `Papers.arxiv_2402_07115.lambertWNeg_def`:
  lower real branch $W_{-1}$ via `Function.invFunOn` of $w \mapsto w e^w$ on `Set.Iic (-1)`.
* `Papers.arxiv_2402_07115.lambertWNeg_le_neg_one`,
  `Papers.arxiv_2402_07115.lambertWNeg_lt_zero`,
  `Papers.arxiv_2402_07115.lambertWNeg_mul_exp`,
  `Papers.arxiv_2402_07115.lambertWNeg_mul_exp_self`,
  `Papers.arxiv_2402_07115.lambertWNeg_eq_iff`,
  `Papers.arxiv_2402_07115.lambertWNeg_neg_exp_neg_one`:
  branch range, left and right inverse laws, uniqueness, and $W_{-1}(-e^{-1}) = -1$.
* `Papers.arxiv_2402_07115.lambertWNeg_strictAntiOn`,
  `Papers.arxiv_2402_07115.lambertWNeg_antiOn`,
  `Papers.arxiv_2402_07115.lambertWNeg_le_iff`,
  `Papers.arxiv_2402_07115.le_lambertWNeg_iff`,
  `Papers.arxiv_2402_07115.lambertWNeg_lt_iff`,
  `Papers.arxiv_2402_07115.lt_lambertWNeg_iff`,
  `Papers.arxiv_2402_07115.le_mul_exp_of_le_lambertWNeg`:
  strict anti-monotonicity and exact order characterizations on $[-e^{-1}, 0)$.
* `Papers.arxiv_2402_07115.lambertWNeg_add_log_neg_eq_log_neg`,
  `Papers.arxiv_2402_07115.tendsto_lambertWNeg_atBot`,
  `Papers.arxiv_2402_07115.tendsto_neg_lambertWNeg_atTop`,
  `Papers.arxiv_2402_07115.tendsto_lambertWNeg_div_log_neg`,
  `Papers.arxiv_2402_07115.isEquivalent_lambertWNeg_log_neg`:
  logarithmic identity, divergence to $-\infty$, and $W_{-1}(x) \sim \ln(-x)$ as $x \to 0^{-}$.
* `Papers.arxiv_2402_07115.not_exists_mul_exp_eq_of_lt_neg_exp_neg_one`:
  domain-boundary sharpness below $-e^{-1}$.

## Source correspondence

* `main.tex` (`arXiv:2402.07115`):
  - Lines 108--114, 291--295: lower Lambert $W$ branch $W_{-1}$, its monotonicity properties,
    and the first-order asymptotic $W_{-1}(x) \sim \ln(-x)$ as $x \to 0^{-}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_07115

open Asymptotics Filter Real Set
open scoped Asymptotics Topology

/-! ### Private properties of `w ↦ w * exp w` on `(-∞, -1]` -/

private lemma hasStrictDerivAt_mul_exp_neg (w : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ t * exp t) ((w + 1) * exp w) w := by
  have h : HasStrictDerivAt (fun t : ℝ ↦ t * exp t) (1 * exp w + w * exp w) w :=
    (hasStrictDerivAt_id w).mul (hasStrictDerivAt_exp w)
  convert h using 1
  ring

private lemma continuous_mul_exp_neg : Continuous fun w : ℝ ↦ w * exp w :=
  continuous_id.mul continuous_exp

private lemma strictAntiOn_mul_exp : StrictAntiOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1))
    continuous_mul_exp_neg.continuousOn fun w hw ↦ ?_
  rw [interior_Iic] at hw
  rw [(hasStrictDerivAt_mul_exp_neg w).hasDerivAt.deriv]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hw]) (exp_pos w)

private lemma neg_exp_neg_one_le_mul_exp (u : ℝ) : -exp (-1) ≤ u * exp u := by
  have h : -u ≤ exp (-1 - u) := by linarith [add_one_le_exp (-1 - u)]
  rw [exp_sub, le_div_iff₀ (exp_pos u)] at h
  linarith

private lemma mapsTo_mul_exp_neg :
    MapsTo (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro w hw
  have hw0 : w < 0 := lt_of_le_of_lt hw (by norm_num)
  exact ⟨neg_exp_neg_one_le_mul_exp w, mul_neg_of_neg_of_pos hw0 (exp_pos w)⟩

private lemma surjOn_mul_exp_neg :
    SurjOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) (Ico (-exp (-1)) 0) := by
  intro x hx
  set t : ℝ := max 1 (4 / (-x))
  have ht1 : 1 ≤ t := le_max_left 1 (4 / (-x))
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hnegx : 0 < -x := neg_pos.mpr hx.2
  have h4x : 4 / (-x) ≤ t := le_max_right 1 (4 / (-x))
  have hexp_half : t / 2 ≤ exp (t / 2) := by linarith [add_one_le_exp (t / 2)]
  have hexp_sq : (t / 2) ^ 2 ≤ exp t := by
    have hpow := mul_self_le_mul_self (by positivity : 0 ≤ t / 2) hexp_half
    rwa [← sq, ← exp_add, add_halves] at hpow
  have ht_mul_ge : x ≤ (-t) * exp (-t) := by
    have hmul : -x * (t ^ 2 / 4) ≤ -x * exp t := by
      gcongr
      linarith [hexp_sq]
    have hxt : t ≤ -x * (t ^ 2 / 4) := by
      have hdiv : 4 ≤ -x * t := (div_le_iff₀' hnegx).mp h4x
      calc t = (4 * t) / 4 := by ring
        _ ≤ ((-x * t) * t) / 4 := by gcongr
        _ = -x * (t ^ 2 / 4) := by ring
    have hle : t * (exp t)⁻¹ ≤ -x := by
      rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos t)]
      linarith
    rw [exp_neg, neg_mul]
    linarith
  set b : ℝ := -t
  have hb_le : b ≤ -1 := by linarith
  have hmem : x ∈ Icc ((-1 : ℝ) * exp (-1)) (b * exp b) :=
    ⟨by simpa using hx.1, ht_mul_ge⟩
  obtain ⟨w, hwIcc, hw⟩ :=
    intermediate_value_Icc' hb_le continuous_mul_exp_neg.continuousOn hmem
  exact ⟨w, hwIcc.2, hw⟩

/-! ### Definition and basic properties -/

/-- The lower real branch $W_{-1}$ of the Lambert $W$ function on $\mathbb{R}$, defined as the
inverse of $w \mapsto w e^w$ on $(-\infty, -1]$ onto $[-e^{-1}, 0)$. -/
noncomputable def lambertWNeg (x : ℝ) : ℝ :=
  Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x

/-- Definitional unfolding of `lambertWNeg`. -/
theorem lambertWNeg_def (x : ℝ) :
    lambertWNeg x = Function.invFunOn (fun w : ℝ ↦ w * exp w) (Iic (-1)) x := by
  rfl

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) \le -1$. -/
theorem lambertWNeg_le_neg_one {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x ≤ -1 :=
  Function.invFunOn_mem (surjOn_mul_exp_neg ⟨hx₁, hx₂⟩)

/-- For every $x \in [-e^{-1}, 0)$, the lower branch satisfies $W_{-1}(x) < 0$. -/
theorem lambertWNeg_lt_zero {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x < 0 :=
  lt_of_le_of_lt (lambertWNeg_le_neg_one hx₁ hx₂) (by norm_num)

/-- Defining functional equation of the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) e^{W_{-1}(x)} = x$. -/
theorem lambertWNeg_mul_exp {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x * exp (lambertWNeg x) = x :=
  Function.invFunOn_eq (surjOn_mul_exp_neg ⟨hx₁, hx₂⟩)

/-- Left inverse property of the lower Lambert $W$ branch: for every $w \le -1$,
$W_{-1}(w e^w) = w$. -/
theorem lambertWNeg_mul_exp_self {w : ℝ} (hw : w ≤ -1) : lambertWNeg (w * exp w) = w := by
  have hx := mapsTo_mul_exp_neg hw
  exact strictAntiOn_mul_exp.injOn (lambertWNeg_le_neg_one hx.1 hx.2) hw
    (lambertWNeg_mul_exp hx.1 hx.2)

/-- Characterization of the lower Lambert $W$ branch on $[-e^{-1}, 0)$: for $x \in [-e^{-1}, 0)$
and $w \le -1$, $W_{-1}(x) = w$ if and only if $w e^w = x$. -/
theorem lambertWNeg_eq_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    lambertWNeg x = w ↔ w * exp w = x := by
  constructor
  · rintro rfl
    exact lambertWNeg_mul_exp hx₁ hx₂
  · rintro rfl
    exact lambertWNeg_mul_exp_self hw

/-- Branch-point value of the lower Lambert $W$ branch: $W_{-1}(-e^{-1}) = -1$. -/
@[simp, grind =]
theorem lambertWNeg_neg_exp_neg_one : lambertWNeg (-exp (-1)) = -1 := by
  simpa using lambertWNeg_mul_exp_self (w := -1) le_rfl

/-! ### Anti-monotonicity and order equivalences -/

/-- The lower Lambert $W$ branch is strictly decreasing on $[-e^{-1}, 0)$. -/
theorem lambertWNeg_strictAntiOn : StrictAntiOn lambertWNeg (Ico (-exp (-1)) 0) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hmono : lambertWNeg y * exp (lambertWNeg y) ≤ lambertWNeg x * exp (lambertWNeg x) :=
    strictAntiOn_mul_exp.antitoneOn (lambertWNeg_le_neg_one hx.1 hx.2)
      (lambertWNeg_le_neg_one hy.1 hy.2) hle
  rw [lambertWNeg_mul_exp hy.1 hy.2, lambertWNeg_mul_exp hx.1 hx.2] at hmono
  linarith

/-- The lower Lambert $W$ branch is antitone on $[-e^{-1}, 0)$. -/
theorem lambertWNeg_antiOn : AntitoneOn lambertWNeg (Ico (-exp (-1)) 0) :=
  lambertWNeg_strictAntiOn.antitoneOn

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$W_{-1}(x) \le w \iff w e^w \le x$. -/
theorem lambertWNeg_le_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    lambertWNeg x ≤ w ↔ w * exp w ≤ x := by
  have hxw := mapsTo_mul_exp_neg hw
  constructor
  · intro h
    calc w * exp w ≤ lambertWNeg x * exp (lambertWNeg x) :=
          strictAntiOn_mul_exp.antitoneOn (lambertWNeg_le_neg_one hx₁ hx₂) hw h
      _ = x := lambertWNeg_mul_exp hx₁ hx₂
  · intro h
    calc lambertWNeg x ≤ lambertWNeg (w * exp w) :=
          lambertWNeg_antiOn hxw ⟨hx₁, hx₂⟩ h
      _ = w := lambertWNeg_mul_exp_self hw

/-- Order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$w \le W_{-1}(x) \iff x \le w e^w$. -/
theorem le_lambertWNeg_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    w ≤ lambertWNeg x ↔ x ≤ w * exp w := by
  have hxw := mapsTo_mul_exp_neg hw
  constructor
  · intro h
    calc x = lambertWNeg x * exp (lambertWNeg x) := (lambertWNeg_mul_exp hx₁ hx₂).symm
      _ ≤ w * exp w := strictAntiOn_mul_exp.antitoneOn hw (lambertWNeg_le_neg_one hx₁ hx₂) h
  · intro h
    calc w = lambertWNeg (w * exp w) := (lambertWNeg_mul_exp_self hw).symm
      _ ≤ lambertWNeg x := lambertWNeg_antiOn ⟨hx₁, hx₂⟩ hxw h

/-- Strict order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$W_{-1}(x) < w \iff w e^w < x$. -/
theorem lambertWNeg_lt_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    lambertWNeg x < w ↔ w * exp w < x := by
  rw [← not_le, ← not_le, le_lambertWNeg_iff hx₁ hx₂ hw]

/-- Strict order characterization: for $x \in [-e^{-1}, 0)$ and $w \le -1$,
$w < W_{-1}(x) \iff x < w e^w$. -/
theorem lt_lambertWNeg_iff {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) (hw : w ≤ -1) :
    w < lambertWNeg x ↔ x < w * exp w := by
  rw [← not_le, ← not_le, lambertWNeg_le_iff hx₁ hx₂ hw]

/-- One-sided threshold inequality without an explicit $w \le -1$ premise: for $x \in [-e^{-1}, 0)$
and any $w \le W_{-1}(x)$, one has $x \le w e^w$. -/
theorem le_mul_exp_of_le_lambertWNeg {x w : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0)
    (hw : w ≤ lambertWNeg x) : x ≤ w * exp w :=
  (le_lambertWNeg_iff hx₁ hx₂ (hw.trans (lambertWNeg_le_neg_one hx₁ hx₂))).mp hw

/-! ### Logarithmic identity, asymptotics as `x → 0⁻`, and domain sharpness -/

/-- Logarithmic identity for the lower Lambert $W$ branch: for every $x \in [-e^{-1}, 0)$,
$W_{-1}(x) + \ln(-W_{-1}(x)) = \ln(-x)$. -/
theorem lambertWNeg_add_log_neg_eq_log_neg {x : ℝ} (hx₁ : -exp (-1) ≤ x) (hx₂ : x < 0) :
    lambertWNeg x + log (-lambertWNeg x) = log (-x) := by
  have hWneg : 0 < -lambertWNeg x := neg_pos.mpr (lambertWNeg_lt_zero hx₁ hx₂)
  have hmul : (-lambertWNeg x) * exp (lambertWNeg x) = -x := by
    rw [neg_mul, lambertWNeg_mul_exp hx₁ hx₂]
  calc lambertWNeg x + log (-lambertWNeg x)
      = log (exp (lambertWNeg x)) + log (-lambertWNeg x) := by rw [log_exp]
    _ = log (-lambertWNeg x) + log (exp (lambertWNeg x)) := add_comm _ _
    _ = log ((-lambertWNeg x) * exp (lambertWNeg x)) :=
      (log_mul hWneg.ne' (exp_ne_zero _)).symm
    _ = log (-x) := by rw [hmul]

/-- The lower Lambert $W$ branch diverges to $-\infty$ as $x \to 0^{-}$. -/
theorem tendsto_lambertWNeg_atBot : Tendsto lambertWNeg (𝓝[<] 0) atBot := by
  rw [tendsto_atBot]
  intro M
  set w : ℝ := min (-1) M
  have hw : w ≤ -1 := min_le_left (-1) M
  have hwM : w ≤ M := min_le_right (-1) M
  have hxw := mapsTo_mul_exp_neg hw
  filter_upwards [Ioo_mem_nhdsLT hxw.2] with x hx
  have hx' : -exp (-1) ≤ x ∧ x < 0 := ⟨hxw.1.trans hx.1.le, hx.2⟩
  calc lambertWNeg x ≤ lambertWNeg (w * exp w) :=
        lambertWNeg_antiOn hxw hx' hx.1.le
    _ = w := lambertWNeg_mul_exp_self hw
    _ ≤ M := hwM

/-- Negated lower branch $-W_{-1}(x)$ diverges to $+\infty$ as $x \to 0^{-}$. -/
theorem tendsto_neg_lambertWNeg_atTop :
    Tendsto (fun x : ℝ ↦ -lambertWNeg x) (𝓝[<] 0) atTop :=
  tendsto_neg_atBot_atTop.comp tendsto_lambertWNeg_atBot

/-- First-order asymptotic as $x \to 0^{-}$: $W_{-1}(x) / \ln(-x) \to 1$. -/
theorem tendsto_lambertWNeg_div_log_neg :
    Tendsto (fun x : ℝ ↦ lambertWNeg x / log (-x)) (𝓝[<] 0) (𝓝 1) := by
  have hlog_div : Tendsto (fun u : ℝ ↦ log u / u) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hnegW : Tendsto (fun x : ℝ ↦ log (-lambertWNeg x) / (-lambertWNeg x)) (𝓝[<] 0) (𝓝 0) :=
    hlog_div.comp tendsto_neg_lambertWNeg_atTop
  have hdiv : Tendsto (fun x : ℝ ↦ 1 - log (-lambertWNeg x) / (-lambertWNeg x))
      (𝓝[<] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hnegW
  have hrecip : Tendsto (fun x : ℝ ↦ log (-x) / lambertWNeg x) (𝓝[<] 0) (𝓝 1) := by
    refine hdiv.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (exp_pos (-1)))] with x hx
    have hx' : -exp (-1) ≤ x ∧ x < 0 := ⟨hx.1.le, hx.2⟩
    have hW0 : lambertWNeg x ≠ 0 := (lambertWNeg_lt_zero hx'.1 hx'.2).ne
    have hlog := lambertWNeg_add_log_neg_eq_log_neg hx'.1 hx'.2
    rw [← hlog]
    field_simp [hW0]
    ring
  simpa using hrecip.inv₀ one_ne_zero

/-- Asymptotic equivalence as $x \to 0^{-}$: $W_{-1}(x) \sim \ln(-x)$. -/
theorem isEquivalent_lambertWNeg_log_neg :
    lambertWNeg ~[𝓝[<] 0] (fun x : ℝ ↦ log (-x)) :=
  isEquivalent_of_tendsto_one tendsto_lambertWNeg_div_log_neg

/-- Domain sharpness below $-e^{-1}$: for every $x < -e^{-1}$, no real $w$ satisfies $w e^w = x$. -/
theorem not_exists_mul_exp_eq_of_lt_neg_exp_neg_one {x : ℝ} (hx : x < -exp (-1)) :
    ¬ ∃ w : ℝ, w * exp w = x := by
  rintro ⟨w, hw⟩
  linarith [neg_exp_neg_one_le_mul_exp w]

end Papers.arxiv_2402_07115
