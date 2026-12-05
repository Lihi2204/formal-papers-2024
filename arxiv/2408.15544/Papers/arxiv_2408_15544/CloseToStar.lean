module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain, "Sharp
   radius of concavity for certain classes of analytic functions", arXiv:2408.15544,
   https://arxiv.org/abs/2408.15544v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15544.CloseToStarDistortion

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.Herglotz

/-!
# Sharp Radius of Concavity for Close-to-Star Functions

This module formalizes Theorem 6.1, its sharp Herglotz-measure repair, and exact
refutations of the source paper's sharpness claim and extremal candidate from Section 6 of Molla
Basir Ahamed and Rajesh Hossain, *Sharp radius of concavity for certain classes of analytic
functions* (`arXiv:2408.15544v1`, lines 458–514), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_15544.re_one_add_mul_deriv_deriv_div_le_of_isCloseToStarId`: pre-Schwarzian
  real-part upper bound from the Herglotz–Robertson disc estimate on $B(0, \sqrt{2} - 1)$.
- `Papers.arxiv_2408_15544.closeToStarPaperPhi6`,
  `Papers.arxiv_2408_15544.closeToStarRobertsonPhi6`,
  `Papers.arxiv_2408_15544.closeToStarPaperRadius`,
  `Papers.arxiv_2408_15544.closeToStarRobertsonRadius`,
  `Papers.arxiv_2408_15544.isConcaveAtRadius_closeToStarRobertsonRadius`,
  `Papers.arxiv_2408_15544.isConcaveAtRadius_closeToStarPaperRadius`,
  `Papers.arxiv_2408_15544.closeToStarPaperRadius_lt_robertsonRadius`,
  `Papers.arxiv_2408_15544.closeToStarPaperRadius_lt_radiusOfConcavity`: the source paper's
  quartic $\Phi_6$, the corrected Robertson quartic, the positivity half of Theorem 6.1, and a
  universal refutation of the sharpness claim of Theorem 6.1 for every $1 < A$.
- `Papers.arxiv_2408_15544.re_one_add_mul_deriv_deriv_div_le_sharp_of_isCloseToStarId`,
  `Papers.arxiv_2408_15544.closeToStarSharpPhi6`,
  `Papers.arxiv_2408_15544.closeToStarSharpRadius`,
  `Papers.arxiv_2408_15544.radiusOfConcavity_isCloseToStarId`,
  `Papers.arxiv_2408_15544.closeToStarRobertsonRadius_lt_sharpRadius`: the exact sharp
  pre-Schwarzian bound over all Herglotz probability measures on $B(0, 2/25]$, the sharp quartic
  and unique root, and the exact sharp radius of concavity for `IsCloseToStarId` for all
  $A \in (1, 2]$, attained by `closeToStarExtremalMinus`.
- `Papers.arxiv_2408_15544.re_concavityFun_closeToStarExtremalPlus_neg_ofReal_pos`,
  `Papers.arxiv_2408_15544.radiusOfConcavity_isCloseToStarId_le_sqrt_two_sub_one`: refutation of
  the source paper's sharpness candidate $f_+(z) = z(1+z)/(1-z)$ along $z = -r$ on
  $[0, \sqrt{2} - 1)$ and the universal upper bound $\sqrt{2} - 1$ for all $1 < A$.

## Source correspondence

In `main.tex` (Section 6, lines 458–514):

- Theorem 6.1 (`\label{Th-6.1}`, lines 458–464 and 484–501):
  `re_one_add_mul_deriv_deriv_div_le_of_isCloseToStarId`, `closeToStarPaperPhi6`,
  `closeToStarPaperRadius`, `closeToStarPaperRadius_spec`,
  `isConcaveAtRadius_closeToStarPaperRadius`.
- Repaired sharp radius of concavity and refutations of the sharpness claim (lines 463, 490–510):
  `closeToStarRobertsonPhi6`, `closeToStarRobertsonRadius`,
  `isConcaveAtRadius_closeToStarRobertsonRadius`, `closeToStarPaperRadius_lt_robertsonRadius`,
  `closeToStarPaperRadius_lt_radiusOfConcavity`,
  `re_one_add_mul_deriv_deriv_div_le_sharp_of_isCloseToStarId`, `closeToStarSharpPhi6`,
  `closeToStarSharpRadius`, `radiusOfConcavity_isCloseToStarId`,
  `closeToStarRobertsonRadius_lt_sharpRadius`,
  `re_concavityFun_closeToStarExtremalPlus_neg_ofReal_pos`.

## Formalization Notes

- In `arXiv:2408.15544v1` (Section 6, lines 458–464 and 490–492), expanding
  $(A + 1)(1 - r)^2(1 - 2r - r^2) - 2(5r^4 + 10r^3 - 10r^2 + 2r + 1)$ yields $(4A + 24)r^2$
  (`closeToStarRobertsonPhi6`) rather than $(A + 21)r^2$ (`closeToStarPaperPhi6`). Thus
  $\Phi_6(r) < \Phi_6^{\mathrm{rob}}(r)$ for all $r > 0$, so the positivity half of Theorem 6.1
  still holds (`isConcaveAtRadius_closeToStarPaperRadius`), while the claimed radius is strictly
  smaller than the true radius of concavity for all $1 < A$
  (`closeToStarPaperRadius_lt_radiusOfConcavity`).
- Even the corrected Robertson bound is not sharp for `IsCloseToStarId`: integrating the Herglotz
  representation directly yields the strictly sharper upper bound
  $(1 + 5r - 3r^2 + r^3) / ((1 - r)(1 + 2r - r^2))$ for $r \le 2/25$ and the exact sharp radius of
  concavity `closeToStarSharpRadius A` for all $A \in (1, 2]$ (`radiusOfConcavity_isCloseToStarId`).
- On lines 504–510, the sharpness proof uses $f_+(z) = z(z + 1)/(1 - z)$ with an erroneous
  expression for $T_{f_+}(z)$ (line 508 writes $(7z - z^2)/(1 - z)^3$ instead of
  $4z/((1 - z)(1 + 2z - z^2))$); in fact $\mathrm{Re}\,T_{f_+}(-r) > 0$ on $[0, \sqrt{2} - 1)$
  (`re_concavityFun_closeToStarExtremalPlus_neg_ofReal_pos`), whereas sharpness at $z = -r$ is
  achieved by $f_-(z) = z(1 - z)/(1 + z)$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_15544

/-! ### Robertson pre-Schwarzian upper bound and Theorem 6.1 lower bound -/

section Theorem61LowerBound

private lemma sqrt_two_sub_one_pos : (0 : ℝ) < Real.sqrt 2 - 1 := by
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma sqrt_two_sub_one_lt_one : Real.sqrt 2 - 1 < 1 := by
  have h : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma sqrt_two_sub_one_lt_half : Real.sqrt 2 - 1 < 1 / 2 := by
  have h : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma one_sub_two_mul_sub_sq_pos {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.sqrt 2 - 1) :
    0 < 1 - 2 * r - r ^ 2 := by
  have hsq : (r + 1) ^ 2 < (Real.sqrt 2) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) (by linarith)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  nlinarith

/-- Pre-Schwarzian real-part upper bound on `IsCloseToStarId` (lines 485–487): for
$z \in B(0, \sqrt{2} - 1)$ with $\|z\| = r$,
$$\mathrm{Re}\left(1 + \frac{z f''(z)}{f'(z)}\right) \le
  \frac{5r^4 + 10r^3 - 10r^2 + 2r + 1}{(1 - r^2)(1 - 2r - r^2)}.$$ -/
theorem re_one_add_mul_deriv_deriv_div_le_of_isCloseToStarId {f : ℂ → ℂ} (hf : IsCloseToStarId f)
    {z : ℂ} {r : ℝ} (hr : r < Real.sqrt 2 - 1) (hz : ‖z‖ = r) :
    (1 + z * deriv (deriv f) z / deriv f z).re ≤
      (5 * r ^ 4 + 10 * r ^ 3 - 10 * r ^ 2 + 2 * r + 1) / ((1 - r ^ 2) * (1 - 2 * r - r ^ 2)) := by
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  have hr1 : r < 1 := hr.trans sqrt_two_sub_one_lt_one
  have hs_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hd_pos : 0 < 1 - 2 * r - r ^ 2 := one_sub_two_mul_sub_sq_pos hr0 hr
  have hdisk := norm_mul_deriv_deriv_div_add_le_of_isCloseToStarId hf hr hz
  set w : ℂ := z * deriv (deriv f) z / deriv f z + 2 * (r : ℂ) ^ 2 / (1 - (r : ℂ) ^ 2)
  have hre_le : w.re ≤ ‖w‖ := Complex.re_le_norm w
  have hw_re : w.re = (z * deriv (deriv f) z / deriv f z).re + 2 * r ^ 2 / (1 - r ^ 2) := by
    dsimp [w]
    congr 1
    have hcast : 2 * (r : ℂ) ^ 2 / (1 - (r : ℂ) ^ 2) =
        (((2 * r ^ 2 / (1 - r ^ 2) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
  rw [Complex.add_re, Complex.one_re]
  have halg : (5 * r ^ 4 + 10 * r ^ 3 - 10 * r ^ 2 + 2 * r + 1) /
        ((1 - r ^ 2) * (1 - 2 * r - r ^ 2)) =
      1 - 2 * r ^ 2 / (1 - r ^ 2) +
        (4 * r - 6 * r ^ 2 + 4 * r ^ 3 + 2 * r ^ 4) / ((1 - r ^ 2) * (1 - 2 * r - r ^ 2)) := by
    have hmul : (1 - r ^ 2) * (1 - 2 * r - r ^ 2) ≠ 0 := mul_ne_zero hs_pos.ne' hd_pos.ne'
    have h1 : 1 - 2 * r ^ 2 / (1 - r ^ 2) = (1 - 3 * r ^ 2) / (1 - r ^ 2) := by
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hs_pos.ne']
      ring
    rw [h1, div_add_div _ _ hs_pos.ne' hmul, div_eq_div_iff hmul (mul_ne_zero hs_pos.ne' hmul)]
    ring
  linarith

/-- The source paper's quartic polynomial $\Phi_6(r)$ (Theorem 6.1, line 461):
$-1 + A - (4A + 8)r + (A + 21)r^2 - 20r^3 - (A + 11)r^4$. -/
def closeToStarPaperPhi6 (A r : ℝ) : ℝ :=
  -1 + A - (4 * A + 8) * r + (A + 21) * r ^ 2 - 20 * r ^ 3 - (A + 11) * r ^ 4

/-- Definitional unfolding of `closeToStarPaperPhi6`. -/
theorem closeToStarPaperPhi6_def (A : ℝ) :
    closeToStarPaperPhi6 A = fun r ↦
      -1 + A - (4 * A + 8) * r + (A + 21) * r ^ 2 - 20 * r ^ 3 - (A + 11) * r ^ 4 := by rfl

/-- Evaluation of `closeToStarPaperPhi6` at `r`. -/
@[simp, grind =]
theorem closeToStarPaperPhi6_apply (A r : ℝ) :
    closeToStarPaperPhi6 A r =
      -1 + A - (4 * A + 8) * r + (A + 21) * r ^ 2 - 20 * r ^ 3 - (A + 11) * r ^ 4 := by rfl

/-- Evaluation of `closeToStarPaperPhi6` at `r = 0`. -/
theorem closeToStarPaperPhi6_zero (A : ℝ) : closeToStarPaperPhi6 A 0 = A - 1 := by
  rw [closeToStarPaperPhi6_apply]
  ring

/-- The corrected Robertson quartic polynomial
$-1 + A - (4A + 8)r + (4A + 24)r^2 - 20r^3 - (A + 11)r^4$ obtained by accurately expanding
$(A + 1)(1 - r)^2(1 - 2r - r^2) - 2(5r^4 + 10r^3 - 10r^2 + 2r + 1)$. -/
def closeToStarRobertsonPhi6 (A r : ℝ) : ℝ :=
  -1 + A - (4 * A + 8) * r + (4 * A + 24) * r ^ 2 - 20 * r ^ 3 - (A + 11) * r ^ 4

/-- Definitional unfolding of `closeToStarRobertsonPhi6`. -/
theorem closeToStarRobertsonPhi6_def (A : ℝ) :
    closeToStarRobertsonPhi6 A = fun r ↦
      -1 + A - (4 * A + 8) * r + (4 * A + 24) * r ^ 2 - 20 * r ^ 3 - (A + 11) * r ^ 4 := by rfl

/-- Evaluation of `closeToStarRobertsonPhi6` at `r`. -/
@[simp, grind =]
theorem closeToStarRobertsonPhi6_apply (A r : ℝ) :
    closeToStarRobertsonPhi6 A r =
      -1 + A - (4 * A + 8) * r + (4 * A + 24) * r ^ 2 - 20 * r ^ 3 - (A + 11) * r ^ 4 := by rfl

/-- Evaluation of `closeToStarRobertsonPhi6` at `r = 0`. -/
theorem closeToStarRobertsonPhi6_zero (A : ℝ) : closeToStarRobertsonPhi6 A 0 = A - 1 := by
  rw [closeToStarRobertsonPhi6_apply]
  ring

/-- Exact algebraic excess of `closeToStarRobertsonPhi6` over `closeToStarPaperPhi6`. -/
theorem closeToStarRobertsonPhi6_sub_paperPhi6 (A r : ℝ) :
    closeToStarRobertsonPhi6 A r - closeToStarPaperPhi6 A r = 3 * (A + 1) * r ^ 2 := by
  rw [closeToStarRobertsonPhi6_apply, closeToStarPaperPhi6_apply]
  ring

private lemma strictAntiOn_closeToStarPaperPhi6 {A : ℝ} (hA : 1 < A) :
    StrictAntiOn (closeToStarPaperPhi6 A) (Set.Ico (0 : ℝ) (Real.sqrt 2 - 1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 (Real.sqrt 2 - 1)) ?_ ?_
  · rw [closeToStarPaperPhi6_def]
    fun_prop
  · intro r hr
    rw [interior_Ico] at hr
    have hr_half : r < 1 / 2 := hr.2.trans sqrt_two_sub_one_lt_half
    have hderiv : HasDerivAt (closeToStarPaperPhi6 A)
        (-(4 * A + 8) + 2 * (A + 21) * r - 60 * r ^ 2 - 4 * (A + 11) * r ^ 3) r := by
      rw [closeToStarPaperPhi6_def]
      have h1 : HasDerivAt (fun x : ℝ ↦ -1 + A - (4 * A + 8) * x) (-(4 * A + 8)) r := by
        simpa using ((hasDerivAt_id r).const_mul (4 * A + 8)).const_sub (-1 + A)
      have h2 : HasDerivAt (fun x : ℝ ↦ (A + 21) * x ^ 2) (2 * (A + 21) * r) r := by
        simpa [mul_assoc, mul_left_comm] using (hasDerivAt_pow 2 r).const_mul (A + 21)
      have h3 : HasDerivAt (fun x : ℝ ↦ 20 * x ^ 3) (60 * r ^ 2) r :=
        ((hasDerivAt_pow 3 r).const_mul (20 : ℝ)).congr_deriv (by ring)
      have h4 : HasDerivAt (fun x : ℝ ↦ (A + 11) * x ^ 4) (4 * (A + 11) * r ^ 3) r :=
        ((hasDerivAt_pow 4 r).const_mul (A + 11)).congr_deriv (by ring)
      exact ((h1.add h2).sub h3).sub h4
    rw [hderiv.deriv]
    have hcoeffA : 0 < 2 - r + 2 * r ^ 3 := by nlinarith [hr.1, hr_half, pow_nonneg hr.1.le 3]
    have hquad : 0 < 6 - 22 * r + 30 * r ^ 2 + 24 * r ^ 3 := by
      nlinarith [sq_nonneg (30 * r - 11), hr.1, pow_nonneg hr.1.le 3]
    nlinarith [mul_lt_mul_of_pos_right hA hcoeffA]

private lemma closeToStarRobertsonPhi6_at_sqrt_two_sub_one (A : ℝ) :
    closeToStarRobertsonPhi6 A (Real.sqrt 2 - 1) = 32 - 24 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  have h4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]
    norm_num
  rw [closeToStarRobertsonPhi6_apply]
  ring_nf
  rw [h2, h3, h4]
  ring

private lemma closeToStarRobertsonPhi6_neg_near_sqrt_two_sub_one (A : ℝ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1), closeToStarRobertsonPhi6 A c ≤ 0 := by
  have hval : closeToStarRobertsonPhi6 A (Real.sqrt 2 - 1) < 0 := by
    rw [closeToStarRobertsonPhi6_at_sqrt_two_sub_one]
    have h : (4 / 3 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hcont : Continuous (closeToStarRobertsonPhi6 A) := by
    rw [closeToStarRobertsonPhi6_def]
    fun_prop
  have hev : ∀ᶠ x in 𝓝[<] (Real.sqrt 2 - 1), closeToStarRobertsonPhi6 A x < 0 :=
    (hcont.continuousAt.eventually (gt_mem_nhds hval)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c, hc_mem, hc_neg⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsLT sqrt_two_sub_one_pos) hev)
  exact ⟨c, hc_mem, hc_neg.le⟩

private lemma closeToStarPaperRadius_exists {A : ℝ} (hA : 1 < A) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1),
      IsLeast {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarPaperPhi6 A r = 0} r₀ ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1), closeToStarPaperPhi6 A r = 0 ↔ r = r₀) ∧
        (∀ r ∈ Set.Ico 0 r₀, 0 < closeToStarPaperPhi6 A r) ∧
        ∀ r ∈ Set.Ioo r₀ (Real.sqrt 2 - 1), closeToStarPaperPhi6 A r < 0 := by
  obtain ⟨c, hc, hrob_le⟩ := closeToStarRobertsonPhi6_neg_near_sqrt_two_sub_one A
  have hpaper_le : closeToStarPaperPhi6 A c ≤ 0 := by
    have hdiff := closeToStarRobertsonPhi6_sub_paperPhi6 A c
    nlinarith [sq_nonneg c]
  have hcont : ContinuousOn (closeToStarPaperPhi6 A) (Set.Ico 0 (Real.sqrt 2 - 1)) := by
    rw [closeToStarPaperPhi6_def]
    fun_prop
  have h0_pos : 0 < closeToStarPaperPhi6 A 0 := by
    rw [closeToStarPaperPhi6_zero]
    linarith
  exact exists_unique_isLeast_root_Ioo_of_strictAntiOn hcont
    (strictAntiOn_closeToStarPaperPhi6 hA) h0_pos ⟨c, hc, hpaper_le⟩

/-- The unique root in $(0, \sqrt{2} - 1)$ of the source paper's quartic `closeToStarPaperPhi6 A`
(Theorem 6.1, line 459). -/
noncomputable def closeToStarPaperRadius (A : ℝ) : ℝ :=
  sInf {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarPaperPhi6 A r = 0}

/-- Definitional unfolding of `closeToStarPaperRadius`. -/
theorem closeToStarPaperRadius_def (A : ℝ) :
    closeToStarPaperRadius A =
      sInf {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarPaperPhi6 A r = 0} := rfl

/-- Unique-root and sign-splitting characterization of `closeToStarPaperRadius A` for `1 < A`. -/
theorem closeToStarPaperRadius_spec {A : ℝ} (hA : 1 < A) :
    closeToStarPaperRadius A ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) ∧
      IsLeast {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarPaperPhi6 A r = 0}
        (closeToStarPaperRadius A) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1),
        closeToStarPaperPhi6 A r = 0 ↔ r = closeToStarPaperRadius A) ∧
      (∀ r ∈ Set.Ico 0 (closeToStarPaperRadius A), 0 < closeToStarPaperPhi6 A r) ∧
      ∀ r ∈ Set.Ioo (closeToStarPaperRadius A) (Real.sqrt 2 - 1),
        closeToStarPaperPhi6 A r < 0 := by
  obtain ⟨r₀, hr₀, hleast, huniq, hpos, hneg⟩ := closeToStarPaperRadius_exists hA
  rw [closeToStarPaperRadius_def, hleast.csInf_eq]
  exact ⟨hr₀, hleast, huniq, hpos, hneg⟩

private lemma strictAntiOn_robertsonQuotient {A : ℝ} (hA : -1 < A) :
    StrictAntiOn (fun r : ℝ ↦ (A + 1) * ((1 - r) / (1 + r)) -
        2 * (5 * r ^ 4 + 10 * r ^ 3 - 10 * r ^ 2 + 2 * r + 1) /
          ((1 - r ^ 2) * (1 - 2 * r - r ^ 2)))
      (Set.Ico (0 : ℝ) (Real.sqrt 2 - 1)) := by
  have h1 : StrictAntiOn (fun r : ℝ ↦ (A + 1) * ((1 - r) / (1 + r)))
      (Set.Ico (0 : ℝ) (Real.sqrt 2 - 1)) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have hp₁ : 0 < 1 + r₁ := by linarith [hr₁.1]
    have hp₂ : 0 < 1 + r₂ := by linarith [hr₂.1]
    have hfrac : (1 - r₂) / (1 + r₂) < (1 - r₁) / (1 + r₁) := by
      rw [div_lt_div_iff₀ hp₂ hp₁]
      nlinarith
    exact mul_lt_mul_of_pos_left hfrac (by linarith)
  have h2 : StrictMonoOn (fun r : ℝ ↦
        (5 * r ^ 4 + 10 * r ^ 3 - 10 * r ^ 2 + 2 * r + 1) /
          ((1 - r ^ 2) * (1 - 2 * r - r ^ 2)))
      (Set.Ico (0 : ℝ) (Real.sqrt 2 - 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.sqrt 2 - 1)) ?_ ?_
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
      have hr1 : r < 1 := hr.2.trans sqrt_two_sub_one_lt_one
      exact mul_ne_zero (by nlinarith [hr.1]) (one_sub_two_mul_sub_sq_pos hr.1 hr.2).ne'
    · intro r hr
      rw [interior_Ico] at hr
      have hr1 : r < 1 := hr.2.trans sqrt_two_sub_one_lt_one
      have hr_half : r < 1 / 2 := hr.2.trans sqrt_two_sub_one_lt_half
      have hs : 0 < 1 - r ^ 2 := by nlinarith [hr.1]
      have hd : 0 < 1 - 2 * r - r ^ 2 := one_sub_two_mul_sub_sq_pos hr.1.le hr.2
      have hden_ne : (1 - r ^ 2) * (1 - 2 * r - r ^ 2) ≠ 0 := mul_ne_zero hs.ne' hd.ne'
      have hnum : HasDerivAt (fun x : ℝ ↦ 5 * x ^ 4 + 10 * x ^ 3 - 10 * x ^ 2 + 2 * x + 1)
          (20 * r ^ 3 + 30 * r ^ 2 - 20 * r + 2) r := by
        have ha : HasDerivAt (fun x : ℝ ↦ 5 * x ^ 4) (20 * r ^ 3) r :=
          ((hasDerivAt_pow 4 r).const_mul 5).congr_deriv (by ring)
        have hb : HasDerivAt (fun x : ℝ ↦ 10 * x ^ 3) (30 * r ^ 2) r :=
          ((hasDerivAt_pow 3 r).const_mul 10).congr_deriv (by ring)
        have hc : HasDerivAt (fun x : ℝ ↦ 10 * x ^ 2) (20 * r) r :=
          ((hasDerivAt_pow 2 r).const_mul 10).congr_deriv (by ring)
        have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 r := by
          simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
        exact ((((ha.fun_add hb).fun_sub hc).fun_add hd1).add_const (1 : ℝ)).congr_deriv (by ring)
      have hden : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) * (1 - 2 * x - x ^ 2))
          (-2 * r * (1 - 2 * r - r ^ 2) + (1 - r ^ 2) * (-2 - 2 * r)) r := by
        have ha : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r :=
          ((hasDerivAt_pow 2 r).const_sub 1).congr_deriv (by ring)
        have hb : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x - x ^ 2) (-2 - 2 * r) r :=
          ((((hasDerivAt_id r).const_mul 2).const_sub 1).fun_sub (hasDerivAt_pow 2 r)).congr_deriv
            (by ring)
        exact ha.fun_mul hb
      rw [(hnum.fun_div hden hden_ne).deriv]
      have hnum_eq :
          (20 * r ^ 3 + 30 * r ^ 2 - 20 * r + 2) * ((1 - r ^ 2) * (1 - 2 * r - r ^ 2)) -
            (5 * r ^ 4 + 10 * r ^ 3 - 10 * r ^ 2 + 2 * r + 1) *
              (-2 * r * (1 - 2 * r - r ^ 2) + (1 - r ^ 2) * (-2 - 2 * r)) =
          4 * ((1 - 2 * r) ^ 2 + r ^ 2 * (8 - 8 * r - 9 * r ^ 2)) := by ring
      rw [hnum_eq]
      refine div_pos ?_ (sq_pos_of_ne_zero hden_ne)
      have h8 : 0 < 8 - 8 * r - 9 * r ^ 2 := by nlinarith [hr.1, hr_half]
      nlinarith [sq_nonneg (1 - 2 * r), sq_nonneg r, mul_pos (sq_pos_of_pos hr.1) h8]
  intro r₁ hr₁ r₂ hr₂ hlt
  have ha := h1 hr₁ hr₂ hlt
  have hb := h2 hr₁ hr₂ hlt
  dsimp only at ha hb ⊢
  rw [mul_div_assoc, mul_div_assoc]
  linarith

private lemma closeToStarRobertsonRadius_exists {A : ℝ} (hA : 1 < A) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1),
      IsLeast {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarRobertsonPhi6 A r = 0} r₀ ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1), closeToStarRobertsonPhi6 A r = 0 ↔ r = r₀) ∧
        (∀ r ∈ Set.Ico 0 r₀, 0 < closeToStarRobertsonPhi6 A r) ∧
        ∀ r ∈ Set.Ioo r₀ (Real.sqrt 2 - 1), closeToStarRobertsonPhi6 A r < 0 := by
  let w : ℝ → ℝ := fun r ↦ (1 - r ^ 2) * (1 - 2 * r - r ^ 2)
  let ψ : ℝ → ℝ := fun r ↦ (A + 1) * ((1 - r) / (1 + r)) -
    2 * (5 * r ^ 4 + 10 * r ^ 3 - 10 * r ^ 2 + 2 * r + 1) / w r
  have hw_pos : ∀ r ∈ Set.Ico (0 : ℝ) (Real.sqrt 2 - 1), 0 < w r := fun r hr ↦
    mul_pos (by nlinarith [hr.1, hr.2.trans sqrt_two_sub_one_lt_one])
      (one_sub_two_mul_sub_sq_pos hr.1 hr.2)
  have hfac : ∀ r ∈ Set.Ico (0 : ℝ) (Real.sqrt 2 - 1),
      closeToStarRobertsonPhi6 A r = w r * ψ r := by
    intro r hr
    have hwne : w r ≠ 0 := (hw_pos r hr).ne'
    have h1pr : 1 + r ≠ 0 := by linarith [hr.1]
    dsimp only [ψ]
    rw [mul_sub, mul_div_cancel₀ _ hwne, closeToStarRobertsonPhi6_apply]
    dsimp only [w]
    field_simp [h1pr]
    ring
  have hcont : ContinuousOn ψ (Set.Ico (0 : ℝ) (Real.sqrt 2 - 1)) := by
    refine (ContinuousOn.mul continuousOn_const
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by linarith [hr.1])).sub ?_
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ (hw_pos r hr).ne'
  have h0_pos : 0 < closeToStarRobertsonPhi6 A 0 := by
    rw [closeToStarRobertsonPhi6_zero]
    linarith
  exact exists_unique_isLeast_root_Ioo_of_mul_strictAntiOn hfac hw_pos hcont
    (strictAntiOn_robertsonQuotient (by linarith)) h0_pos
    (closeToStarRobertsonPhi6_neg_near_sqrt_two_sub_one A)

/-- The unique root in $(0, \sqrt{2} - 1)$ of the corrected Robertson quartic
`closeToStarRobertsonPhi6 A`. -/
noncomputable def closeToStarRobertsonRadius (A : ℝ) : ℝ :=
  sInf {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarRobertsonPhi6 A r = 0}

/-- Definitional unfolding of `closeToStarRobertsonRadius`. -/
theorem closeToStarRobertsonRadius_def (A : ℝ) :
    closeToStarRobertsonRadius A =
      sInf {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarRobertsonPhi6 A r = 0} := rfl

/-- Unique-root and sign-splitting characterization of `closeToStarRobertsonRadius A`. -/
theorem closeToStarRobertsonRadius_spec {A : ℝ} (hA : 1 < A) :
    closeToStarRobertsonRadius A ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) ∧
      IsLeast {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarRobertsonPhi6 A r = 0}
        (closeToStarRobertsonRadius A) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1),
        closeToStarRobertsonPhi6 A r = 0 ↔ r = closeToStarRobertsonRadius A) ∧
      (∀ r ∈ Set.Ico 0 (closeToStarRobertsonRadius A), 0 < closeToStarRobertsonPhi6 A r) ∧
      ∀ r ∈ Set.Ioo (closeToStarRobertsonRadius A) (Real.sqrt 2 - 1),
        closeToStarRobertsonPhi6 A r < 0 := by
  obtain ⟨r₀, hr₀, hleast, huniq, hpos, hneg⟩ := closeToStarRobertsonRadius_exists hA
  rw [closeToStarRobertsonRadius_def, hleast.csInf_eq]
  exact ⟨hr₀, hleast, huniq, hpos, hneg⟩

/-- Every function in `IsCloseToStarId` is concave at radius `closeToStarRobertsonRadius A` for
every `1 < A`. -/
theorem isConcaveAtRadius_closeToStarRobertsonRadius {A : ℝ} (hA : 1 < A) {f : ℂ → ℂ}
    (hf : IsCloseToStarId f) : IsConcaveAtRadius A f (closeToStarRobertsonRadius A) := by
  obtain ⟨hR, -, -, hpos, -⟩ := closeToStarRobertsonRadius_spec hA
  refine isConcaveAtRadius_of_upper_bound
    (U := fun s ↦ (5 * s ^ 4 + 10 * s ^ 3 - 10 * s ^ 2 + 2 * s + 1) /
      ((1 - s ^ 2) * (1 - 2 * s - s ^ 2)))
    hA (hR.2.trans sqrt_two_sub_one_lt_one).le
    (fun z hz ↦ deriv_ne_zero_of_isCloseToStarId hf (Metric.ball_subset_ball hR.2.le hz))
    (fun z hz ↦ by
      rw [← mul_div_assoc]
      exact re_one_add_mul_deriv_deriv_div_le_of_isCloseToStarId hf
        ((mem_ball_zero_iff.mp hz).trans hR.2) rfl)
    fun s hs ↦ ?_
  have hs_sq : s < Real.sqrt 2 - 1 := hs.2.trans hR.2
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs_sq.trans sqrt_two_sub_one_lt_one]
  have hd : 0 < 1 - 2 * s - s ^ 2 := one_sub_two_mul_sub_sq_pos hs.1 hs_sq
  have h1ps : 0 < 1 + s := by linarith [hs.1]
  have hφ : 0 < closeToStarRobertsonPhi6 A s := hpos s hs
  have hdiff : ((A + 1) / 2) * ((1 - s) / (1 + s)) -
      (5 * s ^ 4 + 10 * s ^ 3 - 10 * s ^ 2 + 2 * s + 1) /
        ((1 - s ^ 2) * (1 - 2 * s - s ^ 2)) =
      closeToStarRobertsonPhi6 A s / (2 * (1 - s ^ 2) * (1 - 2 * s - s ^ 2)) := by
    rw [closeToStarRobertsonPhi6_apply]
    field_simp [h1s.ne', hd.ne', h1ps.ne']
    ring
  have hpos_diff : 0 < ((A + 1) / 2) * ((1 - s) / (1 + s)) -
      (5 * s ^ 4 + 10 * s ^ 3 - 10 * s ^ 2 + 2 * s + 1) /
        ((1 - s ^ 2) * (1 - 2 * s - s ^ 2)) := by
    rw [hdiff]
    exact div_pos hφ (by positivity)
  linarith

/-- Strict inequality `closeToStarPaperRadius A < closeToStarRobertsonRadius A` for all `1 < A`. -/
theorem closeToStarPaperRadius_lt_robertsonRadius {A : ℝ} (hA : 1 < A) :
    closeToStarPaperRadius A < closeToStarRobertsonRadius A := by
  obtain ⟨hp_mem, hp_least, -, -, -⟩ := closeToStarPaperRadius_spec hA
  obtain ⟨hr_mem, -, -, -, hr_neg⟩ := closeToStarRobertsonRadius_spec hA
  have hrob_pos : 0 < closeToStarRobertsonPhi6 A (closeToStarPaperRadius A) := by
    have hdiff := closeToStarRobertsonPhi6_sub_paperPhi6 A (closeToStarPaperRadius A)
    have hp0 : closeToStarPaperPhi6 A (closeToStarPaperRadius A) = 0 := hp_least.1.2
    have hsq_pos : 0 < closeToStarPaperRadius A ^ 2 := sq_pos_of_pos hp_mem.1
    nlinarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have h0 : closeToStarRobertsonPhi6 A (closeToStarRobertsonRadius A) = 0 :=
      (closeToStarRobertsonRadius_spec hA).2.1.1.2
    linarith [heq ▸ hrob_pos]
  · exact absurd hrob_pos (not_lt_of_gt (hr_neg _ ⟨hgt, hp_mem.2⟩))

/-- Positivity half of Theorem 6.1 (`\label{Th-6.1}`, line 459): for every `1 < A` and `f` in
`IsCloseToStarId`, `f` is concave at radius `closeToStarPaperRadius A`. -/
theorem isConcaveAtRadius_closeToStarPaperRadius {A : ℝ} (hA : 1 < A) {f : ℂ → ℂ}
    (hf : IsCloseToStarId f) : IsConcaveAtRadius A f (closeToStarPaperRadius A) :=
  (isConcaveAtRadius_closeToStarRobertsonRadius hA hf).mono
    (closeToStarPaperRadius_lt_robertsonRadius hA).le

/-- **Refutation of the sharpness claim of Theorem 6.1 (`\label{Th-6.1}`, line 463):** for every
`1 < A`, the root `closeToStarPaperRadius A` of the source paper's quartic $\Phi_6$ is strictly
smaller than the true radius of concavity of `IsCloseToStarId`. -/
theorem closeToStarPaperRadius_lt_radiusOfConcavity {A : ℝ} (hA : 1 < A) :
    closeToStarPaperRadius A < radiusOfConcavity A {f : ℂ → ℂ | IsCloseToStarId f} := by
  obtain ⟨hr_mem, -, -, -, -⟩ := closeToStarRobertsonRadius_spec hA
  have hle : closeToStarRobertsonRadius A ≤ radiusOfConcavity A {f : ℂ → ℂ | IsCloseToStarId f} :=
    le_radiusOfConcavity ⟨hr_mem.1, (hr_mem.2.trans sqrt_two_sub_one_lt_one).le⟩
      fun _ hf ↦ isConcaveAtRadius_closeToStarRobertsonRadius hA hf
  exact (closeToStarPaperRadius_lt_robertsonRadius hA).trans_le hle

end Theorem61LowerBound

/-! ### Sharp Herglotz pre-Schwarzian bound and exact radius of concavity -/

section SharpHerglotzBound

private lemma circle_sub_ne_zero {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (ζ : Circle) :
    (ζ : ℂ) - w ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  simp at hw

private lemma hasDerivAt_herglotzTransform_ball {μ : Measure Circle} [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 2)) :
    HasDerivAt μ.herglotzTransform (∫ ζ : Circle, 2 * (ζ : ℂ) / ((ζ : ℂ) - z) ^ 2 ∂μ) z ∧
    HasDerivAt (deriv μ.herglotzTransform)
      (∫ ζ : Circle, 4 * (ζ : ℂ) / ((ζ : ℂ) - z) ^ 3 ∂μ) z := by
  have hball : Metric.ball (0 : ℂ) (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (by norm_num)
  have hdist : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ∀ ζ : Circle, (1 / 2 : ℝ) ≤ ‖(ζ : ℂ) - w‖ := by
    intro w hw ζ
    have hw' : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp hw
    have h2 := norm_sub_norm_le (ζ : ℂ) w
    rw [Circle.norm_coe] at h2
    linarith
  have hcont₀ : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      Continuous fun ζ : Circle ↦ ((ζ : ℂ) + w) / ((ζ : ℂ) - w) := fun w hw ↦
    (continuous_subtype_val.add continuous_const).div
      (continuous_subtype_val.sub continuous_const) (circle_sub_ne_zero (hball hw))
  have hcont₁ : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      Continuous fun ζ : Circle ↦ 2 * (ζ : ℂ) / ((ζ : ℂ) - w) ^ 2 := fun w hw ↦
    (continuous_const.mul continuous_subtype_val).div
      ((continuous_subtype_val.sub continuous_const).pow 2)
      (fun ζ ↦ pow_ne_zero 2 (circle_sub_ne_zero (hball hw) ζ))
  have hcont₂ : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      Continuous fun ζ : Circle ↦ 4 * (ζ : ℂ) / ((ζ : ℂ) - w) ^ 3 := fun w hw ↦
    (continuous_const.mul continuous_subtype_val).div
      ((continuous_subtype_val.sub continuous_const).pow 3)
      (fun ζ ↦ pow_ne_zero 3 (circle_sub_ne_zero (hball hw) ζ))
  have hderiv₁ : ∀ w₀ ∈ Metric.ball (0 : ℂ) (1 / 2),
      HasDerivAt μ.herglotzTransform
        (∫ ζ : Circle, 2 * (ζ : ℂ) / ((ζ : ℂ) - w₀) ^ 2 ∂μ) w₀ := by
    intro w₀ hw₀
    rw [funext μ.herglotzTransform_def]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun w (ζ : Circle) ↦ 2 * (ζ : ℂ) / ((ζ : ℂ) - w) ^ 2)
      (bound := fun _ ↦ 2 / (1 / 2) ^ 2)
      (isOpen_ball.mem_nhds hw₀) ?_
      ((hcont₀ w₀ hw₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont₁ w₀ hw₀).aestronglyMeasurable ?_ (integrable_const _)
      (ae_of_all _ fun ζ w hw ↦ ?_)).2
    · filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw
      exact (hcont₀ w hw).aestronglyMeasurable
    · refine ae_of_all _ fun ζ w hw ↦ ?_
      rw [norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one]
      gcongr
      exact hdist w hw ζ
    · have hne := circle_sub_ne_zero (hball hw) ζ
      exact (((hasDerivAt_id' w).const_add (ζ : ℂ)).div
        ((hasDerivAt_id' w).const_sub (ζ : ℂ)) hne).congr_deriv (by ring)
  have hderiv₂ : HasDerivAt (fun w : ℂ ↦ ∫ ζ : Circle, 2 * (ζ : ℂ) / ((ζ : ℂ) - w) ^ 2 ∂μ)
      (∫ ζ : Circle, 4 * (ζ : ℂ) / ((ζ : ℂ) - z) ^ 3 ∂μ) z := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun w (ζ : Circle) ↦ 4 * (ζ : ℂ) / ((ζ : ℂ) - w) ^ 3)
      (bound := fun _ ↦ (4 : ℝ) / (1 / 2) ^ 3)
      (isOpen_ball.mem_nhds hz) ?_
      ((hcont₁ z hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont₂ z hz).aestronglyMeasurable ?_ (integrable_const _)
      (ae_of_all _ fun ζ w hw ↦ ?_)).2
    · filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hcont₁ w hw).aestronglyMeasurable
    · refine ae_of_all _ fun ζ w hw ↦ ?_
      rw [norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one]
      gcongr
      exact hdist w hw ζ
    · have hne := circle_sub_ne_zero (hball hw) ζ
      have hpow : HasDerivAt (fun t : ℂ ↦ ((ζ : ℂ) - t) ^ 2) (-2 * ((ζ : ℂ) - w)) w :=
        (((hasDerivAt_id' w).const_sub (ζ : ℂ)).pow 2).congr_deriv (by ring)
      refine ((hasDerivAt_const w (2 * (ζ : ℂ))).div hpow (pow_ne_zero 2 hne)).congr_deriv ?_
      field_simp [hne]
      ring
  refine ⟨hderiv₁ z hz, ?_⟩
  have hev : deriv μ.herglotzTransform =ᶠ[𝓝 z]
      fun w ↦ ∫ ζ : Circle, 2 * (ζ : ℂ) / ((ζ : ℂ) - w) ^ 2 ∂μ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hderiv₁ w hw).deriv
  exact hderiv₂.congr_of_eventuallyEq hev

private lemma kernel_poly_ineq {r c s : ℝ} (hr0 : 0 < r) (hr : r ≤ 2 / 25)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    let denom : ℝ := 1 - 2 * r * c + r ^ 2
    let Mden : ℝ := (1 - r) * (1 + 2 * r - r ^ 2)
    let u_num : ℝ := 1 - 4 * r ^ 2 + 4 * c * r ^ 3 - r ^ 4
    let P0 : ℝ := (1 + r) * (1 + 2 * r - 2 * r ^ 2 - 8 * r ^ 3 + 5 * r ^ 4 - 2 * r ^ 5 -
      2 * c * r ^ 3 * (1 - 4 * r + r ^ 2))
    let Q0 : ℝ := 1 - 3 * r - 6 * r ^ 2 - 6 * r ^ 3 + 9 * r ^ 4 - 3 * r ^ 5 +
      c * (12 * r ^ 2 + 2 * r ^ 3 + 6 * r ^ 4 - 6 * r ^ 5 + 2 * r ^ 6) - 8 * c ^ 2 * r ^ 3
    0 < denom ∧ 0 < Mden ∧ 0 < u_num ∧
      (4 * r * s * (1 - c * r) / denom ^ 2) ^ 2 + (-4 * r * s * Q0 / (Mden * denom ^ 3)) ^ 2 ≤
        2 * (4 * r * (1 - c) * P0 / (Mden * denom ^ 3)) * (u_num / denom ^ 2) := by
  intro denom Mden u_num P0 Q0
  have hc_lo : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_hi : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hr2 : 0 ≤ r ^ 2 ∧ r ^ 2 ≤ 4 / 625 := ⟨sq_nonneg r, by nlinarith⟩
  have hr3 : 0 ≤ r ^ 3 ∧ r ^ 3 ≤ 8 / 15625 := ⟨pow_nonneg hr0.le 3, by nlinarith [hr2.1, hr2.2]⟩
  have hr4 : 0 ≤ r ^ 4 ∧ r ^ 4 ≤ 16 / 390625 := ⟨pow_nonneg hr0.le 4, by nlinarith [hr3.1, hr3.2]⟩
  have hr5 : 0 ≤ r ^ 5 ∧ r ^ 5 ≤ 32 / 9765625 := ⟨pow_nonneg hr0.le 5, by nlinarith [hr4.1, hr4.2]⟩
  have hr6 : 0 ≤ r ^ 6 ∧ r ^ 6 ≤ 64 / 244140625 :=
    ⟨pow_nonneg hr0.le 6, by nlinarith [hr5.1, hr5.2]⟩
  have hu_lb : 97 / 100 ≤ u_num := by
    have hcr3 : -r ^ 3 ≤ c * r ^ 3 := by nlinarith [hr3.1]
    dsimp [u_num]
    linarith [hr2.2, hr3.2, hr4.2]
  have hP0_lb : 1 ≤ P0 := by
    have hinner_pos : 0 ≤ 1 - 4 * r + r ^ 2 := by nlinarith [hr2.1]
    have hprod_nn : 0 ≤ r ^ 3 * (1 - 4 * r + r ^ 2) := mul_nonneg hr3.1 hinner_pos
    have hcr : c * (r ^ 3 * (1 - 4 * r + r ^ 2)) ≤ r ^ 3 * (1 - 4 * r + r ^ 2) := by nlinarith
    have hcr_le : c * r ^ 3 * (1 - 4 * r + r ^ 2) ≤ r ^ 3 := by
      have : r ^ 3 * (1 - 4 * r + r ^ 2) ≤ r ^ 3 := by nlinarith [hr3.1, hr2.1]
      linarith
    have h1 : 1 ≤ 1 + 2 * r - 2 * r ^ 2 - 8 * r ^ 3 + 5 * r ^ 4 - 2 * r ^ 5 -
        2 * c * r ^ 3 * (1 - 4 * r + r ^ 2) := by
      have h2r : 2 * r ^ 2 + 10 * r ^ 3 + 2 * r ^ 5 ≤ 2 * r := by
        have hfac : 2 * r ^ 2 + 10 * r ^ 3 + 2 * r ^ 5 = r * (2 * r + 10 * r ^ 2 + 2 * r ^ 4) := by
          ring
        have hbd : 2 * r + 10 * r ^ 2 + 2 * r ^ 4 ≤ 2 := by linarith [hr, hr2.2, hr4.2]
        exact hfac ▸ (mul_le_mul_of_nonneg_left hbd hr0.le).trans_eq (by ring)
      linarith [hr4.1]
    dsimp [P0]
    nlinarith
  have hQ0_abs : |Q0| ≤ 1 := by
    have hc2 : 0 ≤ c ^ 2 ∧ c ^ 2 ≤ 1 := ⟨sq_nonneg c, by nlinarith⟩
    have hc2r3 : c ^ 2 * r ^ 3 ≤ r ^ 3 := by nlinarith [hr3.1]
    have hcoef_nn : 0 ≤ 12 * r ^ 2 + 2 * r ^ 3 + 6 * r ^ 4 - 6 * r ^ 5 + 2 * r ^ 6 := by
      have h5 : 6 * r ^ 5 ≤ 6 * r ^ 4 := by
        rw [show 6 * r ^ 5 = 6 * r ^ 4 * r by ring]
        exact mul_le_of_le_one_right (by linarith [hr4.1]) (by linarith)
      linarith [hr2.1, hr3.1, hr6.1]
    have hc_lo_b : -(12 * r ^ 2 + 2 * r ^ 3 + 6 * r ^ 4 - 6 * r ^ 5 + 2 * r ^ 6) ≤
        c * (12 * r ^ 2 + 2 * r ^ 3 + 6 * r ^ 4 - 6 * r ^ 5 + 2 * r ^ 6) := by
      simpa using mul_le_mul_of_nonneg_right hc_lo hcoef_nn
    have hc_hi_b : c * (12 * r ^ 2 + 2 * r ^ 3 + 6 * r ^ 4 - 6 * r ^ 5 + 2 * r ^ 6) ≤
        12 * r ^ 2 + 2 * r ^ 3 + 6 * r ^ 4 - 6 * r ^ 5 + 2 * r ^ 6 := by
      simpa using mul_le_mul_of_nonneg_right hc_hi hcoef_nn
    rw [abs_le]
    constructor
    · dsimp [Q0]
      linarith [hr2.2, hr3.2, hr4.1, hr5.2, hr6.1, hc2r3]
    · have h3r : 6 * r ^ 2 + 15 * r ^ 4 + 2 * r ^ 6 ≤ 3 * r := by
        have hfac : 6 * r ^ 2 + 15 * r ^ 4 + 2 * r ^ 6 =
            r * (6 * r + 15 * r ^ 3 + 2 * r ^ 5) := by ring
        have hbd : 6 * r + 15 * r ^ 3 + 2 * r ^ 5 ≤ 3 := by linarith [hr, hr3.2, hr5.2]
        exact hfac ▸ (mul_le_mul_of_nonneg_left hbd hr0.le).trans_eq (by ring)
      have hc2r3_nn : 0 ≤ c ^ 2 * r ^ 3 := mul_nonneg hc2.1 hr3.1
      dsimp [Q0]
      linarith [hr3.1, hr5.1, hc2r3_nn]
  have hQ0_sq : Q0 ^ 2 ≤ 1 := by nlinarith only [abs_le.mp hQ0_abs]
  have hM_eq : Mden = 1 + r - 3 * r ^ 2 + r ^ 3 := by
    dsimp [Mden]
    ring
  have hMden_lo : 92 / 100 ≤ Mden := by linarith [hM_eq, hr0, hr2.2, hr3.1]
  have hMden_hi : Mden ≤ 108 / 100 := by
    have h32 : r ^ 3 ≤ 3 * r ^ 2 := by nlinarith only [hr0, hr, hr2.1]
    linarith [hM_eq, hr, h32]
  have hden_lo : 84 / 100 ≤ denom := by
    have hrc : r * c ≤ r := by simpa using mul_le_mul_of_nonneg_left hc_hi hr0.le
    dsimp [denom]
    linarith [hr, hr2.1]
  have hden_hi : denom ≤ 117 / 100 := by
    have hrc : -r ≤ r * c := by simpa using mul_le_mul_of_nonneg_left hc_lo hr0.le
    dsimp [denom]
    linarith [hr, hr2.2]
  have h1cr_sq : (1 - c * r) ^ 2 ≤ 117 / 100 := by
    have hcr_lo : -r ≤ c * r := by simpa using mul_le_mul_of_nonneg_right hc_lo hr0.le
    have hcr_hi : c * r ≤ r := by simpa using mul_le_mul_of_nonneg_right hc_hi hr0.le
    nlinarith only [hr0, hr, hcr_lo, hcr_hi]
  have hden_hi_nonneg : 0 ≤ c → denom ≤ 101 / 100 := fun hc0 ↦ by
    have hrc : 0 ≤ r * c := mul_nonneg hr0.le hc0
    dsimp [denom]
    linarith [hr2.2]
  have h1cr_sq_nonneg : 0 ≤ c → (1 - c * r) ^ 2 ≤ 1 := fun hc0 ↦ by
    have hcr0 : 0 ≤ c * r := mul_nonneg hc0 hr0.le
    have hcr1 : c * r ≤ r := by simpa using mul_le_mul_of_nonneg_right hc_hi hr0.le
    nlinarith only [hr0, hr, hcr0, hcr1]
  clear_value denom Mden u_num P0 Q0
  have hden_pos : 0 < denom := by linarith only [hden_lo]
  have hMden_pos : 0 < Mden := by linarith only [hMden_lo]
  refine ⟨hden_pos, hMden_pos, by linarith only [hu_lb], ?_⟩
  rw [← sub_nonneg]
  have hpos_scale : 0 < Mden ^ 2 * denom ^ 6 := by positivity
  have hfactor :
      2 * (4 * r * (1 - c) * P0 / (Mden * denom ^ 3)) * (u_num / denom ^ 2) -
        ((4 * r * s * (1 - c * r) / denom ^ 2) ^ 2 +
          (-4 * r * s * Q0 / (Mden * denom ^ 3)) ^ 2) =
      4 * r * (1 - c) * (2 * P0 * u_num * Mden * denom -
        4 * r * (1 + c) * (Mden ^ 2 * denom ^ 2 * (1 - c * r) ^ 2 + Q0 ^ 2)) /
        (Mden ^ 2 * denom ^ 6) := by
    field_simp [hden_pos.ne', hMden_pos.ne']
    linear_combination -4 * r * (Mden ^ 2 * denom ^ 2 * (1 - c * r) ^ 2 + Q0 ^ 2) * hs2
  rw [hfactor]
  refine div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith only [hc_hi])) ?_)
    hpos_scale.le
  have hlhs : 2 * (97 / 100) * (92 / 100) * (84 / 100) ≤ 2 * P0 * u_num * Mden * denom := by
    have h1 : 2 * (97 / 100 : ℝ) ≤ 2 * P0 * u_num := by
      have := mul_le_mul hP0_lb hu_lb (by norm_num) (by linarith only [hP0_lb])
      linarith only [this]
    have h2 : (92 / 100 : ℝ) * (84 / 100) ≤ Mden * denom :=
      mul_le_mul hMden_lo hden_lo (by norm_num) (by linarith only [hMden_lo])
    linarith only [mul_le_mul h1 h2 (by norm_num) (by linarith only [h1])]
  have hM2 : Mden ^ 2 ≤ (108 / 100) ^ 2 := by nlinarith only [hMden_lo, hMden_hi]
  rcases le_total c 0 with hc0 | hc0
  · have hrhs1 : Mden ^ 2 * denom ^ 2 * (1 - c * r) ^ 2 + Q0 ^ 2 ≤
        (108 / 100) ^ 2 * (117 / 100) ^ 2 * (117 / 100) + 1 := by
      have h2 : denom ^ 2 ≤ (117 / 100) ^ 2 := by nlinarith only [hden_lo, hden_hi]
      have h3 : Mden ^ 2 * denom ^ 2 ≤ (108 / 100) ^ 2 * (117 / 100) ^ 2 :=
        mul_le_mul hM2 h2 (sq_nonneg _) (by norm_num)
      have h4 : Mden ^ 2 * denom ^ 2 * (1 - c * r) ^ 2 ≤
          (108 / 100) ^ 2 * (117 / 100) ^ 2 * (117 / 100) :=
        mul_le_mul h3 h1cr_sq (sq_nonneg _) (by positivity)
      linarith only [h4, hQ0_sq]
    have hrc_le : 4 * r * (1 + c) ≤ 4 * (2 / 25) * 1 := by nlinarith only [hr0, hr, hc_lo, hc0]
    linarith only [hlhs, mul_le_mul hrc_le hrhs1 (by positivity) (by norm_num)]
  · have hrhs1 : Mden ^ 2 * denom ^ 2 * (1 - c * r) ^ 2 + Q0 ^ 2 ≤
        (108 / 100) ^ 2 * (101 / 100) ^ 2 * 1 + 1 := by
      have h2 : denom ^ 2 ≤ (101 / 100) ^ 2 := by nlinarith only [hden_lo, hden_hi_nonneg hc0]
      have h3 : Mden ^ 2 * denom ^ 2 ≤ (108 / 100) ^ 2 * (101 / 100) ^ 2 :=
        mul_le_mul hM2 h2 (sq_nonneg _) (by norm_num)
      have h4 : Mden ^ 2 * denom ^ 2 * (1 - c * r) ^ 2 ≤
          (108 / 100) ^ 2 * (101 / 100) ^ 2 * 1 :=
        mul_le_mul h3 (h1cr_sq_nonneg hc0) (sq_nonneg _) (by positivity)
      linarith only [h4, hQ0_sq]
    have hrc_le : 4 * r * (1 + c) ≤ 4 * (2 / 25) * 2 := by nlinarith only [hr0, hr, hc_lo, hc_hi]
    linarith only [hlhs, mul_le_mul hrc_le hrhs1 (by positivity) (by norm_num)]

private lemma kernel_pointwise_ineq {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2 / 25)
    {w : ℂ} (hw : ‖w‖ = r) :
    let M : ℝ := 4 * r / ((1 - r) * (1 + 2 * r - r ^ 2))
    let K₁ : ℂ := (1 + 2 * w - w ^ 2) / (1 - w) ^ 2
    let K₂ : ℂ := 4 * w / (1 - w) ^ 3
    let D : ℂ := (M : ℂ) * K₁ - K₂
    0 < K₁.re ∧ K₁.im ^ 2 + D.im ^ 2 ≤ 2 * D.re * K₁.re := by
  intro M K₁ K₂ D
  have hr1 : r < 1 := by linarith
  have hw1 : ‖w‖ < 1 := hw.trans_lt hr1
  have h1w : 1 - w ≠ 0 := fun h0 ↦ by
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hw1
    exact lt_irrefl 1 hw1
  obtain ⟨c, s, hre_w, him_w, hcs⟩ :
      ∃ c s : ℝ, w.re = r * c ∧ w.im = r * s ∧ c ^ 2 + s ^ 2 = 1 := by
    refine ⟨w.re / r, w.im / r, (mul_div_cancel₀ w.re hr0.ne').symm,
      (mul_div_cancel₀ w.im hr0.ne').symm, ?_⟩
    have hns : w.re ^ 2 + w.im ^ 2 = r ^ 2 := by
      have h := Complex.normSq_apply w
      rw [Complex.normSq_eq_norm_sq, hw] at h
      linarith [sq w.re, sq w.im]
    field_simp [hr0.ne']
    linarith
  obtain ⟨hdenom_pos, hMden_pos, hu_pos, hineq⟩ := kernel_poly_ineq hr0 hr hcs
  set denom : ℝ := 1 - 2 * r * c + r ^ 2
  set Mden : ℝ := (1 - r) * (1 + 2 * r - r ^ 2)
  set u_num : ℝ := 1 - 4 * r ^ 2 + 4 * c * r ^ 3 - r ^ 4
  set P0 : ℝ := (1 + r) * (1 + 2 * r - 2 * r ^ 2 - 8 * r ^ 3 + 5 * r ^ 4 - 2 * r ^ 5 -
    2 * c * r ^ 3 * (1 - 4 * r + r ^ 2))
  set Q0 : ℝ := 1 - 3 * r - 6 * r ^ 2 - 6 * r ^ 3 + 9 * r ^ 4 - 3 * r ^ 5 +
    c * (12 * r ^ 2 + 2 * r ^ 3 + 6 * r ^ 4 - 6 * r ^ 5 + 2 * r ^ 6) - 8 * c ^ 2 * r ^ 3
  have hdenom_eq : Complex.normSq (1 - w) = denom := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      hre_w, him_w, denom]
    linear_combination r ^ 2 * hcs
  have hmul_conj : (1 - w) * starRingEnd ℂ (1 - w) = (denom : ℂ) := by
    rw [Complex.mul_conj, hdenom_eq]
  have hdenom_sq_cast : ((denom : ℂ) ^ 2) = (((denom ^ 2 : ℝ) : ℂ)) := by
    push_cast
    rfl
  have hMden_cub_cast : ((Mden : ℂ) * (denom : ℂ) ^ 3) = (((Mden * denom ^ 3 : ℝ) : ℂ)) := by
    push_cast
    rfl
  have hK1_eq : K₁ = (1 + 2 * w - w ^ 2) * starRingEnd ℂ (1 - w) ^ 2 / (denom : ℂ) ^ 2 := by
    dsimp [K₁]
    rw [div_eq_div_iff (pow_ne_zero 2 h1w)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hdenom_pos.ne')), ← hmul_conj, mul_pow]
    ring
  have hK1_re : K₁.re = u_num / denom ^ 2 := by
    rw [hK1_eq, hdenom_sq_cast, Complex.div_ofReal_re]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
      sq, Complex.re_ofNat, Complex.im_ofNat, hre_w, him_w, u_num]
    linear_combination (-r ^ 2 * (c ^ 2 * r ^ 2 - 4 * c * r + r ^ 2 * s ^ 2 + r ^ 2 + 4)) * hcs
  have hK1_im : K₁.im = 4 * r * s * (1 - c * r) / denom ^ 2 := by
    rw [hK1_eq, hdenom_sq_cast, Complex.div_ofReal_im]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
      sq, Complex.re_ofNat, Complex.im_ofNat, hre_w, him_w]
    ring
  have hD_eq : D = ((4 * (r : ℂ) * (1 + 2 * w - w ^ 2) * (1 - w) - (Mden : ℂ) * (4 * w)) *
      starRingEnd ℂ (1 - w) ^ 3) / ((Mden : ℂ) * (denom : ℂ) ^ 3) := by
    have hMdenC : (Mden : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMden_pos.ne'
    have hdenomC : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
    have hMC : (M : ℂ) = 4 * (r : ℂ) / (Mden : ℂ) := by
      dsimp [M, Mden]
      push_cast
      rfl
    dsimp [D, K₁, K₂]
    rw [hMC, eq_div_iff (mul_ne_zero hMdenC (pow_ne_zero 3 hdenomC))]
    have h1w3 : (1 - w) ^ 3 ≠ 0 := pow_ne_zero 3 h1w
    have h1w2 : (1 - w) ^ 2 ≠ 0 := pow_ne_zero 2 h1w
    have hsub : (4 * (r : ℂ) / (Mden : ℂ)) * ((1 + 2 * w - w ^ 2) / (1 - w) ^ 2) -
        4 * w / (1 - w) ^ 3 =
        (4 * (r : ℂ) * (1 + 2 * w - w ^ 2) * (1 - w) - (Mden : ℂ) * (4 * w)) /
          ((Mden : ℂ) * (1 - w) ^ 3) := by
      rw [div_mul_div_comm, div_sub_div _ _ (mul_ne_zero hMdenC h1w2) h1w3,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hMdenC h1w2) h1w3) (mul_ne_zero hMdenC h1w3)]
      ring
    rw [hsub, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hMdenC h1w3), ← hmul_conj, mul_pow]
    ring
  have hD_re : D.re = 4 * r * (1 - c) * P0 / (Mden * denom ^ 3) := by
    rw [hD_eq, hMden_cub_cast, Complex.div_ofReal_re]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      pow_succ, pow_zero, one_mul, hre_w, him_w, Mden, P0]
    linear_combination
      (-4 * r ^ 2 * (c ^ 4 * r ^ 5 - 6 * c ^ 3 * r ^ 4 + 2 * c ^ 2 * r ^ 5 * s ^ 2 +
        3 * c ^ 2 * r ^ 4 + 12 * c ^ 2 * r ^ 3 - c ^ 2 * r ^ 2 - 6 * c * r ^ 4 * s ^ 2 -
        3 * c * r ^ 4 - 9 * c * r ^ 3 - 9 * c * r ^ 2 + 3 * c * r + r ^ 5 * s ^ 4 +
        2 * r ^ 5 * s ^ 2 + 2 * r ^ 5 - 3 * r ^ 4 * s ^ 2 - 3 * r ^ 4 + 6 * r ^ 3 * s ^ 2 +
        3 * r ^ 3 + r ^ 2 * s ^ 2 + 10 * r ^ 2 - 3)) * hcs
  have hD_im : D.im = -4 * r * s * Q0 / (Mden * denom ^ 3) := by
    rw [hD_eq, hMden_cub_cast, Complex.div_ofReal_im]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      pow_succ, pow_zero, one_mul, hre_w, him_w, Mden, Q0]
    linear_combination
      (-4 * r ^ 3 * s * (2 * c * r ^ 4 - 6 * c * r ^ 3 + 6 * c * r ^ 2 + 2 * c * r -
        3 * r ^ 3 + 9 * r ^ 2 - 7 * r - 3)) * hcs
  rw [hK1_re, hK1_im, hD_re, hD_im]
  exact ⟨div_pos hu_pos (sq_pos_of_pos hdenom_pos),
    by simpa only [denom, Mden, u_num, P0, Q0] using hineq⟩

/-- **Sharp pre-Schwarzian real-part upper bound over all Herglotz measures:** for every
`f` in `IsCloseToStarId` and $z \in \mathbb{C}$ with $\|z\| = r \le 2 / 25$,
$$\mathrm{Re}\left(1 + \frac{z f''(z)}{f'(z)}\right) \le
  \frac{1 + 5r - 3r^2 + r^3}{(1 - r)(1 + 2r - r^2)}.$$ -/
theorem re_one_add_mul_deriv_deriv_div_le_sharp_of_isCloseToStarId {f : ℂ → ℂ}
    (hf : IsCloseToStarId f) {z : ℂ} {r : ℝ} (hr : r ≤ 2 / 25) (hz : ‖z‖ = r) :
    (1 + z * deriv (deriv f) z / deriv f z).re ≤
      (1 + 5 * r - 3 * r ^ 2 + r ^ 3) / ((1 - r) * (1 + 2 * r - r ^ 2)) := by
  by_cases hz0 : z = 0
  · subst hz0
    have hr0 : r = 0 := by simpa using hz.symm
    subst hr0
    simp
  have hr0 : 0 < r := hz ▸ norm_pos_iff.mpr hz0
  have hz_half : z ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, hz]
    linarith
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hz_half
  have hA := (isCloseToStarId_iff.mp hf).1
  let p : ℂ → ℂ := dslope f 0
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hA.differentiableOn
  have hp_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (p w).re := fun w hw ↦
    ((isCloseToStarId_iff.mp hf).2 w hw).le
  have hp0 : p 0 = 1 := by simp [p, dslope_same, hA.deriv_zero]
  obtain ⟨μ, hμ_fin, hp_eq⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hp_diff hp_re
  have : IsFiniteMeasure μ := hμ_fin
  have hp_eq' : ∀ w ∈ Metric.ball (0 : ℂ) 1, p w = μ.herglotzTransform w := fun w hw ↦ by
    simpa [hp0] using hp_eq w hw
  have hμ_mass : μ.real Set.univ = 1 := by
    have h0 := hp_eq' 0 (mem_ball_self one_pos)
    rw [hp0, μ.herglotzTransform_def] at h0
    have h1 : (∫ ζ : Circle, ((ζ : ℂ) + 0) / ((ζ : ℂ) - 0) ∂μ) = (μ.real Set.univ : ℂ) := by
      have hae : (fun ζ : Circle ↦ ((ζ : ℂ) + 0) / ((ζ : ℂ) - 0)) = fun _ ↦ (1 : ℂ) := by
        ext ζ
        simp [Circle.coe_ne_zero ζ]
      rw [hae, integral_const, Complex.real_smul, mul_one]
    rw [h1] at h0
    simpa using (congr_arg Complex.re h0).symm
  obtain ⟨hh1, hh2⟩ := hasDerivAt_herglotzTransform_ball (μ := μ) hz_half
  have hfp_ev :
      deriv f =ᶠ[𝓝 z] fun w ↦ μ.herglotzTransform w + w * deriv μ.herglotzTransform w := by
    filter_upwards [isOpen_ball.mem_nhds hz_half] with w hw
    have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hw
    have hloc : f =ᶠ[𝓝 w] fun t ↦ t * μ.herglotzTransform t := by
      filter_upwards [isOpen_ball.mem_nhds hw1] with t ht
      rw [← hp_eq' t ht, show t * p t = f t by simpa [p, hA.map_zero] using sub_smul_dslope f 0 t]
    rw [hloc.deriv_eq]
    have hhd : DifferentiableAt ℂ μ.herglotzTransform w :=
      (hasDerivAt_herglotzTransform_ball (μ := μ) hw).1.differentiableAt
    simpa [one_mul] using ((hasDerivAt_id' w).fun_mul hhd.hasDerivAt).deriv
  have hfp_eq : deriv f z = μ.herglotzTransform z + z * deriv μ.herglotzTransform z :=
    hfp_ev.self_of_nhds
  have hfpp_eq : deriv (deriv f) z =
      2 * deriv μ.herglotzTransform z + z * deriv (deriv μ.herglotzTransform) z := by
    rw [hfp_ev.deriv_eq, (hh1.fun_add ((hasDerivAt_id' z).fun_mul hh2)).deriv, hh1.deriv, hh2.deriv]
    ring
  let M : ℝ := 4 * r / ((1 - r) * (1 + 2 * r - r ^ 2))
  let K₁ : Circle → ℂ := fun ζ ↦ (1 + 2 * (z / (ζ : ℂ)) - (z / (ζ : ℂ)) ^ 2) / (1 - z / (ζ : ℂ)) ^ 2
  let K₂ : Circle → ℂ := fun ζ ↦ 4 * (z / (ζ : ℂ)) / (1 - z / (ζ : ℂ)) ^ 3
  let Dfn : Circle → ℂ := fun ζ ↦ (M : ℂ) * K₁ ζ - K₂ ζ
  have hne_sub : ∀ ζ : Circle, (1 : ℂ) - z / (ζ : ℂ) ≠ 0 := fun ζ ↦ by
    have hζ : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
    have hcz : (ζ : ℂ) - z ≠ 0 := circle_sub_ne_zero hz1 ζ
    intro h0
    apply hcz
    have hmul0 := mul_eq_zero_of_right (ζ : ℂ) h0
    field_simp [hζ] at hmul0
    exact hmul0
  have hK1_cont : Continuous K₁ :=
    ((continuous_const.add (continuous_const.mul (continuous_const.div continuous_subtype_val
      Circle.coe_ne_zero))).sub ((continuous_const.div continuous_subtype_val
      Circle.coe_ne_zero).pow 2)).div
      ((continuous_const.sub (continuous_const.div continuous_subtype_val
        Circle.coe_ne_zero)).pow 2) (fun ζ ↦ pow_ne_zero 2 (hne_sub ζ))
  have hK2_cont : Continuous K₂ :=
    (continuous_const.mul (continuous_const.div continuous_subtype_val Circle.coe_ne_zero)).div
      ((continuous_const.sub (continuous_const.div continuous_subtype_val
        Circle.coe_ne_zero)).pow 3) (fun ζ ↦ pow_ne_zero 3 (hne_sub ζ))
  have hD_cont : Continuous Dfn := (continuous_const.mul hK1_cont).sub hK2_cont
  have hfp_int : deriv f z = ∫ ζ : Circle, K₁ ζ ∂μ := by
    rw [hfp_eq, μ.herglotzTransform_def, hh1.deriv, ← integral_const_mul]
    have hcont₀ : Continuous fun ζ : Circle ↦ ((ζ : ℂ) + z) / ((ζ : ℂ) - z) :=
      (continuous_subtype_val.add continuous_const).div
        (continuous_subtype_val.sub continuous_const) (circle_sub_ne_zero hz1)
    have hcont₁ : Continuous fun ζ : Circle ↦ z * (2 * (ζ : ℂ) / ((ζ : ℂ) - z) ^ 2) :=
      continuous_const.mul ((continuous_const.mul continuous_subtype_val).div
        ((continuous_subtype_val.sub continuous_const).pow 2)
        (fun ζ ↦ pow_ne_zero 2 (circle_sub_ne_zero hz1 ζ)))
    rw [← integral_add
      (hcont₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp only [K₁]
    have hζ : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
    have hcz : (ζ : ℂ) - z ≠ 0 := circle_sub_ne_zero hz1 ζ
    field_simp [hζ, hcz, hne_sub ζ]
    ring
  have hzfpp_int : z * deriv (deriv f) z = ∫ ζ : Circle, K₂ ζ ∂μ := by
    rw [hfpp_eq, hh1.deriv, hh2.deriv, mul_add, ← mul_assoc, ← mul_assoc,
      ← integral_const_mul, ← integral_const_mul]
    have hcont₁ : Continuous fun ζ : Circle ↦ (z * 2) * (2 * (ζ : ℂ) / ((ζ : ℂ) - z) ^ 2) :=
      continuous_const.mul ((continuous_const.mul continuous_subtype_val).div
        ((continuous_subtype_val.sub continuous_const).pow 2)
        (fun ζ ↦ pow_ne_zero 2 (circle_sub_ne_zero hz1 ζ)))
    have hcont₂ : Continuous fun ζ : Circle ↦ (z * z) * (4 * (ζ : ℂ) / ((ζ : ℂ) - z) ^ 3) :=
      continuous_const.mul ((continuous_const.mul continuous_subtype_val).div
        ((continuous_subtype_val.sub continuous_const).pow 3)
        (fun ζ ↦ pow_ne_zero 3 (circle_sub_ne_zero hz1 ζ)))
    rw [← integral_add
      (hcont₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp only [K₂]
    have hζ : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
    have hcz : (ζ : ℂ) - z ≠ 0 := circle_sub_ne_zero hz1 ζ
    field_simp [hζ, hcz, hne_sub ζ]
    ring
  have hpt : ∀ ζ : Circle,
      0 < (K₁ ζ).re ∧ (K₁ ζ).im ^ 2 + (Dfn ζ).im ^ 2 ≤ 2 * (Dfn ζ).re * (K₁ ζ).re := fun ζ ↦ by
    have hwn : ‖z / (ζ : ℂ)‖ = r := by rw [norm_div, Circle.norm_coe, div_one, hz]
    exact kernel_pointwise_ineq hr0 hr hwn
  let u : Circle → ℝ := fun ζ ↦ (K₁ ζ).re
  let v : Circle → ℝ := fun ζ ↦ (K₁ ζ).im
  let pf : Circle → ℝ := fun ζ ↦ (Dfn ζ).re
  let qf : Circle → ℝ := fun ζ ↦ (Dfn ζ).im
  have hu_cont : Continuous u := Complex.continuous_re.comp hK1_cont
  have hv_cont : Continuous v := Complex.continuous_im.comp hK1_cont
  have hp_cont : Continuous pf := Complex.continuous_re.comp hD_cont
  have hq_cont : Continuous qf := Complex.continuous_im.comp hD_cont
  have hu_int : Integrable u μ :=
    hu_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp_int : Integrable pf μ :=
    hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu_pos : ∀ ζ : Circle, 0 < u ζ := fun ζ ↦ (hpt ζ).1
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ : ∃ c₀ > 0, ∀ ζ : Circle, c₀ ≤ u ζ := by
    obtain ⟨ζ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hu_cont.continuousOn
    exact ⟨u ζ₀, hu_pos ζ₀, fun ζ ↦ hmin (Set.mem_univ ζ)⟩
  set U : ℝ := ∫ ζ, u ζ ∂μ
  set V : ℝ := ∫ ζ, v ζ ∂μ
  set P : ℝ := ∫ ζ, pf ζ ∂μ
  set Q : ℝ := ∫ ζ, qf ζ ∂μ
  have hU_pos : 0 < U := by
    have hle : ∫ _ : Circle, c₀ ∂μ ≤ U := integral_mono (integrable_const c₀) hu_int hc₀_le
    rw [integral_const, smul_eq_mul, hμ_mass, one_mul] at hle
    exact hc₀_pos.trans_le hle
  have hcs_aux : ∀ (g : Circle → ℝ), Continuous g →
      (∫ ζ, g ζ ∂μ) ^ 2 / U ≤ ∫ ζ, g ζ ^ 2 / u ζ ∂μ := by
    intro g hg_cont
    set G : ℝ := ∫ ζ, g ζ ∂μ
    set t : ℝ := G / U
    have hgu_cont : Continuous fun ζ ↦ g ζ ^ 2 / u ζ :=
      (hg_cont.pow 2).div hu_cont fun ζ ↦ (hu_pos ζ).ne'
    have hgu_int : Integrable (fun ζ ↦ g ζ ^ 2 / u ζ) μ :=
      hgu_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable g μ :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnonneg : 0 ≤ ∫ ζ, (g ζ - t * u ζ) ^ 2 / u ζ ∂μ :=
      integral_nonneg fun ζ ↦ div_nonneg (sq_nonneg _) (hu_pos ζ).le
    have hexpand : (fun ζ ↦ (g ζ - t * u ζ) ^ 2 / u ζ) =
        fun ζ ↦ (g ζ ^ 2 / u ζ - (2 * t) * g ζ) + t ^ 2 * u ζ := by
      ext ζ
      field_simp [(hu_pos ζ).ne']
      ring
    have hsub_int : Integrable (fun ζ ↦ g ζ ^ 2 / u ζ - (2 * t) * g ζ) μ :=
      hgu_int.sub (hg_int.const_mul (2 * t))
    rw [hexpand, integral_add hsub_int (hu_int.const_mul (t ^ 2)),
      integral_sub hgu_int (hg_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    have hnonneg' : 0 ≤ (∫ ζ, g ζ ^ 2 / u ζ ∂μ) - (2 * t) * G + t ^ 2 * U := hnonneg
    have hval : -(2 * t) * G + t ^ 2 * U = -(G ^ 2 / U) := by
      dsimp [t]
      field_simp [hU_pos.ne']
      ring
    linarith
  have hV_cs := hcs_aux v hv_cont
  have hQ_cs := hcs_aux qf hq_cont
  have hsum_int : ∫ ζ, v ζ ^ 2 / u ζ ∂μ + ∫ ζ, qf ζ ^ 2 / u ζ ∂μ ≤ 2 * P := by
    have hv_div : Integrable (fun ζ ↦ v ζ ^ 2 / u ζ) μ :=
      ((hv_cont.pow 2).div hu_cont fun ζ ↦ (hu_pos ζ).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hq_div : Integrable (fun ζ ↦ qf ζ ^ 2 / u ζ) μ :=
      ((hq_cont.pow 2).div hu_cont fun ζ ↦ (hu_pos ζ).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_add hv_div hq_div, ← integral_const_mul]
    refine integral_mono (hv_div.add hq_div) (hp_int.const_mul 2) fun ζ ↦ ?_
    rw [← add_div, div_le_iff₀ (hu_pos ζ)]
    exact (hpt ζ).2
  have hPU_QV : 0 ≤ P * U + Q * V := by
    have h1 : (V ^ 2 + Q ^ 2) / U ≤ 2 * P := by
      rw [add_div]
      linarith
    have h2 : V ^ 2 + Q ^ 2 ≤ 2 * P * U := (div_le_iff₀ hU_pos).mp h1
    nlinarith [sq_nonneg (V + Q)]
  have hK1_int : Integrable K₁ μ :=
    hK1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD_int : Integrable Dfn μ :=
    hD_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK2_int : Integrable K₂ μ :=
    hK2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hU_eq : U = (deriv f z).re := by
    rw [hfp_int, show U = ∫ ζ : Circle, Complex.reCLM (K₁ ζ) ∂μ from rfl,
      Complex.reCLM.integral_comp_comm hK1_int]
    rfl
  have hV_eq : V = (deriv f z).im := by
    rw [hfp_int, show V = ∫ ζ : Circle, Complex.imCLM (K₁ ζ) ∂μ from rfl,
      Complex.imCLM.integral_comp_comm hK1_int]
    rfl
  have hD_int_eq : ∫ ζ, Dfn ζ ∂μ = (M : ℂ) * deriv f z - z * deriv (deriv f) z := by
    rw [hfp_int, hzfpp_int, ← integral_const_mul, ← integral_sub (hK1_int.const_mul _) hK2_int]
  have hP_eq : P = ((M : ℂ) * deriv f z - z * deriv (deriv f) z).re := by
    rw [← hD_int_eq, show P = ∫ ζ : Circle, Complex.reCLM (Dfn ζ) ∂μ from rfl,
      Complex.reCLM.integral_comp_comm hD_int]
    rfl
  have hQ_eq : Q = ((M : ℂ) * deriv f z - z * deriv (deriv f) z).im := by
    rw [← hD_int_eq, show Q = ∫ ζ : Circle, Complex.imCLM (Dfn ζ) ∂μ from rfl,
      Complex.imCLM.integral_comp_comm hD_int]
    rfl
  have hfp_ne : deriv f z ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hU_eq
    linarith
  have hre_div : (((M : ℂ) * deriv f z - z * deriv (deriv f) z) / deriv f z).re =
      (P * U + Q * V) / Complex.normSq (deriv f z) := by
    rw [Complex.div_re, hP_eq, hU_eq, hQ_eq, hV_eq, add_div]
  have hsub_nonneg : 0 ≤ M - (z * deriv (deriv f) z / deriv f z).re := by
    have hsimpl : ((M : ℂ) * deriv f z - z * deriv (deriv f) z) / deriv f z =
        (M : ℂ) - z * deriv (deriv f) z / deriv f z := by
      rw [sub_div, mul_div_cancel_right₀ _ hfp_ne]
    have hnn : 0 ≤ (((M : ℂ) * deriv f z - z * deriv (deriv f) z) / deriv f z).re := by
      rw [hre_div]
      exact div_nonneg hPU_QV (Complex.normSq_pos.mpr hfp_ne).le
    rw [hsimpl, Complex.sub_re, Complex.ofReal_re] at hnn
    exact hnn
  rw [Complex.add_re, Complex.one_re]
  have hM_add : 1 + M = (1 + 5 * r - 3 * r ^ 2 + r ^ 3) / ((1 - r) * (1 + 2 * r - r ^ 2)) := by
    have hden : (1 - r) * (1 + 2 * r - r ^ 2) ≠ 0 := (mul_pos (by linarith) (by nlinarith)).ne'
    dsimp [M]
    rw [one_add_div hden, div_eq_div_iff hden hden]
    ring
  linarith

/-- The sharp quartic polynomial for the radius of concavity of `IsCloseToStarId`:
$(A + 1)(1 - r)^2(1 + 2r - r^2) - 2(1 + r)(1 + 5r - 3r^2 + r^3)$. -/
def closeToStarSharpPhi6 (A r : ℝ) : ℝ :=
  (A + 1) * (1 - r) ^ 2 * (1 + 2 * r - r ^ 2) - 2 * (1 + r) * (1 + 5 * r - 3 * r ^ 2 + r ^ 3)

/-- Definitional unfolding of `closeToStarSharpPhi6`. -/
theorem closeToStarSharpPhi6_def (A : ℝ) :
    closeToStarSharpPhi6 A = fun r ↦
      (A + 1) * (1 - r) ^ 2 * (1 + 2 * r - r ^ 2) -
        2 * (1 + r) * (1 + 5 * r - 3 * r ^ 2 + r ^ 3) := by rfl

/-- Evaluation of `closeToStarSharpPhi6` at `r`. -/
@[simp, grind =]
theorem closeToStarSharpPhi6_apply (A r : ℝ) :
    closeToStarSharpPhi6 A r =
      (A + 1) * (1 - r) ^ 2 * (1 + 2 * r - r ^ 2) -
        2 * (1 + r) * (1 + 5 * r - 3 * r ^ 2 + r ^ 3) := by rfl

/-- Evaluation of `closeToStarSharpPhi6` at `r = 0`. -/
theorem closeToStarSharpPhi6_zero (A : ℝ) : closeToStarSharpPhi6 A 0 = A - 1 := by
  rw [closeToStarSharpPhi6_apply]
  ring

/-- Evaluation of `closeToStarSharpPhi6` at `r = 1`. -/
theorem closeToStarSharpPhi6_one (A : ℝ) : closeToStarSharpPhi6 A 1 = -16 := by
  rw [closeToStarSharpPhi6_apply]
  ring

private lemma strictAntiOn_sharpQuotient {A : ℝ} (hA : -1 < A) :
    StrictAntiOn (fun r : ℝ ↦ (A + 1) * ((1 - r) / (1 + r)) -
        2 * (1 + 4 * r / ((1 - r) * (1 + 2 * r - r ^ 2))))
      (Set.Ico (0 : ℝ) 1) := by
  have h1 : StrictAntiOn (fun r : ℝ ↦ (A + 1) * ((1 - r) / (1 + r))) (Set.Ico (0 : ℝ) 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have hp₁ : 0 < 1 + r₁ := by linarith [hr₁.1]
    have hp₂ : 0 < 1 + r₂ := by linarith [hr₂.1]
    have hfrac : (1 - r₂) / (1 + r₂) < (1 - r₁) / (1 + r₁) := by
      rw [div_lt_div_iff₀ hp₂ hp₁]
      nlinarith
    exact mul_lt_mul_of_pos_left hfrac (by linarith)
  have h2 : StrictMonoOn (fun r : ℝ ↦ 4 * r / ((1 - r) * (1 + 2 * r - r ^ 2)))
      (Set.Ico (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
      exact (mul_pos (by linarith [hr.2]) (by nlinarith [hr.1, hr.2])).ne'
    · intro r hr
      rw [interior_Ico] at hr
      have hden_pos : 0 < (1 - r) * (1 + 2 * r - r ^ 2) :=
        mul_pos (by linarith [hr.2]) (by nlinarith [hr.1, hr.2])
      have hnum : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 r := by
        simpa using (hasDerivAt_id r).const_mul (4 : ℝ)
      have hden : HasDerivAt (fun x : ℝ ↦ (1 - x) * (1 + 2 * x - x ^ 2))
          (-(1 + 2 * r - r ^ 2) + (1 - r) * (2 - 2 * r)) r := by
        have ha : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
          simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
        have hb : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x - x ^ 2) (2 - 2 * r) r :=
          ((((hasDerivAt_id r).const_mul 2).const_add 1).fun_sub (hasDerivAt_pow 2 r)).congr_deriv
            (by ring)
        exact (ha.fun_mul hb).congr_deriv (by ring)
      rw [(hnum.fun_div hden hden_pos.ne').deriv]
      have heq : 4 * ((1 - r) * (1 + 2 * r - r ^ 2)) -
            4 * r * (-(1 + 2 * r - r ^ 2) + (1 - r) * (2 - 2 * r)) =
          4 * (1 + r ^ 2 * (3 - 2 * r)) := by ring
      rw [heq]
      refine div_pos ?_ (sq_pos_of_pos hden_pos)
      have h32 : 0 < 3 - 2 * r := by linarith [hr.2]
      nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) h32.le]
  intro r₁ hr₁ r₂ hr₂ hlt
  have ha := h1 hr₁ hr₂ hlt
  have hb := h2 hr₁ hr₂ hlt
  dsimp only at ha hb ⊢
  linarith

private lemma closeToStarSharpRadius_exists {A : ℝ} (hA : 1 < A) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1,
      IsLeast {r ∈ Set.Ioo (0 : ℝ) 1 | closeToStarSharpPhi6 A r = 0} r₀ ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) 1, closeToStarSharpPhi6 A r = 0 ↔ r = r₀) ∧
        (∀ r ∈ Set.Ico 0 r₀, 0 < closeToStarSharpPhi6 A r) ∧
        ∀ r ∈ Set.Ioo r₀ 1, closeToStarSharpPhi6 A r < 0 := by
  let w : ℝ → ℝ := fun r ↦ (1 + r) * (1 - r) * (1 + 2 * r - r ^ 2)
  let ψ : ℝ → ℝ := fun r ↦ (A + 1) * ((1 - r) / (1 + r)) -
    2 * (1 + 4 * r / ((1 - r) * (1 + 2 * r - r ^ 2)))
  have hw_pos : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < w r := fun r hr ↦
    mul_pos (mul_pos (by linarith [hr.1]) (by linarith [hr.2])) (by nlinarith [hr.1, hr.2])
  have hfac : ∀ r ∈ Set.Ico (0 : ℝ) 1, closeToStarSharpPhi6 A r = w r * ψ r := by
    intro r hr
    have h1pr : 1 + r ≠ 0 := by linarith [hr.1]
    have h1mr : 1 - r ≠ 0 := by linarith [hr.2]
    have hq : 1 + 2 * r - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    have hmq : (1 - r) * (1 + 2 * r - r ^ 2) ≠ 0 := mul_ne_zero h1mr hq
    have hw_mul : w r * ((A + 1) * ((1 - r) / (1 + r))) =
        (A + 1) * (1 - r) ^ 2 * (1 + 2 * r - r ^ 2) := by
      dsimp only [w]
      field_simp [h1pr]
    dsimp only [ψ]
    rw [mul_sub, mul_left_comm (w r) 2, mul_add (w r) 1,
      show w r * (4 * r / ((1 - r) * (1 + 2 * r - r ^ 2))) = (1 + r) * (4 * r) by
        dsimp only [w]
        rw [mul_assoc (1 + r), mul_div_assoc', mul_right_comm (1 + r),
          mul_div_cancel_right₀ _ hmq],
      hw_mul, closeToStarSharpPhi6_apply]
    dsimp only [w]
    ring
  have hcont : ContinuousOn ψ (Set.Ico (0 : ℝ) 1) := by
    refine (ContinuousOn.mul continuousOn_const
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by linarith [hr.1])).sub ?_
    refine ContinuousOn.mul continuousOn_const (continuousOn_const.add ?_)
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦
      (mul_pos (by linarith [hr.2]) (by nlinarith [hr.1, hr.2])).ne'
  have hneg : ∃ c ∈ Set.Ioo (0 : ℝ) 1, closeToStarSharpPhi6 A c ≤ 0 := by
    have hc : Continuous (closeToStarSharpPhi6 A) := by
      rw [closeToStarSharpPhi6_def]
      fun_prop
    have h1 : closeToStarSharpPhi6 A 1 < 0 := by
      rw [closeToStarSharpPhi6_one]
      norm_num
    have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), closeToStarSharpPhi6 A x < 0 :=
      (hc.continuousAt.eventually (gt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds
    obtain ⟨c, hc_mem, hc_neg⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one) hev)
    exact ⟨c, hc_mem, hc_neg.le⟩
  have h0_pos : 0 < closeToStarSharpPhi6 A 0 := by
    rw [closeToStarSharpPhi6_zero]
    linarith
  exact exists_unique_isLeast_root_Ioo_of_mul_strictAntiOn hfac hw_pos hcont
    (strictAntiOn_sharpQuotient (by linarith)) h0_pos hneg

/-- The unique root in $(0, 1)$ of the sharp quartic `closeToStarSharpPhi6 A`. -/
noncomputable def closeToStarSharpRadius (A : ℝ) : ℝ :=
  sInf {r ∈ Set.Ioo (0 : ℝ) 1 | closeToStarSharpPhi6 A r = 0}

/-- Definitional unfolding of `closeToStarSharpRadius`. -/
theorem closeToStarSharpRadius_def (A : ℝ) :
    closeToStarSharpRadius A = sInf {r ∈ Set.Ioo (0 : ℝ) 1 | closeToStarSharpPhi6 A r = 0} := rfl

/-- Unique-root and sign-splitting characterization of `closeToStarSharpRadius A` for `1 < A`. -/
theorem closeToStarSharpRadius_spec {A : ℝ} (hA : 1 < A) :
    closeToStarSharpRadius A ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsLeast {r ∈ Set.Ioo (0 : ℝ) 1 | closeToStarSharpPhi6 A r = 0}
        (closeToStarSharpRadius A) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        closeToStarSharpPhi6 A r = 0 ↔ r = closeToStarSharpRadius A) ∧
      (∀ r ∈ Set.Ico 0 (closeToStarSharpRadius A), 0 < closeToStarSharpPhi6 A r) ∧
      ∀ r ∈ Set.Ioo (closeToStarSharpRadius A) 1, closeToStarSharpPhi6 A r < 0 := by
  obtain ⟨r₀, hr₀, hleast, huniq, hpos, hneg⟩ := closeToStarSharpRadius_exists hA
  rw [closeToStarSharpRadius_def, hleast.csInf_eq]
  exact ⟨hr₀, hleast, huniq, hpos, hneg⟩

/-- For every `A ∈ (1, 2]`, `closeToStarSharpRadius A < 2 / 25`. -/
theorem closeToStarSharpRadius_lt_two_div_twentyfive {A : ℝ} (hA1 : 1 < A) (hA2 : A ≤ 2) :
    closeToStarSharpRadius A < 2 / 25 := by
  obtain ⟨-, -, -, hpos, -⟩ := closeToStarSharpRadius_spec hA1
  by_contra hle
  push Not at hle
  have hval : closeToStarSharpPhi6 A (2 / 25) < 0 := by
    have hmono : closeToStarSharpPhi6 A (2 / 25) ≤ closeToStarSharpPhi6 2 (2 / 25) := by
      simp only [closeToStarSharpPhi6_apply]
      nlinarith
    have h2 : closeToStarSharpPhi6 2 (2 / 25) < 0 := by
      rw [closeToStarSharpPhi6_apply]
      norm_num
    linarith
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h0 : closeToStarSharpPhi6 A (closeToStarSharpRadius A) = 0 :=
      (closeToStarSharpRadius_spec hA1).2.1.1.2
    linarith [heq ▸ hval]
  · exact absurd (hpos (2 / 25) ⟨by norm_num, hlt⟩) (not_lt_of_gt hval)

/-- Exact evaluation of $\mathrm{Re}\,T_{f_-}(-r)$ for the rotated extremal
`closeToStarExtremalMinus` at $r \in [0, 1)$. -/
theorem re_concavityFun_closeToStarExtremalMinus_neg_ofReal_eq (A : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (concavityFun A closeToStarExtremalMinus (-(r : ℂ))).re =
      closeToStarSharpPhi6 A r /
        ((A - 1) * (1 + r) * (1 - r) * (1 + 2 * r - r ^ 2)) := by
  rw [re_concavityFun_neg_ofReal hr0 hr1]
  have hne : -(r : ℂ) ≠ -1 := fun h ↦ by
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  have hden_pos : 0 < 1 + 2 * r - r ^ 2 := by nlinarith
  have hval := mul_deriv_deriv_div_closeToStarExtremalMinus hne
  have hmul_eq : -(r : ℂ) * (deriv (deriv closeToStarExtremalMinus) (-(r : ℂ)) /
      deriv closeToStarExtremalMinus (-(r : ℂ))) =
      -4 * -(r : ℂ) / ((1 + -(r : ℂ)) * (1 - 2 * -(r : ℂ) - (-(r : ℂ)) ^ 2)) := by
    rw [← mul_div_assoc, hval]
  rw [hmul_eq]
  have hcast : -4 * -(r : ℂ) / ((1 + -(r : ℂ)) * (1 - 2 * -(r : ℂ) - (-(r : ℂ)) ^ 2)) =
      (((4 * r / ((1 - r) * (1 + 2 * r - r ^ 2)) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hcast, Complex.add_re, Complex.one_re, Complex.ofReal_re, closeToStarSharpPhi6_apply]
  by_cases hA1 : A = 1
  · subst hA1
    simp
  have hA_ne : A - 1 ≠ 0 := sub_ne_zero.mpr hA1
  have h1mr : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have h1pr : 1 + r ≠ 0 := by linarith
  field_simp [hA_ne, h1mr, h1pr, hden_pos.ne']
  ring

/-- For `1 < A` and `r ∈ Set.Ioo (closeToStarSharpRadius A) 1`, the rotated extremal
`closeToStarExtremalMinus` satisfies $\mathrm{Re}\,T_{f_-}(-r) < 0$. -/
theorem re_concavityFun_closeToStarExtremalMinus_neg_ofReal_lt_zero {A r : ℝ} (hA : 1 < A)
    (hr : r ∈ Set.Ioo (closeToStarSharpRadius A) 1) :
    (concavityFun A closeToStarExtremalMinus (-(r : ℂ))).re < 0 := by
  obtain ⟨hR, -, -, -, hneg⟩ := closeToStarSharpRadius_spec hA
  have hr0 : 0 ≤ r := (hR.1.trans hr.1).le
  rw [re_concavityFun_closeToStarExtremalMinus_neg_ofReal_eq A hr0 hr.2]
  have hden_pos : 0 < (A - 1) * (1 + r) * (1 - r) * (1 + 2 * r - r ^ 2) := by
    have h1 : 0 < A - 1 := sub_pos.mpr hA
    have h2 : 0 < 1 + r := by linarith
    have h3 : 0 < 1 - r := sub_pos.mpr hr.2
    have h4 : 0 < 1 + 2 * r - r ^ 2 := by nlinarith [hr.2]
    positivity
  exact div_neg_of_neg_of_pos (hneg r hr) hden_pos

/-- **Repaired sharp Theorem 6.1:** for every $A \in (1, 2]$, the sharp radius
of concavity of `IsCloseToStarId` is `closeToStarSharpRadius A` (the unique root in $(0, 1)$ of
`closeToStarSharpPhi6 A`), attained by the rotated extremal `closeToStarExtremalMinus`. -/
theorem radiusOfConcavity_isCloseToStarId {A : ℝ} (hA1 : 1 < A) (hA2 : A ≤ 2) :
    radiusOfConcavity A {f : ℂ → ℂ | IsCloseToStarId f} = closeToStarSharpRadius A ∧
      (∀ f, IsCloseToStarId f → IsConcaveAtRadius A f (closeToStarSharpRadius A)) ∧
      ∀ r ∈ Set.Ioc (closeToStarSharpRadius A) 1,
        ¬ ∀ f, IsCloseToStarId f → IsConcaveAtRadius A f r := by
  let R : ℝ := closeToStarSharpRadius A
  obtain ⟨hR, -, -, hpos, -⟩ := closeToStarSharpRadius_spec hA1
  have hR_lt : R < 2 / 25 := closeToStarSharpRadius_lt_two_div_twentyfive hA1 hA2
  have hR_sq : R < Real.sqrt 2 - 1 := by
    have h : (27 / 25 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hconc : ∀ f ∈ {f : ℂ → ℂ | IsCloseToStarId f}, IsConcaveAtRadius A f R := by
    intro f hf
    refine isConcaveAtRadius_of_upper_bound
      (U := fun s ↦ (1 + 5 * s - 3 * s ^ 2 + s ^ 3) / ((1 - s) * (1 + 2 * s - s ^ 2)))
      hA1 hR.2.le
      (fun z hz ↦ deriv_ne_zero_of_isCloseToStarId hf (Metric.ball_subset_ball hR_sq.le hz))
      (fun z hz ↦ by
        rw [← mul_div_assoc]
        exact re_one_add_mul_deriv_deriv_div_le_sharp_of_isCloseToStarId hf
          ((mem_ball_zero_iff.mp hz).trans hR_lt).le rfl)
      fun s hs ↦ ?_
    have hs1 : s < 1 := hs.2.trans hR.2
    have h1ms : 0 < 1 - s := sub_pos.mpr hs1
    have h1ps : 0 < 1 + s := by linarith [hs.1]
    have hq : 0 < 1 + 2 * s - s ^ 2 := by nlinarith [hs.1, hs1]
    have hφ : 0 < closeToStarSharpPhi6 A s := hpos s hs
    have hdiff : ((A + 1) / 2) * ((1 - s) / (1 + s)) -
        (1 + 5 * s - 3 * s ^ 2 + s ^ 3) / ((1 - s) * (1 + 2 * s - s ^ 2)) =
        closeToStarSharpPhi6 A s / (2 * (1 + s) * (1 - s) * (1 + 2 * s - s ^ 2)) := by
      rw [closeToStarSharpPhi6_apply]
      field_simp [h1ms.ne', h1ps.ne', hq.ne']
    have hpos_diff : 0 < ((A + 1) / 2) * ((1 - s) / (1 + s)) -
        (1 + 5 * s - 3 * s ^ 2 + s ^ 3) / ((1 - s) * (1 + 2 * s - s ^ 2)) := by
      rw [hdiff]
      exact div_pos hφ (by positivity)
    linarith
  simpa only [Set.mem_ofPred_eq] using
    radiusOfConcavity_eq_of_extremal_neg_radial hR le_rfl hconc
      isCloseToStarId_closeToStarExtremalMinus
      fun s hs ↦ re_concavityFun_closeToStarExtremalMinus_neg_ofReal_lt_zero hA1 hs

/-- For every `1 < A`, the corrected Robertson radius is strictly smaller than the sharp root
`closeToStarSharpRadius A`. -/
theorem closeToStarRobertsonRadius_lt_sharpRadius {A : ℝ} (hA1 : 1 < A) :
    closeToStarRobertsonRadius A < closeToStarSharpRadius A := by
  obtain ⟨hr_mem, hr_least, -, -, -⟩ := closeToStarRobertsonRadius_spec hA1
  obtain ⟨hs_mem, -, -, -, hs_neg⟩ := closeToStarSharpRadius_spec hA1
  set r : ℝ := closeToStarRobertsonRadius A
  have hr1 : r < 1 := hr_mem.2.trans sqrt_two_sub_one_lt_one
  have hd : 0 < 1 - 2 * r - r ^ 2 := one_sub_two_mul_sub_sq_pos hr_mem.1.le hr_mem.2
  have hrob0 : closeToStarRobertsonPhi6 A r = 0 := hr_least.1.2
  have hsharp_pos : 0 < closeToStarSharpPhi6 A r := by
    have hcomb : (1 - 2 * r - r ^ 2) * closeToStarSharpPhi6 A r =
        (1 + 2 * r - r ^ 2) * closeToStarRobertsonPhi6 A r +
          8 * r ^ 2 * (1 + 8 * r ^ 2 - r ^ 4) := by
      rw [closeToStarSharpPhi6_apply, closeToStarRobertsonPhi6_apply]
      ring
    rw [hrob0, mul_zero, zero_add] at hcomb
    have hr4 : r ^ 4 < 1 := by
      have hr2 : r ^ 2 < 1 := by nlinarith [hr_mem.1, hr1]
      nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    have hpos : 0 < 8 * r ^ 2 * (1 + 8 * r ^ 2 - r ^ 4) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hr_mem.1)) (by nlinarith [sq_nonneg r])
    nlinarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have h0 : closeToStarSharpPhi6 A (closeToStarSharpRadius A) = 0 :=
      (closeToStarSharpRadius_spec hA1).2.1.1.2
    linarith [heq ▸ hsharp_pos]
  · exact absurd hsharp_pos (not_lt_of_gt (hs_neg r ⟨hgt, hr1⟩))

end SharpHerglotzBound

/-! ### Refutation of the paper's extremal candidate and universal upper bound -/

section Counterexamples

/-- **Refutation of the paper's sharpness candidate (lines 502–510):** for every `1 < A` and
`r ∈ [0, √2 - 1)`, the unrotated map `closeToStarExtremalPlus` ($z(z + 1)/(1 - z)$) satisfies
$\mathrm{Re}\,T_{f_+}(-r) > 0$ (never turning negative on $[0, \sqrt{2} - 1)$). -/
theorem re_concavityFun_closeToStarExtremalPlus_neg_ofReal_pos {A r : ℝ} (hA : 1 < A)
    (hr0 : 0 ≤ r) (hr : r < Real.sqrt 2 - 1) :
    0 < (concavityFun A closeToStarExtremalPlus (-(r : ℂ))).re := by
  have hr1 : r < 1 := hr.trans sqrt_two_sub_one_lt_one
  rw [re_concavityFun_neg_ofReal hr0 hr1]
  have hne : -(r : ℂ) ≠ 1 := fun h ↦ by
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  have hd_pos : 0 < 1 - 2 * r - r ^ 2 := one_sub_two_mul_sub_sq_pos hr0 hr
  have hval := mul_deriv_deriv_div_closeToStarExtremalPlus hne
  have hmul_eq : -(r : ℂ) * (deriv (deriv closeToStarExtremalPlus) (-(r : ℂ)) /
      deriv closeToStarExtremalPlus (-(r : ℂ))) =
      4 * -(r : ℂ) / ((1 - -(r : ℂ)) * (1 + 2 * -(r : ℂ) - (-(r : ℂ)) ^ 2)) := by
    rw [← mul_div_assoc, hval]
  rw [hmul_eq]
  have hcast : 4 * -(r : ℂ) / ((1 - -(r : ℂ)) * (1 + 2 * -(r : ℂ) - (-(r : ℂ)) ^ 2)) =
      (((-4 * r / ((1 + r) * (1 - 2 * r - r ^ 2)) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hcast, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  have h1pr : 0 < 1 + r := by linarith
  have hfac : (2 / (A - 1)) * (((A + 1) / 2) * ((1 - r) / (1 + r)) -
        (1 + -4 * r / ((1 + r) * (1 - 2 * r - r ^ 2)))) =
      ((A - 1) * (1 - r) * (1 - 2 * r - r ^ 2) + 4 * r * (1 + r) ^ 2) /
        ((A - 1) * (1 + r) * (1 - 2 * r - r ^ 2)) := by
    have hA_ne : A - 1 ≠ 0 := (sub_pos.mpr hA).ne'
    field_simp [hA_ne, h1pr.ne', hd_pos.ne']
    ring
  rw [hfac]
  refine div_pos ?_ (by positivity)
  have h1 : 0 < (A - 1) * (1 - r) * (1 - 2 * r - r ^ 2) :=
    mul_pos (mul_pos (sub_pos.mpr hA) (sub_pos.mpr hr1)) hd_pos
  have h2 : 0 ≤ 4 * r * (1 + r) ^ 2 := by positivity
  linarith

/-- Universal upper bound: for every `A : ℝ`, the radius of concavity of `IsCloseToStarId` is at
most $\sqrt{2} - 1$, because `closeToStarExtremalPlus` has a critical point at
$z = -(\sqrt{2} - 1)$. -/
theorem radiusOfConcavity_isCloseToStarId_le_sqrt_two_sub_one (A : ℝ) :
    radiusOfConcavity A {f : ℂ → ℂ | IsCloseToStarId f} ≤ Real.sqrt 2 - 1 := by
  refine radiusOfConcavity_le_of_not_forall sqrt_two_sub_one_pos.le fun r hr hall ↦ ?_
  have hconc := hall closeToStarExtremalPlus isCloseToStarId_closeToStarExtremalPlus
  let z₀ : ℂ := -((Real.sqrt 2 - 1 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    dsimp [z₀]
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg sqrt_two_sub_one_pos.le]
    exact hr.1
  have hne1 : z₀ ≠ 1 := fun h ↦ by
    have hre := congr_arg Complex.re h
    simp only [z₀, Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hre
    linarith [sqrt_two_sub_one_pos]
  have hd0 : deriv closeToStarExtremalPlus z₀ = 0 := by
    rw [deriv_closeToStarExtremalPlus hne1]
    have hnum : 1 + 2 * z₀ - z₀ ^ 2 = 0 := by
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hreal : (1 : ℝ) + 2 * -(Real.sqrt 2 - 1) - (-(Real.sqrt 2 - 1)) ^ 2 = 0 := by
        linear_combination -hsq
      have hcast : 1 + 2 * z₀ - z₀ ^ 2 =
          (((1 + 2 * -(Real.sqrt 2 - 1) - (-(Real.sqrt 2 - 1)) ^ 2 : ℝ) : ℂ)) := by
        dsimp [z₀]
        push_cast
        ring
      rw [hcast, hreal, Complex.ofReal_zero]
    rw [hnum, zero_div]
  exact hconc.deriv_ne_zero hz₀_mem hd0

end Counterexamples

end Papers.arxiv_2408_15544
