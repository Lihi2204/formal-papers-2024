module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13328.CharacteristicRoots
public import Papers.arxiv_2406_13328.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2406_13328.LogDerivSubordination
import Papers.arxiv_2406_13328.SingleParamRoots
import Papers.arxiv_2406_13328.SubordinationBounds
import Papers.arxiv_2406_13328.TailAndSectionBounds

/-!
# Radii of Convexity, Starlikeness, and Close-to-Convexity for Sections of $\mathcal{G}(\alpha)$

Formalization of Theorems 3.1, 3.2, 3.3 and Corollaries 3.1, 3.2, 3.3 (`maing.tex:168-422`)
for all $n \ge 2$ from *"Radii for sections of functions convex in one direction"*
(`arXiv:2406.13328`), together with joint non-vacuity checks on the extremal functions
`extremalTwo (1 / 2)` and `extremalTwo 1`:

- **Theorem 3.1 & Corollary 3.1** (`isConvexOfOrderOn_sectionPoly`, `isConvexOn_sectionPoly`):
  for $f \in \mathcal{G}(\alpha)$ ($\alpha \in (0, 1]$), $\beta < 1$, and $n \ge 2$, the section
  $s_n(z; f)$ is convex of order $\beta$ on `Metric.ball 0 (radiusConvex α β)`.
- **Theorem 3.2 & Corollary 3.2** (`isStarlikeOfOrderOn_sectionPoly`, `isStarlikeOn_sectionPoly`):
  for $f \in \mathcal{G}(\alpha)$ ($\alpha \in (0, 1]$), $\beta \in [0, 1)$, and $n \ge 2$, the
  section $s_n(z; f)$ is starlike of order $\beta$ on `Metric.ball 0 (radiusStarlike α β)`.
- **Theorem 3.3 & Corollary 3.3** (`isCloseToConvexOfOrderOn_sectionPoly`,
  `isCloseToConvexOn_sectionPoly`): for $f \in \mathcal{G}(\alpha)$ ($\alpha \in (0, 1]$),
  $\beta < 1$, and $n \ge 2$, the section $s_n(z; f)$ is close-to-convex of order $\beta$ on
  `Metric.ball 0 (radiusCloseToConvex α β)`.

## Main declarations

- `Papers.arxiv_2406_13328.psi3`, `Papers.arxiv_2406_13328.psi4`,
  `Papers.arxiv_2406_13328.psi3_pos_of_lt_radiusConvex`,
  `Papers.arxiv_2406_13328.norm_deriv_tailRemainder_lt_norm_deriv`,
  `Papers.arxiv_2406_13328.isConvexOfOrderOn_sectionPoly`,
  `Papers.arxiv_2406_13328.isConvexOn_sectionPoly`
- `Papers.arxiv_2406_13328.psi7`, `Papers.arxiv_2406_13328.psi7_pos`,
  `Papers.arxiv_2406_13328.psi8`,
  `Papers.arxiv_2406_13328.norm_tailRemainder_lt_norm`,
  `Papers.arxiv_2406_13328.isStarlikeOfOrderOn_sectionPoly`,
  `Papers.arxiv_2406_13328.isStarlikeOn_sectionPoly`
- `Papers.arxiv_2406_13328.psi11`,
  `Papers.arxiv_2406_13328.isCloseToConvexOfOrderOn_sectionPoly`,
  `Papers.arxiv_2406_13328.isCloseToConvexOn_sectionPoly`
- `Papers.arxiv_2406_13328.extremalTwo_half_radii_nonvacuous`,
  `Papers.arxiv_2406_13328.extremalTwo_one_joint_radii_nonvacuous`,
  `Papers.arxiv_2406_13328.not_forall_theta_re_exp_I_mul_deriv_div_pos`

## Source correspondence

In `maing.tex`:
- Section 1 (`maing.tex:61`): `not_forall_theta_re_exp_I_mul_deriv_div_pos`.
- Section 3.1 (`\label{Th2.0}`, `\eqref{econ}`, `\eqref{ez}`, `\eqref{k1}`, `\eqref{cg(a)re}`,
  `maing.tex:168-256`): `psi3`, `psi4`, `isConvexOfOrderOn_sectionPoly`,
  `isConvexOn_sectionPoly`.
- Section 3.1 (`\label{Th2.1}`, `\eqref{2.1}`, `\eqref{2.11.1}`, `\eqref{sg(a)re}`,
  `maing.tex:262-369`): `psi7`, `psi8`, `isStarlikeOfOrderOn_sectionPoly`,
  `isStarlikeOn_sectionPoly`.
- Section 3.1 (`\label{Th2.2}`, `\eqref{2.12}`, `\eqref{ctcg(a)re}`,
  `maing.tex:373-422`): `psi11`, `isCloseToConvexOfOrderOn_sectionPoly`,
  `isCloseToConvexOn_sectionPoly`.

## Formalization Notes

- In Section 1 (`maing.tex:61`), the prose defines close-to-convexity (and of order $\beta$)
  for *every* convex function $\psi$ and *all* $\theta \in \mathbb{R}$ rather than requiring
  existence of $(\psi, \theta)$; even for `id`, `ψ = id`, `θ = Real.pi`, and `z = 0`, the real
  part is `-1 < 0` (`not_forall_theta_re_exp_I_mul_deriv_div_pos`).
- On the statements of Theorems 3.1, 3.2, 3.3 and Corollaries 3.1, 3.3, none (for the
  Corollary 3.2 uniqueness interval `[0, 1)` vs `(0, 1)`, see `SingleParamRoots.lean`). Notice
  that our proofs of Theorems 3.1 and 3.2 avoid the paper's unproved $\alpha$-monotonicity
  claims for $\psi_4$ and $\psi_8$ by relating $\psi_4 - \beta$ and $\psi_8 - \beta$ directly
  to `funcI α β` and `funcJ α β`.
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2406_13328

private lemma neg_norm_le_re (w : ℂ) : -‖w‖ ≤ w.re := by
  have h := Complex.re_le_norm (-w)
  rw [Complex.neg_re, norm_neg] at h
  linarith

private lemma norm_sub_ge_sub_norm (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := by
  linarith [norm_sub_norm_le a b]

/-! ### 1. Radius of convexity of order $\beta$ (Theorem 3.1 and Corollary 3.1) -/

section ConvexityRadius

/-- Auxiliary function $\psi_3(\alpha, \rho) = (1 - \rho)^\alpha + \alpha(\ln(1 - \rho) + \rho)$
from `\eqref{ez}` (`maing.tex:220`), bounding $|f'(z)| - |\sigma_n'(z; f)|$ from below. -/
noncomputable def psi3 (α ρ : ℝ) : ℝ :=
  (1 - ρ) ^ α + α * (Real.log (1 - ρ) + ρ)

theorem psi3_def (α ρ : ℝ) :
    psi3 α ρ = (1 - ρ) ^ α + α * (Real.log (1 - ρ) + ρ) := by rfl

theorem psi3_zero (α : ℝ) : psi3 α 0 = 1 := by
  simp [psi3_def]

theorem continuousOn_psi3 (α : ℝ) : ContinuousOn (psi3 α) (Set.Ico 0 1) := by
  rw [show psi3 α = fun t : ℝ ↦ (1 - t) ^ α + α * (Real.log (1 - t) + t) from
    funext (psi3_def α)]
  intro ρ hρ
  have h1ρ : (1 - ρ : ℝ) ≠ 0 := by linarith [hρ.2]
  have hsub : ContinuousWithinAt (fun t ↦ 1 - t) (Set.Ico 0 1) ρ :=
    (continuous_const.sub continuous_id).continuousWithinAt
  have hrpow : ContinuousWithinAt (fun t ↦ (1 - t) ^ α) (Set.Ico 0 1) ρ :=
    hsub.rpow_const (Or.inl h1ρ)
  have hlog : ContinuousWithinAt (fun t ↦ Real.log (1 - t)) (Set.Ico 0 1) ρ :=
    (Real.continuousAt_log h1ρ).continuousWithinAt.comp hsub (mapsTo_univ _ _)
  exact hrpow.add
    (continuous_const.continuousWithinAt.mul (hlog.add continuous_id.continuousWithinAt))

/-- Auxiliary function $\psi_4(\alpha, \rho)$ from `\eqref{cg(a)re}` (`maing.tex:238-239`),
bounding $\Re(1 + z s_n''(z; f) / s_n'(z; f))$ from below. -/
noncomputable def psi4 (α ρ : ℝ) : ℝ :=
  ((1 - ρ) ^ α * (1 - ρ * (1 + α)) + α * ρ * (1 - 2 * ρ) + α * (1 - ρ) * Real.log (1 - ρ)) /
    ((1 - ρ) * psi3 α ρ)

theorem psi4_def (α ρ : ℝ) :
    psi4 α ρ =
      ((1 - ρ) ^ α * (1 - ρ * (1 + α)) + α * ρ * (1 - 2 * ρ) +
          α * (1 - ρ) * Real.log (1 - ρ)) / ((1 - ρ) * psi3 α ρ) := by rfl

/-- Exact algebraic identity linking `psi3 α ρ` and `funcI α β ρ`. -/
theorem psi3_eq_sub_funcI (α β ρ : ℝ) :
    (1 - β) * (1 - ρ) * psi3 α ρ = α * ρ * (1 - ρ) ^ α + α * ρ ^ 2 - funcI α β ρ := by
  rw [psi3_def, funcI_def]
  ring

/-- Exact algebraic identity `psi4 α ρ - β = -funcI α β ρ / ((1 - ρ) * psi3 α ρ)`. -/
theorem psi4_sub_eq (α β : ℝ) {ρ : ℝ} (hρ : ρ < 1) (hψ : psi3 α ρ ≠ 0) :
    psi4 α ρ - β = -funcI α β ρ / ((1 - ρ) * psi3 α ρ) := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.ne'
  have hden : (1 - ρ) * psi3 α ρ ≠ 0 := mul_ne_zero h1ρ hψ
  rw [psi4_def, funcI_def]
  field_simp [hden]
  rw [psi3_def]
  ring

private lemma psi4_eq_sub_bound {α ρ : ℝ} (hρ : ρ < 1) (hψ : psi3 α ρ ≠ 0) :
    1 - α * ρ / (1 - ρ) -
        ((α * ρ / (1 - ρ)) * (-α * (Real.log (1 - ρ) + ρ)) + ρ * (α * ρ / (1 - ρ))) /
          psi3 α ρ =
      psi4 α ρ := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.ne'
  rw [psi4_def]
  field_simp [h1ρ, hψ]
  rw [psi3_def]
  ring

/-- Strict positivity `0 < psi3 α ρ` on `[0, radiusConvex α β)` for `0 < α` and `β < 1`. -/
theorem psi3_pos_of_lt_radiusConvex {α β ρ : ℝ} (hα : 0 < α) (hβ : β < 1) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < radiusConvex α β) : 0 < psi3 α ρ := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · rw [psi3_zero]
    exact zero_lt_one
  · obtain ⟨hr_mem, _, hI_neg⟩ := radiusConvex_spec hα hβ
    have hρ1 : ρ < 1 := hρ.trans hr_mem.2
    have h1β : 0 < 1 - β := sub_pos.mpr hβ
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hI : funcI α β ρ < 0 := hI_neg ρ ⟨hρ_pos, hρ⟩
    have hrpow : 0 ≤ (1 - ρ) ^ α := Real.rpow_nonneg h1ρ.le α
    have hterm : 0 ≤ α * ρ * (1 - ρ) ^ α := mul_nonneg (mul_nonneg hα.le hρ_pos.le) hrpow
    have hprod : 0 < (1 - β) * (1 - ρ) * psi3 α ρ := by
      rw [psi3_eq_sub_funcI]
      nlinarith [sq_nonneg ρ, hterm]
    exact pos_of_mul_pos_right hprod (mul_pos h1β h1ρ).le

/-- Strict lower bound `β < psi4 α ρ` on `(0, radiusConvex α β)` for `0 < α` and `β < 1`. -/
theorem beta_lt_psi4_of_lt_radiusConvex {α β ρ : ℝ} (hα : 0 < α) (hβ : β < 1) (hρ0 : 0 < ρ)
    (hρ : ρ < radiusConvex α β) : β < psi4 α ρ := by
  obtain ⟨hr_mem, _, hI_neg⟩ := radiusConvex_spec hα hβ
  have hρ1 : ρ < 1 := hρ.trans hr_mem.2
  have hψ : 0 < psi3 α ρ := psi3_pos_of_lt_radiusConvex hα hβ hρ0.le hρ
  have hsub := psi4_sub_eq α β hρ1 hψ.ne'
  have hI : funcI α β ρ < 0 := hI_neg ρ ⟨hρ0, hρ⟩
  have hden : 0 < (1 - ρ) * psi3 α ρ := mul_pos (sub_pos.mpr hρ1) hψ
  have hpos : 0 < psi4 α ρ - β := by
    rw [hsub]
    exact div_pos (neg_pos.mpr hI) hden
  linarith

/-- Inequality `\eqref{k1}` (`maing.tex:229`) on `Metric.ball (0 : ℂ) (radiusConvex α β)`:
`‖deriv (tailRemainder n f) z‖ < ‖deriv f z‖`. -/
theorem norm_deriv_tailRemainder_lt_norm_deriv {α β : ℝ} (hα1 : α ≤ 1) (hβ1 : β < 1)
    {f : ℂ → ℂ} (hf : InClassGAlpha α f) {n : ℕ} (hn : 2 ≤ n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (radiusConvex α β)) :
    ‖deriv (tailRemainder n f) z‖ < ‖deriv f z‖ := by
  obtain ⟨⟨_, hrK1⟩, _, _⟩ := radiusConvex_spec hf.alpha_pos hβ1
  have hz_lt : ‖z‖ < radiusConvex α β := mem_ball_zero_iff.mp hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_lt.trans hrK1)
  have hψ : 0 < psi3 α ‖z‖ :=
    psi3_pos_of_lt_radiusConvex hf.alpha_pos hβ1 (norm_nonneg z) hz_lt
  have h1 := one_sub_norm_rpow_le_norm_deriv hf hz1
  have h2 := norm_deriv_tailRemainder_le hf (by linarith) hn hz1
  rw [psi3_def] at hψ
  linarith

/-- Nonvanishing of `deriv (sectionPoly n f) z` on `Metric.ball (0 : ℂ) (radiusConvex α β)`. -/
theorem deriv_sectionPoly_ne_zero_of_lt_radiusConvex {α β : ℝ} (hα1 : α ≤ 1) (hβ1 : β < 1)
    {f : ℂ → ℂ} (hf : InClassGAlpha α f) {n : ℕ} (hn : 2 ≤ n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (radiusConvex α β)) :
    deriv (sectionPoly n f) z ≠ 0 := by
  obtain ⟨⟨_, hrK1⟩, _, _⟩ := radiusConvex_spec hf.alpha_pos hβ1
  have hz_lt : ‖z‖ < radiusConvex α β := mem_ball_zero_iff.mp hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_lt.trans hrK1)
  have hlt := norm_deriv_tailRemainder_lt_norm_deriv hα1 hβ1 hf hn hz
  have hder : deriv (sectionPoly n f) z = deriv f z - deriv (tailRemainder n f) z := by
    rw [deriv_tailRemainder hf.isNormalizedAnalytic.differentiableOn n hz1]
    ring
  rw [hder]
  have hpos : 0 < ‖deriv f z - deriv (tailRemainder n f) z‖ := by
    linarith [norm_sub_ge_sub_norm (deriv f z) (deriv (tailRemainder n f) z)]
  exact norm_pos_iff.mp hpos

/-- **Theorem 3.1** (`\label{Th2.0}`, `maing.tex:168-250`): for `f ∈ InClassGAlpha α` with
`α ≤ 1`, `β < 1`, and `2 ≤ n`, the `n`-th section `sectionPoly n f` is convex of order `β` on
`Metric.ball (0 : ℂ) (radiusConvex α β)`. -/
theorem isConvexOfOrderOn_sectionPoly {α β : ℝ} (hα1 : α ≤ 1) (hβ1 : β < 1) {f : ℂ → ℂ}
    (hf : InClassGAlpha α f) {n : ℕ} (hn : 2 ≤ n) :
    IsConvexOfOrderOn (sectionPoly n f) β (radiusConvex α β) := by
  have hα0 : 0 < α := hf.alpha_pos
  obtain ⟨⟨hrK0, hrK1⟩, _, _⟩ := radiusConvex_spec hα0 hβ1
  refine isConvexOfOrderOn_iff.mpr
    ⟨hrK0, (differentiable_sectionPoly n f).differentiableOn, sectionPoly_zero n f,
      deriv_sectionPoly_zero (by omega) hf.isNormalizedAnalytic.deriv_zero,
      fun z hz ↦ deriv_sectionPoly_ne_zero_of_lt_radiusConvex hα1 hβ1 hf hn hz, ?_⟩
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using hβ1
  · have hρ0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hρr : ‖z‖ < radiusConvex α β := mem_ball_zero_iff.mp hz
    have hρ1 : ‖z‖ < 1 := hρr.trans hrK1
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hρ1
    have hf' : deriv f z ≠ 0 := hf.deriv_ne_zero hz1
    have hs' : deriv (sectionPoly n f) z ≠ 0 :=
      deriv_sectionPoly_ne_zero_of_lt_radiusConvex hα1 hβ1 hf hn hz
    have hd1 : deriv (sectionPoly n f) z = deriv f z - deriv (tailRemainder n f) z := by
      rw [deriv_tailRemainder hf.isNormalizedAnalytic.differentiableOn n hz1]
      ring
    have hd2 : deriv (deriv (sectionPoly n f)) z =
        deriv (deriv f) z - deriv (deriv (tailRemainder n f)) z := by
      rw [deriv_deriv_tailRemainder hf.isNormalizedAnalytic.differentiableOn n hz1]
      ring
    have hsub_ne : deriv f z - deriv (tailRemainder n f) z ≠ 0 := hd1 ▸ hs'
    have hid : 1 + z * deriv (deriv (sectionPoly n f)) z / deriv (sectionPoly n f) z =
        1 + z * deriv (deriv f) z / deriv f z +
          ((z * deriv (deriv f) z / deriv f z) * deriv (tailRemainder n f) z -
            z * deriv (deriv (tailRemainder n f)) z) /
            (deriv f z - deriv (tailRemainder n f) z) := by
      rw [hd1, hd2]
      field_simp [hf', hsub_ne]
      ring
    have hre_ge : 1 - ‖z * deriv (deriv f) z / deriv f z‖ -
        (‖z * deriv (deriv f) z / deriv f z‖ * ‖deriv (tailRemainder n f) z‖ +
          ‖z‖ * ‖deriv (deriv (tailRemainder n f)) z‖) /
          ‖deriv f z - deriv (tailRemainder n f) z‖ ≤
        (1 + z * deriv (deriv (sectionPoly n f)) z / deriv (sectionPoly n f) z).re := by
      rw [hid, Complex.add_re, Complex.add_re, Complex.one_re]
      have h1 := neg_norm_le_re (z * deriv (deriv f) z / deriv f z)
      have h2 := neg_norm_le_re
        (((z * deriv (deriv f) z / deriv f z) * deriv (tailRemainder n f) z -
          z * deriv (deriv (tailRemainder n f)) z) / (deriv f z - deriv (tailRemainder n f) z))
      have htri : ‖((z * deriv (deriv f) z / deriv f z) * deriv (tailRemainder n f) z -
          z * deriv (deriv (tailRemainder n f)) z) / (deriv f z - deriv (tailRemainder n f) z)‖ ≤
          (‖z * deriv (deriv f) z / deriv f z‖ * ‖deriv (tailRemainder n f) z‖ +
            ‖z‖ * ‖deriv (deriv (tailRemainder n f)) z‖) /
            ‖deriv f z - deriv (tailRemainder n f) z‖ := by
        rw [norm_div]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
        calc
          ‖(z * deriv (deriv f) z / deriv f z) * deriv (tailRemainder n f) z -
              z * deriv (deriv (tailRemainder n f)) z‖
              ≤ ‖(z * deriv (deriv f) z / deriv f z) * deriv (tailRemainder n f) z‖ +
                  ‖z * deriv (deriv (tailRemainder n f)) z‖ := norm_sub_le _ _
          _ = ‖z * deriv (deriv f) z / deriv f z‖ * ‖deriv (tailRemainder n f) z‖ +
                ‖z‖ * ‖deriv (deriv (tailRemainder n f)) z‖ := by rw [norm_mul, norm_mul]
      linarith
    have hψ : 0 < psi3 α ‖z‖ := psi3_pos_of_lt_radiusConvex hα0 hβ1 hρ0.le hρr
    have hq_bd := norm_mul_deriv_deriv_div_le hf hz1
    have hσ1_bd := norm_deriv_tailRemainder_le hf (by linarith) hn hz1
    have hσ2_bd := norm_deriv_deriv_tailRemainder_le hf (by linarith) hn hz1
    have hf'_lb := one_sub_norm_rpow_le_norm_deriv hf hz1
    have hden_ge : psi3 α ‖z‖ ≤ ‖deriv f z - deriv (tailRemainder n f) z‖ := by
      rw [psi3_def]
      linarith [norm_sub_ge_sub_norm (deriv f z) (deriv (tailRemainder n f) z)]
    have hnum_le : ‖z * deriv (deriv f) z / deriv f z‖ * ‖deriv (tailRemainder n f) z‖ +
        ‖z‖ * ‖deriv (deriv (tailRemainder n f)) z‖ ≤
        (α * ‖z‖ / (1 - ‖z‖)) * (-α * (Real.log (1 - ‖z‖) + ‖z‖)) +
          ‖z‖ * (α * ‖z‖ / (1 - ‖z‖)) := by
      gcongr
    have hfrac_le : (‖z * deriv (deriv f) z / deriv f z‖ * ‖deriv (tailRemainder n f) z‖ +
        ‖z‖ * ‖deriv (deriv (tailRemainder n f)) z‖) /
          ‖deriv f z - deriv (tailRemainder n f) z‖ ≤
        ((α * ‖z‖ / (1 - ‖z‖)) * (-α * (Real.log (1 - ‖z‖) + ‖z‖)) +
          ‖z‖ * (α * ‖z‖ / (1 - ‖z‖))) / psi3 α ‖z‖ :=
      div_le_div₀ ((add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans hnum_le) hnum_le hψ hden_ge
    have hψ4_le : psi4 α ‖z‖ ≤
        (1 + z * deriv (deriv (sectionPoly n f)) z / deriv (sectionPoly n f) z).re := by
      rw [← psi4_eq_sub_bound hρ1 hψ.ne']
      linarith
    exact (beta_lt_psi4_of_lt_radiusConvex hα0 hβ1 hρ0 hρr).trans_le hψ4_le

/-- **Corollary 3.1** (`\label{c1}`, `maing.tex:253-256`): for `f ∈ InClassG` and `2 ≤ n`, the
`n`-th section `sectionPoly n f` is convex on `Metric.ball (0 : ℂ) (radiusConvex 1 0)`. -/
theorem isConvexOn_sectionPoly {f : ℂ → ℂ} (hf : InClassG f) {n : ℕ} (hn : 2 ≤ n) :
    IsConvexOn (sectionPoly n f) (radiusConvex 1 0) :=
  isConvexOfOrderOn_sectionPoly le_rfl zero_lt_one hf hn

end ConvexityRadius

/-! ### 2. Radius of starlikeness of order $\beta$ (Theorem 3.2 and Corollary 3.2) -/

section StarlikenessRadius

/-- Auxiliary function $\psi_7(\alpha, \rho)$ (`maing.tex:331`), bounding
$|f(z)| - |\sigma_n(z; f)|$ from below. -/
noncomputable def psi7 (α ρ : ℝ) : ℝ :=
  (1 - (1 - ρ) ^ (1 + α)) / (1 + α) - α * ((1 - ρ) * Real.log (1 - ρ) + ρ - ρ ^ 2 / 2)

theorem psi7_def (α ρ : ℝ) :
    psi7 α ρ =
      (1 - (1 - ρ) ^ (1 + α)) / (1 + α) - α * ((1 - ρ) * Real.log (1 - ρ) + ρ - ρ ^ 2 / 2) := by
  rfl

theorem psi7_zero (α : ℝ) : psi7 α 0 = 0 := by
  simp [psi7_def]

private lemma quad_le_one_sub_rpow_div {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ρ - ρ ^ 2 / 2 ≤ (1 - (1 - ρ) ^ (1 + α)) / (1 + α) := by
  let g : ℝ → ℝ := fun t ↦ (1 - (1 - t) ^ (1 + α)) / (1 + α) - (t - t ^ 2 / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have h1α : 1 + α ≠ 0 := by linarith
  have hderiv : ∀ t ∈ Set.Icc 0 ρ, HasDerivAt g ((1 - t) ^ α - (1 - t)) t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hρ1)
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    have hpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (1 + α))
        ((1 + α) * (1 - t) ^ (1 + α - 1) * (-1)) t :=
      (hsub.rpow_const (p := 1 + α) (Or.inl h1t.ne')).congr_deriv (by ring)
    have hfirst : HasDerivAt (fun s : ℝ ↦ (1 - (1 - s) ^ (1 + α)) / (1 + α))
        ((1 - t) ^ α) t := by
      refine (hpow.const_sub 1).div_const (1 + α) |>.congr_deriv ?_
      have hexp : 1 + α - 1 = α := by ring
      rw [hexp]
      field_simp [h1α]
    have hsecond : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      refine ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
      ring
    exact hfirst.sub hsecond
  have hmono : MonotoneOn g (Set.Icc 0 ρ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ρ)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have ht_icc := interior_subset ht
    have h1t_pos : 0 < 1 - t := sub_pos.mpr (ht_icc.2.trans_lt hρ1)
    have h1t_le : 1 - t ≤ 1 := by linarith [ht_icc.1]
    have hrpow_ge : 1 - t ≤ (1 - t) ^ α := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h1t_pos h1t_le hα1
    linarith
  have hle := hmono ⟨le_rfl, hρ0⟩ ⟨hρ0, le_rfl⟩ hρ0
  rw [hg0] at hle
  dsimp [g] at hle
  linarith

/-- Strict positivity `0 < psi7 α ρ` for `0 < α ≤ 1` and `0 < ρ < 1`. -/
theorem psi7_pos {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < psi7 α ρ := by
  have h1 := quad_le_one_sub_rpow_div hα0 hα1 hρ0.le hρ1
  have hS_nn : 0 ≤ (1 - ρ) * Real.log (1 - ρ) + ρ - ρ ^ 2 / 2 := by
    rw [← tailSeriesS1_two hρ0.le hρ1, tailSeriesS1_def]
    exact tsum_nonneg fun k ↦ by positivity
  have hαS : α * ((1 - ρ) * Real.log (1 - ρ) + ρ - ρ ^ 2 / 2) ≤
      (1 - ρ) * Real.log (1 - ρ) + ρ - ρ ^ 2 / 2 := by
    simpa using mul_le_mul_of_nonneg_right hα1 hS_nn
  have hlog_neg : Real.log (1 - ρ) < 0 := Real.log_neg (sub_pos.mpr hρ1) (by linarith)
  have hterm_pos : 0 < -(1 - ρ) * Real.log (1 - ρ) := by
    nlinarith [mul_pos (sub_pos.mpr hρ1) (neg_pos.mpr hlog_neg)]
  rw [psi7_def]
  linarith

/-- Inequality `\eqref{2.11.1}` (`maing.tex:325`): `‖tailRemainder n f z‖ < ‖f z‖` on
`Metric.ball (0 : ℂ) 1 \ {0}` for `f ∈ InClassGAlpha α` with `α ≤ 1` and `2 ≤ n`. -/
theorem norm_tailRemainder_lt_norm {α : ℝ} (hα1 : α ≤ 1) {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖tailRemainder n f z‖ < ‖f z‖ := by
  have hρ0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hρ1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hψ : 0 < psi7 α ‖z‖ := psi7_pos hf.alpha_pos hα1 hρ0 hρ1
  have h1 := norm_ge_of_inClassGAlpha hf hα1 hz
  have h2 := norm_tailRemainder_le hf (by linarith) hn hz
  rw [psi7_def] at hψ
  linarith

/-- Nonvanishing of `sectionPoly n f z` on `Metric.ball (0 : ℂ) 1 \ {0}` for
`f ∈ InClassGAlpha α` with `α ≤ 1` and `2 ≤ n`. -/
theorem sectionPoly_ne_zero_of_ball {α : ℝ} (hα1 : α ≤ 1) {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    sectionPoly n f z ≠ 0 := by
  have hlt := norm_tailRemainder_lt_norm hα1 hf hn hz hz0
  have hsub : sectionPoly n f z = f z - tailRemainder n f z := by
    rw [tailRemainder_apply]
    ring
  rw [hsub]
  have hpos : 0 < ‖f z - tailRemainder n f z‖ := by
    linarith [norm_sub_ge_sub_norm (f z) (tailRemainder n f z)]
  exact norm_pos_iff.mp hpos

/-- Auxiliary function $\psi_8(\alpha, \rho)$ from `\eqref{sg(a)re}` (`maing.tex:341`),
bounding $\Re(z s_n'(z; f) / s_n(z; f))$ from below. -/
noncomputable def psi8 (α ρ : ℝ) : ℝ :=
  ((1 - ρ) * (1 - (1 - ρ) ^ (1 + α)) +
      α * (1 + α - ρ) * ((3 * ρ - 2) * Real.log (1 - ρ) - 2 * ρ + 2 * ρ ^ 2)) /
    ((1 + α - ρ) * psi7 α ρ)

theorem psi8_def (α ρ : ℝ) :
    psi8 α ρ =
      ((1 - ρ) * (1 - (1 - ρ) ^ (1 + α)) +
          α * (1 + α - ρ) * ((3 * ρ - 2) * Real.log (1 - ρ) - 2 * ρ + 2 * ρ ^ 2)) /
        ((1 + α - ρ) * psi7 α ρ) := by rfl

/-- Exact algebraic identity `(1 + α) * (1 + α - ρ) * psi7 α ρ * (psi8 α ρ - β) = funcJ α β ρ`.
-/
theorem mul_psi8_sub_eq_funcJ {α β ρ : ℝ} (h1α : 1 + α ≠ 0) (hden : 1 + α - ρ ≠ 0)
    (hψ : psi7 α ρ ≠ 0) :
    (1 + α) * (1 + α - ρ) * psi7 α ρ * (psi8 α ρ - β) = funcJ α β ρ := by
  rw [psi8_def, funcJ_def]
  have hdiv : (1 + α - ρ) * psi7 α ρ ≠ 0 := mul_ne_zero hden hψ
  field_simp [hdiv]
  rw [psi7_def]
  field_simp [h1α]
  ring

private lemma psi8_eq_sub_bound {α ρ : ℝ} (h1α : 1 + α ≠ 0) (hden : 1 + α - ρ ≠ 0)
    (hψ : psi7 α ρ ≠ 0) :
    (1 + α) * (1 - ρ) / (1 + α - ρ) -
        ((1 + α - (1 - α) * ρ) / (1 + α - ρ) *
            (α * ((1 - ρ) * Real.log (1 - ρ) + ρ - ρ ^ 2 / 2)) +
          ρ * (-α * (Real.log (1 - ρ) + ρ))) / psi7 α ρ =
      psi8 α ρ := by
  rw [psi8_def]
  have hdiv : (1 + α - ρ) * psi7 α ρ ≠ 0 := mul_ne_zero hden hψ
  field_simp [hdiv, hden, hψ]
  rw [psi7_def]
  field_simp [h1α]
  ring

/-- Strict lower bound `β < psi8 α ρ` on `(0, radiusStarlike α β)` for `0 < α ≤ 1` and
`0 ≤ β < 1`. -/
theorem beta_lt_psi8_of_lt_radiusStarlike {α β ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ0 : 0 < ρ) (hρ : ρ < radiusStarlike α β) :
    β < psi8 α ρ := by
  obtain ⟨hr_mem, _, hJ_pos⟩ := radiusStarlike_spec hα0 hβ0 hβ1
  have hρ1 : ρ < 1 := hρ.trans hr_mem.2
  have h1α : 0 < 1 + α := by linarith
  have hden : 0 < 1 + α - ρ := by linarith
  have hψ : 0 < psi7 α ρ := psi7_pos hα0 hα1 hρ0 hρ1
  have hJ : 0 < funcJ α β ρ := hJ_pos ρ ⟨hρ0, hρ⟩
  have hid := mul_psi8_sub_eq_funcJ (β := β) h1α.ne' hden.ne' hψ.ne'
  have hpref : 0 < (1 + α) * (1 + α - ρ) * psi7 α ρ := by positivity
  have hdiff : 0 < psi8 α ρ - β :=
    pos_of_mul_pos_right (hid.symm ▸ hJ) hpref.le
  linarith

/-- **Theorem 3.2** (`\label{Th2.1}`, `maing.tex:262-363`): for `f ∈ InClassGAlpha α` with
`α ≤ 1`, `0 ≤ β < 1`, and `2 ≤ n`, the `n`-th section `sectionPoly n f` is starlike of order `β`
on `Metric.ball (0 : ℂ) (radiusStarlike α β)`. -/
theorem isStarlikeOfOrderOn_sectionPoly {α β : ℝ} (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {f : ℂ → ℂ} (hf : InClassGAlpha α f) {n : ℕ} (hn : 2 ≤ n) :
    IsStarlikeOfOrderOn (sectionPoly n f) β (radiusStarlike α β) := by
  have hα0 : 0 < α := hf.alpha_pos
  obtain ⟨⟨hrS0, hrS1⟩, _, _⟩ := radiusStarlike_spec hα0 hβ0 hβ1
  refine isStarlikeOfOrderOn_of_ne_zero hrS0 hβ1
    (differentiable_sectionPoly n f).differentiableOn
    (sectionPoly_zero n f) (deriv_sectionPoly_zero (by omega) hf.isNormalizedAnalytic.deriv_zero)
    (fun z hz hz0 ↦
      sectionPoly_ne_zero_of_ball hα1 hf hn (Metric.ball_subset_ball hrS1.le hz) hz0)
    ?_
  intro z hz hz0
  have hρ0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hρr : ‖z‖ < radiusStarlike α β := mem_ball_zero_iff.mp hz
  have hρ1 : ‖z‖ < 1 := hρr.trans hrS1
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hρ1
  have hf_ne : f z ≠ 0 := by
    have hlt := norm_tailRemainder_lt_norm hα1 hf hn hz1 hz0
    exact norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hlt)
  have hs_ne : sectionPoly n f z ≠ 0 := sectionPoly_ne_zero_of_ball hα1 hf hn hz1 hz0
  have hsub_ne : f z - tailRemainder n f z ≠ 0 := by
    simpa [tailRemainder_apply, sub_sub_cancel] using hs_ne
  have hda : DifferentiableAt ℂ f z :=
    hf.isNormalizedAnalytic.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz1)
  have hld : Complex.logDerivNormalized f z = z * deriv f z / f z :=
    Complex.logDerivNormalized_eq_mul_deriv_div hda hf.isNormalizedAnalytic.map_zero hz0 hf_ne
  have hs_eq : sectionPoly n f z = f z - tailRemainder n f z := by
    rw [tailRemainder_apply]
    ring
  have hds_eq : deriv (sectionPoly n f) z = deriv f z - deriv (tailRemainder n f) z := by
    rw [deriv_tailRemainder hf.isNormalizedAnalytic.differentiableOn n hz1]
    ring
  have hid : z * deriv (sectionPoly n f) z / sectionPoly n f z =
      Complex.logDerivNormalized f z +
        (Complex.logDerivNormalized f z * tailRemainder n f z - z * deriv (tailRemainder n f) z) /
          (f z - tailRemainder n f z) := by
    rw [hld, hs_eq, hds_eq]
    field_simp [hf_ne, hsub_ne]
    ring
  have hre_ge : (Complex.logDerivNormalized f z).re -
      (‖Complex.logDerivNormalized f z‖ * ‖tailRemainder n f z‖ +
        ‖z‖ * ‖deriv (tailRemainder n f) z‖) / ‖f z - tailRemainder n f z‖ ≤
      (z * deriv (sectionPoly n f) z / sectionPoly n f z).re := by
    rw [hid, Complex.add_re]
    have h1 := neg_norm_le_re
      ((Complex.logDerivNormalized f z * tailRemainder n f z -
          z * deriv (tailRemainder n f) z) / (f z - tailRemainder n f z))
    have htri : ‖(Complex.logDerivNormalized f z * tailRemainder n f z -
          z * deriv (tailRemainder n f) z) / (f z - tailRemainder n f z)‖ ≤
        (‖Complex.logDerivNormalized f z‖ * ‖tailRemainder n f z‖ +
          ‖z‖ * ‖deriv (tailRemainder n f) z‖) / ‖f z - tailRemainder n f z‖ := by
      rw [norm_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      calc
        ‖Complex.logDerivNormalized f z * tailRemainder n f z - z * deriv (tailRemainder n f) z‖
            ≤ ‖Complex.logDerivNormalized f z * tailRemainder n f z‖ +
                ‖z * deriv (tailRemainder n f) z‖ := norm_sub_le _ _
        _ = ‖Complex.logDerivNormalized f z‖ * ‖tailRemainder n f z‖ +
              ‖z‖ * ‖deriv (tailRemainder n f) z‖ := by rw [norm_mul, norm_mul]
    linarith
  have h1α : 0 < 1 + α := by linarith
  have hden : 0 < 1 + α - ‖z‖ := by linarith
  have hψ : 0 < psi7 α ‖z‖ := psi7_pos hα0 hα1 hρ0 hρ1
  have hld_re := one_add_alpha_mul_one_sub_norm_div_le_re_logDerivNormalized hf hα1 hz1
  have hld_norm := norm_logDerivNormalized_le hf hα1 hz1
  have hσ_bd := norm_tailRemainder_le hf (by linarith) hn hz1
  have hσ'_bd := norm_deriv_tailRemainder_le hf (by linarith) hn hz1
  have hf_lb := norm_ge_of_inClassGAlpha hf hα1 hz1
  have hden_ge : psi7 α ‖z‖ ≤ ‖f z - tailRemainder n f z‖ := by
    rw [psi7_def]
    linarith [norm_sub_ge_sub_norm (f z) (tailRemainder n f z)]
  have hA_nn : 0 ≤ (1 + α - (1 - α) * ‖z‖) / (1 + α - ‖z‖) := (norm_nonneg _).trans hld_norm
  have hnum_le : ‖Complex.logDerivNormalized f z‖ * ‖tailRemainder n f z‖ +
      ‖z‖ * ‖deriv (tailRemainder n f) z‖ ≤
      (1 + α - (1 - α) * ‖z‖) / (1 + α - ‖z‖) *
        (α * ((1 - ‖z‖) * Real.log (1 - ‖z‖) + ‖z‖ - ‖z‖ ^ 2 / 2)) +
      ‖z‖ * (-α * (Real.log (1 - ‖z‖) + ‖z‖)) := by
    gcongr
  have hfrac_le : (‖Complex.logDerivNormalized f z‖ * ‖tailRemainder n f z‖ +
      ‖z‖ * ‖deriv (tailRemainder n f) z‖) / ‖f z - tailRemainder n f z‖ ≤
      ((1 + α - (1 - α) * ‖z‖) / (1 + α - ‖z‖) *
          (α * ((1 - ‖z‖) * Real.log (1 - ‖z‖) + ‖z‖ - ‖z‖ ^ 2 / 2)) +
        ‖z‖ * (-α * (Real.log (1 - ‖z‖) + ‖z‖))) / psi7 α ‖z‖ :=
    div_le_div₀ ((add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans hnum_le) hnum_le hψ hden_ge
  have hψ8_le : psi8 α ‖z‖ ≤ (z * deriv (sectionPoly n f) z / sectionPoly n f z).re := by
    rw [← psi8_eq_sub_bound h1α.ne' hden.ne' hψ.ne']
    linarith
  exact (beta_lt_psi8_of_lt_radiusStarlike hα0 hα1 hβ0 hβ1 hρ0 hρr).trans_le hψ8_le

/-- **Corollary 3.2** (`\label{c2}`, `maing.tex:366-369`): for `f ∈ InClassG` and `2 ≤ n`, the
`n`-th section `sectionPoly n f` is starlike on `Metric.ball (0 : ℂ) (radiusStarlike 1 0)`. -/
theorem isStarlikeOn_sectionPoly {f : ℂ → ℂ} (hf : InClassG f) {n : ℕ} (hn : 2 ≤ n) :
    IsStarlikeOn (sectionPoly n f) (radiusStarlike 1 0) :=
  isStarlikeOfOrderOn_sectionPoly le_rfl le_rfl zero_lt_one hf hn

end StarlikenessRadius

/-! ### 3. Radius of close-to-convexity of order $\beta$ (Theorem 3.3 and Corollary 3.3) -/

section CloseToConvexityRadius

/-- Auxiliary function $\psi_{11}(\alpha, \rho) =
(1 - \rho)^\alpha + \alpha(\ln(1 - \rho) + \rho)$ from `\eqref{ctcg(a)re}` (`maing.tex:403`),
bounding $\Re(s_n'(z; f))$ from below. -/
noncomputable def psi11 (α ρ : ℝ) : ℝ :=
  (1 - ρ) ^ α + α * (Real.log (1 - ρ) + ρ)

theorem psi11_def (α ρ : ℝ) :
    psi11 α ρ = (1 - ρ) ^ α + α * (Real.log (1 - ρ) + ρ) := by rfl

theorem psi11_zero (α : ℝ) : psi11 α 0 = 1 := by
  simp [psi11_def]

theorem psi11_sub_eq_funcK (α β ρ : ℝ) : psi11 α ρ - β = funcK α β ρ := by
  rw [psi11_def, funcK_def]

/-- **Theorem 3.3** (`\label{Th2.2}`, `maing.tex:373-416`): for `f ∈ InClassGAlpha α` with
`α ≤ 1`, `β < 1`, and `2 ≤ n`, the `n`-th section `sectionPoly n f` is close-to-convex of order
`β` on `Metric.ball (0 : ℂ) (radiusCloseToConvex α β)`. -/
theorem isCloseToConvexOfOrderOn_sectionPoly {α β : ℝ} (hα1 : α ≤ 1) (hβ1 : β < 1) {f : ℂ → ℂ}
    (hf : InClassGAlpha α f) {n : ℕ} (hn : 2 ≤ n) :
    IsCloseToConvexOfOrderOn (sectionPoly n f) β (radiusCloseToConvex α β) := by
  have hα0 : 0 < α := hf.alpha_pos
  obtain ⟨⟨hrC0, hrC1⟩, _, hK_pos⟩ := radiusCloseToConvex_spec hα0 hβ1
  refine isCloseToConvexOfOrderOn_of_re_deriv_gt hrC0
    (differentiable_sectionPoly n f).differentiableOn (sectionPoly_zero n f)
    (deriv_sectionPoly_zero (by omega) hf.isNormalizedAnalytic.deriv_zero) fun z hz ↦ ?_
  have hρr : ‖z‖ < radiusCloseToConvex α β := mem_ball_zero_iff.mp hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hρr.trans hrC1)
  have hK : 0 < funcK α β ‖z‖ := hK_pos ‖z‖ ⟨norm_nonneg z, hρr⟩
  have hds_eq : deriv (sectionPoly n f) z = deriv f z - deriv (tailRemainder n f) z := by
    rw [deriv_tailRemainder hf.isNormalizedAnalytic.differentiableOn n hz1]
    ring
  have hre_f := one_sub_norm_rpow_le_re_deriv hf hα1 hz1
  have hre_tail : (deriv (tailRemainder n f) z).re ≤ -α * (Real.log (1 - ‖z‖) + ‖z‖) :=
    (Complex.re_le_norm _).trans (norm_deriv_tailRemainder_le hf (by linarith) hn hz1)
  have hψ11_le : psi11 α ‖z‖ ≤ (deriv (sectionPoly n f) z).re := by
    rw [hds_eq, Complex.sub_re, psi11_def]
    linarith
  rw [← psi11_sub_eq_funcK α β ‖z‖] at hK
  linarith

/-- **Corollary 3.3** (`\label{c3}`, `maing.tex:419-422`): for `f ∈ InClassG` and `2 ≤ n`, the
`n`-th section `sectionPoly n f` is close-to-convex on
`Metric.ball (0 : ℂ) (radiusCloseToConvex 1 0)`. -/
theorem isCloseToConvexOn_sectionPoly {f : ℂ → ℂ} (hf : InClassG f) {n : ℕ} (hn : 2 ≤ n) :
    IsCloseToConvexOn (sectionPoly n f) (radiusCloseToConvex 1 0) :=
  isCloseToConvexOfOrderOn_sectionPoly le_rfl zero_lt_one hf hn

end CloseToConvexityRadius

/-! ### 4. Joint non-vacuity checks -/

section NonVacuity

/-- Joint non-vacuity check at `(α, β) = (1 / 2, 1 / 4)` and `n = 2` on `extremalTwo (1 / 2)`:
`extremalTwo (1 / 2) ∈ InClassGAlpha (1 / 2)`, all three radii lie strictly in `(0, 1)`, and
`sectionPoly 2 (extremalTwo (1 / 2))` satisfies convexity, starlikeness, and close-to-convexity
of order `1 / 4` on those respective disks. -/
theorem extremalTwo_half_radii_nonvacuous :
    InClassGAlpha (1 / 2) (extremalTwo (1 / 2)) ∧
      radiusConvex (1 / 2) (1 / 4) ∈ Set.Ioo (0 : ℝ) 1 ∧
      radiusStarlike (1 / 2) (1 / 4) ∈ Set.Ioo (0 : ℝ) 1 ∧
      radiusCloseToConvex (1 / 2) (1 / 4) ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsConvexOfOrderOn (sectionPoly 2 (extremalTwo (1 / 2))) (1 / 4)
        (radiusConvex (1 / 2) (1 / 4)) ∧
      IsStarlikeOfOrderOn (sectionPoly 2 (extremalTwo (1 / 2))) (1 / 4)
        (radiusStarlike (1 / 2) (1 / 4)) ∧
      IsCloseToConvexOfOrderOn (sectionPoly 2 (extremalTwo (1 / 2))) (1 / 4)
        (radiusCloseToConvex (1 / 2) (1 / 4)) := by
  have hf := inClassGAlpha_extremalTwo (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨hf,
    (radiusConvex_spec (by norm_num) (by norm_num)).1,
    (radiusStarlike_spec (by norm_num) (by norm_num) (by norm_num)).1,
    (radiusCloseToConvex_spec (by norm_num) (by norm_num)).1,
    isConvexOfOrderOn_sectionPoly (by norm_num) (by norm_num) hf le_rfl,
    isStarlikeOfOrderOn_sectionPoly (by norm_num) (by norm_num) (by norm_num) hf le_rfl,
    isCloseToConvexOfOrderOn_sectionPoly (by norm_num) (by norm_num) hf le_rfl⟩

/-- Joint non-vacuity check at `(α, β) = (1, 0)` on `extremalTwo 1 ∈ InClassG` for all `2 ≤ n`,
pairing the four-decimal enclosures and closed form `1 - Real.exp (-1)` from `SingleParamRoots`
with Corollaries 3.1, 3.2, and 3.3. -/
theorem extremalTwo_one_joint_radii_nonvacuous {n : ℕ} (hn : 2 ≤ n) :
    InClassG (extremalTwo 1) ∧
      radiusConvex 1 0 ∈ Set.Ioo (3577 / 10000 : ℝ) (3579 / 10000) ∧
      radiusStarlike 1 0 ∈ Set.Ioo (5697 / 10000 : ℝ) (5699 / 10000) ∧
      radiusCloseToConvex 1 0 = 1 - Real.exp (-1) ∧
      radiusCloseToConvex 1 0 ∈ Set.Ioo (6321 / 10000 : ℝ) (6322 / 10000) ∧
      IsConvexOn (sectionPoly n (extremalTwo 1)) (radiusConvex 1 0) ∧
      IsStarlikeOn (sectionPoly n (extremalTwo 1)) (radiusStarlike 1 0) ∧
      IsCloseToConvexOn (sectionPoly n (extremalTwo 1)) (radiusCloseToConvex 1 0) := by
  have hf : InClassG (extremalTwo 1) := inClassGAlpha_extremalTwo zero_lt_one
  refine ⟨hf,
    radiusConvex_one_zero_bounds,
    radiusStarlike_one_zero_bounds,
    radiusCloseToConvex_one_zero,
    radiusCloseToConvex_one_zero_bounds,
    isConvexOn_sectionPoly hf hn,
    isStarlikeOn_sectionPoly hf hn,
    isCloseToConvexOn_sectionPoly hf hn⟩

end NonVacuity

/-! ### 5. Section 1 close-to-convexity quantifier erratum -/

section CloseToConvexErratum

/-- Disproof of the Section 1 (`maing.tex:61`) universal quantifier phrasing for close-to-convex
functions: even for `f = id`, taking `ψ = id`, `θ = Real.pi`, and `z = 0` yields real part `-1`,
contradicting `0 < (Complex.exp (Complex.I * θ) * deriv id z / deriv ψ z).re`. -/
theorem not_forall_theta_re_exp_I_mul_deriv_div_pos :
    ¬ ∀ (ψ : ℂ → ℂ), IsConvexOn ψ 1 → ∀ (θ : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < (Complex.exp (Complex.I * θ) * deriv id z / deriv ψ z).re := by
  intro h
  have hpi := h id (isConvexOn_id 1 one_pos) Real.pi 0 (mem_ball_self one_pos)
  have hid0 : deriv (id : ℂ → ℂ) 0 = 1 := deriv_id 0
  rw [hid0, mul_one, div_one, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at hpi
  norm_num at hpi

end CloseToConvexErratum

end Papers.arxiv_2406_13328
