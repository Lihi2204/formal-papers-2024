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

public import Papers.arxiv_2405_04301.EnergyWell
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Period Functions, Reparametrizations, Special Values, and Morse Integral Lemmas

Period domains $D_1$, $\bar{D}_1$, and $D_2$, unweighted and $q$-weighted period integrals
$\Theta_p(\gamma, E)$, $\Theta_p[u_-, u_+]$, $\Theta_p\{\alpha, r\}$, $\Theta_{p,q}(\gamma, E)$,
and $\Theta_{p,q}\{\alpha, r\}$, homeomorphic reparametrizations $\bar{D}_1 \simeq_t D_2$ and
$D_1 \simeq_t D_2$, change-of-variables identities, radicand lower bounds, positivity and
integrability, exact $\pi / 2$ special values at $p = -1$ and $\alpha = 1$, and Morse singular
integral limits for `arXiv:2405.04301v1` under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2405.04301v1`) — Section 2 Eqs. (2.5)–(2.11),
  Section 3 domains $D_1, D_2$, Eqs. (3.8)–(3.9), `\label{Lem3.2}` (`lemma_3_2`), Section 4
  Eqs. (4.1)–(4.3), Section 6.2 Eqs. (6.5)–(6.9), Section 6.3 domains $\bar{D}_1, \bar{D}_2$ and
  `\label{Lem6.4}` (`lemma_6_4`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology ContDiff Interval

namespace Papers.arxiv_2405_04301

/-! ### Part 1: Domains, Radicands, Period Functions, and `q = 1` Specializations -/

/-- Unweighted period domain $D_1 = \{(\gamma, E) \mid 0 < \gamma \land E_\gamma^* < E\}$. -/
def periodDomainD1 (p : ℝ) : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ minEnergyP p x.1 < x.2}

/-- Unfolding equation for `periodDomainD1`. -/
theorem periodDomainD1_def (p : ℝ) :
    periodDomainD1 p = {x | 0 < x.1 ∧ minEnergyP p x.1 < x.2} := rfl

/-- Weighted period domain
$\bar{D}_1 = \{(\gamma, E) \mid 0 < \gamma \land \bar{E}_\gamma^* < E\}$. -/
def periodDomainBarD1 (p q : ℝ) : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ minEnergyPQ p q x.1 < x.2}

/-- Unfolding equation for `periodDomainBarD1`. -/
theorem periodDomainBarD1_def (p q : ℝ) :
    periodDomainBarD1 p q = {x | 0 < x.1 ∧ minEnergyPQ p q x.1 < x.2} := rfl

/-- Reparametrized period domain $D_2 = \{(\alpha, r) \mid 0 < \alpha < 1 < r\}$. -/
def periodDomainD2 : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ x.1 < 1 ∧ 1 < x.2}

/-- Unfolding equation for `periodDomainD2`. -/
theorem periodDomainD2_def : periodDomainD2 = {x | 0 < x.1 ∧ x.1 < 1 ∧ 1 < x.2} := rfl

/-- Unweighted period function $\Theta_p(\gamma, E)$ integrated between $u_-$ and $u_+$. -/
noncomputable def periodThetaP (p γ E : ℝ) : ℝ :=
  ∫ u in uMinusP p γ E..uPlusP p γ E,
    (Real.sqrt (E + 2 * γ / p * u ^ (2 * p) - u ^ 2 - u ^ (-2 : ℝ)))⁻¹

/-- Unfolding equation for `periodThetaP`. -/
theorem periodThetaP_def (p γ E : ℝ) : periodThetaP p γ E = ∫ u in uMinusP p γ E..uPlusP p γ E,
    (Real.sqrt (E + 2 * γ / p * u ^ (2 * p) - u ^ 2 - u ^ (-2 : ℝ)))⁻¹ := rfl

/-- Unweighted radicand $G_p(u, u_-, u_+)$ expressed directly in terms of the turning points. -/
noncomputable def radicandGP (p u uMinus uPlus : ℝ) : ℝ :=
  (uMinus ^ (2 * p) - u ^ (2 * p)) / (uMinus ^ (2 * p) - uPlus ^ (2 * p)) *
      (uPlus ^ 2 + uPlus ^ (-2 : ℝ)) +
    (u ^ (2 * p) - uPlus ^ (2 * p)) / (uMinus ^ (2 * p) - uPlus ^ (2 * p)) *
      (uMinus ^ 2 + uMinus ^ (-2 : ℝ)) - u ^ 2 - u ^ (-2 : ℝ)

/-- Unfolding equation for `radicandGP`. -/
theorem radicandGP_def (p u uMinus uPlus : ℝ) : radicandGP p u uMinus uPlus =
    (uMinus ^ (2 * p) - u ^ (2 * p)) / (uMinus ^ (2 * p) - uPlus ^ (2 * p)) *
        (uPlus ^ 2 + uPlus ^ (-2 : ℝ)) +
      (u ^ (2 * p) - uPlus ^ (2 * p)) / (uMinus ^ (2 * p) - uPlus ^ (2 * p)) *
        (uMinus ^ 2 + uMinus ^ (-2 : ℝ)) - u ^ 2 - u ^ (-2 : ℝ) := rfl

/-- Unweighted period function $\Theta_p[u_-, u_+]$ in turning-point coordinates. -/
noncomputable def periodThetaPBracket (p uMinus uPlus : ℝ) : ℝ :=
  ∫ u in uMinus..uPlus, (Real.sqrt (radicandGP p u uMinus uPlus))⁻¹

/-- Unfolding equation for `periodThetaPBracket`. -/
theorem periodThetaPBracket_def (p uMinus uPlus : ℝ) : periodThetaPBracket p uMinus uPlus =
    ∫ u in uMinus..uPlus, (Real.sqrt (radicandGP p u uMinus uPlus))⁻¹ := rfl

/-- Unweighted rescaled period radicand $F_p(s, \alpha, r)$ on $[1, r]$. -/
noncomputable def radicandFP (p s α r : ℝ) : ℝ :=
  (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ 2 + α ^ 2) +
    (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 + α ^ 2 * r ^ 2) -
    s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ)

/-- Unfolding equation for `radicandFP`. -/
theorem radicandFP_def (p s α r : ℝ) : radicandFP p s α r =
    (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ 2 + α ^ 2) +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 + α ^ 2 * r ^ 2) -
      s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ) := rfl

/-- Unweighted period function $\Theta_p\{\alpha, r\}$ in $(\alpha, r)$ coordinates. -/
noncomputable def periodThetaPBrace (p α r : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..r, (Real.sqrt (radicandFP p s α r))⁻¹

/-- Unfolding equation for `periodThetaPBrace`. -/
theorem periodThetaPBrace_def (p α r : ℝ) :
    periodThetaPBrace p α r = ∫ s in (1 : ℝ)..r, (Real.sqrt (radicandFP p s α r))⁻¹ := rfl

/-- Weighted period function $\Theta_{p, q}(\gamma, E)$ integrated between $u_-$ and $u_+$. -/
noncomputable def periodThetaPQ (p q γ E : ℝ) : ℝ :=
  ∫ u in uMinusPQ p q γ E..uPlusPQ p q γ E,
    (Real.sqrt ((q * E + 2 ^ q * q * γ / p * u ^ (2 * p)) ^ (1 / q) - u ^ 2 - u ^ (-2 : ℝ)))⁻¹

/-- Unfolding equation for `periodThetaPQ`. -/
theorem periodThetaPQ_def (p q γ E : ℝ) : periodThetaPQ p q γ E =
    ∫ u in uMinusPQ p q γ E..uPlusPQ p q γ E,
      (Real.sqrt ((q * E + 2 ^ q * q * γ / p * u ^ (2 * p)) ^ (1 / q) -
        u ^ 2 - u ^ (-2 : ℝ)))⁻¹ := rfl

/-- Weighted rescaled period radicand $F_{p, q}(s, \alpha, r)$ on $[1, r]$. -/
noncomputable def radicandFPQ (p q s α r : ℝ) : ℝ :=
  ((1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ 2 + α ^ 2) ^ q +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 + α ^ 2 * r ^ 2) ^ q) ^ (1 / q) -
    s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ)

/-- Unfolding equation for `radicandFPQ`. -/
theorem radicandFPQ_def (p q s α r : ℝ) : radicandFPQ p q s α r =
    ((1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ 2 + α ^ 2) ^ q +
        (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 + α ^ 2 * r ^ 2) ^ q) ^ (1 / q) -
      s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ) := rfl

/-- Weighted period function $\Theta_{p, q}\{\alpha, r\}$ in $(\alpha, r)$ coordinates. -/
noncomputable def periodThetaPQBrace (p q α r : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..r, (Real.sqrt (radicandFPQ p q s α r))⁻¹

/-- Unfolding equation for `periodThetaPQBrace`. -/
theorem periodThetaPQBrace_def (p q α r : ℝ) :
    periodThetaPQBrace p q α r = ∫ s in (1 : ℝ)..r, (Real.sqrt (radicandFPQ p q s α r))⁻¹ := rfl

private lemma one_sub_rpow_two_mul_ne_zero {p r : ℝ} (hp : p < 0) (hr : 1 < r) :
    1 - r ^ (2 * p) ≠ 0 :=
  sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith)).ne'

private lemma rpow_neg_two_eq_inv_sq {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

/-- Negated-ratio algebraic form of `radicandFP p s α r` with denominators $r^{2p} - 1$. -/
theorem radicandFP_eq_alt (p s α r : ℝ) : radicandFP p s α r =
    (s ^ (2 * p) - 1) / (r ^ (2 * p) - 1) * (r ^ 2 + α ^ 2) +
      (r ^ (2 * p) - s ^ (2 * p)) / (r ^ (2 * p) - 1) * (1 + α ^ 2 * r ^ 2) -
      s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ) := by
  have h1 : (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) = (s ^ (2 * p) - 1) / (r ^ (2 * p) - 1) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  have h2 : (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) =
      (r ^ (2 * p) - s ^ (2 * p)) / (r ^ (2 * p) - 1) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  rw [radicandFP_def, h1, h2]

/-- Split affine-in-$\alpha^2$ form of `radicandFP p s α r` when $r^{2p} \neq 1$. -/
theorem radicandFP_eq_split {p s α r : ℝ} (hp : p < 0) (hr : 1 < r) : radicandFP p s α r =
    (s ^ (2 * p) - 1) / (r ^ (2 * p) - 1) * (r ^ 2 - 1) - (s ^ 2 - 1) -
      α ^ 2 * ((s ^ (2 * p) - 1) / (r ^ (2 * p) - 1) * (r ^ 2 - 1) -
        r ^ 2 * (1 - s ^ (-2 : ℝ))) := by
  have h2 : r ^ (2 * p) - 1 ≠ 0 := fun h ↦ one_sub_rpow_two_mul_ne_zero hp hr (by linarith)
  rw [radicandFP_eq_alt]; field_simp [h2]; ring

/-- Split affine-in-$\alpha^2$ form of `radicandFP p s α r` with denominator $1 - r^{2p}$. -/
theorem radicandFP_eq_split_one_sub {p s α r : ℝ} (hp : p < 0) (hr : 1 < r) :
    radicandFP p s α r =
      (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ 2 - 1) - (s ^ 2 - 1) -
        α ^ 2 * ((1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ 2 - 1) -
          r ^ 2 * (1 - s ^ (-2 : ℝ))) := by
  rw [radicandFP_def]; field_simp [one_sub_rpow_two_mul_ne_zero hp hr]; ring

/-- At $q = 1$, `periodDomainBarD1 p 1` coincides with `periodDomainD1 p`. -/
@[simp, grind =] theorem periodDomainBarD1_one (p : ℝ) :
    periodDomainBarD1 p 1 = periodDomainD1 p := by
  ext ⟨γ, E⟩; simp [periodDomainBarD1, periodDomainD1]

/-- At $q = 1$, `radicandFPQ p 1 s α r` equals `radicandFP p s α r`. -/
theorem radicandFPQ_one_eq_radicandFP (p s α r : ℝ) :
    radicandFPQ p 1 s α r = radicandFP p s α r := by
  rw [radicandFPQ_def, radicandFP_def, div_one, Real.rpow_one, Real.rpow_one, Real.rpow_one]

/-- At $q = 1$, `periodThetaPQ p 1 γ E` equals `periodThetaP p γ E`. -/
theorem periodThetaPQ_one (p γ E : ℝ) : periodThetaPQ p 1 γ E = periodThetaP p γ E := by
  rw [periodThetaPQ_def, periodThetaP_def, uMinusPQ_one, uPlusPQ_one]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [div_one, Real.rpow_one, Real.rpow_one, one_mul, mul_one]

/-- At $q = 1$, `periodThetaPQBrace p 1 α r` equals `periodThetaPBrace p α r`. -/
theorem periodThetaPQBrace_one (p α r : ℝ) :
    periodThetaPQBrace p 1 α r = periodThetaPBrace p α r := by
  rw [periodThetaPQBrace_def, periodThetaPBrace_def]
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [radicandFPQ_one_eq_radicandFP]

/-! ### Part 2: Reparametrization Formulas, Homeomorphisms, and Change of Variables -/

/-- Unweighted parameter $\gamma(u_-, u_+)$ determined by $E_\gamma(u_-) = E_\gamma(u_+)$. -/
noncomputable def gammaOfTurningP (p uMinus uPlus : ℝ) : ℝ :=
  -p / 2 * ((uPlus ^ 2 - uMinus ^ 2) * (uPlus ^ (-2 : ℝ) * uMinus ^ (-2 : ℝ) - 1)) /
    (uPlus ^ (2 * p) - uMinus ^ (2 * p))

/-- Unfolding equation for `gammaOfTurningP`. -/
theorem gammaOfTurningP_def (p uMinus uPlus : ℝ) : gammaOfTurningP p uMinus uPlus =
    -p / 2 * ((uPlus ^ 2 - uMinus ^ 2) * (uPlus ^ (-2 : ℝ) * uMinus ^ (-2 : ℝ) - 1)) /
      (uPlus ^ (2 * p) - uMinus ^ (2 * p)) := rfl

/-- Unweighted energy $E(u_-, u_+)$ determined by $E_\gamma(u_-) = E_\gamma(u_+) = E$. -/
noncomputable def energyOfTurningP (p uMinus uPlus : ℝ) : ℝ :=
  (uPlus ^ (2 * p) * (uMinus ^ 2 + uMinus ^ (-2 : ℝ)) -
      uMinus ^ (2 * p) * (uPlus ^ 2 + uPlus ^ (-2 : ℝ))) / (uPlus ^ (2 * p) - uMinus ^ (2 * p))

/-- Unfolding equation for `energyOfTurningP`. -/
theorem energyOfTurningP_def (p uMinus uPlus : ℝ) : energyOfTurningP p uMinus uPlus =
    (uPlus ^ (2 * p) * (uMinus ^ 2 + uMinus ^ (-2 : ℝ)) -
        uMinus ^ (2 * p) * (uPlus ^ 2 + uPlus ^ (-2 : ℝ))) /
      (uPlus ^ (2 * p) - uMinus ^ (2 * p)) := rfl

/-- Parameter $\gamma(\alpha, r)$ determined by $\bar{E}_\gamma(u_-) = \bar{E}_\gamma(u_+)$. -/
noncomputable def gammaOfAlphaR (p q α r : ℝ) : ℝ :=
  -p / (2 ^ q * q) * ((r ^ 2 + α ^ 2) ^ q - (1 + α ^ 2 * r ^ 2) ^ q) /
    ((α * r) ^ (q - p) * (1 - r ^ (2 * p)))

/-- Unfolding equation for `gammaOfAlphaR`. -/
theorem gammaOfAlphaR_def (p q α r : ℝ) : gammaOfAlphaR p q α r =
    -p / (2 ^ q * q) * ((r ^ 2 + α ^ 2) ^ q - (1 + α ^ 2 * r ^ 2) ^ q) /
      ((α * r) ^ (q - p) * (1 - r ^ (2 * p))) := rfl

/-- Energy $E(\alpha, r)$ determined by $\bar{E}_\gamma(u_-) = \bar{E}_\gamma(u_+) = E$. -/
noncomputable def energyOfAlphaR (p q α r : ℝ) : ℝ :=
  1 / q * ((r ^ 2 + α ^ 2) ^ q - r ^ (2 * p) * (1 + α ^ 2 * r ^ 2) ^ q) /
    ((α * r) ^ q * (1 - r ^ (2 * p)))

/-- Unfolding equation for `energyOfAlphaR`. -/
theorem energyOfAlphaR_def (p q α r : ℝ) : energyOfAlphaR p q α r =
    1 / q * ((r ^ 2 + α ^ 2) ^ q - r ^ (2 * p) * (1 + α ^ 2 * r ^ 2) ^ q) /
      ((α * r) ^ q * (1 - r ^ (2 * p))) := rfl

/-- Linear recovery of $\gamma$ and $E$ from $\bar{E}_\gamma(u_-) = \bar{E}_\gamma(u_+) = E$. -/
theorem turningPQ_gamma_energy_eq {p q γ E uMinus uPlus : ℝ}
    (hp : p < 0) (hq : 0 < q) (hum : 0 < uMinus) (hrel : uMinus < uPlus)
    (hem : energyWellPQ p q γ uMinus = E) (hep : energyWellPQ p q γ uPlus = E) :
    -2 ^ q * q * γ / p =
        ((uPlus ^ 2 + uPlus ^ (-2 : ℝ)) ^ q - (uMinus ^ 2 + uMinus ^ (-2 : ℝ)) ^ q) /
          (uMinus ^ (2 * p) - uPlus ^ (2 * p)) ∧
      q * E =
        (uMinus ^ (2 * p) * (uPlus ^ 2 + uPlus ^ (-2 : ℝ)) ^ q -
            uPlus ^ (2 * p) * (uMinus ^ 2 + uMinus ^ (-2 : ℝ)) ^ q) /
          (uMinus ^ (2 * p) - uPlus ^ (2 * p)) := by
  have hden : uMinus ^ (2 * p) - uPlus ^ (2 * p) ≠ 0 :=
    sub_ne_zero.mpr (Real.rpow_lt_rpow_of_neg hum hrel (by linarith)).ne'
  rw [energyWellPQ_def] at hem hep
  set Wm := (uMinus ^ 2 + uMinus ^ (-2 : ℝ)) ^ q; set Wp := (uPlus ^ 2 + uPlus ^ (-2 : ℝ)) ^ q
  set am := uMinus ^ (2 * p); set ap := uPlus ^ (2 * p)
  have hqm : Wm - 2 ^ q * q * γ / p * am = q * E := by
    have := congrArg (q * ·) hem; field_simp [hq.ne', hp.ne] at this ⊢; linarith
  have hqp : Wp - 2 ^ q * q * γ / p * ap = q * E := by
    have := congrArg (q * ·) hep; field_simp [hq.ne', hp.ne] at this ⊢; linarith
  exact ⟨by rw [eq_div_iff hden]; linear_combination hqm - hqp,
    by rw [eq_div_iff hden]; linear_combination ap * hqm - am * hqp⟩

/-- Unweighted turning-point identities recovering `gammaOfTurningP` and `energyOfTurningP`. -/
theorem turningP_gamma_energy_eq {p γ E uMinus uPlus : ℝ}
    (hp : p < 0) (hum : 0 < uMinus) (hrel : uMinus < uPlus)
    (hem : energyWellP p γ uMinus = E) (hep : energyWellP p γ uPlus = E) :
    gammaOfTurningP p uMinus uPlus = γ ∧ energyOfTurningP p uMinus uPlus = E := by
  have hup : 0 < uPlus := hum.trans hrel
  have hpow_lt : uPlus ^ (2 * p) < uMinus ^ (2 * p) :=
    Real.rpow_lt_rpow_of_neg hum hrel (by linarith)
  have hden1 : uMinus ^ (2 * p) - uPlus ^ (2 * p) ≠ 0 := sub_ne_zero.mpr hpow_lt.ne'
  have hden2 : uPlus ^ (2 * p) - uMinus ^ (2 * p) ≠ 0 := sub_ne_zero.mpr hpow_lt.ne
  obtain ⟨hγ_eq, hE_eq⟩ := turningPQ_gamma_energy_eq (q := 1) hp one_pos hum hrel
    (by simpa using hem) (by simpa using hep)
  simp only [Real.rpow_one, mul_one, one_mul] at hγ_eq hE_eq
  have hfac : (uPlus ^ 2 + uPlus ^ (-2 : ℝ)) - (uMinus ^ 2 + uMinus ^ (-2 : ℝ)) =
      -(uPlus ^ 2 - uMinus ^ 2) * (uPlus ^ (-2 : ℝ) * uMinus ^ (-2 : ℝ) - 1) := by
    rw [rpow_neg_two_eq_inv_sq hum, rpow_neg_two_eq_inv_sq hup]
    field_simp [hum.ne', hup.ne']; ring
  rw [hfac] at hγ_eq
  refine ⟨?_, by rw [energyOfTurningP_def, hE_eq]; field_simp [hden1, hden2]; ring⟩
  rw [gammaOfTurningP_def]
  have hγ'' : -2 * γ / p = ((uPlus ^ 2 - uMinus ^ 2) *
      (uPlus ^ (-2 : ℝ) * uMinus ^ (-2 : ℝ) - 1)) / (uPlus ^ (2 * p) - uMinus ^ (2 * p)) := by
    rw [hγ_eq]; field_simp [hden1, hden2]; ring
  field_simp [hp.ne, hden2] at hγ'' ⊢; linarith

/-- Under $p < 0$ and $0 < u_- < u_+$, `gammaOfTurningP p u_- u_+ > 0` iff $1 < u_- u_+$. -/
theorem gammaOfTurningP_pos_iff {p uMinus uPlus : ℝ}
    (hp : p < 0) (hum : 0 < uMinus) (hrel : uMinus < uPlus) :
    0 < gammaOfTurningP p uMinus uPlus ↔ 1 < uMinus * uPlus := by
  have hup : 0 < uPlus := hum.trans hrel
  have hden_neg : uPlus ^ (2 * p) - uMinus ^ (2 * p) < 0 :=
    sub_neg.mpr (Real.rpow_lt_rpow_of_neg hum hrel (by linarith))
  have hsq_pos : 0 < uPlus ^ 2 - uMinus ^ 2 := by nlinarith
  have hp_pos : 0 < -p / 2 := by linarith
  have hprod_rpow : uPlus ^ (-2 : ℝ) * uMinus ^ (-2 : ℝ) = ((uMinus * uPlus) ^ 2)⁻¹ := by
    rw [rpow_neg_two_eq_inv_sq hum, rpow_neg_two_eq_inv_sq hup, mul_pow, mul_inv, mul_comm]
  rw [gammaOfTurningP_def, hprod_rpow, div_pos_iff]
  have hnot : ¬ (0 < -p / 2 * ((uPlus ^ 2 - uMinus ^ 2) * (((uMinus * uPlus) ^ 2)⁻¹ - 1)) ∧
      0 < uPlus ^ (2 * p) - uMinus ^ (2 * p)) := fun ⟨_, h⟩ ↦ lt_irrefl 0 (h.trans hden_neg)
  simp only [hnot, false_or, hden_neg, and_true]
  refine ⟨fun hneg ↦ ?_, fun hgt1 ↦ ?_⟩
  · have hinv_lt : ((uMinus * uPlus) ^ 2)⁻¹ - 1 < 0 := by
      by_contra! hge; linarith [mul_nonneg hp_pos.le (mul_nonneg hsq_pos.le hge)]
    have h1_lt := (inv_lt_one₀ (by positivity : 0 < (uMinus * uPlus) ^ 2)).mp (by linarith)
    nlinarith [mul_pos hum hup]
  · have hinv_lt : ((uMinus * uPlus) ^ 2)⁻¹ < 1 :=
      (inv_lt_one₀ (by positivity)).mpr (by nlinarith)
    exact mul_neg_of_pos_of_neg hp_pos (mul_neg_of_pos_of_neg hsq_pos (by linarith))

private lemma turning_rpow_identities {α r : ℝ} (p : ℝ) (hα : 0 < α) (hr : 0 < r) :
    let uMinus := α ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))
    let uPlus := α ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)
    0 < uMinus ∧ 0 < uPlus ∧ uMinus ^ 2 = (α * r)⁻¹ ∧ uMinus ^ (2 * p) = (α * r) ^ (-p) ∧
      uMinus * uPlus = α⁻¹ ∧ uPlus / uMinus = r ∧
      uMinus ^ 2 + uMinus ^ (-2 : ℝ) = (1 + α ^ 2 * r ^ 2) / (α * r) ∧
      uPlus ^ 2 + uPlus ^ (-2 : ℝ) = (r ^ 2 + α ^ 2) / (α * r) := by
  set uMinus := α ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))
  set uPlus := α ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)
  have hum_pos : 0 < uMinus := mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hr _)
  have hup_pos : 0 < uPlus := mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hr _)
  have hsq_half : ∀ {x : ℝ}, 0 < x → (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := fun hx ↦ by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hr_pos_sq : (r ^ (1 / 2 : ℝ)) ^ 2 = r := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hum_2p : uMinus ^ (2 * p) = (α * r) ^ (-p) := by
    dsimp [uMinus]; rw [← Real.mul_rpow hα.le hr.le, ← Real.rpow_mul (mul_pos hα hr).le,
      show -(1 / 2 : ℝ) * (2 * p) = -p by ring]
  have hprod : uMinus * uPlus = α⁻¹ := by
    have hrc : r ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    rw [show uMinus * uPlus = (α ^ (-(1 / 2 : ℝ))) ^ 2 * (r ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)) by
      dsimp [uMinus, uPlus]; ring, hsq_half hα, hrc, mul_one]
  have hquot : uPlus / uMinus = r := by
    dsimp [uMinus, uPlus]; rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos hα _).ne',
      ← Real.rpow_sub hr, show (1 / 2 : ℝ) - -(1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hum_sq : uMinus ^ 2 = (α * r)⁻¹ := by
    dsimp [uMinus]; rw [mul_pow, hsq_half hα, hsq_half hr, mul_inv]
  have hup_sq : uPlus ^ 2 = r / α := by
    dsimp [uPlus]; rw [mul_pow, hsq_half hα, hr_pos_sq, div_eq_inv_mul]
  refine ⟨hum_pos, hup_pos, hum_sq, hum_2p, hprod, hquot, ?_, ?_⟩
  · rw [rpow_neg_two_eq_inv_sq hum_pos, hum_sq, inv_inv]; field_simp [hα.ne', hr.ne']
  · rw [rpow_neg_two_eq_inv_sq hup_pos, hup_sq, inv_div]; field_simp [hα.ne', hr.ne']

private lemma alpha_r_inv_aux {p q γ E um up : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) (hum_pos : 0 < um) (hrel : um < up)
    (hem : energyWellPQ p q γ um = E) (hep : energyWellPQ p q γ up = E) :
    let α := (um * up)⁻¹; let r := up / um
    (α, r) ∈ periodDomainD2 ∧ gammaOfAlphaR p q α r = γ ∧ energyOfAlphaR p q α r = E := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq; have hup_pos : 0 < up := hum_pos.trans hrel
  set α := (um * up)⁻¹; set r := up / um
  have hα_pos : 0 < α := inv_pos.mpr (mul_pos hum_pos hup_pos)
  have hr_gt1 : 1 < r := (one_lt_div hum_pos).mpr hrel; have hr_pos := zero_lt_one.trans hr_gt1
  have hαr : α * r = um ^ (-2 : ℝ) := by
    dsimp [α, r]; rw [rpow_neg_two_eq_inv_sq hum_pos]; field_simp [hum_pos.ne', hup_pos.ne']
  have hum_pow : (α * r) ^ (-p) = um ^ (2 * p) := by
    rw [hαr, ← Real.rpow_mul hum_pos.le, show (-2 : ℝ) * (-p) = 2 * p by ring]
  have hup_pow : up ^ (2 * p) = r ^ (2 * p) * um ^ (2 * p) := by
    rw [show up = r * um by dsimp [r]; exact (div_mul_cancel₀ up hum_pos.ne').symm,
      Real.mul_rpow hr_pos.le hum_pos.le]
  have hWm : um ^ 2 + um ^ (-2 : ℝ) = (1 + α ^ 2 * r ^ 2) / (α * r) := by
    dsimp [α, r]; rw [rpow_neg_two_eq_inv_sq hum_pos]; field_simp [hum_pos.ne', hup_pos.ne']
  have hWp : up ^ 2 + up ^ (-2 : ℝ) = (r ^ 2 + α ^ 2) / (α * r) := by
    dsimp [α, r]; rw [rpow_neg_two_eq_inv_sq hup_pos]; field_simp [hum_pos.ne', hup_pos.ne']
  obtain ⟨hγ_sys, hE_sys⟩ := turningPQ_gamma_energy_eq hp hq_pos hum_pos hrel hem hep
  have hden_r : 0 < 1 - r ^ (2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr_gt1 (by linarith))
  have hαr_pos : 0 < α * r := mul_pos hα_pos hr_pos
  have h1 := (Real.rpow_pos_of_pos hαr_pos q).ne'
  have h2 := (Real.rpow_pos_of_pos hαr_pos (-p)).ne'
  have hαr_qp : (α * r) ^ (q - p) = (α * r) ^ q * (α * r) ^ (-p) := by
    rw [← Real.rpow_add hαr_pos, sub_eq_add_neg]
  have hγ_formula : -2 ^ q * q * γ / p = ((r ^ 2 + α ^ 2) ^ q - (1 + α ^ 2 * r ^ 2) ^ q) /
      ((α * r) ^ (q - p) * (1 - r ^ (2 * p))) := by
    rw [hγ_sys, hWm, hWp, Real.div_rpow (by positivity) hαr_pos.le,
      Real.div_rpow (by positivity) hαr_pos.le, hup_pow, ← hum_pow, hαr_qp,
      show (r ^ 2 + α ^ 2) ^ q / (α * r) ^ q - (1 + α ^ 2 * r ^ 2) ^ q / (α * r) ^ q =
        ((r ^ 2 + α ^ 2) ^ q - (1 + α ^ 2 * r ^ 2) ^ q) / (α * r) ^ q by ring,
      show (α * r) ^ (-p) - r ^ (2 * p) * (α * r) ^ (-p) =
        (α * r) ^ (-p) * (1 - r ^ (2 * p)) by ring, div_div]; ring_nf
  have hα_lt1 : α < 1 := by
    have hlhs_pos : 0 < -2 ^ q * q * γ / p := div_pos_of_neg_of_neg
      (by nlinarith [mul_pos (Real.rpow_pos_of_pos zero_lt_two q) (mul_pos hq_pos hγ)]) hp
    rw [hγ_formula] at hlhs_pos
    have hnum_pos : 0 < (r ^ 2 + α ^ 2) ^ q - (1 + α ^ 2 * r ^ 2) ^ q :=
      (div_pos_iff_of_pos_right (mul_pos (Real.rpow_pos_of_pos hαr_pos _) hden_r)).mp hlhs_pos
    have hbase_lt : 1 + α ^ 2 * r ^ 2 < r ^ 2 + α ^ 2 := by
      by_contra! hge; linarith [Real.rpow_le_rpow (by positivity) hge hq_pos.le]
    have h1_α2 : 0 < 1 - α ^ 2 :=
      pos_of_mul_pos_right (by linarith : 0 < (r ^ 2 - 1) * (1 - α ^ 2)) (by nlinarith)
    nlinarith
  have hE_formula : q * E = ((r ^ 2 + α ^ 2) ^ q - r ^ (2 * p) * (1 + α ^ 2 * r ^ 2) ^ q) /
      ((α * r) ^ q * (1 - r ^ (2 * p))) := by
    rw [hE_sys, hWm, hWp, Real.div_rpow (by positivity) hαr_pos.le,
      Real.div_rpow (by positivity) hαr_pos.le, hup_pow, ← hum_pow]
    field_simp [h1, h2, hden_r.ne']
  refine ⟨⟨hα_pos, hα_lt1, hr_gt1⟩, ?_, ?_⟩
  · have hmul : gammaOfAlphaR p q α r = (-p / (2 ^ q * q)) *
        (((r ^ 2 + α ^ 2) ^ q - (1 + α ^ 2 * r ^ 2) ^ q) /
          ((α * r) ^ (q - p) * (1 - r ^ (2 * p)))) := by rw [gammaOfAlphaR_def]; ring
    rw [hmul, ← hγ_formula]; have h2q : (2 : ℝ) ^ q * q ≠ 0 := by positivity
    field_simp [hp.ne, h2q]
  · have hmul : energyOfAlphaR p q α r = (1 / q) *
        (((r ^ 2 + α ^ 2) ^ q - r ^ (2 * p) * (1 + α ^ 2 * r ^ 2) ^ q) /
          ((α * r) ^ q * (1 - r ^ (2 * p)))) := by rw [energyOfAlphaR_def]; ring
    rw [hmul, ← hE_formula]; field_simp [hq_pos.ne']

/-- Forward map from $(\gamma, E) \in \bar{D}_1$ to $(\alpha, r) \in D_2$ and left-inverse
recovery via `gammaOfAlphaR` and `energyOfAlphaR`. -/
theorem alpha_r_mem_periodDomainD2_and_inv {p q γ E : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (h : (γ, E) ∈ periodDomainBarD1 p q) :
    let α := (uMinusPQ p q γ E * uPlusPQ p q γ E)⁻¹; let r := uPlusPQ p q γ E / uMinusPQ p q γ E
    (α, r) ∈ periodDomainD2 ∧ gammaOfAlphaR p q α r = γ ∧ energyOfAlphaR p q α r = E := by
  obtain ⟨⟨hum_pos, hum_lt⟩, hum_eq⟩ := uMinusPQ_spec hp hq h.1 h.2
  obtain ⟨hup_gt, hup_eq⟩ := uPlusPQ_spec hp hq h.1 h.2
  exact alpha_r_inv_aux hp hq h.1 hum_pos (hum_lt.trans hup_gt) hum_eq hup_eq

/-- Inverse map from $(\alpha, r) \in D_2$ to $(\gamma, E) \in \bar{D}_1$ and explicit recovery of
the turning points $u_\mp = \alpha^{-1/2} r^{\mp 1/2}$. -/
theorem gamma_energy_mem_periodDomainBarD1_and_turning {p q α r : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (h : (α, r) ∈ periodDomainD2) :
    let γ := gammaOfAlphaR p q α r; let E := energyOfAlphaR p q α r
    (γ, E) ∈ periodDomainBarD1 p q ∧
      uMinusPQ p q γ E = α ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) ∧
      uPlusPQ p q γ E = α ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hα_pos, hα_lt1, hr_gt1⟩ := h; dsimp only at hα_pos hα_lt1 hr_gt1
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hαr_pos : 0 < α * r := mul_pos hα_pos hr_pos
  have hden_r : 0 < 1 - r ^ (2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr_gt1 (by linarith))
  set γ := gammaOfAlphaR p q α r; set E := energyOfAlphaR p q α r
  have hγ_pos : 0 < γ := by
    have hbase : 1 + α ^ 2 * r ^ 2 < r ^ 2 + α ^ 2 := by
      have : 0 < (r ^ 2 - 1) * (1 - α ^ 2) := mul_pos (by nlinarith) (by nlinarith); linarith
    dsimp [γ]; rw [gammaOfAlphaR_def]
    exact div_pos (mul_pos (div_pos (by linarith) (by positivity))
        (sub_pos.mpr (Real.rpow_lt_rpow (by positivity) hbase hq_pos)))
      (mul_pos (Real.rpow_pos_of_pos hαr_pos _) hden_r)
  set um := α ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))
  set up := α ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)
  obtain ⟨hum_pos, hup_pos, _, hum_2p, _, hquot, hWm, hWp⟩ :=
    turning_rpow_identities p hα_pos hr_pos
  have hum_lt_up : um < up := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt hr_gt1 (by norm_num)) (Real.rpow_pos_of_pos hα_pos _)
  have hdiv : up / um = r := hquot
  have hup_2p : up ^ (2 * p) = r ^ (2 * p) * (α * r) ^ (-p) := by
    rw [show up = r * um by rw [← hdiv, div_mul_cancel₀ _ hum_pos.ne'],
      Real.mul_rpow hr_pos.le hum_pos.le, hum_2p]
  have hαr_qp : (α * r) ^ (q - p) = (α * r) ^ q * (α * r) ^ (-p) := by
    rw [← Real.rpow_add hαr_pos, sub_eq_add_neg]
  have h1 := (Real.rpow_pos_of_pos hαr_pos q).ne'
  have h2 := (Real.rpow_pos_of_pos hαr_pos (-p)).ne'
  have h3 := (Real.rpow_pos_of_pos zero_lt_two q).ne'
  have hden' : 1 - r ^ (p * 2) ≠ 0 := by rw [mul_comm]; exact hden_r.ne'
  have hem_eq : energyWellPQ p q γ um = E := by
    rw [energyWellPQ_def, hWm, hum_2p, Real.div_rpow (by positivity) hαr_pos.le]
    dsimp [γ, E]; rw [gammaOfAlphaR_def, energyOfAlphaR_def, hαr_qp]
    field_simp [hp.ne, hq_pos.ne', h1, h2, h3, hden_r.ne', hden']; ring
  have hep_eq : energyWellPQ p q γ up = E := by
    rw [energyWellPQ_def, hWp, hup_2p, Real.div_rpow (by positivity) hαr_pos.le]
    dsimp [γ, E]; rw [gammaOfAlphaR_def, energyOfAlphaR_def, hαr_qp]
    field_simp [hp.ne, hq_pos.ne', h1, h2, h3, hden_r.ne', hden']; ring
  have hE_gt : minEnergyPQ p q γ < E := by
    by_contra! hle
    have hmin_um := minEnergyPQ_le_energyWellPQ hp hq hγ_pos hum_pos
    have hmin_up := minEnergyPQ_le_energyWellPQ hp hq hγ_pos hup_pos
    set u₀ := uCritPQ p q γ
    have hu₀_pos : 0 < u₀ := zero_lt_one.trans (uCritPQ_spec hp hq hγ_pos).1
    have h_eq_u₀ : ∀ v : ℝ, 0 < v → energyWellPQ p q γ v = minEnergyPQ p q γ → v = u₀ := by
      intro v hv hv_min; rcases lt_trichotomy v u₀ with hlt | heq | hgt
      · linarith [strictAntiOn_energyWellPQ_Ioc hp hq hγ_pos ⟨hv, hlt.le⟩ ⟨hu₀_pos, le_rfl⟩ hlt,
          minEnergyPQ_def p q γ]
      · exact heq
      · linarith [strictMonoOn_energyWellPQ_Ici hp hq hγ_pos le_rfl hgt.le hgt,
          minEnergyPQ_def p q γ]
    linarith [h_eq_u₀ um hum_pos (by linarith), h_eq_u₀ up hup_pos (by linarith)]
  have hum_c := ((energyWellPQ_lt_and_eq_iff hp hq hγ_pos hE_gt hum_pos).2).mp hem_eq
  have hup_c := ((energyWellPQ_lt_and_eq_iff hp hq hγ_pos hE_gt hup_pos).2).mp hep_eq
  have hlt' := (uMinusPQ_spec hp hq hγ_pos hE_gt).1.2.trans (uPlusPQ_spec hp hq hγ_pos hE_gt).1
  rcases hum_c with hm | hp' <;> rcases hup_c with hm' | hp''
  · linarith
  · exact ⟨⟨hγ_pos, hE_gt⟩, hm.symm, hp''.symm⟩
  all_goals linarith

/-- Homeomorphism between $\bar{D}_1$ and $D_2$ for $p < 0$ and $1 \le q$. -/
noncomputable def periodDomainBarD1HomeomorphD2 (p q : ℝ) (hp : p < 0) (hq : 1 ≤ q) :
    ↥(periodDomainBarD1 p q) ≃ₜ ↥periodDomainD2 where
  toFun x := ⟨((uMinusPQ p q x.1.1 x.1.2 * uPlusPQ p q x.1.1 x.1.2)⁻¹,
      uPlusPQ p q x.1.1 x.1.2 / uMinusPQ p q x.1.1 x.1.2),
    (alpha_r_mem_periodDomainD2_and_inv hp hq x.2).1⟩
  invFun y := ⟨(gammaOfAlphaR p q y.1.1 y.1.2, energyOfAlphaR p q y.1.1 y.1.2),
    (gamma_energy_mem_periodDomainBarD1_and_turning hp hq y.2).1⟩
  left_inv x := by
    obtain ⟨_, hγ, hE⟩ := alpha_r_mem_periodDomainD2_and_inv hp hq x.2
    ext <;> [exact hγ; exact hE]
  right_inv y := by
    obtain ⟨_, hum, hup⟩ := gamma_energy_mem_periodDomainBarD1_and_turning hp hq y.2
    obtain ⟨_, _, _, _, hprod, hquot, _, _⟩ :=
      turning_rpow_identities p y.2.1 (zero_lt_one.trans y.2.2.2)
    ext <;> [dsimp only; dsimp only] <;> simp only [hum, hup, hprod, hquot, inv_inv]
  continuous_toFun := by
    have hm := continuousOn_iff_continuous_domRestrict.mp (continuousOn_uMinusPQ hp hq)
    have hp' := continuousOn_iff_continuous_domRestrict.mp (continuousOn_uPlusPQ hp hq)
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine (hm.mul hp').inv₀ fun x ↦ ?_
      obtain ⟨⟨hum_pos, hum_lt⟩, _⟩ := uMinusPQ_spec hp hq x.2.1 x.2.2
      exact (mul_pos hum_pos (hum_pos.trans
        (hum_lt.trans (uPlusPQ_spec hp hq x.2.1 x.2.2).1))).ne'
    · exact hp'.div hm fun x ↦ (uMinusPQ_spec hp hq x.2.1 x.2.2).1.1.ne'
  continuous_invFun := by
    have hα : Continuous (fun y : ↥periodDomainD2 ↦ y.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hr : Continuous (fun y : ↥periodDomainD2 ↦ y.1.2) :=
      continuous_snd.comp continuous_subtype_val
    have hαr_ne : ∀ y : ↥periodDomainD2, y.1.1 * y.1.2 ≠ 0 :=
      fun y ↦ (mul_pos y.2.1 (zero_lt_one.trans y.2.2.2)).ne'
    have hden_ne : ∀ p' : ℝ, ∀ y : ↥periodDomainD2,
        (y.1.1 * y.1.2) ^ p' * (1 - y.1.2 ^ (2 * p)) ≠ 0 := fun p' y ↦
      mul_ne_zero (Real.rpow_pos_of_pos (mul_pos y.2.1 (zero_lt_one.trans y.2.2.2)) _).ne'
        (one_sub_rpow_two_mul_ne_zero hp y.2.2.2)
    have hc1 := ((hr.pow 2).add (hα.pow 2)).rpow_const (p := q) fun y ↦ Or.inl
      (add_pos (sq_pos_of_pos (zero_lt_one.trans y.2.2.2)) (sq_pos_of_pos y.2.1)).ne'
    have hc2 := (continuous_const.add ((hα.pow 2).mul (hr.pow 2))).rpow_const (p := q) fun y ↦
      Or.inl (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
    have hcr2p := hr.rpow_const (p := 2 * p) fun y ↦ Or.inl (zero_lt_one.trans y.2.2.2).ne'
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuous_const.mul (hc1.sub hc2)).div
        (((hα.mul hr).rpow_const (p := q - p) fun y ↦ Or.inl (hαr_ne y)).mul
          (continuous_const.sub hcr2p)) (hden_ne (q - p))
    · exact (continuous_const.mul (hc1.sub (hcr2p.mul hc2))).div
        (((hα.mul hr).rpow_const (p := q) fun y ↦ Or.inl (hαr_ne y)).mul
          (continuous_const.sub hcr2p)) (hden_ne q)

/-- Homeomorphism between the unweighted period domain $D_1$ and $D_2$ for $p < 0$. -/
noncomputable def periodDomainD1HomeomorphD2 (p : ℝ) (hp : p < 0) :
    ↥(periodDomainD1 p) ≃ₜ ↥periodDomainD2 :=
  (Homeomorph.setCongr (periodDomainBarD1_one p).symm).trans
    (periodDomainBarD1HomeomorphD2 p 1 hp le_rfl)

/-- Pointwise radicand identity matching the unweighted $(\gamma, E)$ integrand with
`radicandGP`. -/
theorem unweighted_radicand_eq_radicandGP {p γ E u : ℝ}
    (hp : p < 0) (h : (γ, E) ∈ periodDomainD1 p) :
    E + 2 * γ / p * u ^ (2 * p) - u ^ 2 - u ^ (-2 : ℝ) =
      radicandGP p u (uMinusP p γ E) (uPlusP p γ E) := by
  obtain ⟨hγ, hE⟩ := h; rw [minEnergyP_def] at hE
  obtain ⟨⟨hum_pos, hum_lt⟩, hum_eq⟩ := uMinusPQ_spec hp le_rfl hγ hE
  obtain ⟨hup_gt, hup_eq⟩ := uPlusPQ_spec hp le_rfl hγ hE
  rw [uMinusPQ_one, energyWellPQ_one] at hum_eq; rw [uPlusPQ_one, energyWellPQ_one] at hup_eq
  rw [uMinusPQ_one] at hum_pos hum_lt; rw [uPlusPQ_one] at hup_gt
  set um := uMinusP p γ E; set up := uPlusP p γ E; have hrel : um < up := hum_lt.trans hup_gt
  have hden : um ^ (2 * p) - up ^ (2 * p) ≠ 0 :=
    sub_ne_zero.mpr (Real.rpow_lt_rpow_of_neg hum_pos hrel (by linarith)).ne'
  obtain ⟨hγ_sys, hE_sys⟩ := turningPQ_gamma_energy_eq (q := 1) hp one_pos hum_pos hrel
    (by simpa using hum_eq) (by simpa using hup_eq)
  simp only [Real.rpow_one, mul_one, one_mul] at hγ_sys hE_sys
  rw [show 2 * γ / p = -(-2 * γ / p) by ring, hγ_sys, hE_sys, radicandGP_def]
  field_simp [hden]; ring

/-- Representation of `periodThetaP p γ E` in turning-point coordinates `periodThetaPBracket`. -/
theorem periodThetaP_eq_periodThetaPBracket {p γ E : ℝ}
    (hp : p < 0) (h : (γ, E) ∈ periodDomainD1 p) :
    periodThetaP p γ E = periodThetaPBracket p (uMinusP p γ E) (uPlusP p γ E) := by
  rw [periodThetaP_def, periodThetaPBracket_def]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [unweighted_radicand_eq_radicandGP hp h]

/-- Scaling identity relating `radicandGP` at $u = u_- s$ to $u_-^2 F_p(s, \alpha, r)$. -/
theorem radicandGP_mul_eq_sq_mul_radicandFP {p α r s : ℝ}
    (hp : p < 0) (hα : 0 < α) (hr : 1 < r) (hs : 0 < s) :
    let uMinus := α ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))
    let uPlus := α ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)
    radicandGP p (uMinus * s) uMinus uPlus = uMinus ^ 2 * radicandFP p s α r := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  obtain ⟨hum_pos, _, hum_sq, _, _, hquot, hWm, hWp⟩ := turning_rpow_identities p hα hr_pos
  set um := α ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))
  set up := α ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)
  have hdiv : up / um = r := hquot
  have hup_eq : up = um * r := by rw [← hdiv, mul_comm, div_mul_cancel₀ _ hum_pos.ne']
  have hden_r : 1 - r ^ (2 * p) ≠ 0 := one_sub_rpow_two_mul_ne_zero hp hr
  have hum_2p_ne : um ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hum_pos _).ne'
  have hratio1 : (um ^ (2 * p) - (um * s) ^ (2 * p)) / (um ^ (2 * p) - up ^ (2 * p)) =
      (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) := by
    rw [hup_eq, Real.mul_rpow hum_pos.le hs.le, Real.mul_rpow hum_pos.le hr_pos.le]
    field_simp [hum_2p_ne, hden_r]
  have hratio2 : ((um * s) ^ (2 * p) - up ^ (2 * p)) / (um ^ (2 * p) - up ^ (2 * p)) =
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) := by
    rw [hup_eq, Real.mul_rpow hum_pos.le hs.le, Real.mul_rpow hum_pos.le hr_pos.le]
    field_simp [hum_2p_ne, hden_r]
  have hinv_us : (um * s) ^ (-2 : ℝ) = um ^ 2 * (α ^ 2 * r ^ 2 * s ^ (-2 : ℝ)) := by
    rw [Real.mul_rpow hum_pos.le hs.le, rpow_neg_two_eq_inv_sq hum_pos, hum_sq]
    field_simp [hα.ne', hr_pos.ne']
  dsimp only; rw [radicandGP_def, radicandFP_def, hratio1, hratio2, hWm, hWp, hinv_us]
  have hαr_ne : α * r ≠ 0 := (mul_pos hα hr_pos).ne'
  have h_um_αr : um ^ 2 * (α * r) = 1 := by rw [hum_sq, inv_mul_cancel₀ hαr_ne]
  field_simp [hαr_ne]; linear_combination ((1 - s ^ (2 * p)) * (r ^ 2 + α ^ 2) +
    (s ^ (2 * p) - r ^ (2 * p)) * (1 + α ^ 2 * r ^ 2)) * h_um_αr.symm

/-- Change-of-variables identity $\Theta_p[\alpha^{-1/2} r^{-1/2}, \alpha^{-1/2} r^{1/2}] =
\Theta_p\{\alpha, r\}$ for $p < 0$, $0 < \alpha$, and $1 < r$. -/
theorem periodThetaPBracket_eq_periodThetaPBrace {p α r : ℝ}
    (hp : p < 0) (hα : 0 < α) (hr : 1 < r) :
    periodThetaPBracket p (α ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)))
        (α ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)) = periodThetaPBrace p α r := by
  set um := α ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))
  set up := α ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)
  obtain ⟨hum_pos, _, _, _, _, hquot, _, _⟩ :=
    turning_rpow_identities p hα (zero_lt_one.trans hr)
  have hdiv : up / um = r := hquot
  have hup_eq : um * r = up := by rw [← hdiv, mul_comm, div_mul_cancel₀ _ hum_pos.ne']
  rw [periodThetaPBracket_def, periodThetaPBrace_def]
  have hchg := intervalIntegral.mul_integral_comp_mul_left (a := (1 : ℝ)) (b := r) (c := um)
    (f := fun u ↦ (Real.sqrt (radicandGP p u um up))⁻¹)
  rw [mul_one, hup_eq] at hchg; rw [← hchg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr.le] at hs
  rw [radicandGP_mul_eq_sq_mul_radicandFP hp hα hr (zero_lt_one.trans_le hs.1),
    Real.sqrt_mul (sq_nonneg um), Real.sqrt_sq hum_pos.le, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ hum_pos.ne', one_mul]

private lemma periodThetaPQ_integrand_comp_eq {p q α r s : ℝ}
    (hp : p < 0) (hq : 0 < q) (hα : 0 < α) (hr : 1 < r) (hs : s ∈ Icc 1 r) :
    let γ := gammaOfAlphaR p q α r; let E := energyOfAlphaR p q α r
    let um := α ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))
    (Real.sqrt ((q * E + 2 ^ q * q * γ / p * (um * s) ^ (2 * p)) ^ (1 / q) -
      (um * s) ^ 2 - (um * s) ^ (-2 : ℝ)))⁻¹ * um = (Real.sqrt (radicandFPQ p q s α r))⁻¹ := by
  have hr_pos : 0 < r := zero_lt_one.trans hr; have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
  have hαr_pos : 0 < α * r := mul_pos hα hr_pos
  have hden_pos : 0 < 1 - r ^ (2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))
  obtain ⟨hum_pos, _, hum_sq, hum_2p, _, _, _, _⟩ := turning_rpow_identities p hα hr_pos
  set um := α ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))
  have hinner : q * energyOfAlphaR p q α r +
        2 ^ q * q * gammaOfAlphaR p q α r / p * (um * s) ^ (2 * p) =
      (um ^ 2) ^ q * ((1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ 2 + α ^ 2) ^ q +
        (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 + α ^ 2 * r ^ 2) ^ q) := by
    have hαr_qp : (α * r) ^ (q - p) = (α * r) ^ q * (α * r) ^ (-p) := by
      rw [← Real.rpow_add hαr_pos, sub_eq_add_neg]
    rw [Real.mul_rpow hum_pos.le hs_pos.le, hum_2p,
      show (um ^ 2) ^ q = ((α * r) ^ q)⁻¹ by rw [hum_sq, Real.inv_rpow hαr_pos.le],
      gammaOfAlphaR_def, energyOfAlphaR_def, hαr_qp]
    have h1 : (α * r) ^ q ≠ 0 := (Real.rpow_pos_of_pos hαr_pos _).ne'
    have h2 : (α * r) ^ (-p) ≠ 0 := (Real.rpow_pos_of_pos hαr_pos _).ne'
    have h3 : (2 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    field_simp [hp.ne, hq.ne', h1, h2, h3, hden_pos.ne']; ring
  have hU_nn : 0 ≤ (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) * (r ^ 2 + α ^ 2) ^ q +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) * (1 + α ^ 2 * r ^ 2) ^ q :=
    add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr
        (Real.rpow_le_one_of_one_le_of_nonpos hs.1 (by linarith))) hden_pos.le) (by positivity))
      (mul_nonneg (div_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow_of_nonpos hs_pos hs.2 (by linarith))) hden_pos.le) (by positivity))
  have hum2q_inv : ((um ^ 2) ^ q) ^ (1 / q) = um ^ 2 := by
    rw [← Real.rpow_mul (sq_nonneg um), mul_one_div_cancel hq.ne', Real.rpow_one]
  have hinv_us : (um * s) ^ (-2 : ℝ) = um ^ 2 * (α ^ 2 * r ^ 2 * s ^ (-2 : ℝ)) := by
    rw [Real.mul_rpow hum_pos.le hs_pos.le, rpow_neg_two_eq_inv_sq hum_pos, hum_sq]
    field_simp [hα.ne', hr_pos.ne']
  have hrad : (q * energyOfAlphaR p q α r +
        2 ^ q * q * gammaOfAlphaR p q α r / p * (um * s) ^ (2 * p)) ^ (1 / q) -
      (um * s) ^ 2 - (um * s) ^ (-2 : ℝ) = um ^ 2 * radicandFPQ p q s α r := by
    rw [hinner, Real.mul_rpow (by positivity) hU_nn, hum2q_inv, hinv_us, radicandFPQ_def]; ring
  dsimp only; rw [hrad, Real.sqrt_mul (sq_nonneg um), Real.sqrt_sq hum_pos.le, mul_inv,
    mul_comm (um⁻¹), mul_assoc, inv_mul_cancel₀ hum_pos.ne', mul_one]

/-- Change-of-variables identity $\Theta_{p, q}(\gamma(\alpha, r), E(\alpha, r)) =
\Theta_{p, q}\{\alpha, r\}$ for $p < 0$, $1 \le q$, and $(\alpha, r) \in D_2$. -/
theorem periodThetaPQ_eq_periodThetaPQBrace_of_mem_D2 {p q α r : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (h : (α, r) ∈ periodDomainD2) :
    periodThetaPQ p q (gammaOfAlphaR p q α r) (energyOfAlphaR p q α r) =
      periodThetaPQBrace p q α r := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨_, hum_eq, hup_eq⟩ := gamma_energy_mem_periodDomainBarD1_and_turning hp hq h
  obtain ⟨hα_pos, _, hr_gt1⟩ := h; dsimp only at hα_pos hr_gt1
  set γ := gammaOfAlphaR p q α r; set E := energyOfAlphaR p q α r
  set um := α ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))
  set up := α ^ (-(1 / 2 : ℝ)) * r ^ (1 / 2 : ℝ)
  obtain ⟨hum_pos, _, _, _, _, hquot, _, _⟩ :=
    turning_rpow_identities p hα_pos (zero_lt_one.trans hr_gt1)
  have hum_r : um * r = up := by
    have hdiv : up / um = r := hquot
    rw [← hdiv, mul_comm, div_mul_cancel₀ _ hum_pos.ne']
  rw [periodThetaPQ_def, hum_eq, hup_eq, periodThetaPQBrace_def]
  have hchg := intervalIntegral.mul_integral_comp_mul_left (a := (1 : ℝ)) (b := r) (c := um)
    (f := fun u ↦ (Real.sqrt ((q * E + 2 ^ q * q * γ / p * u ^ (2 * p)) ^ (1 / q) -
      u ^ 2 - u ^ (-2 : ℝ)))⁻¹)
  rw [mul_one, hum_r] at hchg; rw [← hchg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr_gt1.le] at hs
  have h_eq := periodThetaPQ_integrand_comp_eq hp hq_pos hα_pos hr_gt1 hs
  dsimp only at h_eq ⊢; rw [mul_comm um, ← h_eq]

/-- Expressing `periodThetaPQ p q γ E` as `periodThetaPQBrace` on $(\gamma, E) \in \bar{D}_1$. -/
theorem periodThetaPQ_eq_periodThetaPQBrace {p q γ E : ℝ}
    (hp : p < 0) (hq : 1 ≤ q) (h : (γ, E) ∈ periodDomainBarD1 p q) :
    periodThetaPQ p q γ E =
      periodThetaPQBrace p q (uMinusPQ p q γ E * uPlusPQ p q γ E)⁻¹
        (uPlusPQ p q γ E / uMinusPQ p q γ E) := by
  obtain ⟨hD2, hγ_eq, hE_eq⟩ := alpha_r_mem_periodDomainD2_and_inv hp hq h
  rw [← periodThetaPQ_eq_periodThetaPQBrace_of_mem_D2 hp hq hD2, hγ_eq, hE_eq]

/-- Expressing `periodThetaP p γ E` as `periodThetaPBrace` on $(\gamma, E) \in D_1$. -/
theorem periodThetaP_eq_periodThetaPBrace {p γ E : ℝ}
    (hp : p < 0) (h : (γ, E) ∈ periodDomainD1 p) :
    periodThetaP p γ E =
      periodThetaPBrace p (uMinusP p γ E * uPlusP p γ E)⁻¹ (uPlusP p γ E / uMinusP p γ E) := by
  have hbar : (γ, E) ∈ periodDomainBarD1 p 1 := by rwa [periodDomainBarD1_one]
  rw [← periodThetaPQ_one, periodThetaPQ_eq_periodThetaPQBrace hp le_rfl hbar,
    periodThetaPQBrace_one, uMinusPQ_one, uPlusPQ_one]

/-! ### Part 3: Uniform Lower Bounds, Positivity, Integrability, and Exact Special Values -/

/-- Exact rational factorization of `radicandFP (-1) s α r` for $1 < r$ and $0 < s$. -/
theorem radicandFP_neg_one_eq {s α r : ℝ} (hr : 1 < r) (hs : 0 < s) :
    radicandFP (-1) s α r = (r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2 := by
  have hr_pos : 0 < r := zero_lt_one.trans hr; have hr2_ne : r ^ 2 - 1 ≠ 0 := by nlinarith
  rw [radicandFP_def, show (2 : ℝ) * (-1 : ℝ) = -2 by norm_num,
    rpow_neg_two_eq_inv_sq hr_pos, rpow_neg_two_eq_inv_sq hs]
  field_simp [hr_pos.ne', hs.ne', hr2_ne]; ring

private lemma ratio_rpow_ge_neg_two {p r s : ℝ} (hp : p ≤ -1) (hr : 1 < r) (hs : s ∈ Icc 1 r) :
    (1 - s ^ (-2 : ℝ)) / (1 - r ^ (-2 : ℝ)) ≤ (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_gt1; · simp
  rcases eq_or_lt_of_le hs.2 with rfl | hs_ltr
  · rw [div_self (by rw [show (-2 : ℝ) = 2 * (-1) by norm_num]; exact
        one_sub_rpow_two_mul_ne_zero (by norm_num) hs_gt1),
      div_self (one_sub_rpow_two_mul_ne_zero (by linarith) hs_gt1)]
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1; have hr_pos : 0 < r := hs_pos.trans hs_ltr
  set β : ℝ := -p; set a : ℝ := r ^ (-2 : ℝ); set b : ℝ := s ^ (-2 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hr_pos _
  have ha_lt_b : a < b := Real.rpow_lt_rpow_of_neg hs_pos hs_ltr (by norm_num)
  have hb_lt1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg hs_gt1 (by norm_num)
  rw [show r ^ (2 * p) = a ^ β by dsimp [a, β]; rw [← Real.rpow_mul hr_pos.le]; congr 1; ring,
    show s ^ (2 * p) = b ^ β by dsimp [b, β]; rw [← Real.rpow_mul hs_pos.le]; congr 1; ring]
  set t : ℝ := (1 - b) / (1 - a); have h1a : 1 - a ≠ 0 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : 0 ≤ 1 - t := by
    rw [show 1 - t = (b - a) / (1 - a) by dsimp [t]; field_simp [h1a]; ring]
    exact div_nonneg (by linarith) (by linarith)
  have hcomb : t * a + (1 - t) = b := by dsimp [t]; field_simp [h1a]; ring
  have hineq := (convexOn_rpow (by dsimp [β]; linarith : 1 ≤ β)).2 ha_pos.le zero_le_one
    ht0 ht1 (by linarith)
  simp only [smul_eq_mul, Real.one_rpow, mul_one, hcomb] at hineq
  have h1aβ : 0 < 1 - a ^ β :=
    sub_pos.mpr (Real.rpow_lt_one ha_pos.le (ha_lt_b.trans hb_lt1) (by dsimp [β]; linarith))
  rw [le_div_iff₀ h1aβ]; change t * (1 - a ^ β) ≤ 1 - b ^ β; linarith

/-- Monotone lower bound comparing `radicandFP (-1)` with `radicandFPQ p q` on $[1, r]$. -/
theorem radicandFP_neg_one_le_radicandFPQ {p q s α r : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : 1 < r) (hs : s ∈ Icc 1 r) :
    radicandFP (-1) s α r ≤ radicandFPQ p q s α r := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq; have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
  have hden_p : 0 < 1 - r ^ (2 * p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith))
  set w : ℝ := (1 - s ^ (2 * p)) / (1 - r ^ (2 * p))
  have hw0 : 0 ≤ w := div_nonneg
    (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hs.1 (by linarith))) hden_p.le
  have h1w_eq : (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) = 1 - w := by
    dsimp [w]; field_simp [hden_p.ne']; ring
  have hw1 : 0 ≤ 1 - w := by
    rw [← h1w_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hs_pos hs.2 (by linarith)))
      hden_p.le
  set A : ℝ := r ^ 2 + α ^ 2; set B : ℝ := 1 + α ^ 2 * r ^ 2
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hpmean : w * A + (1 - w) * B ≤ (w * A ^ q + (1 - w) * B ^ q) ^ (1 / q) := by
    have hconv := (convexOn_rpow hq).2 hA_nn hB_nn hw0 hw1 (by ring)
    simp only [smul_eq_mul] at hconv
    calc w * A + (1 - w) * B = ((w * A + (1 - w) * B) ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ ≤ (w * A ^ q + (1 - w) * B ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (by positivity) hconv (one_div_pos.mpr hq_pos).le
  have hFP_le_FPQ : radicandFP p s α r ≤ radicandFPQ p q s α r := by
    rw [radicandFP_def, radicandFPQ_def, h1w_eq]
    change w * A + (1 - w) * B - s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ) ≤
      (w * A ^ q + (1 - w) * B ^ q) ^ (1 / q) - s ^ 2 - α ^ 2 * r ^ 2 * s ^ (-2 : ℝ)
    linarith
  have hFP_m1_le_p : radicandFP (-1) s α r ≤ radicandFP p s α r := by
    rw [radicandFP_eq_split_one_sub (by norm_num) hr,
      radicandFP_eq_split_one_sub (by linarith) hr]
    linarith [mul_le_mul_of_nonneg_right (ratio_rpow_ge_neg_two hp hr hs)
      (mul_nonneg (by nlinarith : 0 ≤ r ^ 2 - 1) (by nlinarith [hα0, hα1] : 0 ≤ 1 - α ^ 2))]
  exact hFP_m1_le_p.trans hFP_le_FPQ

/-- Uniform quadratic-rational lower bound on `radicandFPQ p q s α r` on $[1, r]$. -/
theorem s_inv_sq_mul_le_radicandFPQ {p q s α r : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : 1 < r) (hs : s ∈ Icc 1 r) :
    (r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2 ≤ radicandFPQ p q s α r := by
  rw [← radicandFP_neg_one_eq (α := α) hr (zero_lt_one.trans_le hs.1)]
  exact radicandFP_neg_one_le_radicandFPQ hp hq hα0 hα1 hr hs

/-- Strict positivity of `radicandFPQ p q s α r` on $(1, r)$. -/
theorem radicandFPQ_pos {p q s α r : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : 1 < r) (hs : s ∈ Ioo 1 r) :
    0 < radicandFPQ p q s α r := by
  have hs_pos : 0 < s := zero_lt_one.trans hs.1
  have h1 : 0 < r ^ 2 - s ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hs.2 hs_pos.le two_ne_zero)
  exact (div_pos (mul_pos h1 (by nlinarith [hs.1])) (sq_pos_of_pos hs_pos)).trans_le
    (s_inv_sq_mul_le_radicandFPQ hp hq hα0 hα1 hr (Ioo_subset_Icc_self hs))

/-- Strict positivity of `radicandFP p s α r` on $(1, r)$. -/
theorem radicandFP_pos {p s α r : ℝ}
    (hp : p ≤ -1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : 1 < r) (hs : s ∈ Ioo 1 r) :
    0 < radicandFP p s α r := by
  rw [← radicandFPQ_one_eq_radicandFP]; exact radicandFPQ_pos hp le_rfl hα0 hα1 hr hs

private lemma intervalIntegrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun z : ℝ ↦ (Real.sqrt (1 - z ^ 2))⁻¹) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact intervalIntegral.integrableOn_deriv_of_nonneg Real.continuous_arcsin.continuousOn
    (fun _ hx ↦ by simpa [one_div] using Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne)
    (fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma integral_inv_sqrt_one_sub_sq :
    ∫ z in (-1 : ℝ)..1, (Real.sqrt (1 - z ^ 2))⁻¹ = Real.pi := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    Real.continuous_arcsin.continuousOn
    (fun _ hz ↦ by simpa [one_div] using Real.hasDerivAt_arcsin hz.1.ne' hz.2.ne)
    intervalIntegrable_inv_sqrt_one_sub_sq, Real.arcsin_one, Real.arcsin_neg, Real.arcsin_one]
  ring

private lemma intervalIntegrable_and_integral_inv_sqrt_sub_mul_sub {a b : ℝ} (hab : a < b) :
    IntervalIntegrable (fun u : ℝ ↦ (Real.sqrt ((b - u) * (u - a)))⁻¹) volume a b ∧
      ∫ u in a..b, (Real.sqrt ((b - u) * (u - a)))⁻¹ = Real.pi := by
  have h2 : 0 < (b - a) / 2 := by linarith
  have hcont : ContinuousOn (fun z : ℝ ↦ (b - a) / 2 * z + (b + a) / 2) (uIcc (-1) 1) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hderiv : ∀ z ∈ Ioo (min (-1 : ℝ) 1) (max (-1 : ℝ) 1),
      HasDerivAt (fun z ↦ (b - a) / 2 * z + (b + a) / 2) ((b - a) / 2) z := fun z _ ↦ by
    simpa using (((hasDerivAt_id' z).const_mul ((b - a) / 2)).add_const ((b + a) / 2))
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := fun u : ℝ ↦ (Real.sqrt ((b - u) * (u - a)))⁻¹) hcont hderiv (fun _ _ ↦ h2.le)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun u : ℝ ↦ (Real.sqrt ((b - u) * (u - a)))⁻¹) hcont hderiv (fun _ _ ↦ h2.le)
  rw [show (b - a) / 2 * (-1) + (b + a) / 2 = a by ring,
    show (b - a) / 2 * 1 + (b + a) / 2 = b by ring] at hiff hsub
  have hmatch : ∀ z ∈ Ioc (-1 : ℝ) 1,
      (Real.sqrt ((b - ((b - a) / 2 * z + (b + a) / 2)) *
        (((b - a) / 2 * z + (b + a) / 2) - a)))⁻¹ * ((b - a) / 2) =
      (Real.sqrt (1 - z ^ 2))⁻¹ := fun z hz ↦ by
    rcases eq_or_lt_of_le hz.2 with rfl | hz_lt
    · rw [show (b - a) / 2 * 1 + (b + a) / 2 = b by ring]; simp
    · have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz_lt]
      rw [show (b - ((b - a) / 2 * z + (b + a) / 2)) *
          (((b - a) / 2 * z + (b + a) / 2) - a) = ((b - a) / 2) ^ 2 * (1 - z ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2.le]
      field_simp [h2.ne', (Real.sqrt_pos.mpr h1z).ne']
  refine ⟨hiff.mp (intervalIntegrable_inv_sqrt_one_sub_sq.congr fun z hz ↦ ?_), ?_⟩
  · rw [uIoc_of_le (by norm_num)] at hz; exact (hmatch z hz).symm
  · rw [← integral_inv_sqrt_one_sub_sq, ← hsub,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ hmatch z hz

/-- Interval integrability of `(Real.sqrt (radicandFPQ p q s α r))⁻¹` on $[1, r]$. -/
theorem intervalIntegrable_inv_sqrt_radicandFPQ {p q α r : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : 1 < r) :
    IntervalIntegrable (fun s ↦ (Real.sqrt (radicandFPQ p q s α r))⁻¹) volume 1 r := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  set c : ℝ := 2 * (r + 1) / r ^ 2; have hc_pos : 0 < c := by positivity
  have hdom :=
    (intervalIntegrable_and_integral_inv_sqrt_sub_mul_sub hr).1.const_mul (Real.sqrt c)⁻¹
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hdom ⊢
  refine hdom.mono' (by unfold radicandFPQ; measurability :
      Measurable (fun s ↦ (Real.sqrt (radicandFPQ p q s α r))⁻¹)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · have hden := one_sub_rpow_two_mul_ne_zero (by linarith : p < 0) hr
    have hzero : radicandFPQ p q s α s = 0 := by
      rw [radicandFPQ_def, sub_self, zero_div, zero_mul, add_zero, div_self hden, one_mul,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel (zero_lt_one.trans_le hq).ne',
        Real.rpow_one, rpow_neg_two_eq_inv_sq hr_pos]
      field_simp [hr_pos.ne']; ring
    simp [hzero]
  · have hs_pos : 0 < s := zero_lt_one.trans hs.1
    have hquad : c * ((r - s) * (s - 1)) ≤ (r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hs_pos)]
      have hs_le : s ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hs_pos.le hs_lt.le 2
      have hsum : 2 * (r + 1) ≤ (r + s) * (s + 1) := by nlinarith [hs.1, hr]
      calc c * ((r - s) * (s - 1)) * s ^ 2
          = ((r - s) * (s - 1)) * (2 * (r + 1) * s ^ 2 / r ^ 2) := by dsimp [c]; ring
        _ ≤ ((r - s) * (s - 1)) * ((r + s) * (s + 1)) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hr_pos)).mpr (by nlinarith))
              (mul_nonneg (sub_nonneg.mpr hs_lt.le) (sub_nonneg.mpr hs.1.le))
        _ = (r ^ 2 - s ^ 2) * (s ^ 2 - 1) := by ring
    have hle := inv_anti₀ (Real.sqrt_pos.mpr
        (mul_pos hc_pos (mul_pos (sub_pos.mpr hs_lt) (sub_pos.mpr hs.1))))
      (Real.sqrt_le_sqrt
        (hquad.trans (s_inv_sq_mul_le_radicandFPQ hp hq hα0 hα1 hr (Ioc_subset_Icc_self hs))))
    rwa [Real.sqrt_mul hc_pos.le, mul_inv] at hle

/-- Interval integrability of `(Real.sqrt (radicandFP p s α r))⁻¹` on $[1, r]$. -/
theorem intervalIntegrable_inv_sqrt_radicandFP {p α r : ℝ}
    (hp : p ≤ -1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : 1 < r) :
    IntervalIntegrable (fun s ↦ (Real.sqrt (radicandFP p s α r))⁻¹) volume 1 r :=
  (intervalIntegrable_inv_sqrt_radicandFPQ hp le_rfl hα0 hα1 hr).congr fun _ _ ↦ by
    rw [radicandFPQ_one_eq_radicandFP]

/-- Interval integrability of the weighted $(\gamma, E)$ period integrand on $[u_-, u_+]$. -/
theorem intervalIntegrable_periodThetaPQ {p q γ E : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (h : (γ, E) ∈ periodDomainBarD1 p q) :
    IntervalIntegrable
      (fun u ↦ (Real.sqrt ((q * E + 2 ^ q * q * γ / p * u ^ (2 * p)) ^ (1 / q) -
        u ^ 2 - u ^ (-2 : ℝ)))⁻¹) volume (uMinusPQ p q γ E) (uPlusPQ p q γ E) := by
  have hp_neg : p < 0 := by linarith
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨⟨hα_pos, hα_lt1, hr_gt1⟩, hγ_eq, hE_eq⟩ :=
    alpha_r_mem_periodDomainD2_and_inv hp_neg hq h
  obtain ⟨_, hum_eq, hup_eq⟩ :=
    gamma_energy_mem_periodDomainBarD1_and_turning hp_neg hq ⟨hα_pos, hα_lt1, hr_gt1⟩
  rw [hγ_eq, hE_eq] at hum_eq hup_eq
  set r := uPlusPQ p q γ E / uMinusPQ p q γ E
  set um := uMinusPQ p q γ E; set up := uPlusPQ p q γ E
  have hum_pos : 0 < um := (uMinusPQ_spec hp_neg hq h.1 h.2).1.1
  have hum_r : um * r = up := by dsimp [r]; rw [mul_comm, div_mul_cancel₀ _ hum_pos.ne']
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a := (1 : ℝ)) (b := r) (f := fun s : ℝ ↦ um * s)
    (g := fun u ↦ (Real.sqrt ((q * E + 2 ^ q * q * γ / p * u ^ (2 * p)) ^ (1 / q) -
      u ^ 2 - u ^ (-2 : ℝ)))⁻¹)
    ((continuous_const.mul continuous_id).continuousOn)
    (fun s _ ↦ by simpa using (hasDerivAt_id' s).const_mul um) (fun _ _ ↦ hum_pos.le)
  rw [mul_one, hum_r] at hiff
  refine hiff.mp ((intervalIntegrable_inv_sqrt_radicandFPQ hp hq hα_pos.le hα_lt1.le hr_gt1).congr
    fun s hs ↦ ?_)
  rw [uIoc_of_le hr_gt1.le] at hs
  have h_eq := periodThetaPQ_integrand_comp_eq hp_neg hq_pos hα_pos hr_gt1
    (Ioc_subset_Icc_self hs)
  dsimp only at h_eq ⊢; rw [hγ_eq, hE_eq, ← hum_eq] at h_eq; exact h_eq.symm

/-- Interval integrability of the unweighted $(\gamma, E)$ period integrand on $[u_-, u_+]$. -/
theorem intervalIntegrable_periodThetaP {p γ E : ℝ}
    (hp : p ≤ -1) (h : (γ, E) ∈ periodDomainD1 p) :
    IntervalIntegrable
      (fun u ↦ (Real.sqrt (E + 2 * γ / p * u ^ (2 * p) - u ^ 2 - u ^ (-2 : ℝ)))⁻¹)
      volume (uMinusP p γ E) (uPlusP p γ E) := by
  have hint := intervalIntegrable_periodThetaPQ hp le_rfl (by rwa [periodDomainBarD1_one])
  rw [uMinusPQ_one, uPlusPQ_one] at hint
  exact hint.congr fun u _ ↦ by rw [div_one, Real.rpow_one, Real.rpow_one, one_mul, mul_one]

private lemma integral_inv_sqrt_quad_div_sq {r : ℝ} (hr : 1 < r) :
    ∫ s in (1 : ℝ)..r, (Real.sqrt ((r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2))⁻¹ = Real.pi / 2 := by
  set m : ℝ := (r ^ 2 - 1) / 2; set c : ℝ := (r ^ 2 + 1) / 2
  have hm_pos : 0 < m := by dsimp [m]; nlinarith
  set F : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.arcsin ((s ^ 2 - c) / m)
  have hF_cont : ContinuousOn F (Icc 1 r) := continuousOn_const.mul
    (Real.continuous_arcsin.comp_continuousOn
      (((continuousOn_id.pow 2).sub continuousOn_const).div_const m))
  have hF_deriv : ∀ s ∈ Ioo 1 r,
      HasDerivAt F ((Real.sqrt ((r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2))⁻¹) s := fun s hs ↦ by
    have hs_pos : 0 < s := zero_lt_one.trans hs.1; set z : ℝ := (s ^ 2 - c) / m
    have hz_gt : -1 < z := by dsimp [z]; rw [lt_div_iff₀ hm_pos]; dsimp [c, m]; nlinarith [hs.1]
    have hz_lt : z < 1 := by
      dsimp [z]; rw [div_lt_iff₀ hm_pos]; dsimp [c, m]
      linarith [pow_lt_pow_left₀ hs.2 hs_pos.le two_ne_zero]
    have hdz : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - c) / m) (2 * s / m) s := by
      simpa using ((hasDerivAt_pow 2 s).sub_const c).div_const m
    refine (((Real.hasDerivAt_arcsin hz_gt.ne' hz_lt.ne).comp s hdz).const_mul
      (1 / 2 : ℝ)).congr_deriv ?_
    have h1z : 1 - z ^ 2 = (r ^ 2 - s ^ 2) * (s ^ 2 - 1) / m ^ 2 := by
      dsimp [z]; rw [div_pow, one_sub_div (sq_pos_of_pos hm_pos).ne']; congr 1; dsimp [c, m]; ring
    have hquad_pos : 0 < (r ^ 2 - s ^ 2) * (s ^ 2 - 1) :=
      mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hs.2 hs_pos.le two_ne_zero)) (by nlinarith [hs.1])
    rw [h1z, Real.sqrt_div hquad_pos.le, Real.sqrt_sq hm_pos.le,
      Real.sqrt_div hquad_pos.le, Real.sqrt_sq hs_pos.le]
    field_simp [hm_pos.ne', hs_pos.ne', (Real.sqrt_pos.mpr hquad_pos).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hF_cont hF_deriv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
      (intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv
        (fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))))]
  have hr2_ne : r ^ 2 - 1 ≠ 0 := by nlinarith
  dsimp [F, c, m]
  rw [show (r ^ 2 - (r ^ 2 + 1) / 2) / ((r ^ 2 - 1) / 2) = 1 by field_simp [hr2_ne]; ring,
    show (1 ^ 2 - (r ^ 2 + 1) / 2) / ((r ^ 2 - 1) / 2) = -1 by field_simp [hr2_ne]; ring,
    Real.arcsin_neg, Real.arcsin_one]; ring

/-- Exact evaluation $\Theta_{-1}\{\alpha, r\} = \pi / 2$ for every $\alpha$ and $1 < r$. -/
theorem periodThetaPBrace_neg_one (α : ℝ) {r : ℝ} (hr : 1 < r) :
    periodThetaPBrace (-1) α r = Real.pi / 2 := by
  rw [periodThetaPBrace_def, ← integral_inv_sqrt_quad_div_sq hr]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr.le] at hs; rw [radicandFP_neg_one_eq hr (zero_lt_one.trans_le hs.1)]

/-- Exact evaluation $\Theta_{-1}(\gamma, E) = \pi / 2$ for every $(\gamma, E) \in D_1(-1)$. -/
theorem periodThetaP_neg_one {γ E : ℝ} (h : (γ, E) ∈ periodDomainD1 (-1)) :
    periodThetaP (-1) γ E = Real.pi / 2 := by
  have hbar : (γ, E) ∈ periodDomainBarD1 (-1) 1 := by rwa [periodDomainBarD1_one]
  obtain ⟨hD2, _, _⟩ := alpha_r_mem_periodDomainD2_and_inv (by norm_num) le_rfl hbar
  rw [periodThetaP_eq_periodThetaPBrace (by norm_num) h]
  exact periodThetaPBrace_neg_one _ hD2.2.2

/-- Exact factorization of `radicandFPQ p q s 1 r` at $\alpha = 1$. -/
theorem radicandFPQ_one_left_eq {p q s r : ℝ}
    (hp : p < 0) (hq : 0 < q) (hr : 1 < r) (hs : 0 < s) :
    radicandFPQ p q s 1 r = (r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2 := by
  have hden : 1 - r ^ (2 * p) ≠ 0 := one_sub_rpow_two_mul_ne_zero hp hr
  have hsum : (1 - s ^ (2 * p)) / (1 - r ^ (2 * p)) +
      (s ^ (2 * p) - r ^ (2 * p)) / (1 - r ^ (2 * p)) = 1 := by field_simp [hden]; ring
  rw [radicandFPQ_def, one_pow, one_mul, add_comm 1 (r ^ 2), ← add_mul, hsum, one_mul,
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one,
    rpow_neg_two_eq_inv_sq hs]; field_simp [hs.ne']; ring

/-- Exact evaluation $\Theta_{p, q}\{1, r\} = \pi / 2$ for $p < 0$, $0 < q$, and $1 < r$. -/
theorem periodThetaPQBrace_one_left {p q r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    periodThetaPQBrace p q 1 r = Real.pi / 2 := by
  rw [periodThetaPQBrace_def, ← integral_inv_sqrt_quad_div_sq hr]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr.le] at hs; rw [radicandFPQ_one_left_eq hp hq hr (zero_lt_one.trans_le hs.1)]

/-- Exact evaluation $\Theta_p\{1, r\} = \pi / 2$ for $p < 0$ and $1 < r$. -/
theorem periodThetaPBrace_one_left {p r : ℝ} (hp : p < 0) (hr : 1 < r) :
    periodThetaPBrace p 1 r = Real.pi / 2 := by
  rw [← periodThetaPQBrace_one]; exact periodThetaPQBrace_one_left hp one_pos hr

/-! ### Part 4: Morse Singular Integral Lemmas -/

private lemma nonneg_of_deriv2_nonpos_aux {a b : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc a b)) (hd1 : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t)
    (hd2 : ∀ t ∈ Ioo a b, HasDerivAt φ' (φ'' t) t) (ha : φ a = 0) (hb : φ b = 0)
    (h_le : ∀ t ∈ Ioo a b, φ'' t ≤ 0) : ∀ u ∈ Icc a b, 0 ≤ φ u := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hua; · exact ha.symm.le
  rcases eq_or_lt_of_le hu.2 with rfl | hub; · exact hb.symm.le
  obtain ⟨η₁, hη₁, hmv₁⟩ := exists_hasDerivAt_eq_slope φ (f' := φ') hua
    (hcont.mono (Icc_subset_Icc le_rfl hub.le)) (fun t ht ↦ hd1 t ⟨ht.1, ht.2.trans hub⟩)
  obtain ⟨η₂, hη₂, hmv₂⟩ := exists_hasDerivAt_eq_slope φ (f' := φ') hub
    (hcont.mono (Icc_subset_Icc hua.le le_rfl)) (fun t ht ↦ hd1 t ⟨hua.trans ht.1, ht.2⟩)
  have hη12 : η₁ < η₂ := hη₁.2.trans hη₂.1
  obtain ⟨η₃, hη₃, hmv₃⟩ := exists_hasDerivAt_eq_slope φ' (f' := φ'') hη12
    (fun t ht ↦
      (hd2 t ⟨hη₁.1.trans_le ht.1, ht.2.trans_lt hη₂.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd2 t ⟨hη₁.1.trans ht.1, ht.2.trans hη₂.2⟩)
  rw [ha, sub_zero] at hmv₁; rw [hb, zero_sub] at hmv₂
  have hmul := mul_nonpos_of_nonpos_of_nonneg
    (h_le η₃ ⟨hη₁.1.trans hη₃.1, hη₃.2.trans hη₂.2⟩) (sub_pos.mpr hη12).le
  rw [hmv₃, div_mul_cancel₀ _ (sub_pos.mpr hη12).ne', hmv₁, hmv₂] at hmul
  by_contra! hlt
  linarith [div_neg_of_neg_of_pos hlt (sub_pos.mpr hua),
    div_pos (neg_pos.mpr hlt) (sub_pos.mpr hub)]

private lemma quadratic_sandwich_of_deriv2_bounds {a b m M : ℝ} {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Icc a b))
    (hd1 : ∀ u ∈ Ioo a b, DifferentiableAt ℝ h u)
    (hd2 : ∀ u ∈ Ioo a b, DifferentiableAt ℝ (deriv h) u) (ha : h a = 0) (hb : h b = 0)
    (h_bounds : ∀ u ∈ Ioo a b, -2 * M ≤ deriv (deriv h) u ∧ deriv (deriv h) u ≤ -2 * m) :
    ∀ u ∈ Icc a b, m * ((b - u) * (u - a)) ≤ h u ∧ h u ≤ M * ((b - u) * (u - a)) := by
  have hd_quad : ∀ t : ℝ, HasDerivAt (fun x ↦ (b - x) * (x - a)) (b + a - 2 * t) t := fun t ↦
    (((hasDerivAt_const t b).sub (hasDerivAt_id' t)).mul
      ((hasDerivAt_id' t).sub (hasDerivAt_const t a))).congr_deriv (by simp; ring)
  have hdd_quad : ∀ t : ℝ, HasDerivAt (fun x ↦ b + a - 2 * x) (-2) t := fun t ↦
    ((hasDerivAt_const t (b + a)).sub ((hasDerivAt_id' t).const_mul 2)).congr_deriv (by ring)
  have hq_cont : ContinuousOn (fun x ↦ (b - x) * (x - a)) (Icc a b) :=
    ((continuousOn_const.sub continuousOn_id).mul (continuousOn_id.sub continuousOn_const))
  refine fun u hu ↦ ⟨sub_nonneg.mp ?_, sub_nonneg.mp ?_⟩
  · exact nonneg_of_deriv2_nonpos_aux (φ' := fun x ↦ deriv h x - m * (b + a - 2 * x))
      (φ'' := fun x ↦ deriv (deriv h) x + 2 * m) (hcont.sub (continuousOn_const.mul hq_cont))
      (fun t ht ↦ (hd1 t ht).hasDerivAt.sub ((hd_quad t).const_mul m))
      (fun t ht ↦ ((hd2 t ht).hasDerivAt.sub ((hdd_quad t).const_mul m)).congr_deriv
        (by simp; ring))
      (by simp [ha]) (by simp [hb]) (fun t ht ↦ by linarith [(h_bounds t ht).2]) u hu
  · exact nonneg_of_deriv2_nonpos_aux (φ' := fun x ↦ M * (b + a - 2 * x) - deriv h x)
      (φ'' := fun x ↦ -2 * M - deriv (deriv h) x) ((continuousOn_const.mul hq_cont).sub hcont)
      (fun t ht ↦ ((hd_quad t).const_mul M).sub (hd1 t ht).hasDerivAt)
      (fun t ht ↦ (((hdd_quad t).const_mul M).sub (hd2 t ht).hasDerivAt).congr_deriv
        (by simp; ring))
      (by simp [ha]) (by simp [hb]) (fun t ht ↦ by linarith [(h_bounds t ht).1]) u hu

private lemma partial_u_c2_of_contDiffOn {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V)) :
    (∀ u ∈ U, ∀ E ∈ V, DifferentiableAt ℝ (fun x ↦ f x E) u) ∧
      (∀ u ∈ U, ∀ E ∈ V, DifferentiableAt ℝ (deriv (fun x ↦ f x E)) u) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun x ↦ f x p.2)) p.1) (U ×ˢ V) := by
  have hf1_fderiv : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fun x ↦ f x p.2) p.1) (U ×ˢ V) := by
    simpa [show (2 : ℕ∞ω) = 1 + 1 by norm_num] using hf.fderiv_left hU
  set eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have hf1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun x ↦ f x p.2) p.1) (U ×ˢ V) :=
    (eval1.contDiff.comp_contDiffOn hf1_fderiv).congr fun p _ ↦ by simp [eval1]
  have hf1_unc : ContDiffOn ℝ ((0 : ℕ∞ω) + 1)
      (Function.uncurry fun x E ↦ deriv (fun y ↦ f y E) x) (U ×ˢ V) := by
    change ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (fun p : ℝ × ℝ ↦ deriv (fun x ↦ f x p.2) p.1) (U ×ˢ V)
    simpa [show (0 : ℕ∞ω) + 1 = 1 by norm_num] using hf1
  have hf2 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun x ↦ f x p.2)) p.1) (U ×ˢ V) :=
    ((eval1.contDiff.comp_contDiffOn (ContDiffOn.fderiv_left hU hf1_unc)).congr
      fun p _ ↦ by simp [eval1]).continuousOn
  refine ⟨fun u hu E hE ↦ ?_, fun u hu E hE ↦ ?_, hf2⟩
  · have hslice := hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x hx ↦ ⟨hx, hE⟩)
    exact ((hslice.differentiableOn (by norm_num)) u hu).differentiableAt (hU.mem_nhds hu)
  · have hslice := hf1.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x hx ↦ ⟨hx, hE⟩)
    exact ((hslice.differentiableOn one_ne_zero) u hu).differentiableAt (hU.mem_nhds hu)

private lemma inv_sqrt_integral_sandwich_of_c2_on {f : ℝ → ℝ → ℝ} {U V : Set ℝ}
    {u₀ E₀ A η : ℝ} {uMinus uPlus : ℝ → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hu₀ : u₀ ∈ U) (hE₀ : E₀ ∈ V)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V))
    (hη0 : 0 < η) (hηA : η < A) (hddf0 : deriv (deriv (fun u ↦ f u E₀)) u₀ = -2 * A)
    (hum_lim : Tendsto uMinus (𝓝[>] E₀) (𝓝 u₀)) (hup_lim : Tendsto uPlus (𝓝[>] E₀) (𝓝 u₀))
    (hroots : ∀ᶠ E in 𝓝[>] E₀, uMinus E < u₀ ∧ u₀ < uPlus E ∧
      f (uMinus E) E = 0 ∧ f (uPlus E) E = 0 ∧ ∀ u ∈ Ioo (uMinus E) (uPlus E), 0 < f u E) :
    ∀ᶠ E in 𝓝[>] E₀,
      IntervalIntegrable (fun u ↦ (Real.sqrt (f u E))⁻¹) volume (uMinus E) (uPlus E) ∧
        Real.pi / Real.sqrt (A + η) ≤ ∫ u in uMinus E..uPlus E, (Real.sqrt (f u E))⁻¹ ∧
        (∫ u in uMinus E..uPlus E, (Real.sqrt (f u E))⁻¹) ≤ Real.pi / Real.sqrt (A - η) := by
  obtain ⟨hd1_f, hd2_f, hdd_cont⟩ := partial_u_c2_of_contDiffOn hU hf
  have hdd_at : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (deriv (fun x ↦ f x p.2)) p.1) (u₀, E₀) :=
    (hdd_cont (u₀, E₀) ⟨hu₀, hE₀⟩).continuousAt ((hU.prod hV).mem_nhds ⟨hu₀, hE₀⟩)
  obtain ⟨r_dd, hr_dd_pos, hr_dd⟩ := Metric.continuousAt_iff.mp hdd_at (2 * η) (by linarith)
  obtain ⟨r_U, hr_U_pos, hr_U_sub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  obtain ⟨r_V, hr_V_pos, hr_V_sub⟩ := Metric.isOpen_iff.mp hV E₀ hE₀
  set ρ : ℝ := min r_dd (min r_U r_V)
  have hρ_pos : 0 < ρ := lt_min hr_dd_pos (lt_min hr_U_pos hr_V_pos)
  set m : ℝ := A - η; set M : ℝ := A + η
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hM_pos : 0 < M := by dsimp [M]; linarith
  filter_upwards [hroots, Metric.tendsto_nhds.mp hum_lim ρ hρ_pos,
    Metric.tendsto_nhds.mp hup_lim ρ hρ_pos,
    Metric.tendsto_nhds.mp (tendsto_id.mono_left nhdsWithin_le_nhds) ρ hρ_pos]
    with E ⟨hum_lt, hup_gt, hfm, hfp, _⟩ hd_um hd_up hd_E
  have hab : uMinus E < uPlus E := hum_lt.trans hup_gt
  have hE_in_V : E ∈ V :=
    hr_V_sub (lt_of_lt_of_le hd_E ((min_le_right _ _).trans (min_le_right _ _)))
  have h_in_U : ∀ u ∈ Icc (uMinus E) (uPlus E), u ∈ U := fun u hu ↦ by
    apply hr_U_sub; rw [Metric.mem_ball, Real.dist_eq]; rw [Real.dist_eq] at hd_um hd_up
    have h1 := lt_of_lt_of_le hd_um ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := lt_of_lt_of_le hd_up ((min_le_right _ _).trans (min_le_left _ _))
    rw [abs_lt] at h1 h2 ⊢; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hf_cont : ContinuousOn (fun u ↦ f u E) (Icc (uMinus E) (uPlus E)) :=
    fun u hu ↦ (hd1_f u (h_in_U u hu) E hE_in_V).continuousAt.continuousWithinAt
  have hsand := quadratic_sandwich_of_deriv2_bounds (m := m) (M := M) hf_cont
    (fun u hu ↦ hd1_f u (h_in_U u (Ioo_subset_Icc_self hu)) E hE_in_V)
    (fun u hu ↦ hd2_f u (h_in_U u (Ioo_subset_Icc_self hu)) E hE_in_V)
    hfm hfp fun u hu ↦ by
      have hu_d : dist (u, E) (u₀, E₀) < r_dd := by
        rw [Prod.dist_eq, max_lt_iff]; refine ⟨?_, lt_of_lt_of_le hd_E (min_le_left _ _)⟩
        rw [Real.dist_eq] at hd_um hd_up ⊢
        have h1 := lt_of_lt_of_le hd_um (min_le_left _ _)
        have h2 := lt_of_lt_of_le hd_up (min_le_left _ _)
        rw [abs_lt] at h1 h2 ⊢; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hb := hr_dd hu_d; rw [Real.dist_eq, hddf0, abs_lt] at hb
      exact ⟨by dsimp [M]; linarith, by dsimp [m]; linarith⟩
  obtain ⟨hq_int, hq_val⟩ := intervalIntegrable_and_integral_inv_sqrt_sub_mul_sub hab
  have hlo_pt : ∀ u ∈ Ioo (uMinus E) (uPlus E),
      (Real.sqrt (f u E))⁻¹ ≤ (Real.sqrt m)⁻¹ * (Real.sqrt ((uPlus E - u) * (u - uMinus E)))⁻¹ :=
    fun u hu ↦ by
      have hpos := mul_pos hm_pos (mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hu.1))
      have hle := inv_anti₀ (Real.sqrt_pos.mpr hpos)
        (Real.sqrt_le_sqrt (hsand u (Ioo_subset_Icc_self hu)).1)
      rwa [Real.sqrt_mul hm_pos.le, mul_inv] at hle
  have hint_f : IntervalIntegrable (fun u ↦ (Real.sqrt (f u E))⁻¹)
      volume (uMinus E) (uPlus E) := by
    have hdom := hq_int.const_mul (Real.sqrt m)⁻¹
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le] at hdom ⊢
    refine hdom.mono' (((Real.continuous_sqrt.comp_continuousOn
        (hf_cont.mono Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_Ioc).aemeasurable.inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · simp [hfp]
    · exact hlo_pt u ⟨hu.1, hu_lt⟩
  refine ⟨hint_f, ?_, ?_⟩
  · have hlo := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
        (hq_int.const_mul (Real.sqrt M)⁻¹) hint_f fun u hu ↦ by
      have hfu_pos := (mul_pos hm_pos (mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hu.1))).trans_le
        (hsand u (Ioo_subset_Icc_self hu)).1
      have hle := inv_anti₀ (Real.sqrt_pos.mpr hfu_pos)
        (Real.sqrt_le_sqrt (hsand u (Ioo_subset_Icc_self hu)).2)
      rwa [Real.sqrt_mul hM_pos.le, mul_inv] at hle
    rwa [intervalIntegral.integral_const_mul, hq_val, inv_mul_eq_div] at hlo
  · have hhi := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
        hint_f (hq_int.const_mul (Real.sqrt m)⁻¹) hlo_pt
    rwa [intervalIntegral.integral_const_mul, hq_val, inv_mul_eq_div] at hhi

/-- Morse singular integral limit on an open product neighborhood under $C^2$ regularity of $f$
and continuity of $g$. -/
theorem lemma_6_4_of_c2_on {f g : ℝ → ℝ → ℝ} {U V : Set ℝ} {u₀ E₀ A : ℝ} {uMinus uPlus : ℝ → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hu₀ : u₀ ∈ U) (hE₀ : E₀ ∈ V)
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (U ×ˢ V))
    (hg_cont_on : ∀ᶠ E in 𝓝[>] E₀, ContinuousOn (fun u ↦ g u E) (Icc (uMinus E) (uPlus E)))
    (hg_at : ContinuousAt (Function.uncurry g) (u₀, E₀))
    (hA : 0 < A) (hddf0 : deriv (deriv (fun u ↦ f u E₀)) u₀ = -2 * A)
    (hum_lim : Tendsto uMinus (𝓝[>] E₀) (𝓝 u₀)) (hup_lim : Tendsto uPlus (𝓝[>] E₀) (𝓝 u₀))
    (hroots : ∀ᶠ E in 𝓝[>] E₀, uMinus E < u₀ ∧ u₀ < uPlus E ∧
      f (uMinus E) E = 0 ∧ f (uPlus E) E = 0 ∧ ∀ u ∈ Ioo (uMinus E) (uPlus E), 0 < f u E) :
    Tendsto (fun E ↦ ∫ u in uMinus E..uPlus E, g u E / Real.sqrt (f u E))
      (𝓝[>] E₀) (𝓝 (g u₀ E₀ * (Real.pi / Real.sqrt A))) := by
  have hconst : Tendsto (fun E ↦ ∫ u in uMinus E..uPlus E, (Real.sqrt (f u E))⁻¹)
      (𝓝[>] E₀) (𝓝 (Real.pi / Real.sqrt A)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.continuousAt_iff.mp
      (continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_pos.mpr hA).ne' :
        ContinuousAt (fun t : ℝ ↦ Real.pi / Real.sqrt t) A) ε hε
    set η : ℝ := min (A / 2) (η₀ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hA) (half_pos hη₀_pos)
    have hclose : ∀ s : ℝ, s = -1 ∨ s = 1 →
        |Real.pi / Real.sqrt (A + s * η) - Real.pi / Real.sqrt A| < ε := fun s hs ↦ by
      have hd : dist (A + s * η) A < η₀ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul,
          show |s| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul, abs_of_pos hη_pos]
        linarith [min_le_right (A / 2) (η₀ / 2)]
      simpa [Real.dist_eq] using hη₀ hd
    have hm_close := hclose (-1) (Or.inl rfl); have hM_close := hclose 1 (Or.inr rfl)
    rw [show A + (-1) * η = A - η by ring] at hm_close; rw [one_mul] at hM_close
    filter_upwards [inv_sqrt_integral_sandwich_of_c2_on hU hV hu₀ hE₀ hf hη_pos
      ((min_le_left _ _).trans_lt (by linarith)) hddf0 hum_lim hup_lim hroots]
      with E ⟨_, hlo, hhi⟩
    rw [Real.dist_eq, abs_lt]; rw [abs_lt] at hm_close hM_close; exact ⟨by linarith, by linarith⟩
  have hrem : Tendsto (fun E ↦ ∫ u in uMinus E..uPlus E,
      (g u E - g u₀ E₀) * (Real.sqrt (f u E))⁻¹) (𝓝[>] E₀) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    set B : ℝ := Real.pi / Real.sqrt (A / 2)
    have hB_pos : 0 < B := div_pos Real.pi_pos (Real.sqrt_pos.mpr (half_pos hA))
    obtain ⟨rg, hrg_pos, hrg⟩ := Metric.continuousAt_iff.mp hg_at (ε / (2 * B)) (by positivity)
    filter_upwards [hroots, hg_cont_on,
      inv_sqrt_integral_sandwich_of_c2_on hU hV hu₀ hE₀ hf (half_pos hA) (by linarith)
        hddf0 hum_lim hup_lim hroots,
      Metric.tendsto_nhds.mp hum_lim rg hrg_pos, Metric.tendsto_nhds.mp hup_lim rg hrg_pos,
      Metric.tendsto_nhds.mp (tendsto_id.mono_left nhdsWithin_le_nhds) rg hrg_pos]
      with E ⟨hum_lt, hup_gt, _, _, _⟩ _hg_c ⟨hint_f, _, hhi_f⟩ hd_um hd_up hd_E
    have hab : uMinus E < uPlus E := hum_lt.trans hup_gt
    rw [show A - A / 2 = A / 2 by ring] at hhi_f; rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    have hbound : ‖∫ u in uMinus E..uPlus E, (g u E - g u₀ E₀) * (Real.sqrt (f u E))⁻¹‖ ≤
        ∫ u in uMinus E..uPlus E, (ε / (2 * B)) * (Real.sqrt (f u E))⁻¹ := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab.le ?_ (hint_f.const_mul _)
      filter_upwards with u hu
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hu_d : dist (u, E) (u₀, E₀) < rg := by
        rw [Prod.dist_eq, max_lt_iff]; refine ⟨?_, hd_E⟩
        rw [Real.dist_eq] at hd_um hd_up ⊢; rw [abs_lt] at hd_um hd_up ⊢
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact (by simpa [Real.dist_eq] using hrg hu_d : |g u E - g u₀ E₀| < ε / (2 * B)).le
    rw [intervalIntegral.integral_const_mul] at hbound
    linarith [(mul_le_mul_of_nonneg_left hhi_f (by positivity : 0 ≤ ε / (2 * B))).trans_eq
      (by field_simp [hB_pos.ne'] : (ε / (2 * B)) * B = ε / 2)]
  have hsum := hrem.add (hconst.const_mul (g u₀ E₀)); rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hroots, hg_cont_on,
    inv_sqrt_integral_sandwich_of_c2_on hU hV hu₀ hE₀ hf (half_pos hA) (by linarith)
      hddf0 hum_lim hup_lim hroots] with E ⟨hum_lt, hup_gt, _, _, _⟩ hg_c ⟨hint_f, _, _⟩
  have hint_diff : IntervalIntegrable
      (fun u ↦ (g u E - g u₀ E₀) * (Real.sqrt (f u E))⁻¹) volume (uMinus E) (uPlus E) :=
    hint_f.continuousOn_mul (by
      rw [uIcc_of_le (hum_lt.trans hup_gt).le]; exact hg_c.sub continuousOn_const)
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint_diff (hint_f.const_mul (g u₀ E₀))]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [div_eq_mul_inv]; ring

/-- Morse singular integral limit under global $C^2$ regularity of $f$ and continuity of $g$. -/
theorem lemma_6_4_of_c2 {f g : ℝ → ℝ → ℝ} {u₀ E₀ A : ℝ} {uMinus uPlus : ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hA : 0 < A) (hddf0 : deriv (deriv (fun u ↦ f u E₀)) u₀ = -2 * A)
    (hum_lim : Tendsto uMinus (𝓝[>] E₀) (𝓝 u₀)) (hup_lim : Tendsto uPlus (𝓝[>] E₀) (𝓝 u₀))
    (hroots : ∀ᶠ E in 𝓝[>] E₀, uMinus E < u₀ ∧ u₀ < uPlus E ∧
      f (uMinus E) E = 0 ∧ f (uPlus E) E = 0 ∧ ∀ u ∈ Ioo (uMinus E) (uPlus E), 0 < f u E) :
    Tendsto (fun E ↦ ∫ u in uMinus E..uPlus E, g u E / Real.sqrt (f u E))
      (𝓝[>] E₀) (𝓝 (g u₀ E₀ * (Real.pi / Real.sqrt A))) :=
  lemma_6_4_of_c2_on isOpen_univ isOpen_univ trivial trivial
    (by simpa [univ_prod_univ] using hf.contDiffOn)
    (Filter.Eventually.of_forall fun _ ↦
      (hg.comp (continuous_id.prodMk continuous_const)).continuousOn)
    hg.continuousAt hA hddf0 hum_lim hup_lim hroots

/-- Morse singular integral limit for smooth functions $f, g : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$. -/
theorem lemma_6_4 {f g : ℝ → ℝ → ℝ} {u₀ E₀ A : ℝ} {uMinus uPlus : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hA : 0 < A) (hddf0 : deriv (deriv (fun u ↦ f u E₀)) u₀ = -2 * A)
    (hum_lim : Tendsto uMinus (𝓝[>] E₀) (𝓝 u₀)) (hup_lim : Tendsto uPlus (𝓝[>] E₀) (𝓝 u₀))
    (hroots : ∀ᶠ E in 𝓝[>] E₀, uMinus E < u₀ ∧ u₀ < uPlus E ∧
      f (uMinus E) E = 0 ∧ f (uPlus E) E = 0 ∧ ∀ u ∈ Ioo (uMinus E) (uPlus E), 0 < f u E) :
    Tendsto (fun E ↦ ∫ u in uMinus E..uPlus E, g u E / Real.sqrt (f u E))
      (𝓝[>] E₀) (𝓝 (g u₀ E₀ * (Real.pi / Real.sqrt A))) :=
  lemma_6_4_of_c2 (hf.of_le (by simp)) hg.continuous hA hddf0 hum_lim hup_lim hroots

/-- One-variable Morse singular integral limit under $C^2$ regularity on
$(u_0 - \delta, u_0 + \delta)$. -/
theorem lemma_3_2_of_c2 {f : ℝ → ℝ} {u₀ δ a : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hf : ContDiffOn ℝ 2 f (Ioo (u₀ - δ) (u₀ + δ)))
    (hf0 : f u₀ = 0) (hdf0 : deriv f u₀ = 0) (hddf0 : deriv (deriv f) u₀ = -2 * a)
    (hroots : ∀ᶠ c in 𝓝[>] (0 : ℝ), u₁ c ∈ Ioo (u₀ - δ) u₀ ∧ u₂ c ∈ Ioo u₀ (u₀ + δ) ∧
      f (u₁ c) + c = 0 ∧ f (u₂ c) + c = 0 ∧ ∀ u ∈ Ioo (u₁ c) (u₂ c), 0 < f u + c) :
    Tendsto u₁ (𝓝[>] 0) (𝓝 u₀) ∧ Tendsto u₂ (𝓝[>] 0) (𝓝 u₀) ∧
      Tendsto (fun c ↦ ∫ u in u₁ c..u₂ c, (Real.sqrt (f u + c))⁻¹)
        (𝓝[>] 0) (𝓝 (Real.pi / Real.sqrt a)) := by
  set U := Ioo (u₀ - δ) (u₀ + δ); have hU : IsOpen U := isOpen_Ioo
  have hu₀_U : u₀ ∈ U := ⟨by linarith, by linarith⟩
  have hdf_cd : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  obtain ⟨r₀, hr₀_pos, hr₀_dd⟩ := Metric.continuousAt_iff.mp
    (((hdf_cd.continuousOn_deriv_of_isOpen hU le_rfl) u₀ hu₀_U).continuousAt
      (hU.mem_nhds hu₀_U)) a ha
  set ρ : ℝ := min (δ / 2) (r₀ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hδ) (half_pos hr₀_pos)
  have hsub_ρ : Icc (u₀ - ρ) (u₀ + ρ) ⊆ U := fun x hx ↦
    ⟨by linarith [hx.1, min_le_left (δ / 2) (r₀ / 2)],
      by linarith [hx.2, min_le_left (δ / 2) (r₀ / 2)]⟩
  have hdf_anti : StrictAntiOn (deriv f) (Icc (u₀ - ρ) (u₀ + ρ)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hdf_cd.continuousOn.mono hsub_ρ) fun x hx ↦ by
      rw [interior_Icc] at hx
      have hd : dist x u₀ < r₀ := by
        rw [Real.dist_eq, abs_lt]; have := min_le_right (δ / 2) (r₀ / 2)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hb := hr₀_dd hd; rw [Real.dist_eq, hddf0, abs_lt] at hb; linarith
  have hf_neg_ball : ∀ u ∈ Ioo (u₀ - ρ) (u₀ + ρ), u ≠ u₀ → f u < 0 := fun u hu hne ↦ by
    have hu_cc := Ioo_subset_Icc_self hu
    have hu₀_cc : u₀ ∈ Icc (u₀ - ρ) (u₀ + ρ) := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope f hlt
        (hf.continuousOn.mono fun _ hx ↦ hsub_ρ ⟨hu_cc.1.trans hx.1, hx.2.trans hu₀_cc.2⟩)
        ((hf.differentiableOn (by norm_num)).mono
          fun _ hx ↦ hsub_ρ ⟨hu_cc.1.trans hx.1.le, hx.2.le.trans hu₀_cc.2⟩)
      have hd := hdf_anti ⟨hu_cc.1.trans hξ.1.le, hξ.2.le.trans hu₀_cc.2⟩ hu₀_cc hξ.2
      rw [hdf0] at hd; rw [hf0, zero_sub, eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
      nlinarith [sub_pos.mpr hlt]
    · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope f hgt
        (hf.continuousOn.mono fun _ hx ↦ hsub_ρ ⟨hu₀_cc.1.trans hx.1, hx.2.trans hu_cc.2⟩)
        ((hf.differentiableOn (by norm_num)).mono
          fun _ hx ↦ hsub_ρ ⟨hu₀_cc.1.trans hx.1.le, hx.2.le.trans hu_cc.2⟩)
      have hd := hdf_anti hu₀_cc ⟨hu₀_cc.1.trans hξ.1.le, hξ.2.le.trans hu_cc.2⟩ hξ.1
      rw [hdf0] at hd; rw [hf0, sub_zero, eq_div_iff (sub_pos.mpr hgt).ne'] at hmv
      nlinarith [sub_pos.mpr hgt]
  have hu₁_lim : Tendsto u₁ (𝓝[>] 0) (𝓝 u₀) := by
    rw [tendsto_order]; refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · set b' := max b (u₀ - ρ / 2); have hb'_lt : b' < u₀ := max_lt hb (by linarith)
      have hfb' := hf_neg_ball b'
        ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), hb'_lt.trans (by linarith)⟩ hb'_lt.ne
      filter_upwards [hroots, Ioo_mem_nhdsGT (neg_pos.mpr hfb')]
        with c ⟨_, hu₂, hf1, _, hpos⟩ hc
      refine (le_max_left b (u₀ - ρ / 2)).trans_lt ?_; by_contra! hle
      rcases eq_or_lt_of_le hle with h_eq | h_lt
      · change u₁ c = b' at h_eq; linarith [h_eq ▸ hf1, hc.2]
      · linarith [hpos b' ⟨h_lt, hb'_lt.trans hu₂.1⟩, hc.2]
    · filter_upwards [hroots] with c ⟨hu₁, _, _, _, _⟩; exact hu₁.2.trans hb
  have hu₂_lim : Tendsto u₂ (𝓝[>] 0) (𝓝 u₀) := by
    rw [tendsto_order]; refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [hroots] with c ⟨_, hu₂, _, _, _⟩; exact hb.trans hu₂.1
    · set b' := min b (u₀ + ρ / 2); have hb'_gt : u₀ < b' := lt_min hb (by linarith)
      have hfb' := hf_neg_ball b'
        ⟨(by linarith : u₀ - ρ < u₀).trans hb'_gt,
          lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩ hb'_gt.ne'
      filter_upwards [hroots, Ioo_mem_nhdsGT (neg_pos.mpr hfb')]
        with c ⟨hu₁, _, _, hf2, hpos⟩ hc
      refine lt_of_lt_of_le ?_ (min_le_left b (u₀ + ρ / 2)); by_contra! hge
      rcases eq_or_lt_of_le hge with h_eq | h_gt
      · change b' = u₂ c at h_eq; linarith [h_eq ▸ hf2, hc.2]
      · linarith [hpos b' ⟨hu₁.2.trans hb'_gt, h_gt⟩, hc.2]
  refine ⟨hu₁_lim, hu₂_lim, ?_⟩
  have hf_unc : ContDiffOn ℝ 2 (Function.uncurry (fun u c : ℝ ↦ f u + c)) (U ×ˢ univ) :=
    (hf.comp (contDiff_fst.contDiffOn (s := U ×ˢ univ)) (fun _ hx ↦ hx.1)).add
      contDiff_snd.contDiffOn
  have hlim64 := lemma_6_4_of_c2_on (f := fun u c ↦ f u + c) (g := fun _ _ ↦ 1) hU isOpen_univ
    hu₀_U trivial hf_unc (Filter.Eventually.of_forall fun _ ↦ continuousOn_const)
    continuousAt_const ha (by simp [hddf0]) hu₁_lim hu₂_lim
    (hroots.mono fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1.2, h2.1, h3, h4, h5⟩)
  rw [one_mul] at hlim64
  exact hlim64.congr' (Filter.Eventually.of_forall fun _ ↦
    intervalIntegral.integral_congr fun _ _ ↦ by simp [one_div])

/-- One-variable Morse singular integral limit for smooth functions on
$(u_0 - \delta, u_0 + \delta)$. -/
theorem lemma_3_2 {f : ℝ → ℝ} {u₀ δ a : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hf : ContDiffOn ℝ ∞ f (Ioo (u₀ - δ) (u₀ + δ)))
    (hf0 : f u₀ = 0) (hdf0 : deriv f u₀ = 0) (hddf0 : deriv (deriv f) u₀ = -2 * a)
    (hroots : ∀ᶠ c in 𝓝[>] (0 : ℝ), u₁ c ∈ Ioo (u₀ - δ) u₀ ∧ u₂ c ∈ Ioo u₀ (u₀ + δ) ∧
      f (u₁ c) + c = 0 ∧ f (u₂ c) + c = 0 ∧ ∀ u ∈ Ioo (u₁ c) (u₂ c), 0 < f u + c) :
    Tendsto u₁ (𝓝[>] 0) (𝓝 u₀) ∧ Tendsto u₂ (𝓝[>] 0) (𝓝 u₀) ∧
      Tendsto (fun c ↦ ∫ u in u₁ c..u₂ c, (Real.sqrt (f u + c))⁻¹)
        (𝓝[>] 0) (𝓝 (Real.pi / Real.sqrt a)) :=
  lemma_3_2_of_c2 hδ ha (hf.of_le (by simp)) hf0 hdf0 hddf0 hroots

end Papers.arxiv_2405_04301
