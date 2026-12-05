module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motahareh Sohrabi, Juan Ramirez, Tianyue H.
   Zhang, Simon Lacoste-Julien, Jose Gallego-Posada, "On PI Controllers for Updating Lagrange
   Multipliers in Constrained Optimization", arXiv:2406.04558 (v1),
   https://arxiv.org/abs/2406.04558v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04558.NuPIMomentum
public import Mathlib.Topology.Order.Basic

import Mathlib.Topology.Algebra.Order.Field

/-!
# Scalar Update Ratio and Mode Analysis of νPI

Formalization under standard Lean axioms of Section 4.3,
Appendix C, and Figures 5, 10, and 11 (`fig:nupi_one_over_x`,
`fig:nupi_one_over_x_appx`, `fig:nupi_one_over_x_kp_appx`) of Sohrabi et al.,
*On PI Controllers for Updating Lagrange Multipliers in Constrained Optimization*
(`arXiv:2406.04558v1`):

1. **Relative update ratio and scalar trajectory bridge (`eq:relative_update`)**: `nupiPsi`
   ($\psi = \kappa_p (1 - \nu) / (\kappa_i + \kappa_p (1 - \nu))$), `nupiUpdateRatio`, and exact
   equality with the ratio of scalar `nupiTheta` increments over gradient ascent `nupiTheta 0 0 κi`
   at step `t + 1` (`t ≥ 1` in paper indexing).
2. **Algebraic identities and boundary points**: additive expansion `nupiUpdateRatio_eq_one_add`,
   hyperbolic form `nupiUpdateRatio_eq_psi`, bounds `nupiPsi_mem_Icc` and `nupiPsi_mem_Ioo`, unit
   crossing at $e = \xi$ (`nupiUpdateRatio_at_xi`), and zero crossing at $e = \psi \xi$
   (`nupiUpdateRatio_at_psi_xi`).
3. **Case I regime (`0 < ψ < 1`, `ξ > 0`)**: Mode A (`e > ξ` and `e < 0`), Mode B
   (`ψ * ξ < e < ξ`), Mode C (`0 < e < ψ * ξ`, repairing the $\kappa \xi_{t-1}$ typo), and the
   Polyak specialization `nupiPsi_polyak` showing negative Polyak momentum $\beta \in (-1, 0)$ lies
   in Case I.
4. **Case II regime (`ψ < 0`, `ξ > 0`)**: covering positive Polyak momentum $\beta \in (0, 1)$,
   with Mode A (`0 < e < ξ`), Mode B (`ξ < e ∨ e < ψ * ξ`), and Mode C (`ψ * ξ < e < 0`).
5. **Limit as `κp → 0` and strict monotonicity in `κp ≥ 0`**: `tendsto_nupiUpdateRatio_kp_zero`
   (`y → 1`), `nupiPsi_strictMono_kp`, widening of the optimistic Mode C interval `[0, ψ * ξ]`,
   and upward shift of the horizontal asymptote `1 / (1 - ψ)`.
6. **Concrete numerical witnesses (`fig:nupi_one_over_x`, `fig:nupi_one_over_x_appx`,
   `fig:nupi_one_over_x_kp_appx`)**: `(ν, κp, κi) = (0, 1, 1)`, Polyak `β = -0.4` and `β = 0.3`,
   and the `κp ∈ {0.2, 0.7, 1.3}` ablation.
-/

public section

namespace Papers.arxiv_2406_04558

open Set Filter
open scoped Topology

/-! ### 1. Relative Update Ratio and Scalar Trajectory Bridge -/

section RatioDefinitions

/-- Dimensionless gain ratio $\psi = \frac{\kappa_p (1 - \nu)}{\kappa_i + \kappa_p (1 - \nu)}$
governing the hyperbolic relative update curve of `νPI` versus gradient ascent. -/
noncomputable def nupiPsi (ν κp κi : ℝ) : ℝ :=
  κp * (1 - ν) / (κi + κp * (1 - ν))

/-- Definitional unfolding of `nupiPsi`. -/
theorem nupiPsi_def :
    nupiPsi = fun ν κp κi ↦ κp * (1 - ν) / (κi + κp * (1 - ν)) := by rfl

@[simp, grind =] theorem nupiPsi_apply (ν κp κi : ℝ) :
    nupiPsi ν κp κi = κp * (1 - ν) / (κi + κp * (1 - ν)) := by rfl

/-- Relative scalar update ratio
$\frac{\Delta \nu\mathrm{PI}}{\Delta \mathrm{GA}} =
\frac{\kappa_i e + \kappa_p (1 - \nu) (e - \xi)}{\kappa_i e}$
comparing one step of `νPI(ν, κp, κi)` against `GA(α = κi)` at current error `e` and previous
exponential moving average `ξ`. -/
noncomputable def nupiUpdateRatio (ν κp κi ξ e : ℝ) : ℝ :=
  (κi * e + κp * (1 - ν) * (e - ξ)) / (κi * e)

/-- Definitional unfolding of `nupiUpdateRatio`. -/
theorem nupiUpdateRatio_def :
    nupiUpdateRatio = fun ν κp κi ξ e ↦ (κi * e + κp * (1 - ν) * (e - ξ)) / (κi * e) := by rfl

@[simp, grind =] theorem nupiUpdateRatio_apply (ν κp κi ξ e : ℝ) :
    nupiUpdateRatio ν κp κi ξ e = (κi * e + κp * (1 - ν) * (e - ξ)) / (κi * e) := by rfl

/-- Exact equality between the ratio of scalar `nupiTheta` increments
$(\theta^{\nu\mathrm{PI}}_{t+2} - \theta^{\nu\mathrm{PI}}_{t+1}) /
(\theta^{\mathrm{GA}}_{t+2} - \theta^{\mathrm{GA}}_{t+1})$ at step `t + 1` (`t ≥ 1` in paper
indexing) and `nupiUpdateRatio ν κp κi (nupiXi ν ξ₀ e t) (e (t + 1))`. -/
theorem nupiTheta_step_ratio (ν κp κi θ₀ ξ₀ : ℝ) (e : ℕ → ℝ) (t : ℕ) :
    (nupiTheta ν κp κi θ₀ ξ₀ e (t + 2) - nupiTheta ν κp κi θ₀ ξ₀ e (t + 1)) /
        (nupiTheta 0 0 κi θ₀ ξ₀ e (t + 2) - nupiTheta 0 0 κi θ₀ ξ₀ e (t + 1)) =
      nupiUpdateRatio ν κp κi (nupiXi ν ξ₀ e t) (e (t + 1)) := by
  have hnum :
      nupiTheta ν κp κi θ₀ ξ₀ e (t + 2) - nupiTheta ν κp κi θ₀ ξ₀ e (t + 1) =
        κi * e (t + 1) + κp * (1 - ν) * (e (t + 1) - nupiXi ν ξ₀ e t) := by
    rw [nupiTheta_succ_succ]
    simp only [smul_eq_mul]
    ring
  have hden :
      nupiTheta 0 0 κi θ₀ ξ₀ e (t + 2) - nupiTheta 0 0 κi θ₀ ξ₀ e (t + 1) =
        κi * e (t + 1) := by
    rw [nupiTheta_succ_succ]
    simp only [smul_eq_mul]
    ring
  rw [hnum, hden, nupiUpdateRatio_apply]

end RatioDefinitions

/-! ### 2. Algebraic Identities, Bounds, and Boundary Crossings -/

section AlgebraicIdentities

/-- Additive expansion of `nupiUpdateRatio`:
$\frac{\Delta \nu\mathrm{PI}}{\Delta \mathrm{GA}} =
1 + \frac{\kappa_p (1 - \nu)}{\kappa_i} - \frac{\kappa_p (1 - \nu)}{\kappa_i}\frac{\xi}{e}$. -/
theorem nupiUpdateRatio_eq_one_add {ν κp κi : ℝ} (hκi : κi ≠ 0) (ξ : ℝ) {e : ℝ} (he : e ≠ 0) :
    nupiUpdateRatio ν κp κi ξ e =
      1 + κp * (1 - ν) / κi - (κp * (1 - ν) / κi) * (ξ / e) := by
  rw [nupiUpdateRatio_apply]
  field_simp [hκi, he]
  ring

/-- Expression for `1 - nupiPsi ν κp κi` when `κi + κp * (1 - ν) ≠ 0`. -/
theorem one_sub_nupiPsi {ν κp κi : ℝ} (hsum : κi + κp * (1 - ν) ≠ 0) :
    1 - nupiPsi ν κp κi = κi / (κi + κp * (1 - ν)) := by
  rw [nupiPsi_apply]
  field_simp [hsum]
  ring

/-- Expression for the horizontal asymptote `1 / (1 - nupiPsi ν κp κi)`. -/
theorem inv_one_sub_nupiPsi {ν κp κi : ℝ} (hκi : κi ≠ 0) (hsum : κi + κp * (1 - ν) ≠ 0) :
    1 / (1 - nupiPsi ν κp κi) = 1 + κp * (1 - ν) / κi := by
  rw [one_sub_nupiPsi hsum]
  field_simp [hκi, hsum]

/-- Expression for `nupiPsi ν κp κi / (1 - nupiPsi ν κp κi)`. -/
theorem nupiPsi_div_one_sub_nupiPsi {ν κp κi : ℝ} (hκi : κi ≠ 0)
    (hsum : κi + κp * (1 - ν) ≠ 0) :
    nupiPsi ν κp κi / (1 - nupiPsi ν κp κi) = κp * (1 - ν) / κi := by
  rw [one_sub_nupiPsi hsum, nupiPsi_apply]
  field_simp [hκi, hsum]

/-- Hyperbolic parameterization of `nupiUpdateRatio` in terms of `ψ = nupiPsi ν κp κi`:
$\frac{\Delta \nu\mathrm{PI}}{\Delta \mathrm{GA}} =
\frac{1}{1 - \psi}\left(1 - \frac{\psi \xi}{e}\right)$. -/
theorem nupiUpdateRatio_eq_psi {ν κp κi : ℝ} (hκi : κi ≠ 0) (ξ : ℝ) {e : ℝ} (he : e ≠ 0)
    (hsum : κi + κp * (1 - ν) ≠ 0) :
    nupiUpdateRatio ν κp κi ξ e =
      (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi * ξ / e) := by
  have h1ψ : 1 - nupiPsi ν κp κi ≠ 0 := by
    rw [one_sub_nupiPsi hsum]
    exact div_ne_zero hκi hsum
  rw [nupiUpdateRatio_eq_one_add hκi ξ he, inv_one_sub_nupiPsi hκi hsum,
    ← nupiPsi_div_one_sub_nupiPsi hκi hsum]
  field_simp [h1ψ, he]
  ring

/-- Whenever `0 ≤ κp`, `ν ≤ 1`, and `0 < κi`, the threshold parameter satisfies `ψ ∈ [0, 1]`. -/
theorem nupiPsi_mem_Icc {ν κp κi : ℝ} (hκp : 0 ≤ κp) (hν : ν ≤ 1) (hκi : 0 < κi) :
    nupiPsi ν κp κi ∈ Icc 0 1 := by
  rw [nupiPsi_apply, mem_Icc]
  have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν
  have hnum : 0 ≤ κp * (1 - ν) := mul_nonneg hκp h1ν
  have hden : 0 < κi + κp * (1 - ν) := by linarith
  refine ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr ?_⟩
  linarith

/-- Whenever `0 < κp`, `ν < 1`, and `0 < κi`, the threshold parameter lies strictly in `(0, 1)`. -/
theorem nupiPsi_mem_Ioo {ν κp κi : ℝ} (hκp : 0 < κp) (hν : ν < 1) (hκi : 0 < κi) :
    nupiPsi ν κp κi ∈ Ioo 0 1 := by
  rw [nupiPsi_apply, mem_Ioo]
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν
  have hnum : 0 < κp * (1 - ν) := mul_pos hκp h1ν
  have hden : 0 < κi + κp * (1 - ν) := by linarith
  refine ⟨div_pos hnum hden, (div_lt_one hden).mpr ?_⟩
  linarith

/-- At `e = ξ` (`κi ≠ 0`, `ξ ≠ 0`), the relative update ratio equals `1`. -/
theorem nupiUpdateRatio_at_xi {ν κp κi ξ : ℝ} (hκi : κi ≠ 0) (hξ : ξ ≠ 0) :
    nupiUpdateRatio ν κp κi ξ ξ = 1 := by
  rw [nupiUpdateRatio_apply, sub_self, mul_zero, add_zero]
  exact div_self (mul_ne_zero hκi hξ)

/-- At `e = ψ * ξ`, the relative update ratio vanishes. -/
theorem nupiUpdateRatio_at_psi_xi {ν κp κi ξ : ℝ} (hκi : κi ≠ 0)
    (hψ : nupiPsi ν κp κi ≠ 0) (hξ : ξ ≠ 0) (hsum : κi + κp * (1 - ν) ≠ 0) :
    nupiUpdateRatio ν κp κi ξ (nupiPsi ν κp κi * ξ) = 0 := by
  have he : nupiPsi ν κp κi * ξ ≠ 0 := mul_ne_zero hψ hξ
  rw [nupiUpdateRatio_eq_psi hκi ξ he hsum]
  have hdiv : nupiPsi ν κp κi * ξ / (nupiPsi ν κp κi * ξ) = 1 := div_self he
  rw [hdiv, sub_self, mul_zero]

end AlgebraicIdentities

/-! ### 3. Case I (`0 < ψ < 1`, `ξ > 0`) and Negative Polyak Momentum -/

section CaseOne

/-- **Case I, Mode A (right region `e > ξ`)**: when `0 < ψ < 1` and `ξ > 0`, a worsening
constraint violation `ξ < e` yields `1 < ratio < 1 / (1 - ψ)`. -/
theorem nupiUpdateRatio_case1_modeA_right {ν κp κi ξ e : ℝ}
    (hψ0 : 0 < nupiPsi ν κp κi) (hψ1 : nupiPsi ν κp κi < 1)
    (hξ : 0 < ξ) (hκi : 0 < κi) (hsum : κi + κp * (1 - ν) ≠ 0) (he : ξ < e) :
    1 < nupiUpdateRatio ν κp κi ξ e ∧
      nupiUpdateRatio ν κp κi ξ e < 1 / (1 - nupiPsi ν κp κi) := by
  have he0 : 0 < e := hξ.trans he
  have h1ψ : 0 < 1 - nupiPsi ν κp κi := sub_pos.mpr hψ1
  have hinv : 0 < 1 / (1 - nupiPsi ν κp κi) := one_div_pos.mpr h1ψ
  have hqe0 : 0 < ξ / e := div_pos hξ he0
  have hqe1 : ξ / e < 1 := (div_lt_one he0).mpr he
  rw [nupiUpdateRatio_eq_psi hκi.ne' ξ he0.ne' hsum]
  refine ⟨?_, ?_⟩
  · have hmul : nupiPsi ν κp κi * ξ / e < nupiPsi ν κp κi := by
      rw [mul_div_assoc]
      nlinarith
    have h1 : 1 - nupiPsi ν κp κi < 1 - nupiPsi ν κp κi * ξ / e := by linarith
    calc (1 : ℝ) = (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi) := by
          field_simp [h1ψ.ne']
      _ < (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi * ξ / e) :=
          mul_lt_mul_of_pos_left h1 hinv
  · have hmul : 0 < nupiPsi ν κp κi * ξ / e := by
      rw [mul_div_assoc]
      exact mul_pos hψ0 hqe0
    have h2 : 1 - nupiPsi ν κp κi * ξ / e < 1 := by linarith
    calc (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi * ξ / e)
        < (1 / (1 - nupiPsi ν κp κi)) * 1 := mul_lt_mul_of_pos_left h2 hinv
      _ = 1 / (1 - nupiPsi ν κp κi) := mul_one _

/-- **Case I, Mode A (left region `e < 0`)**: when `0 < ψ < 1` and `ξ > 0`, a strictly satisfied
constraint `e < 0` yields `1 / (1 - ψ) < ratio`. -/
theorem nupiUpdateRatio_case1_modeA_left {ν κp κi ξ e : ℝ}
    (hψ0 : 0 < nupiPsi ν κp κi) (hψ1 : nupiPsi ν κp κi < 1)
    (hξ : 0 < ξ) (hκi : 0 < κi) (hsum : κi + κp * (1 - ν) ≠ 0) (he : e < 0) :
    1 / (1 - nupiPsi ν κp κi) < nupiUpdateRatio ν κp κi ξ e := by
  have h1ψ : 0 < 1 - nupiPsi ν κp κi := sub_pos.mpr hψ1
  have hinv : 0 < 1 / (1 - nupiPsi ν κp κi) := one_div_pos.mpr h1ψ
  have hqe : ξ / e < 0 := div_neg_of_pos_of_neg hξ he
  have hmul : nupiPsi ν κp κi * ξ / e < 0 := by
    rw [mul_div_assoc]
    exact mul_neg_of_pos_of_neg hψ0 hqe
  rw [nupiUpdateRatio_eq_psi hκi.ne' ξ he.ne hsum]
  calc 1 / (1 - nupiPsi ν κp κi) = (1 / (1 - nupiPsi ν κp κi)) * 1 := (mul_one _).symm
    _ < (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi * ξ / e) :=
        mul_lt_mul_of_pos_left (by linarith) hinv

/-- **Case I, Mode B (`ψ * ξ < e < ξ`)**: moderate improvement toward feasibility produces a
damped positive update `0 < ratio < 1`. -/
theorem nupiUpdateRatio_case1_modeB {ν κp κi ξ e : ℝ}
    (hψ0 : 0 < nupiPsi ν κp κi) (hψ1 : nupiPsi ν κp κi < 1)
    (hξ : 0 < ξ) (hκi : 0 < κi) (hsum : κi + κp * (1 - ν) ≠ 0)
    (helo : nupiPsi ν κp κi * ξ < e) (hehi : e < ξ) :
    0 < nupiUpdateRatio ν κp κi ξ e ∧ nupiUpdateRatio ν κp κi ξ e < 1 := by
  have he0 : 0 < e := (mul_pos hψ0 hξ).trans helo
  have h1ψ : 0 < 1 - nupiPsi ν κp κi := sub_pos.mpr hψ1
  have hinv : 0 < 1 / (1 - nupiPsi ν κp κi) := one_div_pos.mpr h1ψ
  rw [nupiUpdateRatio_eq_psi hκi.ne' ξ he0.ne' hsum]
  refine ⟨?_, ?_⟩
  · have hlt1 : nupiPsi ν κp κi * ξ / e < 1 := (div_lt_one he0).mpr helo
    exact mul_pos hinv (sub_pos.mpr hlt1)
  · have hgt1 : 1 < ξ / e := (one_lt_div he0).mpr hehi
    have hmul : nupiPsi ν κp κi < nupiPsi ν κp κi * ξ / e := by
      rw [mul_div_assoc]
      nlinarith
    have hsub : 1 - nupiPsi ν κp κi * ξ / e < 1 - nupiPsi ν κp κi := by linarith
    calc (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi * ξ / e)
        < (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi) :=
          mul_lt_mul_of_pos_left hsub hinv
      _ = 1 := by field_simp [h1ψ.ne']

/-- **Case I, Mode C (`0 < e < ψ * ξ`)**: strong progress toward feasibility despite positive
violation causes `νPI` to proactively decrease the multiplier (`ratio < 0`). -/
theorem nupiUpdateRatio_case1_modeC {ν κp κi ξ e : ℝ}
    (hψ1 : nupiPsi ν κp κi < 1) (hκi : 0 < κi) (hsum : κi + κp * (1 - ν) ≠ 0)
    (he0 : 0 < e) (hehi : e < nupiPsi ν κp κi * ξ) :
    nupiUpdateRatio ν κp κi ξ e < 0 := by
  have h1ψ : 0 < 1 - nupiPsi ν κp κi := sub_pos.mpr hψ1
  have hinv : 0 < 1 / (1 - nupiPsi ν κp κi) := one_div_pos.mpr h1ψ
  have hgt1 : 1 < nupiPsi ν κp κi * ξ / e := (one_lt_div he0).mpr hehi
  rw [nupiUpdateRatio_eq_psi hκi.ne' ξ he0.ne' hsum]
  exact mul_neg_of_pos_of_neg hinv (sub_neg.mpr hgt1)

/-- Exact formula for `nupiPsi` under the Polyak heavy-ball embedding
`ν = β`, `κp = umNuPIKp α β 0`, `κi = umNuPIKi α β`: `ψ = -β / (1 - β)`. -/
theorem nupiPsi_polyak {α β : ℝ} (hβ : β ≠ 1) (hα : α ≠ 0) :
    nupiPsi β (umNuPIKp α β 0) (umNuPIKi α β) = -β / (1 - β) := by
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hden : umNuPIKi α β + umNuPIKp α β 0 * (1 - β) = α := by
    rw [umNuPIKi_apply, umNuPIKp_polyak]
    field_simp [h1b]
    ring
  rw [nupiPsi_apply, hden, umNuPIKp_polyak]
  field_simp [h1b, hα]

/-- Negative Polyak momentum `β ∈ (-1, 0)` with `α ≠ 0` places `ψ = -β / (1 - β)` inside `(0, 1)`
(Case I). -/
theorem nupiPsi_polyak_mem_Ioo_of_neg {α β : ℝ} (hα : α ≠ 0) (hβlo : -1 < β) (hβhi : β < 0) :
    nupiPsi β (umNuPIKp α β 0) (umNuPIKi α β) ∈ Ioo 0 1 := by
  have hβ1 : β ≠ 1 := by linarith
  rw [nupiPsi_polyak hβ1 hα, mem_Ioo]
  have h1b : 0 < 1 - β := by linarith
  refine ⟨div_pos (by linarith) h1b, (div_lt_one h1b).mpr (by linarith)⟩

/-- Positive Polyak momentum `β ∈ (0, 1)` with `α ≠ 0` yields `ψ = -β / (1 - β) < 0`
(Case II). -/
theorem nupiPsi_polyak_neg_of_pos {α β : ℝ} (hα : α ≠ 0) (hβ0 : 0 < β) (hβ1 : β < 1) :
    nupiPsi β (umNuPIKp α β 0) (umNuPIKi α β) < 0 := by
  rw [nupiPsi_polyak hβ1.ne hα]
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

end CaseOne

/-! ### 4. Case II (`ψ < 0`, `ξ > 0`) and Positive Polyak Momentum -/

section CaseTwo

/-- When `ψ < 0`, the horizontal asymptote satisfies `0 < 1 / (1 - ψ) < 1`. -/
theorem inv_one_sub_nupiPsi_mem_Ioo_of_neg {ν κp κi : ℝ} (hψ : nupiPsi ν κp κi < 0) :
    1 / (1 - nupiPsi ν κp κi) ∈ Ioo 0 1 := by
  have h1ψ : 1 < 1 - nupiPsi ν κp κi := by linarith
  have hpos : 0 < 1 - nupiPsi ν κp κi := by linarith
  exact ⟨one_div_pos.mpr hpos, (one_div_lt hpos zero_lt_one).mpr (by simpa using h1ψ)⟩

/-- **Case II, Mode A (`0 < e < ξ`)**: when `ψ < 0` and `ξ > 0`, reducing infeasibility produces
an eager update `1 < ratio` that amplifies the multiplier more strongly than gradient ascent. -/
theorem nupiUpdateRatio_case2_modeA {ν κp κi ξ e : ℝ}
    (hψ : nupiPsi ν κp κi < 0) (hκi : 0 < κi) (hsum : κi + κp * (1 - ν) ≠ 0)
    (he0 : 0 < e) (hehi : e < ξ) :
    1 < nupiUpdateRatio ν κp κi ξ e := by
  have h1ψ : 0 < 1 - nupiPsi ν κp κi := by linarith
  have hinv : 0 < 1 / (1 - nupiPsi ν κp κi) := one_div_pos.mpr h1ψ
  have hgt1 : 1 < ξ / e := (one_lt_div he0).mpr hehi
  have hmul : nupiPsi ν κp κi * ξ / e < nupiPsi ν κp κi := by
    rw [mul_div_assoc]
    nlinarith
  have hsub : 1 - nupiPsi ν κp κi < 1 - nupiPsi ν κp κi * ξ / e := by linarith
  rw [nupiUpdateRatio_eq_psi hκi.ne' ξ he0.ne' hsum]
  calc (1 : ℝ) = (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi) := by
        field_simp [h1ψ.ne']
    _ < (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi * ξ / e) :=
        mul_lt_mul_of_pos_left hsub hinv

/-- **Case II, Mode B (right branch `ξ < e`)**: increasing infeasibility yields a damped
update `1 / (1 - ψ) < ratio < 1`. -/
theorem nupiUpdateRatio_case2_modeB_right {ν κp κi ξ e : ℝ}
    (hψ : nupiPsi ν κp κi < 0) (hξ : 0 < ξ) (hκi : 0 < κi)
    (hsum : κi + κp * (1 - ν) ≠ 0) (he : ξ < e) :
    1 / (1 - nupiPsi ν κp κi) < nupiUpdateRatio ν κp κi ξ e ∧
      nupiUpdateRatio ν κp κi ξ e < 1 := by
  have he0 : 0 < e := hξ.trans he
  have h1ψ : 0 < 1 - nupiPsi ν κp κi := by linarith
  have hinv : 0 < 1 / (1 - nupiPsi ν κp κi) := one_div_pos.mpr h1ψ
  have hqe0 : 0 < ξ / e := div_pos hξ he0
  have hqe1 : ξ / e < 1 := (div_lt_one he0).mpr he
  rw [nupiUpdateRatio_eq_psi hκi.ne' ξ he0.ne' hsum]
  refine ⟨?_, ?_⟩
  · have hmul : nupiPsi ν κp κi * ξ / e < 0 := by
      rw [mul_div_assoc]
      exact mul_neg_of_neg_of_pos hψ hqe0
    calc 1 / (1 - nupiPsi ν κp κi) = (1 / (1 - nupiPsi ν κp κi)) * 1 := (mul_one _).symm
      _ < (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi * ξ / e) :=
          mul_lt_mul_of_pos_left (by linarith) hinv
  · have hmul : nupiPsi ν κp κi < nupiPsi ν κp κi * ξ / e := by
      rw [mul_div_assoc]
      nlinarith
    have hsub : 1 - nupiPsi ν κp κi * ξ / e < 1 - nupiPsi ν κp κi := by linarith
    calc (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi * ξ / e)
        < (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi) :=
          mul_lt_mul_of_pos_left hsub hinv
      _ = 1 := by field_simp [h1ψ.ne']

/-- **Case II, Mode B (left branch `e < ψ * ξ`)**: strongly feasible error `e < ψ * ξ < 0`
yields `0 < ratio < 1 / (1 - ψ)`. -/
theorem nupiUpdateRatio_case2_modeB_left {ν κp κi ξ e : ℝ}
    (hψ : nupiPsi ν κp κi < 0) (hξ : 0 < ξ) (hκi : 0 < κi)
    (hsum : κi + κp * (1 - ν) ≠ 0) (he : e < nupiPsi ν κp κi * ξ) :
    0 < nupiUpdateRatio ν κp κi ξ e ∧
      nupiUpdateRatio ν κp κi ξ e < 1 / (1 - nupiPsi ν κp κi) := by
  have hψξ : nupiPsi ν κp κi * ξ < 0 := mul_neg_of_neg_of_pos hψ hξ
  have he0 : e < 0 := he.trans hψξ
  have h1ψ : 0 < 1 - nupiPsi ν κp κi := by linarith
  have hinv : 0 < 1 / (1 - nupiPsi ν κp κi) := one_div_pos.mpr h1ψ
  have hlt1 : nupiPsi ν κp κi * ξ / e < 1 := (div_lt_one_of_neg he0).mpr he
  have hgt0 : 0 < nupiPsi ν κp κi * ξ / e := by
    rw [mul_div_assoc]
    exact mul_pos_of_neg_of_neg hψ (div_neg_of_pos_of_neg hξ he0)
  rw [nupiUpdateRatio_eq_psi hκi.ne' ξ he0.ne hsum]
  refine ⟨mul_pos hinv (sub_pos.mpr hlt1), ?_⟩
  calc (1 / (1 - nupiPsi ν κp κi)) * (1 - nupiPsi ν κp κi * ξ / e)
      < (1 / (1 - nupiPsi ν κp κi)) * 1 := mul_lt_mul_of_pos_left (by linarith) hinv
    _ = 1 / (1 - nupiPsi ν κp κi) := mul_one _

/-- **Case II, Mode B (`ξ < e ∨ e < ψ * ξ`)**: both outer regions produce frictioned updates
`0 < ratio < 1` of the same sign as gradient ascent but smaller magnitude. -/
theorem nupiUpdateRatio_case2_modeB {ν κp κi ξ e : ℝ}
    (hψ : nupiPsi ν κp κi < 0) (hξ : 0 < ξ) (hκi : 0 < κi)
    (hsum : κi + κp * (1 - ν) ≠ 0) (he : ξ < e ∨ e < nupiPsi ν κp κi * ξ) :
    0 < nupiUpdateRatio ν κp κi ξ e ∧ nupiUpdateRatio ν κp κi ξ e < 1 := by
  have hasymp := inv_one_sub_nupiPsi_mem_Ioo_of_neg hψ
  rcases he with her | hel
  · obtain ⟨hlo, hhi⟩ := nupiUpdateRatio_case2_modeB_right hψ hξ hκi hsum her
    exact ⟨hasymp.1.trans hlo, hhi⟩
  · obtain ⟨hlo, hhi⟩ := nupiUpdateRatio_case2_modeB_left hψ hξ hκi hsum hel
    exact ⟨hlo, hhi.trans hasymp.2⟩

/-- **Case II, Mode C (`ψ * ξ < e < 0`)**: when the primal iterate is feasible (`e < 0`) but
close to the boundary, positive momentum opposes gradient ascent (`ratio < 0`), increasing the
multiplier instead of decreasing it. -/
theorem nupiUpdateRatio_case2_modeC {ν κp κi ξ e : ℝ}
    (hψ : nupiPsi ν κp κi < 0) (hκi : 0 < κi) (hsum : κi + κp * (1 - ν) ≠ 0)
    (helo : nupiPsi ν κp κi * ξ < e) (he0 : e < 0) :
    nupiUpdateRatio ν κp κi ξ e < 0 := by
  have h1ψ : 0 < 1 - nupiPsi ν κp κi := by linarith
  have hinv : 0 < 1 / (1 - nupiPsi ν κp κi) := one_div_pos.mpr h1ψ
  have hgt1 : 1 < nupiPsi ν κp κi * ξ / e := (one_lt_div_of_neg he0).mpr helo
  rw [nupiUpdateRatio_eq_psi hκi.ne' ξ he0.ne hsum]
  exact mul_neg_of_pos_of_neg hinv (sub_neg.mpr hgt1)

end CaseTwo

/-! ### 5. Limit as `κp → 0` and Strict Monotonicity in `κp ≥ 0` -/

section KpAblation

/-- As `κp → 0` (for `κi ≠ 0`, `e ≠ 0`), `nupiUpdateRatio ν κp κi ξ e` converges to `1`,
recovering gradient ascent. -/
theorem tendsto_nupiUpdateRatio_kp_zero (ν : ℝ) {κi : ℝ} (hκi : κi ≠ 0) (ξ : ℝ)
    {e : ℝ} (he : e ≠ 0) :
    Tendsto (fun κp ↦ nupiUpdateRatio ν κp κi ξ e) (𝓝 0) (𝓝 1) := by
  have heq : (fun κp ↦ nupiUpdateRatio ν κp κi ξ e) =
      fun κp ↦ 1 + κp * (1 - ν) / κi - (κp * (1 - ν) / κi) * (ξ / e) := by
    funext κp
    exact nupiUpdateRatio_eq_one_add hκi ξ he
  rw [heq]
  have hcont : Continuous fun κp : ℝ ↦
      1 + κp * (1 - ν) / κi - (κp * (1 - ν) / κi) * (ξ / e) := by
    fun_prop
  simpa using hcont.tendsto 0

/-- For `ν < 1` and `0 < κi`, `ψ(κp) = κp (1 - ν) / (κi + κp (1 - ν))` is strictly increasing
on `[0, ∞)`. -/
theorem nupiPsi_strictMono_kp {ν κi : ℝ} (hν : ν < 1) (hκi : 0 < κi) :
    StrictMonoOn (fun κp ↦ nupiPsi ν κp κi) (Ici 0) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  dsimp only
  rw [nupiPsi_apply, nupiPsi_apply]
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν
  have hda : 0 < κi + a * (1 - ν) := by nlinarith
  have hdb : 0 < κi + b * (1 - ν) := by nlinarith
  rw [div_lt_div_iff₀ hda hdb]
  nlinarith [mul_pos (mul_pos (sub_pos.mpr hab) h1ν) hκi]

/-- For `ν < 1`, `0 < κi`, and `0 < ξ`, the width `ψ(κp) * ξ` of the optimistic Mode C interval
`[0, ψ(κp) * ξ]` is strictly increasing in `κp ≥ 0`. -/
theorem nupiPsi_mul_xi_strictMono_kp {ν κi ξ : ℝ} (hν : ν < 1) (hκi : 0 < κi) (hξ : 0 < ξ) :
    StrictMonoOn (fun κp ↦ nupiPsi ν κp κi * ξ) (Ici 0) :=
  fun _ ha _ hb hab ↦ mul_lt_mul_of_pos_right (nupiPsi_strictMono_kp hν hκi ha hb hab) hξ

/-- For `ν < 1` and `0 < κi`, the upper horizontal asymptote `1 / (1 - ψ(κp))` is strictly
increasing in `κp ≥ 0`. -/
theorem one_div_one_sub_nupiPsi_strictMono_kp {ν κi : ℝ} (hν : ν < 1) (hκi : 0 < κi) :
    StrictMonoOn (fun κp ↦ 1 / (1 - nupiPsi ν κp κi)) (Ici 0) := by
  intro a ha b hb hab
  have ha1 : nupiPsi ν a κi < 1 := (nupiPsi_mem_Icc ha hν.le hκi).2.lt_of_ne (by
    rw [nupiPsi_apply, ne_eq, div_eq_one_iff_eq (by have := mem_Ici.mp ha; nlinarith)]
    linarith)
  have hb1 : nupiPsi ν b κi < 1 := (nupiPsi_mem_Icc hb hν.le hκi).2.lt_of_ne (by
    rw [nupiPsi_apply, ne_eq, div_eq_one_iff_eq (by have := mem_Ici.mp hb; nlinarith)]
    linarith)
  have hlt := nupiPsi_strictMono_kp hν hκi ha hb hab
  exact one_div_lt_one_div_of_lt (sub_pos.mpr hb1) (by linarith)

end KpAblation

/-! ### 6. Concrete Numerical Witnesses (`fig:nupi_one_over_x`, `fig:nupi_one_over_x_appx`,
`fig:nupi_one_over_x_kp_appx`) -/

section FigureWitnesses

/-- Concrete witness for standard PI (`ν = 0, κp = 1, κi = 1`, `fig:nupi_one_over_x` left and
`fig:nupi_one_over_x_appx` middle): `ψ = 1/2`, asymptote `2`, and sample ratios in Modes A, B,
and C at `ξ = 1`. -/
theorem witness_pi_standard :
    nupiPsi 0 1 1 = 1 / 2 ∧
    1 / (1 - nupiPsi 0 1 1) = 2 ∧
    nupiUpdateRatio 0 1 1 1 (-1) = 3 ∧
    nupiUpdateRatio 0 1 1 1 (1 / 4) = -2 ∧
    nupiUpdateRatio 0 1 1 1 (3 / 4) = 2 / 3 ∧
    nupiUpdateRatio 0 1 1 1 2 = 3 / 2 := by
  simp only [nupiPsi_apply, nupiUpdateRatio_apply]
  norm_num

/-- Concrete witness for negative Polyak momentum `β = -0.4 = -2/5` (`fig:nupi_one_over_x_appx`
left): for any `α ≠ 0`, `ψ = 2/7 ∈ (0, 1)` and the horizontal asymptote is `7/5`. -/
theorem witness_polyak_neg_four_tenths {α : ℝ} (hα : α ≠ 0) :
    nupiPsi (-(2 / 5)) (umNuPIKp α (-(2 / 5)) 0) (umNuPIKi α (-(2 / 5))) = 2 / 7 ∧
    1 / (1 - nupiPsi (-(2 / 5)) (umNuPIKp α (-(2 / 5)) 0) (umNuPIKi α (-(2 / 5)))) = 7 / 5 := by
  rw [nupiPsi_polyak (by norm_num) hα]
  norm_num

/-- Concrete witness for positive Polyak momentum `β = 0.3 = 3/10` (`fig:nupi_one_over_x` right
and `fig:nupi_one_over_x_appx` right): for any `α ≠ 0`, `ψ = -3/7 < 0` and the horizontal
asymptote is `7/10`. -/
theorem witness_polyak_pos_three_tenths {α : ℝ} (hα : α ≠ 0) :
    nupiPsi (3 / 10) (umNuPIKp α (3 / 10) 0) (umNuPIKi α (3 / 10)) = -(3 / 7) ∧
    1 / (1 - nupiPsi (3 / 10) (umNuPIKp α (3 / 10) 0) (umNuPIKi α (3 / 10))) = 7 / 10 := by
  rw [nupiPsi_polyak (by norm_num) hα]
  norm_num

/-- Concrete witness for the `κp ∈ {0.2, 0.7, 1.3}` ablation at `ν = 0, κi = 1`
(`fig:nupi_one_over_x_kp_appx`): exact thresholds `ψ ∈ {1/6, 7/17, 13/23}` and strictly
increasing Mode C widths and upper asymptotes `{6/5, 17/10, 23/10}`. -/
theorem witness_kp_ablation :
    nupiPsi 0 (1 / 5) 1 = 1 / 6 ∧
    nupiPsi 0 (7 / 10) 1 = 7 / 17 ∧
    nupiPsi 0 (13 / 10) 1 = 13 / 23 ∧
    nupiPsi 0 (1 / 5) 1 < nupiPsi 0 (7 / 10) 1 ∧
    nupiPsi 0 (7 / 10) 1 < nupiPsi 0 (13 / 10) 1 ∧
    1 / (1 - nupiPsi 0 (1 / 5) 1) = 6 / 5 ∧
    1 / (1 - nupiPsi 0 (7 / 10) 1) = 17 / 10 ∧
    1 / (1 - nupiPsi 0 (13 / 10) 1) = 23 / 10 := by
  simp only [nupiPsi_apply]
  norm_num

end FigureWitnesses

end Papers.arxiv_2406_04558
