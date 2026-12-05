module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Mo, He Wang, "The distributed
   biased min-consensus protocol revisited: pre-specified finite time control strategies and
   small-gain based analysis", arXiv:2405.08599 (v1), https://arxiv.org/abs/2405.08599. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2405_08599.ParentLayers

import PaperLib.Analysis.Real.ExtremaDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pre-Specified Finite Time Scaling, Gain, Decay Lemma, and ODE Flow

This module formalizes the scaling function $\rho(t)$, the pre-specified finite time (PT)
feedback gain $\bar{\eta}(t)$, the scalar decay-factor ODE identity and comparison principle,
the left-limit convergence at the prescribed time $\bar{T}_s$, and local-to-interval existence
and uniqueness of solutions to the PT DBMC protocol on $[0, \bar{T}_s)$ from Section III.B and
the Appendix of Yuanqiu Mo and He Wang, *"The distributed biased
min-consensus protocol revisited: pre-specified finite time control strategies and small-gain
based analysis"* (`arXiv:2405.08599v1`).

## Main declarations

- `Papers.arxiv_2405_08599.ptRho`, `Papers.arxiv_2405_08599.hasDerivAt_ptRho`,
  `Papers.arxiv_2405_08599.deriv_ptRho_div_ptRho`: time-varying scaling function $\rho(t)$
  Eq. (26) and its derivative identity on $(-\infty, \bar{T}_s)$.
- `Papers.arxiv_2405_08599.ptGain`, `Papers.arxiv_2405_08599.ptGain_eq_of_mem_Ico`,
  `continuousOn_ptGain_Ico`: PT feedback gain $\bar{\eta}(t)$ Eq. (25), positivity, and
  continuity on $[0, \bar{T}_s)$.
- `Papers.arxiv_2405_08599.ptDecayFactor`, `Papers.arxiv_2405_08599.hasDerivAt_ptDecayFactor`,
  `Papers.arxiv_2405_08599.eq_ptDecayFactor_mul_of_hasDerivWithinAt`,
  `Papers.arxiv_2405_08599.eq_ptDecayFactor_mul_of_hasDerivWithinAt_Ico`,
  `Papers.arxiv_2405_08599.le_ptDecayFactor_add_of_hasDerivWithinAt`,
  `Papers.arxiv_2405_08599.tendsto_ptDecayFactor_nhdsLT`: Lemma 6,
  Eq. (27), the affine differential comparison bound, and the left-limit
  corollary Eq. (28).
- `Papers.arxiv_2405_08599.ptSol`, `Papers.arxiv_2405_08599.ptSol_eq_nonautFlow_of_mem_Icc`,
  `Papers.arxiv_2405_08599.continuousOn_ptSol_Ico`,
  `Papers.arxiv_2405_08599.hasDerivWithinAt_ptSol_Ico`,
  `Papers.arxiv_2405_08599.hasDerivAt_ptSol_Ioo`,
  `Papers.arxiv_2405_08599.eq_ptSol_of_hasDerivWithinAt_Ico`: canonical solution of the PT
  DBMC ODE Eq. (24) on $[0, \bar{T}_s)$, with continuity,
  differentiability, and uniqueness.

## Source correspondence

Corresponds to `manuscript.tex`:
- Pre-specified finite time DBMC ODE Eq. (24): lines 605–611.
- Time-varying PT gain $\bar{\eta}(t)$ Eq. (25): lines 613–619.
- Scaling function $\rho(t)$ Eq. (26): lines 621–625.
- Lemma 6, Eq. (27), and Eq. (28): lines 632–643,
  990–1003.
-/

public section

namespace Papers.arxiv_2405_08599

open Filter Set
open scoped Topology

section ScalingAndGain

/-- Scaling function $\rho(t) = \bar{T}_s^{1+h} / (\bar{T}_s - t)^{1+h}$ for the
pre-specified finite time control strategy, Eq. (26). -/
noncomputable def ptRho (Tbar_s : ℝ) (h : ℕ) (t : ℝ) : ℝ :=
  Tbar_s ^ (1 + h) / (Tbar_s - t) ^ (1 + h)

lemma ptRho_def (Tbar_s : ℝ) (h : ℕ) (t : ℝ) :
    ptRho Tbar_s h t = Tbar_s ^ (1 + h) / (Tbar_s - t) ^ (1 + h) := by rfl

/-- At `t = 0`, the scaling function equals `1` whenever `Tbar_s ≠ 0`. -/
@[simp]
theorem ptRho_zero {Tbar_s : ℝ} (h : ℕ) (hT : Tbar_s ≠ 0) : ptRho Tbar_s h 0 = 1 := by
  rw [ptRho_def, sub_zero, div_self (pow_ne_zero (1 + h) hT)]

/-- For `0 < Tbar_s` and `t < Tbar_s`, `ptRho Tbar_s h t` is strictly positive. -/
theorem ptRho_pos {Tbar_s : ℝ} (h : ℕ) {t : ℝ} (hT : 0 < Tbar_s) (ht : t < Tbar_s) :
    0 < ptRho Tbar_s h t := by
  rw [ptRho_def]
  exact div_pos (pow_pos hT (1 + h)) (pow_pos (sub_pos.mpr ht) (1 + h))

/-- For `t ∈ Set.Ico 0 Tbar_s`, `ptRho Tbar_s h t ≥ 1`. -/
theorem one_le_ptRho {Tbar_s : ℝ} (h : ℕ) {t : ℝ} (ht : t ∈ Set.Ico 0 Tbar_s) :
    1 ≤ ptRho Tbar_s h t := by
  rw [ptRho_def]
  have hsub : 0 < Tbar_s - t := sub_pos.mpr ht.2
  have hle : Tbar_s - t ≤ Tbar_s := sub_le_self Tbar_s ht.1
  have hpow_pos : 0 < (Tbar_s - t) ^ (1 + h) := pow_pos hsub (1 + h)
  have hpow_le : (Tbar_s - t) ^ (1 + h) ≤ Tbar_s ^ (1 + h) := by gcongr
  exact (one_le_div hpow_pos).mpr hpow_le

/-- Derivative of `ptRho Tbar_s h` at any `t < Tbar_s`. -/
theorem hasDerivAt_ptRho (Tbar_s : ℝ) (h : ℕ) {t : ℝ} (ht : t < Tbar_s) :
    HasDerivAt (ptRho Tbar_s h) ((1 + h : ℝ) * Tbar_s ^ (1 + h) / (Tbar_s - t) ^ (2 + h)) t := by
  have hsub : Tbar_s - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hden_ne : (Tbar_s - t) ^ (1 + h) ≠ 0 := pow_ne_zero (1 + h) hsub
  have hline : HasDerivAt (fun s : ℝ ↦ Tbar_s - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub Tbar_s
  have hden : HasDerivAt (fun s : ℝ ↦ (Tbar_s - s) ^ (1 + h))
      (((1 + h : ℕ) : ℝ) * (Tbar_s - t) ^ h * (-1)) t := by
    simpa [Nat.add_sub_cancel_left] using hline.fun_pow (1 + h)
  have hinv := (hden.inv hden_ne).const_mul (Tbar_s ^ (1 + h))
  refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [Pi.inv_apply]
    rw [ptRho_def, div_eq_mul_inv])).congr_deriv ?_
  have hpow2 : (Tbar_s - t) ^ (2 + h) = (Tbar_s - t) ^ (1 + h) * (Tbar_s - t) := by
    rw [show 2 + h = (1 + h) + 1 by omega, pow_succ]
  have hsq : ((Tbar_s - t) ^ (1 + h)) ^ 2 = (Tbar_s - t) ^ (2 + h) * (Tbar_s - t) ^ h := by
    rw [hpow2, pow_succ, pow_one, mul_assoc, ← pow_add, ← pow_succ', ← pow_add]
    congr 1
    omega
  push_cast
  rw [hsq]
  field_simp [hsub, hden_ne]

/-- Logarithmic derivative identity
$\dot{\rho}(t) / \rho(t) = (1 + h) / (\bar{T}_s - t)$ for `Tbar_s ≠ 0` and `t < Tbar_s`. -/
theorem deriv_ptRho_div_ptRho {Tbar_s : ℝ} (h : ℕ) {t : ℝ} (hT : Tbar_s ≠ 0) (ht : t < Tbar_s) :
    deriv (ptRho Tbar_s h) t / ptRho Tbar_s h t = (1 + h : ℝ) / (Tbar_s - t) := by
  have hsub : Tbar_s - t ≠ 0 := (sub_pos.mpr ht).ne'
  rw [(hasDerivAt_ptRho Tbar_s h ht).deriv, ptRho_def]
  have hpow2 : (Tbar_s - t) ^ (2 + h) = (Tbar_s - t) ^ (1 + h) * (Tbar_s - t) := by
    rw [show 2 + h = (1 + h) + 1 by omega, pow_succ]
  rw [hpow2]
  field_simp [hT, hsub]

/-- Time-varying PT feedback gain $\bar{\eta}(t)$, Eq. (25):
$\gamma + 2 \dot{\rho}(t) / \rho(t)$ on $[0, \bar{T}_s)$ and $0$ outside $[0, \bar{T}_s)$.
Eq. (25) (line 617 of the manuscript) prints $t \ge T_s$ as a typographical variant for
$t \ge \bar{T}_s$. -/
noncomputable def ptGain (γ Tbar_s : ℝ) (h : ℕ) (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t < Tbar_s then γ + 2 * (deriv (ptRho Tbar_s h) t / ptRho Tbar_s h t) else 0

lemma ptGain_def (γ Tbar_s : ℝ) (h : ℕ) (t : ℝ) :
    ptGain γ Tbar_s h t =
      if 0 ≤ t ∧ t < Tbar_s then γ + 2 * (deriv (ptRho Tbar_s h) t / ptRho Tbar_s h t)
      else 0 := by rfl

/-- Explicit closed form of `ptGain` on `[0, Tbar_s)`. -/
theorem ptGain_eq_of_mem_Ico (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ico 0 Tbar_s) :
    ptGain γ Tbar_s h t = γ + 2 * ((1 + h : ℝ) / (Tbar_s - t)) := by
  have hT : Tbar_s ≠ 0 := (ht.1.trans_lt ht.2).ne'
  rw [ptGain_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨ht.1, ht.2⟩ hnot,
    deriv_ptRho_div_ptRho h hT ht.2]

/-- On `t ≥ Tbar_s`, `ptGain` vanishes identically. -/
@[simp]
theorem ptGain_eq_zero_of_le (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) {t : ℝ} (ht : Tbar_s ≤ t) :
    ptGain γ Tbar_s h t = 0 := by
  rw [ptGain_def, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem.2 (not_lt.mpr ht)]

/-- On `t < 0`, `ptGain` vanishes identically. -/
@[simp]
theorem ptGain_eq_zero_of_lt (γ Tbar_s : ℝ) (h : ℕ) {t : ℝ} (ht : t < 0) :
    ptGain γ Tbar_s h t = 0 := by
  rw [ptGain_def, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem.1 (not_le.mpr ht)]

/-- On `[0, Tbar_s)`, `ptGain` is strictly positive whenever `0 < γ`. -/
theorem ptGain_pos_of_mem_Ico {γ Tbar_s : ℝ} (h : ℕ) {t : ℝ} (hγ : 0 < γ)
    (ht : t ∈ Set.Ico 0 Tbar_s) :
    0 < ptGain γ Tbar_s h t := by
  rw [ptGain_eq_of_mem_Ico γ h ht]
  have hsub : 0 < Tbar_s - t := sub_pos.mpr ht.2
  positivity

/-- For `0 ≤ γ`, `ptGain` is nonnegative everywhere on `ℝ`. -/
theorem ptGain_nonneg {γ : ℝ} (Tbar_s : ℝ) (h : ℕ) (hγ : 0 ≤ γ) (t : ℝ) :
    0 ≤ ptGain γ Tbar_s h t := by
  by_cases ht : t ∈ Set.Ico 0 Tbar_s
  · rw [ptGain_eq_of_mem_Ico γ h ht]
    have hsub : 0 < Tbar_s - t := sub_pos.mpr ht.2
    positivity
  · have hnot : ¬ (0 ≤ t ∧ t < Tbar_s) := fun hmem ↦ ht hmem
    rw [ptGain_def, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot]

/-- `ptGain γ Tbar_s h` is continuous on `[0, Tbar_s)`. -/
theorem continuousOn_ptGain_Ico (γ Tbar_s : ℝ) (h : ℕ) :
    ContinuousOn (ptGain γ Tbar_s h) (Set.Ico 0 Tbar_s) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ γ + 2 * ((1 + h : ℝ) / (Tbar_s - t)))
      (Set.Ico 0 Tbar_s) := by
    refine continuousOn_const.add (continuousOn_const.mul (continuousOn_const.div ?_ ?_))
    · exact (continuous_const.sub continuous_id).continuousOn
    · intro t ht; exact (sub_pos.mpr ht.2).ne'
  exact hcont.congr (fun t ht ↦ ptGain_eq_of_mem_Ico γ h ht)

/-- For any `t₁ < Tbar_s`, `ptGain γ Tbar_s h` is continuous on `[0, t₁]`. -/
theorem continuousOn_ptGain_Icc (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) {t₁ : ℝ} (ht₁ : t₁ < Tbar_s) :
    ContinuousOn (ptGain γ Tbar_s h) (Set.Icc 0 t₁) :=
  (continuousOn_ptGain_Ico γ Tbar_s h).mono (Set.Icc_subset_Ico_right ht₁)

/-- Uniform upper bound on `|ptGain γ Tbar_s h t|` over `[0, t₁]` for `t₁ < Tbar_s`. -/
theorem abs_ptGain_le_of_mem_Icc (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) {t₁ t : ℝ}
    (ht₁ : t₁ < Tbar_s) (ht : t ∈ Set.Icc 0 t₁) :
    |ptGain γ Tbar_s h t| ≤ |γ| + 2 * ((1 + h : ℝ) / (Tbar_s - t₁)) := by
  have ht_ico : t ∈ Set.Ico 0 Tbar_s := ⟨ht.1, ht.2.trans_lt ht₁⟩
  rw [ptGain_eq_of_mem_Ico γ h ht_ico]
  have hsub₁ : 0 < Tbar_s - t₁ := sub_pos.mpr ht₁
  have hsub : 0 < Tbar_s - t := sub_pos.mpr ht_ico.2
  have hsub_le : Tbar_s - t₁ ≤ Tbar_s - t := sub_le_sub_left ht.2 Tbar_s
  have hdiv_le : (1 + h : ℝ) / (Tbar_s - t) ≤ (1 + h : ℝ) / (Tbar_s - t₁) :=
    div_le_div_of_nonneg_left (by positivity) hsub₁ hsub_le
  have habs2 : |2 * ((1 + h : ℝ) / (Tbar_s - t))| = 2 * ((1 + h : ℝ) / (Tbar_s - t)) :=
    abs_of_nonneg (by positivity)
  calc
    |γ + 2 * ((1 + h : ℝ) / (Tbar_s - t))|
      ≤ |γ| + |2 * ((1 + h : ℝ) / (Tbar_s - t))| := abs_add_le _ _
    _ = |γ| + 2 * ((1 + h : ℝ) / (Tbar_s - t)) := by rw [habs2]
    _ ≤ |γ| + 2 * ((1 + h : ℝ) / (Tbar_s - t₁)) := by gcongr

end ScalingAndGain

section DecayFactorAndLemma6

/-- Decay factor $\rho(t)^{-\alpha} e^{-\gamma t}$ appearing in Lemma 6,
Eq. (27). -/
noncomputable def ptDecayFactor (γ Tbar_s : ℝ) (h : ℕ) (α t : ℝ) : ℝ :=
  ptRho Tbar_s h t ^ (-α) * Real.exp (-γ * t)

lemma ptDecayFactor_def (γ Tbar_s : ℝ) (h : ℕ) (α t : ℝ) :
    ptDecayFactor γ Tbar_s h α t = ptRho Tbar_s h t ^ (-α) * Real.exp (-γ * t) := by rfl

/-- At `t = 0`, `ptDecayFactor γ Tbar_s h α 0 = 1` whenever `Tbar_s ≠ 0`. -/
@[simp]
theorem ptDecayFactor_zero (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) (α : ℝ) (hT : Tbar_s ≠ 0) :
    ptDecayFactor γ Tbar_s h α 0 = 1 := by
  simp [ptDecayFactor_def, hT]

/-- For `0 < Tbar_s` and `t < Tbar_s`, `ptDecayFactor γ Tbar_s h α t` is strictly positive. -/
theorem ptDecayFactor_pos (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) (α : ℝ) {t : ℝ}
    (hT : 0 < Tbar_s) (ht : t < Tbar_s) :
    0 < ptDecayFactor γ Tbar_s h α t := by
  rw [ptDecayFactor_def]
  exact mul_pos (Real.rpow_pos_of_pos (ptRho_pos h hT ht) (-α)) (Real.exp_pos (-γ * t))

/-- Explicit algebraic form of `ptDecayFactor` on `t < Tbar_s` when `0 < Tbar_s`:
`((Tbar_s - t) / Tbar_s) ^ ((1 + h : ℝ) * α) * Real.exp (-γ * t)`. -/
theorem ptDecayFactor_eq_div_rpow (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) (α : ℝ) {t : ℝ}
    (hT : 0 < Tbar_s) (ht : t < Tbar_s) :
    ptDecayFactor γ Tbar_s h α t =
      ((Tbar_s - t) / Tbar_s) ^ ((1 + h : ℝ) * α) * Real.exp (-γ * t) := by
  have hq : 0 < (Tbar_s - t) / Tbar_s := div_pos (sub_pos.mpr ht) hT
  have hrho : ptRho Tbar_s h t = ((Tbar_s - t) / Tbar_s) ^ (-(1 + h : ℝ)) := by
    rw [ptRho_def, Real.rpow_neg hq.le]
    have hnat : ((Tbar_s - t) / Tbar_s) ^ (1 + h : ℝ) = ((Tbar_s - t) / Tbar_s) ^ (1 + h) := by
      rw [show (1 + h : ℝ) = ((1 + h : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    rw [hnat, div_pow, inv_div]
  rw [ptDecayFactor_def, hrho, ← Real.rpow_mul hq.le, neg_mul_neg]

/-- Derivative of `ptDecayFactor γ Tbar_s h α` at any `t < Tbar_s` when `0 < Tbar_s`. -/
theorem hasDerivAt_ptDecayFactor (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) (α : ℝ) {t : ℝ}
    (hT : 0 < Tbar_s) (ht : t < Tbar_s) :
    HasDerivAt (ptDecayFactor γ Tbar_s h α)
      (-(γ + α * (deriv (ptRho Tbar_s h) t / ptRho Tbar_s h t)) *
        ptDecayFactor γ Tbar_s h α t) t := by
  have hp_pos : 0 < ptRho Tbar_s h t := ptRho_pos h hT ht
  have hp_ne : ptRho Tbar_s h t ≠ 0 := hp_pos.ne'
  have hr : HasDerivAt (ptRho Tbar_s h) (deriv (ptRho Tbar_s h) t) t := by
    rw [(hasDerivAt_ptRho Tbar_s h ht).deriv]
    exact hasDerivAt_ptRho Tbar_s h ht
  have hrpow : HasDerivAt (fun s ↦ ptRho Tbar_s h s ^ (-α))
      (deriv (ptRho Tbar_s h) t * (-α) * ptRho Tbar_s h t ^ (-α - 1)) t :=
    hr.rpow_const (Or.inl hp_ne)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ)).exp
  have hmul : HasDerivAt (fun s ↦ ptRho Tbar_s h s ^ (-α) * Real.exp (-γ * s))
      ((deriv (ptRho Tbar_s h) t * (-α) * ptRho Tbar_s h t ^ (-α - 1)) * Real.exp (-γ * t) +
        ptRho Tbar_s h t ^ (-α) * (-γ * Real.exp (-γ * t))) t := hrpow.mul hexp
  have hsub_pow : ptRho Tbar_s h t ^ (-α - 1) = ptRho Tbar_s h t ^ (-α) / ptRho Tbar_s h t := by
    rw [Real.rpow_sub hp_pos, Real.rpow_one]
  refine hmul.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (ptDecayFactor_def γ Tbar_s h α s).symm) |>.congr_deriv ?_
  rw [ptDecayFactor_def, hsub_pow]
  field_simp [hp_ne]
  ring

/-- Affine right-derivative comparison principle for the PT scaling differential operator on
`[t₀, t₁] ⊆ (-∞, Tbar_s)`: if `z` is continuous on `[t₀, t₁]` and satisfies
`z' t ≤ -(γ + α * (deriv (ptRho Tbar_s h) t / ptRho Tbar_s h t)) * (z t - c)` on `[t₀, t₁)`,
then `z t - c ≤ (ptRho Tbar_s h t / ptRho Tbar_s h t₀) ^ (-α) * Real.exp (-γ * (t - t₀)) *
(z t₀ - c)` on `[t₀, t₁]`. Note that this holds for arbitrary `γ α : ℝ` (not only positive). -/
theorem le_ptDecayFactor_add_of_hasDerivWithinAt {γ Tbar_s : ℝ} {h : ℕ} {α c t₀ t₁ : ℝ}
    {z z' : ℝ → ℝ} (hT : 0 < Tbar_s) (ht₁ : t₁ < Tbar_s)
    (hz_cont : ContinuousOn z (Set.Icc t₀ t₁))
    (hz_deriv : ∀ t ∈ Set.Ico t₀ t₁, HasDerivWithinAt z (z' t) (Set.Ici t) t)
    (hz_le : ∀ t ∈ Set.Ico t₀ t₁,
      z' t ≤ -(γ + α * (deriv (ptRho Tbar_s h) t / ptRho Tbar_s h t)) * (z t - c))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    z t - c ≤ (ptRho Tbar_s h t / ptRho Tbar_s h t₀) ^ (-α) * Real.exp (-γ * (t - t₀)) *
      (z t₀ - c) := by
  let w : ℝ → ℝ := fun s ↦ ptDecayFactor (-γ) Tbar_s h (-α) s
  let g : ℝ → ℝ := fun s ↦ w s * (z s - c)
  have hw_cont : ContinuousOn w (Set.Icc t₀ t₁) := by
    intro s hs
    exact (hasDerivAt_ptDecayFactor (-γ) h (-α) hT (lt_of_le_of_lt hs.2 ht₁)).continuousAt
      |>.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) :=
    hw_cont.mul (hz_cont.sub continuousOn_const)
  have hg_antitone_Ico : AntitoneOn g (Set.Ico t₀ t₁) := by
    refine Real.antitoneOn_Ico_of_hasDerivWithinAt_Ioi_nonpos
      (hg_cont.mono Set.Ico_subset_Icc_self) fun s hs ↦ ?_
    have hs_lt : s < Tbar_s := lt_trans hs.2 ht₁
    have hw_pos : 0 < w s := ptDecayFactor_pos (-γ) h (-α) hT hs_lt
    have hw_deriv : HasDerivAt w
        ((γ + α * (deriv (ptRho Tbar_s h) s / ptRho Tbar_s h s)) * w s) s := by
      have hd := hasDerivAt_ptDecayFactor (-γ) h (-α) hT hs_lt
      refine hd.congr_deriv ?_
      change -(-γ + -α * (deriv (ptRho Tbar_s h) s / ptRho Tbar_s h s)) * w s = _
      ring
    have hmul : HasDerivWithinAt g
        ((γ + α * (deriv (ptRho Tbar_s h) s / ptRho Tbar_s h s)) * w s * (z s - c) +
          w s * z' s) (Set.Ici s) s :=
      hw_deriv.hasDerivWithinAt.mul ((hz_deriv s hs).sub_const c)
    refine ⟨_, ?_, hmul.mono Set.Ioi_subset_Ici_self⟩
    have hsum : z' s + (γ + α * (deriv (ptRho Tbar_s h) s / ptRho Tbar_s h s)) * (z s - c) ≤ 0 := by
      linarith [hz_le s hs]
    have hfac : (γ + α * (deriv (ptRho Tbar_s h) s / ptRho Tbar_s h s)) * w s * (z s - c) +
        w s * z' s =
        w s * (z' s + (γ + α * (deriv (ptRho Tbar_s h) s / ptRho Tbar_s h s)) * (z s - c)) := by
      ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos hw_pos.le hsum
  have hg_le : g t ≤ g t₀ := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rcases eq_or_lt_of_le ht.1 with h0 | hlt0
      · rw [h0]
      · have htend : Tendsto g (𝓝[<] t) (𝓝 (g t)) := by
          have hc : Tendsto g (𝓝[Set.Ico t₀ t] t) (𝓝 (g t)) :=
            (hg_cont t ht).mono Set.Ico_subset_Icc_self
          rwa [nhdsWithin_Ico_eq_nhdsLT hlt0] at hc
        refine le_of_tendsto htend ?_
        filter_upwards [Ico_mem_nhdsLT hlt0] with s hs
        exact hg_antitone_Ico (Set.left_mem_Ico.mpr hlt0) hs hs.1
    · exact hg_antitone_Ico (Set.left_mem_Ico.mpr (ht.1.trans_lt hlt)) ⟨ht.1, hlt⟩ ht.1
  have hw_t_pos : 0 < w t := ptDecayFactor_pos (-γ) h (-α) hT (lt_of_le_of_lt ht.2 ht₁)
  have hrho_t : 0 < ptRho Tbar_s h t := ptRho_pos h hT (lt_of_le_of_lt ht.2 ht₁)
  have hrho_t₀ : 0 < ptRho Tbar_s h t₀ := ptRho_pos h hT (lt_of_le_of_lt (ht.1.trans ht.2) ht₁)
  have hdiv : z t - c ≤ (w t₀ / w t) * (z t₀ - c) := by
    have h1 : w t * (z t - c) ≤ w t₀ * (z t₀ - c) := hg_le
    rw [← mul_div_right_comm]
    exact (le_div_iff₀ hw_t_pos).mpr (by linarith [h1])
  have hratio : w t₀ / w t =
      (ptRho Tbar_s h t / ptRho Tbar_s h t₀) ^ (-α) * Real.exp (-γ * (t - t₀)) := by
    dsimp [w]
    simp only [ptDecayFactor_def, neg_neg]
    rw [Real.div_rpow hrho_t.le hrho_t₀.le, Real.rpow_neg hrho_t.le, Real.rpow_neg hrho_t₀.le,
      inv_div_inv]
    have hexp : Real.exp (γ * t₀) / Real.exp (γ * t) = Real.exp (-γ * (t - t₀)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    calc
      (ptRho Tbar_s h t₀ ^ α * Real.exp (γ * t₀)) / (ptRho Tbar_s h t ^ α * Real.exp (γ * t))
        = (ptRho Tbar_s h t₀ ^ α / ptRho Tbar_s h t ^ α) *
            (Real.exp (γ * t₀) / Real.exp (γ * t)) := by ring
      _ = (ptRho Tbar_s h t₀ ^ α / ptRho Tbar_s h t ^ α) * Real.exp (-γ * (t - t₀)) := by
          rw [hexp]
  rwa [hratio] at hdiv

/-- Affine right-derivative comparison principle on `[t₀, Tbar_s)` (`Set.Ico t₀ Tbar_s`). -/
theorem le_ptDecayFactor_add_of_hasDerivWithinAt_Ico {γ Tbar_s : ℝ} {h : ℕ} {α c t₀ : ℝ}
    {z z' : ℝ → ℝ} (hT : 0 < Tbar_s) (hz_cont : ContinuousOn z (Set.Ico t₀ Tbar_s))
    (hz_deriv : ∀ t ∈ Set.Ico t₀ Tbar_s, HasDerivWithinAt z (z' t) (Set.Ici t) t)
    (hz_le : ∀ t ∈ Set.Ico t₀ Tbar_s,
      z' t ≤ -(γ + α * (deriv (ptRho Tbar_s h) t / ptRho Tbar_s h t)) * (z t - c))
    {t : ℝ} (ht : t ∈ Set.Ico t₀ Tbar_s) :
    z t - c ≤ (ptRho Tbar_s h t / ptRho Tbar_s h t₀) ^ (-α) * Real.exp (-γ * (t - t₀)) *
      (z t₀ - c) := by
  have hsub : Set.Icc t₀ t ⊆ Set.Ico t₀ Tbar_s := Set.Icc_subset_Ico_right ht.2
  exact le_ptDecayFactor_add_of_hasDerivWithinAt hT ht.2 (hz_cont.mono hsub)
    (fun s hs ↦ hz_deriv s (hsub (Set.Ico_subset_Icc_self hs)))
    (fun s hs ↦ hz_le s (hsub (Set.Ico_subset_Icc_self hs))) ⟨ht.1, le_rfl⟩

/-- Affine right-derivative comparison principle specialized to `ptGain γ Tbar_s h` (`α = 2`)
on `[t₀, t₁] ⊆ [0, Tbar_s)`. -/
theorem le_ptDecayFactor_add_of_hasDerivWithinAt_ptGain {γ Tbar_s : ℝ} {h : ℕ} {c t₀ t₁ : ℝ}
    {z z' : ℝ → ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ < Tbar_s)
    (hz_cont : ContinuousOn z (Set.Icc t₀ t₁))
    (hz_deriv : ∀ t ∈ Set.Ico t₀ t₁, HasDerivWithinAt z (z' t) (Set.Ici t) t)
    (hz_le : ∀ t ∈ Set.Ico t₀ t₁, z' t ≤ -ptGain γ Tbar_s h t * (z t - c))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    z t - c ≤ (ptRho Tbar_s h t / ptRho Tbar_s h t₀) ^ (-2 : ℝ) * Real.exp (-γ * (t - t₀)) *
      (z t₀ - c) := by
  have hT : 0 < Tbar_s := (ht₀.trans (ht.1.trans ht.2)).trans_lt ht₁
  refine le_ptDecayFactor_add_of_hasDerivWithinAt (α := 2) hT ht₁ hz_cont hz_deriv
    (fun s hs ↦ ?_) ht
  have hs_lt : s < Tbar_s := lt_trans hs.2 ht₁
  have hs_ico : 0 ≤ s ∧ s < Tbar_s := ⟨ht₀.trans hs.1, hs_lt⟩
  have hgain : ptGain γ Tbar_s h s = γ + 2 * (deriv (ptRho Tbar_s h) s / ptRho Tbar_s h s) := by
    rw [ptGain_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hs_ico hnot]
  simpa only [hgain] using hz_le s hs

/-- **Lemma 6** (`\label{le:limi}`, Eq. (27) `\label{eq:y}`), interval version on
`[t₀, t₁] ⊆ (-∞, Tbar_s)`: if `y` is continuous on `[t₀, t₁]` and satisfies
$\dot{y}(t) = -(\gamma + \alpha \dot{\rho}(t)/\rho(t)) y(t)$ in the right-derivative sense on
`[t₀, t₁)`, then $y(t) = (\rho(t)/\rho(t_0))^{-\alpha} e^{-\gamma(t - t_0)} y(t_0)$.
Generalizes Lemma 6 to arbitrary `γ α : ℝ` and arbitrary base interval `[t₀, t₁]`. -/
theorem eq_ptDecayFactor_mul_of_hasDerivWithinAt {γ Tbar_s : ℝ} {h : ℕ} {α t₀ t₁ : ℝ}
    {y : ℝ → ℝ} (hT : 0 < Tbar_s) (ht₁ : t₁ < Tbar_s)
    (hy_cont : ContinuousOn y (Set.Icc t₀ t₁))
    (hy_deriv : ∀ t ∈ Set.Ico t₀ t₁,
      HasDerivWithinAt y
        (-(γ + α * (deriv (ptRho Tbar_s h) t / ptRho Tbar_s h t)) * y t) (Set.Ici t) t)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    y t = (ptRho Tbar_s h t / ptRho Tbar_s h t₀) ^ (-α) * Real.exp (-γ * (t - t₀)) * y t₀ := by
  have hup := le_ptDecayFactor_add_of_hasDerivWithinAt (γ := γ) (h := h) (α := α) (c := 0)
    hT ht₁ hy_cont hy_deriv (fun s _ ↦ by rw [sub_zero]) ht
  have hlow := le_ptDecayFactor_add_of_hasDerivWithinAt (γ := γ) (h := h) (α := α) (c := 0)
    (z := fun s ↦ -y s)
    (z' := fun s ↦ -(-(γ + α * (deriv (ptRho Tbar_s h) s / ptRho Tbar_s h s)) * y s))
    hT ht₁ hy_cont.neg (fun s hs ↦ (hy_deriv s hs).neg)
    (fun s _ ↦ by rw [sub_zero]; linarith) ht
  simp only [sub_zero] at hup hlow
  linarith

/-- **Lemma 6** (`\label{le:limi}`, Eq. (27) `\label{eq:y}`) anchored at `t₀ = 0` on
`[0, t₁]` with `t₁ < Tbar_s`. -/
theorem eq_ptDecayFactor_mul_of_hasDerivWithinAt_zero {γ Tbar_s : ℝ} {h : ℕ} {α t₁ : ℝ}
    {y : ℝ → ℝ} (hT : 0 < Tbar_s) (ht₁ : t₁ < Tbar_s)
    (hy_cont : ContinuousOn y (Set.Icc 0 t₁))
    (hy_deriv : ∀ t ∈ Set.Ico 0 t₁,
      HasDerivWithinAt y
        (-(γ + α * (deriv (ptRho Tbar_s h) t / ptRho Tbar_s h t)) * y t) (Set.Ici t) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 t₁) :
    y t = ptDecayFactor γ Tbar_s h α t * y 0 := by
  have heq := eq_ptDecayFactor_mul_of_hasDerivWithinAt hT ht₁ hy_cont hy_deriv ht
  simpa [ptRho_zero h hT.ne', ptDecayFactor_def] using heq

/-- **Lemma 6** (`\label{le:limi}`, Eq. (27) `\label{eq:y}`) on `[0, Tbar_s)`. -/
theorem eq_ptDecayFactor_mul_of_hasDerivWithinAt_Ico {γ Tbar_s : ℝ} {h : ℕ} {α : ℝ}
    {y : ℝ → ℝ} (hT : 0 < Tbar_s) (hy_cont : ContinuousOn y (Set.Ico 0 Tbar_s))
    (hy_deriv : ∀ t ∈ Set.Ico 0 Tbar_s,
      HasDerivWithinAt y
        (-(γ + α * (deriv (ptRho Tbar_s h) t / ptRho Tbar_s h t)) * y t) (Set.Ici t) t)
    {t : ℝ} (ht : t ∈ Set.Ico 0 Tbar_s) :
    y t = ptDecayFactor γ Tbar_s h α t * y 0 := by
  have hsub : Set.Icc 0 t ⊆ Set.Ico 0 Tbar_s := Set.Icc_subset_Ico_right ht.2
  exact eq_ptDecayFactor_mul_of_hasDerivWithinAt_zero hT ht.2 (hy_cont.mono hsub)
    (fun s hs ↦ hy_deriv s (hsub (Set.Ico_subset_Icc_self hs))) ⟨ht.1, le_rfl⟩

/-- Left-limit decay to `0` at `Tbar_s` for `ptDecayFactor`, Eq. (28). -/
theorem tendsto_ptDecayFactor_nhdsLT_self (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) {α : ℝ}
    (hT : 0 < Tbar_s) (hα : 0 < α) :
    Tendsto (ptDecayFactor γ Tbar_s h α) (𝓝[<] Tbar_s) (𝓝 0) := by
  have hp_pos : 0 < (1 + h : ℝ) * α := by positivity
  have hbase : Tendsto (fun t : ℝ ↦ (Tbar_s - t) / Tbar_s) (𝓝[<] Tbar_s) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ (Tbar_s - t) / Tbar_s) (𝓝 Tbar_s)
        (𝓝 ((Tbar_s - Tbar_s) / Tbar_s)) :=
      ((continuous_const.sub continuous_id).div_const Tbar_s).continuousAt.tendsto
    rw [sub_self, zero_div] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hrpow : Tendsto (fun t : ℝ ↦ ((Tbar_s - t) / Tbar_s) ^ ((1 + h : ℝ) * α))
      (𝓝[<] Tbar_s) (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ u ^ ((1 + h : ℝ) * α)) 0 :=
      continuousAt_id.rpow_const (Or.inr hp_pos.le)
    simpa [Function.comp_def, Real.zero_rpow hp_pos.ne'] using hcont.tendsto.comp hbase
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) (𝓝[<] Tbar_s)
      (𝓝 (Real.exp (-γ * Tbar_s))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hprod : Tendsto (fun t : ℝ ↦
      ((Tbar_s - t) / Tbar_s) ^ ((1 + h : ℝ) * α) * Real.exp (-γ * t)) (𝓝[<] Tbar_s) (𝓝 0) := by
    simpa only [zero_mul] using hrpow.mul hexp
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < Tbar_s)
  exact (ptDecayFactor_eq_div_rpow γ h α hT ht).symm

/-- Eq. (28): $\lim_{t \to \bar{T}_s^-} \rho^{-\alpha}(t) e^{-\gamma t} y_0 = 0$ for
`0 < Tbar_s` and `0 < α`. -/
theorem tendsto_ptDecayFactor_nhdsLT (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) {α : ℝ}
    (hT : 0 < Tbar_s) (hα : 0 < α) (y₀ : ℝ) :
    Tendsto (fun t ↦ ptDecayFactor γ Tbar_s h α t * y₀) (𝓝[<] Tbar_s) (𝓝 0) := by
  simpa only [zero_mul] using (tendsto_ptDecayFactor_nhdsLT_self γ h hT hα).mul_const y₀

end DecayFactorAndLemma6

section PrescribedTimeODE

variable {V : Type*} [Fintype V]

/-- Canonical solution on `[0, Tbar_s)` of the pre-specified finite time DBMC ODE Eq. (24)
starting at `x₀` at `t = 0`, constructed via `ODE.nonautFlow` on
`[0, max 0 t]`. -/
noncomputable def ptSol (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) (t : ℝ) : V → ℝ :=
  ODE.nonautFlow (fun s x ↦ dbmcVecField G w S (ptGain γ Tbar_s h s) x) 0 (max 0 t) 0 x₀ t

lemma ptSol_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) (t : ℝ) :
    ptSol G w S γ Tbar_s h x₀ t =
      ODE.nonautFlow (fun s x ↦ dbmcVecField G w S (ptGain γ Tbar_s h s) x)
        0 (max 0 t) 0 x₀ t := by rfl

/-- Initial value of `ptSol` at `t = 0`. -/
@[simp, grind =]
theorem ptSol_init (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) :
    ptSol G w S γ Tbar_s h x₀ 0 = x₀ := by
  rw [ptSol_def, max_self]
  exact ODE.nonautFlow_init _ ⟨le_rfl, le_rfl⟩ x₀

private lemma continuousOn_ptVecField_Icc {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) {t₁ : ℝ} (ht₁ : t₁ < Tbar_s) :
    ContinuousOn
      (Function.uncurry fun s x ↦ dbmcVecField G w S (ptGain γ Tbar_s h s) x)
      (Set.Icc 0 t₁ ×ˢ Set.univ) := by
  have hpair : ContinuousOn (fun p : ℝ × (V → ℝ) ↦ (ptGain γ Tbar_s h p.1, p.2))
      (Set.Icc 0 t₁ ×ˢ Set.univ) :=
    ((continuousOn_ptGain_Icc γ h ht₁).comp continuousOn_fst
      (fun p hp ↦ (Set.mem_prod.mp hp).1)).prodMk continuousOn_snd
  exact (continuous_dbmcVecField hG).comp_continuousOn hpair

private lemma lipschitz_ptVecField_Icc {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) {t₁ : ℝ} (ht₁ : t₁ < Tbar_s) :
    ∀ s ∈ Set.Icc 0 t₁, ∀ x y : V → ℝ,
      ‖dbmcVecField G w S (ptGain γ Tbar_s h s) x - dbmcVecField G w S (ptGain γ Tbar_s h s) y‖ ≤
        (2 * (|γ| + 2 * ((1 + h : ℝ) / (Tbar_s - t₁)))) * ‖x - y‖ := by
  intro s hs x y
  have hgain_le := abs_ptGain_le_of_mem_Icc γ h ht₁ hs
  have hlip := norm_dbmcVecField_sub_le hG (ptGain γ Tbar_s h s) x y
  exact hlip.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgain_le zero_le_two)
    (norm_nonneg (x - y)))

/-- On `[0, t₁]` for any `t₁ < Tbar_s`, `ptSol` agrees with `ODE.nonautFlow` on the fixed
compact interval `[0, t₁]`. -/
theorem ptSol_eq_nonautFlow_of_mem_Icc {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) (x₀ : V → ℝ) {t₁ t : ℝ} (ht₁ : t₁ < Tbar_s)
    (ht : t ∈ Set.Icc 0 t₁) :
    ptSol G w S γ Tbar_s h x₀ t =
      ODE.nonautFlow (fun s x ↦ dbmcVecField G w S (ptGain γ Tbar_s h s) x) 0 t₁ 0 x₀ t := by
  have ht_lt : t < Tbar_s := lt_of_le_of_lt ht.2 ht₁
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 t₁ := Set.Icc_subset_Icc_right ht.2
  have hcont_t₁ := continuousOn_ptVecField_Icc hG γ h ht₁
  have hlip_t₁ := lipschitz_ptVecField_Icc hG γ h ht₁
  have hcont_t := continuousOn_ptVecField_Icc hG γ h ht_lt
  have hlip_t := lipschitz_ptVecField_Icc hG γ h ht_lt
  have h0_t : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht.1⟩
  have h0_t₁ : (0 : ℝ) ∈ Set.Icc 0 t₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  have heq : Set.EqOn
      (ODE.nonautFlow (fun s x ↦ dbmcVecField G w S (ptGain γ Tbar_s h s) x) 0 t₁ 0 x₀)
      (ODE.nonautFlow (fun s x ↦ dbmcVecField G w S (ptGain γ Tbar_s h s) x) 0 t 0 x₀)
      (Set.Icc 0 t) :=
    ODE.eq_nonautFlow_of_hasDerivWithinAt h0_t hcont_t hlip_t
      ((ODE.continuousOn_nonautFlow h0_t₁ hcont_t₁ hlip_t₁ x₀).mono hsub)
      (ODE.nonautFlow_init _ h0_t₁ x₀)
      (fun s hs ↦ (ODE.hasDerivWithinAt_nonautFlow h0_t₁ hcont_t₁ hlip_t₁ x₀ (hsub hs)).mono hsub)
  rw [ptSol_def, max_eq_right ht.1]
  exact (heq ⟨ht.1, le_rfl⟩).symm

/-- Continuity of `ptSol` on any closed subinterval `[0, t₁] ⊆ [0, Tbar_s)`. -/
theorem continuousOn_ptSol_Icc {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) (x₀ : V → ℝ) {t₁ : ℝ} (ht₁ : t₁ < Tbar_s) :
    ContinuousOn (ptSol G w S γ Tbar_s h x₀) (Set.Icc 0 t₁) := by
  by_cases h0 : 0 ≤ t₁
  · have h0_mem : (0 : ℝ) ∈ Set.Icc 0 t₁ := ⟨le_rfl, h0⟩
    have hc := ODE.continuousOn_nonautFlow h0_mem (continuousOn_ptVecField_Icc hG γ h ht₁)
      (lipschitz_ptVecField_Icc hG γ h ht₁) x₀
    exact hc.congr fun t ht ↦ ptSol_eq_nonautFlow_of_mem_Icc hG γ h x₀ ht₁ ht
  · have hemp : Set.Icc 0 t₁ = ∅ := Set.Icc_eq_empty h0
    rw [hemp]
    exact continuousOn_empty _

/-- Continuity of `ptSol` on `[0, Tbar_s)`. -/
theorem continuousOn_ptSol_Ico {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) :
    ContinuousOn (ptSol G w S γ Tbar_s h x₀) (Set.Ico 0 Tbar_s) := by
  intro t ht
  set t₁ : ℝ := (t + Tbar_s) / 2
  have ht_t₁ : t < t₁ := by dsimp [t₁]; linarith [ht.2]
  have ht₁_T : t₁ < Tbar_s := by dsimp [t₁]; linarith [ht.2]
  have hc := continuousOn_ptSol_Icc hG γ h x₀ ht₁_T t ⟨ht.1, ht_t₁.le⟩
  have hmem : Set.Icc 0 t₁ ∈ 𝓝[Set.Ico 0 Tbar_s] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio t₁, isOpen_Iio, ht_t₁, fun s hs ↦ ⟨hs.2.1, le_of_lt hs.1⟩⟩
  exact ContinuousWithinAt.mono_of_mem_nhdsWithin hc hmem

private lemma hasDerivWithinAt_ptSol_Icc_half {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ : ℝ) {Tbar_s : ℝ} (h : ℕ) (x₀ : V → ℝ) {t : ℝ} (ht : t ∈ Set.Ico 0 Tbar_s) :
    let t₁ : ℝ := (t + Tbar_s) / 2
    t < t₁ ∧ t₁ < Tbar_s ∧
      HasDerivWithinAt (ptSol G w S γ Tbar_s h x₀)
        (dbmcVecField G w S (ptGain γ Tbar_s h t) (ptSol G w S γ Tbar_s h x₀ t))
        (Set.Icc 0 t₁) t := by
  dsimp only
  set t₁ : ℝ := (t + Tbar_s) / 2
  have ht_t₁ : t < t₁ := by dsimp [t₁]; linarith [ht.2]
  have ht₁_T : t₁ < Tbar_s := by dsimp [t₁]; linarith [ht.2]
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 t₁ := ⟨le_rfl, ht.1.trans ht_t₁.le⟩
  have ht_mem : t ∈ Set.Icc 0 t₁ := ⟨ht.1, ht_t₁.le⟩
  have hd := ODE.hasDerivWithinAt_nonautFlow h0_mem (continuousOn_ptVecField_Icc hG γ h ht₁_T)
    (lipschitz_ptVecField_Icc hG γ h ht₁_T) x₀ ht_mem
  rw [← ptSol_eq_nonautFlow_of_mem_Icc hG γ h x₀ ht₁_T ht_mem] at hd
  refine ⟨ht_t₁, ht₁_T, ?_⟩
  exact hd.congr (fun s hs ↦ ptSol_eq_nonautFlow_of_mem_Icc hG γ h x₀ ht₁_T hs)
    (ptSol_eq_nonautFlow_of_mem_Icc hG γ h x₀ ht₁_T ht_mem)

/-- `ptSol` solves the PT DBMC ODE Eq. (24) within `[0, Tbar_s)` at
every `t ∈ [0, Tbar_s)`. -/
theorem hasDerivWithinAt_ptSol_Ico {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) {t : ℝ} (ht : t ∈ Set.Ico 0 Tbar_s) :
    HasDerivWithinAt (ptSol G w S γ Tbar_s h x₀)
      (dbmcVecField G w S (ptGain γ Tbar_s h t) (ptSol G w S γ Tbar_s h x₀ t))
      (Set.Ico 0 Tbar_s) t := by
  obtain ⟨ht_t₁, ht₁_T, hd⟩ := hasDerivWithinAt_ptSol_Icc_half hG γ h x₀ ht
  set t₁ : ℝ := (t + Tbar_s) / 2
  have hsub : Set.Ico 0 Tbar_s ∩ Set.Iio t₁ ⊆ Set.Icc 0 t₁ :=
    fun s hs ↦ ⟨hs.1.1, le_of_lt hs.2⟩
  exact (hasDerivWithinAt_inter (Iio_mem_nhds ht_t₁)).mp (hd.mono hsub)

/-- Right-hand derivative of `ptSol` within `Set.Ici t` at every `t ∈ [0, Tbar_s)`. -/
theorem hasDerivWithinAt_ptSol_Ici {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) {t : ℝ} (ht : t ∈ Set.Ico 0 Tbar_s) :
    HasDerivWithinAt (ptSol G w S γ Tbar_s h x₀)
      (dbmcVecField G w S (ptGain γ Tbar_s h t) (ptSol G w S γ Tbar_s h x₀ t))
      (Set.Ici t) t := by
  obtain ⟨ht_t₁, _, hd⟩ := hasDerivWithinAt_ptSol_Icc_half hG γ h x₀ ht
  set t₁ : ℝ := (t + Tbar_s) / 2
  have hsub : Set.Ici t ∩ Set.Iio t₁ ⊆ Set.Icc 0 t₁ :=
    fun s hs ↦ ⟨ht.1.trans hs.1, le_of_lt hs.2⟩
  exact (hasDerivWithinAt_inter (Iio_mem_nhds ht_t₁)).mp (hd.mono hsub)

/-- Two-sided interior derivative of `ptSol` at every `t ∈ (0, Tbar_s)`. -/
theorem hasDerivAt_ptSol_Ioo {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ Tbar_s : ℝ) (h : ℕ) (x₀ : V → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo 0 Tbar_s) :
    HasDerivAt (ptSol G w S γ Tbar_s h x₀)
      (dbmcVecField G w S (ptGain γ Tbar_s h t) (ptSol G w S γ Tbar_s h x₀ t)) t :=
  (hasDerivWithinAt_ptSol_Ico hG γ Tbar_s h x₀ (Set.Ioo_subset_Ico_self ht)).hasDerivAt
    (Ico_mem_nhds ht.1 ht.2)

/-- Uniqueness on `[0, Tbar_s)` for any continuous curve solving Eq. (24) on `(0, Tbar_s)` with
`y 0 = x₀`. -/
theorem eq_ptSol_of_hasDerivAt_Ioo {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ Tbar_s : ℝ) (h : ℕ) {x₀ : V → ℝ} {y : ℝ → V → ℝ}
    (hy_cont : ContinuousOn y (Set.Ico 0 Tbar_s)) (hy_init : y 0 = x₀)
    (hy_deriv : ∀ t ∈ Set.Ioo 0 Tbar_s,
      HasDerivAt y (dbmcVecField G w S (ptGain γ Tbar_s h t) (y t)) t) :
    Set.EqOn y (ptSol G w S γ Tbar_s h x₀) (Set.Ico 0 Tbar_s) := by
  intro t ht
  have hsub_cc : Set.Icc 0 t ⊆ Set.Ico 0 Tbar_s := Set.Icc_subset_Ico_right ht.2
  have hsub_oo : Set.Ioo 0 t ⊆ Set.Ioo 0 Tbar_s := Set.Ioo_subset_Ioo_right ht.2.le
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht.1⟩
  have heq := ODE.eq_nonautFlow_of_hasDerivAt h0_mem
    (continuousOn_ptVecField_Icc hG γ h ht.2) (lipschitz_ptVecField_Icc hG γ h ht.2)
    (hy_cont.mono hsub_cc) hy_init (fun s hs ↦ hy_deriv s (hsub_oo hs))
  rw [ptSol_eq_nonautFlow_of_mem_Icc hG γ h x₀ ht.2 ⟨ht.1, le_rfl⟩]
  exact heq ⟨ht.1, le_rfl⟩

/-- Uniqueness on `[0, Tbar_s)` for any continuous curve solving Eq. (24) within `[0, Tbar_s)` with
`y 0 = x₀`. -/
theorem eq_ptSol_of_hasDerivWithinAt_Ico {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    (γ Tbar_s : ℝ) (h : ℕ) {x₀ : V → ℝ} {y : ℝ → V → ℝ}
    (hy_cont : ContinuousOn y (Set.Ico 0 Tbar_s)) (hy_init : y 0 = x₀)
    (hy_deriv : ∀ t ∈ Set.Ico 0 Tbar_s,
      HasDerivWithinAt y (dbmcVecField G w S (ptGain γ Tbar_s h t) (y t)) (Set.Ico 0 Tbar_s) t) :
    Set.EqOn y (ptSol G w S γ Tbar_s h x₀) (Set.Ico 0 Tbar_s) :=
  eq_ptSol_of_hasDerivAt_Ioo hG γ Tbar_s h hy_cont hy_init fun t ht ↦
    (hy_deriv t (Set.Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)

end PrescribedTimeODE

end Papers.arxiv_2405_08599
