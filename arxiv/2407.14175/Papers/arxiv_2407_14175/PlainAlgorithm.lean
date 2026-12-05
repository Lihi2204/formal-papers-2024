module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2407_14175.PlainAlgorithmTail

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Plain Parameter Algorithm (PPA): Asymptotic Bounds and Complexity Trade-Off

This module builds on `Papers.«arxiv-2407.14175».PlainAlgorithmTail` to formalize the asymptotic
projection-error bounds (`\label{thm:bounds-new}`), the time-complexity trade-off theorem
(`\label{thm:plain-analysis}`) in both the polynomial and exponential regimes, and the sharp
exponent in the slow exponential regime $\theta \in (0, \gamma^c)$ together with a counterexample
to the omitted factor of $2$ in Section 4.1 (line 667) of `arXiv:2407.14175v1`.

## Main declarations

- `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_wOT_isBigO_poly`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_wOT_isBigO_exp`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_wOT_isBigO_bounded`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_lBeta_isBigO_poly`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_lBeta_isBigO_exp`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.projError_ppaIter_lBeta_isBigO_bounded`:
  asymptotic projection-error bounds (`\label{thm:bounds-new}`).
- `Papers.«arxiv-2407.14175».ppaExponent`, `Papers.«arxiv-2407.14175».ppaTime`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.ppaMinIter`: critical exponent $h$, time-complexity
  proxy $\mathrm{time}(n)$, and minimum iteration count $n(\varepsilon)$.
- `Papers.«arxiv-2407.14175».DistributionalMDP.ppa_wOT_error_isBigO_poly`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.ppaMinIter_isBigO_poly`,
  `Papers.«arxiv-2407.14175».ppaTime_isBigO_poly`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.ppaTime_ppaMinIter_isBigO_poly`:
  polynomial-growth complexity trade-off (`\label{thm:plain-analysis}`(a)).
- `Papers.«arxiv-2407.14175».DistributionalMDP.ppa_wOT_error_isBigO_exp`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.ppaMinIter_sub_log_isBigO_exp`,
  `Papers.«arxiv-2407.14175».ppaTime_isBigO_exp`,
  `Papers.«arxiv-2407.14175».DistributionalMDP.ppaTime_ppaMinIter_isBigO_exp`:
  exponential-growth complexity trade-off (`\label{thm:plain-analysis}`(b)).
- `Papers.«arxiv-2407.14175».DistributionalMDP.ppaTime_ppaMinIter_isBigO_exp_lt`,
  `Papers.«arxiv-2407.14175».exists_mdp_not_ppaTime_isBigO_half_exp`: slow exponential regime
  sharp bound and counterexample to the omitted factor of $2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14175v1`), Section 4.1
(`\label{thm:bounds-new}`, `\label{thm:plain-analysis}`, line 667).

## Formalization notes

In the slow exponential regime $\theta \in (0, \gamma^c)$ (Section 4.1, line 667), the stated
exponent $h \log(\theta)/\log(\gamma^c)$ omits the factor of $2$ coming from
$\mathrm{time}(n) = \Theta((1/\theta)^{2hn})$. The sharp bound holds with exponent
$2 h \log(\theta)/\log(\gamma^c)$ (`ppaTime_ppaMinIter_isBigO_exp_lt`), and
`exists_mdp_not_ppaTime_isBigO_half_exp` exhibits a counterexample to the omitted-factor bound.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

/-! ### 1. Asymptotic Projection Error Bounds (`\label{thm:bounds-new}`) -/

namespace DistributionalMDP

section AsymptoticProjError

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

private lemma isBigO_toReal_of_eventually_le_max {E_err : ℕ → ℝ≥0∞} {A B : ℕ → ℝ}
    (C₂ : ℝ)
    (hA : ∀ᶠ k in atTop, 0 ≤ A k) (hB : ∀ᶠ k in atTop, 0 ≤ B k)
    (hbound : ∀ᶠ k in atTop,
      E_err k ≤ 4 * max (ENNReal.ofReal (A k)) (ENNReal.ofReal (C₂ * B k))) :
    (fun k ↦ (E_err k).toReal) =O[atTop] fun k ↦ max (A k) (B k) := by
  rw [isBigO_iff]; refine ⟨4 * max 1 C₂, ?_⟩
  filter_upwards [hA, hB, hbound] with k hkA hkB hkb
  have hmax_nn : 0 ≤ max (A k) (C₂ * B k) := le_max_of_le_left hkA
  rw [← ENNReal.ofReal_max, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul zero_le_four] at hkb
  have hreal : (E_err k).toReal ≤ 4 * max (A k) (C₂ * B k) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkb
    rwa [ENNReal.toReal_ofReal (mul_nonneg zero_le_four hmax_nn)] at this
  have hmax_le : max (A k) (C₂ * B k) ≤ max 1 C₂ * max (A k) (B k) := by
    refine max_le ?_ (mul_le_mul (le_max_right _ _) (le_max_right _ _) hkB
      (le_max_of_le_left zero_le_one))
    calc A k = 1 * A k := (one_mul _).symm
      _ ≤ max 1 C₂ * max (A k) (B k) :=
          mul_le_mul (le_max_left _ _) (le_max_left _ _) hkA (le_max_of_le_left zero_le_one)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (le_max_of_le_left hkA)]
  linarith

private lemma isBigO_toReal_of_eventually_le_four_mul {E_err : ℕ → ℝ≥0∞} {A : ℕ → ℝ}
    (hA : ∀ᶠ k in atTop, 0 ≤ A k)
    (hbound : ∀ᶠ k in atTop, E_err k ≤ 4 * ENNReal.ofReal (A k)) :
    (fun k ↦ (E_err k).toReal) =O[atTop] A := by
  rw [isBigO_iff]; refine ⟨4, ?_⟩
  filter_upwards [hA, hbound] with k hkA hle
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hle
  rw [ENNReal.toReal_mul, show (4 : ℝ≥0∞).toReal = 4 by norm_num, ENNReal.toReal_ofReal hkA]
    at hreal
  rwa [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hkA]

/-- Theorem 14(a1) (`\label{thm:bounds-new}`): asymptotic $w_\beta$ projection-error bound under
`(A1.P\alpha)` with $\alpha > \beta$. -/
theorem projError_ppaIter_wOT_isBigO_poly {β α : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hMW : ∀ᶠ k in atTop, 2 ≤ M k ∧ 0 < W k) :
    (fun k ↦ (mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k).toReal) =O[atTop]
      fun k ↦ max (ppaDelta M W k ^ (β / max 1 β)) (W k ^ (-((α - β) / max 1 β))) := by
  have hα : 0 < α := hβ.trans hβα
  have hP_ne : mdp.shiftedPolyMoment z α ≠ ∞ :=
    (mdp.hasPolyMoment_iff_shiftedPolyMoment_ne_top hα z).mp hpoly
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  let C₂ : ℝ := ((ENNReal.ofReal (ProbabilityTheory.beta β (α - β)) *
      mdp.shiftedPolyMoment z α) ^ (1 / max 1 β)).toReal *
    (1 - mdp.γ) ^ (-((α - β) / max 1 β))
  have hC₂_nn : 0 ≤ C₂ :=
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg h1γ.le _)
  refine isBigO_toReal_of_eventually_le_max C₂
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (ppaDelta_nonneg hW k) _)
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (hW k) _) ?_
  filter_upwards [eventually_ge_atTop 1, hMW] with k hk ⟨hm2, hWk⟩
  have hle := mdp.projError_ppaIter_wOT_le_poly hβ hβα M hM W hW z hW_mono hk hm2 hWk
  have hfin : (ENNReal.ofReal (ProbabilityTheory.beta β (α - β)) * mdp.shiftedPolyMoment z α) ^
      (1 / max 1 β) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_ne)).ne
  refine hle.trans_eq (congrArg (4 * max _ ·) ?_)
  rw [Real.mul_rpow h1γ.le hWk.le, ENNReal.ofReal_mul (Real.rpow_nonneg h1γ.le _),
    ← mul_assoc, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hC₂_nn]

/-- Theorem 14(a2) (`\label{thm:bounds-new}`): asymptotic $w_\beta$ projection-error bound under
`(A1.E\lambda)` with $\lambda > 0$. -/
theorem projError_ppaIter_wOT_isBigO_exp {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    (hexp : mdp.HasExpMoment lam) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hMW : ∀ᶠ k in atTop, 2 ≤ M k ∧ 0 < W k) :
    (fun k ↦ (mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k).toReal) =O[atTop]
      fun k ↦ max (ppaDelta M W k ^ (β / max 1 β))
        (Real.exp (-(lam * (1 - mdp.γ) / max 1 β * W k))) := by
  have hE_ne : mdp.shiftedExpMoment z lam ≠ ∞ :=
    (mdp.hasExpMoment_iff_shiftedExpMoment_ne_top hlam z).mp hexp
  let C₂ : ℝ := ((ENNReal.ofReal (Real.Gamma β * lam ^ (-β)) *
      mdp.shiftedExpMoment z lam) ^ (1 / max 1 β)).toReal
  refine isBigO_toReal_of_eventually_le_max C₂
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (ppaDelta_nonneg hW k) _)
    (Eventually.of_forall fun k ↦ (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 1, hMW] with k hk ⟨hm2, _⟩
  have hle := mdp.projError_ppaIter_wOT_le_exp hβ hlam M hM W hW z hW_mono hk hm2
  have hfin : (ENNReal.ofReal (Real.Gamma β * lam ^ (-β)) * mdp.shiftedExpMoment z lam) ^
      (1 / max 1 β) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_ne)).ne
  refine hle.trans_eq (congrArg (4 * max _ ·) ?_)
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]

/-- Theorem 14(a3) (`\label{thm:bounds-new}`): asymptotic $w_\beta$ projection-error bound under
`(A1.B)` and the support inclusion $[r_{\min}/(1 - \gamma), r_{\max}/(1 - \gamma)] \subseteq
[z - W(k), z + W(k)]$. -/
theorem projError_ppaIter_wOT_isBigO_bounded {β rmin rmax : ℝ} (hβ : 0 < β)
    (hbdd : mdp.HasBoundedRewards rmin rmax) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hMW : ∀ᶠ k in atTop, 2 ≤ M k ∧
      Set.Icc (rmin / (1 - mdp.γ)) (rmax / (1 - mdp.γ)) ⊆ Set.Icc (z - W k) (z + W k)) :
    (fun k ↦ (mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k).toReal) =O[atTop]
      fun k ↦ ppaDelta M W k ^ (β / max 1 β) := by
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  rw [hasBoundedRewards_def] at hbdd
  refine isBigO_toReal_of_eventually_le_four_mul
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (ppaDelta_nonneg hW k) _) ?_
  filter_upwards [eventually_ge_atTop 1, hMW] with k hk ⟨hm2, hsub⟩
  refine mdp.projError_ppaIter_wOT_le_bounded hβ M hM W hW z hW_mono hk hm2 fun s a s' ↦
    (hbdd.2 s a s').mono fun r hr ↦
      hsub ⟨div_le_div_of_nonneg_right hr.1 h1γ.le, div_le_div_of_nonneg_right hr.2 h1γ.le⟩

/-- Theorem 14(b1) (`\label{thm:bounds-new}`): asymptotic $\ell_\beta$ ($\beta \ge 1$)
projection-error bound under `(A1.P\alpha)` with $\alpha > 1/\beta$. -/
theorem projError_ppaIter_lBeta_isBigO_poly {β α : ℝ} (hβ1 : 1 ≤ β) (hαβ : 1 / α < β)
    (hα : 0 < α) (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hMW : ∀ᶠ k in atTop, 2 ≤ M k ∧ 0 < W k) :
    (fun k ↦ (mdp.projError (lBeta β) (mdp.ppaIter M hM W hW z) k).toReal) =O[atTop]
      fun k ↦ max (ppaDelta M W k ^ (1 / β)) (W k ^ (-(α - 1 / β))) := by
  have hP_ne : mdp.shiftedPolyMoment z α ≠ ∞ :=
    (mdp.hasPolyMoment_iff_shiftedPolyMoment_ne_top hα z).mp hpoly
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  let C₂ : ℝ := (ENNReal.ofReal ((α * β - 1) ^ (-(1 / β))) * mdp.shiftedPolyMoment z α).toReal *
    (1 - mdp.γ) ^ (-(α - 1 / β))
  have hC₂_nn : 0 ≤ C₂ :=
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg h1γ.le _)
  refine isBigO_toReal_of_eventually_le_max C₂
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (ppaDelta_nonneg hW k) _)
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (hW k) _) ?_
  filter_upwards [eventually_ge_atTop 1, hMW] with k hk ⟨hm2, hWk⟩
  have hle := mdp.projError_ppaIter_lBeta_le_poly hβ1 hαβ hα M hM W hW z hW_mono hk hm2 hWk
  have hfin : ENNReal.ofReal ((α * β - 1) ^ (-(1 / β))) * mdp.shiftedPolyMoment z α ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_ne
  refine hle.trans_eq (congrArg (4 * max _ ·) ?_)
  rw [Real.mul_rpow h1γ.le hWk.le, ENNReal.ofReal_mul (Real.rpow_nonneg h1γ.le _),
    ← mul_assoc, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hC₂_nn]

/-- Theorem 14(b2) (`\label{thm:bounds-new}`): asymptotic $\ell_\beta$ ($\beta \ge 1$)
projection-error bound under `(A1.E\lambda)` with $\lambda > 0$. -/
theorem projError_ppaIter_lBeta_isBigO_exp {β lam : ℝ} (hβ1 : 1 ≤ β) (hlam : 0 < lam)
    (hexp : mdp.HasExpMoment lam) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hMW : ∀ᶠ k in atTop, 2 ≤ M k ∧ 0 < W k) :
    (fun k ↦ (mdp.projError (lBeta β) (mdp.ppaIter M hM W hW z) k).toReal) =O[atTop]
      fun k ↦ max (ppaDelta M W k ^ (1 / β)) (Real.exp (-(lam * (1 - mdp.γ) * W k))) := by
  have hE_ne : mdp.shiftedExpMoment z lam ≠ ∞ :=
    (mdp.hasExpMoment_iff_shiftedExpMoment_ne_top hlam z).mp hexp
  let C₂ : ℝ := (ENNReal.ofReal ((lam * β) ^ (-(1 / β))) * mdp.shiftedExpMoment z lam).toReal
  refine isBigO_toReal_of_eventually_le_max C₂
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (ppaDelta_nonneg hW k) _)
    (Eventually.of_forall fun k ↦ (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 1, hMW] with k hk ⟨hm2, _⟩
  have hle := mdp.projError_ppaIter_lBeta_le_exp hβ1 hlam M hM W hW z hW_mono hk hm2
  have hfin : ENNReal.ofReal ((lam * β) ^ (-(1 / β))) * mdp.shiftedExpMoment z lam ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_ne
  refine hle.trans_eq (congrArg (4 * max _ ·) ?_)
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]

/-- Theorem 14(b3) (`\label{thm:bounds-new}`): asymptotic $\ell_\beta$ ($\beta \ge 1$)
projection-error bound under `(A1.B)` and the support inclusion
$[r_{\min}/(1 - \gamma), r_{\max}/(1 - \gamma)] \subseteq [z - W(k), z + W(k)]$. -/
theorem projError_ppaIter_lBeta_isBigO_bounded {β rmin rmax : ℝ} (hβ1 : 1 ≤ β)
    (hbdd : mdp.HasBoundedRewards rmin rmax) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hMW : ∀ᶠ k in atTop, 2 ≤ M k ∧
      Set.Icc (rmin / (1 - mdp.γ)) (rmax / (1 - mdp.γ)) ⊆ Set.Icc (z - W k) (z + W k)) :
    (fun k ↦ (mdp.projError (lBeta β) (mdp.ppaIter M hM W hW z) k).toReal) =O[atTop]
      fun k ↦ ppaDelta M W k ^ (1 / β) := by
  have h1γ : 0 < 1 - mdp.γ := sub_pos.mpr mdp.γ_lt_one
  rw [hasBoundedRewards_def] at hbdd
  refine isBigO_toReal_of_eventually_le_four_mul
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (ppaDelta_nonneg hW k) _) ?_
  filter_upwards [eventually_ge_atTop 1, hMW] with k hk ⟨hm2, hsub⟩
  refine mdp.projError_ppaIter_lBeta_le_bounded hβ1 M hM W hW z hW_mono hk hm2 fun s a s' ↦
    (hbdd.2 s a s').mono fun r hr ↦
      hsub ⟨div_le_div_of_nonneg_right hr.1 h1γ.le, div_le_div_of_nonneg_right hr.2 h1γ.le⟩

end AsymptoticProjError

end DistributionalMDP

/-! ### 2. Complexity Trade-Off Definitions & Helpers (`\label{thm:plain-analysis}`) -/

/-- The critical PPA complexity exponent
$h = \frac{1 \vee \beta}{\beta} \frac{\alpha}{\alpha - \beta}$ (`\label{thm:plain-analysis}`). -/
def ppaExponent (β α : ℝ) : ℝ :=
  (max 1 β / β) * (α / (α - β))

lemma ppaExponent_def (β α : ℝ) :
    ppaExponent β α = (max 1 β / β) * (α / (α - β)) := by
  unfold ppaExponent; rfl

/-- When $0 < \beta < \alpha$, the exponent `ppaExponent β α` strictly exceeds $1$. -/
theorem one_lt_ppaExponent {β α : ℝ} (hβ : 0 < β) (hβα : β < α) :
    1 < ppaExponent β α := by
  rw [ppaExponent_def]
  have h1 : 1 ≤ max (1 : ℝ) β / β := (one_le_div hβ).mpr (le_max_right 1 β)
  have h2 : 1 < α / (α - β) := (one_lt_div (sub_pos.mpr hβα)).mpr (by linarith)
  nlinarith

/-- Time complexity proxy $\mathrm{time}(n) = \sum_{k=1}^n M(k - 1) M(k)$ under the
convention $M(0) := 1$ (`\label{sec:plain}`, lines 585–587). -/
def ppaTime (M : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ((if k = 1 then 1 else M (k - 1)) : ℝ) * (M k : ℝ)

lemma ppaTime_def (M : ℕ → ℕ) (n : ℕ) :
    ppaTime M n =
      ∑ k ∈ Finset.Icc 1 n, ((if k = 1 then 1 else M (k - 1)) : ℝ) * (M k : ℝ) := by
  unfold ppaTime; rfl

lemma ppaTime_eq_of_zero_eq_one {M : ℕ → ℕ} (hM0 : M 0 = 1) (n : ℕ) :
    ppaTime M n = ∑ k ∈ Finset.Icc 1 n, (M (k - 1) : ℝ) * (M k : ℝ) := by
  rw [ppaTime_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [hk, Nat.sub_self, hM0, Nat.cast_one]
  · rfl

lemma ppaTime_nonneg (M : ℕ → ℕ) (n : ℕ) : 0 ≤ ppaTime M n := by
  rw [ppaTime_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

lemma ppaTime_mono (M : ℕ → ℕ) : Monotone (ppaTime M) := by
  intro m n hmn
  rw [ppaTime_def, ppaTime_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
    fun _ _ _ ↦ by positivity

namespace DistributionalMDP

section PlainAnalysis

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- First iteration index $n^*(\varepsilon) = \min \{n \ge 1 \mid \overline{w}_\beta(\eta^{(n)},
\eta^*) \le \varepsilon\}$ (`\label{sec:plain}`, line 623). -/
def ppaMinIter (β : ℝ) (η : ℕ → S → ProbabilityMeasure ℝ) (ε : ℝ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ stateSupDist (wOT β) (η n) mdp.returnDist ≤ ENNReal.ofReal ε}

lemma ppaMinIter_def (β : ℝ) (η : ℕ → S → ProbabilityMeasure ℝ) (ε : ℝ) :
    mdp.ppaMinIter β η ε =
      sInf {n : ℕ | 1 ≤ n ∧ stateSupDist (wOT β) (η n) mdp.returnDist ≤ ENNReal.ofReal ε} := by
  unfold ppaMinIter; rfl

private lemma isTheta_unpack_eventually {f g : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n)
    (hg : ∀ᶠ n in atTop, 0 < g n) (hΘ : f =Θ[atTop] g) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ n in atTop, c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n := by
  obtain ⟨c₂, hc₂, hup⟩ := isBigO_iff'.mp hΘ.1
  obtain ⟨c₁, hc₁, hlo⟩ := isBigO_iff'.mp hΘ.2
  refine ⟨c₁⁻¹, inv_pos.mpr hc₁, c₂, hc₂, ?_⟩
  filter_upwards [hf, hg, hup, hlo] with n hfn hgn hu hl
  rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn.le] at hu hl
  exact ⟨(inv_mul_le_iff₀ hc₁).mpr hl, hu⟩

private lemma ppaDelta_le_four_mul_div {M : ℕ → ℕ} {W : ℕ → ℝ} {k : ℕ} (hm2 : 2 ≤ M k)
    (hw : 0 ≤ W k) : ppaDelta M W k ≤ 4 * W k / (M k : ℝ) := by
  rw [ppaDelta_of_two_le hm2]
  have hm_ge2 : (2 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast hm2
  have hm1_pos : (0 : ℝ) < (M k : ℝ) - 1 := by linarith
  have hm_pos : (0 : ℝ) < (M k : ℝ) := by linarith
  rw [div_le_div_iff₀ hm1_pos hm_pos]
  nlinarith

private lemma inMetricSpace_wOT_of_ae_Icc {β : ℝ} (hβ : 0 < β) {μ : ProbabilityMeasure ℝ}
    {a b : ℝ} (hsupp : ∀ᵐ t ∂(μ : Measure ℝ), t ∈ Set.Icc a b) :
    inMetricSpace (wOT β) μ := by
  rw [inMetricSpace_iff, wOT_diracProb_right_eq_lintegral hβ]
  let B : ℝ := max |a| |b|
  have hle : (∫⁻ t : ℝ, edist t 0 ^ β ∂(μ : Measure ℝ)) ≤ ENNReal.ofReal (B ^ β) := by
    calc (∫⁻ t : ℝ, edist t 0 ^ β ∂(μ : Measure ℝ))
        ≤ ∫⁻ _t : ℝ, ENNReal.ofReal (B ^ β) ∂(μ : Measure ℝ) := by
          refine lintegral_mono_ae (hsupp.mono fun t ht ↦ ?_)
          rw [edist_dist, Real.dist_eq, sub_zero,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg t) hβ.le]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg t) ?_ hβ.le)
          exact abs_le.mpr
            ⟨by linarith [ht.1, neg_abs_le a, le_max_left |a| |b|],
             by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
      _ = ENNReal.ofReal (B ^ β) := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).ne

private lemma stateSupDist_ppaIter_ne_top {β α : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) (n : ℕ) :
    stateSupDist (wOT β) (mdp.ppaIter M hM W hW z n) mdp.returnDist ≠ ∞ := by
  have hpolyβ : mdp.HasPolyMoment β := mdp.hasPolyMoment_mono hβ hβα.le hpoly
  have hdist_eq : (wOTMetric β hβ).dist = wOT β :=
    funext fun μ ↦ funext fun ν ↦ wOTMetric_apply β hβ μ ν
  rw [ne_eq, stateSupDist_def, Finset.sup_eq_top_iff]
  push Not
  intro s _
  have h1 : inMetricSpace (wOTMetric β hβ).dist (mdp.ppaIter M hM W hW z n s) := by
    rw [hdist_eq]
    exact inMetricSpace_wOT_of_ae_Icc hβ (mdp.ae_ppaIter_mem_Icc M hM W hW z n s)
  have h2 : inMetricSpace (wOTMetric β hβ).dist (mdp.returnDist s) := by
    rw [hdist_eq]
    exact (inMetricSpace_wOT_iff hβ _).mpr
      (mdp.hasPolyMoment_returnDist_of_hasPolyMoment hβ hpolyβ s).1
  have hne := (wOTMetric β hβ).dist_ne_top_of_inMetricSpace h1 h2
  rwa [← wOTMetric_apply β hβ]

private lemma projError_ppaIter_wOT_ne_top {β α : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) (k : ℕ) :
    mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k ≠ ∞ := by
  have hpolyβ : mdp.HasPolyMoment β := mdp.hasPolyMoment_mono hβ hβα.le hpoly
  have hdist_eq : (wOTMetric β hβ).dist = wOT β :=
    funext fun μ ↦ funext fun ν ↦ wOTMetric_apply β hβ μ ν
  rw [projError_def, ne_eq, stateSupDist_def, Finset.sup_eq_top_iff]
  push Not
  intro s _
  have h1 : inMetricSpace (wOTMetric β hβ).dist (mdp.ppaIter M hM W hW z k s) := by
    rw [hdist_eq]
    exact inMetricSpace_wOT_of_ae_Icc hβ (mdp.ae_ppaIter_mem_Icc M hM W hW z k s)
  have h2 : inMetricSpace (wOTMetric β hβ).dist (mdp.dbo (mdp.ppaIter M hM W hW z (k - 1)) s) := by
    refine mdp.inMetricSpace_dbo_of_rewards (wOTMetric β hβ)
      (by rw [hdist_eq]; exact isCHomogeneous_wOT hβ)
      (by rw [hdist_eq]; exact isRegularMetric_wOT hβ)
      (by rw [hdist_eq]; exact (isConvexMetric_wOT hβ).isInfConvex)
      (fun s₁ a₁ s₂ ↦ by
        rw [hdist_eq, inMetricSpace_wOT_iff hβ]
        exact (mdp.hasPolyMoment_def β).mp hpolyβ s₁ a₁ s₂)
      (fun s' ↦ by
        rw [hdist_eq]
        exact inMetricSpace_wOT_of_ae_Icc hβ (mdp.ae_ppaIter_mem_Icc M hM W hW z (k - 1) s')) s
  have hne := (wOTMetric β hβ).dist_ne_top_of_inMetricSpace h1 h2
  rwa [← wOTMetric_apply β hβ]

private lemma projError_ppaIter_all_le_of_isBigO {β α : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) {f : ℕ → ℝ} (hf : ∀ k, 1 ≤ k → 0 < f k)
    (hO : (fun k ↦ (mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k).toReal) =O[atTop] f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k ≤ ENNReal.ofReal (D * f k) := by
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp hO
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hC
  let g : ℕ → ℝ := fun k ↦
    if 1 ≤ k then (mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k).toReal / f k else 0
  let S₀ : Finset ℕ := insert 0 (Finset.range K₀)
  let D : ℝ := max C (S₀.sup' ⟨0, Finset.mem_insert_self 0 _⟩ g)
  refine ⟨D, hC_pos.le.trans (le_max_left _ _), fun k hk1 ↦ ?_⟩
  have hne : mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k ≠ ∞ :=
    mdp.projError_ppaIter_wOT_ne_top hβ hβα hpoly M hM W hW z k
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt K₀ k with hk_ge | hk_lt
  · have hbound := hK₀ k hk_ge
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg (hf k hk1).le] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hf k hk1).le)
  · have hk_mem : k ∈ S₀ := Finset.mem_insert_of_mem (Finset.mem_range.mpr hk_lt)
    have hgk : g k ≤ D := (Finset.le_sup' g hk_mem).trans (le_max_right _ _)
    dsimp only [g] at hgk
    rw [ite_eq_left hk1] at hgk
    exact (div_le_iff₀ (hf k hk1)).mp hgk

private lemma stateSupDist_ppaIter_isBigO_of_accProjError {β α C_ape : ℝ} (hβ : 0 < β)
    (hβα : β < α) (hC_ape : 0 ≤ C_ape) (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ)
    (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) {f : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n)
    (hacc : ∀ᶠ n in atTop,
      mdp.accProjError (min 1 β) (wOT β) (mdp.ppaIter M hM W hW z) n ≤
        ENNReal.ofReal (C_ape * f n))
    (htail : ∀ᶠ n : ℕ in atTop, mdp.γ ^ (min 1 β * (n : ℝ)) ≤ f n) :
    (fun n ↦ (stateSupDist (wOT β) (mdp.ppaIter M hM W hW z n) mdp.returnDist).toReal) =O[atTop]
      f := by
  have hA1 : mdp.HasLogMoment :=
    mdp.hasLogMoment_of_hasPolyMoment hβ (mdp.hasPolyMoment_mono hβ hβα.le hpoly)
  have hdist_eq : (wOTMetric β hβ).dist = wOT β :=
    funext fun μ ↦ funext fun ν ↦ wOTMetric_apply β hβ μ ν
  let E₀ : ℝ := (stateSupDist (wOT β) (mdp.ppaIter M hM W hW z 0) mdp.returnDist).toReal
  have hE₀_ne : stateSupDist (wOT β) (mdp.ppaIter M hM W hW z 0) mdp.returnDist ≠ ∞ :=
    mdp.stateSupDist_ppaIter_ne_top hβ hβα hpoly M hM W hW z 0
  rw [isBigO_iff]
  refine ⟨C_ape + E₀, ?_⟩
  filter_upwards [hf, hacc, htail] with n hfn hape htle
  have hgen := mdp.stateSupDist_le_accProjError_add_of_isConvexMetric (wOTMetric β hβ) hA1
    (by rw [hdist_eq]; exact isCHomogeneous_wOT hβ)
    (by rw [hdist_eq]; exact isRegularMetric_wOT hβ)
    (by rw [hdist_eq]; exact isConvexMetric_wOT hβ) (mdp.ppaIter M hM W hW z) n
  rw [hdist_eq] at hgen
  have hinit_le :
      ENNReal.ofReal (mdp.γ ^ (min 1 β * (n : ℝ))) *
          stateSupDist (wOT β) (mdp.ppaIter M hM W hW z 0) mdp.returnDist ≤
        ENNReal.ofReal (E₀ * f n) := by
    rw [← ENNReal.ofReal_toReal hE₀_ne, ← ENNReal.ofReal_mul (Real.rpow_nonneg mdp.γ_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm _ E₀]
    exact mul_le_mul_of_nonneg_left htle ENNReal.toReal_nonneg
  have htot :
      stateSupDist (wOT β) (mdp.ppaIter M hM W hW z n) mdp.returnDist ≤
        ENNReal.ofReal ((C_ape + E₀) * f n) := by
    refine hgen.trans ((add_le_add hape hinit_le).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hC_ape hfn) (mul_nonneg ENNReal.toReal_nonneg hfn),
      ← add_mul]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rw [ENNReal.toReal_ofReal (mul_nonneg (add_nonneg hC_ape ENNReal.toReal_nonneg) hfn)] at hreal
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hfn]
  exact hreal

private lemma stateSupDist_ppaIter_le_rpow_of_projError_le {β α r D : ℝ} (hβ : 0 < β)
    (hβα : β < α) (hr : 0 < r) (hD : 0 ≤ D) (hpoly : mdp.HasPolyMoment α)
    (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ)
    (hPE : ∀ k : ℕ, 1 ≤ k →
      mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k ≤ ENNReal.ofReal (D * (k : ℝ) ^ (-r))) :
    (fun n ↦ (stateSupDist (wOT β) (mdp.ppaIter M hM W hW z n) mdp.returnDist).toReal) =O[atTop]
      fun n ↦ (n : ℝ) ^ (-r) := by
  let c : ℝ := min 1 β
  have hc : 0 < c := lt_min zero_lt_one hβ
  have hγc_pos : 0 < mdp.γ ^ c := Real.rpow_pos_of_pos mdp.γ_pos c
  have hγc_lt : mdp.γ ^ c < 1 := Real.rpow_lt_one mdp.γ_nonneg mdp.γ_lt_one hc
  have hlog_pos : 0 < -Real.log (mdp.γ ^ c) := neg_pos.mpr (Real.log_neg hγc_pos hγc_lt)
  have htend : Tendsto (fun x : ℝ ↦ x ^ r * Real.exp (-(-Real.log (mdp.γ ^ c)) * x))
      atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r (-Real.log (mdp.γ ^ c)) hlog_pos
  have htail : ∀ᶠ n : ℕ in atTop, mdp.γ ^ (c * (n : ℝ)) ≤ (n : ℝ) ^ (-r) := by
    filter_upwards [eventually_ge_atTop 1,
      (htend.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds zero_lt_one)] with
        n hn1 hpow
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have heq : mdp.γ ^ (c * (n : ℝ)) = Real.exp (-(-Real.log (mdp.γ ^ c)) * (n : ℝ)) := by
      rw [neg_neg, Real.rpow_mul mdp.γ_nonneg, Real.rpow_def_of_pos hγc_pos]
    rw [heq, Real.rpow_neg hn_pos.le, inv_eq_one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hn_pos r), mul_comm]
    exact hpow.le
  let C_ape : ℝ := D * polylog (-r) (mdp.γ ^ c) / mdp.γ ^ c
  have hC_ape_nn : 0 ≤ C_ape :=
    div_nonneg (mul_nonneg hD (polylog_nonneg (-r) hγc_pos.le)) hγc_pos.le
  refine mdp.stateSupDist_ppaIter_isBigO_of_accProjError hβ hβα hC_ape_nn hpoly M hM W hW z
    (Eventually.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _) ?_ htail
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact mdp.accProjError_le_of_le_rpow hc hr hD (wOT β) (mdp.ppaIter M hM W hW z) hn
    fun k hk ↦ hPE k (Finset.mem_Icc.mp hk).1

private lemma projError_ppaIter_wOT_isBigO_of_Theta {β α : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W) {f g target : ℕ → ℝ}
    (hf : ∀ᶠ k in atTop, 0 < f k) (hg : ∀ᶠ k in atTop, 0 < g k)
    (hftend : Tendsto f atTop atTop)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop] f) (hW_Θ : W =Θ[atTop] g)
    (ht1 : (fun k ↦ (g k / f k) ^ (β / max 1 β)) =O[atTop] target)
    (ht2 : (fun k ↦ g k ^ (-((α - β) / max 1 β))) =O[atTop] target) :
    (fun k ↦ (mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k).toReal) =O[atTop] target := by
  have hm_pos : (0 : ℝ) < max 1 β := lt_max_of_lt_left zero_lt_one
  have hbm_pos : 0 < β / max 1 β := div_pos hβ hm_pos
  have ham_pos : 0 < (α - β) / max 1 β := div_pos (sub_pos.mpr hβα) hm_pos
  obtain ⟨c₁, hc₁, _, _, hM_bounds⟩ := isTheta_unpack_eventually
    (Eventually.of_forall fun n ↦ Nat.cast_nonneg (M n)) hf hM_Θ
  obtain ⟨c₂, hc₂, C₂, hC₂, hW_bounds⟩ := isTheta_unpack_eventually
    (Eventually.of_forall hW) hg hW_Θ
  have hev_M2 : ∀ᶠ k : ℕ in atTop, 2 ≤ M k := by
    filter_upwards [hM_bounds, tendsto_atTop.mp hftend (2 / c₁)] with k ⟨hk_lo, _⟩ hk_big
    have hle : (2 : ℝ) ≤ (M k : ℝ) := by
      calc (2 : ℝ) = c₁ * (2 / c₁) := by field_simp [hc₁.ne']
        _ ≤ c₁ * f k := mul_le_mul_of_nonneg_left hk_big hc₁.le
        _ ≤ (M k : ℝ) := hk_lo
    exact_mod_cast hle
  have hMW : ∀ᶠ k in atTop, 2 ≤ M k ∧ 0 < W k := by
    filter_upwards [hev_M2, hW_bounds, hg] with k hm2 ⟨hk_lo, _⟩ hgk
    exact ⟨hm2, lt_of_lt_of_le (mul_pos hc₂ hgk) hk_lo⟩
  have hPE := mdp.projError_ppaIter_wOT_isBigO_poly hβ hβα hpoly M hM W hW z hW_mono hMW
  have h1_O : (fun k ↦ ppaDelta M W k ^ (β / max 1 β)) =O[atTop]
      fun k ↦ (g k / f k) ^ (β / max 1 β) := by
    rw [isBigO_iff]
    refine ⟨(4 * C₂ / c₁) ^ (β / max 1 β), ?_⟩
    filter_upwards [hev_M2, hM_bounds, hW_bounds, hf, hg] with
        k hm2 ⟨hMk_lo, _⟩ ⟨_, hWk_hi⟩ hfk hgk
    have hdelta_le : ppaDelta M W k ≤ (4 * C₂ / c₁) * (g k / f k) := by
      calc ppaDelta M W k ≤ 4 * W k / (M k : ℝ) := ppaDelta_le_four_mul_div hm2 (hW k)
        _ ≤ 4 * (C₂ * g k) / (c₁ * f k) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hWk_hi zero_le_four)
              (mul_pos hc₁ hfk) hMk_lo
        _ = (4 * C₂ / c₁) * (g k / f k) := by ring
    have hpow := Real.rpow_le_rpow (ppaDelta_nonneg hW k) hdelta_le hbm_pos.le
    rw [Real.mul_rpow (by positivity) (div_nonneg hgk.le hfk.le)] at hpow
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (ppaDelta_nonneg hW k) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hgk.le hfk.le) _)]
    exact hpow
  have h2_O : (fun k ↦ W k ^ (-((α - β) / max 1 β))) =O[atTop]
      fun k ↦ g k ^ (-((α - β) / max 1 β)) := by
    rw [isBigO_iff]
    refine ⟨c₂ ^ (-((α - β) / max 1 β)), ?_⟩
    filter_upwards [hW_bounds, hg] with k ⟨hWk_lo, _⟩ hgk
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hc₂ hgk) hWk_lo (neg_nonpos.mpr ham_pos.le)
    rw [Real.mul_rpow hc₂.le hgk.le] at hpow
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hW k) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hgk.le _)]
    exact hpow
  obtain ⟨K₁, hK₁⟩ := isBigO_iff.mp ((h1_O.trans ht1))
  obtain ⟨K₂, hK₂⟩ := isBigO_iff.mp ((h2_O.trans ht2))
  refine hPE.trans (isBigO_iff.mpr ⟨max K₁ K₂, ?_⟩)
  filter_upwards [hK₁, hK₂] with k hk1 hk2
  have h1 : ppaDelta M W k ^ (β / max 1 β) ≤ max K₁ K₂ * ‖target k‖ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (ppaDelta_nonneg hW k) _)] at hk1
    exact hk1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h2 : W k ^ (-((α - β) / max 1 β)) ≤ max K₁ K₂ * ‖target k‖ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hW k) _)] at hk2
    exact hk2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [Real.norm_of_nonneg (le_max_of_le_left (Real.rpow_nonneg (ppaDelta_nonneg hW k) _))]
  exact max_le h1 h2

private lemma ppaMinIter_isBigO_of_error_isBigO_rpow {β α r : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hr : 0 < r) (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ)
    (h_err : (fun n ↦
      (stateSupDist (wOT β) (mdp.ppaIter M hM W hW z n) mdp.returnDist).toReal) =O[atTop]
      fun n ↦ (n : ℝ) ^ (-r)) :
    (fun ε : ℝ ↦ (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ (1 / ε) ^ (1 / r) := by
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp h_err
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC
  let N₁ : ℕ := max N₀ 1
  rw [isBigO_iff]
  refine ⟨(N₁ : ℝ) + 1 + C ^ (1 / r), ?_⟩
  have hmem : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε < min 1 C := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_lt_nhds (lt_min zero_lt_one hC_pos)] with ε hε_lt hε_pos
    exact ⟨Set.mem_Ioi.mp hε_pos, hε_lt⟩
  filter_upwards [hmem] with ε ⟨hε_pos, hε_lt⟩
  have hε1 : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _)
  have hεC : ε ≤ C := hε_lt.le.trans (min_le_right _ _)
  let n : ℕ := max N₁ ⌈(C / ε) ^ (1 / r)⌉₊
  have hn_N₁ : N₁ ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 1 ≤ n from (le_max_right N₀ 1).trans hn_N₁)
  have hceil : (C / ε) ^ (1 / r) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N₁ ⌈(C / ε) ^ (1 / r)⌉₊)
  have hpow_le : C / ε ≤ (n : ℝ) ^ r := by
    calc C / ε = ((C / ε) ^ (1 / r)) ^ r := by
          rw [← Real.rpow_mul (div_nonneg hC_pos.le hε_pos.le), one_div_mul_cancel hr.ne',
            Real.rpow_one]
      _ ≤ (n : ℝ) ^ r := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hceil hr.le
  have hC_bound : C * (n : ℝ) ^ (-r) ≤ ε := by
    rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn_pos r)]
    exact (div_le_iff₀ hε_pos).mp hpow_le |>.trans_eq (mul_comm _ _)
  have h_err_n := hN₀ n ((le_max_left N₀ 1).trans hn_N₁)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at h_err_n
  have h_enn : stateSupDist (wOT β) (mdp.ppaIter M hM W hW z n) mdp.returnDist ≤
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal (mdp.stateSupDist_ppaIter_ne_top hβ hβα hpoly M hM W hW z n)]
    exact ENNReal.ofReal_le_ofReal (h_err_n.trans hC_bound)
  have hmin_le : mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε ≤ n := by
    rw [ppaMinIter_def]
    exact Nat.sInf_le ⟨(le_max_right N₀ 1).trans hn_N₁, h_enn⟩
  have hn_bound : (n : ℝ) ≤ (N₁ : ℝ) + 1 + (C / ε) ^ (1 / r) := by
    have hnat : n ≤ N₁ + ⌈(C / ε) ^ (1 / r)⌉₊ :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have h1 : (n : ℝ) ≤ (N₁ : ℝ) + (⌈(C / ε) ^ (1 / r)⌉₊ : ℝ) := by exact_mod_cast hnat
    have h2 : (⌈(C / ε) ^ (1 / r)⌉₊ : ℝ) ≤ (C / ε) ^ (1 / r) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg (div_nonneg hC_pos.le hε_pos.le) _)).le
    linarith
  have h_one_le : 1 ≤ (1 / ε) ^ (1 / r) :=
    Real.one_le_rpow ((one_le_div hε_pos).mpr hε1) (by positivity)
  have h_split : (C / ε) ^ (1 / r) = C ^ (1 / r) * (1 / ε) ^ (1 / r) := by
    rw [div_eq_mul_one_div C ε, Real.mul_rpow hC_pos.le (one_div_nonneg.mpr hε_pos.le)]
  have hm_real : (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ) ≤
      ((N₁ : ℝ) + 1 + C ^ (1 / r)) * (1 / ε) ^ (1 / r) := by
    have hm1 : (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hmin_le
    calc (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ)
        ≤ (N₁ : ℝ) + 1 + C ^ (1 / r) * (1 / ε) ^ (1 / r) :=
          hm1.trans (by linarith [hn_bound, h_split])
      _ ≤ ((N₁ : ℝ) + 1) * (1 / ε) ^ (1 / r) + C ^ (1 / r) * (1 / ε) ^ (1 / r) := by
          nlinarith [h_one_le]
      _ = ((N₁ : ℝ) + 1 + C ^ (1 / r)) * (1 / ε) ^ (1 / r) := by ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact hm_real

private lemma ppaMinIter_sub_log_le_of_error_isBigO_pow {β α q : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hq0 : 0 < q) (hq1 : q < 1) (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ)
    (h_err : (fun n ↦
      (stateSupDist (wOT β) (mdp.ppaIter M hM W hW z n) mdp.returnDist).toReal) =O[atTop]
      fun n ↦ q ^ n) :
    ∃ C : ℝ, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ) ≤ Real.log ε / Real.log q + C := by
  obtain ⟨K, hK_pos, hK⟩ := isBigO_iff'.mp h_err
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hK
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  let B : ℝ := max 0 (Real.log K / (-Real.log q))
  let N₁ : ℕ := max N₀ 1
  refine ⟨(N₁ : ℝ) + B + 1, ?_⟩
  have hmem : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ε < 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_lt_nhds zero_lt_one] with ε hε_lt hε_pos
    exact ⟨Set.mem_Ioi.mp hε_pos, hε_lt⟩
  filter_upwards [hmem] with ε ⟨hε0, hε1⟩
  have hlog_pos : 0 ≤ Real.log ε / Real.log q :=
    div_nonneg_of_nonpos (Real.log_nonpos hε0.le hε1.le) hlogq.le
  let x : ℝ := Real.log ε / Real.log q + B
  have hx_nn : 0 ≤ x := add_nonneg hlog_pos (le_max_left _ _)
  let n : ℕ := max N₁ ⌈x⌉₊
  have hn_N₁ : N₁ ≤ n := le_max_left _ _
  have hx_le_n : x ≤ n := (Nat.le_ceil x).trans (by exact_mod_cast le_max_right N₁ ⌈x⌉₊)
  have hlog_bound : (n : ℝ) * Real.log q ≤ Real.log (ε / K) := by
    have hx_ge : Real.log ε / Real.log q + Real.log K / (-Real.log q) ≤ (n : ℝ) :=
      (add_le_add le_rfl (le_max_right 0 (Real.log K / (-Real.log q)))).trans hx_le_n
    have hmul := mul_le_mul_of_nonpos_right hx_ge hlogq.le
    have hcalc : (Real.log ε / Real.log q + Real.log K / (-Real.log q)) * Real.log q =
        Real.log (ε / K) := by
      rw [Real.log_div hε0.ne' hK_pos.ne', add_mul, div_mul_cancel₀ _ hlogq.ne, div_neg,
        neg_mul, div_mul_cancel₀ _ hlogq.ne, sub_eq_add_neg]
    rwa [hcalc] at hmul
  have hK_bound : K * q ^ n ≤ ε := by
    have hexp := Real.exp_le_exp.mpr hlog_bound
    rw [Real.exp_log (div_pos hε0 hK_pos), mul_comm (n : ℝ) _, ← Real.rpow_def_of_pos hq0,
      Real.rpow_natCast] at hexp
    exact (le_div_iff₀' hK_pos).mp hexp
  have h_err_n := hN₀ n ((le_max_left N₀ 1).trans hn_N₁)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg (pow_nonneg hq0.le _)] at h_err_n
  have h_enn : stateSupDist (wOT β) (mdp.ppaIter M hM W hW z n) mdp.returnDist ≤
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal (mdp.stateSupDist_ppaIter_ne_top hβ hβα hpoly M hM W hW z n)]
    exact ENNReal.ofReal_le_ofReal (h_err_n.trans hK_bound)
  have hmin_le : mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε ≤ n := by
    rw [ppaMinIter_def]
    exact Nat.sInf_le ⟨(le_max_right N₀ 1).trans hn_N₁, h_enn⟩
  have hnat : n ≤ N₁ + ⌈x⌉₊ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hm1 : (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hmin_le
  have h1 : (n : ℝ) ≤ (N₁ : ℝ) + (⌈x⌉₊ : ℝ) := by exact_mod_cast hnat
  have h2 : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_nn).le
  linarith

end PlainAnalysis

end DistributionalMDP

/-! ### 3. Theorem 15(a): Polynomial-Growth Complexity Trade-Off (`\label{thm:plain-analysis}`) -/

section PolyAnalysis

/-- Polynomial-growth time-complexity bound (`\label{thm:plain-analysis}`(a)): if
$M(n) = \Theta(n^{hr})$ with $hr > 0$, then $\mathrm{time}(n) = \mathcal{O}(n^{2hr + 1})$. -/
theorem ppaTime_isBigO_poly {r h : ℝ} (hhr : 0 < h * r) (M : ℕ → ℕ)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ (h * r)) :
    (fun n : ℕ ↦ ppaTime M n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (2 * h * r + 1) := by
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp hM_Θ.1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hC
  let S₀ : Finset ℕ := insert 0 (Finset.range (K₀ + 1))
  let D : ℝ := max (max C 1) (S₀.sup' ⟨0, Finset.mem_insert_self 0 _⟩ fun j ↦ (M j : ℝ))
  have hD_ge1 : 1 ≤ D := (le_max_right C 1).trans (le_max_left _ _)
  have hD_geC : C ≤ D := (le_max_left C 1).trans (le_max_left _ _)
  have hM_bound : ∀ k : ℕ, 1 ≤ k → (M k : ℝ) ≤ D * (k : ℝ) ^ (h * r) := by
    intro k hk1
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hrpow_ge1 : 1 ≤ (k : ℝ) ^ (h * r) := Real.one_le_rpow hk_ge1 hhr.le
    rcases le_or_gt K₀ k with hk_ge | hk_lt
    · have hck := hK₀ k hk_ge
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hck
      exact hck.trans (mul_le_mul_of_nonneg_right hD_geC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hk_mem : k ∈ S₀ := Finset.mem_insert_of_mem (Finset.mem_range.mpr (by omega))
      have hMk_le : (M k : ℝ) ≤ D :=
        (Finset.le_sup' (fun j ↦ (M j : ℝ)) hk_mem).trans (le_max_right _ _)
      exact hMk_le.trans (le_mul_of_one_le_right (by linarith) hrpow_ge1)
  rw [isBigO_iff]
  refine ⟨D * D, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsum_le : ppaTime M n ≤ D * D * (n : ℝ) ^ (2 * h * r + 1) := by
    rw [ppaTime_def]
    calc ∑ k ∈ Finset.Icc 1 n, ((if k = 1 then 1 else M (k - 1)) : ℝ) * (M k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 1 n, D * D * (n : ℝ) ^ (2 * h * r) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
          have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          have hMk : (M k : ℝ) ≤ D * (n : ℝ) ^ (h * r) :=
            (hM_bound k hk1).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg k) hkn_r hhr.le) (by linarith))
          have hMprev : ((if k = 1 then 1 else M (k - 1)) : ℝ) ≤ D * (n : ℝ) ^ (h * r) := by
            split_ifs with h1
            · exact hD_ge1.trans (le_mul_of_one_le_right (by linarith)
                (Real.one_le_rpow (by exact_mod_cast hn1) hhr.le))
            · have hk2 : 1 ≤ k - 1 := by omega
              have hkn' : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ n)
              exact (hM_bound (k - 1) hk2).trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hkn' hhr.le) (by linarith))
          calc ((if k = 1 then 1 else M (k - 1)) : ℝ) * (M k : ℝ)
              ≤ (D * (n : ℝ) ^ (h * r)) * (D * (n : ℝ) ^ (h * r)) :=
                mul_le_mul hMprev hMk (Nat.cast_nonneg _) (by positivity)
            _ = D * D * (n : ℝ) ^ (2 * h * r) := by
                rw [mul_mul_mul_comm, ← Real.rpow_add hn_pos]; congr 2; ring
      _ = D * D * (n : ℝ) ^ (2 * h * r + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            Real.rpow_add hn_pos, Real.rpow_one]; ring
  rw [Real.norm_of_nonneg (ppaTime_nonneg M n),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  exact hsum_le

namespace DistributionalMDP

section PolyTheorem

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

private lemma ppaExponent_delta_mul {β α : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ((β / α) * ppaExponent β α - ppaExponent β α) * (β / max 1 β) = -1 := by
  have hα : 0 < α := hβ.trans hβα
  have hm_pos : (0 : ℝ) < max 1 β := lt_max_of_lt_left zero_lt_one
  have hab : α - β ≠ 0 := (sub_pos.mpr hβα).ne'
  rw [ppaExponent_def]; field_simp [hβ.ne', hα.ne', hm_pos.ne', hab]; ring

private lemma ppaExponent_tail_mul {β α : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ((β / α) * ppaExponent β α) * (-((α - β) / max 1 β)) = -1 := by
  have hα : 0 < α := hβ.trans hβα
  have hm_pos : (0 : ℝ) < max 1 β := lt_max_of_lt_left zero_lt_one
  have hab : α - β ≠ 0 := (sub_pos.mpr hβα).ne'
  rw [ppaExponent_def]; field_simp [hβ.ne', hα.ne', hm_pos.ne', hab]

/-- Theorem 15(a1) (`\label{thm:plain-analysis}`): under `(A1.P\alpha)` ($\alpha > \beta > 0$),
$M(n) = \Theta(n^{hr})$, and $W(n) = \Theta(n^{\frac{\beta}{\alpha}hr})$ ($r > 0$),
the PPA $w_\beta$-error decays as $\overline{w}_\beta(\eta^{(n)}, \eta^*) = \mathcal{O}(n^{-r})$. -/
theorem ppa_wOT_error_isBigO_poly {β α r : ℝ} (hβ : 0 < β) (hβα : β < α) (hr : 0 < r)
    (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ (ppaExponent β α * r))
    (hW_Θ : (fun n : ℕ ↦ W n) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((β / α) * ppaExponent β α * r)) :
    (fun n ↦ (stateSupDist (wOT β) (mdp.ppaIter M hM W hW z n) mdp.returnDist).toReal) =O[atTop]
      fun n ↦ (n : ℝ) ^ (-r) := by
  let h : ℝ := ppaExponent β α
  have hhr : 0 < h * r := mul_pos (zero_lt_one.trans (one_lt_ppaExponent hβ hβα)) hr
  have hk_pos_ev : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < k := by
    filter_upwards [eventually_ge_atTop 1] with k hk; exact_mod_cast hk
  have ht1 :
      (fun k : ℕ ↦ ((k : ℝ) ^ ((β / α) * h * r) / (k : ℝ) ^ (h * r)) ^ (β / max 1 β))
        =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-r) := by
    rw [isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [hk_pos_ev] with k hk
    have hpow :
        ((k : ℝ) ^ ((β / α) * h * r) / (k : ℝ) ^ (h * r)) ^ (β / max 1 β) = (k : ℝ) ^ (-r) := by
      rw [← Real.rpow_sub hk, ← Real.rpow_mul hk.le]
      congr 1; have he := congrArg (· * r) (ppaExponent_delta_mul hβ hβα); linarith
    rw [hpow, one_mul]
  have ht2 :
      (fun k : ℕ ↦ ((k : ℝ) ^ ((β / α) * h * r)) ^ (-((α - β) / max 1 β)))
        =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-r) := by
    rw [isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [hk_pos_ev] with k hk
    have hpow : ((k : ℝ) ^ ((β / α) * h * r)) ^ (-((α - β) / max 1 β)) = (k : ℝ) ^ (-r) := by
      rw [← Real.rpow_mul hk.le]
      congr 1; have he := congrArg (· * r) (ppaExponent_tail_mul hβ hβα); linarith
    rw [hpow, one_mul]
  have hPE_O := mdp.projError_ppaIter_wOT_isBigO_of_Theta hβ hβα hpoly M hM W hW z hW_mono
    (by filter_upwards [hk_pos_ev] with k hk; exact Real.rpow_pos_of_pos hk _)
    (by filter_upwards [hk_pos_ev] with k hk; exact Real.rpow_pos_of_pos hk _)
    ((tendsto_rpow_atTop hhr).comp tendsto_natCast_atTop_atTop) hM_Θ hW_Θ ht1 ht2
  obtain ⟨D, hD, hPE⟩ := mdp.projError_ppaIter_all_le_of_isBigO hβ hβα hpoly M hM W hW z
    (fun k hk1 ↦ Real.rpow_pos_of_pos (by exact_mod_cast hk1) _) hPE_O
  exact mdp.stateSupDist_ppaIter_le_rpow_of_projError_le hβ hβα hr hD hpoly M hM W hW z hPE

/-- Theorem 15(a2) (`\label{thm:plain-analysis}`): under the assumptions of Theorem 15(a),
$n^*(\varepsilon) = \mathcal{O}((1/\varepsilon)^{1/r})$ as $\varepsilon \to 0^+$. -/
theorem ppaMinIter_isBigO_poly {β α r : ℝ} (hβ : 0 < β) (hβα : β < α) (hr : 0 < r)
    (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ (ppaExponent β α * r))
    (hW_Θ : (fun n : ℕ ↦ W n) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((β / α) * ppaExponent β α * r)) :
    (fun ε : ℝ ↦ (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ (1 / ε) ^ (1 / r) :=
  mdp.ppaMinIter_isBigO_of_error_isBigO_rpow hβ hβα hr hpoly M hM W hW z
    (mdp.ppa_wOT_error_isBigO_poly hβ hβα hr hpoly M hM W hW z hW_mono hM_Θ hW_Θ)

private lemma ppaTime_le_of_isBigO_rpow {r h : ℝ} (hhr : 0 < h * r) (M : ℕ → ℕ)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ (h * r)) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ppaTime M n ≤ D * (n : ℝ) ^ (2 * h * r + 1) := by
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp (ppaTime_isBigO_poly hhr M hM_Θ)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hC
  let S₀ : Finset ℕ := Finset.range (K₀ + 1)
  let D : ℝ := max C (S₀.sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K₀)⟩ (ppaTime M))
  refine ⟨D, hC_pos.trans_le (le_max_left _ _), fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [ppaTime_def, Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)), Finset.sum_empty]
    positivity
  · rcases le_or_gt K₀ n with hk_ge | hk_lt
    · have hbn := hK₀ n hk_ge
      rw [Real.norm_of_nonneg (ppaTime_nonneg M n),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hbn
      exact hbn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    · have hn_mem : n ∈ S₀ := Finset.mem_range.mpr (Nat.lt_succ_of_lt hk_lt)
      have hsup : ppaTime M n ≤ D := (Finset.le_sup' (ppaTime M) hn_mem).trans (le_max_right _ _)
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      exact hsup.trans (le_mul_of_one_le_right (hC_pos.le.trans (le_max_left _ _))
        (Real.one_le_rpow hn_ge1 (by linarith)))

/-- Theorem 15(a4) (`\label{thm:plain-analysis}`): under the assumptions of Theorem 15(a),
$\mathrm{time}(n^*(\varepsilon)) = \mathcal{O}((1/\varepsilon)^{2h + 1/r})$ as
$\varepsilon \to 0^+$. -/
theorem ppaTime_ppaMinIter_isBigO_poly {β α r : ℝ} (hβ : 0 < β) (hβα : β < α) (hr : 0 < r)
    (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ)
    (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ (ppaExponent β α * r))
    (hW_Θ : (fun n : ℕ ↦ W n) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((β / α) * ppaExponent β α * r)) :
    (fun ε : ℝ ↦ ppaTime M (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ ↦ (1 / ε) ^ (2 * ppaExponent β α + 1 / r) := by
  let h : ℝ := ppaExponent β α
  have hhr : 0 < h * r := mul_pos (zero_lt_one.trans (one_lt_ppaExponent hβ hβα)) hr
  obtain ⟨D, hD_pos, htime_le⟩ := ppaTime_le_of_isBigO_rpow hhr M hM_Θ
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp
    (mdp.ppaMinIter_isBigO_poly hβ hβα hr hpoly M hM W hW z hW_mono hM_Θ hW_Θ)
  rw [isBigO_iff]; refine ⟨D * C ^ (2 * h * r + 1), ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC] with ε hε hmin
  have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hmin
  have hexp_eq : (1 / r) * (2 * h * r + 1) = 2 * h + 1 / r := by field_simp [hr.ne']
  have hbound : ppaTime M (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε) ≤
      D * C ^ (2 * h * r + 1) * (1 / ε) ^ (2 * h + 1 / r) := by
    calc ppaTime M (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε)
        ≤ D * (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ) ^ (2 * h * r + 1) :=
          htime_le _
      _ ≤ D * (C * (1 / ε) ^ (1 / r)) ^ (2 * h * r + 1) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hmin (by linarith)) hD_pos.le
      _ = D * C ^ (2 * h * r + 1) * ((1 / ε) ^ (1 / r)) ^ (2 * h * r + 1) := by
          rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg (by positivity) _), ← mul_assoc]
      _ = D * C ^ (2 * h * r + 1) * (1 / ε) ^ (2 * h + 1 / r) := by
          rw [← Real.rpow_mul (by positivity), hexp_eq]
  rw [Real.norm_of_nonneg (ppaTime_nonneg M _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact hbound

end PolyTheorem

end DistributionalMDP

end PolyAnalysis

/-! ### 4. Theorem 15(b): Exponential-Growth Complexity Trade-Off (`\label{thm:plain-analysis}`) -/

section ExpAnalysis

private lemma ppaTime_le_of_isBigO_exp {θ h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h)
    (M : ℕ → ℕ)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (1 / θ) ^ (h * (n : ℝ))) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ppaTime M n ≤ D * (1 / θ) ^ (2 * h * (n : ℝ)) := by
  let q : ℝ := 1 / θ
  have hq1 : 1 < q := (one_lt_div hθ0).mpr hθ1
  let B : ℝ := q ^ h
  have hB1 : 1 < B := Real.one_lt_rpow hq1 hh
  have hB2_gt1 : 1 < B ^ 2 := by nlinarith
  have heq_pow : ∀ k : ℕ, q ^ (h * (k : ℝ)) = B ^ k := fun k ↦ by
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp hM_Θ.1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hC
  let S₀ : Finset ℕ := insert 0 (Finset.range (K₀ + 1))
  let D₀ : ℝ := max (max C 1) (S₀.sup' ⟨0, Finset.mem_insert_self 0 _⟩ fun j ↦ (M j : ℝ))
  have hD₀_ge1 : 1 ≤ D₀ := (le_max_right C 1).trans (le_max_left _ _)
  have hD₀_geC : C ≤ D₀ := (le_max_left C 1).trans (le_max_left _ _)
  have hM_bound : ∀ k : ℕ, (M k : ℝ) ≤ D₀ * B ^ k := by
    intro k
    have hBk_ge1 : 1 ≤ B ^ k := one_le_pow₀ hB1.le
    rcases le_or_gt K₀ k with hk_ge | hk_lt
    · have hck := hK₀ k hk_ge
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), heq_pow] at hck
      exact hck.trans (mul_le_mul_of_nonneg_right hD₀_geC (pow_nonneg (by positivity) _))
    · have hk_mem : k ∈ S₀ := Finset.mem_insert_of_mem (Finset.mem_range.mpr (by omega))
      have hMk_le : (M k : ℝ) ≤ D₀ :=
        (Finset.le_sup' (fun j ↦ (M j : ℝ)) hk_mem).trans (le_max_right _ _)
      exact hMk_le.trans (le_mul_of_one_le_right (by linarith) hBk_ge1)
  let D : ℝ := D₀ * D₀ * (B ^ 2 / (B ^ 2 - 1))
  refine ⟨D, mul_pos (by positivity) (div_pos (by positivity) (sub_pos.mpr hB2_gt1)), fun n ↦ ?_⟩
  have hsum_le : ppaTime M n ≤ D₀ * D₀ * ∑ k ∈ Finset.range (n + 1), (B ^ 2) ^ k := by
    rw [ppaTime_def, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
      (fun _ _ _ ↦ by positivity))
    have hMprev : ((if k = 1 then 1 else M (k - 1)) : ℝ) ≤ D₀ * B ^ k := by
      split_ifs
      · exact hD₀_ge1.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hB1.le))
      · exact (hM_bound (k - 1)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hB1.le (Nat.sub_le k 1)) (by linarith))
    calc ((if k = 1 then 1 else M (k - 1)) : ℝ) * (M k : ℝ)
        ≤ (D₀ * B ^ k) * (D₀ * B ^ k) :=
          mul_le_mul hMprev (hM_bound k) (Nat.cast_nonneg _) (by positivity)
      _ = D₀ * D₀ * (B ^ 2) ^ k := by rw [← pow_mul, two_mul, pow_add]; ring
  have hgeom : ∑ k ∈ Finset.range (n + 1), (B ^ 2) ^ k ≤
      (B ^ 2 / (B ^ 2 - 1)) * (1 / θ) ^ (2 * h * (n : ℝ)) := by
    rw [geom_sum_eq hB2_gt1.ne']
    have hpow2 : (B ^ 2) ^ n = (1 / θ) ^ (2 * h * (n : ℝ)) := by
      calc (B ^ 2) ^ n = q ^ (h * (2 * (n : ℝ))) := by
            rw [← pow_mul, ← Real.rpow_natCast B (2 * n), ← Real.rpow_mul (by positivity),
              Nat.cast_mul, Nat.cast_ofNat]
        _ = (1 / θ) ^ (2 * h * (n : ℝ)) := by dsimp only [q]; congr 1; ring
    calc ((B ^ 2) ^ (n + 1) - 1) / (B ^ 2 - 1)
        ≤ (B ^ 2) ^ (n + 1) / (B ^ 2 - 1) :=
          div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hB2_gt1).le
      _ = (B ^ 2 / (B ^ 2 - 1)) * (1 / θ) ^ (2 * h * (n : ℝ)) := by
          rw [pow_succ', hpow2]; ring
  calc ppaTime M n ≤ D₀ * D₀ * ∑ k ∈ Finset.range (n + 1), (B ^ 2) ^ k := hsum_le
    _ ≤ D₀ * D₀ * ((B ^ 2 / (B ^ 2 - 1)) * (1 / θ) ^ (2 * h * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = D * (1 / θ) ^ (2 * h * (n : ℝ)) := by ring

/-- Exponential-growth time-complexity bound (`\label{thm:plain-analysis}`(b)): if
$M(n) = \Theta((1/\theta)^{hn})$ with $\theta \in (0, 1)$ and $h > 0$, then
$\mathrm{time}(n) = \mathcal{O}((1/\theta)^{2hn})$. -/
theorem ppaTime_isBigO_exp {θ h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hh : 0 < h) (M : ℕ → ℕ)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (1 / θ) ^ (h * (n : ℝ))) :
    (fun n : ℕ ↦ ppaTime M n) =O[atTop] fun n : ℕ ↦ (1 / θ) ^ (2 * h * (n : ℝ)) := by
  obtain ⟨D, _, hle⟩ := ppaTime_le_of_isBigO_exp hθ0 hθ1 hh M hM_Θ
  rw [isBigO_iff]; refine ⟨D, Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (ppaTime_nonneg M n),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact hle n

namespace DistributionalMDP

section ExpTheorem

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

private lemma projError_ppaIter_wOT_le_pow_of_theta {β α θ : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k)
    (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ (ppaExponent β α * (n : ℝ)))
    (hW_Θ : (fun n : ℕ ↦ W n) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ ((β / α) * ppaExponent β α * (n : ℝ))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      mdp.projError (wOT β) (mdp.ppaIter M hM W hW z) k ≤ ENNReal.ofReal (D * θ ^ k) := by
  let h : ℝ := ppaExponent β α
  have hh0 : 0 < h := zero_lt_one.trans (one_lt_ppaExponent hβ hβα)
  have hq_pos : 0 < 1 / θ := one_div_pos.mpr hθ0
  have hq1 : 1 < 1 / θ := (one_lt_div hθ0).mpr hθ1
  have htend_M : Tendsto (fun n : ℕ ↦ (1 / θ) ^ (h * (n : ℝ))) atTop atTop := by
    have heq : (fun n : ℕ ↦ (1 / θ) ^ (h * (n : ℝ))) = fun n : ℕ ↦ ((1 / θ) ^ h) ^ n := by
      ext n; rw [Real.rpow_mul hq_pos.le, Real.rpow_natCast]
    rw [heq]; exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hq1 hh0)
  have hinv_eq : ∀ y : ℝ, (1 / θ) ^ y = θ ^ (-y) := fun y ↦ by
    rw [one_div, Real.inv_rpow hθ0.le, Real.rpow_neg hθ0.le]
  have ht1 :
      (fun k : ℕ ↦ ((1 / θ) ^ ((β / α) * h * (k : ℝ)) / (1 / θ) ^ (h * (k : ℝ))) ^ (β / max 1 β))
        =O[atTop] fun k : ℕ ↦ θ ^ k := by
    rw [isBigO_iff]; refine ⟨1, Eventually.of_forall fun k ↦ ?_⟩
    have hpow : ((1 / θ) ^ ((β / α) * h * (k : ℝ)) / (1 / θ) ^ (h * (k : ℝ))) ^ (β / max 1 β) =
        θ ^ k := by
      rw [← Real.rpow_sub hq_pos, ← Real.rpow_mul hq_pos.le, hinv_eq,
        show -(((β / α) * h * (k : ℝ) - h * (k : ℝ)) * (β / max 1 β)) =
          -(((β / α) * h - h) * (β / max 1 β)) * (k : ℝ) by ring,
        ppaExponent_delta_mul hβ hβα, neg_neg, one_mul, Real.rpow_natCast]
    rw [hpow, one_mul]
  have ht2 :
      (fun k : ℕ ↦ ((1 / θ) ^ ((β / α) * h * (k : ℝ))) ^ (-((α - β) / max 1 β)))
        =O[atTop] fun k : ℕ ↦ θ ^ k := by
    rw [isBigO_iff]; refine ⟨1, Eventually.of_forall fun k ↦ ?_⟩
    have hpow : ((1 / θ) ^ ((β / α) * h * (k : ℝ))) ^ (-((α - β) / max 1 β)) = θ ^ k := by
      rw [← Real.rpow_mul hq_pos.le, hinv_eq,
        show -(((β / α) * h * (k : ℝ)) * (-((α - β) / max 1 β))) =
          -(((β / α) * h) * (-((α - β) / max 1 β))) * (k : ℝ) by ring,
        ppaExponent_tail_mul hβ hβα, neg_neg, one_mul, Real.rpow_natCast]
    rw [hpow, one_mul]
  have hPE_O := mdp.projError_ppaIter_wOT_isBigO_of_Theta hβ hβα hpoly M hM W hW z hW_mono
    (Eventually.of_forall fun n ↦ Real.rpow_pos_of_pos hq_pos _)
    (Eventually.of_forall fun n ↦ Real.rpow_pos_of_pos hq_pos _)
    htend_M hM_Θ hW_Θ ht1 ht2
  exact mdp.projError_ppaIter_all_le_of_isBigO hβ hβα hpoly M hM W hW z
    (fun k _ ↦ pow_pos hθ0 k) hPE_O

/-- Theorem 15(b1) (`\label{thm:plain-analysis}`): under `(A1.P\alpha)` ($\alpha > \beta > 0$),
$M(n) = \Theta((1/\theta)^{hn})$, and $W(n) = \Theta((1/\theta)^{\frac{\beta}{\alpha}hn})$
with $\theta \in (\gamma^c, 1)$ ($c = \min\{1, \beta\}$),
$\overline{w}_\beta(\eta^{(n)}, \eta^*) = \mathcal{O}(\theta^n)$. -/
theorem ppa_wOT_error_isBigO_exp {β α θ : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hθgt : mdp.γ ^ min 1 β < θ) (hθ1 : θ < 1) (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ)
    (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ (ppaExponent β α * (n : ℝ)))
    (hW_Θ : (fun n : ℕ ↦ W n) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ ((β / α) * ppaExponent β α * (n : ℝ))) :
    (fun n ↦ (stateSupDist (wOT β) (mdp.ppaIter M hM W hW z n) mdp.returnDist).toReal) =O[atTop]
      fun n ↦ θ ^ n := by
  let c : ℝ := min 1 β
  have hγc_pos : 0 < mdp.γ ^ c := Real.rpow_pos_of_pos mdp.γ_pos c
  have hθ0 : 0 < θ := hγc_pos.trans hθgt
  obtain ⟨D, hD, hPE⟩ :=
    mdp.projError_ppaIter_wOT_le_pow_of_theta hβ hβα hθ0 hθ1 hpoly M hM W hW z hW_mono hM_Θ hW_Θ
  let C_ape : ℝ := D / (1 - mdp.γ ^ c / θ)
  have hC_ape_nn : 0 ≤ C_ape := div_nonneg hD (sub_pos.mpr ((div_lt_one hθ0).mpr hθgt)).le
  refine mdp.stateSupDist_ppaIter_isBigO_of_accProjError hβ hβα hC_ape_nn hpoly M hM W hW z
    (Eventually.of_forall fun n ↦ pow_nonneg hθ0.le n) ?_ ?_
  · exact Eventually.of_forall fun n ↦
      mdp.accProjError_le_of_le_pow_gt hθgt hD (wOT β) (mdp.ppaIter M hM W hW z) n
        fun k hk ↦ hPE k (Finset.mem_Icc.mp hk).1
  · exact Eventually.of_forall fun n ↦ by
      rw [Real.rpow_mul mdp.γ_nonneg, Real.rpow_natCast]
      exact pow_le_pow_left₀ hγc_pos.le hθgt.le n

/-- Theorem 15(b2) (`\label{thm:plain-analysis}`): under the assumptions of Theorem 15(b),
$n^*(\varepsilon) \le \frac{\log \varepsilon}{\log \theta} + \mathcal{O}(1)$ as
$\varepsilon \to 0^+$. -/
theorem ppaMinIter_sub_log_isBigO_exp {β α θ : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hθgt : mdp.γ ^ min 1 β < θ) (hθ1 : θ < 1) (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ)
    (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ (ppaExponent β α * (n : ℝ)))
    (hW_Θ : (fun n : ℕ ↦ W n) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ ((β / α) * ppaExponent β α * (n : ℝ))) :
    ∃ C : ℝ, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ) ≤ Real.log ε / Real.log θ + C := by
  have hθ0 : 0 < θ := (Real.rpow_pos_of_pos mdp.γ_pos _).trans hθgt
  exact mdp.ppaMinIter_sub_log_le_of_error_isBigO_pow hβ hβα hθ0 hθ1 hpoly M hM W hW z
    (mdp.ppa_wOT_error_isBigO_exp hβ hβα hθgt hθ1 hpoly M hM W hW z hW_mono hM_Θ hW_Θ)

private lemma ppaTime_ppaMinIter_isBigO_of_sub_log_le {β θ q h : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hh : 0 < h) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (1 / θ) ^ (h * (n : ℝ)))
    (hmin_le : ∃ C : ℝ, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ) ≤ Real.log ε / Real.log q + C) :
    (fun ε : ℝ ↦ ppaTime M (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ ↦ (1 / ε) ^ (2 * h * Real.log θ / Real.log q) := by
  obtain ⟨D, hD_pos, htime_le⟩ := ppaTime_le_of_isBigO_exp hθ0 hθ1 hh M hM_Θ
  obtain ⟨C, hC_ev⟩ := hmin_le
  have hlog_invθ_pos : 0 < Real.log (1 / θ) := Real.log_pos ((one_lt_div hθ0).mpr hθ1)
  have hcoef_pos : 0 < 2 * h * Real.log (1 / θ) := by positivity
  let K : ℝ := D * Real.exp (2 * h * Real.log (1 / θ) * C)
  rw [isBigO_iff]; refine ⟨K, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hC_ev] with ε hε hmin
  have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
  have hpow_le :
      (1 / θ) ^ (2 * h * (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ)) ≤
        Real.exp (2 * h * Real.log (1 / θ) * C) *
          (1 / ε) ^ (2 * h * Real.log θ / Real.log q) := by
    have hexp_le :
        (1 / θ) ^ (2 * h * (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ)) ≤
          Real.exp (2 * h * Real.log (1 / θ) * (Real.log ε / Real.log q + C)) := by
      rw [Real.rpow_def_of_pos (one_div_pos.mpr hθ0)]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hmin hcoef_pos.le])
    refine hexp_le.trans_eq ?_
    have hlog_invθ : Real.log (1 / θ) = -Real.log θ := by simp [Real.log_inv]
    have hlog_invε : Real.log ε = -Real.log (1 / ε) := by simp [Real.log_inv]
    rw [mul_add, Real.exp_add, mul_comm (Real.exp _), Real.rpow_def_of_pos (one_div_pos.mpr hε_pos)]
    congr 2; rw [hlog_invθ, hlog_invε]; ring
  have hbound : ppaTime M (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε) ≤
      K * (1 / ε) ^ (2 * h * Real.log θ / Real.log q) := by
    calc ppaTime M (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε)
        ≤ D * (1 / θ) ^ (2 * h * (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε : ℝ)) :=
          htime_le _
      _ ≤ D * (Real.exp (2 * h * Real.log (1 / θ) * C) *
            (1 / ε) ^ (2 * h * Real.log θ / Real.log q)) :=
          mul_le_mul_of_nonneg_left hpow_le hD_pos.le
      _ = K * (1 / ε) ^ (2 * h * Real.log θ / Real.log q) := by ring
  rw [Real.norm_of_nonneg (ppaTime_nonneg M _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact hbound

/-- Theorem 15(b4) (`\label{thm:plain-analysis}`): under the assumptions of Theorem 15(b),
$\mathrm{time}(n^*(\varepsilon)) = \mathcal{O}((1/\varepsilon)^{2h})$ as $\varepsilon \to 0^+$. -/
theorem ppaTime_ppaMinIter_isBigO_exp {β α θ : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hθgt : mdp.γ ^ min 1 β < θ) (hθ1 : θ < 1) (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ)
    (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ (ppaExponent β α * (n : ℝ)))
    (hW_Θ : (fun n : ℕ ↦ W n) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ ((β / α) * ppaExponent β α * (n : ℝ))) :
    (fun ε : ℝ ↦ ppaTime M (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ε : ℝ ↦ (1 / ε) ^ (2 * ppaExponent β α) := by
  have hθ0 : 0 < θ := (Real.rpow_pos_of_pos mdp.γ_pos _).trans hθgt
  have hh0 : 0 < ppaExponent β α := zero_lt_one.trans (one_lt_ppaExponent hβ hβα)
  have hlogθ : Real.log θ ≠ 0 := (Real.log_neg hθ0 hθ1).ne
  have hexp : 2 * ppaExponent β α * Real.log θ / Real.log θ = 2 * ppaExponent β α := by
    field_simp [hlogθ]
  simpa only [hexp] using mdp.ppaTime_ppaMinIter_isBigO_of_sub_log_le hθ0 hθ1 hh0 M hM W hW z
    hM_Θ (mdp.ppaMinIter_sub_log_isBigO_exp hβ hβα hθgt hθ1 hpoly M hM W hW z hW_mono hM_Θ hW_Θ)

end ExpTheorem

end DistributionalMDP

end ExpAnalysis

/-! ### 5. Slow Exponential Regime ($\theta \in (0, \gamma^c)$) Sharp Bound and Counterexample -/

section SlowExponentialRegime

namespace DistributionalMDP

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- Sharp complexity bound in the slow exponential regime $\theta \in (0, \gamma^c)$
(Section 4.1, line 667): $\mathrm{time}(n^*(\varepsilon)) =
\mathcal{O}((1/\varepsilon)^{2 h \log(\theta) / \log(\gamma^c)})$, restoring the factor of $2$
omitted in `arXiv:2407.14175v1`. -/
theorem ppaTime_ppaMinIter_isBigO_exp_lt {β α θ : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hθ0 : 0 < θ) (hθlt : θ < mdp.γ ^ min 1 β) (hpoly : mdp.HasPolyMoment α) (M : ℕ → ℕ)
    (hM : ∀ k, 1 ≤ M k) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z : ℝ) (hW_mono : Monotone W)
    (hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ (ppaExponent β α * (n : ℝ)))
    (hW_Θ : (fun n : ℕ ↦ W n) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ ((β / α) * ppaExponent β α * (n : ℝ))) :
    (fun ε : ℝ ↦ ppaTime M (mdp.ppaMinIter β (mdp.ppaIter M hM W hW z) ε))
      =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ (1 / ε) ^ (2 * ppaExponent β α * Real.log θ / Real.log (mdp.γ ^ min 1 β)) := by
  let c : ℝ := min 1 β
  have hc : 0 < c := lt_min zero_lt_one hβ
  have hγc_pos : 0 < mdp.γ ^ c := Real.rpow_pos_of_pos mdp.γ_pos c
  have hγc_lt : mdp.γ ^ c < 1 := Real.rpow_lt_one mdp.γ_nonneg mdp.γ_lt_one hc
  have hθ1 : θ < 1 := hθlt.trans hγc_lt
  have hh0 : 0 < ppaExponent β α := zero_lt_one.trans (one_lt_ppaExponent hβ hβα)
  obtain ⟨D, hD, hPE⟩ :=
    mdp.projError_ppaIter_wOT_le_pow_of_theta hβ hβα hθ0 hθ1 hpoly M hM W hW z hW_mono hM_Θ hW_Θ
  let C_ape : ℝ := D / (mdp.γ ^ c / θ - 1)
  have hC_ape_nn : 0 ≤ C_ape := div_nonneg hD (sub_pos.mpr ((one_lt_div hθ0).mpr hθlt)).le
  have h_err :
      (fun n ↦ (stateSupDist (wOT β) (mdp.ppaIter M hM W hW z n) mdp.returnDist).toReal)
        =O[atTop] fun n ↦ (mdp.γ ^ c) ^ n := by
    refine mdp.stateSupDist_ppaIter_isBigO_of_accProjError hβ hβα hC_ape_nn hpoly M hM W hW z
      (Eventually.of_forall fun n ↦ pow_nonneg hγc_pos.le n) ?_ ?_
    · exact Eventually.of_forall fun n ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul mdp.γ_nonneg]
        exact mdp.accProjError_le_of_le_pow_lt hθ0 hθlt hD (wOT β) (mdp.ppaIter M hM W hW z) n
          fun k hk ↦ hPE k (Finset.mem_Icc.mp hk).1
    · exact Eventually.of_forall fun n ↦ by rw [Real.rpow_mul mdp.γ_nonneg, Real.rpow_natCast]
  have hmin_le :=
    mdp.ppaMinIter_sub_log_le_of_error_isBigO_pow hβ hβα hγc_pos hγc_lt hpoly M hM W hW z h_err
  exact mdp.ppaTime_ppaMinIter_isBigO_of_sub_log_le hθ0 hθ1 hh0 M hM W hW z hM_Θ hmin_le

end DistributionalMDP

/-- Counterexample to the slow-regime bound with the factor of $2$ omitted (Section 4.1, line 667):
for the one-state, one-action MDP with $\gamma = 1/2$, reward $\delta_0$, $\beta = 1$, $\alpha = 2$,
$\theta = 1/32 \in (0, \gamma^1)$, $z = 1$, $M(0) = 1$, $M(k) = 1024^k + 1$ ($k \ge 1$), and
$W(k) = 32^k$, all standing and moment hypotheses hold while
$\mathrm{time}(n^*(\varepsilon)) \neq \mathcal{O}((1/\varepsilon)^{h \log(\theta)/\log(\gamma^1)})$
as $\varepsilon \to 0^+$. -/
theorem exists_mdp_not_ppaTime_isBigO_half_exp :
    ∃ (mdp : DistributionalMDP Unit Unit) (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ M k)
      (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k) (z θ : ℝ),
      0 < θ ∧ θ < mdp.γ ^ (1 : ℝ) ∧ mdp.HasPolyMoment 2 ∧
      Monotone M ∧ Monotone W ∧ M 0 = 1 ∧ (∀ k, 0 < W k) ∧
      ((fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (1 / θ) ^ (ppaExponent 1 2 * (n : ℝ))) ∧
      ((fun n : ℕ ↦ W n) =Θ[atTop]
        fun n : ℕ ↦ (1 / θ) ^ (((1 : ℝ) / 2) * ppaExponent 1 2 * (n : ℝ))) ∧
      ¬ ((fun ε : ℝ ↦ ppaTime M (mdp.ppaMinIter 1 (mdp.ppaIter M hM W hW z) ε))
          =O[nhdsWithin 0 (Set.Ioi 0)]
          fun ε : ℝ ↦ (1 / ε) ^ (ppaExponent 1 2 * Real.log θ / Real.log (mdp.γ ^ (1 : ℝ)))) := by
  let mdp : DistributionalMDP Unit Unit :=
    ⟨fun _ _ ↦ PMF.pure (), fun _ ↦ PMF.pure (), 1 / 2, by norm_num, by norm_num,
      fun _ _ _ ↦ diracProb 0⟩
  let M : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 1024 ^ k + 1
  have hM : ∀ k, 1 ≤ M k := fun k ↦ by
    dsimp only [M]; split_ifs; exacts [le_rfl, Nat.le_add_left 1 _]
  let W : ℕ → ℝ := fun k ↦ (32 : ℝ) ^ k
  have hW : ∀ k, 0 ≤ W k := fun k ↦ by dsimp only [W]; positivity
  let z : ℝ := 1
  let θ : ℝ := 1 / 32
  have hθ0 : 0 < θ := by norm_num [θ]
  have hθlt : θ < mdp.γ ^ (1 : ℝ) := by norm_num [θ, mdp]
  have hpoly : mdp.HasPolyMoment 2 := by
    rw [mdp.hasPolyMoment_def]; intro _ _ _
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by simp) ENNReal.ofReal_ne_top
      (0 : ℝ)]
    simp [mdp]
  have hM_mono : Monotone M := monotone_nat_of_le_succ fun k ↦ by
    cases k with
    | zero => simp [M]
    | succ m =>
      dsimp only [M]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) 1
  have hW_mono : Monotone W := monotone_nat_of_le_succ fun k ↦ by
    dsimp only [W]; rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 32) k]
  have hM0 : M 0 = 1 := by simp [M]
  have hW_pos : ∀ k, 0 < W k := fun k ↦ by dsimp only [W]; positivity
  have hexp_val : ppaExponent 1 2 = 2 := by norm_num [ppaExponent_def]
  have hM_Θ : (fun n : ℕ ↦ (M n : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ (ppaExponent 1 2 * (n : ℝ)) := by
    have hrhs : (fun n : ℕ ↦ (1 / θ) ^ (ppaExponent 1 2 * (n : ℝ))) =
        fun n : ℕ ↦ (1024 : ℝ) ^ n := by
      ext n
      rw [hexp_val, show 1 / θ = (32 : ℝ) by norm_num [θ], Real.rpow_mul (by norm_num),
        Real.rpow_ofNat, Real.rpow_natCast]
      norm_num
    rw [hrhs]; refine ⟨?_, ?_⟩
    · refine isBigO_iff.mpr ⟨2, Eventually.of_forall fun n ↦ ?_⟩
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
      cases n with
      | zero => simp [M]
      | succ k =>
        simp only [M, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
          Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1024) (n := k + 1)]
    · refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ ?_⟩
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
      cases n <;> simp only [M, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] <;> linarith
  have hW_Θ : (fun n : ℕ ↦ W n) =Θ[atTop]
      fun n : ℕ ↦ (1 / θ) ^ (((1 : ℝ) / 2) * ppaExponent 1 2 * (n : ℝ)) := by
    have hrhs : (fun n : ℕ ↦ (1 / θ) ^ (((1 : ℝ) / 2) * ppaExponent 1 2 * (n : ℝ))) = W := by
      ext n; rw [hexp_val, show (1 : ℝ) / 2 * 2 * (n : ℝ) = (n : ℝ) by ring, Real.rpow_natCast]
      norm_num [θ, W]
    rw [hrhs]
  refine ⟨mdp, M, hM, W, hW, z, θ, hθ0, hθlt, hpoly, hM_mono, hW_mono, hM0, hW_pos, hM_Θ, hW_Θ,
    ?_⟩
  have hdbo_dirac : ∀ x : ℝ, mdp.dbo (fun _ ↦ diracProb x) () = diracProb ((1 / 2) * x) := by
    intro x; apply ProbabilityMeasure.toMeasure_injective
    rw [DistributionalMDP.dbo_apply_measure]
    simp [mdp, DistributionalMDP.transitionEWeight_def, Measure.dirac_conv_dirac]
  have hret : mdp.returnDist () = diracProb 0 := by
    have hfix : mdp.dbo (fun _ ↦ diracProb 0) = fun _ ↦ diracProb 0 :=
      funext fun u ↦ by cases u; simpa using hdbo_dirac 0
    have hlog : mdp.HasLogMoment := mdp.hasLogMoment_of_hasPolyMoment (by norm_num) hpoly
    exact (congrFun ((mdp.eq_returnDist_of_dbo_eq hlog).mp hfix) ()).symm
  let η := mdp.ppaIter M hM W hW z
  have hPE : ∀ k : ℕ, 1 ≤ k →
      mdp.projError (wOT 1) η k ≤ ENNReal.ofReal (8 * (1 / 32 : ℝ) ^ k) := by
    intro k hk1
    have hm2 : 2 ≤ M k := by
      dsimp only [M]; rw [ite_eq_right (by omega : k ≠ 0)]
      exact Nat.succ_le_succ (Nat.one_le_pow k 1024 (by norm_num))
    have hsupp : ∀ s a s', ∀ᵐ r ∂(mdp.r s a s' : Measure ℝ),
        r / (1 - mdp.γ) ∈ Set.Icc (z - W k) (z + W k) := fun _ _ _ ↦ by
      dsimp only [mdp]; rw [coe_diracProb]
      have hms : MeasurableSet {r : ℝ | r / (1 - 1 / 2) ∈ Set.Icc (z - W k) (z + W k)} :=
        measurableSet_Icc.preimage (by fun_prop)
      rw [ae_dirac_iff hms]
      have hW_ge1 : (1 : ℝ) ≤ W k := one_le_pow₀ (by norm_num)
      dsimp only [z]; norm_num; exact ⟨by linarith, by linarith⟩
    have hle := mdp.projError_ppaIter_wOT_le_bounded zero_lt_one M hM W hW z hW_mono hk1 hm2 hsupp
    have hdelta : ppaDelta M W k ^ ((1 : ℝ) / max 1 1) = 2 * (1 / 32 : ℝ) ^ k := by
      have hk0 : k ≠ 0 := by omega
      have hM_eq : ((M k : ℝ) - 1) = (32 : ℝ) ^ k * (32 : ℝ) ^ k := by
        dsimp only [M]
        rw [ite_eq_right hk0, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_pow]
        norm_num [← mul_pow]
      rw [max_self, div_self one_ne_zero, Real.rpow_one, ppaDelta_of_two_le hm2, hM_eq]
      dsimp only [W]; rw [one_div, inv_pow]; field_simp [pow_ne_zero k (by norm_num : (32 : ℝ) ≠ 0)]
    refine hle.trans_eq ?_
    rw [hdelta, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul zero_le_four]; congr 1; ring
  have hw_iter_le : ∀ n : ℕ,
      wOT 1 (η n ()) (diracProb ((1 / 2 : ℝ) ^ n)) ≤
        ENNReal.ofReal ((8 / 15 : ℝ) * ((1 / 2 : ℝ) ^ n - (1 / 32 : ℝ) ^ n)) := by
    intro n
    induction n with
    | zero =>
      simp only [η, DistributionalMDP.ppaIter_zero, z, pow_zero, sub_self, mul_zero,
        ENNReal.ofReal_zero]
      exact ((wOT_eq_zero_iff zero_lt_one _ _).mpr rfl).le
    | succ n ih =>
      have hPE_n : wOT 1 (η (n + 1) ()) (mdp.dbo (η n) ()) ≤
          ENNReal.ofReal (8 * (1 / 32 : ℝ) ^ (n + 1)) := by
        have hstep : wOT 1 (η (n + 1) ()) (mdp.dbo (η n) ()) ≤
            mdp.projError (wOT 1) η (n + 1) := by
          rw [DistributionalMDP.projError_def, Nat.add_sub_cancel]
          exact le_stateSupDist (wOT 1) (η (n + 1)) (mdp.dbo (η n)) ()
        exact hstep.trans (hPE (n + 1) (by omega))
      have hdbo_le :
          wOT 1 (mdp.dbo (η n) ()) (diracProb ((1 / 2 : ℝ) ^ (n + 1))) ≤
            ENNReal.ofReal (1 / 2) * wOT 1 (η n ()) (diracProb ((1 / 2 : ℝ) ^ n)) := by
        rw [show diracProb ((1 / 2 : ℝ) ^ (n + 1)) =
          mdp.dbo (fun _ ↦ diracProb ((1 / 2 : ℝ) ^ n)) () by rw [hdbo_dirac, pow_succ']]
        have hcon := mdp.stateSupDist_dbo_le_of_isInfConvex (isCHomogeneous_wOT zero_lt_one)
          (isRegularMetric_wOT zero_lt_one) (isConvexMetric_wOT zero_lt_one).isInfConvex
          (η n) (fun _ ↦ diracProb ((1 / 2 : ℝ) ^ n))
        have hsup_eq : stateSupDist (wOT 1) (η n) (fun _ ↦ diracProb ((1 / 2 : ℝ) ^ n)) =
            wOT 1 (η n ()) (diracProb ((1 / 2 : ℝ) ^ n)) := by
          rw [stateSupDist_def]; exact Finset.sup_singleton
        refine (le_stateSupDist (wOT 1) (mdp.dbo (η n)) _ ()).trans (hcon.trans_eq ?_)
        rw [hsup_eq, show min (1 : ℝ) 1 = 1 by norm_num, Real.rpow_one]
      have hdiff_nn : 0 ≤ (8 / 15 : ℝ) * ((1 / 2 : ℝ) ^ n - (1 / 32 : ℝ) ^ n) :=
        mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) n))
      have hrec : 8 * (1 / 32 : ℝ) ^ (n + 1) +
          (1 / 2 : ℝ) * ((8 / 15 : ℝ) * ((1 / 2 : ℝ) ^ n - (1 / 32 : ℝ) ^ n)) =
          (8 / 15 : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) - (1 / 32 : ℝ) ^ (n + 1)) := by
        rw [pow_succ' (1 / 32 : ℝ) n, pow_succ' (1 / 2 : ℝ) n]; ring
      calc wOT 1 (η (n + 1) ()) (diracProb ((1 / 2 : ℝ) ^ (n + 1)))
          ≤ wOT 1 (η (n + 1) ()) (mdp.dbo (η n) ()) +
              wOT 1 (mdp.dbo (η n) ()) (diracProb ((1 / 2 : ℝ) ^ (n + 1))) :=
            wOT_triangle zero_lt_one _ _ _
        _ ≤ ENNReal.ofReal (8 * (1 / 32 : ℝ) ^ (n + 1)) + ENNReal.ofReal (1 / 2) *
              ENNReal.ofReal ((8 / 15 : ℝ) * ((1 / 2 : ℝ) ^ n - (1 / 32 : ℝ) ^ n)) :=
            add_le_add hPE_n (hdbo_le.trans (mul_le_mul_right ih _))
        _ = ENNReal.ofReal ((8 / 15 : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) - (1 / 32 : ℝ) ^ (n + 1))) := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
              (mul_nonneg (by norm_num) hdiff_nn), hrec]
  have hdist_dirac : ∀ x : ℝ, wOT 1 (diracProb x) (diracProb 0) = ENNReal.ofReal |x| := fun x ↦ by
    rw [wOT_diracProb_right_eq_lintegral zero_lt_one, coe_diracProb, lintegral_dirac]
    simp [edist_dist]
  have hsup_eq : ∀ n : ℕ,
      stateSupDist (wOT 1) (η n) mdp.returnDist = wOT 1 (η n ()) (diracProb 0) := fun n ↦ by
    rw [stateSupDist_def, Finset.univ_unique, Finset.sup_singleton, hret]
  have hlower : ∀ n : ℕ,
      ENNReal.ofReal ((7 / 15 : ℝ) * (1 / 2 : ℝ) ^ n) ≤
        stateSupDist (wOT 1) (η n) mdp.returnDist := fun n ↦ by
    rw [hsup_eq n]
    have htri : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤
        ENNReal.ofReal ((8 / 15 : ℝ) * (1 / 2 : ℝ) ^ n) + wOT 1 (η n ()) (diracProb 0) := by
      rw [show ENNReal.ofReal ((1 / 2 : ℝ) ^ n) =
        wOT 1 (diracProb ((1 / 2 : ℝ) ^ n)) (diracProb 0) by
          rw [hdist_dirac, abs_of_nonneg (by positivity)]]
      refine (wOT_triangle zero_lt_one _ (η n ()) _).trans (add_le_add ?_ le_rfl)
      rw [wOT_symm]
      refine (hw_iter_le n).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [show (0 : ℝ) ≤ (1 / 32 : ℝ) ^ n by positivity]
    rw [show ENNReal.ofReal ((1 / 2 : ℝ) ^ n) =
        ENNReal.ofReal ((8 / 15 : ℝ) * (1 / 2 : ℝ) ^ n) +
          ENNReal.ofReal ((7 / 15 : ℝ) * (1 / 2 : ℝ) ^ n) by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring] at htri
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp htri
  have hupper : ∀ n : ℕ,
      stateSupDist (wOT 1) (η n) mdp.returnDist ≤
        ENNReal.ofReal ((23 / 15 : ℝ) * (1 / 2 : ℝ) ^ n) := fun n ↦ by
    rw [hsup_eq n]
    calc wOT 1 (η n ()) (diracProb 0)
        ≤ wOT 1 (η n ()) (diracProb ((1 / 2 : ℝ) ^ n)) +
            wOT 1 (diracProb ((1 / 2 : ℝ) ^ n)) (diracProb 0) :=
          wOT_triangle zero_lt_one _ _ _
      _ ≤ ENNReal.ofReal ((8 / 15 : ℝ) * (1 / 2 : ℝ) ^ n) + ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          refine add_le_add ((hw_iter_le n).trans (ENNReal.ofReal_le_ofReal ?_)) ?_
          · linarith [show (0 : ℝ) ≤ (1 / 32 : ℝ) ^ n by positivity]
          · rw [hdist_dirac, abs_of_nonneg (by positivity)]
      _ = ENNReal.ofReal ((23 / 15 : ℝ) * (1 / 2 : ℝ) ^ n) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  let ε : ℕ → ℝ := fun m ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m
  have hmin_ge : ∀ m : ℕ, m + 1 ≤ mdp.ppaMinIter 1 η (ε m) := by
    intro m
    let S_ε := {n : ℕ | 1 ≤ n ∧ stateSupDist (wOT 1) (η n) mdp.returnDist ≤ ENNReal.ofReal (ε m)}
    have hmem_top : m + 3 ∈ S_ε := by
      refine ⟨by omega, (hupper (m + 3)).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      dsimp only [ε]; rw [pow_add, show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]
    have hmin_mem := Nat.sInf_mem ⟨m + 3, hmem_top⟩
    change mdp.ppaMinIter 1 η (ε m) ∈ S_ε at hmin_mem
    by_contra hlt; push Not at hlt
    have hle_m : mdp.ppaMinIter 1 η (ε m) ≤ m := by omega
    have hpow_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ mdp.ppaMinIter 1 η (ε m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_m
    have hreal : (7 / 15 : ℝ) * (1 / 2 : ℝ) ^ mdp.ppaMinIter 1 η (ε m) ≤ ε m :=
      (ENNReal.ofReal_le_ofReal_iff (by dsimp only [ε]; positivity)).mp
        ((hlower (mdp.ppaMinIter 1 η (ε m))).trans hmin_mem.2)
    dsimp only [ε] at hreal
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]
  intro hO
  have htend_ε : Tendsto ε atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m ↦ by simp only [Set.mem_Ioi, ε]; positivity⟩
    simpa [ε] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 4 : ℝ)
  obtain ⟨C, _, hC⟩ := isBigO_iff'.mp (hO.comp_tendsto htend_ε)
  have hexp_eq : ppaExponent 1 2 * Real.log θ / Real.log (mdp.γ ^ (1 : ℝ)) = 10 := by
    rw [hexp_val, Real.rpow_one, show θ = (1 / 2 : ℝ) ^ (5 : ℕ) by norm_num [θ], Real.log_pow]
    have hlog_half : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
    dsimp only [mdp]; field_simp [hlog_half]; norm_num
  have htend_big : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (10 * m)) atTop atTop := by
    have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (10 * m)) = fun m : ℕ ↦ ((2 : ℝ) ^ 10) ^ m := by
      ext m; rw [← pow_mul]
    rw [heq]; exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨m, hm1, hm_bound, hm_big⟩ := ((eventually_ge_atTop 1).and
    (hC.and (tendsto_atTop.mp htend_big (C * (4 : ℝ) ^ 10 / 1024 + 1)))).exists
  have htime_lo : 1024 * (2 : ℝ) ^ (20 * m) ≤ ppaTime M (mdp.ppaMinIter 1 η (ε m)) := by
    have hterm : ((if m + 1 = 1 then 1 else M m) : ℝ) * (M (m + 1) : ℝ) ≤ ppaTime M (m + 1) := by
      rw [ppaTime_def]
      exact Finset.single_le_sum (f := fun k ↦ ((if k = 1 then 1 else M (k - 1)) : ℝ) * (M k : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hm0 : m ≠ 0 := by omega
    have hne1 : m + 1 ≠ 1 := by omega
    have hM_m : (1024 : ℝ) ^ m ≤ (M m : ℝ) := by dsimp only [M]; rw [ite_eq_right hm0]; norm_num
    have hM_succ : 1024 * (1024 : ℝ) ^ m ≤ (M (m + 1) : ℝ) := by
      dsimp only [M]
      rw [ite_eq_right (Nat.succ_ne_zero m), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, pow_succ']
      linarith
    have hprod : 1024 * (2 : ℝ) ^ (20 * m) ≤
        ((if m + 1 = 1 then 1 else M m) : ℝ) * (M (m + 1) : ℝ) := by
      rw [ite_eq_right hne1, show (2 : ℝ) ^ (20 * m) = (1024 : ℝ) ^ m * (1024 : ℝ) ^ m by
        rw [← mul_pow, show (1024 : ℝ) * 1024 = 2 ^ 20 by norm_num, ← pow_mul]]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1024) m]
    exact hprod.trans (hterm.trans (ppaTime_mono M (hmin_ge m)))
  have htime_hi : ppaTime M (mdp.ppaMinIter 1 η (ε m)) ≤ C * (4 ^ 10 * (2 : ℝ) ^ (10 * m)) := by
    have heq_rhs :
        (1 / ε m) ^ (ppaExponent 1 2 * Real.log θ / Real.log (mdp.γ ^ (1 : ℝ))) =
          (4 : ℝ) ^ 10 * (2 : ℝ) ^ (10 * m) := by
      rw [hexp_eq, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [ε]
      rw [show 1 / ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m) = 4 * (2 : ℝ) ^ m by
        rw [one_div_pow]; field_simp, mul_pow, ← pow_mul, mul_comm m 10]
    dsimp only [Function.comp_def] at hm_bound
    rw [Real.norm_of_nonneg (ppaTime_nonneg M _), Real.norm_of_nonneg (Real.rpow_nonneg
      (by dsimp only [ε]; positivity) _), heq_rhs] at hm_bound
    exact hm_bound
  have hpow20 : (2 : ℝ) ^ (20 * m) = (2 : ℝ) ^ (10 * m) * (2 : ℝ) ^ (10 * m) := by
    rw [← pow_add, show 10 * m + 10 * m = 20 * m by ring]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (10 * m) := by positivity
  have hmul_big : (C * (4 : ℝ) ^ 10 / 1024 + 1) * (1024 * (2 : ℝ) ^ (10 * m)) ≤
      (2 : ℝ) ^ (10 * m) * (1024 * (2 : ℝ) ^ (10 * m)) :=
    mul_le_mul_of_nonneg_right hm_big (by positivity)
  linarith [htime_lo, htime_hi, hpow20]

end SlowExponentialRegime

end Papers.arxiv_2407_14175
