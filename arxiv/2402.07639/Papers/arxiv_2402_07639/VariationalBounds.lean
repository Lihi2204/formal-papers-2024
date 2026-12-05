module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Weingarten, Zohar Yakhini, Moshe
   Butman, Ran Gilad-Bachrach, "Tighter Bounds on the Information Bottleneck with Application to
   Deep Learning", arXiv:2402.07639 (v1), https://arxiv.org/abs/2402.07639. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import Papers.arxiv_2402_07639.Bounds

import Mathlib.Tactic

/-!
# Variational Upper Bound (VUB) and Tightness over VIB

Variational Information Bottleneck objective $L_{\mathrm{VIB}}$, Variational Upper Bound
$L_{\mathrm{VUB}}$ (`eq:l_vub`), proof that $L_{\mathrm{IB}} \le L_{\mathrm{VUB}}$, non-strict
and strict tightness $L_{\mathrm{VUB}} \le L_{\mathrm{VIB}}$ and $L_{\mathrm{VUB}} <
L_{\mathrm{VIB}}$ over discrete label spaces, a discrete counterexample to the printed `+ min`
sign in `eq:l_ub`, and a continuous differential-entropy sharpness counterexample.

## Main declarations

- `Papers.«arxiv-2402.07639».vibObjective`, `Papers.«arxiv-2402.07639».vubObjective`.
- `Papers.«arxiv-2402.07639».ibObjective_le_vibObjective`,
  `Papers.«arxiv-2402.07639».ibObjective_le_vubObjective`,
  `Papers.«arxiv-2402.07639».vubObjective_le_vibObjective`,
  `Papers.«arxiv-2402.07639».vubObjective_lt_vibObjective`.
- `Papers.«arxiv-2402.07639».printedLUB`,
  `Papers.«arxiv-2402.07639».exists_printedLUB_sign_counterexample`,
  `Papers.«arxiv-2402.07639».exists_continuous_negative_condEntropy_counterexample`.

## Source correspondence

In `arxiv_version.tex` (`arXiv:2402.07639v1`):
- Section 2.3 & Section 3 (`arxiv_version.tex:341-350, 374-380`): `vibObjective`,
  `ibObjective_le_vibObjective`.
- Section 3.2, equation `eq:l_vub` (`arxiv_version.tex:462-477`): `vubObjective`,
  `ibObjective_le_vubObjective`.
- Section 3.4 (`arxiv_version.tex:509-511`): `vubObjective_le_vibObjective`,
  `vubObjective_lt_vibObjective`.
- Section 3.1, equation `eq:l_ub` (`arxiv_version.tex:452-460`) and Section 3.4
  (`arxiv_version.tex:510`): `printedLUB`, `exists_printedLUB_sign_counterexample`,
  `exists_continuous_negative_condEntropy_counterexample` (see `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2402_07639

section VariationalObjectives

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Variational Information Bottleneck (VIB) upper bound
$L_{\mathrm{VIB}}(\beta) = \beta \mathbb{E}_X[D_{\mathrm{KL}}(e(\cdot \mid X) \Vert r)] -
\sum_{x, y, z} p^*(x, y) e(z \mid x) \log c(y \mid z)$ (`arxiv_version.tex:341-350, 374-380`). -/
def vibObjective (β : ℝ) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (r : PMF Z) : ℝ :=
  β * priorKLExpectation pXY e r + decoderCrossEntropy pXY e c

/-- Definitional unfolding of `vibObjective`. -/
lemma vibObjective_def (β : ℝ) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (r : PMF Z) :
    vibObjective β pXY e c r =
      β * priorKLExpectation pXY e r + decoderCrossEntropy pXY e c := rfl

/-- Variational Upper Bound (VUB)
$L_{\mathrm{VUB}}(\beta) = L_{\mathrm{VIB}}(\beta) - \min\{H_{p^*}(Y), H_c(Y \mid Z)\}$
(`eq:l_vub`, `arxiv_version.tex:470-477`). -/
def vubObjective (β : ℝ) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (r : PMF Z) : ℝ :=
  vibObjective β pXY e c r -
    min (pmfShannonEntropyReal (ibTargetY pXY)) (decoderCondEntropy pXY e c)

/-- Definitional unfolding of `vubObjective`. -/
lemma vubObjective_def (β : ℝ) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (r : PMF Z) :
    vubObjective β pXY e c r =
      vibObjective β pXY e c r -
        min (pmfShannonEntropyReal (ibTargetY pXY)) (decoderCondEntropy pXY e c) := rfl

/-- **Main VUB Upper Bound (`eq:l_vub`, `arxiv_version.tex:470-477`)**: for every $\beta \ge 0$,
joint source `pXY`, stochastic encoder `e`, variational classifier `c`, and variational prior `r`
satisfying support coverage, $L_{\mathrm{IB}}(\beta, p_{XY}, e) \le
L_{\mathrm{VUB}}(\beta, p_{XY}, e, c, r)$. -/
theorem ibObjective_le_vubObjective
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {β : ℝ} (hβ : 0 ≤ β)
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) (r : PMF Z)
    (hsuppR : (ibMarginalZ pXY e).support ⊆ r.support)
    (hsuppC : ∀ (x : X) (y : Y) (z : Z), pXY (x, y) ≠ 0 → e x z ≠ 0 → c z y ≠ 0) :
    ibObjective β pXY e ≤ vubObjective β pXY e c r := by
  rw [vubObjective_def, vibObjective_def]
  exact ibObjective_le_upperBound hβ pXY e c r hsuppR hsuppC

/-- **Non-strict discrete tightness (Section 3.4, `arxiv_version.tex:509-511`)**: over any discrete
target space `Y`, $L_{\mathrm{VUB}}(\beta, p_{XY}, e, c, r) \le
L_{\mathrm{VIB}}(\beta, p_{XY}, e, c, r)$ unconditionally. -/
theorem vubObjective_le_vibObjective (β : ℝ) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (r : PMF Z) :
    vubObjective β pXY e c r ≤ vibObjective β pXY e c r := by
  rw [vubObjective_def]
  have hmin : 0 ≤ min (pmfShannonEntropyReal (ibTargetY pXY)) (decoderCondEntropy pXY e c) :=
    le_min (pmfShannonEntropyReal_nonneg (ibTargetY pXY)) (decoderCondEntropy_nonneg pXY e c)
  linarith

/-- **Baseline VIB Upper Bound (`arxiv_version.tex:341-350`)**: $L_{\mathrm{IB}}(\beta, p_{XY}, e)
\le L_{\mathrm{VIB}}(\beta, p_{XY}, e, c, r)$ for all $\beta \ge 0$. -/
theorem ibObjective_le_vibObjective
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {β : ℝ} (hβ : 0 ≤ β)
    (pXY : PMF (X × Y)) (e : DiscreteChannel X Z) (c : DiscreteChannel Z Y) (r : PMF Z)
    (hsuppR : (ibMarginalZ pXY e).support ⊆ r.support)
    (hsuppC : ∀ (x : X) (y : Y) (z : Z), pXY (x, y) ≠ 0 → e x z ≠ 0 → c z y ≠ 0) :
    ibObjective β pXY e ≤ vibObjective β pXY e c r :=
  (ibObjective_le_vubObjective hβ pXY e c r hsuppR hsuppC).trans
    (vubObjective_le_vibObjective β pXY e c r)

/-- **Strict tightness of VUB over VIB (Section 3.4, `arxiv_version.tex:509-511`)**: whenever
$H_{p^*}(Y) > 0$ and $H_c(Y \mid Z) > 0$, VUB is strictly tighter than VIB:
$L_{\mathrm{IB}} \le L_{\mathrm{VUB}} < L_{\mathrm{VIB}}$. -/
theorem vubObjective_lt_vibObjective (β : ℝ) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (r : PMF Z)
    (hY : 0 < pmfShannonEntropyReal (ibTargetY pXY))
    (hC : 0 < decoderCondEntropy pXY e c) :
    vubObjective β pXY e c r < vibObjective β pXY e c r := by
  rw [vubObjective_def]
  have hmin : 0 < min (pmfShannonEntropyReal (ibTargetY pXY)) (decoderCondEntropy pXY e c) :=
    lt_min hY hC
  linarith

end VariationalObjectives

section ErrataAndSharpness

private lemma pmfShannonEntropyReal_uniformBool :
    pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool]
  simp [PMF.uniformFintype_apply, Real.negMulLog, Real.log_inv]
  ring

/-- Printed `eq:l_ub` expression in `arxiv_version.tex:452-457` (with $\beta$ restored on the KL
term) having `+ min{H_{p^*}(Y), H_c(Y | Z)}` instead of `- min{...}`. -/
def printedLUB {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (β : ℝ) (pXY : PMF (X × Y)) (e : DiscreteChannel X Z)
    (c : DiscreteChannel Z Y) (r : PMF Z) : ℝ :=
  vibObjective β pXY e c r +
    min (pmfShannonEntropyReal (ibTargetY pXY)) (decoderCondEntropy pXY e c)

/-- **Errata witness for `eq:l_ub` (`arxiv_version.tex:456`)**: on a uniform binary source
$(X, Y) \sim \mathrm{Uniform}(\mathrm{Bool} \times \mathrm{Bool})$ with identity encoder
$e(z \mid x) = \mathbf{1}_{z = x}$, uniform classifier $c(\cdot \mid z) =
\mathrm{Uniform}(\mathrm{Bool})$, uniform prior $r = \mathrm{Uniform}(\mathrm{Bool})$, and
$\beta = 1$, we have $L_{\mathrm{IB}} = L_{\mathrm{VUB}} = \log 2$, whereas `printedLUB` equals
$3 \log 2$, exceeding `vubObjective` by $2 \log 2 > 0$. -/
theorem exists_printedLUB_sign_counterexample :
    ∃ (pXY : PMF (Bool × Bool)) (e : DiscreteChannel Bool Bool)
      (c : DiscreteChannel Bool Bool) (r : PMF Bool),
      0 < printedLUB 1 pXY e c r - vubObjective 1 pXY e c r := by
  refine ⟨PMF.uniformFintype (Bool × Bool), fun x ↦ PMF.pure x,
    fun _ ↦ PMF.uniformFintype Bool, PMF.uniformFintype Bool, ?_⟩
  rw [printedLUB, vubObjective_def]
  have hhalf : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
  have hY : pmfShannonEntropyReal (ibTargetY (PMF.uniformFintype (Bool × Bool))) = Real.log 2 := by
    have heq : ibTargetY (PMF.uniformFintype (Bool × Bool)) = PMF.uniformFintype Bool := by
      ext y
      rw [ibTargetY_apply, Fintype.sum_bool]
      simp only [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool]
      norm_num
      exact hhalf
    rw [heq, pmfShannonEntropyReal_uniformBool]
  have hC : decoderCondEntropy (PMF.uniformFintype (Bool × Bool))
      (fun x ↦ PMF.pure x) (fun _ ↦ PMF.uniformFintype Bool) = Real.log 2 := by
    rw [decoderCondEntropy_eq_sum_marginalZ]
    have hmarg : ibMarginalZ (PMF.uniformFintype (Bool × Bool)) (fun x ↦ PMF.pure x) =
        PMF.uniformFintype Bool := by
      ext z
      rw [ibMarginalZ_def, channelOutputPMF_apply_fintype, Fintype.sum_bool]
      simp only [ibSourceX_apply, Fintype.sum_bool, PMF.uniformFintype_apply,
        Fintype.card_prod, Fintype.card_bool, PMF.pure_apply]
      cases z <;> simp [hhalf]
    simp_rw [hmarg, pmfShannonEntropyReal_uniformBool, ← Finset.sum_mul]
    rw [Fintype.sum_bool]
    simp only [PMF.uniformFintype_apply, Fintype.card_bool, ENNReal.toReal_inv]
    norm_num
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hY, hC, min_self]
  linarith

/-- **Continuous differential entropy sharpness witness (`arxiv_version.tex:510`)**: for a
Gaussian conditional distribution $\mathcal{N}(0, 1/100)$ on $\mathbb{R}$, Lebesgue differential
entropy is strictly negative (`diffEntropy (gaussianReal 0 (1 / 100)) < 0`), showing that in the
continuous setting $\min\{H(Y), h_c(Y \mid Z)\}$ can be negative unless $h_c(Y \mid Z) \ge 0$. -/
theorem exists_continuous_negative_condEntropy_counterexample :
    ∃ (v : ℝ≥0), v ≠ 0 ∧ diffEntropy (gaussianReal 0 v) < (0 : EReal) := by
  have hv : ((100 : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero (by norm_num)
  refine ⟨(100 : ℝ≥0)⁻¹, hv, ?_⟩
  rw [diffEntropy_gaussianReal 0 hv]
  norm_cast
  have hlt : 2 * Real.pi * Real.exp 1 * (((100 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) < 1 := by
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have hexp_b := Real.exp_bound (x := 1) (n := 2) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp_b
    have hexp : Real.exp 1 ≤ 3 := by
      have habs := (abs_le.mp hexp_b).2
      norm_num at habs
      linarith
    push_cast
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * (((100 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) < 0 :=
    Real.log_neg (by positivity) hlt
  linarith

end ErrataAndSharpness

end Papers.arxiv_2402_07639

end
