module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Papazov, Scott Pesme, Nicolas
   Flammarion, "Leveraging Continuous Time to Understand Momentum When Training Diagonal Linear
   Networks", arXiv:2403.05293 (v1), https://arxiv.org/abs/2403.05293v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2403_05293.ContinuousFlow
public import Papers.arxiv_2403_05293.ScalarZeros

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pole-Crossing Integral Quantities, Lemma 1, and Non-Vanishing MGF Formulas

This module formalizes the integral quantities,
Section 3.2 Lemma 1 (`lemma_integral_quantities`), the asymptotic coordinate-limit identities
(`mgfAlphaPlus_abs_eq`, `mgfAlphaMinus_abs_eq`, `balancedness_limit_eq_mgf`), and the non-vanishing
simplified formulas from Appendix C.4 (`mgfIPlus_ofLp_eq_lam_integral_of_pos`,
`mgfIMinus_ofLp_eq_lam_integral_of_pos`) of Papazov, Pesme, and Flammarion (`arXiv:2403.05293v1`),
building on `ContinuousFlow.lean` and `ScalarZeros.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Integral quantities**: `mgfOmegaPlus`,
  `mgfOmegaMinus`, `mgfParityPlus`, `mgfParityMinus`, `mgfCrossingPlus`, `mgfCrossingMinus`,
  `mgfBigLambdaPlus`, `mgfBigLambdaMinus`, `mgfIPlus`, `mgfIMinus`, `mgfPerturbedInit`.
- **Lemma 1 and trajectory characterisation**:
  `wPlus_nonnegZeroFinset_finite`, `wMinus_nonnegZeroFinset_finite`, `lemma_integral_quantities`,
  `mgfAlphaPlus_abs_eq`, `mgfAlphaMinus_abs_eq`, `balancedness_limit_eq_mgf`.
- **Non-vanishing regime (Appendix C.4)**:
  `mgfIPlus_ofLp_eq_lam_integral_of_pos`, `mgfIMinus_ofLp_eq_lam_integral_of_pos`.

## Source correspondence

- Section 3.2 Lemma 1 (`\label{IntegralQuantities}`, `Sections/Implicit_Bias.tex:95-100`) and
  Appendix C.3 (`\label{integral_formulas}`,
  `Appendix_Sections/Continuous-Time_Theorems.tex:201-443`): `mgfOmegaPlus`, `mgfOmegaMinus`,
  `mgfParityPlus`, `mgfParityMinus`, `mgfCrossingPlus`, `mgfCrossingMinus`, `mgfBigLambdaPlus`,
  `mgfBigLambdaMinus`, `mgfIPlus`, `mgfIMinus`, `mgfPerturbedInit`,
  `wPlus_nonnegZeroFinset_finite`, `wMinus_nonnegZeroFinset_finite`, `lemma_integral_quantities`,
  `mgfAlphaPlus_abs_eq`, `mgfAlphaMinus_abs_eq`, `balancedness_limit_eq_mgf`.
- Appendix C.4 (`\label{app:main_mgf}`, `Continuous-Time_Theorems.tex:471-513`):
  `mgfIPlus_ofLp_eq_lam_integral_of_pos`, `mgfIMinus_ofLp_eq_lam_integral_of_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05293

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval RealInnerProductSpace Topology

/-! ### 1. MGF Integral Quantities and Perturbed Initialisation -/

section IntegralQuantitiesDefs

/-- Integral quantity $\Omega_+$. -/
noncomputable def mgfOmegaPlus {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    let w : ℝ → ℝ := fun s ↦ (wPlus (u s) (v s)).ofLp i;
    let poles : Finset ℝ := nonnegZeroFinset w;
    limUnder atTop fun τ : ℝ ↦
      cauchyPVOn poles (fun t ↦ modifiedPVOn lam poles (fun s ↦
        (deriv w s / w s) ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t) τ

theorem mgfOmegaPlus_def {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfOmegaPlus lam u v = WithLp.toLp 2 fun i ↦
      let w : ℝ → ℝ := fun s ↦ (wPlus (u s) (v s)).ofLp i;
      let poles : Finset ℝ := nonnegZeroFinset w;
      limUnder atTop fun τ : ℝ ↦
        cauchyPVOn poles (fun t ↦ modifiedPVOn lam poles (fun s ↦
          (deriv w s / w s) ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t) τ := by
  rfl

@[simp, grind =]
theorem mgfOmegaPlus_ofLp {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mgfOmegaPlus lam u v).ofLp i =
      limUnder atTop fun τ : ℝ ↦
        cauchyPVOn (nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i))
          (fun t ↦ modifiedPVOn lam (nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i))
            (fun s ↦
              (deriv (fun r ↦ (wPlus (u r) (v r)).ofLp i) s / (wPlus (u s) (v s)).ofLp i) ^ 2 *
                Real.exp (-(t - s) / lam) *
                Real.sign ((wPlus (u t) (v t)).ofLp i * (wPlus (u s) (v s)).ofLp i)) t) τ := by
  rfl

/-- Integral quantity $\Omega_-$. -/
noncomputable def mgfOmegaMinus {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    let w : ℝ → ℝ := fun s ↦ (wMinus (u s) (v s)).ofLp i;
    let poles : Finset ℝ := nonnegZeroFinset w;
    limUnder atTop fun τ : ℝ ↦
      cauchyPVOn poles (fun t ↦ modifiedPVOn lam poles (fun s ↦
        (deriv w s / w s) ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t) τ

theorem mgfOmegaMinus_def {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfOmegaMinus lam u v = WithLp.toLp 2 fun i ↦
      let w : ℝ → ℝ := fun s ↦ (wMinus (u s) (v s)).ofLp i;
      let poles : Finset ℝ := nonnegZeroFinset w;
      limUnder atTop fun τ : ℝ ↦
        cauchyPVOn poles (fun t ↦ modifiedPVOn lam poles (fun s ↦
          (deriv w s / w s) ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t) τ := by
  rfl

@[simp, grind =]
theorem mgfOmegaMinus_ofLp {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mgfOmegaMinus lam u v).ofLp i =
      limUnder atTop fun τ : ℝ ↦
        cauchyPVOn (nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i))
          (fun t ↦ modifiedPVOn lam (nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i))
            (fun s ↦
              (deriv (fun r ↦ (wMinus (u r) (v r)).ofLp i) s / (wMinus (u s) (v s)).ofLp i) ^ 2 *
                Real.exp (-(t - s) / lam) *
                Real.sign ((wMinus (u t) (v t)).ofLp i * (wMinus (u s) (v s)).ofLp i)) t) τ := by
  rfl

/-- Pole-parity vector $P_+ \in \{0, 1\}^d$ counting the parity of zeros of $w_{+, i}$ on
$[0, \infty)$. -/
noncomputable def mgfParityPlus {d : ℕ} (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    if (nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i)).card % 2 = 1 then (1 : ℝ) else 0

theorem mgfParityPlus_def {d : ℕ} (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfParityPlus u v = WithLp.toLp 2 fun i ↦
      if (nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i)).card % 2 = 1 then
        (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem mgfParityPlus_ofLp {d : ℕ} (u v : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mgfParityPlus u v).ofLp i =
      if (nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i)).card % 2 = 1 then
        (1 : ℝ) else 0 := by rfl

theorem mgfParityPlus_ofLp_eq_zero_of_ne_zero {d : ℕ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    {i : Fin d} (hne : ∀ t ≥ 0, (wPlus (u t) (v t)).ofLp i ≠ 0) :
    (mgfParityPlus u v).ofLp i = 0 := by
  rw [mgfParityPlus_ofLp, nonnegZeroFinset_eq_empty_of_ne_zero hne]; simp

/-- Pole-parity vector $P_- \in \{0, 1\}^d$ counting the parity of zeros of $w_{-, i}$ on
$[0, \infty)$. -/
noncomputable def mgfParityMinus {d : ℕ} (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    if (nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i)).card % 2 = 1 then (1 : ℝ) else 0

theorem mgfParityMinus_def {d : ℕ} (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfParityMinus u v = WithLp.toLp 2 fun i ↦
      if (nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i)).card % 2 = 1 then
        (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem mgfParityMinus_ofLp {d : ℕ} (u v : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mgfParityMinus u v).ofLp i =
      if (nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i)).card % 2 = 1 then
        (1 : ℝ) else 0 := by rfl

theorem mgfParityMinus_ofLp_eq_zero_of_ne_zero {d : ℕ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    {i : Fin d} (hne : ∀ t ≥ 0, (wMinus (u t) (v t)).ofLp i ≠ 0) :
    (mgfParityMinus u v).ofLp i = 0 := by
  rw [mgfParityMinus_ofLp, nonnegZeroFinset_eq_empty_of_ne_zero hne]; simp

/-- Pairwise pole-interaction vector $Q_+$ (`Continuous-Time_Theorems.tex:390`). -/
noncomputable def mgfCrossingPlus {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    let L := (nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i)).sort (· ≤ ·);
    (-2 : ℝ) * ∑ a : Fin L.length, ∑ b : Fin L.length,
      if a < b then (-1 : ℝ) ^ (b.1 - a.1) * (1 - Real.exp (-(L[b.1] - L[a.1]) / lam)) else 0

theorem mgfCrossingPlus_def {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfCrossingPlus lam u v = WithLp.toLp 2 fun i ↦
      let L := (nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i)).sort (· ≤ ·);
      (-2 : ℝ) * ∑ a : Fin L.length, ∑ b : Fin L.length,
        if a < b then
          (-1 : ℝ) ^ (b.1 - a.1) * (1 - Real.exp (-(L[b.1] - L[a.1]) / lam))
        else 0 := by rfl

@[simp, grind =]
theorem mgfCrossingPlus_ofLp {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mgfCrossingPlus lam u v).ofLp i =
      (-2 : ℝ) * ∑ a : Fin ((nonnegZeroFinset (fun s ↦
          (wPlus (u s) (v s)).ofLp i)).sort (· ≤ ·)).length,
        ∑ b : Fin ((nonnegZeroFinset (fun s ↦
            (wPlus (u s) (v s)).ofLp i)).sort (· ≤ ·)).length,
          if a < b then
            (-1 : ℝ) ^ (b.1 - a.1) *
              (1 - Real.exp (-(((nonnegZeroFinset (fun s ↦
                (wPlus (u s) (v s)).ofLp i)).sort (· ≤ ·))[b.1] -
                ((nonnegZeroFinset (fun s ↦
                  (wPlus (u s) (v s)).ofLp i)).sort (· ≤ ·))[a.1]) / lam))
          else 0 := by rfl

theorem mgfCrossingPlus_ofLp_eq_zero_of_ne_zero {d : ℕ} {lam : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hne : ∀ t ≥ 0, (wPlus (u t) (v t)).ofLp i ≠ 0) :
    (mgfCrossingPlus lam u v).ofLp i = 0 := by
  have hlen : ((nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i)).sort
      (· ≤ ·)).length = 0 := by
    rw [nonnegZeroFinset_eq_empty_of_ne_zero hne, Finset.sort_empty, List.length_nil]
  rw [mgfCrossingPlus_ofLp, mul_eq_zero]
  exact Or.inr (Finset.sum_eq_zero fun a _ ↦ Fin.elim0 (Fin.cast hlen a))

/-- Pairwise pole-interaction vector $Q_-$ (`Continuous-Time_Theorems.tex:390`). -/
noncomputable def mgfCrossingMinus {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    let L := (nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i)).sort (· ≤ ·);
    (-2 : ℝ) * ∑ a : Fin L.length, ∑ b : Fin L.length,
      if a < b then (-1 : ℝ) ^ (b.1 - a.1) * (1 - Real.exp (-(L[b.1] - L[a.1]) / lam)) else 0

theorem mgfCrossingMinus_def {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfCrossingMinus lam u v = WithLp.toLp 2 fun i ↦
      let L := (nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i)).sort (· ≤ ·);
      (-2 : ℝ) * ∑ a : Fin L.length, ∑ b : Fin L.length,
        if a < b then
          (-1 : ℝ) ^ (b.1 - a.1) * (1 - Real.exp (-(L[b.1] - L[a.1]) / lam))
        else 0 := by rfl

@[simp, grind =]
theorem mgfCrossingMinus_ofLp {d : ℕ} (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mgfCrossingMinus lam u v).ofLp i =
      (-2 : ℝ) * ∑ a : Fin ((nonnegZeroFinset (fun s ↦
          (wMinus (u s) (v s)).ofLp i)).sort (· ≤ ·)).length,
        ∑ b : Fin ((nonnegZeroFinset (fun s ↦
            (wMinus (u s) (v s)).ofLp i)).sort (· ≤ ·)).length,
          if a < b then
            (-1 : ℝ) ^ (b.1 - a.1) *
              (1 - Real.exp (-(((nonnegZeroFinset (fun s ↦
                (wMinus (u s) (v s)).ofLp i)).sort (· ≤ ·))[b.1] -
                ((nonnegZeroFinset (fun s ↦
                  (wMinus (u s) (v s)).ofLp i)).sort (· ≤ ·))[a.1]) / lam))
          else 0 := by rfl

theorem mgfCrossingMinus_ofLp_eq_zero_of_ne_zero {d : ℕ} {lam : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hne : ∀ t ≥ 0, (wMinus (u t) (v t)).ofLp i ≠ 0) :
    (mgfCrossingMinus lam u v).ofLp i = 0 := by
  have hlen : ((nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i)).sort
      (· ≤ ·)).length = 0 := by
    rw [nonnegZeroFinset_eq_empty_of_ne_zero hne, Finset.sort_empty, List.length_nil]
  rw [mgfCrossingMinus_ofLp, mul_eq_zero]
  exact Or.inr (Finset.sum_eq_zero fun a _ ↦ Fin.elim0 (Fin.cast hlen a))

private lemma mul_pos_of_continuousOn_ne_zero {w : ℝ → ℝ} {T₀ : ℝ}
    (hcont : ContinuousOn w (Ici T₀)) (hne : ∀ t ≥ T₀, w t ≠ 0) :
    ∀ t ≥ T₀, ∀ s ≥ T₀, 0 < w t * w s := by
  intro t ht s hs
  have hsame : ∀ r ≥ T₀, 0 < w T₀ * w r := fun r hr ↦ by
    rcases lt_or_gt_of_ne (hne T₀ le_rfl) with h0 | h0
    · have hr_neg : w r < 0 := by
        by_contra hge; push Not at hge
        rcases intermediate_value_Icc hr (hcont.mono Icc_subset_Ici_self) ⟨h0.le, hge⟩ with
          ⟨c, hc, hwc⟩
        exact hne c hc.1 hwc
      exact mul_pos_of_neg_of_neg h0 hr_neg
    · have hr_pos : 0 < w r := by
        by_contra hle; push Not at hle
        rcases intermediate_value_Icc' hr (hcont.mono Icc_subset_Ici_self) ⟨hle, h0.le⟩ with
          ⟨c, hc, hwc⟩
        exact hne c hc.1 hwc
      exact mul_pos h0 hr_pos
  have hmul := mul_pos (hsame t ht) (hsame s hs)
  have h0sq : 0 < w T₀ ^ 2 := sq_pos_of_ne_zero (hne T₀ le_rfl)
  have hrew : w T₀ * w t * (w T₀ * w s) = w T₀ ^ 2 * (w t * w s) := by ring
  rw [hrew] at hmul
  exact (mul_pos_iff_of_pos_left h0sq).mp hmul

/-- Sign-flip penalty vector $\Lambda_+$. -/
noncomputable def mgfBigLambdaPlus {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    -(2 / lam) * (∫ t in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t,
      if (wPlus (u t) (v t)).ofLp i * (wPlus (u s) (v s)).ofLp i < 0 then
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
      else 0) + (mgfParityPlus u v).ofLp i + (mgfCrossingPlus lam u v).ofLp i

theorem mgfBigLambdaPlus_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfBigLambdaPlus X y lam u v = WithLp.toLp 2 fun i ↦
      -(2 / lam) * (∫ t in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t,
        if (wPlus (u t) (v t)).ofLp i * (wPlus (u s) (v s)).ofLp i < 0 then
          (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
        else 0) + (mgfParityPlus u v).ofLp i + (mgfCrossingPlus lam u v).ofLp i := by rfl

@[simp, grind =]
theorem mgfBigLambdaPlus_ofLp {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mgfBigLambdaPlus X y lam u v).ofLp i =
      -(2 / lam) * (∫ t in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t,
        if (wPlus (u t) (v t)).ofLp i * (wPlus (u s) (v s)).ofLp i < 0 then
          (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
        else 0) + (mgfParityPlus u v).ofLp i + (mgfCrossingPlus lam u v).ofLp i := by rfl

theorem mgfBigLambdaPlus_ofLp_eq_zero_of_ne_zero {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hcont : ContinuousOn (fun t ↦ (wPlus (u t) (v t)).ofLp i) (Ici 0))
    (hne : ∀ t ≥ 0, (wPlus (u t) (v t)).ofLp i ≠ 0) :
    (mgfBigLambdaPlus X y lam u v).ofLp i = 0 := by
  have hpos := mul_pos_of_continuousOn_ne_zero hcont hne
  have hint0 : ∀ t ∈ Ioi (0 : ℝ), (∫ s in (0 : ℝ)..t,
      if (wPlus (u t) (v t)).ofLp i * (wPlus (u s) (v s)).ofLp i < 0 then
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
      else 0) = 0 := fun t (ht : 0 < t) ↦ by
    have hcongr : EqOn (fun s ↦
        if (wPlus (u t) (v t)).ofLp i * (wPlus (u s) (v s)).ofLp i < 0 then
          (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
        else 0) (fun _ ↦ (0 : ℝ)) (uIcc 0 t) := fun s hs ↦ by
      rw [uIcc_of_le ht.le] at hs
      exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (lt_asymm (hpos t ht.le s hs.1) hlt)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [mgfBigLambdaPlus_ofLp, setIntegral_eq_zero_of_forall_eq_zero hint0,
    mgfParityPlus_ofLp_eq_zero_of_ne_zero hne, mgfCrossingPlus_ofLp_eq_zero_of_ne_zero hne]
  ring

/-- Sign-flip penalty vector $\Lambda_-$. -/
noncomputable def mgfBigLambdaMinus {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (2 / lam) * (∫ t in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t,
      if (wMinus (u t) (v t)).ofLp i * (wMinus (u s) (v s)).ofLp i < 0 then
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
      else 0) + (mgfParityMinus u v).ofLp i + (mgfCrossingMinus lam u v).ofLp i

theorem mgfBigLambdaMinus_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfBigLambdaMinus X y lam u v = WithLp.toLp 2 fun i ↦
      (2 / lam) * (∫ t in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t,
        if (wMinus (u t) (v t)).ofLp i * (wMinus (u s) (v s)).ofLp i < 0 then
          (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
        else 0) + (mgfParityMinus u v).ofLp i + (mgfCrossingMinus lam u v).ofLp i := by rfl

@[simp, grind =]
theorem mgfBigLambdaMinus_ofLp {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mgfBigLambdaMinus X y lam u v).ofLp i =
      (2 / lam) * (∫ t in Ioi (0 : ℝ), ∫ s in (0 : ℝ)..t,
        if (wMinus (u t) (v t)).ofLp i * (wMinus (u s) (v s)).ofLp i < 0 then
          (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
        else 0) + (mgfParityMinus u v).ofLp i + (mgfCrossingMinus lam u v).ofLp i := by rfl

theorem mgfBigLambdaMinus_ofLp_eq_zero_of_ne_zero {n d : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hcont : ContinuousOn (fun t ↦ (wMinus (u t) (v t)).ofLp i) (Ici 0))
    (hne : ∀ t ≥ 0, (wMinus (u t) (v t)).ofLp i ≠ 0) :
    (mgfBigLambdaMinus X y lam u v).ofLp i = 0 := by
  have hpos := mul_pos_of_continuousOn_ne_zero hcont hne
  have hint0 : ∀ t ∈ Ioi (0 : ℝ), (∫ s in (0 : ℝ)..t,
      if (wMinus (u t) (v t)).ofLp i * (wMinus (u s) (v s)).ofLp i < 0 then
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
      else 0) = 0 := fun t (ht : 0 < t) ↦ by
    have hcongr : EqOn (fun s ↦
        if (wMinus (u t) (v t)).ofLp i * (wMinus (u s) (v s)).ofLp i < 0 then
          (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
        else 0) (fun _ ↦ (0 : ℝ)) (uIcc 0 t) := fun s hs ↦ by
      rw [uIcc_of_le ht.le] at hs
      exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (lt_asymm (hpos t ht.le s hs.1) hlt)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [mgfBigLambdaMinus_ofLp, setIntegral_eq_zero_of_forall_eq_zero hint0,
    mgfParityMinus_ofLp_eq_zero_of_ne_zero hne, mgfCrossingMinus_ofLp_eq_zero_of_ne_zero hne]
  ring

/-- Combined integral quantity $I_+ = \Omega_+ + \Lambda_+$. -/
noncomputable def mgfIPlus {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  mgfOmegaPlus lam u v + mgfBigLambdaPlus X y lam u v

theorem mgfIPlus_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfIPlus X y lam u v = mgfOmegaPlus lam u v + mgfBigLambdaPlus X y lam u v := by rfl

@[simp, grind =]
theorem mgfIPlus_ofLp {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mgfIPlus X y lam u v).ofLp i =
      (mgfOmegaPlus lam u v).ofLp i + (mgfBigLambdaPlus X y lam u v).ofLp i := by rfl

/-- Combined integral quantity $I_- = \Omega_- + \Lambda_-$. -/
noncomputable def mgfIMinus {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  mgfOmegaMinus lam u v + mgfBigLambdaMinus X y lam u v

theorem mgfIMinus_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfIMinus X y lam u v = mgfOmegaMinus lam u v + mgfBigLambdaMinus X y lam u v := by rfl

@[simp, grind =]
theorem mgfIMinus_ofLp {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mgfIMinus X y lam u v).ofLp i =
      (mgfOmegaMinus lam u v).ofLp i + (mgfBigLambdaMinus X y lam u v).ofLp i := by rfl

/-- Perturbed initialisation vector $\tilde{\theta}_0$. -/
noncomputable def mgfPerturbedInit {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (1 / 4 : ℝ) * ((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIPlus X y lam u v).ofLp i) -
      (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIMinus X y lam u v).ofLp i))

theorem mgfPerturbedInit_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) :
    mgfPerturbedInit X y lam u v = WithLp.toLp 2 fun i ↦
      (1 / 4 : ℝ) *
        ((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIPlus X y lam u v).ofLp i) -
          (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIMinus X y lam u v).ofLp i)) := by
  rfl

@[simp, grind =]
theorem mgfPerturbedInit_ofLp {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (mgfPerturbedInit X y lam u v).ofLp i =
      (1 / 4 : ℝ) *
        ((wPlus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIPlus X y lam u v).ofLp i) -
          (wMinus (u 0) (v 0)).ofLp i ^ 2 * Real.exp (-2 * (mgfIMinus X y lam u v).ofLp i)) := by
  rfl

end IntegralQuantitiesDefs

/-! ### 2. Lemma 1, Coordinate Limit Identities, and Non-Vanishing Regime -/

section LemmaOneAndNonVanishing

private lemma tendsto_euclidean_iff' {d : ℕ} {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)} :
    Tendsto f l (𝓝 x) ↔ ∀ i, Tendsto (fun t ↦ (f t).ofLp i) l (𝓝 (x.ofLp i)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  constructor
  · intro h i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp h
  · intro h
    have he : Tendsto (fun t ↦ e (f t)) l (𝓝 (e x)) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        dsimp only [e]; simpa only [PiLp.coe_continuousLinearEquiv] using h i
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp he

private lemma proj_intervalIntegral_eq' {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (i : Fin d) (a b : ℝ) :
    (∫ s in a..b, f s).ofLp i = ∫ s in a..b, (f s).ofLp i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

private lemma deriv_ofLp_eq' {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Differentiable ℝ f) (i : Fin d) (t : ℝ) :
    deriv (fun s ↦ (f s).ofLp i) t = (deriv f t).ofLp i :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt) :
    HasDerivAt (fun s ↦ (f s).ofLp i) ((deriv f t).ofLp i) t).deriv

private lemma tendsto_finset_sum' {ι α : Type*} {s : Finset ι} {l : Filter α}
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_grad_dln_coord {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : Continuous u) (hv : Continuous v) (i : Fin d) :
    Continuous (fun s ↦ (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) := by
  have hθ : Continuous (fun s ↦ predictor (u s) (v s)) :=
    continuous_iff_continuousAt.mpr fun _ ↦ tendsto_euclidean_iff'.mpr fun j ↦ by
      simp only [predictor_ofLp]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hu).continuousAt.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hv).continuousAt
  have heq : (fun s ↦ (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) =
      fun s ↦ (1 / (n : ℝ)) *
        ∑ j : Fin n, (⟪X j, predictor (u s) (v s)⟫_ℝ - y j) * (X j).ofLp i := by
    ext s; rw [gradLeastSquaresLoss_ofLp]
  rw [heq]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun s ↦
    tendsto_finset_sum' fun j _ ↦ ?_)
  exact (((continuous_const.inner hθ).sub continuous_const).mul continuous_const).continuousAt

private lemma continuous_grad_dln' {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun s ↦ gradLeastSquaresLoss X y (predictor (u s) (v s))) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_euclidean_iff'.mpr fun i ↦
    (continuous_grad_dln_coord hu hv i).continuousAt

private lemma parity_sum_eq (N : ℕ) :
    ∑ k : Fin N, (-1 : ℝ) ^ (N - 1 - k.1) = if N % 2 = 1 then 1 else 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hinit : ∑ k : Fin n, (-1 : ℝ) ^ (n + 1 - 1 - (Fin.castSucc k).1) =
        -∑ k : Fin n, (-1 : ℝ) ^ (n - 1 - k.1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow : n + 1 - 1 - (Fin.castSucc k).1 = (n - 1 - k.1) + 1 := by
        simp only [Fin.val_castSucc]; omega
      rw [hpow, pow_succ]; ring
    have hlast : (-1 : ℝ) ^ (n + 1 - 1 - (Fin.last n).1) = 1 := by simp
    rw [hinit, hlast, ih]
    by_cases hn : n % 2 = 1
    · have hn1 : (n + 1) % 2 ≠ 1 := by omega
      simp [hn, hn1]
    · have hn1 : (n + 1) % 2 = 1 := by omega
      simp [hn, hn1]

private lemma dln_wPlus_coord_ode {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) (i : Fin d) :
    deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) 0 = 0 ∧
      ContDiff ℝ 2 (fun s ↦ (wPlus (u s) (v s)).ofLp i) ∧
      Continuous (fun s ↦ (1 : ℝ) * (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) ∧
      (∀ t ≥ 0, lam * deriv (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i)) t +
        deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) t +
        ((1 : ℝ) * (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i) *
          (wPlus (u t) (v t)).ofLp i = 0) := by
  have hd0 : deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) 0 = 0 := by
    rw [deriv_ofLp_eq' (h.contDiff_wPlus.differentiable two_ne_zero) i 0, h.deriv_wPlus_zero]; rfl
  have hc2 : ContDiff ℝ 2 (fun s ↦ (wPlus (u s) (v s)).ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h.contDiff_wPlus
  have hGc : Continuous
      (fun s ↦ (1 : ℝ) * (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) :=
    continuous_const.mul
      (continuous_grad_dln_coord h.contDiff_u.continuous h.contDiff_v.continuous i)
  refine ⟨hd0, hc2, hGc, fun t ht ↦ ?_⟩
  simpa only [one_mul] using h.wPlus_coord_ode ht i

private lemma dln_wMinus_coord_ode {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) (i : Fin d) :
    deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) 0 = 0 ∧
      ContDiff ℝ 2 (fun s ↦ (wMinus (u s) (v s)).ofLp i) ∧
      Continuous (fun s ↦ (-1 : ℝ) * (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) ∧
      (∀ t ≥ 0, lam * deriv (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i)) t +
        deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) t +
        ((-1 : ℝ) * (gradLeastSquaresLoss X y (predictor (u t) (v t))).ofLp i) *
          (wMinus (u t) (v t)).ofLp i = 0) := by
  have hd0 : deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) 0 = 0 := by
    rw [deriv_ofLp_eq' (h.contDiff_wMinus.differentiable two_ne_zero) i 0, h.deriv_wMinus_zero]; rfl
  have hc2 : ContDiff ℝ 2 (fun s ↦ (wMinus (u s) (v s)).ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h.contDiff_wMinus
  have hGc : Continuous
      (fun s ↦ (-1 : ℝ) * (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) :=
    continuous_const.mul
      (continuous_grad_dln_coord h.contDiff_u.continuous h.contDiff_v.continuous i)
  refine ⟨hd0, hc2, hGc, fun t ht ↦ ?_⟩
  have hode := h.wMinus_coord_ode ht i
  linarith

private lemma wPlus_ne_zero_of_balancedness_pos {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    {i : Fin d} (hΔ : 0 < (balancedness a b).ofLp i) : (wPlus a b).ofLp i ≠ 0 := by
  rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus] at hΔ
  exact (mul_ne_zero_iff.mp (abs_pos.mp hΔ)).1

private lemma wMinus_ne_zero_of_balancedness_pos {d : ℕ} {a b : EuclideanSpace ℝ (Fin d)}
    {i : Fin d} (hΔ : 0 < (balancedness a b).ofLp i) : (wMinus a b).ofLp i ≠ 0 := by
  rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus] at hΔ
  exact (mul_ne_zero_iff.mp (abs_pos.mp hΔ)).2

private lemma grad_coord_tendsto_of_tendsto {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu_c : Continuous u) (hv_c : Continuous v) {gInf : EuclideanSpace ℝ (Fin d)}
    (hgInf : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      gradLeastSquaresLoss X y (predictor (u s) (v s))) atTop (𝓝 gInf)) (j : Fin d) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp j) atTop (𝓝 (gInf.ofLp j)) :=
  (tendsto_euclidean_iff'.mp hgInf j).congr
    (fun t ↦ proj_intervalIntegral_eq' (continuous_grad_dln' hu_c hv_c) j 0 t)

private lemma simple_zeros_of_ode {lam : ℝ} (hlam : 0 < lam) {w G : ℝ → ℝ}
    (hw0 : w 0 ≠ 0) (hw_c2 : ContDiff ℝ 2 w) (hG_cont : Continuous G)
    (hode : ∀ t ≥ 0, lam * deriv (deriv w) t + deriv w t + G t * w t = 0) :
    ∀ T ≥ 0, w T = 0 → 0 < T ∧ deriv w T ≠ 0 := by
  intro T hT hwT
  refine ⟨lt_of_le_of_ne hT fun h0 ↦ hw0 (h0 ▸ hwT), fun hdwT ↦ ?_⟩
  exact hw0 (scalar_secondOrder_linear_ode_zero_of_zero hlam hG_cont.continuousOn hw_c2
    hT hwT hdwT hode 0 le_rfl)

private lemma w_nonnegZeroFinset_finite {lam : ℝ} (hlam : 0 < lam) {w G : ℝ → ℝ}
    (hw0 : w 0 ≠ 0) (hdw0 : deriv w 0 = 0) (hw_c2 : ContDiff ℝ 2 w) (hG_cont : Continuous G)
    (hode : ∀ t ≥ 0, lam * deriv (deriv w) t + deriv w t + G t * w t = 0)
    {wInf : ℝ} (hw_lim : Tendsto w atTop (𝓝 wInf)) (hwInf : wInf ≠ 0) :
    ({t : ℝ | 0 ≤ t ∧ w t = 0}).Finite := by
  let c : ℝ := |wInf| / 2
  have hc : 0 < c := by positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hw_lim.abs.eventually (Ici_mem_nhds (half_lt_self (abs_pos.mpr hwInf))))
  exact (scalar_pole_crossing_package hlam hw0 hdw0 hw_c2 hG_cont hode hc hT₀
    (simple_zeros_of_ode hlam hw0 hw_c2 hG_cont hode)).1

/-- Finiteness of non-negative vanishing times of $w_{+, i}$ along a convergent MGF trajectory with
$\Delta_{0,i} > 0$ and $\Delta_{\infty,i} > 0$. -/
theorem wPlus_nonnegZeroFinset_finite {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v)
    (hΔ₀ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) (i : Fin d) :
    ({t : ℝ | 0 ≤ t ∧ (wPlus (u t) (v t)).ofLp i = 0}).Finite := by
  rcases dln_wPlus_coord_ode h i with ⟨hd0, hc2, hGc, hode⟩
  have hlim : Tendsto (fun t ↦ (wPlus (u t) (v t)).ofLp i) atTop
      (𝓝 ((wPlus uInf vInf).ofLp i)) :=
    tendsto_euclidean_iff'.mp (by simpa only [wPlus_def] using hu.add hv) i
  exact w_nonnegZeroFinset_finite hlam (wPlus_ne_zero_of_balancedness_pos (hΔ₀ i)) hd0 hc2 hGc
    hode hlim (wPlus_ne_zero_of_balancedness_pos (hΔInf i))

/-- Finiteness of non-negative vanishing times of $w_{-, i}$ along a convergent MGF trajectory with
$\Delta_{0,i} > 0$ and $\Delta_{\infty,i} > 0$. -/
theorem wMinus_nonnegZeroFinset_finite {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v)
    (hΔ₀ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) (i : Fin d) :
    ({t : ℝ | 0 ≤ t ∧ (wMinus (u t) (v t)).ofLp i = 0}).Finite := by
  rcases dln_wMinus_coord_ode h i with ⟨hd0, hc2, hGc, hode⟩
  have hlim : Tendsto (fun t ↦ (wMinus (u t) (v t)).ofLp i) atTop
      (𝓝 ((wMinus uInf vInf).ofLp i)) :=
    tendsto_euclidean_iff'.mp (by simpa only [wMinus_def] using hu.sub hv) i
  exact w_nonnegZeroFinset_finite hlam (wMinus_ne_zero_of_balancedness_pos (hΔ₀ i)) hd0 hc2 hGc
    hode hlim (wMinus_ne_zero_of_balancedness_pos (hΔInf i))

private lemma continuousOn_ite_lt_zero_comp {w f : ℝ → ℝ} {s : Set ℝ}
    (hw : ContinuousOn w s) (hf : ContinuousOn f s) (c : ℝ) (hc : c ≠ 0)
    (hne : ∀ x ∈ s, w x ≠ 0) :
    ContinuousOn (fun x ↦ if c * w x < 0 then f x else 0) s := by
  intro x hx
  rcases lt_or_gt_of_ne (mul_ne_zero hc (hne x hx)) with hneg | hpos
  · have hev : (fun y ↦ if c * w y < 0 then f y else 0) =ᶠ[𝓝[s] x] f :=
      ((continuousOn_const.mul hw x hx).eventually (Iio_mem_nhds hneg)).mono fun y hy ↦
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hy)
    exact (hf x hx).congr_of_eventuallyEq hev
      (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hneg))
  · have hev : (fun y ↦ if c * w y < 0 then f y else 0) =ᶠ[𝓝[s] x] fun _ ↦ (0 : ℝ) :=
      ((continuousOn_const.mul hw x hx).eventually (Ioi_mem_nhds hpos)).mono fun y hy ↦
        ite_eq_right_iff.mpr fun hlt ↦ False.elim (hy.not_gt hlt)
    exact continuousWithinAt_const.congr_of_eventuallyEq hev
      (ite_eq_right_iff.mpr fun hlt ↦ False.elim (hpos.not_gt hlt))

private lemma flipKer_intervalIntegrable {lam : ℝ} {w G : ℝ → ℝ}
    (hw_cont : Continuous w) (hG_cont : Continuous G) (poles : Finset ℝ)
    (hpoles : ∀ t, t ∈ poles ↔ 0 ≤ t ∧ w t = 0) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    IntervalIntegrable (fun s ↦
      if w r * w s < 0 then G s * Real.exp (-(t - s) / lam) else 0) volume 0 t := by
  obtain ⟨sM, _, hsM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht⟩ hG_cont.abs.continuousOn
  obtain ⟨sE, _, hsE⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht⟩
    (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).neg).div_const lam)).continuousOn
  refine intervalIntegrable_of_continuousOn_diff_finset_of_bound
      (C := |G sM| * Real.exp (-(t - sE) / lam)) ht poles ?_ ?_
  · have hw_ne : ∀ s ∈ Icc 0 t \ (poles : Set ℝ), w s ≠ 0 := fun s hs hws ↦
      hs.2 (by exact_mod_cast (hpoles s).mpr ⟨hs.1.1, hws⟩)
    have hf_cont : ContinuousOn (fun s ↦ G s * Real.exp (-(t - s) / lam))
        (Icc 0 t \ (poles : Set ℝ)) :=
      hG_cont.continuousOn.mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).neg).div_const lam)).continuousOn
    by_cases hwr : w r = 0
    · simp [hwr, continuousOn_const]
    · exact continuousOn_ite_lt_zero_comp (hw_cont.continuousOn.mono sdiff_subset) hf_cont
        (w r) hwr hw_ne
  · intro s hs
    split_ifs
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hsM hs.1) (hsE hs.1) (Real.exp_pos _).le (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

private lemma flipInt_intervalIntegrable {lam : ℝ} (hlam : 0 < lam) {w G : ℝ → ℝ}
    (hw_cont : Continuous w) (hG_cont : Continuous G) (poles : Finset ℝ)
    (hpoles : ∀ t, t ∈ poles ↔ 0 ≤ t ∧ w t = 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    IntervalIntegrable (fun t ↦ ∫ s in (0 : ℝ)..t,
      if w t * w s < 0 then G s * Real.exp (-(t - s) / lam) else 0) volume 0 τ := by
  let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t,
    if w t * w s < 0 then G s * Real.exp (-(t - s) / lam) else 0
  obtain ⟨sM, _, hsM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hτ⟩ hG_cont.abs.continuousOn
  refine intervalIntegrable_of_continuousOn_diff_finset_of_bound (C := τ * |G sM|) hτ poles ?_ ?_
  · intro t ht
    have hwt : w t ≠ 0 := fun h ↦ ht.2 (by exact_mod_cast (hpoles t).mpr ⟨ht.1.1, h⟩)
    have hev_sign : ∀ᶠ r in 𝓝 t, ∀ s, (w r * w s < 0) ↔ (w t * w s < 0) := by
      have hmul_pos : ∀ᶠ r in 𝓝 t, 0 < w r * w t :=
        (hw_cont.continuousAt.mul continuousAt_const).eventually
          (Ioi_mem_nhds (mul_self_pos.mpr hwt))
      filter_upwards [hmul_pos] with r hr s
      rcases lt_or_gt_of_ne hwt with hneg | hpos
      · have hrn : w r < 0 := by nlinarith
        constructor <;> intro hs <;> nlinarith
      · have hrp : 0 < w r := by nlinarith
        constructor <;> intro hs <;> nlinarith
    let base : ℝ → ℝ := fun s ↦ if w t * w s < 0 then G s * Real.exp (s / lam) else 0
    have hbase_int : IntervalIntegrable base volume 0 τ := by
      obtain ⟨sN, _, hsN⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hτ⟩
        (hG_cont.abs.mul (Real.continuous_exp.comp (continuous_id.div_const lam))).continuousOn
      refine intervalIntegrable_of_continuousOn_diff_finset_of_bound
          (C := |G sN| * Real.exp (sN / lam)) hτ poles ?_ ?_
      · have hw_ne : ∀ s ∈ Icc 0 τ \ (poles : Set ℝ), w s ≠ 0 := fun s hs hws ↦
          hs.2 (by exact_mod_cast (hpoles s).mpr ⟨hs.1.1, hws⟩)
        have hf_cont : ContinuousOn (fun s ↦ G s * Real.exp (s / lam))
            (Icc 0 τ \ (poles : Set ℝ)) :=
          hG_cont.continuousOn.mul
            (Real.continuous_exp.comp (continuous_id.div_const lam)).continuousOn
        exact continuousOn_ite_lt_zero_comp (hw_cont.continuousOn.mono sdiff_subset) hf_cont
          (w t) hwt hw_ne
      · intro s hs; dsimp [base]
        split_ifs
        · rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact hsN hs.1
        · rw [abs_zero]; positivity
    have hprim_uIcc := intervalIntegral.continuousOn_primitive_interval' hbase_int left_mem_uIcc
    rw [uIcc_of_le hτ] at hprim_uIcc
    have hprim : ContinuousOn (fun r ↦ Real.exp (-r / lam) * ∫ s in (0 : ℝ)..r, base s)
        (Icc 0 τ) :=
      (Real.continuous_exp.comp (continuous_id.neg.div_const lam)).continuousOn.mul hprim_uIcc
    have heq_nhd : H =ᶠ[𝓝[Icc 0 τ \ (poles : Set ℝ)] t]
        fun r ↦ Real.exp (-r / lam) * ∫ s in (0 : ℝ)..r, base s := by
      filter_upwards [nhdsWithin_le_nhds hev_sign, self_mem_nhdsWithin] with r hr _
      dsimp only [H]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [base]
      by_cases hlt : w t * w s < 0
      · have hlt' : w r * w s < 0 := (hr s).mpr hlt
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt' h,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        have hexp : Real.exp (-r / lam) * Real.exp (s / lam) = Real.exp (-(r - s) / lam) := by
          rw [← Real.exp_add]; congr 1; ring
        calc G s * Real.exp (-(r - s) / lam)
            = G s * (Real.exp (-r / lam) * Real.exp (s / lam)) := by rw [hexp]
          _ = Real.exp (-r / lam) * (G s * Real.exp (s / lam)) := by ring
      · have hlt' : ¬ w r * w s < 0 := fun h ↦ hlt ((hr s).mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt',
          ite_eq_right_iff.mpr fun h ↦ absurd h hlt, mul_zero]
    exact ((hprim t ht.1).mono sdiff_subset).congr_of_eventuallyEq heq_nhd
      (heq_nhd.self_of_nhdsWithin ht)
  · intro t ht
    have hbd_in : ∀ s ∈ Icc 0 t,
        |(if w t * w s < 0 then G s * Real.exp (-(t - s) / lam) else 0)| ≤ |G sM| := fun s hs ↦ by
      split_ifs
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(t - s) / lam) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hlam.le)
        calc |G s| * Real.exp (-(t - s) / lam)
            ≤ |G sM| * 1 := mul_le_mul (hsM ⟨hs.1, hs.2.trans ht.1.2⟩) hexp
              (Real.exp_pos _).le (abs_nonneg _)
          _ = |G sM| := mul_one _
      · rw [abs_zero]; exact abs_nonneg _
    have hint_f : IntervalIntegrable
        (fun s ↦ if w t * w s < 0 then G s * Real.exp (-(t - s) / lam) else 0) volume 0 t :=
      flipKer_intervalIntegrable hw_cont hG_cont poles hpoles ht.1.1 t
    calc |H t| ≤ ∫ s in (0 : ℝ)..t,
          |(if w t * w s < 0 then G s * Real.exp (-(t - s) / lam) else 0)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1.1
      _ ≤ ∫ _ in (0 : ℝ)..t, |G sM| :=
          intervalIntegral.integral_mono_on ht.1.1 hint_f.abs intervalIntegrable_const hbd_in
      _ = t * |G sM| := by simp
      _ ≤ τ * |G sM| := mul_le_mul_of_nonneg_right ht.1.2 (abs_nonneg _)

private lemma flipInt_integrableOn_Ioi {lam : ℝ} (hlam : 0 < lam) {w G : ℝ → ℝ}
    (hw_cont : Continuous w) (hG_cont : Continuous G) (poles : Finset ℝ)
    (hpoles : ∀ t, t ∈ poles ↔ 0 ≤ t ∧ w t = 0) {T₀ c : ℝ} (hT₀ : 0 ≤ T₀) (hc : 0 < c)
    (hlb : ∀ t ≥ T₀, c ≤ |w t|) :
    IntegrableOn (fun t ↦ ∫ s in (0 : ℝ)..t,
      if w t * w s < 0 then G s * Real.exp (-(t - s) / lam) else 0) (Ioi 0) volume := by
  let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t,
    if w t * w s < 0 then G s * Real.exp (-(t - s) / lam) else 0
  have hIoc : IntegrableOn H (Ioc 0 T₀) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀).mp
      (flipInt_intervalIntegrable hlam hw_cont hG_cont poles hpoles hT₀)
  have hne_ge : ∀ t ≥ T₀, w t ≠ 0 := fun t ht ↦ abs_pos.mp (hc.trans_le (hlb t ht))
  have hpos_ge : ∀ t ≥ T₀, ∀ s ≥ T₀, 0 < w t * w s :=
    mul_pos_of_continuousOn_ne_zero hw_cont.continuousOn hne_ge
  let C₀ : ℝ := ∫ s in (0 : ℝ)..T₀,
    if w T₀ * w s < 0 then G s * Real.exp (s / lam) else 0
  have hEq_tail : ∀ t ∈ Ioi T₀, H t = C₀ * Real.exp (-t / lam) := fun t (ht : T₀ < t) ↦ by
    dsimp [H]
    have hint_t :=
      flipKer_intervalIntegrable (lam := lam) hw_cont hG_cont poles hpoles (hT₀.trans ht.le) t
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mono_Icc hint_t 0 T₀ le_rfl hT₀ ht.le)
      (intervalIntegrable_mono_Icc hint_t T₀ t hT₀ ht.le le_rfl)).symm
    have hzero_right : ∫ s in T₀..t,
        (if w t * w s < 0 then G s * Real.exp (-(t - s) / lam) else 0) = 0 := by
      have hcongr : EqOn
          (fun s ↦ if w t * w s < 0 then G s * Real.exp (-(t - s) / lam) else 0)
          (fun _ ↦ (0 : ℝ)) (uIcc T₀ t) := fun s hs ↦ by
        rw [uIcc_of_le ht.le] at hs
        exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (lt_asymm (hpos_ge t ht.le s hs.1) hlt)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hwtT₀ : 0 < w t * w T₀ := hpos_ge t ht.le T₀ le_rfl
    have hleft_eq : ∫ s in (0 : ℝ)..T₀,
        (if w t * w s < 0 then G s * Real.exp (-(t - s) / lam) else 0) =
        Real.exp (-t / lam) * C₀ := by
      dsimp [C₀]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hsgn : w t * w s < 0 ↔ w T₀ * w s < 0 := by
        rcases lt_or_gt_of_ne (hne_ge T₀ le_rfl) with hneg | hpos
        · have htn : w t < 0 := by nlinarith
          constructor <;> intro h <;> nlinarith
        · have htp : 0 < w t := by nlinarith
          constructor <;> intro h <;> nlinarith
      by_cases hlt : w T₀ * w s < 0
      · have hlt' : w t * w s < 0 := hsgn.mpr hlt
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt' h,
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        have hexp : Real.exp (-t / lam) * Real.exp (s / lam) = Real.exp (-(t - s) / lam) := by
          rw [← Real.exp_add]; congr 1; ring
        calc G s * Real.exp (-(t - s) / lam)
            = G s * (Real.exp (-t / lam) * Real.exp (s / lam)) := by rw [hexp]
          _ = Real.exp (-t / lam) * (G s * Real.exp (s / lam)) := by ring
      · have hlt' : ¬ w t * w s < 0 := fun h ↦ hlt (hsgn.mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt',
          ite_eq_right_iff.mpr fun h ↦ absurd h hlt, mul_zero]
    rw [hsplit, hzero_right, add_zero, hleft_eq, mul_comm]
  have hexp_int : IntegrableOn (fun t ↦ C₀ * Real.exp (-t / lam)) (Ioi T₀) volume := by
    have h : IntegrableOn (fun t ↦ C₀ * Real.exp (-(1 / lam) * t)) (Ioi T₀) volume :=
      (integrableOn_exp_mul_Ioi (a := -(1 / lam))
        (neg_lt_zero.mpr (one_div_pos.mpr hlam)) T₀).const_mul C₀
    exact h.congr_fun
      (fun t _ ↦ by dsimp only; rw [show -(1 / lam) * t = -t / lam by ring]) measurableSet_Ioi
  have hIoi_tail : IntegrableOn H (Ioi T₀) volume :=
    hexp_int.congr_fun (fun t ht ↦ (hEq_tail t ht).symm) measurableSet_Ioi
  exact (hIoc.union hIoi_tail).mono_set fun t ht ↦
    (le_or_gt t T₀).imp (fun hle ↦ ⟨ht, hle⟩) id

private lemma list_getElem_eq_of_eq {L₁ L₂ : List ℝ} (h : L₁ = L₂) {i : ℕ}
    (h1 : i < L₁.length) (h2 : i < L₂.length) : L₁[i]'h1 = L₂[i]'h2 := by
  subst h; rfl

private lemma scalar_pole_crossing_asymptotics {lam σ : ℝ} (hlam : 0 < lam)
    {w G_grad : ℝ → ℝ} (hw0 : w 0 ≠ 0) (hdw0 : deriv w 0 = 0)
    (hw_c2 : ContDiff ℝ 2 w) (hG_cont : Continuous G_grad)
    (hode : ∀ t ≥ 0, lam * deriv (deriv w) t + deriv w t + (σ * G_grad t) * w t = 0)
    {wInf gInf_i : ℝ} (hw_lim : Tendsto w atTop (𝓝 wInf)) (hwInf : wInf ≠ 0)
    (hg_lim : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, G_grad s) atTop (𝓝 gInf_i))
    (hconv_zero : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      G_grad s * Real.exp (-(t - s) / lam)) atTop (𝓝 0)) :
    let poles := nonnegZeroFinset w;
    let L := poles.sort (· ≤ ·);
    let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t,
      if w t * w s < 0 then G_grad s * Real.exp (-(t - s) / lam) else 0;
    let P : ℝ := if poles.card % 2 = 1 then 1 else 0;
    let Q : ℝ := (-2 : ℝ) * ∑ a : Fin L.length, ∑ b : Fin L.length,
      if a < b then (-1 : ℝ) ^ (b.1 - a.1) * (1 - Real.exp (-(L[b.1] - L[a.1]) / lam)) else 0;
    let Λ : ℝ := -σ * (2 / lam) * (∫ t in Ioi (0 : ℝ), H t) + P + Q;
    IntegrableOn H (Ioi (0 : ℝ)) volume ∧
    Tendsto (fun τ : ℝ ↦ cauchyPVOn poles (fun t ↦ modifiedPVOn lam poles (fun s ↦
      (deriv w s / w s) ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t) τ)
      atTop (𝓝 (Real.log |w 0| - Real.log |wInf * Real.exp (σ * gInf_i)| - Λ)) := by
  have hGc : Continuous (fun s ↦ σ * G_grad s) := continuous_const.mul hG_cont
  have hw_cont : Continuous w := hw_c2.continuous
  let c : ℝ := |wInf| / 2
  have hc : 0 < c := by positivity
  obtain ⟨T₁, hT₁_bd⟩ := eventually_atTop.mp
    (hw_lim.abs.eventually (Ici_mem_nhds (half_lt_self (abs_pos.mpr hwInf))))
  let T₀ := max T₁ 0
  have hT₀ : 0 ≤ T₀ := le_max_right _ _
  have hlb : ∀ t ≥ T₀, c ≤ |w t| := fun t ht ↦ hT₁_bd t ((le_max_left _ _).trans ht)
  obtain ⟨hfin, hpkg⟩ := scalar_pole_crossing_package hlam hw0 hdw0 hw_c2 hGc hode hc hlb
    (simple_zeros_of_ode hlam hw0 hw_c2 hGc hode)
  let poles := nonnegZeroFinset w
  have hpoles : ∀ t, t ∈ poles ↔ 0 ≤ t ∧ w t = 0 := fun t ↦ mem_nonnegZeroFinset hfin
  let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t,
    if w t * w s < 0 then G_grad s * Real.exp (-(t - s) / lam) else 0
  have hH_int : IntegrableOn H (Ioi 0) volume :=
    flipInt_integrableOn_Ioi hlam hw_cont hG_cont poles hpoles hT₀ hc hlb
  have hH_lim : Tendsto (fun τ ↦ ∫ t in (0 : ℝ)..τ, H t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), H t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hH_int tendsto_id
  have hpoles_lt : ∀ τ ≥ T₀, poles.filter (· < τ) = poles := fun τ hτ ↦ by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hx
    by_contra hge; push Not at hge
    have := hlb x (hge.trans' hτ)
    rw [((hpoles x).mp hx).2, abs_zero] at this
    linarith
  have htau_not : ∀ τ ≥ T₀, τ ∉ poles := fun τ hτ hmem ↦ by
    have := hlb τ hτ
    rw [((hpoles τ).mp hmem).2, abs_zero] at this
    linarith
  let L := poles.sort (· ≤ ·)
  let P : ℝ := if poles.card % 2 = 1 then 1 else 0
  let Q : ℝ := (-2 : ℝ) * ∑ a : Fin L.length, ∑ b : Fin L.length,
    if a < b then (-1 : ℝ) ^ (b.1 - a.1) * (1 - Real.exp (-(L[b.1] - L[a.1]) / lam)) else 0
  let Λ : ℝ := -σ * (2 / lam) * (∫ t in Ioi (0 : ℝ), H t) + P + Q
  refine ⟨hH_int, ?_⟩
  have hlog_lim : Tendsto (fun τ ↦ Real.log |w τ|) atTop (𝓝 (Real.log |wInf|)) :=
    (Real.continuousAt_log (abs_ne_zero.mpr hwInf)).tendsto.comp hw_lim.abs
  have hint_diff : Tendsto (fun τ ↦
      ∫ s in (0 : ℝ)..τ, (1 - Real.exp (-(τ - s) / lam)) * G_grad s) atTop (𝓝 gInf_i) := by
    have hsub := hg_lim.sub hconv_zero
    rw [sub_zero] at hsub
    refine hsub.congr fun τ ↦ ?_
    have hc1 : Continuous G_grad := hG_cont
    have hc2 : Continuous (fun s ↦ G_grad s * Real.exp (-(τ - s) / lam)) :=
      hG_cont.mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).neg).div_const lam))
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 τ) (hc2.intervalIntegrable 0 τ)]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hS1_lim : Tendsto (fun τ : ℝ ↦ ∑ k : Fin L.length,
      (-1 : ℝ) ^ (L.length - 1 - k.1) * (1 - Real.exp (-(τ - L[k.1]) / lam))) atTop (𝓝 P) := by
    have hsum : Tendsto (fun τ : ℝ ↦ ∑ k : Fin L.length,
        (-1 : ℝ) ^ (L.length - 1 - k.1) * (1 - Real.exp (-(τ - L[k.1]) / lam))) atTop
        (𝓝 (∑ k : Fin L.length, (-1 : ℝ) ^ (L.length - 1 - k.1))) := by
      refine tendsto_finset_sum' fun k _ ↦ ?_
      have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (-(τ - L[k.1]) / lam)) atTop (𝓝 0) := by
        have hc_exp : Tendsto (fun τ : ℝ ↦ Real.exp (L[k.1] / lam) * Real.exp (-τ / lam))
            atTop (𝓝 0) := by
          have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.atTop_div_const hlam)).const_mul (Real.exp (L[k.1] / lam))
          simpa [neg_div] using hl
        refine hc_exp.congr fun τ ↦ ?_
        rw [← Real.exp_add]; congr 1; ring
      simpa using (tendsto_const_nhds (x := (-1 : ℝ) ^ (L.length - 1 - k.1))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp)
    have hP_eq : ∑ k : Fin L.length, (-1 : ℝ) ^ (L.length - 1 - k.1) = P := by
      rw [parity_sum_eq L.length]; dsimp [P, L]; rw [Finset.length_sort]
    rwa [hP_eq] at hsum
  let constLim : ℝ := Real.log |w 0| - Real.log |wInf * Real.exp (σ * gInf_i)| - Λ
  have hcomb : Tendsto (fun τ : ℝ ↦
      Real.log |w 0| -
        (Real.log |w τ| + σ * ∫ s in (0 : ℝ)..τ, (1 - Real.exp (-(τ - s) / lam)) * G_grad s) +
        σ * (2 / lam) * (∫ t in (0 : ℝ)..τ, H t) -
        (∑ k : Fin L.length,
          (-1 : ℝ) ^ (L.length - 1 - k.1) * (1 - Real.exp (-(τ - L[k.1]) / lam))) - Q)
      atTop (𝓝 constLim) := by
    have h1 := ((tendsto_const_nhds (x := Real.log |w 0|)).sub
      (hlog_lim.add ((tendsto_const_nhds (x := σ)).mul hint_diff))).add
      ((tendsto_const_nhds (x := σ * (2 / lam))).mul hH_lim)
    have h2 := (h1.sub hS1_lim).sub (tendsto_const_nhds (x := Q))
    have hlim_eq : Real.log |w 0| - (Real.log |wInf| + σ * gInf_i) +
        σ * (2 / lam) * (∫ t in Ioi (0 : ℝ), H t) - P - Q = constLim := by
      have hlog_mul : Real.log |wInf * Real.exp (σ * gInf_i)| = Real.log |wInf| + σ * gInf_i := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _),
          Real.log_mul (abs_ne_zero.mpr hwInf) (Real.exp_pos _).ne', Real.log_exp]
      dsimp only [constLim, Λ]
      rw [hlog_mul]; ring
    rwa [hlim_eq] at h2
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop T₀] with τ hτ_ge
  have hτ0 : 0 ≤ τ := hT₀.trans hτ_ge
  have hτ_not : τ ∉ poles := htau_not τ hτ_ge
  have hfilt : poles.filter (· < τ) = poles := hpoles_lt τ hτ_ge
  have hlog_τ := (hpkg hτ0 hτ_not).2.2
  have hS_null : volume (poles : Set ℝ) = 0 := poles.finite_toSet.measure_zero volume
  have hae_not : ∀ᵐ x ∂volume, x ∉ (poles : Set ℝ) := ae_iff.mpr (by simpa using hS_null)
  have hinner_eq : ∀ t : ℝ, 0 ≤ t → t ∉ poles →
      ∫ s in (0 : ℝ)..t, G_grad s * Real.exp (-(t - s) / lam) * Real.sign (w t * w s) =
        (∫ s in (0 : ℝ)..t, G_grad s * Real.exp (-(t - s) / lam)) - 2 * H t :=
    fun t ht0 ht_not ↦ by
    have hwt : w t ≠ 0 := fun h ↦ ht_not ((hpoles t).mpr ⟨ht0, h⟩)
    have hGexp_int : IntervalIntegrable (fun s ↦ G_grad s * Real.exp (-(t - s) / lam))
        volume 0 t :=
      (hG_cont.mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).neg).div_const lam))).intervalIntegrable 0 t
    have hflip_int : IntervalIntegrable (fun s ↦
        2 * (if w t * w s < 0 then G_grad s * Real.exp (-(t - s) / lam) else 0))
        volume 0 t :=
      (flipKer_intervalIntegrable hw_cont hG_cont poles hpoles ht0 t).const_mul 2
    have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
        G_grad s * Real.exp (-(t - s) / lam) * Real.sign (w t * w s) =
          G_grad s * Real.exp (-(t - s) / lam) -
            2 * (if w t * w s < 0 then G_grad s * Real.exp (-(t - s) / lam) else 0) := by
      filter_upwards [hae_not] with s hs hmem
      rw [uIoc_of_le ht0] at hmem
      have hws : w s ≠ 0 := fun h ↦ hs (by exact_mod_cast (hpoles s).mpr ⟨hmem.1.le, h⟩)
      rcases lt_or_gt_of_ne (mul_ne_zero hwt hws) with hneg | hpos
      · rw [Real.sign_of_neg hneg, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hneg)]
        ring
      · rw [Real.sign_of_pos hpos, ite_eq_right_iff.mpr fun hlt ↦ False.elim (hpos.not_gt hlt)]
        ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_sub hGexp_int hflip_int,
      intervalIntegral.integral_const_mul]
  let convG : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, G_grad s * Real.exp (-(t - s) / lam)
  have hconvG_cont : Continuous convG := by
    let gext : ℝ → ℝ := fun s ↦ G_grad s * Real.exp (s / lam)
    have hgext_cont : Continuous gext :=
      hG_cont.mul (Real.continuous_exp.comp (continuous_id.div_const lam))
    have hcont_prod : Continuous (fun t ↦ Real.exp (-t / lam) * ∫ s in (0 : ℝ)..t, gext s) :=
      (Real.continuous_exp.comp (continuous_id.neg.div_const lam)).mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hgext_cont.intervalIntegrable a b) 0)
    refine hcont_prod.congr fun t ↦ ?_
    dsimp only [convG]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [gext]
    have hexp : Real.exp (-t / lam) * Real.exp (s / lam) = Real.exp (-(t - s) / lam) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-t / lam) * (G_grad s * Real.exp (s / lam))
        = G_grad s * (Real.exp (-t / lam) * Real.exp (s / lam)) := by ring
      _ = G_grad s * Real.exp (-(t - s) / lam) := by rw [hexp]
  have hconvG_int : IntervalIntegrable convG volume 0 τ := hconvG_cont.intervalIntegrable 0 τ
  have hH_int_τ : IntervalIntegrable H volume 0 τ :=
    flipInt_intervalIntegrable hlam hw_cont hG_cont poles hpoles hτ0
  have houter_ae : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ →
      (∫ s in (0 : ℝ)..t, (σ * G_grad s) * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) =
        σ * (convG t - 2 * H t) := by
    filter_upwards [hae_not] with t ht hmem
    rw [uIoc_of_le hτ0] at hmem
    have ht_not : t ∉ poles := fun h ↦ ht (by exact_mod_cast h)
    have hpull : (∫ s in (0 : ℝ)..t,
        (σ * G_grad s) * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) =
        σ * ∫ s in (0 : ℝ)..t, G_grad s * Real.exp (-(t - s) / lam) * Real.sign (w t * w s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hpull, hinner_eq t hmem.1.le ht_not]
  have hG_outer : (1 / lam) * (∫ t in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..t,
      (σ * G_grad s) * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) =
      σ * (∫ s in (0 : ℝ)..τ, (1 - Real.exp (-(τ - s) / lam)) * G_grad s) -
        σ * (2 / lam) * (∫ t in (0 : ℝ)..τ, H t) := by
    rw [intervalIntegral.integral_congr_ae houter_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hconvG_int (hH_int_τ.const_mul 2),
      intervalIntegral.integral_const_mul]
    have hfub := Optimization.integral_convolution_exp hlam.ne' hG_cont.continuousOn hτ0
    have hcomm : (∫ t in (0 : ℝ)..τ, G_grad t * (1 - Real.exp (-(τ - t) / lam))) =
        ∫ s in (0 : ℝ)..τ, (1 - Real.exp (-(τ - s) / lam)) * G_grad s :=
      intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
    change (1 / lam) * (σ * ((∫ t in (0 : ℝ)..τ, convG t) - 2 * ∫ t in (0 : ℝ)..τ, H t)) = _
    rw [hfub, hcomm]
    have := hlam.ne'
    field_simp
  let Lτ := (poles.filter (· < τ)).sort (· ≤ ·)
  have hL : Lτ = L := congrArg (·.sort (· ≤ ·)) hfilt
  have hlen : Lτ.length = L.length := congrArg List.length hL
  have hS1_eq :
      (∑ k : Fin Lτ.length, (-1 : ℝ) ^ (Lτ.length - 1 - k.1) *
        (1 - Real.exp (-(τ - Lτ[k.1]) / lam))) =
      ∑ k : Fin L.length, (-1 : ℝ) ^ (L.length - 1 - k.1) *
        (1 - Real.exp (-(τ - L[k.1]) / lam)) := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun k ↦ ?_
    simp only [hlen, finCongr_apply, Fin.val_cast]
    rw [list_getElem_eq_of_eq hL k.2 (hlen ▸ k.2)]
  have hS2_eq :
      (∑ a : Fin Lτ.length, ∑ b : Fin Lτ.length,
        if a < b then (-1 : ℝ) ^ (b.1 - a.1) *
          (1 - Real.exp (-(Lτ[b.1] - Lτ[a.1]) / lam)) else 0) =
      ∑ a : Fin L.length, ∑ b : Fin L.length,
        if a < b then (-1 : ℝ) ^ (b.1 - a.1) *
          (1 - Real.exp (-(L[b.1] - L[a.1]) / lam)) else 0 := by
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a ↦ ?_
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun b ↦ ?_
    simp only [finCongr_apply, Fin.lt_def, Fin.val_cast]
    rw [list_getElem_eq_of_eq hL a.2 (hlen ▸ a.2),
      list_getElem_eq_of_eq hL b.2 (hlen ▸ b.2)]
  change Real.log |w τ| = Real.log |w 0| - _ - _ -
    (∑ k : Fin Lτ.length, _) + 2 * (∑ a : Fin Lτ.length, ∑ b : Fin Lτ.length, _) at hlog_τ
  rw [hS1_eq, hS2_eq] at hlog_τ
  dsimp only [Q]
  rw [hlog_τ, hG_outer]
  ring

private lemma wPlus_asymptotics_coord {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v)
    (hΔ₀ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {uInf vInf gInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i)
    (hg_lim : ∀ i, Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) atTop (𝓝 (gInf.ofLp i)))
    (hconv_zero : ∀ i, Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i *
        Real.exp (-(t - s) / lam)) atTop (𝓝 0))
    (i : Fin d) :
    IntegrableOn (fun t ↦ ∫ s in (0 : ℝ)..t,
      if (wPlus (u t) (v t)).ofLp i * (wPlus (u s) (v s)).ofLp i < 0 then
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
      else 0) (Ioi (0 : ℝ)) volume ∧
    Tendsto (fun τ : ℝ ↦
      cauchyPVOn (nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i))
        (fun t ↦ modifiedPVOn lam (nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i))
          (fun s ↦
            (deriv (fun r ↦ (wPlus (u r) (v r)).ofLp i) s / (wPlus (u s) (v s)).ofLp i) ^ 2 *
              Real.exp (-(t - s) / lam) *
              Real.sign ((wPlus (u t) (v t)).ofLp i * (wPlus (u s) (v s)).ofLp i)) t) τ)
      atTop (𝓝 (Real.log |(wPlus (u 0) (v 0)).ofLp i| -
        Real.log |(wPlus uInf vInf).ofLp i * Real.exp (gInf.ofLp i)| -
        (mgfBigLambdaPlus X y lam u v).ofLp i)) := by
  rcases dln_wPlus_coord_ode h i with ⟨hd0, hc2, _, hode⟩
  have hGc := continuous_grad_dln_coord (X := X) (y := y)
    h.contDiff_u.continuous h.contDiff_v.continuous i
  have hlim : Tendsto (fun t ↦ (wPlus (u t) (v t)).ofLp i) atTop
      (𝓝 ((wPlus uInf vInf).ofLp i)) :=
    tendsto_euclidean_iff'.mp (by simpa only [wPlus_def] using hu.add hv) i
  have hasymp := scalar_pole_crossing_asymptotics hlam (σ := 1)
    (wPlus_ne_zero_of_balancedness_pos (hΔ₀ i)) hd0 hc2 hGc hode hlim
    (wPlus_ne_zero_of_balancedness_pos (hΔInf i)) (hg_lim i) (hconv_zero i)
  refine ⟨hasymp.1, ?_⟩
  rw [mgfBigLambdaPlus_ofLp, mgfParityPlus_ofLp, mgfCrossingPlus_ofLp,
    show -(2 / lam) = -(1 : ℝ) * (2 / lam) by ring,
    show gInf.ofLp i = (1 : ℝ) * gInf.ofLp i by ring]
  exact hasymp.2

private lemma wMinus_asymptotics_coord {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v)
    (hΔ₀ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {uInf vInf gInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i)
    (hg_lim : ∀ i, Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i) atTop (𝓝 (gInf.ofLp i)))
    (hconv_zero : ∀ i, Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i *
        Real.exp (-(t - s) / lam)) atTop (𝓝 0))
    (i : Fin d) :
    IntegrableOn (fun t ↦ ∫ s in (0 : ℝ)..t,
      if (wMinus (u t) (v t)).ofLp i * (wMinus (u s) (v s)).ofLp i < 0 then
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
      else 0) (Ioi (0 : ℝ)) volume ∧
    Tendsto (fun τ : ℝ ↦
      cauchyPVOn (nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i))
        (fun t ↦ modifiedPVOn lam (nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i))
          (fun s ↦
            (deriv (fun r ↦ (wMinus (u r) (v r)).ofLp i) s / (wMinus (u s) (v s)).ofLp i) ^ 2 *
              Real.exp (-(t - s) / lam) *
              Real.sign ((wMinus (u t) (v t)).ofLp i * (wMinus (u s) (v s)).ofLp i)) t) τ)
      atTop (𝓝 (Real.log |(wMinus (u 0) (v 0)).ofLp i| -
        Real.log |(wMinus uInf vInf).ofLp i * Real.exp (-gInf.ofLp i)| -
        (mgfBigLambdaMinus X y lam u v).ofLp i)) := by
  rcases dln_wMinus_coord_ode h i with ⟨hd0, hc2, _, hode⟩
  have hGc := continuous_grad_dln_coord (X := X) (y := y)
    h.contDiff_u.continuous h.contDiff_v.continuous i
  have hlim : Tendsto (fun t ↦ (wMinus (u t) (v t)).ofLp i) atTop
      (𝓝 ((wMinus uInf vInf).ofLp i)) :=
    tendsto_euclidean_iff'.mp (by simpa only [wMinus_def] using hu.sub hv) i
  have hasymp := scalar_pole_crossing_asymptotics hlam (σ := -1)
    (wMinus_ne_zero_of_balancedness_pos (hΔ₀ i)) hd0 hc2 hGc hode hlim
    (wMinus_ne_zero_of_balancedness_pos (hΔInf i)) (hg_lim i) (hconv_zero i)
  refine ⟨hasymp.1, ?_⟩
  rw [mgfBigLambdaMinus_ofLp, mgfParityMinus_ofLp, mgfCrossingMinus_ofLp,
    show (2 / lam) = -(-1 : ℝ) * (2 / lam) by ring,
    show -gInf.ofLp i = (-1 : ℝ) * gInf.ofLp i by ring]
  exact hasymp.2

/-- **Lemma 1**: assuming convergence of $(u_t, v_t)$ with
$\dot{u}_t, \dot{v}_t \to 0$ and strictly positive initial and asymptotic balancedness
($\Delta_{0,i} > 0$, $\Delta_{\infty,i} > 0$), for every coordinate $i \in [d]$ both outer
principal value limits $\Omega_{+,i}, \Omega_{-,i}$ exist and are finite, and both sign-flip
integrals in $\Lambda_{+,i}, \Lambda_{-,i}$ are integrable on $(0, \infty)$. -/
theorem lemma_integral_quantities {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v)
    (hΔ₀ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hdu : Tendsto (deriv u) atTop (𝓝 0)) (hdv : Tendsto (deriv v) atTop (𝓝 0))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) (i : Fin d) :
    (∃ val : ℝ, Tendsto (fun τ : ℝ ↦
      cauchyPVOn (nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i))
        (fun t ↦ modifiedPVOn lam (nonnegZeroFinset (fun s ↦ (wPlus (u s) (v s)).ofLp i))
          (fun s ↦
            (deriv (fun r ↦ (wPlus (u r) (v r)).ofLp i) s / (wPlus (u s) (v s)).ofLp i) ^ 2 *
              Real.exp (-(t - s) / lam) *
              Real.sign ((wPlus (u t) (v t)).ofLp i * (wPlus (u s) (v s)).ofLp i)) t) τ)
      atTop (𝓝 val)) ∧
    (∃ val : ℝ, Tendsto (fun τ : ℝ ↦
      cauchyPVOn (nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i))
        (fun t ↦ modifiedPVOn lam (nonnegZeroFinset (fun s ↦ (wMinus (u s) (v s)).ofLp i))
          (fun s ↦
            (deriv (fun r ↦ (wMinus (u r) (v r)).ofLp i) s / (wMinus (u s) (v s)).ofLp i) ^ 2 *
              Real.exp (-(t - s) / lam) *
              Real.sign ((wMinus (u t) (v t)).ofLp i * (wMinus (u s) (v s)).ofLp i)) t) τ)
      atTop (𝓝 val)) ∧
    IntegrableOn (fun t ↦ ∫ s in (0 : ℝ)..t,
      if (wPlus (u t) (v t)).ofLp i * (wPlus (u s) (v s)).ofLp i < 0 then
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
      else 0) (Ioi (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ∫ s in (0 : ℝ)..t,
      if (wMinus (u t) (v t)).ofLp i * (wMinus (u s) (v s)).ofLp i < 0 then
        (gradLeastSquaresLoss X y (predictor (u s) (v s))).ofLp i * Real.exp (-(t - s) / lam)
      else 0) (Ioi (0 : ℝ)) volume := by
  obtain ⟨_, _, _, _, _, ⟨gInf, _, hgInf_lim⟩, hconv_zero⟩ :=
    lemma_gradient_integral hlam h hu hv hdu hdv hΔInf
  have hg_coord := fun j ↦
    grad_coord_tendsto_of_tendsto h.contDiff_u.continuous h.contDiff_v.continuous hgInf_lim j
  have hP := wPlus_asymptotics_coord hlam h hΔ₀ hu hv hΔInf hg_coord hconv_zero i
  have hM := wMinus_asymptotics_coord hlam h hΔ₀ hu hv hΔInf hg_coord hconv_zero i
  exact ⟨⟨_, hP.2⟩, ⟨_, hM.2⟩, hP.1, hM.1⟩

private lemma abs_exp_of_omega_eq {w₀ wInf g om Λ I : ℝ}
    (hw₀ : w₀ ≠ 0) (hwInf : wInf ≠ 0) (hI : I = om + Λ)
    (hom : om = Real.log |w₀| - Real.log |wInf * Real.exp g| - Λ) :
    |wInf * Real.exp g| = |w₀| * Real.exp (-I) := by
  have hlog_eq : Real.log |wInf * Real.exp g| = Real.log |w₀| - I := by linarith
  have hw₀_pos : 0 < |w₀| := abs_pos.mpr hw₀
  have hwInf_pos : 0 < |wInf * Real.exp g| := abs_pos.mpr (mul_ne_zero hwInf (Real.exp_ne_zero _))
  have hexp := congrArg Real.exp hlog_eq
  rw [Real.exp_log hwInf_pos, Real.exp_sub, Real.exp_log hw₀_pos, div_eq_mul_inv,
    ← Real.exp_neg] at hexp
  exact hexp

/-- Coordinatewise magnitude identity for $\alpha_{+, \infty}$ (`Continuous-Time_Theorems.tex:424`):
$|w_{+, \infty, i} e^{g_{\infty, i}}| = |w_{+, 0, i}| e^{-I_{+, i}}$. -/
theorem mgfAlphaPlus_abs_eq {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v)
    (hΔ₀ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {uInf vInf gInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hdu : Tendsto (deriv u) atTop (𝓝 0)) (hdv : Tendsto (deriv v) atTop (𝓝 0))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i)
    (hgInf : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      gradLeastSquaresLoss X y (predictor (u s) (v s))) atTop (𝓝 gInf))
    (i : Fin d) :
    |(wPlus uInf vInf).ofLp i * Real.exp (gInf.ofLp i)| =
      |(wPlus (u 0) (v 0)).ofLp i| * Real.exp (-(mgfIPlus X y lam u v).ofLp i) := by
  obtain ⟨_, _, _, _, _, ⟨gInf', _, hgInf'⟩, hconv_zero⟩ :=
    lemma_gradient_integral hlam h hu hv hdu hdv hΔInf
  have hg_eq : gInf = gInf' := tendsto_nhds_unique hgInf hgInf'
  subst hg_eq
  have hg_coord := fun j ↦
    grad_coord_tendsto_of_tendsto h.contDiff_u.continuous h.contDiff_v.continuous hgInf j
  have hω := (wPlus_asymptotics_coord hlam h hΔ₀ hu hv hΔInf hg_coord hconv_zero i).2.limUnder_eq
  rw [← mgfOmegaPlus_ofLp lam u v i] at hω
  exact abs_exp_of_omega_eq (wPlus_ne_zero_of_balancedness_pos (hΔ₀ i))
    (wPlus_ne_zero_of_balancedness_pos (hΔInf i)) (mgfIPlus_ofLp X y lam u v i) hω

/-- Coordinatewise magnitude identity for $\alpha_{-, \infty}$ (`Continuous-Time_Theorems.tex:424`):
$|w_{-, \infty, i} e^{-g_{\infty, i}}| = |w_{-, 0, i}| e^{-I_{-, i}}$. -/
theorem mgfAlphaMinus_abs_eq {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v)
    (hΔ₀ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {uInf vInf gInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hdu : Tendsto (deriv u) atTop (𝓝 0)) (hdv : Tendsto (deriv v) atTop (𝓝 0))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i)
    (hgInf : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t,
      gradLeastSquaresLoss X y (predictor (u s) (v s))) atTop (𝓝 gInf))
    (i : Fin d) :
    |(wMinus uInf vInf).ofLp i * Real.exp (-gInf.ofLp i)| =
      |(wMinus (u 0) (v 0)).ofLp i| * Real.exp (-(mgfIMinus X y lam u v).ofLp i) := by
  obtain ⟨_, _, _, _, _, ⟨gInf', _, hgInf'⟩, hconv_zero⟩ :=
    lemma_gradient_integral hlam h hu hv hdu hdv hΔInf
  have hg_eq : gInf = gInf' := tendsto_nhds_unique hgInf hgInf'
  subst hg_eq
  have hg_coord := fun j ↦
    grad_coord_tendsto_of_tendsto h.contDiff_u.continuous h.contDiff_v.continuous hgInf j
  have hω := (wMinus_asymptotics_coord hlam h hΔ₀ hu hv hΔInf hg_coord hconv_zero i).2.limUnder_eq
  rw [← mgfOmegaMinus_ofLp lam u v i] at hω
  exact abs_exp_of_omega_eq (wMinus_ne_zero_of_balancedness_pos (hΔ₀ i))
    (wMinus_ne_zero_of_balancedness_pos (hΔInf i)) (mgfIMinus_ofLp X y lam u v i) hω

/-- Trajectory-dependent balancedness limit formula (`\label{main_mgf:general}`,
`Continuous-Time_Theorems.tex:436`):
$\Delta_{\infty, i} = \Delta_{0, i} \exp(-(I_{+, i} + I_{-, i}))$. -/
theorem balancedness_limit_eq_mgf {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v)
    (hΔ₀ : ∀ i, 0 < (balancedness (u 0) (v 0)).ofLp i)
    {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hdu : Tendsto (deriv u) atTop (𝓝 0)) (hdv : Tendsto (deriv v) atTop (𝓝 0))
    (hΔInf : ∀ i, 0 < (balancedness uInf vInf).ofLp i) (i : Fin d) :
    (balancedness uInf vInf).ofLp i =
      (balancedness (u 0) (v 0)).ofLp i *
        Real.exp (-((mgfIPlus X y lam u v).ofLp i + (mgfIMinus X y lam u v).ofLp i)) := by
  obtain ⟨_, _, _, _, _, ⟨gInf, _, hgInf⟩, _⟩ :=
    lemma_gradient_integral hlam h hu hv hdu hdv hΔInf
  have hP := mgfAlphaPlus_abs_eq hlam h hΔ₀ hu hv hdu hdv hΔInf hgInf i
  have hM := mgfAlphaMinus_abs_eq hlam h hΔ₀ hu hv hdu hdv hΔInf hgInf i
  have hprod : (balancedness uInf vInf).ofLp i =
      |(wPlus uInf vInf).ofLp i * Real.exp (gInf.ofLp i)| *
        |(wMinus uInf vInf).ofLp i * Real.exp (-gInf.ofLp i)| := by
    rw [balancedness_ofLp_eq_abs_wPlus_mul_wMinus, ← abs_mul]
    congr 1
    calc (wPlus uInf vInf).ofLp i * (wMinus uInf vInf).ofLp i
        = (wPlus uInf vInf).ofLp i * (wMinus uInf vInf).ofLp i *
            (Real.exp (gInf.ofLp i) * Real.exp (-gInf.ofLp i)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = ((wPlus uInf vInf).ofLp i * Real.exp (gInf.ofLp i)) *
            ((wMinus uInf vInf).ofLp i * Real.exp (-gInf.ofLp i)) := by ring
  rw [hprod, hP, hM, balancedness_ofLp_eq_abs_wPlus_mul_wMinus, abs_mul, neg_add, Real.exp_add]
  ring

private lemma scalar_omega_eq_lam_integral_of_pos {lam : ℝ} (hlam : 0 < lam) {w : ℝ → ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hne : ∀ t ≥ 0, w t ≠ 0)
    (hq_int : IntegrableOn (fun t ↦ (deriv w t / w t) ^ 2) (Ici (0 : ℝ)) volume) :
    (limUnder atTop fun τ : ℝ ↦
      cauchyPVOn (nonnegZeroFinset w) (fun t ↦ modifiedPVOn lam (nonnegZeroFinset w) (fun s ↦
        (deriv w s / w s) ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t) τ) =
      lam * ∫ t in Ici (0 : ℝ), (deriv w t / w t) ^ 2 := by
  have hw_s : ContDiff ℝ ((1 : ℕ∞ω) + 1) w := hw_c2
  have hsucc := contDiff_succ_iff_deriv.mp hw_s
  have hw1 : Differentiable ℝ w := hsucc.1
  have hdw_cont : Continuous (deriv w) := (contDiff_one_iff_deriv.mp hsucc.2.2).1.continuous
  let q : ℝ → ℝ := fun t ↦ deriv w t / w t
  have hq_cont : ContinuousOn q (Ici 0) :=
    hdw_cont.continuousOn.div hw1.continuous.continuousOn hne
  have hq2_cont : ContinuousOn (fun t ↦ q t ^ 2) (Ici 0) := hq_cont.pow 2
  have hemp : nonnegZeroFinset w = ∅ := nonnegZeroFinset_eq_empty_of_ne_zero hne
  have hpos : ∀ t ≥ 0, ∀ s ≥ 0, 0 < w t * w s :=
    mul_pos_of_continuousOn_ne_zero hw1.continuous.continuousOn hne
  let gext : ℝ → ℝ := fun s ↦ (deriv w (max 0 s) / w (max 0 s)) ^ 2 * Real.exp (s / lam)
  have hgext_cont : Continuous gext := by
    have hmax : Continuous (fun s : ℝ ↦ max 0 s) := continuous_const.max continuous_id
    have hne_max : ∀ s : ℝ, w (max 0 s) ≠ 0 := fun s ↦ hne (max 0 s) (le_max_left 0 s)
    exact (((hdw_cont.comp hmax).div (hw1.continuous.comp hmax) hne_max).pow 2).mul
      (Real.continuous_exp.comp (continuous_id.div_const lam))
  let conv : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, q s ^ 2 * Real.exp (-(t - s) / lam)
  have hconv_eq : ∀ t ≥ 0, conv t = Real.exp (-t / lam) * ∫ s in (0 : ℝ)..t, gext s := fun t ht ↦ by
    dsimp only [conv]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    dsimp only [gext, q]
    rw [max_eq_right hs.1]
    have hexp : Real.exp (-t / lam) * Real.exp (s / lam) = Real.exp (-(t - s) / lam) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (deriv w s / w s) ^ 2 * Real.exp (-(t - s) / lam)
        = (deriv w s / w s) ^ 2 * (Real.exp (-t / lam) * Real.exp (s / lam)) := by rw [hexp]
      _ = Real.exp (-t / lam) * ((deriv w s / w s) ^ 2 * Real.exp (s / lam)) := by ring
  have hconv_cont : ContinuousOn conv (Ici 0) := by
    have hprod : Continuous (fun t ↦ Real.exp (-t / lam) * ∫ s in (0 : ℝ)..t, gext s) :=
      (Real.continuous_exp.comp (continuous_id.neg.div_const lam)).mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hgext_cont.intervalIntegrable a b) 0)
    exact hprod.continuousOn.congr fun t ht ↦ hconv_eq t ht
  have hmpv_eq : ∀ t ≥ 0,
      modifiedPVOn lam (nonnegZeroFinset w) (fun s ↦
        q s ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t = conv t := fun t ht ↦ by
    have hker_eq : ∀ s ∈ Icc 0 t,
        q s ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s) =
          q s ^ 2 * Real.exp (-(t - s) / lam) := fun s hs ↦ by
      rw [Real.sign_of_pos (hpos t ht s hs.1), mul_one]
    have hker_cont : ContinuousOn (fun s ↦
        q s ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) (Icc 0 t) :=
      ((hq2_cont.mono Icc_subset_Ici_self).mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).neg).div_const lam)).continuousOn).congr hker_eq
    rw [modifiedPVOn_eq_intervalIntegral_of_disjoint lam ht (by simp [hemp]) hker_cont]
    exact intervalIntegral.integral_congr fun s hs ↦ hker_eq s (by rwa [uIcc_of_le ht] at hs)
  have hcpv_eq : ∀ τ ≥ 0,
      cauchyPVOn (nonnegZeroFinset w) (fun t ↦ modifiedPVOn lam (nonnegZeroFinset w) (fun s ↦
        q s ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t) τ =
      lam * ∫ t in (0 : ℝ)..τ, q t ^ 2 * (1 - Real.exp (-(τ - t) / lam)) := fun τ hτ ↦ by
    have houter_cont : ContinuousOn (fun t ↦ modifiedPVOn lam (nonnegZeroFinset w) (fun s ↦
        q s ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t) (Icc 0 τ) :=
      (hconv_cont.mono Icc_subset_Ici_self).congr fun t ht ↦ hmpv_eq t ht.1
    rw [cauchyPVOn_eq_intervalIntegral_of_disjoint hτ (by simp [hemp]) houter_cont]
    rw [intervalIntegral.integral_congr (g := conv) fun t ht ↦
      hmpv_eq t (by rw [uIcc_of_le hτ] at ht; exact ht.1)]
    exact Optimization.integral_convolution_exp hlam.ne' hq2_cont hτ
  let f : ℝ → ℝ := fun t ↦ -(1 / lam) * Real.exp (-t / lam) * ∫ s in (0 : ℝ)..t, gext s
  have hf0 : f 0 = 0 := by simp [f]
  have hf_d : ∀ t ≥ 0, HasDerivAt f (-(1 / lam) * f t - (1 / lam) * q t ^ 2) t := fun t ht ↦ by
    have hexp_d : HasDerivAt (fun r ↦ -(1 / lam) * Real.exp (-r / lam))
        (-(1 / lam) * (-(1 / lam) * Real.exp (-t / lam))) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -r / lam) (-(1 / lam)) t := by
        simpa [neg_div, one_div] using (hasDerivAt_id' t).neg.div_const lam
      exact (hlin.exp.const_mul (-(1 / lam))).congr_deriv (by ring)
    have hI_d : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, gext s) (gext t) t :=
      intervalIntegral.integral_hasDerivAt_right (hgext_cont.intervalIntegrable 0 t)
        (hgext_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgext_cont.continuousAt
    refine (hexp_d.mul hI_d).congr_deriv ?_
    have hgext_t : gext t = q t ^ 2 * Real.exp (t / lam) := by
      dsimp only [gext, q]; rw [max_eq_right ht]
    have hexp_cancel : Real.exp (-t / lam) * Real.exp (t / lam) = 1 := by
      rw [← Real.exp_add, show -t / lam + t / lam = 0 by ring, Real.exp_zero]
    rw [hgext_t]
    calc -(1 / lam) * (-(1 / lam) * Real.exp (-t / lam)) * (∫ s in (0 : ℝ)..t, gext s) +
          -(1 / lam) * Real.exp (-t / lam) * (q t ^ 2 * Real.exp (t / lam))
        = -(1 / lam) * (-(1 / lam) * Real.exp (-t / lam) * ∫ s in (0 : ℝ)..t, gext s) -
            (1 / lam) * q t ^ 2 * (Real.exp (-t / lam) * Real.exp (t / lam)) := by ring
      _ = -(1 / lam) * f t - (1 / lam) * q t ^ 2 := by rw [hexp_cancel, mul_one]
  have hf : ∀ t ≥ 0, HasDerivAt f (deriv f t) t :=
    fun t ht ↦ (hf_d t ht).differentiableAt.hasDerivAt
  have hode : ∀ t ≥ 0, lam * deriv f t + f t + q t ^ 2 = 0 := fun t ht ↦ by
    rw [(hf_d t ht).deriv]
    have := hlam.ne'
    field_simp
    ring
  have hlim_ker :=
    ((Optimization.ode_regularity_integral_eq_neg hlam hf hf0 hq2_cont hode hq_int).2).const_mul lam
  have hlim_pv : Tendsto (fun τ : ℝ ↦
      cauchyPVOn (nonnegZeroFinset w) (fun t ↦ modifiedPVOn lam (nonnegZeroFinset w) (fun s ↦
        (deriv w s / w s) ^ 2 * Real.exp (-(t - s) / lam) * Real.sign (w t * w s)) t) τ)
      atTop (𝓝 (lam * ∫ t in Ici (0 : ℝ), q t ^ 2)) :=
    hlim_ker.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun τ hτ ↦ (hcpv_eq τ hτ).symm)
  exact hlim_pv.limUnder_eq

private lemma integrableOn_deriv_div_sq_of_ne_zero {w : ℝ → ℝ} {T₀ : ℝ}
    (hw_c2 : ContDiff ℝ 2 w) (hne : ∀ t ≥ 0, w t ≠ 0)
    (htail : IntegrableOn (fun t ↦ (deriv w t / w t) ^ 2) (Ici T₀) volume) :
    Continuous w ∧ IntegrableOn (fun t ↦ (deriv w t / w t) ^ 2) (Ici (0 : ℝ)) volume := by
  have hw_s : ContDiff ℝ ((1 : ℕ∞ω) + 1) w := hw_c2
  have hsucc := contDiff_succ_iff_deriv.mp hw_s
  have hdw_cont : Continuous (deriv w) := (contDiff_one_iff_deriv.mp hsucc.2.2).1.continuous
  have hq2_cont : ContinuousOn (fun t ↦ (deriv w t / w t) ^ 2) (Icc 0 T₀) :=
    (hdw_cont.continuousOn.div hsucc.1.continuous.continuousOn
      fun t (ht : t ∈ Icc 0 T₀) ↦ hne t ht.1).pow 2
  exact ⟨hsucc.1.continuous, (hq2_cont.integrableOn_Icc.union htail).mono_set fun t ht ↦
    (le_total t T₀).imp (fun hle ↦ ⟨ht, hle⟩) id⟩

/-- Simplified non-vanishing formula for $I_{+, i}$ (Appendix C.4):
when $w_{+, i}(t) \neq 0$ for all $t \ge 0$, $\Lambda_{+, i} = 0$ and
$I_{+, i} = \lambda \int_0^\infty (\dot{w}_{+, i}(t) / w_{+, i}(t))^2\,dt$. -/
theorem mgfIPlus_ofLp_eq_lam_integral_of_pos {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hdu : Tendsto (deriv u) atTop (𝓝 0)) (hdv : Tendsto (deriv v) atTop (𝓝 0))
    (hΔInf : ∀ j, 0 < (balancedness uInf vInf).ofLp j)
    {i : Fin d} (hne : ∀ t ≥ 0, (wPlus (u t) (v t)).ofLp i ≠ 0) :
    (mgfIPlus X y lam u v).ofLp i =
      lam * ∫ t in Ici (0 : ℝ),
        (deriv (fun s ↦ (wPlus (u s) (v s)).ofLp i) t / (wPlus (u t) (v t)).ofLp i) ^ 2 := by
  obtain ⟨T₀, _, _, hint_wP, _, _, _⟩ := lemma_gradient_integral hlam h hu hv hdu hdv hΔInf
  have hw_c2 : ContDiff ℝ 2 (fun s ↦ (wPlus (u s) (v s)).ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h.contDiff_wPlus
  rcases integrableOn_deriv_div_sq_of_ne_zero hw_c2 hne (hint_wP i) with ⟨hw_cont, hq_int⟩
  have hω := scalar_omega_eq_lam_integral_of_pos hlam hw_c2 hne hq_int
  have hΛ := mgfBigLambdaPlus_ofLp_eq_zero_of_ne_zero (X := X) (y := y) (lam := lam)
    hw_cont.continuousOn hne
  rw [mgfIPlus_ofLp, hΛ, add_zero, mgfOmegaPlus_ofLp]
  exact hω

/-- Simplified non-vanishing formula for $I_{-, i}$ (Appendix C.4):
when $w_{-, i}(t) \neq 0$ for all $t \ge 0$, $\Lambda_{-, i} = 0$ and
$I_{-, i} = \lambda \int_0^\infty (\dot{w}_{-, i}(t) / w_{-, i}(t))^2\,dt$. -/
theorem mgfIMinus_ofLp_eq_lam_integral_of_pos {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) {u v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsDLNMGFSolution X y lam u v) {uInf vInf : EuclideanSpace ℝ (Fin d)}
    (hu : Tendsto u atTop (𝓝 uInf)) (hv : Tendsto v atTop (𝓝 vInf))
    (hdu : Tendsto (deriv u) atTop (𝓝 0)) (hdv : Tendsto (deriv v) atTop (𝓝 0))
    (hΔInf : ∀ j, 0 < (balancedness uInf vInf).ofLp j)
    {i : Fin d} (hne : ∀ t ≥ 0, (wMinus (u t) (v t)).ofLp i ≠ 0) :
    (mgfIMinus X y lam u v).ofLp i =
      lam * ∫ t in Ici (0 : ℝ),
        (deriv (fun s ↦ (wMinus (u s) (v s)).ofLp i) t / (wMinus (u t) (v t)).ofLp i) ^ 2 := by
  obtain ⟨T₀, _, _, _, hint_wM, _, _⟩ := lemma_gradient_integral hlam h hu hv hdu hdv hΔInf
  have hw_c2 : ContDiff ℝ 2 (fun s ↦ (wMinus (u s) (v s)).ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h.contDiff_wMinus
  rcases integrableOn_deriv_div_sq_of_ne_zero hw_c2 hne (hint_wM i) with ⟨hw_cont, hq_int⟩
  have hω := scalar_omega_eq_lam_integral_of_pos hlam hw_c2 hne hq_int
  have hΛ := mgfBigLambdaMinus_ofLp_eq_zero_of_ne_zero (X := X) (y := y) (lam := lam)
    hw_cont.continuousOn hne
  rw [mgfIMinus_ofLp, hΛ, add_zero, mgfOmegaMinus_ofLp]
  exact hω

end LemmaOneAndNonVanishing

end Papers.arxiv_2403_05293
