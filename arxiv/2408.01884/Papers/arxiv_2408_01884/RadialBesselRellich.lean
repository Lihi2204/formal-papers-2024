module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2408_01884.DiffHardy

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Bessel Operator Identity and Sharp Power-Weighted Bessel--Rellich Estimate

This module formalizes the radial Sturm--Liouville / Bessel operator, the power-weighted `L²`
expansion of its square (Lemma 4.3, `\lb{l4.3}`), and the unconditional sharp radial
Bessel--Rellich lower bound on `(r₁, r₂)` (Lemma 4.4, `\lb{l4.4}`) from Section 4 of
Fritz Gesztesy and Michael M. H. Pang, *Optimal Power-Weighted Birman--Hardy--Rellich-type
Inequalities on Finite Intervals and Annuli* (`arXiv:2408.01884`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.01884».radialBesselOp`,
  `Papers.«arxiv-2408.01884».radialBesselOp_eq_of_contDiffAt`:
  the radial differential expression `-r^(1 - n) * (r^(n - 1) * g')' + lam * r^(-2) * g` and its
  expanded second-order form for `C²` functions at `0 < r`.
* `Papers.«arxiv-2408.01884».radialBesselOp_weighted_sq_eq`:
  power-weighted `L²((r₁, r₂))` expansion of `(radialBesselOp n lam f r)^2` for compactly supported
  `C²` functions on `(r₁, r₂)` (Lemma `\lb{l4.3}`, eq. `\lb{4.11}`).
* `Papers.«arxiv-2408.01884».rellichGamma`,
  `Papers.«arxiv-2408.01884».radialBesselOp_weighted_sq_ge`:
  the parameter `((n - 2)^2 - (α - 2)^2) / 4` (eq. `\lb{4.13}`) and the sharp power-weighted radial
  Bessel--Rellich inequality on `(r₁, r₂)` for all `α : ℝ` and `0 ≤ lam` (Lemma `\lb{l4.4}`).

## Source correspondence

Formalizes lines 996--1040 of `main.tex` (`arXiv:2408.01884`):
* Lemma 4.3 (`\lb{l4.3}`, eq. `\lb{4.11}`): `radialBesselOp`, `radialBesselOp_weighted_sq_eq`.
* Lemma 4.4 (`\lb{l4.4}`, eq. `\lb{4.13}`): `rellichGamma`, `radialBesselOp_weighted_sq_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01884

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Topology

/-! ### Radial Sturm--Liouville / Bessel differential expression -/

/-- Radial Sturm--Liouville / Bessel differential expression
`-r^(1 - n) * (r^(n - 1) * g')' + lam * r^(-2) * g`. -/
noncomputable def radialBesselOp (n : ℕ) (lam : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  -r ^ (1 - (n : ℝ)) * deriv (fun s : ℝ ↦ s ^ ((n : ℝ) - 1) * deriv g s) r +
    lam * r ^ (-2 : ℝ) * g r

/-- Definitional unfolding of `radialBesselOp`. -/
theorem radialBesselOp_def (n : ℕ) (lam : ℝ) (g : ℝ → ℝ) (r : ℝ) :
    radialBesselOp n lam g r =
      -r ^ (1 - (n : ℝ)) * deriv (fun s : ℝ ↦ s ^ ((n : ℝ) - 1) * deriv g s) r +
        lam * r ^ (-2 : ℝ) * g r := by
  rfl

/-- Expanded second-order form of `radialBesselOp` for `C²` radial functions at `0 < r`. -/
theorem radialBesselOp_eq_of_contDiffAt {n : ℕ} {lam : ℝ} {g : ℝ → ℝ} {r : ℝ}
    (hg : ContDiffAt ℝ 2 g r) (hr : 0 < r) :
    radialBesselOp n lam g r =
      -deriv (deriv g) r - ((n : ℝ) - 1) * r⁻¹ * deriv g r + lam * r ^ (-2 : ℝ) * g r := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ ((n : ℝ) - 1)) (((n : ℝ) - 1) * r ^ ((n : ℝ) - 2)) r :=
    (Real.hasDerivAt_rpow_const (x := r) (p := (n : ℝ) - 1) (Or.inl hr.ne')).congr_deriv (by ring)
  have hdg : ContDiffAt ℝ 1 (deriv g) r := by
    obtain ⟨f', ⟨u, hu, hf'⟩, hcd⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hg
    have hev : deriv g =ᶠ[𝓝 r] fun x ↦ f' x 1 := by
      filter_upwards [hu] with x hx
      exact (hf' x hx).hasDerivAt.deriv
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp r hcd
      ).congr_of_eventuallyEq hev
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) r) r :=
    (hdg.differentiableAt one_ne_zero).hasDerivAt
  rw [radialBesselOp_def, (hd1.fun_mul hd2).deriv]
  have hp1 : r ^ (1 - (n : ℝ)) * r ^ ((n : ℝ) - 1) = 1 := by
    rw [← Real.rpow_add hr]
    norm_num
  have hp2 : r ^ (1 - (n : ℝ)) * r ^ ((n : ℝ) - 2) = r⁻¹ := by
    rw [← Real.rpow_add hr, show (1 - (n : ℝ)) + ((n : ℝ) - 2) = -1 by ring, Real.rpow_neg_one]
  calc
    -r ^ (1 - (n : ℝ)) *
        (((n : ℝ) - 1) * r ^ ((n : ℝ) - 2) * deriv g r + r ^ ((n : ℝ) - 1) * deriv (deriv g) r) +
      lam * r ^ (-2 : ℝ) * g r
      = -(r ^ (1 - (n : ℝ)) * r ^ ((n : ℝ) - 1)) * deriv (deriv g) r -
          ((n : ℝ) - 1) * (r ^ (1 - (n : ℝ)) * r ^ ((n : ℝ) - 2)) * deriv g r +
          lam * r ^ (-2 : ℝ) * g r := by ring
    _ = -deriv (deriv g) r - ((n : ℝ) - 1) * r⁻¹ * deriv g r + lam * r ^ (-2 : ℝ) * g r := by
      rw [hp1, hp2]
      ring

/-! ### Weighted radial Bessel square expansion and Rellich-type lower bound -/

private lemma continuousOn_rpow_Icc_pos {a b : ℝ} (ha : 0 < a) (β : ℝ) :
    ContinuousOn (fun r : ℝ ↦ r ^ β) (Set.Icc a b) :=
  continuousOn_id.rpow_const fun _ hr ↦ Or.inl (ha.trans_le hr.1).ne'

private lemma contDiff_one_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  simpa only [iteratedDeriv_one] using
    (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1).mp hf).2

/-- Power-weighted `L²((r₁, r₂))` expansion of the squared radial Bessel operator for compactly
supported `C²` functions on `(r₁, r₂)`. -/
theorem radialBesselOp_weighted_sq_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (α : ℝ) (n : ℕ) (lam : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hts : tsupport f ⊆ Set.Ioo r₁ r₂) :
    ∫ r in Set.Ioo r₁ r₂, r ^ (α + (n : ℝ) - 1) * (radialBesselOp n lam f r) ^ 2 =
      (∫ r in Set.Ioo r₁ r₂, r ^ (α + (n : ℝ) - 1) * (iteratedDeriv 2 f r) ^ 2) +
        (2 * lam + ((n : ℝ) - 1) * (1 - α)) *
          (∫ r in Set.Ioo r₁ r₂, r ^ (α + (n : ℝ) - 3) * (deriv f r) ^ 2) +
        lam * (lam + (α + (n : ℝ) - 4) * (2 - α)) *
          (∫ r in Set.Ioo r₁ r₂, r ^ (α + (n : ℝ) - 5) * (f r) ^ 2) := by
  have hdf : ContDiff ℝ 1 (deriv f) := contDiff_one_deriv_of_two hf
  have hddf_cont : Continuous (deriv (deriv f)) := hdf.continuous_deriv le_rfl
  let B : ℝ → ℝ := fun r ↦
    ((n : ℝ) - 1) * r ^ (α + (n : ℝ) - 2) * (deriv f r) ^ 2 -
      2 * lam * r ^ (α + (n : ℝ) - 3) * f r * deriv f r +
      lam * (α - 2) * r ^ (α + (n : ℝ) - 4) * (f r) ^ 2
  let B' : ℝ → ℝ := fun r ↦
    ((n : ℝ) - 1) * ((α + (n : ℝ) - 2) * r ^ (α + (n : ℝ) - 3) * (deriv f r) ^ 2 +
        r ^ (α + (n : ℝ) - 2) * (2 * deriv f r * deriv (deriv f) r)) -
      2 * lam * (((α + (n : ℝ) - 3) * r ^ (α + (n : ℝ) - 4) * f r +
        r ^ (α + (n : ℝ) - 3) * deriv f r) * deriv f r +
        r ^ (α + (n : ℝ) - 3) * f r * deriv (deriv f) r) +
      lam * (α - 2) * ((α + (n : ℝ) - 4) * r ^ (α + (n : ℝ) - 5) * (f r) ^ 2 +
        r ^ (α + (n : ℝ) - 4) * (2 * f r * deriv f r))
  have hB_deriv : ∀ r ∈ Set.uIcc r₁ r₂, HasDerivAt B (B' r) r := by
    intro r hr
    rw [Set.uIcc_of_le hr₁₂.le] at hr
    have hrpos : 0 < r := hr₁.trans_le hr.1
    have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ (α + (n : ℝ) - 2))
        ((α + (n : ℝ) - 2) * r ^ (α + (n : ℝ) - 3)) r :=
      (Real.hasDerivAt_rpow_const (x := r) (p := α + (n : ℝ) - 2) (Or.inl hrpos.ne')).congr_deriv
        (by ring)
    have hp3 : HasDerivAt (fun s : ℝ ↦ s ^ (α + (n : ℝ) - 3))
        ((α + (n : ℝ) - 3) * r ^ (α + (n : ℝ) - 4)) r :=
      (Real.hasDerivAt_rpow_const (x := r) (p := α + (n : ℝ) - 3) (Or.inl hrpos.ne')).congr_deriv
        (by ring)
    have hp4 : HasDerivAt (fun s : ℝ ↦ s ^ (α + (n : ℝ) - 4))
        ((α + (n : ℝ) - 4) * r ^ (α + (n : ℝ) - 5)) r :=
      (Real.hasDerivAt_rpow_const (x := r) (p := α + (n : ℝ) - 4) (Or.inl hrpos.ne')).congr_deriv
        (by ring)
    have hdf_at : HasDerivAt f (deriv f r) r := (hf.differentiable (by norm_num) r).hasDerivAt
    have hddf_at : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
      (hdf.differentiable one_ne_zero r).hasDerivAt
    have hdf2 : HasDerivAt (fun s : ℝ ↦ (deriv f s) ^ 2) (2 * deriv f r * deriv (deriv f) r) r :=
      (hddf_at.pow 2).congr_deriv (by ring)
    have hf2 : HasDerivAt (fun s : ℝ ↦ (f s) ^ 2) (2 * f r * deriv f r) r :=
      (hdf_at.pow 2).congr_deriv (by ring)
    have ht1 : HasDerivAt (fun s : ℝ ↦ ((n : ℝ) - 1) * s ^ (α + (n : ℝ) - 2) * (deriv f s) ^ 2)
        (((n : ℝ) - 1) * ((α + (n : ℝ) - 2) * r ^ (α + (n : ℝ) - 3) * (deriv f r) ^ 2 +
          r ^ (α + (n : ℝ) - 2) * (2 * deriv f r * deriv (deriv f) r))) r := by
      simpa only [mul_assoc] using (hp2.fun_mul hdf2).const_mul ((n : ℝ) - 1)
    have ht2 : HasDerivAt (fun s : ℝ ↦ 2 * lam * s ^ (α + (n : ℝ) - 3) * f s * deriv f s)
        (2 * lam * (((α + (n : ℝ) - 3) * r ^ (α + (n : ℝ) - 4) * f r +
          r ^ (α + (n : ℝ) - 3) * deriv f r) * deriv f r +
          r ^ (α + (n : ℝ) - 3) * f r * deriv (deriv f) r)) r := by
      simpa only [mul_assoc] using
        (((hp3.fun_mul hdf_at).fun_mul hddf_at).const_mul (2 * lam)).congr_deriv (by ring)
    have ht3 : HasDerivAt (fun s : ℝ ↦ lam * (α - 2) * s ^ (α + (n : ℝ) - 4) * (f s) ^ 2)
        (lam * (α - 2) * ((α + (n : ℝ) - 4) * r ^ (α + (n : ℝ) - 5) * (f r) ^ 2 +
          r ^ (α + (n : ℝ) - 4) * (2 * f r * deriv f r))) r := by
      simpa only [mul_assoc] using (hp4.fun_mul hf2).const_mul (lam * (α - 2))
    exact (ht1.sub ht2).add ht3
  have hB'_cont : ContinuousOn B' (Set.Icc r₁ r₂) := by
    have cf : ContinuousOn f (Set.Icc r₁ r₂) := hf.continuous.continuousOn
    have cdf : ContinuousOn (deriv f) (Set.Icc r₁ r₂) := hdf.continuous.continuousOn
    have cddf : ContinuousOn (deriv (deriv f)) (Set.Icc r₁ r₂) := hddf_cont.continuousOn
    have cr2 := continuousOn_rpow_Icc_pos (b := r₂) hr₁ (α + (n : ℝ) - 2)
    have cr3 := continuousOn_rpow_Icc_pos (b := r₂) hr₁ (α + (n : ℝ) - 3)
    have cr4 := continuousOn_rpow_Icc_pos (b := r₂) hr₁ (α + (n : ℝ) - 4)
    have cr5 := continuousOn_rpow_Icc_pos (b := r₂) hr₁ (α + (n : ℝ) - 5)
    exact ((continuousOn_const.mul (((continuousOn_const.mul cr3).mul (cdf.pow 2)).add
      (cr2.mul ((continuousOn_const.mul cdf).mul cddf)))).sub
      (continuousOn_const.mul (((((continuousOn_const.mul cr4).mul cf).add
        (cr3.mul cdf)).mul cdf).add ((cr3.mul cf).mul cddf)))).add
      (continuousOn_const.mul (((continuousOn_const.mul cr5).mul (cf.pow 2)).add
        (cr4.mul ((continuousOn_const.mul cf).mul cdf))))
  have hB_int : ∫ r in r₁..r₂, B' r = 0 := by
    have hr₁_not : r₁ ∉ tsupport f := fun h ↦ lt_irrefl r₁ (hts h).1
    have hr₂_not : r₂ ∉ tsupport f := fun h ↦ lt_irrefl r₂ (hts h).2
    have hdr₁_not : r₁ ∉ tsupport (deriv f) := fun h ↦ hr₁_not (tsupport_deriv_subset h)
    have hdr₂_not : r₂ ∉ tsupport (deriv f) := fun h ↦ hr₂_not (tsupport_deriv_subset h)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv
      (hB'_cont.intervalIntegrable_of_Icc hr₁₂.le)]
    simp [B, image_eq_zero_of_notMem_tsupport hr₁_not, image_eq_zero_of_notMem_tsupport hr₂_not,
      image_eq_zero_of_notMem_tsupport hdr₁_not, image_eq_zero_of_notMem_tsupport hdr₂_not]
  let I₂ : ℝ → ℝ := fun r ↦ r ^ (α + (n : ℝ) - 1) * (iteratedDeriv 2 f r) ^ 2
  let I₁ : ℝ → ℝ := fun r ↦ r ^ (α + (n : ℝ) - 3) * (deriv f r) ^ 2
  let I₀ : ℝ → ℝ := fun r ↦ r ^ (α + (n : ℝ) - 5) * (f r) ^ 2
  have hI₂ : IntervalIntegrable I₂ volume r₁ r₂ :=
    ((continuousOn_rpow_Icc_pos hr₁ _).mul
      ((hf.continuous_iteratedDeriv 2 le_rfl).continuousOn.pow 2)).intervalIntegrable_of_Icc hr₁₂.le
  have hI₁ : IntervalIntegrable I₁ volume r₁ r₂ :=
    ((continuousOn_rpow_Icc_pos hr₁ _).mul
      (hdf.continuous.continuousOn.pow 2)).intervalIntegrable_of_Icc hr₁₂.le
  have hI₀ : IntervalIntegrable I₀ volume r₁ r₂ :=
    ((continuousOn_rpow_Icc_pos hr₁ _).mul
      (hf.continuous.continuousOn.pow 2)).intervalIntegrable_of_Icc hr₁₂.le
  have hB'_int : IntervalIntegrable B' volume r₁ r₂ :=
    hB'_cont.intervalIntegrable_of_Icc hr₁₂.le
  have hpt : ∀ r ∈ Set.uIcc r₁ r₂,
      r ^ (α + (n : ℝ) - 1) * (radialBesselOp n lam f r) ^ 2 =
        I₂ r + (2 * lam + ((n : ℝ) - 1) * (1 - α)) * I₁ r +
          lam * (lam + (α + (n : ℝ) - 4) * (2 - α)) * I₀ r + B' r := by
    intro r hr
    rw [Set.uIcc_of_le hr₁₂.le] at hr
    have hrpos : 0 < r := hr₁.trans_le hr.1
    have hrne : r ≠ 0 := hrpos.ne'
    rw [radialBesselOp_eq_of_contDiffAt hf.contDiffAt hrpos]
    have hit2 : iteratedDeriv 2 f r = deriv (deriv f) r := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hrm2 : r ^ (-2 : ℝ) = (r⁻¹) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hrpos.le, Real.rpow_natCast,
        inv_pow]
    have hp1 : r ^ (α + (n : ℝ) - 1) = r ^ (α + (n : ℝ) - 5) * r ^ 4 := by
      rw [← Real.rpow_natCast r 4, ← Real.rpow_add hrpos]; congr 1; ring
    have hp2 : r ^ (α + (n : ℝ) - 2) = r ^ (α + (n : ℝ) - 5) * r ^ 3 := by
      rw [← Real.rpow_natCast r 3, ← Real.rpow_add hrpos]; congr 1; ring
    have hp3 : r ^ (α + (n : ℝ) - 3) = r ^ (α + (n : ℝ) - 5) * r ^ 2 := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hrpos]; congr 1; ring
    have hp4 : r ^ (α + (n : ℝ) - 4) = r ^ (α + (n : ℝ) - 5) * r := by
      calc
        r ^ (α + (n : ℝ) - 4) = r ^ ((α + (n : ℝ) - 5) + 1) := by congr 1; ring
        _ = r ^ (α + (n : ℝ) - 5) * r ^ (1 : ℝ) := Real.rpow_add hrpos _ _
        _ = r ^ (α + (n : ℝ) - 5) * r := by rw [Real.rpow_one]
    dsimp only [I₂, I₁, I₀, B']
    rw [hit2, hrm2, hp1, hp2, hp3, hp4]
    field_simp [hrne]
    ring
  have hint_eq : ∫ r in r₁..r₂, r ^ (α + (n : ℝ) - 1) * (radialBesselOp n lam f r) ^ 2 =
      (∫ r in r₁..r₂, I₂ r) + (2 * lam + ((n : ℝ) - 1) * (1 - α)) * (∫ r in r₁..r₂, I₁ r) +
        lam * (lam + (α + (n : ℝ) - 4) * (2 - α)) * (∫ r in r₁..r₂, I₀ r) := by
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add
        ((hI₂.add (hI₁.const_mul _)).add (hI₀.const_mul _)) hB'_int,
      hB_int, add_zero,
      intervalIntegral.integral_add (hI₂.add (hI₁.const_mul _)) (hI₀.const_mul _),
      intervalIntegral.integral_add hI₂ (hI₁.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simpa only [I₂, I₁, I₀, intervalIntegral.integral_of_le hr₁₂.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] using hint_eq

/-- Parameter `((n - 2)^2 - (α - 2)^2) / 4` appearing in the power-weighted Rellich constant on
annuli in `ℝ^n`. -/
noncomputable def rellichGamma (n : ℕ) (α : ℝ) : ℝ :=
  (((n : ℝ) - 2) ^ 2 - (α - 2) ^ 2) / 4

/-- Definitional unfolding of `rellichGamma`. -/
theorem rellichGamma_def (n : ℕ) (α : ℝ) :
    rellichGamma n α = (((n : ℝ) - 2) ^ 2 - (α - 2) ^ 2) / 4 := by
  rfl

/-- Unconditional sharp power-weighted radial Bessel--Rellich inequality on `(r₁, r₂)` for all
`α : ℝ` and `0 ≤ lam`. -/
theorem radialBesselOp_weighted_sq_ge {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (α : ℝ) (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (hts : tsupport f ⊆ Set.Ioo r₁ r₂) :
    ((rellichGamma n α + lam) ^ 2 + (Real.pi / Real.log (r₂ / r₁)) ^ 4 +
        (((α - 2) ^ 2 + ((n : ℝ) - 2) ^ 2) / 2 + 2 * lam) *
          (Real.pi / Real.log (r₂ / r₁)) ^ 2) *
      ∫ r in Set.Ioo r₁ r₂, r ^ (α + (n : ℝ) - 5) * (f r) ^ 2 ≤
    ∫ r in Set.Ioo r₁ r₂, r ^ (α + (n : ℝ) - 1) * (radialBesselOp n lam f r) ^ 2 := by
  let β : ℝ := (α + (n : ℝ) - 4) / 2
  let g : ℝ → ℝ := fun r ↦ r ^ β * f r
  have hg : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro r
    rcases lt_or_ge r r₁ with hlt | hge
    · have hev : g =ᶠ[𝓝 r] 0 := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        have hs_not : s ∉ tsupport f := fun h ↦ lt_irrefl s (hs.trans (hts h).1)
        simp [g, image_eq_zero_of_notMem_tsupport hs_not]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hrpos : 0 < r := hr₁.trans_le hge
      exact (contDiffAt_id.rpow_const_of_ne hrpos.ne').mul hf.contDiffAt
  have hg_supp : HasCompactSupport g := hsupp.mul_left
  have hg_ts : tsupport g ⊆ Set.Ioo r₁ r₂ := tsupport_mul_subset_right.trans hts
  have hdg : ContDiff ℝ 1 (deriv g) := contDiff_one_deriv_of_two hg
  let h : ℝ → ℝ := fun r ↦ r * deriv g r
  have hh : ContDiff ℝ 1 h := contDiff_id.mul hdg
  have hh_supp : HasCompactSupport h := hg_supp.deriv.mul_left
  have hh_ts : tsupport h ⊆ Set.Ioo r₁ r₂ :=
    tsupport_mul_subset_right.trans (tsupport_deriv_subset.trans hg_ts)
  let γ : ℝ := rellichGamma n α + lam
  have hg_deriv_pt : ∀ r : ℝ, 0 < r →
      deriv g r = r ^ β * (β * r⁻¹ * f r + deriv f r) := by
    intro r hrpos
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ β) (β * r ^ (β - 1)) r := by
      simpa using Real.hasDerivAt_rpow_const (x := r) (p := β) (Or.inl hrpos.ne')
    have hd2 : HasDerivAt f (deriv f r) r := (hf.differentiable (by norm_num) r).hasDerivAt
    dsimp only [g]
    rw [(hd1.fun_mul hd2).deriv]
    have hpow : r ^ (β - 1) = r ^ β * r⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hrpos, Real.rpow_neg_one]
    rw [hpow]
    ring
  have hh_eq_on : ∀ r : ℝ, 0 < r → h r = r ^ β * (β * f r + r * deriv f r) := by
    intro r hrpos
    dsimp only [h]
    rw [hg_deriv_pt r hrpos]
    field_simp [hrpos.ne']
  have hh_deriv_pt : ∀ r : ℝ, 0 < r →
      r * deriv h r =
        r ^ β * (r ^ 2 * deriv (deriv f) r + (2 * β + 1) * r * deriv f r + β ^ 2 * f r) := by
    intro r hrpos
    have hdf : ContDiff ℝ 1 (deriv f) := contDiff_one_deriv_of_two hf
    have hd_rpow : HasDerivAt (fun s : ℝ ↦ s ^ β) (β * r ^ (β - 1)) r := by
      simpa using Real.hasDerivAt_rpow_const (x := r) (p := β) (Or.inl hrpos.ne')
    have hd_f : HasDerivAt f (deriv f r) r := (hf.differentiable (by norm_num) r).hasDerivAt
    have hd_df : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
      (hdf.differentiable one_ne_zero r).hasDerivAt
    have hd_inner : HasDerivAt (fun s : ℝ ↦ β * f s + s * deriv f s)
        (β * deriv f r + (1 * deriv f r + r * deriv (deriv f) r)) r :=
      (hd_f.const_mul β).add ((hasDerivAt_id r).fun_mul hd_df)
    have hev : h =ᶠ[𝓝 r] fun s ↦ s ^ β * (β * f s + s * deriv f s) := by
      filter_upwards [Ioi_mem_nhds hrpos] with s hs
      exact hh_eq_on s hs
    have hd_h : HasDerivAt h (β * r ^ (β - 1) * (β * f r + r * deriv f r) +
        r ^ β * (β * deriv f r + (1 * deriv f r + r * deriv (deriv f) r))) r :=
      (hd_rpow.fun_mul hd_inner).congr_of_eventuallyEq hev
    rw [hd_h.deriv]
    have hpow : r ^ (β - 1) = r ^ β * r⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hrpos, Real.rpow_neg_one]
    rw [hpow]
    field_simp [hrpos.ne']
    ring
  have hsq_id : ∀ r ∈ Set.uIcc r₁ r₂,
      r ^ (α + (n : ℝ) - 1) * (radialBesselOp n lam f r) ^ 2 =
        r⁻¹ * (-(r * deriv h r) - (2 - α) * h r + γ * g r) ^ 2 := by
    intro r hr
    rw [Set.uIcc_of_le hr₁₂.le] at hr
    have hrpos : 0 < r := hr₁.trans_le hr.1
    rw [radialBesselOp_eq_of_contDiffAt hf.contDiffAt hrpos, hh_deriv_pt r hrpos, hh_eq_on r hrpos]
    have hrm2 : r ^ (-2 : ℝ) = (r⁻¹) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hrpos.le, Real.rpow_natCast,
        inv_pow]
    have hrb2 : (r ^ β) ^ 2 = r ^ (α + (n : ℝ) - 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
      congr 1; dsimp [β]; ring
    have hp1 : r ^ (α + (n : ℝ) - 1) = r ^ (α + (n : ℝ) - 4) * r ^ 3 := by
      rw [← Real.rpow_natCast r 3, ← Real.rpow_add hrpos]; congr 1; ring
    dsimp only [g, γ, β]
    rw [rellichGamma_def, hrm2, hp1]
    have hlin : -(((r : ℝ) ^ ((α + (n : ℝ) - 4) / 2)) *
        (r ^ 2 * deriv (deriv f) r + (2 * ((α + (n : ℝ) - 4) / 2) + 1) * r * deriv f r +
          ((α + (n : ℝ) - 4) / 2) ^ 2 * f r)) -
        (2 - α) * (r ^ ((α + (n : ℝ) - 4) / 2) *
          (((α + (n : ℝ) - 4) / 2) * f r + r * deriv f r)) +
        ((((n : ℝ) - 2) ^ 2 - (α - 2) ^ 2) / 4 + lam) *
          (r ^ ((α + (n : ℝ) - 4) / 2) * f r) =
        r ^ ((α + (n : ℝ) - 4) / 2) *
          (-r ^ 2 * deriv (deriv f) r - ((n : ℝ) - 1) * r * deriv f r + lam * f r) := by ring
    rw [hlin, mul_pow, hrb2]
    field_simp [hrpos.ne']
  let B₂ : ℝ → ℝ := fun r ↦ (2 - α) * (h r) ^ 2 - 2 * γ * g r * h r - (2 - α) * γ * (g r) ^ 2
  let B₂' : ℝ → ℝ := fun r ↦
    (2 - α) * (2 * h r * deriv h r) - 2 * γ * (deriv g r * h r + g r * deriv h r) -
      (2 - α) * γ * (2 * g r * deriv g r)
  have hB₂_deriv : ∀ r ∈ Set.uIcc r₁ r₂, HasDerivAt B₂ (B₂' r) r := by
    intro r _
    have hdg_at : HasDerivAt g (deriv g r) r := (hg.differentiable (by norm_num) r).hasDerivAt
    have hdh_at : HasDerivAt h (deriv h r) r := (hh.differentiable one_ne_zero r).hasDerivAt
    have hh2 : HasDerivAt (fun s : ℝ ↦ (h s) ^ 2) (2 * h r * deriv h r) r :=
      (hdh_at.pow 2).congr_deriv (by ring)
    have hg2 : HasDerivAt (fun s : ℝ ↦ (g s) ^ 2) (2 * g r * deriv g r) r :=
      (hdg_at.pow 2).congr_deriv (by ring)
    have ht1 := hh2.const_mul (2 - α)
    have ht2 : HasDerivAt (fun s : ℝ ↦ 2 * γ * g s * h s)
        (2 * γ * (deriv g r * h r + g r * deriv h r)) r := by
      simpa only [mul_assoc] using (hdg_at.fun_mul hdh_at).const_mul (2 * γ)
    have ht3 := hg2.const_mul ((2 - α) * γ)
    exact (ht1.sub ht2).sub ht3
  have hB₂'_cont : ContinuousOn B₂' (Set.Icc r₁ r₂) := by
    have cg : ContinuousOn g (Set.Icc r₁ r₂) := hg.continuous.continuousOn
    have cdg : ContinuousOn (deriv g) (Set.Icc r₁ r₂) := hdg.continuous.continuousOn
    have ch : ContinuousOn h (Set.Icc r₁ r₂) := hh.continuous.continuousOn
    have cdh : ContinuousOn (deriv h) (Set.Icc r₁ r₂) := (hh.continuous_deriv le_rfl).continuousOn
    exact ((continuousOn_const.mul ((continuousOn_const.mul ch).mul cdh)).sub
      (continuousOn_const.mul ((cdg.mul ch).add (cg.mul cdh)))).sub
      (continuousOn_const.mul ((continuousOn_const.mul cg).mul cdg))
  have hB₂_int : ∫ r in r₁..r₂, B₂' r = 0 := by
    have hr₁_g : r₁ ∉ tsupport g := fun x ↦ lt_irrefl r₁ (hg_ts x).1
    have hr₂_g : r₂ ∉ tsupport g := fun x ↦ lt_irrefl r₂ (hg_ts x).2
    have hr₁_h : r₁ ∉ tsupport h := fun x ↦ lt_irrefl r₁ (hh_ts x).1
    have hr₂_h : r₂ ∉ tsupport h := fun x ↦ lt_irrefl r₂ (hh_ts x).2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB₂_deriv
      (hB₂'_cont.intervalIntegrable_of_Icc hr₁₂.le)]
    simp [B₂, image_eq_zero_of_notMem_tsupport hr₁_g, image_eq_zero_of_notMem_tsupport hr₂_g,
      image_eq_zero_of_notMem_tsupport hr₁_h, image_eq_zero_of_notMem_tsupport hr₂_h]
  let J₂ : ℝ → ℝ := fun r ↦ r * (deriv h r) ^ 2
  let J₁ : ℝ → ℝ := fun r ↦ r * (deriv g r) ^ 2
  let J₀ : ℝ → ℝ := fun r ↦ r⁻¹ * (g r) ^ 2
  have hJ₂ : IntervalIntegrable J₂ volume r₁ r₂ :=
    (continuousOn_id.mul
      ((hh.continuous_deriv le_rfl).continuousOn.pow 2)).intervalIntegrable_of_Icc hr₁₂.le
  have hJ₁ : IntervalIntegrable J₁ volume r₁ r₂ :=
    (continuousOn_id.mul (hdg.continuous.continuousOn.pow 2)).intervalIntegrable_of_Icc hr₁₂.le
  have hJ₀ : IntervalIntegrable J₀ volume r₁ r₂ :=
    ((continuousOn_id.inv₀ fun _ (hr : _ ∈ Set.Icc r₁ r₂) ↦ (hr₁.trans_le hr.1).ne').mul
      (hg.continuous.continuousOn.pow 2)).intervalIntegrable_of_Icc hr₁₂.le
  let c₁ : ℝ := (((α - 2) ^ 2 + ((n : ℝ) - 2) ^ 2) / 2 + 2 * lam)
  have hpt₂ : ∀ r ∈ Set.uIcc r₁ r₂,
      r ^ (α + (n : ℝ) - 1) * (radialBesselOp n lam f r) ^ 2 =
        J₂ r + c₁ * J₁ r + γ ^ 2 * J₀ r + B₂' r := by
    intro r hr
    rw [hsq_id r hr]
    rw [Set.uIcc_of_le hr₁₂.le] at hr
    have hrpos : 0 < r := hr₁.trans_le hr.1
    dsimp only [J₂, J₁, J₀, B₂', h, c₁, γ]
    rw [rellichGamma_def]
    field_simp [hrpos.ne']
    ring
  have hint_g : ∫ r in r₁..r₂, r ^ (α + (n : ℝ) - 1) * (radialBesselOp n lam f r) ^ 2 =
      (∫ r in r₁..r₂, J₂ r) + c₁ * (∫ r in r₁..r₂, J₁ r) + γ ^ 2 * (∫ r in r₁..r₂, J₀ r) := by
    rw [intervalIntegral.integral_congr hpt₂,
      intervalIntegral.integral_add
        ((hJ₂.add (hJ₁.const_mul _)).add (hJ₀.const_mul _))
        (hB₂'_cont.intervalIntegrable_of_Icc hr₁₂.le),
      hB₂_int, add_zero,
      intervalIntegral.integral_add (hJ₂.add (hJ₁.const_mul _)) (hJ₀.const_mul _),
      intervalIntegral.integral_add hJ₂ (hJ₁.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  let L : ℝ := (Real.pi / Real.log (r₂ / r₁)) ^ 2
  have hconst1 : diffHardyConst 1 r₁ r₂ = L := by
    simp [diffHardyConst_def, L]
  have hhardy_g : L * ∫ r in r₁..r₂, J₀ r ≤ ∫ r in r₁..r₂, J₁ r := by
    have hraw := diffHardy_ineq_smooth (𝕜 := ℝ) (α := 1) hr₁ hr₁₂
      (hg.of_le (by norm_num)) hg_supp hg_ts
    rw [hconst1] at hraw
    refine (le_of_eq ?_).trans (hraw.trans (le_of_eq ?_))
    · congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hr₁₂.le] at hr
      have hrpos : 0 < r := hr₁.trans_le hr.1
      simp [J₀, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one, Real.norm_eq_abs, sq_abs]
    · refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hr₁₂.le] at hr
      have hrpos : 0 < r := hr₁.trans_le hr.1
      simp [J₁, Real.rpow_one, Real.norm_eq_abs, sq_abs]
  have hhardy_h : L * ∫ r in r₁..r₂, J₁ r ≤ ∫ r in r₁..r₂, J₂ r := by
    have hraw := diffHardy_ineq_smooth (𝕜 := ℝ) (α := 1) hr₁ hr₁₂ hh hh_supp hh_ts
    rw [hconst1] at hraw
    refine (le_of_eq ?_).trans (hraw.trans (le_of_eq ?_))
    · congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hr₁₂.le] at hr
      have hrpos : 0 < r := hr₁.trans_le hr.1
      dsimp only [J₁, h]
      rw [show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one, Real.norm_eq_abs, sq_abs, mul_pow]
      field_simp [hrpos.ne']
    · refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le hr₁₂.le] at hr
      have hrpos : 0 < r := hr₁.trans_le hr.1
      simp [J₂, Real.rpow_one, Real.norm_eq_abs, sq_abs]
  have hL_nonneg : 0 ≤ L := sq_nonneg _
  have hc₁_nonneg : 0 ≤ c₁ := by
    dsimp only [c₁]
    positivity
  have hJ₂_ge : L ^ 2 * ∫ r in r₁..r₂, J₀ r ≤ ∫ r in r₁..r₂, J₂ r := by
    calc
      L ^ 2 * ∫ r in r₁..r₂, J₀ r = L * (L * ∫ r in r₁..r₂, J₀ r) := by ring
      _ ≤ L * ∫ r in r₁..r₂, J₁ r := mul_le_mul_of_nonneg_left hhardy_g hL_nonneg
      _ ≤ ∫ r in r₁..r₂, J₂ r := hhardy_h
  have hc₁_ge : c₁ * L * ∫ r in r₁..r₂, J₀ r ≤ c₁ * ∫ r in r₁..r₂, J₁ r := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hhardy_g hc₁_nonneg
  have hJ₀_eq : ∫ r in r₁..r₂, J₀ r =
      ∫ r in r₁..r₂, r ^ (α + (n : ℝ) - 5) * (f r) ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hr₁₂.le] at hr
    have hrpos : 0 < r := hr₁.trans_le hr.1
    dsimp only [J₀, g]
    have hrb2 : (r ^ β) ^ 2 = r ^ (α + (n : ℝ) - 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
      congr 1; dsimp [β]; ring
    rw [mul_pow, hrb2, ← Real.rpow_neg_one, ← mul_assoc, ← Real.rpow_add hrpos]
    congr 2; ring
  have hcomb : (γ ^ 2 + L ^ 2 + c₁ * L) * ∫ r in r₁..r₂, J₀ r ≤
      ∫ r in r₁..r₂, r ^ (α + (n : ℝ) - 1) * (radialBesselOp n lam f r) ^ 2 := by
    rw [hint_g]
    linarith
  have hL2 : L ^ 2 = (Real.pi / Real.log (r₂ / r₁)) ^ 4 := by
    dsimp [L]; ring
  rw [hL2, hJ₀_eq] at hcomb
  simpa only [γ, c₁, L, intervalIntegral.integral_of_le hr₁₂.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] using hcomb

end Papers.arxiv_2408_01884
