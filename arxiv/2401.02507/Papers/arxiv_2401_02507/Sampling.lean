module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.BergmanSpaces
public import Papers.arxiv_2401_02507.DerivativeChar
public import Papers.arxiv_2401_02507.WhitneyDecomposition

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Sampling Theorem for Weighted Mixed-Norm Bergman Spaces

Formalization of the Carleson-type integral estimate, Bergman ball mean-value inequalities,
horizontal $L^p$ slice sampling bound, and Sampling Theorem from Subsection 4.3.2 of
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba,
*Boundedness of the Bergman projection on some weighted mixed norm Lebesgue spaces of the
upper-half space* (`arXiv:2401.02507v1`, `main.tex`, ll. 644–765).

## Main declarations

* `whitneyIntervalJSet`, `whitneyIntervalISet`:
  index sets $L(y) = \{j \in \mathbb{Z} : y \in J_j\}$ (`eq:5n`) and
  $L_k(x) = \{l \in \mathbb{Z} : x \in I_{l,k}\}$ (`eq:5naq`).
* `atomicCarlesonInner`, `atomicCarlesonIntegral`, `atomicCarlesonIntegral_le`,
  `toReal_atomicCarlesonIntegral_le`:
  the Carleson-type integral $\mathcal{I}(F)$ (`eq:5naqaq`) and its upper bound
  $\mathcal{I}(F) \le C \|F\|_{A^{p,q}_{\omega^k,\alpha}}^q$ (`pro:mainppm6`, `eq:inegaleaqay`).
* `norm_rpow_le_bergmanBall_integral`, `norm_sub_rpow_le_bergmanBall_integral_of_radius`,
  `norm_sub_rpow_le_bergmanBall_integral`:
  mean-value Bergman ball inequalities (`lem:stepsampling` (a) and (b)).
* `slice_eLpNorm_rpow_le_Ioo`:
  horizontal $L^p$ slice sampling bound (`lem:estimate-p-norm`, `eq:estimate-p-norm`).
* `tsum_whitneyLattice_le_eMixedUhNorm`, `real_tsum_whitneyLattice_le`,
  `exists_delta_eMixedUhNorm_le_tsum_whitneyLattice`,
  `exists_delta_norm_mixedBergman_le_tsum_whitneyLattice`:
  upper and lower sampling inequalities (`thm:sampling`, `eq:sampling1` and `eq:sampling2`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`, ll. 644–765):
* `eq:5n` (`l. 647`): `whitneyIntervalJSet`.
* `eq:5naq` (`l. 651`): `whitneyIntervalISet`.
* `eq:5naqaq` (`l. 659`) and `\label{pro:mainppm6}` (`eq:inegaleaqay`, `ll. 665–692`):
  `atomicCarlesonIntegral`, `atomicCarlesonIntegral_le`.
* `\label{lem:stepsampling}` (`ll. 694–700`): `norm_rpow_le_bergmanBall_integral`,
  `norm_sub_rpow_le_bergmanBall_integral`.
* `\label{lem:estimate-p-norm}` (`eq:estimate-p-norm`, `ll. 702–724`):
  `slice_eLpNorm_rpow_le_Ioo`.
* `\label{thm:sampling}` (`eq:sampling1`, `eq:sampling2`, `ll. 725–765`):
  `tsum_whitneyLattice_le_eMixedUhNorm`, `exists_delta_eMixedUhNorm_le_tsum_whitneyLattice`.

## Formalization Notes

In `main.tex` (`arXiv:2401.02507v1`, line 672), the proof of
Lemma `pro:mainppm6` refers to property (iii) of Lemma `lem:intervals` for the horizontal overlap
bound $\sum_{l \in \mathbb{Z}} \chi_{I_{l,j}}(x) \le 4$; that horizontal overlap bound is
property (iv) of Lemma `lem:intervals` (`finite_and_ncard_whitneyIntervalI_le`). In addition,
Theorem `thm:sampling` (`ll. 726–733`) inherits the repaired $\delta$-lattice exponent condition
`gammaMin δ < γ` and `γ < gammaMax δ` from Subsection 4.3.1.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Whitney Interval Index Sets (`eq:5n`, `eq:5naq`) -/

section IndexSets

/-- The vertical Whitney index set $L(y) = \{j \in \mathbb{Z} : y \in J_j\}$ (`eq:5n`, l. 647). -/
def whitneyIntervalJSet (δ γ y : ℝ) : Set ℤ :=
  {j : ℤ | y ∈ whitneyIntervalJ δ γ j}

theorem whitneyIntervalJSet_def (δ γ y : ℝ) :
    whitneyIntervalJSet δ γ y = {j : ℤ | y ∈ whitneyIntervalJ δ γ j} := rfl

@[simp, grind =]
theorem mem_whitneyIntervalJSet_iff (δ γ y : ℝ) (j : ℤ) :
    j ∈ whitneyIntervalJSet δ γ y ↔ y ∈ whitneyIntervalJ δ γ j := Iff.rfl

/-- Finiteness and uniform cardinality bound `≤ 7` for `whitneyIntervalJSet δ γ y` when `y > 0`. -/
theorem finite_and_ncard_whitneyIntervalJSet_le {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : gammaMin δ < γ) {y : ℝ} (hy : 0 < y) :
    (whitneyIntervalJSet δ γ y).Finite ∧ (whitneyIntervalJSet δ γ y).ncard ≤ 7 :=
  finite_and_ncard_whitneyIntervalJ_le hδ₀ hδ₁ hγ_min hy

/-- The horizontal Whitney index set $L_k(x) = \{l \in \mathbb{Z} : x \in I_{l,k}\}$
(`eq:5naq`, l. 651). -/
def whitneyIntervalISet (δ γ : ℝ) (k : ℤ) (x : ℝ) : Set ℤ :=
  {l : ℤ | x ∈ whitneyIntervalI δ γ l k}

theorem whitneyIntervalISet_def (δ γ : ℝ) (k : ℤ) (x : ℝ) :
    whitneyIntervalISet δ γ k x = {l : ℤ | x ∈ whitneyIntervalI δ γ l k} := rfl

@[simp, grind =]
theorem mem_whitneyIntervalISet_iff (δ γ : ℝ) (k : ℤ) (x : ℝ) (l : ℤ) :
    l ∈ whitneyIntervalISet δ γ k x ↔ x ∈ whitneyIntervalI δ γ l k := Iff.rfl

/-- Finiteness and uniform cardinality bound `≤ 4` for `whitneyIntervalISet δ γ k x`. -/
theorem finite_and_ncard_whitneyIntervalISet_le {δ γ : ℝ} (hδ₀ : 0 < δ) (k : ℤ) (x : ℝ) :
    (whitneyIntervalISet δ γ k x).Finite ∧ (whitneyIntervalISet δ γ k x).ncard ≤ 4 :=
  finite_and_ncard_whitneyIntervalI_le hδ₀ k x

private lemma tsum_indicator_set_eq_of_finite {α : Type*} {S : Set α} (hfin : S.Finite) :
    (∑' a : α, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) a) = (S.ncard : ℝ≥0∞) := by
  classical
  have hsupp : Function.support (S.indicator (fun _ ↦ (1 : ℝ≥0∞))) ⊆ (hfin.toFinset : Set α) := by
    intro a ha
    rw [Function.mem_support, Set.indicator_apply] at ha
    split_ifs at ha with h
    · exact hfin.mem_toFinset.mpr h
    · exact absurd rfl ha
  rw [tsum_eq_sum (s := hfin.toFinset) fun a ha ↦
      Set.indicator_of_notMem (fun h ↦ ha (hfin.mem_toFinset.mpr h)) _,
    Finset.sum_congr rfl fun a ha ↦ Set.indicator_of_mem (hfin.mem_toFinset.mp ha) _,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card S hfin]

/-- Pointwise sum of horizontal Whitney indicators is bounded by `4`. -/
theorem tsum_indicator_whitneyIntervalI_le {δ γ : ℝ} (hδ₀ : 0 < δ) (j : ℤ) (x : ℝ) :
    (∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ≤ 4 := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_whitneyIntervalI_le hδ₀ j x
  have heq : (fun l : ℤ ↦ (whitneyIntervalI δ γ l j).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) =
      (whitneyIntervalISet δ γ j x).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext l; by_cases h : x ∈ whitneyIntervalI δ γ l j <;> simp [h]
  calc (∑' l : ℤ, (whitneyIntervalI δ γ l j).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
      = ∑' l : ℤ, (whitneyIntervalISet δ γ j x).indicator (fun _ ↦ (1 : ℝ≥0∞)) l :=
        congr_arg tsum heq
    _ = ((whitneyIntervalISet δ γ j x).ncard : ℝ≥0∞) :=
        tsum_indicator_set_eq_of_finite hfin
    _ ≤ 4 := by exact_mod_cast hcard

/-- Pointwise sum of vertical Whitney indicators on `(0, ∞)` is bounded by `7`. -/
theorem tsum_indicator_whitneyIntervalJ_le {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ_min : gammaMin δ < γ) {y : ℝ} (hy : 0 < y) :
    (∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ≤ 7 := by
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_whitneyIntervalJ_le hδ₀ hδ₁ hγ_min hy
  have heq : (fun j : ℤ ↦ (whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) =
      (whitneyIntervalJSet δ γ y).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext j; by_cases h : y ∈ whitneyIntervalJ δ γ j <;> simp [h]
  calc (∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) y)
      = ∑' j : ℤ, (whitneyIntervalJSet δ γ y).indicator (fun _ ↦ (1 : ℝ≥0∞)) j :=
        congr_arg tsum heq
    _ = ((whitneyIntervalJSet δ γ y).ncard : ℝ≥0∞) :=
        tsum_indicator_set_eq_of_finite hfin
    _ ≤ 7 := by exact_mod_cast hcard

end IndexSets

/-! ### 2. Carleson-Type Integral and `pro:mainppm6` (`eq:5naqaq`, `eq:inegaleaqay`) -/

section CarlesonIntegral

/-- Inner horizontal integral in `atomicCarlesonIntegral` (`eq:5naqaq`):
$\int_{-\infty}^{+\infty} \sum_{l \in \mathbb{Z}}
\chi_{\{x \in I_{l,j} : |(x+iy)-(u+iv)| < y/(2\sqrt{2})\}}(x)\, dx$. -/
def atomicCarlesonInner (δ γ y u v : ℝ) (j : ℤ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ∑' l : ℤ,
    (whitneyIntervalI δ γ l j ∩
      {x : ℝ | ‖uhpCoord (y, x) - uhpCoord (v, u)‖ < y / (2 * Real.sqrt 2)}).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) x

/-- The Carleson-type integral $\mathcal{I}(F)$ (`eq:5naqaq`, l. 659). -/
def atomicCarlesonIntegral (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α δ γ p q : ℝ) (F : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ y : ℝ, ∑' j : ℤ,
    (whitneyIntervalJ δ γ j).indicator (fun y ↦
      (∫⁻ vu : ℝ × ℝ,
        ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y vu.2 vu.1 j *
          ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
        ∂((volume.restrict (Set.Ioi 0)).prod volume)) ^ (q / p)) y
    ∂(uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α)

private lemma atomicCarlesonInner_le {δ γ y u v : ℝ} (hδ₀ : 0 < δ) (hy : 0 < y) (_hv : 0 < v)
    (j : ℤ) :
    atomicCarlesonInner δ γ y u v j ≤
      (Set.Ioo (y / 2) (3 * y / 2)).indicator (fun _ ↦ ENNReal.ofReal (8 * v)) v := by
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hrad : y / (2 * Real.sqrt 2) < y / 2 :=
    div_lt_div_of_pos_left hy (by positivity) (by linarith)
  have hpoint : ∀ x : ℝ,
      (∑' l : ℤ, (whitneyIntervalI δ γ l j ∩
        {x : ℝ | ‖uhpCoord (y, x) - uhpCoord (v, u)‖ < y / (2 * Real.sqrt 2)}).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) x) ≤
      (Set.Ioo (y / 2) (3 * y / 2)).indicator
        (fun _ ↦ (Set.Ioo (u - y / 2) (u + y / 2)).indicator (fun _ ↦ (4 : ℝ≥0∞)) x) v := by
    intro x
    by_cases hdist : ‖uhpCoord (y, x) - uhpCoord (v, u)‖ < y / (2 * Real.sqrt 2)
    · have him_abs : |y - v| < y / 2 := by
        have h1 : |y - v| ≤ ‖uhpCoord (y, x) - uhpCoord (v, u)‖ := by
          simpa [uhpCoord_def, Complex.sub_im] using
            Complex.abs_im_le_norm (uhpCoord (y, x) - uhpCoord (v, u))
        linarith
      have hre_abs : |x - u| < y / 2 := by
        have h1 : |x - u| ≤ ‖uhpCoord (y, x) - uhpCoord (v, u)‖ := by
          simpa [uhpCoord_def, Complex.sub_re] using
            Complex.abs_re_le_norm (uhpCoord (y, x) - uhpCoord (v, u))
        linarith
      rw [abs_sub_lt_iff] at him_abs hre_abs
      have hv_mem : v ∈ Set.Ioo (y / 2) (3 * y / 2) := ⟨by linarith, by linarith⟩
      have hx_mem : x ∈ Set.Ioo (u - y / 2) (u + y / 2) := ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hv_mem, Set.indicator_of_mem hx_mem]
      refine (tsum_le_tsum fun l ↦ ?_).trans
        (tsum_indicator_whitneyIntervalI_le (γ := γ) hδ₀ j x)
      by_cases hl : x ∈ whitneyIntervalI δ γ l j
      · simp [hl, hdist]
      · simp [hl]
    · have hzero : (fun l : ℤ ↦ (whitneyIntervalI δ γ l j ∩
          {x : ℝ | ‖uhpCoord (y, x) - uhpCoord (v, u)‖ < y / (2 * Real.sqrt 2)}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) x) = 0 := by
        ext l; simp [hdist]
      rw [hzero]; have htz : tsum (0 : ℤ → ℝ≥0∞) = 0 := tsum_zero; rw [htz]; exact zero_le
  refine (lintegral_mono hpoint).trans ?_
  by_cases hv_mem : v ∈ Set.Ioo (y / 2) (3 * y / 2)
  · simp_rw [Set.indicator_of_mem hv_mem]
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
      show u + y / 2 - (u - y / 2) = y by ring,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hv_mem.1])
  · simp [hv_mem]

private lemma weightOmega_rpow_two_mul_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    (ε : Bool × Bool) (k α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w →
      (weightOmega Φ ε (2 * w)) ^ k * (2 * w) ^ α ≤
        C * ((weightOmega Φ ε w) ^ k * w ^ α) := by
  obtain ⟨C₁, hC₁, hmul⟩ := weightOmega_mul_le hΦ
  obtain ⟨C₂, hC₂, hdiv⟩ := weightOmega_div_le hΦ
  let c2 : ℝ := max (weightOmega0 ε 2) (weightOmega0 (ε.2, ε.1) 2)
  have hw0 : 0 < c2 := lt_max_of_lt_left (weightOmega0_pos ε 2)
  let Cw : ℝ := if 0 ≤ k then (C₁ * c2) ^ k else (C₂ * c2) ^ (-k)
  have hCw : 0 < Cw := by
    rcases le_or_gt 0 k with hk | hk
    · simp only [Cw, hk, ↓reduceIte]; exact Real.rpow_pos_of_pos (mul_pos hC₁ hw0) _
    · simp only [Cw, not_le.mpr hk, ↓reduceIte]; exact Real.rpow_pos_of_pos (mul_pos hC₂ hw0) _
  refine ⟨Cw * (2 : ℝ) ^ α, mul_pos hCw (Real.rpow_pos_of_pos zero_lt_two _), fun w hw ↦ ?_⟩
  have hwk : (weightOmega Φ ε (2 * w)) ^ k ≤ Cw * (weightOmega Φ ε w) ^ k := by
    rcases le_or_gt 0 k with hk | hk
    · simp only [Cw, hk, ↓reduceIte]
      have h1 : weightOmega Φ ε (2 * w) ≤ C₁ * c2 * weightOmega Φ ε w :=
        (hmul ε 2 w zero_lt_two hw).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hC₁.le)
            (weightOmega_pos Φ ε w).le)
      rw [← Real.mul_rpow (mul_nonneg hC₁.le hw0.le) (weightOmega_pos Φ ε w).le]
      exact Real.rpow_le_rpow (weightOmega_pos Φ ε (2 * w)).le h1 hk
    · simp only [Cw, not_le.mpr hk, ↓reduceIte]
      have h1_raw := hdiv ε (2⁻¹ : ℝ) w (by norm_num) hw
      rw [weightOmega0_inv, inv_inv] at h1_raw
      have h1 : weightOmega Φ ε w ≤ C₂ * c2 * weightOmega Φ ε (2 * w) :=
        h1_raw.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hC₂.le)
          (weightOmega_pos Φ ε (2 * w)).le)
      have h2 := Real.rpow_le_rpow_of_nonpos (weightOmega_pos Φ ε w) h1 hk.le
      rw [Real.mul_rpow (mul_nonneg hC₂.le hw0.le) (weightOmega_pos Φ ε (2 * w)).le] at h2
      have hinv : (C₂ * c2) ^ k = ((C₂ * c2) ^ (-k))⁻¹ := by
        rw [← Real.rpow_neg (mul_nonneg hC₂.le hw0.le), neg_neg]
      rwa [hinv, inv_mul_le_iff₀ (Real.rpow_pos_of_pos (mul_pos hC₂ hw0) (-k))] at h2
  rw [Real.mul_rpow zero_le_two hw.le]
  calc (weightOmega Φ ε (2 * w)) ^ k * ((2 : ℝ) ^ α * w ^ α)
      = ((weightOmega Φ ε (2 * w)) ^ k * (2 : ℝ) ^ α) * w ^ α := by ring
    _ ≤ ((Cw * (weightOmega Φ ε w) ^ k) * (2 : ℝ) ^ α) * w ^ α := by gcongr
    _ = Cw * (2 : ℝ) ^ α * ((weightOmega Φ ε w) ^ k * w ^ α) := by ring

/-- Uniform-constant version of Lemma `pro:mainppm6` (`eq:inegaleaqay`): the constant `C` depends
only on `Φ, α, p, q, ε, k` (and not on `δ, γ, F`). -/
theorem uniform_atomicCarlesonIntegral_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {δ γ : ℝ}, 0 < δ → δ < 1 → gammaMin δ < γ →
      ∀ {F : ℂ → ℂ}, MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F →
        atomicCarlesonIntegral Φ ε k α δ γ p q F ≤
          ENNReal.ofReal C * (eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F) ^ q := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hqp : 0 < q / p := div_pos hq₀ hp₀
  obtain ⟨Cw, hCw, hweight⟩ := weightOmega_rpow_two_mul_le hΦ ε k α
  let C : ℝ := 7 * (16 : ℝ) ^ (q / p) * (2 * Cw)
  refine ⟨C, by positivity, fun {δ γ} hδ₀ hδ₁ hγ_min {F} hf ↦ ?_⟩
  have hant := antitoneOn_slice_eLpNorm hΦ hα hp hq ε k hf
  have hsm_prod : AEStronglyMeasurable (fun vu : ℝ × ℝ ↦ F (uhpCoord vu))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
    have h1 := aestronglyMeasurable_uhpCoord_of_differentiableOn (fun _ ↦ 1) 0 hf.1
    have hmeas_eq : uhpVerticalMeasure (fun _ : ℝ ↦ (1 : ℝ)) 0 = volume.restrict (Set.Ioi 0) := by
      rw [uhpVerticalMeasure_def]; simp
    rwa [hmeas_eq] at h1
  have hinner_bound : ∀ {y : ℝ}, 0 < y → ∀ j : ℤ,
      (∫⁻ vu : ℝ × ℝ,
        ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y vu.2 vu.1 j *
          ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
        ∂((volume.restrict (Set.Ioi 0)).prod volume)) ≤
      ENNReal.ofReal 16 *
        (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ p := by
    intro y hy j
    have h_ae_v : ∀ᵐ v ∂volume.restrict (Set.Ioi (0 : ℝ)),
        (∫⁻ u : ℝ, ENNReal.ofReal (‖F (uhpCoord (v, u))‖ ^ p) *
          atomicCarlesonInner δ γ y u v j * ENNReal.ofReal (v ^ (-2 : ℝ))) ≤
        (Set.Ioo (y / 2) (3 * y / 2)).indicator
          (fun _ ↦ ENNReal.ofReal 8 *
            (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ p *
            ENNReal.ofReal (y / 2)⁻¹) v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hsm_prod.prodMk_left] with v hv hsm_v
      have hv0 : 0 < v := hv
      calc (∫⁻ u : ℝ, ENNReal.ofReal (‖F (uhpCoord (v, u))‖ ^ p) *
            atomicCarlesonInner δ γ y u v j * ENNReal.ofReal (v ^ (-2 : ℝ)))
          ≤ ∫⁻ u : ℝ, ENNReal.ofReal (‖F (uhpCoord (v, u))‖ ^ p) *
              ((Set.Ioo (y / 2) (3 * y / 2)).indicator (fun _ ↦ ENNReal.ofReal (8 * v)) v) *
              ENNReal.ofReal (v ^ (-2 : ℝ)) := by
            refine lintegral_mono fun u ↦ ?_
            gcongr; exact atomicCarlesonInner_le hδ₀ hy hv0 j
        _ = ((Set.Ioo (y / 2) (3 * y / 2)).indicator (fun _ ↦ ENNReal.ofReal (8 * v)) v) *
              ENNReal.ofReal (v ^ (-2 : ℝ)) *
              ∫⁻ u : ℝ, ENNReal.ofReal (‖F (uhpCoord (v, u))‖ ^ p) := by
            rw [← lintegral_const_mul'' _ (hsm_v.norm.aemeasurable.pow_const p).ennreal_ofReal]
            refine lintegral_congr fun u ↦ ?_; ring
        _ ≤ (Set.Ioo (y / 2) (3 * y / 2)).indicator
              (fun _ ↦ ENNReal.ofReal 8 *
                (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ p *
                ENNReal.ofReal (y / 2)⁻¹) v := by
            by_cases hvm : v ∈ Set.Ioo (y / 2) (3 * y / 2)
            · rw [Set.indicator_of_mem hvm, Set.indicator_of_mem hvm]
              have hslice_eq : (∫⁻ u : ℝ, ENNReal.ofReal (‖F (uhpCoord (v, u))‖ ^ p)) =
                  (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ p := by
                rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
                    hsm_v,
                  eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp₀.le, one_div,
                  ENNReal.rpow_inv_rpow hp₀.ne']
                refine lintegral_congr fun u ↦ ?_
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
              have hant_v : eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume ≤
                  eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume :=
                hant (Set.mem_Ioi.mpr (half_pos hy)) hv hvm.1.le
              have hv_pow : (8 * v) * v ^ (-2 : ℝ) ≤ 8 * (y / 2)⁻¹ := by
                have h1 : v * v ^ (-2 : ℝ) = v⁻¹ := by
                  nth_rw 1 [← Real.rpow_one v]
                  rw [← Real.rpow_add hv0,
                    show (1 : ℝ) + (-2 : ℝ) = -1 by ring, Real.rpow_neg_one]
                calc (8 * v) * v ^ (-2 : ℝ) = 8 * (v * v ^ (-2 : ℝ)) := by ring
                  _ = 8 * v⁻¹ := by rw [h1]
                  _ ≤ 8 * (y / 2)⁻¹ := mul_le_mul_of_nonneg_left
                      (inv_anti₀ (half_pos hy) hvm.1.le) (by norm_num)
              rw [hslice_eq, ← ENNReal.ofReal_mul (by positivity)]
              calc ENNReal.ofReal (8 * v * v ^ (-2 : ℝ)) *
                    (eLpNorm (fun u : ℝ ↦ F (uhpCoord (v, u))) (ENNReal.ofReal p) volume) ^ p
                  ≤ ENNReal.ofReal (8 * (y / 2)⁻¹) *
                      (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u)))
                        (ENNReal.ofReal p) volume) ^ p :=
                    mul_le_mul' (ENNReal.ofReal_le_ofReal hv_pow)
                      (ENNReal.rpow_le_rpow hant_v hp₀.le)
                _ = ENNReal.ofReal 8 *
                      (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u)))
                        (ENNReal.ofReal p) volume) ^ p *
                      ENNReal.ofReal (y / 2)⁻¹ := by
                    rw [ENNReal.ofReal_mul (by norm_num)]; ring
            · simp [hvm]
    rw [MeasureTheory.lintegral_prod _]
    · refine (lintegral_mono_ae h_ae_v).trans ?_
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr fun _ hv ↦ (half_pos hy).trans (Set.mem_Ioo.mp hv).1,
        setLIntegral_const, Real.volume_Ioo, show 3 * y / 2 - y / 2 = y by ring,
        mul_assoc (ENNReal.ofReal 8 * _),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (half_pos hy).le),
        show (y / 2)⁻¹ * y = 2 by field_simp [hy.ne'],
        mul_right_comm (ENNReal.ofReal 8), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    · refine AEMeasurable.mul (AEMeasurable.mul ?_ ?_)
        (measurable_fst.pow_const (-2 : ℝ)).ennreal_ofReal.aemeasurable
      · exact AEMeasurable.ennreal_ofReal (hsm_prod.norm.aemeasurable.pow_const p)
      · refine Measurable.aemeasurable ?_
        have h_eq : (fun vu : ℝ × ℝ ↦ atomicCarlesonInner δ γ y vu.2 vu.1 j) =
            fun vu : ℝ × ℝ ↦ ∫⁻ x : ℝ, ∑' l : ℤ,
              ({p : (ℝ × ℝ) × ℝ | p.2 ∈ whitneyIntervalI δ γ l j ∧
                ‖uhpCoord (y, p.2) - uhpCoord (p.1.1, p.1.2)‖ < y / (2 * Real.sqrt 2)}).indicator
                (fun _ ↦ (1 : ℝ≥0∞)) (vu, x) := rfl
        rw [h_eq]
        refine Measurable.lintegral_prod_right (Measurable.tsum fun l ↦ ?_)
        have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦
            ‖uhpCoord (y, p.2) - uhpCoord (p.1.1, p.1.2)‖) :=
          ((continuous_uhpCoord.comp (continuous_const.prodMk continuous_snd)).sub
            (continuous_uhpCoord.comp
              ((continuous_fst.comp continuous_fst).prodMk
                (continuous_snd.comp continuous_fst)))).norm
        exact measurable_const.indicator
          (((measurableSet_whitneyIntervalI δ γ l j).preimage measurable_snd).inter
            (isOpen_lt hcont continuous_const).measurableSet)
  have hae_meas_Ioi : ∀ᵐ y ∂uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α, 0 < y := by
    rw [ae_iff]; exact uhpVerticalMeasure_compl_Ioi _ _
  have hae_slice_Ioi : AEMeasurable
      (fun w : ℝ ↦ (eLpNorm (fun u : ℝ ↦ F (uhpCoord (w, u))) (ENNReal.ofReal p) volume) ^ q)
      (volume.restrict (Set.Ioi 0)) :=
    (aemeasurable_slice_eLpNorm_of_continuousOn (g := fun w u ↦ F (uhpCoord (w, u))) hp₀
      (by rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty])
      (hf.1.continuousOn.comp continuous_uhpCoord.continuousOn
        fun _ hv ↦ uhpCoord_mem_upperHalfPlaneSet hv)).pow_const q
  have hae_half_Ioi : AEMeasurable
      (fun y : ℝ ↦ (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ q)
      (volume.restrict (Set.Ioi 0)) :=
    (aemeasurable_slice_eLpNorm_of_continuousOn (g := fun y u ↦ F (uhpCoord (y / 2, u))) hp₀
      (by rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty])
      (hf.1.continuousOn.comp
        (continuous_uhpCoord.comp ((continuous_fst.div_const 2).prodMk continuous_snd)).continuousOn
        fun _ hv ↦ uhpCoord_mem_upperHalfPlaneSet (half_pos hv))).pow_const q
  calc atomicCarlesonIntegral Φ ε k α δ γ p q F
      ≤ ∫⁻ y : ℝ, ENNReal.ofReal (7 * (16 : ℝ) ^ (q / p)) *
          (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ q
          ∂(uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae_meas_Ioi] with y hy
        have hy0 : 0 < y := hy
        have hterm : ∀ j : ℤ,
            (whitneyIntervalJ δ γ j).indicator (fun y ↦
              (∫⁻ vu : ℝ × ℝ,
                ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) * atomicCarlesonInner δ γ y vu.2 vu.1 j *
                  ENNReal.ofReal (vu.1 ^ (-2 : ℝ))
                ∂((volume.restrict (Set.Ioi 0)).prod volume)) ^ (q / p)) y ≤
            (whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) y *
              (ENNReal.ofReal ((16 : ℝ) ^ (q / p)) *
                (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ q) := by
          intro j; by_cases hj : y ∈ whitneyIntervalJ δ γ j
          · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, one_mul]
            refine (ENNReal.rpow_le_rpow (hinner_bound hy0 j) hqp.le).trans_eq ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hqp.le,
              ENNReal.ofReal_rpow_of_nonneg (by norm_num) hqp.le,
              ← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₀.ne']
          · simp [hj]
        calc (∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator _ y)
            ≤ ∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) y *
                (ENNReal.ofReal ((16 : ℝ) ^ (q / p)) *
                  (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ q) :=
              tsum_le_tsum hterm
          _ = (∑' j : ℤ, (whitneyIntervalJ δ γ j).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) *
                (ENNReal.ofReal ((16 : ℝ) ^ (q / p)) *
                  (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ q) :=
              ENNReal.tsum_mul_right
          _ ≤ 7 * (ENNReal.ofReal ((16 : ℝ) ^ (q / p)) *
                (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ q) :=
              mul_le_mul_of_nonneg_right
                (tsum_indicator_whitneyIntervalJ_le hδ₀ hδ₁ hγ_min hy0) bot_le
          _ = ENNReal.ofReal (7 * (16 : ℝ) ^ (q / p)) *
                (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ q := by
              rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (7 * (16 : ℝ) ^ (q / p)) *
          ∫⁻ y : ℝ, (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ q
            ∂(uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (7 * (16 : ℝ) ^ (q / p)) *
          (ENNReal.ofReal (2 * Cw) *
            ∫⁻ w : ℝ, (eLpNorm (fun u : ℝ ↦ F (uhpCoord (w, u))) (ENNReal.ofReal p) volume) ^ q
              ∂(uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α)) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        have hdens_ae : AEMeasurable
            (fun y : ℝ ↦ ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α))
            (volume.restrict (Set.Ioi 0)) :=
          aemeasurable_lineWeightDensity hΦ.isGrowthFunction ε k α
        rw [uhpVerticalMeasure_def,
            lintegral_withDensity_eq_lintegral_mul₀ hdens_ae hae_half_Ioi,
            lintegral_withDensity_eq_lintegral_mul₀ hdens_ae hae_slice_Ioi]
        let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toMeasurableEquiv
        have hmap : Measure.map e (volume.restrict (Set.Ioi 0)) =
            ENNReal.ofReal (2 : ℝ)⁻¹ • volume.restrict (Set.Ioi 0) := by
          ext s hs
          rw [Measure.map_apply e.measurable hs, smul_apply, smul_eq_mul,
            Measure.restrict_apply (e.measurable hs), Measure.restrict_apply hs]
          have hpre : e ⁻¹' s ∩ Set.Ioi (0 : ℝ) = e ⁻¹' (s ∩ Set.Ioi 0) := by
            ext w; simp [e]
          rw [hpre, ← Measure.map_apply e.measurable (hs.inter measurableSet_Ioi)]
          change Measure.map (2 * ·) volume (s ∩ Set.Ioi 0) = _
          rw [Real.map_volume_mul_left two_ne_zero,
            abs_of_pos (inv_pos.mpr (zero_lt_two : (0 : ℝ) < 2)), smul_apply, smul_eq_mul]
        have hchg := lintegral_map_equiv
          (fun y : ℝ ↦ ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α) *
            (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ q)
          e (μ := volume.restrict (Set.Ioi 0))
        rw [hmap, lintegral_smul_measure, smul_eq_mul] at hchg
        calc (∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α) *
              (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u))) (ENNReal.ofReal p) volume) ^ q)
            = ENNReal.ofReal 2 * (ENNReal.ofReal (2 : ℝ)⁻¹ *
                ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal ((weightOmega Φ ε y) ^ k * y ^ α) *
                  (eLpNorm (fun u : ℝ ↦ F (uhpCoord (y / 2, u)))
                    (ENNReal.ofReal p) volume) ^ q) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two,
                mul_inv_cancel₀ two_ne_zero, ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal 2 * ∫⁻ w in Set.Ioi (0 : ℝ),
                ENNReal.ofReal ((weightOmega Φ ε (2 * w)) ^ k * (2 * w) ^ α) *
                  (eLpNorm (fun u : ℝ ↦ F (uhpCoord (w, u))) (ENNReal.ofReal p) volume) ^ q := by
              rw [hchg]; congr 1
              refine setLIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
              have hew : e w = 2 * w := rfl
              simp [hew, show 2 * w / 2 = w by ring]
          _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal Cw * ∫⁻ w in Set.Ioi (0 : ℝ),
                ENNReal.ofReal ((weightOmega Φ ε w) ^ k * w ^ α) *
                  (eLpNorm (fun u : ℝ ↦ F (uhpCoord (w, u))) (ENNReal.ofReal p) volume) ^ q) := by
              refine mul_le_mul_of_nonneg_left ?_ bot_le
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun w hw ↦ ?_)
              rw [← mul_assoc, ← ENNReal.ofReal_mul hCw.le]
              exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hweight w hw)) bot_le
          _ = ENNReal.ofReal (2 * Cw) * ∫⁻ w in Set.Ioi (0 : ℝ),
                ENNReal.ofReal ((weightOmega Φ ε w) ^ k * w ^ α) *
                  (eLpNorm (fun u : ℝ ↦ F (uhpCoord (w, u))) (ENNReal.ofReal p) volume) ^ q := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two]
    _ = ENNReal.ofReal C * (eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F) ^ q := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsm_outer : AEMeasurable
            (fun w : ℝ ↦ eLpNorm (fun u : ℝ ↦ F (uhpCoord (w, u))) (ENNReal.ofReal p) volume)
            (uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) :=
          aemeasurable_slice_eLpNorm_of_continuousOn (g := fun w u ↦ F (uhpCoord (w, u))) hp₀
            (uhpVerticalMeasure_compl_Ioi _ _)
            (hf.1.continuousOn.comp continuous_uhpCoord.continuousOn
              fun _ hv ↦ uhpCoord_mem_upperHalfPlaneSet hv)
        rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def,
          eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq₀).ne' ENNReal.ofReal_ne_top
            hsm_outer.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm,
          ENNReal.toReal_ofReal hq₀.le, one_div, ENNReal.rpow_inv_rpow hq₀.ne']
        refine lintegral_congr fun w ↦ ?_
        rw [eNorm_eq_self]

/-- **Lemma 4.3** (`\label{pro:mainppm6}`, `eq:inegaleaqay`, `ll. 665–692`):
for $\alpha > -1$, $1 \le p, q < \infty$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, $0 < \delta < 1$,
$\gamma_{\min}(\delta) < \gamma$, and $F \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$,
$$\mathcal{I}(F) \le C \|F\|_{A^{p,q}_{\omega^k,\alpha}}^q.$$ -/
theorem atomicCarlesonIntegral_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q δ γ : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ)
    (ε : Bool × Bool) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : ℂ → ℂ},
      MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F →
      atomicCarlesonIntegral Φ ε k α δ γ p q F ≤
        ENNReal.ofReal C * (eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F) ^ q := by
  obtain ⟨C, hC, hle⟩ := uniform_atomicCarlesonIntegral_le hΦ hα hp hq ε k
  exact ⟨C, hC, fun {F} hf ↦ hle hδ₀ hδ₁ hγ_min hf⟩

/-- Real-valued version of Lemma `pro:mainppm6` (`eq:inegaleaqay`). -/
theorem toReal_atomicCarlesonIntegral_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q δ γ : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ)
    (ε : Bool × Bool) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : ℂ → ℂ},
      MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F →
      (atomicCarlesonIntegral Φ ε k α δ γ p q F).toReal ≤
        C * (eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F).toReal ^ q := by
  obtain ⟨C, hC, hle⟩ := atomicCarlesonIntegral_le hΦ hα hp hq hδ₀ hδ₁ hγ_min ε k
  refine ⟨C, hC, fun {F} hf ↦ ?_⟩
  have hfin : eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F ≠ ∞ :=
    hf.2.eProdLpNorm_ne_top
  rw [← ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_rpow (eMixedUhNorm (fun y ↦ (weightOmega Φ ε y) ^ k) α p q F) q,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hq) hfin)) (hle hf)

end CarlesonIntegral

/-! ### 3. Bergman Ball Mean-Value Inequalities (`lem:stepsampling`) -/

section StepSampling

private lemma box_subset_bergmanBall_of_ratio {c r₀ : ℝ} (hc₀ : 0 < c) (hc₁ : c < 2 / 3)
    (hcr₀ : (2 * c) / (2 - 3 * c) < r₀)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    {vu : ℝ × ℝ | |vu.1 - z.im| < c * z.im ∧ |vu.2 - z.re| < c * z.im} ⊆
      {vu : ℝ × ℝ | uhpCoord vu ∈ bergmanBall r₀ z} := by
  rintro ⟨v, u⟩ ⟨hv, hu⟩
  have hy₀ : 0 < z.im := hz
  rw [abs_sub_lt_iff] at hv hu
  have hv_pos : 0 < v := by nlinarith
  have hnum : ‖uhpCoord (v, u) - z‖ < (2 * c) * z.im := by
    have hsplit : uhpCoord (v, u) - z =
        ((u - z.re : ℝ) : ℂ) + ((v - z.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp
    calc ‖uhpCoord (v, u) - z‖
        ≤ ‖((u - z.re : ℝ) : ℂ)‖ + ‖((v - z.im : ℝ) : ℂ) * I‖ := hsplit ▸ norm_add_le _ _
      _ = |u - z.re| + |v - z.im| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < c * z.im + c * z.im := add_lt_add (abs_sub_lt_iff.mpr hu) (abs_sub_lt_iff.mpr hv)
      _ = (2 * c) * z.im := by ring
  have hden : (2 - c) * z.im < ‖star (uhpCoord (v, u)) - z‖ := by
    have him : (star (uhpCoord (v, u)) - z).im = -(v + z.im) := by
      simp [uhpCoord_def, Complex.sub_im]; ring
    have h1 : v + z.im ≤ ‖star (uhpCoord (v, u)) - z‖ := by
      have := Complex.abs_im_le_norm (star (uhpCoord (v, u)) - z)
      rw [him, abs_neg, abs_of_pos (by linarith)] at this
      exact this
    nlinarith
  set r : ℝ := ‖(uhpCoord (v, u) - z) / (star (uhpCoord (v, u)) - z)‖
  have hr₀_nn : 0 ≤ r := norm_nonneg _
  have h2mc : 0 < 2 - c := by linarith
  have hden0 : 0 < ‖star (uhpCoord (v, u)) - z‖ := lt_trans (by positivity) hden
  have hr_bd : r < (2 * c) / (2 - c) := by
    rw [show r = ‖uhpCoord (v, u) - z‖ / ‖star (uhpCoord (v, u)) - z‖ from norm_div _ _,
      div_lt_iff₀ hden0]
    calc ‖uhpCoord (v, u) - z‖ < (2 * c) * z.im := hnum
      _ = ((2 * c) / (2 - c)) * ((2 - c) * z.im) := by field_simp [h2mc.ne']
      _ < ((2 * c) / (2 - c)) * ‖star (uhpCoord (v, u)) - z‖ :=
          mul_lt_mul_of_pos_left hden (by positivity)
  have hr_lt_one : r < 1 := by
    refine hr_bd.trans ?_
    rw [div_lt_one h2mc]; linarith
  have h1mr : (2 - 3 * c) / (2 - c) < 1 - r := by
    have hdiff : 1 - (2 * c) / (2 - c) = (2 - 3 * c) / (2 - c) := by
      field_simp [h2mc.ne']; ring
    linarith
  have h1mr_pos : 0 < (2 - 3 * c) / (2 - c) := div_pos (by linarith) h2mc
  have hlog : Real.log ((1 + r) / (1 - r)) ≤ 2 * r / (1 - r) := by
    have hpos : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
    have h1 := Real.log_le_sub_one_of_pos hpos
    have h2 : (1 + r) / (1 - r) - 1 = 2 * r / (1 - r) := by
      field_simp [show 1 - r ≠ 0 by linarith]; ring
    linarith
  refine ⟨by simpa using hv_pos, ?_⟩
  rw [bergmanDist_def]
  have hhalf : (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) ≤ r / (1 - r) := by
    rw [show r / (1 - r) = (1 / 2 : ℝ) * (2 * r / (1 - r)) by ring]
    exact mul_le_mul_of_nonneg_left hlog (by norm_num)
  calc (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))
      ≤ r / (1 - r) := hhalf
    _ < ((2 * c) / (2 - c)) / ((2 - 3 * c) / (2 - c)) := by
        rw [div_lt_div_iff₀ (by linarith) h1mr_pos]
        exact (mul_lt_mul_of_pos_right hr_bd h1mr_pos).trans
          (mul_lt_mul_of_pos_left h1mr (by positivity))
    _ = (2 * c) / (2 - 3 * c) := by
        field_simp [h2mc.ne', show 2 - 3 * c ≠ 0 by linarith]
    _ < r₀ := hcr₀

private lemma lintegral_le_rpow_mul_measure_univ {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂μ) ≤ (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) * (μ Set.univ) ^ (1 - 1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  · let q : ℝ≥0∞ := ENNReal.ofReal p
    let q' : ℝ≥0∞ := q.conjExponent
    have hqq' := ENNReal.HolderConjugate.conjExponent (ENNReal.one_lt_ofReal.mpr hp_gt).le
    have hq_real : q.toReal = p := ENNReal.toReal_ofReal hp₀.le
    have hq_conj : q.toReal.HolderConjugate q'.toReal := hqq'.toReal (by rwa [hq_real])
    have hexp : 1 / q'.toReal = 1 - 1 / p := by
      have hsum := hq_conj.inv_add_inv_eq_one
      rw [hq_real] at hsum; simp only [one_div] at *; linarith
    have h1 : (∫⁻ x, f x ∂μ) = ∫⁻ x, f x * (1 : ℝ≥0∞) ∂μ := by simp
    rw [h1]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq_conj hf aemeasurable_const).trans_eq ?_
    rw [hq_real]
    simp only [ENNReal.one_rpow, lintegral_const, one_mul, hexp]

private lemma rpow_setIntegral_box_le {g : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S)
    (hg_int : IntegrableOn g S (volume.prod volume)) (hg_nn : ∀ x, 0 ≤ g x)
    {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal ((∫ x in S, g x ∂(volume.prod volume)) ^ p) ≤
      ((volume.prod volume) S) ^ (p - 1) *
        ∫⁻ x in S, ENNReal.ofReal (g x ^ p) ∂(volume.prod volume) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let μ : Measure (ℝ × ℝ) := (volume.prod volume).restrict S
  have hμ_univ : μ Set.univ = (volume.prod volume) S := Measure.restrict_apply_univ S
  have hlint_eq : ENNReal.ofReal (∫ x in S, g x ∂(volume.prod volume)) =
      ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)
  have h1 := lintegral_le_rpow_mul_measure_univ
    (hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal) hp
  have h2 := ENNReal.rpow_le_rpow h1 hp₀.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 - 1 / p) * p = p - 1 by field_simp [hp₀.ne'],
    one_div_mul_cancel hp₀.ne', ENNReal.rpow_one, hμ_univ, mul_comm] at h2
  rw [← ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg hSm fun x _ ↦ hg_nn x) hp₀.le,
    hlint_eq]
  refine h2.trans_eq ?_
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (hg_nn x) hp₀.le]

/-- **Lemma 4.4(a)** (`\label{lem:stepsampling}`, l. 697):
for $1 \le p < \infty$, there exists $C > 0$ such that for every holomorphic $F$ on $\mathbb{C}_+$,
every $\delta \in (0, 1)$, and every $z \in \mathbb{C}_+$,
$$|F(z)|^p \le C \delta^{-2} \int_{d_{\mathrm{Berg}}(z, u+iv) < \delta} |F(u+iv)|^p
  \frac{du\, dv}{v^2}.$$ -/
theorem norm_rpow_le_bergmanBall_integral {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℂ → ℂ),
      DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet →
      ∀ (δ : ℝ), 0 < δ → δ < 1 →
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
        ENNReal.ofReal (‖F z‖ ^ p) ≤
          ENNReal.ofReal (C * δ ^ (-2 : ℝ)) *
            ∫⁻ vu : ℝ × ℝ,
              (bergmanBall δ z).indicator
                (fun w ↦ ENNReal.ofReal (‖F w‖ ^ p * w.im ^ (-2 : ℝ))) (uhpCoord vu)
              ∂(volume.prod volume) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let C : ℝ := (2 / Real.pi) ^ p * (4 : ℝ) ^ (p - 1) * (25 : ℝ)
  refine ⟨C, by positivity, fun F hF δ hδ₀ hδ₁ z hz ↦ ?_⟩
  have hy₀ : 0 < z.im := hz
  let r : ℝ := (δ / 4) * z.im
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hry : r < z.im / 2 := by dsimp [r]; nlinarith
  have havg := norm_le_disk_average_box hF (y := z.im) (x := z.re) hr₀ hry
  have hzyx : uhpCoord (z.im, z.re) = z := by
    apply Complex.ext <;> simp [uhpCoord_def]
  rw [hzyx] at havg
  let S : Set (ℝ × ℝ) := Set.Ioo (z.im - r) (z.im + r) ×ˢ Set.Ioo (z.re - r) (z.re + r)
  have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hSvol : (volume.prod volume) S = ENNReal.ofReal (4 * r ^ 2) := by
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hcont_S : ContinuousOn (fun vu : ℝ × ℝ ↦ ‖F (uhpCoord vu)‖)
      (Set.Icc (z.im - r) (z.im + r) ×ˢ Set.Icc (z.re - r) (z.re + r)) := by
    refine (hF.continuousOn.comp continuous_uhpCoord.continuousOn ?_).norm
    rintro ⟨v, u⟩ ⟨hv, _⟩
    exact uhpCoord_mem_upperHalfPlaneSet (by dsimp [r] at hv ⊢; nlinarith [hv.1])
  have hint_S : IntegrableOn (fun vu : ℝ × ℝ ↦ ‖F (uhpCoord vu)‖) S (volume.prod volume) :=
    (hcont_S.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hiter_eq : (∫ v in Set.Ioo (z.im - r) (z.im + r),
      ∫ u in Set.Ioo (z.re - r) (z.re + r), ‖F (uhpCoord (v, u))‖) =
      ∫ vu in S, ‖F (uhpCoord vu)‖ ∂(volume.prod volume) :=
    (MeasureTheory.setIntegral_prod (fun vu : ℝ × ℝ ↦ ‖F (uhpCoord vu)‖) hint_S).symm
  rw [hiter_eq] at havg
  have hpow1 : ENNReal.ofReal (‖F z‖ ^ p) ≤
      ENNReal.ofReal ((2 / (Real.pi * r ^ 2)) ^ p) *
        ENNReal.ofReal ((∫ vu in S, ‖F (uhpCoord vu)‖ ∂(volume.prod volume)) ^ p) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖F z‖ ^ p
        ≤ ((2 / (Real.pi * r ^ 2)) * ∫ vu in S, ‖F (uhpCoord vu)‖ ∂(volume.prod volume)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) havg hp₀.le
      _ = (2 / (Real.pi * r ^ 2)) ^ p * (∫ vu in S, ‖F (uhpCoord vu)‖ ∂(volume.prod volume)) ^ p :=
          Real.mul_rpow (by positivity) (setIntegral_nonneg hSm fun _ _ ↦ norm_nonneg _)
  have hpow2 := rpow_setIntegral_box_le hSm hint_S (fun _ ↦ norm_nonneg _) hp
  rw [hSvol, ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hp)] at hpow2
  have hconst_eq : (2 / (Real.pi * r ^ 2)) ^ p * (4 * r ^ 2) ^ (p - 1) =
      ((2 / Real.pi) ^ p * (4 : ℝ) ^ (p - 1)) * (16 * δ ^ (-2 : ℝ) * z.im ^ (-2 : ℝ)) := by
    have hr_eq : r ^ 2 = (δ ^ 2 / 16) * z.im ^ 2 := by dsimp [r]; ring
    have h1 : 2 / (Real.pi * r ^ 2) = (2 / Real.pi) * (r ^ 2)⁻¹ := by
      field_simp [Real.pi_ne_zero, hr₀.ne']
    rw [h1, Real.mul_rpow (by positivity) (inv_nonneg.mpr (by positivity)),
      Real.mul_rpow (by norm_num) (by positivity),
      show (2 / Real.pi) ^ p * (r ^ 2)⁻¹ ^ p * (4 ^ (p - 1) * (r ^ 2) ^ (p - 1)) =
        ((2 / Real.pi) ^ p * (4 : ℝ) ^ (p - 1)) * ((r ^ 2)⁻¹ ^ p * (r ^ 2) ^ (p - 1)) by ring,
      ← Real.rpow_neg_one (r ^ 2), ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity),
      show (-1 : ℝ) * p + (p - 1) = -1 by ring, Real.rpow_neg_one, hr_eq]
    have h2 : ((δ ^ 2 / 16) * z.im ^ 2)⁻¹ = 16 * (δ ^ 2)⁻¹ * (z.im ^ 2)⁻¹ := by
      field_simp [hδ₀.ne', hy₀.ne']
    rw [h2, ← Real.rpow_natCast δ 2, ← Real.rpow_natCast z.im 2,
      ← Real.rpow_neg hδ₀.le, ← Real.rpow_neg hy₀.le]
    ring_nf
  have hsub_ball : S ⊆ {vu : ℝ × ℝ | uhpCoord vu ∈ bergmanBall δ z} := by
    refine Set.Subset.trans ?_
      (box_subset_bergmanBall_of_ratio (c := δ / 4) (r₀ := δ) (by positivity) (by linarith) ?_ hz)
    · rintro ⟨v, u⟩ ⟨hv, hu⟩
      rw [Set.mem_Ioo] at hv hu
      dsimp [r] at hv hu
      refine ⟨abs_sub_lt_iff.mpr ⟨by linarith [hv.2], by linarith [hv.1]⟩,
        abs_sub_lt_iff.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩
    · rw [div_lt_iff₀ (by linarith)]; nlinarith
  calc ENNReal.ofReal (‖F z‖ ^ p)
      ≤ ENNReal.ofReal (((2 / Real.pi) ^ p * (4 : ℝ) ^ (p - 1)) *
          (16 * δ ^ (-2 : ℝ) * z.im ^ (-2 : ℝ))) *
          ∫⁻ vu in S, ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) ∂(volume.prod volume) := by
        refine hpow1.trans ((mul_le_mul_of_nonneg_left hpow2 bot_le).trans_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hconst_eq]
    _ ≤ ENNReal.ofReal (C * δ ^ (-2 : ℝ)) *
          ∫⁻ vu : ℝ × ℝ,
            (bergmanBall δ z).indicator
              (fun w ↦ ENNReal.ofReal (‖F w‖ ^ p * w.im ^ (-2 : ℝ))) (uhpCoord vu)
            ∂(volume.prod volume) := by
        dsimp [C]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hSm,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun vu ↦ ?_
        by_cases hvu : vu ∈ S
        · have hball : uhpCoord vu ∈ bergmanBall δ z := hsub_ball hvu
          rw [Set.indicator_of_mem hvu, Set.indicator_of_mem hball,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hv_upper : vu.1 < (5 / 4 : ℝ) * z.im := by
            have hv2 := hvu.1.2; dsimp [r] at hv2; nlinarith
          have hv_pos : 0 < vu.1 := by simpa [uhpCoord_im] using hball.1
          have hpow_v : z.im ^ (-2 : ℝ) ≤ (25 / 16 : ℝ) * vu.1 ^ (-2 : ℝ) := by
            have h1 : (4 / 5 : ℝ) * vu.1 ≤ z.im := by linarith
            have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (4 / 5) * vu.1) h1
              (by norm_num : (-2 : ℝ) ≤ 0)
            rw [Real.mul_rpow (by norm_num) hv_pos.le] at h2
            have h3 : ((4 / 5 : ℝ) ^ (-2 : ℝ)) = 25 / 16 := by norm_num
            rwa [h3] at h2
          calc ((2 / Real.pi) ^ p * (4 : ℝ) ^ (p - 1)) *
                (16 * δ ^ (-2 : ℝ) * z.im ^ (-2 : ℝ)) * ‖F (uhpCoord vu)‖ ^ p
              ≤ ((2 / Real.pi) ^ p * (4 : ℝ) ^ (p - 1)) *
                (16 * δ ^ (-2 : ℝ) * ((25 / 16 : ℝ) * vu.1 ^ (-2 : ℝ))) *
                ‖F (uhpCoord vu)‖ ^ p := by
                gcongr
            _ = (((2 / Real.pi) ^ p * (4 : ℝ) ^ (p - 1) * (25 : ℝ)) * δ ^ (-2 : ℝ)) *
                (‖F (uhpCoord vu)‖ ^ p * (uhpCoord vu).im ^ (-2 : ℝ)) := by
                simp only [uhpCoord_im]; ring
        · simp [hvu]

/-- Quantitative radius-parameterized form of Lemma `lem:stepsampling` (b):
for any fixed Bergman ball radius `r₀ ≥ 1 / 8` (such as `r₀ = 1` or `r₀ = 1 / 8`),
when `d_{Berg}(z, ζ) < δ` and `δ` is sufficiently small,
`|F(z) - F(ζ)|^p ≤ C δ^p ∫_{d_{Berg}(z, u+iv) < r₀} |F(u+iv)|^p du dv / v^2`. -/
theorem norm_sub_rpow_le_bergmanBall_integral_of_radius {p r₀ : ℝ} (hp : 1 ≤ p) (hr₀ : 1 / 8 ≤ r₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ (F : ℂ → ℂ),
      DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet →
      ∀ (δ : ℝ), 0 < δ → δ < δ₀ →
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ∀ ζ ∈ UpperHalfPlane.upperHalfPlaneSet,
        bergmanDist z ζ < δ →
        ENNReal.ofReal (‖F z - F ζ‖ ^ p) ≤
          ENNReal.ofReal (C * δ ^ p) *
            ∫⁻ vu : ℝ × ℝ,
              (bergmanBall r₀ z).indicator
                (fun w ↦ ENNReal.ofReal (‖F w‖ ^ p * w.im ^ (-2 : ℝ))) (uhpCoord vu)
              ∂(volume.prod volume) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let C₀ : ℝ := 4 * (1048576 / Real.pi)
  let C : ℝ := C₀ ^ p * (9 / 256 : ℝ) ^ (p - 1) * (1225 / 1024 : ℝ)
  refine ⟨C, by positivity, 1 / 128, by norm_num, by norm_num,
    fun F hF δ hδ₀ hδ₁ z hz ζ hζ hdist ↦ ?_⟩
  have hy₀ : 0 < z.im := hz
  have hζ_norm : ‖ζ - z‖ < (1 / 32 : ℝ) * z.im ∧ ‖ζ - z‖ ≤ 4 * δ * z.im := by
    have h1 := norm_sub_le_im_mul_exp_two_mul_bergmanDist hζ hz
    have h2 : Real.exp (2 * bergmanDist ζ z) ≤ Real.exp (2 * δ) := by
      rw [bergmanDist_symm]; exact Real.exp_le_exp.mpr (by linarith)
    have hexp : Real.exp (2 * δ) - 1 ≤ 4 * δ := by
      have hneg : 1 - 2 * δ ≤ Real.exp (-(2 * δ)) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(2 * δ))
      have hup : Real.exp (2 * δ) ≤ (1 - 2 * δ)⁻¹ :=
        (Real.exp_neg _ ▸ hneg) |> le_inv_of_le_inv₀ (by linarith)
      have hfrac : (1 - 2 * δ)⁻¹ - 1 = (2 * δ) / (1 - 2 * δ) := by
        field_simp [show 1 - 2 * δ ≠ 0 by linarith]; ring
      have hcmp : (2 * δ) / (1 - 2 * δ) ≤ 4 * δ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hle : ‖ζ - z‖ ≤ 4 * δ * z.im := by
      calc ‖ζ - z‖ ≤ z.im * (Real.exp (2 * bergmanDist ζ z) - 1) := h1
        _ ≤ z.im * (4 * δ) := mul_le_mul_of_nonneg_left (by linarith) hy₀.le
        _ = 4 * δ * z.im := by ring
    exact ⟨hle.trans_lt (by nlinarith), hle⟩
  let S : Set (ℝ × ℝ) :=
    Set.Ioo (z.im - (3 / 32 : ℝ) * z.im) (z.im + (3 / 32 : ℝ) * z.im) ×ˢ
      Set.Ioo (z.re - (3 / 32 : ℝ) * z.im) (z.re + (3 / 32 : ℝ) * z.im)
  have hSm : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hSvol : (volume.prod volume) S = ENNReal.ofReal ((9 / 256 : ℝ) * z.im ^ 2) := by
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have hcont_S : ContinuousOn (fun vu : ℝ × ℝ ↦ ‖F (uhpCoord vu)‖)
      (Set.Icc (z.im - (3 / 32 : ℝ) * z.im) (z.im + (3 / 32 : ℝ) * z.im) ×ˢ
        Set.Icc (z.re - (3 / 32 : ℝ) * z.im) (z.re + (3 / 32 : ℝ) * z.im)) := by
    refine (hF.continuousOn.comp continuous_uhpCoord.continuousOn ?_).norm
    rintro ⟨v, u⟩ ⟨hv, _⟩
    exact uhpCoord_mem_upperHalfPlaneSet (by dsimp at hv ⊢; nlinarith [hv.1])
  have hint_S : IntegrableOn (fun vu : ℝ × ℝ ↦ ‖F (uhpCoord vu)‖) S (volume.prod volume) :=
    (hcont_S.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  let I_box : ℝ := ∫ vu in S, ‖F (uhpCoord vu)‖ ∂(volume.prod volume)
  have hderiv_bd : ∀ w ∈ Metric.closedBall z ((1 / 32 : ℝ) * z.im),
      ‖deriv F w‖ ≤ ((1048576 / Real.pi) / z.im ^ 3) * I_box := by
    intro w hw
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    have hw_im : |w.im - z.im| ≤ (1 / 32 : ℝ) * z.im := by
      simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - z)).trans hw
    have hw_re : |w.re - z.re| ≤ (1 / 32 : ℝ) * z.im := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (w - z)).trans hw
    rw [abs_le] at hw_im hw_re
    let a : ℝ := z.im / 16
    have ha : 0 < a := by dsimp [a]; positivity
    let c₀ : ℂ := ((w.re : ℝ) : ℂ) + ((w.im - a : ℝ) : ℂ) * I
    let g : ℂ → ℂ := fun ξ ↦ F (c₀ + (a : ℂ) * ξ)
    have hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet := by
      refine hF.comp ((differentiableOn_const c₀).add
        ((differentiableOn_const (a : ℂ)).mul differentiableOn_id)) fun ξ hξ ↦ ?_
      change 0 < (c₀ + (a : ℂ) * ξ).im
      have him_eq : (c₀ + (a : ℂ) * ξ).im = w.im - a + a * ξ.im := by
        simp [c₀, Complex.add_im, Complex.mul_im]
      have hξ0 : 0 < ξ.im := hξ
      dsimp [a] at him_eq ⊢
      nlinarith
    have hderiv_g : deriv g (uhpCoord (1, 0)) = (a : ℂ) * deriv F w := by
      have hw_eq : c₀ + (a : ℂ) * uhpCoord (1, 0) = w := by
        apply Complex.ext <;> simp [c₀, uhpCoord_def]
      have hd1 : HasDerivAt (fun ξ : ℂ ↦ c₀ + (a : ℂ) * ξ) (a : ℂ) (uhpCoord (1, 0)) := by
        simpa using ((hasDerivAt_id (uhpCoord (1, 0))).const_mul (a : ℂ)).const_add c₀
      have hdF : DifferentiableAt ℂ F w :=
        hF.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
          (by change 0 < w.im; linarith))
      rw [show g = F ∘ fun ξ : ℂ ↦ c₀ + (a : ℂ) * ξ from rfl,
        deriv_comp (uhpCoord (1, 0)) (hw_eq ▸ hdF) hd1.differentiableAt, hw_eq,
        hd1.deriv, mul_comm]
    have hbox_g := norm_im_mul_deriv_le_integral_box hg_diff zero_lt_one (x := 0)
    simp only [one_mul, mul_one, one_pow, div_one, zero_sub, zero_add] at hbox_g
    rw [hderiv_g, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le] at hbox_g
    let B_w : Set (ℝ × ℝ) :=
      Set.Ioo (w.im - a / 2) (w.im + a) ×ˢ Set.Ioo (w.re - a) (w.re + a)
    have hBw_sub : B_w ⊆ S := by
      rintro ⟨v, u⟩ ⟨hv, hu⟩
      dsimp [a] at hv hu
      exact ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    have hint_g : (∫ v in Set.Ioo (1 / 2 : ℝ) 2, ∫ u in Set.Ioo (-1 : ℝ) 1, ‖g (uhpCoord (v, u))‖) ≤
        (1 / a ^ 2) * I_box := by
      let ev : ℝ ≃ᵐ ℝ :=
        ((Homeomorph.mulLeft₀ a ha.ne').trans (Homeomorph.addLeft (w.im - a))).toMeasurableEquiv
      let eu : ℝ ≃ᵐ ℝ :=
        ((Homeomorph.mulLeft₀ a ha.ne').trans (Homeomorph.addLeft w.re)).toMeasurableEquiv
      have hmap_aff : ∀ b : ℝ,
          Measure.map
            (((Homeomorph.mulLeft₀ a ha.ne').trans (Homeomorph.addLeft b)).toMeasurableEquiv)
            volume = ENNReal.ofReal a⁻¹ • volume := by
        intro b
        let e : ℝ ≃ᵐ ℝ :=
          ((Homeomorph.mulLeft₀ a ha.ne').trans (Homeomorph.addLeft b)).toMeasurableEquiv
        change Measure.map e volume = ENNReal.ofReal a⁻¹ • volume
        ext s hs
        rw [MeasurableEquiv.map_apply, smul_apply, smul_eq_mul]
        have hpre_s : e ⁻¹' s = (fun t ↦ a * t) ⁻¹' ((fun y ↦ b + y) ⁻¹' s) := rfl
        rw [hpre_s, ← Measure.map_apply (measurable_const_mul a) ((measurable_const_add b) hs),
          Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha),
          smul_apply, smul_eq_mul,
          ← Measure.map_apply (measurable_const_add b) hs,
          (measurePreserving_add_left volume b).map_eq]
      have hmapv : Measure.map ev volume = ENNReal.ofReal a⁻¹ • volume := hmap_aff (w.im - a)
      have hmapu : Measure.map eu volume = ENNReal.ofReal a⁻¹ • volume := hmap_aff w.re
      have hprev : ev ⁻¹' Set.Ioo (w.im - a / 2) (w.im + a) = Set.Ioo (1 / 2 : ℝ) 2 := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
        change w.im - a / 2 < w.im - a + a * t ∧ w.im - a + a * t < w.im + a ↔ 1 / 2 < t ∧ t < 2
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
      have hpreu : eu ⁻¹' Set.Ioo (w.re - a) (w.re + a) = Set.Ioo (-1 : ℝ) 1 := by
        ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
        change w.re - a < w.re + a * s ∧ w.re + a * s < w.re + a ↔ -1 < s ∧ s < 1
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
      have hint_prod_F_Bw : IntegrableOn (fun yx : ℝ × ℝ ↦ ‖F (uhpCoord yx)‖) B_w
          (volume.prod volume) := hint_S.mono_set hBw_sub
      have hint_iter_F : ∫ v in Set.Ioo (w.im - a / 2) (w.im + a),
          ∫ u in Set.Ioo (w.re - a) (w.re + a), ‖F (uhpCoord (v, u))‖ =
          ∫ yx in B_w, ‖F (uhpCoord yx)‖ ∂(volume.prod volume) :=
        (MeasureTheory.setIntegral_prod _ hint_prod_F_Bw).symm
      have hinner_u : ∀ v : ℝ, v ∈ Set.Ioo (w.im - a / 2) (w.im + a) →
          (∫ u in Set.Ioo (-1 : ℝ) 1, ‖F (uhpCoord (v, w.re + a * u))‖) =
            a⁻¹ * ∫ u in Set.Ioo (w.re - a) (w.re + a), ‖F (uhpCoord (v, u))‖ := by
        intro v hv
        have hv₀ : 0 < v := by dsimp [a] at hv; linarith [hv.1]
        have haes_u : AEStronglyMeasurable (fun u : ℝ ↦ ‖F (uhpCoord (v, u))‖)
            (Measure.map eu volume) := by
          rw [hmapu]
          exact ((hF.continuousOn.comp_continuous (continuous_uhpCoord_slice v)
            fun _ ↦ uhpCoord_mem_upperHalfPlaneSet (by dsimp; exact hv₀)).norm
            |>.aestronglyMeasurable).smul_measure _
        have hchg_u := setIntegral_map (s := Set.Ioo (w.re - a) (w.re + a))
          measurableSet_Ioo haes_u eu.measurable.aemeasurable
        rw [hpreu, hmapu, Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le), smul_eq_mul] at hchg_u
        exact hchg_u.symm
      have houter_v : (∫ t in Set.Ioo (1 / 2 : ℝ) 2,
          a⁻¹ * ∫ u in Set.Ioo (w.re - a) (w.re + a), ‖F (uhpCoord (w.im - a + a * t, u))‖) =
          a⁻¹ * (a⁻¹ * ∫ v in Set.Ioo (w.im - a / 2) (w.im + a),
            ∫ u in Set.Ioo (w.re - a) (w.re + a), ‖F (uhpCoord (v, u))‖) := by
        rw [integral_const_mul]
        congr 1
        let U : Set (ℝ × ℝ) := {vu | 0 < vu.1}
        let K : ℝ × ℝ → ℝ := fun vu ↦ if 0 < vu.1 then ‖F (uhpCoord vu)‖ else 0
        have hcontK : ContinuousOn K U :=
          ((hF.continuousOn.comp continuous_uhpCoord.continuousOn
            fun _ hvu ↦ uhpCoord_mem_upperHalfPlaneSet hvu).norm).congr
            fun _ hvu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hvu h
        have hmK : Measurable K := by
          rw [show K = U.piecewise K 0 from by
            ext vu; by_cases h : (0 : ℝ) < vu.1 <;> simp [K, U, h]]
          exact hcontK.measurable_piecewise continuous_zero.continuousOn
            (isOpen_lt continuous_const continuous_fst).measurableSet
        have hm_int : Measurable (fun v : ℝ ↦
            ∫ u in Set.Ioo (w.re - a) (w.re + a), K (v, u)) := by
          have heq : (fun v : ℝ ↦ ∫ u in Set.Ioo (w.re - a) (w.re + a), K (v, u)) =
              fun v : ℝ ↦ ∫ u : ℝ, (Set.Ioo (w.re - a) (w.re + a)).indicator
                (fun u ↦ K (v, u)) u := by
            ext v; rw [integral_indicator measurableSet_Ioo]
          rw [heq]
          exact (hmK.indicator (measurableSet_Ioo.preimage measurable_snd)).stronglyMeasurable
            |>.integral_prod_right'.measurable
        have hchg_v := setIntegral_map (μ := volume) (s := Set.Ioo (w.im - a / 2) (w.im + a))
          measurableSet_Ioo hm_int.aestronglyMeasurable ev.measurable.aemeasurable
        rw [hprev, hmapv, Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le), smul_eq_mul] at hchg_v
        have hlhs_eq : (∫ t in Set.Ioo (1 / 2 : ℝ) 2,
            ∫ u in Set.Ioo (w.re - a) (w.re + a), ‖F (uhpCoord (w.im - a + a * t, u))‖) =
            ∫ t in Set.Ioo (1 / 2 : ℝ) 2,
              ∫ u in Set.Ioo (w.re - a) (w.re + a), K (ev t, u) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have ht_pos : 0 < w.im - a + a * t := by dsimp [a] at ht ⊢; nlinarith [ht.1, hw_im.1, hy₀]
          refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          simp [K, ev, ht_pos]
        have hrhs_eq : (∫ v in Set.Ioo (w.im - a / 2) (w.im + a),
            ∫ u in Set.Ioo (w.re - a) (w.re + a), K (v, u)) =
            ∫ v in Set.Ioo (w.im - a / 2) (w.im + a),
              ∫ u in Set.Ioo (w.re - a) (w.re + a), ‖F (uhpCoord (v, u))‖ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
          have hv₀ : 0 < v := by dsimp [a] at hv; linarith [hv.1]
          refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          simp [K, hv₀]
        rw [hlhs_eq, ← hchg_v, hrhs_eq]
      have heq_iter : (∫ t in Set.Ioo (1 / 2 : ℝ) 2, ∫ u in Set.Ioo (-1 : ℝ) 1,
          ‖g (uhpCoord (t, u))‖) =
          ∫ t in Set.Ioo (1 / 2 : ℝ) 2,
            a⁻¹ * ∫ u in Set.Ioo (w.re - a) (w.re + a), ‖F (uhpCoord (w.im - a + a * t, u))‖ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hmem_v : w.im - a + a * t ∈ Set.Ioo (w.im - a / 2) (w.im + a) := by
          rw [← hprev] at ht; exact ht
        have hg_eq : (fun u : ℝ ↦ ‖g (uhpCoord (t, u))‖) =
            fun u : ℝ ↦ ‖F (uhpCoord (w.im - a + a * t, w.re + a * u))‖ := by
          ext u; dsimp [g]; congr 2
          apply Complex.ext <;> simp [c₀, uhpCoord_def]
        rw [hg_eq, hinner_u _ hmem_v]
      rw [heq_iter, houter_v, hint_iter_F]
      have hle_S : ∫ yx in B_w, ‖F (uhpCoord yx)‖ ∂(volume.prod volume) ≤ I_box :=
        setIntegral_mono_set hint_S (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall hBw_sub)
      calc a⁻¹ * (a⁻¹ * ∫ yx in B_w, ‖F (uhpCoord yx)‖ ∂(volume.prod volume))
          ≤ a⁻¹ * (a⁻¹ * I_box) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hle_S (by positivity)) (by positivity)
        _ = (1 / a ^ 2) * I_box := by ring
    have h1 : a * ‖deriv F w‖ ≤ (256 / Real.pi) * ((1 / a ^ 2) * I_box) :=
      hbox_g.trans (mul_le_mul_of_nonneg_left hint_g (by positivity))
    have h2 : ‖deriv F w‖ ≤ ((256 / Real.pi) / a ^ 3) * I_box := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha 3)]
      calc ‖deriv F w‖ * a ^ 3 = (a * ‖deriv F w‖) * a ^ 2 := by ring
        _ ≤ ((256 / Real.pi) * ((1 / a ^ 2) * I_box)) * a ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (256 / Real.pi) * I_box := by field_simp [ha.ne']
    refine h2.trans_eq ?_
    dsimp [a]; field_simp [hy₀.ne', Real.pi_ne_zero]; ring
  have hball_uhp :
      Metric.closedBall z ((1 / 32 : ℝ) * z.im) ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw; rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    have him : |w.im - z.im| ≤ (1 / 32 : ℝ) * z.im := by
      simpa [Complex.sub_im] using (Complex.abs_im_le_norm (w - z)).trans hw
    rw [abs_le] at him; change 0 < w.im; linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw ↦ hF.differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hball_uhp hw)))
    hderiv_bd (convex_closedBall z ((1 / 32 : ℝ) * z.im))
    (Metric.mem_closedBall_self (by positivity))
    (Metric.mem_closedBall.mpr (by rw [Complex.dist_eq]; exact hζ_norm.1.le))
  rw [norm_sub_rev (F ζ) (F z)] at hmvt
  have hlin : ‖F z - F ζ‖ ≤ (C₀ * δ / z.im ^ 2) * I_box := by
    calc ‖F z - F ζ‖ ≤ ((1048576 / Real.pi) / z.im ^ 3) * I_box * ‖ζ - z‖ := hmvt
      _ ≤ ((1048576 / Real.pi) / z.im ^ 3) * I_box * (4 * δ * z.im) :=
          mul_le_mul_of_nonneg_left hζ_norm.2 (by positivity)
      _ = (C₀ * δ / z.im ^ 2) * I_box := by
          dsimp [C₀]; field_simp [hy₀.ne', Real.pi_ne_zero]
  have hpow1 : ENNReal.ofReal (‖F z - F ζ‖ ^ p) ≤
      ENNReal.ofReal ((C₀ * δ / z.im ^ 2) ^ p) * ENNReal.ofReal (I_box ^ p) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖F z - F ζ‖ ^ p ≤ ((C₀ * δ / z.im ^ 2) * I_box) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hlin hp₀.le
      _ = (C₀ * δ / z.im ^ 2) ^ p * I_box ^ p :=
          Real.mul_rpow (by positivity) (setIntegral_nonneg hSm fun _ _ ↦ norm_nonneg _)
  have hpow2 := rpow_setIntegral_box_le hSm hint_S (fun _ ↦ norm_nonneg _) hp
  rw [hSvol, ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hp)] at hpow2
  have hconst_eq : (C₀ * δ / z.im ^ 2) ^ p * ((9 / 256 : ℝ) * z.im ^ 2) ^ (p - 1) =
      (C₀ ^ p * (9 / 256 : ℝ) ^ (p - 1)) * (δ ^ p * z.im ^ (-2 : ℝ)) := by
    have hmul2 : ((9 / 256 : ℝ) * z.im ^ 2) ^ (p - 1) =
        (9 / 256 : ℝ) ^ (p - 1) * (z.im ^ 2) ^ (p - 1) :=
      Real.mul_rpow (by norm_num) (by positivity)
    have hz2 : ((z.im ^ 2)⁻¹) ^ p * (z.im ^ 2) ^ (p - 1) = z.im ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one (z.im ^ 2), ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity), show (-1 : ℝ) * p + (p - 1) = -1 by ring,
        Real.rpow_neg_one, ← Real.rpow_natCast z.im 2, ← Real.rpow_neg hy₀.le]
      norm_num
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr (by positivity)),
      Real.mul_rpow (by positivity) (by positivity), hmul2]
    calc C₀ ^ p * δ ^ p * (z.im ^ 2)⁻¹ ^ p * ((9 / 256 : ℝ) ^ (p - 1) * (z.im ^ 2) ^ (p - 1))
        = (C₀ ^ p * (9 / 256 : ℝ) ^ (p - 1)) *
            (δ ^ p * ((z.im ^ 2)⁻¹ ^ p * (z.im ^ 2) ^ (p - 1))) := by ring
      _ = (C₀ ^ p * (9 / 256 : ℝ) ^ (p - 1)) * (δ ^ p * z.im ^ (-2 : ℝ)) := by rw [hz2]
  have hsub_ball : S ⊆ {vu : ℝ × ℝ | uhpCoord vu ∈ bergmanBall r₀ z} := by
    refine Set.Subset.trans ?_
      (box_subset_bergmanBall_of_ratio (c := 3 / 32) (r₀ := r₀) (by norm_num) (by norm_num)
        (by linarith) hz)
    rintro ⟨v, u⟩ ⟨hv, hu⟩
    rw [Set.mem_Ioo] at hv hu
    refine ⟨abs_sub_lt_iff.mpr ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      abs_sub_lt_iff.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩
  calc ENNReal.ofReal (‖F z - F ζ‖ ^ p)
      ≤ ENNReal.ofReal ((C₀ ^ p * (9 / 256 : ℝ) ^ (p - 1)) * (δ ^ p * z.im ^ (-2 : ℝ))) *
          ∫⁻ vu in S, ENNReal.ofReal (‖F (uhpCoord vu)‖ ^ p) ∂(volume.prod volume) := by
        refine hpow1.trans ((mul_le_mul_of_nonneg_left hpow2 bot_le).trans_eq ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hconst_eq]
    _ ≤ ENNReal.ofReal (C * δ ^ p) *
          ∫⁻ vu : ℝ × ℝ,
            (bergmanBall r₀ z).indicator
              (fun w ↦ ENNReal.ofReal (‖F w‖ ^ p * w.im ^ (-2 : ℝ))) (uhpCoord vu)
            ∂(volume.prod volume) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hSm,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun vu ↦ ?_
        by_cases hvu : vu ∈ S
        · have hball : uhpCoord vu ∈ bergmanBall r₀ z := hsub_ball hvu
          rw [Set.indicator_of_mem hvu, Set.indicator_of_mem hball,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hv_upper : vu.1 < (35 / 32 : ℝ) * z.im := by linarith [hvu.1.2]
          have hv_pos : 0 < vu.1 := by simpa [uhpCoord_im] using hball.1
          have hpow_v : z.im ^ (-2 : ℝ) ≤ (1225 / 1024 : ℝ) * vu.1 ^ (-2 : ℝ) := by
            have h1 : (32 / 35 : ℝ) * vu.1 ≤ z.im := by linarith
            have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (32 / 35) * vu.1) h1
              (by norm_num : (-2 : ℝ) ≤ 0)
            rw [Real.mul_rpow (by norm_num) hv_pos.le] at h2
            have h3 : ((32 / 35 : ℝ) ^ (-2 : ℝ)) = 1225 / 1024 := by norm_num
            rwa [h3] at h2
          dsimp [C]
          calc (C₀ ^ p * (9 / 256 : ℝ) ^ (p - 1)) * (δ ^ p * z.im ^ (-2 : ℝ)) *
                ‖F (uhpCoord vu)‖ ^ p
              ≤ (C₀ ^ p * (9 / 256 : ℝ) ^ (p - 1)) *
                (δ ^ p * ((1225 / 1024 : ℝ) * vu.1 ^ (-2 : ℝ))) * ‖F (uhpCoord vu)‖ ^ p := by
                gcongr
            _ = (C₀ ^ p * (9 / 256 : ℝ) ^ (p - 1) * (1225 / 1024 : ℝ) * δ ^ p) *
                (‖F (uhpCoord vu)‖ ^ p * (uhpCoord vu).im ^ (-2 : ℝ)) := by
                simp only [uhpCoord_im]; ring
        · simp [hvu]

/-- **Lemma 4.4(b)** (`\label{lem:stepsampling}`, l. 698):
for $1 \le p < \infty$, when $d_{\mathrm{Berg}}(z, \zeta) < \delta$ and $\delta$ is sufficiently
small,
$$|F(z) - F(\zeta)|^p \le C \delta^p \int_{d_{\mathrm{Berg}}(z, u+iv) < 1} |F(u+iv)|^p
  \frac{du\, dv}{v^2}.$$ -/
theorem norm_sub_rpow_le_bergmanBall_integral {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ (F : ℂ → ℂ),
      DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet →
      ∀ (δ : ℝ), 0 < δ → δ < δ₀ →
      ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ∀ ζ ∈ UpperHalfPlane.upperHalfPlaneSet,
        bergmanDist z ζ < δ →
        ENNReal.ofReal (‖F z - F ζ‖ ^ p) ≤
          ENNReal.ofReal (C * δ ^ p) *
            ∫⁻ vu : ℝ × ℝ,
              (bergmanBall 1 z).indicator
                (fun w ↦ ENNReal.ofReal (‖F w‖ ^ p * w.im ^ (-2 : ℝ))) (uhpCoord vu)
              ∂(volume.prod volume) :=
  norm_sub_rpow_le_bergmanBall_integral_of_radius hp (by norm_num)

end StepSampling

/-! ### 4. Auxiliary Slice and Weight Comparison Lemmas for Theorem `thm:sampling` -/

section SliceSamplingHelpers

/-- Reverse-Hölder / Jensen bound on a finite-measure space for $p \ge 1$. -/
theorem lintegral_le_rpow_mul_measure_univ_slice {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂μ) ≤ (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) * (μ Set.univ) ^ (1 - 1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  · let q : ℝ≥0∞ := ENNReal.ofReal p
    let q' : ℝ≥0∞ := q.conjExponent
    have hqq' := ENNReal.HolderConjugate.conjExponent (ENNReal.one_lt_ofReal.mpr hp_gt).le
    have hq_real : q.toReal = p := ENNReal.toReal_ofReal hp₀.le
    have hq_conj : q.toReal.HolderConjugate q'.toReal := hqq'.toReal (by rwa [hq_real])
    have hexp : 1 / q'.toReal = 1 - 1 / p := by
      have hsum := hq_conj.inv_add_inv_eq_one
      rw [hq_real] at hsum; simp only [one_div] at *; linarith
    have h1 : (∫⁻ x, f x ∂μ) = ∫⁻ x, f x * (1 : ℝ≥0∞) ∂μ := by simp
    rw [h1]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq_conj hf aemeasurable_const).trans_eq ?_
    rw [hq_real]
    simp only [ENNReal.one_rpow, lintegral_const, one_mul, hexp]

/-- Horizontal translation invariance of slice $L^p$ norms on the upper half-plane. -/
theorem eLpNorm_slice_add_right (F : ℂ → ℂ) (v s : ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x : ℝ ↦ F (uhpCoord (v, x + s))) p volume =
      eLpNorm (fun x : ℝ ↦ F (uhpCoord (v, x))) p volume := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight s).toMeasurableEquiv
  have hcomp : (fun x : ℝ ↦ F (uhpCoord (v, x + s))) =
      (fun x : ℝ ↦ F (uhpCoord (v, x))) ∘ e := rfl
  have hmap : Measure.map e volume = volume := (measurePreserving_add_right volume s).map_eq
  rw [hcomp, eLpNorm_comp_measurableEquiv e _ p volume, hmap]

/-- Minkowski integral bound for horizontal shift averages on `(-r, r)`. -/
theorem eLpNorm_setIntegral_slice_shift_le {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet)
    {p r v : ℝ} (hp : 1 ≤ p) (hr₀ : 0 < r) (hv₀ : 0 < v)
    (hv_fin : eLpNorm (fun x : ℝ ↦ F (uhpCoord (v, x))) (ENNReal.ofReal p) volume < ∞) :
    eLpNorm (fun x : ℝ ↦ ∫ s in Set.Ioo (-r) r, ‖F (uhpCoord (v, x + s))‖)
      (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * r) *
        eLpNorm (fun x : ℝ ↦ F (uhpCoord (v, x))) (ENNReal.ofReal p) volume := by
  let J_r : Set ℝ := Set.Ioo (-r) r
  have hJr_vol : volume J_r = ENNReal.ofReal (2 * r) := by
    dsimp [J_r]; rw [Real.volume_Ioo]; congr 1; ring
  let G : ℝ → ℝ → ℝ := fun s x ↦ ‖F (uhpCoord (v, x + s))‖
  have hG_cont : Continuous (Function.uncurry G) :=
    (hF.continuousOn.comp_continuous
      (continuous_uhpCoord.comp (continuous_const.prodMk (continuous_snd.add continuous_fst)))
      fun _ ↦ uhpCoord_mem_upperHalfPlaneSet (by dsimp; exact hv₀)).norm
  have hG_norm : ∀ s : ℝ,
      eLpNorm (fun x : ℝ ↦ G s x) (ENNReal.ofReal p) volume =
        eLpNorm (fun x : ℝ ↦ F (uhpCoord (v, x))) (ENNReal.ofReal p) volume := fun s ↦ by
    have haes : AEStronglyMeasurable (fun x : ℝ ↦ F (uhpCoord (v, x + s))) volume :=
      (hF.continuousOn.comp_continuous
        (continuous_uhpCoord.comp (continuous_const.prodMk (continuous_id.add continuous_const)))
        fun _ ↦ uhpCoord_mem_upperHalfPlaneSet (by dsimp; exact hv₀)).aestronglyMeasurable
    rw [show (fun x : ℝ ↦ G s x) = fun x : ℝ ↦ ‖F (uhpCoord (v, x + s))‖ from rfl,
      eLpNorm_norm (hf := haes), eLpNorm_slice_add_right]
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · have haes_int : AEStronglyMeasurable (fun x : ℝ ↦ ∫ s in J_r, G s x) volume := by
      have heq : (fun x : ℝ ↦ ∫ s in J_r, G s x) =
          fun x : ℝ ↦ ∫ s : ℝ, J_r.indicator (fun s ↦ G s x) s := by
        ext x; rw [integral_indicator measurableSet_Ioo]
      rw [heq]
      exact (StronglyMeasurable.integral_prod_right'
        (((hG_cont.measurable.comp measurable_swap).indicator
          (measurableSet_Ioo.preimage measurable_snd)).stronglyMeasurable)).aestronglyMeasurable
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm haes_int]
    calc ∫⁻ x : ℝ, ‖∫ s in J_r, G s x‖ₑ
        ≤ ∫⁻ x : ℝ, ∫⁻ s in J_r, ‖G s x‖ₑ :=
          lintegral_mono fun _ ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ s in J_r, ∫⁻ x : ℝ, ‖G s x‖ₑ :=
          (lintegral_lintegral_swap hG_cont.measurable.eNorm.aemeasurable).symm
      _ = ∫⁻ s in J_r, eLpNorm (fun x : ℝ ↦ F (uhpCoord (v, x))) 1 volume := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          have haes_s : AEStronglyMeasurable (G s) volume :=
            (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          rw [← eLpNorm_one_eq_lintegral_eNorm (f := G s) haes_s, ← ENNReal.ofReal_one, hG_norm s]
      _ = ENNReal.ofReal (2 * r) * eLpNorm (fun x : ℝ ↦ F (uhpCoord (v, x))) 1 volume := by
          rw [setLIntegral_const, hJr_vol, mul_comm]
  · have hmem_s : ∀ᵐ s ∂volume.restrict J_r,
        MemLp (fun x : ℝ ↦ G s x) (ENNReal.ofReal p) volume :=
      Eventually.of_forall fun s ↦ by
        rw [MemLp, hG_norm s]; exact hv_fin
    have hint_s : IntegrableOn (fun s : ℝ ↦
        ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G s x) (ENNReal.ofReal p) volume)) J_r := by
      simp_rw [hG_norm]
      exact integrableOn_const (by rw [hJr_vol]; exact ENNReal.ofReal_ne_top)
    refine (eLpNorm_integral_le_integral_eLpNorm hp_gt.le measurableSet_Ioo
      hG_cont.measurable (fun _ _ ↦ norm_nonneg _) hint_s hmem_s).trans_eq ?_
    simp_rw [hG_norm]
    rw [setIntegral_const, Measure.real, hJr_vol, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hv_fin.ne]

/-- Dyadic-ratio comparability of `ω(y)^k * y^α` for `1/2 ≤ y⁻¹ * v ≤ 2`. -/
theorem weightOmega_rpow_comparable_of_ratio {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    (ε : Bool × Bool) (k α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {y v : ℝ}, 0 < y → 0 < v → (1 / 2 : ℝ) ≤ y⁻¹ * v → y⁻¹ * v ≤ 2 →
      (weightOmega Φ ε y) ^ k * y ^ α ≤ C * ((weightOmega Φ ε v) ^ k * v ^ α) := by
  obtain ⟨C_m, hC_m, hmul⟩ := weightOmega_mul_le hΦ
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  let B : ℝ := max (C_m * (1 + 2 * Real.log 2)) 1
  have hBpos : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hw0_le : ∀ {c : ℝ}, (1 / 2 : ℝ) ≤ c → c ≤ 2 →
      weightOmega0 ε c ≤ 1 + 2 * Real.log 2 := by
    intro c hc1 hc2
    have hcpos : 0 < c := by linarith
    have hinv_le : c⁻¹ ≤ 2 := by rw [inv_le_comm₀ hcpos zero_lt_two]; linarith
    have hl1 : max (Real.log c⁻¹) 0 ≤ Real.log 2 :=
      max_le (Real.log_le_log (inv_pos.mpr hcpos) hinv_le) hlog2
    have hl2 : max (Real.log c) 0 ≤ Real.log 2 :=
      max_le (Real.log_le_log hcpos hc2) hlog2
    rcases ε with ⟨_ | _, _ | _⟩ <;>
      simp only [weightOmega0_apply, ↓reduceIte, Bool.false_eq_true, add_zero] <;> linarith
  refine ⟨B ^ |k| * (2 : ℝ) ^ |α|,
    mul_pos (Real.rpow_pos_of_pos hBpos _) (Real.rpow_pos_of_pos zero_lt_two _),
    fun {y v} hy hv hlo hhi ↦ ?_⟩
  set c : ℝ := y⁻¹ * v
  have hcpos : 0 < c := mul_pos (inv_pos.mpr hy) hv
  have hcinv_lo : (1 / 2 : ℝ) ≤ c⁻¹ := by rw [le_inv_comm₀ (by norm_num) hcpos]; linarith
  have hcinv_hi : c⁻¹ ≤ 2 := by rw [inv_le_comm₀ hcpos zero_lt_two]; linarith
  have hwy_le : weightOmega Φ ε y ≤ B * weightOmega Φ ε v := by
    have heq : c⁻¹ * v = y := by
      dsimp [c]; rw [mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ hv.ne', mul_one]
    calc weightOmega Φ ε y = weightOmega Φ ε (c⁻¹ * v) := by rw [heq]
      _ ≤ C_m * weightOmega0 ε c⁻¹ * weightOmega Φ ε v :=
          hmul ε c⁻¹ v (inv_pos.mpr hcpos) hv
      _ ≤ B * weightOmega Φ ε v :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (hw0_le hcinv_lo hcinv_hi) hC_m.le).trans
              (le_max_left _ _))
            (weightOmega_pos Φ ε v).le
  have hwv_le : weightOmega Φ ε v ≤ B * weightOmega Φ ε y := by
    have heq : c * y = v := by
      dsimp [c]; rw [mul_comm y⁻¹ v, mul_assoc, inv_mul_cancel₀ hy.ne', mul_one]
    calc weightOmega Φ ε v = weightOmega Φ ε (c * y) := by rw [heq]
      _ ≤ C_m * weightOmega0 ε c * weightOmega Φ ε y := hmul ε c y hcpos hy
      _ ≤ B * weightOmega Φ ε y :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (hw0_le hlo hhi) hC_m.le).trans (le_max_left _ _))
            (weightOmega_pos Φ ε y).le
  have hwk : (weightOmega Φ ε y) ^ k ≤ B ^ |k| * (weightOmega Φ ε v) ^ k := by
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg hk, ← Real.mul_rpow hBpos.le (weightOmega_pos Φ ε v).le]
      exact Real.rpow_le_rpow (weightOmega_pos Φ ε y).le hwy_le hk
    · rw [abs_of_neg hk]
      have h1 := Real.rpow_le_rpow_of_nonpos (weightOmega_pos Φ ε v) hwv_le hk.le
      rw [Real.mul_rpow hBpos.le (weightOmega_pos Φ ε y).le] at h1
      have hinv : B ^ k = (B ^ (-k))⁻¹ := by rw [← Real.rpow_neg hBpos.le, neg_neg]
      rwa [hinv, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hBpos (-k))] at h1
  have hcy : (y⁻¹ * v) * y = v := by field_simp [hy.ne']
  have hy_lo : (1 / 2 : ℝ) * v ≤ y := by
    have h1 := mul_le_mul_of_nonneg_right hhi hy.le; rw [hcy] at h1; linarith
  have hy_hi : y ≤ 2 * v := by
    have h1 := mul_le_mul_of_nonneg_right hlo hy.le; rw [hcy] at h1; linarith
  have hpow_α : y ^ α ≤ (2 : ℝ) ^ |α| * v ^ α := by
    rcases le_or_gt 0 α with hα | hα
    · rw [abs_of_nonneg hα, ← Real.mul_rpow zero_le_two hv.le]
      exact Real.rpow_le_rpow hy.le hy_hi hα
    · rw [abs_of_neg hα]
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (1 / 2) * v) hy_lo hα.le
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hv.le, one_div,
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two α] at h1
      exact h1
  calc (weightOmega Φ ε y) ^ k * y ^ α
      ≤ (B ^ |k| * (weightOmega Φ ε v) ^ k) * ((2 : ℝ) ^ |α| * v ^ α) :=
        mul_le_mul hwk hpow_α (Real.rpow_nonneg hy.le α)
          (mul_nonneg (Real.rpow_nonneg hBpos.le _) (Real.rpow_nonneg (weightOmega_pos Φ ε v).le k))
    _ = (B ^ |k| * (2 : ℝ) ^ |α|) * ((weightOmega Φ ε v) ^ k * v ^ α) := by ring

/-- Convexity inequality `(a + b)^p ≤ 2^(p - 1) * (a^p + b^p)` for `a, b ≥ 0` and `p ≥ 1`. -/
theorem rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_pos_of_pos zero_lt_two p).le
  rw [← Real.mul_rpow zero_le_two (by positivity)] at hmul
  have harg : (2 : ℝ) * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) = a + b := by ring
  have hrhs : (2 : ℝ) ^ p * ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) =
      (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  rwa [harg, hrhs] at hmul

/-- Subadditivity power bound `(A + B)^r ≤ ENNReal.ofReal (2^r) * (A^r + B^r)` on `ℝ≥0∞`. -/
theorem ennreal_add_rpow_le {A B : ℝ≥0∞} {r : ℝ} (hr : 0 < r) :
    (A + B) ^ r ≤ ENNReal.ofReal ((2 : ℝ) ^ r) * (A ^ r + B ^ r) := by
  have hsum : A + B ≤ ENNReal.ofReal 2 * max A B := by
    rcases le_total A B with h | h
    · rw [max_eq_right h, ENNReal.ofReal_ofNat, two_mul]; gcongr
    · rw [max_eq_left h, ENNReal.ofReal_ofNat, two_mul]; gcongr
  have hmax : (max A B) ^ r ≤ A ^ r + B ^ r := by
    rcases le_total A B with h | h
    · rw [max_eq_right h]; exact le_add_self
    · rw [max_eq_left h]; exact le_self_add
  calc (A + B) ^ r ≤ (ENNReal.ofReal 2 * max A B) ^ r := ENNReal.rpow_le_rpow hsum hr.le
    _ = ENNReal.ofReal ((2 : ℝ) ^ r) * (max A B) ^ r := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.ofReal_rpow_of_pos zero_lt_two]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r) * (A ^ r + B ^ r) :=
        mul_le_mul_of_nonneg_left hmax bot_le

/-- Euclidean distance bound inside the Bergman ball of radius `1 / 8`. -/
theorem norm_sub_lt_of_mem_bergmanBall_eighth {y x : ℝ} (hy : 0 < y) {w : ℂ}
    (hw : w ∈ bergmanBall (1 / 8) (uhpCoord (y, x))) :
    ‖uhpCoord (y, x) - w‖ < y / (2 * Real.sqrt 2) := by
  have hnorm_le := norm_sub_le_im_mul_exp_two_mul_bergmanDist hw.1
    (uhpCoord_mem_upperHalfPlaneSet (yx := (y, x)) hy)
  simp only [uhpCoord_im] at hnorm_le
  have h2d : 2 * bergmanDist w (uhpCoord (y, x)) < 1 / 4 := by linarith [hw.2]
  have hexp_lt : Real.exp (2 * bergmanDist w (uhpCoord (y, x))) < Real.exp (1 / 4) :=
    Real.exp_lt_exp.mpr h2d
  have hexp_neg : 1 - 1 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / 4 : ℝ))
  have hexp_up : Real.exp (1 / 4) ≤ (3 / 4 : ℝ)⁻¹ := by
    have h1 : (3 / 4 : ℝ) ≤ (Real.exp (1 / 4))⁻¹ := by rw [← Real.exp_neg]; linarith
    exact le_inv_of_le_inv₀ (by norm_num) h1
  have hsqrt_lt : 2 * Real.sqrt 2 < 3 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
      calc (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
        _ = 4 * 2 := by rw [Real.sq_sqrt zero_le_two]
        _ < 3 ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hfrac_lt : (1 / 3 : ℝ) < 1 / (2 * Real.sqrt 2) :=
    one_div_lt_one_div_of_lt (by positivity) hsqrt_lt
  rw [norm_sub_rev]
  calc ‖w - uhpCoord (y, x)‖ ≤ y * (Real.exp (2 * bergmanDist w (uhpCoord (y, x))) - 1) := hnorm_le
    _ < y * (Real.exp (1 / 4) - 1) := mul_lt_mul_of_pos_left (by linarith) hy
    _ ≤ y * (1 / (2 * Real.sqrt 2)) := mul_le_mul_of_nonneg_left (by linarith) hy.le
    _ = y / (2 * Real.sqrt 2) := by ring

end SliceSamplingHelpers

end
end Papers.arxiv_2401_02507
