module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "Existence and
   approximation of fixed points of enriched contractions in quasi-Banach spaces",
   arXiv:2404.05754 (v1), https://arxiv.org/abs/2404.05754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.Maia
public import Papers.arxiv_2404_05754.EnrichedContractions

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Concrete Quasi-Banach and Iterate-Contraction Examples

Formalization of Example 1 (`main.tex:378-409`) and Example 2 (`main.tex:441-443`) of
Vasile Berinde, *"Existence and approximation of fixed points of enriched contractions in
quasi-Banach spaces"*, `arXiv:2404.05754v1`.

## Main declarations

* `Papers.arxiv_2404_05754.maligrandaNorm`,
  `Papers.arxiv_2404_05754.isQuasiNormFun_maligrandaNorm`,
  `Papers.arxiv_2404_05754.not_isQuasiNormFun_one_maligrandaNorm`: Maligranda's family of
  quasi-norms `‖(x₁, x₂)‖_{a,p}` on `ℝ × ℝ` (`1 ≤ p ≤ ∞`, `0 < a`) with quasi-triangle constant
  `C = max a a⁻¹`, and proof that `‖·‖_{a,p}` is not a norm whenever `a ≠ 1` and `1 ≤ p ≤ ∞`
  (Example 1, `main.tex:379-390`).
* `Papers.arxiv_2404_05754.reflectionPlane`,
  `Papers.arxiv_2404_05754.reflectionPlane_isometry`,
  `Papers.arxiv_2404_05754.isEnrichedContraction_reflectionPlane`,
  `Papers.arxiv_2404_05754.fixedPoints_reflectionPlane`: the planar reflection
  `T(x, y) = (1 - x, 1 - y)` is an isometry (hence not a contraction) yet a `(b, 1 - b)`-enriched
  contraction for every `b ∈ (0, 1)` with unique fixed point `(1/2, 1/2)` (`main.tex:391-409`).
* `Papers.arxiv_2404_05754.rusStepMap`,
  `Papers.arxiv_2404_05754.not_continuous_rusStepMap`,
  `Papers.arxiv_2404_05754.contractingWith_rusStepMap_iterate_two`: Rus's piecewise constant
  example `Tx = 0` (`x ≤ 2`), `Tx = -1/3` (`x > 2`), which is discontinuous (hence not a
  contraction) while `T^[2]` is a `0`-contraction (Example 2, `main.tex:441-443`).

## Source correspondence

* Example 1 (`main.tex:378-409`): `maligrandaNorm`, `isQuasiNormFun_maligrandaNorm`,
  `not_isQuasiNormFun_one_maligrandaNorm`, `reflectionPlane`, `reflectionPlane_isometry`,
  `isEnrichedContraction_reflectionPlane`, `fixedPoints_reflectionPlane`.
* Example 2 (`main.tex:441-443`): `rusStepMap`, `not_continuous_rusStepMap`,
  `not_contractingWith_rusStepMap`, `contractingWith_rusStepMap_iterate_two`,
  `fixedPoints_rusStepMap`.

## Formalization Notes

* At `main.tex:391`, Example 1 states `E = [1/2, 2]^2` and `T : E → E` given by
  `T(x, y) = (1 - x, 1 - y)`, which does not map `E` into `E` since `T(2, 2) = (-1, -1) ∉ E`.
  Here `reflectionPlane` is analyzed on all of `ℝ × ℝ` (and shown to preserve the symmetric unit
  square `[0, 1]^2` in `mapsTo_unitSquare_reflectionPlane`); `Counterexamples.lean` records the
  boundary counterexample on `[1/2, 2]^2`.
-/

public section

open Filter Function Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2404_05754

/-! ### Example 1: Maligranda's Quasi-Norm `‖·‖_{a,p}` and Reflection Map -/

section MaligrandaExample

/-- Auxiliary `ℓ^p` norm on `ℝ × ℝ` for `1 ≤ p ≤ ∞` (`p : ℝ≥0∞`), equal to `max |x.1| |x.2|`
when `p = ⊤` and `(|x.1|^p.toReal + |x.2|^p.toReal)^(1/p.toReal)` otherwise. -/
@[expose] noncomputable def lpPairNorm (p : ℝ≥0∞) (x : ℝ × ℝ) : ℝ :=
  if p = ⊤ then max |x.1| |x.2| else (|x.1| ^ p.toReal + |x.2| ^ p.toReal) ^ (1 / p.toReal)

theorem lpPairNorm_def (p : ℝ≥0∞) (x : ℝ × ℝ) :
    lpPairNorm p x =
      if p = ⊤ then max |x.1| |x.2| else (|x.1| ^ p.toReal + |x.2| ^ p.toReal) ^ (1 / p.toReal) :=
  rfl

@[simp, grind =]
theorem lpPairNorm_top (x : ℝ × ℝ) : lpPairNorm ⊤ x = max |x.1| |x.2| := by
  simp [lpPairNorm_def]

theorem lpPairNorm_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (x : ℝ × ℝ) :
    lpPairNorm p x = (|x.1| ^ p.toReal + |x.2| ^ p.toReal) ^ (1 / p.toReal) := by
  simp [lpPairNorm_def, hp]

theorem lpPairNorm_ofReal {r : ℝ} (hr : 0 ≤ r) (x : ℝ × ℝ) :
    lpPairNorm (ENNReal.ofReal r) x = (|x.1| ^ r + |x.2| ^ r) ^ (1 / r) := by
  rw [lpPairNorm_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr]

lemma lpPairNorm_nonneg (p : ℝ≥0∞) (x : ℝ × ℝ) : 0 ≤ lpPairNorm p x := by
  by_cases hp : p = ⊤
  · subst hp; rw [lpPairNorm_top]; exact le_max_of_le_left (abs_nonneg _)
  · rw [lpPairNorm_ne_top hp]
    exact Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) _

lemma lpPairNorm_of_snd_eq_zero {p : ℝ≥0∞} (hp : 1 ≤ p) {x : ℝ × ℝ} (hx : x.2 = 0) :
    lpPairNorm p x = |x.1| := by
  by_cases hp_top : p = ⊤
  · subst hp_top; simp [lpPairNorm_top, hx]
  · have hp0 : p.toReal ≠ 0 := by
      have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      linarith
    rw [lpPairNorm_ne_top hp_top, hx, abs_zero, Real.zero_rpow hp0, add_zero,
      ← Real.rpow_mul (abs_nonneg x.1), mul_one_div_cancel hp0, Real.rpow_one]

lemma lpPairNorm_of_fst_eq_zero {p : ℝ≥0∞} (hp : 1 ≤ p) {x : ℝ × ℝ} (hx : x.1 = 0) :
    lpPairNorm p x = |x.2| := by
  by_cases hp_top : p = ⊤
  · subst hp_top; simp [lpPairNorm_top, hx]
  · have hp0 : p.toReal ≠ 0 := by
      have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      linarith
    rw [lpPairNorm_ne_top hp_top, hx, abs_zero, Real.zero_rpow hp0, zero_add,
      ← Real.rpow_mul (abs_nonneg x.2), mul_one_div_cancel hp0, Real.rpow_one]

lemma lpPairNorm_smul {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) (x : ℝ × ℝ) :
    lpPairNorm p (c • x) = |c| * lpPairNorm p x := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    simp only [lpPairNorm_top, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
    exact (mul_max_of_nonneg _ _ (abs_nonneg c)).symm
  · have hp0 : p.toReal ≠ 0 := by
      have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      linarith
    rw [lpPairNorm_ne_top hp_top, lpPairNorm_ne_top hp_top]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
      Real.mul_rpow (abs_nonneg c) (abs_nonneg _), ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p.toReal)
        (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)),
      ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp0, Real.rpow_one]

lemma lpPairNorm_eq_piLp {p : ℝ≥0∞} (hp : 1 ≤ p) (x : ℝ × ℝ) :
    lpPairNorm p x =
      @Norm.norm (PiLp p (fun _ : Fin 2 ↦ ℝ))
        (PiLp.instNorm p (fun _ : Fin 2 ↦ ℝ))
        (WithLp.toLp p ![x.1, x.2]) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [lpPairNorm_top, PiLp.norm_eq_ciSup]
    refine le_antisymm (max_le ?_ ?_) (ciSup_le fun i ↦ ?_)
    · simpa [Real.norm_eq_abs] using
        le_ciSup (f := fun i : Fin 2 ↦ ‖(WithLp.toLp ⊤ ![x.1, x.2]) i‖)
          (Finite.bddAbove_range _) 0
    · simpa [Real.norm_eq_abs] using
        le_ciSup (f := fun i : Fin 2 ↦ ‖(WithLp.toLp ⊤ ![x.1, x.2]) i‖)
          (Finite.bddAbove_range _) 1
    · fin_cases i <;> simp [Real.norm_eq_abs]
  · have hp_pos : 0 < p.toReal := by
      have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      linarith
    rw [lpPairNorm_ne_top hp_top, PiLp.norm_eq_sum hp_pos]
    simp [Fin.sum_univ_two, Real.norm_eq_abs]

lemma lpPairNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (x y : ℝ × ℝ) :
    lpPairNorm p (x + y) ≤ lpPairNorm p x + lpPairNorm p y := by
  have hfact : Fact (1 ≤ p) := ⟨hp⟩
  rw [lpPairNorm_eq_piLp hp (x + y), lpPairNorm_eq_piLp hp x, lpPairNorm_eq_piLp hp y]
  have hvec : WithLp.toLp p ![(x + y).1, (x + y).2] =
      WithLp.toLp p ![x.1, x.2] + WithLp.toLp p ![y.1, y.2] := by
    ext i; fin_cases i <;> rfl
  rw [hvec]
  let ngrp := PiLp.normedAddCommGroup p (fun _ : Fin 2 ↦ ℝ)
  exact @norm_add_le (PiLp p (fun _ : Fin 2 ↦ ℝ))
    ngrp.toSeminormedAddCommGroup.toSeminormedAddGroup _ _

lemma fst_abs_le_lpPairNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (x : ℝ × ℝ) : |x.1| ≤ lpPairNorm p x := by
  by_cases hp_top : p = ⊤
  · subst hp_top; rw [lpPairNorm_top]; exact le_max_left _ _
  · have hp_pos : 0 < p.toReal := by
      have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      linarith
    rw [lpPairNorm_ne_top hp_top]
    calc |x.1|
        = (|x.1| ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (|x.1| ^ p.toReal + |x.2| ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
              (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)

/-- Maligranda's quasi-norm functional `‖(x₁, x₂)‖_{a,p}` on `ℝ × ℝ` for `1 ≤ p ≤ ∞`
(Example 1, `main.tex:379-386`): equals `a * |x₁|` when `x₂ = 0` and `‖(x₁, x₂)‖_p`
(`lpPairNorm p x`) when `x₂ ≠ 0`. -/
@[expose] noncomputable def maligrandaNorm (a : ℝ) (p : ℝ≥0∞) (x : ℝ × ℝ) : ℝ :=
  if x.2 = 0 then a * |x.1| else lpPairNorm p x

theorem maligrandaNorm_def (a : ℝ) (p : ℝ≥0∞) (x : ℝ × ℝ) :
    maligrandaNorm a p x = if x.2 = 0 then a * |x.1| else lpPairNorm p x := rfl

@[simp, grind =]
theorem maligrandaNorm_of_snd_eq_zero (a : ℝ) (p : ℝ≥0∞) {x : ℝ × ℝ} (hx : x.2 = 0) :
    maligrandaNorm a p x = a * |x.1| := by
  simp [maligrandaNorm_def, hx]

@[simp, grind =]
theorem maligrandaNorm_of_snd_ne_zero (a : ℝ) (p : ℝ≥0∞) {x : ℝ × ℝ} (hx : x.2 ≠ 0) :
    maligrandaNorm a p x = lpPairNorm p x := by
  simp [maligrandaNorm_def, hx]

theorem maligrandaNorm_top (a : ℝ) (x : ℝ × ℝ) :
    maligrandaNorm a ⊤ x = if x.2 = 0 then a * |x.1| else max |x.1| |x.2| := by
  simp [maligrandaNorm_def]

theorem maligrandaNorm_ofReal (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ × ℝ) :
    maligrandaNorm a (ENNReal.ofReal r) x =
      if x.2 = 0 then a * |x.1| else (|x.1| ^ r + |x.2| ^ r) ^ (1 / r) := by
  simp [maligrandaNorm_def, lpPairNorm_ofReal hr]

lemma min_one_mul_lpPairNorm_le_maligrandaNorm (a : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (x : ℝ × ℝ) :
    min 1 a * lpPairNorm p x ≤ maligrandaNorm a p x := by
  by_cases hx : x.2 = 0
  · rw [maligrandaNorm_of_snd_eq_zero a p hx, lpPairNorm_of_snd_eq_zero hp hx]
    exact mul_le_mul_of_nonneg_right (min_le_right 1 a) (abs_nonneg x.1)
  · rw [maligrandaNorm_of_snd_ne_zero a p hx]
    exact mul_le_of_le_one_left (lpPairNorm_nonneg p x) (min_le_left 1 a)

lemma maligrandaNorm_le_max_one_mul_lpPairNorm (a : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (x : ℝ × ℝ) :
    maligrandaNorm a p x ≤ max 1 a * lpPairNorm p x := by
  by_cases hx : x.2 = 0
  · rw [maligrandaNorm_of_snd_eq_zero a p hx, lpPairNorm_of_snd_eq_zero hp hx]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 a) (abs_nonneg x.1)
  · rw [maligrandaNorm_of_snd_ne_zero a p hx]
    exact le_mul_of_one_le_left (lpPairNorm_nonneg p x) (le_max_left 1 a)

lemma div_max_min_eq_max_inv {a : ℝ} (ha : 0 < a) : max 1 a / min 1 a = max a a⁻¹ := by
  rcases le_total a 1 with ha1 | ha1
  · have hinv : a ≤ a⁻¹ := ha1.trans ((one_le_inv₀ ha).mpr ha1)
    rw [max_eq_left ha1, min_eq_right ha1, one_div, max_eq_right hinv]
  · rw [max_eq_right ha1, min_eq_left ha1, div_one,
      max_eq_left ((inv_le_one_of_one_le₀ ha1).trans ha1)]

/-- **Example 1 (quasi-norm property)** (`main.tex:387-390`): for every
`1 ≤ p ≤ ∞` (`p : ℝ≥0∞`) and `0 < a`, `maligrandaNorm a p` is a quasi-norm on `ℝ × ℝ` with
quasi-triangle constant `C = max a a⁻¹`. -/
theorem isQuasiNormFun_maligrandaNorm {a : ℝ} {p : ℝ≥0∞} (ha : 0 < a) (hp : 1 ≤ p) :
    NormedSpace.IsQuasiNormFun ℝ (max a a⁻¹) (maligrandaNorm a p) := by
  have hC : 1 ≤ max a a⁻¹ := by
    rcases le_total a 1 with ha1 | ha1
    · exact (one_le_inv₀ ha).mpr ha1 |>.trans (le_max_right a a⁻¹)
    · exact ha1.trans (le_max_left a a⁻¹)
  have hmin_pos : 0 < min 1 a := lt_min zero_lt_one ha
  refine ⟨hC, fun x ↦ ?_, fun x ↦ ?_, fun c x ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hx : x.2 = 0
    · rw [maligrandaNorm_of_snd_eq_zero a p hx]; exact mul_nonneg ha.le (abs_nonneg _)
    · rw [maligrandaNorm_of_snd_ne_zero a p hx]; exact lpPairNorm_nonneg p x
  · refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have hlp0 : lpPairNorm p x = 0 := by
      have hle := (min_one_mul_lpPairNorm_le_maligrandaNorm a hp x).trans_eq h
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hmin_pos) (lpPairNorm_nonneg p x)
    have hfact : Fact (1 ≤ p) := ⟨hp⟩
    let ngrp := PiLp.normedAddCommGroup p (fun _ : Fin 2 ↦ ℝ)
    rw [lpPairNorm_eq_piLp hp x] at hlp0
    have hv0 : WithLp.toLp p ![x.1, x.2] = 0 :=
      (@norm_eq_zero _ ngrp.toNormedAddGroup _).mp hlp0
    have hx1 : x.1 = 0 := congrArg (fun v : PiLp p (fun _ : Fin 2 ↦ ℝ) ↦ v 0) hv0
    have hx2 : x.2 = 0 := congrArg (fun v : PiLp p (fun _ : Fin 2 ↦ ℝ) ↦ v 1) hv0
    exact Prod.ext hx1 hx2
  · rw [Real.norm_eq_abs]
    by_cases hx : x.2 = 0
    · have hcx : (c • x).2 = 0 := by simp [hx]
      rw [maligrandaNorm_of_snd_eq_zero a p hcx, maligrandaNorm_of_snd_eq_zero a p hx,
        Prod.smul_fst, smul_eq_mul, abs_mul]
      ring
    · by_cases hc : c = 0
      · subst hc; simp
      · have hcx : (c • x).2 ≠ 0 := by simp [hc, hx]
        rw [maligrandaNorm_of_snd_ne_zero a p hcx, maligrandaNorm_of_snd_ne_zero a p hx,
          lpPairNorm_smul hp c x]
  · calc maligrandaNorm a p (x + y)
        ≤ max 1 a * lpPairNorm p (x + y) := maligrandaNorm_le_max_one_mul_lpPairNorm a hp (x + y)
      _ ≤ max 1 a * (lpPairNorm p x + lpPairNorm p y) :=
          mul_le_mul_of_nonneg_left (lpPairNorm_add_le hp x y) (le_max_of_le_left zero_le_one)
      _ = (max 1 a / min 1 a) * (min 1 a * lpPairNorm p x + min 1 a * lpPairNorm p y) := by
          field_simp [hmin_pos.ne']
      _ ≤ max a a⁻¹ * (maligrandaNorm a p x + maligrandaNorm a p y) := by
          rw [div_max_min_eq_max_inv ha]
          exact mul_le_mul_of_nonneg_left (add_le_add
            (min_one_mul_lpPairNorm_le_maligrandaNorm a hp x)
            (min_one_mul_lpPairNorm_le_maligrandaNorm a hp y)) (le_max_of_le_left ha.le)

/-- Separating witness (Example 1, `main.tex:387-390`): for every `1 ≤ p ≤ ∞` (`p : ℝ≥0∞`)
and `a ≠ 1`, `maligrandaNorm a p` is not a norm (`C = 1` fails). -/
theorem not_isQuasiNormFun_one_maligrandaNorm {a : ℝ} {p : ℝ≥0∞} (hne : a ≠ 1) (hp : 1 ≤ p) :
    ¬ NormedSpace.IsQuasiNormFun ℝ 1 (maligrandaNorm a p) := by
  intro h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set eps : ℝ := (1 - a) / 2
    have heps : 0 < eps := by simp only [eps]; linarith
    have htri := h.add_le ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), eps)
    have hsum : ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), eps) = ((1 : ℝ), eps) := by ext <;> norm_num
    have h0eps : maligrandaNorm a p ((0 : ℝ), eps) = eps := by
      rw [maligrandaNorm_of_snd_ne_zero a p heps.ne', lpPairNorm_of_fst_eq_zero hp rfl,
        abs_of_pos heps]
    rw [hsum, maligrandaNorm_of_snd_ne_zero a p heps.ne',
      maligrandaNorm_of_snd_eq_zero a p rfl, h0eps] at htri
    have h1 : (1 : ℝ) ≤ lpPairNorm p ((1 : ℝ), eps) := by
      simpa using fst_abs_le_lpPairNorm hp ((1 : ℝ), eps)
    simp only [abs_one, mul_one, one_mul, eps] at htri
    linarith
  · set eps : ℝ := (a - 1) / 2
    have heps : 0 < eps := by simp only [eps]; linarith
    have htri := h.add_le ((1 : ℝ), eps) ((1 : ℝ), -eps)
    have hsum : ((1 : ℝ), eps) + ((1 : ℝ), -eps) = ((2 : ℝ), (0 : ℝ)) := by
      ext <;> simp; ring
    rw [hsum, maligrandaNorm_of_snd_eq_zero a p rfl,
      maligrandaNorm_of_snd_ne_zero a p heps.ne',
      maligrandaNorm_of_snd_ne_zero a p (neg_ne_zero.mpr heps.ne')] at htri
    have hpos : lpPairNorm p ((1 : ℝ), eps) ≤ 1 + eps := by
      have hdec : ((1 : ℝ), eps) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), eps) := by ext <;> norm_num
      rw [hdec]
      calc lpPairNorm p (((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), eps))
          ≤ lpPairNorm p ((1 : ℝ), (0 : ℝ)) + lpPairNorm p ((0 : ℝ), eps) :=
              lpPairNorm_add_le hp _ _
        _ = 1 + eps := by
              rw [lpPairNorm_of_snd_eq_zero hp rfl, lpPairNorm_of_fst_eq_zero hp rfl,
                abs_one, abs_of_pos heps]
    have hneg : lpPairNorm p ((1 : ℝ), -eps) ≤ 1 + eps := by
      have hdec : ((1 : ℝ), -eps) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), -eps) := by ext <;> norm_num
      rw [hdec]
      calc lpPairNorm p (((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), -eps))
          ≤ lpPairNorm p ((1 : ℝ), (0 : ℝ)) + lpPairNorm p ((0 : ℝ), -eps) :=
              lpPairNorm_add_le hp _ _
        _ = 1 + eps := by
              rw [lpPairNorm_of_snd_eq_zero hp rfl, lpPairNorm_of_fst_eq_zero hp rfl,
                abs_one, abs_neg, abs_of_pos heps]
    simp only [abs_of_pos (by norm_num : (0 : ℝ) < 2), one_mul] at htri
    simp only [eps] at hpos hneg
    linarith

/-- The planar reflection `T(x, y) = (1 - x, 1 - y)` from Example 1 (`main.tex:391`). -/
@[expose] def reflectionPlane (u : ℝ × ℝ) : ℝ × ℝ := (1 - u.1, 1 - u.2)

theorem reflectionPlane_def : reflectionPlane = fun u : ℝ × ℝ ↦ (1 - u.1, 1 - u.2) := rfl

@[simp, grind =]
theorem reflectionPlane_apply (u : ℝ × ℝ) : reflectionPlane u = (1 - u.1, 1 - u.2) := rfl

/-- `reflectionPlane` maps the symmetric square `[0, 1]^2` into itself. -/
theorem mapsTo_unitSquare_reflectionPlane :
    Set.MapsTo reflectionPlane (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rintro ⟨x, y⟩ hmem
  simp only [reflectionPlane_apply, Set.mem_prod, Set.mem_Icc] at hmem ⊢
  refine ⟨⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩,
    ⟨by linarith [hmem.2.2], by linarith [hmem.2.1]⟩⟩

/-- `reflectionPlane` is an isometry with respect to `maligrandaNorm a p` (`main.tex:393`). -/
theorem reflectionPlane_isometry {a : ℝ} {p : ℝ≥0∞} (ha : 0 < a) (hp : 1 ≤ p) (u v : ℝ × ℝ) :
    maligrandaNorm a p (reflectionPlane u - reflectionPlane v) = maligrandaNorm a p (u - v) := by
  have hdiff : reflectionPlane u - reflectionPlane v = (-1 : ℝ) • (u - v) := by
    ext <;> simp [reflectionPlane]
  rw [hdiff, (isQuasiNormFun_maligrandaNorm ha hp).smul (-1 : ℝ) (u - v),
    Real.norm_eq_abs, abs_neg, abs_one, one_mul]

/-- `reflectionPlane` is not a `c`-contraction with respect to `maligrandaNorm a p` for any
`c < 1` (`main.tex:393`). -/
theorem not_contracting_reflectionPlane {a c : ℝ} {p : ℝ≥0∞} (ha : 0 < a) (hp : 1 ≤ p)
    (hc : c < 1) :
    ¬ ∀ u v : ℝ × ℝ,
      maligrandaNorm a p (reflectionPlane u - reflectionPlane v) ≤
        c * maligrandaNorm a p (u - v) := by
  intro h
  have h1 := h ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ))
  rw [reflectionPlane_isometry ha hp] at h1
  have hsub : ((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (0 : ℝ)) = ((1 : ℝ), (0 : ℝ)) := by ext <;> norm_num
  rw [hsub, maligrandaNorm_of_snd_eq_zero a p rfl, abs_one, mul_one] at h1
  nlinarith

/-- **Example 1 (enriched contractivity)** (`main.tex:395-404`): for every
`b ∈ (0, 1)`, `reflectionPlane` is a `(b, 1 - b)`-enriched contraction with respect to
`maligrandaNorm a p`. -/
theorem isEnrichedContraction_reflectionPlane {a b : ℝ} {p : ℝ≥0∞} (ha : 0 < a) (hp : 1 ≤ p)
    (hb0 : 0 < b) (hb1 : b < 1) :
    0 ≤ b ∧ 0 ≤ 1 - b ∧ 1 - b < b + 1 ∧
      ∀ u v : ℝ × ℝ,
        maligrandaNorm a p (b • (u - v) + reflectionPlane u - reflectionPlane v) ≤
          (1 - b) * maligrandaNorm a p (u - v) := by
  refine ⟨hb0.le, by linarith, by linarith, fun u v ↦ ?_⟩
  have hid : b • (u - v) + reflectionPlane u - reflectionPlane v = (b - 1) • (u - v) := by
    ext <;> simp [reflectionPlane] <;> ring
  rw [hid, (isQuasiNormFun_maligrandaNorm ha hp).smul (b - 1) (u - v),
    Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]

/-- The unique fixed point of `reflectionPlane` is `(1/2, 1/2)` (`main.tex:408`). -/
theorem fixedPoints_reflectionPlane :
    Function.fixedPoints reflectionPlane = {((1 / 2 : ℝ), (1 / 2 : ℝ))} := by
  ext ⟨x, y⟩
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, reflectionPlane_apply,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; norm_num

end MaligrandaExample

/-! ### Example 2: Piecewise Constant Map with Contractive Second Iterate -/

section RusExample

/-- Rus's piecewise constant mapping `Tx = 0` for `x ≤ 2` and `Tx = -1/3` for `x > 2`
(Example 2, `main.tex:441-443`; Rus 2001, Examples 1.3.1). -/
@[expose] noncomputable def rusStepMap (x : ℝ) : ℝ :=
  if x ≤ 2 then 0 else -1 / 3

theorem rusStepMap_def : rusStepMap = fun x : ℝ ↦ if x ≤ 2 then 0 else -1 / 3 := rfl

@[simp, grind =]
theorem rusStepMap_apply (x : ℝ) : rusStepMap x = if x ≤ 2 then 0 else -1 / 3 := rfl

lemma rusStepMap_of_le_two {x : ℝ} (hx : x ≤ 2) : rusStepMap x = 0 := by
  simp [rusStepMap_def, hx]

lemma rusStepMap_of_two_lt {x : ℝ} (hx : 2 < x) : rusStepMap x = -1 / 3 := by
  simp [rusStepMap_def, not_le.mpr hx]

/-- `rusStepMap` is discontinuous at `x = 2` (`main.tex:442`). -/
theorem not_continuous_rusStepMap : ¬ Continuous rusStepMap := by
  refine not_continuous_of_right_seq_eq (x₀ := 2) (y := -1 / 3) (fun n ↦ ?_) ?_
  · apply rusStepMap_of_two_lt
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · rw [rusStepMap_of_le_two le_rfl]
    norm_num

/-- `rusStepMap` is not a contraction on `ℝ` (`main.tex:442`). -/
theorem not_contractingWith_rusStepMap (c : ℝ≥0) : ¬ ContractingWith c rusStepMap :=
  fun h ↦ not_continuous_rusStepMap h.2.continuous

/-- The second iterate `rusStepMap^[2]` is identically `0` (`main.tex:443`). -/
theorem rusStepMap_iterate_two : rusStepMap^[2] = fun _ : ℝ ↦ (0 : ℝ) := by
  ext x
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rcases le_or_gt x 2 with hx | hx
  · rw [rusStepMap_of_le_two hx, rusStepMap_of_le_two (by norm_num)]
  · rw [rusStepMap_of_two_lt hx, rusStepMap_of_le_two (by norm_num)]

/-- `rusStepMap^[2]` is a `0`-contraction on `ℝ` (`main.tex:443`). -/
theorem contractingWith_rusStepMap_iterate_two : ContractingWith 0 (rusStepMap^[2]) := by
  rw [rusStepMap_iterate_two]
  refine ⟨zero_lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp

/-- The unique fixed point of `rusStepMap` is `0`. -/
theorem fixedPoints_rusStepMap : Function.fixedPoints rusStepMap = {(0 : ℝ)} := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, rusStepMap_apply,
    Set.mem_singleton_iff]
  split_ifs with hx
  · exact eq_comm
  · constructor
    · intro h; linarith
    · rintro rfl; exfalso; linarith

end RusExample

end Papers.arxiv_2404_05754
