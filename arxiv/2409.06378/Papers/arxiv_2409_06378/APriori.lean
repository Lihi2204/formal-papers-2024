module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Haruyama, Takiko Sasaki, Hiroyuki
   Takamura, "Note on the existence of classical solutions of derivative semilinear models for
   one dimensional wave equation", arXiv:2409.06378, https://arxiv.org/abs/2409.06378. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06378.Operators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Strip Supremum Norm, A Priori Duhamel Estimates, and Picard Iteration

This module formalizes the strip supremum norm on `ℝ × [0, T]`, pointwise and `L^\infty` bounds
for the derivative Duhamel operators `L'` and `\overline{L'}`, Proposition 3.1 (the a priori
estimate for `L'(|w|^p |u|^q)` and `\overline{L'}(|w|^p |u|^q)` under cone support), and the
Picard iteration sequence `{(v_j, w_j)}` together with its spatial derivative system and
propagation of cone support.

## Main declarations

* `Papers.arxiv_2409_06378.stripSupNorm`: supremum norm `sup_{(x, t) ∈ ℝ × [0, T]} |v(x, t)|`,
  with guarded API (`stripSupNorm_nonneg`, `abs_le_stripSupNorm`, `stripSupNorm_le`,
  `stripSupNorm_add_le`, `stripSupNorm_const_mul`, `stripSupNorm_zero`,
  `bddAbove_abs_strip_of_cone_support`).
* `Papers.arxiv_2409_06378.abs_duhamelConjDerivOp_le_duhamelDerivOp`,
  `Papers.arxiv_2409_06378.abs_duhamelDerivOp_le_mul`,
  `Papers.arxiv_2409_06378.abs_duhamelConjDerivOp_le_mul`,
  `Papers.arxiv_2409_06378.stripSupNorm_duhamelDerivOp_le`,
  `Papers.arxiv_2409_06378.stripSupNorm_duhamelConjDerivOp_le`: pointwise and strip supremum
  estimates for `L'` and `\overline{L'}`.
* `Papers.arxiv_2409_06378.apriori_duhamelOp_deriv`: Proposition 3.1 a priori estimate for
  `L'(|w|^p |u|^q)` and `\overline{L'}(|w|^p |u|^q)`.
* `Papers.arxiv_2409_06378.picardV`, `Papers.arxiv_2409_06378.picardW`,
  `Papers.arxiv_2409_06378.contDiff_picardVW`, `Papers.arxiv_2409_06378.partialFst_picardV`,
  `Papers.arxiv_2409_06378.partialFst_picardW`, `Papers.arxiv_2409_06378.coneSupport_picardVW`:
  Picard iteration sequence, `C^1` regularity, differentiated system, and cone support
  preservation.

## Source correspondence

* `main.tex` (Section 3, `arXiv:2409.06378`):
  * `\label{v_j,w_j}`: `picardV`, `picardW`.
  * `\label{v_j_x,w_j_x}`: `partialFst_picardV`, `partialFst_picardW`.
  * `\label{prop:apriori}`: `apriori_duhamelOp_deriv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_06378

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. Supremum norm on the strip `ℝ × [0, T]` -/

/-- Supremum norm `‖v‖ = sup_{(x, t) ∈ ℝ × [0, T]} |v(x, t)|` on the time strip `ℝ × [0, T]`.
Takes the default value `0` when the strip is empty (`T < 0`) or `|v|` is unbounded above. -/
@[expose] def stripSupNorm (T : ℝ) (v : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |v p|) '' (Set.univ ×ˢ Set.Icc 0 T))

/-- Definitional unfolding of `stripSupNorm`. -/
theorem stripSupNorm_def (T : ℝ) (v : ℝ × ℝ → ℝ) :
    stripSupNorm T v = sSup ((fun p : ℝ × ℝ ↦ |v p|) '' (Set.univ ×ˢ Set.Icc 0 T)) :=
  rfl

/-- Nonnegativity of `stripSupNorm T v` when `0 ≤ T`. -/
theorem stripSupNorm_nonneg {T : ℝ} (hT : 0 ≤ T) (v : ℝ × ℝ → ℝ) :
    0 ≤ stripSupNorm T v := by
  rw [stripSupNorm_def]
  by_cases hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |v p|) '' (Set.univ ×ˢ Set.Icc 0 T))
  · exact (abs_nonneg _).trans
      (le_csSup hbdd ⟨(0, 0), ⟨trivial, ⟨le_rfl, hT⟩⟩, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise bound `|v(x, t)| ≤ stripSupNorm T v` for `(x, t) ∈ ℝ × [0, T]` when `|v|` is
bounded above on the strip. -/
theorem abs_le_stripSupNorm {T : ℝ} {v : ℝ × ℝ → ℝ}
    (hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |v p|) '' (Set.univ ×ˢ Set.Icc 0 T)))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |v (x, t)| ≤ stripSupNorm T v :=
  le_csSup hbdd ⟨(x, t), ⟨trivial, ht⟩, rfl⟩

/-- Upper bound `stripSupNorm T v ≤ M` from a uniform pointwise bound on `ℝ × [0, T]` (`0 ≤ T`). -/
theorem stripSupNorm_le {T M : ℝ} (hT : 0 ≤ T) {v : ℝ × ℝ → ℝ}
    (hv : ∀ x t : ℝ, t ∈ Set.Icc 0 T → |v (x, t)| ≤ M) :
    stripSupNorm T v ≤ M := by
  rw [stripSupNorm_def]
  refine csSup_le ⟨|v (0, 0)|, ⟨(0, 0), ⟨trivial, ⟨le_rfl, hT⟩⟩, rfl⟩⟩ ?_
  rintro y ⟨p, hp, rfl⟩
  exact hv p.1 p.2 hp.2

/-- Triangle inequality for `stripSupNorm` on bounded-above functions (`0 ≤ T`). -/
theorem stripSupNorm_add_le {T : ℝ} (hT : 0 ≤ T) {v w : ℝ × ℝ → ℝ}
    (hv : BddAbove ((fun p : ℝ × ℝ ↦ |v p|) '' (Set.univ ×ˢ Set.Icc 0 T)))
    (hw : BddAbove ((fun p : ℝ × ℝ ↦ |w p|) '' (Set.univ ×ˢ Set.Icc 0 T))) :
    stripSupNorm T (fun p ↦ v p + w p) ≤ stripSupNorm T v + stripSupNorm T w :=
  stripSupNorm_le hT fun x _ ht ↦
    (abs_add_le _ _).trans (add_le_add (abs_le_stripSupNorm hv x ht) (abs_le_stripSupNorm hw x ht))

/-- Positive homogeneity `stripSupNorm T (c * v) = |c| * stripSupNorm T v` for `0 ≤ T`. -/
theorem stripSupNorm_const_mul {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (v : ℝ × ℝ → ℝ) :
    stripSupNorm T (fun p ↦ c * v p) = |c| * stripSupNorm T v := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, abs_zero]
    exact le_antisymm (stripSupNorm_le hT fun _ _ _ ↦ by simp) (stripSupNorm_nonneg hT _)
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    by_cases hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |v p|) '' (Set.univ ×ˢ Set.Icc 0 T))
    · have hbdd_c :
          BddAbove ((fun p : ℝ × ℝ ↦ |c * v p|) '' (Set.univ ×ˢ Set.Icc 0 T)) := by
        refine ⟨|c| * stripSupNorm T v, ?_⟩
        rintro y ⟨p, hp, rfl⟩
        dsimp only; rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_stripSupNorm hbdd p.1 hp.2) hc_pos.le
      refine le_antisymm ?_ ?_
      · refine stripSupNorm_le hT fun x t ht ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_stripSupNorm hbdd x ht) hc_pos.le
      · have hinv : stripSupNorm T v ≤ |c⁻¹| * stripSupNorm T (fun p ↦ c * v p) := by
          refine stripSupNorm_le hT fun x t ht ↦ ?_
          calc |v (x, t)| = |c⁻¹ * (c * v (x, t))| := by
                rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            _ = |c⁻¹| * |c * v (x, t)| := abs_mul _ _
            _ ≤ |c⁻¹| * stripSupNorm T (fun p ↦ c * v p) :=
                mul_le_mul_of_nonneg_left (abs_le_stripSupNorm hbdd_c x ht) (abs_nonneg _)
        calc |c| * stripSupNorm T v
            ≤ |c| * (|c⁻¹| * stripSupNorm T (fun p ↦ c * v p)) :=
              mul_le_mul_of_nonneg_left hinv hc_pos.le
          _ = stripSupNorm T (fun p ↦ c * v p) := by
              rw [← mul_assoc, ← abs_mul, mul_inv_cancel₀ hc, abs_one, one_mul]
    · have hnbdd_c :
          ¬ BddAbove ((fun p : ℝ × ℝ ↦ |c * v p|) '' (Set.univ ×ˢ Set.Icc 0 T)) := by
        rintro ⟨M, hM⟩
        apply hbdd
        refine ⟨|c|⁻¹ * M, ?_⟩
        rintro y ⟨p, hp, rfl⟩
        have hle : |c * v p| ≤ M := hM ⟨p, hp, rfl⟩
        rw [abs_mul] at hle
        calc |v p| = |c|⁻¹ * (|c| * |v p|) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
          _ ≤ |c|⁻¹ * M := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)
      rw [stripSupNorm_def, stripSupNorm_def, Real.sSup_of_not_bddAbove hbdd,
        Real.sSup_of_not_bddAbove hnbdd_c, mul_zero]

/-- The strip supremum norm of the zero function vanishes for `0 ≤ T`. -/
theorem stripSupNorm_zero {T : ℝ} (hT : 0 ≤ T) : stripSupNorm T 0 = 0 :=
  le_antisymm (stripSupNorm_le hT fun _ _ _ ↦ by simp) (stripSupNorm_nonneg hT 0)

/-- Any continuous function `v : ℝ × ℝ → ℝ` supported inside the forward light cone
`{(x, t) : |x| ≤ t + R}` on `ℝ × [0, T]` has `|v|` bounded above on `ℝ × [0, T]`. -/
theorem bddAbove_abs_strip_of_cone_support {T R : ℝ} {v : ℝ × ℝ → ℝ}
    (hv : Continuous v) (hsupp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → v (x, t) = 0) :
    BddAbove ((fun p : ℝ × ℝ ↦ |v p|) '' (Set.univ ×ˢ Set.Icc 0 T)) := by
  let K : Set (ℝ × ℝ) := Set.Icc (-|T| - |R| - 1) (|T| + |R| + 1) ×ˢ Set.Icc 0 T
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).bddAbove_image
    hv.abs.continuousOn
  refine ⟨max M 0, ?_⟩
  rintro y ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
  dsimp only
  by_cases hx : x ∈ Set.Icc (-|T| - |R| - 1) (|T| + |R| + 1)
  · exact (hM ⟨(x, t), ⟨hx, ht⟩, rfl⟩).trans (le_max_left M 0)
  · have habs : |T| + |R| + 1 < |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · linarith [neg_le_abs x]
      · linarith [le_abs_self x]
    have hcone : t + R < |x| := by
      linarith [ht.2.trans (le_abs_self T), le_abs_self R]
    rw [hsupp x t ht hcone, abs_zero]
    exact le_max_right M 0

/-! ### 2. Pointwise and `stripSupNorm` bounds for `L'` and `\overline{L'}` -/

/-- Pointwise dominance `|\overline{L'}(U)(x, t)| ≤ |L'(U)(x, t)|` for continuous `U ≥ 0` and
`0 ≤ t` (Remark 3.2 / Proposition 3.1 proof step). -/
theorem abs_duhamelConjDerivOp_le_duhamelDerivOp {U : ℝ × ℝ → ℝ}
    (hU_cont : Continuous U) (hU : ∀ p : ℝ × ℝ, 0 ≤ U p) {x t : ℝ} (ht : 0 ≤ t) :
    |duhamelConjDerivOp U (x, t)| ≤ |duhamelDerivOp U (x, t)| := by
  rw [duhamelConjDerivOp_def, duhamelDerivOp_def, abs_mul, abs_mul]
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi1 : IntervalIntegrable (fun s ↦ U (x + t - s, s)) volume 0 t :=
    (hU_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_id)).intervalIntegrable
      0 t
  have hi2 : IntervalIntegrable (fun s ↦ U (x - t + s, s)) volume 0 t :=
    (hU_cont.comp ((continuous_const.add continuous_id).prodMk continuous_id)).intervalIntegrable
      0 t
  have hnorm :
      ‖∫ s in (0 : ℝ)..t, (U (x + t - s, s) - U (x - t + s, s))‖ ≤
        ∫ s in (0 : ℝ)..t, (U (x + t - s, s) + U (x - t + s, s)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht
      (Eventually.of_forall fun s _ ↦ ?_) (hi1.add hi2)
    rw [Real.norm_eq_abs]
    calc |U (x + t - s, s) - U (x - t + s, s)|
        ≤ |U (x + t - s, s)| + |U (x - t + s, s)| := abs_sub _ _
      _ = U (x + t - s, s) + U (x - t + s, s) := by
          rw [abs_of_nonneg (hU _), abs_of_nonneg (hU _)]
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, (U (x + t - s, s) + U (x - t + s, s)) :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ add_nonneg (hU _) (hU _)
  rw [← Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hnorm

private lemma abs_half_integral_duhamel_le_mul {U : ℝ × ℝ → ℝ} {T M : ℝ} {x t : ℝ} (σ : ℝ)
    (hσ : |σ| ≤ 1) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hU : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |U (y, s)| ≤ M) :
    |(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (U (x + t - s, s) + σ * U (x - t + s, s))| ≤ T * M := by
  have hM : 0 ≤ M := (abs_nonneg (U (x, 0))).trans (hU x 0 ⟨le_rfl, ht0.trans htT⟩)
  rw [abs_mul, ← Real.norm_eq_abs (∫ s in (0 : ℝ)..t, (U (x + t - s, s) + σ * U (x - t + s, s)))]
  have hnorm :
      ‖∫ s in (0 : ℝ)..t, (U (x + t - s, s) + σ * U (x - t + s, s))‖ ≤ (2 * M) * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le ht0] at hs
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans htT⟩
    rw [Real.norm_eq_abs]
    calc |U (x + t - s, s) + σ * U (x - t + s, s)|
        ≤ |U (x + t - s, s)| + |σ| * |U (x - t + s, s)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ M + 1 * M := add_le_add (hU _ s hs_mem)
          (mul_le_mul hσ (hU _ s hs_mem) (abs_nonneg _) zero_le_one)
      _ = 2 * M := by ring
  have habs_half : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
  rw [habs_half, sub_zero, abs_of_nonneg ht0] at *
  calc (1 / 2 : ℝ) * ‖∫ s in (0 : ℝ)..t, (U (x + t - s, s) + σ * U (x - t + s, s))‖
      ≤ (1 / 2 : ℝ) * (2 * M * t) := mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = t * M := by ring
    _ ≤ T * M := mul_le_mul_of_nonneg_right htT hM

/-- Pointwise bound `|L'(U)(x, t)| ≤ T * M` for `0 ≤ t ≤ T` when `|U| ≤ M` on `ℝ × [0, T]`. -/
theorem abs_duhamelDerivOp_le_mul {U : ℝ × ℝ → ℝ} {T M : ℝ} {x t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hU : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |U (y, s)| ≤ M) :
    |duhamelDerivOp U (x, t)| ≤ T * M := by
  rw [duhamelDerivOp_def]
  dsimp only
  simpa only [one_mul] using abs_half_integral_duhamel_le_mul 1 (by norm_num) ht0 htT hU

/-- Pointwise bound `|\overline{L'}(U)(x, t)| ≤ T * M` for `0 ≤ t ≤ T` when `|U| ≤ M` on
`ℝ × [0, T]`. -/
theorem abs_duhamelConjDerivOp_le_mul {U : ℝ × ℝ → ℝ} {T M : ℝ} {x t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hU : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, |U (y, s)| ≤ M) :
    |duhamelConjDerivOp U (x, t)| ≤ T * M := by
  rw [duhamelConjDerivOp_def]
  dsimp only
  simpa only [neg_one_mul, sub_eq_add_neg] using
    abs_half_integral_duhamel_le_mul (-1) (by norm_num) ht0 htT hU

/-- Strip supremum bound `stripSupNorm T (L'(U)) ≤ T * stripSupNorm T U`. -/
theorem stripSupNorm_duhamelDerivOp_le {T : ℝ} (hT : 0 ≤ T) {U : ℝ × ℝ → ℝ}
    (hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |U p|) '' (Set.univ ×ˢ Set.Icc 0 T))) :
    stripSupNorm T (duhamelDerivOp U) ≤ T * stripSupNorm T U :=
  stripSupNorm_le hT fun _ _ ht ↦
    abs_duhamelDerivOp_le_mul ht.1 ht.2 fun y _ hs ↦ abs_le_stripSupNorm hbdd y hs

/-- Strip supremum bound `stripSupNorm T (\overline{L'}(U)) ≤ T * stripSupNorm T U`. -/
theorem stripSupNorm_duhamelConjDerivOp_le {T : ℝ} (hT : 0 ≤ T) {U : ℝ × ℝ → ℝ}
    (hbdd : BddAbove ((fun p : ℝ × ℝ ↦ |U p|) '' (Set.univ ×ˢ Set.Icc 0 T))) :
    stripSupNorm T (duhamelConjDerivOp U) ≤ T * stripSupNorm T U :=
  stripSupNorm_le hT fun _ _ ht ↦
    abs_duhamelConjDerivOp_le_mul ht.1 ht.2 fun y _ hs ↦ abs_le_stripSupNorm hbdd y hs

/-! ### 3. Proposition 3.1: A priori estimate -/

/-- **Proposition 3.1**: For continuous functions `w, u : ℝ × ℝ → ℝ`
supported inside the forward light cone `|x| ≤ t + R` (`R ≥ 1`) on `ℝ × [0, T]`, and exponents
`p > 1`, `q > 1`, there exists a universal constant `C > 0` (independent of `T, R, p, q, w, u`)
such that
`‖L'(|w|^p |u|^q)‖ ≤ C ‖w‖^p ‖u‖^q (T + R)` and
`‖\overline{L'}(|w|^p |u|^q)‖ ≤ C ‖w‖^p ‖u‖^q (T + R)`. -/
theorem apriori_duhamelOp_deriv :
    ∃ C > 0, ∀ {T R p q : ℝ}, 0 < T → 1 ≤ R → 1 < p → 1 < q →
      ∀ {w u : ℝ × ℝ → ℝ}, Continuous w → Continuous u →
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → w (x, t) = 0) →
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → u (x, t) = 0) →
        stripSupNorm T (duhamelDerivOp (fun z ↦ |w z| ^ p * |u z| ^ q)) ≤
          C * (stripSupNorm T w) ^ p * (stripSupNorm T u) ^ q * (T + R) ∧
        stripSupNorm T (duhamelConjDerivOp (fun z ↦ |w z| ^ p * |u z| ^ q)) ≤
          C * (stripSupNorm T w) ^ p * (stripSupNorm T u) ^ q * (T + R) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro T R p q hT hR hp hq w u hw_cont hu_cont hw_supp hu_supp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hw_bdd := bddAbove_abs_strip_of_cone_support hw_cont hw_supp
  have hu_bdd := bddAbove_abs_strip_of_cone_support hu_cont hu_supp
  let M : ℝ := (stripSupNorm T w) ^ p * (stripSupNorm T u) ^ q
  have hM_nonneg : 0 ≤ M :=
    mul_nonneg (Real.rpow_nonneg (stripSupNorm_nonneg hT.le w) p)
      (Real.rpow_nonneg (stripSupNorm_nonneg hT.le u) q)
  have hU_le : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, abs (|w (y, s)| ^ p * |u (y, s)| ^ q) ≤ M := by
    intro y s hs
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (Real.rpow_nonneg (abs_nonneg _) q))]
    exact mul_le_mul
      (Real.rpow_le_rpow (abs_nonneg _) (abs_le_stripSupNorm hw_bdd y hs) hp_pos.le)
      (Real.rpow_le_rpow (abs_nonneg _) (abs_le_stripSupNorm hu_bdd y hs) hq_pos.le)
      (Real.rpow_nonneg (abs_nonneg _) q)
      (Real.rpow_nonneg (stripSupNorm_nonneg hT.le w) p)
  have hTM_le : T * M ≤ 1 * (stripSupNorm T w) ^ p * (stripSupNorm T u) ^ q * (T + R) := by
    calc T * M ≤ (T + R) * M := mul_le_mul_of_nonneg_right (by linarith) hM_nonneg
      _ = 1 * (stripSupNorm T w) ^ p * (stripSupNorm T u) ^ q * (T + R) := by dsimp [M]; ring
  exact ⟨(stripSupNorm_le hT.le fun _ _ ht ↦
      abs_duhamelDerivOp_le_mul ht.1 ht.2 hU_le).trans hTM_le,
    (stripSupNorm_le hT.le fun _ _ ht ↦
      abs_duhamelConjDerivOp_le_mul ht.1 ht.2 hU_le).trans hTM_le⟩

/-! ### 4. Picard sequence and differentiated system -/

private lemma rpow_sub_one_eq_mul {x p : ℝ} (hx : 0 < x) :
    x ^ (p - 1) = x ^ (p - 2) * x := by
  have : p - 1 = (p - 2) + 1 := by ring
  conv_lhs => rw [this]
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * |r| ^ (p - 2) * r) r := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 r] fun x ↦ (-x) ^ p := by
      filter_upwards [Iio_mem_nhds hr] with x hx; rw [abs_of_neg hx]
    have hd := (Real.hasDerivAt_rpow_const (p := p)
      (Or.inl (neg_ne_zero.mpr hr.ne))).comp r (hasDerivAt_id r).neg
    refine (hd.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [abs_of_neg hr, rpow_sub_one_eq_mul (neg_pos.mpr hr)]
    ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, zero_add, Real.zero_rpow hp_pos.ne', mul_zero, sub_zero, smul_eq_mul]
    have h_eq : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ * |t| ^ p = |t| ^ (p - 1) * (t⁻¹ * |t|) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have : p = (p - 1) + 1 := by ring
      conv_lhs => rw [this]
      rw [Real.rpow_add (abs_pos.mpr ht), Real.rpow_one]; ring
    refine Tendsto.congr' (h_eq.mono fun _ h ↦ h.symm) ?_
    have h_lim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 := (continuous_abs.rpow_const
        fun _ ↦ Or.inr hp1_pos.le).continuousAt (x := 0)
      rw [ContinuousAt, abs_zero, Real.zero_rpow hp1_pos.ne'] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine h_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), inv_mul_cancel₀ (abs_ne_zero.mpr ht),
      mul_one]
  · have h_ev : (fun x : ℝ ↦ |x| ^ p) =ᶠ[𝓝 r] fun x ↦ x ^ p := by
      filter_upwards [Ioi_mem_nhds hr] with x hx; rw [abs_of_pos hx]
    refine ((Real.hasDerivAt_rpow_const (Or.inl hr.ne')).congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [abs_of_pos hr, rpow_sub_one_eq_mul hr]
    ring

private lemma continuous_deriv_abs_rpow {p : ℝ} (hp : 1 < p) :
    Continuous (fun r : ℝ ↦ p * |r| ^ (p - 2) * r) := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hc : Continuous (fun t : ℝ ↦ |p| * |t| ^ (p - 1)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp1_pos.le)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ_pos, fun {t} ht ↦ ?_⟩
    have h1 := hδ ht
    simp only [Real.dist_eq, abs_zero, Real.zero_rpow hp1_pos.ne', mul_zero, sub_zero] at h1 ⊢
    by_cases ht0 : t = 0
    · subst ht0; simpa using hε
    · have heq : |p * |t| ^ (p - 2) * t| = |p| * |t| ^ (p - 1) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          rpow_sub_one_eq_mul (abs_pos.mpr ht0)]
        ring
      rw [heq]
      rwa [abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))] at h1
  · exact ((continuousAt_const.mul
        ((continuous_abs.continuousAt).rpow_const (Or.inl (abs_ne_zero.mpr hr)))).mul
      continuousAt_id)

private lemma contDiff_abs_rpow {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun r : ℝ ↦ |r| ^ p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_abs_rpow hp r).differentiableAt, ?_⟩
  have heq : deriv (fun r : ℝ ↦ |r| ^ p) = fun r ↦ p * |r| ^ (p - 2) * r :=
    funext fun r ↦ (hasDerivAt_abs_rpow hp r).deriv
  rw [heq]
  exact continuous_deriv_abs_rpow hp

private lemma partialFst_abs_rpow_mul_abs_rpow {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {v w : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) (y : ℝ × ℝ) :
    partialFst (fun z ↦ |v z| ^ p * |w z| ^ q) y =
      p * |v y| ^ (p - 2) * v y * partialFst v y * |w y| ^ q +
        q * |w y| ^ (q - 2) * w y * partialFst w y * |v y| ^ p := by
  have hdv_f := (hv.differentiable one_ne_zero y).hasFDerivAt
  have hdw_f := (hw.differentiable one_ne_zero y).hasFDerivAt
  have h1 := (hasDerivAt_abs_rpow hp (v y)).comp y.1
    (hdv_f.hasDerivAt_fst.congr_deriv hdv_f.partialFst_eq.symm)
  have h2 := (hasDerivAt_abs_rpow hq (w y)).comp y.1
    (hdw_f.hasDerivAt_fst.congr_deriv hdw_f.partialFst_eq.symm)
  rw [partialFst_def]
  exact (h1.mul h2).deriv.trans (by dsimp only [Function.comp_apply]; ring)

/-- Auxiliary paired Picard sequence `(v_j, w_j)`. -/
@[expose] def picardPair (p q ε : ℝ) (f g : ℝ → ℝ) : ℕ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)
  | 0 => (fun z ↦ ε * uZeroT f g z, fun z ↦ ε * uZeroX f g z)
  | j + 1 =>
      let prev := picardPair p q ε f g j
      let U : ℝ × ℝ → ℝ := fun y ↦ |prev.1 y| ^ p * |prev.2 y| ^ q
      (fun z ↦ ε * uZeroT f g z + duhamelDerivOp U z,
       fun z ↦ ε * uZeroX f g z + duhamelConjDerivOp U z)

/-- First component `v_j` of the Picard iteration sequence, indexed from `j = 0`
with `v_0 = ε u_t^0` and `v_{j+1} = ε u_t^0 + L'(|v_j|^p |w_j|^q)`. -/
@[expose] def picardV (p q ε : ℝ) (f g : ℝ → ℝ) (j : ℕ) : ℝ × ℝ → ℝ :=
  (picardPair p q ε f g j).1

/-- Second component `w_j` of the Picard iteration sequence, indexed from
`j = 0` with `w_0 = ε u_x^0` and `w_{j+1} = ε u_x^0 + \overline{L'}(|v_j|^p |w_j|^q)`. -/
@[expose] def picardW (p q ε : ℝ) (f g : ℝ → ℝ) (j : ℕ) : ℝ × ℝ → ℝ :=
  (picardPair p q ε f g j).2

/-- Base case `j = 0` of `picardV`. -/
@[simp]
theorem picardV_zero (p q ε : ℝ) (f g : ℝ → ℝ) (z : ℝ × ℝ) :
    picardV p q ε f g 0 z = ε * uZeroT f g z :=
  rfl

/-- Recursive step `j + 1` of `picardV`. -/
@[simp]
theorem picardV_succ (p q ε : ℝ) (f g : ℝ → ℝ) (j : ℕ) (z : ℝ × ℝ) :
    picardV p q ε f g (j + 1) z =
      ε * uZeroT f g z +
        duhamelDerivOp (fun y ↦ |picardV p q ε f g j y| ^ p * |picardW p q ε f g j y| ^ q) z :=
  rfl

/-- Base case `j = 0` of `picardW`. -/
@[simp]
theorem picardW_zero (p q ε : ℝ) (f g : ℝ → ℝ) (z : ℝ × ℝ) :
    picardW p q ε f g 0 z = ε * uZeroX f g z :=
  rfl

/-- Recursive step `j + 1` of `picardW`. -/
@[simp]
theorem picardW_succ (p q ε : ℝ) (f g : ℝ → ℝ) (j : ℕ) (z : ℝ × ℝ) :
    picardW p q ε f g (j + 1) z =
      ε * uZeroX f g z +
        duhamelConjDerivOp
          (fun y ↦ |picardV p q ε f g j y| ^ p * |picardW p q ε f g j y| ^ q) z :=
  rfl

/-- `C^1(ℝ × ℝ)` regularity of every iterate `(v_j, w_j)` for `p, q > 1`, `f ∈ C^2(ℝ)`, and
`g ∈ C^1(ℝ)`. -/
theorem contDiff_picardVW {p q ε : ℝ} (hp : 1 < p) (hq : 1 < q)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (j : ℕ) :
    ContDiff ℝ 1 (picardV p q ε f g j) ∧ ContDiff ℝ 1 (picardW p q ε f g j) := by
  induction j with
  | zero =>
    exact ⟨contDiff_const.mul (contDiff_uZeroT hf hg), contDiff_const.mul (contDiff_uZeroX hf hg)⟩
  | succ j ih =>
    have hU : ContDiff ℝ 1
        (fun y ↦ |picardV p q ε f g j y| ^ p * |picardW p q ε f g j y| ^ q) :=
      ((contDiff_abs_rpow hp).comp ih.1).mul ((contDiff_abs_rpow hq).comp ih.2)
    exact ⟨(contDiff_const.mul (contDiff_uZeroT hf hg)).add (contDiff_duhamelDerivOp hU),
      (contDiff_const.mul (contDiff_uZeroX hf hg)).add (contDiff_duhamelConjDerivOp hU)⟩

private lemma partialFst_const_mul_add_duhamel {ε : ℝ} {F D : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {F₁ D₁ : ℝ}
    (hF : ContDiff ℝ 1 F) (hD : DifferentiableAt ℝ (fun x ↦ D (x, z.2)) z.1)
    (hDF : partialFst F z = F₁) (hDD : partialFst D z = D₁) :
    partialFst (fun q ↦ ε * F q + D q) z = ε * F₁ + D₁ := by
  have hd1 : DifferentiableAt ℝ (fun x ↦ ε * F (x, z.2)) z.1 :=
    ((contDiff_const.mul hF).differentiable one_ne_zero
      z).hasFDerivAt.hasDerivAt_fst.differentiableAt
  rw [partialFst_add hd1 hD]
  simp_rw [← smul_eq_mul]
  rw [partialFst_const_smul, smul_eq_mul, hDF, hDD, smul_eq_mul]

/-- Spatial derivative equation for `v_{j+1}`. -/
theorem partialFst_picardV {p q ε : ℝ} (hp : 1 < p) (hq : 1 < q)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (j : ℕ) (z : ℝ × ℝ) :
    partialFst (picardV p q ε f g (j + 1)) z =
      ε * uZeroTX f g z +
        duhamelDerivOp
          (fun y ↦
            p * |picardV p q ε f g j y| ^ (p - 2) * picardV p q ε f g j y *
              partialFst (picardV p q ε f g j) y * |picardW p q ε f g j y| ^ q +
            q * |picardW p q ε f g j y| ^ (q - 2) * picardW p q ε f g j y *
              partialFst (picardW p q ε f g j) y * |picardV p q ε f g j y| ^ p) z := by
  obtain ⟨hv, hw⟩ := contDiff_picardVW (ε := ε) hp hq hf hg j
  let U : ℝ × ℝ → ℝ := fun y ↦ |picardV p q ε f g j y| ^ p * |picardW p q ε f g j y| ^ q
  have hU : ContDiff ℝ 1 U :=
    ((contDiff_abs_rpow hp).comp hv).mul ((contDiff_abs_rpow hq).comp hw)
  have hfun : picardV p q ε f g (j + 1) = fun q ↦ ε * uZeroT f g q + duhamelDerivOp U q := rfl
  rw [hfun, partialFst_const_mul_add_duhamel (contDiff_uZeroT hf hg)
    (hasDerivAt_duhamelDerivOp_fst hU z).differentiableAt
    (partialFst_uZeroT hf hg z) (partialFst_duhamelDerivOp hU z)]
  congr 2; ext y; exact partialFst_abs_rpow_mul_abs_rpow hp hq hv hw y

/-- Spatial derivative equation for `w_{j+1}`. -/
theorem partialFst_picardW {p q ε : ℝ} (hp : 1 < p) (hq : 1 < q)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (j : ℕ) (z : ℝ × ℝ) :
    partialFst (picardW p q ε f g (j + 1)) z =
      ε * uZeroXX f g z +
        duhamelConjDerivOp
          (fun y ↦
            p * |picardV p q ε f g j y| ^ (p - 2) * picardV p q ε f g j y *
              partialFst (picardV p q ε f g j) y * |picardW p q ε f g j y| ^ q +
            q * |picardW p q ε f g j y| ^ (q - 2) * picardW p q ε f g j y *
              partialFst (picardW p q ε f g j) y * |picardV p q ε f g j y| ^ p) z := by
  obtain ⟨hv, hw⟩ := contDiff_picardVW (ε := ε) hp hq hf hg j
  let U : ℝ × ℝ → ℝ := fun y ↦ |picardV p q ε f g j y| ^ p * |picardW p q ε f g j y| ^ q
  have hU : ContDiff ℝ 1 U :=
    ((contDiff_abs_rpow hp).comp hv).mul ((contDiff_abs_rpow hq).comp hw)
  have hfun : picardW p q ε f g (j + 1) = fun q ↦ ε * uZeroX f g q + duhamelConjDerivOp U q := rfl
  rw [hfun, partialFst_const_mul_add_duhamel (contDiff_uZeroX hf hg)
    (hasDerivAt_duhamelConjDerivOp_fst hU z).differentiableAt
    (partialFst_uZeroX hf hg z) (partialFst_duhamelConjDerivOp hU z)]
  congr 2; ext y; exact partialFst_abs_rpow_mul_abs_rpow hp hq hv hw y

private lemma deriv_eq_zero_of_outside_ball {R : ℝ} {h : ℝ → ℝ}
    (hh : ∀ x : ℝ, R < |x| → h x = 0) {x : ℝ} (hx : R < |x|) :
    deriv h x = 0 := by
  have hev : h =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact hh y hy
  rw [hev.deriv_eq, deriv_const']

private lemma duhamelDerivOp_eq_zero_of_cone_support {R : ℝ} {U : ℝ × ℝ → ℝ}
    (hU : ∀ y : ℝ, ∀ s : ℝ, 0 ≤ s → s + R < |y| → U (y, s) = 0)
    {x t : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|) :
    duhamelDerivOp U (x, t) = 0 ∧ duhamelConjDerivOp U (x, t) = 0 := by
  have hplus : ∀ s ∈ Set.uIcc 0 t, U (x + t - s, s) = 0 := by
    intro s hs; rw [Set.uIcc_of_le ht] at hs
    refine hU (x + t - s) s hs.1 ?_
    have htri : |x| ≤ |x + t - s| + (t - s) := by
      calc |x| = |(x + t - s) + (s - t)| := by ring_nf
        _ ≤ |x + t - s| + |s - t| := abs_add_le _ _
        _ = |x + t - s| + (t - s) := by
            rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    linarith
  have hminus : ∀ s ∈ Set.uIcc 0 t, U (x - t + s, s) = 0 := by
    intro s hs; rw [Set.uIcc_of_le ht] at hs
    refine hU (x - t + s) s hs.1 ?_
    have htri : |x| ≤ |x - t + s| + (t - s) := by
      calc |x| = |(x - t + s) + (t - s)| := by ring_nf
        _ ≤ |x - t + s| + |t - s| := abs_add_le _ _
        _ = |x - t + s| + (t - s) := by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    linarith
  refine ⟨?_, ?_⟩
  · rw [duhamelDerivOp_def]; dsimp only
    rw [intervalIntegral.integral_congr fun s hs ↦ by rw [hplus s hs, hminus s hs, add_zero],
      intervalIntegral.integral_zero, mul_zero]
  · rw [duhamelConjDerivOp_def]; dsimp only
    rw [intervalIntegral.integral_congr fun s hs ↦ by rw [hplus s hs, hminus s hs, sub_zero],
      intervalIntegral.integral_zero, mul_zero]

/-- Propagation of cone support along the Picard iteration: if `supp f, supp g ⊂ {x : |x| ≤ R}`,
then for every `j : ℕ`, `v_j`, `w_j`, `∂_x v_j`, and `∂_x w_j` vanish whenever `0 ≤ t` and
`t + R < |x|`. -/
theorem coneSupport_picardVW {p q ε R : ℝ} (hp : 1 < p) (hq : 1 < q)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hfsupp : ∀ x : ℝ, R < |x| → f x = 0) (hgsupp : ∀ x : ℝ, R < |x| → g x = 0)
    (j : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|) :
    picardV p q ε f g j (x, t) = 0 ∧
      picardW p q ε f g j (x, t) = 0 ∧
      partialFst (picardV p q ε f g j) (x, t) = 0 ∧
      partialFst (picardW p q ε f g j) (x, t) = 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hdf_supp : ∀ y : ℝ, R < |y| → deriv f y = 0 := fun _ ↦
    deriv_eq_zero_of_outside_ball hfsupp
  have hddf_supp : ∀ y : ℝ, R < |y| → deriv (deriv f) y = 0 := fun _ ↦
    deriv_eq_zero_of_outside_ball hdf_supp
  have hdg_supp : ∀ y : ℝ, R < |y| → deriv g y = 0 := fun _ ↦
    deriv_eq_zero_of_outside_ball hgsupp
  have hplus_gt : ∀ {y s : ℝ}, 0 ≤ s → s + R < |y| → R < |y + s| := by
    intro y s hs hy
    have htri : |y| ≤ |y + s| + s := by
      calc |y| = |(y + s) + (-s)| := by ring_nf
        _ ≤ |y + s| + |-s| := abs_add_le _ _
        _ = |y + s| + s := by rw [abs_neg, abs_of_nonneg hs]
    linarith
  have hminus_gt : ∀ {y s : ℝ}, 0 ≤ s → s + R < |y| → R < |y - s| := by
    intro y s hs hy
    have htri : |y| ≤ |y - s| + s := by
      calc |y| = |(y - s) + s| := by ring_nf
        _ ≤ |y - s| + |s| := abs_add_le _ _
        _ = |y - s| + s := by rw [abs_of_nonneg hs]
    linarith
  have hu0_zero : ∀ {y s : ℝ}, 0 ≤ s → s + R < |y| →
      uZeroT f g (y, s) = 0 ∧ uZeroX f g (y, s) = 0 ∧
        uZeroTX f g (y, s) = 0 ∧ uZeroXX f g (y, s) = 0 := by
    intro y s hs hy
    have h1 := hplus_gt hs hy
    have h2 := hminus_gt hs hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [uZeroT_def, hdf_supp _ h1, hdf_supp _ h2, hgsupp _ h1, hgsupp _ h2]
    · simp [uZeroX_def, hdf_supp _ h1, hdf_supp _ h2, hgsupp _ h1, hgsupp _ h2]
    · simp [uZeroTX_def, hddf_supp _ h1, hddf_supp _ h2, hdg_supp _ h1, hdg_supp _ h2]
    · simp [uZeroXX_eq_uZeroTT, uZeroTT_def, hddf_supp _ h1, hddf_supp _ h2,
        hdg_supp _ h1, hdg_supp _ h2]
  induction j generalizing x t with
  | zero =>
    obtain ⟨hT0, hX0, hTX0, hXX0⟩ := hu0_zero ht hx
    refine ⟨by simp [hT0], by simp [hX0], ?_, ?_⟩
    · have hfun : picardV p q ε f g 0 = fun q ↦ ε * uZeroT f g q := rfl
      rw [hfun]; simp_rw [← smul_eq_mul]
      rw [partialFst_const_smul, smul_eq_mul, partialFst_uZeroT hf hg (x, t), hTX0, mul_zero]
    · have hfun : picardW p q ε f g 0 = fun q ↦ ε * uZeroX f g q := rfl
      rw [hfun]; simp_rw [← smul_eq_mul]
      rw [partialFst_const_smul, smul_eq_mul, partialFst_uZeroX hf hg (x, t), hXX0, mul_zero]
  | succ j ih =>
    obtain ⟨hT0, hX0, hTX0, hXX0⟩ := hu0_zero ht hx
    let U0 : ℝ × ℝ → ℝ := fun y ↦ |picardV p q ε f g j y| ^ p * |picardW p q ε f g j y| ^ q
    have hU0 : ∀ y s : ℝ, 0 ≤ s → s + R < |y| → U0 (y, s) = 0 := by
      intro y s hs hy
      obtain ⟨hv0, _, _, _⟩ := ih y hs hy
      dsimp [U0]; rw [hv0, abs_zero, Real.zero_rpow hp_pos.ne', zero_mul]
    let U1 : ℝ × ℝ → ℝ := fun y ↦
      p * |picardV p q ε f g j y| ^ (p - 2) * picardV p q ε f g j y *
        partialFst (picardV p q ε f g j) y * |picardW p q ε f g j y| ^ q +
      q * |picardW p q ε f g j y| ^ (q - 2) * picardW p q ε f g j y *
        partialFst (picardW p q ε f g j) y * |picardV p q ε f g j y| ^ p
    have hU1 : ∀ y s : ℝ, 0 ≤ s → s + R < |y| → U1 (y, s) = 0 := by
      intro y s hs hy
      obtain ⟨hv0, hw0, _, _⟩ := ih y hs hy
      dsimp [U1]; rw [hv0, hw0]; simp
    obtain ⟨hL0, hLb0⟩ := duhamelDerivOp_eq_zero_of_cone_support hU0 ht hx
    obtain ⟨hL1, hLb1⟩ := duhamelDerivOp_eq_zero_of_cone_support hU1 ht hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [picardV_succ, hT0, mul_zero, zero_add]; exact hL0
    · rw [picardW_succ, hX0, mul_zero, zero_add]; exact hLb0
    · rw [partialFst_picardV hp hq hf hg j (x, t), hTX0, hL1, mul_zero, add_zero]
    · rw [partialFst_picardW hp hq hf hg j (x, t), hXX0, hLb1, mul_zero, add_zero]

end Papers.arxiv_2409_06378
