module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Robert Burlacu, Alexander
   Martin, "Parabolic Approximation & Relaxation for MINLP", arXiv:2407.06143 (v1),
   https://arxiv.org/abs/2407.06143. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2407_06143.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Box Integral Upper Bound for `ℓ¹`-Lipschitz Functions

Formalization of the integral-based upper bound (`le:g-upper-bound`) for `ℓ¹`-Lipschitz
functions on closed boxes `D' = [a', b']` that are nonpositive at all box vertices and have
nonpositive Lebesgue integral over `D'`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_06143.setIntegral_Icc_abs_sub`,
  `Papers.arxiv_2407_06143.abs_sub_integral_eq_width_form`,
  `Papers.arxiv_2407_06143.setIntegral_Icc_abs_sub_of_lt`: 1D integral of `|t - c|` over
  `[a, b]` and its algebraic width form.
- `Papers.arxiv_2407_06143.integrableOn_boxIcc_l1Norm_sub`,
  `Papers.arxiv_2407_06143.setIntegral_boxIcc_l1Norm_sub`: integrability and exact closed-form
  Lebesgue integral of `l1Norm (x - xStar)` over `BoxIntegral.Box.Icc D'`.
- `Papers.arxiv_2407_06143.l1Norm_sq_le_card_mul_sum_sq`: Cauchy-Schwarz bound
  `(l1Norm u) ^ 2 ≤ n * ∑ i, (u i) ^ 2`.
- `Papers.arxiv_2407_06143.boxMaxWidth`, `boxMaxWidth_def`, `le_boxMaxWidth`,
  `boxMaxWidth_pos`, `boxMaxWidth_le_iff`: maximal edge width `Δ_max` of a nonempty-index box.
- `Papers.arxiv_2407_06143.max_le_sqrt_three_sub_one_box`: Lemma `le:g-upper-bound`
  (generalized to arbitrary `L_g : ℝ≥0`), yielding both the uniform bound on
  `BoxIntegral.Box.Icc D'` and an attaining maximizer `xStar`.

## Source correspondence

Corresponds to `arXiv:2407.06143v1`:

- `approximation.tex` (Lemma `le:g-upper-bound`, lines 185–195) and
  `appendix.tex` (§A.4 `subsec:proof-le-g-upper-bound`, lines 182–256).
-/

@[expose] public section

namespace Papers.arxiv_2407_06143

open MeasureTheory Set
open scoped NNReal

/-! ### 1D and nD `ℓ¹`-Distance Box Integrals -/

/-- Exact 1D Lebesgue integral of `|t - c|` over `[a, b]` for `a ≤ c ≤ b`. -/
theorem setIntegral_Icc_abs_sub {a b c : ℝ} (hab : a ≤ b) (hc : c ∈ Set.Icc a b) :
    ∫ t in Set.Icc a b, |t - c| = ((c - a) ^ 2 + (b - c) ^ 2) / 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hcont : Continuous fun t : ℝ ↦ |t - c| :=
    continuous_abs.comp (continuous_id.sub continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a c) (hcont.intervalIntegrable c b)]
  have h1 : ∫ t in a..c, |t - c| = (c - a) ^ 2 / 2 := by
    rw [intervalIntegral.integral_of_le hc.1, ← Set.uIoc_of_le hc.1, Set.uIoc_comm]
    have hpow := @_root_.integral_pow_abs_sub_uIoc c a 1
    simp only [pow_one, Nat.cast_one, one_add_one_eq_two] at hpow
    rw [hpow, sq_abs]
    ring
  have h2 : ∫ t in c..b, |t - c| = (b - c) ^ 2 / 2 := by
    rw [intervalIntegral.integral_of_le hc.2, ← Set.uIoc_of_le hc.2]
    have hpow := @_root_.integral_pow_abs_sub_uIoc c b 1
    simp only [pow_one, Nat.cast_one, one_add_one_eq_two] at hpow
    rw [hpow, sq_abs]
  rw [h1, h2]
  ring

/-- Algebraic rewrite of `((c - a) ^ 2 + (b - c) ^ 2) / 2` in box-width form when `a < b`. -/
theorem abs_sub_integral_eq_width_form {a b c : ℝ} (hab : a < b) :
    ((c - a) ^ 2 + (b - c) ^ 2) / 2 =
      ((b - a) / 2) * ((b - a) + 2 * ((b - c) * (a - c)) / (b - a)) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp [hne]
  ring

/-- Width-factorized form of the 1D integral `∫ t in [a, b], |t - c|` when `a < b`. -/
theorem setIntegral_Icc_abs_sub_of_lt {a b c : ℝ} (hab : a < b) (hc : c ∈ Set.Icc a b) :
    ∫ t in Set.Icc a b, |t - c| =
      ((b - a) / 2) * ((b - a) + 2 * ((b - c) * (a - c)) / (b - a)) := by
  rw [setIntegral_Icc_abs_sub hab.le hc]
  exact abs_sub_integral_eq_width_form hab

private theorem continuous_coord_abs_sub {n : ℕ} (xStar : Fin n → ℝ) (i : Fin n) :
    Continuous fun x : Fin n → ℝ ↦ |x i - xStar i| :=
  continuous_abs.comp ((continuous_apply i).sub continuous_const)

/-- The shifted `ℓ¹`-distance `x ↦ l1Norm (x - xStar)` is integrable on any closed box. -/
theorem integrableOn_boxIcc_l1Norm_sub {n : ℕ} (D' : BoxIntegral.Box (Fin n))
    (xStar : Fin n → ℝ) :
    IntegrableOn (fun x ↦ l1Norm (x - xStar)) (BoxIntegral.Box.Icc D') volume := by
  have hcont : Continuous fun x : Fin n → ℝ ↦ l1Norm (x - xStar) := by
    simp only [l1Norm_def, Pi.sub_apply]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_coord_abs_sub xStar i
  exact hcont.continuousOn.integrableOn_compact (BoxIntegral.Box.isCompact_Icc D')

private theorem setIntegral_boxIcc_abs_coord_sub {m : ℕ}
    (D' : BoxIntegral.Box (Fin (m + 1))) {xStar : Fin (m + 1) → ℝ}
    (hxStar : xStar ∈ BoxIntegral.Box.Icc D') (i : Fin (m + 1)) :
    ∫ x in BoxIntegral.Box.Icc D', |x i - xStar i| =
      ((∏ j : Fin (m + 1), (D'.upper j - D'.lower j)) / 2) *
        ((D'.upper i - D'.lower i) +
          2 * ((D'.upper i - xStar i) * (D'.lower i - xStar i)) /
            (D'.upper i - D'.lower i)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  let s : Set ℝ := Set.Icc (D'.lower i) (D'.upper i)
  let t : Set (Fin m → ℝ) :=
    Set.Icc (fun k ↦ D'.lower (i.succAbove k)) (fun k ↦ D'.upper (i.succAbove k))
  have hpre : e.symm ⁻¹' BoxIntegral.Box.Icc D' = s ×ˢ t := by
    ext ⟨u, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, BoxIntegral.Box.Icc_eq_pi, Set.mem_pi,
      Set.mem_univ, forall_true_left, s, t, Set.mem_Icc, Pi.le_def]
    have he : e.symm (u, y) = i.insertNth u y := rfl
    rw [he, i.forall_iff_succAbove]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, forall_and]
  have hint_eq :
      (fun z : ℝ × (Fin m → ℝ) ↦ |e.symm z i - xStar i|) =
        fun z ↦ |z.1 - xStar i| * (fun _ : Fin m → ℝ ↦ (1 : ℝ)) z.2 := by
    ext ⟨u, y⟩
    have he : e.symm (u, y) = i.insertNth (α := fun _ ↦ ℝ) u y := rfl
    rw [he, Fin.insertNth_apply_same]
    simp
  have hxStar_i : xStar i ∈ Set.Icc (D'.lower i) (D'.upper i) := by
    rw [BoxIntegral.Box.Icc_def, Set.mem_Icc] at hxStar
    exact ⟨hxStar.1 i, hxStar.2 i⟩
  have h1d :
      ∫ u in s, |u - xStar i| =
        ((D'.upper i - D'.lower i) / 2) *
          ((D'.upper i - D'.lower i) +
            2 * ((D'.upper i - xStar i) * (D'.lower i - xStar i)) /
              (D'.upper i - D'.lower i)) :=
    setIntegral_Icc_abs_sub_of_lt (D'.lower_lt_upper i) hxStar_i
  have hrem :
      ∫ _ in t, (1 : ℝ) = ∏ k : Fin m, (D'.upper (i.succAbove k) - D'.lower (i.succAbove k)) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
    exact Real.volume_Icc_pi_toReal fun k ↦ (D'.lower_lt_upper (i.succAbove k)).le
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding _ (BoxIntegral.Box.Icc D'),
    hpre, hint_eq, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (fun u : ℝ ↦ |u - xStar i|)
      (fun _ : Fin m → ℝ ↦ (1 : ℝ)) s t,
    h1d, hrem]
  have hprod :
      (D'.upper i - D'.lower i) *
          ∏ k : Fin m, (D'.upper (i.succAbove k) - D'.lower (i.succAbove k)) =
        ∏ j : Fin (m + 1), (D'.upper j - D'.lower j) :=
    (i.prod_univ_succAbove fun j ↦ D'.upper j - D'.lower j).symm
  rw [← hprod]
  ring

/-- Exact closed-form integral of `l1Norm (x - xStar)` over `BoxIntegral.Box.Icc D'` for
`xStar ∈ BoxIntegral.Box.Icc D'`. -/
theorem setIntegral_boxIcc_l1Norm_sub {n : ℕ} (D' : BoxIntegral.Box (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ BoxIntegral.Box.Icc D') :
    ∫ x in BoxIntegral.Box.Icc D', l1Norm (x - xStar) =
      ((∏ i : Fin n, (D'.upper i - D'.lower i)) / 2) *
        ∑ i : Fin n, ((D'.upper i - D'.lower i) +
          2 * ((D'.upper i - xStar i) * (D'.lower i - xStar i)) /
            (D'.upper i - D'.lower i)) := by
  cases n with
  | zero =>
    simp [l1Norm_def]
  | succ m =>
    have hfun :
        (fun x : Fin (m + 1) → ℝ ↦ l1Norm (x - xStar)) =
          fun x ↦ ∑ i : Fin (m + 1), |x i - xStar i| := by
      ext x
      simp only [l1Norm_def, Pi.sub_apply]
    have hint_coord : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        IntegrableOn (fun x : Fin (m + 1) → ℝ ↦ |x i - xStar i|)
          (BoxIntegral.Box.Icc D') volume := fun i _ ↦
      (continuous_coord_abs_sub xStar i).continuousOn.integrableOn_compact
        (BoxIntegral.Box.isCompact_Icc D')
    rw [hfun, MeasureTheory.integral_finsetSum Finset.univ hint_coord]
    simp_rw [setIntegral_boxIcc_abs_coord_sub D' hxStar]
    rw [← Finset.mul_sum]

/-! ### Cauchy-Schwarz Bound and Maximal Box Width -/

/-- Coordinate-sum Cauchy-Schwarz inequality: `(l1Norm u) ^ 2 ≤ n * ∑ i, (u i) ^ 2`. -/
theorem l1Norm_sq_le_card_mul_sum_sq {n : ℕ} (u : Fin n → ℝ) :
    (l1Norm u) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (u i) ^ 2 := by
  have h1 : l1Norm u = ∑ i : Fin n, (1 : ℝ) * |u i| := by
    simp only [l1Norm_def, one_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ |u i|)
  simpa only [← h1, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    sq_abs] using hcs

/-- Maximum coordinate width `Δ_max = max_{i} (b'_i - a'_i)` of a nonempty-index box `D'`. -/
def boxMaxWidth {n : ℕ} (D' : BoxIntegral.Box (Fin n)) [NeZero n] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ D'.upper i - D'.lower i

lemma boxMaxWidth_def {n : ℕ} (D' : BoxIntegral.Box (Fin n)) [NeZero n] :
    boxMaxWidth D' = Finset.univ.sup' Finset.univ_nonempty fun i ↦ D'.upper i - D'.lower i :=
  rfl

lemma le_boxMaxWidth {n : ℕ} (D' : BoxIntegral.Box (Fin n)) [NeZero n] (i : Fin n) :
    D'.upper i - D'.lower i ≤ boxMaxWidth D' :=
  Finset.le_sup' (fun j ↦ D'.upper j - D'.lower j) (Finset.mem_univ i)

lemma boxMaxWidth_pos {n : ℕ} (D' : BoxIntegral.Box (Fin n)) [NeZero n] :
    0 < boxMaxWidth D' :=
  lt_of_lt_of_le (sub_pos.mpr (D'.lower_lt_upper 0)) (le_boxMaxWidth D' 0)

lemma boxMaxWidth_le_iff {n : ℕ} {D' : BoxIntegral.Box (Fin n)} [NeZero n] {r : ℝ} :
    boxMaxWidth D' ≤ r ↔ ∀ i : Fin n, D'.upper i - D'.lower i ≤ r := by
  simp [boxMaxWidth_def, Finset.sup'_le_iff]

/-! ### Upper Bound for `ℓ¹`-Lipschitz Functions on Boxes (`le:g-upper-bound`) -/

private lemma box_vertex_sq_le_mul_gap {n : ℕ} (D' : BoxIntegral.Box (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ BoxIntegral.Box.Icc D') (v : Fin n → ℝ)
    (hv_coord : ∀ i, v i =
      if D'.upper i - xStar i ≤ xStar i - D'.lower i then D'.upper i else D'.lower i)
    (i : Fin n) :
    (D'.upper i - xStar i) * (D'.lower i - xStar i) ≤ -((v i - xStar i) ^ 2) := by
  rw [BoxIntegral.Box.Icc_def, Set.mem_Icc] at hxStar
  have hlo : 0 ≤ xStar i - D'.lower i := sub_nonneg.mpr (hxStar.1 i)
  have hhi : 0 ≤ D'.upper i - xStar i := sub_nonneg.mpr (hxStar.2 i)
  rw [hv_coord i]
  split_ifs with h
  · have hmul : (D'.upper i - xStar i) ^ 2 ≤
        (D'.upper i - xStar i) * (xStar i - D'.lower i) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left h hhi
    linarith
  · have hlt : xStar i - D'.lower i ≤ D'.upper i - xStar i := le_of_not_ge h
    have hmul : (xStar i - D'.lower i) ^ 2 ≤
        (D'.upper i - xStar i) * (xStar i - D'.lower i) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hlt hlo
    linarith

/-- Lemma `le:g-upper-bound` (`approximation.tex:185-195`, generalized to any `L_g : ℝ≥0`):
if `g` is `L_g`-Lipschitz wrt `l1Norm` on `BoxIntegral.Box.Icc D'`, satisfies `g v ≤ 0` at every
vertex `v` of `D'`, and has `∫ x in BoxIntegral.Box.Icc D', g x ≤ 0`, then `g` is bounded above
on `BoxIntegral.Box.Icc D'` by `((Real.sqrt 3 - 1) / 2) * boxMaxWidth D' * n * L_g`, and this
maximum is attained at some `xStar ∈ BoxIntegral.Box.Icc D'`. -/
theorem max_le_sqrt_three_sub_one_box {n : ℕ} [NeZero n] {D' : BoxIntegral.Box (Fin n)}
    {L_g : ℝ≥0} {g : (Fin n → ℝ) → ℝ}
    (hg : l1LipschitzOn L_g g (BoxIntegral.Box.Icc D'))
    (hv : ∀ v ∈ boxVertices D'.lower D'.upper, g v ≤ 0)
    (hint : (∫ x in BoxIntegral.Box.Icc D', g x) ≤ 0) :
    (∀ x ∈ BoxIntegral.Box.Icc D',
        g x ≤ ((Real.sqrt 3 - 1) / 2) * boxMaxWidth D' * (n : ℝ) * (L_g : ℝ)) ∧
      ∃ xStar ∈ BoxIntegral.Box.Icc D', IsMaxOn g (BoxIntegral.Box.Icc D') xStar ∧
        g xStar ≤ ((Real.sqrt 3 - 1) / 2) * boxMaxWidth D' * (n : ℝ) * (L_g : ℝ) := by
  classical
  have hne : (BoxIntegral.Box.Icc D').Nonempty :=
    ⟨D'.lower, BoxIntegral.Box.lower_mem_Icc D'⟩
  obtain ⟨xStar, hxStar, hxStar_max⟩ :=
    (BoxIntegral.Box.isCompact_Icc D').exists_isMaxOn hne hg.continuousOn
  have hbound_xStar :
      g xStar ≤ ((Real.sqrt 3 - 1) / 2) * boxMaxWidth D' * (n : ℝ) * (L_g : ℝ) := by
    have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hΔpos : 0 < boxMaxWidth D' := boxMaxWidth_pos D'
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hrhs_nonneg :
        0 ≤ ((Real.sqrt 3 - 1) / 2) * boxMaxWidth D' * (n : ℝ) * (L_g : ℝ) := by
      have h1 : 0 ≤ (Real.sqrt 3 - 1) / 2 := by linarith
      positivity
    by_cases hLg0 : (L_g : ℝ) = 0
    · have hlo_vert : D'.lower ∈ boxVertices D'.lower D'.upper := by
        rw [mem_boxVertices_iff]
        intro i
        exact Or.inl rfl
      have hlip := hg.abs_sub_le hxStar (BoxIntegral.Box.lower_mem_Icc D')
      rw [hLg0, zero_mul] at hlip
      have hge : g xStar ≤ g D'.lower := by linarith [le_abs_self (g xStar - g D'.lower)]
      exact hge.trans ((hv D'.lower hlo_vert).trans hrhs_nonneg)
    · have hLg_pos : 0 < (L_g : ℝ) := lt_of_le_of_ne L_g.coe_nonneg (Ne.symm hLg0)
      by_cases hgStar_le : g xStar ≤ 0
      · exact hgStar_le.trans hrhs_nonneg
      · have hgStar_pos : 0 < g xStar := lt_of_not_ge hgStar_le
        let gStar : ℝ := g xStar
        let Λ : (Fin n → ℝ) → ℝ := fun x ↦ gStar - (L_g : ℝ) * l1Norm (x - xStar)
        have hΛ_le : ∀ x ∈ BoxIntegral.Box.Icc D', Λ x ≤ g x := by
          intro x hx
          have hmax : g x ≤ gStar := hxStar_max hx
          have hlip : |g x - gStar| ≤ (L_g : ℝ) * l1Norm (x - xStar) :=
            hg.abs_sub_le hx hxStar
          linarith [neg_le_abs (g x - gStar)]
        have hInt_g : IntegrableOn g (BoxIntegral.Box.Icc D') volume :=
          hg.continuousOn.integrableOn_compact (BoxIntegral.Box.isCompact_Icc D')
        have hInt_Λ : IntegrableOn Λ (BoxIntegral.Box.Icc D') volume := by
          have hc : IntegrableOn (fun _ : Fin n → ℝ ↦ gStar) (BoxIntegral.Box.Icc D') volume :=
            continuousOn_const.integrableOn_compact (BoxIntegral.Box.isCompact_Icc D')
          exact hc.sub ((integrableOn_boxIcc_l1Norm_sub D' xStar).const_mul (L_g : ℝ))
        have hΛ_int_le : ∫ x in BoxIntegral.Box.Icc D', Λ x ≤ 0 := by
          have hmono := MeasureTheory.setIntegral_mono_on hInt_Λ hInt_g
            (BoxIntegral.Box.isCompact_Icc D').measurableSet hΛ_le
          exact hmono.trans hint
        let V : ℝ := ∏ i : Fin n, (D'.upper i - D'.lower i)
        have hV_pos : 0 < V :=
          Finset.prod_pos fun i _ ↦ sub_pos.mpr (D'.lower_lt_upper i)
        have hInt_const : ∫ _ in BoxIntegral.Box.Icc D', gStar = V * gStar := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
            BoxIntegral.Box.Icc_def, Real.volume_Icc_pi_toReal D'.lower_le_upper]
        have hInt_Λ_eq :
            ∫ x in BoxIntegral.Box.Icc D', Λ x =
              V * gStar - (L_g : ℝ) * ((V / 2) *
                ∑ i : Fin n, ((D'.upper i - D'.lower i) +
                  2 * ((D'.upper i - xStar i) * (D'.lower i - xStar i)) /
                    (D'.upper i - D'.lower i))) := by
          have hc : IntegrableOn (fun _ : Fin n → ℝ ↦ gStar) (BoxIntegral.Box.Icc D') volume :=
            continuousOn_const.integrableOn_compact (BoxIntegral.Box.isCompact_Icc D')
          have hl1 : IntegrableOn (fun x ↦ (L_g : ℝ) * l1Norm (x - xStar))
              (BoxIntegral.Box.Icc D') volume :=
            (integrableOn_boxIcc_l1Norm_sub D' xStar).const_mul (L_g : ℝ)
          change ∫ x in BoxIntegral.Box.Icc D',
              (gStar - (L_g : ℝ) * l1Norm (x - xStar)) ≤ _ at hΛ_int_le
          rw [MeasureTheory.integral_sub hc hl1, MeasureTheory.integral_const_mul,
            hInt_const, setIntegral_boxIcc_l1Norm_sub D' hxStar]
        rw [hInt_Λ_eq] at hΛ_int_le
        have hfirst :
            gStar ≤ ((L_g : ℝ) / 2) * (∑ i : Fin n, (D'.upper i - D'.lower i)) +
              (L_g : ℝ) * ∑ i : Fin n,
                ((D'.upper i - xStar i) * (D'.lower i - xStar i)) /
                  (D'.upper i - D'.lower i) := by
          have hmul : V * gStar ≤
              V * (((L_g : ℝ) / 2) * (∑ i : Fin n, (D'.upper i - D'.lower i)) +
                (L_g : ℝ) * ∑ i : Fin n,
                  ((D'.upper i - xStar i) * (D'.lower i - xStar i)) /
                    (D'.upper i - D'.lower i)) := by
            rw [Finset.sum_add_distrib] at hΛ_int_le
            have heq :
                V * gStar - (L_g : ℝ) * ((V / 2) *
                  ((∑ i : Fin n, (D'.upper i - D'.lower i)) +
                    ∑ i : Fin n, 2 * ((D'.upper i - xStar i) * (D'.lower i - xStar i)) /
                      (D'.upper i - D'.lower i))) =
                  V * gStar - V * (((L_g : ℝ) / 2) * (∑ i : Fin n, (D'.upper i - D'.lower i)) +
                    (L_g : ℝ) * ∑ i : Fin n,
                      ((D'.upper i - xStar i) * (D'.lower i - xStar i)) /
                        (D'.upper i - D'.lower i)) := by
              simp_rw [mul_div_assoc, ← Finset.mul_sum]
              ring
            linarith
          exact le_of_mul_le_mul_left hmul hV_pos
        let v : Fin n → ℝ := fun i ↦
          if D'.upper i - xStar i ≤ xStar i - D'.lower i then D'.upper i else D'.lower i
        have hv_mem : v ∈ boxVertices D'.lower D'.upper := by
          rw [mem_boxVertices_iff]
          intro i
          dsimp [v]
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hv_Icc : v ∈ BoxIntegral.Box.Icc D' := by
          rw [BoxIntegral.Box.Icc_def]
          exact boxVertices_subset_Icc D'.lower_le_upper hv_mem
        have hv_gap :
            ∀ i : Fin n,
              ((D'.upper i - xStar i) * (D'.lower i - xStar i)) / (D'.upper i - D'.lower i) ≤
                -((v i - xStar i) ^ 2 / boxMaxWidth D') := by
          intro i
          have hwi_pos : 0 < D'.upper i - D'.lower i := sub_pos.mpr (D'.lower_lt_upper i)
          have hwi_le : D'.upper i - D'.lower i ≤ boxMaxWidth D' := le_boxMaxWidth D' i
          have hnum :
              (D'.upper i - xStar i) * (D'.lower i - xStar i) ≤ -((v i - xStar i) ^ 2) :=
            box_vertex_sq_le_mul_gap D' hxStar v (fun _ ↦ rfl) i
          have hstep1 :
              ((D'.upper i - xStar i) * (D'.lower i - xStar i)) / (D'.upper i - D'.lower i) ≤
                (-((v i - xStar i) ^ 2)) / (D'.upper i - D'.lower i) :=
            div_le_div_of_nonneg_right hnum hwi_pos.le
          have hstep2 :
              (v i - xStar i) ^ 2 / boxMaxWidth D' ≤
                (v i - xStar i) ^ 2 / (D'.upper i - D'.lower i) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hwi_pos hwi_le
          linarith [neg_div (D'.upper i - D'.lower i) ((v i - xStar i) ^ 2)]
        have hsum_gap :
            ∑ i : Fin n,
                ((D'.upper i - xStar i) * (D'.lower i - xStar i)) / (D'.upper i - D'.lower i) ≤
              -(∑ i : Fin n, (v i - xStar i) ^ 2) / boxMaxWidth D' := by
          calc
            ∑ i : Fin n,
                ((D'.upper i - xStar i) * (D'.lower i - xStar i)) / (D'.upper i - D'.lower i)
              ≤ ∑ i : Fin n, -((v i - xStar i) ^ 2 / boxMaxWidth D') :=
                  Finset.sum_le_sum fun i _ ↦ hv_gap i
            _ = -(∑ i : Fin n, (v i - xStar i) ^ 2) / boxMaxWidth D' := by
                  rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
        have hgv : g v ≤ 0 := hv v hv_mem
        have hΛv : Λ v ≤ g v := hΛ_le v hv_Icc
        have hl1_lb : gStar / (L_g : ℝ) ≤ l1Norm (v - xStar) := by
          have : gStar ≤ (L_g : ℝ) * l1Norm (v - xStar) := by
            dsimp [Λ] at hΛv
            linarith
          exact (div_le_iff₀ hLg_pos).mpr (by linarith)
        have hcs := l1Norm_sq_le_card_mul_sum_sq (v - xStar)
        have hl1_sq : (gStar / (L_g : ℝ)) ^ 2 ≤ (l1Norm (v - xStar)) ^ 2 :=
          (sq_le_sq₀ (by positivity) (l1Norm_nonneg _)).mpr hl1_lb
        have hsum_sq_lb :
            (gStar / (L_g : ℝ)) ^ 2 / (n : ℝ) ≤ ∑ i : Fin n, (v i - xStar i) ^ 2 := by
          have h1 : (gStar / (L_g : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (v i - xStar i) ^ 2 := by
            simpa only [Pi.sub_apply] using hl1_sq.trans hcs
          exact (div_le_iff₀ hn_pos).mpr (by linarith)
        have hsum_gap2 :
            ∑ i : Fin n,
                ((D'.upper i - xStar i) * (D'.lower i - xStar i)) / (D'.upper i - D'.lower i) ≤
              -(gStar ^ 2 / (boxMaxWidth D' * (n : ℝ) * (L_g : ℝ) ^ 2)) := by
          have hdiv :
              ((gStar / (L_g : ℝ)) ^ 2 / (n : ℝ)) / boxMaxWidth D' ≤
                (∑ i : Fin n, (v i - xStar i) ^ 2) / boxMaxWidth D' :=
            div_le_div_of_nonneg_right hsum_sq_lb hΔpos.le
          have hdiv_eq :
              ((gStar / (L_g : ℝ)) ^ 2 / (n : ℝ)) / boxMaxWidth D' =
                gStar ^ 2 / (boxMaxWidth D' * (n : ℝ) * (L_g : ℝ) ^ 2) := by
            field_simp [hLg_pos.ne', hn_pos.ne', hΔpos.ne']
          rw [hdiv_eq] at hdiv
          linarith [neg_div (boxMaxWidth D') (∑ i : Fin n, (v i - xStar i) ^ 2)]
        have hsum_w :
            ∑ i : Fin n, (D'.upper i - D'.lower i) ≤ (n : ℝ) * boxMaxWidth D' := by
          calc
            ∑ i : Fin n, (D'.upper i - D'.lower i)
              ≤ ∑ _ : Fin n, boxMaxWidth D' :=
                  Finset.sum_le_sum fun i _ ↦ le_boxMaxWidth D' i
            _ = (n : ℝ) * boxMaxWidth D' := by
                  simp [Finset.sum_const, nsmul_eq_mul]
        let M : ℝ := boxMaxWidth D' * (n : ℝ) * (L_g : ℝ)
        have hM_pos : 0 < M := by positivity
        have hg_quad_div : gStar ≤ M / 2 - gStar ^ 2 / M := by
          have hterm1 :
              ((L_g : ℝ) / 2) * (∑ i : Fin n, (D'.upper i - D'.lower i)) ≤ M / 2 := by
            have := mul_le_mul_of_nonneg_left hsum_w (by positivity : 0 ≤ (L_g : ℝ) / 2)
            linarith [show ((L_g : ℝ) / 2) * ((n : ℝ) * boxMaxWidth D') = M / 2 by
              dsimp [M]; ring]
          have hterm2 :
              (L_g : ℝ) * ∑ i : Fin n,
                  ((D'.upper i - xStar i) * (D'.lower i - xStar i)) /
                    (D'.upper i - D'.lower i) ≤
                -(gStar ^ 2 / M) := by
            have := mul_le_mul_of_nonneg_left hsum_gap2 hLg_pos.le
            have heq :
                (L_g : ℝ) * -(gStar ^ 2 / (boxMaxWidth D' * (n : ℝ) * (L_g : ℝ) ^ 2)) =
                  -(gStar ^ 2 / M) := by
              dsimp [M]
              field_simp [hLg_pos.ne', hn_pos.ne', hΔpos.ne']
            linarith
          linarith
        have hg_sq : (gStar + M / 2) ^ 2 ≤ (Real.sqrt 3 / 2 * M) ^ 2 := by
          have hmul : M * gStar ≤ M * (M / 2 - gStar ^ 2 / M) :=
            mul_le_mul_of_nonneg_left hg_quad_div hM_pos.le
          have hclear : M * (M / 2 - gStar ^ 2 / M) = M ^ 2 / 2 - gStar ^ 2 := by
            field_simp [hM_pos.ne']
          have hpoly : (gStar + M / 2) ^ 2 ≤ 3 / 4 * M ^ 2 := by
            nlinarith
          have hsqrt_sq : (Real.sqrt 3 / 2 * M) ^ 2 = 3 / 4 * M ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
            ring
          linarith
        have hlin : gStar + M / 2 ≤ Real.sqrt 3 / 2 * M := by
          have hsqrt := Real.le_sqrt_of_sq_le hg_sq
          rwa [Real.sqrt_sq (by positivity)] at hsqrt
        have hres : gStar ≤ ((Real.sqrt 3 - 1) / 2) * M := by linarith
        simpa only [gStar, M, mul_assoc] using hres
  exact ⟨fun x hx ↦ (hxStar_max hx).trans hbound_xStar, ⟨xStar, hxStar, hxStar_max, hbound_xStar⟩⟩

end Papers.arxiv_2407_06143
