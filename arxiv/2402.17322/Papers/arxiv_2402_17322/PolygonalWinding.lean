module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polygonal.RayParity
public import Papers.arxiv_2402_17322.Defs
public import TauCeti.Geometry.Polygon.Simple

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Topology.ConnectedComponents

/-!
# Polygonal Signed Ray-Crossing Winding Numbers

This module establishes the planar winding-number and cycle-unwinding machinery used in Section 3
of Chan, He, and Xue, *Enclosing Points with Geometric Objects* (`arXiv:2402.17322`,
`main.tex:339-403`), unconditionally under standard Lean axioms:

1. **Signed horizontal ray crossing (`signedRayCross`)**: built directly on
   `Cslib.Polygonal.RayCrosses`, with exact reversal antisymmetry, subdivision additivity, and an
   exact local endpoint-jump formula off `segment ℝ a b`.
2. **Closed polygonal loops (`polyEdges`, `polyTrace`, `polySignedWind`, `IsSimplePoly`)**:
   telescoping local constancy of `polySignedWind` off `polyTrace`, vanishing at infinity, hence
   `polySignedWind vs z ≠ 0 → z ∈ TauCeti.filledHull (polyTrace vs)` and
   `z ∉ polyTrace vs → polySignedWind vs z ≠ 0 → IsEnclosed (polyTrace vs) z`.
3. **Simple-polygon winding bound (`abs_polySignedWind_le_one_of_isSimple`)**: using
   `Polygon.IsSimple.isJordanCurve_boundary` and
   `TauCeti.IsJordanCurve.frontier_connectedComponentIn` together with a generic transverse
   horizontal ray jump across a non-horizontal edge, proves `|polySignedWind vs z| ≤ 1` for every
   simple polygon `vs` and `z ∉ polyTrace vs`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Filter Set Topology

/-! ### Signed horizontal ray crossings on line segments -/

section SignedRayCross

/-- Signed horizontal positive-ray crossing number of the directed segment `a → b` relative to `z`,
using the half-open height convention of `Cslib.Polygonal.RayCrosses`. -/
noncomputable def signedRayCross (a b z : ℂ) : ℤ := by
  classical
  exact if Cslib.Polygonal.RayCrosses a b z then
    if a.im < b.im then 1 else -1
  else 0

theorem signedRayCross_of_im_eq {a b : ℂ} (h : a.im = b.im) (z : ℂ) :
    signedRayCross a b z = 0 := by
  classical
  simp [signedRayCross, Cslib.Polygonal.not_rayCrosses_of_im_eq h z]

@[simp]
theorem signedRayCross_self (a z : ℂ) : signedRayCross a a z = 0 :=
  signedRayCross_of_im_eq rfl z

theorem abs_signedRayCross_le_one (a b z : ℂ) : |signedRayCross a b z| ≤ 1 := by
  classical
  unfold signedRayCross
  split_ifs <;> decide

theorem signedRayCross_reverse (a b z : ℂ) : signedRayCross b a z = -signedRayCross a b z := by
  classical
  unfold signedRayCross
  rw [Cslib.Polygonal.rayCrosses_reverse]
  by_cases hrc : Cslib.Polygonal.RayCrosses a b z
  · have hne : a.im ≠ b.im := fun heq ↦ Cslib.Polygonal.not_rayCrosses_of_im_eq heq z hrc
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hrc, hlt, not_lt.mpr hlt.le]
    · simp [hrc, hgt, not_lt.mpr hgt.le]
  · simp [hrc]

/-- When a directed segment does not cross the positive horizontal ray from `z`, its signed
crossing count is `0`. -/
theorem signedRayCross_of_not_rayCrosses {a b z : ℂ} (h : ¬ Cslib.Polygonal.RayCrosses a b z) :
    signedRayCross a b z = 0 := by
  classical
  simp [signedRayCross, h]

/-- An upward-directed segment crossing the positive horizontal ray from `z` contributes `+1`. -/
theorem signedRayCross_of_rayCrosses_of_lt {a b z : ℂ} (hrc : Cslib.Polygonal.RayCrosses a b z)
    (hlt : a.im < b.im) : signedRayCross a b z = 1 := by
  classical
  simp [signedRayCross, hrc, hlt]

/-- A downward-directed segment crossing the positive horizontal ray from `z` contributes `-1`. -/
theorem signedRayCross_of_rayCrosses_of_gt {a b z : ℂ} (hrc : Cslib.Polygonal.RayCrosses a b z)
    (hgt : b.im < a.im) : signedRayCross a b z = -1 := by
  classical
  simp [signedRayCross, hrc, not_lt.mpr hgt.le]

/-- Translation invariance of `signedRayCross`. -/
theorem signedRayCross_translate (a b z : ℂ) :
    signedRayCross (a - z) (b - z) 0 = signedRayCross a b z := by
  classical
  have hrc : Cslib.Polygonal.RayCrosses (a - z) (b - z) 0 ↔ Cslib.Polygonal.RayCrosses a b z := by
    simp only [Cslib.Polygonal.RayCrosses, Cslib.Polygonal.horizontalIntercept,
      Complex.sub_im, Complex.sub_re, Complex.zero_im, Complex.zero_re]
    have h1 : min (a.im - z.im) (b.im - z.im) = min a.im b.im - z.im := by
      rcases le_total a.im b.im with h | h
      · have h' : a.im - z.im ≤ b.im - z.im := by linarith
        rw [min_eq_left h, min_eq_left h']
      · have h' : b.im - z.im ≤ a.im - z.im := by linarith
        rw [min_eq_right h, min_eq_right h']
    have h2 : max (a.im - z.im) (b.im - z.im) = max a.im b.im - z.im := by
      rcases le_total a.im b.im with h | h
      · have h' : a.im - z.im ≤ b.im - z.im := by linarith
        rw [max_eq_right h, max_eq_right h']
      · have h' : b.im - z.im ≤ a.im - z.im := by linarith
        rw [max_eq_left h, max_eq_left h']
    rw [h1, h2]
    have heq : (a.re - z.re) + -(a.im - z.im) / ((b.im - z.im) - (a.im - z.im)) *
        ((b.re - z.re) - (a.re - z.re)) =
        (a.re + (z.im - a.im) / (b.im - a.im) * (b.re - a.re)) - z.re := by ring
    simp only [zero_sub]
    rw [heq]
    constructor
    · rintro ⟨ha, hb, hc⟩; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨ha, hb, hc⟩; exact ⟨by linarith, by linarith, by linarith⟩
  have him : (a - z).im < (b - z).im ↔ a.im < b.im := by
    simp only [Complex.sub_im]; constructor <;> intro h <;> linarith
  simp only [signedRayCross, hrc, him]

/-- When `z.im` differs from both endpoint heights `a.im` and `b.im`, horizontal ray crossing
reduces to an interior intersection point `t ∈ (0, 1)` strictly east of `z`. -/
theorem rayCrosses_iff_exists_Ioo_of_im_ne {a b z : ℂ} (ha : z.im ≠ a.im) (hb : z.im ≠ b.im) :
    Cslib.Polygonal.RayCrosses a b z ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        (AffineMap.lineMap a b t).im = z.im ∧ z.re < (AffineMap.lineMap a b t).re := by
  rw [Cslib.Polygonal.rayCrosses_iff_exists]
  constructor
  · rintro ⟨t, ht, him, hre, _⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h ↦
      ha (by rw [← him, ← h, AffineMap.lineMap_apply_zero])
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h ↦
      hb (by rw [← him, h, AffineMap.lineMap_apply_one])
    exact ⟨t, ⟨ht0, ht1⟩, him, hre⟩
  · rintro ⟨t, ht, him, hre⟩
    refine ⟨t, Set.Ioo_subset_Icc_self ht, him, hre, ?_⟩
    rw [Cslib.Polygonal.lineMap_im] at him
    rcases lt_trichotomy a.im b.im with h | h | h
    · rw [max_eq_right h.le]; nlinarith [ht.2]
    · rw [h, sub_self, mul_zero, add_zero] at him
      exact absurd him.symm hb
    · rw [max_eq_left h.le]; nlinarith [ht.1]

theorem signedRayCross_eq_zero_of_max_re_le {a b z : ℂ} (h : max a.re b.re ≤ z.re) :
    signedRayCross a b z = 0 := by
  classical
  unfold signedRayCross
  have hnot : ¬ Cslib.Polygonal.RayCrosses a b z := by
    intro hrc
    obtain ⟨t, ht, _, hre, _⟩ := (Cslib.Polygonal.rayCrosses_iff_exists a b z).mp hrc
    have hre_le : (AffineMap.lineMap a b t).re ≤ max a.re b.re := by
      have hlin : (AffineMap.lineMap a b t).re = (1 - t) * a.re + t * b.re := by
        simp only [AffineMap.lineMap_apply_module', Complex.add_re, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      rw [hlin]
      have ha : a.re ≤ max a.re b.re := le_max_left _ _
      have hb : b.re ≤ max a.re b.re := le_max_right _ _
      nlinarith [ht.1, ht.2]
    linarith
  simp [hnot]

/-- Subdividing a directed segment at an interior point preserves `signedRayCross`. -/
theorem signedRayCross_split (a b z : ℂ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    signedRayCross a (AffineMap.lineMap a b t) z +
      signedRayCross (AffineMap.lineMap a b t) b z = signedRayCross a b z := by
  classical
  set m := AffineMap.lineMap a b t
  have hm_im : m.im = a.im + t * (b.im - a.im) := Cslib.Polygonal.lineMap_im a b t
  have hup : ∀ {p q : ℂ} {s : ℝ}, p.im < q.im → s ∈ Set.Ioo (0 : ℝ) 1 →
      signedRayCross p (AffineMap.lineMap p q s) z +
        signedRayCross (AffineMap.lineMap p q s) q z = signedRayCross p q z := by
    intro p q s hpq hs
    set mid := AffineMap.lineMap p q s
    have hpm : p.im < mid.im := by
      simp only [mid, Cslib.Polygonal.lineMap_im]; nlinarith [hs.1, sub_pos.mpr hpq]
    have hmq : mid.im < q.im := by
      simp only [mid, Cslib.Polygonal.lineMap_im]; nlinarith [hs.2, sub_pos.mpr hpq]
    have hpar := Cslib.Polygonal.decide_rayCrosses_split p q z hs
    have hnot_both :
        ¬ (Cslib.Polygonal.RayCrosses p mid z ∧ Cslib.Polygonal.RayCrosses mid q z) := by
      rintro ⟨⟨_, h1, _⟩, ⟨h2, _, _⟩⟩
      rw [max_eq_right hpm.le] at h1
      rw [min_eq_left hmq.le] at h2
      linarith
    simp only [signedRayCross, hpm, hmq, hpq, ↓reduceIte]
    by_cases h1 : Cslib.Polygonal.RayCrosses p mid z <;>
      by_cases h2 : Cslib.Polygonal.RayCrosses mid q z <;>
      by_cases h3 : Cslib.Polygonal.RayCrosses p q z
    · exact absurd ⟨h1, h2⟩ hnot_both
    · exact absurd ⟨h1, h2⟩ hnot_both
    · simp [h1, h2, h3]
    · simp [mid, h1, h2, h3, Bool.add_eq_xor] at hpar
    · simp [h1, h2, h3]
    · simp [mid, h1, h2, h3, Bool.add_eq_xor] at hpar
    · simp [mid, h1, h2, h3, Bool.add_eq_xor] at hpar
    · simp [h1, h2, h3]
  rcases lt_trichotomy a.im b.im with hab | hab | hab
  · exact hup hab ht
  · have hm_eq : m.im = a.im := by rw [hm_im, hab]; ring
    rw [signedRayCross_of_im_eq hm_eq.symm z, signedRayCross_of_im_eq (hm_eq.trans hab) z,
      signedRayCross_of_im_eq hab z, add_zero]
  · have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
    have h := hup hab ht'
    have hline : AffineMap.lineMap b a (1 - t) = m := AffineMap.lineMap_apply_one_sub b a t
    rw [hline] at h
    rw [signedRayCross_reverse m b z, signedRayCross_reverse a m z,
      signedRayCross_reverse a b z] at h
    omega

/-- Exact local endpoint-jump formula for `signedRayCross` near any point `z ∉ segment ℝ a b`. -/
theorem eventually_signedRayCross_sub (a b z : ℂ) (hz : z ∉ segment ℝ a b) :
    ∀ᶠ w in 𝓝 z,
      signedRayCross a b w - signedRayCross a b z =
        if w.im < z.im then
          (if b.im = z.im ∧ z.re < b.re then (1 : ℤ) else 0) -
          (if a.im = z.im ∧ z.re < a.re then (1 : ℤ) else 0)
        else 0 := by
  classical
  have hup : ∀ p q : ℂ, p.im < q.im → z ∉ segment ℝ p q →
      ∀ᶠ w in 𝓝 z,
        signedRayCross p q w - signedRayCross p q z =
          if w.im < z.im then
            (if q.im = z.im ∧ z.re < q.re then (1 : ℤ) else 0) -
            (if p.im = z.im ∧ z.re < p.re then (1 : ℤ) else 0)
          else 0 := by
    intro p q hpq hzq
    have hne_pt : ∀ r ∈ segment ℝ p q, z.im = r.im → z.re ≠ r.re := fun r hr him hre ↦
      hzq (Complex.ext hre him ▸ hr)
    by_cases hp : z.im = p.im
    · have hqne : q.im ≠ z.im := by linarith
      have hre : z.re ≠ p.re := hne_pt p (left_mem_segment ℝ p q) hp
      have hj := Cslib.Polygonal.eventually_rayCrosses_endpoint_jump p q z hpq.ne hp hre
      filter_upwards [hj] with w hw
      have hrcz : Cslib.Polygonal.RayCrosses p q z ↔ z.re < p.re := by
        simp [Cslib.Polygonal.RayCrosses, hp, min_eq_left hpq.le, max_eq_right hpq.le, hpq]
      simp only [signedRayCross, ↓reduceIte, hqne, false_and, hp.symm, true_and]
      by_cases hxr : z.re < p.re <;> by_cases hwm : z.im ≤ w.im <;>
        by_cases hrcw : Cslib.Polygonal.RayCrosses p q w
      · simp [hrcz.mpr hxr, hrcw, not_lt.mpr hwm]
      · simp [hrcz.mpr hxr, hrcw, hxr, hwm] at hw
      · simp [hrcz.mpr hxr, hrcw, hxr, hwm] at hw
      · simp [hrcz.mpr hxr, hrcw, hxr, lt_of_not_ge hwm]; linarith
      · simp [hrcz, hrcw, hxr, hwm] at hw
      · simp [hrcz, hrcw, hxr, not_lt.mpr hwm]
      · simp [hrcz, hrcw, hxr, hwm] at hw
      · simp [hrcz, hrcw, hxr, lt_of_not_ge hwm]
    · by_cases hq : z.im = q.im
      · have hpne : p.im ≠ z.im := Ne.symm hp
        have hre : z.re ≠ q.re := hne_pt q (right_mem_segment ℝ p q) hq
        have hj := Cslib.Polygonal.eventually_rayCrosses_endpoint_jump q p z hpq.ne.symm hq hre
        filter_upwards [hj] with w hw
        have hrcz : ¬ Cslib.Polygonal.RayCrosses p q z := by
          simp [Cslib.Polygonal.RayCrosses, hq, max_eq_right hpq.le]
        have hrcz' : ¬ Cslib.Polygonal.RayCrosses q p z := by
          rwa [Cslib.Polygonal.rayCrosses_reverse]
        simp only [signedRayCross, ↓reduceIte, hpne, false_and, hq.symm, true_and]
        by_cases hxr : z.re < q.re <;> by_cases hwm : z.im ≤ w.im <;>
          by_cases hrcw : Cslib.Polygonal.RayCrosses p q w
        · have hrcw' : Cslib.Polygonal.RayCrosses q p w :=
            (Cslib.Polygonal.rayCrosses_reverse q p w).mp hrcw
          simp [hrcz', hrcw', hxr, hwm] at hw
        · simp [hrcz, hrcw, not_lt.mpr hwm]
        · simp [hrcz, hrcw, hxr, lt_of_not_ge hwm]; linarith
        · have hrcw' : ¬ Cslib.Polygonal.RayCrosses q p w := by
            rwa [Cslib.Polygonal.rayCrosses_reverse]
          simp [hrcz', hrcw', hxr, hwm] at hw
        · have hrcw' : Cslib.Polygonal.RayCrosses q p w :=
            (Cslib.Polygonal.rayCrosses_reverse q p w).mp hrcw
          simp [hrcz', hrcw', hxr, hwm] at hw
        · simp [hrcz, hrcw, not_lt.mpr hwm]
        · have hrcw' : Cslib.Polygonal.RayCrosses q p w :=
            (Cslib.Polygonal.rayCrosses_reverse q p w).mp hrcw
          simp [hrcz', hrcw', hxr, hwm] at hw
        · simp [hrcz, hrcw, hxr, lt_of_not_ge hwm]
      · filter_upwards [Cslib.Polygonal.eventually_rayCrosses_iff_of_not_mem_segment p q z
            hp hq hzq] with w hw
        simp [signedRayCross, hw, Ne.symm hp, Ne.symm hq]
  rcases lt_trichotomy a.im b.im with hab | hab | hab
  · exact hup a b hab hz
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    rw [signedRayCross_of_im_eq hab w, signedRayCross_of_im_eq hab z, sub_self]
    by_cases hwm : w.im < z.im
    · simp only [hwm, ↓reduceIte]
      by_cases haz : a.im = z.im
      · have hbz : b.im = z.im := hab.symm.trans haz
        have hiff : z.re < b.re ↔ z.re < a.re := by
          constructor <;> intro hlt <;> by_contra hge
          · push Not at hge
            have hmem : z ∈ segment ℝ a b := by
              rw [segment_eq_image]
              by_cases habr : a.re = b.re
              · linarith
              · refine ⟨(z.re - a.re) / (b.re - a.re), ⟨?_, ?_⟩, ?_⟩
                · exact div_nonneg (by linarith) (by linarith)
                · exact (div_le_one (by linarith)).mpr (by linarith)
                · apply Complex.ext
                  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
                      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                    have hne : b.re - a.re ≠ 0 := by linarith
                    field_simp; ring
                  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
                      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, haz, hbz]
                    ring
            exact hz hmem
          · push Not at hge
            have hmem : z ∈ segment ℝ a b := by
              rw [segment_eq_image]
              by_cases habr : a.re = b.re
              · linarith
              · refine ⟨(a.re - z.re) / (a.re - b.re), ⟨?_, ?_⟩, ?_⟩
                · exact div_nonneg (by linarith) (by linarith)
                · exact (div_le_one (by linarith)).mpr (by linarith)
                · apply Complex.ext
                  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
                      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
                    have hne : a.re - b.re ≠ 0 := by linarith
                    field_simp; ring
                  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
                      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, haz, hbz]
                    ring
            exact hz hmem
        simp [haz, hbz, hiff]
      · have hbz : b.im ≠ z.im := fun h ↦ haz (hab.trans h)
        simp [haz, hbz]
    · simp [hwm]
  · have hz' : z ∉ segment ℝ b a := by rwa [segment_symm]
    filter_upwards [hup b a hab hz'] with w hw
    rw [signedRayCross_reverse a b w, signedRayCross_reverse a b z] at hw
    split_ifs at hw ⊢ <;> omega

end SignedRayCross

/-! ### Closed polygonal loops, trace, winding, and simplicity -/

section ClosedPolygon

/-- Polygon presentation of a vertex list `vs : List ℂ`. -/
def polyOfList (vs : List ℂ) : Polygon ℂ vs.length :=
  ⟨fun i ↦ vs[i.1]'i.2⟩

/-- Vertex lookup formula for `polyOfList`. -/
theorem polyOfList_apply (vs : List ℂ) (i : Fin vs.length) :
    polyOfList vs i = vs[i.1]'i.2 := by
  rfl

/-- Cyclic list of directed edges of a closed polygonal loop `vs : List ℂ`. -/
def polyEdges : List ℂ → List (ℂ × ℂ)
  | [] => []
  | v :: vs => (v :: vs).zip (vs ++ [v])

/-- `polyEdges` of the empty list is empty. -/
theorem polyEdges_nil : polyEdges [] = [] := by
  rfl

/-- `polyEdges` of a nonempty vertex list zips the list with its cyclic left-shift. -/
theorem polyEdges_cons (v : ℂ) (vs : List ℂ) :
    polyEdges (v :: vs) = (v :: vs).zip (vs ++ [v]) := by
  rfl

@[simp]
theorem length_polyEdges (vs : List ℂ) : (polyEdges vs).length = vs.length := by
  cases vs with
  | nil => simp [polyEdges]
  | cons v vs => simp [polyEdges]

/-- Value of `finRotate n i` when `i + 1 < n`. -/
theorem finRotate_val_of_lt {n : ℕ} (i : Fin n) (hlt : i.1 + 1 < n) :
    (finRotate n i).1 = i.1 + 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hlt' : i.1 < k := Nat.lt_of_succ_lt_succ hlt
    have heq := finRotate_of_lt hlt'
    exact congrArg Fin.val heq

private theorem isCompact_segment' (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) • a + θ • b)

private theorem lineMap_mem_segment' (a b : ℂ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    AffineMap.lineMap a b t ∈ segment ℝ a b := by
  rw [segment_eq_image]
  refine ⟨t, ht, ?_⟩
  change (1 - t) • a + t • b = AffineMap.lineMap a b t
  rw [AffineMap.lineMap_apply_module', sub_smul, one_smul, smul_sub]
  abel

theorem getElem_polyEdges (vs : List ℂ) (i : ℕ) (hi : i < vs.length) :
    (polyEdges vs)[i]'(by rw [length_polyEdges]; exact hi) =
      (polyOfList vs ⟨i, hi⟩, polyOfList vs (finRotate vs.length ⟨i, hi⟩)) := by
  cases vs with
  | nil => simp at hi
  | cons v t =>
    simp only [polyEdges, List.getElem_zip, polyOfList]
    apply Prod.ext
    · rfl
    · by_cases hlast : i < t.length
      · have hrot : (finRotate (t.length + 1) ⟨i, hi⟩).1 = i + 1 :=
          finRotate_val_of_lt ⟨i, hi⟩ (Nat.add_lt_add_right hlast 1)
        change (t ++ [v])[i]'(by simp; omega) = (v :: t)[(finRotate (t.length + 1) ⟨i, hi⟩).1]'_
        rw [List.getElem_append_left hlast]
        have hidx : (v :: t)[(finRotate (t.length + 1) ⟨i, hi⟩).1]'(finRotate _ _).2 =
            (v :: t)[i + 1]'(by simp; omega) := by congr 1
        rw [hidx, List.getElem_cons_succ]
      · have hieq : i = t.length := by simp at hi; omega
        have hrot : (finRotate (t.length + 1) ⟨i, hi⟩).1 = 0 := by
          have hfin : (⟨i, hi⟩ : Fin (t.length + 1)) = Fin.last t.length := Fin.ext hieq
          rw [hfin, finRotate_last]; rfl
        change (t ++ [v])[i]'(by simp; omega) = (v :: t)[(finRotate (t.length + 1) ⟨i, hi⟩).1]'_
        have hidx : (v :: t)[(finRotate (t.length + 1) ⟨i, hi⟩).1]'(finRotate _ _).2 =
            (v :: t)[0]'(by simp) := by congr 1
        rw [hidx, List.getElem_cons_zero]
        have hge : t.length ≤ i := by omega
        rw [List.getElem_append_right hge]
        simp [hieq]

/-- Planar trace of a closed polygonal loop `vs : List ℂ`. -/
noncomputable def polyTrace (vs : List ℂ) : Set ℂ :=
  (polyOfList vs).boundary ℝ

theorem polyTrace_eq_biUnion_polyEdges (vs : List ℂ) :
    polyTrace vs = ⋃ e ∈ polyEdges vs, segment ℝ e.1 e.2 := by
  ext z
  simp only [polyTrace, Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment,
    Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(polyEdges vs)[i.1]'(by rw [length_polyEdges]; exact i.2), List.getElem_mem _, ?_⟩
    rw [getElem_polyEdges vs i.1 i.2]
    exact hi
  · rintro ⟨e, he, hze⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hi' : i < vs.length := by rwa [length_polyEdges] at hi
    rw [getElem_polyEdges vs i hi'] at hze
    exact ⟨⟨i, hi'⟩, hze⟩

theorem isCompact_polyTrace (vs : List ℂ) : IsCompact (polyTrace vs) := by
  rw [polyTrace_eq_biUnion_polyEdges]
  exact (polyEdges vs).finite_toSet.isCompact_biUnion fun e _ ↦ isCompact_segment' e.1 e.2

/-- Signed horizontal ray-crossing winding number of a closed polygonal loop `vs` around `z`. -/
noncomputable def polySignedWind (vs : List ℂ) (z : ℂ) : ℤ :=
  ((polyEdges vs).map fun e ↦ signedRayCross e.1 e.2 z).sum

/-- Sum-over-edges evaluation formula for `polySignedWind`. -/
theorem polySignedWind_eq_sum_map (vs : List ℂ) (z : ℂ) :
    polySignedWind vs z = ((polyEdges vs).map fun e ↦ signedRayCross e.1 e.2 z).sum := by
  rfl

theorem polySignedWind_eq_sum_fin (vs : List ℂ) (z : ℂ) :
    polySignedWind vs z =
      ∑ i : Fin vs.length,
        signedRayCross (polyOfList vs i) (polyOfList vs (finRotate vs.length i)) z := by
  have haux : ∀ (L : List (ℂ × ℂ)) (f : ℂ × ℂ → ℤ),
      (L.map f).sum = ∑ i : Fin L.length, f (L[i.1]'i.2) := by
    intro L f
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, ih]
      change f a + ∑ i : Fin t.length, f (t[i.1]'i.2) =
        ∑ i : Fin (t.length + 1), f ((a :: t)[i.1]'i.2)
      rw [Fin.sum_univ_succ]
      simp
  rw [polySignedWind, haux]
  refine Finset.sum_equiv (finCongr (length_polyEdges vs)) (fun _ ↦ by simp) fun i _ ↦ ?_
  have hi' : i.1 < vs.length := (length_polyEdges vs) ▸ i.2
  change signedRayCross ((polyEdges vs)[i.1]'i.2).1 ((polyEdges vs)[i.1]'i.2).2 z = _
  rw [getElem_polyEdges vs i.1 hi']
  rfl

/-- `polySignedWind vs` vanishes for all points sufficiently far to the right. -/
theorem exists_forall_polySignedWind_eq_zero (vs : List ℂ) :
    ∃ R : ℝ, ∀ z : ℂ, R < z.re → polySignedWind vs z = 0 := by
  let R : ℝ := ((vs.map fun v ↦ |v.re|).sum) + 1
  refine ⟨R, fun z hz ↦ ?_⟩
  rw [polySignedWind_eq_sum_fin]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  apply signedRayCross_eq_zero_of_max_re_le
  have hle_sum : ∀ v ∈ vs, v.re ≤ (vs.map fun w ↦ |w.re|).sum := by
    intro v hv
    have habs : v.re ≤ |v.re| := le_abs_self v.re
    have hmem : |v.re| ∈ vs.map fun w ↦ |w.re| := List.mem_map.mpr ⟨v, hv, rfl⟩
    have hnn : ∀ x ∈ vs.map fun w ↦ |w.re|, (0 : ℝ) ≤ x := by
      intro x hx; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg _
    have h1 : |v.re| ≤ (vs.map fun w ↦ |w.re|).sum := List.single_le_sum hnn _ hmem
    linarith
  have h1 : (polyOfList vs i).re ≤ R := by
    have := hle_sum _ (List.getElem_mem i.2)
    rw [polyOfList_apply]; dsimp [R]; linarith
  have h2 : (polyOfList vs (finRotate vs.length i)).re ≤ R := by
    have := hle_sum _ (List.getElem_mem (finRotate vs.length i).2)
    rw [polyOfList_apply]; dsimp [R]; linarith
  exact (max_le h1 h2).trans hz.le

/-- `polySignedWind vs` is locally constant at every point off `polyTrace vs`. -/
theorem eventually_polySignedWind_eq (vs : List ℂ) {z : ℂ} (hz : z ∉ polyTrace vs) :
    ∀ᶠ w in 𝓝 z, polySignedWind vs w = polySignedWind vs z := by
  classical
  have hedge_not : ∀ i : Fin vs.length,
      z ∉ segment ℝ (polyOfList vs i) (polyOfList vs (finRotate vs.length i)) := by
    intro i hmem
    apply hz
    rw [polyTrace, Polygon.boundary, Set.mem_iUnion]
    exact ⟨i, by rwa [Polygon.edgeSet, affineSegment_eq_segment]⟩
  have hall : ∀ᶠ w in 𝓝 z, ∀ i : Fin vs.length,
      signedRayCross (polyOfList vs i) (polyOfList vs (finRotate vs.length i)) w -
        signedRayCross (polyOfList vs i) (polyOfList vs (finRotate vs.length i)) z =
      if w.im < z.im then
        (if (polyOfList vs (finRotate vs.length i)).im = z.im ∧
            z.re < (polyOfList vs (finRotate vs.length i)).re then (1 : ℤ) else 0) -
        (if (polyOfList vs i).im = z.im ∧ z.re < (polyOfList vs i).re then (1 : ℤ) else 0)
      else 0 :=
    Filter.eventually_all.mpr fun i ↦
      eventually_signedRayCross_sub _ _ z (hedge_not i)
  filter_upwards [hall] with w hw
  have hdiff : polySignedWind vs w - polySignedWind vs z = 0 := by
    rw [polySignedWind_eq_sum_fin, polySignedWind_eq_sum_fin, ← Finset.sum_sub_distrib]
    have hsum : ∑ i : Fin vs.length,
        (signedRayCross (polyOfList vs i) (polyOfList vs (finRotate vs.length i)) w -
          signedRayCross (polyOfList vs i) (polyOfList vs (finRotate vs.length i)) z) =
        ∑ i : Fin vs.length,
          if w.im < z.im then
            (if (polyOfList vs (finRotate vs.length i)).im = z.im ∧
                z.re < (polyOfList vs (finRotate vs.length i)).re then (1 : ℤ) else 0) -
            (if (polyOfList vs i).im = z.im ∧ z.re < (polyOfList vs i).re then (1 : ℤ) else 0)
          else 0 := Finset.sum_congr rfl fun i _ ↦ hw i
    rw [hsum]
    by_cases hwm : w.im < z.im
    · simp only [hwm, ↓reduceIte, Finset.sum_sub_distrib]
      let f : Fin vs.length → ℤ := fun i ↦
        if (polyOfList vs i).im = z.im ∧ z.re < (polyOfList vs i).re then 1 else 0
      have hrot : ∑ i : Fin vs.length, f (finRotate vs.length i) = ∑ i : Fin vs.length, f i :=
        Fintype.sum_equiv (finRotate vs.length) _ _ fun _ ↦ rfl
      exact sub_eq_zero.mpr hrot
    · simp [hwm]
  omega

/-- Any point with nonzero polygonal winding number lies in the filled hull of the trace. -/
theorem mem_filledHull_of_polySignedWind_ne_zero (vs : List ℂ) {z : ℂ}
    (hw : polySignedWind vs z ≠ 0) :
    z ∈ TauCeti.filledHull (polyTrace vs) := by
  by_contra hout
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hconn : IsConnected (TauCeti.filledHull (polyTrace vs))ᶜ :=
    TauCeti.isConnected_compl_filledHull hrank (isCompact_polyTrace vs).isBounded
  let U := (TauCeti.filledHull (polyTrace vs))ᶜ
  let S₀ := {w : ℂ | polySignedWind vs w = 0}
  let S₁ := {w : ℂ | polySignedWind vs w ≠ 0}
  have hopen₀ : IsOpen (U ∩ S₀) := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwU, hw0⟩
    have hw_not_trace : w ∉ polyTrace vs := fun h ↦ hwU (TauCeti.subset_filledHull h)
    have hUopen : IsOpen U := (isCompact_polyTrace vs).isClosed.isClosed_filledHull.isOpen_compl
    filter_upwards [hUopen.mem_nhds hwU, eventually_polySignedWind_eq vs hw_not_trace]
      with y hyU hyw
    exact ⟨hyU, hyw.trans hw0⟩
  have hopen₁ : IsOpen (U ∩ S₁) := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwU, hw1⟩
    have hw_not_trace : w ∉ polyTrace vs := fun h ↦ hwU (TauCeti.subset_filledHull h)
    have hUopen : IsOpen U := (isCompact_polyTrace vs).isClosed.isClosed_filledHull.isOpen_compl
    filter_upwards [hUopen.mem_nhds hwU, eventually_polySignedWind_eq vs hw_not_trace]
      with y hyU hyw
    exact ⟨hyU, show polySignedWind vs y ≠ 0 from fun h ↦ hw1 (hyw.symm.trans h)⟩
  obtain ⟨R₁, hR₁⟩ := exists_forall_polySignedWind_eq_zero vs
  obtain ⟨R₂, hR₂⟩ := (TauCeti.isBounded_filledHull.mpr
    (isCompact_polyTrace vs).isBounded).subset_closedBall (0 : ℂ)
  let R := max R₁ R₂ + 1
  let wFar : ℂ := ⟨R, 0⟩
  have hwFar_U : wFar ∈ U := by
    intro hmem
    have hle := hR₂ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hle
    have hre : R ≤ ‖wFar‖ := by
      simpa [wFar] using Complex.re_le_norm wFar
    have : R₂ < R := by dsimp [R]; linarith [le_max_right R₁ R₂]
    linarith
  have hwFar_0 : wFar ∈ S₀ := hR₁ wFar (by simp [wFar, R]; linarith [le_max_left R₁ R₂])
  have hcov : U ⊆ (U ∩ S₀) ∪ (U ∩ S₁) := by
    intro w hwU
    by_cases h0 : polySignedWind vs w = 0
    · exact Or.inl ⟨hwU, h0⟩
    · exact Or.inr ⟨hwU, h0⟩
  have hne0 : (U ∩ (U ∩ S₀)).Nonempty := ⟨wFar, hwFar_U, hwFar_U, hwFar_0⟩
  have hne1 : (U ∩ (U ∩ S₁)).Nonempty := ⟨z, hout, hout, hw⟩
  obtain ⟨y, _, ⟨_, hy0⟩, ⟨_, hy1⟩⟩ := hconn.isPreconnected _ _ hopen₀ hopen₁ hcov hne0 hne1
  exact hy1 hy0

/-- Nonzero winding number off the trace implies geometric enclosure (`IsEnclosed`). -/
theorem isEnclosed_of_polySignedWind_ne_zero (vs : List ℂ) {z : ℂ}
    (hz : z ∉ polyTrace vs) (hw : polySignedWind vs z ≠ 0) :
    IsEnclosed (polyTrace vs) z :=
  (isEnclosed_iff_isBounded_connectedComponentIn _ _).mpr
    ⟨TauCeti.mem_filledHull_iff.mp (mem_filledHull_of_polySignedWind_ne_zero vs hw), hz⟩

/-- A vertex list `vs : List ℂ` defines a **simple polygon** when `3 ≤ vs.length` and
`polyOfList vs` satisfies `Polygon.IsSimple ℝ`. -/
def IsSimplePoly (vs : List ℂ) : Prop :=
  3 ≤ vs.length ∧ (polyOfList vs).IsSimple ℝ

/-- Characterization of `IsSimplePoly`. -/
theorem isSimplePoly_iff (vs : List ℂ) :
    IsSimplePoly vs ↔ 3 ≤ vs.length ∧ (polyOfList vs).IsSimple ℝ := by
  rfl

theorem IsSimplePoly.isJordanCurve {vs : List ℂ} (h : IsSimplePoly vs) :
    TauCeti.IsJordanCurve (polyTrace vs) := by
  have : NeZero vs.length := ⟨by have := h.1; omega⟩
  exact h.2.isJordanCurve_boundary

/-- `polySignedWind vs` is constant on every connected component of `(polyTrace vs)ᶜ`. -/
theorem polySignedWind_eq_of_mem_connectedComponentIn (vs : List ℂ) {x y : ℂ}
    (hx : x ∉ polyTrace vs) (hy : y ∈ connectedComponentIn (polyTrace vs)ᶜ x) :
    polySignedWind vs y = polySignedWind vs x := by
  by_contra hne
  let C := connectedComponentIn (polyTrace vs)ᶜ x
  have hC_open : IsOpen C :=
    (isCompact_polyTrace vs).isClosed.isOpen_compl.connectedComponentIn
  let A := C ∩ {w : ℂ | polySignedWind vs w = polySignedWind vs x}
  let B := C ∩ {w : ℂ | polySignedWind vs w ≠ polySignedWind vs x}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwC, hww⟩
    have hwnot : w ∉ polyTrace vs := connectedComponentIn_subset (polyTrace vs)ᶜ x hwC
    filter_upwards [hC_open.mem_nhds hwC, eventually_polySignedWind_eq vs hwnot] with u huC huw
    exact ⟨huC, huw.trans hww⟩
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwC, hww⟩
    have hwnot : w ∉ polyTrace vs := connectedComponentIn_subset (polyTrace vs)ᶜ x hwC
    filter_upwards [hC_open.mem_nhds hwC, eventually_polySignedWind_eq vs hwnot] with u huC huw
    exact ⟨huC, show polySignedWind vs u ≠ polySignedWind vs x from fun h ↦ hww (huw.symm.trans h)⟩
  have hcov : C ⊆ A ∪ B := fun w hwC ↦ by
    by_cases he : polySignedWind vs w = polySignedWind vs x
    · exact Or.inl ⟨hwC, he⟩
    · exact Or.inr ⟨hwC, he⟩
  have hxC : x ∈ C := mem_connectedComponentIn hx
  obtain ⟨w, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ :=
    isPreconnected_connectedComponentIn A B hA_open hB_open hcov
      ⟨x, hxC, hxC, rfl⟩ ⟨y, hy, hy, hne⟩
  exact h2 h1

/-- Every simple polygon has a unique bounded complementary component, on which `polySignedWind`
is constant and equals `±1`. -/
theorem polySignedWind_simple_dichotomy {vs : List ℂ} (h : IsSimplePoly vs) :
    (∀ x ∈ TauCeti.filledHull (polyTrace vs) \ polyTrace vs,
      ∀ y ∈ TauCeti.filledHull (polyTrace vs) \ polyTrace vs,
        polySignedWind vs x = polySignedWind vs y) ∧
    (∀ z ∉ polyTrace vs, |polySignedWind vs z| ≤ 1) := by
  have hJ : TauCeti.IsJordanCurve (polyTrace vs) := h.isJordanCurve
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  obtain ⟨z₀, hz₀_fh, hz₀_not⟩ := hJ.nonempty_filledHull_sdiff
  -- `polyOfList vs` must have at least one non-horizontal edge.
  have hex_nonhoriz : ∃ i₀ : Fin vs.length,
      (polyOfList vs i₀).im ≠ (polyOfList vs (finRotate vs.length i₀)).im := by
    by_contra hall_eq
    push Not at hall_eq
    have hpos : 0 < vs.length := by have := h.1; omega
    let y₀ : ℝ := (polyOfList vs ⟨0, hpos⟩).im
    have him_const : ∀ i : Fin vs.length, (polyOfList vs i).im = y₀ := by
      intro ⟨k, hk⟩
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk' : k < vs.length := by omega
        have hrot : finRotate vs.length ⟨k, hk'⟩ = ⟨k + 1, hk⟩ :=
          Fin.ext (finRotate_val_of_lt ⟨k, hk'⟩ hk)
        have hstep := hall_eq ⟨k, hk'⟩
        rw [hrot] at hstep
        exact hstep.symm.trans (ih hk')
    have htrace_sub : polyTrace vs ⊆ {w : ℂ | w.im = y₀} := by
      intro w hw
      rw [polyTrace, Polygon.boundary, Set.mem_iUnion] at hw
      obtain ⟨i, hi⟩ := hw
      rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image] at hi
      obtain ⟨t, _, rfl⟩ := hi
      simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him_const i,
        him_const (finRotate vs.length i)]
      ring
    have hline_convex : Convex ℝ {w : ℂ | w.im = y₀} := by
      intro a ha b hb s t _ _ hst
      simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at ha hb ⊢
      rw [ha, hb]; linear_combination y₀ * hst
    have hline_closed : IsClosed {w : ℂ | w.im = y₀} :=
      isClosed_eq Complex.continuous_im continuous_const
    have hfh_sub : TauCeti.filledHull (polyTrace vs) ⊆ {w : ℂ | w.im = y₀} := by
      have hne : (polyTrace vs).Nonempty := ⟨polyOfList vs ⟨0, hpos⟩, by
        rw [polyTrace, Polygon.boundary, Set.mem_iUnion]
        exact ⟨⟨0, hpos⟩, Polygon.apply_mem_edgeSet_self ℝ _ _⟩⟩
      exact (TauCeti.filledHull_subset_closedConvexHull hne).trans
        (closedConvexHull_min htrace_sub hline_convex hline_closed)
    have hC0_open : IsOpen (connectedComponentIn (polyTrace vs)ᶜ z₀) :=
      (isCompact_polyTrace vs).isClosed.isOpen_compl.connectedComponentIn
    have hC0_sub : connectedComponentIn (polyTrace vs)ᶜ z₀ ⊆ TauCeti.filledHull (polyTrace vs) := by
      intro w hw
      rw [TauCeti.mem_filledHull_iff, ← connectedComponentIn_eq hw]
      exact TauCeti.mem_filledHull_iff.mp hz₀_fh
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hC0_open z₀ (mem_connectedComponentIn hz₀_not)
    let z' : ℂ := z₀ + Complex.ofReal (δ / 2) * Complex.I
    have hz'_ball : z' ∈ Metric.ball z₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z' - z₀ = Complex.ofReal (δ / 2) * Complex.I := by simp [z']
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    have hz_im : z₀.im = y₀ := hfh_sub hz₀_fh
    have hz'_im : z'.im = y₀ := hfh_sub (hC0_sub (hball hz'_ball))
    simp only [z', Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hz_im] at hz'_im
    linarith
  -- Pick a non-horizontal edge `i₀` and an interior point `p` avoiding all vertex heights.
  obtain ⟨i₀, hi₀⟩ := hex_nonhoriz
  let a := polyOfList vs i₀
  let b := polyOfList vs (finRotate vs.length i₀)
  have hbad_fin : ((Finset.univ : Finset (Fin vs.length)).image
      fun j ↦ ((polyOfList vs j).im - a.im) / (b.im - a.im) : Set ℝ).Finite :=
    Finset.finite_toSet _
  have hIoo_inf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨t, ht_Ioo, ht_good⟩ := (hIoo_inf.sdiff hbad_fin).nonempty
  let p : ℂ := AffineMap.lineMap a b t
  have hp_trace : p ∈ polyTrace vs := by
    rw [polyTrace, Polygon.boundary, Set.mem_iUnion]
    exact ⟨i₀, by rw [Polygon.edgeSet, affineSegment_eq_segment]; exact
      lineMap_mem_segment' a b ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩⟩
  have hp_im_ne : ∀ j : Fin vs.length, p.im ≠ (polyOfList vs j).im := by
    intro j heq
    apply ht_good
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨j, ?_⟩
    have hlin := Cslib.Polygonal.lineMap_im a b t
    have hden : b.im - a.im ≠ 0 := sub_ne_zero.mpr (Ne.symm hi₀)
    rw [div_eq_iff hden]
    linarith
  have hp_not_other : ∀ j : Fin vs.length, j ≠ i₀ →
      p ∉ segment ℝ (polyOfList vs j) (polyOfList vs (finRotate vs.length j)) := by
    intro j hj hmem_j
    have hp_i₀ : p ∈ (polyOfList vs).edgeSet ℝ i₀ := by
      rw [Polygon.edgeSet, affineSegment_eq_segment]
      exact lineMap_mem_segment' a b ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
    have hp_j : p ∈ (polyOfList vs).edgeSet ℝ j := by
      rwa [Polygon.edgeSet, affineSegment_eq_segment]
    rcases h.2.eq_vertex_of_mem_edgeSet hj hp_j hp_i₀ with ⟨_, heq⟩ | ⟨_, heq⟩
    · exact hp_im_ne i₀ (congrArg Complex.im heq)
    · exact hp_im_ne j (congrArg Complex.im heq)
  have hp_re_eq : p.re = Cslib.Polygonal.horizontalIntercept a b p.im := by
    have hlin_im : p.im = a.im + t * (b.im - a.im) := Cslib.Polygonal.lineMap_im a b t
    have hden : b.im - a.im ≠ 0 := sub_ne_zero.mpr (Ne.symm hi₀)
    have ht_eq : (p.im - a.im) / (b.im - a.im) = t := (div_eq_iff hden).mpr (by linarith)
    rw [Cslib.Polygonal.horizontalIntercept, ht_eq]
    simp only [p, AffineMap.lineMap_apply_module', Complex.add_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hp_im_range : min a.im b.im < p.im ∧ p.im < max a.im b.im := by
    have hlin_im := Cslib.Polygonal.lineMap_im a b t
    rcases lt_or_gt_of_ne hi₀ with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨by nlinarith [ht_Ioo.1], by nlinarith [ht_Ioo.2]⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact ⟨by nlinarith [ht_Ioo.2], by nlinarith [ht_Ioo.1]⟩
  have hother_ev : ∀ᶠ w in 𝓝 p, ∀ j : Fin vs.length, j ≠ i₀ →
      signedRayCross (polyOfList vs j) (polyOfList vs (finRotate vs.length j)) w =
        signedRayCross (polyOfList vs j) (polyOfList vs (finRotate vs.length j)) p := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    by_cases hj : j = i₀
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hj h
    · filter_upwards [eventually_signedRayCross_sub _ _ p (hp_not_other j hj)] with w hw _
      have h1 : (polyOfList vs j).im ≠ p.im := (hp_im_ne j).symm
      have h2 : (polyOfList vs (finRotate vs.length j)).im ≠ p.im :=
        (hp_im_ne (finRotate vs.length j)).symm
      simp only [h1, h2, false_and, ↓reduceIte, sub_self, ite_self] at hw
      omega
  have hother_not_mem : ∀ᶠ w in 𝓝 p, ∀ j : Fin vs.length, j ≠ i₀ →
      w ∉ segment ℝ (polyOfList vs j) (polyOfList vs (finRotate vs.length j)) := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    by_cases hj : j = i₀
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hj h
    · have hopen : IsOpen (segment ℝ (polyOfList vs j)
          (polyOfList vs (finRotate vs.length j)))ᶜ :=
        (isCompact_segment' _ _).isClosed.isOpen_compl
      filter_upwards [hopen.mem_nhds (hp_not_other j hj)] with w hw _
      exact hw
  obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ := Metric.eventually_nhds_iff.mp (hother_ev.and hother_not_mem)
  have hpa_pos : 0 < ‖p - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq ↦
    hp_im_ne i₀ (congrArg Complex.im heq)))
  have hpb_pos : 0 < ‖p - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq ↦
    hp_im_ne (finRotate vs.length i₀) (congrArg Complex.im heq)))
  set δ : ℝ := min δ₀ (min ‖p - a‖ ‖p - b‖)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min hpa_pos hpb_pos)
  have hδ_spec : ∀ {w : ℂ}, dist w p < δ →
      (∀ j : Fin vs.length, j ≠ i₀ →
        signedRayCross (polyOfList vs j) (polyOfList vs (finRotate vs.length j)) w =
          signedRayCross (polyOfList vs j) (polyOfList vs (finRotate vs.length j)) p) ∧
      (∀ j : Fin vs.length, j ≠ i₀ →
        w ∉ segment ℝ (polyOfList vs j) (polyOfList vs (finRotate vs.length j))) :=
    fun hw ↦ hδ₀_spec (lt_of_lt_of_le hw (min_le_left _ _))
  -- Signed side function relative to the directed edge `a → b`.
  let side : ℂ → ℝ := fun w ↦ (b - a).re * (w - p).im - (b - a).im * (w - p).re
  let Hpos : Set ℂ := {w : ℂ | dist w p < δ ∧ 0 < side w}
  let Hneg : Set ℂ := {w : ℂ | dist w p < δ ∧ side w < 0}
  have hside_seg : ∀ w ∈ segment ℝ a b, side w = 0 := by
    intro w hw
    rw [segment_eq_image] at hw
    obtain ⟨s, _, rfl⟩ := hw
    have hw_sub : ((1 - s) • a + s • b) - p = (s - t) • (b - a) := by
      simp only [p, AffineMap.lineMap_apply_module', sub_smul, one_smul, smul_sub]; abel
    dsimp only [side]
    rw [hw_sub]
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hHpos_sub : Hpos ⊆ (polyTrace vs)ᶜ := by
    intro w ⟨hwδ, hws⟩ hmem
    rw [polyTrace, Polygon.boundary, Set.mem_iUnion] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [Polygon.edgeSet, affineSegment_eq_segment] at hj
    by_cases hji : j = i₀
    · subst hji; linarith [hside_seg w hj]
    · exact (hδ_spec hwδ).2 j hji hj
  have hHneg_sub : Hneg ⊆ (polyTrace vs)ᶜ := by
    intro w ⟨hwδ, hws⟩ hmem
    rw [polyTrace, Polygon.boundary, Set.mem_iUnion] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [Polygon.edgeSet, affineSegment_eq_segment] at hj
    by_cases hji : j = i₀
    · subst hji; linarith [hside_seg w hj]
    · exact (hδ_spec hwδ).2 j hji hj
  have hside_comb : ∀ {u v : ℂ} {r s : ℝ}, r + s = 1 →
      side (r • u + s • v) = r * side u + s * side v := by
    intro u v r s hrs
    have h1 : (r • u + s • v) - p = r • (u - p) + s • (v - p) := by
      calc (r • u + s • v) - p = (r • u + s • v) - (r + s) • p := by rw [hrs, one_smul]
        _ = r • (u - p) + s • (v - p) := by rw [add_smul, smul_sub, smul_sub]; abel
    dsimp only [side]
    rw [h1]
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hHpos_conv : Convex ℝ Hpos := by
    intro u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ r s hr hs hrs
    refine ⟨Metric.mem_ball.mp (convex_ball p δ (Metric.mem_ball.mpr hu1)
      (Metric.mem_ball.mpr hv1) hr hs hrs), ?_⟩
    rw [hside_comb hrs]
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · have hs1 : s = 1 := by linarith
      rw [zero_mul, zero_add, hs1, one_mul]; exact hv2
    · nlinarith
  have hHneg_conv : Convex ℝ Hneg := by
    intro u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ r s hr hs hrs
    refine ⟨Metric.mem_ball.mp (convex_ball p δ (Metric.mem_ball.mpr hu1)
      (Metric.mem_ball.mpr hv1) hr hs hrs), ?_⟩
    rw [hside_comb hrs]
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · have hs1 : s = 1 := by linarith
      rw [zero_mul, zero_add, hs1, one_mul]; exact hv2
    · nlinarith
  -- Every `w ∈ ball p δ \ polyTrace vs` has `side w ≠ 0`, hence lies in `Hpos` or `Hneg`!
  have hball_dich : ∀ w : ℂ, dist w p < δ → w ∉ polyTrace vs → w ∈ Hpos ∨ w ∈ Hneg := by
    intro w hwδ hwnot
    rcases lt_trichotomy (0 : ℝ) (side w) with hpos | hzero | hneg
    · exact Or.inl ⟨hwδ, hpos⟩
    · exfalso
      apply hwnot
      rw [polyTrace, Polygon.boundary, Set.mem_iUnion]
      refine ⟨i₀, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment]
      have hba_ne : b - a ≠ 0 := fun h0 ↦ hi₀ (congrArg Complex.im (sub_eq_zero.mp h0)).symm
      have hnsq : 0 < (b - a).re ^ 2 + (b - a).im ^ 2 := by
        have : 0 < Complex.normSq (b - a) := Complex.normSq_pos.mpr hba_ne
        simpa [Complex.normSq_apply, sq] using this
      set lam : ℝ := ((b - a).re * (w - p).re + (b - a).im * (w - p).im) /
          ((b - a).re ^ 2 + (b - a).im ^ 2)
      have hwp_eq : w - p = lam • (b - a) := by
        apply Complex.ext
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, lam]
          dsimp only [side] at hzero
          have hden : (b - a).re ^ 2 + (b - a).im ^ 2 ≠ 0 := hnsq.ne'
          rw [div_mul_eq_mul_div, eq_div_iff hden]
          linear_combination (b - a).im * hzero
        · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, lam]
          dsimp only [side] at hzero
          have hden : (b - a).re ^ 2 + (b - a).im ^ 2 ≠ 0 := hnsq.ne'
          rw [div_mul_eq_mul_div, eq_div_iff hden]
          linear_combination -(b - a).re * hzero
      have hpa_eq : p - a = t • (b - a) := by
        simp only [p, AffineMap.lineMap_apply_module']; abel
      have hpb_eq : b - p = (1 - t) • (b - a) := by
        simp only [p, AffineMap.lineMap_apply_module', sub_smul, one_smul]; abel
      have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr hba_ne
      have hlam_norm : |lam| * ‖b - a‖ < δ := by
        have := hwδ
        rw [dist_eq_norm, hwp_eq, norm_smul, Real.norm_eq_abs] at this
        exact this
      have hlt_t : |lam| < t := by
        have h1 : δ ≤ ‖p - a‖ := (min_le_right _ _).trans (min_le_left _ _)
        rw [hpa_eq, norm_smul, Real.norm_of_nonneg ht_Ioo.1.le] at h1
        nlinarith
      have hlt_1mt : |lam| < 1 - t := by
        have h1 : δ ≤ ‖p - b‖ := (min_le_right _ _).trans (min_le_right _ _)
        rw [norm_sub_rev, hpb_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_Ioo.2.le)] at h1
        nlinarith
      have hmem_s : t + lam ∈ Set.Icc (0 : ℝ) 1 := by
        rw [abs_lt] at hlt_t hlt_1mt
        exact ⟨by linarith, by linarith⟩
      have hw_line : AffineMap.lineMap a b (t + lam) = w := by
        rw [AffineMap.lineMap_apply_module', add_smul, ← hwp_eq]
        simp only [p, AffineMap.lineMap_apply_module']; abel
      rw [← hw_line]
      exact lineMap_mem_segment' a b hmem_s
    · exact Or.inr ⟨hwδ, hneg⟩
  -- Every component `connectedComponentIn (polyTrace vs)ᶜ w` contains either `Hpos` or `Hneg`!
  have hcomp_contains : ∀ {w : ℂ}, w ∉ polyTrace vs →
      Hpos ⊆ connectedComponentIn (polyTrace vs)ᶜ w ∨
      Hneg ⊆ connectedComponentIn (polyTrace vs)ᶜ w := by
    intro w hw
    have hp_cl : p ∈ closure (connectedComponentIn (polyTrace vs)ᶜ w) := by
      have := hJ.frontier_connectedComponentIn hw
      rw [← this] at hp_trace
      exact hp_trace.1
    obtain ⟨q, hq_comp, hq_ball⟩ := Metric.mem_closure_iff.mp hp_cl δ hδ_pos
    have hq_not : q ∉ polyTrace vs :=
      connectedComponentIn_subset (polyTrace vs)ᶜ w hq_comp
    rw [dist_comm] at hq_ball
    rcases hball_dich q hq_ball hq_not with hqp | hqn
    · left
      rw [connectedComponentIn_eq hq_comp]
      exact hHpos_conv.isPreconnected.subset_connectedComponentIn hqp hHpos_sub
    · right
      rw [connectedComponentIn_eq hq_comp]
      exact hHneg_conv.isPreconnected.subset_connectedComponentIn hqn hHneg_sub
  -- Pick `pL = p - δ/2` and `pR = p + δ/2`: one lies in `Hpos` and the other in `Hneg`, and
  -- `polySignedWind vs pL - polySignedWind vs pR = ±1`.
  let pL : ℂ := p - Complex.ofReal (δ / 2)
  let pR : ℂ := p + Complex.ofReal (δ / 2)
  have hdistL : dist pL p < δ := by
    rw [dist_eq_norm, show pL - p = -Complex.ofReal (δ / 2) by simp [pL], norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hdistR : dist pR p < δ := by
    rw [dist_eq_norm, show pR - p = Complex.ofReal (δ / 2) by simp [pR],
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hsideL : side pL = (b.im - a.im) * (δ / 2) := by
    have hsub : pL - p = -((δ / 2 : ℝ) : ℂ) := by simp [pL]
    dsimp only [side]; rw [hsub]
    simp only [Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hsideR : side pR = -(b.im - a.im) * (δ / 2) := by
    have hsub : pR - p = ((δ / 2 : ℝ) : ℂ) := by simp [pR]
    dsimp only [side]; rw [hsub]
    simp only [Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hpLR_half : (pL ∈ Hpos ∧ pR ∈ Hneg) ∨ (pR ∈ Hpos ∧ pL ∈ Hneg) := by
    rcases lt_or_gt_of_ne hi₀ with hlt | hgt
    · left; exact ⟨⟨hdistL, by rw [hsideL]; nlinarith⟩, ⟨hdistR, by rw [hsideR]; nlinarith⟩⟩
    · right; exact ⟨⟨hdistR, by rw [hsideR]; nlinarith⟩, ⟨hdistL, by rw [hsideL]; nlinarith⟩⟩
  have hHpos_ne : Hpos.Nonempty := by
    rcases hpLR_half with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact ⟨_, h1⟩
  have hHneg_ne : Hneg.Nonempty := by
    rcases hpLR_half with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact ⟨_, h2⟩
  -- Unbounded component `(filledHull (polyTrace vs))ᶜ` contains either `Hpos` or `Hneg`.
  obtain ⟨wFar, hwFar⟩ := TauCeti.nonempty_compl_filledHull (isCompact_polyTrace vs).isBounded
  have hwFar_not : wFar ∉ polyTrace vs := fun hm ↦ hwFar (TauCeti.subset_filledHull hm)
  have hUinf_eq : (TauCeti.filledHull (polyTrace vs))ᶜ =
      connectedComponentIn (polyTrace vs)ᶜ wFar :=
    TauCeti.compl_filledHull_eq_connectedComponentIn hrank (isCompact_polyTrace vs).isBounded hwFar
  have hUinf_half : Hpos ⊆ (TauCeti.filledHull (polyTrace vs))ᶜ ∨
      Hneg ⊆ (TauCeti.filledHull (polyTrace vs))ᶜ := by
    rw [hUinf_eq]; exact hcomp_contains hwFar_not
  -- Any `x ∈ filledHull \ trace` has `connectedComponentIn x` disjoint from `Uinf`, hence
  -- MUST contain the OTHER half-disk!
  have hcomp_disj_Uinf : ∀ {x : ℂ}, x ∈ TauCeti.filledHull (polyTrace vs) \ polyTrace vs →
      Disjoint (connectedComponentIn (polyTrace vs)ᶜ x) (TauCeti.filledHull (polyTrace vs))ᶜ := by
    intro x ⟨hxF, hxnot⟩
    rw [hUinf_eq, Set.disjoint_left]
    intro u hux huFar
    have heq1 : connectedComponentIn (polyTrace vs)ᶜ x = connectedComponentIn (polyTrace vs)ᶜ u :=
      connectedComponentIn_eq hux
    have heq2 : connectedComponentIn (polyTrace vs)ᶜ wFar =
        connectedComponentIn (polyTrace vs)ᶜ u :=
      connectedComponentIn_eq huFar
    have hxeq : x ∈ connectedComponentIn (polyTrace vs)ᶜ wFar := by
      rw [heq2, ← heq1]; exact mem_connectedComponentIn hxnot
    rw [← hUinf_eq] at hxeq
    exact hxeq hxF
  -- Deduce that ALL `x, y ∈ filledHull \ trace` lie in the SAME connected component!
  have hsame_comp : ∀ x ∈ TauCeti.filledHull (polyTrace vs) \ polyTrace vs,
      ∀ y ∈ TauCeti.filledHull (polyTrace vs) \ polyTrace vs,
        y ∈ connectedComponentIn (polyTrace vs)ᶜ x := by
    intro x hx y hy
    rcases hUinf_half with hUpos | hUneg
    · have hx_neg : Hneg ⊆ connectedComponentIn (polyTrace vs)ᶜ x :=
        (hcomp_contains hx.2).resolve_left fun hxp ↦ by
          obtain ⟨q, hq⟩ := hHpos_ne
          exact Set.disjoint_left.mp (hcomp_disj_Uinf hx) (hxp hq) (hUpos hq)
      have hy_neg : Hneg ⊆ connectedComponentIn (polyTrace vs)ᶜ y :=
        (hcomp_contains hy.2).resolve_left fun hyp ↦ by
          obtain ⟨q, hq⟩ := hHpos_ne
          exact Set.disjoint_left.mp (hcomp_disj_Uinf hy) (hyp hq) (hUpos hq)
      obtain ⟨q, hq⟩ := hHneg_ne
      have h1 : connectedComponentIn (polyTrace vs)ᶜ x = connectedComponentIn (polyTrace vs)ᶜ q :=
        connectedComponentIn_eq (hx_neg hq)
      have h2 : connectedComponentIn (polyTrace vs)ᶜ y = connectedComponentIn (polyTrace vs)ᶜ q :=
        connectedComponentIn_eq (hy_neg hq)
      rw [h1, ← h2]; exact mem_connectedComponentIn hy.2
    · have hx_pos : Hpos ⊆ connectedComponentIn (polyTrace vs)ᶜ x :=
        (hcomp_contains hx.2).resolve_right fun hxn ↦ by
          obtain ⟨q, hq⟩ := hHneg_ne
          exact Set.disjoint_left.mp (hcomp_disj_Uinf hx) (hxn hq) (hUneg hq)
      have hy_pos : Hpos ⊆ connectedComponentIn (polyTrace vs)ᶜ y :=
        (hcomp_contains hy.2).resolve_right fun hyn ↦ by
          obtain ⟨q, hq⟩ := hHneg_ne
          exact Set.disjoint_left.mp (hcomp_disj_Uinf hy) (hyn hq) (hUneg hq)
      obtain ⟨q, hq⟩ := hHpos_ne
      have h1 : connectedComponentIn (polyTrace vs)ᶜ x = connectedComponentIn (polyTrace vs)ᶜ q :=
        connectedComponentIn_eq (hx_pos hq)
      have h2 : connectedComponentIn (polyTrace vs)ᶜ y = connectedComponentIn (polyTrace vs)ᶜ q :=
        connectedComponentIn_eq (hy_pos hq)
      rw [h1, ← h2]; exact mem_connectedComponentIn hy.2
  have hconst_in : ∀ x ∈ TauCeti.filledHull (polyTrace vs) \ polyTrace vs,
      ∀ y ∈ TauCeti.filledHull (polyTrace vs) \ polyTrace vs,
        polySignedWind vs x = polySignedWind vs y := fun x hx y hy ↦
    (polySignedWind_eq_of_mem_connectedComponentIn vs hx.2 (hsame_comp x hx y hy)).symm
  -- Compute `polySignedWind vs pL - polySignedWind vs pR = ±1`.
  have hrcL : Cslib.Polygonal.RayCrosses a b pL := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [pL, Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hp_im_range.1.le
    · simp only [pL, Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hp_im_range.2
    · simp only [pL, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re,
        Complex.ofReal_re, ← hp_re_eq]
      linarith
  have hrcR : ¬ Cslib.Polygonal.RayCrosses a b pR := by
    rintro ⟨_, _, hre⟩
    simp only [pR, Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re,
      Complex.ofReal_re, ← hp_re_eq] at hre
    linarith
  have hdiff_LR : polySignedWind vs pL - polySignedWind vs pR = if a.im < b.im then 1 else -1 := by
    rw [polySignedWind_eq_sum_fin, polySignedWind_eq_sum_fin, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i₀]
    · classical
      change signedRayCross a b pL - signedRayCross a b pR = if a.im < b.im then 1 else -1
      simp [signedRayCross, hrcL, hrcR]
    · intro j _ hji
      rw [(hδ_spec hdistL).1 j hji, (hδ_spec hdistR).1 j hji, sub_self]
    · intro hn; exact absurd (Finset.mem_univ i₀) hn
  refine ⟨hconst_in, fun z hz ↦ ?_⟩
  by_cases hmem : z ∈ TauCeti.filledHull (polyTrace vs)
  · have hval_dich : ∀ w : ℂ, w ∉ polyTrace vs →
        polySignedWind vs w = 0 ∨ polySignedWind vs w = polySignedWind vs z := by
      intro w hw
      by_cases hwF : w ∈ TauCeti.filledHull (polyTrace vs)
      · exact Or.inr (hconst_in w ⟨hwF, hw⟩ z ⟨hmem, hz⟩)
      · left; by_contra hne; exact hwF (mem_filledHull_of_polySignedWind_ne_zero vs hne)
    have hpL_not : pL ∉ polyTrace vs := by
      rcases hpLR_half with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hHpos_sub h1
      · exact hHneg_sub h2
    have hpR_not : pR ∉ polyTrace vs := by
      rcases hpLR_half with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hHneg_sub h2
      · exact hHpos_sub h1
    rw [abs_le]
    rcases hval_dich pL hpL_not with hL | hL <;>
      rcases hval_dich pR hpR_not with hR | hR <;>
      rw [hL, hR] at hdiff_LR <;>
      split_ifs at hdiff_LR <;>
      constructor <;> omega
  · have h0 : polySignedWind vs z = 0 := by
      by_contra hne; exact hmem (mem_filledHull_of_polySignedWind_ne_zero vs hne)
    simp [h0]

/-- **Simple-polygon winding bound**: for any simple polygon `vs` and point `z ∉ polyTrace vs`,
`|polySignedWind vs z| ≤ 1`. -/
theorem abs_polySignedWind_le_one_of_isSimple {vs : List ℂ} (h : IsSimplePoly vs)
    {z : ℂ} (hz : z ∉ polyTrace vs) : |polySignedWind vs z| ≤ 1 :=
  (polySignedWind_simple_dichotomy h).2 z hz

/-- On a simple polygon `vs`, any two points in the interior `filledHull \ polyTrace` have the
same winding number. -/
theorem polySignedWind_eq_of_isSimple {vs : List ℂ} (h : IsSimplePoly vs)
    {x y : ℂ} (hx : x ∈ TauCeti.filledHull (polyTrace vs) \ polyTrace vs)
    (hy : y ∈ TauCeti.filledHull (polyTrace vs) \ polyTrace vs) :
    polySignedWind vs x = polySignedWind vs y :=
  (polySignedWind_simple_dichotomy h).1 x hx y hy

end ClosedPolygon


end Papers.arxiv_2402_17322
