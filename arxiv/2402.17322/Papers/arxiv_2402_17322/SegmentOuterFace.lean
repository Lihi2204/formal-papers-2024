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

public import Papers.arxiv_2402_17322.DavenportSchinzelOrder3
public import Papers.arxiv_2402_17322.LineArrangementFaces
public import Papers.arxiv_2402_17322.OuterFaceComplexity
public import Papers.arxiv_2402_17322.PolygonalWinding

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic

/-!
# Outer-Face Chord Circulation for Line Segments

This module specializes the Guibas–Sharir–Sifrony outer-face complexity theorem
(`OuterFaceComplexity.lean`) to arbitrary finite families of `ClosedSegment`s (including collinear
and overlapping segments) and bridges contour winding (`arcIntWind`) to horizontal ray crossings
(`signedRayCross`), yielding the $O(k\,\alpha(k))$ outer-face chord circulation needed for Section 3
of Chan, He, and Xue, *Enclosing Points with Geometric Objects* (`arXiv:2402.17322`,
`main.tex:305-336`), unconditionally under standard Lean axioms.

## Main results

- `signedRayCross_eq_arcIntWind_add_shift`: exact coboundary identity relating `signedRayCross` and
  `arcIntWind` on any straight segment avoiding `q`.
- `segVerts`, `segVerts_mono`, `card_segVerts_le`: arrangement vertices of a finite segment family.
- `exists_collinear_merge`: merges overlapping collinear segments into a family `M` with
  `PairwiseInterBound 1 M ClosedSegment.toPlanarCurve`, preserving `unionObjects` and embedding
  `curveArrVerts M ⊆ segVerts S`.
- `exists_segment_outerFace_circulation`: for any finite family `S : Finset ClosedSegment`, produces
  a vertex-balanced finite set `E : Finset (ℂ × ℂ)` of directed chords on `segVerts S`, each
  contained in some segment of `S`, with `∑ signedRayCross = 1` on every point enclosed by `S` and
  `|E| ≤ 2 * dsMax 3 (4 * |S|) + 4 * |S| ≤ 1920388 * |S| * Nat.inverseAckermann |S|`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Filter Set
open TauCeti TauCeti.Contour

/-! ### Coboundary equivalence between `signedRayCross` and `arcIntWind` -/

section Coboundary

/-- Upper-half-plane + negative-real-axis indicator `posArgShift w ∈ {0, 1}` measuring the branch
jump between `Complex.arg w` and `Complex.arg (-w)`. -/
noncomputable def posArgShift (w : ℂ) : ℤ := by
  classical
  exact if 0 < w.im ∨ (w.im = 0 ∧ w.re < 0) then 1 else 0

private theorem arg_neg_eq_arg_add_pi_sub_two_pi_mul_shift {w : ℂ} (hw : w ≠ 0) :
    Complex.arg (-w) = Complex.arg w + Real.pi - 2 * Real.pi * (posArgShift w : ℝ) := by
  classical
  unfold posArgShift
  split_ifs with h
  · rw [Complex.arg_neg_eq_arg_sub_pi_iff.mpr h]; push_cast; ring
  · have h' : w.im < 0 ∨ (w.im = 0 ∧ 0 < w.re) := by
      rcases lt_trichotomy w.im 0 with hlt | heq | hgt
      · exact Or.inl hlt
      · rcases lt_trichotomy w.re 0 with hrlt | hreq | hrgt
        · exact absurd (Or.inr ⟨heq, hrlt⟩) h
        · exact absurd (Complex.ext hreq heq) hw
        · exact Or.inr ⟨heq, hrgt⟩
      · exact absurd (Or.inl hgt) h
    rw [Complex.arg_neg_eq_arg_add_pi_iff.mpr h']; push_cast; ring

private theorem ac_lineMap_unit (a b : ℂ) :
    AbsolutelyContinuousOnInterval (AffineMap.lineMap a b : ℝ → ℂ) 0 1 := by
  have heq : (AffineMap.lineMap a b : ℝ → ℂ) = fun t ↦ a + t • (b - a) := by
    ext t; rw [AffineMap.lineMap_apply_module', add_comm]
  rw [heq]
  have hcd : ContDiffOn ℝ 1 (fun t : ℝ ↦ a + t • (b - a)) (uIcc 0 1) := by fun_prop
  exact hcd.absolutelyContinuousOnInterval

private theorem windingNumber_neg_neg {γ : ℝ → ℂ} (hγ : AbsolutelyContinuousOnInterval γ 0 1)
    {q : ℂ} (hq : q ∉ γ '' uIcc 0 1) :
    windingNumber (-γ) 0 1 (-q) = windingNumber γ 0 1 q := by
  have hqn : -q ∉ (-γ) '' uIcc 0 1 := by
    rintro ⟨t, ht, heq⟩; exact hq ⟨t, ht, neg_inj.mp heq⟩
  rw [hγ.neg.windingNumber_eq_integral hqn, hγ.windingNumber_eq_integral hq]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hd : deriv (-γ) t = -(deriv γ t) := by
    change deriv (Neg.neg ∘ γ) t = -deriv γ t
    exact deriv.neg
  rw [hd]
  change (-(γ t) - -q)⁻¹ * -deriv γ t = (γ t - q)⁻¹ * deriv γ t
  rw [show -(γ t) - -q = -(γ t - q) by ring, inv_neg, neg_mul_neg]

private theorem arcIntWind_neg_eq {γ : ℝ → ℂ} (hγ : AbsolutelyContinuousOnInterval γ 0 1)
    {q : ℂ} (hq : q ∉ γ '' Set.Icc 0 1) :
    arcIntWind (-γ) 0 1 (-q) =
      arcIntWind γ 0 1 q + posArgShift (γ 1 - q) - posArgShift (γ 0 - q) := by
  have hqu : q ∉ γ '' uIcc 0 1 := by rwa [Set.uIcc_of_le (zero_le_one' ℝ)]
  have hqn : -q ∉ (-γ) '' uIcc 0 1 := by
    rintro ⟨t, ht, heq⟩; exact hqu ⟨t, ht, neg_inj.mp heq⟩
  have hw0 : γ 0 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ hq ⟨0, ⟨le_rfl, zero_le_one⟩, h⟩
  have hw1 : γ 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ hq ⟨1, ⟨zero_le_one, le_rfl⟩, h⟩
  have h1 := arcIntWind_cast_eq hγ.neg hqn
  have h2 := arcIntWind_cast_eq hγ hqu
  rw [windingNumber_neg_neg hγ hqu] at h1
  have harg0 : Complex.arg ((-γ) 0 - -q) =
      Complex.arg (γ 0 - q) + Real.pi - 2 * Real.pi * (posArgShift (γ 0 - q) : ℝ) := by
    change Complex.arg (-(γ 0) - -q) = _
    rw [show -(γ 0) - -q = -(γ 0 - q) by ring]
    exact arg_neg_eq_arg_add_pi_sub_two_pi_mul_shift hw0
  have harg1 : Complex.arg ((-γ) 1 - -q) =
      Complex.arg (γ 1 - q) + Real.pi - 2 * Real.pi * (posArgShift (γ 1 - q) : ℝ) := by
    change Complex.arg (-(γ 1) - -q) = _
    rw [show -(γ 1) - -q = -(γ 1 - q) by ring]
    exact arg_neg_eq_arg_add_pi_sub_two_pi_mul_shift hw1
  have hreal : (arcIntWind (-γ) 0 1 (-q) : ℝ) =
      (arcIntWind γ 0 1 q : ℝ) + (posArgShift (γ 1 - q) : ℝ) - (posArgShift (γ 0 - q) : ℝ) := by
    rw [h1, h2, harg0, harg1]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
    ring
  exact_mod_cast hreal

/-- Exact coboundary identity: for any segment `[a, b]` avoiding `q`,
`signedRayCross a b q = arcIntWind (AffineMap.lineMap a b) 0 1 q +
  posArgShift (b - q) - posArgShift (a - q)`. -/
theorem signedRayCross_eq_arcIntWind_add_shift (a b q : ℂ) (hq : q ∉ segment ℝ a b) :
    signedRayCross a b q =
      arcIntWind (AffineMap.lineMap a b) 0 1 q + posArgShift (b - q) - posArgShift (a - q) := by
  classical
  have hq_img : q ∉ (AffineMap.lineMap a b : ℝ → ℂ) '' Set.Icc 0 1 := by
    rwa [← segment_eq_image_lineMap ℝ a b]
  have hneg_eq := arcIntWind_neg_eq (ac_lineMap_unit a b) hq_img
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at hneg_eq
  have hno_cross : (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ¬ ((AffineMap.lineMap a b t).im = q.im ∧ q.re < (AffineMap.lineMap a b t).re)) →
      signedRayCross a b q =
        arcIntWind (AffineMap.lineMap a b) 0 1 q + posArgShift (b - q) - posArgShift (a - q) := by
    intro hno
    have hrc : ¬ Cslib.Polygonal.RayCrosses a b q := by
      intro h
      obtain ⟨t, ht, him, hre, _⟩ := (Cslib.Polygonal.rayCrosses_iff_exists a b q).mp h
      exact hno t ht ⟨him, hre⟩
    rw [signedRayCross_of_not_rayCrosses hrc, ← hneg_eq]
    symm
    refine arcIntWind_eq_zero_of_slitPlane (ac_lineMap_unit a b).neg fun t ht ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht
    rw [Complex.mem_slitPlane_iff]
    change 0 < (-(AffineMap.lineMap a b t) - -q).re ∨ (-(AffineMap.lineMap a b t) - -q).im ≠ 0
    by_cases him : (-(AffineMap.lineMap a b t) - -q).im = 0
    · left
      have him_eq : (AffineMap.lineMap a b t).im = q.im := by
        simp only [Complex.sub_im, Complex.neg_im] at him; linarith
      have hnot_lt : ¬ (q.re < (AffineMap.lineMap a b t).re) := fun h ↦ hno t ht ⟨him_eq, h⟩
      have hne_re : (AffineMap.lineMap a b t).re ≠ q.re := fun hre ↦
        hq_img ⟨t, ht, Complex.ext hre him_eq⟩
      have hlt_re : (AffineMap.lineMap a b t).re < q.re :=
        lt_of_le_of_ne (not_lt.mp hnot_lt) hne_re
      simp only [Complex.sub_re, Complex.neg_re]; linarith
    · exact Or.inr him
  have hup_cross : ∀ p r : ℂ, p.im < r.im → q ∉ segment ℝ p r →
      (∃ t₀ ∈ Set.Icc (0 : ℝ) 1,
        (AffineMap.lineMap p r t₀).im = q.im ∧ q.re < (AffineMap.lineMap p r t₀).re) →
      signedRayCross p r q =
        arcIntWind (AffineMap.lineMap p r) 0 1 q + posArgShift (r - q) - posArgShift (p - q) := by
    intro p r hpr hqpr ⟨t₀, ht₀, ht₀_im, ht₀_re⟩
    have hq_im_ge : p.im ≤ q.im := by
      rw [← ht₀_im, Cslib.Polygonal.lineMap_im]; nlinarith [ht₀.1]
    have hslit : ∀ t ∈ uIcc (0 : ℝ) 1, AffineMap.lineMap p r t - q ∈ Complex.slitPlane := by
      intro t ht
      rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht
      rw [Complex.mem_slitPlane_iff]
      by_cases hteq : t = t₀
      · left; subst hteq; simp only [Complex.sub_re]; linarith
      · right
        simp only [Complex.sub_im, Cslib.Polygonal.lineMap_im]
        rw [Cslib.Polygonal.lineMap_im] at ht₀_im
        intro hzero
        have : (t - t₀) * (r.im - p.im) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · exact hteq (sub_eq_zero.mp h1)
        · linarith
    have ha0 : arcIntWind (AffineMap.lineMap p r) 0 1 q = 0 :=
      arcIntWind_eq_zero_of_slitPlane (ac_lineMap_unit p r) hslit
    have hshift_p : posArgShift (p - q) = 0 := by
      unfold posArgShift
      refine ite_eq_right ?_
      rintro (hpos | ⟨hzero, hneg⟩)
      · simp only [Complex.sub_im] at hpos; linarith
      · simp only [Complex.sub_im, Complex.sub_re] at hzero hneg
        have hpq_im : p.im = q.im := by linarith
        have ht₀0 : t₀ = 0 := by
          rw [Cslib.Polygonal.lineMap_im] at ht₀_im
          have : t₀ * (r.im - p.im) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right (by linarith)
        rw [ht₀0, AffineMap.lineMap_apply_zero] at ht₀_re
        linarith
    by_cases hq_im_lt : q.im < r.im
    · have hrc : Cslib.Polygonal.RayCrosses p r q := by
        refine (Cslib.Polygonal.rayCrosses_iff_exists p r q).mpr ⟨t₀, ht₀, ht₀_im, ht₀_re, ?_⟩
        rw [max_eq_right hpr.le]; exact hq_im_lt
      have hshift_r : posArgShift (r - q) = 1 := by
        unfold posArgShift
        exact ite_eq_left (Or.inl (by simp only [Complex.sub_im]; linarith))
      rw [signedRayCross_of_rayCrosses_of_lt hrc hpr, ha0, hshift_r, hshift_p]; ring
    · push Not at hq_im_lt
      have ht₀1 : t₀ = 1 := by
        rw [Cslib.Polygonal.lineMap_im] at ht₀_im; nlinarith [ht₀.2]
      have hreq : r.im = q.im := by simpa [ht₀1] using ht₀_im
      have hrre : q.re < r.re := by simpa [ht₀1] using ht₀_re
      have hnot_rc : ¬ Cslib.Polygonal.RayCrosses p r q := fun hrc ↦ by
        obtain ⟨_, _, _, _, hlt⟩ := (Cslib.Polygonal.rayCrosses_iff_exists p r q).mp hrc
        rw [max_eq_right hpr.le] at hlt; linarith
      have hshift_r : posArgShift (r - q) = 0 := by
        unfold posArgShift
        refine ite_eq_right ?_
        rintro (h | ⟨-, h⟩) <;> simp only [Complex.sub_im, Complex.sub_re] at h <;> linarith
      rw [signedRayCross_of_not_rayCrosses hnot_rc, ha0, hshift_r, hshift_p]; ring
  by_cases hex : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1,
      (AffineMap.lineMap a b t₀).im = q.im ∧ q.re < (AffineMap.lineMap a b t₀).re
  · rcases lt_trichotomy a.im b.im with hlt | heq | hgt
    · exact hup_cross a b hlt hq hex
    · obtain ⟨t₀, ht₀, ht₀_im, ht₀_re⟩ := hex
      have ha_im : a.im = q.im := by
        rw [Cslib.Polygonal.lineMap_im, ← heq, sub_self, mul_zero, add_zero] at ht₀_im
        exact ht₀_im
      have hb_im : b.im = q.im := heq.symm.trans ha_im
      have hall_re : ∀ t ∈ Set.Icc (0 : ℝ) 1, q.re < (AffineMap.lineMap a b t).re := by
        intro t ht; by_contra hle; push Not at hle
        let α : ℝ := (q.re - (AffineMap.lineMap a b t).re) /
          ((AffineMap.lineMap a b t₀).re - (AffineMap.lineMap a b t).re)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
        have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        let u : ℝ := (1 - α) * t + α * t₀
        have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by nlinarith [ht.1, ht₀.1], by nlinarith [ht.2, ht₀.2]⟩
        have hu_eq : AffineMap.lineMap a b u = q := by
          apply Complex.ext
          · have hlin : ∀ s : ℝ, (AffineMap.lineMap a b s).re = (1 - s) * a.re + s * b.re := by
              intro s
              simp only [AffineMap.lineMap_apply_module', Complex.add_re, Complex.real_smul,
                Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.ofReal_im, zero_mul,
                sub_zero]; ring
            have hlin_u : (AffineMap.lineMap a b u).re =
                (1 - α) * (AffineMap.lineMap a b t).re + α * (AffineMap.lineMap a b t₀).re := by
              rw [hlin u, hlin t, hlin t₀]; dsimp only [u]; ring
            rw [hlin_u]; dsimp only [α]
            have hne : (AffineMap.lineMap a b t₀).re - (AffineMap.lineMap a b t).re ≠ 0 := by
              linarith
            field_simp [hne]; ring
          · rw [Cslib.Polygonal.lineMap_im, ← heq, sub_self, mul_zero, add_zero]; exact ha_im
        exact hq_img ⟨u, hu_mem, hu_eq⟩
      have hslit : ∀ t ∈ uIcc (0 : ℝ) 1, AffineMap.lineMap a b t - q ∈ Complex.slitPlane := by
        intro t ht
        rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
          simp only [Complex.sub_re]; linarith [hall_re t ht]))
      have ha0 := arcIntWind_eq_zero_of_slitPlane (ac_lineMap_unit a b) hslit
      have ha_re : q.re < a.re := by simpa using hall_re 0 ⟨le_rfl, zero_le_one⟩
      have hb_re : q.re < b.re := by simpa using hall_re 1 ⟨zero_le_one, le_rfl⟩
      have hpa : posArgShift (a - q) = 0 := by
        unfold posArgShift; refine ite_eq_right ?_
        rintro (h | ⟨-, h⟩) <;> simp only [Complex.sub_im, Complex.sub_re] at h <;> linarith
      have hpb : posArgShift (b - q) = 0 := by
        unfold posArgShift; refine ite_eq_right ?_
        rintro (h | ⟨-, h⟩) <;> simp only [Complex.sub_im, Complex.sub_re] at h <;> linarith
      rw [signedRayCross_of_im_eq heq q, ha0, hpa, hpb]; ring
    · obtain ⟨t₀, ht₀, ht₀_im, ht₀_re⟩ := hex
      have hqba : q ∉ segment ℝ b a := by rwa [segment_symm]
      have hex' : ∃ u ∈ Set.Icc (0 : ℝ) 1,
          (AffineMap.lineMap b a u).im = q.im ∧ q.re < (AffineMap.lineMap b a u).re :=
        ⟨1 - t₀, ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩,
          by rwa [AffineMap.lineMap_apply_one_sub], by rwa [AffineMap.lineMap_apply_one_sub]⟩
      have hrev := hup_cross b a hgt hqba hex'
      rw [signedRayCross_reverse a b q] at hrev
      have harc : arcIntWind (AffineMap.lineMap b a) 0 1 q =
          -arcIntWind (AffineMap.lineMap a b) 0 1 q := by
        by_cases hab : a = b
        · subst hab; linarith
        · let s : ClosedSegment := ⟨a, b, hab⟩
          have hq_s : q ∉ s.toPlanarCurve.toSet := by
            simpa [s, ClosedSegment.toPlanarCurve_toSet, ClosedSegment.toSet_eq] using hq
          have hr := arcIntWind_reverse s.toPlanarCurve hq_s
          have hg1 : s.toPlanarCurve.gamma = AffineMap.lineMap a b := by
            ext t; simp [s, ClosedSegment.toCurve_apply, AffineMap.lineMap_apply_module', add_comm]
          have hg2 : s.toPlanarCurve.reverse.gamma = AffineMap.lineMap b a := by
            ext t; rw [PlanarCurve.reverse_gamma, hg1, AffineMap.lineMap_apply_one_sub]
          rwa [hg1, hg2] at hr
      rw [harc] at hrev; omega
  · push Not at hex
    exact hno_cross fun t ht h ↦ (hex t ht h.1).not_gt h.2

/-- Coboundary cancellation for `signedRayCross` vs. `arcIntWind`: on any vertex-balanced finite
set of directed line segments avoiding `q`, `∑ signedRayCross = ∑ arcIntWind`. -/
theorem sum_signedRayCross_eq_sum_arcIntWind_of_div_zero {ι : Type*} (G : Finset ι)
    (src dst : ι → ℂ)
    (hdiv : ∀ v : ℂ, ∑ i ∈ G,
      ((if src i = v then (1 : ℤ) else 0) - (if dst i = v then 1 else 0)) = 0)
    {q : ℂ} (hq : ∀ i ∈ G, q ∉ segment ℝ (src i) (dst i)) :
    ∑ i ∈ G, signedRayCross (src i) (dst i) q =
      ∑ i ∈ G, arcIntWind (AffineMap.lineMap (src i) (dst i)) 0 1 q := by
  classical
  have hterm : ∀ i ∈ G, signedRayCross (src i) (dst i) q =
      arcIntWind (AffineMap.lineMap (src i) (dst i)) 0 1 q +
        (posArgShift (dst i - q) - posArgShift (src i - q)) := fun i hi ↦ by
    have := signedRayCross_eq_arcIntWind_add_shift (src i) (dst i) q (hq i hi); omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  suffices h0 : ∑ i ∈ G, (posArgShift (dst i - q) - posArgShift (src i - q)) = 0 by
    rw [h0, add_zero]
  let V : Finset ℂ := G.biUnion fun i ↦ {src i, dst i}
  have h1 : ∑ i ∈ G, (posArgShift (dst i - q) - posArgShift (src i - q)) =
      -(∑ v ∈ V, posArgShift (v - q) *
        ∑ i ∈ G, ((if src i = v then (1 : ℤ) else 0) - if dst i = v then 1 else 0)) := by
    have hinner : ∀ v ∈ V, posArgShift (v - q) *
        (∑ i ∈ G, ((if src i = v then (1 : ℤ) else 0) - if dst i = v then 1 else 0)) =
        ∑ i ∈ G, posArgShift (v - q) *
          ((if src i = v then (1 : ℤ) else 0) - if dst i = v then 1 else 0) :=
      fun _ _ ↦ Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsV : src i ∈ V := Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩
    have hdV : dst i ∈ V := Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩
    have hsum_s : ∑ v ∈ V, posArgShift (v - q) * (if src i = v then (1 : ℤ) else 0) =
        posArgShift (src i - q) := by
      rw [Finset.sum_eq_single (src i)]
      · simp
      · intro v _ hne; simp [hne.symm]
      · intro hn; exact absurd hsV hn
    have hsum_d : ∑ v ∈ V, posArgShift (v - q) * (if dst i = v then (1 : ℤ) else 0) =
        posArgShift (dst i - q) := by
      rw [Finset.sum_eq_single (dst i)]
      · simp
      · intro v _ hne; simp [hne.symm]
      · intro hn; exact absurd hdV hn
    have hdist : ∑ v ∈ V, posArgShift (v - q) *
        ((if src i = v then (1 : ℤ) else 0) - if dst i = v then 1 else 0) =
        (∑ v ∈ V, posArgShift (v - q) * (if src i = v then (1 : ℤ) else 0)) -
        (∑ v ∈ V, posArgShift (v - q) * (if dst i = v then (1 : ℤ) else 0)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdist, hsum_s, hsum_d]; ring
  rw [h1, neg_eq_zero]
  refine Finset.sum_eq_zero fun v _ ↦ by rw [hdiv v, mul_zero]

end Coboundary

/-! ### Segment arrangement vertices, collinear merging, and chord splitting -/

section CollinearMerge

private noncomputable def segInterParam (s₁ s₂ : ClosedSegment) : ℝ :=
  -(segDet s₂ s₁.p) / cross2 (s₂.q - s₂.p) (s₁.q - s₁.p)

private theorem eq_segInterParam {s₁ s₂ : ClosedSegment}
    (hnonpar : cross2 (s₂.q - s₂.p) (s₁.q - s₁.p) ≠ 0) {t : ℝ}
    (hz : s₁.toCurve t ∈ s₂.toSet) : t = segInterParam s₁ s₂ := by
  rw [← s₂.image_toCurve_Icc] at hz
  obtain ⟨u, -, hu⟩ := hz
  have h0 : segDet s₂ (s₁.toCurve t) = 0 := by rw [← hu]; exact segDet_toCurve s₂ u
  have h := segDet_add_smul s₂ s₁.p (s₁.q - s₁.p) t
  rw [← ClosedSegment.toCurve_apply, h0] at h
  simp only [segInterParam]; field_simp [hnonpar]; linarith

/-- Arrangement vertices of a finite family of `ClosedSegment`s: all endpoints together with all
pairwise proper intersections of non-parallel segments. -/
noncomputable def segVerts (L : Finset ClosedSegment) : Finset ℂ := by
  classical
  exact L.biUnion (fun s ↦ {s.p, s.q}) ∪
    (L ×ˢ L).biUnion fun p ↦
      if cross2 (p.2.q - p.2.p) (p.1.q - p.1.p) ≠ 0 ∧
          p.1.toCurve (segInterParam p.1 p.2) ∈ p.1.toSet ∩ p.2.toSet then
        {p.1.toCurve (segInterParam p.1 p.2)}
      else ∅

/-- Endpoints of every segment in `L` belong to `segVerts L`. -/
theorem endpoints_mem_segVerts {L : Finset ClosedSegment} {s : ClosedSegment} (hs : s ∈ L) :
    s.p ∈ segVerts L ∧ s.q ∈ segVerts L := by
  classical
  exact ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, by simp⟩),
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, by simp⟩)⟩

/-- Any intersection of two non-parallel segments in `L` belongs to `segVerts L`. -/
theorem inter_mem_segVerts {L : Finset ClosedSegment} {s₁ s₂ : ClosedSegment}
    (h1 : s₁ ∈ L) (h2 : s₂ ∈ L) (hnonpar : cross2 (s₂.q - s₂.p) (s₁.q - s₁.p) ≠ 0)
    {z : ℂ} (hz₁ : z ∈ s₁.toSet) (hz₂ : z ∈ s₂.toSet) : z ∈ segVerts L := by
  classical
  rw [← s₁.image_toCurve_Icc] at hz₁
  obtain ⟨t, ht, rfl⟩ := hz₁
  have ht_eq : t = segInterParam s₁ s₂ := eq_segInterParam hnonpar hz₂
  subst ht_eq
  refine Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨(s₁, s₂), Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩)
  have hmem : s₁.toCurve (segInterParam s₁ s₂) ∈ s₁.toSet ∩ s₂.toSet :=
    ⟨s₁.image_toCurve_Icc ▸ ⟨_, ht, rfl⟩, hz₂⟩
  simp [hnonpar, hmem]

/-- Monotonicity of `segVerts` with respect to segment inclusion. -/
theorem segVerts_mono {L₁ L₂ : Finset ClosedSegment} (h : L₁ ⊆ L₂) :
    segVerts L₁ ⊆ segVerts L₂ := by
  classical
  intro v hv
  simp only [segVerts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product] at hv ⊢
  rcases hv with ⟨s, hs, hvs⟩ | ⟨p, ⟨hp1, hp2⟩, hvp⟩
  · exact Or.inl ⟨s, h hs, hvs⟩
  · exact Or.inr ⟨p, ⟨h hp1, h hp2⟩, hvp⟩

/-- Quadratic cardinality bound `(segVerts L).card ≤ 2 * L.card + L.card ^ 2`. -/
theorem card_segVerts_le (L : Finset ClosedSegment) :
    (segVerts L).card ≤ 2 * L.card + L.card ^ 2 := by
  classical
  unfold segVerts
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · calc (L.biUnion fun s ↦ ({s.p, s.q} : Finset ℂ)).card
        ≤ ∑ s ∈ L, ({s.p, s.q} : Finset ℂ).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ L, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
      _ = 2 * L.card := by simp [mul_comm]
  · calc ((L ×ˢ L).biUnion _).card
        ≤ ∑ p ∈ L ×ˢ L, (if cross2 (p.2.q - p.2.p) (p.1.q - p.1.p) ≠ 0 ∧
            p.1.toCurve (segInterParam p.1 p.2) ∈ p.1.toSet ∩ p.2.toSet then
              ({p.1.toCurve (segInterParam p.1 p.2)} : Finset ℂ) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ L ×ˢ L, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
      _ = L.card ^ 2 := by simp [sq]

private noncomputable def segProj (s : ClosedSegment) (z : ℂ) : ℝ :=
  ((z - s.p).re * (s.q - s.p).re + (z - s.p).im * (s.q - s.p).im) /
    Complex.normSq (s.q - s.p)

private theorem segProj_toCurve (s : ClosedSegment) (t : ℝ) :
    segProj s (s.toCurve t) = t := by
  have hnsq : (s.q - s.p).re ^ 2 + (s.q - s.p).im ^ 2 ≠ 0 := by
    have h := (Complex.normSq_pos.mpr (sub_ne_zero.mpr s.ne.symm)).ne'
    rwa [Complex.normSq_apply, ← sq, ← sq] at h
  simp only [segProj, ClosedSegment.toCurve_apply, add_sub_cancel_left, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, Complex.normSq_apply, ← sq]
  field_simp [hnsq]

private theorem eq_toCurve_segProj_of_segDet_zero {s : ClosedSegment} {z : ℂ}
    (h0 : segDet s z = 0) : z = s.toCurve (segProj s z) := by
  obtain ⟨t, rfl⟩ := (segDet_eq_zero_iff s z).mp h0
  rw [segProj_toCurve]

private theorem smul_dir_of_subset {s m : ClosedSegment} (hsub : s.toSet ⊆ m.toSet) :
    ∃ c : ℝ, c ≠ 0 ∧ s.q - s.p = c • (m.q - m.p) := by
  have hp : s.p ∈ m.toSet := hsub (s.toSet_eq ▸ left_mem_segment ℝ s.p s.q)
  have hq : s.q ∈ m.toSet := hsub (s.toSet_eq ▸ right_mem_segment ℝ s.p s.q)
  rw [← m.image_toCurve_Icc] at hp hq
  obtain ⟨tp, -, htp⟩ := hp
  obtain ⟨tq, -, htq⟩ := hq
  refine ⟨tq - tp, fun h0 ↦ s.ne ?_, ?_⟩
  · rw [← htp, ← htq, show tp = tq by linarith]
  · rw [← htp, ← htq, ClosedSegment.toCurve_apply, ClosedSegment.toCurve_apply, sub_smul]; abel

private theorem inter_le_one_of_cross2_ne {s₁ s₂ : ClosedSegment}
    (hne : cross2 (s₂.q - s₂.p) (s₁.q - s₁.p) ≠ 0) :
    (s₁.toSet ∩ s₂.toSet).Finite ∧ (s₁.toSet ∩ s₂.toSet).ncard ≤ 1 := by
  have hsub : (s₁.toSet ∩ s₂.toSet).Subsingleton := by
    intro z₁ hz₁ z₂ hz₂
    rw [← s₁.image_toCurve_Icc] at hz₁ hz₂
    obtain ⟨⟨t₁, -, rfl⟩, h12⟩ := hz₁
    obtain ⟨⟨t₂, -, rfl⟩, h22⟩ := hz₂
    rw [eq_segInterParam hne h12, eq_segInterParam hne h22]
  refine ⟨hsub.finite, ?_⟩
  by_cases hne' : (s₁.toSet ∩ s₂.toSet).Nonempty
  · obtain ⟨x, hx⟩ := hne'
    have heq : s₁.toSet ∩ s₂.toSet = {x} :=
      Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr (hsub hy hx))
        (Set.singleton_subset_iff.mpr hx)
    rw [heq, Set.ncard_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne', Set.ncard_empty]; omega

private theorem collinear_merge_pair {s₁ s₂ : ClosedSegment}
    (hbad : ¬ ((s₁.toSet ∩ s₂.toSet).Finite ∧ (s₁.toSet ∩ s₂.toSet).ncard ≤ 1)) :
    ∃ m : ClosedSegment,
      m.toSet = s₁.toSet ∪ s₂.toSet ∧
      (m.p = s₁.p ∨ m.p = s₁.q ∨ m.p = s₂.p ∨ m.p = s₂.q) ∧
      (m.q = s₁.p ∨ m.q = s₁.q ∨ m.q = s₂.p ∨ m.q = s₂.q) := by
  have hpar : cross2 (s₂.q - s₂.p) (s₁.q - s₁.p) = 0 := by
    by_contra hne; exact hbad (inter_le_one_of_cross2_ne hne)
  have hne_inter : (s₁.toSet ∩ s₂.toSet).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hbad (by rw [hempty]; simp)
  obtain ⟨z₀, hz₀1, hz₀2⟩ := hne_inter
  have hdet_z₀ : segDet s₁ z₀ = 0 := by
    rw [← s₁.image_toCurve_Icc] at hz₀1
    obtain ⟨t₀, -, rfl⟩ := hz₀1; exact segDet_toCurve s₁ t₀
  have hpar' : cross2 (s₁.q - s₁.p) (s₂.q - s₂.p) = 0 := by
    rw [cross2_apply] at hpar ⊢; linarith
  have hdet_s2 : ∀ w ∈ s₂.toSet, segDet s₁ w = 0 := by
    intro w hw
    rw [← s₂.image_toCurve_Icc] at hw hz₀2
    obtain ⟨tw, -, rfl⟩ := hw; obtain ⟨t₀, -, ht₀⟩ := hz₀2
    have hdiff : s₂.toCurve tw = z₀ + (tw - t₀) • (s₂.q - s₂.p) := by
      rw [← ht₀, ClosedSegment.toCurve_apply, ClosedSegment.toCurve_apply, sub_smul]; abel
    rw [hdiff, segDet_add_smul, hdet_z₀, hpar', mul_zero, add_zero]
  let tp2 : ℝ := segProj s₁ s₂.p
  let tq2 : ℝ := segProj s₁ s₂.q
  have hp2 : s₂.p = s₁.toCurve tp2 :=
    eq_toCurve_segProj_of_segDet_zero (hdet_s2 s₂.p (s₂.toSet_eq ▸ left_mem_segment ℝ s₂.p s₂.q))
  have hq2 : s₂.q = s₁.toCurve tq2 :=
    eq_toCurve_segProj_of_segDet_zero (hdet_s2 s₂.q (s₂.toSet_eq ▸ right_mem_segment ℝ s₂.p s₂.q))
  have hs2_img : s₂.toSet = s₁.toCurve '' Set.Icc (min tp2 tq2) (max tp2 tq2) := by
    rw [← s₂.image_toCurve_Icc]
    have hline : ∀ t : ℝ, s₂.toCurve t = s₁.toCurve (tp2 + t * (tq2 - tp2)) := fun t ↦ by
      rw [ClosedSegment.toCurve_apply, hp2, hq2, ClosedSegment.toCurve_apply,
        ClosedSegment.toCurve_apply, ClosedSegment.toCurve_apply]; module
    ext w; simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨tp2 + t * (tq2 - tp2), ?_, (hline t).symm⟩
      rcases le_total tp2 tq2 with h | h
      · rw [min_eq_left h, max_eq_right h]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      · rw [min_eq_right h, max_eq_left h]; exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    · rintro ⟨u, hu, rfl⟩
      have hne_t : tq2 - tp2 ≠ 0 := fun h0 ↦ s₂.ne (by rw [hp2, hq2, show tp2 = tq2 by linarith])
      refine ⟨(u - tp2) / (tq2 - tp2), ?_, ?_⟩
      · rcases lt_or_gt_of_ne (sub_ne_zero.mp hne_t).symm with h | h
        · rw [min_eq_left h.le, max_eq_right h.le] at hu
          exact ⟨div_nonneg (by linarith [hu.1]) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith [hu.2])⟩
        · rw [min_eq_right h.le, max_eq_left h.le] at hu
          exact ⟨div_nonneg_of_nonpos (by linarith [hu.2]) (by linarith),
            (div_le_one_of_neg (by linarith)).mpr (by linarith [hu.1])⟩
      · rw [hline]; congr 1; field_simp [hne_t]; ring
  have hoverlap : max 0 (min tp2 tq2) ≤ min 1 (max tp2 tq2) := by
    rw [← s₁.image_toCurve_Icc] at hz₀1; rw [hs2_img] at hz₀2
    obtain ⟨t₁, ht₁, rfl⟩ := hz₀1; obtain ⟨t₂, ht₂, heq⟩ := hz₀2
    have ht : t₁ = t₂ := s₁.injective_toCurve heq.symm
    subst ht
    exact max_le (le_min (ht₁.1.trans ht₁.2) (ht₁.1.trans ht₂.2))
      (le_min (ht₂.1.trans ht₁.2) (ht₂.1.trans ht₂.2))
  let a : ℝ := min 0 (min tp2 tq2)
  let b : ℝ := max 1 (max tp2 tq2)
  have hab : a < b :=
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let m : ClosedSegment := ⟨s₁.toCurve a, s₁.toCurve b, fun h ↦ hab.ne (s₁.injective_toCurve h)⟩
  have hm_img : m.toSet = s₁.toCurve '' Set.Icc a b := by
    rw [← m.image_toCurve_Icc]
    have hline : ∀ t : ℝ, m.toCurve t = s₁.toCurve (a + t * (b - a)) := fun t ↦ by
      simp only [m, ClosedSegment.toCurve_apply]; module
    ext w; simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨a + t * (b - a), ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, (hline t).symm⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(u - a) / (b - a), ⟨div_nonneg (by linarith [hu.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [hu.2])⟩, ?_⟩
      rw [hline]; congr 1; field_simp [show b - a ≠ 0 by linarith]; ring
  have hunion : Set.Icc a b = Set.Icc (0 : ℝ) 1 ∪ Set.Icc (min tp2 tq2) (max tp2 tq2) := by
    ext t; simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · intro ⟨h1, h2⟩
      by_cases h0 : t ≤ min 1 (max tp2 tq2)
      · by_cases hge0 : 0 ≤ t
        · exact Or.inl ⟨hge0, h0.trans (min_le_left _ _)⟩
        · push Not at hge0
          have : min tp2 tq2 ≤ t := by
            rcases min_cases 0 (min tp2 tq2) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
          exact Or.inr ⟨this, h0.trans (min_le_right _ _)⟩
      · push Not at h0
        have hgt : max 0 (min tp2 tq2) < t := lt_of_le_of_lt hoverlap h0
        by_cases hle1 : t ≤ 1
        · exact Or.inl ⟨(le_max_left _ _).trans hgt.le, hle1⟩
        · push Not at hle1
          have : t ≤ max tp2 tq2 := by
            rcases max_cases 1 (max tp2 tq2) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> linarith
          exact Or.inr ⟨(le_max_right _ _).trans hgt.le, this⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
      · exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩
  refine ⟨m, ?_, ?_, ?_⟩
  · rw [hm_img, hunion, Set.image_union, s₁.image_toCurve_Icc, ← hs2_img]
  · change s₁.toCurve a = s₁.p ∨ s₁.toCurve a = s₁.q ∨ s₁.toCurve a = s₂.p ∨ s₁.toCurve a = s₂.q
    dsimp only [a]
    rcases min_cases 0 (min tp2 tq2) with ⟨ha, _⟩ | ⟨ha, _⟩
    · left; rw [ha]; simp [ClosedSegment.toCurve_apply]
    · rcases min_cases tp2 tq2 with ⟨hm, _⟩ | ⟨hm, _⟩
      · right; right; left; rw [ha, hm, ← hp2]
      · right; right; right; rw [ha, hm, ← hq2]
  · change s₁.toCurve b = s₁.p ∨ s₁.toCurve b = s₁.q ∨ s₁.toCurve b = s₂.p ∨ s₁.toCurve b = s₂.q
    dsimp only [b]
    rcases max_cases 1 (max tp2 tq2) with ⟨hb, _⟩ | ⟨hb, _⟩
    · right; left; rw [hb]; simp [ClosedSegment.toCurve_apply]
    · rcases max_cases tp2 tq2 with ⟨hm, _⟩ | ⟨hm, _⟩
      · right; right; left; rw [hb, hm, ← hp2]
      · right; right; right; rw [hb, hm, ← hq2]

/-- Merge all overlapping collinear pairs in `S : Finset ClosedSegment` into a family `M` with
`PairwiseInterBound 1 M ClosedSegment.toPlanarCurve`, preserving the union and covering every
original segment by a merged segment whose endpoints come from endpoints of `S`. -/
theorem exists_collinear_merge (S : Finset ClosedSegment) :
    ∃ M : Finset ClosedSegment,
      M.card ≤ S.card ∧
      unionObjects ClosedSegment.toSet M = unionObjects ClosedSegment.toSet S ∧
      PairwiseInterBound 1 M ClosedSegment.toPlanarCurve ∧
      (∀ s ∈ S, ∃ m ∈ M, s.toSet ⊆ m.toSet) ∧
      (∀ m ∈ M, m.p ∈ segVerts S ∧ m.q ∈ segVerts S) ∧
      (∀ m ∈ M, ∀ z ∈ m.toSet, ∃ s ∈ S, z ∈ s.toSet ∧ s.toSet ⊆ m.toSet) := by
  classical
  have hgen : ∀ n : ℕ, ∀ S : Finset ClosedSegment, S.card = n →
      ∃ M : Finset ClosedSegment,
        M.card ≤ S.card ∧
        unionObjects ClosedSegment.toSet M = unionObjects ClosedSegment.toSet S ∧
        PairwiseInterBound 1 M ClosedSegment.toPlanarCurve ∧
        (∀ s ∈ S, ∃ m ∈ M, s.toSet ⊆ m.toSet) ∧
        (∀ m ∈ M, (∃ s ∈ S, m.p = s.p ∨ m.p = s.q) ∧ (∃ s ∈ S, m.q = s.p ∨ m.q = s.q)) ∧
        (∀ m ∈ M, ∀ z ∈ m.toSet, ∃ s ∈ S, z ∈ s.toSet ∧ s.toSet ⊆ m.toSet) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard
      by_cases hpw : PairwiseInterBound 1 S ClosedSegment.toPlanarCurve
      · refine ⟨S, le_rfl, rfl, hpw, fun s hs ↦ ⟨s, hs, Set.Subset.rfl⟩,
          fun m hm ↦ ⟨⟨m, hm, Or.inl rfl⟩, ⟨m, hm, Or.inr rfl⟩⟩,
          fun m hm z hz ↦ ⟨m, hm, hz, Set.Subset.rfl⟩⟩
      · rw [pairwiseInterBound_iff] at hpw; push Not at hpw
        obtain ⟨s₁, hs₁, s₂, hs₂, hne, hbad⟩ := hpw
        have hbad' : ¬ ((s₁.toSet ∩ s₂.toSet).Finite ∧ (s₁.toSet ∩ s₂.toSet).ncard ≤ 1) := by
          simpa [ClosedSegment.toPlanarCurve_toSet] using hbad
        obtain ⟨m₁₂, hm_union, hm_p, hm_q⟩ := collinear_merge_pair hbad'
        let S' : Finset ClosedSegment := insert m₁₂ ((S.erase s₁).erase s₂)
        have hS'_lt : S'.card < n := by
          have h1 := Finset.card_erase_of_mem hs₁
          have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hs₂⟩)
          have h3 : S'.card ≤ ((S.erase s₁).erase s₂).card + 1 := Finset.card_insert_le _ _
          have hge2 := Finset.one_lt_card.mpr ⟨s₁, hs₁, s₂, hs₂, hne⟩
          omega
        obtain ⟨M, hM_card, hM_union, hM_pw, hM_cov, hM_end, hM_pt⟩ := ih S'.card hS'_lt S' rfl
        have hS'_union : unionObjects ClosedSegment.toSet S' =
          unionObjects ClosedSegment.toSet S := by
          ext z; simp only [S', mem_unionObjects_iff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨s, rfl | ⟨_, _, hs⟩, hzs⟩
            · rw [hm_union] at hzs
              rcases hzs with h | h
              · exact ⟨s₁, hs₁, h⟩
              · exact ⟨s₂, hs₂, h⟩
            · exact ⟨s, hs, hzs⟩
          · rintro ⟨s, hs, hzs⟩
            by_cases h1 : s = s₁
            · subst h1; exact ⟨m₁₂, Or.inl rfl, hm_union ▸ Or.inl hzs⟩
            · by_cases h2 : s = s₂
              · subst h2; exact ⟨m₁₂, Or.inl rfl, hm_union ▸ Or.inr hzs⟩
              · exact ⟨s, Or.inr ⟨h2, h1, hs⟩, hzs⟩
        refine ⟨M, hM_card.trans (by omega), hM_union.trans hS'_union, hM_pw, ?_, ?_, ?_⟩
        · intro s hs
          by_cases h1 : s = s₁
          · subst h1
            obtain ⟨m, hm, hsub⟩ := hM_cov m₁₂ (Finset.mem_insert_self _ _)
            exact ⟨m, hm, (hm_union ▸ Set.subset_union_left).trans hsub⟩
          · by_cases h2 : s = s₂
            · subst h2
              obtain ⟨m, hm, hsub⟩ := hM_cov m₁₂ (Finset.mem_insert_self _ _)
              exact ⟨m, hm, (hm_union ▸ Set.subset_union_right).trans hsub⟩
            · exact hM_cov s (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hs⟩⟩))
        · intro m hm
          obtain ⟨⟨t₁, ht₁, htp⟩, ⟨t₂, ht₂, htq⟩⟩ := hM_end m hm
          have hlift : ∀ t ∈ S', ∀ w, (w = t.p ∨ w = t.q) → ∃ s ∈ S, w = s.p ∨ w = s.q := by
            intro t ht w hw
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · rcases hw with rfl | rfl
              · rcases hm_p with h | h | h | h
                · exact ⟨s₁, hs₁, Or.inl h⟩
                · exact ⟨s₁, hs₁, Or.inr h⟩
                · exact ⟨s₂, hs₂, Or.inl h⟩
                · exact ⟨s₂, hs₂, Or.inr h⟩
              · rcases hm_q with h | h | h | h
                · exact ⟨s₁, hs₁, Or.inl h⟩
                · exact ⟨s₁, hs₁, Or.inr h⟩
                · exact ⟨s₂, hs₂, Or.inl h⟩
                · exact ⟨s₂, hs₂, Or.inr h⟩
            · exact ⟨t, (Finset.mem_erase.mp (Finset.mem_erase.mp ht').2).2, hw⟩
          exact ⟨hlift t₁ ht₁ m.p htp, hlift t₂ ht₂ m.q htq⟩
        · intro m hm z hz
          obtain ⟨t, ht, hzt, htm⟩ := hM_pt m hm z hz
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · rw [hm_union] at hzt
            rcases hzt with h1 | h2
            · exact ⟨s₁, hs₁, h1, (hm_union ▸ Set.subset_union_left).trans htm⟩
            · exact ⟨s₂, hs₂, h2, (hm_union ▸ Set.subset_union_right).trans htm⟩
          · exact ⟨t, (Finset.mem_erase.mp (Finset.mem_erase.mp ht').2).2, hzt, htm⟩
  obtain ⟨M, h1, h2, h3, h4, h5, h6⟩ := hgen S.card S rfl
  refine ⟨M, h1, h2, h3, h4, fun m hm ↦ ?_, h6⟩
  obtain ⟨⟨s₁, hs₁, hp⟩, ⟨s₂, hs₂, hq⟩⟩ := h5 m hm
  constructor
  · rcases hp with h | h <;> rw [h]
    · exact (endpoints_mem_segVerts hs₁).1
    · exact (endpoints_mem_segVerts hs₁).2
  · rcases hq with h | h <;> rw [h]
    · exact (endpoints_mem_segVerts hs₂).1
    · exact (endpoints_mem_segVerts hs₂).2

private theorem curveArrVerts_subset_segVerts {S M : Finset ClosedSegment}
    (hpw : PairwiseInterBound 1 M ClosedSegment.toPlanarCurve)
    (hend : ∀ m ∈ M, m.p ∈ segVerts S ∧ m.q ∈ segVerts S)
    (hpt : ∀ m ∈ M, ∀ z ∈ m.toSet, ∃ s ∈ S, z ∈ s.toSet ∧ s.toSet ⊆ m.toSet) :
    curveArrVerts M ClosedSegment.toPlanarCurve hpw ⊆ segVerts S := by
  intro z hz
  rw [mem_curveArrVerts_iff] at hz
  rcases hz with ⟨m, hm, rfl | rfl⟩ | ⟨m₁, hm₁, m₂, hm₂, hne, hz1, hz2⟩
  · simpa [ClosedSegment.toCurve_apply] using (hend m hm).1
  · simpa [ClosedSegment.toCurve_apply] using (hend m hm).2
  · rw [ClosedSegment.toPlanarCurve_toSet] at hz1 hz2
    by_cases hpar : cross2 (m₂.q - m₂.p) (m₁.q - m₁.p) = 0
    · by_cases hzm : z = m₁.p ∨ z = m₁.q
      · rcases hzm with rfl | rfl
        · exact (hend m₁ hm₁).1
        · exact (hend m₁ hm₁).2
      · exfalso; push Not at hzm
        have hpw_pair := pairwiseInterBound_iff.mp hpw m₁ hm₁ m₂ hm₂ hne
        rw [ClosedSegment.toPlanarCurve_toSet, ClosedSegment.toPlanarCurve_toSet] at hpw_pair
        rw [← m₁.image_toCurve_Icc] at hz1; obtain ⟨t₁, ht₁, rfl⟩ := hz1
        have ht₁_open : t₁ ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne ht₁.1 (fun h ↦ hzm.1 (by simp [← h, ClosedSegment.toCurve_apply])),
           lt_of_le_of_ne ht₁.2 (fun h ↦ hzm.2 (by simp [h, ClosedSegment.toCurve_apply]))⟩
        rw [← m₂.image_toCurve_Icc] at hz2; obtain ⟨t₂, ht₂, ht₂_eq⟩ := hz2
        have hpar' : cross2 (m₁.q - m₁.p) (m₂.q - m₂.p) = 0 := by
          rw [cross2_apply] at hpar ⊢; linarith
        have hdet_m2 : ∀ u : ℝ, segDet m₁ (m₂.toCurve u) = 0 := fun u ↦ by
          have hdiff : m₂.toCurve u = m₁.toCurve t₁ + (u - t₂) • (m₂.q - m₂.p) := by
            rw [← ht₂_eq, ClosedSegment.toCurve_apply, ClosedSegment.toCurve_apply, sub_smul]; abel
          rw [hdiff, segDet_add_smul, segDet_toCurve, hpar', mul_zero, add_zero]
        have hp2 := eq_toCurve_segProj_of_segDet_zero (hdet_m2 0)
        have hq2 := eq_toCurve_segProj_of_segDet_zero (hdet_m2 1)
        simp only [ClosedSegment.toCurve_apply, zero_smul, add_zero, one_smul,
          add_sub_cancel] at hp2 hq2
        let lam : ℝ := segProj m₁ m₂.q - segProj m₁ m₂.p
        have hlam : lam ≠ 0 :=
          fun h0 ↦ m₂.ne (by rw [hp2, hq2, show segProj m₁ m₂.p = segProj m₁ m₂.q by linarith])
        have hdir_eq : m₂.q - m₂.p = lam • (m₁.q - m₁.p) := by
          rw [hp2, hq2]; dsimp only [lam]; module
        let δ : ℝ := min (min t₁ (1 - t₁)) (|lam| / 2) / (2 * |lam|)
        have hδ_pos : 0 < δ := by
          have : 0 < min (min t₁ (1 - t₁)) (|lam| / 2) :=
            lt_min (lt_min ht₁_open.1 (by linarith [ht₁_open.2])) (by positivity)
          positivity
        have hδ_le_half : δ ≤ 1 / 2 := by
          have h1 : min (min t₁ (1 - t₁)) (|lam| / 2) ≤ |lam| / 2 := min_le_right _ _
          have h2 : 0 ≤ |lam| := abs_nonneg lam
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        let u₂ : ℝ := if t₂ ≤ 1 / 2 then t₂ + δ else t₂ - δ
        have hu₂_mem : u₂ ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp only [u₂]; split_ifs <;> exact ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
        have hu₂_ne : u₂ ≠ t₂ := by dsimp only [u₂]; split_ifs <;> linarith
        have hw_eq : m₂.toCurve u₂ = m₁.toCurve (t₁ + (u₂ - t₂) * lam) := by
          have h1 : m₂.toCurve u₂ = m₁.toCurve t₁ + (u₂ - t₂) • (m₂.q - m₂.p) := by
            rw [← ht₂_eq, ClosedSegment.toCurve_apply, ClosedSegment.toCurve_apply, sub_smul]; abel
          rw [h1, hdir_eq, ClosedSegment.toCurve_apply, ClosedSegment.toCurve_apply]; module
        have hstep : |(u₂ - t₂) * lam| ≤ min t₁ (1 - t₁) / 2 := by
          have habs : |u₂ - t₂| = δ := by
            dsimp only [u₂]; split_ifs
            · rw [add_sub_cancel_left, abs_of_pos hδ_pos]
            · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
          rw [abs_mul, habs]
          have h1 : δ * |lam| = min (min t₁ (1 - t₁)) (|lam| / 2) / 2 := by
            dsimp only [δ]; field_simp [abs_ne_zero.mpr hlam]
          rw [h1]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have ht1'_mem : t₁ + (u₂ - t₂) * lam ∈ Set.Icc (0 : ℝ) 1 := by
          have h1 := (abs_le.mp hstep).1; have h2 := (abs_le.mp hstep).2
          have hm1 : min t₁ (1 - t₁) ≤ t₁ := min_le_left _ _
          have hm2 : min t₁ (1 - t₁) ≤ 1 - t₁ := min_le_right _ _
          exact ⟨by linarith, by linarith⟩
        have hw_inter : m₂.toCurve u₂ ∈ m₁.toSet ∩ m₂.toSet :=
          ⟨m₁.image_toCurve_Icc ▸ ⟨_, ht1'_mem, hw_eq.symm⟩,
           m₂.image_toCurve_Icc ▸ ⟨u₂, hu₂_mem, rfl⟩⟩
        have hz_inter : m₁.toCurve t₁ ∈ m₁.toSet ∩ m₂.toSet :=
          ⟨m₁.image_toCurve_Icc ▸ ⟨t₁, ht₁, rfl⟩,
           m₂.image_toCurve_Icc ▸ ⟨t₂, ht₂, ht₂_eq⟩⟩
        have hne_pts : m₂.toCurve u₂ ≠ m₁.toCurve t₁ := fun heq ↦
          hu₂_ne (m₂.injective_toCurve (heq.trans ht₂_eq.symm))
        have h2le : 2 ≤ (m₁.toSet ∩ m₂.toSet).ncard := by
          calc 2 = ({m₂.toCurve u₂, m₁.toCurve t₁} : Set ℂ).ncard :=
                (Set.ncard_pair hne_pts).symm
            _ ≤ (m₁.toSet ∩ m₂.toSet).ncard := Set.ncard_le_ncard (by
                intro x hx; rcases hx with rfl | rfl <;> assumption) hpw_pair.1
        omega
    · obtain ⟨s₁, hs₁, hzs₁, hsub₁⟩ := hpt m₁ hm₁ z hz1
      obtain ⟨s₂, hs₂, hzs₂, hsub₂⟩ := hpt m₂ hm₂ z hz2
      obtain ⟨c₁, hc₁, hd₁⟩ := smul_dir_of_subset hsub₁
      obtain ⟨c₂, hc₂, hd₂⟩ := smul_dir_of_subset hsub₂
      have hnonpar_s : cross2 (s₂.q - s₂.p) (s₁.q - s₁.p) ≠ 0 := by
        rw [hd₁, hd₂]
        have heq : cross2 (c₂ • (m₂.q - m₂.p)) (c₁ • (m₁.q - m₁.p)) =
            c₂ * c₁ * cross2 (m₂.q - m₂.p) (m₁.q - m₁.p) := by
          simp only [cross2_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
        rw [heq]; exact mul_ne_zero (mul_ne_zero hc₂ hc₁) hpar
      exact inter_mem_segVerts hs₁ hs₂ hnonpar_s hzs₁ hzs₂

private theorem sort_getElem_lt' {S : Finset ℝ} {i j : ℕ} (hi : i < (S.sort (· ≤ ·)).length)
    (hj : j < (S.sort (· ≤ ·)).length) (hij : i < j) :
    (S.sort (· ≤ ·))[i]'hi < (S.sort (· ≤ ·))[j]'hj :=
  lt_of_le_of_ne (List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·)) i j hi hj hij)
    (fun heq ↦ hij.ne ((List.Nodup.getElem_inj_iff (Finset.sort_nodup S (· ≤ ·))).mp heq))

private theorem sort_first_eq_min {S : Finset ℝ} {a : ℝ} (ha : a ∈ S) (hmin : ∀ x ∈ S, a ≤ x)
    (h0 : 0 < (S.sort (· ≤ ·)).length) : (S.sort (· ≤ ·))[0]'h0 = a := by
  have hle1 : a ≤ (S.sort (· ≤ ·))[0]'h0 :=
    hmin _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0))
  obtain ⟨k, hk, heq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr ha)
  have hle2 : (S.sort (· ≤ ·))[0]'h0 ≤ a := by
    rw [← heq]
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hlt
    · exact le_rfl
    · exact (sort_getElem_lt' h0 hk hlt).le
  exact le_antisymm hle2 hle1

private theorem sort_last_eq_max {S : Finset ℝ} {b : ℝ} (hb : b ∈ S) (hmax : ∀ x ∈ S, x ≤ b)
    (h0 : 0 < (S.sort (· ≤ ·)).length) :
    (S.sort (· ≤ ·))[(S.sort (· ≤ ·)).length - 1]'(by omega) = b := by
  have hle1 : (S.sort (· ≤ ·))[(S.sort (· ≤ ·)).length - 1]'(by omega) ≤ b :=
    hmax _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega)))
  obtain ⟨k, hk, heq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hb)
  have hle2 : b ≤ (S.sort (· ≤ ·))[(S.sort (· ≤ ·)).length - 1]'(by omega) := by
    rw [← heq]
    rcases eq_or_lt_of_le (show k ≤ (S.sort (· ≤ ·)).length - 1 by omega) with h | hlt
    · simp [h]
    · exact (sort_getElem_lt' hk (by omega) hlt).le
  exact le_antisymm hle1 hle2

private theorem sum_signedRayCross_pts (m : ClosedSegment) (L : List ℝ)
    (hstrict : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i]'hi < L[j]'hj)
    (q : ℂ) :
    ∀ k (hk : k + 1 < L.length),
      (∑ i ∈ Finset.range (k + 1),
        if hi : i + 1 < L.length then
          signedRayCross (m.toCurve (L[i]'(by omega))) (m.toCurve (L[i + 1]'hi)) q
        else 0) =
      signedRayCross (m.toCurve (L[0]'(by omega))) (m.toCurve (L[k + 1]'hk)) q := by
  intro k
  induction k with
  | zero => intro hk; simp [dite_eq_left hk]
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hk]
    have h01 : L[0]'(by omega) < L[k + 1]'(by omega) := hstrict 0 (k + 1) _ _ (by omega)
    have h12 : L[k + 1]'(by omega) < L[k + 2]'hk := hstrict (k + 1) (k + 2) _ _ (by omega)
    let t : ℝ := (L[k + 1]'(by omega) - L[0]'(by omega)) / (L[k + 2]'hk - L[0]'(by omega))
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hmid : AffineMap.lineMap (m.toCurve (L[0]'(by omega))) (m.toCurve (L[k + 2]'hk)) t =
        m.toCurve (L[k + 1]'(by omega)) := by
      have ht_mul : t * (L[k + 2]'hk - L[0]'(by omega)) =
        L[k + 1]'(by omega) - L[0]'(by omega) := by
        dsimp only [t]; exact div_mul_cancel₀ _ (by linarith)
      simp only [AffineMap.lineMap_apply_module', ClosedSegment.toCurve_apply]
      have h1 : t • (m.p + L[k + 2]'hk • (m.q - m.p) - (m.p + L[0]'(by omega) • (m.q - m.p))) +
          (m.p + L[0]'(by omega) • (m.q - m.p)) =
          m.p + (L[0]'(by omega) + t * (L[k + 2]'hk - L[0]'(by omega))) • (m.q - m.p) := by module
      rw [h1, ht_mul]; congr 2; ring
    have hsp := signedRayCross_split (m.toCurve (L[0]'(by omega))) (m.toCurve (L[k + 2]'hk)) q ht
    rwa [hmid] at hsp

private theorem sum_div_pts (m : ClosedSegment) (L : List ℝ) (v : ℂ) :
    ∀ k (hk : k + 1 < L.length),
      (∑ i ∈ Finset.range (k + 1),
        if hi : i + 1 < L.length then
          ((if m.toCurve (L[i]'(by omega)) = v then (1 : ℤ) else 0) -
           (if m.toCurve (L[i + 1]'hi) = v then 1 else 0))
        else 0) =
      (if m.toCurve (L[0]'(by omega)) = v then (1 : ℤ) else 0) -
      (if m.toCurve (L[k + 1]'hk) = v then 1 else 0) := by
  intro k
  induction k with
  | zero => intro hk; simp [dite_eq_left hk]
  | succ k ih =>
    intro hk; rw [Finset.sum_range_succ, ih (by omega), dite_eq_left hk]; ring

private theorem curveSubarc_segment_gamma (ch : CurveSubarc ClosedSegment) (t : ℝ) :
    (ch.toPlanarCurve ClosedSegment.toPlanarCurve).gamma t =
      AffineMap.lineMap (ch.src ClosedSegment.toPlanarCurve)
        (ch.dst ClosedSegment.toPlanarCurve) t := by
  rw [CurveSubarc.toPlanarCurve_eq, CurveSubarc.src_eq, CurveSubarc.dst_eq]
  cases ch.dir
  · simp only [Bool.false_eq_true, ↓reduceIte, PlanarCurve.reverse_gamma, PlanarCurve.subarc_gamma,
      ClosedSegment.toPlanarCurve_gamma, ClosedSegment.toCurve_apply,
      AffineMap.lineMap_apply_module', smul_eq_mul]; module
  · simp only [↓reduceIte, PlanarCurve.subarc_gamma, ClosedSegment.toPlanarCurve_gamma,
      ClosedSegment.toCurve_apply, AffineMap.lineMap_apply_module', smul_eq_mul]; module

/-- Constant factor in the order-3 segment outer-face bound `|E| ≤ segOuterFaceConst * k * α(k)`. -/
def segOuterFaceConst : ℕ := 1920388

/-- **Outer-face chord circulation for line segments (`main.tex:305-336`)**:
For any finite family `S : Finset ClosedSegment` of closed line segments (possibly collinear or
overlapping), there exists a vertex-balanced finite set `E : Finset (ℂ × ℂ)` of directed chords on
`segVerts S`, each contained in some segment of `S`, with exact `signedRayCross` sum `1` on
every point enclosed by `unionObjects ClosedSegment.toSet S`, and
`|E| ≤ 2 * dsMax 3 (4 * S.card) + 4 * S.card ≤ segOuterFaceConst * S.card * α(S.card)`. -/
theorem exists_segment_outerFace_circulation (S : Finset ClosedSegment) :
    ∃ E : Finset (ℂ × ℂ),
      (∀ e ∈ E, e.1 ≠ e.2 ∧ e.1 ∈ segVerts S ∧ e.2 ∈ segVerts S ∧
        ∃ s ∈ S, segment ℝ e.1 e.2 ⊆ s.toSet) ∧
      E.card ≤ 2 * dsMax 3 (4 * S.card) + 4 * S.card ∧
      E.card ≤ segOuterFaceConst * S.card * Nat.inverseAckermann S.card ∧
      (∀ v : ℂ, ∑ e ∈ E,
        ((if e.1 = v then (1 : ℤ) else 0) - if e.2 = v then 1 else 0) = 0) ∧
      (∀ q : ℂ, IsEnclosed (unionObjects ClosedSegment.toSet S) q →
        ∑ e ∈ E, signedRayCross e.1 e.2 q = 1) := by
  classical
  obtain ⟨M, hM_card, hM_union, hpw, hM_cov, hM_end, hM_pt⟩ := exists_collinear_merge S
  have hV_sub : curveArrVerts M ClosedSegment.toPlanarCurve hpw ⊆ segVerts S :=
    curveArrVerts_subset_segVerts hpw hM_end hM_pt
  obtain ⟨chords, hch_spec, hch_card, hch_disj, hch_div, hch_wind⟩ :=
    exists_outerFace_chord_circulation M ClosedSegment.toPlanarCurve le_rfl hpw
  let hosts (m : ClosedSegment) : Finset ClosedSegment := S.filter fun s ↦ s.toSet ⊆ m.toSet
  let cutParams (m : ClosedSegment) : Finset ℝ :=
    (hosts m).biUnion fun s ↦ {segProj m s.p, segProj m s.q}
  let cuts (ch : CurveSubarc ClosedSegment) : Finset ℝ :=
    (cutParams ch.idx).filter fun t ↦ ch.a < t ∧ t < ch.b
  let splitFin (ch : CurveSubarc ClosedSegment) : Finset ℝ := insert ch.a (insert ch.b (cuts ch))
  let splitList (ch : CurveSubarc ClosedSegment) : List ℝ := (splitFin ch).sort (· ≤ ·)
  have hlen_ge_two : ∀ ch : CurveSubarc ClosedSegment, 2 ≤ (splitList ch).length := fun ch ↦ by
    rw [Finset.length_sort]
    exact Finset.one_lt_card.mpr ⟨ch.a, Finset.mem_insert_self _ _, ch.b,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ch.hab.ne⟩
  have hlen_eq : ∀ ch : CurveSubarc ClosedSegment,
      (splitList ch).length = (cuts ch).card + 2 := fun ch ↦ by
    rw [Finset.length_sort]
    have ha_not : ch.a ∉ insert ch.b (cuts ch) := by
      simp only [Finset.mem_insert, Finset.mem_filter, cuts]
      rintro (h | ⟨-, h, -⟩)
      · exact ch.hab.ne h
      · exact lt_irrefl _ h
    have hb_not : ch.b ∉ cuts ch := by
      simp only [Finset.mem_filter, cuts]; rintro ⟨-, -, h⟩; exact lt_irrefl _ h
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not]
  have hfirst : ∀ ch : CurveSubarc ClosedSegment,
      (splitList ch)[0]'(by have := hlen_ge_two ch; omega) = ch.a := fun ch ↦
    sort_first_eq_min (Finset.mem_insert_self _ _) (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact ch.hab.le
        · exact (Finset.mem_filter.mp hx'').2.1.le) _
  have hlast : ∀ ch : CurveSubarc ClosedSegment,
      (splitList ch)[(splitList ch).length - 1]'(by have := hlen_ge_two ch; omega) = ch.b :=
    fun ch ↦ sort_last_eq_max (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ch.hab.le
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact le_rfl
          · exact (Finset.mem_filter.mp hx'').2.2.le)
      (by have h := hlen_ge_two ch; dsimp only [splitList, splitFin] at h; omega)
  have hsub_ab : ∀ (ch : CurveSubarc ClosedSegment) (k : ℕ) (hk : k + 1 < (splitList ch).length),
      ch.a ≤ (splitList ch)[k]'(by omega) ∧ (splitList ch)[k + 1]'hk ≤ ch.b := fun ch k hk ↦ by
    constructor
    · rw [← hfirst ch]
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
      · exact le_rfl
      · exact (sort_getElem_lt' _ _ hpos).le
    · rw [← hlast ch]
      rcases eq_or_lt_of_le (show k + 1 ≤ (splitList ch).length - 1 by omega) with h | hlt
      · simp [h]
      · exact (sort_getElem_lt' _ _ hlt).le
  let pieceEdge (ch : CurveSubarc ClosedSegment) (k : ℕ)
      (hk : k + 1 < (splitList ch).length) : ℂ × ℂ :=
    let p0 := ch.idx.toCurve ((splitList ch)[k]'(by omega))
    let p1 := ch.idx.toCurve ((splitList ch)[k + 1]'hk)
    if ch.dir then (p0, p1) else (p1, p0)
  let piecesOf (ch : CurveSubarc ClosedSegment) : Finset (ℂ × ℂ) :=
    (Finset.range ((splitList ch).length - 1)).attach.image fun ⟨k, hk⟩ ↦
      pieceEdge ch k (by have := Finset.mem_range.mp hk; have := hlen_ge_two ch; omega)
  let E : Finset (ℂ × ℂ) := chords.biUnion piecesOf
  have hpiece_prop : ∀ ch ∈ chords, ∀ k (hk : k + 1 < (splitList ch).length),
      let e := pieceEdge ch k hk
      e.1 ≠ e.2 ∧ e.1 ∈ segVerts S ∧ e.2 ∈ segVerts S ∧
        ∃ s ∈ S, segment ℝ e.1 e.2 ⊆ s.toSet := by
    intro ch hch k hk
    have hch_m := (hch_spec ch hch).1
    have ht_lt : (splitList ch)[k]'(by omega) < (splitList ch)[k + 1]'hk :=
      sort_getElem_lt' _ _ (Nat.lt_succ_self k)
    obtain ⟨ht_ge_a, ht_le_b⟩ := hsub_ab ch k hk
    have hpt_vert : ∀ j (hj : j < (splitList ch).length),
        ch.idx.toCurve ((splitList ch)[j]'hj) ∈ segVerts S := fun j hj ↦ by
      have hm := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
      rcases Finset.mem_insert.mp hm with h | hm'
      · rw [h]; have hsd := (hch_spec ch hch).2
        cases hdir : ch.dir
        · have h1 := hV_sub hsd.2
          simp only [CurveSubarc.dst_eq, hdir, Bool.false_eq_true, ↓reduceIte,
            ClosedSegment.toPlanarCurve_gamma] at h1
          exact h1
        · have h1 := hV_sub hsd.1
          simp only [CurveSubarc.src_eq, hdir, ↓reduceIte,
            ClosedSegment.toPlanarCurve_gamma] at h1
          exact h1
      · rcases Finset.mem_insert.mp hm' with h | hm''
        · rw [h]; have hsd := (hch_spec ch hch).2
          cases hdir : ch.dir
          · have h1 := hV_sub hsd.1
            simp only [CurveSubarc.src_eq, hdir, Bool.false_eq_true, ↓reduceIte,
              ClosedSegment.toPlanarCurve_gamma] at h1
            exact h1
          · have h1 := hV_sub hsd.2
            simp only [CurveSubarc.dst_eq, hdir, ↓reduceIte,
              ClosedSegment.toPlanarCurve_gamma] at h1
            exact h1
        · obtain ⟨s, hs, hts⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hm'').1
          obtain ⟨hs_mem, hs_sub⟩ := Finset.mem_filter.mp hs
          have hsp_eq : s.p = ch.idx.toCurve (segProj ch.idx s.p) := by
            have hp := hs_sub (s.toSet_eq ▸ left_mem_segment ℝ s.p s.q)
            rw [← ch.idx.image_toCurve_Icc] at hp
            obtain ⟨u, -, hu⟩ := hp; rw [← hu, segProj_toCurve]
          have hsq_eq : s.q = ch.idx.toCurve (segProj ch.idx s.q) := by
            have hq := hs_sub (s.toSet_eq ▸ right_mem_segment ℝ s.p s.q)
            rw [← ch.idx.image_toCurve_Icc] at hq
            obtain ⟨u, -, hu⟩ := hq; rw [← hu, segProj_toCurve]
          rcases Finset.mem_insert.mp hts with heq | hts'
          · rw [heq, ← hsp_eq]; exact (endpoints_mem_segVerts hs_mem).1
          · rw [Finset.mem_singleton.mp hts', ← hsq_eq]; exact (endpoints_mem_segVerts hs_mem).2
    let t0 := (splitList ch)[k]'(by omega)
    let t1 := (splitList ch)[k + 1]'hk
    let tmid := (t0 + t1) / 2
    have hmid_mem : ch.idx.toCurve tmid ∈ ch.idx.toSet :=
      ch.idx.image_toCurve_Icc ▸ ⟨tmid, ⟨by dsimp only [tmid, t0, t1]; linarith [ch.ha, ht_ge_a,
        ht_lt],
        by dsimp only [tmid, t0, t1]; linarith [ch.hb, ht_le_b, ht_lt]⟩, rfl⟩
    obtain ⟨s, hs_S, hmid_s, hs_sub⟩ := hM_pt ch.idx hch_m (ch.idx.toCurve tmid) hmid_mem
    have hs_host : s ∈ hosts ch.idx := Finset.mem_filter.mpr ⟨hs_S, hs_sub⟩
    let ap := segProj ch.idx s.p; let aq := segProj ch.idx s.q
    have hsp_eq : s.p = ch.idx.toCurve ap := by
      have hp := hs_sub (s.toSet_eq ▸ left_mem_segment ℝ s.p s.q)
      rw [← ch.idx.image_toCurve_Icc] at hp
      obtain ⟨u, -, hu⟩ := hp; dsimp only [ap]; rw [← hu, segProj_toCurve]
    have hsq_eq : s.q = ch.idx.toCurve aq := by
      have hq := hs_sub (s.toSet_eq ▸ right_mem_segment ℝ s.p s.q)
      rw [← ch.idx.image_toCurve_Icc] at hq
      obtain ⟨u, -, hu⟩ := hq; dsimp only [aq]; rw [← hu, segProj_toCurve]
    have hmid_bounds : min ap aq ≤ tmid ∧ tmid ≤ max ap aq := by
      rw [← s.image_toCurve_Icc] at hmid_s; obtain ⟨u, hu, heq⟩ := hmid_s
      have h1 : s.toCurve u = ch.idx.toCurve (ap + u * (aq - ap)) := by
        rw [ClosedSegment.toCurve_apply, hsp_eq, hsq_eq, ClosedSegment.toCurve_apply,
          ClosedSegment.toCurve_apply, ClosedSegment.toCurve_apply]; module
      have ht_eq : tmid = ap + u * (aq - ap) := ch.idx.injective_toCurve (heq.symm.trans h1)
      rw [ht_eq]
      rcases le_total ap aq with h | h
      · rw [min_eq_left h, max_eq_right h]; exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      · rw [min_eq_right h, max_eq_left h]; exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    have hnot_in_Ioo : ∀ x ∈ cutParams ch.idx, ¬ (t0 < x ∧ x < t1) := by
      intro x hx ⟨hx0, hx1⟩
      have hx_mem : x ∈ splitList ch := (Finset.mem_sort (· ≤ ·)).mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hx, lt_of_le_of_lt ht_ge_a hx0, lt_of_lt_of_le hx1 ht_le_b⟩)))
      obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx_mem
      have hj_gt : k < j := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hx0.ne hxj
        · have hk_lt : k < (splitList ch).length := by omega
          exact hx0.not_ge (hxj ▸ (sort_getElem_lt' hj hk_lt hlt).le)
      have hj_lt : j < k + 1 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact hx1.ne hxj.symm
        · exact hx1.not_ge (hxj ▸ (sort_getElem_lt' hk hj hlt).le)
      omega
    have hmin_cut : min ap aq ∈ cutParams ch.idx := Finset.mem_biUnion.mpr ⟨s, hs_host, by
      dsimp only [ap, aq]; rcases min_cases (segProj ch.idx s.p) (segProj ch.idx s.q) with
        ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]⟩
    have hmax_cut : max ap aq ∈ cutParams ch.idx := Finset.mem_biUnion.mpr ⟨s, hs_host, by
      dsimp only [ap, aq]; rcases max_cases (segProj ch.idx s.p) (segProj ch.idx s.q) with
        ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]⟩
    have hmin_le : min ap aq ≤ t0 := by
      by_contra hgt; push Not at hgt
      exact hnot_in_Ioo _ hmin_cut ⟨hgt, lt_of_le_of_lt hmid_bounds.1 (by dsimp [tmid]; linarith)⟩
    have hmax_ge : t1 ≤ max ap aq := by
      by_contra hlt; push Not at hlt
      exact hnot_in_Ioo _ hmax_cut ⟨lt_of_lt_of_le (by dsimp [tmid]; linarith) hmid_bounds.2, hlt⟩
    have hm_end_s : ∀ u, min ap aq ≤ u → u ≤ max ap aq → ch.idx.toCurve u ∈ s.toSet := by
      intro u hu1 hu2
      have hne_a : aq - ap ≠ 0 := fun h0 ↦ s.ne (by rw [hsp_eq, hsq_eq, show ap = aq by linarith])
      rw [← s.image_toCurve_Icc]
      refine ⟨(u - ap) / (aq - ap), ?_, ?_⟩
      · rcases lt_or_gt_of_ne (sub_ne_zero.mp hne_a).symm with h | h
        · rw [min_eq_left (a := ap) (b := aq) h.le] at hu1
          rw [max_eq_right (a := ap) (b := aq) h.le] at hu2
          exact ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith)⟩
        · rw [min_eq_right (a := ap) (b := aq) h.le] at hu1
          rw [max_eq_left (a := ap) (b := aq) h.le] at hu2
          exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
            (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
      · have hmul : (u - ap) / (aq - ap) * (aq - ap) = u - ap := div_mul_cancel₀ _ hne_a
        rw [ClosedSegment.toCurve_apply, hsp_eq, hsq_eq, ClosedSegment.toCurve_apply,
          ClosedSegment.toCurve_apply, ClosedSegment.toCurve_apply]
        have h1 : ch.idx.p + ap • (ch.idx.q - ch.idx.p) +
            ((u - ap) / (aq - ap)) •
              (ch.idx.p + aq • (ch.idx.q - ch.idx.p) - (ch.idx.p + ap • (ch.idx.q - ch.idx.p))) =
            ch.idx.p + (ap + (u - ap) / (aq - ap) * (aq - ap)) • (ch.idx.q - ch.idx.p) := by module
        rw [h1, hmul]; congr 2; ring
    have hseg_sub := s.convex_toSet.segment_subset
      (hm_end_s t0 hmin_le (ht_lt.le.trans hmax_ge)) (hm_end_s t1 (hmin_le.trans ht_lt.le) hmax_ge)
    dsimp only [pieceEdge]; split_ifs
    · exact ⟨fun h ↦ ht_lt.ne (ch.idx.injective_toCurve h),
        hpt_vert k (by omega), hpt_vert (k + 1) hk, s, hs_S, hseg_sub⟩
    · exact ⟨fun h ↦ ht_lt.ne' (ch.idx.injective_toCurve h),
        hpt_vert (k + 1) hk, hpt_vert k (by omega), s, hs_S, by rwa [segment_symm]⟩
  have hpiece_inj : ∀ ch ∈ chords,
      ∀ k₁ (hk₁ : k₁ + 1 < (splitList ch).length) k₂ (hk₂ : k₂ + 1 < (splitList ch).length),
        pieceEdge ch k₁ hk₁ = pieceEdge ch k₂ hk₂ → k₁ = k₂ := by
    intro ch _ k₁ hk₁ k₂ hk₂ heq
    have hnd := Finset.sort_nodup (splitFin ch) (· ≤ ·)
    dsimp only [pieceEdge] at heq
    cases hb : ch.dir
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
      exact (List.Nodup.getElem_inj_iff hnd).mp (ch.idx.injective_toCurve heq.2)
    · simp only [hb, ↓reduceIte, Prod.mk.injEq] at heq
      exact (List.Nodup.getElem_inj_iff hnd).mp (ch.idx.injective_toCurve heq.1)
  have hpieces_disj : (chords : Set (CurveSubarc ClosedSegment)).PairwiseDisjoint piecesOf := by
    intro ch₁ hch₁ ch₂ hch₂ hne
    change Disjoint (piecesOf ch₁) (piecesOf ch₂)
    rw [Finset.disjoint_left]; intro e he₁ he₂
    obtain ⟨⟨k₁, hk₁⟩, -, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨⟨k₂, hk₂⟩, -, heq⟩ := Finset.mem_image.mp he₂
    have hk₁' : k₁ + 1 < (splitList ch₁).length := by
      have := Finset.mem_range.mp hk₁; have := hlen_ge_two ch₁; omega
    have hk₂' : k₂ + 1 < (splitList ch₂).length := by
      have := Finset.mem_range.mp hk₂; have := hlen_ge_two ch₂; omega
    have ht1_lt : (splitList ch₁)[k₁]'(by omega) < (splitList ch₁)[k₁ + 1]'hk₁' :=
      sort_getElem_lt' _ _ (Nat.lt_succ_self k₁)
    have ht2_lt : (splitList ch₂)[k₂]'(by omega) < (splitList ch₂)[k₂ + 1]'hk₂' :=
      sort_getElem_lt' _ _ (Nat.lt_succ_self k₂)
    obtain ⟨ha1, hb1⟩ := hsub_ab ch₁ k₁ hk₁'
    obtain ⟨ha2, hb2⟩ := hsub_ab ch₂ k₂ hk₂'
    by_cases hidx : ch₁.idx = ch₂.idx
    · have h1_eq : pieceEdge ch₁ k₁ hk₁' = pieceEdge ch₂ k₂ hk₂' := heq.symm
      dsimp only [pieceEdge] at h1_eq; rw [hidx] at h1_eq
      cases hd1 : ch₁.dir <;> cases hd2 : ch₂.dir
      · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h1_eq
        have hdisj := hch_disj ch₁ hch₁ ch₂ hch₂ hne hidx (hd1.trans hd2.symm)
        have ha_eq := ch₂.idx.injective_toCurve h1_eq.2
        have hb_eq := ch₂.idx.injective_toCurve h1_eq.1
        exact Set.disjoint_left.mp hdisj
          (show ((splitList ch₁)[k₁]'(by omega) + (splitList ch₁)[k₁ + 1]'hk₁') / 2 ∈
            Set.Ioo ch₁.a ch₁.b from ⟨by linarith, by linarith⟩)
          ⟨by linarith, by linarith⟩
      · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h1_eq
        have := ch₂.idx.injective_toCurve h1_eq.1; have :=
          ch₂.idx.injective_toCurve h1_eq.2; linarith
      · simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h1_eq
        have := ch₂.idx.injective_toCurve h1_eq.1; have :=
          ch₂.idx.injective_toCurve h1_eq.2; linarith
      · simp only [hd1, hd2, ↓reduceIte, Prod.mk.injEq] at h1_eq
        have hdisj := hch_disj ch₁ hch₁ ch₂ hch₂ hne hidx (hd1.trans hd2.symm)
        have ha_eq := ch₂.idx.injective_toCurve h1_eq.1
        have hb_eq := ch₂.idx.injective_toCurve h1_eq.2
        exact Set.disjoint_left.mp hdisj
          (show ((splitList ch₁)[k₁]'(by omega) + (splitList ch₁)[k₁ + 1]'hk₁') / 2 ∈
            Set.Ioo ch₁.a ch₁.b from ⟨by linarith, by linarith⟩)
          ⟨by linarith, by linarith⟩
    · have hpw_pair := pairwiseInterBound_iff.mp hpw ch₁.idx (hch_spec ch₁ hch₁).1
        ch₂.idx (hch_spec ch₂ hch₂).1 hidx
      rw [ClosedSegment.toPlanarCurve_toSet, ClosedSegment.toPlanarCurve_toSet] at hpw_pair
      have hmem_of : ∀ (ch : CurveSubarc ClosedSegment) k (hk : k + 1 < (splitList ch).length),
          (pieceEdge ch k hk).1 ∈ ch.idx.toSet ∧ (pieceEdge ch k hk).2 ∈ ch.idx.toSet := by
        intro ch k hk
        obtain ⟨ha, hb⟩ := hsub_ab ch k hk
        have hlt : (splitList ch)[k]'(by omega) < (splitList ch)[k + 1]'hk :=
          sort_getElem_lt' _ _ (Nat.lt_succ_self k)
        have hm0 : ch.idx.toCurve ((splitList ch)[k]'(by omega)) ∈ ch.idx.toSet :=
          ch.idx.image_toCurve_Icc ▸ ⟨_, ⟨ch.ha.trans ha, (hlt.le.trans hb).trans ch.hb⟩, rfl⟩
        have hm1 : ch.idx.toCurve ((splitList ch)[k + 1]'hk) ∈ ch.idx.toSet :=
          ch.idx.image_toCurve_Icc ▸ ⟨_, ⟨ch.ha.trans (ha.trans hlt.le), hb.trans ch.hb⟩, rfl⟩
        dsimp only [pieceEdge]; split_ifs
        · exact ⟨hm0, hm1⟩
        · exact ⟨hm1, hm0⟩
      have hmem1 := hmem_of ch₁ k₁ hk₁'
      have hmem2 := hmem_of ch₂ k₂ hk₂'
      have heq' : pieceEdge ch₂ k₂ hk₂' = pieceEdge ch₁ k₁ hk₁' := heq
      rw [heq'] at hmem2
      have h2le : 2 ≤ (ch₁.idx.toSet ∩ ch₂.idx.toSet).ncard := by
        calc 2 = ({(pieceEdge ch₁ k₁ hk₁').1, (pieceEdge ch₁ k₁ hk₁').2} : Set ℂ).ncard :=
              (Set.ncard_pair (hpiece_prop ch₁ hch₁ k₁ hk₁').1).symm
          _ ≤ (ch₁.idx.toSet ∩ ch₂.idx.toSet).ncard := Set.ncard_le_ncard (by
              intro x hx; rcases hx with rfl | rfl
              · exact ⟨hmem1.1, hmem2.1⟩
              · exact ⟨hmem1.2, hmem2.2⟩) hpw_pair.1
      omega
  have hcard_E : E.card ≤ 2 * dsMax 3 (4 * S.card) + 4 * S.card := by
    have h2 : ∀ ch ∈ chords, (piecesOf ch).card ≤ (cuts ch).card + 1 := fun ch _ ↦ by
      calc (piecesOf ch).card
          ≤ (Finset.range ((splitList ch).length - 1)).attach.card := Finset.card_image_le
        _ = (splitList ch).length - 1 := by rw [Finset.card_attach, Finset.card_range]
        _ = (cuts ch).card + 1 := by rw [hlen_eq ch]; omega
    have hsum_cuts : ∑ ch ∈ chords, (cuts ch).card ≤ 4 * S.card := by
      let S_orient : Finset (ClosedSegment × Bool) := M ×ˢ (Finset.univ : Finset Bool)
      have hpart : ∑ ch ∈ chords, (cuts ch).card =
          ∑ α ∈ S_orient, ∑ ch ∈ chords.filter (fun c ↦ (c.idx, c.dir) = α), (cuts ch).card := by
        rw [← Finset.sum_biUnion (by
          intro α₁ _ α₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro c h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        congr 1; ext ch
        simp only [Finset.mem_biUnion, Finset.mem_filter, S_orient, Finset.mem_product,
          Finset.mem_univ, and_true]
        exact ⟨fun h ↦ ⟨(ch.idx, ch.dir), (hch_spec ch h).1, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
      rw [hpart]
      have hper_α : ∀ α ∈ S_orient,
          ∑ ch ∈ chords.filter (fun c ↦ (c.idx, c.dir) = α), (cuts ch).card ≤
            2 * (hosts α.1).card := fun α _ ↦ by
        have hdisj_cuts : (chords.filter (fun c ↦ (c.idx, c.dir) = α) :
            Set (CurveSubarc ClosedSegment)).PairwiseDisjoint cuts := by
          intro c₁ hc₁ c₂ hc₂ hne; change Disjoint (cuts c₁) (cuts c₂)
          rw [Finset.disjoint_left]; intro t ht1 ht2
          have h1 := Finset.mem_filter.mp hc₁; have h2 := Finset.mem_filter.mp hc₂
          have hp := h1.2.trans h2.2.symm
          exact Set.disjoint_left.mp
            (hch_disj c₁ h1.1 c₂ h2.1 hne (congrArg Prod.fst hp) (congrArg Prod.snd hp))
            (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht2).2
        calc ∑ ch ∈ chords.filter (fun c ↦ (c.idx, c.dir) = α), (cuts ch).card
            = ((chords.filter (fun c ↦ (c.idx, c.dir) = α)).biUnion cuts).card :=
              (Finset.card_biUnion hdisj_cuts).symm
          _ ≤ (cutParams α.1).card := Finset.card_le_card fun t ht ↦ by
              obtain ⟨c, hc, htc⟩ := Finset.mem_biUnion.mp ht
              rw [← congrArg Prod.fst (Finset.mem_filter.mp hc).2]
              exact (Finset.mem_filter.mp htc).1
          _ ≤ ∑ s ∈ hosts α.1, ({segProj α.1 s.p, segProj α.1 s.q} : Finset ℝ).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _s ∈ hosts α.1, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
          _ = 2 * (hosts α.1).card := by simp [mul_comm]
      have hhosts_disj : (M : Set ClosedSegment).PairwiseDisjoint hosts := by
        intro m₁ hm₁ m₂ hm₂ hne; change Disjoint (hosts m₁) (hosts m₂)
        rw [Finset.disjoint_left]; intro s hs₁ hs₂
        have hsub1 := (Finset.mem_filter.mp hs₁).2; have hsub2 := (Finset.mem_filter.mp hs₂).2
        have hpw_pair := pairwiseInterBound_iff.mp hpw m₁ hm₁ m₂ hm₂ hne
        rw [ClosedSegment.toPlanarCurve_toSet, ClosedSegment.toPlanarCurve_toSet] at hpw_pair
        have h2le : 2 ≤ (m₁.toSet ∩ m₂.toSet).ncard := by
          calc 2 = ({s.p, s.q} : Set ℂ).ncard := (Set.ncard_pair s.ne).symm
            _ ≤ (m₁.toSet ∩ m₂.toSet).ncard := Set.ncard_le_ncard (by
                intro x hx; rcases hx with rfl | rfl
                · exact ⟨hsub1 (s.toSet_eq ▸ left_mem_segment ℝ s.p s.q),
                    hsub2 (s.toSet_eq ▸ left_mem_segment ℝ s.p s.q)⟩
                · exact ⟨hsub1 (s.toSet_eq ▸ right_mem_segment ℝ s.p s.q),
                    hsub2 (s.toSet_eq ▸ right_mem_segment ℝ s.p s.q)⟩) hpw_pair.1
        omega
      have hsum_hosts : ∑ m ∈ M, (hosts m).card ≤ S.card := by
        rw [← Finset.card_biUnion hhosts_disj]
        exact Finset.card_le_card fun s hs ↦ by
          obtain ⟨m, -, hms⟩ := Finset.mem_biUnion.mp hs; exact (Finset.mem_filter.mp hms).1
      calc ∑ α ∈ S_orient, ∑ ch ∈ chords.filter (fun c ↦ (c.idx, c.dir) = α), (cuts ch).card
          ≤ ∑ α ∈ S_orient, 2 * (hosts α.1).card := Finset.sum_le_sum hper_α
        _ = 4 * ∑ m ∈ M, (hosts m).card := by
            simp only [S_orient, Finset.sum_product, Fintype.sum_bool]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        _ ≤ 4 * S.card := Nat.mul_le_mul_left 4 hsum_hosts
    have hds_mono := dsMax_mono_right 3 (Nat.mul_le_mul_left 4 hM_card)
    calc E.card
        ≤ ∑ ch ∈ chords, (piecesOf ch).card := Finset.card_biUnion_le
      _ ≤ ∑ ch ∈ chords, ((cuts ch).card + 1) := Finset.sum_le_sum h2
      _ = (∑ ch ∈ chords, (cuts ch).card) + chords.card := by rw [Finset.sum_add_distrib]; simp
      _ ≤ 4 * S.card + 2 * dsMax 3 (4 * M.card) := Nat.add_le_add hsum_cuts hch_card
      _ ≤ 2 * dsMax 3 (4 * S.card) + 4 * S.card := by omega
  have hcard_alpha : E.card ≤ segOuterFaceConst * S.card * Nat.inverseAckermann S.card := by
    by_cases h0 : S.card = 0
    · have hds0 : dsMax 3 (4 * S.card) = 0 := by
        rw [h0, mul_zero]
        obtain ⟨w, -, hlen⟩ := exists_dsMax_witness 3 0
        rw [← hlen]; cases w with
        | nil => rfl
        | cons a _ => exact Fin.elim0 a
      rw [hds0, h0] at hcard_E; omega
    · by_cases h1 : S.card = 1
      · have hds4 : dsMax 3 4 ≤ (3 + 1) * 4 ^ 2 + 1 := by
          obtain ⟨w, hw, hlen⟩ := exists_dsMax_witness 3 4
          rw [← hlen]; simpa [Fintype.card_fin] using length_le_of_isDSSequence hw
        have hα1 := Nat.one_le_inverseAckermann 1
        rw [h1] at hcard_E ⊢; unfold segOuterFaceConst; nlinarith
      · have h4 := dsMax_mul_four_le (s := 3) (by omega) (by omega : 2 ≤ S.card)
        have h3 := dsMax_three_le_mul_inverseAckermann S.card
        have hα1 := Nat.one_le_inverseAckermann S.card
        unfold segOuterFaceConst; nlinarith
  have hsum_E : ∀ (g : ℂ × ℂ → ℤ),
      ∑ e ∈ E, g e =
        ∑ ch ∈ chords, ∑ k ∈ Finset.range ((splitList ch).length - 1),
          if hk : k + 1 < (splitList ch).length then g (pieceEdge ch k hk) else 0 := fun g ↦ by
    rw [Finset.sum_biUnion hpieces_disj]
    refine Finset.sum_congr rfl fun ch hch ↦ ?_
    rw [Finset.sum_image (by
      rintro ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ heq; exact Subtype.ext (hpiece_inj ch hch k₁ _ k₂ _ heq))]
    rw [← Finset.sum_attach (Finset.range ((splitList ch).length - 1))]
    refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
    have hk' : k + 1 < (splitList ch).length := by
      have := Finset.mem_range.mp hk; have := hlen_ge_two ch; omega
    rw [dite_eq_left hk']
  refine ⟨E, ?_, hcard_E, hcard_alpha, ?_, ?_⟩
  · intro e he
    obtain ⟨ch, hch, hep⟩ := Finset.mem_biUnion.mp he
    obtain ⟨⟨k, hk⟩, -, rfl⟩ := Finset.mem_image.mp hep
    exact hpiece_prop ch hch k _
  · intro v
    rw [hsum_E]
    have hch_eq : ∀ ch ∈ chords,
        (∑ k ∈ Finset.range ((splitList ch).length - 1),
          if hk : k + 1 < (splitList ch).length then
            ((if (pieceEdge ch k hk).1 = v then (1 : ℤ) else 0) -
             if (pieceEdge ch k hk).2 = v then 1 else 0)
          else 0) =
        (if ch.src ClosedSegment.toPlanarCurve = v then (1 : ℤ) else 0) -
        (if ch.dst ClosedSegment.toPlanarCurve = v then 1 else 0) := fun ch _ ↦ by
      have hl := hlen_ge_two ch
      have hlen_sub : (splitList ch).length - 1 = ((splitList ch).length - 2) + 1 := by omega
      have hsum_f := sum_div_pts ch.idx (splitList ch) v ((splitList ch).length - 2) (by omega)
      have hlast_idx : (splitList ch).length - 2 + 1 = (splitList ch).length - 1 := by omega
      rw [hlen_sub]
      cases hdir : ch.dir
      · have hneg : (∑ k ∈ Finset.range (((splitList ch).length - 2) + 1),
            if hk : k + 1 < (splitList ch).length then
              ((if (pieceEdge ch k hk).1 = v then (1 : ℤ) else 0) -
               if (pieceEdge ch k hk).2 = v then 1 else 0) else 0) =
          -(∑ k ∈ Finset.range (((splitList ch).length - 2) + 1),
            if hk : k + 1 < (splitList ch).length then
              ((if ch.idx.toCurve ((splitList ch)[k]'(by omega)) = v then (1 : ℤ) else 0) -
               if ch.idx.toCurve ((splitList ch)[k + 1]'hk) = v then 1 else 0) else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k + 1 < (splitList ch).length
          · rw [dite_eq_left hk, dite_eq_left hk]
            simp only [pieceEdge, hdir, Bool.false_eq_true, ↓reduceIte]; ring
          · rw [dite_eq_right hk, dite_eq_right hk, neg_zero]
        rw [hneg, hsum_f]
        simp only [hlast_idx, hfirst ch, hlast ch, CurveSubarc.src_eq, CurveSubarc.dst_eq, hdir,
          Bool.false_eq_true, ↓reduceIte, ClosedSegment.toPlanarCurve_gamma]; ring
      · have hpos : (∑ k ∈ Finset.range (((splitList ch).length - 2) + 1),
            if hk : k + 1 < (splitList ch).length then
              ((if (pieceEdge ch k hk).1 = v then (1 : ℤ) else 0) -
               if (pieceEdge ch k hk).2 = v then 1 else 0) else 0) =
          ∑ k ∈ Finset.range (((splitList ch).length - 2) + 1),
            if hk : k + 1 < (splitList ch).length then
              ((if ch.idx.toCurve ((splitList ch)[k]'(by omega)) = v then (1 : ℤ) else 0) -
               if ch.idx.toCurve ((splitList ch)[k + 1]'hk) = v then 1 else 0) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k + 1 < (splitList ch).length
          · rw [dite_eq_left hk, dite_eq_left hk]; simp only [pieceEdge, hdir, ↓reduceIte]
          · rw [dite_eq_right hk, dite_eq_right hk]
        rw [hpos, hsum_f]
        simp only [hlast_idx, hfirst ch, hlast ch, CurveSubarc.src_eq, CurveSubarc.dst_eq, hdir,
          ↓reduceIte, ClosedSegment.toPlanarCurve_gamma]
    rw [Finset.sum_congr rfl hch_eq]; exact hch_div v
  · intro q hq
    rw [hsum_E]
    have hch_eq : ∀ ch ∈ chords,
        (∑ k ∈ Finset.range ((splitList ch).length - 1),
          if hk : k + 1 < (splitList ch).length then
            signedRayCross (pieceEdge ch k hk).1 (pieceEdge ch k hk).2 q else 0) =
        signedRayCross (ch.src ClosedSegment.toPlanarCurve)
          (ch.dst ClosedSegment.toPlanarCurve) q := fun ch _ ↦ by
      have hl := hlen_ge_two ch
      have hlen_sub : (splitList ch).length - 1 = ((splitList ch).length - 2) + 1 := by omega
      have hsum_s := sum_signedRayCross_pts ch.idx (splitList ch)
        (fun i j hi hj hij ↦ sort_getElem_lt' hi hj hij) q ((splitList ch).length - 2) (by omega)
      have hlast_idx : (splitList ch).length - 2 + 1 = (splitList ch).length - 1 := by omega
      rw [hlen_sub]
      cases hdir : ch.dir
      · have hneg : (∑ k ∈ Finset.range (((splitList ch).length - 2) + 1),
            if hk : k + 1 < (splitList ch).length then
              signedRayCross (pieceEdge ch k hk).1 (pieceEdge ch k hk).2 q else 0) =
          -(∑ k ∈ Finset.range (((splitList ch).length - 2) + 1),
            if hk : k + 1 < (splitList ch).length then
              signedRayCross (ch.idx.toCurve ((splitList ch)[k]'(by omega)))
                (ch.idx.toCurve ((splitList ch)[k + 1]'hk)) q else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hk
          · simp only [pieceEdge, hdir, Bool.false_eq_true, ↓reduceIte]
            exact signedRayCross_reverse _ _ q
          · simp
        rw [hneg, hsum_s]
        simp only [hlast_idx, hfirst ch, hlast ch, CurveSubarc.src_eq, CurveSubarc.dst_eq, hdir,
          Bool.false_eq_true, ↓reduceIte, ClosedSegment.toPlanarCurve_gamma]
        exact (signedRayCross_reverse _ _ q).symm
      · have hpos : (∑ k ∈ Finset.range (((splitList ch).length - 2) + 1),
            if hk : k + 1 < (splitList ch).length then
              signedRayCross (pieceEdge ch k hk).1 (pieceEdge ch k hk).2 q else 0) =
          ∑ k ∈ Finset.range (((splitList ch).length - 2) + 1),
            if hk : k + 1 < (splitList ch).length then
              signedRayCross (ch.idx.toCurve ((splitList ch)[k]'(by omega)))
                (ch.idx.toCurve ((splitList ch)[k + 1]'hk)) q else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hk
          · simp only [pieceEdge, hdir, ↓reduceIte]
          · rfl
        rw [hpos, hsum_s]
        simp only [hlast_idx, hfirst ch, hlast ch, CurveSubarc.src_eq, CurveSubarc.dst_eq, hdir,
          ↓reduceIte, ClosedSegment.toPlanarCurve_gamma]
    rw [Finset.sum_congr rfl hch_eq]
    have hq_M : IsEnclosed (unionObjects (fun m ↦ m.toPlanarCurve.toSet) M) q := by
      have heq : unionObjects (fun m ↦ m.toPlanarCurve.toSet) M =
          unionObjects ClosedSegment.toSet S := by
        rw [← hM_union]; simp [ClosedSegment.toPlanarCurve_toSet]
      rwa [heq]
    have hq_not_seg : ∀ ch ∈ chords,
        q ∉ segment ℝ (ch.src ClosedSegment.toPlanarCurve)
          (ch.dst ClosedSegment.toPlanarCurve) := fun ch hch hmem ↦ by
      have hq_not_M : q ∉ unionObjects ClosedSegment.toSet M := by rw [hM_union]; exact hq.notMem
      have hsub_seg : segment ℝ (ch.src ClosedSegment.toPlanarCurve)
          (ch.dst ClosedSegment.toPlanarCurve) ⊆ ch.idx.toSet := by
        rw [segment_eq_image_lineMap]; rintro _ ⟨t, ht, rfl⟩
        rw [← curveSubarc_segment_gamma ch t]
        have hmem_c : (ch.toPlanarCurve ClosedSegment.toPlanarCurve).gamma t ∈
            (ch.toPlanarCurve ClosedSegment.toPlanarCurve).toSet := by
          rw [PlanarCurve.toSet_eq]; exact ⟨t, ht, rfl⟩
        simpa [ClosedSegment.toPlanarCurve_toSet] using
          CurveSubarc.toSet_subset ClosedSegment.toPlanarCurve ch hmem_c
      exact hq_not_M (mem_unionObjects_iff.mpr ⟨ch.idx, (hch_spec ch hch).1, hsub_seg hmem⟩)
    rw [sum_signedRayCross_eq_sum_arcIntWind_of_div_zero chords
      (fun ch ↦ ch.src ClosedSegment.toPlanarCurve)
      (fun ch ↦ ch.dst ClosedSegment.toPlanarCurve) hch_div hq_not_seg]
    have heq_arc : ∀ ch ∈ chords,
        arcIntWind (AffineMap.lineMap (ch.src ClosedSegment.toPlanarCurve)
          (ch.dst ClosedSegment.toPlanarCurve)) 0 1 q =
        arcIntWind (ch.toPlanarCurve ClosedSegment.toPlanarCurve).gamma 0 1 q := fun ch _ ↦ by
      congr 1; ext t; exact (curveSubarc_segment_gamma ch t).symm
    rw [Finset.sum_congr rfl heq_arc]
    exact (hch_wind q hq_M).2

end CollinearMerge

end Papers.arxiv_2402_17322
