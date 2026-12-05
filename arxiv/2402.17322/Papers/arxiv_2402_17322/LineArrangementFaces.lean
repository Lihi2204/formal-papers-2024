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

public import Papers.arxiv_2402_17322.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.ConnectedComponents

/-!
# Faces of Compact Sets and Straight-Line Arrangement Face Count

This module establishes the face decomposition of `Kᶜ` for compact planar sets `K ⊆ ℂ` and proves
the elementary quadratic face-count bound `≤ M * (M + 1) / 2 + 1` for a finite family of `M`
straight-line segments, unconditionally under standard Lean axioms.

## Main definitions and results
- `faceSet` and `outerFace`: connected components of `Kᶜ` and the unique unbounded outer face,
  with `faceSet_outerFace` and `isEnclosed_iff_ne_outerFace`.
- `cross2` and `segDet`: signed 2D cross product and signed line functional for `ClosedSegment`.
- `finite_connectedComponents_compl_unionSegments` and
  `card_connectedComponents_compl_unionSegments_le`: sign-cell proof that the complement of `M`
  closed segments has at most `M * (M + 1) / 2 + 1` faces.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Metric Set

/-! ### Faces and the unique outer face of a compact set -/

section Faces

/-- The subset of `ℂ` corresponding to a connected component (face) `f` of `Kᶜ`. -/
def faceSet {K : Set ℂ} (f : ConnectedComponents ↥Kᶜ) : Set ℂ :=
  ((↑) : ↥Kᶜ → ℂ) '' {p : ↥Kᶜ | ConnectedComponents.mk p = f}

/-- Membership characterization for `faceSet`. -/
theorem mem_faceSet_iff {K : Set ℂ} {f : ConnectedComponents ↥Kᶜ} {z : ℂ} :
    z ∈ faceSet f ↔ ∃ hz : z ∈ Kᶜ, ConnectedComponents.mk (⟨z, hz⟩ : ↥Kᶜ) = f := by
  simp only [faceSet, Set.mem_image, Subtype.exists, exists_and_right]
  constructor
  · rintro ⟨w, ⟨hw, hmk⟩, rfl⟩
    exact ⟨hw, hmk⟩
  · rintro ⟨hz, hmk⟩
    exact ⟨z, ⟨hz, hmk⟩, rfl⟩

/-- Every `faceSet f` is contained in `Kᶜ`. -/
theorem faceSet_subset_compl {K : Set ℂ} (f : ConnectedComponents ↥Kᶜ) :
    faceSet f ⊆ Kᶜ := fun _ hz ↦ (mem_faceSet_iff.mp hz).1

/-- For `z ∈ Kᶜ`, `faceSet (mk ⟨z, hz⟩)` equals `connectedComponentIn Kᶜ z`. -/
theorem faceSet_mk_eq_connectedComponentIn {K : Set ℂ} {z : ℂ} (hz : z ∈ Kᶜ) :
    faceSet (ConnectedComponents.mk (⟨z, hz⟩ : ↥Kᶜ)) = connectedComponentIn Kᶜ z := by
  ext w
  rw [mem_faceSet_iff]
  constructor
  · rintro ⟨hw, hmk⟩
    exact ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mp hmk
  · intro hw
    have hwK : w ∈ Kᶜ := connectedComponentIn_subset Kᶜ z hw
    exact ⟨hwK, ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mpr hw⟩

/-- Every face of `Kᶜ` is nonempty. -/
theorem faceSet_nonempty {K : Set ℂ} (f : ConnectedComponents ↥Kᶜ) :
    (faceSet f).Nonempty := by
  obtain ⟨⟨z, hz⟩, rfl⟩ : ∃ p : ↥Kᶜ, ConnectedComponents.mk p = f := Quotient.exists_rep f
  exact ⟨z, mem_faceSet_iff.mpr ⟨hz, rfl⟩⟩

/-- Every face of `Kᶜ` is connected. -/
theorem isConnected_faceSet {K : Set ℂ} (f : ConnectedComponents ↥Kᶜ) :
    IsConnected (faceSet f) := by
  obtain ⟨⟨z, hz⟩, rfl⟩ : ∃ p : ↥Kᶜ, ConnectedComponents.mk p = f := Quotient.exists_rep f
  rw [faceSet_mk_eq_connectedComponentIn hz]
  exact ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩

/-- When `K` is closed, every face of `Kᶜ` is open. -/
theorem isOpen_faceSet {K : Set ℂ} (hK : IsClosed K) (f : ConnectedComponents ↥Kᶜ) :
    IsOpen (faceSet f) := by
  obtain ⟨⟨z, hz⟩, rfl⟩ : ∃ p : ↥Kᶜ, ConnectedComponents.mk p = f := Quotient.exists_rep f
  rw [faceSet_mk_eq_connectedComponentIn hz]
  exact hK.isOpen_compl.connectedComponentIn

/-- Distinct faces of `Kᶜ` are disjoint. -/
theorem faceSet_disjoint {K : Set ℂ} {f₁ f₂ : ConnectedComponents ↥Kᶜ} (hne : f₁ ≠ f₂) :
    Disjoint (faceSet f₁) (faceSet f₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨h1, rfl⟩ := mem_faceSet_iff.mp hz₁
  obtain ⟨h2, hmk⟩ := mem_faceSet_iff.mp hz₂
  exact hne hmk

private theorem compl_filledHull_nonempty {K : Set ℂ} (hK : IsCompact K) :
    (TauCeti.filledHull K)ᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := (TauCeti.isBounded_filledHull.mpr hK.isBounded).subset_closedBall (0 : ℂ)
  set R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  refine ⟨(R' : ℂ), fun hmem ↦ ?_⟩
  have hd : dist (R' : ℂ) 0 ≤ R := mem_closedBall.mp (hR hmem)
  rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR'_pos.le] at hd
  linarith [le_max_left R 0]

private theorem isConnected_compl_filledHull_complex {K : Set ℂ} (hK : IsCompact K) :
    IsConnected (TauCeti.filledHull K)ᶜ := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  exact TauCeti.isConnected_compl_filledHull hrank hK.isBounded

/-- The unique unbounded connected component (outer face) of `Kᶜ` for a compact set `K ⊆ ℂ`. -/
noncomputable def outerFace (K : Set ℂ) (hK : IsCompact K) : ConnectedComponents ↥Kᶜ :=
  let z₀ := (compl_filledHull_nonempty hK).choose
  let hz₀ : z₀ ∈ Kᶜ := fun h ↦
    (compl_filledHull_nonempty hK).choose_spec (TauCeti.subset_filledHull h)
  ConnectedComponents.mk (⟨z₀, hz₀⟩ : ↥Kᶜ)

/-- The point set of `outerFace K hK` is precisely `(TauCeti.filledHull K)ᶜ`. -/
theorem faceSet_outerFace (K : Set ℂ) (hK : IsCompact K) :
    faceSet (outerFace K hK) = (TauCeti.filledHull K)ᶜ := by
  set z₀ := (compl_filledHull_nonempty hK).choose
  have hz₀_out : z₀ ∉ TauCeti.filledHull K := (compl_filledHull_nonempty hK).choose_spec
  have hz₀ : z₀ ∈ Kᶜ := fun h ↦ hz₀_out (TauCeti.subset_filledHull h)
  have hsub_compl : (TauCeti.filledHull K)ᶜ ⊆ Kᶜ :=
    Set.compl_subset_compl.mpr TauCeti.subset_filledHull
  have hconn := isConnected_compl_filledHull_complex hK
  have heq : faceSet (outerFace K hK) = connectedComponentIn Kᶜ z₀ :=
    faceSet_mk_eq_connectedComponentIn hz₀
  rw [heq]
  have hsub1 : (TauCeti.filledHull K)ᶜ ⊆ connectedComponentIn Kᶜ z₀ :=
    hconn.isPreconnected.subset_connectedComponentIn hz₀_out hsub_compl
  refine Set.Subset.antisymm ?_ hsub1
  intro w hw hmem
  have hbd : Bornology.IsBounded (connectedComponentIn Kᶜ w) :=
    (TauCeti.mem_filledHull_iff).mp hmem
  have hcc : connectedComponentIn Kᶜ w = connectedComponentIn Kᶜ z₀ :=
    (connectedComponentIn_eq hw).symm
  rw [hcc] at hbd
  have hbd_out : Bornology.IsBounded (TauCeti.filledHull K)ᶜ := hbd.subset hsub1
  have hbd_all : Bornology.IsBounded ((TauCeti.filledHull K)ᶜ ∪ TauCeti.filledHull K) :=
    hbd_out.union (TauCeti.isBounded_filledHull.mpr hK.isBounded)
  obtain ⟨R, hR⟩ := hbd_all.subset_closedBall (0 : ℂ)
  have hgt : ((max R 0 + 1 : ℝ) : ℂ) ∈ (TauCeti.filledHull K)ᶜ ∪ TauCeti.filledHull K := by
    simp
  have hd : dist ((max R 0 + 1 : ℝ) : ℂ) 0 ≤ R := mem_closedBall.mp (hR hgt)
  rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hd
  linarith [le_max_left R 0]

/-- A point `z ∈ Kᶜ` is enclosed by a compact set `K` if and only if its face in `Kᶜ` differs from
`outerFace K hK`. -/
theorem isEnclosed_iff_ne_outerFace {K : Set ℂ} (hK : IsCompact K) {z : ℂ} (hz : z ∈ Kᶜ) :
    IsEnclosed K z ↔ ConnectedComponents.mk (⟨z, hz⟩ : ↥Kᶜ) ≠ outerFace K hK := by
  constructor
  · intro hencl heq
    have hz_face : z ∈ faceSet (outerFace K hK) := mem_faceSet_iff.mpr ⟨hz, heq⟩
    rw [faceSet_outerFace K hK] at hz_face
    exact hz_face ((isEnclosed_iff_mem_filledHull K z).mp hencl).1
  · intro hne
    refine (isEnclosed_iff_mem_filledHull K z).mpr ⟨?_, hz⟩
    by_contra hout
    have hz_face : z ∈ faceSet (outerFace K hK) := by
      rw [faceSet_outerFace K hK]; exact hout
    exact hne (mem_faceSet_iff.mp hz_face).2

/-- Every face `f ≠ outerFace K hK` of a compact set `K` is bounded. -/
theorem isBounded_faceSet_of_ne_outerFace {K : Set ℂ} (hK : IsCompact K)
    {f : ConnectedComponents ↥Kᶜ} (hne : f ≠ outerFace K hK) :
    Bornology.IsBounded (faceSet f) := by
  have hsub : faceSet f ⊆ TauCeti.filledHull K := by
    intro z hz
    have hdisj := faceSet_disjoint hne
    have hnot : z ∉ faceSet (outerFace K hK) := Set.disjoint_left.mp hdisj hz
    rw [faceSet_outerFace K hK] at hnot
    exact not_not.mp hnot
  exact (TauCeti.isBounded_filledHull.mpr hK.isBounded).subset hsub

end Faces

/-! ### Line-arrangement sign cells and quadratic face-count bound -/

section LineArrangementFaces

/-- Signed 2D cross product `u.re * v.im - u.im * v.re`. -/
def cross2 (u v : ℂ) : ℝ :=
  u.re * v.im - u.im * v.re

/-- Coordinate evaluation of `cross2`. -/
theorem cross2_apply (u v : ℂ) : cross2 u v = u.re * v.im - u.im * v.re := by
  rfl

/-- Signed line functional of a closed segment `s` at `z`: positive on the left of `s.p → s.q`,
negative on the right, and `0` on the supporting line of `s`. -/
def segDet (s : ClosedSegment) (z : ℂ) : ℝ :=
  cross2 (s.q - s.p) (z - s.p)

/-- Evaluation formula for `segDet`. -/
theorem segDet_apply (s : ClosedSegment) (z : ℂ) :
    segDet s z = cross2 (s.q - s.p) (z - s.p) := by
  rfl

/-- `segDet s` vanishes along the supporting line `s.toCurve`. -/
theorem segDet_toCurve (s : ClosedSegment) (t : ℝ) :
    segDet s (s.toCurve t) = 0 := by
  rw [segDet_apply, cross2_apply, ClosedSegment.toCurve_apply]
  simp only [add_sub_cancel_left, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

/-- `segDet s z = 0` holds if and only if `z` lies on the supporting line `s.toCurve`. -/
theorem segDet_eq_zero_iff (s : ClosedSegment) (z : ℂ) :
    segDet s z = 0 ↔ ∃ t : ℝ, z = s.toCurve t := by
  constructor
  · intro h0
    set d : ℂ := s.q - s.p
    have hd : d ≠ 0 := sub_ne_zero.mpr s.ne.symm
    have hri : d.re ≠ 0 ∨ d.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Complex.ext h.1 h.2)
    rw [segDet_apply, cross2_apply] at h0
    rcases hri with hre | him
    · refine ⟨(z - s.p).re / d.re, ?_⟩
      apply Complex.ext
      · rw [ClosedSegment.toCurve_apply]
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        change z.re = s.p.re + (z - s.p).re / d.re * d.re
        rw [div_mul_cancel₀ _ hre, Complex.sub_re]; ring
      · rw [ClosedSegment.toCurve_apply]
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        change z.im = s.p.im + (z - s.p).re / d.re * d.im
        have him_eq : (z - s.p).im = (z - s.p).re / d.re * d.im := by
          field_simp [hre]; linarith
        rw [← him_eq, Complex.sub_im]; ring
    · refine ⟨(z - s.p).im / d.im, ?_⟩
      apply Complex.ext
      · rw [ClosedSegment.toCurve_apply]
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        change z.re = s.p.re + (z - s.p).im / d.im * d.re
        have hre_eq : (z - s.p).re = (z - s.p).im / d.im * d.re := by
          field_simp [him]; linarith
        rw [← hre_eq, Complex.sub_re]; ring
      · rw [ClosedSegment.toCurve_apply]
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        change z.im = s.p.im + (z - s.p).im / d.im * d.im
        rw [div_mul_cancel₀ _ him, Complex.sub_im]; ring
  · rintro ⟨t, rfl⟩
    exact segDet_toCurve s t

/-- `segDet s` is affine in `z`. -/
theorem segDet_affine (s : ClosedSegment) (a b : ℝ) (z₁ z₂ : ℂ) (hab : a + b = 1) :
    segDet s (a • z₁ + b • z₂) = a * segDet s z₁ + b * segDet s z₂ := by
  simp only [segDet_apply, cross2_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination ((s.q.re - s.p.re) * s.p.im - (s.q.im - s.p.im) * s.p.re) * hab

/-- Shift formula for `segDet` along a ray `z + t • u`. -/
theorem segDet_add_smul (s : ClosedSegment) (z u : ℂ) (t : ℝ) :
    segDet s (z + t • u) = segDet s z + t * cross2 (s.q - s.p) u := by
  simp only [segDet_apply, cross2_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

private def lineCompl (L : Finset ClosedSegment) : Set ℂ :=
  {z : ℂ | ∀ s ∈ L, segDet s z ≠ 0}

private theorem lineCompl_subset_compl_union (L : Finset ClosedSegment) :
    lineCompl L ⊆ (unionObjects ClosedSegment.toSet L)ᶜ := by
  intro z hz hmem
  obtain ⟨s, hs, hzs⟩ := mem_unionObjects_iff.mp hmem
  rw [← s.image_toCurve_Icc] at hzs
  obtain ⟨t, -, rfl⟩ := hzs
  exact hz s hs (segDet_toCurve s t)

private noncomputable def posSet (L : Finset ClosedSegment) (z : ℂ) : Finset ClosedSegment := by
  classical
  exact L.filter fun s ↦ 0 < segDet s z

private noncomputable def activeCells (L : Finset ClosedSegment) :
    Finset (Finset ClosedSegment) := by
  classical
  exact L.powerset.filter fun A ↦ ∃ z ∈ lineCompl L, posSet L z = A

private theorem convex_signFiber (L A : Finset ClosedSegment) :
    Convex ℝ {z : ℂ | z ∈ lineCompl L ∧ posSet L z = A} := by
  classical
  rintro z₁ ⟨h1, hp1⟩ z₂ ⟨h2, hp2⟩ a b ha hb hab
  have hsign : ∀ s ∈ L, (0 < segDet s z₁ ↔ 0 < segDet s z₂) ∧
      (segDet s z₁ < 0 ↔ segDet s z₂ < 0) := by
    intro s hs
    have hm : s ∈ posSet L z₁ ↔ s ∈ posSet L z₂ := by rw [hp1, hp2]
    simp only [posSet, Finset.mem_filter, hs, true_and] at hm
    have hn1 : segDet s z₁ ≠ 0 := h1 s hs
    have hn2 : segDet s z₂ ≠ 0 := h2 s hs
    refine ⟨hm, ?_⟩
    constructor <;> intro hlt
    · exact lt_of_le_of_ne (not_lt.mp fun hgt ↦ not_lt.mpr hlt.le (hm.mpr hgt)) hn2
    · exact lt_of_le_of_ne (not_lt.mp fun hgt ↦ not_lt.mpr hlt.le (hm.mp hgt)) hn1
  have hne : ∀ s ∈ L, segDet s (a • z₁ + b • z₂) ≠ 0 := by
    intro s hs
    rw [segDet_affine s a b z₁ z₂ hab]
    rcases lt_or_gt_of_ne (h1 s hs) with hneg1 | hpos1
    · have hneg2 := (hsign s hs).2.mp hneg1
      have : a * segDet s z₁ + b * segDet s z₂ < 0 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · nlinarith
      exact this.ne
    · have hpos2 := (hsign s hs).1.mp hpos1
      have : 0 < a * segDet s z₁ + b * segDet s z₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · nlinarith
      exact this.ne'
  refine ⟨hne, ?_⟩
  rw [← hp1]
  ext s
  simp only [posSet, Finset.mem_filter]
  constructor
  · rintro ⟨hs, hpos⟩
    refine ⟨hs, ?_⟩
    rw [segDet_affine s a b z₁ z₂ hab] at hpos
    by_contra hle
    have hneg1 : segDet s z₁ < 0 := lt_of_le_of_ne (not_lt.mp hle) (h1 s hs)
    have hneg2 : segDet s z₂ < 0 := (hsign s hs).2.mp hneg1
    nlinarith
  · rintro ⟨hs, hpos1⟩
    refine ⟨hs, ?_⟩
    rw [segDet_affine s a b z₁ z₂ hab]
    have hpos2 := (hsign s hs).1.mp hpos1
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith

private theorem card_activeCells_le (L : Finset ClosedSegment) :
    (activeCells L).card ≤ L.card * (L.card + 1) / 2 + 1 := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    have hsub : activeCells ∅ ⊆ {∅} := by
      intro A hA
      simp only [activeCells, Finset.mem_filter, Finset.powerset_empty, Finset.mem_singleton] at hA
      exact Finset.mem_singleton.mpr hA.1
    exact (Finset.card_le_card hsub).trans (by simp)
  | @insert s L hs ih =>
    let splitCells : Finset (Finset ClosedSegment) :=
      (activeCells L).filter fun A ↦
        A ∈ activeCells (insert s L) ∧ insert s A ∈ activeCells (insert s L)
    have hcard_step : (activeCells (insert s L)).card ≤
        (activeCells L).card + splitCells.card := by
      let f : Finset ClosedSegment → Finset ClosedSegment := fun B ↦ B.erase s
      have hmaps : ∀ B ∈ activeCells (insert s L), f B ∈ activeCells L := by
        intro B hB
        simp only [activeCells, Finset.mem_filter, Finset.mem_powerset] at hB ⊢
        obtain ⟨hBsub, z, hz, rfl⟩ := hB
        refine ⟨?_, z, fun s' hs' ↦ hz s' (Finset.mem_insert_of_mem hs'), ?_⟩
        · intro x hx
          have hx' := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (hBsub hx'.2)).resolve_left hx'.1
        · ext s'
          simp only [f, posSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hs', hpos⟩
            exact ⟨fun h ↦ hs (h ▸ hs'), Or.inr hs', hpos⟩
          · rintro ⟨hne, hmem, hpos⟩
            exact ⟨hmem.resolve_left hne, hpos⟩
      have hfiber_sum : (activeCells (insert s L)).card =
          ∑ A ∈ activeCells L, ((activeCells (insert s L)).filter fun B ↦ f B = A).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext B
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hB ↦ ⟨f B, hmaps B hB, hB, rfl⟩, fun ⟨_, _, hB, _⟩ ↦ hB⟩
        · intro A₁ _ A₂ _ hne
          exact Finset.disjoint_left.mpr fun B h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfiber_sum]
      have hsum_le : ∑ A ∈ activeCells L,
          ((activeCells (insert s L)).filter fun B ↦ f B = A).card ≤
          ∑ A ∈ activeCells L, (1 + if A ∈ splitCells then 1 else 0) := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        have hfib_sub : ((activeCells (insert s L)).filter fun B ↦ f B = A) ⊆
            {A, insert s A} := by
          intro B hB
          have hfeq : B.erase s = A := (Finset.mem_filter.mp hB).2
          by_cases hsB : s ∈ B
          · rw [Finset.mem_insert, Finset.mem_singleton]
            right
            rw [← hfeq, Finset.insert_erase hsB]
          · rw [Finset.mem_insert, Finset.mem_singleton]
            left
            rw [← hfeq, Finset.erase_eq_of_notMem hsB]
        by_cases hsp : A ∈ splitCells
        · simp only [hsp, ↓reduceIte]
          exact (Finset.card_le_card hfib_sub).trans Finset.card_le_two
        · simp only [hsp, ↓reduceIte, add_zero]
          have hnotboth : ¬ (A ∈ activeCells (insert s L) ∧
              insert s A ∈ activeCells (insert s L)) := fun h ↦
            hsp (Finset.mem_filter.mpr ⟨hA, h⟩)
          by_cases hA1 : A ∈ activeCells (insert s L)
          · have hA2 : insert s A ∉ activeCells (insert s L) := fun h ↦ hnotboth ⟨hA1, h⟩
            have hsub1 : ((activeCells (insert s L)).filter fun B ↦ f B = A) ⊆ {A} := by
              intro B hB
              rcases Finset.mem_insert.mp (hfib_sub hB) with rfl | h2
              · exact Finset.mem_singleton_self _
              · rw [Finset.mem_singleton.mp h2] at hB
                exact absurd (Finset.mem_filter.mp hB).1 hA2
            exact (Finset.card_le_card hsub1).trans (by simp)
          · have hsub2 : ((activeCells (insert s L)).filter fun B ↦ f B = A) ⊆
                {insert s A} := by
              intro B hB
              rcases Finset.mem_insert.mp (hfib_sub hB) with rfl | h2
              · exact absurd (Finset.mem_filter.mp hB).1 hA1
              · exact h2
            exact (Finset.card_le_card hsub2).trans (by simp)
      refine hsum_le.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_boole, Nat.cast_id]
      have hfilt : (activeCells L).filter (fun A ↦ A ∈ splitCells) = splitCells := by
        ext A
        simp only [splitCells, Finset.mem_filter]
        tauto
      rw [hfilt]
    -- Bound `splitCells.card ≤ L.card + 1` using roots along `s.toCurve`.
    let nonPar : Finset ClosedSegment := L.filter fun s' ↦ cross2 (s'.q - s'.p) (s.q - s.p) ≠ 0
    let rootOf : ClosedSegment → ℝ := fun s' ↦
      -(segDet s' s.p) / cross2 (s'.q - s'.p) (s.q - s.p)
    let roots : Finset ℝ := nonPar.image rootOf
    have hroots_card : roots.card ≤ L.card :=
      Finset.card_image_le.trans (Finset.card_filter_le L _)
    have hsplit_witness : ∀ A ∈ splitCells,
        ∃ τ : ℝ, s.toCurve τ ∈ lineCompl L ∧ posSet L (s.toCurve τ) = A := by
      intro A hA
      have hA_filt := Finset.mem_filter.mp hA
      obtain ⟨-, z₁, hz₁, hpos₁⟩ := Finset.mem_filter.mp hA_filt.2.1
      obtain ⟨-, z₂, hz₂, hpos₂⟩ := Finset.mem_filter.mp hA_filt.2.2
      have hAs : s ∉ A := by
        have hsubA := Finset.mem_powerset.mp (Finset.mem_filter.mp hA_filt.1).1
        exact fun h ↦ hs (hsubA h)
      have hz₁_neg : segDet s z₁ < 0 := by
        have hnot : s ∉ posSet (insert s L) z₁ := by rw [hpos₁]; exact hAs
        simp only [posSet, Finset.mem_filter, Finset.mem_insert, true_or, true_and,
          not_lt] at hnot
        exact lt_of_le_of_ne hnot (hz₁ s (Finset.mem_insert_self s L))
      have hz₂_pos : 0 < segDet s z₂ := by
        have hmem : s ∈ posSet (insert s L) z₂ := by
          rw [hpos₂]; exact Finset.mem_insert_self s A
        exact (Finset.mem_filter.mp hmem).2
      have hz₁L : z₁ ∈ {z : ℂ | z ∈ lineCompl L ∧ posSet L z = A} := by
        refine ⟨fun s' hs' ↦ hz₁ s' (Finset.mem_insert_of_mem hs'), ?_⟩
        ext s'
        have h1 : s' ∈ posSet (insert s L) z₁ ↔ s' ∈ A := by rw [hpos₁]
        simp only [posSet, Finset.mem_filter, Finset.mem_insert] at h1 ⊢
        constructor
        · rintro ⟨hs', hp⟩; exact h1.mp ⟨Or.inr hs', hp⟩
        · intro hs'A
          have hsubA := Finset.mem_powerset.mp (Finset.mem_filter.mp hA_filt.1).1
          exact ⟨hsubA hs'A, (h1.mpr hs'A).2⟩
      have hz₂L : z₂ ∈ {z : ℂ | z ∈ lineCompl L ∧ posSet L z = A} := by
        refine ⟨fun s' hs' ↦ hz₂ s' (Finset.mem_insert_of_mem hs'), ?_⟩
        ext s'
        have h2 : s' ∈ posSet (insert s L) z₂ ↔ s' ∈ insert s A := by rw [hpos₂]
        simp only [posSet, Finset.mem_filter, Finset.mem_insert] at h2 ⊢
        constructor
        · rintro ⟨hs', hp⟩
          exact (h2.mp ⟨Or.inr hs', hp⟩).resolve_left (fun h ↦ hs (h ▸ hs'))
        · intro hs'A
          have hsubA := Finset.mem_powerset.mp (Finset.mem_filter.mp hA_filt.1).1
          exact ⟨hsubA hs'A, (h2.mpr (Or.inr hs'A)).2⟩
      set d : ℝ := segDet s z₂ - segDet s z₁
      have hd_pos : 0 < d := by linarith
      set t : ℝ := -segDet s z₁ / d
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hd_pos.le
      have ht1 : t ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
      have hw_mem := convex_signFiber L A hz₁L hz₂L (by linarith : 0 ≤ 1 - t) ht0 (by ring)
      have hw_zero : segDet s ((1 - t) • z₁ + t • z₂) = 0 := by
        rw [segDet_affine s (1 - t) t z₁ z₂ (by ring)]
        have hd_ne : segDet s z₂ - segDet s z₁ ≠ 0 := by linarith
        simp only [t, d]
        field_simp [hd_ne]
        ring
      obtain ⟨τ, hτ⟩ := (segDet_eq_zero_iff s _).mp hw_zero
      rw [hτ] at hw_mem
      exact ⟨τ, hw_mem.1, hw_mem.2⟩
    let τOf : Finset ClosedSegment → ℝ := fun A ↦
      if hA : A ∈ splitCells then (hsplit_witness A hA).choose else 0
    let rank : Finset ClosedSegment → ℕ := fun A ↦
      (roots.filter fun r ↦ r < τOf A).card
    have hrank_lt : ∀ A ∈ splitCells, rank A ∈ Finset.range (roots.card + 1) := by
      intro A _
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
    have hrank_inj : Set.InjOn rank (splitCells : Set (Finset ClosedSegment)) := by
      intro A₁ hA₁ A₂ hA₂ heq
      have h1_mem : A₁ ∈ splitCells := hA₁
      have h2_mem : A₂ ∈ splitCells := hA₂
      have hw1 : s.toCurve (τOf A₁) ∈ lineCompl L ∧ posSet L (s.toCurve (τOf A₁)) = A₁ := by
        simpa only [τOf, h1_mem, ↓reduceDIte] using (hsplit_witness A₁ h1_mem).choose_spec
      have hw2 : s.toCurve (τOf A₂) ∈ lineCompl L ∧ posSet L (s.toCurve (τOf A₂)) = A₂ := by
        simpa only [τOf, h2_mem, ↓reduceDIte] using (hsplit_witness A₂ h2_mem).choose_spec
      have hsame_sign : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
          (roots.filter fun r ↦ r < t₁).card = (roots.filter fun r ↦ r < t₂).card →
          s.toCurve t₁ ∈ lineCompl L → s.toCurve t₂ ∈ lineCompl L →
          posSet L (s.toCurve t₁) = posSet L (s.toCurve t₂) := by
        intro t₁ t₂ hle hcard ht₁ ht₂
        have hsub : roots.filter (fun r ↦ r < t₁) ⊆ roots.filter (fun r ↦ r < t₂) := by
          intro r hr
          obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨hr1, lt_of_lt_of_le hr2 hle⟩
        have hfeq := Finset.eq_of_subset_of_card_le hsub hcard.ge
        ext s'
        simp only [posSet, Finset.mem_filter]
        constructor <;> rintro ⟨hs', hpos⟩ <;> refine ⟨hs', ?_⟩
        · have hne2 := ht₂ s' hs'
          by_cases hpar : cross2 (s'.q - s'.p) (s.q - s.p) = 0
          · have h1 := segDet_add_smul s' s.p (s.q - s.p) t₁
            have h2 := segDet_add_smul s' s.p (s.q - s.p) t₂
            rw [← ClosedSegment.toCurve_apply] at h1 h2
            rw [hpar, mul_zero, add_zero] at h1 h2
            linarith
          · have hr_mem : rootOf s' ∈ roots :=
              Finset.mem_image.mpr ⟨s', Finset.mem_filter.mpr ⟨hs', hpar⟩, rfl⟩
            have hroot_val : ∀ t : ℝ, segDet s' (s.toCurve t) =
                (t - rootOf s') * cross2 (s'.q - s'.p) (s.q - s.p) := by
              intro t
              rw [ClosedSegment.toCurve_apply, segDet_add_smul]
              simp only [rootOf]; field_simp [hpar]; ring
            rw [hroot_val t₁] at hpos
            rw [hroot_val t₂]
            have hnot_between : ¬ (t₁ ≤ rootOf s' ∧ rootOf s' < t₂) := by
              rintro ⟨hge, hlt⟩
              have hmem2 : rootOf s' ∈ roots.filter (fun r ↦ r < t₂) :=
                Finset.mem_filter.mpr ⟨hr_mem, hlt⟩
              rw [← hfeq] at hmem2
              linarith [(Finset.mem_filter.mp hmem2).2]
            have hne_r2 : t₂ ≠ rootOf s' := by
              intro h
              apply hne2
              rw [hroot_val t₂, h, sub_self, zero_mul]
            rcases lt_or_gt_of_ne hpar with hcneg | hcpos
            · have ht1_lt : t₁ < rootOf s' := by nlinarith
              have ht2_lt : t₂ < rootOf s' := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with heq' | hlt'
                · exact hne_r2 heq'.symm
                · exact hnot_between ⟨ht1_lt.le, hlt'⟩
              nlinarith
            · have ht1_gt : rootOf s' < t₁ := by nlinarith
              nlinarith
        · have hne1 := ht₁ s' hs'
          by_cases hpar : cross2 (s'.q - s'.p) (s.q - s.p) = 0
          · have h1 := segDet_add_smul s' s.p (s.q - s.p) t₁
            have h2 := segDet_add_smul s' s.p (s.q - s.p) t₂
            rw [← ClosedSegment.toCurve_apply] at h1 h2
            rw [hpar, mul_zero, add_zero] at h1 h2
            linarith
          · have hr_mem : rootOf s' ∈ roots :=
              Finset.mem_image.mpr ⟨s', Finset.mem_filter.mpr ⟨hs', hpar⟩, rfl⟩
            have hroot_val : ∀ t : ℝ, segDet s' (s.toCurve t) =
                (t - rootOf s') * cross2 (s'.q - s'.p) (s.q - s.p) := by
              intro t
              rw [ClosedSegment.toCurve_apply, segDet_add_smul]
              simp only [rootOf]; field_simp [hpar]; ring
            rw [hroot_val t₂] at hpos
            rw [hroot_val t₁]
            have hnot_between : ¬ (t₁ ≤ rootOf s' ∧ rootOf s' < t₂) := by
              rintro ⟨hge, hlt⟩
              have hmem2 : rootOf s' ∈ roots.filter (fun r ↦ r < t₂) :=
                Finset.mem_filter.mpr ⟨hr_mem, hlt⟩
              rw [← hfeq] at hmem2
              linarith [(Finset.mem_filter.mp hmem2).2]
            have hne_r1 : t₁ ≠ rootOf s' := by
              intro h
              apply hne1
              rw [hroot_val t₁, h, sub_self, zero_mul]
            rcases lt_or_gt_of_ne hpar with hcneg | hcpos
            · have ht2_lt : t₂ < rootOf s' := by nlinarith
              nlinarith
            · have ht2_gt : rootOf s' < t₂ := by nlinarith
              have ht1_gt : rootOf s' < t₁ := by
                by_contra hge; push Not at hge
                exact hnot_between ⟨hge, ht2_gt⟩
              nlinarith
      rcases le_total (τOf A₁) (τOf A₂) with hle | hle
      · rw [← hw1.2, ← hw2.2]
        exact hsame_sign _ _ hle heq hw1.1 hw2.1
      · rw [← hw1.2, ← hw2.2]
        exact (hsame_sign _ _ hle heq.symm hw2.1 hw1.1).symm
    have hsplit_le : splitCells.card ≤ L.card + 1 := by
      have h1 := Finset.card_le_card_of_injOn rank hrank_lt hrank_inj
      rw [Finset.card_range] at h1
      omega
    have hcard_ins : (insert s L).card = L.card + 1 := Finset.card_insert_of_notMem hs
    rw [hcard_ins]
    have htri : L.card * (L.card + 1) / 2 + (L.card + 1) =
        (L.card + 1) * (L.card + 1 + 1) / 2 := by
      have heven : 2 ∣ L.card * (L.card + 1) := (Nat.even_mul_succ_self L.card).two_dvd
      obtain ⟨q, hq⟩ := heven
      have hq2 : (L.card + 1) * (L.card + 1 + 1) = 2 * (q + (L.card + 1)) := by
        linarith
      rw [hq, hq2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    omega

private theorem exists_mem_lineCompl_in_ball (L : Finset ClosedSegment) (z₀ : ℂ) {ε : ℝ}
    (hε : 0 < ε) : ∃ z ∈ Metric.ball z₀ ε, z ∈ lineCompl L := by
  classical
  let badDir : ℕ → Prop := fun n ↦ ∃ s ∈ L, cross2 (s.q - s.p) (1 + (n : ℂ) * Complex.I) = 0
  have hbad_fin : Set.Finite {n : ℕ | badDir n} := by
    have hsub : {n : ℕ | badDir n} ⊆ ⋃ s ∈ L,
        {n : ℕ | cross2 (s.q - s.p) (1 + (n : ℂ) * Complex.I) = 0} := by
      intro n ⟨s, hs, h0⟩
      exact Set.mem_biUnion hs h0
    refine (L.finite_toSet.biUnion fun s _ ↦ ?_).subset hsub
    refine Set.Subsingleton.finite fun n₁ hn₁ n₂ hn₂ ↦ ?_
    change cross2 (s.q - s.p) (1 + (n₁ : ℂ) * Complex.I) = 0 at hn₁
    change cross2 (s.q - s.p) (1 + (n₂ : ℂ) * Complex.I) = 0 at hn₂
    simp only [cross2_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at hn₁ hn₂
    by_contra hne
    have hdiff : (s.q - s.p).re * ((n₁ : ℝ) - (n₂ : ℝ)) = 0 := by linarith
    have hre0 : (s.q - s.p).re = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
    have him0 : (s.q - s.p).im = 0 := by
      rw [hre0, zero_mul, zero_sub, neg_eq_zero] at hn₁; exact hn₁
    exact sub_ne_zero.mpr s.ne.symm (Complex.ext hre0 him0)
  obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have hn_good : ∀ s ∈ L, cross2 (s.q - s.p) (1 + (n : ℂ) * Complex.I) ≠ 0 := by
    intro s hs h0
    exact hn.2 ⟨s, hs, h0⟩
  set v : ℂ := 1 + (n : ℂ) * Complex.I
  have hv_ne : v ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [v] at hre
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set u : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) * v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  have hu_nonpar : ∀ s ∈ L, cross2 (s.q - s.p) u ≠ 0 := by
    intro s hs h0
    apply hn_good s hs
    have hsc : cross2 (s.q - s.p) u = ‖v‖⁻¹ * cross2 (s.q - s.p) v := by
      simp only [u, cross2_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [hsc] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hv_pos.ne')
  let badT : Set ℝ := ⋃ s ∈ L, {t : ℝ | segDet s (z₀ + t • u) = 0}
  have hbadT_fin : badT.Finite := by
    refine L.finite_toSet.biUnion fun s hs ↦ ?_
    refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
    change segDet s (z₀ + t₁ • u) = 0 at ht₁
    change segDet s (z₀ + t₂ • u) = 0 at ht₂
    rw [segDet_add_smul] at ht₁ ht₂
    have hdiff : (t₁ - t₂) * cross2 (s.q - s.p) u = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (hu_nonpar s hs))
  have hIoo_inf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hε
  obtain ⟨t, ht_Ioo, ht_good⟩ := (hIoo_inf.sdiff hbadT_fin).nonempty
  refine ⟨z₀ + t • u, ?_, fun s hs h0 ↦ ht_good (Set.mem_biUnion hs h0)⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht_Ioo.1.le, hu_norm, mul_one]
  exact ht_Ioo.2

private theorem exists_surj_activeCells (L : Finset ClosedSegment) :
    ∃ g : {A // A ∈ activeCells L} →
      ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ,
      Function.Surjective g := by
  classical
  let K := unionObjects ClosedSegment.toSet L
  have hK_closed : IsClosed K :=
    (isCompact_unionObjects fun s _ ↦ s.isCompact_toSet).isClosed
  refine ⟨fun ⟨A, hA⟩ ↦
    let hne := (Finset.mem_filter.mp hA).2
    ConnectedComponents.mk ⟨hne.choose, lineCompl_subset_compl_union L hne.choose_spec.1⟩, ?_⟩
  intro f
  obtain ⟨z₀, hz₀⟩ := faceSet_nonempty f
  have hopen := isOpen_faceSet hK_closed f
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  obtain ⟨z, hz_ball, hz_lc⟩ := exists_mem_lineCompl_in_ball L z₀ hε
  have hz_f : z ∈ faceSet f := hball hz_ball
  let A := posSet L z
  have hA_mem : A ∈ activeCells L :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), z, hz_lc, rfl⟩
  refine ⟨⟨A, hA_mem⟩, ?_⟩
  set zA := (Finset.mem_filter.mp hA_mem).2.choose
  have hzA_spec := (Finset.mem_filter.mp hA_mem).2.choose_spec
  have hfib_conn : IsPreconnected {w : ℂ | w ∈ lineCompl L ∧ posSet L w = A} :=
    (convex_signFiber L A).isPreconnected
  have hfib_sub : {w : ℂ | w ∈ lineCompl L ∧ posSet L w = A} ⊆ Kᶜ :=
    fun w hw ↦ lineCompl_subset_compl_union L hw.1
  have hzA_in_cc : zA ∈ connectedComponentIn Kᶜ z :=
    hfib_conn.subset_connectedComponentIn ⟨hz_lc, rfl⟩ hfib_sub ⟨hzA_spec.1, hzA_spec.2⟩
  have hz_mk := (mem_faceSet_iff.mp hz_f).2
  have hzA_mk : ConnectedComponents.mk
      (⟨zA, lineCompl_subset_compl_union L hzA_spec.1⟩ : ↥Kᶜ) =
      ConnectedComponents.mk (⟨z, lineCompl_subset_compl_union L hz_lc⟩ : ↥Kᶜ) := by
    have hmem : zA ∈ faceSet (ConnectedComponents.mk
        (⟨z, lineCompl_subset_compl_union L hz_lc⟩ : ↥Kᶜ)) := by
      rw [faceSet_mk_eq_connectedComponentIn]; exact hzA_in_cc
    exact (mem_faceSet_iff.mp hmem).2
  exact hzA_mk.trans hz_mk

/-- The complement of a finite union of closed line segments has finitely many connected components
(faces). -/
theorem finite_connectedComponents_compl_unionSegments (L : Finset ClosedSegment) :
    Finite (ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ) := by
  obtain ⟨g, hsurj⟩ := exists_surj_activeCells L
  exact Finite.of_surjective g hsurj

/-- Elementary quadratic face-count bound: the complement of `M` closed line segments has at most
`M * (M + 1) / 2 + 1` connected components (faces). -/
theorem card_connectedComponents_compl_unionSegments_le (L : Finset ClosedSegment) :
    Nat.card (ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ) ≤
      L.card * (L.card + 1) / 2 + 1 := by
  classical
  obtain ⟨g, hsurj⟩ := exists_surj_activeCells L
  have hle1 : Nat.card (ConnectedComponents ↥(unionObjects ClosedSegment.toSet L)ᶜ) ≤
      Nat.card {A // A ∈ activeCells L} :=
    Nat.card_le_card_of_surjective g hsurj
  have hcard_sub : Nat.card {A // A ∈ activeCells L} = (activeCells L).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard_sub] at hle1
  exact hle1.trans (card_activeCells_le L)

end LineArrangementFaces

end Papers.arxiv_2402_17322
