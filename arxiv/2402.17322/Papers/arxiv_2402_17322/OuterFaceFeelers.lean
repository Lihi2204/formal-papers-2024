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

public import Papers.arxiv_2402_17322.OuterFaceSelfDisjoint
public import Papers.arxiv_2402_17322.OuterFaceSubdiv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer-Face Feeler System and Cyclic Angle Ordering

This module constructs and packages the inverted outer-face feeler arrangement
(`OuterFaceFeelerSystem`) for a finite family `S` of `s`-intersecting `PlanarCurve`s:

## Main definitions

- `OuterFaceFeelerSystem`: bundles the elementary arc-arrangement side faces (`leftF`, `rightF`),
  the inversion center `z₀ ∈ (filledHull K)ᶜ` with clearing ball `ball z₀ r₀`, the enumeration
  `fOf : Fin N → (ι × Bool) × ℕ` of all outer-face elementary sides, distinct regular base points
  `pF j`, pairwise disjoint polygonal feelers `πF j` with straight right-normal tips, inverted
  landing angles `φF j ∈ [0, 2π)` sorted by `eOrd`, and the `4|S|`-alphabet half-split `letter4`.

## Main results

- `exists_outerFaceFeelerSystem`: constructs an `OuterFaceFeelerSystem` for any `(S, curve, hpw)`.
- `OuterFaceFeelerSystem.mk_crosscut` and `OuterFaceFeelerSystem.invπ_smooth`: build
  `CrosscutData` and smooth right-normal derivative data for any pair of feelers on the same side.
- `OuterFaceFeelerSystem.t_strictMono_same` and `OuterFaceFeelerSystem.k_lt_iff_t_lt`: prove
  cyclic monotonicity and strict parameter/index monotonicity on each of the `4|S|` letters.
- `OuterFaceFeelerSystem.feeler_disj_crosscut`: proves any feeler on a different curve avoids the
  crosscut of two feelers on `α`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex ComplexConjugate Filter Metric Set Topology
open TauCeti TauCeti.Contour

section OuterFaceFeelers

/-- Compactness of the elementary arc union of `(S, curve, hpw)`. -/
theorem isCompact_elemUnion {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) :
    IsCompact (unionObjects (fun e ↦ (elemArc S curve hpw e).toSet) (elemG S curve hpw)) :=
  isCompact_unionObjects fun e _ ↦ (elemArc S curve hpw e).isCompact_toSet

/-- Compactness of the curve union of `(S, curve)`. -/
theorem isCompact_curveUnion {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve) :
    IsCompact (unionObjects (fun i ↦ (curve i).toSet) S) :=
  isCompact_unionObjects fun i _ ↦ (curve i).isCompact_toSet

/-- Oriented version of a curve `α = (i, dir)` (`true` = forward, `false` = reversed). -/
@[expose] def dirCurve {ι : Type*} (curve : ι → PlanarCurve) (α : ι × Bool) : PlanarCurve :=
  if α.2 then curve α.1 else (curve α.1).reverse

/-- Characterization of `dirCurve` as `curve α.1` (forward) or `(curve α.1).reverse` (backward). -/
theorem dirCurve_eq {ι : Type*} (curve : ι → PlanarCurve) (α : ι × Bool) :
    dirCurve curve α = if α.2 then curve α.1 else (curve α.1).reverse := rfl

/-- Forward-oriented `dirCurve` equals `curve α.1`. -/
theorem dirCurve_of_true {ι : Type*} (curve : ι → PlanarCurve) {α : ι × Bool}
    (h : α.2 = true) : dirCurve curve α = curve α.1 := by
  simp [dirCurve, h]

/-- Backward-oriented `dirCurve` equals `(curve α.1).reverse`. -/
theorem dirCurve_of_false {ι : Type*} (curve : ι → PlanarCurve) {α : ι × Bool}
    (h : α.2 = false) : dirCurve curve α = (curve α.1).reverse := by
  simp [dirCurve, h]

/-- Elementary arc index corresponding to position `k` along oriented curve `α`. -/
@[expose] noncomputable def dirElemIdx {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) (α : ι × Bool) (k : ℕ) : ι × ℕ :=
  if α.2 then (α.1, k) else (α.1, (elemPts S curve hpw α.1).length - 2 - k)

/-- Characterization of `dirElemIdx`. -/
theorem dirElemIdx_eq {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) (α : ι × Bool) (k : ℕ) :
    dirElemIdx S curve hpw α k =
      if α.2 then (α.1, k) else (α.1, (elemPts S curve hpw α.1).length - 2 - k) := rfl

/-- First coordinate of `dirElemIdx` is always `α.1`. -/
theorem dirElemIdx_fst {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) (α : ι × Bool) (k : ℕ) :
    (dirElemIdx S curve hpw α k).1 = α.1 := by
  cases hb : α.2 <;> simp [dirElemIdx, hb]

/-- Bundled inverted outer-face feeler system for a finite family `S` of `s`-intersecting
`PlanarCurve`s. -/
structure OuterFaceFeelerSystem {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) where
  /-- Left incident face of each elementary subarc. -/
  leftF : ι × ℕ → ConnectedComponents
    ↥(unionObjects (fun e ↦ (elemArc S curve hpw e).toSet) (elemG S curve hpw))ᶜ
  /-- Right incident face of each elementary subarc. -/
  rightF : ι × ℕ → ConnectedComponents
    ↥(unionObjects (fun e ↦ (elemArc S curve hpw e).toSet) (elemG S curve hpw))ᶜ
  /-- Regular interior normal-side face classification for every elementary subarc. -/
  hreg : ∀ e ∈ elemG S curve hpw, ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ v : ℂ, v ≠ 0 →
    HasDerivAt (elemArc S curve hpw e).gamma v t₀ →
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (elemArc S curve hpw e).gamma t₀ + h • (Complex.I * v) ∈ faceSet (leftF e) ∧
      (elemArc S curve hpw e).gamma t₀ - h • (Complex.I * v) ∈ faceSet (rightF e)
  /-- Vertex flow conservation for the outer-face indicator coboundary `c_elem`. -/
  hdiv_elem : ∀ v : ℂ,
    let F_out := outerFace _ (isCompact_elemUnion S curve hpw)
    let χ : ConnectedComponents _ → ℤ := fun f ↦
      @ite _ (f = F_out) (Classical.propDecidable _) 0 1
    ∑ e ∈ elemG S curve hpw,
      ((@ite _ ((elemArc S curve hpw e).gamma 0 = v) (Classical.propDecidable _)
          (χ (leftF e) - χ (rightF e)) 0) -
       (@ite _ ((elemArc S curve hpw e).gamma 1 = v) (Classical.propDecidable _)
          (χ (leftF e) - χ (rightF e)) 0)) = 0
  /-- Exact telescoping winding formula for the outer-face indicator coboundary. -/
  hwind_elem : ∀ z : ℂ,
    (hz : z ∈ (unionObjects (fun e ↦ (elemArc S curve hpw e).toSet) (elemG S curve hpw))ᶜ) →
    let F_out := outerFace _ (isCompact_elemUnion S curve hpw)
    let χ : ConnectedComponents _ → ℤ := fun f ↦
      @ite _ (f = F_out) (Classical.propDecidable _) 0 1
    ∑ e ∈ elemG S curve hpw,
      ((χ (leftF e) - χ (rightF e) : ℤ) : ℂ) *
        windingNumber (elemArc S curve hpw e).gamma 0 1 z =
      (χ (ConnectedComponents.mk ⟨z, hz⟩) : ℂ)
  /-- Inversion center in the outer face `(filledHull K)ᶜ`. -/
  z₀ : ℂ
  /-- Radius of an open ball around `z₀` inside `(filledHull K)ᶜ`. -/
  r₀ : ℝ
  /-- Strict positivity of `r₀`. -/
  hr₀_pos : 0 < r₀
  /-- `ball z₀ r₀ ⊆ (filledHull K)ᶜ`. -/
  hr₀_sub : Metric.ball z₀ r₀ ⊆
    (TauCeti.filledHull (unionObjects (fun i ↦ (curve i).toSet) S))ᶜ
  /-- Total number of outer-face elementary sides. -/
  N : ℕ
  /-- Enumeration `Fin N → (ι × Bool) × ℕ` of all outer-face elementary sides. -/
  fOf : Fin N → (ι × Bool) × ℕ
  /-- Injectivity of `fOf`. -/
  hfOf_inj : Function.Injective fOf
  /-- Every `fOf j` is an outer-face elementary side. -/
  hfOf_mem : ∀ j : Fin N,
    (fOf j).1.1 ∈ S ∧ (fOf j).2 + 1 < (elemPts S curve hpw (fOf j).1.1).length ∧
    (if (fOf j).1.2 then rightF (dirElemIdx S curve hpw (fOf j).1 (fOf j).2)
     else leftF (dirElemIdx S curve hpw (fOf j).1 (fOf j).2)) =
      outerFace _ (isCompact_elemUnion S curve hpw)
  /-- Surjectivity of `fOf` onto all outer-face elementary sides. -/
  hfOf_surj : ∀ (α : ι × Bool) (k : ℕ),
    α.1 ∈ S → k + 1 < (elemPts S curve hpw α.1).length →
    (if α.2 then rightF (dirElemIdx S curve hpw α k)
     else leftF (dirElemIdx S curve hpw α k)) =
      outerFace _ (isCompact_elemUnion S curve hpw) →
    ∃ j : Fin N, fOf j = (α, k)
  /-- Regular base-point parameter `tF j ∈ (0, 1)` on `dirCurve curve (fOf j).1`. -/
  tF : Fin N → ℝ
  /-- Nonzero tangent velocity `vF j` at `tF j`. -/
  vF : Fin N → ℂ
  /-- `tF j ∈ (0, 1)`. -/
  htF_oo : ∀ j, tF j ∈ Set.Ioo (0 : ℝ) 1
  /-- `vF j ≠ 0`. -/
  hvF_ne : ∀ j, vF j ≠ 0
  /-- Derivative `HasDerivAt (dirCurve curve (fOf j).1).gamma (vF j) (tF j)`. -/
  hdF : ∀ j, HasDerivAt (dirCurve curve (fOf j).1).gamma (vF j) (tF j)
  /-- Half-interval placement ensuring distinct base points for opposite sides of an arc. -/
  hside_half : ∀ j,
    let e := dirElemIdx S curve hpw (fOf j).1 (fOf j).2
    let a := elemA S curve hpw e
    let b := elemB S curve hpw e
    if (fOf j).1.2 then tF j ∈ Set.Ioo a ((a + b) / 2)
    else 1 - tF j ∈ Set.Ioo ((a + b) / 2) b
  /-- Landing angles `θF j ∈ [0, 2π)` on `sphere z₀ (r₀ / 2)`. -/
  θF : Fin N → ℝ
  /-- Disjoint polygonal feelers `πF j` from `pF j` to `circleMap z₀ (r₀ / 2) (θF j)`. -/
  πF : Fin N → PlanarCurve
  /-- Positive straight normal tip lengths `δF j`. -/
  δF : Fin N → ℝ
  /-- `θF j ∈ [0, 2π)`. -/
  hθ_mem : ∀ j, θF j ∈ Set.Ico (0 : ℝ) (2 * Real.pi)
  /-- Injectivity of `θF`. -/
  hθ_inj : Function.Injective θF
  /-- `0 < δF j`. -/
  hδ_pos : ∀ j, 0 < δF j
  /-- Start point `(πF j).gamma 0 = pF j`. -/
  hπ0 : ∀ j, (πF j).gamma 0 = (dirCurve curve (fOf j).1).gamma (tF j)
  /-- End point `(πF j).gamma 1 = circleMap z₀ (r₀ / 2) (θF j)`. -/
  hπ1 : ∀ j, (πF j).gamma 1 = circleMap z₀ (r₀ / 2) (θF j)
  /-- Open interior of `πF j` stays in `(filledHull K)ᶜ \ closedBall z₀ (r₀ / 2)`. -/
  hπ_oo : ∀ j, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    (πF j).gamma t ∈ (TauCeti.filledHull (unionObjects (fun i ↦ (curve i).toSet) S))ᶜ \
      Metric.closedBall z₀ (r₀ / 2)
  /-- Exact straight right-normal tip on `[0, 1/2]`. -/
  hπ_tip : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ),
    (πF j).gamma t =
      (dirCurve curve (fOf j).1).gamma (tF j) + (2 * t * δF j) • (-(Complex.I * vF j))
  /-- Pairwise disjointness of feelers. -/
  hπ_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (πF j₁).toSet (πF j₂).toSet
  /-- Permutation `eOrd` sorting inverted landing angles `φF` in strictly increasing order. -/
  eOrd : Fin N ≃ Fin N
  /-- Strict angle sorting of `φF ∘ eOrd`. -/
  hφ_ord_inc : ∀ a b : Fin N, a.1 < b.1 →
    (if θF (eOrd a) = 0 then 0 else 2 * Real.pi - θF (eOrd a)) <
    (if θF (eOrd b) = 0 then 0 else 2 * Real.pi - θF (eOrd b))

namespace OuterFaceFeelerSystem

variable {ι : Type*} {S : Finset ι} {curve : ι → PlanarCurve} {s : ℕ}
  {hpw : PairwiseInterBound s S curve} (F : OuterFaceFeelerSystem S curve hpw)

/-- Union of the original curves `S`. -/
@[expose] def K (_F : OuterFaceFeelerSystem S curve hpw) : Set ℂ :=
  unionObjects (fun i ↦ (curve i).toSet) S

/-- Union of the elementary subarcs (equal to `F.K`). -/
@[expose] noncomputable def K_elem (_F : OuterFaceFeelerSystem S curve hpw) : Set ℂ :=
  unionObjects (fun e ↦ (elemArc S curve hpw e).toSet) (elemG S curve hpw)

/-- Outer face of `F.K_elem`. -/
@[expose] noncomputable def F_out (F : OuterFaceFeelerSystem S curve hpw) :
    ConnectedComponents ↥F.K_elemᶜ :=
  outerFace F.K_elem (isCompact_elemUnion S curve hpw)

/-- Characterization of `F.F_out`. -/
theorem F_out_eq : F.F_out = outerFace F.K_elem (isCompact_elemUnion S curve hpw) := rfl

/-- Indicator face weight `0` on `F.F_out`, `1` on bounded faces. -/
@[expose] noncomputable def χ (F : OuterFaceFeelerSystem S curve hpw) :
    ConnectedComponents ↥F.K_elemᶜ → ℤ := by
  classical
  exact fun f ↦ if f = F.F_out then 0 else 1

/-- Indicator face weight `F.χ` vanishes on `F.F_out`. -/
theorem χ_outerFace : F.χ F.F_out = 0 := by
  classical
  simp [χ]

/-- Indicator face weight `F.χ` equals `1` on bounded faces. -/
theorem χ_of_ne_outerFace {f : ConnectedComponents ↥F.K_elemᶜ} (hf : f ≠ F.F_out) :
    F.χ f = 1 := by
  classical
  simp [χ, hf]

/-- `F.χ f = 0` iff `f = F.F_out`. -/
theorem χ_eq_zero_iff {f : ConnectedComponents ↥F.K_elemᶜ} : F.χ f = 0 ↔ f = F.F_out := by
  classical
  simp [χ]

/-- Indicator characterization of `F.χ`. -/
theorem χ_eq (f : ConnectedComponents ↥F.K_elemᶜ) :
    F.χ f = @ite _ (f = F.F_out) (Classical.propDecidable _) 0 1 := by
  classical
  rfl

/-- Outer-face coboundary edge weight `χ(leftF e) - χ(rightF e)`. -/
@[expose] noncomputable def c_elem (e : ι × ℕ) : ℤ := F.χ (F.leftF e) - F.χ (F.rightF e)

/-- Characterization of `F.c_elem`. -/
theorem c_elem_eq (e : ι × ℕ) : F.c_elem e = F.χ (F.leftF e) - F.χ (F.rightF e) := rfl

/-- Left face of position `k` along oriented curve `α`. -/
@[expose] noncomputable def dirLeftF (α : ι × Bool) (k : ℕ) : ConnectedComponents ↥F.K_elemᶜ :=
  if α.2 then F.leftF (dirElemIdx S curve hpw α k) else F.rightF (dirElemIdx S curve hpw α k)

/-- Characterization of `F.dirLeftF`. -/
theorem dirLeftF_eq (α : ι × Bool) (k : ℕ) :
    F.dirLeftF α k = if α.2 then F.leftF (dirElemIdx S curve hpw α k)
      else F.rightF (dirElemIdx S curve hpw α k) := rfl

/-- Right face of position `k` along oriented curve `α`. -/
@[expose] noncomputable def dirRightF (α : ι × Bool) (k : ℕ) : ConnectedComponents ↥F.K_elemᶜ :=
  if α.2 then F.rightF (dirElemIdx S curve hpw α k) else F.leftF (dirElemIdx S curve hpw α k)

/-- Characterization of `F.dirRightF`. -/
theorem dirRightF_eq (α : ι × Bool) (k : ℕ) :
    F.dirRightF α k = if α.2 then F.rightF (dirElemIdx S curve hpw α k)
      else F.leftF (dirElemIdx S curve hpw α k) := rfl

/-- Active outer-face boundary indicator: outer face on right, bounded face on left. -/
@[expose] noncomputable def isActiveB (α : ι × Bool) (k : ℕ) : Bool := by
  classical
  exact decide (F.dirRightF α k = F.F_out ∧ F.dirLeftF α k ≠ F.F_out)

/-- Characterization of `F.isActiveB α k = true`. -/
theorem isActiveB_eq_true_iff (α : ι × Bool) (k : ℕ) :
    F.isActiveB α k = true ↔ F.dirRightF α k = F.F_out ∧ F.dirLeftF α k ≠ F.F_out := by
  classical
  simp [isActiveB]

/-- Characterization of `F.isActiveB α k = false`. -/
theorem isActiveB_eq_false_iff (α : ι × Bool) (k : ℕ) :
    F.isActiveB α k = false ↔ (F.dirRightF α k = F.F_out → F.dirLeftF α k = F.F_out) := by
  classical
  simp [isActiveB]

/-- Inner disk radius `ε = r₀ / 2`. -/
@[expose] noncomputable def ε : ℝ := F.r₀ / 2

/-- Characterization of `F.ε`. -/
theorem ε_eq : F.ε = F.r₀ / 2 := rfl

/-- Inverted circle radius `R = 1 / ε`. -/
@[expose] noncomputable def R : ℝ := 1 / F.ε

/-- Characterization of `F.R`. -/
theorem R_eq : F.R = 1 / F.ε := rfl

/-- Base point `pF j` of feeler `j`. -/
@[expose] noncomputable def pF (j : Fin F.N) : ℂ := (dirCurve curve (F.fOf j).1).gamma (F.tF j)

/-- Characterization of `F.pF`. -/
theorem pF_eq (j : Fin F.N) : F.pF j = (dirCurve curve (F.fOf j).1).gamma (F.tF j) := rfl

/-- Right-normal direction `νF j = -(I * vF j)`. -/
@[expose] noncomputable def νF (j : Fin F.N) : ℂ := -(Complex.I * F.vF j)

/-- Inverted landing angle `φF j ∈ [0, 2π)`. -/
@[expose] noncomputable def φF (j : Fin F.N) : ℝ :=
  if F.θF j = 0 then 0 else 2 * Real.pi - F.θF j

theorem K_elem_eq_K : F.K_elem = F.K := unionObjects_elemArc S curve hpw

theorem hε_pos : 0 < F.ε := half_pos F.hr₀_pos

theorem hR_pos : 0 < F.R := one_div_pos.mpr F.hε_pos

theorem hcb_sub : Metric.closedBall F.z₀ F.ε ⊆ (TauCeti.filledHull F.K)ᶜ :=
  (Metric.closedBall_subset_ball (half_lt_self F.hr₀_pos)).trans F.hr₀_sub

theorem hz₀_not_K : F.z₀ ∉ F.K :=
  fun h ↦ F.hr₀_sub (Metric.mem_ball_self F.hr₀_pos) (subset_filledHull h)

theorem hz₀_not_dir {α : ι × Bool} (hi : α.1 ∈ S) : F.z₀ ∉ (dirCurve curve α).toSet := by
  intro hmem
  refine F.hz₀_not_K (mem_unionObjects_iff.mpr ⟨α.1, hi, ?_⟩)
  cases hb : α.2 <;> simpa [dirCurve, hb] using hmem

theorem hpF_mem_K (j : Fin F.N) : F.pF j ∈ F.K := by
  have hm := F.hfOf_mem j
  refine mem_unionObjects_iff.mpr ⟨(F.fOf j).1.1, hm.1, ?_⟩
  have ht := F.htF_oo j
  cases hb : (F.fOf j).1.2
  · exact (curve _).toSet_eq ▸
      ⟨1 - F.tF j, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [pF, dirCurve, hb]⟩
  · exact (curve _).toSet_eq ▸ ⟨F.tF j, ⟨ht.1.le, ht.2.le⟩, by simp [pF, dirCurve, hb]⟩

theorem hz₀_not_π (j : Fin F.N) : F.z₀ ∉ (F.πF j).toSet := fun hz ↦ by
  rw [PlanarCurve.toSet_eq] at hz; obtain ⟨t, ht, heq⟩ := hz
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [F.hπ0 j] at heq; exact F.hz₀_not_K (heq ▸ F.hpF_mem_K j)
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [F.hπ1 j] at heq
      have hn : ‖circleMap F.z₀ F.ε (F.θF j) - F.z₀‖ = F.ε := by
        simpa [dist_eq_norm] using
          Metric.mem_sphere.mp (circleMap_mem_sphere F.z₀ F.hε_pos.le (F.θF j))
      rw [show circleMap F.z₀ F.ε (F.θF j) = F.z₀ from heq, sub_self, norm_zero] at hn
      linarith [F.hε_pos]
    · exact (F.hπ_oo j t ⟨ht0, ht1⟩).2 (heq ▸ Metric.mem_closedBall_self F.hε_pos.le)

/-- Inverted feeler `invπ j := (πF j).invert z₀`. -/
@[expose] noncomputable def invπ (j : Fin F.N) : PlanarCurve :=
  (F.πF j).invert F.z₀ (F.hz₀_not_π j)

/-- Characterization of `F.invπ`. -/
theorem invπ_eq (j : Fin F.N) : F.invπ j = (F.πF j).invert F.z₀ (F.hz₀_not_π j) := rfl

/-- Parameterization formula for `F.invπ`. -/
theorem invπ_gamma (j : Fin F.N) (t : ℝ) :
    (F.invπ j).gamma t = ((F.πF j).gamma t - F.z₀)⁻¹ :=
  (F.πF j).invert_gamma F.z₀ (F.hz₀_not_π j) t

/-- Trace formula for `F.invπ`. -/
theorem invπ_toSet (j : Fin F.N) :
    (F.invπ j).toSet = (fun z ↦ (z - F.z₀)⁻¹) '' (F.πF j).toSet :=
  (F.πF j).invert_toSet F.z₀ (F.hz₀_not_π j)

theorem hc_elem_eq {e : ι × ℕ} (he : e ∈ elemG S curve hpw) :
    F.c_elem e = (if F.isActiveB (e.1, true) e.2 then 1 else 0) -
      (if F.isActiveB (e.1, false) ((elemPts S curve hpw e.1).length - 2 - e.2) then 1 else 0) := by
  classical
  rcases e with ⟨i, k⟩
  have hk : k + 1 < (elemPts S curve hpw i).length := ((mem_elemG_iff hpw).mp he).2
  have hrev_idx : (elemPts S curve hpw i).length - 2 -
      ((elemPts S curve hpw i).length - 2 - k) = k := by omega
  simp only [c_elem, χ, isActiveB, dirRightF, dirLeftF, dirElemIdx, hrev_idx, ↓reduceIte,
    Bool.false_eq_true, decide_eq_true_eq]
  split_ifs <;> simp_all

theorem hpt_in_open (j : Fin F.N) :
    F.pF j ∈
      (elemArc S curve hpw (dirElemIdx S curve hpw (F.fOf j).1 (F.fOf j).2)).openInterior := by
  have hm := F.hfOf_mem j
  have hej : dirElemIdx S curve hpw (F.fOf j).1 (F.fOf j).2 ∈ elemG S curve hpw := by
    rw [mem_elemG_iff]; cases hb : (F.fOf j).1.2 <;> simp [dirElemIdx, hb, hm.1] <;> omega
  rw [elemArc_openInterior hpw hej]
  have hs' := F.hside_half j
  cases hb : (F.fOf j).1.2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs'
    refine ⟨1 - F.tF j, ⟨by linarith [hs'.1, (elem_valid hpw hej).2.1], hs'.2⟩, ?_⟩
    simp [pF, dirCurve, dirElemIdx, hb]
  · simp only [hb, ↓reduceIte] at hs'
    refine ⟨F.tF j, ⟨hs'.1, by linarith [hs'.2, (elem_valid hpw hej).2.1]⟩, ?_⟩
    simp [pF, dirCurve, dirElemIdx, hb]

theorem hpF_inj : Function.Injective F.pF := by
  intro j₁ j₂ heq
  by_contra hne
  have hf_ne : F.fOf j₁ ≠ F.fOf j₂ := fun h ↦ hne (F.hfOf_inj h)
  let e₁ := dirElemIdx S curve hpw (F.fOf j₁).1 (F.fOf j₁).2
  let e₂ := dirElemIdx S curve hpw (F.fOf j₂).1 (F.fOf j₂).2
  have hm1 := F.hfOf_mem j₁; have hm2 := F.hfOf_mem j₂
  have he₁ : e₁ ∈ elemG S curve hpw := by
    rw [mem_elemG_iff]; cases hb : (F.fOf j₁).1.2 <;> simp [e₁, dirElemIdx, hb, hm1.1] <;> omega
  have he₂ : e₂ ∈ elemG S curve hpw := by
    rw [mem_elemG_iff]; cases hb : (F.fOf j₂).1.2 <;> simp [e₂, dirElemIdx, hb, hm2.1] <;> omega
  by_cases he_eq : e₁ = e₂
  · have hi_eq : (F.fOf j₁).1.1 = (F.fOf j₂).1.1 := by
      have := congrArg Prod.fst he_eq
      cases hb1 : (F.fOf j₁).1.2 <;> cases hb2 : (F.fOf j₂).1.2 <;>
        simpa [e₁, e₂, dirElemIdx, hb1, hb2] using this
    have hb_ne : (F.fOf j₁).1.2 ≠ (F.fOf j₂).1.2 := fun hbeq ↦ hf_ne <| by
      have hk_eq : (F.fOf j₁).2 = (F.fOf j₂).2 := by
        have := congrArg Prod.snd he_eq
        have hm1' := hm1.2.1; have hm2' := hm2.2.1; rw [hi_eq] at hm1'
        cases hb : (F.fOf j₁).1.2
        · simp only [e₁, e₂, dirElemIdx, hb, ← hbeq, hi_eq, Bool.false_eq_true, ↓reduceIte] at this
          omega
        · simpa [e₁, e₂, dirElemIdx, hb, ← hbeq] using this
      exact Prod.ext (Prod.ext hi_eq hbeq) hk_eq
    have hs1 := F.hside_half j₁; have hs2 := F.hside_half j₂
    have ht1 := F.htF_oo j₁; have ht2 := F.htF_oo j₂
    cases hb1 : (F.fOf j₁).1.2 <;> cases hb2 : (F.fOf j₂).1.2
    · exact hb_ne (hb1.trans hb2.symm)
    · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hs1
      simp only [hb2, ↓reduceIte] at hs2
      have hteq : 1 - F.tF j₁ = F.tF j₂ :=
        (curve (F.fOf j₁).1.1).inj ⟨by linarith [ht1.2], by linarith [ht1.1]⟩
          ⟨ht2.1.le, ht2.2.le⟩ (by simpa [pF, dirCurve, hb1, hb2, hi_eq] using heq)
      change 1 - F.tF j₁ ∈ Set.Ioo ((elemA S curve hpw e₁ + elemB S curve hpw e₁) / 2)
        (elemB S curve hpw e₁) at hs1
      change F.tF j₂ ∈ Set.Ioo (elemA S curve hpw e₂)
        ((elemA S curve hpw e₂ + elemB S curve hpw e₂) / 2) at hs2
      rw [he_eq] at hs1; linarith [hs1.1, hs2.2]
    · simp only [hb1, ↓reduceIte] at hs1
      simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hs2
      have hteq : F.tF j₁ = 1 - F.tF j₂ :=
        (curve (F.fOf j₁).1.1).inj ⟨ht1.1.le, ht1.2.le⟩
          ⟨by linarith [ht2.2], by linarith [ht2.1]⟩
          (by simpa [pF, dirCurve, hb1, hb2, hi_eq] using heq)
      change F.tF j₁ ∈ Set.Ioo (elemA S curve hpw e₁)
        ((elemA S curve hpw e₁ + elemB S curve hpw e₁) / 2) at hs1
      change 1 - F.tF j₂ ∈ Set.Ioo ((elemA S curve hpw e₂ + elemB S curve hpw e₂) / 2)
        (elemB S curve hpw e₂) at hs2
      rw [he_eq] at hs1; linarith [hs1.2, hs2.1]
    · exact hb_ne (hb1.trans hb2.symm)
  · exact Set.disjoint_left.mp
      (isArcArrangement_iff.mp (isArcArrangement_elemArc S curve hpw) e₁ he₁ e₂ he₂ he_eq)
      (F.hpt_in_open j₁) ((elemArc S curve hpw e₂).openInterior_subset_toSet
        (heq ▸ F.hpt_in_open j₂))

theorem k_lt_iff_t_lt {j₁ j₂ : Fin F.N} (hαeq : (F.fOf j₁).1 = (F.fOf j₂).1) :
    (F.fOf j₁).2 < (F.fOf j₂).2 ↔ F.tF j₁ < F.tF j₂ := by
  have himp : ∀ a b : Fin F.N, (F.fOf a).1 = (F.fOf b).1 →
      (F.fOf a).2 < (F.fOf b).2 → F.tF a < F.tF b := by
    intro a b hab hklt
    have hm1 := F.hfOf_mem a; have hm2 := F.hfOf_mem b
    have hs1 := F.hside_half a; have hs2 := F.hside_half b
    have hi_eq : (F.fOf a).1.1 = (F.fOf b).1.1 := congrArg Prod.fst hab
    have hb_eq : (F.fOf a).1.2 = (F.fOf b).1.2 := congrArg Prod.snd hab
    cases hb1 : (F.fOf a).1.2
    · have hb2 : (F.fOf b).1.2 = false := hb_eq.symm.trans hb1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hs1
      simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hs2
      let e₁ := dirElemIdx S curve hpw (F.fOf a).1 (F.fOf a).2
      let e₂ := dirElemIdx S curve hpw (F.fOf b).1 (F.fOf b).2
      have he₁ : e₁ ∈ elemG S curve hpw :=
        (mem_elemG_iff hpw).mpr ⟨by simp [e₁, dirElemIdx, hb1, hm1.1],
          by simp [e₁, dirElemIdx, hb1]; omega⟩
      have he₂ : e₂ ∈ elemG S curve hpw :=
        (mem_elemG_iff hpw).mpr ⟨by simp [e₂, dirElemIdx, hb2, hm2.1],
          by simp [e₂, dirElemIdx, hb2]; omega⟩
      have h1 : elemA S curve hpw e₁ < 1 - F.tF a := by linarith [hs1.1, (elem_valid hpw he₁).2.1]
      have h2 : 1 - F.tF b < elemB S curve hpw e₂ := hs2.2
      have hle_ab : elemB S curve hpw e₂ ≤ elemA S curve hpw e₁ := by
        have hk1' : (elemPts S curve hpw (F.fOf a).1.1).length - 2 - (F.fOf a).2 + 1 <
            (elemPts S curve hpw (F.fOf a).1.1).length := by omega
        have hk2' : (elemPts S curve hpw (F.fOf b).1.1).length - 2 - (F.fOf b).2 + 1 <
            (elemPts S curve hpw (F.fOf b).1.1).length := by omega
        have hlen_eq : (elemPts S curve hpw (F.fOf b).1.1).length =
            (elemPts S curve hpw (F.fOf a).1.1).length := by rw [hi_eq]
        simp only [e₁, e₂, dirElemIdx, hb1, hb2, Bool.false_eq_true, ↓reduceIte,
          elemA_pair_of_lt hpw hk1', elemB_pair_of_lt hpw hk2']
        have hi_eq' : (F.fOf b).1.1 = (F.fOf a).1.1 := hi_eq.symm
        simp only [hi_eq'] at hk2' ⊢
        rcases eq_or_lt_of_le (show (elemPts S curve hpw (F.fOf a).1.1).length - 2 - (F.fOf b).2 +
          1 ≤
            (elemPts S curve hpw (F.fOf a).1.1).length - 2 - (F.fOf a).2 by omega) with heq | hlt'
        · simp [heq]
        · exact (elemPts_strict hpw (F.fOf a).1.1 hk2' (by omega) hlt').le
      linarith
    · have hb2 : (F.fOf b).1.2 = true := hb_eq.symm.trans hb1
      simp only [hb1, ↓reduceIte] at hs1; simp only [hb2, ↓reduceIte] at hs2
      let e₁ := dirElemIdx S curve hpw (F.fOf a).1 (F.fOf a).2
      let e₂ := dirElemIdx S curve hpw (F.fOf b).1 (F.fOf b).2
      have he₁ : e₁ ∈ elemG S curve hpw :=
        (mem_elemG_iff hpw).mpr ⟨by simp [e₁, dirElemIdx, hb1, hm1.1],
          by simp [e₁, dirElemIdx, hb1]; omega⟩
      have he₂ : e₂ ∈ elemG S curve hpw :=
        (mem_elemG_iff hpw).mpr ⟨by simp [e₂, dirElemIdx, hb2, hm2.1],
          by simp [e₂, dirElemIdx, hb2]; omega⟩
      have h1 : F.tF a < elemB S curve hpw e₁ := by linarith [hs1.2, (elem_valid hpw he₁).2.1]
      have h2 : elemA S curve hpw e₂ < F.tF b := hs2.1
      have hle_ab : elemB S curve hpw e₁ ≤ elemA S curve hpw e₂ := by
        simp only [e₁, e₂, dirElemIdx, hb1, hb2, ↓reduceIte,
          elemB_pair_of_lt hpw hm1.2.1, elemA_pair_of_lt hpw hm2.2.1]
        have hi_eq' : (F.fOf b).1.1 = (F.fOf a).1.1 := hi_eq.symm
        simp only [hi_eq'] at hm2 ⊢
        rcases eq_or_lt_of_le (show (F.fOf a).2 + 1 ≤ (F.fOf b).2 by omega) with heq | hlt'
        · exact le_of_eq (by congr 1)
        · exact (elemPts_strict hpw (F.fOf a).1.1 hm1.2.1 (by omega) hlt').le
      linarith
  refine ⟨himp j₁ j₂ hαeq, fun htlt ↦ ?_⟩
  by_contra hge
  rcases eq_or_lt_of_le (le_of_not_gt hge) with hkeq | hkgt
  · have : j₁ = j₂ := F.hfOf_inj (Prod.ext hαeq hkeq.symm)
    subst this; exact lt_irrefl _ htlt
  · exact lt_asymm htlt (himp j₂ j₁ hαeq.symm hkgt)

theorem hφ_mem (j : Fin F.N) : F.φF j ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  dsimp only [φF]; split_ifs with h0
  · exact ⟨le_rfl, by positivity⟩
  · have ht := F.hθ_mem j; have := lt_of_le_of_ne ht.1 (Ne.symm h0)
    exact ⟨by linarith [ht.2], by linarith⟩

theorem hφ_inj : Function.Injective F.φF := by
  intro j₁ j₂ heq; dsimp only [φF] at heq; split_ifs at heq with h1 h2
  · exact F.hθ_inj (h1.trans h2.symm)
  · linarith [(F.hθ_mem j₂).2]
  · linarith [(F.hθ_mem j₁).2]
  · exact F.hθ_inj (by linarith)

theorem hφ_circle (j : Fin F.N) :
    circleMap 0 F.R (F.φF j) = (circleMap F.z₀ F.ε (F.θF j) - F.z₀)⁻¹ := by
  rw [show F.R = 1 / F.ε from rfl, invert_circleMap]
  dsimp only [φF]; split_ifs with h0
  · simp [h0]
  · rw [show 2 * Real.pi - F.θF j = -F.θF j + 2 * Real.pi by ring, periodic_circleMap]

theorem hinvπ_0 (j : Fin F.N) : (F.invπ j).gamma 0 = (F.pF j - F.z₀)⁻¹ := by
  simp [invπ, F.hπ0 j, pF]

theorem hinvπ_1 (j : Fin F.N) : (F.invπ j).gamma 1 = circleMap 0 F.R (F.φF j) := by
  rw [invπ, PlanarCurve.invert_gamma, F.hπ1 j]
  exact (F.hφ_circle j).symm

theorem hinvπ_ball (j : Fin F.N) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (F.invπ j).gamma t ∈ Metric.ball (0 : ℂ) F.R := by
  rw [invπ, PlanarCurve.invert_gamma]
  have hne : (F.πF j).gamma t ≠ F.z₀ := fun h ↦
    F.hz₀_not_π j ((F.πF j).toSet_eq ▸ ⟨t, ⟨ht.1, ht.2.le⟩, h⟩)
  rw [show F.R = 1 / F.ε from rfl, invert_mem_ball_iff F.hε_pos hne]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [F.hπ0 j]; exact fun h ↦ F.hcb_sub h (subset_filledHull (F.hpF_mem_K j))
  · exact (F.hπ_oo j t ⟨ht0, ht.2⟩).2

theorem hinvπ_disj {j₁ j₂ : Fin F.N} (hne : j₁ ≠ j₂) :
    Disjoint (F.invπ j₁).toSet (F.invπ j₂).toSet := by
  rw [invπ, invπ, PlanarCurve.invert_toSet, PlanarCurve.invert_toSet, Set.disjoint_left]
  rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
  exact Set.disjoint_left.mp (F.hπ_disj j₁ j₂ hne) hz₁
    ((sub_left_inj.mp (inv_injective heq.symm)) ▸ hz₂)

/-- Build `CrosscutData` for two feelers `j₁, j₂` on the same oriented curve `α` with
`tF j₁ < tF j₂` and shifted angle `φ₁' < φF j₂ < φ₁' + 2π`. -/
theorem mk_crosscut {j₁ j₂ : Fin F.N} (hαeq : (F.fOf j₁).1 = (F.fOf j₂).1)
    (ht12 : F.tF j₁ < F.tF j₂) {φ₁' : ℝ} (hφ12 : φ₁' < F.φF j₂)
    (hφspan : F.φF j₂ < φ₁' + 2 * Real.pi)
    (hφeq : circleMap 0 F.R φ₁' = circleMap 0 F.R (F.φF j₁)) :
    ∃ D : CrosscutData,
      D.R = F.R ∧
      D.α = (dirCurve curve (F.fOf j₁).1).invert F.z₀ (F.hz₀_not_dir (F.hfOf_mem j₁).1) ∧
      D.t₁ = F.tF j₁ ∧ D.t₂ = F.tF j₂ ∧ D.φ₁ = φ₁' ∧ D.φ₂ = F.φF j₂ ∧
      D.π₁ = F.invπ j₁ ∧ D.π₂ = F.invπ j₂ := by
  let α_inv : PlanarCurve :=
    (dirCurve curve (F.fOf j₁).1).invert F.z₀ (F.hz₀_not_dir (F.hfOf_mem j₁).1)
  have hα_ball : α_inv.toSet ⊆ Metric.ball (0 : ℂ) F.R := by
    rw [PlanarCurve.invert_toSet]
    rintro _ ⟨z, hz, rfl⟩
    have hzK : z ∈ F.K := mem_unionObjects_iff.mpr ⟨(F.fOf j₁).1.1, (F.hfOf_mem j₁).1,
      by cases hb : (F.fOf j₁).1.2 <;> simpa [dirCurve, hb] using hz⟩
    exact (invert_mem_ball_iff (z₀ := F.z₀) (z := z) F.hε_pos
      (fun h ↦ F.hz₀_not_K (h ▸ hzK))).mpr (fun h ↦ F.hcb_sub h (subset_filledHull hzK))
  have hj_ne : j₁ ≠ j₂ := fun h ↦ by subst h; linarith
  have hπ_inter : ∀ j : Fin F.N, (F.fOf j).1 = (F.fOf j₁).1 →
      (F.invπ j).toSet ∩ α_inv.toSet ⊆ {α_inv.gamma (F.tF j)} := by
    intro j hαj
    rw [invπ, PlanarCurve.invert_toSet, PlanarCurve.invert_toSet]
    rintro _ ⟨⟨z, hzπ, rfl⟩, ⟨w, hwα, heq⟩⟩
    have hzw : w = z := sub_left_inj.mp (inv_injective heq); subst hzw
    rw [PlanarCurve.toSet_eq] at hzπ; obtain ⟨s', hs', rfl⟩ := hzπ
    rcases eq_or_lt_of_le hs'.1 with rfl | hs0
    · simp [α_inv, F.hπ0 j, hαj]
    · exfalso
      have hzK : (F.πF j).gamma s' ∈ F.K := mem_unionObjects_iff.mpr
        ⟨(F.fOf j₁).1.1, (F.hfOf_mem j₁).1,
          by cases hb : (F.fOf j₁).1.2 <;> simpa [dirCurve, hb] using hwα⟩
      rcases eq_or_lt_of_le hs'.2 with rfl | hs1
      · rw [F.hπ1 j] at hzK
        exact F.hcb_sub (circleMap_mem_closedBall F.z₀ F.hε_pos.le (F.θF j))
          (subset_filledHull hzK)
      · exact (F.hπ_oo j s' ⟨hs0, hs1⟩).1 (subset_filledHull hzK)
  refine ⟨⟨F.R, F.hR_pos, α_inv, hα_ball, F.tF j₁, F.tF j₂, (F.htF_oo j₁).1, ht12,
    (F.htF_oo j₂).2, φ₁', F.φF j₂, hφ12, hφspan, F.invπ j₁, F.invπ j₂,
    by simp [invπ, α_inv, F.hπ0 j₁], by rw [F.hinvπ_1 j₁, hφeq],
    by simp [invπ, α_inv, F.hπ0 j₂, hαeq], F.hinvπ_1 j₂,
    fun _ ht ↦ F.hinvπ_ball j₁ ht, fun _ ht ↦ F.hinvπ_ball j₂ ht, F.hinvπ_disj hj_ne,
    hπ_inter j₁ rfl, hπ_inter j₂ hαeq.symm⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Smooth inverted right-normal derivative data for `F.invπ j` at `s = 0`. -/
theorem invπ_smooth (j : Fin F.N) :
    let α_inv := (dirCurve curve (F.fOf j).1).invert F.z₀ (F.hz₀_not_dir (F.hfOf_mem j).1)
    let v_inv := -((F.pF j - F.z₀) ^ 2)⁻¹ * F.vF j
    v_inv ≠ 0 ∧ HasDerivAt α_inv.gamma v_inv (F.tF j) ∧
    ∃ (f' : ℝ → ℂ), ContinuousWithinAt f' (Set.Icc (0 : ℝ) (1 / 2)) 0 ∧
      (∀ s' ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt (F.invπ j).gamma (f' s') s') ∧
      f' 0 = -((2 * F.δF j) • (Complex.I * v_inv)) ∧
      HasDerivWithinAt (F.invπ j).gamma (f' 0) (Set.Ici 0) 0 := by
  intro α_inv v_inv
  have hp_ne_z₀ : F.pF j - F.z₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ F.hz₀_not_K (h ▸ F.hpF_mem_K j)
  have hv_inv_ne : v_inv ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hp_ne_z₀))) (F.hvF_ne j)
  have hd_α : HasDerivAt α_inv.gamma v_inv (F.tF j) :=
    (dirCurve curve (F.fOf j).1).hasDerivAt_invert _ ⟨(F.htF_oo j).1.le, (F.htF_oo j).2.le⟩
      (F.hdF j)
  let g (s' : ℝ) : ℂ := F.pF j + (2 * s' * F.δF j) • F.νF j - F.z₀
  have hg_ne : ∀ s' ∈ Set.Icc (0 : ℝ) (1 / 2), g s' ≠ 0 := fun s' hs' h0 ↦ by
    have heq : (F.πF j).gamma s' = F.z₀ := by rw [F.hπ_tip j s' hs']; exact sub_eq_zero.mp h0
    exact F.hz₀_not_π j ((F.πF j).toSet_eq ▸ ⟨s', ⟨hs'.1, by linarith [hs'.2]⟩, heq⟩)
  let f' (s' : ℝ) : ℂ := -((g s') ^ 2)⁻¹ * ((2 * F.δF j) • F.νF j)
  have hf'_cont : ContinuousWithinAt f' (Set.Icc (0 : ℝ) (1 / 2)) 0 := by
    have hg_cont : Continuous g := by
      change Continuous (fun s' : ℝ ↦ F.pF j + (2 * s' * F.δF j) • F.νF j - F.z₀); fun_prop
    exact ((ContinuousAt.neg ((hg_cont.continuousAt.pow 2).inv₀
      (pow_ne_zero 2 (hg_ne 0 ⟨le_rfl, by norm_num⟩)))).mul continuousAt_const).continuousWithinAt
  have hgd : ∀ s' : ℝ, HasDerivAt g ((2 * F.δF j) • F.νF j) s' := fun s' ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x * F.δF j) (2 * F.δF j) s' := by
      have : (fun x : ℝ ↦ 2 * x * F.δF j) = fun x ↦ (2 * F.δF j) * x := by ext x; ring
      rw [this]; simpa using (hasDerivAt_id s').const_mul (2 * F.δF j)
    simpa [g] using ((h1.smul_const (F.νF j)).const_add (F.pF j)).sub_const F.z₀
  have hinv_g_d : ∀ s' ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt (fun x ↦ (g x)⁻¹) (f' s') s' := by
    intro s' hs'
    have hcomp := ((hasDerivAt_inv (hg_ne s' hs')).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      s' (hgd s')
    simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, f', mul_comm] using hcomp
  have hπ_d : ∀ s' ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt (F.invπ j).gamma (f' s') s' := by
    intro s' hs'
    refine (hinv_g_d s' ⟨hs'.1.le, hs'.2.le⟩).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with u hu
    simp only [invπ, PlanarCurve.invert_gamma, F.hπ_tip j u ⟨hu.1.le, hu.2.le⟩, g, pF, νF]
  have hπ_d0 : HasDerivWithinAt (F.invπ j).gamma (f' 0) (Set.Ici 0) 0 := by
    refine (hinv_g_d 0 ⟨le_rfl,
      by norm_num⟩).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ le_rfl
    filter_upwards [Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    simp only [invπ, PlanarCurve.invert_gamma, F.hπ_tip j u ⟨hu.1, hu.2.le⟩, g, pF, νF]
  have hf'0 : f' 0 = -((2 * F.δF j) • (Complex.I * v_inv)) := by
    simp only [f', g, mul_zero, zero_mul, zero_smul, νF, v_inv, smul_neg]
    simp only [Complex.real_smul]
    ring
  exact ⟨hv_inv_ne, hd_α, f', hf'_cont, hπ_d, hf'0, hπ_d0⟩

/-- Cyclic monotonicity of landing angles for three feelers on the same oriented curve `α`. -/
theorem cyclic_three {j₁ j₂ j₃ : Fin F.N} (hα12 : (F.fOf j₁).1 = (F.fOf j₂).1)
    (hα13 : (F.fOf j₁).1 = (F.fOf j₃).1) (ht12 : F.tF j₁ < F.tF j₂) (ht23 : F.tF j₂ < F.tF j₃) :
    (if F.φF j₁ ≤ F.φF j₂ then F.φF j₂ - F.φF j₁ else F.φF j₂ - F.φF j₁ + 2 * Real.pi) <
    (if F.φF j₁ ≤ F.φF j₃ then F.φF j₃ - F.φF j₁ else F.φF j₃ - F.φF j₁ + 2 * Real.pi) := by
  have hj12 : j₁ ≠ j₂ := fun h ↦ by subst h; linarith
  have hj23 : j₂ ≠ j₃ := fun h ↦ by subst h; linarith
  have hj13 : j₁ ≠ j₃ := fun h ↦ by subst h; linarith
  let φ₁' : ℝ := if F.φF j₁ < F.φF j₃ then F.φF j₁ else F.φF j₁ - 2 * Real.pi
  have hφ13_ne : F.φF j₁ ≠ F.φF j₃ := fun h ↦ hj13 (F.hφ_inj h)
  have hφ1' : φ₁' < F.φF j₃ ∧ F.φF j₃ < φ₁' + 2 * Real.pi ∧
      circleMap 0 F.R φ₁' = circleMap 0 F.R (F.φF j₁) := by
    dsimp only [φ₁']; split_ifs with hlt
    · exact ⟨hlt, by linarith [(F.hφ_mem j₁).1, (F.hφ_mem j₃).2], rfl⟩
    · have := lt_of_le_of_ne (le_of_not_gt hlt) hφ13_ne.symm
      refine ⟨by linarith [(F.hφ_mem j₁).2, (F.hφ_mem j₃).1], by linarith, ?_⟩
      rw [← periodic_circleMap, sub_add_cancel]
  obtain ⟨D, hDR, hDα, hDt1, hDt2, hDφ1, hDφ2, hDπ1, hDπ2⟩ :=
    F.mk_crosscut hα13 (ht12.trans ht23) hφ1'.1 hφ1'.2.1 hφ1'.2.2
  obtain ⟨hv_inv_ne, hd_α, f', -, -, hf'0, hπ_d0⟩ := F.invπ_smooth j₂
  have htrans : ∀ᶠ s' : ℝ in 𝓝[>] 0, (F.invπ j₂).gamma s' ∈ D.rightPocket := by
    have hd_Dα : HasDerivAt D.α.gamma (-((F.pF j₂ - F.z₀) ^ 2)⁻¹ * F.vF j₂) (F.tF j₂) := by
      simpa [hDα, hα12] using hd_α
    have hp0_Dα : (F.invπ j₂).gamma 0 = D.α.gamma (F.tF j₂) := by
      simp [F.hinvπ_0 j₂, hDα, hα12, pF]
    have hw_im : (conj (-((F.pF j₂ - F.z₀) ^ 2)⁻¹ * F.vF j₂) * f' 0).im < 0 := by
      set v₂ := -((F.pF j₂ - F.z₀) ^ 2)⁻¹ * F.vF j₂
      rw [hf'0, mul_neg, mul_smul_comm, Complex.neg_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← mul_assoc,
        show conj v₂ * Complex.I * v₂ = Complex.I * (conj v₂ * v₂) by ring,
        Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv_inv_ne), F.hδ_pos j₂]
    exact D.transverse_mem_rightPocket (by rw [hDt1, hDt2]; exact ⟨ht12, ht23⟩) hd_Dα hp0_Dα
      hπ_d0 hw_im
  have hev_s₁ : ∀ᶠ s' : ℝ in 𝓝[>] 0, s' ∈ Set.Ioo (0 : ℝ) 1 ∧
      (F.invπ j₂).gamma s' ∈ D.rightPocket :=
    Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) htrans
  obtain ⟨s₁, ⟨hs₁_pos, hs₁_lt⟩, hs₁_in⟩ := hev_s₁.exists
  let d12 : ℝ :=
    if F.φF j₁ ≤ F.φF j₂ then F.φF j₂ - F.φF j₁ else F.φF j₂ - F.φF j₁ + 2 * Real.pi
  let d13 : ℝ :=
    if F.φF j₁ ≤ F.φF j₃ then F.φF j₃ - F.φF j₁ else F.φF j₃ - F.φF j₁ + 2 * Real.pi
  let ψ : ℝ := φ₁' + d12
  have hφ21_ne : F.φF j₂ ≠ F.φF j₁ := fun h ↦ hj12 (F.hφ_inj h).symm
  have hd12_oo : d12 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
    dsimp only [d12]; split_ifs with hle
    · exact ⟨lt_of_le_of_ne (sub_nonneg.mpr hle) (sub_ne_zero.mpr hφ21_ne).symm,
        by linarith [(F.hφ_mem j₁).1, (F.hφ_mem j₂).2]⟩
    · exact ⟨by linarith [(F.hφ_mem j₁).2, (F.hφ_mem j₂).1], by linarith⟩
  have hψ_circle : circleMap 0 D.R ψ = (F.invπ j₂).gamma 1 := by
    rw [F.hinvπ_1 j₂, hDR]; dsimp only [ψ, φ₁', d12]
    split_ifs with h13 h12
    · congr 1; ring
    · rw [show F.φF j₁ + (F.φF j₂ - F.φF j₁ + 2 * Real.pi) = F.φF j₂ + 2 * Real.pi by ring,
        periodic_circleMap]
    · rw [show F.φF j₁ - 2 * Real.pi + (F.φF j₂ - F.φF j₁) = F.φF j₂ - 2 * Real.pi by ring,
        ← periodic_circleMap, sub_add_cancel]
    · congr 1; ring
  have hψ_in_span : ψ ∈ Set.Ioo D.φ₁ (D.φ₁ + 2 * Real.pi) := by
    rw [hDφ1]; exact ⟨by dsimp only [ψ]; linarith [hd12_oo.1],
      by dsimp only [ψ]; linarith [hd12_oo.2]⟩
  have hψ_ne_φ₂ : ψ ≠ D.φ₂ := fun h ↦ by
    rw [hDφ2] at h
    have heq : (F.invπ j₂).gamma 1 = (F.invπ j₃).gamma 1 :=
      hψ_circle.symm.trans (by rw [h, hDR]; exact (F.hinvπ_1 j₃).symm)
    exact Set.disjoint_left.mp (F.hinvπ_disj hj23)
      (PlanarCurve.end_mem_toSet (F.invπ j₂)) (heq ▸ PlanarCurve.end_mem_toSet (F.invπ j₃))
  have hψ_lt_φ₂ : ψ < D.φ₂ := by
    by_contra hge
    have hgt : D.φ₂ < ψ := lt_of_le_of_ne (le_of_not_gt hge) hψ_ne_φ₂.symm
    let sub_π := (F.invπ j₂).subarc hs₁_pos.le hs₁_lt le_rfl
    have hsub_disj : Disjoint sub_π.toSet (D.crosscut '' Set.Icc 0 3) := by
      rw [D.image_crosscut, PlanarCurve.subarc_toSet, Set.disjoint_left]
      rintro _ ⟨s', hs', rfl⟩ hmem
      have hs_mem : (F.invπ j₂).gamma s' ∈ (F.invπ j₂).toSet :=
        (F.invπ j₂).toSet_eq ▸ ⟨s', ⟨hs₁_pos.le.trans hs'.1, hs'.2⟩, rfl⟩
      rcases hmem with (h1 | h2) | h3
      · exact Set.disjoint_left.mp (F.hinvπ_disj hj12.symm) hs_mem (hDπ1 ▸ h1)
      · obtain ⟨t, ht, hteq⟩ := h2
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨D.ht₁_pos.le.trans ht.1, ht.2.trans D.ht₂_lt.le⟩
        have hz_orig : (F.πF j₂).gamma s' ∈ F.K := by
          have h1 : (F.πF j₂).gamma s' = (dirCurve curve (F.fOf j₁).1).gamma t := by
            simpa [invπ, hDα] using hteq.symm
          rw [h1]
          exact mem_unionObjects_iff.mpr ⟨(F.fOf j₁).1.1, (F.hfOf_mem j₁).1,
            by cases hb : (F.fOf j₁).1.2 <;> [
              (rw [PlanarCurve.toSet_eq]; exact ⟨1 - t,
                ⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩, by simp [dirCurve, hb]⟩);
              (rw [PlanarCurve.toSet_eq]; exact ⟨t, ht_icc, by simp [dirCurve, hb]⟩)]⟩
        rcases eq_or_lt_of_le hs'.2 with rfl | hslt
        · rw [F.hπ1 j₂] at hz_orig
          exact F.hcb_sub (circleMap_mem_closedBall F.z₀ F.hε_pos.le (F.θF j₂))
            (subset_filledHull hz_orig)
        · exact (F.hπ_oo j₂ s' ⟨hs₁_pos.trans_le hs'.1, hslt⟩).1 (subset_filledHull hz_orig)
      · exact Set.disjoint_left.mp (F.hinvπ_disj hj23) hs_mem (hDπ2 ▸ h3)
    have hout := D.feeler_notMem_filledHull_of_angle_mem ⟨hgt, hψ_in_span.2⟩
      (by simpa [sub_π] using hψ_circle.symm)
      (fun s' hs' ↦ by
        simp only [sub_π, PlanarCurve.subarc_gamma]
        rw [hDR]; refine F.hinvπ_ball j₂ ?_
        simp only [AffineMap.lineMap_apply_ring']
        exact ⟨by nlinarith [hs'.1, hs₁_pos, hs₁_lt], by nlinarith [hs'.2, hs₁_lt]⟩)
      hsub_disj 0 ⟨le_rfl, zero_lt_one⟩
    simp only [sub_π, PlanarCurve.subarc_gamma, AffineMap.lineMap_apply_zero] at hout
    exact hout hs₁_in.1
  have hφ3_eq : D.φ₂ = φ₁' + d13 := by
    rw [hDφ2]; dsimp only [φ₁', d13]
    rcases lt_or_gt_of_ne hφ13_ne with h13 | h31
    · simp only [h13, h13.le, ↓reduceIte]; ring
    · simp only [not_lt.mpr h31.le, not_le.mpr h31, ↓reduceIte]; ring
  change d12 < d13
  linarith [hψ_lt_φ₂, hφ3_eq]

/-- Set of feelers lying on oriented curve `α`. -/
@[expose] noncomputable def αFinset (α : ι × Bool) : Finset (Fin F.N) := by
  classical
  exact Finset.univ.filter fun j ↦ (F.fOf j).1 = α

/-- Angle of the minimum-parameter feeler on oriented curve `α` (or `0` if empty). -/
@[expose] noncomputable def φMin (α : ι × Bool) : ℝ := by
  classical
  exact if hne : (F.αFinset α).Nonempty then
    F.φF ((F.αFinset α).exists_min_image F.tF hne).choose
  else 0

/-- Half-split indicator `φMin α ≤ φF j` for the `4|S|`-letter alphabet. -/
@[expose] noncomputable def halfOf (j : Fin F.N) : Bool := by
  classical
  exact decide (F.φMin (F.fOf j).1 ≤ F.φF j)

/-- Letter of the angle-sorted `4|S|`-alphabet word at position `r : Fin F.N`. -/
@[expose] noncomputable def letter4 (r : Fin F.N) : (ι × Bool) × Bool :=
  ((F.fOf (F.eOrd r)).1, F.halfOf (F.eOrd r))

/-- Characterization of `F.letter4`. -/
theorem letter4_eq (r : Fin F.N) :
    F.letter4 r = ((F.fOf (F.eOrd r)).1, F.halfOf (F.eOrd r)) := rfl

/-- First component of `F.letter4 r` is the oriented curve `(F.fOf (F.eOrd r)).1`. -/
theorem letter4_fst (r : Fin F.N) : (F.letter4 r).1 = (F.fOf (F.eOrd r)).1 := rfl

/-- Angle-sorted `4|S|`-alphabet word `W_4`. -/
@[expose] noncomputable def W4 : List ((ι × Bool) × Bool) := List.ofFn F.letter4

/-- Length of `F.W4` equals `F.N`. -/
theorem W4_length : F.W4.length = F.N := by simp [W4]

/-- Element access for `F.W4`. -/
theorem W4_getElem (i : ℕ) (hi : i < F.W4.length) :
    F.W4[i]'hi = F.letter4 ⟨i, F.W4_length ▸ hi⟩ := by
  simp only [W4, List.getElem_ofFn]

/-- Characterization of `F.W4`. -/
theorem W4_eq : F.W4 = List.ofFn F.letter4 := rfl

/-- On each of the `4|S|` letters `(α, h)`, `tF (eOrd r)` is strictly increasing with `r`. -/
theorem t_strictMono_same {a b : Fin F.N} (hab : a.1 < b.1) (hlet : F.letter4 a = F.letter4 b) :
    F.tF (F.eOrd a) < F.tF (F.eOrd b) := by
  classical
  have hαeq : (F.fOf (F.eOrd a)).1 = (F.fOf (F.eOrd b)).1 := by
    simpa [letter4] using congrArg Prod.fst hlet
  have hheq : F.halfOf (F.eOrd a) = F.halfOf (F.eOrd b) := by
    simpa [letter4] using congrArg Prod.snd hlet
  let α := (F.fOf (F.eOrd a)).1
  have hne : (F.αFinset α).Nonempty := ⟨F.eOrd a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let iMin : Fin F.N := ((F.αFinset α).exists_min_image F.tF hne).choose
  have hiMin_mem : iMin ∈ F.αFinset α := ((F.αFinset α).exists_min_image F.tF hne).choose_spec.1
  have hiMin_min : ∀ x ∈ F.αFinset α, F.tF iMin ≤ F.tF x :=
    ((F.αFinset α).exists_min_image F.tF hne).choose_spec.2
  have hφMin_eq : F.φMin α = F.φF iMin := by
    simp only [φMin, dite_eq_left hne, iMin]
  have hαMin : (F.fOf iMin).1 = α := (Finset.mem_filter.mp hiMin_mem).2
  have ht_ne : F.tF (F.eOrd a) ≠ F.tF (F.eOrd b) := fun h ↦
    hab.ne (congrArg Fin.val (F.eOrd.injective (F.hpF_inj (by simp [pF, hαeq, h]))))
  have hshift : ∀ x y : Fin F.N, (F.fOf x).1 = α → (F.fOf y).1 = α → F.tF x < F.tF y →
      (if F.φF iMin ≤ F.φF x then F.φF x - F.φF iMin else F.φF x - F.φF iMin + 2 * Real.pi) <
      (if F.φF iMin ≤ F.φF y then F.φF y - F.φF iMin else F.φF y - F.φF iMin + 2 * Real.pi) := by
    intro x y hx hy hxy
    have hle_x := hiMin_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    rcases eq_or_lt_of_le hle_x with heqx | hltx
    · have hx_eq : x = iMin := F.hpF_inj (by simp [pF, hx, hαMin, heqx])
      subst hx_eq
      have hφ_ne : F.φF iMin ≠ F.φF y := fun h ↦ by have := F.hφ_inj h; subst this; linarith
      rw [ite_eq_left le_rfl, sub_self]; split_ifs with hle
      · exact sub_pos.mpr (lt_of_le_of_ne hle hφ_ne)
      · linarith [(F.hφ_mem iMin).2, (F.hφ_mem y).1]
    · exact F.cyclic_three (hαMin.trans hx.symm) (hαMin.trans hy.symm) hltx hxy
  have hhsame : decide (F.φF iMin ≤ F.φF (F.eOrd a)) = decide (F.φF iMin ≤ F.φF (F.eOrd b)) := by
    unfold halfOf at hheq
    rw [← hαeq, show (F.fOf (F.eOrd a)).1 = α from rfl, hφMin_eq] at hheq
    exact hheq
  by_contra hnot
  have hba : F.tF (F.eOrd b) < F.tF (F.eOrd a) := lt_of_le_of_ne (le_of_not_gt hnot) ht_ne.symm
  have hsh := hshift (F.eOrd b) (F.eOrd a) hαeq.symm rfl hba
  have hφab : F.φF (F.eOrd a) < F.φF (F.eOrd b) := F.hφ_ord_inc a b hab
  by_cases ha' : F.φF iMin ≤ F.φF (F.eOrd a)
  · have hb' : F.φF iMin ≤ F.φF (F.eOrd b) :=
      of_decide_eq_true (hhsame.symm.trans (decide_eq_true ha'))
    rw [ite_eq_left ha', ite_eq_left hb'] at hsh; linarith
  · have hb' : ¬ F.φF iMin ≤ F.φF (F.eOrd b) := fun h ↦
      ha' (of_decide_eq_true (hhsame.trans (decide_eq_true h)))
    rw [ite_eq_right ha', ite_eq_right hb'] at hsh; linarith

/-- Any feeler `j_e` on a curve `(fOf j_e).1.1 ≠ (fOf j₁).1.1` avoids the crosscut of two feelers
`j₁, j₂` on `(fOf j₁).1`. -/
theorem feeler_disj_crosscut {j₁ j₂ j_e : Fin F.N} {D : CrosscutData}
    (hαeq : (F.fOf j₁).1 = (F.fOf j₂).1) (hi_ne : (F.fOf j_e).1.1 ≠ (F.fOf j₁).1.1)
    (hDα : D.α = (dirCurve curve (F.fOf j₁).1).invert F.z₀ (F.hz₀_not_dir (F.hfOf_mem j₁).1))
    (hDπ1 : D.π₁ = F.invπ j₁) (hDπ2 : D.π₂ = F.invπ j₂) :
    Disjoint (F.invπ j_e).toSet (D.crosscut '' Set.Icc 0 3) := by
  have hne1 : j_e ≠ j₁ := fun h ↦ hi_ne (by subst h; rfl)
  have hne2 : j_e ≠ j₂ := fun h ↦ hi_ne (by subst h; exact congrArg Prod.fst hαeq.symm)
  rw [D.image_crosscut, Set.disjoint_left]
  rintro w hw hcc
  rcases hcc with (h1 | h2) | h3
  · exact Set.disjoint_left.mp (F.hinvπ_disj hne1) hw (hDπ1 ▸ h1)
  · obtain ⟨t, ht, hteq⟩ := h2
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨D.ht₁_pos.le.trans ht.1, ht.2.trans D.ht₂_lt.le⟩
    rw [PlanarCurve.toSet_eq] at hw; obtain ⟨s', hs', hseq⟩ := hw
    have hz_eq : (F.πF j_e).gamma s' = (dirCurve curve (F.fOf j₁).1).gamma t := by
      have hinv : ((F.πF j_e).gamma s' - F.z₀)⁻¹ =
          ((dirCurve curve (F.fOf j₁).1).gamma t - F.z₀)⁻¹ := by
        simpa [invπ, hDα] using hseq.trans hteq.symm
      exact sub_left_inj.mp (inv_injective hinv)
    have hz_on_i1 : (F.πF j_e).gamma s' ∈ (curve (F.fOf j₁).1.1).toSet := by
      rw [hz_eq]
      cases hb : (F.fOf j₁).1.2
      · exact (curve _).toSet_eq ▸
          ⟨1 - t, ⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩, by simp [dirCurve, hb]⟩
      · exact (curve _).toSet_eq ▸ ⟨t, ht_icc, by simp [dirCurve, hb]⟩
    rcases eq_or_lt_of_le hs'.1 with rfl | hs0
    · rw [F.hπ0 j_e] at hz_on_i1
      have hme := F.hfOf_mem j_e
      have hee : dirElemIdx S curve hpw (F.fOf j_e).1 (F.fOf j_e).2 ∈ elemG S curve hpw := by
        rw [mem_elemG_iff]; cases hb : (F.fOf j_e).1.2 <;> simp [dirElemIdx, hb, hme.1] <;> omega
      have hz_V : F.pF j_e ∈ curveArrVerts S curve hpw := (mem_curveArrVerts_iff hpw).mpr (Or.inr
        ⟨(F.fOf j_e).1.1, hme.1, (F.fOf j₁).1.1, (F.hfOf_mem j₁).1, hi_ne, by
          have := (elemArc S curve hpw _).openInterior_subset_toSet (F.hpt_in_open j_e)
          rw [elemArc_toSet hpw hee] at this; obtain ⟨r, hr, hreq⟩ := this
          have he1 : (dirElemIdx S curve hpw (F.fOf j_e).1 (F.fOf j_e).2).1 = (F.fOf j_e).1.1 := by
            cases hb : (F.fOf j_e).1.2 <;> simp [dirElemIdx, hb]
          rw [he1] at hreq
          exact (curve _).toSet_eq ▸ ⟨r, ⟨(elem_valid hpw hee).1.trans hr.1,
            hr.2.trans (elem_valid hpw hee).2.2⟩, hreq⟩,
          hz_on_i1⟩)
      obtain ⟨r, hr, hreq⟩ := (elemArc_openInterior hpw hee ▸ F.hpt_in_open j_e)
      have he1 : (dirElemIdx S curve hpw (F.fOf j_e).1 (F.fOf j_e).2).1 = (F.fOf j_e).1.1 := by
        cases hb : (F.fOf j_e).1.2 <;> simp [dirElemIdx, hb]
      have hr_mem :
          r ∈ elemPts S curve hpw (dirElemIdx S curve hpw (F.fOf j_e).1 (F.fOf j_e).2).1 :=
        (mem_elemPts_iff hpw _).mpr ⟨⟨(elem_valid hpw hee).1.trans hr.1.le,
          hr.2.le.trans (elem_valid hpw hee).2.2⟩, by rwa [hreq]⟩
      obtain ⟨k', hk', hk'eq⟩ := List.mem_iff_getElem.mp hr_mem
      have hke := ((mem_elemG_iff hpw).mp hee).2
      simp only [elemA_of_lt hpw hke, elemB_of_lt hpw hke] at hr
      rcases lt_trichotomy k' (dirElemIdx S curve hpw (F.fOf j_e).1 (F.fOf j_e).2).2 with
        hlt | rfl | hgt
      · linarith [elemPts_strict hpw _ hk' (by omega) hlt, hr.1]
      · linarith [hr.1]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt'
        · linarith [hr.2]
        · linarith [elemPts_strict hpw _ hke hk' hgt', hr.2]
    · have hzK : (F.πF j_e).gamma s' ∈ F.K :=
        mem_unionObjects_iff.mpr ⟨(F.fOf j₁).1.1, (F.hfOf_mem j₁).1, hz_on_i1⟩
      rcases eq_or_lt_of_le hs'.2 with rfl | hs1
      · rw [F.hπ1 j_e] at hzK
        exact F.hcb_sub (circleMap_mem_closedBall F.z₀ F.hε_pos.le (F.θF j_e))
          (subset_filledHull hzK)
      · exact (F.hπ_oo j_e s' ⟨hs0, hs1⟩).1 (subset_filledHull hzK)
  · exact Set.disjoint_left.mp (F.hinvπ_disj hne2) hw (hDπ2 ▸ h3)

end OuterFaceFeelerSystem

/-- Existence of an `OuterFaceFeelerSystem` for any finite family of `s`-intersecting curves. -/
theorem exists_outerFaceFeelerSystem {ι : Type*} (S : Finset ι) (curve : ι → PlanarCurve)
    {s : ℕ} (hpw : PairwiseInterBound s S curve) :
    Nonempty (OuterFaceFeelerSystem S curve hpw) := by
  classical
  let K : Set ℂ := unionObjects (fun i ↦ (curve i).toSet) S
  have hK_comp : IsCompact K := isCompact_curveUnion S curve
  let G_elem := elemG S curve hpw
  let eArc := elemArc S curve hpw
  let K_elem := unionObjects (fun e ↦ (eArc e).toSet) G_elem
  have hK_eq_comp : IsCompact K_elem := isCompact_elemUnion S curve hpw
  have helemArc_union : K_elem = K := unionObjects_elemArc S curve hpw
  have harr : IsArcArrangement G_elem eArc := isArcArrangement_elemArc S curve hpw
  obtain ⟨_, leftF, rightF, hreg, hcirc⟩ := exists_curveArrangement_faces G_elem eArc harr
  let F_out := outerFace K_elem hK_eq_comp
  let χ : ConnectedComponents ↥K_elemᶜ → ℤ := fun f ↦ if f = F_out then 0 else 1
  obtain ⟨hdiv_elem, hwind_elem⟩ := hcirc χ (by dsimp only [χ, F_out]; exact ite_eq_left rfl)
  let dirRightF (α : ι × Bool) (k : ℕ) : ConnectedComponents ↥K_elemᶜ :=
    if α.2 then rightF (dirElemIdx S curve hpw α k) else leftF (dirElemIdx S curve hpw α k)
  let S_orient : Finset (ι × Bool) := S ×ˢ (Finset.univ : Finset Bool)
  let F_outer : Finset ((ι × Bool) × ℕ) :=
    (S_orient.biUnion fun α ↦ (Finset.range ((elemPts S curve hpw α.1).length -
      1)).image (α, ·)).filter
      fun f ↦ decide (dirRightF f.1 f.2 = F_out) = true
  have hF_mem : ∀ f : (ι × Bool) × ℕ, f ∈ F_outer ↔
      f.1.1 ∈ S ∧ f.2 + 1 < (elemPts S curve hpw f.1.1).length ∧ dirRightF f.1 f.2 = F_out := by
    intro ⟨⟨i, b⟩, k⟩
    simp only [F_outer, S_orient, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_univ, and_true, Finset.mem_image, Finset.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨i', b'⟩, hi', k', hk', heq⟩, hr⟩
      rcases Prod.mk.inj heq with ⟨hα', hk_eq⟩
      rcases Prod.mk.inj hα' with ⟨hi_eq, hb_eq⟩
      subst hi_eq; subst hb_eq; subst hk_eq
      have := elemPts_length_ge_two hpw hi'
      dsimp only at hk' ⊢
      exact ⟨hi', by omega, hr⟩
    · rintro ⟨hi, hk, hr⟩
      have := elemPts_length_ge_two hpw hi
      exact ⟨⟨(i, b), hi, k, by dsimp only; omega, rfl⟩, hr⟩
  have hex_reg_f : ∀ f ∈ F_outer, ∃ (t : ℝ) (v : ℂ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ v ≠ 0 ∧ HasDerivAt (dirCurve curve f.1).gamma v t ∧
      (let e := dirElemIdx S curve hpw f.1 f.2
       let a := elemA S curve hpw e; let b := elemB S curve hpw e
       if f.1.2 then t ∈ Set.Ioo a ((a + b) / 2) else 1 - t ∈ Set.Ioo ((a + b) / 2) b) ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0, (dirCurve curve f.1).gamma t +
        r • (-(Complex.I * v)) ∈ faceSet F_out) := by
    intro f hf
    obtain ⟨hi, hk, hRF⟩ := (hF_mem f).mp hf
    let e := dirElemIdx S curve hpw f.1 f.2
    have he : e ∈ G_elem := by
      rw [mem_elemG_iff]; cases hb : f.1.2 <;> simp [e, dirElemIdx, hb, hi] <;> omega
    have hv := elem_valid hpw he
    let a := elemA S curve hpw e; let b := elemB S curve hpw e
    have hab : a < b := hv.2.1
    have he1 : e.1 = f.1.1 := by cases hb : f.1.2 <;> simp [e, dirElemIdx, hb]
    have hreg_u : ∀ (u : ℝ) (v_orig : ℂ), u ∈ Set.Ioo a b → v_orig ≠ 0 →
        HasDerivAt (curve f.1.1).gamma v_orig u →
        ∀ᶠ r : ℝ in 𝓝[>] 0,
          (curve f.1.1).gamma u + r • (Complex.I * v_orig) ∈ faceSet (leftF e) ∧
          (curve f.1.1).gamma u - r • (Complex.I * v_orig) ∈ faceSet (rightF e) := by
      intro u v_orig hu hv_orig hd_u
      let s_e : ℝ := (u - a) / (b - a)
      have hs_e : s_e ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith [hu.1]) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith [hu.2])⟩
      have hd_e : HasDerivAt (eArc e).gamma ((b - a) • v_orig) s_e := by
        have heq_e : (eArc e).gamma = fun s' ↦ (curve f.1.1).gamma (AffineMap.lineMap a b s') := by
          ext s'; rw [elemArc_gamma hpw he, he1]
        have hlin : HasDerivAt (AffineMap.lineMap a b) (b - a) s_e := by
          have h1 : (AffineMap.lineMap a b : ℝ → ℝ) = fun x ↦ a + (b - a) * x := by
            ext x; simp only [AffineMap.lineMap_apply_ring']; ring
          rw [h1]; simpa using ((hasDerivAt_id s_e).const_mul (b - a)).const_add a
        have hval : AffineMap.lineMap a b s_e = u := by
          simp only [s_e, AffineMap.lineMap_apply_ring']; rw [div_mul_cancel₀ _ (by linarith)]; ring
        rw [heq_e]; exact (hval ▸ hd_u).scomp s_e hlin
      have hreg_e := hreg e he s_e hs_e ((b - a) • v_orig)
        (smul_ne_zero (by linarith) hv_orig) hd_e
      have htend : Tendsto (fun r : ℝ ↦ r / (b - a)) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        have hc : ContinuousAt (fun r : ℝ ↦ r / (b - a)) 0 := by fun_prop
        refine ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with r hr; exact div_pos hr (by linarith)
      filter_upwards [htend.eventually hreg_e] with r ⟨hL, hR⟩
      have hval_e : (eArc e).gamma s_e = (curve f.1.1).gamma u := by
        rw [elemArc_gamma hpw he, he1]; congr 1
        simp only [s_e, AffineMap.lineMap_apply_ring']; rw [div_mul_cancel₀ _ (by linarith)]; ring
      have hsmul : (r / (b - a)) • (Complex.I * ((b - a) • v_orig)) = r • (Complex.I * v_orig) := by
        rw [mul_smul_comm, smul_smul, div_mul_cancel₀ _ (by linarith)]
      rw [hval_e, hsmul] at hL hR
      exact ⟨hL, hR⟩
    cases hb : f.1.2
    · obtain ⟨u, v_orig, hu_oo, hv_orig, hd_u⟩ :=
        (curve f.1.1).exists_regular_pt_on_Ioo (by linarith [hv.1, hab])
          (by linarith : (a + b) / 2 < b) hv.2.2
      have hreg' := hreg_u u v_orig ⟨by linarith [hu_oo.1], hu_oo.2⟩ hv_orig hd_u
      have hleft_out : leftF e = F_out := by simpa [dirRightF, hb, e] using hRF
      rw [hleft_out] at hreg'
      refine ⟨1 - u, -v_orig, ⟨by linarith [hu_oo.2, hv.2.2], by linarith [hu_oo.1, hv.1]⟩,
        neg_ne_zero.mpr hv_orig, ?_, by simpa [hb, e, a, b] using hu_oo, ?_⟩
      · have hlin : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-1 : ℝ) (1 - u) := by
          have h := (hasDerivAt_const (1 - u) (1 : ℝ)).sub (hasDerivAt_id (1 - u))
          norm_num at h; exact h
        have hcomp := (show HasDerivAt (curve f.1.1).gamma v_orig (1 - (1 - u)) by
          simpa using hd_u).scomp (1 - u) hlin
        have heq : ((curve f.1.1).gamma ∘ fun x : ℝ ↦ (1 : ℝ) - x) =
          (dirCurve curve f.1).gamma := by
          ext x; simp [dirCurve, hb]
        simpa [heq, neg_one_smul] using hcomp
      · filter_upwards [hreg'] with r ⟨hL, _⟩
        simpa [dirCurve, hb, mul_neg, neg_neg] using hL
    · obtain ⟨u, v_orig, hu_oo, hv_orig, hd_u⟩ :=
        (curve f.1.1).exists_regular_pt_on_Ioo hv.1 (by linarith : a < (a + b) / 2)
          (by linarith [hv.2.2, hab])
      have hreg' := hreg_u u v_orig ⟨hu_oo.1, by linarith [hu_oo.2]⟩ hv_orig hd_u
      have hright_out : rightF e = F_out := by simpa [dirRightF, hb, e] using hRF
      rw [hright_out] at hreg'
      refine ⟨u, v_orig, ⟨by linarith [hu_oo.1, hv.1], by linarith [hu_oo.2, hv.2.2]⟩,
        hv_orig, by simpa [dirCurve, hb] using hd_u, by simpa [hb, e, a, b] using hu_oo, ?_⟩
      filter_upwards [hreg'] with r ⟨_, hR⟩
      simpa [dirCurve, hb, smul_neg, ← sub_eq_add_neg] using hR
  let N : ℕ := F_outer.card
  let eF : Fin N ≃ ↥F_outer :=
    ((Fintype.equivFin ↥F_outer).trans (finCongr (Fintype.card_coe F_outer))).symm
  let fOf (j : Fin N) : (ι × Bool) × ℕ := (eF j).1
  have hfOf_mem : ∀ j, fOf j ∈ F_outer := fun j ↦ (eF j).2
  have hfOf_inj : Function.Injective fOf := fun j₁ j₂ h ↦ eF.injective (Subtype.ext h)
  let tF (j : Fin N) : ℝ := Classical.choose (hex_reg_f (fOf j) (hfOf_mem j))
  let vF (j : Fin N) : ℂ :=
    Classical.choose (Classical.choose_spec (hex_reg_f (fOf j) (hfOf_mem j)))
  have hspecF (j : Fin N) :=
    Classical.choose_spec (Classical.choose_spec (hex_reg_f (fOf j) (hfOf_mem j)))
  let pF (j : Fin N) : ℂ := (dirCurve curve (fOf j).1).gamma (tF j)
  let νF (j : Fin N) : ℂ := -(Complex.I * vF j)
  have hpF_mem_K : ∀ j, pF j ∈ K := fun j ↦ by
    have hm := (hF_mem (fOf j)).mp (hfOf_mem j); have ht := (hspecF j).1
    refine mem_unionObjects_iff.mpr ⟨(fOf j).1.1, hm.1, ?_⟩
    cases hb : (fOf j).1.2
    · exact (curve _).toSet_eq ▸ ⟨1 - tF j, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        by simp [pF, dirCurve, hb]⟩
    · exact (curve _).toSet_eq ▸ ⟨tF j, ⟨ht.1.le, ht.2.le⟩, by simp [pF, dirCurve, hb]⟩
  have hpF_inj : Function.Injective pF := by
    intro j₁ j₂ heq; by_contra hne
    have hf_ne : fOf j₁ ≠ fOf j₂ := fun h ↦ hne (hfOf_inj h)
    let e₁ := dirElemIdx S curve hpw (fOf j₁).1 (fOf j₁).2
    let e₂ := dirElemIdx S curve hpw (fOf j₂).1 (fOf j₂).2
    have hm1 := (hF_mem (fOf j₁)).mp (hfOf_mem j₁)
    have hm2 := (hF_mem (fOf j₂)).mp (hfOf_mem j₂)
    have he₁ : e₁ ∈ G_elem := by
      rw [mem_elemG_iff]; cases hb : (fOf j₁).1.2 <;> simp [e₁, dirElemIdx, hb, hm1.1] <;> omega
    have he₂ : e₂ ∈ G_elem := by
      rw [mem_elemG_iff]; cases hb : (fOf j₂).1.2 <;> simp [e₂, dirElemIdx, hb, hm2.1] <;> omega
    have hpt_o : ∀ j, pF j ∈ (eArc (dirElemIdx S curve hpw (fOf j).1 (fOf j).2)).openInterior := by
      intro j; have hm := (hF_mem (fOf j)).mp (hfOf_mem j)
      have hej : dirElemIdx S curve hpw (fOf j).1 (fOf j).2 ∈ G_elem := by
        rw [mem_elemG_iff]; cases hb : (fOf j).1.2 <;> simp [dirElemIdx, hb, hm.1] <;> omega
      rw [elemArc_openInterior hpw hej]
      have hs' : let e := dirElemIdx S curve hpw (fOf j).1 (fOf j).2
          let a := elemA S curve hpw e; let b := elemB S curve hpw e
          if (fOf j).1.2 then tF j ∈ Set.Ioo a ((a + b) / 2)
          else 1 - tF j ∈ Set.Ioo ((a + b) / 2) b := (hspecF j).2.2.2.1
      cases hb : (fOf j).1.2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs'
        exact ⟨1 - tF j, ⟨by linarith [hs'.1, (elem_valid hpw hej).2.1], hs'.2⟩,
          by simp [pF, dirCurve, dirElemIdx, hb]⟩
      · simp only [hb, ↓reduceIte] at hs'
        exact ⟨tF j, ⟨hs'.1, by linarith [hs'.2, (elem_valid hpw hej).2.1]⟩,
          by simp [pF, dirCurve, dirElemIdx, hb]⟩
    by_cases he_eq : e₁ = e₂
    · have hi_eq : (fOf j₁).1.1 = (fOf j₂).1.1 := by
        have := congrArg Prod.fst he_eq
        cases hb1 : (fOf j₁).1.2 <;> cases hb2 : (fOf j₂).1.2 <;>
          simpa [e₁, e₂, dirElemIdx, hb1, hb2] using this
      have hb_ne : (fOf j₁).1.2 ≠ (fOf j₂).1.2 := fun hbeq ↦ hf_ne <| by
        have hk_eq : (fOf j₁).2 = (fOf j₂).2 := by
          have := congrArg Prod.snd he_eq
          have hm1' := hm1.2.1; have hm2' := hm2.2.1; rw [hi_eq] at hm1'
          cases hb : (fOf j₁).1.2
          · simp [e₁, e₂, dirElemIdx, hb, ← hbeq, hi_eq] at this; omega
          · simpa [e₁, e₂, dirElemIdx, hb, ← hbeq] using this
        exact Prod.ext (Prod.ext hi_eq hbeq) hk_eq
      have hs1 : let a := elemA S curve hpw e₁; let b := elemB S curve hpw e₁
          if (fOf j₁).1.2 then tF j₁ ∈ Set.Ioo a ((a + b) / 2)
          else 1 - tF j₁ ∈ Set.Ioo ((a + b) / 2) b := (hspecF j₁).2.2.2.1
      have hs2 : let a := elemA S curve hpw e₂; let b := elemB S curve hpw e₂
          if (fOf j₂).1.2 then tF j₂ ∈ Set.Ioo a ((a + b) / 2)
          else 1 - tF j₂ ∈ Set.Ioo ((a + b) / 2) b := (hspecF j₂).2.2.2.1
      have ht1 : tF j₁ ∈ Set.Ioo (0 : ℝ) 1 := (hspecF j₁).1
      have ht2 : tF j₂ ∈ Set.Ioo (0 : ℝ) 1 := (hspecF j₂).1
      cases hb1 : (fOf j₁).1.2 <;> cases hb2 : (fOf j₂).1.2
      · exact hb_ne (hb1.trans hb2.symm)
      · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hs1; simp only [hb2, ↓reduceIte] at hs2
        have hteq : 1 - tF j₁ = tF j₂ :=
          (curve (fOf j₁).1.1).inj ⟨by linarith [ht1.2], by linarith [ht1.1]⟩
            ⟨ht2.1.le, ht2.2.le⟩ (by simpa [pF, dirCurve, hb1, hb2, hi_eq] using heq)
        rw [he_eq] at hs1; linarith [hs1.1, hs2.2]
      · simp only [hb1, ↓reduceIte] at hs1; simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hs2
        have hteq : tF j₁ = 1 - tF j₂ :=
          (curve (fOf j₁).1.1).inj ⟨ht1.1.le, ht1.2.le⟩
            ⟨by linarith [ht2.2], by linarith [ht2.1]⟩
            (by simpa [pF, dirCurve, hb1, hb2, hi_eq] using heq)
        rw [he_eq] at hs1; linarith [hs1.2, hs2.1]
      · exact hb_ne (hb1.trans hb2.symm)
    · exact Set.disjoint_left.mp (isArcArrangement_iff.mp harr e₁ he₁ e₂ he₂ he_eq)
        (hpt_o j₁) ((eArc e₂).openInterior_subset_toSet (heq ▸ hpt_o j₂))
  obtain ⟨z₀, hz₀⟩ := nonempty_compl_filledHull hK_comp.isBounded
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.isOpen_iff.mp hK_comp.isClosed.isClosed_filledHull.isOpen_compl z₀ hz₀
  let ε : ℝ := r₀ / 2
  have hε_pos : 0 < ε := half_pos hr₀_pos
  have hcb_sub : Metric.closedBall z₀ ε ⊆ (TauCeti.filledHull K)ᶜ :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  have hex_hF : ∃ hF : Fin N → ℝ,
      (∀ j, 0 < hF j) ∧
      (∀ j, ∀ r ∈ Set.Ioc (0 : ℝ) (hF j),
        pF j + r • νF j ∈ (TauCeti.filledHull K)ᶜ \ Metric.closedBall z₀ ε) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        Disjoint (segment ℝ (pF j₁) (pF j₁ + hF j₁ • νF j₁))
          (segment ℝ (pF j₂) (pF j₂ + hF j₂ • νF j₂))) := by
    have hex_h0 : ∀ j : Fin N, ∃ h0 > 0,
        ∀ r ∈ Set.Ioc (0 : ℝ) h0, pF j + r • νF j ∈ (TauCeti.filledHull K)ᶜ := by
      intro j
      have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, pF j + r • νF j ∈ faceSet F_out := (hspecF j).2.2.2.2
      rw [faceSet_outerFace K_elem hK_eq_comp, helemArc_union] at hev
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
      refine ⟨δ / 2, half_pos hδ_pos, fun r hr ↦ hδ_sub ⟨?_, hr.1⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]; linarith [hr.2]
    let h0 (j : Fin N) : ℝ := Classical.choose (hex_h0 j)
    have hh0_pos : ∀ j, 0 < h0 j := fun j ↦ (Classical.choose_spec (hex_h0 j)).1
    have hh0_in : ∀ j, ∀ r ∈ Set.Ioc (0 : ℝ) (h0 j),
        pF j + r • νF j ∈ (TauCeti.filledHull K)ᶜ := fun j ↦ (Classical.choose_spec (hex_h0 j)).2
    have hex_rad : ∃ ρ > 0,
        (∀ j : Fin N, ε + ρ < dist (pF j) z₀) ∧
        (∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → 2 * ρ < dist (pF j₁) (pF j₂)) := by
      let S_dists : Finset ℝ :=
        (Finset.univ.image fun j : Fin N ↦ dist (pF j) z₀ - ε) ∪
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).image
          fun p ↦ dist (pF p.1) (pF p.2) / 2
      have hall_pos : ∀ d ∈ S_dists, 0 < d := by
        intro d hd
        rcases Finset.mem_union.mp hd with h1 | h2
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
          have hnot_cb : pF j ∉ Metric.closedBall z₀ ε := fun h ↦
            hcb_sub h (subset_filledHull (hpF_mem_K j))
          rw [Metric.mem_closedBall, not_le] at hnot_cb; linarith
        · obtain ⟨⟨j₁, j₂⟩, hp, rfl⟩ := Finset.mem_image.mp h2
          exact half_pos (dist_pos.mpr fun h ↦ (Finset.mem_filter.mp hp).2 (hpF_inj h))
      by_cases hne : S_dists.Nonempty
      · let dmin := S_dists.min' hne
        have hdmin_pos : 0 < dmin := hall_pos dmin (Finset.min'_mem S_dists hne)
        refine ⟨dmin / 2, half_pos hdmin_pos, fun j ↦ ?_, fun j₁ j₂ hne' ↦ ?_⟩
        · have := Finset.min'_le S_dists _
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))); linarith
        · have := Finset.min'_le S_dists _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ ((Finset.mem_filter (a := (j₁, j₂))).mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j₁, Finset.mem_univ j₂⟩, hne'⟩)))
          linarith
      · refine ⟨1, zero_lt_one, fun j ↦ ?_, fun j₁ j₂ hne' ↦ ?_⟩
        · exact (hne ⟨_, Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩).elim
        · exact (hne ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _
            ((Finset.mem_filter (a := (j₁, j₂))).mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j₁, Finset.mem_univ j₂⟩, hne'⟩))⟩).elim
    obtain ⟨ρ, hρ_pos, hρ_z₀, hρ_pw⟩ := hex_rad
    have hν_pos : ∀ j, 0 < ‖νF j‖ := fun j ↦
      norm_pos_iff.mpr (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (hspecF j).2.1))
    let hF (j : Fin N) : ℝ := min (h0 j) (ρ / (2 * ‖νF j‖))
    have hhF_pos' : ∀ j, 0 < hF j := fun j ↦
      lt_min (hh0_pos j) (div_pos hρ_pos (mul_pos zero_lt_two (hν_pos j)))
    refine ⟨hF, hhF_pos', fun j r hr ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
    · have hr_norm : r * ‖νF j‖ ≤ ρ / 2 := by
        have h1 := mul_le_mul_of_nonneg_right (hr.2.trans (min_le_right _ _)) (hν_pos j).le
        have hne' : ‖νF j‖ ≠ 0 := (hν_pos j).ne'
        have h3 : ρ / (2 * ‖νF j‖) * ‖νF j‖ = ρ / 2 := by field_simp [hne']
        linarith
      refine ⟨hh0_in j r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩, fun hcb ↦ ?_⟩
      have hd1 := dist_triangle (pF j) (pF j + r • νF j) z₀
      have hd2 : dist (pF j) (pF j + r • νF j) = r * ‖νF j‖ := by
        rw [dist_eq_norm, show pF j - (pF j + r • νF j) = -(r • νF j) by ring,
          norm_neg, norm_smul, Real.norm_of_nonneg hr.1.le]
      have hd3 : dist (pF j + r • νF j) z₀ ≤ ε := Metric.mem_closedBall.mp hcb
      linarith [hρ_z₀ j]
    · rw [Set.disjoint_left]; intro z hz1 hz2
      have hdist_seg : ∀ j, z ∈ segment ℝ (pF j) (pF j + hF j • νF j) → dist z (pF j) < ρ := by
        intro j hz; rw [segment_eq_image'] at hz; obtain ⟨s', hs', rfl⟩ := hz; dsimp only
        rw [dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul,
          Real.norm_of_nonneg hs'.1, Real.norm_of_nonneg (hhF_pos' j).le]
        have h1 : hF j * ‖νF j‖ ≤ ρ / 2 := by
          have hle := mul_le_mul_of_nonneg_right
            (min_le_right (h0 j) (ρ / (2 * ‖νF j‖))) (hν_pos j).le
          have hne' : ‖νF j‖ ≠ 0 := (hν_pos j).ne'
          have h3 : ρ / (2 * ‖νF j‖) * ‖νF j‖ = ρ / 2 := by field_simp [hne']
          linarith
        nlinarith [hs'.1, hs'.2, h1, hρ_pos, mul_nonneg (hhF_pos' j).le (hν_pos j).le]
      have := dist_triangle (pF j₁) z (pF j₂); rw [dist_comm (pF j₁) z] at this
      linarith [hdist_seg j₁ hz1, hdist_seg j₂ hz2, hρ_pw j₁ j₂ hne]
  obtain ⟨hF, hhF_pos, hhF_in, hhF_disj⟩ := hex_hF
  obtain ⟨θF, πF, δF, hθ_mem, hθ_inj, hδ_spec, hπ0, hπ1, hπ_oo, hπ_tip, hπ_disj⟩ :=
    exists_disjoint_feelers_with_normal_tips hK_comp hε_pos hcb_sub pF νF hF hpF_mem_K
      (fun j ↦ neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (hspecF j).2.1))
      hhF_pos hhF_in hhF_disj
  let φF (j : Fin N) : ℝ := if θF j = 0 then 0 else 2 * Real.pi - θF j
  have hφ_inj : Function.Injective φF := by
    intro j₁ j₂ heq; dsimp only [φF] at heq; split_ifs at heq with h1 h2
    · exact hθ_inj (h1.trans h2.symm)
    · linarith [(hθ_mem j₂).2]
    · linarith [(hθ_mem j₁).2]
    · exact hθ_inj (by linarith)
  have : Std.Antisymm (fun a b : Fin N ↦ φF a ≤ φF b) :=
    ⟨fun _ _ h1 h2 ↦ hφ_inj (le_antisymm h1 h2)⟩
  have : Std.Total (fun a b : Fin N ↦ φF a ≤ φF b) := ⟨fun a b ↦ le_total (φF a) (φF b)⟩
  have : IsTrans (Fin N) (fun a b ↦ φF a ≤ φF b) := ⟨fun _ _ _ ↦ le_trans⟩
  let sortedList : List (Fin N) := (Finset.univ : Finset (Fin N)).sort (fun a b ↦ φF a ≤ φF b)
  have hsort_len : sortedList.length = N := by
    dsimp only [sortedList]
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_fin]
  let ord (r : Fin N) : Fin N := sortedList[r.1]'(by rw [hsort_len]; exact r.2)
  have hord_bij : Function.Bijective ord := by
    have hinj : Function.Injective ord := fun a b h ↦
      Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h)
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  let eOrd : Fin N ≃ Fin N := Equiv.ofBijective ord hord_bij
  have hφ_ord_inc : ∀ a b : Fin N, a.1 < b.1 → φF (eOrd a) < φF (eOrd b) := by
    intro a b hab
    have hle : φF (eOrd a) ≤ φF (eOrd b) :=
      List.pairwise_iff_getElem.mp (Finset.pairwise_sort (Finset.univ : Finset (Fin N))
        (fun x y ↦ φF x ≤ φF y)) a.1 b.1 (by rw [hsort_len]; exact a.2)
        (by rw [hsort_len]; exact b.2) hab
    exact lt_of_le_of_ne hle fun h ↦ hab.ne (congrArg Fin.val (eOrd.injective (hφ_inj h)))
  exact ⟨⟨leftF, rightF, hreg, hdiv_elem, hwind_elem, z₀, r₀, hr₀_pos, hr₀_sub, N, fOf,
    hfOf_inj, fun j ↦ (hF_mem (fOf j)).mp (hfOf_mem j),
    fun α k hi hk hrf ↦ ⟨eF.symm ⟨(α, k), (hF_mem _).mpr ⟨hi, hk, hrf⟩⟩, by simp [fOf]⟩,
    tF, vF, fun j ↦ (hspecF j).1, fun j ↦ (hspecF j).2.1, fun j ↦ (hspecF j).2.2.1,
    fun j ↦ (hspecF j).2.2.2.1, θF, πF, δF, hθ_mem, hθ_inj, fun j ↦ (hδ_spec j).1,
    hπ0, hπ1, hπ_oo, hπ_tip, hπ_disj, eOrd, hφ_ord_inc⟩⟩

end OuterFaceFeelers

end Papers.arxiv_2402_17322
