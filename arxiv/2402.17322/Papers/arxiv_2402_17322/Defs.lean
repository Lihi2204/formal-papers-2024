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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Path
public import TauCeti.Analysis.Normed.Module.FilledHull
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
public import TauCeti.Topology.Compactification.OnePoint.FilledHull

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Topology.ConnectedComponents

/-!
# Core Definitions for Enclosing Points with Geometric Objects

This module defines the planar point-enclosure problem `Enclosing-All-Points` from Section 1 and
Section 2 of Chan, He, and Xue, *Enclosing Points with Geometric Objects* (`arXiv:2402.17322`),
together with canonical geometric carriers on the Euclidean plane `ℂ`:

- `IsEnclosed`: a point `x ∈ ℂ` lies in a bounded connected component of `ℂ \ K`, modeled via
  `TauCeti.filledHull K \ K` and proved equivalent both to boundedness of `connectedComponentIn`
  and to separation of `x` from `∞` in `OnePoint ℂ`.
- `unionObjects`, `EnclosesAll`, and `enclosingOpt`: feasibility and optimal subset cardinality for
  enclosing a finite point set `X ⊆ ℂ` using obstacles from a finite collection `𝒪`.
- `ClosedSegment`, `ClosedDisk`, `PlanarCurve`, `PairwiseInterBound`, and `FatPseudoDiskFamily`:
  genuine geometric obstacle carriers in `ℂ` (line segments, closed Euclidean disks, injective
  absolutely continuous Jordan arcs with bounded pairwise intersections, and similarly-sized convex
  fat pseudo-disks).

## Source correspondence

- `main.tex:135-137`, `main.tex:159-169` (`Enclosing-All-Points`): `IsEnclosed`, `EnclosesAll`,
  `enclosingOpt`, `isEnclosed_iff_isBounded_connectedComponentIn`,
  `isEnclosed_iff_forall_path_onePoint`.
- `main.tex:248-263` (Preliminaries — curves and union complexity): `PlanarCurve`,
  `PairwiseInterBound`.
- `main.tex:290`, `main.tex:481-483`, `main.tex:553`: `ClosedSegment`, `FatPseudoDiskFamily`,
  `ClosedDisk`.
-/

public section

namespace Papers.arxiv_2402_17322

open Bornology Complex Metric Set Topology
open scoped OnePoint

/-! ### Planar enclosure and the Enclosing-All-Points optimization problem -/

section Enclosure

/-- A point `x ∈ ℂ` is **enclosed** by an obstacle set `K ⊆ ℂ` if `x` lies in a bounded connected
component of `ℂ \ K`, i.e., `x ∈ TauCeti.filledHull K \ K`. -/
def IsEnclosed (K : Set ℂ) (x : ℂ) : Prop :=
  x ∈ TauCeti.filledHull K \ K

/-- Direct filled-hull characterization of `IsEnclosed`. -/
theorem isEnclosed_iff_mem_filledHull (K : Set ℂ) (x : ℂ) :
    IsEnclosed K x ↔ x ∈ TauCeti.filledHull K ∧ x ∉ K := by
  rfl

/-- Membership characterization of `IsEnclosed` in terms of `connectedComponentIn`. -/
theorem isEnclosed_iff_isBounded_connectedComponentIn (K : Set ℂ) (x : ℂ) :
    IsEnclosed K x ↔ IsBounded (connectedComponentIn Kᶜ x) ∧ x ∉ K := by
  simp [IsEnclosed, TauCeti.mem_filledHull_iff]

/-- No point is enclosed by the empty obstacle set. -/
@[simp]
theorem not_isEnclosed_empty (x : ℂ) : ¬ IsEnclosed (∅ : Set ℂ) x := by
  rw [IsEnclosed, TauCeti.filledHull_empty]
  simp

/-- Enclosing is monotone under adding obstacles that avoid `x`. -/
theorem IsEnclosed.mono {K₁ K₂ : Set ℂ} {x : ℂ} (hsub : K₁ ⊆ K₂) (hx : x ∉ K₂)
    (h : IsEnclosed K₁ x) : IsEnclosed K₂ x :=
  ⟨TauCeti.filledHull_mono hsub h.1, hx⟩

/-- Every point enclosed by `K` lies in `TauCeti.filledHull K`. -/
theorem IsEnclosed.mem_filledHull {K : Set ℂ} {x : ℂ} (h : IsEnclosed K x) :
    x ∈ TauCeti.filledHull K :=
  h.1

/-- Every point enclosed by `K` lies outside `K`. -/
theorem IsEnclosed.notMem {K : Set ℂ} {x : ℂ} (h : IsEnclosed K x) : x ∉ K :=
  h.2

private noncomputable def positiveRayToInfty (R' : ℝ) : Path ((R' : ℂ) : OnePoint ℂ) ∞ where
  toFun t :=
    if (t : ℝ) = 1 then ∞
    else (((R' + (t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ) : OnePoint ℂ)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) = 1
    · have hval :
          (if (t : ℝ) = 1 then (∞ : OnePoint ℂ)
            else (((R' + (t : ℝ) / (1 - (t : ℝ)) : ℝ) : ℂ) : OnePoint ℂ)) = ∞ :=
        ite_eq_left ht
      rw [ContinuousAt, hval, _root_.tendsto_nhds]
      intro U hU hinfU
      have hcomp : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' U)ᶜ :=
        (OnePoint.isOpen_iff_of_mem hinfU).mp hU |>.2
      obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
      set B : ℝ := max (|R'| + max M 0 + 1) 1
      set δ : ℝ := 1 / (2 * B)
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hδ_pos : 0 < δ := by positivity
      have hδ_le_half : δ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [le_max_right (|R'| + max M 0 + 1) 1]
      have hnhds : {u : unitInterval | 1 - δ < (u : ℝ)} ∈ 𝓝 t :=
        (isOpen_lt continuous_const continuous_subtype_val).mem_nhds
          (show 1 - δ < (t : ℝ) by linarith)
      filter_upwards [hnhds] with u hu
      change (if (u : ℝ) = 1 then (∞ : OnePoint ℂ) else _) ∈ U
      by_cases hu1 : (u : ℝ) = 1
      · rw [ite_eq_left hu1]
        exact hinfU
      · rw [ite_eq_right hu1]
        by_contra hnotU
        have hmem_c : ((R' + (u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ) ∈
            (((↑) : ℂ → OnePoint ℂ) ⁻¹' U)ᶜ := hnotU
        have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu1
        have h1mu_pos : 0 < 1 - (u : ℝ) := sub_pos.mpr hu_lt
        have hu_ge_half : (1 : ℝ) / 2 ≤ (u : ℝ) := by
          linarith [show 1 - δ < (u : ℝ) from hu]
        have h1mu_lt : 1 - (u : ℝ) < δ := by
          linarith [show 1 - δ < (u : ℝ) from hu]
        have hB_lt_div : B < (u : ℝ) / (1 - (u : ℝ)) := by
          rw [lt_div_iff₀ h1mu_pos]
          have hBδ : B * δ = 1 / 2 := by
            simp only [δ]
            field_simp [hB_pos.ne']
          have hmul : B * (1 - (u : ℝ)) < B * δ :=
            mul_lt_mul_of_pos_left h1mu_lt hB_pos
          linarith
        have hM_lt : M < R' + (u : ℝ) / (1 - (u : ℝ)) := by
          have hB_ge : |R'| + max M 0 + 1 ≤ B := le_max_left _ _
          have hR'_abs : -|R'| ≤ R' := neg_abs_le R'
          have hM_le : M ≤ max M 0 := le_max_left _ _
          linarith
        have hnonneg : 0 ≤ R' + (u : ℝ) / (1 - (u : ℝ)) := by
          have hB_ge : |R'| + max M 0 + 1 ≤ B := le_max_left _ _
          have hR'_abs : -|R'| ≤ R' := neg_abs_le R'
          have h0_le : 0 ≤ max M 0 := le_max_right _ _
          linarith
        have hdist : dist ((R' + (u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ) 0 ≤ M :=
          mem_closedBall.mp (hM hmem_c)
        rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hnonneg] at hdist
        linarith
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht
      have hnhds : {u : unitInterval | (u : ℝ) < 1} ∈ 𝓝 t :=
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds ht_lt
      let f : unitInterval → OnePoint ℂ :=
        fun u ↦ (((R' + (u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ) : OnePoint ℂ)
      have hf_cont : ContinuousAt f t := by
        have hdenom : (1 : ℝ) - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_comm.mp ht)
        have hreal : ContinuousAt (fun u : unitInterval ↦ R' + (u : ℝ) / (1 - (u : ℝ))) t :=
          continuousAt_const.add
            (continuous_subtype_val.continuousAt.div
              (continuousAt_const.sub continuous_subtype_val.continuousAt) hdenom)
        exact OnePoint.continuous_coe.continuousAt.comp
          (Complex.continuous_ofReal.continuousAt.comp hreal)
      refine hf_cont.congr ?_
      filter_upwards [hnhds] with u hu
      exact (ite_eq_right (ne_of_lt hu)).symm
  source' := by simp
  target' := by simp

/-- For a compact obstacle set `K` avoiding `x`, `x` is enclosed by `K` if and only if every
continuous curve in the one-point compactification `OnePoint ℂ` from `x` to `∞` intersects `K`. -/
theorem isEnclosed_iff_forall_path_onePoint {K : Set ℂ} (hK : IsCompact K) {x : ℂ}
    (hx : x ∉ K) :
    IsEnclosed K x ↔
      ∀ p : Path (x : OnePoint ℂ) ∞, ∃ t : unitInterval, p t ∈ ((↑) : ℂ → OnePoint ℂ) '' K := by
  constructor
  · intro hencl p
    by_contra hmiss
    push Not at hmiss
    have hjoin : JoinedIn (((↑) : ℂ → OnePoint ℂ) '' K)ᶜ (x : OnePoint ℂ) ∞ :=
      ⟨p, fun t ↦ hmiss t⟩
    have hinf : (∞ : OnePoint ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) '' connectedComponentIn Kᶜ x := by
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    exact TauCeti.not_joinedIn_compl_image_coe hK.isClosed hencl hinf hjoin
  · intro hblock
    by_contra hnot
    have hx_not_hull : x ∉ TauCeti.filledHull K := fun hh ↦ hnot ⟨hh, hx⟩
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      exact Cardinal.one_lt_two
    obtain ⟨R, hR⟩ := (TauCeti.isBounded_filledHull.mpr hK.isBounded).subset_closedBall (0 : ℂ)
    set R' : ℝ := max R 0 + 1
    have hR'_pos : 0 < R' := by positivity
    have hR_lt : R < R' := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hfar_not_hull : ((R' : ℂ)) ∉ TauCeti.filledHull K := fun hmem ↦ by
      have hd : dist (R' : ℂ) 0 ≤ R := mem_closedBall.mp (hR hmem)
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR'_pos.le] at hd
      linarith
    have hopen : IsOpen (TauCeti.filledHull K)ᶜ :=
      hK.isClosed.isClosed_filledHull.isOpen_compl
    have hconn : IsConnected (TauCeti.filledHull K)ᶜ :=
      TauCeti.isConnected_compl_filledHull hrank hK.isBounded
    have hpath : IsPathConnected (TauCeti.filledHull K)ᶜ :=
      hopen.isConnected_iff_isPathConnected.mp hconn
    obtain ⟨p₁, hp₁⟩ := hpath.joinedIn x hx_not_hull (R' : ℂ) hfar_not_hull
    let p₁' : Path (x : OnePoint ℂ) ((R' : ℂ) : OnePoint ℂ) :=
      p₁.map OnePoint.continuous_coe
    let p : Path (x : OnePoint ℂ) ∞ := p₁'.trans (positiveRayToInfty R')
    obtain ⟨t, ht⟩ := hblock p
    have hmem_range : p t ∈ Set.range p₁' ∪ Set.range (positiveRayToInfty R') := by
      rw [← Path.trans_range]
      exact ⟨t, rfl⟩
    rcases hmem_range with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu] at ht
      obtain ⟨z, hzK, hzeq⟩ := ht
      have hp1z : p₁ u = z := (OnePoint.coe_eq_coe.mp hzeq).symm
      exact hp₁ u (hp1z ▸ TauCeti.subset_filledHull hzK)
    · rw [← hu] at ht
      obtain ⟨z, hzK, hzeq⟩ := ht
      by_cases hu1 : (u : ℝ) = 1
      · have hray1 : positiveRayToInfty R' u = ∞ := by
          change (if (u : ℝ) = 1 then (∞ : OnePoint ℂ) else _) = ∞
          exact ite_eq_left hu1
        rw [hray1] at hzeq
        exact OnePoint.coe_ne_infty z hzeq
      · have hray_u : positiveRayToInfty R' u =
            (((R' + (u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ) : OnePoint ℂ) := by
          change (if (u : ℝ) = 1 then (∞ : OnePoint ℂ) else _) = _
          exact ite_eq_right hu1
        rw [hray_u] at hzeq
        have hz_eq : z = ((R' + (u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ) :=
          OnePoint.coe_eq_coe.mp hzeq
        have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu1
        have hdiv_nonneg : 0 ≤ (u : ℝ) / (1 - (u : ℝ)) :=
          div_nonneg u.2.1 (sub_pos.mpr hu_lt).le
        have hd : dist z 0 ≤ R := mem_closedBall.mp (hR (TauCeti.subset_filledHull hzK))
        rw [hz_eq, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)] at hd
        linarith

/-- Union of a finite family of planar obstacles. -/
def unionObjects {ι : Type*} (obj : ι → Set ℂ) (S : Finset ι) : Set ℂ :=
  ⋃ i ∈ S, obj i

/-- Membership in `unionObjects`. -/
@[simp]
theorem mem_unionObjects_iff {ι : Type*} {obj : ι → Set ℂ} {S : Finset ι} {z : ℂ} :
    z ∈ unionObjects obj S ↔ ∃ i ∈ S, z ∈ obj i := by
  simp [unionObjects]

/-- Monotonicity of `unionObjects` in the obstacle subset. -/
theorem unionObjects_mono {ι : Type*} {obj : ι → Set ℂ} {S₁ S₂ : Finset ι} (h : S₁ ⊆ S₂) :
    unionObjects obj S₁ ⊆ unionObjects obj S₂ := by
  intro z hz
  obtain ⟨i, hi, hzi⟩ := mem_unionObjects_iff.mp hz
  exact mem_unionObjects_iff.mpr ⟨i, h hi, hzi⟩

/-- The union of no obstacles is empty. -/
@[simp]
theorem unionObjects_empty {ι : Type*} (obj : ι → Set ℂ) :
    unionObjects obj ∅ = ∅ := by
  simp [unionObjects]

/-- A finite union of compact obstacles is compact. -/
theorem isCompact_unionObjects {ι : Type*} {obj : ι → Set ℂ} {S : Finset ι}
    (hc : ∀ i ∈ S, IsCompact (obj i)) : IsCompact (unionObjects obj S) :=
  S.isCompact_biUnion hc

/-- A subset `S` of obstacles **encloses all** points in `X` if every `x ∈ X` is enclosed by
`unionObjects obj S`. -/
def EnclosesAll {ι : Type*} (X : Finset ℂ) (obj : ι → Set ℂ) (S : Finset ι) : Prop :=
  ∀ x ∈ X, IsEnclosed (unionObjects obj S) x

/-- Pointwise characterization of `EnclosesAll`. -/
theorem enclosesAll_iff {ι : Type*} {X : Finset ℂ} {obj : ι → Set ℂ} {S : Finset ι} :
    EnclosesAll X obj S ↔ ∀ x ∈ X, IsEnclosed (unionObjects obj S) x := by
  rfl

/-- Enclosing all points is monotone under adding obstacles disjoint from `X`. -/
theorem EnclosesAll.mono {ι : Type*} {X : Finset ℂ} {obj : ι → Set ℂ} {S₁ S₂ : Finset ι}
    (hsub : S₁ ⊆ S₂) (hdisj : ∀ x ∈ X, x ∉ unionObjects obj S₂)
    (h : EnclosesAll X obj S₁) : EnclosesAll X obj S₂ :=
  fun x hx ↦ (h x hx).mono (unionObjects_mono hsub) (hdisj x hx)

/-- The optimal (minimum) cardinality of a subset `S ⊆ 𝒪` enclosing all points in `X` (or `0` when
no feasible subset exists). -/
noncomputable def enclosingOpt {ι : Type*} (X : Finset ℂ) (obj : ι → Set ℂ) (𝒪 : Finset ι) : ℕ :=
  sInf {k : ℕ | ∃ S ⊆ 𝒪, EnclosesAll X obj S ∧ S.card = k}

/-- Infimum characterization of `enclosingOpt`. -/
theorem enclosingOpt_eq_sInf {ι : Type*} (X : Finset ℂ) (obj : ι → Set ℂ) (𝒪 : Finset ι) :
    enclosingOpt X obj 𝒪 = sInf {k : ℕ | ∃ S ⊆ 𝒪, EnclosesAll X obj S ∧ S.card = k} := by
  rfl

/-- Every feasible subset `S ⊆ 𝒪` has cardinality at least `enclosingOpt X obj 𝒪`. -/
theorem enclosingOpt_le_card {ι : Type*} {X : Finset ℂ} {obj : ι → Set ℂ} {𝒪 S : Finset ι}
    (hsub : S ⊆ 𝒪) (hencl : EnclosesAll X obj S) :
    enclosingOpt X obj 𝒪 ≤ S.card :=
  Nat.sInf_le ⟨S, hsub, hencl, rfl⟩

/-- Whenever a feasible enclosing subset of `𝒪` exists, there is an optimal subset `S* ⊆ 𝒪`
enclosing all points in `X` with `S*.card = enclosingOpt X obj 𝒪`. -/
theorem exists_enclosingOpt_witness {ι : Type*} {X : Finset ℂ} {obj : ι → Set ℂ} {𝒪 : Finset ι}
    (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X obj S) :
    ∃ S ⊆ 𝒪, EnclosesAll X obj S ∧ S.card = enclosingOpt X obj 𝒪 := by
  obtain ⟨S₀, hS₀sub, hS₀encl⟩ := hfeas
  exact Nat.sInf_mem (s := {k : ℕ | ∃ S ⊆ 𝒪, EnclosesAll X obj S ∧ S.card = k})
    ⟨S₀.card, S₀, hS₀sub, hS₀encl, rfl⟩

/-- When `X` is nonempty, every feasible enclosing subset is nonempty, so `1 ≤ enclosingOpt`. -/
theorem one_le_enclosingOpt_of_nonempty {ι : Type*} {X : Finset ℂ} {obj : ι → Set ℂ}
    {𝒪 : Finset ι} (hX : X.Nonempty) (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X obj S) :
    1 ≤ enclosingOpt X obj 𝒪 := by
  obtain ⟨S, -, hSencl, hScard⟩ := exists_enclosingOpt_witness hfeas
  rw [← hScard]
  by_contra hzero
  have hSempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨x, hx⟩ := hX
  have hxenc := hSencl x hx
  rw [hSempty] at hxenc
  have hempty : unionObjects obj (∅ : Finset ι) = ∅ := by simp [unionObjects]
  rw [hempty] at hxenc
  exact not_isEnclosed_empty x hxenc

end Enclosure

/-! ### Geometric obstacle carriers in `ℂ` -/

section GeometricCarriers

/-- A non-degenerate closed line segment in `ℂ` between distinct endpoints `p` and `q`. -/
@[ext]
structure ClosedSegment where
  /-- First endpoint of the segment. -/
  p : ℂ
  /-- Second endpoint of the segment. -/
  q : ℂ
  /-- The segment is non-degenerate. -/
  ne : p ≠ q

namespace ClosedSegment

/-- The underlying point set `segment ℝ s.p s.q ⊆ ℂ`. -/
noncomputable def toSet (s : ClosedSegment) : Set ℂ :=
  segment ℝ s.p s.q

/-- Definitional characterization of `ClosedSegment.toSet`. -/
theorem toSet_eq (s : ClosedSegment) : s.toSet = segment ℝ s.p s.q := by
  rfl

/-- Linear parametrization `[0, 1] → ℂ` of a closed line segment. -/
noncomputable def toCurve (s : ClosedSegment) (t : ℝ) : ℂ :=
  s.p + t • (s.q - s.p)

/-- Evaluation formula for `ClosedSegment.toCurve`. -/
theorem toCurve_apply (s : ClosedSegment) (t : ℝ) : s.toCurve t = s.p + t • (s.q - s.p) := by
  rfl

/-- The image of `[0, 1]` under `toCurve` equals `toSet`. -/
theorem image_toCurve_Icc (s : ClosedSegment) :
    s.toCurve '' Icc (0 : ℝ) 1 = s.toSet := by
  rw [toSet, segment_eq_image']
  ext z
  simp [toCurve]

/-- Every closed line segment is compact. -/
theorem isCompact_toSet (s : ClosedSegment) : IsCompact s.toSet := by
  rw [← s.image_toCurve_Icc]
  have hcont : Continuous s.toCurve := by
    change Continuous (fun t : ℝ ↦ s.p + t • (s.q - s.p))
    fun_prop
  exact isCompact_Icc.image hcont

/-- Every closed line segment is convex. -/
theorem convex_toSet (s : ClosedSegment) : Convex ℝ s.toSet :=
  convex_segment s.p s.q

/-- Every closed line segment is connected. -/
theorem isConnected_toSet (s : ClosedSegment) : IsConnected s.toSet :=
  s.convex_toSet.isConnected ⟨s.p, left_mem_segment ℝ s.p s.q⟩

/-- `toCurve` is injective on `ℝ`. -/
theorem injective_toCurve (s : ClosedSegment) : Function.Injective s.toCurve := by
  intro t₁ t₂ h
  have h1 : t₁ • (s.q - s.p) = t₂ • (s.q - s.p) := add_left_cancel h
  have hdiff : (t₁ - t₂) • (s.q - s.p) = 0 := by
    rw [sub_smul, h1, sub_self]
  have hne : s.q - s.p ≠ 0 := sub_ne_zero.mpr s.ne.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne)

/-- `toCurve` is absolutely continuous on `[0, 1]`. -/
theorem ac_toCurve (s : ClosedSegment) : AbsolutelyContinuousOnInterval s.toCurve 0 1 := by
  have hcd : ContDiffOn ℝ 1 s.toCurve (uIcc 0 1) := by
    change ContDiffOn ℝ 1 (fun t : ℝ ↦ s.p + t • (s.q - s.p)) (uIcc 0 1)
    fun_prop
  exact hcd.absolutelyContinuousOnInterval

end ClosedSegment

/-- A closed Euclidean disk in `ℂ` of positive radius. -/
@[ext]
structure ClosedDisk where
  /-- Center of the disk. -/
  center : ℂ
  /-- Positive radius of the disk. -/
  radius : ℝ
  /-- Strict positivity of the radius. -/
  radius_pos : 0 < radius

namespace ClosedDisk

/-- The underlying closed ball `Metric.closedBall d.center d.radius ⊆ ℂ`. -/
noncomputable def toSet (d : ClosedDisk) : Set ℂ :=
  Metric.closedBall d.center d.radius

/-- Definitional characterization of `ClosedDisk.toSet`. -/
theorem toSet_eq (d : ClosedDisk) : d.toSet = Metric.closedBall d.center d.radius := by
  rfl

/-- Every closed disk is compact. -/
theorem isCompact_toSet (d : ClosedDisk) : IsCompact d.toSet :=
  isCompact_closedBall d.center d.radius

/-- Every closed disk is convex. -/
theorem convex_toSet (d : ClosedDisk) : Convex ℝ d.toSet :=
  convex_closedBall d.center d.radius

/-- Every closed disk is connected. -/
theorem isConnected_toSet (d : ClosedDisk) : IsConnected d.toSet :=
  d.convex_toSet.isConnected ⟨d.center, mem_closedBall_self d.radius_pos.le⟩

end ClosedDisk

/-- A simple rectifiable (absolutely continuous) Jordan arc in `ℂ` parametrized on `[0, 1]`. -/
structure PlanarCurve where
  /-- Parametrization `ℝ → ℂ` (used on `[0, 1]`). -/
  gamma : ℝ → ℂ
  /-- Absolute continuity on `[0, 1]`, ensuring well-defined contour winding numbers. -/
  ac : AbsolutelyContinuousOnInterval gamma 0 1
  /-- Injectivity on `[0, 1]` (a simple arc with no self-intersections). -/
  inj : Set.InjOn gamma (Set.Icc 0 1)

namespace PlanarCurve

/-- The trace `c.gamma '' [0, 1] ⊆ ℂ` of a planar curve. -/
def toSet (c : PlanarCurve) : Set ℂ :=
  c.gamma '' Set.Icc 0 1

/-- Definitional characterization of `PlanarCurve.toSet`. -/
theorem toSet_eq (c : PlanarCurve) : c.toSet = c.gamma '' Set.Icc 0 1 := by
  rfl

/-- Every `PlanarCurve` trace is compact. -/
theorem isCompact_toSet (c : PlanarCurve) : IsCompact c.toSet := by
  have hcont : ContinuousOn c.gamma (Set.Icc 0 1) := by
    have h := c.ac.continuousOn
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
  exact isCompact_Icc.image_of_continuousOn hcont

/-- Every `PlanarCurve` trace is connected. -/
theorem isConnected_toSet (c : PlanarCurve) : IsConnected c.toSet := by
  have hcont : ContinuousOn c.gamma (Set.Icc 0 1) := by
    have h := c.ac.continuousOn
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
  exact (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).image c.gamma hcont

end PlanarCurve

/-- View a `ClosedSegment` as a `PlanarCurve`. -/
noncomputable def ClosedSegment.toPlanarCurve (s : ClosedSegment) : PlanarCurve where
  gamma := s.toCurve
  ac := s.ac_toCurve
  inj := s.injective_toCurve.injOn

/-- The parametrization of `s.toPlanarCurve` is `s.toCurve`. -/
@[simp]
theorem ClosedSegment.toPlanarCurve_gamma (s : ClosedSegment) :
    s.toPlanarCurve.gamma = s.toCurve := by
  rfl

/-- The trace of `s.toPlanarCurve` equals `s.toSet`. -/
@[simp]
theorem ClosedSegment.toPlanarCurve_toSet (s : ClosedSegment) :
    s.toPlanarCurve.toSet = s.toSet :=
  s.image_toCurve_Icc

/-- A finite indexed family of `PlanarCurve`s **pairwise intersects at most `s` times** when any two
distinct curves in `𝒪` intersect in a finite set of cardinality at most `s`. -/
def PairwiseInterBound {ι : Type*} (s : ℕ) (𝒪 : Finset ι) (curve : ι → PlanarCurve) : Prop :=
  ∀ i ∈ 𝒪, ∀ j ∈ 𝒪, i ≠ j →
    ((curve i).toSet ∩ (curve j).toSet).Finite ∧
      ((curve i).toSet ∩ (curve j).toSet).ncard ≤ s

/-- Pointwise characterization of `PairwiseInterBound`. -/
theorem pairwiseInterBound_iff {ι : Type*} {s : ℕ} {𝒪 : Finset ι} {curve : ι → PlanarCurve} :
    PairwiseInterBound s 𝒪 curve ↔
      ∀ i ∈ 𝒪, ∀ j ∈ 𝒪, i ≠ j →
        ((curve i).toSet ∩ (curve j).toSet).Finite ∧
          ((curve i).toSet ∩ (curve j).toSet).ncard ≤ s := by
  rfl

/-- A finite family of **similarly-sized fat pseudo-disks** (`main.tex:480-484`) with inner radius
`rMinus` and outer radius `rPlus`: every obstacle is closed and convex, sandwiched between
concentric disks of radii `rMinus` and `rPlus`, and the boundaries of any two distinct obstacles
intersect in at most `2` points. -/
structure FatPseudoDiskFamily {ι : Type*} (rMinus rPlus : ℝ) (𝒪 : Finset ι)
    (obj : ι → Set ℂ) : Prop where
  /-- Positive inner radius `r⁻ > 0`. -/
  rMinus_pos : 0 < rMinus
  /-- Inner radius does not exceed outer radius `r⁻ ≤ r⁺`. -/
  rMinus_le_rPlus : rMinus ≤ rPlus
  /-- Every obstacle is convex. -/
  convex : ∀ i ∈ 𝒪, Convex ℝ (obj i)
  /-- Every obstacle is closed (hence compact, since contained in a closed ball). -/
  isClosed : ∀ i ∈ 𝒪, IsClosed (obj i)
  /-- Concentric sandwiching disks `D_O⁻ ⊆ O ⊆ D_O⁺` of radii `r⁻` and `r⁺`. -/
  concentric : ∀ i ∈ 𝒪, ∃ c : ℂ,
    Metric.closedBall c rMinus ⊆ obj i ∧ obj i ⊆ Metric.closedBall c rPlus
  /-- Pseudo-disk property: boundaries of distinct obstacles intersect at most twice. -/
  pseudoDisk : ∀ i ∈ 𝒪, ∀ j ∈ 𝒪, i ≠ j →
    (frontier (obj i) ∩ frontier (obj j)).Finite ∧
      (frontier (obj i) ∩ frontier (obj j)).ncard ≤ 2

/-- Every obstacle in a `FatPseudoDiskFamily` is compact. -/
theorem FatPseudoDiskFamily.isCompact {ι : Type*} {rMinus rPlus : ℝ} {𝒪 : Finset ι}
    {obj : ι → Set ℂ} (h : FatPseudoDiskFamily rMinus rPlus 𝒪 obj) {i : ι} (hi : i ∈ 𝒪) :
    IsCompact (obj i) := by
  obtain ⟨c, -, hsub⟩ := h.concentric i hi
  exact (isCompact_closedBall c rPlus).of_isClosed_subset (h.isClosed i hi) hsub

end GeometricCarriers

end Papers.arxiv_2402_17322
