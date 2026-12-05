module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v1),
   https://arxiv.org/abs/2411.08456. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Definitions for Sylvester's Question with a Flat Floor

This module defines the fundamental geometric and probabilistic objects from
Marckert and Morin, *The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor*
(`arXiv:2411.08456v1`):

- Coordinate projections `initCoords`, `lastCoord`, floor embedding `embedFloor`, and the
  measure-preserving splitting `splitLastEquiv` between $\mathbb{R}^d$ and
  $\mathbb{R}^{d-1} \times \mathbb{R}$.
- Compact convex sets with a flat floor `IsFloor`, `CCSF`, `IsSubPrism`, `SubPrism`, `UnitPrism`,
  `Mountain`, and `IsUnitMountain`.
- Convex position with a floor `InConvexPositionWithFloor`, its supporting-hyperplane
  characterization and closedness, the uniform probability measure `uniformMeasureOn`, and the
  probability `Q K F n` together with its affine invariance.
- Horizontal layers `Layer`, layer volume `layerVol`, cumulative volume `belowVol`, and maximal
  height `maxHeight`.
- Two-dimensional concave top functions `Conca`, hypographs `hypograph`, `Q2D`, explicit sequences
  `tSeq`, `qSeq`, `pSeq`, and the open `TwoDFloorConjecture`.
- Three-dimensional sequences `ySeq`, `uSeq`, `lSeq` and the standard tetrahedron `stdTetra`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace

public section

/-! ### Coordinate projections and measure-preserving splitting -/

/-- The first `d - 1` coordinates of a point in `ℝ^d`. -/
noncomputable def initCoords {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d - 1)) :=
  WithLp.toLp 2 (fun i : Fin (d - 1) => x ⟨i.1, by omega⟩)

/-- The last coordinate (height) of a point in `ℝ^d`. -/
noncomputable def lastCoord {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  x ⟨d - 1, by omega⟩

/-- Embed a point of `ℝ^{d-1}` into the hyperplane `{x_d = 0}` of `ℝ^d`. -/
noncomputable def embedFloor {d : ℕ} (_hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin (d - 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => if h : i.1 < d - 1 then z ⟨i.1, h⟩ else 0)

/-- Combine a base point `z ∈ ℝ^{d-1}` and a height `t ∈ ℝ` into a point `(z, t) ∈ ℝ^d`. -/
noncomputable def appendCoord {d : ℕ} (_hd : 1 ≤ d)
    (z : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d => if h : i.1 < d - 1 then z ⟨i.1, h⟩ else t)

@[simp]
theorem initCoords_apply {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin (d - 1)) :
    initCoords hd x i = x ⟨i.1, by omega⟩ := by rfl

theorem lastCoord_apply {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    lastCoord hd x = x ⟨d - 1, by omega⟩ := by rfl

@[simp]
theorem appendCoord_zero {d : ℕ} (hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin (d - 1))) :
    appendCoord hd z 0 = embedFloor hd z := by rfl

@[simp]
theorem initCoords_appendCoord {d : ℕ} (hd : 1 ≤ d)
    (z : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    initCoords hd (appendCoord hd z t) = z := by
  ext i
  simp [initCoords, appendCoord]

@[simp]
theorem lastCoord_appendCoord {d : ℕ} (hd : 1 ≤ d)
    (z : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    lastCoord hd (appendCoord hd z t) = t := by
  simp [lastCoord, appendCoord]

@[simp]
theorem initCoords_embedFloor {d : ℕ} (hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin (d - 1))) :
    initCoords hd (embedFloor hd z) = z :=
  initCoords_appendCoord hd z 0

@[simp]
theorem lastCoord_embedFloor {d : ℕ} (hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin (d - 1))) :
    lastCoord hd (embedFloor hd z) = 0 :=
  lastCoord_appendCoord hd z 0

@[simp]
theorem appendCoord_init_last {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    appendCoord hd (initCoords hd x) (lastCoord hd x) = x := by
  ext i
  by_cases h : i.1 < d - 1
  · simp [appendCoord, initCoords, h]
  · have hi : i.1 = d - 1 := by omega
    have hfin : i = ⟨d - 1, by omega⟩ := Fin.ext hi
    rw [hfin]
    simp [appendCoord, lastCoord]

/-- The linear equivalence splitting `ℝ^d` into `ℝ^{d-1} × ℝ`. -/
noncomputable def splitLastLinearEquiv {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) × ℝ where
  toFun x := (initCoords hd x, lastCoord hd x)
  invFun p := appendCoord hd p.1 p.2
  left_inv := appendCoord_init_last hd
  right_inv p := by
    apply Prod.ext
    · exact initCoords_appendCoord hd p.1 p.2
    · exact lastCoord_appendCoord hd p.1 p.2
  map_add' x y := by
    apply Prod.ext
    · ext i; simp [initCoords]
    · simp [lastCoord]
  map_smul' c x := by
    apply Prod.ext
    · ext i; simp [initCoords]
    · simp [lastCoord]

/-- The continuous linear equivalence splitting `ℝ^d` into `ℝ^{d-1} × ℝ`. -/
noncomputable def splitLastEquiv {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) × ℝ :=
  (splitLastLinearEquiv hd).toContinuousLinearEquiv

@[simp]
theorem splitLastEquiv_apply {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    splitLastEquiv hd x = (initCoords hd x, lastCoord hd x) := by rfl

@[simp]
theorem splitLastEquiv_symm_apply {d : ℕ} (hd : 1 ≤ d)
    (p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ) :
    (splitLastEquiv hd).symm p = appendCoord hd p.1 p.2 := by rfl

theorem continuous_initCoords {d : ℕ} (hd : 1 ≤ d) :
    Continuous (initCoords hd) :=
  continuous_fst.comp (splitLastEquiv hd).continuous

theorem continuous_lastCoord {d : ℕ} (hd : 1 ≤ d) :
    Continuous (lastCoord hd) :=
  continuous_snd.comp (splitLastEquiv hd).continuous

theorem continuous_embedFloor {d : ℕ} (hd : 1 ≤ d) :
    Continuous (embedFloor hd) :=
  (splitLastEquiv hd).symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem embedFloor_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (embedFloor hd) := by
  intro x y h
  simpa using congrArg (initCoords hd) h

/-- The splitting `ℝ^d ≃L[ℝ] ℝ^{d-1} × ℝ` preserves Lebesgue measure. -/
theorem volume_preserving_splitLastEquiv {d : ℕ} (hd : 1 ≤ d) :
    MeasurePreserving (splitLastEquiv hd) volume volume := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin (m + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (m + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have h3 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin m → ℝ)))
  have h4 := (PiLp.volume_preserving_toLp (Fin m)).prod (MeasurePreserving.id (volume : Measure ℝ))
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  have hfun : (fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
      (WithLp.toLp 2 (fun i : Fin m => x ((Fin.last m).succAbove i)),
        x (Fin.last m))) = (splitLastEquiv (by omega : 1 ≤ m + 1)) := by
    funext x
    apply Prod.ext
    · ext i
      simp only [splitLastEquiv_apply, initCoords_apply, Fin.succAbove_last, Fin.castSucc]
      rfl
    · simp only [splitLastEquiv_apply, lastCoord_apply, Fin.last]
      rfl
  rw [← hfun]
  exact hcomp

theorem volume_preserving_splitLastEquiv_symm {d : ℕ} (hd : 1 ≤ d) :
    MeasurePreserving (splitLastEquiv hd).symm volume volume :=
  (volume_preserving_splitLastEquiv hd).symm (splitLastEquiv hd).toHomeomorph.toMeasurableEquiv

/-! ### Floors, SubPrisms, CCSF, and Mountains (Section 1) -/

/-- A valid floor `F ⊆ ℝ^{d-1}` is a compact convex set of `(d-1)`-dimensional volume `1`. -/
def IsValidFloor {d : ℕ} (_hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1)))) : Prop :=
  IsCompact F ∧ Convex ℝ F ∧ volume F = 1

theorem isValidFloor_def {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1)))) :
    IsValidFloor hd F ↔ IsCompact F ∧ Convex ℝ F ∧ volume F = 1 := by rfl

/-- Definition 1 (`arkiv_version.tex:327-330`): `F` is the floor of a compact convex set
`K ⊆ ℝ^d` if `K ⊆ {x_d ≥ 0}` and `K ∩ {x_d = 0} = F × {0}`. -/
def IsFloor {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧
    (∀ x ∈ K, 0 ≤ lastCoord (by omega : 1 ≤ d) x) ∧
    {x ∈ K | lastCoord (by omega : 1 ≤ d) x = 0} = embedFloor (by omega : 1 ≤ d) '' F

theorem isFloor_def {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsFloor hd F K ↔ IsCompact K ∧ Convex ℝ K ∧
      (∀ x ∈ K, 0 ≤ lastCoord (by omega : 1 ≤ d) x) ∧
      {x ∈ K | lastCoord (by omega : 1 ≤ d) x = 0} = embedFloor (by omega : 1 ≤ d) '' F := by rfl

/-- Definition 2a (`arkiv_version.tex:334`): a convex set `K` with floor `F` is a sub-prism if
`K ⊆ F × [0, H]` for some `H ≥ 0`. -/
def IsSubPrism {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFloor hd F K ∧ ∃ H : ℝ, 0 ≤ H ∧
    ∀ x ∈ K, initCoords (by omega : 1 ≤ d) x ∈ F ∧ lastCoord (by omega : 1 ≤ d) x ≤ H

theorem isSubPrism_def {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    IsSubPrism hd F K ↔ IsFloor hd F K ∧ ∃ H : ℝ, 0 ≤ H ∧
      ∀ x ∈ K, initCoords (by omega : 1 ≤ d) x ∈ F ∧ lastCoord (by omega : 1 ≤ d) x ≤ H := by rfl

/-- Definition 2b (`arkiv_version.tex:335`): `SubPrism(F)` is the family of sub-prisms with
floor `F` and `d`-dimensional volume `1`. -/
def SubPrism {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1)))) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {K | IsSubPrism hd F K ∧ volume K = 1}

@[simp]
theorem mem_subPrism_iff {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    K ∈ SubPrism hd F ↔ IsSubPrism hd F K ∧ volume K = 1 := by rfl

/-- Definition 3 (`arkiv_version.tex:343`): `CCSF(F)` is the family of compact convex sets with
floor `F` and `d`-dimensional volume `1`. -/
def CCSF {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1)))) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {K | IsFloor hd F K ∧ volume K = 1}

@[simp]
theorem mem_ccsf_iff {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    K ∈ CCSF hd F ↔ IsFloor hd F K ∧ volume K = 1 := by rfl

theorem subPrism_subset_ccsf {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1)))) :
    SubPrism hd F ⊆ CCSF hd F :=
  fun _ hK => ⟨hK.1.1, hK.2⟩

/-- The unit prism `F × [0, 1]` above a floor `F`. -/
def UnitPrism {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1)))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | initCoords (by omega : 1 ≤ d) x ∈ F ∧ lastCoord (by omega : 1 ≤ d) x ∈ Set.Icc 0 1}

@[simp]
theorem mem_unitPrism_iff {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ UnitPrism hd F ↔
      initCoords (by omega : 1 ≤ d) x ∈ F ∧ lastCoord (by omega : 1 ≤ d) x ∈ Set.Icc 0 1 := by
  rfl

/-- Definition 4 (`arkiv_version.tex:387-391`): the mountain with floor `F` and apex `z` is
`CH({z} ∪ (F × {0}))`. -/
noncomputable def Mountain {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (z : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ ({z} ∪ embedFloor (by omega : 1 ≤ d) '' F)

theorem mountain_def {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (z : EuclideanSpace ℝ (Fin d)) :
    Mountain hd F z = convexHull ℝ ({z} ∪ embedFloor (by omega : 1 ≤ d) '' F) := by rfl

/-- A unit mountain with floor `F` is `Mountain F z` where the apex has height `z_d = d`
(so its volume is `1` whenever `Vol_{d-1}(F) = 1`). -/
def IsUnitMountain {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (M : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ z : EuclideanSpace ℝ (Fin d), lastCoord (by omega : 1 ≤ d) z = (d : ℝ) ∧ M = Mountain hd F z

theorem isUnitMountain_def {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (M : Set (EuclideanSpace ℝ (Fin d))) :
    IsUnitMountain hd F M ↔
      ∃ z : EuclideanSpace ℝ (Fin d),
        lastCoord (by omega : 1 ≤ d) z = (d : ℝ) ∧ M = Mountain hd F z := by rfl

/-! ### Convex position with a floor and uniform probability `Q` -/

/-- Points `u_1, ..., u_n` are in convex position together with a floor `F_emb ⊆ ℝ^d` if every
`u_i` lies on the boundary `frontier (convexHull ℝ (range u ∪ F_emb))`. -/
def InConvexPositionWithFloor {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {n : ℕ} (F_emb : Set E) (u : Fin n → E) : Prop :=
  ∀ i : Fin n, u i ∈ frontier (convexHull ℝ (Set.range u ∪ F_emb))

theorem inConvexPositionWithFloor_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {n : ℕ} (F_emb : Set E) (u : Fin n → E) :
    InConvexPositionWithFloor F_emb u ↔
      ∀ i : Fin n, u i ∈ frontier (convexHull ℝ (Set.range u ∪ F_emb)) := by rfl

/-- In finite-dimensional `ℝ^d`, the convex hull of a compact set is compact (by Carathéodory's
theorem). -/
theorem isCompact_convexHull_of_isCompact {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  by_cases hne : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let Δ : Set (Fin (d + 1) → ℝ) :=
      {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin (d + 1), w i = 1}
    have hΔ_comp : IsCompact Δ := by
      have hcube : IsCompact (Set.pi Set.univ (fun _ : Fin (d + 1) => Set.Icc (0 : ℝ) 1)) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hsub : Δ ⊆ Set.pi Set.univ (fun _ : Fin (d + 1) => Set.Icc (0 : ℝ) 1) := by
        intro w hw i _
        refine ⟨hw.1 i, ?_⟩
        calc w i ≤ ∑ j : Fin (d + 1), w j :=
              Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
          _ = 1 := hw.2
      have hcl : IsClosed Δ := by
        have h1 : IsClosed {w : Fin (d + 1) → ℝ | ∀ i, 0 ≤ w i} := by
          rw [show {w : Fin (d + 1) → ℝ | ∀ i, 0 ≤ w i} =
              ⋂ i : Fin (d + 1), {w | 0 ≤ w i} by ext; simp]
          exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
        have h2 : IsClosed {w : Fin (d + 1) → ℝ | ∑ i : Fin (d + 1), w i = 1} :=
          isClosed_eq (by fun_prop) continuous_const
        exact h1.inter h2
      exact hcube.of_isClosed_subset hcl hsub
    let K : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → EuclideanSpace ℝ (Fin d))) :=
      Δ ×ˢ Set.pi Set.univ (fun _ => s)
    have hK_comp : IsCompact K := hΔ_comp.prod (isCompact_univ_pi fun _ => hs)
    let φ : (Fin (d + 1) → ℝ) × (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) :=
      fun p => ∑ i : Fin (d + 1), p.1 i • p.2 i
    have hφ_cont : Continuous φ := by fun_prop
    have hEq : convexHull ℝ s = φ '' K := by
      apply Set.Subset.antisymm
      · intro x hx
        rw [convexHull_eq_union] at hx
        rcases Set.mem_iUnion.mp hx with ⟨t, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨ht_sub, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨ht_ind, hx_mem⟩
        rw [Finset.convexHull_eq] at hx_mem
        rcases hx_mem with ⟨w, hw0, hw1, rfl⟩
        have hcard : t.card ≤ d + 1 := by
          have h1 := AffineIndependent.card_le_finrank_succ ht_ind
          have h2 := Submodule.finrank_le
            (vectorSpan ℝ (Set.range (Subtype.val : t → EuclideanSpace ℝ (Fin d))))
          have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
          rw [Fintype.card_coe] at h1
          omega
        let e : t ↪ Fin (d + 1) :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe t)).toEmbedding.trans
            (Fin.castLEOrderEmb hcard).toEmbedding
        let w' : Fin (d + 1) → ℝ := fun i =>
          if h : ∃ a : t, e a = i then w h.choose.1 else 0
        let f' : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i =>
          if h : ∃ a : t, e a = i then h.choose.1 else x₀
        have hw'_mem : w' ∈ Δ := by
          refine ⟨fun i => ?_, ?_⟩
          · dsimp only [w']
            split_ifs with h
            · exact hw0 h.choose.1 h.choose.2
            · exact le_rfl
          · have hsum_sub : ∑ i ∈ Finset.univ.image e, w' i = ∑ a : t, w a.1 := by
              rw [Finset.sum_image (fun a _ b _ hab => e.injective hab)]
              refine Finset.sum_congr rfl fun a _ => ?_
              have h_ex : ∃ b : t, e b = e a := ⟨a, rfl⟩
              simp only [w', dite_eq_left h_ex]
              rw [e.injective h_ex.choose_spec]
            have hsum_zero : ∑ i ∈ Finset.univ \ Finset.univ.image e, w' i = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hnot : ¬ ∃ a : t, e a = i := by
                rintro ⟨a, rfl⟩
                exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
              simp only [w', dite_eq_right hnot]
            rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image e)), hsum_zero,
              zero_add, hsum_sub, Finset.sum_coe_sort t (fun a => w a), hw1]
        refine ⟨(w', f'), ⟨hw'_mem, fun i _ => ?_⟩, ?_⟩
        · dsimp only [f']
          split_ifs with h
          · exact ht_sub h.choose.2
          · exact hx₀
        · dsimp only [φ]
          have hsum_sub : ∑ i ∈ Finset.univ.image e, w' i • f' i = ∑ a : t, w a.1 • a.1 := by
            rw [Finset.sum_image (fun a _ b _ hab => e.injective hab)]
            refine Finset.sum_congr rfl fun a _ => ?_
            have h_ex : ∃ b : t, e b = e a := ⟨a, rfl⟩
            simp only [w', f', dite_eq_left h_ex]
            rw [e.injective h_ex.choose_spec]
          have hsum_zero : ∑ i ∈ Finset.univ \ Finset.univ.image e, w' i • f' i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hnot : ¬ ∃ a : t, e a = i := by
              rintro ⟨a, rfl⟩
              exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
            simp only [w', dite_eq_right hnot, zero_smul]
          rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image e)), hsum_zero,
            zero_add, hsum_sub, Finset.sum_coe_sort t (fun a => w a • a),
            t.centerMass_eq_of_sum_1 id hw1]
          rfl
      · rintro _ ⟨⟨w, f⟩, ⟨hw, hf⟩, rfl⟩
        have hmem : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), f i ∈ s :=
          fun i _ => hf i trivial
        exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
          (fun i _ => subset_convexHull ℝ s (hmem i (Finset.mem_univ i)))
    rw [hEq]
    exact hK_comp.image hφ_cont
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty]
    exact isCompact_empty

/-- Supporting-hyperplane characterization of boundary points of a compact convex set in `ℝ^d`. -/
theorem mem_frontier_iff_exists_unit_supporting {d : ℕ} (hd : 1 ≤ d)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_conv : Convex ℝ C) (hC_closed : IsClosed C)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ C) :
    x ∈ frontier C ↔
      ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ ∀ y ∈ C, ⟪v, y⟫ ≤ ⟪v, x⟫ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  constructor
  · intro hfront
    have hx_not_int : x ∉ interior C := by
      simpa [frontier, hC_closed.closure_eq] using hfront.2
    by_cases hint : (interior C).Nonempty
    · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC_conv.interior isOpen_interior hx_not_int
      have hf_ne : f ≠ 0 := by
        intro h0
        obtain ⟨y, hy⟩ := hint
        have := hf y hy
        simp [h0] at this
      have hle_cl : ∀ y ∈ closure (interior C), f y ≤ f x := by
        intro y hy
        exact closure_minimal (fun z hz => le_of_lt (hf z hz))
          (isClosed_le f.continuous continuous_const) hy
      have hC_sub : C ⊆ closure (interior C) := by
        rw [Convex.closure_interior_eq_closure_of_nonempty_interior hC_conv hint]
        exact subset_closure
      let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hf_ne
        ext y
        have : f y = ⟪w, y⟫ := by simp [w]
        simp [this, hw0]
      refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)], ?_⟩
      intro y hy
      have hfy : ⟪w, y⟫ ≤ ⟪w, x⟫ := by
        simpa [w] using hle_cl y (hC_sub hy)
      simp only [inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left hfy (inv_nonneg.mpr (norm_nonneg w))
    · have hdir_ne : (affineSpan ℝ C).direction ≠ ⊤ := by
        intro hdir
        have htop : affineSpan ℝ C = ⊤ := by
          rw [eq_top_iff]
          intro y _
          have hyx : y - x ∈ (affineSpan ℝ C).direction := by rw [hdir]; trivial
          have hx' : x ∈ affineSpan ℝ C := subset_affineSpan ℝ C hx
          simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hyx hx'
        exact hint ((Convex.interior_nonempty_iff_affineSpan_eq_top hC_conv).mpr htop)
      have hbot : (affineSpan ℝ C).directionᗮ ≠ ⊥ := by
        intro h0
        have := congrArg Submodule.orthogonal h0
        simp only [Submodule.orthogonal_orthogonal, Submodule.bot_orthogonal_eq_top] at this
        exact hdir_ne this
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)], ?_⟩
      intro y hy
      have hyx : y - x ∈ (affineSpan ℝ C).direction := by
        have hx' : x ∈ affineSpan ℝ C := subset_affineSpan ℝ C hx
        have hy' : y ∈ affineSpan ℝ C := subset_affineSpan ℝ C hy
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy' hx'
      have horth : ⟪w, y - x⟫ = 0 := by
        rw [real_inner_comm]
        exact hw_mem (y - x) hyx
      have heq : ⟪w, y⟫ = ⟪w, x⟫ := by
        rw [inner_sub_right, sub_eq_zero] at horth
        exact horth
      simp [inner_smul_left, heq]
  · rintro ⟨v, hv, hsupp⟩
    rw [frontier, hC_closed.closure_eq]
    refine ⟨hx, fun hx_int => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    have hmem : x + (ε / 2) • v ∈ C := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hle := hsupp _ hmem
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv] at hle
    linarith

/-- For a compact floor `F_emb ⊆ ℝ^d`, `InConvexPositionWithFloor F_emb` is a closed (hence
measurable) predicate on `(Fin n → ℝ^d)`. -/
theorem isClosed_inConvexPositionWithFloor {d n : ℕ} (hd : 1 ≤ d)
    {F_emb : Set (EuclideanSpace ℝ (Fin d))} (hF : IsCompact F_emb) :
    IsClosed {u : Fin n → EuclideanSpace ℝ (Fin d) | InConvexPositionWithFloor F_emb u} := by
  have hchar : ∀ u : Fin n → EuclideanSpace ℝ (Fin d),
      InConvexPositionWithFloor F_emb u ↔
        ∀ i : Fin n, ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∀ j : Fin n, ⟪v, u j⟫ ≤ ⟪v, u i⟫) ∧
          (∀ y ∈ F_emb, ⟪v, y⟫ ≤ ⟪v, u i⟫) := by
    intro u
    rw [inConvexPositionWithFloor_def]
    refine forall_congr' fun i => ?_
    have hcomp : IsCompact (Set.range u ∪ F_emb) :=
      (isCompact_range continuous_of_discreteTopology).union hF
    have hC_closed : IsClosed (convexHull ℝ (Set.range u ∪ F_emb)) :=
      (isCompact_convexHull_of_isCompact hcomp).isClosed
    have hui : u i ∈ convexHull ℝ (Set.range u ∪ F_emb) :=
      subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
    rw [mem_frontier_iff_exists_unit_supporting hd (convex_convexHull ℝ _) hC_closed hui]
    constructor
    · rintro ⟨v, hv, hle⟩
      exact ⟨v, by simpa [Metric.mem_sphere] using hv,
        fun j => hle (u j) (subset_convexHull ℝ _ (Or.inl ⟨j, rfl⟩)),
        fun y hy => hle y (subset_convexHull ℝ _ (Or.inr hy))⟩
    · rintro ⟨v, hv, h1, h2⟩
      refine ⟨v, by simpa [Metric.mem_sphere] using hv, fun y hy => ?_⟩
      have hconv_half : Convex ℝ {z : EuclideanSpace ℝ (Fin d) | ⟪v, z⟫ ≤ ⟪v, u i⟫} := by
        intro a ha b hb s t hs ht hst
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have h1' : s * ⟪v, a⟫ ≤ s * ⟪v, u i⟫ := mul_le_mul_of_nonneg_left ha hs
        have h2' : t * ⟪v, b⟫ ≤ t * ⟪v, u i⟫ := mul_le_mul_of_nonneg_left hb ht
        calc s * ⟪v, a⟫ + t * ⟪v, b⟫ ≤ s * ⟪v, u i⟫ + t * ⟪v, u i⟫ := add_le_add h1' h2'
          _ = (s + t) * ⟪v, u i⟫ := by ring
          _ = ⟪v, u i⟫ := by rw [hst, one_mul]
      exact convexHull_min (by
        rintro z (⟨j, rfl⟩ | hz)
        · exact h1 j
        · exact h2 z hz) hconv_half hy
  simp_rw [hchar]
  rw [show {u : Fin n → EuclideanSpace ℝ (Fin d) |
        ∀ i : Fin n, ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∀ j : Fin n, ⟪v, u j⟫ ≤ ⟪v, u i⟫) ∧
          (∀ y ∈ F_emb, ⟪v, y⟫ ≤ ⟪v, u i⟫)} =
      ⋂ i : Fin n, Prod.fst '' ({p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        p.2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
        (∀ j : Fin n, ⟪p.2, p.1 j⟫ ≤ ⟪p.2, p.1 i⟫) ∧
        (∀ y ∈ F_emb, ⟪p.2, y⟫ ≤ ⟪p.2, p.1 i⟫)}) by
    ext u; simp]
  refine isClosed_iInter fun i => ?_
  have hS_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_sphere 0 1
  have hcl : IsClosed {p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
      (∀ j : Fin n, ⟪p.2, p.1 j⟫ ≤ ⟪p.2, p.1 i⟫) ∧
      (∀ y ∈ F_emb, ⟪p.2, y⟫ ≤ ⟪p.2, p.1 i⟫)} := by
    have h1 : IsClosed {p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        p.2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :=
      Metric.isClosed_sphere.preimage continuous_snd
    have h2 : IsClosed {p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        ∀ j : Fin n, ⟪p.2, p.1 j⟫ ≤ ⟪p.2, p.1 i⟫} := by
      rw [show {p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
            ∀ j : Fin n, ⟪p.2, p.1 j⟫ ≤ ⟪p.2, p.1 i⟫} =
          ⋂ j : Fin n, {p | ⟪p.2, p.1 j⟫ ≤ ⟪p.2, p.1 i⟫} by ext; simp]
      exact isClosed_iInter fun j => isClosed_le
        (continuous_snd.inner ((continuous_apply j).comp continuous_fst))
        (continuous_snd.inner ((continuous_apply i).comp continuous_fst))
    have h3 : IsClosed {p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        ∀ y ∈ F_emb, ⟪p.2, y⟫ ≤ ⟪p.2, p.1 i⟫} := by
      rw [show {p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
            ∀ y ∈ F_emb, ⟪p.2, y⟫ ≤ ⟪p.2, p.1 i⟫} =
          ⋂ y ∈ F_emb, {p | ⟪p.2, y⟫ ≤ ⟪p.2, p.1 i⟫} by ext; simp]
      exact isClosed_biInter fun y _ => isClosed_le
        (continuous_snd.inner continuous_const)
        (continuous_snd.inner ((continuous_apply i).comp continuous_fst))
    exact h1.inter (h2.inter h3)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro u hu
  have hdisj : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (u, v) ∈ ({p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        p.2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
        (∀ j : Fin n, ⟪p.2, p.1 j⟫ ≤ ⟪p.2, p.1 i⟫) ∧
        (∀ y ∈ F_emb, ⟪p.2, y⟫ ≤ ⟪p.2, p.1 i⟫)})ᶜ := by
    intro v hv hmem
    exact hu ⟨(u, v), hmem, rfl⟩
  have hsub : ({u} : Set _) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
      ({p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        p.2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧
        (∀ j : Fin n, ⟪p.2, p.1 j⟫ ≤ ⟪p.2, p.1 i⟫) ∧
        (∀ y ∈ F_emb, ⟪p.2, y⟫ ≤ ⟪p.2, p.1 i⟫)})ᶜ := by
    rintro ⟨u', v⟩ ⟨rfl, hv⟩
    exact hdisj v hv
  obtain ⟨U, V, hUo, _, huU, hSV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hS_comp hcl.isOpen_compl hsub
  refine Filter.mem_of_superset (hUo.mem_nhds (huU rfl)) ?_
  rintro u' hu' ⟨⟨u'', v⟩, hmem, rfl⟩
  exact hUV ⟨hu', hSV hmem.1⟩ hmem

/-- The normalized uniform probability measure on a measurable set `K ⊆ E`. When `volume K = 1`,
this coincides with `volume.restrict K`. -/
noncomputable def uniformMeasureOn {E : Type*} [MeasureSpace E] (K : Set E) : Measure E :=
  (volume K)⁻¹ • volume.restrict K

theorem uniformMeasureOn_def {E : Type*} [MeasureSpace E] (K : Set E) :
    uniformMeasureOn K = (volume K)⁻¹ • volume.restrict K := by rfl

@[simp]
theorem uniformMeasureOn_of_volume_eq_one {E : Type*} [MeasureSpace E]
    {K : Set E} (hK : volume K = 1) :
    uniformMeasureOn K = volume.restrict K := by
  simp [uniformMeasureOn, hK]

theorem isProbabilityMeasure_uniformMeasureOn {E : Type*} [MeasureSpace E]
    {K : Set E} (hK0 : volume K ≠ 0) (hKtop : volume K ≠ ∞) :
    IsProbabilityMeasure (uniformMeasureOn K) := by
  constructor
  simp [uniformMeasureOn, ENNReal.inv_mul_cancel hK0 hKtop]

/-- The probability `Q_K^F(n)` that `n` i.i.d. uniform points in `K` are in convex position
together with the floor `F_emb ⊆ ℝ^d`. -/
noncomputable def Q {E : Type*} [MeasureSpace E] [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] (K F_emb : Set E) (n : ℕ) : ℝ :=
  (Measure.pi (fun _ : Fin n => uniformMeasureOn K)).real
    {u : Fin n → E | InConvexPositionWithFloor F_emb u}

theorem Q_def {E : Type*} [MeasureSpace E] [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] (K F_emb : Set E) (n : ℕ) :
    Q K F_emb n = (Measure.pi (fun _ : Fin n => uniformMeasureOn K)).real
      {u : Fin n → E | InConvexPositionWithFloor F_emb u} := by rfl

/-- Convenience wrapper `QFloor hd F K n` for a floor `F ⊆ ℝ^{d-1}` embedded at `{x_d = 0}`. -/
noncomputable def QFloor {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℝ :=
  Q K (embedFloor (by omega : 1 ≤ d) '' F) n

theorem QFloor_def {d : ℕ} (hd : 2 ≤ d) (F : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (K : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    QFloor hd F K n = Q K (embedFloor (by omega : 1 ≤ d) '' F) n := by rfl

@[simp]
theorem Q_zero {E : Type*} [MeasureSpace E] [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] {K F_emb : Set E}
    (hK0 : volume K ≠ 0) (hKtop : volume K ≠ ∞) :
    Q K F_emb 0 = 1 := by
  have : IsProbabilityMeasure (uniformMeasureOn K) :=
    isProbabilityMeasure_uniformMeasureOn hK0 hKtop
  have huniv : {u : Fin 0 → E | InConvexPositionWithFloor F_emb u} = Set.univ := by
    ext u; simp [InConvexPositionWithFloor]
  rw [Q_def, huniv, Measure.real, measure_univ]
  simp

/-- Invertible affine maps preserve `uniformMeasureOn`. -/
theorem map_uniformMeasureOn_affineEquiv {d : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    Measure.map Φ (uniformMeasureOn K) = uniformMeasureOn (Φ '' K) := by
  have hlin_det : LinearMap.det Φ.linear.toLinearMap ≠ 0 := by
    have hu : (Φ.linear.det : ℝ) ≠ 0 := Units.ne_zero _
    simpa [LinearEquiv.coe_det] using hu
  have hΦ_meas : Measurable Φ := Φ.toContinuousAffineEquiv.continuous.measurable
  have hΦ_eq : ∀ x : EuclideanSpace ℝ (Fin d), Φ x = Φ.linear x + Φ 0 := by
    intro x
    have h := Φ.map_vadd (0 : EuclideanSpace ℝ (Fin d)) x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    exact h
  have hvol_img : ∀ s : Set (EuclideanSpace ℝ (Fin d)),
      volume (Φ '' s) = ENNReal.ofReal |LinearMap.det Φ.linear.toLinearMap| * volume s := by
    intro s
    have htrans : Φ '' s = (fun y => y + (-Φ 0)) ⁻¹' (Φ.linear.toLinearMap '' s) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by rw [hΦ_eq x, add_neg_cancel_right]; rfl⟩
      · rintro ⟨x, hx, hEq⟩
        refine ⟨x, hx, ?_⟩
        have hEq' : Φ.linear x = y + -Φ 0 := hEq
        rw [hΦ_eq x, hEq', neg_add_cancel_right]
    rw [htrans, measure_preimage_add_right, Measure.addHaar_image_linearMap]
  have hdet_pos : ENNReal.ofReal |LinearMap.det Φ.linear.toLinearMap| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr hlin_det
  have hdet_top : ENNReal.ofReal |LinearMap.det Φ.linear.toLinearMap| ≠ ∞ := by simp
  ext s hs
  rw [Measure.map_apply hΦ_meas hs, uniformMeasureOn_def, uniformMeasureOn_def,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    Measure.restrict_apply (hΦ_meas hs), Measure.restrict_apply hs, hvol_img K]
  have himg_pre : Φ '' (Φ ⁻¹' s ∩ K) = s ∩ Φ '' K := by
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨hx1, x, hx2, rfl⟩
    · rintro ⟨hy1, x, hx2, rfl⟩
      exact ⟨x, ⟨hy1, hx2⟩, rfl⟩
  have hvol_inter := hvol_img (Φ ⁻¹' s ∩ K)
  rw [himg_pre] at hvol_inter
  rw [hvol_inter]
  simp only [smul_eq_mul]
  rw [ENNReal.mul_inv (Or.inl hdet_pos) (Or.inl hdet_top)]
  set c := ENNReal.ofReal |LinearMap.det Φ.linear.toLinearMap|
  calc (volume K)⁻¹ * volume (Φ ⁻¹' s ∩ K)
      = 1 * ((volume K)⁻¹ * volume (Φ ⁻¹' s ∩ K)) := (one_mul _).symm
    _ = (c⁻¹ * c) * ((volume K)⁻¹ * volume (Φ ⁻¹' s ∩ K)) := by
          rw [ENNReal.inv_mul_cancel hdet_pos hdet_top]
    _ = c⁻¹ * (volume K)⁻¹ * (c * volume (Φ ⁻¹' s ∩ K)) := by ring

/-- Affine invariance of `Q`: invertible affine maps preserve `Q K F_emb n`. -/
theorem Q_image_affineEquiv {d n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    {K F_emb : Set (EuclideanSpace ℝ (Fin d))}
    (hK0 : volume K ≠ 0) (hKtop : volume K ≠ ∞) :
    Q (Φ '' K) (Φ '' F_emb) n = Q K F_emb n := by
  have : IsProbabilityMeasure (uniformMeasureOn K) :=
    isProbabilityMeasure_uniformMeasureOn hK0 hKtop
  have hmap := map_uniformMeasureOn_affineEquiv Φ K
  have hΦ_meas : Measurable Φ := Φ.toContinuousAffineEquiv.continuous.measurable
  have : IsProbabilityMeasure (uniformMeasureOn (Φ '' K)) := by
    rw [← hmap]
    exact (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr this
  let Ψe : (Fin n → EuclideanSpace ℝ (Fin d)) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEquiv.piCongrRight (fun _ => Φ.toContinuousAffineEquiv.toHomeomorph.toMeasurableEquiv)
  have hΨ_coe : (Ψe : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d))) =
      fun u i => Φ (u i) := by
    ext u i; rfl
  have hmap_pi : Measure.map Ψe (Measure.pi (fun _ : Fin n => uniformMeasureOn K)) =
      Measure.pi (fun _ : Fin n => uniformMeasureOn (Φ '' K)) := by
    rw [hΨ_coe]
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin n => uniformMeasureOn K)
      (f := fun _ : Fin n => (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
      (fun _ => hΦ_meas.aemeasurable)
    rw [h1]
    congr 1; funext _; exact hmap
  have hpre : Ψe ⁻¹' {v | InConvexPositionWithFloor (Φ '' F_emb) v} =
      {u | InConvexPositionWithFloor F_emb u} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, InConvexPositionWithFloor]
    rw [hΨ_coe]
    refine forall_congr' fun i => ?_
    have hrange : Set.range (fun j => Φ (u j)) ∪ Φ '' F_emb = Φ '' (Set.range u ∪ F_emb) := by
      ext y; simp [Set.image_union]
    rw [hrange]
    have hch : convexHull ℝ (Φ '' (Set.range u ∪ F_emb)) =
        Φ '' convexHull ℝ (Set.range u ∪ F_emb) :=
      (Φ.toAffineMap.image_convexHull (Set.range u ∪ F_emb)).symm
    rw [hch]
    have hfr : frontier (Φ '' convexHull ℝ (Set.range u ∪ F_emb)) =
        Φ '' frontier (convexHull ℝ (Set.range u ∪ F_emb)) :=
      (Φ.toContinuousAffineEquiv.toHomeomorph.image_frontier _).symm
    rw [hfr, Φ.injective.mem_set_image]
  rw [Q_def, Q_def, Measure.real, Measure.real, ← hmap_pi,
    Ψe.measurableEmbedding.map_apply, hpre]

/-! ### Horizontal layers, layer volume, cumulative volume, and maximal height (Section 2) -/

/-- The horizontal layer (slice) of `K ⊆ ℝ^d` at height `t`, projected to `ℝ^{d-1}`. -/
def Layer {d : ℕ} (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d - 1))) :=
  {z | appendCoord (by omega : 1 ≤ d) z t ∈ K}

@[simp]
theorem mem_layer_iff {d : ℕ} (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin (d - 1))) :
    z ∈ Layer hd K t ↔ appendCoord (by omega : 1 ≤ d) z t ∈ K := by rfl

/-- The `(d-1)`-dimensional volume `L_K(t) = Vol_{d-1}(Layer_K(t))`. -/
noncomputable def layerVol {d : ℕ} (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) : ℝ :=
  volume.real (Layer hd K t)

theorem layerVol_def {d : ℕ} (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    layerVol hd K t = volume.real (Layer hd K t) := by rfl

/-- The cumulative volume `B_K(t) = ∫_0^t L_K(s) ds` of `K` below level `t`. -/
noncomputable def belowVol {d : ℕ} (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, layerVol hd K s

theorem belowVol_def {d : ℕ} (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    belowVol hd K t = ∫ s in (0 : ℝ)..t, layerVol hd K s := by rfl

/-- The maximal height `m_K = sup {x_d : x ∈ K}` of `K`. -/
noncomputable def maxHeight {d : ℕ} (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (lastCoord (by omega : 1 ≤ d) '' K)

theorem maxHeight_def {d : ℕ} (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d))) :
    maxHeight hd K = sSup (lastCoord (by omega : 1 ≤ d) '' K) := by rfl

/-! ### Two-dimensional top functions, shapes, sequences, and Conjecture (Section 1.1 & 3) -/

/-- The canonical 2D floor `[0, 1] ⊆ ℝ^1` (embedded as `[0, 1] × {0} ⊆ ℝ^2`). -/
def floor2D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {z | z 0 ∈ Set.Icc (0 : ℝ) 1}

@[simp]
theorem mem_floor2D_iff (z : EuclideanSpace ℝ (Fin 1)) :
    z ∈ floor2D ↔ z 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- The space `Conca` of continuous concave top functions `G : [0, 1] → ℝ≥0` with `∫_0^1 G = 1`.
Continuity on `[0, 1]` corresponds to compactness of the hypograph `D_G ∈ SubPrism([0, 1])`. -/
def Conca : Set (ℝ → ℝ) :=
  {G | ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) G ∧ ContinuousOn G (Set.Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G x) ∧ ∫ x in (0 : ℝ)..1, G x = 1}

theorem mem_conca_iff (G : ℝ → ℝ) :
    G ∈ Conca ↔ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) G ∧ ContinuousOn G (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G x) ∧ ∫ x in (0 : ℝ)..1, G x = 1 := by rfl

/-- The 2D hypograph `D_G = {(x, y) ∈ ℝ^2 : x ∈ [0, 1], 0 ≤ y ≤ G(x)}`. -/
def hypograph (G : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ G (p 0)}

@[simp]
theorem mem_hypograph_iff (G : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ hypograph G ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ G (p 0) := by rfl

/-- Shorthand `Q^G_n = Q_{D_G}(n)` for the 2D floor `[0, 1] × {0}`. -/
noncomputable def Q2D (G : ℝ → ℝ) (n : ℕ) : ℝ :=
  QFloor (d := 2) (by decide) floor2D (hypograph G) n

theorem Q2D_def (G : ℝ → ℝ) (n : ℕ) :
    Q2D G n = QFloor (d := 2) (by decide) floor2D (hypograph G) n := by rfl

/-- Explicit sequence `t_n = 2^n / (n! (n+1)!)` for the bi-pointed triangle (Theorem 3.3). -/
noncomputable def tSeq (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n / ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ))

/-- Explicit sequence `q_n = C(2n, n) / (n! (n+1)!)` for the bi-pointed square (Proposition 3.4). -/
noncomputable def qSeq (n : ℕ) : ℝ :=
  ((Nat.choose (2 * n) n : ℝ)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ))

/-- Explicit sequence `p_n = 12^(n+1) / (6 (2n+2)!)` for the bi-pointed parabola (Theorem 3.5). -/
noncomputable def pSeq (n : ℕ) : ℝ :=
  (12 : ℝ) ^ (n + 1) / (6 * (Nat.factorial (2 * n + 2) : ℝ))

theorem tSeq_def (n : ℕ) :
    tSeq n = (2 : ℝ) ^ n / ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)) := by rfl

theorem qSeq_def (n : ℕ) :
    qSeq n = ((Nat.choose (2 * n) n : ℝ)) /
      ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)) := by rfl

theorem pSeq_def (n : ℕ) :
    pSeq n = (12 : ℝ) ^ (n + 1) / (6 * (Nat.factorial (2 * n + 2) : ℝ)) := by rfl

/-- Open Conjecture (`arkiv_version.tex:454-457`): for all `n ≥ 3` and all `K ∈ CCSF([0, 1])`,
`t_n ≤ Q_K(n) ≤ q_n`. -/
def TwoDFloorConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K ∈ CCSF (d := 2) (by decide) floor2D,
    tSeq n ≤ QFloor (d := 2) (by decide) floor2D K n ∧
      QFloor (d := 2) (by decide) floor2D K n ≤ qSeq n

theorem twoDFloorConjecture_def :
    TwoDFloorConjecture ↔
      ∀ n : ℕ, 3 ≤ n → ∀ K ∈ CCSF (d := 2) (by decide) floor2D,
        tSeq n ≤ QFloor (d := 2) (by decide) floor2D K n ∧
          QFloor (d := 2) (by decide) floor2D K n ≤ qSeq n := by rfl

/-! ### Three-dimensional sequences and standard tetrahedron (Section 4) -/

/-- Universal 3D mountain lower-bound sequence `Y_n = (2^n / n!) ∏_{j=1}^n 1/(3j-1)`
(Theorem 4.1). -/
noncomputable def ySeq (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) *
    ∏ j ∈ Finset.Icc 1 n, (1 / ((3 * j - 1 : ℕ) : ℝ))

theorem ySeq_def (n : ℕ) :
    ySeq n = ((2 : ℝ) ^ n / (Nat.factorial n : ℝ)) *
      ∏ j ∈ Finset.Icc 1 n, (1 / ((3 * j - 1 : ℕ) : ℝ)) := by rfl

/-- Upper-bound recursion `u_n` for the 3D tetrahedron (Theorem 4.5). -/
noncomputable def uSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    (6 / (((n + 3 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) *
      ∑ k : Fin (n + 1), uSeq k.1 * uSeq (n - k.1)

@[simp]
theorem uSeq_zero : uSeq 0 = 1 := by simp [uSeq]

theorem uSeq_succ (n : ℕ) :
    uSeq (n + 1) =
      (6 / (((n + 3 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) *
        ∑ k ∈ Finset.range (n + 1), uSeq k * uSeq (n - k) := by
  rw [uSeq]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => uSeq k * uSeq (n - k))]

/-- Lower-bound recursion `ℓ_n` for the 3D tetrahedron (Theorem 4.6). -/
noncomputable def lSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    (6 * ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)) /
        (Nat.factorial (2 * (n + 1) + 1) : ℝ)) *
      ∑ k : Fin (n + 1), lSeq k.1 * lSeq (n - k.1)

@[simp]
theorem lSeq_zero : lSeq 0 = 1 := by simp [lSeq]

theorem lSeq_succ (n : ℕ) :
    lSeq (n + 1) =
      (6 * ((Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)) /
          (Nat.factorial (2 * (n + 1) + 1) : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), lSeq k * lSeq (n - k) := by
  rw [lSeq]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => lSeq k * lSeq (n - k))]

/-- Vertex `A = (0, 0, 0)` of the standard 3D tetrahedron `T` (`arkiv_version.tex:958`). -/
noncomputable def tetraA : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
/-- Vertex `B = (1, 0, 0)` of the standard tetrahedron. -/
noncomputable def tetraB : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
/-- Vertex `C = (0, 1, 0)` of the standard tetrahedron. -/
noncomputable def tetraC : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
/-- Apex `D = (0, 0, 6)` of the standard tetrahedron. -/
noncomputable def tetraD : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 6]

theorem tetraA_def : tetraA = WithLp.toLp 2 ![0, 0, 0] := by rfl
theorem tetraB_def : tetraB = WithLp.toLp 2 ![1, 0, 0] := by rfl
theorem tetraC_def : tetraC = WithLp.toLp 2 ![0, 1, 0] := by rfl
theorem tetraD_def : tetraD = WithLp.toLp 2 ![0, 0, 6] := by rfl

/-- The triangular floor `F_T = CH({A, B, C})` of the standard tetrahedron `T`. -/
noncomputable def stdTetraFloor : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({tetraA, tetraB, tetraC} : Set (EuclideanSpace ℝ (Fin 3)))

/-- The standard unit-volume tetrahedron `T = CH({A, B, C, D})`. -/
noncomputable def stdTetra : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({tetraA, tetraB, tetraC, tetraD} : Set (EuclideanSpace ℝ (Fin 3)))

theorem stdTetraFloor_def :
    stdTetraFloor =
      convexHull ℝ ({tetraA, tetraB, tetraC} : Set (EuclideanSpace ℝ (Fin 3))) := by rfl

theorem stdTetra_def :
    stdTetra =
      convexHull ℝ ({tetraA, tetraB, tetraC, tetraD} : Set (EuclideanSpace ℝ (Fin 3))) := by rfl

end

end Papers.arxiv_2411_08456
