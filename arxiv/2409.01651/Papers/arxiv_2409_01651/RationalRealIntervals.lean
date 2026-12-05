module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.RationalSlitDeletion

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.Geometry.Manifold.Complex.Chart

/-!
# Source Real-Critical Partition and Real Covering-Section Monotonicity

Partitions `ℝ \ Φ.map⁻¹'(Φ.realCritSet)` into open intervals for any `Φ : RealHolomorphicCover`,
assigns a unique target interval and sheet to each source interval, proves strict monotonicity or
anti-monotonicity of real covering sections via Cauchy–Riemann derivative sign analysis, and builds
interval inverse lifts `liftSrcInterval` (`arXiv:2409.01651v1`, Section 3), under standard Lean
axioms.
-/

public noncomputable section

namespace Papers.arxiv_2409_01651

open Complex Equiv Equiv.Perm Filter Finset Function Metric OnePoint Set Topology TauCeti
open TauCeti.RiemannSurface
open scoped Manifold

namespace RealHolomorphicCover

variable (Φ : RealHolomorphicCover)

/-! ### 1. Target `{0, 1}` Indices and Source Real-Critical Partition -/

/-- Index of `0` in `Φ.realVal`. -/
def zeroIdx : Fin Φ.numRealVals :=
  Φ.realVal.symm ⟨0, Φ.zero_mem_realValueFinset⟩

/-- Index of `1` in `Φ.realVal`. -/
def oneIdx : Fin Φ.numRealVals :=
  Φ.realVal.symm ⟨1, Φ.one_mem_realValueFinset⟩

@[simp] theorem realVal_zeroIdx : (Φ.realVal Φ.zeroIdx).1 = 0 :=
  congrArg Subtype.val (Φ.realVal.apply_symm_apply ⟨0, Φ.zero_mem_realValueFinset⟩)

@[simp] theorem realVal_oneIdx : (Φ.realVal Φ.oneIdx).1 = 1 :=
  congrArg Subtype.val (Φ.realVal.apply_symm_apply ⟨1, Φ.one_mem_realValueFinset⟩)

theorem zeroIdx_lt_oneIdx : Φ.zeroIdx < Φ.oneIdx := by
  rw [← Φ.realVal.lt_iff_lt]
  change (Φ.realVal Φ.zeroIdx).1 < (Φ.realVal Φ.oneIdx).1
  rw [Φ.realVal_zeroIdx, Φ.realVal_oneIdx]
  exact zero_lt_one

private theorem finite_preimage_allCritSet : (Φ.map ⁻¹' Φ.allCritSet).Finite := by
  rw [show Φ.map ⁻¹' Φ.allCritSet = ⋃ y ∈ Φ.allCritSet, Φ.map ⁻¹' {y} by ext; simp]
  exact Φ.finite_allCritSet.biUnion fun y _ ↦ Φ.map.finite_fiber y

private theorem finite_srcRealCrit :
    ({x : ℝ | ((x : ℂ) : OnePoint ℂ) ∈ Φ.map ⁻¹' Φ.realCritSet}).Finite :=
  (Φ.finite_preimage_allCritSet.subset (Set.preimage_mono Φ.realCritSet_subset_allCritSet)).preimage
    fun _ _ _ _ h ↦ Complex.ofReal_injective (OnePoint.coe_injective h)

/-- Finite set of finite real points mapped into `Φ.realCritSet`. -/
def srcCritFinset : Finset ℝ := Φ.finite_srcRealCrit.toFinset

theorem mem_srcCritFinset_iff (x : ℝ) :
    x ∈ Φ.srcCritFinset ↔ ((x : ℂ) : OnePoint ℂ) ∈ Φ.map ⁻¹' Φ.realCritSet :=
  Φ.finite_srcRealCrit.mem_toFinset

theorem zero_mem_srcCritFinset : (0 : ℝ) ∈ Φ.srcCritFinset :=
  (Φ.mem_srcCritFinset_iff 0).mpr (by simpa using Φ.zero_mem_preimage_realCritSet)

theorem one_mem_srcCritFinset : (1 : ℝ) ∈ Φ.srcCritFinset :=
  (Φ.mem_srcCritFinset_iff 1).mpr (by simpa using Φ.one_mem_preimage_realCritSet)

/-- Number of finite real points mapped into `Φ.realCritSet` (`≥ 2`). -/
abbrev numSrcCrits : ℕ := Φ.srcCritFinset.card

theorem two_le_numSrcCrits : 2 ≤ Φ.numSrcCrits := by
  have hsub : ({0, 1} : Finset ℝ) ⊆ Φ.srcCritFinset := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Φ.zero_mem_srcCritFinset
    · exact Finset.mem_singleton.mp hx1 ▸ Φ.one_mem_srcCritFinset
  exact (by norm_num : 2 = ({0, 1} : Finset ℝ).card).trans_le (Finset.card_le_card hsub)

/-- Strictly increasing enumeration `x_0 < ... < x_{M-1}` of `srcCritFinset`. -/
def srcVal : Fin Φ.numSrcCrits ≃o Φ.srcCritFinset := Φ.srcCritFinset.orderIsoOfFin rfl

/-- Index of `0` in `Φ.srcVal`. -/
def srcZeroIdx : Fin Φ.numSrcCrits := Φ.srcVal.symm ⟨0, Φ.zero_mem_srcCritFinset⟩

/-- Index of `1` in `Φ.srcVal`. -/
def srcOneIdx : Fin Φ.numSrcCrits := Φ.srcVal.symm ⟨1, Φ.one_mem_srcCritFinset⟩

@[simp] theorem srcVal_srcZeroIdx : (Φ.srcVal Φ.srcZeroIdx).1 = 0 :=
  congrArg Subtype.val (Φ.srcVal.apply_symm_apply ⟨0, Φ.zero_mem_srcCritFinset⟩)

@[simp] theorem srcVal_srcOneIdx : (Φ.srcVal Φ.srcOneIdx).1 = 1 :=
  congrArg Subtype.val (Φ.srcVal.apply_symm_apply ⟨1, Φ.one_mem_srcCritFinset⟩)

theorem srcZeroIdx_lt_srcOneIdx : Φ.srcZeroIdx < Φ.srcOneIdx := by
  rw [← Φ.srcVal.lt_iff_lt]
  change (Φ.srcVal Φ.srcZeroIdx).1 < (Φ.srcVal Φ.srcOneIdx).1
  rw [Φ.srcVal_srcZeroIdx, Φ.srcVal_srcOneIdx]
  exact zero_lt_one

/-- `r`-th open real interval of `ℝ \ srcCritFinset` (`0 ≤ r ≤ numSrcCrits`). -/
@[expose] def srcIntervalSet (r : Fin (Φ.numSrcCrits + 1)) : Set ℝ :=
  if _ : r.1 = 0 then Set.Iio (Φ.srcVal ⟨0, by have := Φ.two_le_numSrcCrits; omega⟩).1
  else if hK : r.1 < Φ.numSrcCrits then
    Set.Ioo (Φ.srcVal ⟨r.1 - 1, by omega⟩).1 (Φ.srcVal ⟨r.1, hK⟩).1
  else Set.Ioi (Φ.srcVal ⟨Φ.numSrcCrits - 1, by have := Φ.two_le_numSrcCrits; omega⟩).1

theorem srcIntervalSet_def (r : Fin (Φ.numSrcCrits + 1)) :
    Φ.srcIntervalSet r =
      if _ : r.1 = 0 then Set.Iio (Φ.srcVal ⟨0, by have := Φ.two_le_numSrcCrits; omega⟩).1
      else if hK : r.1 < Φ.numSrcCrits then
        Set.Ioo (Φ.srcVal ⟨r.1 - 1, by omega⟩).1 (Φ.srcVal ⟨r.1, hK⟩).1
      else Set.Ioi (Φ.srcVal ⟨Φ.numSrcCrits - 1, by have := Φ.two_le_numSrcCrits; omega⟩).1 := rfl

theorem isOpen_srcIntervalSet (r : Fin (Φ.numSrcCrits + 1)) :
    IsOpen (Φ.srcIntervalSet r) := by
  rw [srcIntervalSet_def]; split_ifs
  · exact isOpen_Iio
  · exact isOpen_Ioo
  · exact isOpen_Ioi

theorem convex_srcIntervalSet (r : Fin (Φ.numSrcCrits + 1)) :
    Convex ℝ (Φ.srcIntervalSet r) := by
  rw [srcIntervalSet_def]; split_ifs
  · exact convex_Iio _
  · exact convex_Ioo _ _
  · exact convex_Ioi _

private def srcSample (r : Fin (Φ.numSrcCrits + 1)) : ℝ :=
  if _ : r.1 = 0 then (Φ.srcVal ⟨0, by have := Φ.two_le_numSrcCrits; omega⟩).1 - 1
  else if hK : r.1 < Φ.numSrcCrits then
    ((Φ.srcVal ⟨r.1 - 1, by omega⟩).1 + (Φ.srcVal ⟨r.1, hK⟩).1) / 2
  else (Φ.srcVal ⟨Φ.numSrcCrits - 1, by have := Φ.two_le_numSrcCrits; omega⟩).1 + 1

private theorem srcSample_mem (r : Fin (Φ.numSrcCrits + 1)) :
    Φ.srcSample r ∈ Φ.srcIntervalSet r := by
  rw [srcSample, srcIntervalSet_def]; split_ifs with h0 hK
  · simp
  · have hlt : (Φ.srcVal ⟨r.1 - 1, by omega⟩).1 < (Φ.srcVal ⟨r.1, hK⟩).1 :=
      Φ.srcVal.strictMono (Fin.mk_lt_mk.mpr (by omega))
    exact ⟨by linarith, by linarith⟩
  · simp

theorem srcIntervalSet_notMem_srcCritFinset {r : Fin (Φ.numSrcCrits + 1)} {x : ℝ}
    (hx : x ∈ Φ.srcIntervalSet r) : x ∉ Φ.srcCritFinset := by
  intro hmem
  let k : Fin Φ.numSrcCrits := Φ.srcVal.symm ⟨x, hmem⟩
  have hxk : (Φ.srcVal k).1 = x := congrArg Subtype.val (Φ.srcVal.apply_symm_apply ⟨x, hmem⟩)
  rw [srcIntervalSet_def] at hx; split_ifs at hx with h0 hK
  · linarith [show (Φ.srcVal ⟨0, by have := Φ.two_le_numSrcCrits; omega⟩).1 ≤ (Φ.srcVal k).1 from
      Φ.srcVal.monotone (Nat.zero_le k.1), Set.mem_Iio.mp hx]
  · rcases hx with ⟨hl, hr⟩
    by_cases hkr : k.1 ≤ r.1 - 1
    · linarith [show (Φ.srcVal k).1 ≤ (Φ.srcVal ⟨r.1 - 1, by omega⟩).1 from
        Φ.srcVal.monotone hkr]
    · linarith [show (Φ.srcVal ⟨r.1, hK⟩).1 ≤ (Φ.srcVal k).1 from
        Φ.srcVal.monotone (show r.1 ≤ k.1 by omega)]
  · linarith [show (Φ.srcVal k).1 ≤
        (Φ.srcVal ⟨Φ.numSrcCrits - 1, by have := Φ.two_le_numSrcCrits; omega⟩).1 from
      Φ.srcVal.monotone (show k.1 ≤ Φ.numSrcCrits - 1 by omega), Set.mem_Ioi.mp hx]

theorem srcIntervalSet_lt_of_lt {r₁ r₂ : Fin (Φ.numSrcCrits + 1)} (hlt : r₁ < r₂)
    {x₁ x₂ : ℝ} (h₁ : x₁ ∈ Φ.srcIntervalSet r₁) (h₂ : x₂ ∈ Φ.srcIntervalSet r₂) : x₁ < x₂ := by
  have hK1 : r₁.1 < Φ.numSrcCrits := by have := r₂.2; omega
  have h02 : 0 < r₂.1 := by omega
  have hx₁ : x₁ < (Φ.srcVal ⟨r₁.1, hK1⟩).1 := by
    rw [srcIntervalSet_def] at h₁; by_cases h01 : r₁.1 = 0
    · rw [dite_eq_left h01] at h₁; simpa [h01] using h₁
    · rw [dite_eq_right h01, dite_eq_left hK1] at h₁; exact h₁.2
  have hx₂ : (Φ.srcVal ⟨r₂.1 - 1, by omega⟩).1 < x₂ := by
    rw [srcIntervalSet_def, dite_eq_right h02.ne'] at h₂; by_cases hK2 : r₂.1 < Φ.numSrcCrits
    · rw [dite_eq_left hK2] at h₂; exact h₂.1
    · rw [dite_eq_right hK2] at h₂
      have heq : Φ.numSrcCrits - 1 = r₂.1 - 1 := by have := r₂.2; omega
      simpa [heq] using h₂
  linarith [show (Φ.srcVal ⟨r₁.1, hK1⟩).1 ≤ (Φ.srcVal ⟨r₂.1 - 1, by omega⟩).1 from
    Φ.srcVal.monotone (Fin.mk_le_mk.mpr (by omega))]

theorem srcIntervalSet_eq_of_mem {r₁ r₂ : Fin (Φ.numSrcCrits + 1)} {x : ℝ}
    (h₁ : x ∈ Φ.srcIntervalSet r₁) (h₂ : x ∈ Φ.srcIntervalSet r₂) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd (Φ.srcIntervalSet_lt_of_lt hlt h₁ h₂) (lt_irrefl x)
  · rfl
  · exact absurd (Φ.srcIntervalSet_lt_of_lt hgt h₂ h₁) (lt_irrefl x)

theorem exists_srcIntervalSet_of_notMem {x : ℝ} (hx : x ∉ Φ.srcCritFinset) :
    ∃ r : Fin (Φ.numSrcCrits + 1), x ∈ Φ.srcIntervalSet r := by
  let T : Finset (Fin Φ.numSrcCrits) := Finset.univ.filter fun k ↦ x < (Φ.srcVal k).1
  by_cases hT : T.Nonempty
  · let k₀ := T.min' hT
    have hk₀ : x < (Φ.srcVal k₀).1 := (Finset.mem_filter.mp (T.min'_mem hT)).2
    by_cases h0 : k₀.1 = 0
    · refine ⟨0, ?_⟩; rw [srcIntervalSet_def, dite_eq_left (rfl : (0 : Fin _).1 = 0)]
      simpa [show k₀ = ⟨0, by have := Φ.two_le_numSrcCrits; omega⟩ from Fin.ext h0] using hk₀
    · have hk₀_pos : 0 < k₀.1 := Nat.pos_of_ne_zero h0
      let k₁ : Fin Φ.numSrcCrits := ⟨k₀.1 - 1, by omega⟩
      have hk₁_le : (Φ.srcVal k₁).1 ≤ x := not_lt.mp fun hlt ↦
        not_le.mpr (Fin.mk_lt_mk.mpr (Nat.sub_lt hk₀_pos Nat.zero_lt_one) : k₁ < k₀)
          (T.min'_le k₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      refine ⟨⟨k₀.1, Nat.lt_succ_of_lt k₀.2⟩, ?_⟩
      rw [srcIntervalSet_def, dite_eq_right h0, dite_eq_left k₀.2]
      exact ⟨lt_of_le_of_ne hk₁_le fun heq ↦ hx (heq ▸ (Φ.srcVal k₁).2), hk₀⟩
  · refine ⟨⟨Φ.numSrcCrits, Nat.lt_add_one _⟩, ?_⟩
    have hne0 : Φ.numSrcCrits ≠ 0 := by have := Φ.two_le_numSrcCrits; omega
    rw [srcIntervalSet_def, dite_eq_right hne0, dite_eq_right (lt_irrefl _)]
    let k₁ : Fin Φ.numSrcCrits := ⟨Φ.numSrcCrits - 1, by omega⟩
    have hk₁_le : (Φ.srcVal k₁).1 ≤ x :=
      not_lt.mp fun hlt ↦ hT ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    exact lt_of_le_of_ne hk₁_le fun heq ↦ hx (heq ▸ (Φ.srcVal k₁).2)

/-! ### 2. Real Sheet Assignment, Derivatives, and Monotonicity on Each Source Interval -/

/-- Real-valued restriction of `Φ.map` away from poles. -/
@[expose] def evalRealMap (x : ℝ) : ℝ :=
  (OnePoint.affineChart (Φ.map ((x : ℂ) : OnePoint ℂ))).re

theorem map_coe_of_notMem_srcCritFinset {x : ℝ} (hx : x ∉ Φ.srcCritFinset) :
    Φ.map ((x : ℂ) : OnePoint ℂ) = (((Φ.evalRealMap x : ℝ) : ℂ) : OnePoint ℂ) ∧
      Φ.evalRealMap x ∉ Φ.realValueFinset := by
  have hnc : ((x : ℂ) : OnePoint ℂ) ∉ Φ.map ⁻¹' Φ.realCritSet :=
    (Φ.mem_srcCritFinset_iff x).not.mp hx
  have hne_inf : Φ.map ((x : ℂ) : OnePoint ℂ) ≠ ∞ := fun h ↦
    hnc (by rw [Set.mem_preimage, h]; exact Φ.infty_mem_realCritSet)
  have hm_real : Φ.map ((x : ℂ) : OnePoint ℂ) ∈ RealDessin.realProjLine :=
    Φ.map_mem_realProjLine ((RealDessin.coe_mem_realProjLine_iff _).mpr (Complex.ofReal_im x))
  obtain ⟨w, hw⟩ : ∃ w : ℂ, Φ.map ((x : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) := by
    lift Φ.map ((x : ℂ) : OnePoint ℂ) to ℂ using hne_inf with w; exact ⟨w, rfl⟩
  have hw_im : w.im = 0 := (RealDessin.coe_mem_realProjLine_iff w).mp (hw ▸ hm_real)
  have hev_re : Φ.evalRealMap x = w.re := by simp [evalRealMap, hw]
  have hw_eq : Φ.map ((x : ℂ) : OnePoint ℂ) = (((Φ.evalRealMap x : ℝ) : ℂ) : OnePoint ℂ) := by
    rw [hw, hev_re]; congr 1; exact Complex.ext rfl (by simp [hw_im])
  refine ⟨hw_eq, fun hr ↦ hnc ?_⟩
  rw [Set.mem_preimage, hw_eq]
  exact Or.inr ⟨Φ.evalRealMap x, hr, rfl⟩

private theorem continuousOn_evalRealMap_of_notMem_srcCritFinset :
    ContinuousOn Φ.evalRealMap (Φ.srcCritFinset : Set ℝ)ᶜ := fun x hx ↦ by
  have hne : Φ.map ((x : ℂ) : OnePoint ℂ) ≠ ∞ := fun h ↦ hx ((Φ.mem_srcCritFinset_iff x).mpr (by
    rw [Set.mem_preimage, h]; exact Φ.infty_mem_realCritSet))
  have hsub : Φ.map ((x : ℂ) : OnePoint ℂ) ∈ (OnePoint.affineChart (𝕜 := ℂ)).source := by
    rw [OnePoint.affineChart_source]; exact hne
  have hc_map : ContinuousAt (fun t : ℝ ↦ Φ.map ((t : ℂ) : OnePoint ℂ)) x :=
    Φ.map.holomorphic.continuous.continuousAt.comp
      (OnePoint.continuous_coe.continuousAt.comp Complex.continuous_ofReal.continuousAt)
  have hc_aff :
      ContinuousAt (fun t : ℝ ↦ OnePoint.affineChart (Φ.map ((t : ℂ) : OnePoint ℂ))) x :=
    ((OnePoint.affineChart (𝕜 := ℂ)).continuousAt hsub).comp_of_eq hc_map rfl
  exact (Complex.continuous_re.continuousAt.comp hc_aff).continuousWithinAt

private theorem evalRealMap_maps_srcIntervalSet (r : Fin (Φ.numSrcCrits + 1)) :
    ∃ j : Fin (Φ.numRealVals + 1), ∀ x ∈ Φ.srcIntervalSet r,
      Φ.evalRealMap x ∈ Φ.realIntervalSet j := by
  let x₀ := Φ.srcSample r
  have hx₀_mem := Φ.srcSample_mem r
  have hx₀_nc := Φ.srcIntervalSet_notMem_srcCritFinset hx₀_mem
  obtain ⟨_, hy₀_nc⟩ := Φ.map_coe_of_notMem_srcCritFinset hx₀_nc
  obtain ⟨j, hj₀⟩ := Φ.exists_realIntervalSet_of_notMem hy₀_nc
  refine ⟨j, ?_⟩
  let _ : PreconnectedSpace (Φ.srcIntervalSet r) :=
    isPreconnected_iff_preconnectedSpace.mp (Φ.convex_srcIntervalSet r).isPreconnected
  let U : Set (Φ.srcIntervalSet r) := {x | Φ.evalRealMap x.1 ∈ Φ.realIntervalSet j}
  have hc : Continuous (fun x : Φ.srcIntervalSet r ↦ Φ.evalRealMap x.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      (Φ.continuousOn_evalRealMap_of_notMem_srcCritFinset.mono fun x hx ↦
        Φ.srcIntervalSet_notMem_srcCritFinset hx)
  have hU_open : IsOpen U := (Φ.isOpen_realIntervalSet j).preimage hc
  have hU_compl_open : IsOpen Uᶜ := by
    have hcompl : Uᶜ = (fun x : Φ.srcIntervalSet r ↦ Φ.evalRealMap x.1) ⁻¹'
        ⋃ j' ∈ ({k : Fin (Φ.numRealVals + 1) | k ≠ j} : Set _), Φ.realIntervalSet j' := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, U, Set.mem_preimage, Set.mem_iUnion,
        exists_prop]
      constructor
      · intro hnot
        obtain ⟨j', hj'⟩ := Φ.exists_realIntervalSet_of_notMem
          (Φ.map_coe_of_notMem_srcCritFinset (Φ.srcIntervalSet_notMem_srcCritFinset x.2)).2
        exact ⟨j', fun heq ↦ hnot (heq ▸ hj'), hj'⟩
      · rintro ⟨j', hj'ne, hj'⟩ hj
        exact hj'ne (Φ.realIntervalSet_eq_of_mem hj' hj)
    rw [hcompl]
    exact (isOpen_biUnion fun j' _ ↦ Φ.isOpen_realIntervalSet j').preimage hc
  have hU_clopen : IsClopen U := ⟨isOpen_compl_iff.mp hU_compl_open, hU_open⟩
  rcases isClopen_iff.mp hU_clopen with hemp | huniv
  · exact absurd (by simp [U, hemp] : ⟨x₀, hx₀_mem⟩ ∉ U) (not_not.mpr hj₀)
  · intro x hx
    have hmem : (⟨x, hx⟩ : Φ.srcIntervalSet r) ∈ U := by simp [huniv]
    exact hmem

private def srcTargetSpec (r : Fin (Φ.numSrcCrits + 1)) :
    {p : Fin (Φ.numRealVals + 1) × Φ.Sheet //
      (∀ x ∈ Φ.srcIntervalSet r, Φ.evalRealMap x ∈ Φ.realIntervalSet p.1) ∧
      (∀ (x : ℝ), x ∈ Φ.srcIntervalSet r →
        ∀ (hy : Φ.evalRealMap x ∈ Φ.realIntervalSet p.1),
        Φ.liftRealStrip p.1 p.2
          ⟨(Φ.evalRealMap x : ℂ), Φ.coe_mem_realStrip_of_mem hy⟩ =
            ((x : ℂ) : OnePoint ℂ)) ∧
      Φ.realGluePerm p.1 p.2 = p.2} := by
  classical
  let j := (Φ.evalRealMap_maps_srcIntervalSet r).choose
  have hj : ∀ x ∈ Φ.srcIntervalSet r, Φ.evalRealMap x ∈ Φ.realIntervalSet j :=
    (Φ.evalRealMap_maps_srcIntervalSet r).choose_spec
  let w_of (x : Φ.srcIntervalSet r) : Φ.realStrip j :=
    ⟨(Φ.evalRealMap x.1 : ℂ), Φ.coe_mem_realStrip_of_mem (hj x.1 x.2)⟩
  let tgt_of (x : Φ.srcIntervalSet r) :
      {p : OnePoint ℂ // Φ.map p = ((w_of x).1 : OnePoint ℂ)} :=
    ⟨((x.1 : ℂ) : OnePoint ℂ),
      (Φ.map_coe_of_notMem_srcCritFinset (Φ.srcIntervalSet_notMem_srcCritFinset x.2)).1⟩
  let s_of (x : Φ.srcIntervalSet r) : Φ.Sheet :=
    (Φ.realStripEquiv j (w_of x)).symm (tgt_of x)
  have hs_loc : IsLocallyConstant s_of := (IsLocallyConstant.iff_exists_open s_of).mpr fun x₀ ↦ by
    have hl_eq : ((x₀.1 : ℂ) : OnePoint ℂ) = Φ.liftRealStrip j (s_of x₀) (w_of x₀) := by
      rw [← Φ.realStripEquiv_apply_val]
      exact (congrArg Subtype.val
        ((Φ.realStripEquiv j (w_of x₀)).apply_symm_apply (tgt_of x₀))).symm
    obtain ⟨ε, hε, hball⟩ := Φ.ball_sec_constant (Φ.isOpen_realStrip j)
      (fun _ ↦ Φ.realStrip_notMem_branchValues) (Φ.liftRealStrip j (s_of x₀))
      (Φ.map_liftRealStrip j (s_of x₀)) (x₀.1 : ℂ) (Φ.evalRealMap x₀.1 : ℂ) (w_of x₀).2
      (tgt_of x₀).2 hl_eq
    refine ⟨Subtype.val ⁻¹' Metric.ball x₀.1 ε,
      Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hε, fun x hx ↦ ?_⟩
    have hball_x : (x.1 : ℂ) ∈ Metric.ball (x₀.1 : ℂ) ε := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, ← Real.dist_eq]
      exact Metric.mem_ball.mp hx
    obtain ⟨w', hw', hm', hx_sec⟩ := hball (x.1 : ℂ) hball_x
    have hmap_x := (Φ.map_coe_of_notMem_srcCritFinset (Φ.srcIntervalSet_notMem_srcCritFinset x.2)).1
    have hw'_eq : w' = (Φ.evalRealMap x.1 : ℂ) := OnePoint.coe_injective (hm'.symm.trans hmap_x)
    have hsec_x : ((x.1 : ℂ) : OnePoint ℂ) = Φ.liftRealStrip j (s_of x₀) (w_of x) := by
      rw [hx_sec]; exact congrArg (Φ.liftRealStrip j (s_of x₀)) (Subtype.ext hw'_eq)
    apply (Φ.realStripEquiv j (w_of x)).injective
    apply Subtype.ext
    conv_rhs => rw [Φ.realStripEquiv_apply_val, ← hsec_x]
    exact congrArg Subtype.val ((Φ.realStripEquiv j (w_of x)).apply_symm_apply (tgt_of x))
  let _ : PreconnectedSpace (Φ.srcIntervalSet r) :=
    isPreconnected_iff_preconnectedSpace.mp (Φ.convex_srcIntervalSet r).isPreconnected
  let x₀ : Φ.srcIntervalSet r := ⟨Φ.srcSample r, Φ.srcSample_mem r⟩
  let s := s_of x₀
  have hs_all : ∀ (x : ℝ) (hx : x ∈ Φ.srcIntervalSet r)
      (hy : Φ.evalRealMap x ∈ Φ.realIntervalSet j),
      Φ.liftRealStrip j s ⟨(Φ.evalRealMap x : ℂ), Φ.coe_mem_realStrip_of_mem hy⟩ =
        ((x : ℂ) : OnePoint ℂ) := fun x hx _ ↦ by
    have heq : s = s_of ⟨x, hx⟩ := hs_loc.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ _) (Set.mem_univ _)
    rw [heq, ← Φ.realStripEquiv_apply_val]
    exact congrArg Subtype.val
      ((Φ.realStripEquiv j (w_of ⟨x, hx⟩)).apply_symm_apply (tgt_of ⟨x, hx⟩))
  have hglue : Φ.realGluePerm j s = s := (Φ.realGluePerm_eq_self_iff j (hj x₀.1 x₀.2) s).mpr (by
    rw [hs_all x₀.1 x₀.2 (hj x₀.1 x₀.2)]
    exact (RealDessin.coe_mem_realProjLine_iff (x₀.1 : ℂ)).mpr (Complex.ofReal_im x₀.1))
  exact ⟨(j, s), hj, hs_all, hglue⟩

/-- Target real interval index `j` hit by `Φ` on source interval `r`. -/
def srcTargetIdx (r : Fin (Φ.numSrcCrits + 1)) : Fin (Φ.numRealVals + 1) :=
  (Φ.srcTargetSpec r).1.1

/-- Source sheet `s` covering `srcIntervalSet r` over `realIntervalSet (srcTargetIdx r)`. -/
def srcTargetSheet (r : Fin (Φ.numSrcCrits + 1)) : Φ.Sheet :=
  (Φ.srcTargetSpec r).1.2

theorem evalRealMap_mem_srcTargetIdx {r : Fin (Φ.numSrcCrits + 1)} {x : ℝ}
    (hx : x ∈ Φ.srcIntervalSet r) : Φ.evalRealMap x ∈ Φ.realIntervalSet (Φ.srcTargetIdx r) :=
  (Φ.srcTargetSpec r).2.1 x hx

theorem liftRealStrip_srcTarget {r : Fin (Φ.numSrcCrits + 1)} {x : ℝ}
    (hx : x ∈ Φ.srcIntervalSet r) (hy : Φ.evalRealMap x ∈ Φ.realIntervalSet (Φ.srcTargetIdx r)) :
    Φ.liftRealStrip (Φ.srcTargetIdx r) (Φ.srcTargetSheet r)
      ⟨(Φ.evalRealMap x : ℂ), Φ.coe_mem_realStrip_of_mem hy⟩ = ((x : ℂ) : OnePoint ℂ) :=
  (Φ.srcTargetSpec r).2.2.1 x hx hy

theorem realGluePerm_srcTarget (r : Fin (Φ.numSrcCrits + 1)) :
    Φ.realGluePerm (Φ.srcTargetIdx r) (Φ.srcTargetSheet r) = Φ.srcTargetSheet r :=
  (Φ.srcTargetSpec r).2.2.2

private theorem deriv_evalRealMap_props {r : Fin (Φ.numSrcCrits + 1)} {x : ℝ}
    (hx : x ∈ Φ.srcIntervalSet r) :
    DifferentiableAt ℝ Φ.evalRealMap x ∧
      (if Φ.inUpperSheet (Φ.srcTargetSheet r) then 0 < deriv Φ.evalRealMap x
        else deriv Φ.evalRealMap x < 0) := by
  let j := Φ.srcTargetIdx r
  let s := Φ.srcTargetSheet r
  let g : ℂ → ℂ := fun z ↦ OnePoint.affineChart (Φ.map (z : OnePoint ℂ))
  have hx_nc : x ∉ Φ.srcCritFinset := Φ.srcIntervalSet_notMem_srcCritFinset hx
  have hx_eq : Φ.map ((x : ℂ) : OnePoint ℂ) = ((Φ.evalRealMap x : ℂ) : OnePoint ℂ) :=
    (Φ.map_coe_of_notMem_srcCritFinset hx_nc).1
  have hy_mem : Φ.evalRealMap x ∈ Φ.realIntervalSet j := Φ.evalRealMap_mem_srcTargetIdx hx
  have haff_src : Φ.map ((x : ℂ) : OnePoint ℂ) ∈ (OnePoint.affineChart (𝕜 := ℂ)).source := by
    rw [OnePoint.affineChart_source, hx_eq]; exact OnePoint.coe_ne_infty _
  have hx_aff : ((x : ℂ) : OnePoint ℂ) ∈ (OnePoint.affineChart (𝕜 := ℂ)).source := by
    rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty _
  have he_atlas :
      (OnePoint.affineChart (𝕜 := ℂ)) ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) :=
    IsManifold.subset_maximalAtlas (Or.inl rfl)
  have hg_fun : (fun z ↦ OnePoint.affineChart (Φ.map (OnePoint.affineChart.symm z))) = g := by
    ext z; simp [g]
  have hg_an : AnalyticAt ℂ g (x : ℂ) := by
    have h1 := TauCeti.analyticAt_chart_comp_comp_symm (f := Φ.map) (x := (x : ℂ))
      he_atlas he_atlas hx_aff haff_src (.of_forall Φ.map.holomorphic)
    rwa [OnePoint.affineChart_coe, hg_fun] at h1
  have hmult : localMultiplicity Φ.map ((x : ℂ) : OnePoint ℂ) = 1 :=
    (Φ.map.notMem_branchValues_iff ((Φ.evalRealMap x : ℂ) : OnePoint ℂ)).mp
      (Φ.realStrip_notMem_branchValues (Φ.coe_mem_realStrip_of_mem hy_mem)) _ hx_eq
  have hord_nat : analyticOrderNatAt (fun z ↦ g z - g (x : ℂ)) (x : ℂ) = 1 := by
    have h2 := TauCeti.RiemannSurface.localMultiplicity_eq_analyticOrderNatAt (f := Φ.map)
      (x := (x : ℂ)) he_atlas he_atlas hx_aff haff_src (.of_forall Φ.map.holomorphic)
    have hsub_eq : (fun z ↦ OnePoint.affineChart (Φ.map (OnePoint.affineChart.symm z)) -
        OnePoint.affineChart (Φ.map ((x : ℂ) : OnePoint ℂ))) =
        fun z ↦ g z - g (x : ℂ) := by
      ext z; simp [g]
    rw [OnePoint.affineChart_coe, hsub_eq] at h2
    exact h2.symm.trans hmult
  have hord : analyticOrderAt (fun z ↦ g z - g (x : ℂ)) (x : ℂ) = 1 := by
    have hnt : analyticOrderAt (fun z ↦ g z - g (x : ℂ)) (x : ℂ) ≠ ⊤ := fun htop ↦ by
      simp [analyticOrderNatAt, htop] at hord_nat
    rw [← Nat.cast_analyticOrderNatAt hnt, hord_nat, Nat.cast_one]
  have hdg_ne : deriv g (x : ℂ) ≠ 0 :=
    (hg_an.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero).mp hord
  have hd_real : HasDerivAt (fun t : ℝ ↦ g (t : ℂ)) (deriv g (x : ℂ)) x :=
    hg_an.differentiableAt.hasDerivAt.comp_ofReal
  have hev_real : (fun t : ℝ ↦ g (t : ℂ)) =ᶠ[𝓝 x] fun t : ℝ ↦ (Φ.evalRealMap t : ℂ) := by
    filter_upwards [(Φ.isOpen_srcIntervalSet r).mem_nhds hx] with t ht
    have ht_eq := (Φ.map_coe_of_notMem_srcCritFinset (Φ.srcIntervalSet_notMem_srcCritFinset ht)).1
    simp [g, ht_eq]
  have hd_real' : HasDerivAt (fun t : ℝ ↦ (Φ.evalRealMap t : ℂ)) (deriv g (x : ℂ)) x :=
    hd_real.congr_of_eventuallyEq hev_real.symm
  have hd_im : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (deriv g (x : ℂ)).im x :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd_real').congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [Complex.imCLM_apply])
  have him0 : (deriv g (x : ℂ)).im = 0 := hd_im.unique (hasDerivAt_const x (0 : ℝ))
  have hd_re : HasDerivAt Φ.evalRealMap (deriv g (x : ℂ)).re x :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_real').congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simp [Complex.reCLM_apply])
  have hdg_eq : deriv g (x : ℂ) = (((deriv Φ.evalRealMap x : ℝ) : ℂ)) :=
    Complex.ext (by simp [hd_re.deriv]) (by simp [him0])
  have hdR_ne : deriv Φ.evalRealMap x ≠ 0 := fun h0 ↦ hdg_ne (by simp [hdg_eq, h0])
  refine ⟨hd_re.differentiableAt, ?_⟩
  have hslope : Tendsto (fun ε : ℝ ↦
      (g ((x : ℂ) + (ε : ℂ) * Complex.I) - g (x : ℂ)) / ((ε : ℂ) * Complex.I))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (deriv g (x : ℂ))) := by
    have ht0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * Complex.I)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc_mul : Continuous (fun ε : ℝ ↦ (ε : ℂ) * Complex.I) :=
          Complex.continuous_ofReal.mul continuous_const
        simpa using (hc_mul.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with (ε : ℝ) (hε : 0 < ε)
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') Complex.I_ne_zero
    exact ((hasDerivAt_iff_tendsto_slope_zero.mp hg_an.differentiableAt.hasDerivAt).comp ht0).congr
      fun ε ↦ by rw [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
  have hslope_im : Tendsto (fun ε : ℝ ↦ (g ((x : ℂ) + (ε : ℂ) * Complex.I)).im / ε)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (deriv Φ.evalRealMap x)) := by
    have hre : Tendsto (fun ε : ℝ ↦ (g ((x : ℂ) + (ε : ℂ) * Complex.I)).im / ε)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (deriv g (x : ℂ)).re) := by
      refine (Complex.continuous_re.continuousAt.tendsto.comp hslope).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with (ε : ℝ) (hε : 0 < ε)
      have hgx : (g (x : ℂ)).im = 0 := by simp [g, hx_eq]
      rw [Function.comp_apply, Complex.div_re, Complex.sub_im, Complex.sub_re, hgx, sub_zero]
      have him_mul : ((ε : ℂ) * Complex.I).re = 0 ∧ ((ε : ℂ) * Complex.I).im = ε := by simp
      rw [him_mul.1, him_mul.2, mul_zero, zero_div, zero_add, Complex.normSq_mul,
        Complex.normSq_ofReal, Complex.normSq_I, mul_one]
      field_simp [hε.ne']
    have hre_val : (deriv g (x : ℂ)).re = deriv Φ.evalRealMap x := by
      rw [hdg_eq, Complex.ofReal_re]
    exact hre_val ▸ hre
  obtain ⟨δ, hδ, hball⟩ := Φ.ball_sec_constant (Φ.isOpen_realStrip j)
    (fun _ ↦ Φ.realStrip_notMem_branchValues) (Φ.liftRealStrip j s) (Φ.map_liftRealStrip j s)
    (x : ℂ) (Φ.evalRealMap x : ℂ) (Φ.coe_mem_realStrip_of_mem hy_mem) hx_eq
    (Φ.liftRealStrip_srcTarget hx hy_mem).symm
  have hev_lift : ∀ᶠ (ε : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∃ (w : ℂ) (hw : w ∈ Φ.realStrip j),
        Φ.map (((x : ℂ) + (ε : ℂ) * Complex.I : ℂ) : OnePoint ℂ) = (w : OnePoint ℂ) ∧
        g ((x : ℂ) + (ε : ℂ) * Complex.I) = w ∧
        (((x : ℂ) + (ε : ℂ) * Complex.I : ℂ) : OnePoint ℂ) = Φ.liftRealStrip j s ⟨w, hw⟩ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε0, hεδ⟩
    obtain ⟨w, hw, hm, hl⟩ := hball ((x : ℂ) + (ε : ℂ) * Complex.I) (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε0.le, Complex.norm_I, mul_one]; exact hεδ)
    exact ⟨w, hw, hm, by simp [g, hm], hl⟩
  rcases lt_or_gt_of_ne hdR_ne with hlt | hgt
  · have hev_im : ∀ᶠ (ε : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (g ((x : ℂ) + (ε : ℂ) * Complex.I)).im < 0 := by
      filter_upwards [hslope_im.eventually (Iio_mem_nhds hlt),
        self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε (hε0 : 0 < ε)
      exact neg_of_div_neg_left hε hε0.le
    obtain ⟨ε, (hε0 : 0 < ε), ⟨w, hw, _, hgw, hl⟩, him_neg⟩ :=
      (Filter.Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
        (hev_lift.and hev_im)).exists
    have hw_neg : w.im < 0 := by rwa [hgw] at him_neg
    have hc := Φ.conjProj_liftRealStrip j s ⟨w, hw⟩
    rw [Φ.realGluePerm_srcTarget r] at hc
    have hcw : starRingEnd ℂ w ∈ Φ.slitUpperSet :=
      Φ.realStrip_upper_mem_slitUpperSet (Φ.conj_mem_realStrip hw) (by simpa using hw_neg)
    have hup : Φ.secUpper s ⟨starRingEnd ℂ w, hcw⟩ =
        (((x : ℂ) - (ε : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by
      rw [← Φ.liftRealStrip_eq_secUpper j s (Φ.conj_mem_realStrip hw) (by simpa using hw_neg)]
      have hc' := congrArg RealDessin.conjProj hc
      rw [RealDessin.conjProj_conjProj] at hc'
      rw [hc', ← hl, RealDessin.conjProj_coe, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I]; simp [sub_eq_add_neg]
    have hnot : Φ.secUpper s ⟨starRingEnd ℂ w, hcw⟩ ∉ RealDessin.upperHalfProj := by
      rw [hup, RealDessin.coe_mem_upperHalfProj_iff]; simp; linarith
    have hfalse : Φ.inUpperSheet s = false := by
      cases hu : Φ.inUpperSheet s
      · rfl
      · exact absurd ((Φ.secUpper_mem_upperHalfProj_iff s ⟨starRingEnd ℂ w, hcw⟩).mpr hu) hnot
    simp only [s] at hfalse; simp [hfalse, hlt]
  · have hev_im : ∀ᶠ (ε : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < (g ((x : ℂ) + (ε : ℂ) * Complex.I)).im := by
      filter_upwards [hslope_im.eventually (Ioi_mem_nhds hgt),
        self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε (hε0 : 0 < ε)
      exact (div_pos_iff_of_pos_right hε0).mp hε
    obtain ⟨ε, (hε0 : 0 < ε), ⟨w, hw, _, hgw, hl⟩, him_pos⟩ :=
      (Filter.Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
        (hev_lift.and hev_im)).exists
    have hw_pos : 0 < w.im := by rwa [hgw] at him_pos
    have hup : Φ.secUpper s ⟨w, Φ.realStrip_upper_mem_slitUpperSet hw hw_pos⟩ =
        (((x : ℂ) + (ε : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by
      rw [← Φ.liftRealStrip_eq_secUpper j s hw hw_pos, ← hl]
    have hin : Φ.secUpper s ⟨w, Φ.realStrip_upper_mem_slitUpperSet hw hw_pos⟩ ∈
        RealDessin.upperHalfProj := by
      rw [hup, RealDessin.coe_mem_upperHalfProj_iff]; simpa using hε0
    have htrue : Φ.inUpperSheet s = true := (Φ.secUpper_mem_upperHalfProj_iff s _).mp hin
    simp only [s] at htrue; simp [htrue, hgt]

theorem strictMonoOn_or_strictAntiOn_evalRealMap (r : Fin (Φ.numSrcCrits + 1)) :
    (Φ.inUpperSheet (Φ.srcTargetSheet r) = true → StrictMonoOn Φ.evalRealMap (Φ.srcIntervalSet r)) ∧
    (Φ.inUpperSheet (Φ.srcTargetSheet r) = false →
      StrictAntiOn Φ.evalRealMap (Φ.srcIntervalSet r)) := by
  have hcont : ContinuousOn Φ.evalRealMap (Φ.srcIntervalSet r) :=
    Φ.continuousOn_evalRealMap_of_notMem_srcCritFinset.mono fun x hx ↦
      Φ.srcIntervalSet_notMem_srcCritFinset hx
  refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
  · refine strictMonoOn_of_deriv_pos (Φ.convex_srcIntervalSet r) hcont fun x hx ↦ ?_
    have hd := (Φ.deriv_evalRealMap_props (interior_subset hx)).2
    simpa [ht] using hd
  · refine strictAntiOn_of_deriv_neg (Φ.convex_srcIntervalSet r) hcont fun x hx ↦ ?_
    have hd := (Φ.deriv_evalRealMap_props (interior_subset hx)).2
    simpa [hf] using hd

/-- Inverse lift from target interval `realIntervalSet (srcTargetIdx r)` back to `ℝ`. -/
def liftSrcInterval (r : Fin (Φ.numSrcCrits + 1))
    (y : Φ.realIntervalSet (Φ.srcTargetIdx r)) : ℝ :=
  (OnePoint.affineChart (Φ.liftRealStrip (Φ.srcTargetIdx r) (Φ.srcTargetSheet r)
    ⟨(y.1 : ℂ), Φ.coe_mem_realStrip_of_mem y.2⟩)).re

theorem liftSrcInterval_props (r : Fin (Φ.numSrcCrits + 1))
    (y : Φ.realIntervalSet (Φ.srcTargetIdx r)) :
    Φ.liftRealStrip (Φ.srcTargetIdx r) (Φ.srcTargetSheet r)
      ⟨(y.1 : ℂ), Φ.coe_mem_realStrip_of_mem y.2⟩ =
        (((Φ.liftSrcInterval r y : ℝ) : ℂ) : OnePoint ℂ) ∧
      Φ.liftSrcInterval r y ∈ Φ.srcIntervalSet r ∧
      Φ.evalRealMap (Φ.liftSrcInterval r y) = y.1 := by
  let j := Φ.srcTargetIdx r
  let s := Φ.srcTargetSheet r
  have hreal (u : Φ.realIntervalSet j) :
      Φ.liftRealStrip j s ⟨(u.1 : ℂ), Φ.coe_mem_realStrip_of_mem u.2⟩ ∈
        RealDessin.realProjLine :=
    (Φ.realGluePerm_eq_self_iff j u.2 s).mp (Φ.realGluePerm_srcTarget r)
  have hne_inf (u : Φ.realIntervalSet j) :
      Φ.liftRealStrip j s ⟨(u.1 : ℂ), Φ.coe_mem_realStrip_of_mem u.2⟩ ≠ ∞ := fun hinf ↦ by
    have hm := Φ.map_liftRealStrip j s ⟨(u.1 : ℂ), Φ.coe_mem_realStrip_of_mem u.2⟩
    rw [hinf] at hm
    rcases Φ.infty_mem_preimage_realCritSet with h | ⟨v, hv, hveq⟩
    · exact OnePoint.coe_ne_infty _ (hm.symm.trans h)
    · have huv : v = u.1 := by
        simpa using congrArg Complex.re (OnePoint.coe_injective (hveq.trans hm))
      exact Φ.realIntervalSet_notMem_realValueFinset u.2 (huv ▸ hv)
  have heq_coe (u : Φ.realIntervalSet j) :
      Φ.liftRealStrip j s ⟨(u.1 : ℂ), Φ.coe_mem_realStrip_of_mem u.2⟩ =
        (((Φ.liftSrcInterval r u : ℝ) : ℂ) : OnePoint ℂ) := by
    obtain ⟨w, hw⟩ : ∃ w : ℂ,
        Φ.liftRealStrip j s ⟨(u.1 : ℂ), Φ.coe_mem_realStrip_of_mem u.2⟩ = (w : OnePoint ℂ) := by
      lift Φ.liftRealStrip j s ⟨(u.1 : ℂ), Φ.coe_mem_realStrip_of_mem u.2⟩ to ℂ using
        hne_inf u with w
      exact ⟨w, rfl⟩
    have him : w.im = 0 := (RealDessin.coe_mem_realProjLine_iff w).mp (hw ▸ hreal u)
    have hre : Φ.liftSrcInterval r u = w.re := by
      dsimp only [liftSrcInterval]
      change (OnePoint.affineChart (Φ.liftRealStrip j s _)).re = w.re
      rw [hw]; simp
    rw [hw, hre]; congr 1; exact Complex.ext rfl (by simp [him])
  have hnot_crit (u : Φ.realIntervalSet j) :
      Φ.liftSrcInterval r u ∉ Φ.srcCritFinset := fun hmem ↦ by
    have hmap : Φ.map (Φ.liftRealStrip j s ⟨(u.1 : ℂ), Φ.coe_mem_realStrip_of_mem u.2⟩) =
        ((u.1 : ℂ) : OnePoint ℂ) :=
      Φ.map_liftRealStrip j s ⟨(u.1 : ℂ), Φ.coe_mem_realStrip_of_mem u.2⟩
    rw [heq_coe u] at hmap
    rcases (Φ.mem_srcCritFinset_iff _).mp hmem with hinf | ⟨v, hv, hveq⟩
    · exact OnePoint.coe_ne_infty _ (hmap.symm.trans hinf)
    · have huv : v = u.1 := by
        simpa using congrArg Complex.re (OnePoint.coe_injective (hveq.trans hmap))
      exact Φ.realIntervalSet_notMem_realValueFinset u.2 (huv ▸ hv)
  have hc_lift : Continuous (Φ.liftSrcInterval r) := by
    have hc1 : Continuous (fun u : Φ.realIntervalSet j ↦
        Φ.liftRealStrip j s ⟨(u.1 : ℂ), Φ.coe_mem_realStrip_of_mem u.2⟩) :=
      (Φ.liftRealStrip j s).continuous.comp
        (Continuous.subtype_mk (Complex.continuous_ofReal.comp continuous_subtype_val) _)
    have hc2 : Continuous (fun u : Φ.realIntervalSet j ↦
        OnePoint.affineChart (Φ.liftRealStrip j s
          ⟨(u.1 : ℂ), Φ.coe_mem_realStrip_of_mem u.2⟩)) :=
      continuous_iff_continuousAt.mpr fun u ↦
        ((OnePoint.affineChart (𝕜 := ℂ)).continuousAt (by
          rw [OnePoint.affineChart_source]; exact hne_inf u)).comp hc1.continuousAt
    exact Complex.continuous_re.comp hc2
  let _ : PreconnectedSpace (Φ.realIntervalSet j) :=
    isPreconnected_iff_preconnectedSpace.mp (Φ.convex_realIntervalSet j).isPreconnected
  let U : Set (Φ.realIntervalSet j) := {u | Φ.liftSrcInterval r u ∈ Φ.srcIntervalSet r}
  have hU_open : IsOpen U := (Φ.isOpen_srcIntervalSet r).preimage hc_lift
  have hU_compl_open : IsOpen Uᶜ := by
    have hcompl : Uᶜ = (Φ.liftSrcInterval r) ⁻¹'
        ⋃ r' ∈ ({k : Fin (Φ.numSrcCrits + 1) | k ≠ r} : Set _), Φ.srcIntervalSet r' := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, U, Set.mem_preimage, Set.mem_iUnion,
        exists_prop]
      constructor
      · intro hnot
        obtain ⟨r', hr'⟩ := Φ.exists_srcIntervalSet_of_notMem (hnot_crit u)
        exact ⟨r', fun heq ↦ hnot (heq ▸ hr'), hr'⟩
      · rintro ⟨r', hr'ne, hr'⟩ hr
        exact hr'ne (Φ.srcIntervalSet_eq_of_mem hr' hr)
    rw [hcompl]
    exact (isOpen_biUnion fun r' _ ↦ Φ.isOpen_srcIntervalSet r').preimage hc_lift
  have hU_clopen : IsClopen U := ⟨isOpen_compl_iff.mp hU_compl_open, hU_open⟩
  let x₀ := Φ.srcSample r
  let y₀ : Φ.realIntervalSet j :=
    ⟨Φ.evalRealMap x₀, Φ.evalRealMap_mem_srcTargetIdx (Φ.srcSample_mem r)⟩
  have hy₀_mem : y₀ ∈ U := by
    have hl := Φ.liftRealStrip_srcTarget (Φ.srcSample_mem r) y₀.2
    have heq : Φ.liftSrcInterval r y₀ = x₀ := by
      apply Complex.ofReal_injective; apply OnePoint.coe_injective
      exact (heq_coe y₀).symm.trans hl
    simpa [U, heq] using Φ.srcSample_mem r
  have hy_in : Φ.liftSrcInterval r y ∈ Φ.srcIntervalSet r := by
    rcases isClopen_iff.mp hU_clopen with hemp | huniv
    · exact absurd (by simp [hemp] : y₀ ∉ U) (not_not.mpr hy₀_mem)
    · have hmem : y ∈ U := by simp [huniv]
      exact hmem
  have heval : Φ.evalRealMap (Φ.liftSrcInterval r y) = y.1 := by
    have hmap := Φ.map_liftRealStrip j s ⟨(y.1 : ℂ), Φ.coe_mem_realStrip_of_mem y.2⟩
    rw [heq_coe y] at hmap
    simp [evalRealMap, hmap]
  exact ⟨heq_coe y, hy_in, heval⟩

theorem liftSrcInterval_surj_and_mono (r : Fin (Φ.numSrcCrits + 1)) :
    (∀ x ∈ Φ.srcIntervalSet r, ∃ y, Φ.liftSrcInterval r y = x) ∧
      (Φ.inUpperSheet (Φ.srcTargetSheet r) = true → StrictMono (Φ.liftSrcInterval r)) ∧
      (Φ.inUpperSheet (Φ.srcTargetSheet r) = false → StrictAnti (Φ.liftSrcInterval r)) := by
  refine ⟨fun x hx ↦ ?_, fun ht y₁ y₂ hlt ↦ ?_, fun hf y₁ y₂ hlt ↦ ?_⟩
  · refine ⟨⟨Φ.evalRealMap x, Φ.evalRealMap_mem_srcTargetIdx hx⟩, ?_⟩
    apply Complex.ofReal_injective; apply OnePoint.coe_injective
    exact (Φ.liftSrcInterval_props r _).1.symm.trans
      (Φ.liftRealStrip_srcTarget hx (Φ.evalRealMap_mem_srcTargetIdx hx))
  · by_contra hle; push Not at hle
    have hmono := (Φ.strictMonoOn_or_strictAntiOn_evalRealMap r).1 ht
    rcases eq_or_lt_of_le hle with heq | hlt'
    · have h1 := (Φ.liftSrcInterval_props r y₂).2.2
      have h2 := (Φ.liftSrcInterval_props r y₁).2.2
      rw [heq] at h1; linarith [show y₁.1 < y₂.1 from hlt]
    · have := hmono (Φ.liftSrcInterval_props r y₂).2.1 (Φ.liftSrcInterval_props r y₁).2.1 hlt'
      rw [(Φ.liftSrcInterval_props r y₂).2.2, (Φ.liftSrcInterval_props r y₁).2.2] at this
      linarith [show y₁.1 < y₂.1 from hlt]
  · by_contra hle; push Not at hle
    have hanti := (Φ.strictMonoOn_or_strictAntiOn_evalRealMap r).2 hf
    rcases eq_or_lt_of_le hle with heq | hlt'
    · have h1 := (Φ.liftSrcInterval_props r y₁).2.2
      have h2 := (Φ.liftSrcInterval_props r y₂).2.2
      rw [heq] at h1; linarith [show y₁.1 < y₂.1 from hlt]
    · have := hanti (Φ.liftSrcInterval_props r y₁).2.1 (Φ.liftSrcInterval_props r y₂).2.1 hlt'
      rw [(Φ.liftSrcInterval_props r y₁).2.2, (Φ.liftSrcInterval_props r y₂).2.2] at this
      linarith [show y₁.1 < y₂.1 from hlt]

end RealHolomorphicCover

end Papers.arxiv_2409_01651
