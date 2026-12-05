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
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Concat
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.JordanCurve
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.NonzeroDeriv

/-!
# Curve Operations, Chain Concatenation, and Coboundary-Adjusted Integer Winding

This module develops foundational operations on `PlanarCurve`s and coboundary-adjusted integer
winding numbers used across the LP-rounding formalizations of Chan, He, and Xue, *Enclosing Points
with Geometric Objects* (`arXiv:2402.17322`), unconditionally under standard Lean axioms:

- `PlanarCurve.openInterior`, `PlanarCurve.reverse`, `PlanarCurve.subarc`,
  `PlanarCurve.exists_regular_pt`, `PlanarCurve.isConnected_compl_toSet`.
- `IsCurveChain`, `concatCurve`, `ac_concatCurve`, `image_concatCurve`,
  `windingNumber_concatCurve`, `hasDerivAt_concatCurve`, `injOn_concatCurve`.
- `arcIntWind`: coboundary-adjusted integer winding `Re(windingNumber) - Δarg / (2π) ∈ ℤ`,
  with reversal antisymmetry (`arcIntWind_symm`), additivity (`arcIntWind_concat`), coboundary
  cancellation on circulations (`sum_arcIntWind_eq_re_windingNumber_of_div_zero`), and the unit
  magnitude bound `|arcIntWind| ≤ 1` for strictly `im`-monotone curves (used for semicircle-split
  disks).
-/

public section

namespace Papers.arxiv_2402_17322

open Bornology Complex Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.Contour

/-! ### Operations on `PlanarCurve` and chain concatenation -/

section CurveOps

namespace PlanarCurve

/-- The open interior `c.gamma '' (0, 1)` of a `PlanarCurve`. -/
def openInterior (c : PlanarCurve) : Set ℂ :=
  c.gamma '' Set.Ioo 0 1

@[simp]
theorem mem_openInterior_iff (c : PlanarCurve) (z : ℂ) :
    z ∈ c.openInterior ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, c.gamma t = z := by
  rfl

theorem mem_openInterior (c : PlanarCurve) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    c.gamma t ∈ c.openInterior := by
  exact ⟨t, ht, rfl⟩

theorem openInterior_subset_toSet (c : PlanarCurve) : c.openInterior ⊆ c.toSet := by
  rw [PlanarCurve.toSet_eq]
  exact Set.image_mono Set.Ioo_subset_Icc_self

theorem start_mem_toSet (c : PlanarCurve) : c.gamma 0 ∈ c.toSet := by
  rw [PlanarCurve.toSet_eq]
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

theorem end_mem_toSet (c : PlanarCurve) : c.gamma 1 ∈ c.toSet := by
  rw [PlanarCurve.toSet_eq]
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem start_ne_end (c : PlanarCurve) : c.gamma 0 ≠ c.gamma 1 := fun h ↦
  zero_ne_one (c.inj ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)

theorem start_notMem_openInterior (c : PlanarCurve) : c.gamma 0 ∉ c.openInterior := by
  rintro ⟨t, ht, heq⟩
  have := c.inj ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ heq
  linarith [ht.1]

theorem end_notMem_openInterior (c : PlanarCurve) : c.gamma 1 ∉ c.openInterior := by
  rintro ⟨t, ht, heq⟩
  have := c.inj ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ heq
  linarith [ht.2]

theorem toSet_eq_openInterior_union_endpoints (c : PlanarCurve) :
    c.toSet = c.openInterior ∪ {c.gamma 0, c.gamma 1} := by
  rw [PlanarCurve.toSet_eq]
  ext z
  simp only [openInterior, Set.mem_union, Set.mem_image, Set.mem_Icc, Set.mem_Ioo,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases eq_or_lt_of_le ht0 with rfl | h0
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le ht1 with rfl | h1
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨t, ⟨h0, h1⟩, rfl⟩
  · rintro (⟨t, ⟨h0, h1⟩, rfl⟩ | rfl | rfl)
    · exact ⟨t, ⟨h0.le, h1.le⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

theorem isConnected_openInterior (c : PlanarCurve) : IsConnected c.openInterior := by
  have hcont : ContinuousOn c.gamma (Set.Ioo 0 1) := by
    have h := c.ac.continuousOn
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at h
    exact h.mono Set.Ioo_subset_Icc_self
  exact (isConnected_Ioo (zero_lt_one' ℝ)).image c.gamma hcont

/-- Every `PlanarCurve` has an interior parameter with nonzero derivative. -/
theorem exists_regular_pt (c : PlanarCurve) :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt c.gamma v t₀ :=
  c.ac.exists_mem_Ioo_hasDerivAt_ne_zero
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, c.start_ne_end⟩

/-- The complement of a `PlanarCurve` in `ℂ` is connected (a simple arc does not separate `ℂ`). -/
theorem isConnected_compl_toSet (c : PlanarCurve) : IsConnected c.toSetᶜ := by
  have hcont : ContinuousOn c.gamma (Set.Icc 0 1) := by
    have h := c.ac.continuousOn
    rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at h
  let p : Path (c.gamma 0) (c.gamma 1) :=
    { toFun := fun t ↦ c.gamma t.1
      continuous_toFun := hcont.comp_continuous continuous_subtype_val (fun t ↦ t.2)
      source' := rfl
      target' := rfl }
  have hp_inj : Function.Injective p := fun t₁ t₂ h ↦
    Subtype.ext (c.inj t₁.2 t₂.2 h)
  have hrange : Set.range p = c.toSet := by
    rw [PlanarCurve.toSet_eq]
    ext z
    simp only [Set.mem_range, Set.mem_image, p, Path.coe_mk_mk]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, t.2, ht⟩, fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, h⟩⟩
  rw [← hrange]
  exact p.isConnected_compl_range_of_injective hp_inj

/-- Reverse orientation `t ↦ c.gamma (1 - t)` of a `PlanarCurve`. -/
def reverse (c : PlanarCurve) : PlanarCurve where
  gamma t := c.gamma (1 - t)
  ac := by
    have hθ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ 1 - t) 0 1 := by
      have heq : (fun t : ℝ ↦ (1 : ℝ) - t) = fun t ↦ (1 : ℝ) + t • (-1 : ℝ) := by
        ext t; simp [sub_eq_add_neg]
      rw [heq]
      exact TauCeti.absolutelyContinuousOnInterval_add_smul 1 (-1) 0 1
    refine c.ac.comp_antitoneOn hθ (fun _ _ _ _ hst ↦ sub_le_sub_left hst 1) fun t ht ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht ⊢
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  inj := by
    intro t₁ ht₁ t₂ ht₂ h
    have h1 : 1 - t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
    have h2 : 1 - t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
    linarith [c.inj h1 h2 h]

@[simp]
theorem reverse_gamma (c : PlanarCurve) (t : ℝ) : c.reverse.gamma t = c.gamma (1 - t) := by
  rfl

@[simp]
theorem reverse_toSet (c : PlanarCurve) : c.reverse.toSet = c.toSet := by
  rw [PlanarCurve.toSet_eq, PlanarCurve.toSet_eq]
  ext z
  simp only [reverse, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by ring_nf⟩

@[simp]
theorem reverse_openInterior (c : PlanarCurve) : c.reverse.openInterior = c.openInterior := by
  ext z
  simp only [openInterior, reverse, Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by ring_nf⟩

theorem windingNumber_reverse (c : PlanarCurve) {z : ℂ} (hz : z ∉ c.toSet) :
    windingNumber c.reverse.gamma 0 1 z = -windingNumber c.gamma 0 1 z := by
  have hθ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ (1 : ℝ) - t) 0 1 := by
    have heq : (fun t : ℝ ↦ (1 : ℝ) - t) = fun t ↦ (1 : ℝ) + t • (-1 : ℝ) := by
      ext t; simp [sub_eq_add_neg]
    rw [heq]
    exact TauCeti.absolutelyContinuousOnInterval_add_smul 1 (-1) 0 1
  have hz' : z ∉ c.gamma '' uIcc 0 1 := by
    rw [Set.uIcc_of_le (zero_le_one' ℝ), ← PlanarCurve.toSet_eq]
    exact hz
  exact c.ac.windingNumber_comp_of_antitoneOn hθ zero_le_one
    (fun _ _ _ _ hst ↦ sub_le_sub_left hst 1) (by ring) (by ring) hz'

/-- Reparametrized subarc of `c` on `[a, b] ⊆ [0, 1]` with `a < b`. -/
def subarc (c : PlanarCurve) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : PlanarCurve where
  gamma t := c.gamma (AffineMap.lineMap a b t)
  ac := by
    have hθ : AbsolutelyContinuousOnInterval (AffineMap.lineMap a b) 0 1 := by
      have heq : (AffineMap.lineMap a b : ℝ → ℝ) = fun t ↦ a + t • (b - a) := by
        ext t; rw [AffineMap.lineMap_apply_module]; simp only [smul_eq_mul]; ring
      rw [heq]
      exact TauCeti.absolutelyContinuousOnInterval_add_smul a (b - a) 0 1
    refine c.ac.comp_monotoneOn hθ ((AffineMap.lineMap_mono hab.le).monotoneOn _) fun t ht ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one' ℝ)] at ht ⊢
    rw [AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  inj := by
    intro t₁ ht₁ t₂ ht₂ h
    have hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      rw [AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have heq := c.inj (hm t₁ ht₁) (hm t₂ ht₂) h
    exact AffineMap.lineMap_injective ℝ hab.ne heq

@[simp]
theorem subarc_gamma (c : PlanarCurve) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (t : ℝ) : (c.subarc ha hab hb).gamma t = c.gamma (AffineMap.lineMap a b t) := by
  rfl

theorem subarc_toSet (c : PlanarCurve) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (c.subarc ha hab hb).toSet = c.gamma '' Set.Icc a b := by
  rw [PlanarCurve.toSet_eq]
  have hseg : AffineMap.lineMap a b '' Set.Icc (0 : ℝ) 1 = Set.Icc a b := by
    rw [← segment_eq_image_lineMap, segment_eq_uIcc, Set.uIcc_of_le hab.le]
  change (c.gamma ∘ AffineMap.lineMap a b) '' Set.Icc (0 : ℝ) 1 = c.gamma '' Set.Icc a b
  rw [Set.image_comp, hseg]

theorem subarc_openInterior (c : PlanarCurve) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (c.subarc ha hab hb).openInterior = c.gamma '' Set.Ioo a b := by
  have hseg : AffineMap.lineMap a b '' Set.Ioo (0 : ℝ) 1 = Set.Ioo a b := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo, AffineMap.lineMap_apply_module, smul_eq_mul]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · intro ⟨hax, hxb⟩
      refine ⟨(x - a) / (b - a), ⟨div_pos (by linarith) (by linarith), ?_⟩, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · have hne : b - a ≠ 0 := by linarith
        field_simp [hne]; ring
  change (c.gamma ∘ AffineMap.lineMap a b) '' Set.Ioo (0 : ℝ) 1 = c.gamma '' Set.Ioo a b
  rw [Set.image_comp, hseg]

theorem windingNumber_subarc (c : PlanarCurve) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {z : ℂ} (hz : z ∉ c.gamma '' Set.Icc a b) :
    windingNumber (c.subarc ha hab hb).gamma 0 1 z = windingNumber c.gamma a b z := by
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le (zero_le_one' ℝ)]
    exact Set.Icc_subset_Icc ha hb
  have hz' : z ∉ c.gamma '' uIcc a b := by rwa [Set.uIcc_of_le hab.le]
  exact (c.ac.mono hsub).windingNumber_comp_lineMap hz'

end PlanarCurve

/-- Chain condition for a list of `PlanarCurve`s: consecutive arcs meet endpoint-to-startpoint. -/
def IsCurveChain (L : List PlanarCurve) : Prop :=
  ∀ i (hi : i + 1 < L.length), (L[i]'(by omega)).gamma 1 = (L[i + 1]'hi).gamma 0

theorem isCurveChain_iff (L : List PlanarCurve) :
    IsCurveChain L ↔
      ∀ i (hi : i + 1 < L.length), (L[i]'(by omega)).gamma 1 = (L[i + 1]'hi).gamma 0 := by
  rfl

/-- Piecewise concatenation of a list of `PlanarCurve`s parametrized on `[0, L.length]`. -/
noncomputable def concatCurve (L : List PlanarCurve) (t : ℝ) : ℂ :=
  if t ≤ 0 then
    match L with
    | [] => 0
    | c :: _ => c.gamma 0
  else if h : ⌊t⌋₊ < L.length then
    (L[⌊t⌋₊]'h).gamma (t - (⌊t⌋₊ : ℝ))
  else
    match L.getLast? with
    | none => 0
    | some c => c.gamma 1

theorem concatCurve_apply_of_mem_Icc {L : List PlanarCurve} (hch : IsCurveChain L)
    {j : ℕ} (hj : j < L.length) {t : ℝ} (ht : t ∈ Set.Icc (j : ℝ) (j + 1 : ℝ)) :
    concatCurve L t = (L[j]'hj).gamma (t - (j : ℝ)) := by
  unfold concatCurve
  by_cases ht0 : t ≤ 0
  · have hj0 : j = 0 := by
      have : (j : ℝ) ≤ 0 := ht.1.trans ht0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg j)
    subst hj0
    have ht_eq : t = 0 := le_antisymm ht0 (by simpa using ht.1)
    subst ht_eq
    cases L with
    | nil => simp at hj
    | cons c cs => simp
  · push Not at ht0
    rw [ite_eq_right (not_le.mpr ht0)]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : ⌊(j : ℝ) + 1⌋₊ = j + 1 := by
        rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      simp only [hfl, show (j : ℝ) + 1 - (j : ℝ) = 1 by ring]
      by_cases hj1 : j + 1 < L.length
      · rw [dite_eq_left hj1]
        have hsub : (j : ℝ) + 1 - ((j + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
        rw [hsub]
        exact (hch j hj1).symm
      · rw [dite_eq_right hj1]
        have hlast : j = L.length - 1 := by omega
        have hne : L ≠ [] := by intro h; subst h; simp at hj
        rw [List.getLast?_eq_some_getLast hne]
        dsimp only
        rw [List.getLast_eq_getElem]
        congr 2
        exact hlast.symm
    · have hfl : ⌊t⌋₊ = j :=
        Nat.floor_eq_iff (lt_of_lt_of_le ht0 le_rfl |>.le) |>.mpr ⟨ht.1, hlt⟩
      simp only [hfl, hj, ↓reduceDIte]

theorem concatCurve_zero {L : List PlanarCurve} (hne : L ≠ []) :
    concatCurve L 0 = (L[0]'(List.length_pos_of_ne_nil hne)).gamma 0 := by
  cases L with
  | nil => exact absurd rfl hne
  | cons c cs => simp [concatCurve]

theorem concatCurve_length {L : List PlanarCurve} (hch : IsCurveChain L) (hne : L ≠ []) :
    concatCurve L (L.length : ℝ) =
      (L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)).gamma 1 := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hcast : ((L.length - 1 : ℕ) : ℝ) + 1 = (L.length : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hpos
  have h1 := concatCurve_apply_of_mem_Icc hch (j := L.length - 1) (by omega)
    (t := (L.length : ℝ)) ⟨by linarith, by linarith⟩
  rw [h1]
  congr 1
  linarith

theorem ac_concatCurve {L : List PlanarCurve} (hch : IsCurveChain L) :
    AbsolutelyContinuousOnInterval (concatCurve L) 0 (L.length : ℝ) := by
  have hstep : ∀ j : Fin L.length,
      AbsolutelyContinuousOnInterval (concatCurve L) (j.1 : ℝ) ((j.1 + 1 : ℕ) : ℝ) := by
    intro j
    have hθ : AbsolutelyContinuousOnInterval
        (fun t : ℝ ↦ t - (j.1 : ℝ)) (j.1 : ℝ) (j.1 + 1 : ℝ) := by
      have heq : (fun t : ℝ ↦ t - (j.1 : ℝ)) = fun t ↦ -(j.1 : ℝ) + t • (1 : ℝ) := by
        ext t; simp [sub_eq_add_neg, add_comm]
      rw [heq]
      exact TauCeti.absolutelyContinuousOnInterval_add_smul _ _ _ _
    have hcomp : AbsolutelyContinuousOnInterval
        (fun t : ℝ ↦ (L[j.1]'j.2).gamma (t - (j.1 : ℝ))) (j.1 : ℝ) (j.1 + 1 : ℝ) := by
      refine (L[j.1]'j.2).ac.comp_monotoneOn hθ
        (fun _ _ _ _ hst ↦ sub_le_sub_right hst _) fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by linarith : (j.1 : ℝ) ≤ j.1 + 1)] at ht
      rw [Set.uIcc_of_le (zero_le_one' ℝ)]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcongr : AbsolutelyContinuousOnInterval (concatCurve L) (j.1 : ℝ) (j.1 + 1 : ℝ) :=
      hcomp.congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith : (j.1 : ℝ) ≤ j.1 + 1)] at ht
        exact (concatCurve_apply_of_mem_Icc hch j.2 ht).symm
    simpa [Nat.cast_add, Nat.cast_one] using hcongr
  have hsub := AbsolutelyContinuousOnInterval.of_subdivision
    (s := fun k : Fin (L.length + 1) ↦ (k.1 : ℝ)) hstep
  simpa using hsub

theorem image_concatCurve {L : List PlanarCurve} (hch : IsCurveChain L) (hne : L ≠ []) :
    concatCurve L '' uIcc (0 : ℝ) (L.length : ℝ) = ⋃ c ∈ L, c.toSet := by
  rw [Set.uIcc_of_le (Nat.cast_nonneg L.length)]
  ext z
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_iUnion, PlanarCurve.toSet_eq]
  constructor
  · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
    by_cases htl : t = (L.length : ℝ)
    · subst htl
      have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
      refine ⟨L[L.length - 1]'(by omega), List.getElem_mem _, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      exact (concatCurve_length hch hne).symm
    · have hlt : t < (L.length : ℝ) := lt_of_le_of_ne htL htl
      have hfl_lt : ⌊t⌋₊ < L.length := (Nat.floor_lt ht0).mpr hlt
      refine ⟨L[⌊t⌋₊]'hfl_lt, List.getElem_mem _, t - (⌊t⌋₊ : ℝ),
        ⟨sub_nonneg.mpr (Nat.floor_le ht0), by linarith [Nat.lt_floor_add_one t]⟩, ?_⟩
      exact (concatCurve_apply_of_mem_Icc hch hfl_lt
        ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩).symm
  · rintro ⟨c, hc, u, hu, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    refine ⟨(j : ℝ) + u, ⟨by linarith [Nat.cast_nonneg (α := ℝ) j, hu.1], ?_⟩, ?_⟩
    · have : (j : ℝ) + 1 ≤ (L.length : ℝ) := by exact_mod_cast hj
      linarith [hu.2]
    · rw [concatCurve_apply_of_mem_Icc hch hj ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      ring_nf

theorem windingNumber_concatCurve {L : List PlanarCurve} (hch : IsCurveChain L) {z : ℂ}
    (hz : ∀ c ∈ L, z ∉ c.toSet) :
    windingNumber (concatCurve L) 0 (L.length : ℝ) z =
      (L.map fun c ↦ windingNumber c.gamma 0 1 z).sum := by
  have hac := ac_concatCurve hch
  have hpiece : ∀ j (hj : j < L.length),
      windingNumber (concatCurve L) (j : ℝ) (j + 1 : ℝ) z =
        windingNumber (L[j]'hj).gamma 0 1 z := by
    intro j hj
    have hθ : AbsolutelyContinuousOnInterval
        (fun t : ℝ ↦ t - (j : ℝ)) (j : ℝ) (j + 1 : ℝ) := by
      have heq : (fun t : ℝ ↦ t - (j : ℝ)) = fun t ↦ -(j : ℝ) + t • (1 : ℝ) := by
        ext t; simp [sub_eq_add_neg, add_comm]
      rw [heq]
      exact TauCeti.absolutelyContinuousOnInterval_add_smul _ _ _ _
    have hcj : z ∉ (L[j]'hj).gamma '' uIcc 0 1 := by
      rw [Set.uIcc_of_le (zero_le_one' ℝ), ← PlanarCurve.toSet_eq]
      exact hz _ (List.getElem_mem hj)
    have hcongr : windingNumber (concatCurve L) (j : ℝ) (j + 1 : ℝ) z =
        windingNumber ((L[j]'hj).gamma ∘ fun t : ℝ ↦ t - (j : ℝ)) (j : ℝ) (j + 1 : ℝ) z :=
      windingNumber_congr_curve fun t ht ↦ by
        have ht' : t ∈ Set.Icc (j : ℝ) (j + 1 : ℝ) := by
          rw [← Set.uIcc_of_le (by linarith : (j : ℝ) ≤ j + 1)]
          exact Set.uIoo_subset_uIcc_self ht
        exact concatCurve_apply_of_mem_Icc hch hj ht'
    rw [hcongr]
    exact (L[j]'hj).ac.windingNumber_comp_of_monotoneOn hθ (by linarith)
      (fun _ _ _ _ hst ↦ sub_le_sub_right hst _) (by ring) (by ring) hcj
  have hprefix : ∀ k (hk : k ≤ L.length),
      windingNumber (concatCurve L) 0 (k : ℝ) z =
        ((L.take k).map fun c ↦ windingNumber c.gamma 0 1 z).sum := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hsub1 : uIcc (0 : ℝ) (k : ℝ) ⊆ uIcc 0 (L.length : ℝ) := by
        rw [Set.uIcc_of_le (Nat.cast_nonneg k), Set.uIcc_of_le (Nat.cast_nonneg L.length)]
        exact Set.Icc_subset_Icc le_rfl (by exact_mod_cast (Nat.le_of_succ_le hk))
      have hsub2 : uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ uIcc 0 (L.length : ℝ) := by
        rw [Set.uIcc_of_le (by push_cast; linarith), Set.uIcc_of_le (Nat.cast_nonneg L.length)]
        exact Set.Icc_subset_Icc (Nat.cast_nonneg k) (by exact_mod_cast hk)
      have hz_all : z ∉ concatCurve L '' uIcc (0 : ℝ) (L.length : ℝ) := by
        have hne : L ≠ [] := by intro h; subst h; simp at hk
        rw [image_concatCurve hch hne]
        rintro ⟨_, ⟨c, rfl⟩, _, ⟨hc, rfl⟩, hzc⟩
        exact hz c hc hzc
      have hcat := (hac.mono hsub1).windingNumber_concat (hac.mono hsub2)
        (fun h ↦ hz_all (Set.image_mono hsub1 h)) (fun h ↦ hz_all (Set.image_mono hsub2 h))
      rw [hcat, ih (Nat.le_of_succ_le hk)]
      have htake : L.take (k + 1) = L.take k ++ [L[k]'hk] := List.take_succ_eq_append_getElem hk
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      congr 1
      simpa [Nat.cast_add, Nat.cast_one] using hpiece k hk
  simpa using hprefix L.length le_rfl

theorem hasDerivAt_concatCurve {L : List PlanarCurve} (hch : IsCurveChain L)
    {j : ℕ} (hj : j < L.length) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) {v : ℂ}
    (hd : HasDerivAt (L[j]'hj).gamma v t₀) :
    HasDerivAt (concatCurve L) v ((j : ℝ) + t₀) := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ (L[j]'hj).gamma (t - (j : ℝ))) v ((j : ℝ) + t₀) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - (j : ℝ)) (1 : ℝ) ((j : ℝ) + t₀) :=
      (hasDerivAt_id ((j : ℝ) + t₀)).sub_const (j : ℝ)
    have h2 : HasDerivAt (L[j]'hj).gamma v (((j : ℝ) + t₀) - (j : ℝ)) := by
      simpa [add_sub_cancel_left] using hd
    simpa [Function.comp_def, one_smul] using h2.scomp ((j : ℝ) + t₀) h1
  refine hcomp.congr_of_eventuallyEq ?_
  have hmem : Set.Ioo (j : ℝ) (j + 1 : ℝ) ∈ 𝓝 ((j : ℝ) + t₀) :=
    isOpen_Ioo.mem_nhds ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  filter_upwards [hmem] with t ht
  exact concatCurve_apply_of_mem_Icc hch hj ⟨ht.1.le, ht.2.le⟩

theorem injOn_concatCurve {L : List PlanarCurve} (hch : IsCurveChain L)
    (hnd_start : (L.map fun c ↦ c.gamma 0).Nodup)
    (hdisj : ∀ i (hi : i < L.length), ∀ j (hj : j < L.length), i ≠ j →
      Disjoint (L[i]'hi).openInterior (L[j]'hj).toSet) :
    Set.InjOn (concatCurve L) (Set.Ico (0 : ℝ) (L.length : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hj₁ : ⌊t₁⌋₊ < L.length := (Nat.floor_lt ht₁.1).mpr ht₁.2
  have hj₂ : ⌊t₂⌋₊ < L.length := (Nat.floor_lt ht₂.1).mpr ht₂.2
  set j₁ := ⌊t₁⌋₊
  set j₂ := ⌊t₂⌋₊
  have hu₁ : t₁ - (j₁ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht₁.1), by linarith [Nat.lt_floor_add_one t₁]⟩
  have hu₂ : t₂ - (j₂ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht₂.1), by linarith [Nat.lt_floor_add_one t₂]⟩
  rw [concatCurve_apply_of_mem_Icc hch hj₁ ⟨Nat.floor_le ht₁.1, (Nat.lt_floor_add_one t₁).le⟩,
      concatCurve_apply_of_mem_Icc hch hj₂ ⟨Nat.floor_le ht₂.1, (Nat.lt_floor_add_one t₂).le⟩]
    at heq
  by_cases hj : j₁ = j₂
  · have hu₁' : t₁ - (j₂ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← hj]; exact ⟨hu₁.1, hu₁.2.le⟩
    have heq' : (L[j₂]'hj₂).gamma (t₁ - (j₂ : ℝ)) = (L[j₂]'hj₂).gamma (t₂ - (j₂ : ℝ)) := by
      simpa [hj] using heq
    have := (L[j₂]'hj₂).inj hu₁' ⟨hu₂.1, hu₂.2.le⟩ heq'
    linarith
  · rcases eq_or_lt_of_le hu₁.1 with h01 | hpos1
    · rcases eq_or_lt_of_le hu₂.1 with h02 | hpos2
      · rw [← h01, ← h02] at heq
        have hget : (L.map fun c ↦ c.gamma 0)[j₁]'(by simpa using hj₁) =
            (L.map fun c ↦ c.gamma 0)[j₂]'(by simpa using hj₂) := by
          simpa using heq
        exact absurd ((List.Nodup.getElem_inj_iff hnd_start).mp hget) hj
      · exfalso
        exact Set.disjoint_left.mp (hdisj j₂ hj₂ j₁ hj₁ (Ne.symm hj))
          ⟨t₂ - (j₂ : ℝ), ⟨hpos2, hu₂.2⟩, rfl⟩
          (by rw [PlanarCurve.toSet_eq]; exact ⟨t₁ - (j₁ : ℝ), ⟨hu₁.1, hu₁.2.le⟩, heq⟩)
    · exfalso
      exact Set.disjoint_left.mp (hdisj j₁ hj₁ j₂ hj₂ hj)
        ⟨t₁ - (j₁ : ℝ), ⟨hpos1, hu₁.2⟩, rfl⟩
        (by rw [PlanarCurve.toSet_eq]; exact ⟨t₂ - (j₂ : ℝ), ⟨hu₂.1, hu₂.2.le⟩, heq.symm⟩)

end CurveOps

/-! ### Coboundary-adjusted integer winding `arcIntWind` -/

section ArcIntWind

private noncomputable def arcWindReal (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) : ℝ :=
  (windingNumber γ a b z).re -
    (Complex.arg (γ b - z) - Complex.arg (γ a - z)) / (2 * Real.pi)

/-- Coboundary-adjusted integer winding contribution of an oriented curve `γ` on `[a, b]` around
`z`: equals `Re (windingNumber γ a b z) - (arg (γ b - z) - arg (γ a - z)) / (2π)` whenever `γ` is
absolutely continuous on `[a, b]` and avoids `z`. -/
noncomputable def arcIntWind (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) : ℤ := by
  classical
  exact if h : ∃ k : ℤ, (k : ℝ) = arcWindReal γ a b z then Classical.choose h else 0

private theorem exists_int_eq_arcWindReal {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hz : z ∉ γ '' uIcc a b) :
    ∃ k : ℤ, (k : ℝ) = arcWindReal γ a b z := by
  have ha_ne : γ a - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hz ⟨a, left_mem_uIcc, h⟩
  have hb_ne : γ b - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hz ⟨b, right_mem_uIcc, h⟩
  have hexp := hγ.exp_two_pi_I_mul_windingNumber hz
  set W := windingNumber γ a b z
  have hnorm_eq : Real.exp (-2 * Real.pi * W.im) = ‖γ b - z‖ / ‖γ a - z‖ := by
    have h1 := congrArg (‖·‖) hexp
    rw [Complex.norm_exp, norm_div] at h1
    have hre : (2 * (Real.pi : ℂ) * Complex.I * W).re = -2 * Real.pi * W.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rwa [hre] at h1
  have hpol_a :
      γ a - z = (‖γ a - z‖ : ℂ) * Complex.exp ((Complex.arg (γ a - z) : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (γ a - z)).symm
  have hpol_b :
      γ b - z = (‖γ b - z‖ : ℂ) * Complex.exp ((Complex.arg (γ b - z) : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (γ b - z)).symm
  have hexp_split :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * W) =
        (Real.exp (-2 * Real.pi * W.im) : ℂ) *
          Complex.exp (((2 * Real.pi * W.re : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]
    · simp [Complex.mul_re, Complex.mul_im]
  rw [hexp_split, hnorm_eq] at hexp
  conv_rhs at hexp => rw [hpol_a, hpol_b]
  have hratio_ne : ((‖γ b - z‖ / ‖γ a - z‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (norm_ne_zero_iff.mpr hb_ne) (norm_ne_zero_iff.mpr ha_ne)
  have hdiv :
      ((‖γ b - z‖ : ℂ) * Complex.exp ((Complex.arg (γ b - z) : ℂ) * Complex.I)) /
        ((‖γ a - z‖ : ℂ) * Complex.exp ((Complex.arg (γ a - z) : ℂ) * Complex.I)) =
      ((‖γ b - z‖ / ‖γ a - z‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg (γ b - z) - Complex.arg (γ a - z) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    ring
  rw [hdiv] at hexp
  have hexp_eq := mul_left_cancel₀ hratio_ne hexp
  have hexp_one :
      Complex.exp (((2 * Real.pi * arcWindReal γ a b z : ℝ) : ℂ) * Complex.I) = 1 := by
    have hmul : 2 * Real.pi * arcWindReal γ a b z =
        2 * Real.pi * W.re - (Complex.arg (γ b - z) - Complex.arg (γ a - z)) := by
      dsimp only [arcWindReal, W]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
    rw [hmul, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp_eq,
      div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_one
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hpi : 0 < 2 * Real.pi := by positivity
  nlinarith

theorem arcIntWind_cast_eq {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hz : z ∉ γ '' uIcc a b) :
    (arcIntWind γ a b z : ℝ) =
      (windingNumber γ a b z).re -
        (Complex.arg (γ b - z) - Complex.arg (γ a - z)) / (2 * Real.pi) := by
  classical
  have hex := exists_int_eq_arcWindReal hγ hz
  unfold arcIntWind
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem arcIntWind_symm {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hz : z ∉ γ '' uIcc a b) :
    arcIntWind γ b a z = -arcIntWind γ a b z := by
  have hz' : z ∉ γ '' uIcc b a := by rwa [Set.uIcc_comm]
  have h1 := arcIntWind_cast_eq hγ hz
  have h2 := arcIntWind_cast_eq hγ.symm hz'
  have hws : windingNumber γ b a z = -windingNumber γ a b z :=
    windingNumber_symm (cauchyPVExistsAt_of_avoidance hγ.continuousOn
      (fun t ht heq ↦ hz ⟨t, ht, heq⟩) (hγ.intervalIntegrable_inv_sub_mul_deriv hz))
  have hreal : (arcIntWind γ b a z : ℝ) = -(arcIntWind γ a b z : ℝ) := by
    rw [h2, h1, hws, Complex.neg_re]; ring
  exact_mod_cast hreal

theorem arcIntWind_concat {γ : ℝ → ℂ} {a b c : ℝ} {z : ℂ}
    (h₁ : AbsolutelyContinuousOnInterval γ a b) (h₂ : AbsolutelyContinuousOnInterval γ b c)
    (hz₁ : z ∉ γ '' uIcc a b) (hz₂ : z ∉ γ '' uIcc b c) :
    arcIntWind γ a c z = arcIntWind γ a b z + arcIntWind γ b c z := by
  have hz₁₂ : z ∉ γ '' uIcc a c := fun ⟨t, ht, heq⟩ ↦
    (Set.uIcc_subset_uIcc_union_uIcc ht).elim
      (fun h ↦ hz₁ ⟨t, h, heq⟩) (fun h ↦ hz₂ ⟨t, h, heq⟩)
  have h1 := arcIntWind_cast_eq h₁ hz₁
  have h2 := arcIntWind_cast_eq h₂ hz₂
  have h12 := arcIntWind_cast_eq (h₁.trans h₂) hz₁₂
  have hcat := h₁.windingNumber_concat h₂ hz₁ hz₂
  have hreal : (arcIntWind γ a c z : ℝ) = (arcIntWind γ a b z : ℝ) + (arcIntWind γ b c z : ℝ) := by
    rw [h12, h1, h2, hcat, Complex.add_re]; ring
  exact_mod_cast hreal

theorem arcIntWind_eq_windingNumber_of_closed {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) (hz : z ∉ γ '' uIcc a b) :
    (arcIntWind γ a b z : ℂ) = windingNumber γ a b z := by
  obtain ⟨k, hk⟩ := hγ.exists_int_windingNumber hclosed hz
  have h1 := arcIntWind_cast_eq hγ hz
  rw [hk, hclosed, sub_self, zero_div, sub_zero, Complex.intCast_re] at h1
  have heq : arcIntWind γ a b z = k := by exact_mod_cast h1
  rw [heq, hk]

theorem arcIntWind_reverse (c : PlanarCurve) {z : ℂ} (hz : z ∉ c.toSet) :
    arcIntWind c.reverse.gamma 0 1 z = -arcIntWind c.gamma 0 1 z := by
  have hz1 : z ∉ c.gamma '' uIcc 0 1 := by
    rw [Set.uIcc_of_le (zero_le_one' ℝ), ← PlanarCurve.toSet_eq]; exact hz
  have hz2 : z ∉ c.reverse.gamma '' uIcc 0 1 := by
    rw [Set.uIcc_of_le (zero_le_one' ℝ), ← PlanarCurve.toSet_eq, PlanarCurve.reverse_toSet]
    exact hz
  have h1 := arcIntWind_cast_eq c.ac hz1
  have h2 := arcIntWind_cast_eq c.reverse.ac hz2
  have hwr := c.windingNumber_reverse hz
  have hreal : (arcIntWind c.reverse.gamma 0 1 z : ℝ) = -(arcIntWind c.gamma 0 1 z : ℝ) := by
    rw [h2, h1, hwr, Complex.neg_re]
    simp only [PlanarCurve.reverse, sub_zero, sub_self]
    ring
  exact_mod_cast hreal

theorem arcIntWind_subarc (c : PlanarCurve) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {z : ℂ} (hz : z ∉ c.gamma '' Set.Icc a b) :
    arcIntWind (c.subarc ha hab hb).gamma 0 1 z = arcIntWind c.gamma a b z := by
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le (zero_le_one' ℝ)]
    exact Set.Icc_subset_Icc ha hb
  have hz1 : z ∉ c.gamma '' uIcc a b := by rwa [Set.uIcc_of_le hab.le]
  have hz2 : z ∉ (c.subarc ha hab hb).gamma '' uIcc 0 1 := by
    rwa [Set.uIcc_of_le (zero_le_one' ℝ), ← PlanarCurve.toSet_eq, c.subarc_toSet ha hab hb]
  have h1 := arcIntWind_cast_eq (c.ac.mono hsub) hz1
  have h2 := arcIntWind_cast_eq (c.subarc ha hab hb).ac hz2
  have hws := c.windingNumber_subarc ha hab hb hz
  have hreal : (arcIntWind (c.subarc ha hab hb).gamma 0 1 z : ℝ) =
      (arcIntWind c.gamma a b z : ℝ) := by
    rw [h2, h1, hws]
    simp only [PlanarCurve.subarc, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  exact_mod_cast hreal

/-- On any AC arc lying inside the slit plane shifted by `z`, `arcIntWind = 0`. -/
theorem arcIntWind_eq_zero_of_slitPlane {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hslit : ∀ t ∈ uIcc a b, γ t - z ∈ Complex.slitPlane) :
    arcIntWind γ a b z = 0 := by
  have hz : z ∉ γ '' uIcc a b := by
    rintro ⟨t, ht, heq⟩
    have h0 := hslit t ht
    rw [heq, sub_self] at h0
    exact Complex.zero_notMem_slitPlane h0
  let f : ℝ → ℂ := fun t ↦ (γ t - z)⁻¹ * deriv γ t
  let A : ℝ → ℂ := fun t ↦ ∫ v in a..t, f v
  have hf : IntervalIntegrable f volume a b := hγ.intervalIntegrable_inv_sub_mul_deriv hz
  have hA : AbsolutelyContinuousOnInterval A a b :=
    hf.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hsub : AbsolutelyContinuousOnInterval (fun t ↦ γ t - z) a b :=
    hγ.fun_sub (LipschitzWith.const (α := ℝ) z).lipschitzOnWith.absolutelyContinuousOnInterval
  have hlog : AbsolutelyContinuousOnInterval (fun t ↦ Complex.log (γ t - z)) a b :=
    hsub.comp_of_contDiffAt (φ := Complex.log) fun w hw ↦ by
      rcases hw with ⟨t, ht, rfl⟩
      exact (Complex.contDiffAt_log (hslit t ht) (n := 1)).restrict_scalars ℝ
  have hdiff_ac : AbsolutelyContinuousOnInterval (fun t ↦ Complex.log (γ t - z) - A t) a b :=
    hlog.fun_sub hA
  have hzero : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun t ↦ Complex.log (γ t - z) - A t) 0 t := by
    filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
      hf.ae_hasDerivAt_integral] with t hdt hAt ht
    have h1 : HasDerivAt (fun s ↦ γ s - z) (deriv γ t) t := (hdt ht).hasDerivAt.sub_const z
    have hlogd : HasDerivAt Complex.log (γ t - z)⁻¹ (γ t - z) :=
      Complex.hasDerivAt_log (hslit t ht)
    have h2 : HasDerivAt (fun s ↦ Complex.log (γ s - z)) ((γ t - z)⁻¹ * deriv γ t) t := by
      have hfd := (hlogd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
      simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, mul_comm] using hfd
    have h3 : HasDerivAt A ((γ t - z)⁻¹ * deriv γ t) t := hAt ht a left_mem_uIcc
    convert h2.sub h3 using 1
    rw [sub_self]
  obtain ⟨C, hC⟩ := hdiff_ac.const_of_ae_hasDerivAt_zero hzero
  have ha := hC a left_mem_uIcc
  have hb := hC b right_mem_uIcc
  have ha0 : A a = 0 := by simp [A]
  have hAb : A b = Complex.log (γ b - z) - Complex.log (γ a - z) := by
    have : Complex.log (γ b - z) - A b = Complex.log (γ a - z) := by
      rw [hb, ← ha, ha0, sub_zero]
    linear_combination -this
  have hw : windingNumber γ a b z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Complex.log (γ b - z) - Complex.log (γ a - z)) := by
    rw [hγ.windingNumber_eq_integral hz]
    exact congrArg _ hAb
  have hre : (windingNumber γ a b z).re =
      (Complex.arg (γ b - z) - Complex.arg (γ a - z)) / (2 * Real.pi) := by
    rw [hw]
    have hinv : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ = -(Complex.I / (2 * (Real.pi : ℂ))) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
      simp [Complex.I_sq]
    rw [hinv, neg_mul, Complex.neg_re, div_eq_mul_inv, mul_assoc, Complex.I_mul_re,
      mul_comm ((2 * (Real.pi : ℂ))⁻¹), ← div_eq_mul_inv]
    have hdiv : ((Complex.log (γ b - z) - Complex.log (γ a - z)) / (2 * (Real.pi : ℂ))).im =
        (Complex.log (γ b - z) - Complex.log (γ a - z)).im / (2 * Real.pi) := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_im]
    rw [hdiv, Complex.sub_im, Complex.log_im, Complex.log_im]
    ring
  have hcast := arcIntWind_cast_eq hγ hz
  rw [hre, sub_self] at hcast
  exact_mod_cast hcast

/-- Any AC arc whose imaginary part is strictly monotone on `[a, b]` has
`|arcIntWind γ a b z| ≤ 1`. -/
theorem abs_arcIntWind_le_one_of_im_strictMonoOn {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hz : z ∉ γ '' Set.Icc a b)
    (hmono : StrictMonoOn (fun t ↦ (γ t).im) (Set.Icc a b)) :
    |arcIntWind γ a b z| ≤ 1 := by
  have hz_u : z ∉ γ '' uIcc a b := by rwa [Set.uIcc_of_le hab]
  by_cases hex : ∃ t₀ ∈ Set.Icc a b, (γ t₀).im = z.im
  · obtain ⟨t₀, ht₀, ht₀_im⟩ := hex
    let f : ℝ → ℂ := fun t ↦ (γ t - z)⁻¹ * deriv γ t
    let A : ℝ → ℂ := fun t ↦ ∫ v in a..t, f v
    have hf : IntervalIntegrable f volume a b := hγ.intervalIntegrable_inv_sub_mul_deriv hz_u
    have hA_cont : ContinuousOn A (Set.Icc a b) := by
      have h := (hf.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
      rwa [Set.uIcc_of_le hab] at h
    have hcont_t₀ : ContinuousWithinAt A (Set.Icc a b) t₀ := hA_cont t₀ ht₀
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hball_nhds : Metric.ball (A t₀) (Real.pi / 2) ∈ 𝓝 (A t₀) :=
      Metric.ball_mem_nhds _ (by positivity)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont_t₀ hball_nhds)
    set tL : ℝ := max a (t₀ - δ / 2)
    set tR : ℝ := min b (t₀ + δ / 2)
    have htL_mem : tL ∈ Set.Icc a b :=
      ⟨le_max_left _ _, max_le hab (by linarith [ht₀.2])⟩
    have htR_mem : tR ∈ Set.Icc a b :=
      ⟨le_min hab (by linarith [ht₀.1]), min_le_left _ _⟩
    have htL_le : tL ≤ t₀ := max_le ht₀.1 (by linarith)
    have htR_ge : t₀ ≤ tR := le_min ht₀.2 (by linarith)
    have htL_ball : dist (A tL) (A t₀) < Real.pi / 2 := by
      refine hδ_ball ⟨?_, htL_mem⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right a (t₀ - δ / 2)], by linarith⟩
    have htR_ball : dist (A tR) (A t₀) < Real.pi / 2 := by
      refine hδ_ball ⟨?_, htR_mem⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [min_le_right b (t₀ + δ / 2)]⟩
    have hsub_L : uIcc a tL ⊆ uIcc a b := by
      rw [Set.uIcc_of_le htL_mem.1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc le_rfl htL_mem.2
    have hsub_M : uIcc tL tR ⊆ uIcc a b := by
      rw [Set.uIcc_of_le (htL_le.trans htR_ge), Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc htL_mem.1 htR_mem.2
    have hsub_R : uIcc tR b ⊆ uIcc a b := by
      rw [Set.uIcc_of_le htR_mem.2, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc htR_mem.1 le_rfl
    have hL0 : arcIntWind γ a tL z = 0 := by
      rcases eq_or_lt_of_le htL_mem.1 with heq | hlt
      · rw [← heq]
        have hcast := arcIntWind_cast_eq (hγ.mono hsub_L) (fun h ↦ hz_u (Set.image_mono hsub_L h))
        rw [← heq, windingNumber_same] at hcast
        simp only [Complex.zero_re, sub_self, zero_div] at hcast
        exact_mod_cast hcast
      · refine arcIntWind_eq_zero_of_slitPlane (hγ.mono hsub_L) fun t ht ↦ ?_
        rw [Set.uIcc_of_le htL_mem.1] at ht
        have ht_lt : t < t₀ := by
          have : tL = t₀ - δ / 2 :=
            max_eq_right (by by_contra h; push Not at h; linarith [max_eq_left h.le])
          linarith [ht.2]
        exact Complex.mem_slitPlane_iff.mpr (Or.inr fun him ↦ by
          have h1 := hmono ⟨ht.1, ht.2.trans htL_mem.2⟩ ht₀ ht_lt
          simp only [Complex.sub_im] at him; linarith)
    have hR0 : arcIntWind γ tR b z = 0 := by
      rcases eq_or_lt_of_le htR_mem.2 with heq | hlt
      · rw [heq]
        have hcast := arcIntWind_cast_eq (hγ.mono hsub_R) (fun h ↦ hz_u (Set.image_mono hsub_R h))
        rw [heq, windingNumber_same] at hcast
        simp only [Complex.zero_re, sub_self, zero_div] at hcast
        exact_mod_cast hcast
      · refine arcIntWind_eq_zero_of_slitPlane (hγ.mono hsub_R) fun t ht ↦ ?_
        rw [Set.uIcc_of_le htR_mem.2] at ht
        have ht_gt : t₀ < t := by
          have : tR = t₀ + δ / 2 :=
            min_eq_right (by by_contra h; push Not at h; linarith [min_eq_left h.le])
          linarith [ht.1]
        exact Complex.mem_slitPlane_iff.mpr (Or.inr fun him ↦ by
          have h1 := hmono ht₀ ⟨htR_mem.1.trans ht.1, ht.2⟩ ht_gt
          simp only [Complex.sub_im] at him; linarith)
    have hM_bound : |arcIntWind γ tL tR z| ≤ 1 := by
      have hzM : z ∉ γ '' uIcc tL tR := fun h ↦ hz_u (Set.image_mono hsub_M h)
      have hcast := arcIntWind_cast_eq (hγ.mono hsub_M) hzM
      have hwind_eq :
          windingNumber γ tL tR z = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (A tR - A tL) := by
        rw [(hγ.mono hsub_M).windingNumber_eq_integral hzM]
        congr 1
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hf.mono_set hsub_L) (hf.mono_set hsub_M)
        exact eq_sub_of_add_eq' hadd
      have hnorm_diff : ‖A tR - A tL‖ < Real.pi := by
        calc ‖A tR - A tL‖
            = dist (A tR) (A tL) := (dist_eq_norm _ _).symm
          _ ≤ dist (A tR) (A t₀) + dist (A t₀) (A tL) := dist_triangle _ _ _
          _ = dist (A tR) (A t₀) + dist (A tL) (A t₀) := by rw [dist_comm (A t₀)]
          _ < Real.pi / 2 + Real.pi / 2 := add_lt_add htR_ball htL_ball
          _ = Real.pi := by ring
      have hre_lt : |(windingNumber γ tL tR z).re| < 1 / 2 := by
        calc |(windingNumber γ tL tR z).re|
            ≤ ‖windingNumber γ tL tR z‖ := Complex.abs_re_le_norm _
          _ = ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * ‖A tR - A tL‖ := by rw [hwind_eq, norm_mul]
          _ = (2 * Real.pi)⁻¹ * ‖A tR - A tL‖ := by
              rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
                Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
          _ < (2 * Real.pi)⁻¹ * Real.pi := mul_lt_mul_of_pos_left hnorm_diff (by positivity)
          _ = 1 / 2 := by field_simp [Real.pi_ne_zero]
      have harg_le :
          |(Complex.arg (γ tR - z) - Complex.arg (γ tL - z)) / (2 * Real.pi)| ≤ 1 := by
        rw [abs_div, abs_of_pos hpi_pos, div_le_one hpi_pos, abs_le]
        have hR1 := Complex.neg_pi_lt_arg (γ tR - z)
        have hR2 := Complex.arg_le_pi (γ tR - z)
        have hL1 := Complex.neg_pi_lt_arg (γ tL - z)
        have hL2 := Complex.arg_le_pi (γ tL - z)
        exact ⟨by linarith, by linarith⟩
      have habs_lt : |(arcIntWind γ tL tR z : ℝ)| < 2 := by
        rw [hcast]
        calc |(windingNumber γ tL tR z).re -
              (Complex.arg (γ tR - z) - Complex.arg (γ tL - z)) / (2 * Real.pi)|
            ≤ |(windingNumber γ tL tR z).re| +
                |(Complex.arg (γ tR - z) - Complex.arg (γ tL - z)) / (2 * Real.pi)| :=
              abs_sub _ _
          _ < 1 / 2 + 1 := by linarith
          _ < 2 := by norm_num
      have hint_lt : |arcIntWind γ tL tR z| < 2 := by exact_mod_cast habs_lt
      omega
    have hcat1 := arcIntWind_concat (hγ.mono hsub_L) (hγ.mono hsub_M)
      (fun h ↦ hz_u (Set.image_mono hsub_L h)) (fun h ↦ hz_u (Set.image_mono hsub_M h))
    have hcat2 := arcIntWind_concat ((hγ.mono hsub_L).trans (hγ.mono hsub_M)) (hγ.mono hsub_R)
      (fun h ↦ hz_u (Set.image_mono (by
        rw [Set.uIcc_of_le (htL_mem.1.trans (htL_le.trans htR_ge)), Set.uIcc_of_le hab]
        exact Set.Icc_subset_Icc le_rfl htR_mem.2) h))
      (fun h ↦ hz_u (Set.image_mono hsub_R h))
    rw [hcat2, hcat1, hL0, hR0, zero_add, add_zero]
    exact hM_bound
  · push Not at hex
    have h0 : arcIntWind γ a b z = 0 := by
      refine arcIntWind_eq_zero_of_slitPlane hγ fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      exact Complex.mem_slitPlane_iff.mpr (Or.inr fun him ↦ by
        simp only [Complex.sub_im] at him
        exact hex t ht (sub_eq_zero.mp him))
    simp [h0]

/-- Any AC arc whose imaginary part is strictly antitone on `[a, b]` has
`|arcIntWind γ a b z| ≤ 1`. -/
theorem abs_arcIntWind_le_one_of_im_strictAntiOn {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hz : z ∉ γ '' Set.Icc a b)
    (hanti : StrictAntiOn (fun t ↦ (γ t).im) (Set.Icc a b)) :
    |arcIntWind γ a b z| ≤ 1 := by
  let γ' : ℝ → ℂ := fun t ↦ γ (-t)
  have hθ : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ -t) (-b) (-a) := by
    have heq : (fun t : ℝ ↦ -t) = fun t ↦ (0 : ℝ) + t • (-1 : ℝ) := by ext t; simp
    rw [heq]
    exact TauCeti.absolutelyContinuousOnInterval_add_smul 0 (-1) (-b) (-a)
  have hγ' : AbsolutelyContinuousOnInterval γ' (-b) (-a) := by
    refine hγ.comp_antitoneOn hθ (fun _ _ _ _ hst ↦ neg_le_neg hst) fun t ht ↦ ?_
    rw [Set.uIcc_of_le (neg_le_neg hab)] at ht
    rw [Set.uIcc_of_le hab]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hz' : z ∉ γ' '' Set.Icc (-b) (-a) := by
    rintro ⟨t, ht, rfl⟩
    exact hz ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  have hmono' : StrictMonoOn (fun t ↦ (γ' t).im) (Set.Icc (-b) (-a)) := by
    intro s hs t ht hst
    exact hanti ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (neg_lt_neg hst)
  have hbnd := abs_arcIntWind_le_one_of_im_strictMonoOn (neg_le_neg hab) hγ' hz' hmono'
  have hz_u : z ∉ γ '' uIcc a b := by rwa [Set.uIcc_of_le hab]
  have hz'_u : z ∉ γ' '' uIcc (-b) (-a) := by rwa [Set.uIcc_of_le (neg_le_neg hab)]
  have hwr : windingNumber γ' (-b) (-a) z = -windingNumber γ a b z :=
    hγ.windingNumber_comp_of_antitoneOn hθ (neg_le_neg hab)
      (fun _ _ _ _ hst ↦ neg_le_neg hst) (neg_neg b) (neg_neg a) hz_u
  have hreal : (arcIntWind γ' (-b) (-a) z : ℝ) = -(arcIntWind γ a b z : ℝ) := by
    rw [arcIntWind_cast_eq hγ' hz'_u, arcIntWind_cast_eq hγ hz_u, hwr, Complex.neg_re]
    simp only [γ', neg_neg]
    ring
  have hint : arcIntWind γ' (-b) (-a) z = -arcIntWind γ a b z := by exact_mod_cast hreal
  rw [hint, abs_neg] at hbnd
  exact hbnd

/-- Coboundary cancellation: for any vertex-balanced integer circulation `c` on a finite family of
`PlanarCurve`s avoiding `z`, the `arcIntWind` sum equals the real part of the `windingNumber`
sum. -/
theorem sum_arcIntWind_eq_re_windingNumber_of_div_zero {ι : Type*} (G : Finset ι)
    (arc : ι → PlanarCurve) (c : ι → ℤ)
    (hdiv : ∀ v : ℂ, ∑ i ∈ G,
      ((if (arc i).gamma 0 = v then c i else 0) -
       (if (arc i).gamma 1 = v then c i else 0)) = 0)
    {z : ℂ} (hz : ∀ i ∈ G, z ∉ (arc i).toSet) :
    (∑ i ∈ G, c i * arcIntWind (arc i).gamma 0 1 z : ℝ) =
      (∑ i ∈ G, (c i : ℂ) * windingNumber (arc i).gamma 0 1 z).re := by
  classical
  let V : Finset ℂ := G.biUnion fun i ↦ {(arc i).gamma 0, (arc i).gamma 1}
  have hterm : ∀ i ∈ G,
      ((c i * arcIntWind (arc i).gamma 0 1 z : ℤ) : ℝ) =
        ((c i : ℂ) * windingNumber (arc i).gamma 0 1 z).re -
        (c i : ℝ) * (Complex.arg ((arc i).gamma 1 - z) - Complex.arg ((arc i).gamma 0 - z)) /
          (2 * Real.pi) := by
    intro i hi
    have hzi : z ∉ (arc i).gamma '' uIcc 0 1 := by
      rw [Set.uIcc_of_le (zero_le_one' ℝ), ← PlanarCurve.toSet_eq]; exact hz i hi
    have hcast := arcIntWind_cast_eq (arc i).ac hzi
    push_cast
    rw [hcast]
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
    ring
  rw [show (∑ i ∈ G, c i * arcIntWind (arc i).gamma 0 1 z : ℝ) =
      ∑ i ∈ G, ((c i * arcIntWind (arc i).gamma 0 1 z : ℤ) : ℝ) by push_cast; rfl]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Complex.re_sum]
  suffices hcob : ∑ i ∈ G,
      (c i : ℝ) * (Complex.arg ((arc i).gamma 1 - z) - Complex.arg ((arc i).gamma 0 - z)) /
        (2 * Real.pi) = 0 by
    rw [hcob, sub_zero]
  have h1 : ∑ i ∈ G,
      (c i : ℝ) * (Complex.arg ((arc i).gamma 1 - z) - Complex.arg ((arc i).gamma 0 - z)) /
        (2 * Real.pi) =
      -(∑ v ∈ V, (Complex.arg (v - z) / (2 * Real.pi)) *
        (∑ i ∈ G, ((if (arc i).gamma 0 = v then (c i : ℝ) else 0) -
          (if (arc i).gamma 1 = v then (c i : ℝ) else 0)))) := by
    have hinner : ∀ v ∈ V, (Complex.arg (v - z) / (2 * Real.pi)) *
        (∑ i ∈ G, ((if (arc i).gamma 0 = v then (c i : ℝ) else 0) -
          (if (arc i).gamma 1 = v then (c i : ℝ) else 0))) =
        ∑ i ∈ G, (Complex.arg (v - z) / (2 * Real.pi)) *
          ((if (arc i).gamma 0 = v then (c i : ℝ) else 0) -
           (if (arc i).gamma 1 = v then (c i : ℝ) else 0)) :=
      fun _ _ ↦ Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h0V : (arc i).gamma 0 ∈ V := Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩
    have h1V : (arc i).gamma 1 ∈ V := Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩
    have hs0 : ∑ v ∈ V, (Complex.arg (v - z) / (2 * Real.pi)) *
        (if (arc i).gamma 0 = v then (c i : ℝ) else 0) =
        (Complex.arg ((arc i).gamma 0 - z) / (2 * Real.pi)) * (c i : ℝ) := by
      rw [Finset.sum_eq_single ((arc i).gamma 0)]
      · simp
      · intro v _ hne; simp [hne.symm]
      · intro hn; exact absurd h0V hn
    have hs1 : ∑ v ∈ V, (Complex.arg (v - z) / (2 * Real.pi)) *
        (if (arc i).gamma 1 = v then (c i : ℝ) else 0) =
        (Complex.arg ((arc i).gamma 1 - z) / (2 * Real.pi)) * (c i : ℝ) := by
      rw [Finset.sum_eq_single ((arc i).gamma 1)]
      · simp
      · intro v _ hne; simp [hne.symm]
      · intro hn; exact absurd h1V hn
    have hdist : ∑ v ∈ V, (Complex.arg (v - z) / (2 * Real.pi)) *
        ((if (arc i).gamma 0 = v then (c i : ℝ) else 0) -
         (if (arc i).gamma 1 = v then (c i : ℝ) else 0)) =
        (∑ v ∈ V, (Complex.arg (v - z) / (2 * Real.pi)) *
          (if (arc i).gamma 0 = v then (c i : ℝ) else 0)) -
        (∑ v ∈ V, (Complex.arg (v - z) / (2 * Real.pi)) *
          (if (arc i).gamma 1 = v then (c i : ℝ) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdist, hs0, hs1]
    ring
  rw [h1, neg_eq_zero]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hd : (∑ i ∈ G, ((if (arc i).gamma 0 = v then (c i : ℝ) else 0) -
      (if (arc i).gamma 1 = v then (c i : ℝ) else 0))) = 0 := by
    have h := congrArg (Int.cast (R := ℝ)) (hdiv v)
    simpa [apply_ite (Int.cast (R := ℝ))] using h
  rw [hd, mul_zero]

/-- No open ball `ball z r` (`r > 0`) is contained in a single `PlanarCurve` trace. -/
theorem exists_mem_ball_notMem_planarCurve (c : PlanarCurve) {z : ℂ} {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ Metric.ball z r, w ∉ c.toSet := by
  by_contra hall
  push Not at hall
  have hr2 : 0 < r / 2 := half_pos hr
  have hC : TauCeti.IsJordanCurve (Metric.sphere z (r / 2)) := by
    have hcirc := (TauCeti.absolutelyContinuousOnInterval_circleMap z (r / 2) 0 (2 * Real.pi))
      |>.isJordanCurve_image_uIcc (by positivity) (by simp [circleMap])
        (fun s hs t ht heq ↦ by
          simp only [circleMap, add_right_inj] at heq
          have hr_ne : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2.ne'
          have hexp := mul_left_cancel₀ hr_ne heq
          obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
          have him := congrArg Complex.im hk
          simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
            Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero,
            sub_zero] at him
          have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [hs.1, ht.2, Real.pi_pos]
          have h2 : (k : ℝ) < 1 := by nlinarith [hs.2, ht.1, Real.pi_pos]
          have hk0 : k = 0 := by
            have : (-1 : ℤ) < k := by exact_mod_cast h1
            have : k < (1 : ℤ) := by exact_mod_cast h2
            omega
          subst hk0; simp at him; linarith)
    have himg : circleMap z (r / 2) '' uIcc 0 (2 * Real.pi) = Metric.sphere z (r / 2) := by
      rw [Set.uIcc_of_le (by positivity)]
      ext w
      simp only [Set.mem_image, Set.mem_Icc, Metric.mem_sphere, Complex.dist_eq]
      constructor
      · rintro ⟨θ, -, rfl⟩
        simp [circleMap, Complex.norm_exp_ofReal_mul_I, hr.le]
      · intro hw
        let θ0 := Complex.arg (w - z)
        let θ := if 0 ≤ θ0 then θ0 else θ0 + 2 * Real.pi
        have hθ_mem : θ ∈ Set.Icc 0 (2 * Real.pi) := by
          dsimp only [θ]
          split_ifs with h0
          · exact ⟨h0, (Complex.arg_le_pi _).trans (by linarith [Real.pi_pos])⟩
          · push Not at h0
            exact ⟨by linarith [Complex.neg_pi_lt_arg (w - z)], by linarith⟩
        refine ⟨θ, hθ_mem, ?_⟩
        have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ0 : ℂ) * Complex.I) := by
          dsimp only [θ]
          split_ifs
          · rfl
          · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
              Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
        simp only [circleMap, hexp_eq, ← hw, θ0, Complex.norm_mul_exp_arg_mul_I]
        ring
    rwa [himg] at hcirc
  have hsph_sub : Metric.sphere z (r / 2) ⊆ c.toSet := fun w hw ↦
    hall w (by rw [Metric.mem_ball]; rw [Metric.mem_sphere] at hw; linarith)
  have hcont : ContinuousOn c.gamma (Set.Icc 0 1) := by
    have h := c.ac.continuousOn
    rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at h
  let f : Set.Icc (0 : ℝ) 1 → c.toSet := fun t ↦
    ⟨c.gamma t.1, c.toSet_eq ▸ ⟨t.1, t.2, rfl⟩⟩
  have hf_cont : Continuous f :=
    (hcont.comp_continuous continuous_subtype_val (fun t ↦ t.2)).subtype_mk _
  have hf_bij : Function.Bijective f :=
    ⟨fun t₁ t₂ h ↦ Subtype.ext (c.inj t₁.2 t₂.2 (congrArg Subtype.val h)),
     fun ⟨w, hw⟩ ↦ by
       rw [c.toSet_eq] at hw
       obtain ⟨t, ht, rfl⟩ := hw
       exact ⟨⟨t, ht⟩, rfl⟩⟩
  let eHomeo : Set.Icc (0 : ℝ) 1 ≃ₜ c.toSet :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  let ψ : Metric.sphere z (r / 2) → ℝ := fun w ↦
    (eHomeo.symm ⟨w.1, hsph_sub w.2⟩).1
  have hψ_cont : Continuous ψ :=
    continuous_subtype_val.comp (eHomeo.symm.continuous.comp
      (continuous_subtype_val.subtype_mk (fun w : Metric.sphere z (r / 2) ↦ hsph_sub w.2)))
  have : ConnectedSpace (Metric.sphere z (r / 2)) :=
    isConnected_iff_connectedSpace.mp hC.isConnected
  have : CompactSpace (Metric.sphere z (r / 2)) :=
    isCompact_iff_compactSpace.mp hC.isCompact
  have hS_conn : IsConnected (Set.range ψ) := isConnected_range hψ_cont
  have hS_comp : IsCompact (Set.range ψ) := isCompact_range hψ_cont
  obtain ⟨a, ha_mem, ha_min⟩ := hS_comp.exists_isMinOn hS_conn.nonempty continuousOn_id
  obtain ⟨b, hb_mem, hb_max⟩ := hS_comp.exists_isMaxOn hS_conn.nonempty continuousOn_id
  have hab : a ≤ b := ha_min hb_mem
  have hS_eq : Set.range ψ = Set.Icc a b :=
    Set.Subset.antisymm (fun t ht ↦ ⟨ha_min ht, hb_max ht⟩)
      (hS_conn.isPreconnected.Icc_subset ha_mem hb_mem)
  have hsph_eq : Metric.sphere z (r / 2) = c.gamma '' Set.Icc a b := by
    rw [← hS_eq]
    ext w
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · intro hw
      refine ⟨ψ ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, ?_⟩
      have h1 : f (eHomeo.symm ⟨w, hsph_sub hw⟩) = ⟨w, hsph_sub hw⟩ :=
        eHomeo.apply_symm_apply ⟨w, hsph_sub hw⟩
      exact congrArg Subtype.val h1
    · rintro ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
      have h1 : f (eHomeo.symm ⟨u, hsph_sub hu⟩) = ⟨u, hsph_sub hu⟩ :=
        eHomeo.apply_symm_apply ⟨u, hsph_sub hu⟩
      have h2 : c.gamma (ψ ⟨u, hu⟩) = u := congrArg Subtype.val h1
      rwa [h2]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Set.Icc_self, Set.image_singleton] at hsph_eq
    exact hC.not_subsingleton (hsph_eq ▸ Set.subsingleton_singleton)
  · have ha0 : 0 ≤ a := by obtain ⟨u, rfl⟩ := ha_mem; exact (eHomeo.symm _).2.1
    have hb1 : b ≤ 1 := by obtain ⟨u, rfl⟩ := hb_mem; exact (eHomeo.symm _).2.2
    have hsub_conn := (c.subarc ha0 hlt hb1).isConnected_compl_toSet
    rw [PlanarCurve.subarc_toSet, ← hsph_eq] at hsub_conn
    exact hC.not_isPreconnected_compl hsub_conn.isPreconnected

end ArcIntWind

end Papers.arxiv_2402_17322
