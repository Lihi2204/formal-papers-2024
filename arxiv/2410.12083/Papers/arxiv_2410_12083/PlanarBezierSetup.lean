module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12083.CanonicalOrder
public import Papers.arxiv_2410_12083.PlanarCurves

import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Cubic Bézier Drawing Construction, Geometry, and Contour Primitives

Defines the gap-interpolating port parameterization `slotParam`, the four orthogonal port
isometries (`isoPortR`, `isoPortL`, `isoPortMR`, `isoPortML`), edge classification on a
canonical ordering, the cubic Bézier drawing `planarBezierDrawing`, and proves regularity,
`[0, 16 n] × [0, 8 n]` integer grid bounds, the `24 √n` global curvature bound, and the
monotone `(u, v)` contour primitives used for planarity induction.
-/

public section

open scoped Real InnerProductSpace EuclideanSpace
open EuclideanGeometry Set

namespace Papers.arxiv_2410_12083

/-! ### 1. Monotone Port-Slot Parameterization with Gap Interpolation -/

section SlotParameterization

/-- Assigns a parameter `k ∈ (0, 1)` to each element `a` of a finite port set `S` ordered by a
strict order `lt`, placing elements satisfying `isReal` on exact grid slots `i / (d + 1)`
(`1 ≤ i ≤ d`) and interpolating non-real (dummy) elements strictly inside the open gaps between
real slots. -/
@[expose] noncomputable def slotParam {α : Type*}
    (S : Finset α) (isReal : α → Prop) [DecidablePred isReal]
    (lt : α → α → Prop) [DecidableRel lt] (d : ℕ) (a : α) : ℝ :=
  let c := (S.filter fun x ↦ isReal x ∧ lt x a).card
  let pos := (S.filter fun x ↦ lt x a).card
  if isReal a then
    ((c + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)
  else
    ((c : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) +
      ((pos + 1 : ℕ) : ℝ) / (((S.card + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ))

/-- Internal helper lemma `slotParam_mem_Ioo` for Section 4 planar Bézier construction. -/
lemma slotParam_mem_Ioo {α : Type*}
    (S : Finset α) (isReal : α → Prop) [DecidablePred isReal]
    (lt : α → α → Prop) [DecidableRel lt] (hirr : ∀ x, ¬ lt x x)
    {d : ℕ} (hd : (S.filter isReal).card ≤ d) {a : α} (ha : a ∈ S) :
    slotParam S isReal lt d a ∈ Ioo (0 : ℝ) 1 := by
  unfold slotParam
  set c := (S.filter fun x ↦ isReal x ∧ lt x a).card
  set pos := (S.filter fun x ↦ lt x a).card
  have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hS1 : (0 : ℝ) < ((S.card + 1 : ℕ) : ℝ) := by positivity
  have hpos_lt : pos < S.card := by
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ S, fun heq ↦ ?_⟩
    have : a ∈ S.filter (fun x ↦ lt x a) := by rw [heq]; exact ha
    exact hirr a (Finset.mem_filter.mp this).2
  by_cases hR : isReal a
  · simp only [hR, ↓reduceIte]
    have hc_lt : c < (S.filter isReal).card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
      · have : a ∈ S.filter (fun x ↦ isReal x ∧ lt x a) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨ha, hR⟩
        exact hirr a (Finset.mem_filter.mp this).2.2
    have hc1_le : c + 1 ≤ d := by omega
    refine ⟨div_pos (by positivity) hd1, ?_⟩
    rw [div_lt_one hd1]
    exact_mod_cast (show c + 1 < d + 1 by omega)
  · simp only [hR, ↓reduceIte]
    have hc_le : c ≤ d :=
      (Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩).trans hd
    have hfrac_pos : 0 < ((pos + 1 : ℕ) : ℝ) / (((S.card + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) :=
      div_pos (by positivity) (mul_pos hS1 hd1)
    have hfrac_lt : ((pos + 1 : ℕ) : ℝ) / (((S.card + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) <
        1 / ((d + 1 : ℕ) : ℝ) := by
      rw [div_lt_div_iff₀ (mul_pos hS1 hd1) hd1]
      have h1 : ((pos + 1 : ℕ) : ℝ) < ((S.card + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : pos + 1 < S.card + 1)
      nlinarith
    have hc_le' : ((c : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hc_le
    have hlo : 0 ≤ ((c : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) := div_nonneg (by positivity) hd1.le
    refine ⟨by linarith, ?_⟩
    have hsum : ((c : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) + 1 / ((d + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hd1]
      push_cast; linarith
    linarith

/-- Internal helper lemma `slotParam_strictMono` for Section 4 planar Bézier construction. -/
lemma slotParam_strictMono {α : Type*}
    (S : Finset α) (isReal : α → Prop) [DecidablePred isReal]
    (lt : α → α → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (d : ℕ) {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : lt a b) :
    slotParam S isReal lt d a < slotParam S isReal lt d b := by
  unfold slotParam
  set ca := (S.filter fun x ↦ isReal x ∧ lt x a).card
  set cb := (S.filter fun x ↦ isReal x ∧ lt x b).card
  set pa := (S.filter fun x ↦ lt x a).card
  set pb := (S.filter fun x ↦ lt x b).card
  have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hS1 : (0 : ℝ) < ((S.card + 1 : ℕ) : ℝ) := by positivity
  have hca_le_cb : ca ≤ cb := Finset.card_le_card fun x hx ↦ by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, htrans hx.2.2 hab⟩
  have hpa_lt_pb : pa < pb := Finset.card_lt_card <| by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, htrans hx.2 hab⟩, fun heq ↦ ?_⟩
    have : a ∈ S.filter (fun x ↦ lt x a) := by rw [heq]; exact Finset.mem_filter.mpr ⟨ha, hab⟩
    exact hirr a (Finset.mem_filter.mp this).2
  have hpb_lt_S : pb < S.card := Finset.card_lt_card <| by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ S, fun heq ↦ ?_⟩
    have : b ∈ S.filter (fun x ↦ lt x b) := by rw [heq]; exact hb
    exact hirr b (Finset.mem_filter.mp this).2
  have hca_lt_cb_of_real : isReal a → ca < cb := fun hRa ↦ Finset.card_lt_card <| by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, htrans hx.2.2 hab⟩, fun heq ↦ ?_⟩
    have : a ∈ S.filter (fun x ↦ isReal x ∧ lt x a) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨ha, hRa, hab⟩
    exact hirr a (Finset.mem_filter.mp this).2.2
  have hfrac_pos : ∀ p : ℕ, 0 < ((p + 1 : ℕ) : ℝ) / (((S.card + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) :=
    fun _ ↦ div_pos (by positivity) (mul_pos hS1 hd1)
  have hfrac_lt : ∀ p : ℕ, p < S.card →
      ((p + 1 : ℕ) : ℝ) / (((S.card + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) <
        1 / ((d + 1 : ℕ) : ℝ) := fun p hp ↦ by
    rw [div_lt_div_iff₀ (mul_pos hS1 hd1) hd1]
    have h1 : ((p + 1 : ℕ) : ℝ) < ((S.card + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p + 1 < S.card + 1)
    nlinarith
  by_cases hRa : isReal a <;> by_cases hRb : isReal b
  · simp only [hRa, hRb, ↓reduceIte]
    have hlt := hca_lt_cb_of_real hRa
    exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : ca + 1 < cb + 1)) hd1
  · simp only [hRa, hRb, ↓reduceIte]
    have hlt := hca_lt_cb_of_real hRa
    have h1 : ((ca + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ ((cb : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : ca + 1 ≤ cb)) hd1.le
    linarith [hfrac_pos pb]
  · simp only [hRa, hRb, ↓reduceIte]
    have h1 : ((ca : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) + 1 / ((d + 1 : ℕ) : ℝ) ≤
        ((cb + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by push_cast; exact_mod_cast (by omega : ca + 1 ≤
        cb + 1)) hd1.le
    linarith [hfrac_lt pa (by omega)]
  · simp only [hRa, hRb, ↓reduceIte]
    by_cases hceq : ca = cb
    · rw [hceq]
      have h1 : ((pa + 1 : ℕ) : ℝ) / (((S.card + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) <
          ((pb + 1 : ℕ) : ℝ) / (((S.card + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) :=
        div_lt_div_of_pos_right (by exact_mod_cast (by omega : pa + 1 < pb + 1)) (mul_pos hS1 hd1)
      linarith
    · have hclt : ca + 1 ≤ cb := by omega
      have h1 : ((ca : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) + 1 / ((d + 1 : ℕ) : ℝ) ≤
          ((cb : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hclt) hd1.le
      linarith [hfrac_lt pa (by omega), hfrac_pos pb]

/-- Internal helper lemma `slotParam_real_bounds` for Section 4 planar Bézier construction. -/
lemma slotParam_real_bounds {α : Type*}
    (S : Finset α) (isReal : α → Prop) [DecidablePred isReal]
    (lt : α → α → Prop) [DecidableRel lt] (hirr : ∀ x, ¬ lt x x)
    {d : ℕ} (hd : (S.filter isReal).card ≤ d) {a : α} (ha : a ∈ S) (hRa : isReal a) :
    1 / ((d + 1 : ℕ) : ℝ) ≤ slotParam S isReal lt d a ∧
      slotParam S isReal lt d a ≤ (d : ℝ) / ((d + 1 : ℕ) : ℝ) := by
  unfold slotParam; simp only [hRa, ↓reduceIte]
  set c := (S.filter fun x ↦ isReal x ∧ lt x a).card
  have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hc_lt : c < (S.filter isReal).card := Finset.card_lt_card <| by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩, fun heq ↦ ?_⟩
    have : a ∈ S.filter (fun x ↦ isReal x ∧ lt x a) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨ha, hRa⟩
    exact hirr a (Finset.mem_filter.mp this).2.2
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ c + 1 by omega)) hd1.le,
    div_le_div_of_nonneg_right (by exact_mod_cast (show c + 1 ≤ d by omega)) hd1.le⟩

/-- Internal helper lemma `slotParam_real_gap` for Section 4 planar Bézier construction. -/
lemma slotParam_real_gap {α : Type*}
    (S : Finset α) (isReal : α → Prop) [DecidablePred isReal]
    (lt : α → α → Prop) [DecidableRel lt]
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (d : ℕ) {a b : α} (ha : a ∈ S) (hRa : isReal a) (hRb : isReal b) (hab : lt a b) :
    1 / ((d + 1 : ℕ) : ℝ) ≤ slotParam S isReal lt d b - slotParam S isReal lt d a := by
  unfold slotParam; simp only [hRa, hRb, ↓reduceIte]
  set ca := (S.filter fun x ↦ isReal x ∧ lt x a).card
  set cb := (S.filter fun x ↦ isReal x ∧ lt x b).card
  have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hlt : ca < cb := Finset.card_lt_card <| by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, htrans hx.2.2 hab⟩, fun heq ↦ ?_⟩
    have : a ∈ S.filter (fun x ↦ isReal x ∧ lt x a) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨ha, hRa, hab⟩
    exact hirr a (Finset.mem_filter.mp this).2.2
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ hd1.le
  have : ((ca + 1 : ℕ) : ℝ) + 1 ≤ ((cb + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : ca + 1 + 1 ≤ cb + 1)
  linarith

end SlotParameterization

/-! ### 2. Coordinate Frames and the Four Port Isometries -/

section PortFrames

/-- Diagonal coordinate `u(x, y) = x - y`. -/
@[expose] def uCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0 - p 1

/-- Explicit coordinate formula for `uCoord`. -/
lemma uCoord_eq_sub (p : EuclideanSpace ℝ (Fin 2)) : uCoord p = p 0 - p 1 := rfl

/-- Diagonal coordinate `v(x, y) = x + y`. -/
@[expose] def vCoord (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0 + p 1

/-- Explicit coordinate formula for `vCoord`. -/
lemma vCoord_eq_add (p : EuclideanSpace ℝ (Fin 2)) : vCoord p = p 0 + p 1 := rfl

/-- Integer diagonal coordinate `u = x - y` in a shift state. -/
@[expose] def uInt {n : ℕ} (st : CanonicalOrdering.ShiftState n) (w : Fin n) : ℤ :=
  (st.x w : ℤ) - (st.y w : ℤ)

/-- Explicit coordinate formula for `uInt`. -/
lemma uInt_eq_sub {n : ℕ} (st : CanonicalOrdering.ShiftState n) (w : Fin n) :
    uInt st w = (st.x w : ℤ) - (st.y w : ℤ) := rfl

/-- Integer diagonal coordinate `v = x + y` in a shift state. -/
@[expose] def vInt {n : ℕ} (st : CanonicalOrdering.ShiftState n) (w : Fin n) : ℤ :=
  (st.x w : ℤ) + (st.y w : ℤ)

/-- Explicit coordinate formula for `vInt`. -/
lemma vInt_eq_add {n : ℕ} (st : CanonicalOrdering.ShiftState n) (w : Fin n) :
    vInt st w = (st.x w : ℤ) + (st.y w : ℤ) := rfl

/-- Cast identity for `uInt` in `ℝ`. -/
lemma uInt_cast {n : ℕ} (st : CanonicalOrdering.ShiftState n) (w : Fin n) :
    (uInt st w : ℝ) = (st.x w : ℝ) - (st.y w : ℝ) := by
  simp [uInt]

/-- Cast identity for `vInt` in `ℝ`. -/
lemma vInt_cast {n : ℕ} (st : CanonicalOrdering.ShiftState n) (w : Fin n) :
    (vInt st w : ℝ) = (st.x w : ℝ) + (st.y w : ℝ) := by
  simp [vInt]

/-- The origin `mkPt 0 0` equals `0` in `ℝ²`. -/
lemma mkPt_zero_zero : mkPt 0 0 = 0 := by
  apply mkPt_ext <;> simp

/-- Identity linear isometry for `Port R` (`(x, y) ↦ (x, y)`). -/
@[expose] noncomputable def isoPortR :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.refl ℝ _

/-- Horizontal reflection `(x, y) ↦ (-x, y)` for `Port L`. -/
@[expose] noncomputable def isoPortL :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := mkPt (-p 0) (p 1)
  invFun p := mkPt (-p 0) (p 1)
  map_add' p q := by
    apply mkPt_ext
    · simp only [PiLp.add_apply, mkPt_zero]; ring
    · simp only [PiLp.add_apply, mkPt_one]
  map_smul' c p := by apply mkPt_ext <;> simp
  left_inv p := by apply mkPt_ext <;> simp
  right_inv p := by apply mkPt_ext <;> simp
  norm_map' p := by
    change ‖mkPt (-p 0) (p 1)‖ = ‖p‖
    have hsq : ‖mkPt (-p 0) (p 1)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_mkPt, ← mkPt_eta p, norm_sq_mkPt]; simp
    nlinarith [norm_nonneg (mkPt (-p 0) (p 1)), norm_nonneg p]

/-- Clockwise quarter-turn `(x, y) ↦ (y, -x)` for `Port M-R`. -/
@[expose] noncomputable def isoPortMR :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := mkPt (p 1) (-p 0)
  invFun p := mkPt (-p 1) (p 0)
  map_add' p q := by
    apply mkPt_ext
    · simp only [PiLp.add_apply, mkPt_zero]
    · simp only [PiLp.add_apply, mkPt_one]; ring
  map_smul' c p := by apply mkPt_ext <;> simp
  left_inv p := by apply mkPt_ext <;> simp
  right_inv p := by apply mkPt_ext <;> simp
  norm_map' p := by
    change ‖mkPt (p 1) (-p 0)‖ = ‖p‖
    have hsq : ‖mkPt (p 1) (-p 0)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_mkPt, ← mkPt_eta p, norm_sq_mkPt]; simp; ring
    nlinarith [norm_nonneg (mkPt (p 1) (-p 0)), norm_nonneg p]

/-- Anti-diagonal reflection `(x, y) ↦ (-y, -x)` for `Port M-L`. -/
@[expose] noncomputable def isoPortML :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := mkPt (-p 1) (-p 0)
  invFun p := mkPt (-p 1) (-p 0)
  map_add' p q := by apply mkPt_ext <;> (simp only [PiLp.add_apply, mkPt_zero, mkPt_one]; ring)
  map_smul' c p := by apply mkPt_ext <;> simp
  left_inv p := by apply mkPt_ext <;> simp
  right_inv p := by apply mkPt_ext <;> simp
  norm_map' p := by
    change ‖mkPt (-p 1) (-p 0)‖ = ‖p‖
    have hsq : ‖mkPt (-p 1) (-p 0)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sq_mkPt, ← mkPt_eta p, norm_sq_mkPt]; simp; ring
    nlinarith [norm_nonneg (mkPt (-p 1) (-p 0)), norm_nonneg p]

/-- Internal helper lemma `isoPortR_apply` for Section 4 planar Bézier construction. -/
lemma isoPortR_apply (p : EuclideanSpace ℝ (Fin 2)) : isoPortR p = p := rfl
/-- Internal helper lemma `isoPortL_zero` for Section 4 planar Bézier construction. -/
lemma isoPortL_zero (p : EuclideanSpace ℝ (Fin 2)) : isoPortL p 0 = -p 0 := rfl
/-- Internal helper lemma `isoPortL_one` for Section 4 planar Bézier construction. -/
lemma isoPortL_one (p : EuclideanSpace ℝ (Fin 2)) : isoPortL p 1 = p 1 := rfl
/-- Internal helper lemma `isoPortL_invol` for Section 4 planar Bézier construction. -/
lemma isoPortL_invol (p : EuclideanSpace ℝ (Fin 2)) : isoPortL (isoPortL p) = p :=
  isoPortL.right_inv p
/-- Internal helper lemma `isoPortMR_zero` for Section 4 planar Bézier construction. -/
lemma isoPortMR_zero (p : EuclideanSpace ℝ (Fin 2)) : isoPortMR p 0 = p 1 := rfl
/-- Internal helper lemma `isoPortMR_one` for Section 4 planar Bézier construction. -/
lemma isoPortMR_one (p : EuclideanSpace ℝ (Fin 2)) : isoPortMR p 1 = -p 0 := rfl
/-- Internal helper lemma `isoPortMR_symm_zero` for Section 4 planar Bézier construction. -/
lemma isoPortMR_symm_zero (p : EuclideanSpace ℝ (Fin 2)) : isoPortMR.symm p 0 = -p 1 := rfl
/-- Internal helper lemma `isoPortMR_symm_one` for Section 4 planar Bézier construction. -/
lemma isoPortMR_symm_one (p : EuclideanSpace ℝ (Fin 2)) : isoPortMR.symm p 1 = p 0 := rfl
/-- Internal helper lemma `isoPortML_zero` for Section 4 planar Bézier construction. -/
lemma isoPortML_zero (p : EuclideanSpace ℝ (Fin 2)) : isoPortML p 0 = -p 1 := rfl
/-- Internal helper lemma `isoPortML_one` for Section 4 planar Bézier construction. -/
lemma isoPortML_one (p : EuclideanSpace ℝ (Fin 2)) : isoPortML p 1 = -p 0 := rfl
/-- Internal helper lemma `isoPortML_invol` for Section 4 planar Bézier construction. -/
lemma isoPortML_invol (p : EuclideanSpace ℝ (Fin 2)) : isoPortML (isoPortML p) = p :=
  isoPortML.right_inv p

end PortFrames

/-! ### 3. Edge Classification and Cubic Bézier Construction on a Canonical Ordering -/

section CanonicalDrawingConstruction

variable {V : Type*} {T : SimpleGraph V}

/-- Vertex position in `ℝ²` assigned by `C.finalShift`. -/
@[expose] def shiftPt (C : CanonicalOrdering T) (w : Fin C.n) : EuclideanSpace ℝ (Fin 2) :=
  mkPt (C.finalShift.x w : ℝ) (C.finalShift.y w : ℝ)

@[simp]
lemma shiftPt_zero (C : CanonicalOrdering T) (w : Fin C.n) :
    shiftPt C w 0 = (C.finalShift.x w : ℝ) := rfl

@[simp]
lemma shiftPt_one (C : CanonicalOrdering T) (w : Fin C.n) :
    shiftPt C w 1 = (C.finalShift.y w : ℝ) := rfl

/-- Explicit `mkPt` characterization of `shiftPt`. -/
lemma shiftPt_eq_mkPt (C : CanonicalOrdering T) (w : Fin C.n) :
    shiftPt C w = mkPt (C.finalShift.x w : ℝ) (C.finalShift.y w : ℝ) := rfl

/-- `(a, b)` (`a < b`) is the base edge `(0, 1)`. -/
@[expose] def IsBaseEdge {n : ℕ} (a b : Fin n) : Prop := a.1 = 0 ∧ b.1 = 1

/-- `(a, b)` (`a < b`) is a left contour edge (`Port R(a) → Free L(b)`). -/
@[expose] def IsLeftEdge (C : CanonicalOrdering T) (a b : Fin C.n) : Prop :=
  (a.1 = 0 ∧ b.1 = 2) ∨ (3 ≤ b.1 ∧ (C.contour (b.1 - 1))[C.p b.1]? = some a)

/-- `(a, b)` (`a < b`) is a right contour edge (`Port L(a) → Free R(b)`). -/
@[expose] def IsRightEdge (C : CanonicalOrdering T) (a b : Fin C.n) : Prop :=
  (a.1 = 1 ∧ b.1 = 2) ∨ (3 ≤ b.1 ∧ (C.contour (b.1 - 1))[C.q b.1]? = some a)

/-- `(a, b)` (`a < b`) is an inner edge (`Port M(b) → Free M(a)`). -/
@[expose] def IsInnerEdge (C : CanonicalOrdering T) (a b : Fin C.n) : Prop :=
  3 ≤ b.1 ∧ ∃ r : ℕ, C.p b.1 < r ∧ r < C.q b.1 ∧ (C.contour (b.1 - 1))[r]? = some a

/-- Internal helper lemma `isLeftEdge_lt` for Section 4 planar Bézier construction. -/
lemma isLeftEdge_lt (C : CanonicalOrdering T) {a b : Fin C.n}
    (h : IsLeftEdge C a b) : a.1 < b.1 := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, hget⟩
  · omega
  · have hmem : a ∈ C.contour (b.1 - 1) := List.mem_of_getElem? hget
    have := C.mem_contour_le (b.1 - 1) (by omega) (by omega) a hmem
    omega

/-- Internal helper lemma `isRightEdge_lt` for Section 4 planar Bézier construction. -/
lemma isRightEdge_lt (C : CanonicalOrdering T) {a b : Fin C.n}
    (h : IsRightEdge C a b) : a.1 < b.1 := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, hget⟩
  · omega
  · have hmem : a ∈ C.contour (b.1 - 1) := List.mem_of_getElem? hget
    have := C.mem_contour_le (b.1 - 1) (by omega) (by omega) a hmem
    omega

/-- Internal helper lemma `isInnerEdge_lt` for Section 4 planar Bézier construction. -/
lemma isInnerEdge_lt (C : CanonicalOrdering T) {a b : Fin C.n}
    (h : IsInnerEdge C a b) : a.1 < b.1 := by
  rcases h with ⟨hb, r, _, _, hget⟩
  have hmem : a ∈ C.contour (b.1 - 1) := List.mem_of_getElem? hget
  have := C.mem_contour_le (b.1 - 1) (by omega) (by omega) a hmem
  omega

/-- Internal helper lemma `isLeftEdge_adj` for Section 4 planar Bézier construction. -/
lemma isLeftEdge_adj (C : CanonicalOrdering T) {a b : Fin C.n}
    (h : IsLeftEdge C a b) : T.Adj (C.equiv a) (C.equiv b) := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, hget⟩
  · have ha' : a = ⟨0, by omega⟩ := Fin.ext ha
    have hb' : b = ⟨2, by omega⟩ := Fin.ext hb
    rw [ha', hb']; exact C.adj_02
  · have hlt := isLeftEdge_lt C (Or.inr ⟨hb, hget⟩)
    have hpq := C.pq_bounds (b.1 - 1) (by omega) (by omega)
    have hEq : b = ⟨b.1, b.2⟩ := rfl
    rw [hEq]
    exact ((C.adj_iff_mem_slice b.1 hb b.2 a hlt).mpr ⟨C.p b.1, le_rfl,
      by simpa [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] using hpq.1.le, hget⟩).symm

/-- Internal helper lemma `isRightEdge_adj` for Section 4 planar Bézier construction. -/
lemma isRightEdge_adj (C : CanonicalOrdering T) {a b : Fin C.n}
    (h : IsRightEdge C a b) : T.Adj (C.equiv a) (C.equiv b) := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, hget⟩
  · have ha' : a = ⟨1, by omega⟩ := Fin.ext ha
    have hb' : b = ⟨2, by omega⟩ := Fin.ext hb
    rw [ha', hb']; exact C.adj_12
  · have hlt := isRightEdge_lt C (Or.inr ⟨hb, hget⟩)
    have hpq := C.pq_bounds (b.1 - 1) (by omega) (by omega)
    have hEq : b = ⟨b.1, b.2⟩ := rfl
    rw [hEq]
    exact ((C.adj_iff_mem_slice b.1 hb b.2 a hlt).mpr ⟨C.q b.1,
      by simpa [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] using hpq.1.le, le_rfl, hget⟩).symm

/-- Internal helper lemma `isInnerEdge_adj` for Section 4 planar Bézier construction. -/
lemma isInnerEdge_adj (C : CanonicalOrdering T) {a b : Fin C.n}
    (h : IsInnerEdge C a b) : T.Adj (C.equiv a) (C.equiv b) := by
  rcases h with ⟨hb, r, hr1, hr2, hget⟩
  have hlt := isInnerEdge_lt C ⟨hb, r, hr1, hr2, hget⟩
  have hEq : b = ⟨b.1, b.2⟩ := rfl
  rw [hEq]
  exact ((C.adj_iff_mem_slice b.1 hb b.2 a hlt).mpr ⟨r, hr1.le, hr2.le, hget⟩).symm

/-- Internal helper lemma `edge_classify` for Section 4 planar Bézier construction. -/
lemma edge_classify (C : CanonicalOrdering T) {a b : Fin C.n} (hlt : a.1 < b.1)
    (hadj : T.Adj (C.equiv a) (C.equiv b)) :
    IsBaseEdge a b ∨ IsLeftEdge C a b ∨ IsRightEdge C a b ∨ IsInnerEdge C a b := by
  by_cases hb1 : b.1 = 1
  · exact Or.inl ⟨by omega, hb1⟩
  · by_cases hb2 : b.1 = 2
    · by_cases ha0 : a.1 = 0
      · exact Or.inr (Or.inl (Or.inl ⟨ha0, hb2⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨by omega, hb2⟩)))
    · have hb3 : 3 ≤ b.1 := by omega
      obtain ⟨r, hr1, hr2, hget⟩ := (C.adj_iff_mem_slice b.1 hb3 b.2 a hlt).mp hadj.symm
      by_cases hrp : r = C.p b.1
      · subst hrp; exact Or.inr (Or.inl (Or.inr ⟨hb3, hget⟩))
      · by_cases hrq : r = C.q b.1
        · subst hrq; exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hb3, hget⟩)))
        · exact Or.inr (Or.inr (Or.inr ⟨hb3, r, by omega, by omega, hget⟩))

/-- Internal helper lemma `not_left_and_right` for Section 4 planar Bézier construction. -/
lemma not_left_and_right (C : CanonicalOrdering T) {a b : Fin C.n}
    (hL : IsLeftEdge C a b) (hR : IsRightEdge C a b) : False := by
  rcases hL with ⟨ha1, hb1⟩ | ⟨hb1, hget1⟩ <;> rcases hR with ⟨ha2, hb2⟩ | ⟨hb2, hget2⟩
  · omega
  · omega
  · omega
  · have hnd := C.contour_nodup (b.1 - 1) (by omega) (by omega)
    have hpq := C.pq_bounds (b.1 - 1) (by omega) (by omega)
    have hp_lt : C.p b.1 < (C.contour (b.1 - 1)).length := by
      have := hpq.1; have := hpq.2
      simp only [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] at *
      omega
    have hq_lt : C.q b.1 < (C.contour (b.1 - 1)).length := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] using hpq.2
    rw [List.getElem?_eq_getElem hp_lt, Option.some.injEq] at hget1
    rw [List.getElem?_eq_getElem hq_lt, Option.some.injEq] at hget2
    have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨C.p b.1, hp_lt⟩) (a₂ := ⟨C.q b.1, hq_lt⟩) (hget1.trans hget2.symm))
    have hpq1 : C.p b.1 < C.q b.1 := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] using hpq.1
    dsimp at hidx; omega

/-- Internal helper lemma `not_left_and_inner` for Section 4 planar Bézier construction. -/
lemma not_left_and_inner (C : CanonicalOrdering T) {a b : Fin C.n}
    (hL : IsLeftEdge C a b) (hI : IsInnerEdge C a b) : False := by
  rcases hI with ⟨hb, r, hr1, hr2, hget2⟩
  rcases hL with ⟨_, hb2⟩ | ⟨_, hget1⟩
  · omega
  · have hnd := C.contour_nodup (b.1 - 1) (by omega) (by omega)
    have hpq := C.pq_bounds (b.1 - 1) (by omega) (by omega)
    have hq_lt : C.q b.1 < (C.contour (b.1 - 1)).length := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] using hpq.2
    have hp_lt : C.p b.1 < (C.contour (b.1 - 1)).length := by omega
    have hr_lt : r < (C.contour (b.1 - 1)).length := by omega
    rw [List.getElem?_eq_getElem hp_lt, Option.some.injEq] at hget1
    rw [List.getElem?_eq_getElem hr_lt, Option.some.injEq] at hget2
    have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨C.p b.1, hp_lt⟩) (a₂ := ⟨r, hr_lt⟩) (hget1.trans hget2.symm))
    dsimp at hidx; omega

/-- Internal helper lemma `not_right_and_inner` for Section 4 planar Bézier construction. -/
lemma not_right_and_inner (C : CanonicalOrdering T) {a b : Fin C.n}
    (hR : IsRightEdge C a b) (hI : IsInnerEdge C a b) : False := by
  rcases hI with ⟨hb, r, hr1, hr2, hget2⟩
  rcases hR with ⟨_, hb2⟩ | ⟨_, hget1⟩
  · omega
  · have hnd := C.contour_nodup (b.1 - 1) (by omega) (by omega)
    have hpq := C.pq_bounds (b.1 - 1) (by omega) (by omega)
    have hq_lt : C.q b.1 < (C.contour (b.1 - 1)).length := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] using hpq.2
    have hr_lt : r < (C.contour (b.1 - 1)).length := by omega
    rw [List.getElem?_eq_getElem hq_lt, Option.some.injEq] at hget1
    rw [List.getElem?_eq_getElem hr_lt, Option.some.injEq] at hget2
    have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨C.q b.1, hq_lt⟩) (a₂ := ⟨r, hr_lt⟩) (hget1.trans hget2.symm))
    dsimp at hidx; omega

/-- Port `R` outgoing targets from `w`. -/
@[expose] noncomputable def portRSet (C : CanonicalOrdering T) (w : Fin C.n) : Finset (Fin C.n)
  := by
  classical exact Finset.univ.filter fun b ↦ IsLeftEdge C w b

/-- Membership characterization for `portRSet`. -/
lemma mem_portRSet_iff (C : CanonicalOrdering T) (w b : Fin C.n) :
    b ∈ portRSet C w ↔ IsLeftEdge C w b := by
  classical simp [portRSet]

/-- Port `L` outgoing targets from `w`. -/
@[expose] noncomputable def portLSet (C : CanonicalOrdering T) (w : Fin C.n) : Finset (Fin C.n)
  := by
  classical exact Finset.univ.filter fun b ↦ IsRightEdge C w b

/-- Membership characterization for `portLSet`. -/
lemma mem_portLSet_iff (C : CanonicalOrdering T) (w b : Fin C.n) :
    b ∈ portLSet C w ↔ IsRightEdge C w b := by
  classical simp [portLSet]

/-- Port `M-R` outgoing inner targets from `w` (`x(w) ≤ x(a)`). -/
@[expose] noncomputable def portMRSet (C : CanonicalOrdering T) (w : Fin C.n) : Finset (Fin C.n)
  := by
  classical exact Finset.univ.filter fun a ↦ IsInnerEdge C a w ∧ C.finalShift.x w ≤ C.finalShift.x a

/-- Membership characterization for `portMRSet`. -/
lemma mem_portMRSet_iff (C : CanonicalOrdering T) (w a : Fin C.n) :
    a ∈ portMRSet C w ↔ IsInnerEdge C a w ∧ C.finalShift.x w ≤ C.finalShift.x a := by
  classical simp [portMRSet]

/-- Port `M-L` outgoing inner targets from `w` (`x(a) < x(w)`). -/
@[expose] noncomputable def portMLSet (C : CanonicalOrdering T) (w : Fin C.n) : Finset (Fin C.n)
  := by
  classical exact Finset.univ.filter fun a ↦ IsInnerEdge C a w ∧ C.finalShift.x a < C.finalShift.x w

/-- Membership characterization for `portMLSet`. -/
lemma mem_portMLSet_iff (C : CanonicalOrdering T) (w a : Fin C.n) :
    a ∈ portMLSet C w ↔ IsInnerEdge C a w ∧ C.finalShift.x a < C.finalShift.x w := by
  classical simp [portMLSet]

/-- Internal helper lemma `portSet_real_card_le_degree` for Section 4 planar Bézier construction. -/
lemma portSet_real_card_le_degree [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Fin C.n) (S : Finset (Fin C.n)) :
    (S.filter fun b ↦ G.Adj (C.equiv w) (C.equiv b)).card ≤ G.degree (C.equiv w) := by
  rw [SimpleGraph.degree, ← Finset.card_map C.equiv.toEmbedding]
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [Finset.mem_map] at hx
  rcases hx with ⟨b, hb, rfl⟩
  rw [SimpleGraph.mem_neighborFinset]
  exact (Finset.mem_filter.mp hb).2

/-- Monotone slot parameter in `Port R(w)` (later `b` gets smaller `k`). -/
@[expose] noncomputable def paramR [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (w b : Fin C.n) : ℝ :=
  slotParam (portRSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
    (fun x y ↦ y.1 < x.1) (G.degree (C.equiv w)) b

/-- Slot-parameter characterization of `paramR`. -/
lemma paramR_eq_slotParam [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (w b : Fin C.n) :
    paramR C G w b =
      slotParam (portRSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
        (fun x y ↦ y.1 < x.1) (G.degree (C.equiv w)) b := rfl

/-- Monotone slot parameter in `Port L(w)` (later `b` gets smaller `k`). -/
@[expose] noncomputable def paramL [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (w b : Fin C.n) : ℝ :=
  slotParam (portLSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
    (fun x y ↦ y.1 < x.1) (G.degree (C.equiv w)) b

/-- Slot-parameter characterization of `paramL`. -/
lemma paramL_eq_slotParam [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (w b : Fin C.n) :
    paramL C G w b =
      slotParam (portLSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
        (fun x y ↦ y.1 < x.1) (G.degree (C.equiv w)) b := rfl

/-- Monotone slot parameter in `Port M-R(w)` (larger `u` / contour index gets smaller `k`). -/
@[expose] noncomputable def paramMR [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (w a : Fin C.n) : ℝ :=
  slotParam (portMRSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
    (fun x y ↦ uInt C.finalShift y < uInt C.finalShift x) (G.degree (C.equiv w)) a

/-- Slot-parameter characterization of `paramMR`. -/
lemma paramMR_eq_slotParam [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (w a : Fin C.n) :
    paramMR C G w a =
      slotParam (portMRSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
        (fun x y ↦ uInt C.finalShift y < uInt C.finalShift x) (G.degree (C.equiv w)) a := rfl

/-- Monotone slot parameter in `Port M-L(w)` (larger `u` / contour index gets larger `k`). -/
@[expose] noncomputable def paramML [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (w a : Fin C.n) : ℝ :=
  slotParam (portMLSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
    (fun x y ↦ uInt C.finalShift x < uInt C.finalShift y) (G.degree (C.equiv w)) a

/-- Slot-parameter characterization of `paramML`. -/
lemma paramML_eq_slotParam [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (w a : Fin C.n) :
    paramML C G w a =
      slotParam (portMLSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
        (fun x y ↦ uInt C.finalShift x < uInt C.finalShift y) (G.degree (C.equiv w)) a := rfl

/-- Curve assigned to an ordered pair `(a, b)` with `a.1 < b.1` and `T.Adj (C.equiv a) (C.equiv b)`.
Endpoints are always `p0 = shiftPt C a` and `p3 = shiftPt C b`. -/
@[expose] noncomputable def directedEdgeCurve [Fintype V] (C : CanonicalOrdering T)
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Fin C.n) : CubicBezier := by
  classical
  exact
    if IsLeftEdge C a b then
      (planarEdgeBezier (shiftPt C b - shiftPt C a) (paramR C G a b)).mapAffine
        (similarityAffine (shiftPt C a) 1 isoPortR)
    else if IsRightEdge C a b then
      (planarEdgeBezier (isoPortL (shiftPt C b - shiftPt C a)) (paramL C G a b)).mapAffine
        (similarityAffine (shiftPt C a) 1 isoPortL)
    else if IsInnerEdge C a b then
      if C.finalShift.x b ≤ C.finalShift.x a then
        ((planarEdgeBezier (isoPortMR.symm (shiftPt C a - shiftPt C b))
          (paramMR C G b a)).mapAffine (similarityAffine (shiftPt C b) 1 isoPortMR)).reverse
      else
        ((planarEdgeBezier (isoPortML (shiftPt C a - shiftPt C b))
          (paramML C G b a)).mapAffine (similarityAffine (shiftPt C b) 1 isoPortML)).reverse
    else
      CubicBezier.line (shiftPt C a) (shiftPt C b)

/-- Branch characterization of `directedEdgeCurve` on a left contour edge. -/
lemma directedEdgeCurve_of_left [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : Fin C.n} (hL : IsLeftEdge C a b) :
    directedEdgeCurve C G a b =
      (planarEdgeBezier (shiftPt C b - shiftPt C a) (paramR C G a b)).mapAffine
        (similarityAffine (shiftPt C a) 1 isoPortR) := by
  classical simp [directedEdgeCurve, hL]

/-- Branch characterization of `directedEdgeCurve` on a right contour edge. -/
lemma directedEdgeCurve_of_right [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : Fin C.n} (hR : IsRightEdge C a b) :
    directedEdgeCurve C G a b =
      (planarEdgeBezier (isoPortL (shiftPt C b - shiftPt C a)) (paramL C G a b)).mapAffine
        (similarityAffine (shiftPt C a) 1 isoPortL) := by
  classical
  have hnotL : ¬ IsLeftEdge C a b := fun hL ↦ not_left_and_right C hL hR
  simp [directedEdgeCurve, hnotL, hR]

/-- Branch characterization of `directedEdgeCurve` on a right-side inner edge (`x b ≤ x a`). -/
lemma directedEdgeCurve_of_inner_right [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : Fin C.n} (hI : IsInnerEdge C a b)
    (hx : C.finalShift.x b ≤ C.finalShift.x a) :
    directedEdgeCurve C G a b =
      ((planarEdgeBezier (isoPortMR.symm (shiftPt C a - shiftPt C b))
        (paramMR C G b a)).mapAffine (similarityAffine (shiftPt C b) 1 isoPortMR)).reverse := by
  classical
  have hnotL : ¬ IsLeftEdge C a b := fun hL ↦ not_left_and_inner C hL hI
  have hnotR : ¬ IsRightEdge C a b := fun hR ↦ not_right_and_inner C hR hI
  simp [directedEdgeCurve, hnotL, hnotR, hI, hx]

/-- Branch characterization of `directedEdgeCurve` on a left-side inner edge (`x a < x b`). -/
lemma directedEdgeCurve_of_inner_left [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : Fin C.n} (hI : IsInnerEdge C a b)
    (hx : C.finalShift.x a < C.finalShift.x b) :
    directedEdgeCurve C G a b =
      ((planarEdgeBezier (isoPortML (shiftPt C a - shiftPt C b))
        (paramML C G b a)).mapAffine (similarityAffine (shiftPt C b) 1 isoPortML)).reverse := by
  classical
  have hnotL : ¬ IsLeftEdge C a b := fun hL ↦ not_left_and_inner C hL hI
  have hnotR : ¬ IsRightEdge C a b := fun hR ↦ not_right_and_inner C hR hI
  simp [directedEdgeCurve, hnotL, hnotR, hI, not_le.mpr hx]

/-- Branch characterization of `directedEdgeCurve` on the fallback (base) edge. -/
lemma directedEdgeCurve_of_not_edge [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : Fin C.n}
    (hL : ¬ IsLeftEdge C a b) (hR : ¬ IsRightEdge C a b) (hI : ¬ IsInnerEdge C a b) :
    directedEdgeCurve C G a b = CubicBezier.line (shiftPt C a) (shiftPt C b) := by
  classical simp [directedEdgeCurve, hL, hR, hI]

/-- Internal helper lemma `directedEdgeCurve_p0` for Section 4 planar Bézier construction. -/
lemma directedEdgeCurve_p0 [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : Fin C.n) :
    (directedEdgeCurve C G a b).p0 = shiftPt C a := by
  classical
  unfold directedEdgeCurve
  split_ifs
  · simp [mkPt_zero_zero]
  · simp [mkPt_zero_zero]
  · simp
  · simp [isoPortML_invol]
  · rfl

/-- Internal helper lemma `directedEdgeCurve_p3` for Section 4 planar Bézier construction. -/
lemma directedEdgeCurve_p3 [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : Fin C.n) :
    (directedEdgeCurve C G a b).p3 = shiftPt C b := by
  classical
  unfold directedEdgeCurve
  split_ifs
  · simp [isoPortR]
  · simp [isoPortL_invol]
  · simp [mkPt_zero_zero]
  · simp [mkPt_zero_zero]
  · rfl

/-- The cubic Bézier drawing of `T` constructed from a canonical ordering `C` and shift layout
`C.finalShift`, with real-edge port spacing determined by `G ≤ T`. -/
@[expose] noncomputable def planarBezierDrawing [Fintype V] (C : CanonicalOrdering T)
    (G : SimpleGraph V) [DecidableRel G.Adj] : CubicBezierDrawing T where
  pos v := shiftPt C (C.equiv.symm v)
  edgeCurve u v _ :=
    if (C.equiv.symm u).1 < (C.equiv.symm v).1 then
      directedEdgeCurve C G (C.equiv.symm u) (C.equiv.symm v)
    else
      (directedEdgeCurve C G (C.equiv.symm v) (C.equiv.symm u)).reverse
  p0_eq u v _ := by
    split_ifs
    · exact directedEdgeCurve_p0 C G _ _
    · simp [directedEdgeCurve_p3]
  p3_eq u v _ := by
    split_ifs
    · exact directedEdgeCurve_p3 C G _ _
    · simp [directedEdgeCurve_p0]
  symm_curve u v h := by
    have hne : (C.equiv.symm u).1 ≠ (C.equiv.symm v).1 := fun heq ↦
      h.ne (C.equiv.symm.injective (Fin.ext heq))
    split_ifs with h1 h2
    · omega
    · rfl
    · exact (CubicBezier.reverse_reverse _).symm
    · omega

@[simp]
lemma planarBezierDrawing_pos [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (planarBezierDrawing C G).pos v = shiftPt C (C.equiv.symm v) := rfl

/-- Edge-curve projection formula for `planarBezierDrawing`. -/
lemma planarBezierDrawing_edgeCurve [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : T.Adj u v) :
    (planarBezierDrawing C G).edgeCurve h =
      if (C.equiv.symm u).1 < (C.equiv.symm v).1 then
        directedEdgeCurve C G (C.equiv.symm u) (C.equiv.symm v)
      else
        (directedEdgeCurve C G (C.equiv.symm v) (C.equiv.symm u)).reverse := rfl

/-! ### 4. Geometric Bounds on Local Target Vectors `B` -/

/-- Internal helper lemma `shiftInv_left_geom` for Section 4 planar Bézier construction. -/
lemma shiftInv_left_geom (C : CanonicalOrdering T) {a b : Fin C.n}
    (hL : IsLeftEdge C a b) :
    (C.finalShift.y a : ℤ) + 2 ≤ C.finalShift.y b ∧
      uInt C.finalShift a + 4 ≤ uInt C.finalShift b ∧
      vInt C.finalShift a + 8 ≤ vInt C.finalShift b := by
  have hinv := C.shiftInv_final
  rcases hL with ⟨ha, hb⟩ | ⟨hb, hget⟩
  · have ha' : a = ⟨0, by omega⟩ := Fin.ext ha
    have hb' : b = ⟨2, by omega⟩ := Fin.ext hb
    rw [ha', hb']
    have hbase := hinv.step_base_edge
    exact ⟨hbase.1, hbase.2.1, hbase.2.2.1⟩
  · obtain ⟨hleft, _, _, _⟩ := hinv.step_edges b.1 hb (by omega)
    have hpq := C.pq_bounds (b.1 - 1) (by omega) (by omega)
    have hp_lt : C.p b.1 < (C.contour (b.1 - 1)).length := by
      have := hpq.1; have := hpq.2
      simp only [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] at *; omega
    rw [List.getElem?_eq_getElem hp_lt, Option.some.injEq] at hget
    have ha_eq : (C.contour (b.1 - 1))[C.p b.1]'hp_lt = a := hget
    have hb_eq : (⟨b.1, by omega⟩ : Fin C.n) = b := rfl
    simpa only [uInt, vInt, ha_eq, hb_eq] using hleft

/-- Internal helper lemma `shiftInv_right_geom` for Section 4 planar Bézier construction. -/
lemma shiftInv_right_geom (C : CanonicalOrdering T) {a b : Fin C.n}
    (hR : IsRightEdge C a b) :
    (C.finalShift.y a : ℤ) + 2 ≤ C.finalShift.y b ∧
      uInt C.finalShift b + 8 ≤ uInt C.finalShift a ∧
      vInt C.finalShift b + 4 ≤ vInt C.finalShift a := by
  have hinv := C.shiftInv_final
  rcases hR with ⟨ha, hb⟩ | ⟨hb, hget⟩
  · have ha' : a = ⟨1, by omega⟩ := Fin.ext ha
    have hb' : b = ⟨2, by omega⟩ := Fin.ext hb
    rw [ha', hb']
    have hbase := hinv.step_base_edge
    exact ⟨hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2⟩
  · obtain ⟨_, hright, _, _⟩ := hinv.step_edges b.1 hb (by omega)
    have hpq := C.pq_bounds (b.1 - 1) (by omega) (by omega)
    have hq_lt : C.q b.1 < (C.contour (b.1 - 1)).length := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] using hpq.2
    rw [List.getElem?_eq_getElem hq_lt, Option.some.injEq] at hget
    have ha_eq : (C.contour (b.1 - 1))[C.q b.1]'hq_lt = a := hget
    have hb_eq : (⟨b.1, by omega⟩ : Fin C.n) = b := rfl
    simpa only [uInt, vInt, ha_eq, hb_eq] using hright

/-- Internal helper lemma `shiftInv_inner_geom` for Section 4 planar Bézier construction. -/
lemma shiftInv_inner_geom (C : CanonicalOrdering T) {a b : Fin C.n}
    (hI : IsInnerEdge C a b) :
    uInt C.finalShift b + 4 ≤ uInt C.finalShift a ∧
      vInt C.finalShift a + 4 ≤ vInt C.finalShift b := by
  have hinv := C.shiftInv_final
  rcases hI with ⟨hb, r, hr1, hr2, hget⟩
  obtain ⟨_, _, hinn, _⟩ := hinv.step_edges b.1 hb (by omega)
  have hpq := C.pq_bounds (b.1 - 1) (by omega) (by omega)
  have hr_lt : r < (C.contour (b.1 - 1)).length := by
    have := hpq.2; simp only [Nat.sub_add_cancel (by omega : 1 ≤ b.1)] at this; omega
  rw [List.getElem?_eq_getElem hr_lt, Option.some.injEq] at hget
  have ha_eq : (C.contour (b.1 - 1))[r]'hr_lt = a := hget
  have hb_eq : (⟨b.1, by omega⟩ : Fin C.n) = b := rfl
  simpa only [uInt, vInt, ha_eq, hb_eq] using hinn r hr1 hr2

/-- Internal helper lemma `paramR_mem_Ioo` for Section 4 planar Bézier construction. -/
lemma paramR_mem_Ioo [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : Fin C.n} (hL : IsLeftEdge C a b) :
    paramR C G a b ∈ Ioo (0 : ℝ) 1 := by
  have hmem : b ∈ portRSet C a := by
    unfold portRSet; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hL
  exact slotParam_mem_Ioo (portRSet C a) (fun x ↦ G.Adj (C.equiv a) (C.equiv x))
    (fun x y ↦ y.1 < x.1) (fun _ ↦ lt_irrefl _)
    (portSet_real_card_le_degree C G a (portRSet C a)) hmem

/-- Internal helper lemma `paramL_mem_Ioo` for Section 4 planar Bézier construction. -/
lemma paramL_mem_Ioo [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : Fin C.n} (hR : IsRightEdge C a b) :
    paramL C G a b ∈ Ioo (0 : ℝ) 1 := by
  have hmem : b ∈ portLSet C a := by
    unfold portLSet; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hR
  exact slotParam_mem_Ioo (portLSet C a) (fun x ↦ G.Adj (C.equiv a) (C.equiv x))
    (fun x y ↦ y.1 < x.1) (fun _ ↦ lt_irrefl _)
    (portSet_real_card_le_degree C G a (portLSet C a)) hmem

/-- Internal helper lemma `paramMR_mem_Ioo` for Section 4 planar Bézier construction. -/
lemma paramMR_mem_Ioo [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : Fin C.n} (hI : IsInnerEdge C a b)
    (hx : C.finalShift.x b ≤ C.finalShift.x a) :
    paramMR C G b a ∈ Ioo (0 : ℝ) 1 := by
  have hmem : a ∈ portMRSet C b := by
    unfold portMRSet; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hI, hx⟩
  exact slotParam_mem_Ioo (portMRSet C b) (fun x ↦ G.Adj (C.equiv b) (C.equiv x))
    (fun x y ↦ uInt C.finalShift y < uInt C.finalShift x) (fun _ ↦ lt_irrefl _)
    (portSet_real_card_le_degree C G b (portMRSet C b)) hmem

/-- Internal helper lemma `paramML_mem_Ioo` for Section 4 planar Bézier construction. -/
lemma paramML_mem_Ioo [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : Fin C.n} (hI : IsInnerEdge C a b)
    (hx : C.finalShift.x a < C.finalShift.x b) :
    paramML C G b a ∈ Ioo (0 : ℝ) 1 := by
  have hmem : a ∈ portMLSet C b := by
    unfold portMLSet; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hI, hx⟩
  exact slotParam_mem_Ioo (portMLSet C b) (fun x ↦ G.Adj (C.equiv b) (C.equiv x))
    (fun x y ↦ uInt C.finalShift x < uInt C.finalShift y) (fun _ ↦ lt_irrefl _)
    (portSet_real_card_le_degree C G b (portMLSet C b)) hmem

/-! ### 5. Regularity, Grid Bounds, and `O(√n)` Curvature -/

/-- Regularity, simplicity, and `24 √n` curvature bound for `directedEdgeCurve`. -/
lemma directedEdgeCurve_isRegular_and_curv [Fintype V] (C : CanonicalOrdering T)
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : Fin C.n} (hlt : a.1 < b.1)
    (hadj : T.Adj (C.equiv a) (C.equiv b)) :
    (directedEdgeCurve C G a b).IsRegular ∧
      (directedEdgeCurve C G a b).IsSimple ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        planarCurvature (directedEdgeCurve C G a b).eval t ≤ 24 * Real.sqrt (C.n : ℝ) := by
  classical
  have hcurv_bound : ∀ B : EuclideanSpace ℝ (Fin 2), ∀ k : ℝ,
      4 ≤ B 0 → 0 ≤ B 1 → B 1 + 4 ≤ B 0 → B 0 ≤ 16 * (C.n : ℝ) → k ∈ Ioo (0 : ℝ) 1 →
      (planarEdgeBezier B k).IsRegular ∧ (planarEdgeBezier B k).IsSimple ∧
        ∀ t ∈ Icc (0 : ℝ) 1, planarCurvature (planarEdgeBezier B k).eval t ≤
          24 * Real.sqrt (C.n : ℝ) := by
    intro B k hb0 hb2 hbu hbn hk
    refine ⟨planarEdgeBezier_isRegular (by linarith) hb2 (by linarith) ⟨hk.1.le, hk.2.le⟩,
      planarEdgeBezier_isSimple (by linarith) hk, fun t ht ↦ ?_⟩
    have h1 := planarEdgeBezier_curvature_le_six_sqrt hb0 hb2 (by linarith) ⟨hk.1.le, hk.2.le⟩ ht
    have h2 : Real.sqrt (B 0) ≤ 4 * Real.sqrt (C.n : ℝ) := by
      calc Real.sqrt (B 0) ≤ Real.sqrt (16 * (C.n : ℝ)) := Real.sqrt_le_sqrt hbn
        _ = Real.sqrt 16 * Real.sqrt (C.n : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 4 * Real.sqrt (C.n : ℝ) := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  unfold directedEdgeCurve
  split_ifs with hL hR hI hx
  · obtain ⟨hy, hu, hv⟩ := shiftInv_left_geom C hL
    have hbd := C.finalShift_grid_bounds b
    set B := shiftPt C b - shiftPt C a
    have hB0 : B 0 = (C.finalShift.x b : ℝ) - (C.finalShift.x a : ℝ) := rfl
    have hB1 : B 1 = (C.finalShift.y b : ℝ) - (C.finalShift.y a : ℝ) := rfl
    have hy' : (C.finalShift.y a : ℝ) + 2 ≤ (C.finalShift.y b : ℝ) := by exact_mod_cast hy
    have hu' : (uInt C.finalShift a : ℝ) + 4 ≤ (uInt C.finalShift b : ℝ) := by exact_mod_cast hu
    have hv' : (vInt C.finalShift a : ℝ) + 8 ≤ (vInt C.finalShift b : ℝ) := by exact_mod_cast hv
    rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
    have hxb : (C.finalShift.x b : ℝ) ≤ 16 * (C.n : ℝ) := by exact_mod_cast hbd.1
    obtain ⟨hreg, hsimp, hcurv⟩ := hcurv_bound B (paramR C G a b)
      (by rw [hB0]; linarith) (by rw [hB1]; linarith) (by rw [hB0, hB1]; linarith)
      (by rw [hB0]; linarith [Nat.cast_nonneg (α := ℝ) (C.finalShift.x a)])
      (paramR_mem_Ioo C G hL)
    refine ⟨hreg.mapSimilarity _ one_ne_zero _, hsimp.mapSimilarity _ one_ne_zero _, fun t ht ↦ ?_⟩
    rw [CubicBezier.planarCurvature_mapSimilarity _ one_ne_zero, abs_one, div_one]
    exact hcurv t ht
  · obtain ⟨hy, hu, hv⟩ := shiftInv_right_geom C hR
    have hbd := C.finalShift_grid_bounds a
    set B := isoPortL (shiftPt C b - shiftPt C a)
    have hB0 : B 0 = (C.finalShift.x a : ℝ) - (C.finalShift.x b : ℝ) := by
      simp only [B, isoPortL_zero, PiLp.sub_apply, shiftPt, mkPt_zero]; ring
    have hB1 : B 1 = (C.finalShift.y b : ℝ) - (C.finalShift.y a : ℝ) := by
      simp only [B, isoPortL_one, PiLp.sub_apply, shiftPt, mkPt_one]
    have hy' : (C.finalShift.y a : ℝ) + 2 ≤ (C.finalShift.y b : ℝ) := by exact_mod_cast hy
    have hu' : (uInt C.finalShift b : ℝ) + 8 ≤ (uInt C.finalShift a : ℝ) := by exact_mod_cast hu
    have hv' : (vInt C.finalShift b : ℝ) + 4 ≤ (vInt C.finalShift a : ℝ) := by exact_mod_cast hv
    rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
    have hxa : (C.finalShift.x a : ℝ) ≤ 16 * (C.n : ℝ) := by exact_mod_cast hbd.1
    obtain ⟨hreg, hsimp, hcurv⟩ := hcurv_bound B (paramL C G a b)
      (by rw [hB0]; linarith) (by rw [hB1]; linarith) (by rw [hB0, hB1]; linarith)
      (by rw [hB0]; linarith [Nat.cast_nonneg (α := ℝ) (C.finalShift.x b)])
      (paramL_mem_Ioo C G hR)
    refine ⟨hreg.mapSimilarity _ one_ne_zero _, hsimp.mapSimilarity _ one_ne_zero _, fun t ht ↦ ?_⟩
    rw [CubicBezier.planarCurvature_mapSimilarity _ one_ne_zero, abs_one, div_one]
    exact hcurv t ht
  · obtain ⟨hu, hv⟩ := shiftInv_inner_geom C hI
    have hbd := C.finalShift_grid_bounds b
    set B := isoPortMR.symm (shiftPt C a - shiftPt C b)
    have hB0 : B 0 = (C.finalShift.y b : ℝ) - (C.finalShift.y a : ℝ) := by
      simp only [B, isoPortMR_symm_zero, PiLp.sub_apply, shiftPt, mkPt_one]; ring
    have hB1 : B 1 = (C.finalShift.x a : ℝ) - (C.finalShift.x b : ℝ) := by
      simp only [B, isoPortMR_symm_one, PiLp.sub_apply, shiftPt, mkPt_zero]
    have hu' : (uInt C.finalShift b : ℝ) + 4 ≤ (uInt C.finalShift a : ℝ) := by exact_mod_cast hu
    have hv' : (vInt C.finalShift a : ℝ) + 4 ≤ (vInt C.finalShift b : ℝ) := by exact_mod_cast hv
    rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
    have hx' : (C.finalShift.x b : ℝ) ≤ (C.finalShift.x a : ℝ) := by exact_mod_cast hx
    have hyb : (C.finalShift.y b : ℝ) ≤ 8 * (C.n : ℝ) := by exact_mod_cast hbd.2
    obtain ⟨hreg, hsimp, hcurv⟩ := hcurv_bound B (paramMR C G b a)
      (by rw [hB0]; linarith) (by rw [hB1]; linarith) (by rw [hB0, hB1]; linarith)
      (by rw [hB0]; linarith [Nat.cast_nonneg (α := ℝ) (C.finalShift.y a),
        Nat.cast_nonneg (α := ℝ) C.n])
      (paramMR_mem_Ioo C G hI hx)
    refine ⟨(hreg.mapSimilarity _ one_ne_zero _).reverse,
      (hsimp.mapSimilarity _ one_ne_zero _).reverse, fun t ht ↦ ?_⟩
    rw [CubicBezier.planarCurvature_reverse,
      CubicBezier.planarCurvature_mapSimilarity _ one_ne_zero, abs_one, div_one]
    exact hcurv (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · obtain ⟨hu, hv⟩ := shiftInv_inner_geom C hI
    have hbd := C.finalShift_grid_bounds b
    set B := isoPortML (shiftPt C a - shiftPt C b)
    have hB0 : B 0 = (C.finalShift.y b : ℝ) - (C.finalShift.y a : ℝ) := by
      simp only [B, isoPortML_zero, PiLp.sub_apply, shiftPt, mkPt_one]; ring
    have hB1 : B 1 = (C.finalShift.x b : ℝ) - (C.finalShift.x a : ℝ) := by
      simp only [B, isoPortML_one, PiLp.sub_apply, shiftPt, mkPt_zero]; ring
    have hu' : (uInt C.finalShift b : ℝ) + 4 ≤ (uInt C.finalShift a : ℝ) := by exact_mod_cast hu
    have hv' : (vInt C.finalShift a : ℝ) + 4 ≤ (vInt C.finalShift b : ℝ) := by exact_mod_cast hv
    rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
    have hx' : (C.finalShift.x a : ℝ) < (C.finalShift.x b : ℝ) := by exact_mod_cast (not_le.mp hx)
    have hyb : (C.finalShift.y b : ℝ) ≤ 8 * (C.n : ℝ) := by exact_mod_cast hbd.2
    obtain ⟨hreg, hsimp, hcurv⟩ := hcurv_bound B (paramML C G b a)
      (by rw [hB0]; linarith) (by rw [hB1]; linarith) (by rw [hB0, hB1]; linarith)
      (by rw [hB0]; linarith [Nat.cast_nonneg (α := ℝ) (C.finalShift.y a),
        Nat.cast_nonneg (α := ℝ) C.n])
      (paramML_mem_Ioo C G hI (not_le.mp hx))
    refine ⟨(hreg.mapSimilarity _ one_ne_zero _).reverse,
      (hsimp.mapSimilarity _ one_ne_zero _).reverse, fun t ht ↦ ?_⟩
    rw [CubicBezier.planarCurvature_reverse,
      CubicBezier.planarCurvature_mapSimilarity _ one_ne_zero, abs_one, div_one]
    exact hcurv (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · -- Base edge (0, 1)
    have hbase : IsBaseEdge a b := by
      rcases edge_classify C hlt hadj with h | h | h | h
      · exact h
      · exact absurd h hL
      · exact absurd h hR
      · exact absurd h hI
    have hne : shiftPt C a ≠ shiftPt C b := by
      intro hEq
      have hx0 := congrArg (fun p ↦ p 0) hEq
      have hv0 := C.shiftInv_final.v0_pos
      have hv1 := C.shiftInv_final.v1_pos
      have ha' : a = ⟨0, by omega⟩ := Fin.ext hbase.1
      have hb' : b = ⟨1, by omega⟩ := Fin.ext hbase.2
      rw [ha', hb'] at hx0
      simp only [shiftPt, mkPt_zero, hv0.1, hv1.1, Nat.cast_zero] at hx0
      have : (0 : ℝ) < ((12 + 16 * (C.n - 1 - 2) : ℕ) : ℝ) := by positivity
      linarith
    refine ⟨CubicBezier.isRegular_line hne, CubicBezier.isSimple_line hne, fun t _ ↦ ?_⟩
    rw [CubicBezier.planarCurvature_line_eval]
    positivity

/-- Every edge curve in `planarBezierDrawing C G` is regular. -/
theorem planarBezierDrawing_isRegular [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] : (planarBezierDrawing C G).IsRegular := by
  intro u v h
  simp only [planarBezierDrawing]
  split_ifs with hlt
  · exact (directedEdgeCurve_isRegular_and_curv C G hlt (by simpa using h)).1
  · have hlt' : (C.equiv.symm v).1 < (C.equiv.symm u).1 :=
      lt_of_le_of_ne (not_lt.mp hlt) (fun heq ↦ h.ne (C.equiv.symm.injective (Fin.ext heq.symm)))
    exact (directedEdgeCurve_isRegular_and_curv C G hlt' (by simpa using h.symm)).1.reverse

/-- All vertices of `planarBezierDrawing C G` lie on the `[0, 16 n] × [0, 8 n]` integer grid. -/
theorem planarBezierDrawing_inIntegerGrid [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (planarBezierDrawing C G).InIntegerGrid (16 * Fintype.card V) (8 * Fintype.card V) := by
  intro v
  have hcard : C.n = Fintype.card V := by
    rw [← Fintype.card_fin C.n]; exact Fintype.card_congr C.equiv
  have hbd := C.finalShift_grid_bounds (C.equiv.symm v)
  exact ⟨C.finalShift.x (C.equiv.symm v), C.finalShift.y (C.equiv.symm v),
    hcard ▸ hbd.1, hcard ▸ hbd.2, rfl⟩

/-- Every edge curve in `planarBezierDrawing C G` has curvature at most `24 √n`. -/
theorem planarBezierDrawing_curvature [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (planarBezierDrawing C G).HasCurvatureBound (24 * Real.sqrt (Fintype.card V : ℝ)) := by
  have hcard : C.n = Fintype.card V := by
    rw [← Fintype.card_fin C.n]; exact Fintype.card_congr C.equiv
  refine ⟨by positivity, fun u v h t ht ↦ ?_⟩
  rw [← hcard]
  simp only [planarBezierDrawing]
  split_ifs with hlt
  · exact (directedEdgeCurve_isRegular_and_curv C G hlt (by simpa using h)).2.2 t ht
  · have hlt' : (C.equiv.symm v).1 < (C.equiv.symm u).1 :=
      lt_of_le_of_ne (not_lt.mp hlt) (fun heq ↦ h.ne (C.equiv.symm.injective (Fin.ext heq.symm)))
    rw [CubicBezier.planarCurvature_reverse]
    exact (directedEdgeCurve_isRegular_and_curv C G hlt' (by simpa using h.symm)).2.2 (1 - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-! ### 6. Monotone `(u, v)` Contour Induction for Global Planarity -/

/-- Every consecutive pair `(a, b)` on `C.contour k` (`2 ≤ k < n`) is either a left contour edge
`(a → b)` or a reversed right contour edge `(b → a)`. -/
lemma contour_adj_left_or_right (C : CanonicalOrdering T) :
    ∀ k (hk : 2 ≤ k) (hkn : k < C.n) (i : ℕ) (hi : i + 1 < (C.contour k).length),
      let a := (C.contour k)[i]'(by omega)
      let b := (C.contour k)[i + 1]'hi
      IsLeftEdge C a b ∨ IsRightEdge C b a := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk hkn i hi
    by_cases hk2 : k + 1 = 2
    · have hk1 : k = 1 := by omega
      subst hk1
      simp only [C.contour_two, List.length_cons, List.length_nil] at hi ⊢
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · left; exact Or.inl ⟨rfl, rfl⟩
      · right; exact Or.inl ⟨rfl, rfl⟩
    · have hk_ge2 : 2 ≤ k := by omega
      have hpq := C.pq_bounds k hk_ge2 hkn
      have hsucc := C.contour_succ k hk_ge2 hkn
      have hlen_take : ((C.contour k).take (C.p (k + 1) + 1)).length = C.p (k + 1) + 1 := by
        rw [List.length_take]; omega
      have hlen_next : (C.contour (k + 1)).length =
          C.p (k + 1) + 2 + ((C.contour k).length - C.q (k + 1)) := by
        rw [hsucc, List.length_append, List.length_append, List.length_singleton,
          hlen_take, List.length_drop]
      have hget_L' : ∀ (j : ℕ) (hj : j < (C.contour (k + 1)).length),
          (C.contour (k + 1))[j]'hj =
            if h1 : j ≤ C.p (k + 1) then (C.contour k)[j]'(by omega)
            else if j = C.p (k + 1) + 1 then (⟨k + 1, hkn⟩ : Fin C.n)
            else (C.contour k)[C.q (k + 1) + (j - (C.p (k + 1) + 2))]'(by omega) := by
        intro j hj
        have hj' : j < (((C.contour k).take (C.p (k + 1) + 1) ++ [(⟨k + 1, hkn⟩ : Fin C.n)]) ++
            (C.contour k).drop (C.q (k + 1))).length := by
          rwa [← hsucc]
        have hEq : (C.contour (k + 1))[j]'hj =
            (((C.contour k).take (C.p (k + 1) + 1) ++ [(⟨k + 1, hkn⟩ : Fin C.n)]) ++
              (C.contour k).drop (C.q (k + 1)))[j]'hj' := by
          congr 1
        rw [hEq]
        split_ifs with h1 h2
        · rw [List.getElem_append_left (by simp [hlen_take]; omega),
            List.getElem_append_left (by omega), List.getElem_take]
        · subst h2
          rw [List.getElem_append_left (by simp [hlen_take]),
            List.getElem_append_right (by omega)]
          simp [hlen_take]
        · rw [List.getElem_append_right (by simp [hlen_take]; omega), List.getElem_drop]
          congr 1; simp only [List.length_append, List.length_singleton, hlen_take]
      dsimp only
      rw [hget_L' i (by omega), hget_L' (i + 1) hi]
      by_cases hi1 : i + 1 ≤ C.p (k + 1)
      · have hi0 : i ≤ C.p (k + 1) := by omega
        simp only [hi0, hi1, ↓reduceDIte]
        exact ih hk_ge2 (by omega) i (by omega)
      · by_cases hi_eq_p : i = C.p (k + 1)
        · subst hi_eq_p
          have h1 : ¬ C.p (k + 1) + 1 ≤ C.p (k + 1) := by omega
          simp only [le_refl, h1, ↓reduceDIte, ↓reduceIte]
          left; right
          refine ⟨show 3 ≤ k + 1 by omega, ?_⟩
          simp only [Nat.add_sub_cancel]
          exact List.getElem?_eq_getElem (by omega)
        · by_cases hi_eq_p1 : i = C.p (k + 1) + 1
          · subst hi_eq_p1
            have h1 : ¬ C.p (k + 1) + 1 ≤ C.p (k + 1) := by omega
            have h2 : ¬ C.p (k + 1) + 1 + 1 ≤ C.p (k + 1) := by omega
            have h3 : ¬ C.p (k + 1) + 1 + 1 = C.p (k + 1) + 1 := by omega
            simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, Nat.sub_self, add_zero]
            right; right
            refine ⟨show 3 ≤ k + 1 by omega, ?_⟩
            simp only [Nat.add_sub_cancel]
            exact List.getElem?_eq_getElem hpq.2
          · have h0 : ¬ i ≤ C.p (k + 1) := by omega
            have h0' : ¬ i = C.p (k + 1) + 1 := hi_eq_p1
            have h1 : ¬ i + 1 ≤ C.p (k + 1) := hi1
            have h1' : ¬ i + 1 = C.p (k + 1) + 1 := by omega
            simp only [h0, h0', h1, h1', ↓reduceDIte, ↓reduceIte]
            have hidx : C.q (k + 1) + (i + 1 - (C.p (k + 1) + 2)) =
                C.q (k + 1) + (i - (C.p (k + 1) + 2)) + 1 := by omega
            have hlt_q : C.q (k + 1) + (i - (C.p (k + 1) + 2)) + 1 < (C.contour k).length := by
              omega
            simpa only [hidx] using ih hk_ge2 (by omega)
              (C.q (k + 1) + (i - (C.p (k + 1) + 2))) hlt_q

/-- Every consecutive pair `(a, b)` on `C.contour k` satisfies `Δu ≥ 4` and `Δv ≥ 4` in the FINAL
shift state `C.finalShift`! -/
lemma contour_step_uv_final (C : CanonicalOrdering T) {k : ℕ} (hk : 2 ≤ k) (hkn : k < C.n)
    (i : ℕ) (hi : i + 1 < (C.contour k).length) :
    let a := (C.contour k)[i]'(by omega)
    let b := (C.contour k)[i + 1]'hi
    uInt C.finalShift a + 4 ≤ uInt C.finalShift b ∧
      vInt C.finalShift a + 4 ≤ vInt C.finalShift b := by
  rcases contour_adj_left_or_right C k hk hkn i hi with hL | hR
  · obtain ⟨_, hu, hv⟩ := shiftInv_left_geom C hL
    exact ⟨hu, by omega⟩
  · obtain ⟨_, hu, hv⟩ := shiftInv_right_geom C hR
    exact ⟨by omega, hv⟩

/-- Monotonicity of `uInt` and `vInt` along `C.contour k` in `C.finalShift`. -/
lemma contour_mono_uv_final (C : CanonicalOrdering T) {k : ℕ} (hk : 2 ≤ k) (hkn : k < C.n)
    {i j : ℕ} (hij : i ≤ j) (hj : j < (C.contour k).length) :
    let a := (C.contour k)[i]'(by omega)
    let b := (C.contour k)[j]'hj
    uInt C.finalShift a + 4 * ((j - i : ℕ) : ℤ) ≤ uInt C.finalShift b ∧
      vInt C.finalShift a + 4 * ((j - i : ℕ) : ℤ) ≤ vInt C.finalShift b := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq; simp
    · obtain ⟨hu1, hv1⟩ := ih (by omega) (by omega)
      obtain ⟨hu2, hv2⟩ := contour_step_uv_final C hk hkn j hj
      have hcast : (((j + 1 - i : ℕ) : ℤ)) = ((j - i : ℕ) : ℤ) + 1 := by
        exact_mod_cast (by omega : j + 1 - i = j - i + 1)
      dsimp only at hu1 hv1 hu2 hv2 ⊢
      rw [hcast]; exact ⟨by linarith, by linarith⟩

/-- The oriented curve along the `i`-th edge `(a → b)` of `C.contour k`, always parameterized from
`a = L[i]` to `b = L[i + 1]` so both `uCoord` and `vCoord` are strictly increasing on `[0, 1]`. -/
@[expose] noncomputable def contourCurve [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (_hk : 2 ≤ k) (_hkn : k < C.n)
    (i : ℕ) (hi : i + 1 < (C.contour k).length) : CubicBezier :=
  let a := (C.contour k)[i]'(by omega)
  let b := (C.contour k)[i + 1]'hi
  if a.1 < b.1 then directedEdgeCurve C G a b else (directedEdgeCurve C G b a).reverse

/-- Explicit piecewise formula for `contourCurve`. -/
lemma contourCurve_eq [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k) (hkn : k < C.n)
    (i : ℕ) (hi : i + 1 < (C.contour k).length) :
    contourCurve C G k hk hkn i hi =
      if ((C.contour k)[i]'(by omega)).1 < ((C.contour k)[i + 1]'hi).1 then
        directedEdgeCurve C G ((C.contour k)[i]'(by omega)) ((C.contour k)[i + 1]'hi)
      else
        (directedEdgeCurve C G ((C.contour k)[i + 1]'hi) ((C.contour k)[i]'(by omega))).reverse :=
  rfl

/-- Internal helper lemma `contourCurve_uv_strictMono` for Section 4 planar Bézier construction. -/
lemma contourCurve_uv_strictMono [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hkn : k < C.n)
    (i : ℕ) (hi : i + 1 < (C.contour k).length) :
    let c := contourCurve C G k hk hkn i hi
    let a := (C.contour k)[i]'(by omega)
    let b := (C.contour k)[i + 1]'hi
    c.p0 = shiftPt C a ∧ c.p3 = shiftPt C b ∧
      StrictMonoOn (fun t ↦ uCoord (c.eval t)) (Icc 0 1) ∧
      StrictMonoOn (fun t ↦ vCoord (c.eval t)) (Icc 0 1) := by
  classical
  set a := (C.contour k)[i]'(by omega)
  set b := (C.contour k)[i + 1]'hi
  rcases contour_adj_left_or_right C k hk hkn i hi with hL | hR
  · have hlt : a.1 < b.1 := isLeftEdge_lt C hL
    have hc : contourCurve C G k hk hkn i hi =
        (planarEdgeBezier (shiftPt C b - shiftPt C a) (paramR C G a b)).mapAffine
          (similarityAffine (shiftPt C a) 1 isoPortR) := by
      simp [contourCurve, hlt, directedEdgeCurve, hL, a, b]
    obtain ⟨hy, hu, hv⟩ := shiftInv_left_geom C hL
    set B := shiftPt C b - shiftPt C a
    have hB0 : B 0 = (C.finalShift.x b : ℝ) - (C.finalShift.x a : ℝ) := rfl
    have hB1 : B 1 = (C.finalShift.y b : ℝ) - (C.finalShift.y a : ℝ) := rfl
    have hy' : (C.finalShift.y a : ℝ) + 2 ≤ (C.finalShift.y b : ℝ) := by exact_mod_cast hy
    have hu' : (uInt C.finalShift a : ℝ) + 4 ≤ (uInt C.finalShift b : ℝ) := by exact_mod_cast hu
    have hv' : (vInt C.finalShift a : ℝ) + 8 ≤ (vInt C.finalShift b : ℝ) := by exact_mod_cast hv
    rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
    have hB1_nn : 0 ≤ B 1 := by rw [hB1]; linarith
    have hBu : 1 ≤ B 0 - B 1 := by rw [hB0, hB1]; linarith
    have hBv : 2 ≤ B 0 + B 1 := by rw [hB0, hB1]; linarith
    have hk_mem := paramR_mem_Ioo C G hL
    refine ⟨by rw [hc]; simp [mkPt_zero_zero],
      by rw [hc]; simp [isoPortR, B], ?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ h12
      rw [hc]
      have hm := planarEdgeBezier_u_strictMonoOn hBu hk_mem ht₁ ht₂ h12
      simp only [uCoord, CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul,
        isoPortR_apply, PiLp.add_apply] at hm ⊢
      linarith
    · intro t₁ ht₁ t₂ ht₂ h12
      rw [hc]
      have hm := planarEdgeBezier_v_strictMonoOn hB1_nn hBu hBv hk_mem ht₁ ht₂ h12
      simp only [vCoord, CubicBezier.eval_mapAffine, similarityAffine_apply, one_smul,
        isoPortR_apply, PiLp.add_apply] at hm ⊢
      linarith
  · have hlt : b.1 < a.1 := isRightEdge_lt C hR
    have hnotL : ¬ IsLeftEdge C b a := fun hL ↦ not_left_and_right C hL hR
    have hc : contourCurve C G k hk hkn i hi =
        ((planarEdgeBezier (isoPortL (shiftPt C a - shiftPt C b)) (paramL C G b a)).mapAffine
          (similarityAffine (shiftPt C b) 1 isoPortL)).reverse := by
      simp [contourCurve, not_lt.mpr hlt.le, directedEdgeCurve, hnotL, hR, a, b]
    obtain ⟨hy, hu, hv⟩ := shiftInv_right_geom C hR
    set B := isoPortL (shiftPt C a - shiftPt C b)
    have hB0 : B 0 = (C.finalShift.x b : ℝ) - (C.finalShift.x a : ℝ) := by
      simp only [B, isoPortL_zero, PiLp.sub_apply, shiftPt, mkPt_zero]; ring
    have hB1 : B 1 = (C.finalShift.y a : ℝ) - (C.finalShift.y b : ℝ) := by
      simp only [B, isoPortL_one, PiLp.sub_apply, shiftPt, mkPt_one]
    have hy' : (C.finalShift.y b : ℝ) + 2 ≤ (C.finalShift.y a : ℝ) := by exact_mod_cast hy
    have hu' : (uInt C.finalShift a : ℝ) + 8 ≤ (uInt C.finalShift b : ℝ) := by exact_mod_cast hu
    have hv' : (vInt C.finalShift a : ℝ) + 4 ≤ (vInt C.finalShift b : ℝ) := by exact_mod_cast hv
    rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
    have hB1_nn : 0 ≤ B 1 := by rw [hB1]; linarith
    have hBu : 1 ≤ B 0 - B 1 := by rw [hB0, hB1]; linarith
    have hBv : 2 ≤ B 0 + B 1 := by rw [hB0, hB1]; linarith
    have hk_mem := paramL_mem_Ioo C G hR
    refine ⟨by rw [hc]; simp [B, isoPortL_invol],
      by rw [hc]; simp [mkPt_zero_zero], ?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ h12
      rw [hc]
      have hm := planarEdgeBezier_v_strictMonoOn hB1_nn hBu hBv hk_mem
        (a := 1 - t₂) (b := 1 - t₁)
        ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
        (by linarith)
      simp only [uCoord, CubicBezier.eval_reverse, CubicBezier.eval_mapAffine,
        similarityAffine_apply, one_smul, PiLp.add_apply, isoPortL_zero, isoPortL_one] at hm ⊢
      linarith
    · intro t₁ ht₁ t₂ ht₂ h12
      rw [hc]
      have hm := planarEdgeBezier_u_strictMonoOn hBu hk_mem
        (a := 1 - t₂) (b := 1 - t₁)
        ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
        (by linarith)
      simp only [vCoord, CubicBezier.eval_reverse, CubicBezier.eval_mapAffine,
        similarityAffine_apply, one_smul, PiLp.add_apply, isoPortL_zero, isoPortL_one] at hm ⊢
      linarith

/-- Relational predicate: point `p` lies on or below the `k`-th upper contour `Γ_k` (within its
`u`-span `[u(0), u(1)]`). -/
@[expose] def BelowContour [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k) (hkn : k < C.n)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  uCoord (shiftPt C ⟨0, by omega⟩) ≤ uCoord p ∧
    uCoord p ≤ uCoord (shiftPt C ⟨1, by omega⟩) ∧
    ∀ i (hi : i + 1 < (C.contour k).length), ∀ t ∈ Icc (0 : ℝ) 1,
      uCoord ((contourCurve C G k hk hkn i hi).eval t) = uCoord p →
      vCoord p ≤ vCoord ((contourCurve C G k hk hkn i hi).eval t)

/-- Relational predicate: point `p` lies strictly above the `k`-th upper contour `Γ_k`. -/
@[expose] def AboveContour [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k) (hkn : k < C.n)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i (hi : i + 1 < (C.contour k).length), ∀ t ∈ Icc (0 : ℝ) 1,
    uCoord ((contourCurve C G k hk hkn i hi).eval t) = uCoord p →
    vCoord ((contourCurve C G k hk hkn i hi).eval t) < vCoord p

/-- Existence of a contour point matching any `u` in `[u(0), u(1)]`, by IVT along `C.contour k`. -/
lemma exists_contourCurve_u_eq [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hkn : k < C.n) {u₀ : ℝ}
    (hlo : uCoord (shiftPt C ⟨0, by omega⟩) ≤ u₀)
    (hhi : u₀ ≤ uCoord (shiftPt C ⟨1, by omega⟩)) :
    ∃ (i : ℕ) (hi : i + 1 < (C.contour k).length) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
      uCoord ((contourCurve C G k hk hkn i hi).eval t) = u₀ := by
  obtain ⟨hlen, hhead, hlast⟩ := C.contour_endpoints k hk hkn
  have h0_eq : (C.contour k)[0]'(by omega) = ⟨0, by omega⟩ := by
    rw [List.head?_eq_getElem?] at hhead
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead; exact hhead
  have hlast_eq : (C.contour k)[(C.contour k).length - 1]'(by omega) = ⟨1, by omega⟩ := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast
    exact hlast
  -- Pick the smallest m with 1 ≤ m < L.length and u₀ ≤ u(L[m])
  have hex1 : ∃ m : ℕ, ∃ hm : m + 1 < (C.contour k).length,
      uCoord (shiftPt C ((C.contour k)[m]'(by omega))) ≤ u₀ ∧
        u₀ ≤ uCoord (shiftPt C ((C.contour k)[m + 1]'hm)) := by
    have hrec : ∀ m (hm : m < (C.contour k).length),
        u₀ ≤ uCoord (shiftPt C ((C.contour k)[m]'hm)) →
        ∃ i, ∃ hi : i + 1 < (C.contour k).length,
          uCoord (shiftPt C ((C.contour k)[i]'(by omega))) ≤ u₀ ∧
            u₀ ≤ uCoord (shiftPt C ((C.contour k)[i + 1]'hi)) := by
      intro m
      induction m with
      | zero =>
        intro hm hle
        refine ⟨0, by omega, by simpa only [h0_eq] using hlo, ?_⟩
        have hstep := (contour_step_uv_final C hk hkn 0 (by omega)).1
        have hstep_r : (uInt C.finalShift ((C.contour k)[0]'(by omega)) : ℝ) + 4 ≤
            (uInt C.finalShift ((C.contour k)[1]'(by omega)) : ℝ) := by exact_mod_cast hstep
        rw [uInt_cast, uInt_cast] at hstep_r
        have hstep' : uCoord (shiftPt C ((C.contour k)[0]'(by omega))) + 4 ≤
            uCoord (shiftPt C ((C.contour k)[1]'(by omega))) := by
          simpa only [uCoord, shiftPt, mkPt_zero, mkPt_one] using hstep_r
        linarith
      | succ m ih =>
        intro hm hle
        by_cases hprev : u₀ ≤ uCoord (shiftPt C ((C.contour k)[m]'(by omega)))
        · exact ih (by omega) hprev
        · exact ⟨m, hm, le_of_not_ge hprev, hle⟩
    exact hrec ((C.contour k).length - 1) (by omega) (by simpa only [hlast_eq] using hhi)
  rcases hex1 with ⟨i, hi, h1, h2⟩
  obtain ⟨hp0, hp3, _, _⟩ := contourCurve_uv_strictMono C G hk hkn i hi
  set c := contourCurve C G k hk hkn i hi
  have hcont : ContinuousOn (fun t ↦ uCoord (c.eval t)) (Icc 0 1) := by
    have hce : Continuous c.eval := c.contDiff_eval.continuous
    exact (((PiLp.continuous_apply 2 _ 0).comp hce).sub
      ((PiLp.continuous_apply 2 _ 1).comp hce)).continuousOn
  have hmem : u₀ ∈ Icc (uCoord (c.eval 0)) (uCoord (c.eval 1)) := by
    rw [CubicBezier.eval_zero, CubicBezier.eval_one, hp0, hp3]; exact ⟨h1, h2⟩
  obtain ⟨t, ht, htu⟩ := intermediate_value_Icc zero_le_one hcont hmem
  exact ⟨i, hi, t, ht, htu⟩

/-- A point below `Γ_k` can never coincide with a point strictly above `Γ_k`. -/
lemma ne_of_below_above [Fintype V] (C : CanonicalOrdering T) (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (hkn : k < C.n) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : BelowContour C G k hk hkn p) (hq : AboveContour C G k hk hkn q) : p ≠ q := by
  intro heq; subst heq
  obtain ⟨i, hi, t, ht, htu⟩ := exists_contourCurve_u_eq C G hk hkn hp.1 hp.2.1
  have h1 := hp.2.2 i hi t ht htu
  have h2 := hq i hi t ht htu
  linarith


end CanonicalDrawingConstruction

end Papers.arxiv_2410_12083
