module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.StructuralLemmas
public import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Chord Decomposition and Guard-Pocket Tripartition

This module establishes the topological chord-pocket machinery needed for the `OPT = 2` and
`OPT ≥ 3` contradictions in the proof of Lemma 6 (`structural_thr`):

* `GuardInvariants`: the structural invariant satisfied by every guard in an angle-maximal optimal
  guarding `Γ*` (`guardInvariants_of_maxAngleSpan`) and preserved by the sliding deformation of
  Section 6 (`guardInvariants_of_optimal_maximal_line`).
* `boundaryArcPath` and `crosscut_decomposition_polyRegion`: applying `TauCeti`'s crosscut
  decomposition (`Path.IsCrosscut.filledHull_union_filledHull_eq_closure`,
  `filledHull_inter_filledHull_eq_range`, `filledHull_range_union_range_inter_frontier`) to any
  straight-line chord of a simple polygon.
* `GuardPocket`: the tripartition `polyRegion poly = K ∪ B ∪ A` (with `A = M_K ∩ M_B`) cut out by
  the two collinear chords `segment (poly r₂) x` and `segment y (poly r₂)` for any guard satisfying
  `GuardInvariants`, together with the five pocket lemmas:
  1. `exists_guardPocket`: existence of `t_y ∈ Ioo a b`, `t_r ∈ Ioo b (a + n)`, and the tripartition
     `K, B, M_K, M_B` with `K ⊆ M_B` and `B ⊆ M_K`.
  2. `GuardPocket.exists_small_step_K` and `GuardPocket.exists_small_step_B`: points just past
     `g.lastEndpoint` lie in `K \ {poly r₂}` with `0 < cross v (_ - g.pos)` and points just before
     `g.firstEndpoint` lie in `B \ {poly r₂}` with `0 < cross v (_ - g.pos)`.
  3. `GuardPocket.not_sees_of_mem_K_of_mem_B`: no point in `K \ {poly r₂}` sees a point in
     `B \ {poly r₂}` unless both lie on the chord line `cross v (_ - g.pos) = 0`.
  4. `GuardPocket.endParam_ge_of_mem_A`: any guard in `A \ segment y x` starting at `g.endParam`
     with `Real.pi < g'.coveringAngle` that sees a point of `K` with `0 < cross v (_ - g.pos)`
     must reach at least `t_y + n`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Filter Topology

/-! ### `GuardInvariants`: structural invariants for undeformed and slid guards -/

/-- Structural invariants of a contiguous guard `g` used to construct its chord-pocket
tripartition. Holds for every guard of an `(angle, span)`-maximal optimal guarding `Γ*` under
`hnoQ`, and is preserved when sliding a maximal guard along its canonical edge or extension line. -/
structure GuardInvariants {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    (g : ContiguousGuard poly) : Prop where
  not_mem_Q : g.pos ∉ candidateSetQ poly
  not_vertex : ∀ v : Fin n, g.pos ≠ poly v
  param_lt : g.startParam < g.endParam
  span_lt : g.endParam - g.startParam < (n : ℝ)
  first_ne : g.firstEndpoint ≠ g.pos
  last_ne : g.lastEndpoint ≠ g.pos
  pi_lt_angle : Real.pi < g.coveringAngle
  angle_lt_two_pi : g.coveringAngle < 2 * Real.pi
  pos_mem_arc_of_boundary : g.pos ∈ poly.boundary ℝ → g.pos ∈ g.arc
  exists_unique_reflex_last :
    ∃! r₂ : Fin n, IsReflexVertex poly r₂ ∧ poly r₂ ∈ segment ℝ g.pos g.lastEndpoint
  reflex_last_outside :
    ∀ r₂ : Fin n, IsReflexVertex poly r₂ → poly r₂ ∈ segment ℝ g.pos g.lastEndpoint →
      poly r₂ ∈ openSegment ℝ g.pos g.lastEndpoint ∧
        0 < cross (g.lastEndpoint - g.pos) (poly (prevVertex r₂) - poly r₂) ∧
        0 < cross (g.lastEndpoint - g.pos) (poly (nextVertex r₂) - poly r₂)
  not_onEdgeOrExtLine_last : ¬ OnEdgeOrExtLine poly g.pos (g.lastEndpoint - g.pos)

/-- Every guard of an `(angle, span)`-maximal optimal guarding `Γ*` satisfies `GuardInvariants`
under `hnoQ`. -/
theorem guardInvariants_of_maxAngleSpan {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hmax : IsMaxAngleSpanGuarding Γ)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) :
    GuardInvariants poly (Γ.guards i) := by
  obtain ⟨hnotQ, hnv, hf_ne, hl_ne, hlt, hspan⟩ :=
    maxAngleSpan_guard_basics hs hccw hnotStar hmax hnoQ i
  obtain ⟨hga_eq, _, hcov_lt⟩ :=
    guardAngle_eq_coveringAngle_bounds hs hccw hnotStar hmax hnoQ i
  obtain ⟨_, ⟨hex_r2, hout_r2⟩⟩ :=
    reflex_inside_lemma hs hccw hnotStar hmax hnoQ i
  obtain ⟨hpi_lt, hbd_arc⟩ :=
    angle_lemma_strict hs hccw hnotStar hmax hnoQ i
  refine ⟨hnotQ, hnv, hlt, hspan, hf_ne, hl_ne, hpi_lt, hcov_lt, hbd_arc, hex_r2, hout_r2, ?_⟩
  intro hlin
  exact (ray_not_collinear_of_onEdgeOrExtLine hs hccw hnotStar hmax hnoQ i
    (sub_ne_zero.mpr hl_ne) hlin).2 (cross_self _)

/-- Any maximal guard `g = Γ.guards i` of an optimal guarding `Γ` lying on an edge/extension line
`L_w` with `cross u w < 0`, `cross v w < 0`, `Real.pi < g.coveringAngle < 2 * Real.pi`, and
`g.pos ∈ ∂P → g.pos ∈ g.arc` satisfies `GuardInvariants` under `hnoQ`. -/
theorem guardInvariants_of_optimal_maximal_line {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (hnotStar : ¬ IsStarShaped poly)
    {m : ℕ} {Γ : ContiguousGuarding poly m} (hopt : Γ.IsOptimal)
    (hnoQ : ∀ (k : ℕ) (Γ' : ContiguousGuarding poly k),
      Γ'.IsOptimal → ∀ j : Fin k, (Γ'.guards j).pos ∉ candidateSetQ poly)
    (i : Fin m) (hmax_i : (Γ.guards i).IsMaximal)
    (hlt : (Γ.guards i).startParam < (Γ.guards i).endParam)
    (hspan : (Γ.guards i).endParam - (Γ.guards i).startParam < (n : ℝ))
    {w : ℂ} (hw : w ≠ 0) (hline : OnEdgeOrExtLine poly (Γ.guards i).pos w)
    (huw : cross ((Γ.guards i).firstEndpoint - (Γ.guards i).pos) w < 0)
    (hvw : cross ((Γ.guards i).lastEndpoint - (Γ.guards i).pos) w < 0)
    (hpi : Real.pi < (Γ.guards i).coveringAngle)
    (hlt2pi : (Γ.guards i).coveringAngle < 2 * Real.pi)
    (hbd_arc : (Γ.guards i).pos ∈ poly.boundary ℝ → (Γ.guards i).pos ∈ (Γ.guards i).arc) :
    GuardInvariants poly (Γ.guards i) := by
  set g := Γ.guards i
  have hnotQ : g.pos ∉ candidateSetQ poly := hnoQ m Γ hopt i
  have hnv : ∀ v : Fin n, g.pos ≠ poly v := fun v hv =>
    hnotQ (mem_candidateSetQ_iff.mpr (Or.inl ⟨v, hv⟩))
  obtain ⟨⟨hf_ne, _⟩, ⟨hl_ne, r₂₀, hr₂₀, _, hr₂₀_seg, _⟩⟩ :=
    on_ray_lemma hs hccw hnotStar g hmax_i
  have hnot_v : ¬ OnEdgeOrExtLine poly g.pos (g.lastEndpoint - g.pos) := fun hlin =>
    hnotQ (mem_candidateSetQ_of_transverse_lines hs hlin hline hvw.ne)
  have hsees_le : Sees poly g.pos g.lastEndpoint :=
    ContiguousGuard.lastEndpoint_eq g ▸ g.covers g.endParam ⟨g.param_le, le_rfl⟩
  have hneg_line : OnEdgeOrExtLine poly g.pos (-w) :=
    hline.elim (fun ⟨k, hgk, hcr⟩ => Or.inl ⟨k, hgk, by rw [cross_neg_left, hcr, neg_zero]⟩)
      (fun ⟨S, hS, hgS, hlS⟩ =>
        Or.inr ⟨S, hS, hgS, fun z hz => by rw [cross_neg_left, hlS z hz, neg_zero]⟩)
  refine ⟨hnotQ, hnv, hlt, hspan, hf_ne, hl_ne, hpi, hlt2pi, hbd_arc, ?_, ?_, hnot_v⟩
  · refine ⟨r₂₀, ⟨hr₂₀, hr₂₀_seg⟩, fun r' ⟨hr', hr'_seg⟩ => ?_⟩
    by_contra hne
    exact hnot_v (onEdgeOrExtLine_of_two_reflex_on_ray hs hnv hsees_le hne hr' hr₂₀ hr'_seg
      hr₂₀_seg)
  · intro r₂ hr₂ hr₂_seg
    have hne_le : g.lastEndpoint ≠ poly r₂ := fun heq =>
      slide_contradiction_of_unblocked_endpoints hs hccw hopt hnoQ i hlt (neg_ne_zero.mpr hw)
        hneg_line (Or.inl (by rw [cross_neg_right]; linarith)) (Or.inr ⟨r₂, hr₂, heq⟩)
    have hr₂_open : poly r₂ ∈ openSegment ℝ g.pos g.lastEndpoint := by
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hr₂_seg
      refine ⟨a, b, lt_of_le_of_ne ha fun h0 => ?_, lt_of_le_of_ne hb fun h0 => ?_, hab, hcomb⟩
      · have hb1 : b = 1 := by linarith
        rw [← h0, hb1, zero_smul, one_smul, zero_add] at hcomb
        exact hne_le hcomb
      · have ha1 : a = 1 := by linarith
        rw [← h0, ha1, zero_smul, one_smul, add_zero] at hcomb
        exact hnv r₂ hcomb
    have hside := endpoint_reflex_side_last hs hccw hnv hlt g.covers
      (by rw [← ContiguousGuard.lastEndpoint_eq g]; exact hl_ne.symm) hr₂
      (by rw [← ContiguousGuard.lastEndpoint_eq g]; exact hr₂_open)
    rw [← ContiguousGuard.lastEndpoint_eq g] at hside
    obtain ⟨h1, h2⟩ := hside.resolve_left hnot_v
    have hsees_r2 : Sees poly g.pos (poly r₂) :=
      sees_iff.mpr (((convex_segment g.pos g.lastEndpoint).segment_subset
        (left_mem_segment ℝ _ _) hr₂_seg).trans hsees_le.segment_subset)
    have hray_r2 : ∃ α : ℝ, 0 < α ∧ poly r₂ - g.pos = α • (g.lastEndpoint - g.pos) := by
      obtain ⟨a, b, _, hb, hab, hcomb⟩ := hr₂_open
      exact ⟨b, hb, by rw [← hcomb, show a = 1 - b by linarith]; module⟩
    have hne_prev := two_pi_not_collinear_reflex_adj hs hccw hnv hnot_v hr₂ hsees_r2 hray_r2 true
    have hne_next := two_pi_not_collinear_reflex_adj hs hccw hnv hnot_v hr₂ hsees_r2 hray_r2 false
    simp only [↓reduceIte, Bool.false_eq_true] at hne_prev hne_next
    exact ⟨hr₂_open, lt_of_le_of_ne h1 hne_prev.symm, lt_of_le_of_ne h2 hne_next.symm⟩

/-! ### Basic Polygon Topology & Crosscut Decomposition -/

/-- The interior `polyInterior poly` is open. -/
theorem isOpen_polyInterior {n : ℕ} (poly : Polygon ℂ n) : IsOpen (polyInterior poly) := by
  rw [polyInterior_eq]; exact isOpen_interior

/-- The interior `polyInterior poly` is contained in `polyRegion poly`. -/
theorem polyInterior_subset_polyRegion {n : ℕ} (poly : Polygon ℂ n) :
    polyInterior poly ⊆ polyRegion poly := by
  rw [polyInterior_eq]; exact interior_subset

/-- `ZMod.finEquiv n r` equals `(r.val : ZMod n)`. -/
theorem zmod_finEquiv_eq_natCast {n : ℕ} [NeZero n] (r : Fin n) :
    ZMod.finEquiv n r = (r.val : ZMod n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact (ZMod.natCast_zmod_val (n := m + 1) r).symm

/-- Periodicity of `poly.boundaryParam` by `+(n : ℝ)`. -/
theorem boundaryParam_add_nat_period {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (t : ℝ) :
    poly.boundaryParam (t + (n : ℝ)) = poly.boundaryParam t := by
  simpa using boundaryParam_add_int_period poly t 1

/-- The closure of `polyInterior poly` equals `polyRegion poly` for any simple polygon. -/
theorem closure_polyInterior {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) :
    closure (polyInterior poly) = polyRegion poly := by
  rw [polyInterior_eq_sdiff hs, polyRegion_eq]
  exact hs.isJordanCurve_boundary.closure_filledHull_sdiff

/-- The frontier of `polyInterior poly` equals `poly.boundary ℝ` for any simple polygon. -/
theorem frontier_polyInterior {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) :
    frontier (polyInterior poly) = poly.boundary ℝ := by
  rw [frontier, closure_polyInterior hs, interior_eq_iff_isOpen.mpr (isOpen_polyInterior poly),
    polyInterior_eq_sdiff hs, sdiff_sdiff_eq_self (boundary_subset_polyRegion poly)]

/-- Injectivity of `poly.boundaryParam` on any half-open interval `[a, a + n)` of length `n`. -/
theorem boundaryParam_injOn_Ico {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    (a : ℝ) : InjOn poly.boundaryParam (Ico a (a + (n : ℝ))) := by
  intro s hsI t htI heq
  set ks : ℤ := ⌊s / (n : ℝ)⌋
  set kt : ℤ := ⌊t / (n : ℝ)⌋
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs0 : s - (ks : ℝ) * (n : ℝ) ∈ Ico (0 : ℝ) (n : ℝ) := by
    have h1 := Int.floor_le (s / (n : ℝ))
    have h2 := Int.lt_floor_add_one (s / (n : ℝ))
    constructor
    · have := mul_le_mul_of_nonneg_right h1 hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at this; linarith
    · have := mul_lt_mul_of_pos_right h2 hn_pos
      rw [div_mul_cancel₀ _ hn_pos.ne'] at this; linarith
  have ht0 : t - (kt : ℝ) * (n : ℝ) ∈ Ico (0 : ℝ) (n : ℝ) := by
    have h1 := Int.floor_le (t / (n : ℝ))
    have h2 := Int.lt_floor_add_one (t / (n : ℝ))
    constructor
    · have := mul_le_mul_of_nonneg_right h1 hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at this; linarith
    · have := mul_lt_mul_of_pos_right h2 hn_pos
      rw [div_mul_cancel₀ _ hn_pos.ne'] at this; linarith
  have heq0 : poly.boundaryParam (s - (ks : ℝ) * (n : ℝ)) =
      poly.boundaryParam (t - (kt : ℝ) * (n : ℝ)) := by
    have hps : poly.boundaryParam (s - (ks : ℝ) * (n : ℝ)) = poly.boundaryParam s := by
      have h := boundaryParam_add_int_period poly (s - (ks : ℝ) * (n : ℝ)) ks
      simpa [sub_add_cancel] using h.symm
    have hpt : poly.boundaryParam (t - (kt : ℝ) * (n : ℝ)) = poly.boundaryParam t := by
      have h := boundaryParam_add_int_period poly (t - (kt : ℝ) * (n : ℝ)) kt
      simpa [sub_add_cancel] using h.symm
    rw [hps, hpt, heq]
  have hmod := hs.injOn_boundaryParam hs0 ht0 heq0
  have hdiff : s - t = ((ks - kt : ℤ) : ℝ) * (n : ℝ) := by push_cast; linarith
  have hlt_n : |s - t| < (n : ℝ) :=
    abs_lt.mpr ⟨by linarith [hsI.1, htI.2], by linarith [hsI.2, htI.1]⟩
  have hk_eq : ks - kt = 0 := by
    by_contra hne
    have habs : (1 : ℝ) ≤ |((ks - kt : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |ks - kt| := Int.one_le_abs hne
      exact_mod_cast this
    have : (n : ℝ) ≤ |s - t| := by
      rw [hdiff, abs_mul, abs_of_pos hn_pos]; nlinarith
    linarith
  have hk0 : ((ks - kt : ℤ) : ℝ) = 0 := by exact_mod_cast hk_eq
  rw [hk0, zero_mul] at hdiff; linarith

/-- Any point `poly.boundaryParam t` has a unique representative in `Ico a (a + n)`. -/
theorem exists_mem_Ico_boundaryParam_eq {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (a t : ℝ) :
    ∃ t' ∈ Ico a (a + (n : ℝ)), poly.boundaryParam t' = poly.boundaryParam t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set k : ℤ := ⌊(t - a) / (n : ℝ)⌋
  refine ⟨t - (k : ℝ) * (n : ℝ), ⟨?_, ?_⟩, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((t - a) / (n : ℝ))) hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne'] at h1; linarith
  · have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((t - a) / (n : ℝ))) hn_pos
    rw [div_mul_cancel₀ _ hn_pos.ne'] at h2; linarith
  · have h := boundaryParam_add_int_period poly (t - (k : ℝ) * (n : ℝ)) k
    simpa [sub_add_cancel] using h.symm

/-- Parametrized path along the CCW boundary arc `[t₁, t₂]` of `poly`. -/
noncomputable def boundaryArcPath {n : ℕ} [NeZero n] (poly : Polygon ℂ n)
    (t₁ t₂ : ℝ) : Path (poly.boundaryParam t₁) (poly.boundaryParam t₂) where
  toFun s := poly.boundaryParam (t₁ + (s : ℝ) * (t₂ - t₁))
  continuous_toFun := poly.continuous_boundaryParam.comp (by fun_prop)
  source' := by simp
  target' := by simp

theorem range_boundaryArcPath {n : ℕ} [NeZero n] (poly : Polygon ℂ n) {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    range (boundaryArcPath poly t₁ t₂) = boundaryArc poly t₁ t₂ := by
  ext z
  simp only [mem_range, boundaryArcPath, Path.coe_mk_mk, mem_boundaryArc_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨t₁ + (s : ℝ) * (t₂ - t₁), ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨(t - t₁) / (t₂ - t₁), div_nonneg (by linarith [ht.1]) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [ht.2])⟩, ?_⟩
    congr 1; field_simp [(sub_pos.mpr h).ne']; ring

theorem injective_boundaryArcPath {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    {t₁ t₂ : ℝ} (h₁ : t₁ < t₂) (h₂ : t₂ - t₁ < (n : ℝ)) :
    Function.Injective (boundaryArcPath poly t₁ t₂) := by
  intro s₁ s₂ heq
  have h1 : t₁ + (s₁ : ℝ) * (t₂ - t₁) ∈ Ico t₁ (t₁ + (n : ℝ)) :=
    ⟨by nlinarith [s₁.2.1], by nlinarith [s₁.2.2]⟩
  have h2 : t₁ + (s₂ : ℝ) * (t₂ - t₁) ∈ Ico t₁ (t₁ + (n : ℝ)) :=
    ⟨by nlinarith [s₂.2.1], by nlinarith [s₂.2.2]⟩
  have heq' := boundaryParam_injOn_Ico hs t₁ h1 h2 heq
  exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr h₁).ne' (by linarith))

/-- A straight-line chord whose open segment lies in `polyInterior poly` and whose distinct
endpoints lie on `poly.boundary ℝ` is a `Path.IsCrosscut` of `polyInterior poly`. -/
theorem isCrosscut_segment_polyInterior {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {x y : ℂ} (hxy : x ≠ y)
    (hx : x ∈ poly.boundary ℝ) (hy : y ∈ poly.boundary ℝ)
    (hopen : openSegment ℝ x y ⊆ polyInterior poly) :
    (Path.segment x y).IsCrosscut (polyInterior poly) := by
  rw [Path.isCrosscut_def, frontier_polyInterior hs]
  refine ⟨Path.segment_injective_of_ne hxy, hx, hy, fun s hsI => hopen ?_⟩
  have hs0 : (0 : ℝ) < (s : ℝ) := hsI.1
  have hs1 : (s : ℝ) < 1 := hsI.2
  refine ⟨1 - (s : ℝ), (s : ℝ), by linarith, hs0, by ring, ?_⟩
  change (1 - (s : ℝ)) • x + (s : ℝ) • y = AffineMap.lineMap x y (s : ℝ)
  rw [AffineMap.lineMap_apply_module]

/-- Chord decomposition of a simple polygon along a straight-line crosscut between
`poly.boundaryParam t₁` and `poly.boundaryParam t₂` (`t₁ < t₂ < t₁ + n`). -/
theorem crosscut_decomposition_polyRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {t₁ t₂ : ℝ} (h₁ : t₁ < t₂) (h₂ : t₂ < t₁ + (n : ℝ))
    (hopen : openSegment ℝ (poly.boundaryParam t₁) (poly.boundaryParam t₂) ⊆ polyInterior poly) :
    let x₁ := poly.boundaryParam t₁
    let x₂ := poly.boundaryParam t₂
    let C₁ := TauCeti.filledHull (segment ℝ x₁ x₂ ∪ boundaryArc poly t₁ t₂)
    let C₂ := TauCeti.filledHull (segment ℝ x₁ x₂ ∪ boundaryArc poly t₂ (t₁ + (n : ℝ)))
    C₁ ∪ C₂ = polyRegion poly ∧
    C₁ ∩ C₂ = segment ℝ x₁ x₂ ∧
    IsClosed C₁ ∧ IsClosed C₂ ∧
    C₁ ∩ poly.boundary ℝ = boundaryArc poly t₁ t₂ ∧
    C₂ ∩ poly.boundary ℝ = boundaryArc poly t₂ (t₁ + (n : ℝ)) ∧
    closure (C₁ \ (segment ℝ x₁ x₂ ∪ boundaryArc poly t₁ t₂)) = C₁ ∧
    closure (C₂ \ (segment ℝ x₁ x₂ ∪ boundaryArc poly t₂ (t₁ + (n : ℝ)))) = C₂ ∧
    Disjoint (C₁ \ (segment ℝ x₁ x₂ ∪ boundaryArc poly t₁ t₂))
      (C₂ \ (segment ℝ x₁ x₂ ∪ boundaryArc poly t₂ (t₁ + (n : ℝ)))) := by
  set x₁ := poly.boundaryParam t₁
  set x₂ := poly.boundaryParam t₂
  have hne : x₁ ≠ x₂ := fun h => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have := boundaryParam_injOn_Ico hs t₁ ⟨le_rfl, by linarith⟩ ⟨h₁.le, h₂⟩ h
    linarith
  have hτ : (Path.segment x₁ x₂).IsCrosscut (polyInterior poly) :=
    isCrosscut_segment_polyInterior hs hne (poly.boundaryParam_mem_boundary t₁)
      (poly.boundaryParam_mem_boundary t₂) hopen
  have hUo : IsOpen (polyInterior poly) := isOpen_polyInterior poly
  have hUb : Bornology.IsBounded (polyInterior poly) :=
    (isCompact_polyRegion hs).isBounded.subset (polyInterior_subset_polyRegion poly)
  have hUJ : TauCeti.IsJordanCurve (frontier (polyInterior poly)) := by
    rw [frontier_polyInterior hs]; exact hs.isJordanCurve_boundary
  set α : Path x₁ x₂ := boundaryArcPath poly t₁ t₂
  have hα_inj : Function.Injective α := injective_boundaryArcPath hs h₁ (by linarith)
  have hα_rng : range α = boundaryArc poly t₁ t₂ := range_boundaryArcPath poly h₁
  have hαf : range α ⊆ frontier (polyInterior poly) := by
    rw [frontier_polyInterior hs, hα_rng]
    intro z hz; rw [mem_boundaryArc_iff] at hz; obtain ⟨t, _, rfl⟩ := hz
    exact poly.boundaryParam_mem_boundary t
  have hβ_end : poly.boundaryParam (t₁ + (n : ℝ)) = x₁ :=
    boundaryParam_add_nat_period poly t₁
  set β : Path x₁ x₂ := (boundaryArcPath poly t₂ (t₁ + (n : ℝ))).symm.cast hβ_end.symm rfl
  have hβ_inj : Function.Injective β := by
    intro s₁ s₂ heq
    have h2 : (t₁ + (n : ℝ)) - t₂ < (n : ℝ) := by linarith
    have hinj := injective_boundaryArcPath hs h₂ h2
    have hsym : (boundaryArcPath poly t₂ (t₁ + (n : ℝ))) (unitInterval.symm s₁) =
        (boundaryArcPath poly t₂ (t₁ + (n : ℝ))) (unitInterval.symm s₂) := heq
    have := hinj hsym
    exact Subtype.ext (by
      have := congrArg Subtype.val this
      simp only [unitInterval.coe_symm_eq] at this; linarith)
  have hβ_rng : range β = boundaryArc poly t₂ (t₁ + (n : ℝ)) := by
    have h1 : range β = range (boundaryArcPath poly t₂ (t₁ + (n : ℝ))).symm := by
      ext z; simp [β]
    rw [h1, Path.symm_range, range_boundaryArcPath poly h₂]
  have hβf : range β ⊆ frontier (polyInterior poly) := by
    rw [frontier_polyInterior hs, hβ_rng]
    intro z hz; rw [mem_boundaryArc_iff] at hz; obtain ⟨t, _, rfl⟩ := hz
    exact poly.boundaryParam_mem_boundary t
  have hαβ : range α ∩ range β = {x₁, x₂} := by
    rw [hα_rng, hβ_rng]
    ext z; simp only [mem_inter_iff, mem_boundaryArc_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, hsI, rfl⟩, ⟨t, htI, hst⟩⟩
      rcases eq_or_lt_of_le htI.2 with rfl | ht_lt
      · left; exact hst.symm.trans hβ_end
      · have hs' : s ∈ Ico t₁ (t₁ + (n : ℝ)) := ⟨hsI.1, by linarith [hsI.2]⟩
        have ht' : t ∈ Ico t₁ (t₁ + (n : ℝ)) := ⟨by linarith [htI.1], ht_lt⟩
        have hst_eq := boundaryParam_injOn_Ico hs t₁ hs' ht' hst.symm
        right; have : s = t₂ := by linarith [hsI.2, htI.1]
        rw [this]
    · rintro (rfl | rfl)
      · exact ⟨⟨t₁, ⟨le_rfl, h₁.le⟩, rfl⟩, ⟨t₁ + (n : ℝ), ⟨h₂.le, le_rfl⟩, hβ_end⟩⟩
      · exact ⟨⟨t₂, ⟨h₁.le, le_rfl⟩, rfl⟩, ⟨t₂, ⟨le_rfl, h₂.le⟩, rfl⟩⟩
  have hseg : range (Path.segment x₁ x₂) = segment ℝ x₁ x₂ := Path.range_segment x₁ x₂
  have hunion := hτ.filledHull_union_filledHull_eq_closure hUo hUb hUJ hα_inj hβ_inj hαf hβf hαβ
  have hinter := hτ.filledHull_inter_filledHull_eq_range hUo hUb hUJ hα_inj hβ_inj hαf hβf hαβ
  have hfr1 := hτ.filledHull_range_union_range_inter_frontier hUo hUb hUJ hαf
  have hfr2 := hτ.filledHull_range_union_range_inter_frontier hUo hUb hUJ hβf
  have hJ1 := hτ.isJordanCurve_range_union_range hUo hα_inj hαf
  have hJ2 := hτ.isJordanCurve_range_union_range hUo hβ_inj hβf
  have hdisj := (hτ.disjoint_and_union_filledHull_sdiff hUo hUb hUJ hα_inj hβ_inj hαf hβf hαβ).1
  rw [hseg, hα_rng, hβ_rng, closure_polyInterior hs] at hunion
  rw [hseg, hα_rng, hβ_rng] at hinter hdisj
  rw [hseg, hα_rng, frontier_polyInterior hs] at hfr1
  rw [hseg, hβ_rng, frontier_polyInterior hs] at hfr2
  rw [hseg, hα_rng] at hJ1
  rw [hseg, hβ_rng] at hJ2
  exact ⟨hunion, hinter, hJ1.isClosed.isClosed_filledHull, hJ2.isClosed.isClosed_filledHull,
    hfr1, hfr2, hJ1.closure_filledHull_sdiff, hJ2.closure_filledHull_sdiff, hdisj⟩

/-- If two closed sets `C₁, C₂` cover a connected set `S` with `a ∈ S ∩ C₁` and `b ∈ S ∩ C₂`,
then `S` meets `C₁ ∩ C₂`. -/
theorem exists_mem_inter_of_isPreconnected_subset_union {S C₁ C₂ : Set ℂ}
    (hS : IsPreconnected S) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hsub : S ⊆ C₁ ∪ C₂) {a b : ℂ} (haS : a ∈ S) (ha₁ : a ∈ C₁)
    (hbS : b ∈ S) (hb₂ : b ∈ C₂) :
    ∃ w ∈ S, w ∈ C₁ ∩ C₂ := by
  obtain ⟨w, hwS, hw12⟩ := isPreconnected_closed_iff.mp hS C₁ C₂ hC₁ hC₂ hsub
    ⟨a, haS, ha₁⟩ ⟨b, hbS, hb₂⟩
  exact ⟨w, hwS, hw12⟩

/-- Every segment in `polyRegion` between `C₁` and `C₂` (where `C₁, C₂` are closed with
`C₁ ∪ C₂ = polyRegion` and `C₁ ∩ C₂ = T`) intersects `T`. -/
theorem exists_mem_cut_of_sees {n : ℕ} {poly : Polygon ℂ n} {C₁ C₂ T : Set ℂ}
    (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hun : C₁ ∪ C₂ = polyRegion poly)
    (hint : C₁ ∩ C₂ = T) {a b : ℂ} (hsees : Sees poly a b) (ha : a ∈ C₁) (hb : b ∈ C₂) :
    ∃ w ∈ segment ℝ a b, w ∈ T := by
  obtain ⟨w, hwS, hwI⟩ := exists_mem_inter_of_isPreconnected_subset_union
    (convex_segment a b).isPreconnected hC₁ hC₂ (hun.symm ▸ sees_iff.mp hsees)
    (left_mem_segment ℝ a b) ha (right_mem_segment ℝ a b) hb
  exact ⟨w, hwS, hint ▸ hwI⟩

/-! ### Convex Vertex Exterior Cone (for small CCW steps from a convex endpoint) -/

/-- Near a non-reflex (hence strictly convex) vertex `poly e` of a simple CCW polygon, every point
in a sufficiently small ball with `cross d₁ (z - poly e) < 0 ∨ cross d₂ (z - poly e) < 0` lies
outside `polyRegion poly`. -/
theorem exists_ball_convex_vertex_outside {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hccw : IsCCW poly) (e : Fin n)
    (hconv : 0 < cross (poly e - poly (prevVertex e)) (poly (nextVertex e) - poly e)) :
    ∃ ρ > 0, ∀ z ∈ Metric.ball (poly e) ρ,
      (cross (poly e - poly (prevVertex e)) (z - poly e) < 0 ∨
        cross (poly (nextVertex e) - poly e) (z - poly e) < 0) →
      z ∉ polyRegion poly := by
  set d₁ := poly e - poly (prevVertex e)
  set d₂ := poly (nextVertex e) - poly e
  have hd₁_ne : d₁ ≠ 0 := by
    have hnd := hs.hasNondegenerateEdges (prevVertex e)
    change poly (prevVertex e) ≠ poly (nextVertex (prevVertex e)) at hnd
    rw [nextVertex_prevVertex] at hnd; exact sub_ne_zero.mpr hnd.symm
  have hd₂_ne : d₂ ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges e).symm
  let K : Set ℂ := ⋃ (j : Fin n) (_ : j ≠ prevVertex e ∧ j ≠ e), poly.edgeSet ℝ j
  have hK_closed : IsClosed K := by
    refine isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => ?_
    rw [Polygon.edgeSet_eq_image_edgePath]
    have hcont : Continuous (poly.edgePath ℝ j) := by
      have hlin : (poly.edgePath ℝ j : ℝ → ℂ) =
          fun s => (1 - s) • poly j + s • poly (nextVertex j) := by
        funext s; exact AffineMap.lineMap_apply_module _ _ _
      rw [hlin]; fun_prop
    exact (isCompact_Icc.image hcont).isClosed
  have he_notK : poly e ∉ K := by
    simp only [K, mem_iUnion]
    rintro ⟨j, ⟨hj1, hj2⟩, hje⟩
    have he_ee : poly e ∈ poly.edgeSet ℝ e := poly.apply_mem_edgeSet_self ℝ e
    rcases hs.eq_vertex_of_mem_edgeSet hj2 hje he_ee with ⟨hrot, _⟩ | ⟨hrot, hxv⟩
    · apply hj1
      have := congrArg (finRotate n).symm hrot.symm
      simpa [prevVertex_eq_finRotate_symm] using this
    · have : poly (nextVertex e) = poly e := by
        change poly (finRotate n e) = poly e; rw [← hrot]; exact hxv.symm
      exact hd₂_ne (sub_eq_zero.mpr this)
  obtain ⟨ρ₀, hρ₀, hball_K⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl (poly e) he_notK
  set ρ := min ρ₀ (min (‖d₁‖ / 2) (‖d₂‖ / 2))
  have hρ : 0 < ρ :=
    lt_min hρ₀ (lt_min (div_pos (norm_pos_iff.mpr hd₁_ne) two_pos)
      (div_pos (norm_pos_iff.mpr hd₂_ne) two_pos))
  refine ⟨ρ, hρ, ?_⟩
  set U₁ := {z : ℂ | z ∈ Metric.ball (poly e) ρ ∧ cross d₁ (z - poly e) < 0}
  set U₂ := {z : ℂ | z ∈ Metric.ball (poly e) ρ ∧ cross d₂ (z - poly e) < 0}
  set E := U₁ ∪ U₂
  have hU₁_conv : Convex ℝ U₁ := by
    intro a ha b hb α β hα hβ hαβ
    refine ⟨(convex_ball (poly e) ρ) ha.1 hb.1 hα hβ hαβ, ?_⟩
    have hsub : (α • a + β • b) - poly e = α • (a - poly e) + β • (b - poly e) := by
      have : poly e = (α + β) • poly e := by rw [hαβ, one_smul]
      (conv_lhs => rw [this]); module
    rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
    rcases eq_or_lt_of_le hα with rfl | hαp
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]; linarith [hb.2]
    · nlinarith [ha.2, hb.2]
  have hU₂_conv : Convex ℝ U₂ := by
    intro a ha b hb α β hα hβ hαβ
    refine ⟨(convex_ball (poly e) ρ) ha.1 hb.1 hα hβ hαβ, ?_⟩
    have hsub : (α • a + β • b) - poly e = α • (a - poly e) + β • (b - poly e) := by
      have : poly e = (α + β) • poly e := by rw [hαβ, one_smul]
      (conv_lhs => rw [this]); module
    rw [hsub, cross_add_right, cross_smul_right, cross_smul_right]
    rcases eq_or_lt_of_le hα with rfl | hαp
    · have hβ1 : β = 1 := by linarith
      rw [hβ1]; linarith [hb.2]
    · nlinarith [ha.2, hb.2]
  have hU₁₂_ne : (U₁ ∩ U₂).Nonempty := by
    set dir := d₁ - d₂
    have hdir_ne : dir ≠ 0 := fun h0 => by
      have : d₁ = d₂ := sub_eq_zero.mp h0
      rw [this, cross_self] at hconv; linarith
    set ε := ρ / (2 * ‖dir‖)
    have hε : 0 < ε := div_pos hρ (mul_pos two_pos (norm_pos_iff.mpr hdir_ne))
    refine ⟨poly e + ε • dir, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
      dsimp only [ε]; field_simp [(norm_pos_iff.mpr hdir_ne).ne']; linarith
    · rw [add_sub_cancel_left, cross_smul_right, cross_sub_right, cross_self, zero_sub]
      nlinarith
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
      dsimp only [ε]; field_simp [(norm_pos_iff.mpr hdir_ne).ne']; linarith
    · rw [add_sub_cancel_left, cross_smul_right, cross_sub_right, cross_self, sub_zero,
        cross_antisymm]
      nlinarith
  have hE_conn : IsPreconnected E :=
    hU₁_conv.isPreconnected.union' hU₁₂_ne hU₂_conv.isPreconnected
  have hE_disj : Disjoint E (poly.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro z hzE hzbd
    have hz_ball : z ∈ Metric.ball (poly e) ρ := hzE.elim (fun h => h.1) (fun h => h.1)
    rw [Polygon.boundary, mem_iUnion] at hzbd
    obtain ⟨j, hzj⟩ := hzbd
    by_cases hj : j = prevVertex e ∨ j = e
    · rcases hj with hj1 | hj2
      · rw [hj1, Polygon.edgeSet_eq_image_edgePath] at hzj
        obtain ⟨s, hsI, rfl⟩ := hzj
        have hl := AffineMap.lineMap_apply_module (poly (prevVertex e))
          (poly (nextVertex (prevVertex e))) s
        change poly.edgePath ℝ (prevVertex e) s = _ at hl
        rw [nextVertex_prevVertex] at hl
        have hsub : poly.edgePath ℝ (prevVertex e) s - poly e = (-(1 - s)) • d₁ := by
          rw [hl]; dsimp only [d₁]; module
        rcases hzE with ⟨_, h1⟩ | ⟨_, h2⟩
        · rw [hsub, cross_smul_right, cross_self, mul_zero] at h1; linarith
        · rw [hsub, cross_smul_right, cross_antisymm d₂ d₁] at h2
          nlinarith [hsI.2]
      · rw [hj2, Polygon.edgeSet_eq_image_edgePath] at hzj
        obtain ⟨s, hsI, rfl⟩ := hzj
        have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s
        change poly.edgePath ℝ e s = _ at hl
        have hsub : poly.edgePath ℝ e s - poly e = s • d₂ := by
          rw [hl]; dsimp only [d₂]; module
        rcases hzE with ⟨_, h1⟩ | ⟨_, h2⟩
        · rw [hsub, cross_smul_right] at h1; nlinarith [hsI.1]
        · rw [hsub, cross_smul_right, cross_self, mul_zero] at h2; linarith
    · push Not at hj
      exact hball_K (Metric.ball_subset_ball (min_le_left _ _) hz_ball)
        (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hzj⟩⟩)
  -- Find a witness point in `E ∩ (polyRegion poly)ᶜ` via `exists_ball_edge_halfdisks` on edge `e`.
  have hE_out : (E ∩ (polyRegion poly)ᶜ).Nonempty := by
    set s₀ := min (1 / 2 : ℝ) (ρ / (4 * ‖d₂‖))
    have hs₀_pos : 0 < s₀ := lt_min (by norm_num)
      (div_pos hρ (mul_pos (by norm_num) (norm_pos_iff.mpr hd₂_ne)))
    have hs₀_lt : s₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨δ, hδ, _, hright⟩ := exists_ball_edge_halfdisks hs hccw e
      (show (e.val : ℝ) + s₀ ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) from
        ⟨by linarith, by linarith⟩)
    set w := -Complex.I * d₂
    have hw_ne : w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hd₂_ne
    have hcw : cross d₂ w < 0 := by
      dsimp only [w]; simp only [cross_eq_re_im]
      simp only [neg_mul, Complex.neg_re, Complex.neg_im, Complex.I_mul_re, Complex.I_mul_im]
      have hpos : 0 < Complex.normSq d₂ := Complex.normSq_pos.mpr hd₂_ne
      rw [Complex.normSq_apply] at hpos; nlinarith
    set η := min (δ / (2 * ‖w‖)) (ρ / (4 * ‖w‖))
    have hη : 0 < η := lt_min (div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hw_ne)))
      (div_pos hρ (mul_pos (by norm_num) (norm_pos_iff.mpr hw_ne)))
    set p₀ := poly.boundaryParam ((e.val : ℝ) + s₀)
    have hp₀_eq : p₀ = poly e + s₀ • d₂ := by
      dsimp only [p₀]
      rw [poly.boundaryParam_eq_edgePath (e.val : ℤ) ⟨by norm_num [hs₀_pos.le],
        by norm_num [hs₀_lt.le]⟩]
      have hidx : (ZMod.finEquiv n).symm ((e.val : ℤ) : ZMod n) = e := by
        rw [Int.cast_natCast, ← zmod_finEquiv_eq_natCast]
        exact (ZMod.finEquiv n).symm_apply_apply e
      rw [hidx]; simp only [Int.cast_natCast, add_sub_cancel_left]
      have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) s₀
      change poly.edgePath ℝ e s₀ = _ at hl; rw [hl]; dsimp only [d₂]; module
    refine ⟨p₀ + η • w, Or.inr ⟨?_, ?_⟩, hright ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, hp₀_eq, show poly e + s₀ • d₂ + η • w - poly e =
        s₀ • d₂ + η • w by abel]
      have h1 : ‖s₀ • d₂‖ ≤ ρ / 4 := by
        rw [norm_smul, Real.norm_of_nonneg hs₀_pos.le]
        have hle : s₀ ≤ ρ / (4 * ‖d₂‖) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg d₂)
        have hEq : ρ / (4 * ‖d₂‖) * ‖d₂‖ = ρ / 4 := by
          field_simp [(norm_pos_iff.mpr hd₂_ne).ne']
        linarith
      have h2 : ‖η • w‖ ≤ ρ / 4 := by
        rw [norm_smul, Real.norm_of_nonneg hη.le]
        have hle : η ≤ ρ / (4 * ‖w‖) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg w)
        have hEq : ρ / (4 * ‖w‖) * ‖w‖ = ρ / 4 := by
          field_simp [(norm_pos_iff.mpr hw_ne).ne']
        linarith
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
    · rw [hp₀_eq, show poly e + s₀ • d₂ + η • w - poly e = s₀ • d₂ + η • w by abel,
        cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add, cross_smul_right]
      exact mul_neg_of_pos_of_neg hη hcw
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη.le]
      have hle : η ≤ δ / (2 * ‖w‖) := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg w)
      have hEq : δ / (2 * ‖w‖) * ‖w‖ = δ / 2 := by
        field_simp [(norm_pos_iff.mpr hw_ne).ne']
      linarith
    · rw [hp₀_eq, show poly e + s₀ • d₂ + η • w - poly e = s₀ • d₂ + η • w by abel,
        cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add, cross_smul_right]
      exact mul_neg_of_pos_of_neg hη hcw
  -- Since `E` is connected and disjoint from `poly.boundary ℝ`, `E` cannot meet `polyRegion poly`.
  intro z hz_ball hcr hz_reg
  have hzE : z ∈ E := hcr.elim (fun h => Or.inl ⟨hz_ball, h⟩) (fun h => Or.inr ⟨hz_ball, h⟩)
  obtain ⟨zout, hzout_E, hzout_out⟩ := hE_out
  have hsub : E ⊆ polyRegion poly ∪ (polyInterior poly)ᶜ := fun w _ => by
    by_cases hw : w ∈ polyRegion poly
    · exact Or.inl hw
    · exact Or.inr fun h => hw (polyInterior_subset_polyRegion poly h)
  obtain ⟨w, hwE, hw_reg, hw_notInt⟩ := exists_mem_inter_of_isPreconnected_subset_union hE_conn
    (isClosed_polyRegion hs) (isOpen_polyInterior poly).isClosed_compl hsub hzE hz_reg hzout_E
    (fun h => hzout_out (polyInterior_subset_polyRegion poly h))
  have hw_bd : w ∈ poly.boundary ℝ := by
    by_contra hnb
    exact hw_notInt (by rw [polyInterior_eq_sdiff hs]; exact ⟨hw_reg, hnb⟩)
  exact Set.disjoint_left.mp hE_disj hwE hw_bd

/-- Idempotence of `TauCeti.filledHull` on bounded subsets of `ℂ`. -/
theorem filledHull_filledHull_eq {C : Set ℂ} (hC : Bornology.IsBounded C) :
    TauCeti.filledHull (TauCeti.filledHull C) = TauCeti.filledHull C := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hconn := (TauCeti.isConnected_compl_filledHull hrank hC).isPreconnected
  have hunb : ¬ Bornology.IsBounded (TauCeti.filledHull C)ᶜ := fun hb =>
    NormedSpace.unbounded_univ ℂ ℂ (by
      simpa using (TauCeti.isBounded_filledHull.mpr hC).union hb)
  exact TauCeti.filledHull_eq_self hconn hunb

/-- If a connected set `S` lies in `C₁ ∪ C₂` (both closed), is disjoint from `C₁ ∩ C₂`, and
contains a point of `C₁ \ C₂`, then `S ⊆ C₁ \ C₂`. -/
theorem subset_sdiff_of_isPreconnected {S C₁ C₂ : Set ℂ}
    (hS : IsPreconnected S) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hsub : S ⊆ C₁ ∪ C₂) (hdisj : Disjoint S (C₁ ∩ C₂))
    {a : ℂ} (haS : a ∈ S) (ha₁ : a ∈ C₁) (_ha₂ : a ∉ C₂) :
    S ⊆ C₁ \ C₂ := by
  intro z hzS
  have hz_not2 : z ∉ C₂ := fun hz2 => by
    obtain ⟨w, hwS, hw12⟩ := exists_mem_inter_of_isPreconnected_subset_union hS hC₁ hC₂ hsub
      haS ha₁ hzS hz2
    exact Set.disjoint_left.mp hdisj hwS hw12
  exact ⟨(hsub hzS).resolve_right hz_not2, hz_not2⟩

/-- Helper: `t_r` shifts `r₂.val` by an integer multiple of `n`. -/
theorem boundaryParam_eq_vertex_shift {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (r : Fin n) {t : ℝ} (ht : poly.boundaryParam t = poly r) :
    ∃ k : ℤ, t = (r.val : ℝ) + (k : ℝ) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set k : ℤ := ⌊(t - (r.val : ℝ)) / (n : ℝ)⌋
  have hI : t - (k : ℝ) * (n : ℝ) ∈ Ico (r.val : ℝ) ((r.val : ℝ) + (n : ℝ)) := by
    constructor
    · have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((t - (r.val : ℝ)) / (n : ℝ))) hn_pos.le
      rw [div_mul_cancel₀ _ hn_pos.ne'] at h1; linarith
    · have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((t - (r.val : ℝ)) / (n : ℝ))) hn_pos
      rw [div_mul_cancel₀ _ hn_pos.ne'] at h2; linarith
  have heq : poly.boundaryParam (t - (k : ℝ) * (n : ℝ)) = poly.boundaryParam (r.val : ℝ) := by
    have hp := boundaryParam_add_int_period poly (t - (k : ℝ) * (n : ℝ)) k
    simp only [sub_add_cancel] at hp
    rw [← hp, ht, poly.boundaryParam_natCast]
  have h0 := boundaryParam_injOn_Ico hs (r.val : ℝ) hI
    ⟨le_rfl, by linarith⟩ heq
  exact ⟨k, by linarith⟩

/-- Helper: `poly.boundaryParam (t_r - ε) = poly r₂ - ε • (poly r₂ - poly (prevVertex r₂))` for
`0 ≤ ε ≤ 1`. -/
theorem boundaryParam_sub_of_vertex {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {r : Fin n} {t_r : ℝ} (ht_r : poly.boundaryParam t_r = poly r)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    poly.boundaryParam (t_r - ε) = poly.edgePath ℝ (prevVertex r) (1 - ε) ∧
      poly.boundaryParam (t_r - ε) = poly r - ε • (poly r - poly (prevVertex r)) := by
  obtain ⟨k, hk_eq⟩ := boundaryParam_eq_vertex_shift hs r ht_r
  have hbp : poly.boundaryParam (t_r - ε) = poly.edgePath ℝ (prevVertex r) (1 - ε) := by
    have hshift : t_r - ε = ((r.val : ℝ) - 1 + (1 - ε)) + (k : ℝ) * (n : ℝ) := by
      rw [hk_eq]; ring
    rw [hshift, boundaryParam_add_int_period,
      poly.boundaryParam_eq_edgePath ((r.val : ℤ) - 1)
        ⟨by push_cast; linarith, by push_cast; linarith⟩]
    have hidx : (ZMod.finEquiv n).symm (((r.val : ℤ) - 1 : ℤ) : ZMod n) = prevVertex r := by
      apply (ZMod.finEquiv n).injective
      rw [RingEquiv.apply_symm_apply]
      have hnext := zmod_finEquiv_nextVertex (prevVertex r)
      rw [nextVertex_prevVertex] at hnext
      have hr_eq : ZMod.finEquiv n r = ((r.val : ℕ) : ZMod n) := zmod_finEquiv_eq_natCast r
      push_cast; linear_combination hnext - hr_eq
    rw [hidx]; congr 1; push_cast; ring
  refine ⟨hbp, ?_⟩
  rw [hbp]
  have hl := AffineMap.lineMap_apply_module (poly (prevVertex r))
    (poly (nextVertex (prevVertex r))) (1 - ε)
  change poly.edgePath ℝ (prevVertex r) (1 - ε) = _ at hl
  rw [nextVertex_prevVertex] at hl; rw [hl]; module

/-- Helper: `poly.boundaryParam (t_r + ε) = poly r₂ + ε • (poly (nextVertex r₂) - poly r₂)` for
`0 ≤ ε ≤ 1`. -/
theorem boundaryParam_add_of_vertex {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {r : Fin n} {t_r : ℝ} (ht_r : poly.boundaryParam t_r = poly r)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    poly.boundaryParam (t_r + ε) = poly.edgePath ℝ r ε ∧
      poly.boundaryParam (t_r + ε) = poly r + ε • (poly (nextVertex r) - poly r) := by
  obtain ⟨k, hk_eq⟩ := boundaryParam_eq_vertex_shift hs r ht_r
  have hbp : poly.boundaryParam (t_r + ε) = poly.edgePath ℝ r ε := by
    have hshift : t_r + ε = ((r.val : ℝ) + ε) + (k : ℝ) * (n : ℝ) := by rw [hk_eq]; ring
    rw [hshift, boundaryParam_add_int_period,
      poly.boundaryParam_eq_edgePath (r.val : ℤ) ⟨by push_cast; linarith, by push_cast; linarith⟩]
    have hidx : (ZMod.finEquiv n).symm ((r.val : ℤ) : ZMod n) = r := by
      rw [Int.cast_natCast, ← zmod_finEquiv_eq_natCast]; exact (ZMod.finEquiv n).symm_apply_apply r
    rw [hidx]; congr 1; push_cast; ring
  refine ⟨hbp, ?_⟩
  rw [hbp]
  have hl := AffineMap.lineMap_apply_module (poly r) (poly (nextVertex r)) ε
  change poly.edgePath ℝ r ε = _ at hl; rw [hl]; module


end Papers.arxiv_2412_15053
