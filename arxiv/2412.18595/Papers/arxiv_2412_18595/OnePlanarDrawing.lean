module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Transverse Arc Crossings and Topological 1-Plane Drawings

This module formalizes transverse arc crossings and topological 1-plane drawings of simple graphs
in `ℂ` for `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*, Sections 2 and 4) under
standard Lean axioms:

* **Transverse crossings**: `ArcsCrossAt`, `ArcsCrossAt.congr_range`, `ArcsCrossAt.symm`, and
  `ArcsCrossAt.shrunk`.
* **Topological 1-plane drawings and 1-planar graphs**: `IsOnePlaneDrawing`, `OnePlaneDrawing`,
  `IsOnePlanar`, permanence under spanning subgraphs, injective pullbacks, induced subgraphs, and
  graph isomorphisms, and the straight-line constructor `isOnePlaneDrawing_segment`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 2 L405–413,
Section 4 L680).
-/

@[expose] public section

namespace Papers.arxiv_2412_18595

open Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 1. Transverse Arc Crossings and Topological 1-Plane Drawings -/

section TransverseCrossings

/-- Two paths `α : Path a c` and `β : Path b d` in `ℂ` cross transversely at `z` when there exists
an open neighborhood `U` of `z` and a homeomorphism `φ : U ≃ₜ Metric.ball (0 : ℂ) 1` sending `z`
to `0`, `U ∩ Set.range α` to the real diameter `{w | w.im = 0}`, and `U ∩ Set.range β` to the
imaginary diameter `{w | w.re = 0}`. -/
def ArcsCrossAt {a c b d : ℂ} (α : _root_.Path a c) (β : _root_.Path b d) (z : ℂ) : Prop :=
  ∃ (U : Set ℂ) (_ : IsOpen U) (hz : z ∈ U) (φ : U ≃ₜ Metric.ball (0 : ℂ) 1),
    (φ ⟨z, hz⟩ : ℂ) = 0 ∧
    (∀ u : U, (u : ℂ) ∈ range α ↔ (φ u : ℂ).im = 0) ∧
    (∀ u : U, (u : ℂ) ∈ range β ↔ (φ u : ℂ).re = 0)

/-- Definitional unfolding of `ArcsCrossAt`. -/
theorem arcsCrossAt_def {a c b d : ℂ} (α : _root_.Path a c) (β : _root_.Path b d) (z : ℂ) :
    ArcsCrossAt α β z =
      ∃ (U : Set ℂ) (_ : IsOpen U) (hz : z ∈ U) (φ : U ≃ₜ Metric.ball (0 : ℂ) 1),
        (φ ⟨z, hz⟩ : ℂ) = 0 ∧
        (∀ u : U, (u : ℂ) ∈ range α ↔ (φ u : ℂ).im = 0) ∧
        (∀ u : U, (u : ℂ) ∈ range β ↔ (φ u : ℂ).re = 0) := rfl

@[simp, grind =]
theorem arcsCrossAt_iff {a c b d : ℂ} {α : _root_.Path a c} {β : _root_.Path b d} {z : ℂ} :
    ArcsCrossAt α β z ↔
      ∃ (U : Set ℂ) (_ : IsOpen U) (hz : z ∈ U) (φ : U ≃ₜ Metric.ball (0 : ℂ) 1),
        (φ ⟨z, hz⟩ : ℂ) = 0 ∧
        (∀ u : U, (u : ℂ) ∈ range α ↔ (φ u : ℂ).im = 0) ∧
        (∀ u : U, (u : ℂ) ∈ range β ↔ (φ u : ℂ).re = 0) := Iff.rfl

/-- `ArcsCrossAt` depends only on the closed traces `Set.range α` and `Set.range β`. -/
theorem ArcsCrossAt.congr_range {a₁ c₁ b₁ d₁ a₂ c₂ b₂ d₂ : ℂ}
    {α₁ : _root_.Path a₁ c₁} {β₁ : _root_.Path b₁ d₁}
    {α₂ : _root_.Path a₂ c₂} {β₂ : _root_.Path b₂ d₂} {z : ℂ}
    (hα : range α₁ = range α₂) (hβ : range β₁ = range β₂)
    (h : ArcsCrossAt α₁ β₁ z) : ArcsCrossAt α₂ β₂ z := by
  obtain ⟨U, hU, hz, φ, h0, h1, h2⟩ := h
  exact ⟨U, hU, hz, φ, h0, fun u ↦ by rw [← hα]; exact h1 u, fun u ↦ by rw [← hβ]; exact h2 u⟩

private def swapReImBallHomeo : Metric.ball (0 : ℂ) 1 ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun w := ⟨⟨(w : ℂ).im, (w : ℂ).re⟩, by
    have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.2
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖(⟨(w : ℂ).im, (w : ℂ).re⟩ : ℂ)‖ ^ 2 = ‖(w : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      ring
    by_contra! hge
    nlinarith [norm_nonneg (w : ℂ)]⟩
  invFun w := ⟨⟨(w : ℂ).im, (w : ℂ).re⟩, by
    have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.2
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖(⟨(w : ℂ).im, (w : ℂ).re⟩ : ℂ)‖ ^ 2 = ‖(w : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      ring
    by_contra! hge
    nlinarith [norm_nonneg (w : ℂ)]⟩
  left_inv w := Subtype.ext (Complex.ext rfl rfl)
  right_inv w := Subtype.ext (Complex.ext rfl rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_im.prodMk Complex.continuous_re)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_im.prodMk Complex.continuous_re)).comp continuous_subtype_val

/-- Symmetry of `ArcsCrossAt` in the two crossing paths. -/
theorem ArcsCrossAt.symm {a c b d : ℂ} {α : _root_.Path a c} {β : _root_.Path b d} {z : ℂ}
    (h : ArcsCrossAt α β z) : ArcsCrossAt β α z := by
  obtain ⟨U, hU, hz, φ, h0, h1, h2⟩ := h
  refine ⟨U, hU, hz, φ.trans swapReImBallHomeo, ?_, ?_, ?_⟩
  · change (⟨(φ ⟨z, hz⟩ : ℂ).im, (φ ⟨z, hz⟩ : ℂ).re⟩ : ℂ) = 0
    rw [h0]; rfl
  · intro u
    change (u : ℂ) ∈ range β ↔ (φ u : ℂ).re = 0
    exact h2 u
  · intro u
    change (u : ℂ) ∈ range α ↔ (φ u : ℂ).im = 0
    exact h1 u

/-- Shrinking the local chart of `ArcsCrossAt` inside any prescribed open neighborhood `W` of
`z`. -/
theorem ArcsCrossAt.shrunk {a c b d : ℂ} {α : _root_.Path a c} {β : _root_.Path b d} {z : ℂ}
    (h : ArcsCrossAt α β z) {W : Set ℂ} (hW : IsOpen W) (hzW : z ∈ W) :
    ∃ (U' : Set ℂ) (_ : IsOpen U') (hz' : z ∈ U') (φ' : U' ≃ₜ Metric.ball (0 : ℂ) 1),
      U' ⊆ W ∧ (φ' ⟨z, hz'⟩ : ℂ) = 0 ∧
      (∀ u : U', (u : ℂ) ∈ range α ↔ (φ' u : ℂ).im = 0) ∧
      (∀ u : U', (u : ℂ) ∈ range β ↔ (φ' u : ℂ).re = 0) := by
  obtain ⟨U, hU, hz, φ, h0, h1, h2⟩ := h
  have hopen_sub : IsOpen {w : Metric.ball (0 : ℂ) 1 | (φ.symm w : ℂ) ∈ W} :=
    (hW.preimage continuous_subtype_val).preimage φ.symm.continuous
  have hmem0 : (⟨0, by simp⟩ : Metric.ball (0 : ℂ) 1) ∈
      {w : Metric.ball (0 : ℂ) 1 | (φ.symm w : ℂ) ∈ W} := by
    change (φ.symm ⟨0, by simp⟩ : ℂ) ∈ W
    have hsymm : φ.symm ⟨0, by simp⟩ = ⟨z, hz⟩ :=
      φ.injective (Subtype.ext (by simp [h0]))
    simpa [hsymm] using hzW
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_sub _ hmem0
  let r : ℝ := min (ε / 2) (1 / 2)
  have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let V_sub : Set U := {u : U | ‖(φ u : ℂ)‖ < r}
  have hV_open : IsOpen V_sub :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp φ.continuous)) continuous_const
  let U' : Set ℂ := Subtype.val '' V_sub
  have hU'_open : IsOpen U' := hU.isOpenMap_subtype_val V_sub hV_open
  have hz_V : (⟨z, hz⟩ : U) ∈ V_sub := by
    change ‖(φ ⟨z, hz⟩ : ℂ)‖ < r; rw [h0, norm_zero]; exact hr0
  have hz' : z ∈ U' := ⟨⟨z, hz⟩, hz_V, rfl⟩
  have hU'_sub_U : U' ⊆ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hU'_sub_W : U' ⊆ W := by
    rintro _ ⟨u, hu, rfl⟩
    have hw_dist : dist (φ u) (⟨0, by simp⟩ : Metric.ball (0 : ℂ) 1) < ε := by
      rw [Subtype.dist_eq, dist_zero_right]
      exact lt_trans hu hrε
    have hmem := hball hw_dist
    simpa only [mem_ofPred_eq, Homeomorph.symm_apply_apply] using hmem
  let toBall : U' → Metric.ball (0 : ℂ) 1 := fun u' ↦
    ⟨r⁻¹ • (φ ⟨u'.1, hU'_sub_U u'.2⟩ : ℂ), by
      obtain ⟨u, hu, heq⟩ := u'.2
      have hu_eq : (⟨u'.1, hU'_sub_U u'.2⟩ : U) = u := Subtype.ext heq.symm
      rw [hu_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr0), inv_mul_lt_iff₀ hr0, mul_one]
      exact hu⟩
  let scaleIn : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1 := fun w ↦
    ⟨r • w.1, by
      have hw : ‖w.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.2
      have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith⟩
  let fromBall : Metric.ball (0 : ℂ) 1 → U' := fun w ↦
    ⟨(φ.symm (scaleIn w)).1, ⟨φ.symm (scaleIn w), by
      change ‖(φ (φ.symm (scaleIn w)) : ℂ)‖ < r
      rw [φ.apply_symm_apply]
      change ‖r • w.1‖ < r
      have hw : ‖w.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      nlinarith, rfl⟩⟩
  let φ' : U' ≃ₜ Metric.ball (0 : ℂ) 1 :=
    { toFun := toBall
      invFun := fromBall
      left_inv := fun u' ↦ by
        apply Subtype.ext
        have hsub : scaleIn (toBall u') = φ ⟨u'.1, hU'_sub_U u'.2⟩ :=
          Subtype.ext (smul_inv_smul₀ hr0.ne' _)
        change (φ.symm (scaleIn (toBall u')) : ℂ) = u'.1
        rw [hsub, φ.symm_apply_apply]
      right_inv := fun w ↦ by
        apply Subtype.ext
        have hsub : (⟨(φ.symm (scaleIn w)).1, hU'_sub_U (fromBall w).2⟩ : U) =
            φ.symm (scaleIn w) := Subtype.ext rfl
        change r⁻¹ • (φ ⟨(φ.symm (scaleIn w)).1, hU'_sub_U (fromBall w).2⟩ : ℂ) = w.1
        rw [hsub, φ.apply_symm_apply]
        exact inv_smul_smul₀ hr0.ne' w.1
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (((continuous_subtype_val.comp φ.continuous).comp
          (continuous_subtype_val.subtype_mk _)).const_smul r⁻¹)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_subtype_val.comp (φ.symm.continuous.comp (Continuous.subtype_mk ?_ _))
        exact continuous_subtype_val.const_smul r }
  refine ⟨U', hU'_open, hz', φ', hU'_sub_W, ?_, ?_, ?_⟩
  · change r⁻¹ • (φ ⟨z, hz⟩ : ℂ) = 0
    rw [h0, smul_zero]
  · intro u'
    change (u' : ℂ) ∈ range α ↔ (r⁻¹ • (φ ⟨u'.1, hU'_sub_U u'.2⟩ : ℂ)).im = 0
    rw [h1 ⟨u'.1, hU'_sub_U u'.2⟩, Complex.smul_im, smul_eq_mul, mul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (inv_ne_zero hr0.ne')⟩
  · intro u'
    change (u' : ℂ) ∈ range β ↔ (r⁻¹ • (φ ⟨u'.1, hU'_sub_U u'.2⟩ : ℂ)).re = 0
    rw [h2 ⟨u'.1, hU'_sub_U u'.2⟩, Complex.smul_re, smul_eq_mul, mul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (inv_ne_zero hr0.ne')⟩

end TransverseCrossings

section OnePlaneDrawings

variable {V W : Type*}

/-- A **topological 1-plane drawing** of a simple graph `G` in `ℂ`: a simple topological drawing
`(ν, γ)` in which every edge has at most one interior crossing incidence with other edges and every
interior edge intersection is a transverse crossing (`ArcsCrossAt`). -/
def IsOnePlaneDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsSimpleDrawing ν γ ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v),
      {q : Sym2 V × ℂ | ∃ (u' v' : V) (h' : G.Adj u' v'),
        q.1 = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
          q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.Subsingleton) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v') ⦃z : ℂ⦄,
      s(u, v) ≠ s(u', v') →
      z ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) →
      ArcsCrossAt (γ h) (γ h') z

/-- Definitional expansion of `IsOnePlaneDrawing`. -/
theorem isOnePlaneDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    IsOnePlaneDrawing G ν γ = (G.IsSimpleDrawing ν γ ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v),
        {q : Sym2 V × ℂ | ∃ (u' v' : V) (h' : G.Adj u' v'),
          q.1 = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
            q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.Subsingleton) ∧
      ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v') ⦃z : ℂ⦄,
        s(u, v) ≠ s(u', v') →
        z ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) →
        ArcsCrossAt (γ h) (γ h') z) := rfl

@[simp, grind =]
theorem isOnePlaneDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsOnePlaneDrawing G ν γ ↔ G.IsSimpleDrawing ν γ ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v),
        {q : Sym2 V × ℂ | ∃ (u' v' : V) (h' : G.Adj u' v'),
          q.1 = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
            q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.Subsingleton) ∧
      ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v') ⦃z : ℂ⦄,
        s(u, v) ≠ s(u', v') →
        z ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1) →
        ArcsCrossAt (γ h) (γ h') z := Iff.rfl

/-- Bundled topological 1-plane drawing of a simple graph `G` in `ℂ`. -/
structure OnePlaneDrawing (G : SimpleGraph V) where
  /-- Vertex placement in `ℂ`. -/
  ν : V → ℂ
  /-- Continuous injective arc for each oriented adjacency. -/
  γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)
  /-- Proof that `(ν, γ)` is a topological 1-plane drawing. -/
  isOnePlaneDrawing : IsOnePlaneDrawing G ν γ

/-- Underlying `SimpleGraph.IsSimpleDrawing` of a 1-plane drawing. -/
theorem IsOnePlaneDrawing.isSimpleDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    G.IsSimpleDrawing ν γ := hD.1

/-- Underlying `SimpleGraph.IsGoodDrawing` of a 1-plane drawing. -/
theorem IsOnePlaneDrawing.isGoodDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    G.IsGoodDrawing ν γ := hD.1.isGoodDrawing

/-- At-most-one crossing incidence per edge in a 1-plane drawing. -/
theorem IsOnePlaneDrawing.subsingleton_crossingIncidences {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {u v : V} (h : G.Adj u v) :
    {q : Sym2 V × ℂ | ∃ (u' v' : V) (h' : G.Adj u' v'),
      q.1 = s(u', v') ∧ s(u, v) ≠ s(u', v') ∧
        q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.Subsingleton := hD.2.1 h

/-- Transverse crossing at every interior edge intersection in a 1-plane drawing. -/
theorem IsOnePlaneDrawing.arcsCrossAt {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') {z : ℂ}
    (hne : s(u, v) ≠ s(u', v')) (hz : z ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)) :
    ArcsCrossAt (γ h) (γ h') z := hD.2.2 h h' hne hz

/-- A simple graph `G` is **1-planar** if it admits a topological 1-plane drawing in `ℂ`. -/
def IsOnePlanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), IsOnePlaneDrawing G ν γ

/-- Definitional expansion of `IsOnePlanar`. -/
theorem isOnePlanar_def (G : SimpleGraph V) :
    IsOnePlanar G =
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsOnePlaneDrawing G ν γ := rfl

@[simp, grind =]
theorem isOnePlanar_iff {G : SimpleGraph V} :
    IsOnePlanar G ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsOnePlaneDrawing G ν γ := Iff.rfl

/-- Every 1-plane drawing witnesses `IsOnePlanar`. -/
theorem IsOnePlaneDrawing.isOnePlanar {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    IsOnePlanar G := ⟨ν, γ, hD⟩

/-- Every topological planar drawing is a 1-plane drawing with zero crossings. -/
theorem isOnePlaneDrawing_of_isPlanarDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ) :
    IsOnePlaneDrawing G ν γ := by
  refine ⟨hD.isSimpleDrawing, fun u v h ↦ ?_, fun u v u' v' h h' z hne hz ↦ ?_⟩
  · rintro ⟨e₁, z₁⟩ ⟨u₁, v₁, h₁, _, hne, hz₁⟩
    exact (Set.disjoint_left.mp (hD.disjoint_image_Ioo h h₁ hne) hz₁.1 hz₁.2).elim
  · exact (Set.disjoint_left.mp (hD.disjoint_image_Ioo h h' hne) hz.1 hz.2).elim

/-- Every topologically planar graph is 1-planar. -/
theorem isOnePlanar_of_isTopologicallyPlanar {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    IsOnePlanar G := by
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hG
  exact (isOnePlaneDrawing_of_isPlanarDrawing hD).isOnePlanar

/-- Restricting a 1-plane drawing of `G` to a spanning subgraph `H ≤ G`. -/
theorem IsOnePlaneDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ) :
    IsOnePlaneDrawing H ν (fun _ _ h ↦ γ (hle h)) := by
  refine ⟨⟨hD.isGoodDrawing.mono hle,
      fun _ _ _ _ h₁ h₂ hne ↦ hD.isSimpleDrawing.2.1 (hle h₁) (hle h₂) hne,
      fun _ _ _ _ _ _ h₁ h₂ h₃ h12 h13 h23 ↦
        hD.isSimpleDrawing.2.2 (hle h₁) (hle h₂) (hle h₃) h12 h13 h23⟩,
    fun u v h ↦ (hD.subsingleton_crossingIncidences (hle h)).anti ?_,
    fun _ _ _ _ h h' _ hne hz ↦ hD.arcsCrossAt (hle h) (hle h') hne hz⟩
  rintro ⟨e', z⟩ ⟨u', v', h', rfl, hne, hz⟩
  exact ⟨u', v', hle h', rfl, hne, hz⟩

/-- Pulling a 1-plane drawing of `G` back along an injective map `f : W → V`. -/
theorem IsOnePlaneDrawing.comap {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    {f : W → V} (hf : Injective f) :
    IsOnePlaneDrawing (G.comap f) (ν ∘ f) (fun _ _ h ↦ γ h) := by
  have hmap_ne : ∀ {a b c d : W}, s(a, b) ≠ s(c, d) → s(f a, f b) ≠ s(f c, f d) :=
    fun hne heq ↦ hne (Sym2.map.injective hf (by simpa using heq))
  refine ⟨⟨hD.isGoodDrawing.comap hf,
      fun _ _ _ _ h₁ h₂ hne ↦ hD.isSimpleDrawing.2.1 h₁ h₂ (hmap_ne hne),
      fun _ _ _ _ _ _ h₁ h₂ h₃ h12 h13 h23 ↦
        hD.isSimpleDrawing.2.2 h₁ h₂ h₃ (hmap_ne h12) (hmap_ne h13) (hmap_ne h23)⟩,
    fun u v h ↦ ?_,
    fun _ _ _ _ h h' _ hne hz ↦ hD.arcsCrossAt h h' (hmap_ne hne) hz⟩
  rintro ⟨e₁, z₁⟩ ⟨u₁, v₁, h₁, rfl, hne₁, hz₁⟩ ⟨e₂, z₂⟩ ⟨u₂, v₂, h₂, rfl, hne₂, hz₂⟩
  change z₁ ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h₁ '' Ioo (0 : I) 1) at hz₁
  change z₂ ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) at hz₂
  have hEq := hD.subsingleton_crossingIncidences h
    (x := (s(f u₁, f v₁), z₁)) (y := (s(f u₂, f v₂), z₂))
    ⟨f u₁, f v₁, h₁, rfl, hmap_ne hne₁, hz₁⟩
    ⟨f u₂, f v₂, h₂, rfl, hmap_ne hne₂, hz₂⟩
  exact Prod.ext (Sym2.map.injective hf (by simpa using (Prod.mk.inj hEq).1))
    (Prod.mk.inj hEq).2

/-- Restricting a 1-plane drawing to an induced subgraph `G.induce s`. -/
theorem IsOnePlaneDrawing.induce {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlaneDrawing G ν γ)
    (s : Set V) :
    IsOnePlaneDrawing (G.induce s) (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) :=
  hD.comap Subtype.val_injective

/-- Spanning subgraphs of 1-planar graphs are 1-planar. -/
theorem IsOnePlanar.mono {H G : SimpleGraph V} (hle : H ≤ G) (hG : IsOnePlanar G) :
    IsOnePlanar H := by
  obtain ⟨ν, γ, hD⟩ := hG
  exact (hD.mono hle).isOnePlanar

/-- Induced subgraphs of 1-planar graphs are 1-planar. -/
theorem IsOnePlanar.induce {G : SimpleGraph V} (hG : IsOnePlanar G) (s : Set V) :
    IsOnePlanar (G.induce s) := by
  obtain ⟨ν, γ, hD⟩ := hG
  exact (hD.induce s).isOnePlanar

private theorem IsOnePlanar.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (hH : IsOnePlanar H) : IsOnePlanar G := by
  obtain ⟨ν, γ, hD⟩ := hH
  exact ((hD.comap f.injective).mono fun _ _ huv ↦ f.map_rel_iff.mpr huv).isOnePlanar

/-- Graph isomorphisms preserve 1-planarity. -/
theorem isOnePlanar_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsOnePlanar G ↔ IsOnePlanar H :=
  ⟨IsOnePlanar.of_iso e.symm, IsOnePlanar.of_iso e⟩

/-! #### Straight-line segment constructor for 1-plane drawings -/

private lemma mem_segment_image_Ioo_iff' (p q z : ℂ) :
    z ∈ _root_.Path.segment p q '' Ioo (0 : I) 1 ↔
      ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • p + t • q = z :=
  ⟨fun ⟨t, ht, h⟩ ↦ ⟨(t : ℝ), ⟨ht.1, ht.2⟩,
      by rw [← h, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, ⟨ht.1, ht.2⟩,
      by rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, h]⟩⟩

private lemma mem_segment_range_iff' (p q z : ℂ) :
    z ∈ range (_root_.Path.segment p q) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • p + t • q = z :=
  ⟨fun ⟨t, h⟩ ↦ ⟨(t : ℝ), t.2,
      by rw [← h, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩,
      by rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, h]⟩⟩

/-- Two non-degenerate straight-line segments (`a ≠ c`, `b ≠ d`) whose open interiors have finite
intersection and meet at `z` automatically cross transversely (`ArcsCrossAt`) at `z`, and `{z}` is
their unique interior intersection point. -/
theorem arcsCrossAt_segment_of_finite_inter {a c b d z : ℂ} (hac : a ≠ c) (hbd : b ≠ d)
    (hfin : ((_root_.Path.segment a c '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment b d '' Ioo (0 : I) 1)).Finite)
    (hz : z ∈ (_root_.Path.segment a c '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment b d '' Ioo (0 : I) 1)) :
    ((_root_.Path.segment a c '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment b d '' Ioo (0 : I) 1)) = {z} ∧
      ArcsCrossAt (_root_.Path.segment a c) (_root_.Path.segment b d) z := by
  obtain ⟨s₀, hs₀, hzs⟩ := (mem_segment_image_Ioo_iff' a c z).mp hz.1
  obtain ⟨t₀, ht₀, hzt⟩ := (mem_segment_image_Ioo_iff' b d z).mp hz.2
  let v₁ : ℂ := c - a
  let v₂ : ℂ := d - b
  have hv₁_ne : v₁ ≠ 0 := sub_ne_zero.mpr hac.symm
  have hv₂_ne : v₂ ≠ 0 := sub_ne_zero.mpr hbd.symm
  have hparam₁ : ∀ u : ℝ, (1 - u) • a + u • c = z + (u - s₀) • v₁ := fun u ↦ by
    simp only [v₁]; rw [← hzs]; module
  have hparam₂ : ∀ u : ℝ, (1 - u) • b + u • d = z + (u - t₀) • v₂ := fun u ↦ by
    simp only [v₂]; rw [← hzt]; module
  let det : ℝ := v₁.re * v₂.im - v₁.im * v₂.re
  have hdet : det ≠ 0 := by
    intro hdet0
    have hprop : ∃ lam : ℝ, lam ≠ 0 ∧ v₁ = lam • v₂ := by
      by_cases hx : v₂.re ≠ 0
      · refine ⟨v₁.re / v₂.re, ?_, Complex.ext ?_ ?_⟩
        · intro h0
          have h1 : v₁.re = 0 := (div_eq_zero_iff.mp h0).resolve_right hx
          have h2 : v₁.im = 0 := by
            have : v₁.im * v₂.re = 0 := by
              dsimp only [det] at hdet0; rw [h1, zero_mul, zero_sub, neg_eq_zero] at hdet0
              exact hdet0
            exact (mul_eq_zero.mp this).resolve_right hx
          exact hv₁_ne (Complex.ext h1 h2)
        · rw [Complex.smul_re, smul_eq_mul, div_mul_cancel₀ _ hx]
        · rw [Complex.smul_im, smul_eq_mul]
          have : v₁.im * v₂.re = v₁.re * v₂.im := by dsimp only [det] at hdet0; linarith
          calc v₁.im = (v₁.im * v₂.re) / v₂.re := (mul_div_cancel_right₀ _ hx).symm
            _ = (v₁.re / v₂.re) * v₂.im := by rw [this]; ring
      · push Not at hx
        have hy : v₂.im ≠ 0 := fun hy0 ↦ hv₂_ne (Complex.ext hx hy0)
        refine ⟨v₁.im / v₂.im, ?_, Complex.ext ?_ ?_⟩
        · intro h0
          have h2 : v₁.im = 0 := (div_eq_zero_iff.mp h0).resolve_right hy
          have h1 : v₁.re = 0 := by
            have : v₁.re * v₂.im = 0 := by dsimp only [det] at hdet0; rw [hx] at hdet0; linarith
            exact (mul_eq_zero.mp this).resolve_right hy
          exact hv₁_ne (Complex.ext h1 h2)
        · rw [Complex.smul_re, smul_eq_mul, hx, mul_zero]
          have : v₁.re * v₂.im = 0 := by dsimp only [det] at hdet0; rw [hx] at hdet0; linarith
          exact (mul_eq_zero.mp this).resolve_right hy
        · rw [Complex.smul_im, smul_eq_mul, div_mul_cancel₀ _ hy]
    obtain ⟨lam, hlam, hv_eq⟩ := hprop
    let δ : ℝ := min (min (s₀ / 2) ((1 - s₀) / 2))
      (min ((t₀ / 2) / |lam|) (((1 - t₀) / 2) / |lam|))
    have hδ : 0 < δ := by
      have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
      refine lt_min (lt_min (by linarith [hs₀.1]) (by linarith [hs₀.2]))
        (lt_min (div_pos (by linarith [ht₀.1]) hlam_pos) (div_pos (by linarith [ht₀.2]) hlam_pos))
    let f : ℝ → ℂ := fun ε ↦ z + ε • v₁
    have hinj : InjOn f (Ioo 0 δ) := fun x _ y _ hxy ↦
      smul_left_injective ℝ hv₁_ne (add_left_cancel hxy)
    have hsub : f '' Ioo 0 δ ⊆ (_root_.Path.segment a c '' Ioo (0 : I) 1) ∩
        (_root_.Path.segment b d '' Ioo (0 : I) 1) := by
      rintro _ ⟨ε, ⟨hε0, hεδ⟩, rfl⟩
      have h1 : δ ≤ s₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : δ ≤ (1 - s₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have h3 : δ ≤ (t₀ / 2) / |lam| := (min_le_right _ _).trans (min_le_left _ _)
      have h4 : δ ≤ ((1 - t₀) / 2) / |lam| := (min_le_right _ _).trans (min_le_right _ _)
      have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
      have hεlam1 : |ε * lam| < t₀ / 2 := by
        rw [abs_mul, abs_of_pos hε0]
        calc ε * |lam| < δ * |lam| := mul_lt_mul_of_pos_right hεδ hlam_pos
          _ ≤ ((t₀ / 2) / |lam|) * |lam| := mul_le_mul_of_nonneg_right h3 hlam_pos.le
          _ = t₀ / 2 := div_mul_cancel₀ _ hlam_pos.ne'
      have hεlam2 : |ε * lam| < (1 - t₀) / 2 := by
        rw [abs_mul, abs_of_pos hε0]
        calc ε * |lam| < δ * |lam| := mul_lt_mul_of_pos_right hεδ hlam_pos
          _ ≤ (((1 - t₀) / 2) / |lam|) * |lam| := mul_le_mul_of_nonneg_right h4 hlam_pos.le
          _ = (1 - t₀) / 2 := div_mul_cancel₀ _ hlam_pos.ne'
      refine ⟨(mem_segment_image_Ioo_iff' a c _).mpr ⟨s₀ + ε, ⟨by linarith, by linarith⟩, ?_⟩,
        (mem_segment_image_Ioo_iff' b d _).mpr
          ⟨t₀ + ε * lam, ⟨by linarith [abs_lt.mp hεlam1], by linarith [abs_lt.mp hεlam2]⟩, ?_⟩⟩
      · rw [hparam₁, add_sub_cancel_left]
      · dsimp only [f]
        rw [hparam₂, add_sub_cancel_left, hv_eq, smul_smul, mul_comm]
    exact ((Ioo_infinite hδ).image hinj) (hfin.subset hsub)
  have hlin_indep : ∀ x y : ℝ, x • v₁ + y • v₂ = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have hre : x * v₁.re + y * v₂.re = 0 := by simpa [Complex.real_smul] using congrArg re hxy
    have him : x * v₁.im + y * v₂.im = 0 := by simpa [Complex.real_smul] using congrArg im hxy
    have hx : x * det = 0 := by dsimp only [det]; linear_combination v₂.im * hre - v₂.re * him
    have hy : y * det = 0 := by dsimp only [det]; linear_combination -v₁.im * hre + v₁.re * him
    exact ⟨(mul_eq_zero.mp hx).resolve_right hdet, (mul_eq_zero.mp hy).resolve_right hdet⟩
  have huniq : ((_root_.Path.segment a c '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment b d '' Ioo (0 : I) 1)) = {z} := by
    refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.mpr hz)
    obtain ⟨s, _, hws⟩ := (mem_segment_image_Ioo_iff' a c w).mp hw.1
    obtain ⟨t, _, hwt⟩ := (mem_segment_image_Ioo_iff' b d w).mp hw.2
    rw [hparam₁] at hws
    rw [hparam₂] at hwt
    have h0 : (s - s₀) • v₁ + (-(t - t₀)) • v₂ = 0 := by
      have := hws.trans hwt.symm
      calc (s - s₀) • v₁ + (-(t - t₀)) • v₂ =
          (z + (s - s₀) • v₁) - (z + (t - t₀) • v₂) := by module
        _ = 0 := sub_eq_zero.mpr this
    have hs_eq : s - s₀ = 0 := (hlin_indep _ _ h0).1
    rw [mem_singleton_iff, ← hws, hs_eq, zero_smul, add_zero]
  refine ⟨huniq, ?_⟩
  let r : ℝ := min (min (s₀ / 2) ((1 - s₀) / 2)) (min (t₀ / 2) ((1 - t₀) / 2))
  have hr : 0 < r := lt_min (lt_min (by linarith [hs₀.1]) (by linarith [hs₀.2]))
    (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2]))
  let L_fwd : ℂ → ℂ := fun w ↦ z + (r * w.re) • v₁ + (r * w.im) • v₂
  let L_inv : ℂ → ℂ := fun u ↦
    let d_u := u - z
    ⟨(d_u.re * v₂.im - d_u.im * v₂.re) / (r * det),
      (-d_u.re * v₁.im + d_u.im * v₁.re) / (r * det)⟩
  have hrdet : r * det ≠ 0 := mul_ne_zero hr.ne' hdet
  have hL_left : LeftInverse L_inv L_fwd := fun w ↦ by
    apply Complex.ext
    · dsimp only [L_inv, L_fwd]
      simp only [add_re, add_im, sub_re, sub_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
        sub_zero, zero_mul, add_zero]
      field_simp [hr.ne', hdet]
      dsimp only [det]; ring
    · dsimp only [L_inv, L_fwd]
      simp only [add_re, add_im, sub_re, sub_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
        sub_zero, zero_mul, add_zero]
      field_simp [hr.ne', hdet]
      dsimp only [det]; ring
  have hL_right : RightInverse L_inv L_fwd := fun u ↦ by
    apply Complex.ext
    · dsimp only [L_inv, L_fwd]
      simp only [add_re, sub_re, sub_im, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero]
      field_simp [hr.ne', hdet]
      dsimp only [det]; ring
    · dsimp only [L_inv, L_fwd]
      simp only [add_im, sub_re, sub_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
        add_zero]
      field_simp [hr.ne', hdet]
      dsimp only [det]; ring
  have hLfwd_cont : Continuous L_fwd := by
    dsimp only [L_fwd]
    fun_prop
  have hLinv_cont : Continuous L_inv := by
    have hcont_pair : Continuous (fun u : ℂ ↦
        (((u - z).re * v₂.im - (u - z).im * v₂.re) / (r * det),
         (-(u - z).re * v₁.im + (u - z).im * v₁.re) / (r * det))) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp hcont_pair
  let Ψ : ℂ ≃ₜ ℂ :=
    { toFun := L_fwd
      invFun := L_inv
      left_inv := hL_left
      right_inv := hL_right
      continuous_toFun := hLfwd_cont
      continuous_invFun := hLinv_cont }
  let U : Set ℂ := Ψ '' Metric.ball (0 : ℂ) 1
  have hU_open : IsOpen U := Ψ.isOpenMap _ Metric.isOpen_ball
  have hzU : z ∈ U := ⟨0, Metric.mem_ball_self zero_lt_one, by simp [Ψ, L_fwd]⟩
  have hU_iff : ∀ u : ℂ, u ∈ U ↔ Ψ.symm u ∈ Metric.ball (0 : ℂ) 1 := fun u ↦
    ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hu ↦ ⟨Ψ.symm u, hu, Ψ.apply_symm_apply u⟩⟩
  let φ : U ≃ₜ Metric.ball (0 : ℂ) 1 :=
    { toFun := fun u ↦ ⟨Ψ.symm u.1, (hU_iff u.1).mp u.2⟩
      invFun := fun w ↦ ⟨Ψ w.1, ⟨w.1, w.2, rfl⟩⟩
      left_inv := fun u ↦ Subtype.ext (Ψ.apply_symm_apply u.1)
      right_inv := fun w ↦ Subtype.ext (Ψ.symm_apply_apply w.1)
      continuous_toFun := Continuous.subtype_mk (Ψ.symm.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (Ψ.continuous.comp continuous_subtype_val) _ }
  refine ⟨U, hU_open, hzU, φ, ?_, ?_, ?_⟩
  · change Ψ.symm z = 0
    have hz0 : Ψ 0 = z := by simp [Ψ, L_fwd]
    exact Ψ.injective (by rw [Ψ.apply_symm_apply, hz0])
  · intro u
    change u.1 ∈ range (_root_.Path.segment a c) ↔ (Ψ.symm u.1).im = 0
    set w := Ψ.symm u.1
    have hw_ball : ‖w‖ < 1 := by simpa using (hU_iff u.1).mp u.2
    have hw_re : |w.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw_ball
    have hu_eq : u.1 = z + (r * w.re) • v₁ + (r * w.im) • v₂ := by
      simpa [Ψ, L_fwd, w] using (Ψ.apply_symm_apply u.1).symm
    rw [mem_segment_range_iff']
    constructor
    · rintro ⟨s, _, hs⟩
      rw [hparam₁] at hs
      have h0 : (r * w.re - (s - s₀)) • v₁ + (r * w.im) • v₂ = 0 := by
        calc (r * w.re - (s - s₀)) • v₁ + (r * w.im) • v₂ =
            (z + (r * w.re) • v₁ + (r * w.im) • v₂) - (z + (s - s₀) • v₁) := by module
          _ = 0 := by rw [← hu_eq, hs, sub_self]
      exact (mul_eq_zero.mp (hlin_indep _ _ h0).2).resolve_left hr.ne'
    · intro hw_im
      have hr1 : r ≤ s₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hr2 : r ≤ (1 - s₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hbd1 : |r * w.re| < r := by
        rw [abs_mul, abs_of_pos hr]
        exact mul_lt_of_lt_one_right hr hw_re
      refine ⟨s₀ + r * w.re, ⟨by linarith [abs_lt.mp hbd1], by linarith [abs_lt.mp hbd1]⟩, ?_⟩
      rw [hparam₁, hu_eq, hw_im, mul_zero, zero_smul, add_zero, add_sub_cancel_left]
  · intro u
    change u.1 ∈ range (_root_.Path.segment b d) ↔ (Ψ.symm u.1).re = 0
    set w := Ψ.symm u.1
    have hw_ball : ‖w‖ < 1 := by simpa using (hU_iff u.1).mp u.2
    have hw_im : |w.im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw_ball
    have hu_eq : u.1 = z + (r * w.re) • v₁ + (r * w.im) • v₂ := by
      simpa [Ψ, L_fwd, w] using (Ψ.apply_symm_apply u.1).symm
    rw [mem_segment_range_iff']
    constructor
    · rintro ⟨t, _, ht⟩
      rw [hparam₂] at ht
      have h0 : (r * w.re) • v₁ + (r * w.im - (t - t₀)) • v₂ = 0 := by
        calc (r * w.re) • v₁ + (r * w.im - (t - t₀)) • v₂ =
            (z + (r * w.re) • v₁ + (r * w.im) • v₂) - (z + (t - t₀) • v₂) := by module
          _ = 0 := by rw [← hu_eq, ht, sub_self]
      exact (mul_eq_zero.mp (hlin_indep _ _ h0).1).resolve_left hr.ne'
    · intro hw_re
      have hr1 : r ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hr2 : r ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hbd1 : |r * w.im| < r := by
        rw [abs_mul, abs_of_pos hr]
        exact mul_lt_of_lt_one_right hr hw_im
      refine ⟨t₀ + r * w.im, ⟨by linarith [abs_lt.mp hbd1], by linarith [abs_lt.mp hbd1]⟩, ?_⟩
      rw [hparam₂, hu_eq, hw_re, mul_zero, zero_smul, add_zero, add_sub_cancel_left]

/-- **Straight-line 1-plane drawing constructor**: any straight-line `IsSimpleDrawing` in which
each edge crosses at most one other edge is automatically a genuine topological 1-plane drawing
(`IsOnePlaneDrawing`). -/
theorem isOnePlaneDrawing_segment {G : SimpleGraph V} {ν : V → ℂ}
    (hS : G.IsSimpleDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    (h1 : ∀ ⦃u v : V⦄, G.Adj u v →
      {e' : Sym2 V | G.EdgePairCrosses ν (fun a b _ ↦ _root_.Path.segment (ν a) (ν b))
        s(s(u, v), e')}.Subsingleton) :
    IsOnePlaneDrawing G ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  let seg : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v) :=
    fun u v _ ↦ _root_.Path.segment (ν u) (ν v)
  refine ⟨hS, fun u v h ↦ ?_, fun u v u' v' h h' z hne hz ↦ ?_⟩
  · rintro ⟨e₁, z₁⟩ ⟨u₁, v₁, h₁, rfl, hne₁, hz₁⟩ ⟨e₂, z₂⟩ ⟨u₂, v₂, h₂, rfl, hne₂, hz₂⟩
    have he_eq : s(u₁, v₁) = s(u₂, v₂) :=
      h1 h ⟨u, v, u₁, v₁, h, h₁, rfl, hne₁, z₁, hz₁⟩ ⟨u, v, u₂, v₂, h, h₂, rfl, hne₂, z₂, hz₂⟩
    have hz₂_in₁ : z₂ ∈ (seg h '' Ioo (0 : I) 1) ∩ (seg h₁ '' Ioo (0 : I) 1) := by
      refine ⟨hz₂.1, ?_⟩
      have hEqIoo := hS.isGoodDrawing.image_Ioo_eq_of_mk_eq h₁ h₂ he_eq
      change z₂ ∈ seg h₁ '' Ioo (0 : I) 1
      rw [hEqIoo]
      exact hz₂.2
    have huniq := (arcsCrossAt_segment_of_finite_inter
      (hS.isGoodDrawing.injective_vertex.ne h.ne)
      (hS.isGoodDrawing.injective_vertex.ne h₁.ne)
      (hS.2.1 h h₁ hne₁) hz₁).1
    have hz_eq : z₁ = z₂ := by
      have hmem₂ : z₂ ∈ ({z₁} : Set ℂ) := huniq ▸ hz₂_in₁
      exact (mem_singleton_iff.mp hmem₂).symm
    exact Prod.ext he_eq hz_eq
  · exact (arcsCrossAt_segment_of_finite_inter
      (hS.isGoodDrawing.injective_vertex.ne h.ne)
      (hS.isGoodDrawing.injective_vertex.ne h'.ne)
      (hS.2.1 h h' hne) hz).2

end OnePlaneDrawings

end Papers.arxiv_2412_18595
