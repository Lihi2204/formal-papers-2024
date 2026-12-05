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

public import Papers.arxiv_2412_18595.MacLanePlanarity

import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Convex.PathConnected
import Papers.arxiv_2412_18595.OptimalFullCrossing
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Caratheodory
import TauCeti.Analysis.Complex.Conformal.Jordan.Unbounded
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Topology.LocallyConnected

/-!
# Carathéodory Boundary-to-Boundary Arcs Avoiding Compact Obstacles in Planar Faces

This module constructs injective interior arcs inside faces of finite planar drawings connecting
distinct boundary points while avoiding compact obstacles inside the face, via Carathéodory's
boundary-correspondence theorem and complex inversion on unbounded faces, supporting locally
maximal perimeter-edge redrawing in `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*,
Lemma 4.3) under standard Lean axioms:

* `range_subset_frontier_of_edgeInterior_inter`
* `exists_injective_path_in_faceSet_avoiding_compact`

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4.1,
Lemma 4.3 L818–828).
-/

public section

namespace Papers.arxiv_2412_18595

open Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

section FaceAvoidancePath

variable {V : Type*}

/-! #### Carathéodory rerouting of a crossed perimeter edge without adding crossings -/

/-- Any non-empty open set in `ℂ` cannot be contained in the range of an injective path. -/
private lemma exists_notMem_range_of_isOpen_nonempty {p q : ℂ} (α : _root_.Path p q)
    (hα : Injective α) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, y ∉ range α := by
  by_contra! hall
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨t, rfl⟩ := hall z hz
  have hlt : ∃ s ∈ Ioo (0 : I) 1, α s ∈ Metric.ball (α t) r := by
    obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.preimage α.continuous) t (Metric.mem_ball_self hr)
    let ε := min (δ / 2) (1 / 2)
    have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · let s : I := ⟨(t : ℝ) + ε / 2, by
        constructor <;> linarith [t.2.1, t.2.2, min_le_right (δ / 2) (1 / 2)]⟩
      exact ⟨s, ⟨Subtype.mk_lt_mk.mpr (by change (0 : ℝ) < _; linarith [t.2.1]),
        Subtype.mk_lt_mk.mpr (by change _ < (1 : ℝ); linarith [min_le_right (δ / 2) (1 / 2)])⟩,
        hδb (by rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; simp only [s]
                rw [show (t : ℝ) + ε / 2 - (t : ℝ) = ε / 2 by ring, abs_of_pos (half_pos hε0)]
                linarith)⟩
    · push Not at ht
      let s : I := ⟨(t : ℝ) - ε / 2, by
        constructor <;> linarith [t.2.1, t.2.2, min_le_right (δ / 2) (1 / 2)]⟩
      exact ⟨s, ⟨Subtype.mk_lt_mk.mpr
          (by change (0 : ℝ) < _; linarith [min_le_right (δ / 2) (1 / 2)]),
        Subtype.mk_lt_mk.mpr (by change _ < (1 : ℝ); linarith [t.2.2])⟩,
        hδb (by rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; simp only [s]
                rw [show (t : ℝ) - ε / 2 - (t : ℝ) = -(ε / 2) by ring, abs_neg,
                  abs_of_pos (half_pos hε0)]; linarith)⟩
  obtain ⟨s, hs, hs_ball⟩ := hlt
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (α s) hs_ball
  have hsub' : Metric.ball (α s) r' \ {α s} ⊆ range α \ {α s} :=
    fun y ⟨hy1, hy2⟩ ↦ ⟨hall y (hball (hball' hy1)), hy2⟩
  have hpre_punct : IsPreconnected (Metric.ball (α s) r' \ {α s}) := by
    let φ : ℝ × ℝ → ℂ := fun p ↦ α s + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
    have hImg : φ '' (Ioo 0 r' ×ˢ (univ : Set ℝ)) = Metric.ball (α s) r' \ {α s} := by
      ext w
      simp only [mem_image, mem_prod, mem_Ioo, mem_univ, and_true, mem_sdiff, Metric.mem_ball,
        dist_eq_norm, mem_singleton_iff, φ]
      refine ⟨?_, fun ⟨hlt', hne'⟩ ↦ ⟨(‖w - α s‖, Complex.arg (w - α s)),
        ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hne'), hlt'⟩, by
          rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]⟩⟩
      rintro ⟨⟨ρ, θ⟩, ⟨hρ0, hρr⟩, rfl⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨hρr, fun h ↦ by
        have hmul0 : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = 0 := by
          simpa [φ] using congrArg (· - α s) h
        exact hρ0.ne' (Complex.ofReal_eq_zero.mp
          ((mul_eq_zero.mp hmul0).resolve_right (Complex.exp_ne_zero _)))⟩
    rw [← hImg]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image φ
      (by fun_prop : Continuous φ).continuousOn
  have hcl1 : IsClosed (α '' Iic s) := (isClosed_Iic.isCompact.image α.continuous).isClosed
  have hcl2 : IsClosed (α '' Ici s) := (isClosed_Ici.isCompact.image α.continuous).isClosed
  have hcov : Metric.ball (α s) r' \ {α s} ⊆ α '' Iic s ∪ α '' Ici s := fun y hy ↦ by
    obtain ⟨u, rfl⟩ := (hsub' hy).1
    exact (le_total u s).elim (fun h ↦ Or.inl ⟨u, h, rfl⟩) (fun h ↦ Or.inr ⟨u, h, rfl⟩)
  have hdisj : (Metric.ball (α s) r' \ {α s}) ∩ (α '' Iic s ∩ α '' Ici s) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨⟨_, hys⟩, ⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hEq⟩⟩
    have : u₁ = s := le_antisymm hu₁ (hα hEq ▸ hu₂)
    exact hys (this ▸ rfl)
  obtain ⟨δ', hδ', hδ'b⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.preimage α.continuous) s (Metric.mem_ball_self hr')
  have hs0 : (0 : ℝ) < (s : ℝ) := Subtype.mk_lt_mk.mp hs.1
  have hs1 : (s : ℝ) < 1 := Subtype.mk_lt_mk.mp hs.2
  let η := min (δ' / 2) (min ((s : ℝ) / 2) ((1 - (s : ℝ)) / 2))
  have hη0 : 0 < η := lt_min (half_pos hδ') (lt_min (half_pos hs0) (half_pos (by linarith)))
  have hη_lt : η < δ' := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ')
  have hη_s : η ≤ (s : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_1s : η ≤ (1 - (s : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let s₁ : I := ⟨(s : ℝ) - η, by constructor <;> linarith⟩
  let s₂ : I := ⟨(s : ℝ) + η, by constructor <;> linarith⟩
  have hs₁_lt : s₁ < s := Subtype.mk_lt_mk.mpr (by linarith)
  have hs₂_gt : s < s₂ := Subtype.mk_lt_mk.mpr (by linarith)
  have hs₁_ball : α s₁ ∈ Metric.ball (α s) r' \ {α s} :=
    ⟨hδ'b (by rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; simp only [s₁]
              rw [show (s : ℝ) - η - (s : ℝ) = -η by ring, abs_neg, abs_of_pos hη0]; exact hη_lt),
      fun h ↦ hs₁_lt.ne (hα h)⟩
  have hs₂_ball : α s₂ ∈ Metric.ball (α s) r' \ {α s} :=
    ⟨hδ'b (by rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; simp only [s₂]
              rw [show (s : ℝ) + η - (s : ℝ) = η by ring, abs_of_pos hη0]; exact hη_lt),
      fun h ↦ hs₂_gt.ne' (hα h)⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre_punct _ _ hcl1 hcl2 hcov hdisj with
    h1 | h2
  · obtain ⟨u, hu, hEq⟩ := h1 hs₂_ball; exact hs₂_gt.not_ge (hα hEq ▸ hu)
  · obtain ⟨u, hu, hEq⟩ := h2 hs₁_ball; exact hs₁_lt.not_ge (hα hEq ▸ hu)

/-- In any finite planar drawing, if `edgeInterior γ s(u, v)` meets `frontier (faceSet D f)`, then
the entire closed edge trace `range (γ h)` lies in `frontier (faceSet D f)` (handling both
non-bridge edges via `MacLanePlanarity` and bridge edges via `bridge_face_equiv`). -/
theorem range_subset_frontier_of_edgeInterior_inter [Finite V] {H : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hDH : H.IsPlanarDrawing ν γ) {u v : V} (h : H.Adj u v) (f : PlanarFace H ν γ)
    (hne : (H.edgeInterior γ s(u, v) ∩ frontier (faceSet (H.planarDrawingSet ν γ) f)).Nonempty) :
    range (γ h) ⊆ frontier (faceSet (H.planarDrawingSet ν γ) f) := by
  let D := H.planarDrawingSet ν γ
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  have hsub_fr : ∀ {z : ℂ}, z ∈ range (γ h) → z ∈ closure (faceSet D f) →
      z ∈ frontier (faceSet D f) :=
    fun hz hcl ↦ ⟨hcl, fun hint ↦ faceSet_subset_compl f (interior_subset hint)
      (mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, h, hz⟩))⟩
  by_cases hbr : H.IsBridge s(u, v)
  · let H' := H.deleteEdges {s(u, v)}
    let γ' : ∀ ⦃a b⦄, H'.Adj a b → _root_.Path (ν a) (ν b) := fun _ _ h' ↦ γ (deleteEdges_le _ h')
    have hDH' : H'.IsPlanarDrawing ν γ' := hDH.mono (deleteEdges_le _)
    let D' := H'.planarDrawingSet ν γ'
    have hD'_closed : IsClosed D' := isCompact_planarDrawingSet.isClosed
    have hsub_compl : Dᶜ ⊆ D'ᶜ := compl_subset_compl.mpr (planarDrawingSet_mono (deleteEdges_le _))
    have hincl : Continuous (fun x : ↥Dᶜ ↦ (⟨x.1, hsub_compl x.2⟩ : ↥D'ᶜ)) :=
      continuous_subtype_val.subtype_mk fun x ↦ hsub_compl x.2
    let Φ : ConnectedComponents ↥Dᶜ → ConnectedComponents ↥D'ᶜ := hincl.connectedComponentsMap
    have hΦ_surj : Surjective Φ := fun c ↦ by
      obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨y, hyU, hyA⟩ := exists_notMem_range_of_isOpen_nonempty (γ h) (hDH.injective_arc h)
        hD'_closed.isOpen_compl.connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩
      have hyD' : y ∈ D'ᶜ := connectedComponentIn_subset D'ᶜ x hyU
      have hyD : y ∈ Dᶜ := fun hyD ↦ by
        rw [mem_planarDrawingSet_iff] at hyD
        rcases hyD with ⟨w, hw⟩ | ⟨a, b, hab, hyab⟩
        · exact hyD' (mem_planarDrawingSet_iff.mpr (Or.inl ⟨w, hw⟩))
        · by_cases heq : s(a, b) = s(u, v)
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hyA hyab, hyA ((hDH.range_symm h) ▸ hyab)]
          · exact hyD' (mem_planarDrawingSet_iff.mpr
              (Or.inr ⟨a, b, deleteEdges_adj.mpr ⟨hab, heq⟩, hyab⟩))
      refine ⟨ConnectedComponents.mk ⟨y, hyD⟩, ?_⟩
      exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hyD' hx).mpr
        (connectedComponentIn_eq hyU).symm
    have _ : Finite (ConnectedComponents ↥Dᶜ) := hDH.finite_connectedComponents_compl
    have _ : Finite (ConnectedComponents ↥D'ᶜ) := hDH'.finite_connectedComponents_compl
    obtain ⟨eqv⟩ := hDH.bridge_face_equiv h hbr
    have hcard_eq : Nat.card (ConnectedComponents ↥Dᶜ) = Nat.card (ConnectedComponents ↥D'ᶜ) :=
      Nat.card_congr eqv
    have hΦ_inj : Injective Φ := by
      let _ : Fintype (ConnectedComponents ↥Dᶜ) := Fintype.ofFinite _
      let _ : Fintype (ConnectedComponents ↥D'ᶜ) := Fintype.ofFinite _
      exact (Fintype.bijective_iff_surjective_and_card Φ).mpr
        ⟨hΦ_surj, by simpa only [Nat.card_eq_fintype_card] using hcard_eq⟩ |>.1
    have hioo_sub_D'c : γ h '' Ioo (0 : I) 1 ⊆ D'ᶜ := fun z hz hzD' ↦ by
      rw [mem_planarDrawingSet_iff] at hzD'
      rcases hzD' with ⟨w, rfl⟩ | ⟨a, b, hab, hzab⟩
      · exact hDH.vertex_notMem_image_Ioo h w hz
      · exact Set.disjoint_left.mp (hDH.disjoint_image_Ioo_range_of_ne h (deleteEdges_le _ hab)
          (Ne.symm (deleteEdges_adj.mp hab).2)) hz hzab
    obtain ⟨z₀, hz₀_int, hz₀_fr⟩ := hne
    rw [hDH.edgeInterior_mk h] at hz₀_int
    have hz₀_D'c : z₀ ∈ D'ᶜ := hioo_sub_D'c hz₀_int
    let W := connectedComponentIn D'ᶜ z₀
    have hW_open : IsOpen W := hD'_closed.isOpen_compl.connectedComponentIn
    obtain ⟨y₀, hy₀_W, hy₀_f⟩ := _root_.mem_closure_iff.mp hz₀_fr.1 W hW_open
      (mem_connectedComponentIn hz₀_D'c)
    have hΦ_f : Φ f = ConnectedComponents.mk ⟨z₀, hz₀_D'c⟩ := by
      obtain ⟨xf, hxf, rfl, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
      have hy₀D : y₀ ∈ Dᶜ := faceSet_subset_compl _ hy₀_f
      have hy₀_xf : y₀ ∈ connectedComponentIn Dᶜ xf := by
        change y₀ ∈ faceSet D _ at hy₀_f; rwa [hfeq] at hy₀_f
      have hfx : (ConnectedComponents.mk ⟨xf, hxf⟩ : ConnectedComponents ↥Dᶜ) =
          ConnectedComponents.mk ⟨y₀, hy₀D⟩ :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hxf hy₀D).mpr
          (connectedComponentIn_eq hy₀_xf)
      rw [hfx]
      exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hsub_compl hy₀D)
        hz₀_D'c).mpr
        (connectedComponentIn_eq (show y₀ ∈ connectedComponentIn D'ᶜ z₀ from hy₀_W)).symm
    have hW_compl_sub : W ∩ Dᶜ ⊆ faceSet D f := fun y ⟨hyW, hyD⟩ ↦ by
      let fy : ConnectedComponents ↥Dᶜ := ConnectedComponents.mk ⟨y, hyD⟩
      have hΦ_fy : Φ fy = ConnectedComponents.mk ⟨z₀, hz₀_D'c⟩ :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hsub_compl hyD) hz₀_D'c).mpr
          (connectedComponentIn_eq (show y ∈ connectedComponentIn D'ᶜ z₀ from hyW)).symm
      have hfy_eq : fy = f := hΦ_inj (hΦ_fy.trans hΦ_f.symm)
      rw [← hfy_eq, faceSet_mk hyD]; exact mem_connectedComponentIn hyD
    have hioo_sub_W : γ h '' Ioo (0 : I) 1 ⊆ W :=
      (isPreconnected_Ioo.image (γ h) (γ h).continuous.continuousOn).subset_connectedComponentIn
        hz₀_int hioo_sub_D'c
    have hioo_sub_cl : γ h '' Ioo (0 : I) 1 ⊆ closure (faceSet D f) := fun z hz ↦
      _root_.mem_closure_iff.mpr fun U hU hzU ↦ by
        obtain ⟨y, ⟨hyU, hyW⟩, hyA⟩ := exists_notMem_range_of_isOpen_nonempty (γ h)
          (hDH.injective_arc h) (hU.inter hW_open) ⟨z, hzU, hioo_sub_W hz⟩
        have hyD' : y ∈ D'ᶜ := connectedComponentIn_subset D'ᶜ z₀ hyW
        have hyD : y ∈ Dᶜ := fun hyD ↦ by
          rw [mem_planarDrawingSet_iff] at hyD
          rcases hyD with ⟨w, hw⟩ | ⟨a, b, hab, hyab⟩
          · exact hyD' (mem_planarDrawingSet_iff.mpr (Or.inl ⟨w, hw⟩))
          · by_cases heq : s(a, b) = s(u, v)
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [hyA hyab, hyA ((hDH.range_symm h) ▸ hyab)]
            · exact hyD' (mem_planarDrawingSet_iff.mpr
                (Or.inr ⟨a, b, deleteEdges_adj.mpr ⟨hab, heq⟩, hyab⟩))
        exact ⟨y, hyU, hW_compl_sub ⟨hyW, hyD⟩⟩
    have hcl_ioo : range (γ h) ⊆ closure (γ h '' Ioo (0 : I) 1) := by
      have hcl_Ioo : closure (Ioo (0 : I) 1) = univ := eq_univ_iff_forall.mpr fun t ↦
        Metric.mem_closure_iff.mpr fun ε hε ↦ by
          let δ := min (ε / 2) (1 / 2)
          have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
          have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
          have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
          by_cases ht : (t : ℝ) ≤ 1 / 2
          · refine ⟨⟨(t : ℝ) + δ / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩,
              ⟨Subtype.mk_lt_mk.mpr (by change (0 : ℝ) < _; linarith [t.2.1]),
               Subtype.mk_lt_mk.mpr (by change _ < (1 : ℝ); linarith)⟩, ?_⟩
            rw [Subtype.dist_eq, Real.dist_eq]; change |(t : ℝ) - ((t : ℝ) + δ / 2)| < ε
            rw [show (t : ℝ) - ((t : ℝ) + δ / 2) = -(δ / 2) by ring, abs_neg,
              abs_of_pos (half_pos hδ0)]; linarith
          · push Not at ht
            refine ⟨⟨(t : ℝ) - δ / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩,
              ⟨Subtype.mk_lt_mk.mpr (by change (0 : ℝ) < _; linarith),
               Subtype.mk_lt_mk.mpr (by change _ < (1 : ℝ); linarith [t.2.2])⟩, ?_⟩
            rw [Subtype.dist_eq, Real.dist_eq]; change |(t : ℝ) - ((t : ℝ) - δ / 2)| < ε
            rw [show (t : ℝ) - ((t : ℝ) - δ / 2) = δ / 2 by ring, abs_of_pos (half_pos hδ0)]
            linarith
      have hsub := image_closure_subset_closure_image (γ h).continuous (s := Ioo (0 : I) 1)
      rwa [hcl_Ioo, image_univ] at hsub
    exact fun z hz ↦ hsub_fr hz (closure_minimal hioo_sub_cl isClosed_closure (hcl_ioo hz))
  · have hcl := (edgeInterior_inter_frontier_faceSet_nonempty_iff_range_subset_closure
      hDH h hbr f).mp hne
    exact fun z hz ↦ hsub_fr hz (hcl hz)

/-- In a finite planar drawing of a connected graph `G` with `≥ 2` vertices, the frontier of any
face
`f` is a finite union of closed edge traces, hence is a `LocallyConnectedSpace`. -/
private lemma locallyConnectedSpace_frontier_faceSet [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hDH : H.IsPlanarDrawing ν γ)
    (hconn : H.Connected) (hcard : 2 ≤ Nat.card V) (f : PlanarFace H ν γ) :
    LocallyConnectedSpace (frontier (faceSet (H.planarDrawingSet ν γ) f)) := by
  classical
  let E_f := {p : {q : V × V // H.Adj q.1 q.2} //
    (H.edgeInterior γ s(p.1.1, p.1.2) ∩ frontier (faceSet (H.planarDrawingSet ν γ) f)).Nonempty}
  have _ : Finite E_f := Subtype.finite
  let fArc : E_f → ℝ → ℂ := fun e t ↦
    if ht : t ∈ Icc (0 : ℝ) 1 then γ e.1.2 ⟨t, ht⟩ else ν e.1.1.1
  have hf_cont : ∀ e : E_f, ContinuousOn (fArc e) (Icc (0 : ℝ) 1) := fun e ↦ by
    have hEq : EqOn (fArc e) (fun t ↦ γ e.1.2 (projIcc 0 1 zero_le_one t)) (Icc 0 1) :=
      fun t ht ↦ by simp only [fArc, ht, ↓reduceDIte, projIcc_of_mem zero_le_one ht]
    exact ((γ e.1.2).continuous.comp continuous_projIcc).continuousOn.congr hEq
  have hf_img : ∀ e : E_f, fArc e '' Icc (0 : ℝ) 1 = range (γ e.1.2) := fun e ↦ by
    ext z; simp only [mem_image, mem_range]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨⟨t, ht⟩, by simp only [fArc, ht, ↓reduceDIte] at hz; exact hz⟩,
      fun ⟨t, hz⟩ ↦ ⟨t.1, t.2, by simp only [fArc, t.2, ↓reduceDIte]; exact hz⟩⟩
  have hfr_eq : frontier (faceSet (H.planarDrawingSet ν γ) f) = ⋃ e : E_f, fArc e '' Icc 0 1 := by
    refine Subset.antisymm ?_ (iUnion_subset fun e ↦ by
      rw [hf_img e]; exact range_subset_frontier_of_edgeInterior_inter hDH e.1.2 f e.2)
    have hU_closed : IsClosed (⋃ e : E_f, fArc e '' Icc 0 1) :=
      isClosed_iUnion_of_finite fun e ↦ by
        rw [hf_img e]; exact (isCompact_range (γ e.1.2).continuous).isClosed
    refine frontier_faceSet_subset_of_edgeInterior_subset hDH hconn hcard hU_closed
      fun a b hab hne z hz ↦ mem_iUnion.mpr ⟨⟨⟨(a, b), hab⟩, hne⟩, by rwa [hf_img]⟩
  rw [hfr_eq]
  have _ : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let Z := ⋃ e : E_f, fArc e '' Icc 0 1
  let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g : E_f → Icc (0 : ℝ) 1 → Z := fun e t ↦
    ⟨fArc e t.1, mem_iUnion.mpr ⟨e, mem_image_of_mem _ t.2⟩⟩
  have hg_cont : ∀ e, Continuous (g e) := fun e ↦
    ((hf_cont e).comp_continuous continuous_subtype_val fun t ↦ t.2).subtype_mk _
  refine ⟨fun x ↦ ⟨fun U ↦ ⟨fun hU ↦ ?_,
    fun ⟨s, ⟨hs_open, hx_s, _⟩, hsU⟩ ↦ Filter.mem_of_superset (hs_open.mem_nhds hx_s) hsU⟩⟩⟩
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := _root_.mem_nhds_iff.mp hU
  have hcomp_open : IsOpen (connectedComponentIn U₀ x) := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rw [connectedComponentIn_eq hz]
    have hzU₀ : z ∈ U₀ := connectedComponentIn_subset U₀ x hz
    have hV_ex : ∀ (e : E_f) (t : Icc (0 : ℝ) 1), g e t = z →
        ∃ V, (IsOpen V ∧ t ∈ V ∧ IsConnected V) ∧ V ⊆ (g e) ⁻¹' U₀ := by
      intro e t ht
      have hmem : (g e) ⁻¹' U₀ ∈ 𝓝 t :=
        (hU₀_open.preimage (hg_cont e)).mem_nhds (show g e t ∈ U₀ from ht.symm ▸ hzU₀)
      exact (LocallyConnectedSpace.open_connected_basis t).mem_iff.mp hmem
    choose V hV using hV_ex
    let W : E_f → Set (Icc (0 : ℝ) 1) := fun e ↦ ⋃ (t : Icc (0 : ℝ) 1) (ht : g e t = z), V e t ht
    have hW_open : ∀ e, IsOpen (W e) := fun e ↦
      isOpen_iUnion fun t ↦ isOpen_iUnion fun ht ↦ (hV e t ht).1.1
    have hC_closed : ∀ e, IsClosed (g e '' (W e)ᶜ) := fun e ↦
      ((isClosed_compl_iff.mpr (hW_open e)).isCompact.image (hg_cont e)).isClosed
    let O : Set Z := (⋃ e : E_f, g e '' (W e)ᶜ)ᶜ
    have hO_open : IsOpen O := (isClosed_iUnion_of_finite hC_closed).isOpen_compl
    have hzO : z ∈ O := by
      simp only [O, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
      intro e t htC htz
      exact htC (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨htz, (hV e t htz).1.2.1⟩⟩)
    have hO_sub : O ⊆ connectedComponentIn U₀ z := by
      intro w hwO
      obtain ⟨e, t, htK, hft⟩ := mem_iUnion.mp w.2
      have hgt : g e ⟨t, htK⟩ = w := Subtype.ext hft
      have htW : (⟨t, htK⟩ : Icc (0 : ℝ) 1) ∈ W e := by
        by_contra htC
        exact hwO (mem_iUnion.mpr ⟨e, ⟨t, htK⟩, htC, hgt⟩)
      obtain ⟨t₀, ht₀⟩ := mem_iUnion.mp htW
      obtain ⟨ht₀_eq, ht_mem⟩ := mem_iUnion.mp ht₀
      have hsub_cc : g e '' V e t₀ ht₀_eq ⊆ connectedComponentIn U₀ z :=
        ((hV e t₀ ht₀_eq).1.2.2.isPreconnected.image (g e)
          (hg_cont e).continuousOn).subset_connectedComponentIn
          ⟨t₀, (hV e t₀ ht₀_eq).1.2.1, ht₀_eq⟩ (image_subset_iff.mpr (hV e t₀ ht₀_eq).2)
      exact hsub_cc ⟨⟨t, htK⟩, ht_mem, hgt⟩
    exact Filter.mem_of_superset (hO_open.mem_nhds hzO) hO_sub
  exact ⟨connectedComponentIn U₀ x,
    ⟨hcomp_open, mem_connectedComponentIn hxU₀,
      ⟨⟨x, mem_connectedComponentIn hxU₀⟩, isPreconnected_connectedComponentIn⟩⟩,
    (connectedComponentIn_subset U₀ x).trans hU₀_sub⟩

/-- The drawing trace `G.planarDrawingSet ν γ` of a connected graph is preconnected. -/
private lemma isPreconnected_planarDrawingSet {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hconn : H.Connected) :
    IsPreconnected (H.planarDrawingSet ν γ) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hreach : ∀ v : V, ν v ∈ connectedComponentIn (H.planarDrawingSet ν γ) (ν v₀) := fun v ↦ by
    obtain ⟨w⟩ := hconn.preconnected v₀ v
    induction w with
    | nil => exact mem_connectedComponentIn (mem_planarDrawingSet_iff.mpr (Or.inl ⟨_, rfl⟩))
    | @cons a b c hab _ ih =>
      have hsub : range (γ hab) ⊆ H.planarDrawingSet ν γ := fun _ hz ↦
        mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hz⟩)
      have hpre : IsPreconnected (range (γ hab)) := isPreconnected_range (γ hab).continuous
      have hba : ν a ∈ connectedComponentIn (H.planarDrawingSet ν γ) (ν b) :=
        hpre.subset_connectedComponentIn (γ hab).target_mem_range hsub (γ hab).source_mem_range
      exact (connectedComponentIn_eq hba) ▸ ih
  have hsub_all :
      H.planarDrawingSet ν γ ⊆ connectedComponentIn (H.planarDrawingSet ν γ) (ν v₀) := by
    intro z hz; rw [mem_planarDrawingSet_iff] at hz
    rcases hz with ⟨v, rfl⟩ | ⟨a, b, hab, hzab⟩
    · exact hreach v
    · have ha := hreach a
      rw [connectedComponentIn_eq ha]
      exact (isPreconnected_range (γ hab).continuous).subset_connectedComponentIn
        (γ hab).source_mem_range
        (fun _ h ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, h⟩)) hzab
  have hEq : H.planarDrawingSet ν γ = connectedComponentIn (H.planarDrawingSet ν γ) (ν v₀) :=
    Subset.antisymm hsub_all (connectedComponentIn_subset _ _)
  rw [hEq]; exact isPreconnected_connectedComponentIn

/-- Every bounded face `faceSet D f` of a finite connected planar drawing is simply connected. -/
private lemma isSimplyConnected_faceSet_of_isBounded [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hconn : H.Connected)
    (f : PlanarFace H ν γ) (hbdd : Bornology.IsBounded (faceSet (H.planarDrawingSet ν γ) f)) :
    IsSimplyConnected (faceSet (H.planarDrawingSet ν γ) f) := by
  let D := H.planarDrawingSet ν γ; let U := faceSet D f
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  have hUo : IsOpen U := isOpen_faceSet hD_closed f
  have hUc : IsConnected U := by
    obtain ⟨x, _, _, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
    refine ⟨nonempty_faceSet f, ?_⟩
    rw [show U = _ from hfeq]; exact isPreconnected_connectedComponentIn
  have hD_pre : IsPreconnected D := isPreconnected_planarDrawingSet hconn
  have hD_sub : D ⊆ Uᶜ := fun _ hz hzu ↦ faceSet_subset_compl f hzu hz
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hv₀D : ν v₀ ∈ D := mem_planarDrawingSet_iff.mpr (Or.inl ⟨v₀, rfl⟩)
  have hUc_pre : IsPreconnected Uᶜ := by
    have hD_cc : D ⊆ connectedComponentIn Uᶜ (ν v₀) :=
      hD_pre.subset_connectedComponentIn hv₀D hD_sub
    have hall : Uᶜ ⊆ connectedComponentIn Uᶜ (ν v₀) := fun y hy ↦ by
      by_cases hyD : y ∈ D
      · exact hD_cc hyD
      · let W := connectedComponentIn Dᶜ y
        have hW_sub : W ⊆ Uᶜ := fun z hz hzu ↦ by
          obtain ⟨xf, _, _, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
          have hzu' : z ∈ connectedComponentIn Dᶜ xf := by
            have : z ∈ faceSet D f := hzu
            rwa [hfeq] at this
          have hy_xf : y ∈ connectedComponentIn Dᶜ xf := by
            rw [connectedComponentIn_eq hzu', ← connectedComponentIn_eq hz]
            exact mem_connectedComponentIn hyD
          have hyU : y ∈ U := by change y ∈ faceSet D f; rwa [hfeq]
          exact hy hyU
        have hclW_sub : closure W ⊆ Uᶜ := closure_minimal hW_sub hUo.isClosed_compl
        have hfrW_ne : (frontier W).Nonempty := by
          by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hWo : IsOpen W := hD_closed.isOpen_compl.connectedComponentIn
          have hWcl : IsClosed W := by
            rw [← closure_eq_iff_isClosed, closure_eq_interior_union_frontier, hWo.interior_eq,
              hempty, union_empty]
          have hclopen : IsClopen W := ⟨hWcl, hWo⟩
          have hW_univ : W = univ :=
            hclopen.eq_univ ⟨y, mem_connectedComponentIn hyD⟩
          have hv₀W : ν v₀ ∈ W := hW_univ ▸ mem_univ (ν v₀)
          exact connectedComponentIn_subset Dᶜ y hv₀W hv₀D
        obtain ⟨z, hzfr⟩ := hfrW_ne
        have hzD : z ∈ D := frontier_faceSet_subset hD_closed (ConnectedComponents.mk ⟨y, hyD⟩)
          (by simpa [faceSet_mk hyD] using hzfr)
        have hclW_pre : IsPreconnected (closure W) := isPreconnected_connectedComponentIn.closure
        rw [connectedComponentIn_eq (hD_cc hzD)]
        exact hclW_pre.subset_connectedComponentIn hzfr.1 hclW_sub
          (subset_closure (mem_connectedComponentIn hyD))
    rw [Subset.antisymm hall (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  have hUc_unb : ¬ Bornology.IsBounded Uᶜ := fun hbc ↦
    NormedSpace.unbounded_univ ℝ ℂ (by rw [← union_compl_self U]; exact hbdd.union hbc)
  exact TauCeti.isSimplyConnected_of_filledHull_subset hUo hUc
    (TauCeti.filledHull_eq_self hUc_pre hUc_unb).le

/-- Given a bounded simply connected domain `Ω ⊆ ℂ` with locally connected frontier, a compact
subset
`K ⊆ Ω`, and two distinct boundary points `p ≠ q ∈ frontier Ω`, there exists an injective path
`α : Path p q` whose open interior `α '' Ioo 0 1` lies inside `Ω \ K`. -/
private lemma exists_injective_path_in_domain_avoiding_compact {Ω K : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hΩb : Bornology.IsBounded Ω) [LocallyConnectedSpace (frontier Ω)]
    (hKcpt : IsCompact K) (hKsub : K ⊆ Ω) {p q : ℂ} (hp : p ∈ frontier Ω) (hq : q ∈ frontier Ω)
    (hpq : p ≠ q) :
    ∃ α : _root_.Path p q, Injective α ∧ α '' Ioo (0 : I) 1 ⊆ Ω \ K := by
  obtain ⟨g, hgc, hgd, hgbij⟩ :=
    TauCeti.exists_continuousOn_closedBall_bijOn_ball_of_locallyConnectedSpace_frontier hΩo hΩs hΩb
  have hfr_eq : g '' Metric.sphere (0 : ℂ) 1 = frontier Ω := by
    have h := TauCeti.image_frontier_eq_frontier_image Metric.isOpen_ball Metric.isBounded_ball
      hgd hgbij.injOn (by rwa [closure_ball (0 : ℂ) one_ne_zero]) (eqOn_refl g _)
    rwa [frontier_ball (0 : ℂ) one_ne_zero, hgbij.image_eq] at h
  obtain ⟨ζ₀, hζ₀_sph, hζ₀_eq⟩ := hfr_eq.symm.subset hp
  obtain ⟨ζ₁, hζ₁_sph, hζ₁_eq⟩ := hfr_eq.symm.subset hq
  have hζ_ne : ζ₀ ≠ ζ₁ := fun hEq ↦ hpq (hζ₀_eq.symm.trans (hEq ▸ hζ₁_eq))
  have hL_cpt : IsCompact (Metric.ball (0 : ℂ) 1 ∩ g ⁻¹' K) :=
    TauCeti.isCompact_inter_preimage_of_differentiableOn_of_injOn Metric.isOpen_ball hgd hgbij.injOn
      hKcpt (hgbij.image_eq.symm ▸ hKsub)
  have hR_ex : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ Metric.ball (0 : ℂ) 1 ∩ g ⁻¹' K ⊆ Metric.ball 0 R := by
    by_cases hLne : (Metric.ball (0 : ℂ) 1 ∩ g ⁻¹' K).Nonempty
    · obtain ⟨w, hwL, hmax⟩ := hL_cpt.exists_isMaxOn hLne continuous_norm.continuousOn
      have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hwL.1
      have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
      exact ⟨(‖w‖ + 1) / 2, by linarith, by linarith, fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have hzw : ‖z‖ ≤ ‖w‖ := hmax hz
        linarith⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hLne
      exact ⟨1 / 2, by norm_num, by norm_num, hLne ▸ empty_subset _⟩
  obtain ⟨R, hR0, hR1, hL_sub⟩ := hR_ex
  let ρ : ℝ := (R + 1) / 2
  have hρR : R < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hρ0 : 0 < ρ := hR0.trans hρR
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hζ₀_n : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₀_sph
  have hζ₁_n : ‖ζ₁‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₁_sph
  have hζ₀_ne : ζ₀ ≠ 0 := by intro h; rw [h, norm_zero] at hζ₀_n; norm_num at hζ₀_n
  have hζ₁_ne : ζ₁ ≠ 0 := by intro h; rw [h, norm_zero] at hζ₁_n; norm_num at hζ₁_n
  let w_rat : ℂ := ζ₁ / ζ₀
  have hw_rat_n : ‖w_rat‖ = 1 := by rw [norm_div, hζ₁_n, hζ₀_n, div_one]
  have hw_rat_ne1 : w_rat ≠ 1 := fun h ↦ hζ_ne ((div_eq_one_iff_eq hζ₀_ne).mp h).symm
  let θ := Complex.arg w_rat
  have hθ_ne0 : θ ≠ 0 := fun h0 ↦ hw_rat_ne1 (by
    have := Complex.norm_mul_exp_arg_mul_I w_rat
    rw [hw_rat_n, show w_rat.arg = 0 from h0] at this; simpa using this.symm)
  have hθ_bdd : -Real.pi < θ ∧ θ ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have habs_θ : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ_bdd.1.le, hθ_bdd.2⟩
  let fσ : ℝ → ℂ := fun t ↦
    if t ≤ 1 / 3 then (((1 - 3 * t) + 3 * t * ρ : ℝ) : ℂ) * ζ₀
    else if t ≤ 2 / 3 then (ρ : ℂ) * ζ₀ * Complex.exp ((((3 * t - 1) * θ : ℝ) : ℂ) * Complex.I)
    else (((3 * t - 2) + (3 - 3 * t) * ρ : ℝ) : ℂ) * ζ₁
  have hfσ_13 : (ρ : ℂ) * ζ₀ * Complex.exp ((((3 * (1 / 3 : ℝ) - 1) * θ : ℝ) : ℂ) * Complex.I) =
      (((1 - 3 * (1 / 3 : ℝ)) + 3 * (1 / 3 : ℝ) * ρ : ℝ) : ℂ) * ζ₀ := by
    norm_num
  have hfσ_23 : (((3 * (2 / 3 : ℝ) - 2) + (3 - 3 * (2 / 3 : ℝ)) * ρ : ℝ) : ℂ) * ζ₁ =
      (ρ : ℂ) * ζ₀ * Complex.exp ((((3 * (2 / 3 : ℝ) - 1) * θ : ℝ) : ℂ) * Complex.I) := by
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = w_rat := by
      simpa [hw_rat_n] using Complex.norm_mul_exp_arg_mul_I w_rat
    norm_num; rw [hexp, mul_assoc, mul_div_cancel₀ _ hζ₀_ne]
  have hfσ_cont : Continuous fσ := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_id continuous_const fun t ht ↦ by subst ht; exact hfσ_23.symm)
      continuous_id continuous_const fun t ht ↦ ?_
    subst ht; simp only [show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num, ↓reduceIte]; exact hfσ_13.symm
  have hfσ_0 : fσ 0 = ζ₀ := by simp [fσ]
  have hfσ_1 : fσ 1 = ζ₁ := by norm_num [fσ]
  have hfσ_norm : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fσ t‖ = if t ≤ 1 / 3 then (1 - 3 * t) + 3 * t * ρ
        else if t ≤ 2 / 3 then ρ else (3 * t - 2) + (3 - 3 * t) * ρ := fun t ht ↦ by
    dsimp only [fσ]; split_ifs with h1 h2
    · have hnn : 0 ≤ 3 * t * ρ := mul_nonneg (by linarith [ht.1]) hρ0.le
      have hge : ρ ≤ (1 - 3 * t) + 3 * t * ρ := by
        have : 0 ≤ (1 - 3 * t) * (1 - ρ) := mul_nonneg (by linarith) h1ρ.le
        linarith only [this]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ₀_n, mul_one,
        abs_of_pos (hρ0.trans_le hge)]
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0, hζ₀_n, mul_one,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · have hge : ρ ≤ (3 * t - 2) + (3 - 3 * t) * ρ := by
        have : 0 ≤ (3 * t - 2) * (1 - ρ) := mul_nonneg (by linarith) h1ρ.le
        linarith only [this]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ₁_n, mul_one,
        abs_of_pos (hρ0.trans_le hge)]
  have hfσ_closed : ∀ t ∈ Icc (0 : ℝ) 1, fσ t ∈ Metric.closedBall (0 : ℂ) 1 := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hfσ_norm t ht]
    split_ifs with h1 h2
    · have : 0 ≤ 3 * t * (1 - ρ) := mul_nonneg (by linarith [ht.1]) h1ρ.le
      linarith only [this]
    · exact hρ1.le
    · have : 0 ≤ (3 - 3 * t) * (1 - ρ) := mul_nonneg (by linarith [ht.2]) h1ρ.le
      linarith only [this]
  have hfσ_open : ∀ t ∈ Ioo (0 : ℝ) 1, fσ t ∈ Metric.ball (0 : ℂ) 1 ∧ R < ‖fσ t‖ := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, hfσ_norm t ⟨ht.1.le, ht.2.le⟩]
    split_ifs with h1 h2
    · have hp1 : 0 < 3 * t * (1 - ρ) := mul_pos (by linarith [ht.1]) h1ρ
      have hp2 : 0 ≤ (1 - 3 * t) * (1 - ρ) := mul_nonneg (by linarith) h1ρ.le
      exact ⟨by linarith only [hp1], by linarith only [hp2, hρR]⟩
    · exact ⟨hρ1, hρR⟩
    · have hp1 : 0 < (3 - 3 * t) * (1 - ρ) := mul_pos (by linarith [ht.2]) h1ρ
      have hp2 : 0 < (3 * t - 2) * (1 - ρ) := mul_pos (by linarith) h1ρ
      exact ⟨by linarith only [hp1], by linarith only [hp2, hρR]⟩
  have hfσ_inj : InjOn fσ (Icc 0 1) := by
    intro s hs t ht hEq
    have hnorm_eq : ‖fσ s‖ = ‖fσ t‖ := congrArg norm hEq
    rw [hfσ_norm s hs, hfσ_norm t ht] at hnorm_eq
    have hpos_dir : ∀ {a b : ℝ}, 0 < a → 0 < b → ((a : ℂ) * ζ₀ = (b : ℂ) * ζ₁) → False :=
      fun {a b} ha hb h ↦ by
        have hab : a = b := by
          have := congrArg norm h
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, hζ₀_n, hζ₁_n, mul_one, mul_one] at this
          exact this
        subst hab
        exact hζ_ne (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne') h)
    have hmul_θ : ∀ {x : ℝ}, 0 < x → x ≤ 1 → |x * θ| < 2 * Real.pi := fun {x} hx0 hx1 ↦ by
      rw [abs_mul, abs_of_pos hx0]
      calc x * |θ| ≤ 1 * Real.pi := mul_le_mul hx1 habs_θ (abs_nonneg _) zero_le_one
        _ < 2 * Real.pi := by linarith only [Real.pi_pos]
    by_cases hs1 : s ≤ 1 / 3 <;> by_cases ht1 : t ≤ 1 / 3
    · simp only [hs1, ht1, ↓reduceIte] at hnorm_eq
      have hmul0 : 3 * (t - s) * (1 - ρ) = 0 := by linear_combination hnorm_eq
      have hts : t - s = 0 := by
        have := (mul_eq_zero.mp hmul0).resolve_right h1ρ.ne'
        linarith only [this]
      linarith only [hts]
    · by_cases ht2 : t ≤ 2 / 3
      · simp only [hs1, ht1, ht2, ↓reduceIte] at hnorm_eq
        have hmul0 : (1 - 3 * s) * (1 - ρ) = 0 := by linear_combination hnorm_eq
        have hs_eq : s = 1 / 3 := by
          have := (mul_eq_zero.mp hmul0).resolve_right h1ρ.ne'
          linarith only [this]
        subst hs_eq
        have hEq' : (ρ : ℂ) * ζ₀ =
            (ρ : ℂ) * ζ₀ * Complex.exp ((((3 * t - 1) * θ : ℝ) : ℂ) * Complex.I) := by
          have hL : fσ (1 / 3) = (ρ : ℂ) * ζ₀ := by
            dsimp only [fσ]; simp only [le_rfl, ↓reduceIte]; norm_num
          have hR : fσ t = (ρ : ℂ) * ζ₀ * Complex.exp ((((3 * t - 1) * θ : ℝ) : ℂ) * Complex.I) :=
            by dsimp only [fσ]; simp only [ht1, ht2, ↓reduceIte]
          rwa [hL, hR] at hEq
        have hexp1 : Complex.exp ((((3 * t - 1) * θ : ℝ) : ℂ) * Complex.I) = 1 :=
          mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') hζ₀_ne)
            (by rw [mul_one]; exact hEq'.symm)
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
        have hk' : (3 * t - 1) * θ = k * (2 * Real.pi) := by
          have := congrArg Complex.im hk; simpa [mul_assoc, mul_comm, mul_left_comm] using this
        have h0lt : 0 < 3 * t - 1 := by linarith only [ht1]
        have hle1 : 3 * t - 1 ≤ 1 := by linarith only [ht2]
        have hlt_2pi : |(3 * t - 1) * θ| < 2 * Real.pi := hmul_θ h0lt hle1
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          have h2 : 2 * Real.pi ≤ |(3 * t - 1) * θ| := by
            rw [hk', abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
              _ ≤ |(k : ℝ)| * (2 * Real.pi) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith only [hlt_2pi, h2]
        rw [hk0] at hk'; simp at hk'
        exact (h0lt.ne' (hk'.resolve_right hθ_ne0)).elim
      · dsimp only [fσ] at hEq; simp only [hs1, ht1, ht2, ↓reduceIte] at hEq
        have ha_pos : 0 < 1 - 3 * s + 3 * s * ρ := by
          have : 0 ≤ (1 - 3 * s) * (1 - ρ) := mul_nonneg (by linarith only [hs1]) h1ρ.le
          linarith only [this, hρ0]
        have hb_pos : 0 < 3 * t - 2 + (3 - 3 * t) * ρ := by
          have : 0 ≤ (3 * t - 2) * (1 - ρ) := mul_nonneg (by linarith only [ht2]) h1ρ.le
          linarith only [this, hρ0]
        exact (hpos_dir ha_pos hb_pos hEq).elim
    · by_cases hs2 : s ≤ 2 / 3
      · simp only [hs1, hs2, ht1, ↓reduceIte] at hnorm_eq
        have hmul0 : (1 - 3 * t) * (1 - ρ) = 0 := by linear_combination -hnorm_eq
        have ht_eq : t = 1 / 3 := by
          have := (mul_eq_zero.mp hmul0).resolve_right h1ρ.ne'
          linarith only [this]
        subst ht_eq
        have hEq' : (ρ : ℂ) * ζ₀ * Complex.exp ((((3 * s - 1) * θ : ℝ) : ℂ) * Complex.I) =
            (ρ : ℂ) * ζ₀ := by
          have hL : fσ s = (ρ : ℂ) * ζ₀ * Complex.exp ((((3 * s - 1) * θ : ℝ) : ℂ) * Complex.I) :=
            by dsimp only [fσ]; simp only [hs1, hs2, ↓reduceIte]
          have hR : fσ (1 / 3) = (ρ : ℂ) * ζ₀ := by
            dsimp only [fσ]; simp only [le_rfl, ↓reduceIte]; norm_num
          rwa [hL, hR] at hEq
        have hexp1 : Complex.exp ((((3 * s - 1) * θ : ℝ) : ℂ) * Complex.I) = 1 :=
          mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') hζ₀_ne)
            (by rw [mul_one]; exact hEq')
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
        have hk' : (3 * s - 1) * θ = k * (2 * Real.pi) := by
          have := congrArg Complex.im hk; simpa [mul_assoc, mul_comm, mul_left_comm] using this
        have h0lt : 0 < 3 * s - 1 := by linarith only [hs1]
        have hle1 : 3 * s - 1 ≤ 1 := by linarith only [hs2]
        have hlt_2pi : |(3 * s - 1) * θ| < 2 * Real.pi := hmul_θ h0lt hle1
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          have h2 : 2 * Real.pi ≤ |(3 * s - 1) * θ| := by
            rw [hk', abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
              _ ≤ |(k : ℝ)| * (2 * Real.pi) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith only [hlt_2pi, h2]
        rw [hk0] at hk'; simp at hk'
        exact (h0lt.ne' (hk'.resolve_right hθ_ne0)).elim
      · dsimp only [fσ] at hEq; simp only [hs1, hs2, ht1, ↓reduceIte] at hEq
        have ha_pos : 0 < 1 - 3 * t + 3 * t * ρ := by
          have : 0 ≤ (1 - 3 * t) * (1 - ρ) := mul_nonneg (by linarith only [ht1]) h1ρ.le
          linarith only [this, hρ0]
        have hb_pos : 0 < 3 * s - 2 + (3 - 3 * s) * ρ := by
          have : 0 ≤ (3 * s - 2) * (1 - ρ) := mul_nonneg (by linarith only [hs2]) h1ρ.le
          linarith only [this, hρ0]
        exact (hpos_dir ha_pos hb_pos hEq.symm).elim
    · by_cases hs2 : s ≤ 2 / 3 <;> by_cases ht2 : t ≤ 2 / 3
      · dsimp only [fσ] at hEq; simp only [hs1, hs2, ht1, ht2, ↓reduceIte] at hEq
        have hexp_eq :=
          mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') hζ₀_ne) hEq
        have hexp1 : Complex.exp ((((3 * (s - t)) * θ : ℝ) : ℂ) * Complex.I) = 1 := by
          have hsub : ((((3 * (s - t)) * θ : ℝ) : ℂ) * Complex.I) =
              ((((3 * s - 1) * θ : ℝ) : ℂ) * Complex.I) -
                ((((3 * t - 1) * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [hsub, Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
        have hk' : 3 * (s - t) * θ = k * (2 * Real.pi) := by
          have := congrArg Complex.im hk; simpa [mul_assoc, mul_comm, mul_left_comm] using this
        have hlt_2pi : |3 * (s - t) * θ| < 2 * Real.pi := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          have hst : |s - t| ≤ 1 / 3 := abs_le.mpr ⟨by linarith only [hs1, ht2],
            by linarith only [hs2, ht1]⟩
          calc 3 * |s - t| * |θ| ≤ 3 * (1 / 3) * Real.pi := by
                have h3 : 3 * |s - t| ≤ 3 * (1 / 3) :=
                  mul_le_mul_of_nonneg_left hst (by norm_num)
                exact mul_le_mul h3 habs_θ (abs_nonneg _) (by norm_num)
            _ < 2 * Real.pi := by linarith only [Real.pi_pos]
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          have h2 : 2 * Real.pi ≤ |3 * (s - t) * θ| := by
            rw [hk', abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            calc 2 * Real.pi = 1 * (2 * Real.pi) := (one_mul _).symm
              _ ≤ |(k : ℝ)| * (2 * Real.pi) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith only [hlt_2pi, h2]
        rw [hk0] at hk'; simp at hk'
        have hst0 : s - t = 0 := hk'.resolve_right hθ_ne0
        linarith only [hst0]
      · simp only [hs1, hs2, ht1, ht2, ↓reduceIte] at hnorm_eq
        have : 0 < (3 * t - 2) * (1 - ρ) := mul_pos (by linarith only [ht2]) h1ρ
        linarith only [hnorm_eq, this]
      · simp only [hs1, hs2, ht1, ht2, ↓reduceIte] at hnorm_eq
        have : 0 < (3 * s - 2) * (1 - ρ) := mul_pos (by linarith only [hs2]) h1ρ
        linarith only [hnorm_eq, this]
      · simp only [hs1, hs2, ht1, ht2, ↓reduceIte] at hnorm_eq
        have hmul0 : 3 * (s - t) * (1 - ρ) = 0 := by linear_combination hnorm_eq
        have hst : s - t = 0 := by
          have := (mul_eq_zero.mp hmul0).resolve_right h1ρ.ne'
          linarith only [this]
        linarith only [hst]
  let α : _root_.Path p q :=
    { toFun := fun t ↦ g (fσ t.1)
      continuous_toFun := hgc.comp_continuous (hfσ_cont.comp continuous_subtype_val)
        (fun t ↦ hfσ_closed t.1 t.2)
      source' := by change g (fσ 0) = p; rw [hfσ_0, hζ₀_eq]
      target' := by change g (fσ 1) = q; rw [hfσ_1, hζ₁_eq] }
  have hα_ioo : α '' Ioo (0 : I) 1 ⊆ Ω \ K := by
    rintro _ ⟨t, ht, rfl⟩
    have hball := (hfσ_open t.1 ⟨Subtype.mk_lt_mk.mp ht.1, Subtype.mk_lt_mk.mp ht.2⟩).1
    have hgtR := (hfσ_open t.1 ⟨Subtype.mk_lt_mk.mp ht.1, Subtype.mk_lt_mk.mp ht.2⟩).2
    refine ⟨hgbij.mapsTo hball, fun hK ↦ ?_⟩
    have hltR : ‖fσ t.1‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hL_sub ⟨hball, hK⟩
    linarith only [hgtR, hltR]
  have hα_inj : Injective α := fun s t hEq ↦ by
    have hnot_Ω : ∀ z ∈ ({p, q} : Set ℂ), z ∉ Ω := fun z hz hzΩ ↦ by
      rcases hz with rfl | rfl
      exacts [hp.2 (hΩo.interior_eq.symm ▸ hzΩ), hq.2 (hΩo.interior_eq.symm ▸ hzΩ)]
    by_cases hs0 : s = 0
    · subst hs0
      by_contra ht0
      by_cases ht1 : t = 1
      · subst ht1; exact hpq (by simpa [α.source, α.target] using hEq)
      · have ht_ioo : t ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne t.2.1 ht0, lt_of_le_of_ne t.2.2 ht1⟩
        exact hnot_Ω p (Or.inl rfl) (by rw [← α.source, hEq]; exact (hα_ioo ⟨t, ht_ioo, rfl⟩).1)
    · by_cases hs1 : s = 1
      · subst hs1
        by_contra ht1
        by_cases ht0 : t = 0
        · subst ht0; exact hpq (by simpa [α.source, α.target] using hEq.symm)
        · have ht_ioo : t ∈ Ioo (0 : I) 1 :=
            ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 (Ne.symm ht1)⟩
          exact hnot_Ω q (Or.inr rfl) (by rw [← α.target, hEq]; exact (hα_ioo ⟨t, ht_ioo, rfl⟩).1)
      · have hs_ioo : s ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne s.2.1 (Ne.symm hs0), lt_of_le_of_ne s.2.2 hs1⟩
        by_cases ht0 : t = 0
        · subst ht0
          exact (hnot_Ω p (Or.inl rfl)
            (by rw [← α.source, ← hEq]; exact (hα_ioo ⟨s, hs_ioo, rfl⟩).1)).elim
        · by_cases ht1 : t = 1
          · subst ht1
            exact (hnot_Ω q (Or.inr rfl)
              (by rw [← α.target, ← hEq]; exact (hα_ioo ⟨s, hs_ioo, rfl⟩).1)).elim
          · have ht_ioo : t ∈ Ioo (0 : I) 1 :=
              ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
            have hs_b :=
              (hfσ_open s.1 ⟨Subtype.mk_lt_mk.mp hs_ioo.1, Subtype.mk_lt_mk.mp hs_ioo.2⟩).1
            have ht_b :=
              (hfσ_open t.1 ⟨Subtype.mk_lt_mk.mp ht_ioo.1, Subtype.mk_lt_mk.mp ht_ioo.2⟩).1
            exact Subtype.ext (hfσ_inj s.2 t.2 (hgbij.injOn hs_b ht_b hEq))
  exact ⟨α, hα_inj, hα_ioo⟩

/-- For any open face `U` of a finite connected planar drawing `(ν, γ)` of `G` with `|V| ≥ 2` and
any compact `K_rem ⊆ U`, if two distinct vertices `ν a ≠ ν b` lie in `frontier U`, and in case `U`
is unbounded we are also given a point `q ∈ Uᶜ` whose removal leaves `Uᶜ \ {q}` preconnected (or
equivalently an open bounded set `B ⊆ Uᶜ` with `q ∈ B` and `B \ {q}` connected meeting `D` in its
closure — constructed automatically below), then there exists an injective path
`β : Path (ν a) (ν b)`
with `β '' Ioo 0 1 ⊆ U \ K_rem`. -/
theorem exists_injective_path_in_faceSet_avoiding_compact [Finite V] {H : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hDH : H.IsPlanarDrawing ν γ) (hconn : H.Connected) (hcard : 2 ≤ Nat.card V)
    (f : PlanarFace H ν γ) {K_rem : Set ℂ} (hKcpt : IsCompact K_rem)
    (hKsub : K_rem ⊆ faceSet (H.planarDrawingSet ν γ) f) {p q : ℂ}
    (hp : p ∈ frontier (faceSet (H.planarDrawingSet ν γ) f))
    (hq : q ∈ frontier (faceSet (H.planarDrawingSet ν γ) f)) (hpq : p ≠ q)
    (hex_hole : ¬ Bornology.IsBounded (faceSet (H.planarDrawingSet ν γ) f) →
      ∃ q₀ : ℂ, q₀ ∉ closure (faceSet (H.planarDrawingSet ν γ) f) ∧
        IsPreconnected ((faceSet (H.planarDrawingSet ν γ) f)ᶜ \ {q₀})) :
    ∃ α : _root_.Path p q, Injective α ∧ α '' Ioo (0 : I) 1 ⊆
      faceSet (H.planarDrawingSet ν γ) f \ K_rem := by
  let D := H.planarDrawingSet ν γ; let U := faceSet D f
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  have hUo : IsOpen U := isOpen_faceSet hD_closed f
  have _ : LocallyConnectedSpace (frontier U) :=
    locallyConnectedSpace_frontier_faceSet hDH hconn hcard f
  by_cases hbdd : Bornology.IsBounded U
  · exact exists_injective_path_in_domain_avoiding_compact hUo
      (isSimplyConnected_faceSet_of_isBounded hconn f hbdd) hbdd hKcpt hKsub hp hq hpq
  · obtain ⟨q₀, hq₀_notcl, hUc_pre⟩ := hex_hole hbdd
    have hUc_bdd : Bornology.IsBounded Uᶜ := by
      obtain ⟨R, hDR⟩ :=
        (H.isCompact_planarDrawingSet (ν := ν) (γ := γ)).isBounded.subset_closedBall 0
      let r : ℝ := max R 1
      have hDr : D ⊆ Metric.closedBall (0 : ℂ) r :=
        hDR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
      have hsub : (Metric.closedBall (0 : ℂ) r)ᶜ ⊆ U := by
        have hcomp : IsConnected (Metric.closedBall (0 : ℂ) r)ᶜ := by
          let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
          have hImg : φ '' (Ioi r ×ˢ (univ : Set ℝ)) = (Metric.closedBall (0 : ℂ) r)ᶜ := by
            ext w; simp only [mem_image, mem_prod, mem_Ioi, mem_univ, and_true, mem_compl_iff,
              Metric.mem_closedBall, dist_zero_right, not_le, φ]
            refine ⟨?_, fun hw ↦
              ⟨(‖w‖, Complex.arg w), hw, Complex.norm_mul_exp_arg_mul_I w⟩⟩
            rintro ⟨⟨ρ, θ⟩, hρ, rfl⟩
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (lt_of_lt_of_le one_pos (le_max_right R 1) |>.trans hρ),
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ
          rw [← hImg]
          exact ⟨⟨φ (r + 1, 0), ⟨(r + 1, 0), by simp, rfl⟩⟩,
            (isPreconnected_Ioi.prod isPreconnected_univ).image φ
              (by fun_prop : Continuous φ).continuousOn⟩
        have hdisj_or : ∀ z ∈ (Metric.closedBall (0 : ℂ) r)ᶜ, z ∈ U := fun z hz ↦ by
          by_contra hzU
          have hzDc : z ∈ Dᶜ := compl_subset_compl.mpr hDr hz
          have hsub_ext : (Metric.closedBall (0 : ℂ) r)ᶜ ⊆ connectedComponentIn Dᶜ z :=
            hcomp.isPreconnected.subset_connectedComponentIn hz (compl_subset_compl.mpr hDr)
          have hdisj : Disjoint U (connectedComponentIn Dᶜ z) :=
            Set.disjoint_left.mpr fun w hwu hwc ↦ by
            obtain ⟨xf, _, _, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
            have hwu' : w ∈ connectedComponentIn Dᶜ xf := by
              have : w ∈ faceSet D f := hwu
              rwa [hfeq] at this
            have hz_xf : z ∈ connectedComponentIn Dᶜ xf := by
              rw [connectedComponentIn_eq hwu', ← connectedComponentIn_eq hwc]
              exact mem_connectedComponentIn hzDc
            have hzU' : z ∈ U := by change z ∈ faceSet D f; rwa [hfeq]
            exact hzU hzU'
          exact hbdd (Metric.isBounded_closedBall.subset fun w hwu ↦ by
            by_contra hw_ext; exact Set.disjoint_left.mp hdisj hwu (hsub_ext hw_ext))
        exact hdisj_or
      exact Metric.isBounded_closedBall.subset (compl_subset_comm.mp hsub)
    let ι : ℂ → ℂ := fun z ↦ (z - q₀)⁻¹
    let ι_inv : ℂ → ℂ := fun w ↦ q₀ + w⁻¹
    have hι_inj : Injective ι := inv_injective.comp (sub_left_injective (b := q₀))
    let Ω : Set ℂ := insert 0 (ι '' U)
    have hΩo : IsOpen Ω := TauCeti.isOpen_insert_zero_image_inv_sub hUo hUc_bdd
    have hΩb : Bornology.IsBounded Ω :=
      (Bornology.isBounded_singleton (x := (0 : ℂ))).union
        (TauCeti.isBounded_image_inv_sub hq₀_notcl)
    have hfr_Ω : frontier Ω = ι '' frontier U :=
      TauCeti.frontier_insert_zero_image_inv_sub hUo hq₀_notcl hUc_bdd
    have hι_cont_fr : ContinuousOn ι (frontier U) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ by
        have hzq : z = q₀ := sub_eq_zero.mp h0; subst hzq
        exact hq₀_notcl (frontier_subset_closure hz)
    have hfrU_cpt : IsCompact (frontier U) :=
      IsCompact.of_isClosed_subset isCompact_planarDrawingSet isClosed_frontier
        (frontier_faceSet_subset hD_closed f)
    have _ : LocallyConnectedSpace (frontier Ω) := by
      rw [hfr_Ω]; exact TauCeti.locallyConnectedSpace_image_of_isCompact hfrU_cpt hι_cont_fr
    have hΩc : IsConnected Ω := by
      have hU_pre : IsPreconnected U := by
        obtain ⟨x, _, _, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
        rw [show U = _ from hfeq]; exact isPreconnected_connectedComponentIn
      have hι_cont_U : ContinuousOn ι U :=
        (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ by
          have hzq : z = q₀ := sub_eq_zero.mp h0; subst hzq
          exact hq₀_notcl (subset_closure hz)
      have h0_cl : (0 : ℂ) ∈ closure (ι '' U) := by
        rw [TauCeti.closure_image_inv_sub hbdd]; exact mem_insert _ _
      refine ⟨⟨0, mem_insert _ _⟩, ?_⟩
      exact (hU_pre.image ι hι_cont_U).subset_closure (subset_insert _ _)
        (insert_subset h0_cl subset_closure)
    have hΩc_eq : Ωᶜ = ι '' (Uᶜ \ {q₀}) := by
      ext w; simp only [Ω, mem_compl_iff, mem_insert_iff, not_or, mem_image, mem_sdiff,
        mem_singleton_iff]
      refine ⟨fun ⟨hw0, hwU⟩ ↦ ⟨ι_inv w, ⟨fun hU ↦ hwU ⟨ι_inv w, hU, by simp [ι, ι_inv]⟩,
        fun hq ↦ inv_ne_zero hw0 (by simpa [ι_inv] using hq)⟩, by simp [ι, ι_inv]⟩, ?_⟩
      rintro ⟨z, ⟨hzU, hzq⟩, rfl⟩
      exact ⟨inv_ne_zero (sub_ne_zero.mpr hzq), fun ⟨z', hz', hEq⟩ ↦ hzU (hι_inj hEq ▸ hz')⟩
    have hΩc_pre : IsPreconnected Ωᶜ := by
      rw [hΩc_eq]
      exact hUc_pre.image ι ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦
        hz.2 (sub_eq_zero.mp h0))
    have hΩc_unb : ¬ Bornology.IsBounded Ωᶜ := fun hbc ↦
      NormedSpace.unbounded_univ ℝ ℂ (by rw [← union_compl_self Ω]; exact hΩb.union hbc)
    have hΩs : IsSimplyConnected Ω :=
      TauCeti.isSimplyConnected_of_filledHull_subset hΩo hΩc
        (TauCeti.filledHull_eq_self hΩc_pre hΩc_unb).le
    let K_Ω : Set ℂ := insert 0 (ι '' K_rem)
    have hK_Ω_cpt : IsCompact K_Ω :=
      isCompact_singleton.union (hKcpt.image_of_continuousOn
        ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ by
          have hzq : z = q₀ := sub_eq_zero.mp h0; subst hzq
          exact hq₀_notcl (subset_closure (hKsub hz))))
    have hK_Ω_sub : K_Ω ⊆ Ω := insert_subset_insert (image_mono hKsub)
    obtain ⟨α_Ω, hα_inj, hα_ioo⟩ := exists_injective_path_in_domain_avoiding_compact hΩo hΩs hΩb
      hK_Ω_cpt hK_Ω_sub (hfr_Ω ▸ mem_image_of_mem ι hp) (hfr_Ω ▸ mem_image_of_mem ι hq)
      (hι_inj.ne hpq)
    have hα_ne0 : ∀ t : I, α_Ω t ≠ 0 := fun t h0 ↦ by
      by_cases ht0 : t = 0
      · subst ht0; have : ι p = 0 := α_Ω.source.symm.trans h0
        exact hq₀_notcl ((sub_eq_zero.mp (inv_eq_zero.mp this)) ▸ frontier_subset_closure hp)
      · by_cases ht1 : t = 1
        · subst ht1; have : ι q = 0 := α_Ω.target.symm.trans h0
          exact hq₀_notcl ((sub_eq_zero.mp (inv_eq_zero.mp this)) ▸ frontier_subset_closure hq)
        · have ht_ioo : t ∈ Ioo (0 : I) 1 :=
            ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
          exact (hα_ioo ⟨t, ht_ioo, rfl⟩).2 (h0.symm ▸ mem_insert _ _)
    let α : _root_.Path p q :=
      { toFun := fun t ↦ ι_inv (α_Ω t)
        continuous_toFun := continuous_const.add (α_Ω.continuous.inv₀ hα_ne0)
        source' := by rw [α_Ω.source]; simp [ι, ι_inv]
        target' := by rw [α_Ω.target]; simp [ι, ι_inv] }
    have hι_inv_inj : Injective ι_inv := fun _ _ h ↦ inv_injective (add_left_cancel h)
    refine ⟨α, hι_inv_inj.comp hα_inj, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hΩ_mem, hK_not⟩ := hα_ioo ⟨t, ht, rfl⟩
    have hne0 : α_Ω t ≠ 0 := hα_ne0 t
    obtain ⟨z, hzU, hzEq⟩ := (mem_insert_iff.mp hΩ_mem).resolve_left hne0
    have hval : α t = z := by change ι_inv (α_Ω t) = z; rw [← hzEq]; simp [ι, ι_inv]
    rw [hval]
    exact ⟨hzU, fun hzK ↦ hK_not (mem_insert_of_mem _ ⟨z, hzK, hzEq⟩)⟩


end FaceAvoidancePath

end Papers.arxiv_2412_18595
