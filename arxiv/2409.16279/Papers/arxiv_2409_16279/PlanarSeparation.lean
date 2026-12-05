module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.JordanCurve.ThetaCurve.Basic
public import Papers.arxiv_2409_16279.Defs
public import Papers.arxiv_2409_16279.Territory

import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.JordanCurve.ThetaCurve.Planar
import PaperLib.Topology.Path.Arc
import TauCeti.Topology.Circle.Arc

/-!
# Planar Separation, Two-Path Cycle Decompositions, and Crosscut Splitting

Topological Jordan-separation infrastructure for two-path cycles $D = [P_1, P_2]$ in planarised
1-plane graphs in Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari, and Karthik Murali,
*On 1-Planar Graphs with Bounded Cop-Number* (`arXiv:2409.16279`), formalized under standard Lean
axioms directly on `TauCeti.IsJordanCurve`, `TauCeti.IsThetaTriad`, `TauCeti.CurveSeparates`, and
`PlanarizedOnePlane`.

## Main declarations

- `jordanSide`, `theta_crosscut_split`: symmetric inside/outside Jordan domains and theta-curve
  crosscut splitting.
- `CycleDecomp`, `kiteEdgeTrace`, `CycleDecomp.isJordanCurve`, `CycleDecomp.edge_disjoint_curve`,
  `CycleDecomp.robberSide`, `CycleDecomp.robberTerritory_subset_jordanSide`,
  `claim_G_verts_P3_no_cross_D`, `CycleDecomp.dummy_isOpposite_of_edges_opposite_sides`.
- `CycleCrosscut`, `CycleCrosscut.D_L`, `CycleCrosscut.D_R`, `CycleCrosscut.isThetaTriad`,
  `CycleCrosscut.exists_sides_DL_DR`, `CycleCrosscut.robber_in_DL_or_DR`,
  `CycleCrosscut.case_a_no_cross_P2`, `CycleCrosscut.case_b_no_cross_P1`,
  `CycleCrosscut.dummy_u_opposite_on_P1_mid`, `CycleCrosscut.dummy_v_opposite_on_P1_mid`.
-/

@[expose] public section
namespace Papers.arxiv_2409_16279
open Function Set SimpleGraph Topology
open scoped unitInterval
universe u

/-! ### 1. Symmetric Jordan Domains and Theta-Triad Crosscut Splitting -/
section JordanSides

/-- One of the two complementary domains of `C ⊆ ℂ`: `TauCeti.jordanInside C` when `inside = true`
and `TauCeti.jordanOutside C` when `inside = false`. -/
noncomputable def jordanSide (C : Set ℂ) (inside : Bool) : Set ℂ :=
  if inside then TauCeti.jordanInside C else TauCeti.jordanOutside C
theorem jordanSide_def (C : Set ℂ) (inside : Bool) :
    jordanSide C inside = if inside then TauCeti.jordanInside C else TauCeti.jordanOutside C := rfl
@[simp, grind =] theorem jordanSide_true (C : Set ℂ) :
    jordanSide C true = TauCeti.jordanInside C := rfl
@[simp, grind =] theorem jordanSide_false (C : Set ℂ) :
    jordanSide C false = TauCeti.jordanOutside C := rfl
/-- Both complementary sides of a planar Jordan curve are open. -/
theorem isOpen_jordanSide {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) (b : Bool) :
    IsOpen (jordanSide C b) := by cases b; exacts [hC.isOpen_jordanOutside, hC.isOpen_jordanInside]
/-- Both complementary sides of a planar Jordan curve are connected. -/
theorem isConnected_jordanSide {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) (b : Bool) :
    IsConnected (jordanSide C b) := by
  cases b; exacts [hC.isConnected_jordanOutside, hC.isConnected_jordanInside]
/-- Both complementary sides of a planar Jordan curve are path-connected. -/
theorem isPathConnected_jordanSide {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) (b : Bool) :
    IsPathConnected (jordanSide C b) := by
  cases b; exacts [hC.isPathConnected_jordanOutside, hC.isPathConnected_jordanInside]
/-- Both complementary sides of a planar Jordan curve are nonempty. -/
theorem nonempty_jordanSide {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) (b : Bool) :
    (jordanSide C b).Nonempty := (isConnected_jordanSide hC b).nonempty
/-- The frontier of either complementary side of a planar Jordan curve equals the curve. -/
theorem frontier_jordanSide {C : Set ℂ} (hC : TauCeti.IsJordanCurve C) (b : Bool) :
    frontier (jordanSide C b) = C := by
  cases b; exacts [hC.frontier_jordanOutside, hC.frontier_jordanInside]
/-- The two complementary sides `jordanSide C b` and `jordanSide C (!b)` are disjoint. -/
theorem disjoint_jordanSide_not (C : Set ℂ) (b : Bool) :
    Disjoint (jordanSide C b) (jordanSide C (!b)) := by
  cases b
  exacts [(TauCeti.disjoint_jordanInside_jordanOutside C).symm,
    TauCeti.disjoint_jordanInside_jordanOutside C]
/-- The two complementary sides partition `Cᶜ`. -/
theorem jordanSide_union_not (C : Set ℂ) (b : Bool) :
    jordanSide C b ∪ jordanSide C (!b) = Cᶜ := by
  cases b
  · rw [jordanSide_false, Bool.not_false, jordanSide_true, union_comm]
    exact TauCeti.jordanInside_union_jordanOutside C
  · exact TauCeti.jordanInside_union_jordanOutside C
/-- Either complementary side is disjoint from `C`. -/
theorem disjoint_jordanSide_self (C : Set ℂ) (b : Bool) : Disjoint (jordanSide C b) C := by
  cases b
  exacts [(TauCeti.disjoint_self_jordanOutside C).symm, TauCeti.disjoint_jordanInside_self C]
/-- Either complementary side is contained in `Cᶜ`. -/
theorem jordanSide_subset_compl (C : Set ℂ) (b : Bool) : jordanSide C b ⊆ Cᶜ :=
  (disjoint_jordanSide_self C b).subset_compl_right
/-- A point cannot belong to both `jordanSide C b₁` and `jordanSide C b₂` unless `b₁ = b₂`. -/
theorem jordanSide_eq_of_mem {C : Set ℂ} {b₁ b₂ : Bool} {z : ℂ}
    (h₁ : z ∈ jordanSide C b₁) (h₂ : z ∈ jordanSide C b₂) : b₁ = b₂ := by
  by_contra hne
  have hb : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
  exact Set.disjoint_left.mp (disjoint_jordanSide_not C b₁) h₁ (hb ▸ h₂)
/-- Any preconnected subset of `Cᶜ` lies wholly in `jordanSide C true` or wholly in
`jordanSide C false`. -/
theorem subset_jordanSide_or_not {C S : Set ℂ} (hC : TauCeti.IsJordanCurve C)
    (hS : IsPreconnected S) (hsub : S ⊆ Cᶜ) :
    S ⊆ jordanSide C true ∨ S ⊆ jordanSide C false :=
  hC.subset_jordanInside_or_jordanOutside hS (Set.disjoint_iff_inter_eq_empty.mpr <|
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hxS, hxC⟩ ↦ hsub hxS hxC)
/-- A preconnected subset of `Cᶜ` meeting `jordanSide C b` lies wholly inside `jordanSide C b`. -/
theorem subset_jordanSide_of_mem {C S : Set ℂ} (hC : TauCeti.IsJordanCurve C)
    (hS : IsPreconnected S) (hsub : S ⊆ Cᶜ) {b : Bool} {z : ℂ}
    (hzS : z ∈ S) (hzb : z ∈ jordanSide C b) : S ⊆ jordanSide C b :=
  (subset_jordanSide_or_not hC hS hsub).elim
    (fun ht ↦ (jordanSide_eq_of_mem (ht hzS) hzb) ▸ ht)
    (fun hf ↦ (jordanSide_eq_of_mem (hf hzS) hzb) ▸ hf)

private lemma mid_unitInterval_mem_Ioo : (⟨1 / 2, by norm_num⟩ : I) ∈ Ioo (0 : I) 1 :=
  ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩

private lemma theta_crosscut_split_outer {p q : ℂ} {α₁ α₂ α₃ : _root_.Path p q}
    (h : TauCeti.IsThetaTriad α₁ α₂ α₃)
    (hc₃ : α₃ '' Ioo (0 : I) 1 ⊆ TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    Disjoint (jordanSide (range α₁ ∪ range α₂) false) (jordanSide (range α₃ ∪ range α₂) true) ∧
    jordanSide (range α₁ ∪ range α₃) false \ range α₂ =
      jordanSide (range α₁ ∪ range α₂) false ∪ jordanSide (range α₃ ∪ range α₂) true ∧
    α₁ '' Ioo (0 : I) 1 ⊆ jordanSide (range α₃ ∪ range α₂) false := by
  set C_D := range α₁ ∪ range α₃; set C_L := range α₁ ∪ range α₂; set C_R := range α₃ ∪ range α₂
  have hCR_eq : range α₂ ∪ range α₃ = C_R := union_comm (range α₂) (range α₃)
  have hCR_sub_L : TauCeti.jordanInside C_R ⊆ TauCeti.jordanInside C_L \ range α₃ := fun z hz ↦ by
    rw [TauCeti.jordanInside_def] at hz ⊢
    exact (h.symm₂₃.inside_sdiff_range_eq_union_of_crosscut hc₃).ge (Or.inr (hCR_eq.symm ▸ hz))
  simp only [jordanSide_false, jordanSide_true]
  refine ⟨(TauCeti.disjoint_jordanInside_jordanOutside C_L).symm.mono_right
      (hCR_sub_L.trans sdiff_subset), Subset.antisymm ?_ (union_subset ?_ ?_), ?_⟩
  · rintro z ⟨hz_out, hz2⟩
    rw [TauCeti.mem_jordanOutside_iff] at hz_out
    have hzΘ : z ∈ (TauCeti.thetaSet α₁ α₃ α₂)ᶜ := fun hm ↦ (TauCeti.mem_thetaSet_iff.mp hm).elim
      (fun h1 ↦ hz_out (TauCeti.subset_filledHull (Or.inl h1)))
      (fun h' ↦ h'.elim (fun h3 ↦ hz_out (TauCeti.subset_filledHull (Or.inr h3))) hz2)
    rw [h.symm₂₃.compl_thetaSet_eq_union_of_crosscut_left_right hc₃] at hzΘ
    rcases hzΘ with (hzOutL | hzInD) | hzInR
    exacts [Or.inl (TauCeti.mem_jordanOutside_iff.mpr hzOutL), (hz_out hzInD.1).elim,
      Or.inr (by rw [TauCeti.jordanInside_def, ← hCR_eq]; exact hzInR)]
  · intro z hzOutL
    rw [TauCeti.mem_jordanOutside_iff] at hzOutL
    have hsubH : TauCeti.filledHull C_D ⊆ TauCeti.filledHull C_L := by
      rw [h.symm₂₃.filledHull_eq_union_of_crosscut hc₃]; exact subset_union_left
    exact ⟨TauCeti.mem_jordanOutside_iff.mpr fun hzHD ↦ hzOutL (hsubH hzHD),
      fun hz2 ↦ hzOutL (TauCeti.subset_filledHull (Or.inr hz2))⟩
  · intro z hzInR
    have hzInL := hCR_sub_L hzInR
    have hnotInD : z ∉ TauCeti.jordanInside C_D := fun hzInD ↦
      Set.disjoint_left.mp (h.symm₂₃.disjoint_inside_of_crosscut hc₃)
        (by rwa [TauCeti.jordanInside_def] at hzInD)
        (by rw [hCR_eq, ← TauCeti.jordanInside_def]; exact hzInR)
    exact ⟨TauCeti.mem_jordanOutside_iff.mpr fun hzHD ↦
        hnotInD (TauCeti.mem_jordanInside_iff.mpr ⟨hzHD, fun hm ↦
          hm.elim (fun h1 ↦ (TauCeti.mem_jordanInside_iff.mp hzInL.1).2 (Or.inl h1)) hzInL.2⟩),
      fun hz2 ↦ (TauCeti.mem_jordanInside_iff.mp hzInL.1).2 (Or.inr hz2)⟩
  · exact (h.symm₂₃.isJordanCurve_union_mid.subset_jordanInside_or_jordanOutside
      (isPreconnected_Ioo.image α₁ α₁.continuous.continuousOn)
      (by simpa only [C_R, union_comm (range α₃) (range α₂)] using
        h.disjoint_image_Ioo_left_union)).resolve_left fun hc₁ ↦
      h.not_crosscut_left_mid_and_mid_right
        ⟨hc₃, by rw [TauCeti.jordanInside_def] at hc₁; simpa only [C_R, union_comm] using hc₁⟩

/-- **Symmetric Theta-Triad Crosscut Splitting**: given a planar theta triad `(α₁, α₂, α₃)` whose
middle open arc `α₂ '' (0, 1)` lies in `jordanSide (range α₁ ∪ range α₃) side_D`, there exist
sides `side_L, side_R : Bool` of `C_L := range α₁ ∪ range α₂` and `C_R := range α₃ ∪ range α₂`
splitting `jordanSide C_D side_D \ range α₂` into two disjoint Jordan domains, with `α₃ '' (0, 1)`
on the opposite side of `C_L` and `α₁ '' (0, 1)` on the opposite side of `C_R`. -/
theorem theta_crosscut_split {p q : ℂ} {α₁ α₂ α₃ : _root_.Path p q}
    (h : TauCeti.IsThetaTriad α₁ α₂ α₃) (side_D : Bool)
    (hcross : α₂ '' Ioo (0 : I) 1 ⊆ jordanSide (range α₁ ∪ range α₃) side_D) :
    ∃ side_L side_R : Bool,
      Disjoint (jordanSide (range α₁ ∪ range α₂) side_L)
        (jordanSide (range α₃ ∪ range α₂) side_R) ∧
      jordanSide (range α₁ ∪ range α₃) side_D \ range α₂ =
        jordanSide (range α₁ ∪ range α₂) side_L ∪ jordanSide (range α₃ ∪ range α₂) side_R ∧
      jordanSide (range α₁ ∪ range α₂) side_L ⊆ jordanSide (range α₁ ∪ range α₃) side_D ∧
      jordanSide (range α₃ ∪ range α₂) side_R ⊆ jordanSide (range α₁ ∪ range α₃) side_D ∧
      α₃ '' Ioo (0 : I) 1 ⊆ jordanSide (range α₁ ∪ range α₂) (!side_L) ∧
      α₁ '' Ioo (0 : I) 1 ⊆ jordanSide (range α₃ ∪ range α₂) (!side_R) := by
  set C_D := range α₁ ∪ range α₃; set C_L := range α₁ ∪ range α₂; set C_R := range α₃ ∪ range α₂
  have hm := mid_unitInterval_mem_Ioo
  have hα₂_dich := h.isJordanCurve_union_right.subset_jordanInside_or_jordanOutside
    (isPreconnected_Ioo.image α₂ α₂.continuous.continuousOn) h.disjoint_image_Ioo_mid_union
  rcases h.crosscut_trichotomy with hc₂ | hc₃ | hc₁
  · have hside : side_D = true := jordanSide_eq_of_mem (hcross ⟨_, hm, rfl⟩)
      (by rw [jordanSide_true, TauCeti.jordanInside_def]; exact hc₂ ⟨_, hm, rfl⟩)
    subst hside
    have hsplit : jordanSide C_D true \ range α₂ = jordanSide C_L true ∪ jordanSide C_R true := by
      simp only [jordanSide_true, TauCeti.jordanInside_def]
      exact h.inside_sdiff_range_eq_union_of_crosscut hc₂
    refine ⟨true, true, by simpa only [jordanSide_true, TauCeti.jordanInside_def] using
        h.disjoint_inside_of_crosscut hc₂, hsplit,
      (subset_union_left.trans hsplit.ge).trans sdiff_subset,
      (subset_union_right.trans hsplit.ge).trans sdiff_subset,
      (h.isJordanCurve_union_left.subset_jordanInside_or_jordanOutside
        (isPreconnected_Ioo.image α₃ α₃.continuous.continuousOn)
        h.disjoint_image_Ioo_right_union).resolve_left fun hc₃ ↦
          h.not_crosscut_left_right_and_left_mid ⟨hc₂, by rwa [TauCeti.jordanInside_def] at hc₃⟩,
      (h.symm₂₃.isJordanCurve_union_mid.subset_jordanInside_or_jordanOutside
        (isPreconnected_Ioo.image α₁ α₁.continuous.continuousOn)
        (by simpa only [C_R, union_comm] using h.disjoint_image_Ioo_left_union)).resolve_left
          fun hc₁ ↦ h.not_crosscut_left_right_and_mid_right
            ⟨hc₂, by rw [TauCeti.jordanInside_def] at hc₁; simpa only [C_R, union_comm] using hc₁⟩⟩
  · have hside : side_D = false := jordanSide_eq_of_mem (hcross ⟨_, hm, rfl⟩)
      ((hα₂_dich.resolve_left fun hc₂ ↦ h.not_crosscut_left_right_and_left_mid
        ⟨by rwa [TauCeti.jordanInside_def] at hc₂, hc₃⟩) ⟨_, hm, rfl⟩)
    subst hside
    obtain ⟨hdisj, hsplit, hα₁_out⟩ := theta_crosscut_split_outer h hc₃
    exact ⟨false, true, hdisj, hsplit, (subset_union_left.trans hsplit.ge).trans sdiff_subset,
      (subset_union_right.trans hsplit.ge).trans sdiff_subset,
      by simpa only [Bool.not_false, jordanSide_true, TauCeti.jordanInside_def] using hc₃, hα₁_out⟩
  · have hside : side_D = false := jordanSide_eq_of_mem (hcross ⟨_, hm, rfl⟩)
      ((hα₂_dich.resolve_left fun hc₂ ↦ h.not_crosscut_left_right_and_mid_right
        ⟨by rwa [TauCeti.jordanInside_def] at hc₂, hc₁⟩) ⟨_, hm, rfl⟩)
    subst hside
    have hc₁' : α₁ '' Ioo (0 : I) 1 ⊆ TauCeti.filledHull C_R \ C_R := by
      simpa only [C_R, union_comm] using hc₁
    obtain ⟨hdisj, hsplit, hα₃_out⟩ := theta_crosscut_split_outer h.symm₁₃ hc₁'
    have hsplit' : jordanSide C_D false \ range α₂ =
        jordanSide C_L true ∪ jordanSide C_R false := by
      simpa only [C_D, C_L, C_R, union_comm (range α₃) (range α₁),
        union_comm (jordanSide C_R false) (jordanSide C_L true)] using hsplit
    exact ⟨true, false, hdisj.symm, hsplit',
      (subset_union_left.trans hsplit'.ge).trans sdiff_subset,
      (subset_union_right.trans hsplit'.ge).trans sdiff_subset, hα₃_out,
      by simpa only [Bool.not_false, jordanSide_true, TauCeti.jordanInside_def] using hc₁'⟩

end JordanSides

/-! ### 2. Two-Path Cycles `CycleDecomp` and Trace-vs-Curve Separation -/

section CycleDecompSection

variable {V : Type u} {G : SimpleGraph V}

/-- A two-path cycle decomposition $D = [P_1, P_2]$ in `P.pGraph`: two nonempty vertex-disjoint
simple paths `p₁` and `p₂` whose endpoints are joined by edges `adj_s` and `adj_t`, with at least
one path nontrivial (`s₁ ≠ t₁ ∨ s₂ ≠ t₂`) so the resulting cycle is simple of length at least 3. -/
structure CycleDecomp (P : PlanarizedOnePlane G) where
  /-- Start vertex of the first path `p₁`. -/ s₁ : V ⊕ P.C
  /-- End vertex of the first path `p₁`. -/ t₁ : V ⊕ P.C
  /-- Start vertex of the second path `p₂`. -/ s₂ : V ⊕ P.C
  /-- End vertex of the second path `p₂`. -/ t₂ : V ⊕ P.C
  /-- First path `P₁` of the cycle decomposition. -/ p₁ : P.pGraph.Walk s₁ t₁
  /-- Second path `P₂` of the cycle decomposition. -/ p₂ : P.pGraph.Walk s₂ t₂
  hp₁ : p₁.IsPath
  hp₂ : p₂.IsPath
  disjoint : List.Disjoint p₁.support p₂.support
  adj_s : P.pGraph.Adj s₁ s₂
  adj_t : P.pGraph.Adj t₁ t₂
  ne_endpoints : s₁ ≠ t₁ ∨ s₂ ≠ t₂

namespace CycleDecomp

variable {P : PlanarizedOnePlane G}

/-- Vertex set of the first path `D.p₁`. -/
def p₁Verts (D : CycleDecomp P) : Set (V ⊕ P.C) := {x | x ∈ D.p₁.support}
theorem p₁Verts_def (D : CycleDecomp P) : D.p₁Verts = {x | x ∈ D.p₁.support} := rfl
@[simp, grind =] theorem mem_p₁Verts_iff (D : CycleDecomp P) {x} :
    x ∈ D.p₁Verts ↔ x ∈ D.p₁.support := Iff.rfl
/-- Vertex set of the second path `D.p₂`. -/
def p₂Verts (D : CycleDecomp P) : Set (V ⊕ P.C) := {x | x ∈ D.p₂.support}
theorem p₂Verts_def (D : CycleDecomp P) : D.p₂Verts = {x | x ∈ D.p₂.support} := rfl
@[simp, grind =] theorem mem_p₂Verts_iff (D : CycleDecomp P) {x} :
    x ∈ D.p₂Verts ↔ x ∈ D.p₂.support := Iff.rfl
/-- Combined vertex set of `D = [P₁, P₂]`. -/
def verts (D : CycleDecomp P) : Set (V ⊕ P.C) := {x | x ∈ D.p₁.support ∨ x ∈ D.p₂.support}
theorem verts_def (D : CycleDecomp P) :
    D.verts = {x | x ∈ D.p₁.support ∨ x ∈ D.p₂.support} := rfl
@[simp, grind =] theorem mem_verts_iff (D : CycleDecomp P) {x} :
    x ∈ D.verts ↔ x ∈ D.p₁.support ∨ x ∈ D.p₂.support := Iff.rfl
/-- `D.p₁Verts` and `D.p₂Verts` are disjoint. -/
theorem disjoint_p₁Verts_p₂Verts (D : CycleDecomp P) : Disjoint D.p₁Verts D.p₂Verts :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ D.disjoint hx₁ hx₂

/-- Symmetry swapping the two paths `P₁` and `P₂` of `D = [P₁, P₂]`. -/
def swap (D : CycleDecomp P) : CycleDecomp P where
  s₁ := D.s₂; t₁ := D.t₂; s₂ := D.s₁; t₂ := D.t₁
  p₁ := D.p₂; p₂ := D.p₁; hp₁ := D.hp₂; hp₂ := D.hp₁
  disjoint := D.disjoint.symm; adj_s := D.adj_s.symm; adj_t := D.adj_t.symm
  ne_endpoints := D.ne_endpoints.symm
@[simp] theorem swap_verts (D : CycleDecomp P) : D.swap.verts = D.verts := by
  ext x; simp [verts, swap, or_comm]

/-- The long path of `D` from `s₁` to `s₂` traversing `p₁`, `adj_t`, and `p₂.reverse`. -/
def longWalk (D : CycleDecomp P) : P.pGraph.Walk D.s₁ D.s₂ :=
  D.p₁.append (SimpleGraph.Walk.cons D.adj_t D.p₂.reverse)
private lemma support_append_cons {W : Type*} {H : SimpleGraph W} {u v w z : W}
    (p : H.Walk u v) (h : H.Adj v w) (q : H.Walk w z) :
    (p.append (.cons h q)).support = p.support ++ q.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [SimpleGraph.Walk.cons_append, ih]
/-- The support of `D.longWalk` is `D.p₁.support ++ D.p₂.reverse.support`. -/
theorem support_longWalk (D : CycleDecomp P) :
    D.longWalk.support = D.p₁.support ++ D.p₂.reverse.support :=
  support_append_cons D.p₁ D.adj_t D.p₂.reverse
/-- `D.longWalk` is a simple path in `P.pGraph`. -/
theorem longWalk_isPath (D : CycleDecomp P) : D.longWalk.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_longWalk, List.nodup_append]
  refine ⟨D.hp₁.support_nodup,
    (by rw [SimpleGraph.Walk.support_reverse, List.nodup_reverse]; exact D.hp₂.support_nodup),
    fun x hx₁ y hy₂ heq ↦ D.disjoint hx₁ (heq ▸ by rwa [SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hy₂)⟩

/-- The list of undirected edges of the cycle `D`. -/
def edges (D : CycleDecomp P) : List (Sym2 (V ⊕ P.C)) := s(D.s₁, D.s₂) :: D.longWalk.edges
/-- Explicit edge membership characterization for `D.edges`. -/
theorem mem_edges_iff (D : CycleDecomp P) {e : Sym2 (V ⊕ P.C)} :
    e ∈ D.edges ↔
      e = s(D.s₁, D.s₂) ∨ e ∈ D.p₁.edges ∨ e = s(D.t₁, D.t₂) ∨ e ∈ D.p₂.edges := by
  simp only [edges, longWalk, List.mem_cons, SimpleGraph.Walk.edges_append,
    SimpleGraph.Walk.edges_cons, List.mem_append, SimpleGraph.Walk.edges_reverse, List.mem_reverse]

/-- The edge `s(D.s₁, D.s₂)` does not occur in `D.longWalk.edges`. -/
theorem adj_s_notMem_longWalk_edges (D : CycleDecomp P) : s(D.s₁, D.s₂) ∉ D.longWalk.edges := by
  intro hmem
  simp only [longWalk, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
    List.mem_append, List.mem_cons, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem
  rcases hmem with h1 | h2 | h3
  · exact D.disjoint (D.p₁.snd_mem_support_of_mem_edges h1) D.p₂.start_mem_support
  · rcases Sym2.eq_iff.mp h2 with ⟨hs, ht⟩ | ⟨h1, _⟩
    · exact D.ne_endpoints.elim (fun h ↦ h hs) (fun h ↦ h ht)
    · exact D.disjoint D.p₁.start_mem_support (by rw [h1]; exact D.p₂.end_mem_support)
  · exact D.disjoint D.p₁.start_mem_support (D.p₂.fst_mem_support_of_mem_edges h3)

/-- Both endpoints of any edge in `D.edges` belong to `D.verts`. -/
theorem endpoints_mem_verts_of_mem_edges (D : CycleDecomp P) {a b : V ⊕ P.C}
    (hmem : s(a, b) ∈ D.edges) : a ∈ D.verts ∧ b ∈ D.verts := by
  rw [mem_edges_iff] at hmem
  rcases hmem with h | h | h | h
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨Or.inl D.p₁.start_mem_support, Or.inr D.p₂.start_mem_support⟩,
      ⟨Or.inr D.p₂.start_mem_support, Or.inl D.p₁.start_mem_support⟩]
  · exact ⟨Or.inl (D.p₁.fst_mem_support_of_mem_edges h),
      Or.inl (D.p₁.snd_mem_support_of_mem_edges h)⟩
  · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨Or.inl D.p₁.end_mem_support, Or.inr D.p₂.end_mem_support⟩,
      ⟨Or.inr D.p₂.end_mem_support, Or.inl D.p₁.end_mem_support⟩]
  · exact ⟨Or.inr (D.p₂.fst_mem_support_of_mem_edges h),
      Or.inr (D.p₂.snd_mem_support_of_mem_edges h)⟩

private lemma path_start_unique_edge {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) (hp : p.IsPath) (huv : u ≠ v) :
    ∃ a : W, H.Adj u a ∧ s(u, a) ∈ p.edges ∧ ∀ y, s(u, y) ∈ p.edges → y = a := by
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ h q =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    refine ⟨w, h, by simp, fun y hy ↦ ?_⟩
    rcases (by simpa using hy : s(u, y) = s(u, w) ∨ s(u, y) ∈ q.edges) with heq | hq
    · exact (Sym2.eq_iff.mp heq).elim (fun e ↦ e.2) (fun e ↦ (h.ne e.1).elim)
    · exact (hp.2 (q.fst_mem_support_of_mem_edges hq)).elim

private lemma path_internal_two_edges {W : Type*} {H : SimpleGraph W} {u v x : W}
    (p : H.Walk u v) (hp : p.IsPath) (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    ∃ a b : W, a ≠ b ∧ H.Adj x a ∧ H.Adj x b ∧ s(x, a) ∈ p.edges ∧ s(x, b) ∈ p.edges ∧
      ∀ y, s(x, y) ∈ p.edges → y = a ∨ y = b := by
  induction p with
  | nil => exact (hxu (by simpa using hx)).elim
  | @cons u w v h q ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hxq : x ∈ q.support := (by simpa using hx : x = u ∨ x ∈ q.support).resolve_left hxu
    by_cases hxw : x = w
    · subst hxw
      obtain ⟨b, hxb, hbe, huniq⟩ := path_start_unique_edge q hp.1 hxv
      refine ⟨u, b, fun heq ↦ hp.2 (heq ▸ q.snd_mem_support_of_mem_edges hbe), h.symm, hxb,
        by simp [Sym2.eq_swap], by simp [hbe], fun y hy ↦ ?_⟩
      rcases (by simpa using hy : s(x, y) = s(u, x) ∨ s(x, y) ∈ q.edges) with heq | hq
      · exact Or.inl ((Sym2.eq_iff.mp heq).elim (fun e ↦ (h.ne e.1.symm).elim) (fun e ↦ e.2))
      · exact Or.inr (huniq y hq)
    · obtain ⟨a, b, hab, hxa, hxb, hae, hbe, hall⟩ := ih hp.1 hxq hxw hxv
      refine ⟨a, b, hab, hxa, hxb, List.mem_cons_of_mem _ hae, List.mem_cons_of_mem _ hbe,
        fun y hy ↦ ?_⟩
      rcases (by simpa using hy : s(x, y) = s(u, w) ∨ s(x, y) ∈ q.edges) with heq | hq
      · exact (Sym2.eq_iff.mp heq).elim (fun e ↦ (hxu e.1).elim) (fun e ↦ (hxw e.1).elim)
      · exact hall y hq

/-- Every vertex of `D.verts` has exact degree 2 in `D.edges`. -/
theorem exists_two_adj_in_edges (D : CycleDecomp P) {x : V ⊕ P.C} (hx : x ∈ D.verts) :
    ∃ a b : V ⊕ P.C, a ≠ b ∧ P.pGraph.Adj x a ∧ P.pGraph.Adj x b ∧
      s(x, a) ∈ D.edges ∧ s(x, b) ∈ D.edges ∧ ∀ y, s(x, y) ∈ D.edges → y = a ∨ y = b := by
  have hxL : x ∈ D.longWalk.support := by
    rw [D.support_longWalk, List.mem_append, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact hx
  by_cases hxs₁ : x = D.s₁
  · subst hxs₁
    obtain ⟨b, hxb, hbe, huniq⟩ := path_start_unique_edge D.longWalk D.longWalk_isPath D.adj_s.ne
    refine ⟨D.s₂, b, fun heq ↦ D.adj_s_notMem_longWalk_edges (heq ▸ hbe), D.adj_s, hxb,
      List.mem_cons_self, List.mem_cons_of_mem _ hbe, fun y hy ↦ ?_⟩
    rcases (by simpa [edges] using hy : s(D.s₁, y) = s(D.s₁, D.s₂) ∨ s(D.s₁, y) ∈ D.longWalk.edges)
      with heq | hq
    · exact Or.inl ((Sym2.eq_iff.mp heq).elim (fun e ↦ e.2) (fun e ↦ (D.adj_s.ne e.1).elim))
    · exact Or.inr (huniq y hq)
  · by_cases hxs₂ : x = D.s₂
    · subst hxs₂
      obtain ⟨b, hxb, hbe, huniq⟩ :=
        path_start_unique_edge D.longWalk.reverse D.longWalk_isPath.reverse D.adj_s.ne.symm
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hbe
      refine ⟨D.s₁, b, fun heq ↦ D.adj_s_notMem_longWalk_edges (Sym2.eq_swap ▸ heq ▸ hbe),
        D.adj_s.symm, hxb, by simp [edges, Sym2.eq_swap], List.mem_cons_of_mem _ hbe, fun y hy ↦ ?_⟩
      rcases (by simpa [edges] using hy :
          s(D.s₂, y) = s(D.s₁, D.s₂) ∨ s(D.s₂, y) ∈ D.longWalk.edges) with heq | hq
      · exact Or.inl ((Sym2.eq_iff.mp heq).elim (fun e ↦ (D.adj_s.ne e.1.symm).elim) (fun e ↦ e.2))
      · exact Or.inr (huniq y (by rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse]))
    · obtain ⟨a, b, hab, hxa, hxb, hae, hbe, hall⟩ :=
        path_internal_two_edges D.longWalk D.longWalk_isPath hxL hxs₁ hxs₂
      refine ⟨a, b, hab, hxa, hxb, List.mem_cons_of_mem _ hae, List.mem_cons_of_mem _ hbe,
        fun y hy ↦ ?_⟩
      rcases (by simpa [edges] using hy : s(x, y) = s(D.s₁, D.s₂) ∨ s(x, y) ∈ D.longWalk.edges)
        with heq | hq
      · exact (Sym2.eq_iff.mp heq).elim (fun e ↦ (hxs₁ e.1).elim) (fun e ↦ (hxs₂ e.1).elim)
      · exact hall y hq

/-- Every vertex of `D.verts` is incident to some edge of `D.edges`. -/
theorem exists_edge_mem_of_mem_verts (D : CycleDecomp P) {x : V ⊕ P.C} (hx : x ∈ D.verts) :
    ∃ (y : V ⊕ P.C) (_ : P.pGraph.Adj x y), s(x, y) ∈ D.edges :=
  let ⟨y, _, _, hxy, _, he, _, _⟩ := D.exists_two_adj_in_edges hx; ⟨y, hxy, he⟩

/-- The topological Jordan curve in `ℂ` traced by the cycle `D = [P₁, P₂]`. -/
noncomputable def curve (D : CycleDecomp P) : Set ℂ :=
  range (P.γ D.adj_s) ∪ range (SimpleGraph.walkPath P.γ D.longWalk)

theorem curve_def (D : CycleDecomp P) :
    D.curve = range (P.γ D.adj_s) ∪ range (SimpleGraph.walkPath P.γ D.longWalk) := rfl

private lemma mem_range_walkPath_iff_edges {u v : V ⊕ P.C} (w : P.pGraph.Walk u v) {z : ℂ} :
    z ∈ range (SimpleGraph.walkPath P.γ w) ↔
      z = P.ν u ∨ ∃ (a b : V ⊕ P.C) (h : P.pGraph.Adj a b),
        s(a, b) ∈ w.edges ∧ z ∈ range (P.γ h) := by
  induction w with
  | nil => simp
  | cons h q ih =>
    cases q with
    | nil =>
      simp only [SimpleGraph.walkPath_cons_nil, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun hz ↦ Or.inr ⟨_, _, h, rfl, hz⟩, fun h' ↦ h'.elim (fun hz ↦ hz ▸
        (P.γ h).source_mem_range) fun ⟨_, _, _, heq, hz⟩ ↦ (Sym2.eq_iff.mp heq).elim
        (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact hz)
        (fun ⟨h1, h2⟩ ↦ by subst h1 h2; rwa [← P.isPlanar.range_symm h])⟩
    | cons _ _ =>
      rw [SimpleGraph.walkPath_cons_cons, _root_.Path.trans_range, mem_union, ih]
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
      refine ⟨by rintro (hz | rfl | ⟨a, b, hab, he, hz⟩); exacts
          [Or.inr ⟨_, _, h, Or.inl rfl, hz⟩,
            Or.inr ⟨_, _, h, Or.inl rfl, (P.γ h).target_mem_range⟩,
            Or.inr ⟨a, b, hab, Or.inr he, hz⟩],
        by rintro (rfl | ⟨a, b, hab, heq | he, hz⟩)
           · exact Or.inl (P.γ h).source_mem_range
           · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
             exacts [Or.inl hz, Or.inl (by rwa [← P.isPlanar.range_symm h])]
           · exact Or.inr (Or.inr ⟨a, b, hab, he, hz⟩)⟩

/-- Pointwise edge-trace characterization of `D.curve`. -/
theorem mem_curve_iff (D : CycleDecomp P) {z : ℂ} :
    z ∈ D.curve ↔
      ∃ (a b : V ⊕ P.C) (h : P.pGraph.Adj a b), s(a, b) ∈ D.edges ∧ z ∈ range (P.γ h) := by
  rw [curve_def, mem_union, mem_range_walkPath_iff_edges]; simp only [edges, List.mem_cons]
  exact ⟨by rintro (hz | rfl | ⟨a, b, hab, he, hz⟩); exacts [⟨_, _, D.adj_s, Or.inl rfl, hz⟩,
      ⟨_, _, D.adj_s, Or.inl rfl, (P.γ D.adj_s).source_mem_range⟩, ⟨a, b, hab, Or.inr he, hz⟩],
    by rintro ⟨a, b, hab, heq | he, hz⟩
       · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
         exacts [Or.inl hz, Or.inl (by rwa [← P.isPlanar.range_symm D.adj_s])]
       · exact Or.inr (Or.inr ⟨a, b, hab, he, hz⟩)⟩
/-- Swapping `P₁` and `P₂` leaves the underlying Jordan curve `D.curve` unchanged. -/
@[simp] theorem swap_curve (D : CycleDecomp P) : D.swap.curve = D.curve := by
  ext z; simp only [mem_curve_iff, mem_edges_iff, swap]
  have hiff : ∀ a b : V ⊕ P.C, (s(a, b) = s(D.s₂, D.s₁) ∨ s(a, b) ∈ D.p₂.edges ∨
      s(a, b) = s(D.t₂, D.t₁) ∨ s(a, b) ∈ D.p₁.edges) ↔ (s(a, b) = s(D.s₁, D.s₂) ∨
      s(a, b) ∈ D.p₁.edges ∨ s(a, b) = s(D.t₁, D.t₂) ∨ s(a, b) ∈ D.p₂.edges) := fun _ _ ↦ by
    rw [Sym2.eq_swap (a := D.s₂), Sym2.eq_swap (a := D.t₂)]; tauto
  exact ⟨fun ⟨a, b, h, hm, hz⟩ ↦ ⟨a, b, h, (hiff a b).mp hm, hz⟩,
    fun ⟨a, b, h, hm, hz⟩ ↦ ⟨a, b, h, (hiff a b).mpr hm, hz⟩⟩
/-- `D.curve` is a planar Jordan curve in `ℂ`. -/
theorem isJordanCurve (D : CycleDecomp P) : TauCeti.IsJordanCurve D.curve := by
  have hinj₁ := P.isPlanar.injective_arc D.adj_s
  have hinj₂ := P.isPlanar.injective_walkPath D.longWalk_isPath D.adj_s.ne
  refine TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair hinj₁ hinj₂
    (Subset.antisymm (fun z ⟨hz₁, hz₂⟩ ↦ by_contra fun hnot ↦ ?_) (by rintro _ (rfl | rfl); exacts
      [⟨(P.γ D.adj_s).source_mem_range, (SimpleGraph.walkPath P.γ D.longWalk).source_mem_range⟩,
        ⟨(P.γ D.adj_s).target_mem_range, (SimpleGraph.walkPath P.γ D.longWalk).target_mem_range⟩]))
  have h1 : z ∈ P.γ D.adj_s '' Ioo (0 : I) 1 :=
    (_root_.Path.range_sdiff_endpoints_eq_image_Ioo hinj₁) ▸ ⟨hz₁, hnot⟩
  have h2 : z ∈ SimpleGraph.walkPath P.γ D.longWalk '' Ioo (0 : I) 1 :=
    (_root_.Path.range_sdiff_endpoints_eq_image_Ioo hinj₂) ▸ ⟨hz₂, hnot⟩
  rw [P.isPlanar.mem_walkPath_image_Ioo_iff D.longWalk_isPath D.adj_s.ne] at h2
  rcases h2 with ⟨x, _, _, _, rfl⟩ | ⟨a, b, hab, he, hioo⟩
  · exact P.isPlanar.vertex_notMem_image_Ioo D.adj_s x h1
  · exact Set.disjoint_left.mp
      (P.isPlanar.disjoint_image_Ioo D.adj_s hab fun h ↦ D.adj_s_notMem_longWalk_edges (h ▸ he))
      h1 hioo
/-- A placed vertex `P.ν x` lies on `D.curve` iff `x ∈ D.verts`. -/
@[simp] theorem nu_mem_curve_iff (D : CycleDecomp P) {x : V ⊕ P.C} :
    P.ν x ∈ D.curve ↔ x ∈ D.verts :=
  ⟨fun hx ↦ let ⟨a, b, hab, he, hmem⟩ := D.mem_curve_iff.mp hx
      (by_contra fun hnot ↦ by
        push Not at hnot; exact P.isPlanar.vertex_notMem_range hab hnot.1 hnot.2 hmem :
        x = a ∨ x = b).elim
        (fun h ↦ h ▸ (D.endpoints_mem_verts_of_mem_edges he).1)
        (fun h ↦ h ▸ (D.endpoints_mem_verts_of_mem_edges he).2),
    fun hx ↦ let ⟨y, hxy, he⟩ := D.exists_edge_mem_of_mem_verts hx
      D.mem_curve_iff.mpr ⟨x, y, hxy, he, (P.γ hxy).source_mem_range⟩⟩
/-- Any edge not belonging to `D.edges` has its open interior disjoint from `D.curve`. -/
theorem disjoint_image_Ioo_curve_of_notMem_edges (D : CycleDecomp P) {x y : V ⊕ P.C}
    (h : P.pGraph.Adj x y) (hnot : s(x, y) ∉ D.edges) :
    Disjoint (P.γ h '' Ioo (0 : I) 1) D.curve := Set.disjoint_left.mpr fun _ hz1 hz2 ↦
  let ⟨_, _, hab, he, hz2'⟩ := D.mem_curve_iff.mp hz2
  Set.disjoint_left.mp
    (P.isPlanar.disjoint_image_Ioo_range_of_ne h hab fun heq ↦ hnot (heq ▸ he)) hz1 hz2'
/-- Any edge with both endpoints outside `D.verts` has its entire closed arc disjoint from
`D.curve`. -/
theorem disjoint_range_edge_curve (D : CycleDecomp P) {x y : V ⊕ P.C}
    (h : P.pGraph.Adj x y) (hx : x ∉ D.verts) (hy : y ∉ D.verts) :
    Disjoint (range (P.γ h)) D.curve := Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
  by_cases hzx : z = P.ν x
  · exact hx (D.nu_mem_curve_iff.mp (hzx ▸ hz2))
  · by_cases hzy : z = P.ν y
    · exact hy (D.nu_mem_curve_iff.mp (hzy ▸ hz2))
    · exact Set.disjoint_left.mp
        (D.disjoint_image_Ioo_curve_of_notMem_edges h fun he ↦
          hx (D.endpoints_mem_verts_of_mem_edges he).1)
        ((_root_.Path.range_sdiff_endpoints_eq_image_Ioo (P.isPlanar.injective_arc h)) ▸
          ⟨hz1, fun hmem ↦ hmem.elim hzx hzy⟩) hz2
/-- If `y ∉ D.verts` lies on `jordanSide D.curve side` and `h : P.pGraph.Adj x y`, then the
half-open arc `P.γ h '' Ioc 0 1` lies inside `jordanSide D.curve side`. -/
theorem image_Ioc_subset_jordanSide (D : CycleDecomp P) {x y : V ⊕ P.C}
    (h : P.pGraph.Adj x y) {side : Bool} (hy : P.ν y ∈ jordanSide D.curve side) :
    P.γ h '' Ioc (0 : I) 1 ⊆ jordanSide D.curve side := by
  have hnot : s(x, y) ∉ D.edges := fun he ↦ Set.disjoint_left.mp (disjoint_jordanSide_self _ side)
    hy (D.nu_mem_curve_iff.mpr (D.endpoints_mem_verts_of_mem_edges he).2)
  refine subset_jordanSide_of_mem D.isJordanCurve
    (isPreconnected_Ioc.image (P.γ h) (P.γ h).continuous.continuousOn) (by
      rintro _ ⟨t, ht, rfl⟩ hzD
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact Set.disjoint_left.mp (disjoint_jordanSide_self _ side) hy ((P.γ h).target ▸ hzD)
      · exact Set.disjoint_left.mp (D.disjoint_image_Ioo_curve_of_notMem_edges h hnot)
          ⟨t, ⟨ht.1, hlt⟩, rfl⟩ hzD)
    ⟨1, ⟨zero_lt_one, le_rfl⟩, (P.γ h).target⟩ hy
/-- Corollary of `image_Ioc_subset_jordanSide` for the open edge interior `Ioo 0 1`. -/
theorem image_Ioo_subset_jordanSide (D : CycleDecomp P) {x y : V ⊕ P.C}
    (h : P.pGraph.Adj x y) {side : Bool} (hy : P.ν y ∈ jordanSide D.curve side) :
    P.γ h '' Ioo (0 : I) 1 ⊆ jordanSide D.curve side :=
  (image_mono Ioo_subset_Ioc_self).trans (D.image_Ioc_subset_jordanSide h hy)

end CycleDecomp

/-- The topological curve in `ℂ` traced by a kite edge `e : KiteEdge P` inside `P.pGraph`. -/
noncomputable def kiteEdgeTrace (P : PlanarizedOnePlane G) : KiteEdge P → Set ℂ
  | .uncrossed _ _ h => range (P.γ h)
  | .crossedOne c => range (P.γ (P.adj_u₁ c)) ∪ range (P.γ (P.adj_v₁ c))
  | .crossedTwo c => range (P.γ (P.adj_u₂ c)) ∪ range (P.γ (P.adj_v₂ c))

/-- The topological trace `kiteEdgeTrace P e` of any kite edge is connected. -/
theorem isConnected_kiteEdgeTrace (P : PlanarizedOnePlane G) (e : KiteEdge P) :
    IsConnected (kiteEdgeTrace P e) := by
  cases e with
  | uncrossed _ _ h => exact isConnected_range (P.γ h).continuous
  | crossedOne c =>
    exact (isConnected_range (P.γ (P.adj_u₁ c)).continuous).union
      ⟨_, (P.γ (P.adj_u₁ c)).source_mem_range, (P.γ (P.adj_v₁ c)).source_mem_range⟩
      (isConnected_range (P.γ (P.adj_v₁ c)).continuous)
  | crossedTwo c =>
    exact (isConnected_range (P.γ (P.adj_u₂ c)).continuous).union
      ⟨_, (P.γ (P.adj_u₂ c)).source_mem_range, (P.γ (P.adj_v₂ c)).source_mem_range⟩
      (isConnected_range (P.γ (P.adj_v₂ c)).continuous)

/-- Every vertex in `e.traceVerts` has its placed point inside `kiteEdgeTrace P e`. -/
theorem mem_kiteEdgeTrace_of_mem_traceVerts (P : PlanarizedOnePlane G) (e : KiteEdge P)
    {x : V ⊕ P.C} (hx : x ∈ e.traceVerts) : P.ν x ∈ kiteEdgeTrace P e := by
  cases e with
  | uncrossed u v h =>
    rcases (by simpa using hx : x = .inl u ∨ x = .inl v) with rfl | rfl
    exacts [(P.γ h).source_mem_range, (P.γ h).target_mem_range]
  | crossedOne c =>
    rcases (by simpa using hx : x = .inl (P.quad c).u₁ ∨ x = .inr c ∨ x = .inl (P.quad c).v₁) with
      rfl | rfl | rfl
    exacts [Or.inl (P.γ (P.adj_u₁ c)).target_mem_range, Or.inl (P.γ (P.adj_u₁ c)).source_mem_range,
      Or.inr (P.γ (P.adj_v₁ c)).target_mem_range]
  | crossedTwo c =>
    rcases (by simpa using hx : x = .inl (P.quad c).u₂ ∨ x = .inr c ∨ x = .inl (P.quad c).v₂) with
      rfl | rfl | rfl
    exacts [Or.inl (P.γ (P.adj_u₂ c)).target_mem_range, Or.inl (P.γ (P.adj_u₂ c)).source_mem_range,
      Or.inr (P.γ (P.adj_v₂ c)).target_mem_range]

/-- First endpoint of `e` lies in `kiteEdgeTrace P e`. -/
theorem fst_mem_kiteEdgeTrace (P : PlanarizedOnePlane G) (e : KiteEdge P) :
    P.ν (.inl e.fst) ∈ kiteEdgeTrace P e :=
  mem_kiteEdgeTrace_of_mem_traceVerts P e e.inl_fst_mem_traceVerts
/-- Second endpoint of `e` lies in `kiteEdgeTrace P e`. -/
theorem snd_mem_kiteEdgeTrace (P : PlanarizedOnePlane G) (e : KiteEdge P) :
    P.ν (.inl e.snd) ∈ kiteEdgeTrace P e :=
  mem_kiteEdgeTrace_of_mem_traceVerts P e e.inl_snd_mem_traceVerts

namespace CycleDecomp

variable {P : PlanarizedOnePlane G}

/-- **Trace-vs-Curve Separation**: any kite edge `e` whose trace vertices avoid `D.verts` has its
topological curve `kiteEdgeTrace P e` completely disjoint from `D.curve`. -/
theorem edge_disjoint_curve (D : CycleDecomp P) {e : KiteEdge P}
    (hdisj : Disjoint e.traceVerts D.verts) : Disjoint (kiteEdgeTrace P e) D.curve := by
  have hd := Set.disjoint_left.mp hdisj
  cases e with
  | uncrossed _ _ h => exact D.disjoint_range_edge_curve h (hd (by simp)) (hd (by simp))
  | crossedOne c =>
    exact (D.disjoint_range_edge_curve (P.adj_u₁ c) (hd (by simp)) (hd (by simp))).union_left
      (D.disjoint_range_edge_curve (P.adj_v₁ c) (hd (by simp)) (hd (by simp)))
  | crossedTwo c =>
    exact (D.disjoint_range_edge_curve (P.adj_u₂ c) (hd (by simp)) (hd (by simp))).union_left
      (D.disjoint_range_edge_curve (P.adj_v₂ c) (hd (by simp)) (hd (by simp)))

/-- The side (`true` for inside, `false` for outside) of `D.curve` containing `r : V`. -/
noncomputable def robberSide (D : CycleDecomp P) (r : V) : Bool := by
  classical exact decide (P.ν (.inl r) ∈ TauCeti.jordanInside D.curve)

/-- If `.inl r ∉ D.verts`, then `P.ν (.inl r)` belongs to `jordanSide D.curve (D.robberSide r)`. -/
theorem mem_jordanSide_robberSide (D : CycleDecomp P) {r : V} (hr : .inl r ∉ D.verts) :
    P.ν (.inl r) ∈ jordanSide D.curve (D.robberSide r) := by
  classical
  have hrC : P.ν (.inl r) ∈ D.curveᶜ := fun h ↦ hr (D.nu_mem_curve_iff.mp h)
  rw [← TauCeti.jordanInside_union_jordanOutside] at hrC
  by_cases hin : P.ν (.inl r) ∈ TauCeti.jordanInside D.curve
  · simp [robberSide, hin]
  · simp only [robberSide, hin, decide_false, jordanSide_false]; exact hrC.resolve_left hin

/-- Uniqueness of `D.robberSide r`: any side containing `P.ν (.inl r)` equals `D.robberSide r`. -/
theorem eq_robberSide_of_mem (D : CycleDecomp P) {r : V} {side : Bool}
    (hr : P.ν (.inl r) ∈ jordanSide D.curve side) : side = D.robberSide r :=
  jordanSide_eq_of_mem hr (D.mem_jordanSide_robberSide fun h ↦
    Set.disjoint_left.mp (disjoint_jordanSide_self D.curve side) hr (D.nu_mem_curve_iff.mpr h))

/-- **Robber Territory Confinement**: if `.inl r ∉ D.verts`, then `D.robberSide r` is the unique
side of `D.curve` containing every vertex of `robberTerritoryVerts P D.verts r`, every kite edge
trace in `robberTerritoryEdges P D.verts r`, and the open interior of every half-edge joining
`D.verts` to `robberTerritoryVerts P D.verts r`. -/
theorem robberTerritory_subset_jordanSide (D : CycleDecomp P) {r : V} (hr : .inl r ∉ D.verts) :
    (∀ v ∈ robberTerritoryVerts P D.verts r, P.ν (.inl v) ∈ jordanSide D.curve (D.robberSide r)) ∧
    (∀ e ∈ robberTerritoryEdges P D.verts r,
      kiteEdgeTrace P e ⊆ jordanSide D.curve (D.robberSide r)) ∧
    (∀ (x : V ⊕ P.C) (v : V), x ∈ D.verts → v ∈ robberTerritoryVerts P D.verts r →
      ∀ h : P.pGraph.Adj x (.inl v),
        P.γ h '' Ioo (0 : I) 1 ⊆ jordanSide D.curve (D.robberSide r)) := by
  have hverts : ∀ v ∈ robberTerritoryVerts P D.verts r,
      P.ν (.inl v) ∈ jordanSide D.curve (D.robberSide r) := fun v ⟨w⟩ ↦ by
    have hstep : ∀ {a b : V} (w : (robberAmbientGraph P D.verts).Walk a b),
        P.ν (.inl a) ∈ jordanSide D.curve (D.robberSide r) →
        P.ν (.inl b) ∈ jordanSide D.curve (D.robberSide r) := fun w ↦ by
      induction w with
      | nil => exact id
      | @cons _ _ _ hadj _ ih =>
        intro ha; refine ih ?_; obtain ⟨e, he, hp⟩ := hadj
        have hsub := (D.edge_disjoint_curve he).subset_compl_right
        have hconn := (isConnected_kiteEdgeTrace P e).isPreconnected
        rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact subset_jordanSide_of_mem D.isJordanCurve hconn hsub
            (h1 ▸ fst_mem_kiteEdgeTrace P e) ha (h2 ▸ snd_mem_kiteEdgeTrace P e)
        · exact subset_jordanSide_of_mem D.isJordanCurve hconn hsub
            (h2 ▸ snd_mem_kiteEdgeTrace P e) ha (h1 ▸ fst_mem_kiteEdgeTrace P e)
    exact hstep w (D.mem_jordanSide_robberSide hr)
  exact ⟨hverts, fun e he ↦ subset_jordanSide_of_mem D.isJordanCurve
      (isConnected_kiteEdgeTrace P e).isPreconnected (D.edge_disjoint_curve he.1).subset_compl_right
      (fst_mem_kiteEdgeTrace P e) (hverts e.fst he.2.1),
    fun _ v _ hv h ↦ D.image_Ioo_subset_jordanSide h (hverts v hv)⟩

end CycleDecomp

/-! ### 2b. Local Transverse Separation at Dummy Vertices on a Cycle -/

section DummyLocalSeparation

variable {P : PlanarizedOnePlane G}

private lemma trans_injective_of_inter_eq_singleton {X : Type*} [TopologicalSpace X]
    {x y z : X} {γ₁ : _root_.Path x y} {γ₂ : _root_.Path y z}
    (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂) (hinter : range γ₁ ∩ range γ₂ = {y}) :
    Injective (γ₁.trans γ₂) := by
  have hcross {a b : I} (h : γ₁ a = γ₂ b) : (a : ℝ) = 1 ∧ (b : ℝ) = 0 :=
    have hm : γ₁ a = y := mem_singleton_iff.mp (hinter.subset ⟨mem_range_self _, ⟨_, h.symm⟩⟩)
    ⟨congrArg Subtype.val (hγ₁ (hm.trans γ₁.target.symm)),
      congrArg Subtype.val (hγ₂ ((h.symm.trans hm).trans γ₂.source.symm))⟩
  intro s t hst; rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · exact Subtype.ext (by linarith [congrArg Subtype.val (hγ₁ hst)])
  · obtain ⟨h1, h2⟩ := hcross hst; exact Subtype.ext (by linarith)
  · obtain ⟨h1, h2⟩ := hcross hst.symm; exact Subtype.ext (by linarith)
  · exact Subtype.ext (by linarith [congrArg Subtype.val (hγ₂ hst)])

private lemma not_same_jordanSide_of_curveSeparates_sphere {C : Set ℂ}
    (hC : TauCeti.IsJordanCurve C) {c₀ : ℂ} {ε : ℝ} (hε : 0 < ε) (hc₀ : c₀ ∈ C)
    {p_a p_b p_w p_z : ℂ} {α_in : _root_.Path p_a p_b}
    (hα_inj : Injective α_in) (hα_ioo : α_in '' Ioo (0 : I) 1 ⊆ Metric.ball c₀ ε)
    (hα_sub : range α_in ⊆ C) (hC_ball : C ∩ Metric.ball c₀ ε ⊆ range α_in)
    (hsep : TauCeti.CurveSeparates (Metric.sphere c₀ ε) p_a p_b p_w p_z)
    (side : Bool) (hw : p_w ∈ jordanSide C side) (hz : p_z ∈ jordanSide C side) : False := by
  set S := Metric.sphere c₀ ε; set B := Metric.ball c₀ ε
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp (TauCeti.isJordanCurve_sphere c₀ hε)
  set z_a := e ⟨p_a, hsep.mem_first⟩; set z_b := e ⟨p_b, hsep.mem_second⟩
  have hzab : z_a ≠ z_b := fun h ↦ hsep.ne_left (congrArg Subtype.val (e.injective h))
  let g := TauCeti.jordanParam e; have hg_inj := TauCeti.jordanParam_injective e
  have hgc := TauCeti.continuous_jordanParam e
  let γ₁ : _root_.Path p_a p_b := ((Circle.path z_a z_b).map hgc).cast
    (TauCeti.jordanParam_apply_apply e hsep.mem_first).symm
    (TauCeti.jordanParam_apply_apply e hsep.mem_second).symm
  let γ₃ : _root_.Path p_a p_b := (((Circle.path z_b z_a).symm).map hgc).cast
    (TauCeti.jordanParam_apply_apply e hsep.mem_first).symm
    (TauCeti.jordanParam_apply_apply e hsep.mem_second).symm
  have hγ₁_inj : Injective γ₁ := hg_inj.comp (Circle.path_injective_of_ne hzab)
  have hγ₃_inj : Injective γ₃ :=
    hg_inj.comp ((_root_.Path.injective_symm_iff _).mpr (Circle.path_injective_of_ne hzab.symm))
  have hr₁ : range γ₁ = g '' range (Circle.path z_a z_b) := by rw [← range_comp]; rfl
  have hr₃ : range γ₃ = g '' range (Circle.path z_b z_a) := by
    change range (g ∘ (Circle.path z_b z_a).symm) = _; rw [range_comp, _root_.Path.symm_range]
  have hr_union : range γ₁ ∪ range γ₃ = S := by
    rw [hr₁, hr₃, ← image_union, Circle.range_path_union_range_path hzab, image_univ,
      TauCeti.range_jordanParam]
  have hinter_in (γ : _root_.Path p_a p_b) (hγS : range γ ⊆ S) :
      range γ ∩ range α_in = {p_a, p_b} :=
    Subset.antisymm (fun x ⟨hxγ, hxα⟩ ↦ by_contra fun hnot ↦ (Metric.mem_ball.mp <| hα_ioo <|
        (_root_.Path.range_sdiff_endpoints_eq_image_Ioo hα_inj) ▸ ⟨hxα, hnot⟩).ne
        (Metric.mem_sphere.mp (hγS hxγ)))
      (by rintro _ (rfl | rfl); exacts [⟨γ.source_mem_range, α_in.source_mem_range⟩,
        ⟨γ.target_mem_range, α_in.target_mem_range⟩])
  have htriad : TauCeti.IsThetaTriad γ₁ α_in γ₃ := TauCeti.isThetaTriad_iff.mpr
    ⟨hγ₁_inj, hα_inj, hγ₃_inj, hinter_in γ₁ (hr_union ▸ subset_union_left),
      (inter_comm _ _).trans (hinter_in γ₃ (hr_union ▸ subset_union_right)), by
        rw [hr₁, hr₃, ← image_inter hg_inj, Circle.range_path_inter_range_path hzab, image_pair]
        dsimp only [g, z_a, z_b]
        rw [TauCeti.jordanParam_apply_apply, TauCeti.jordanParam_apply_apply]⟩
  set Ω₁ := TauCeti.jordanInside (range γ₁ ∪ range α_in)
  set Ω₃ := TauCeti.jordanInside (range γ₃ ∪ range α_in)
  have hsplit : B \ range α_in = Ω₁ ∪ Ω₃ := by
    dsimp only [B, Ω₁, Ω₃]
    have hsEq : Metric.sphere c₀ ε = range γ₁ ∪ range γ₃ := hr_union.symm
    rw [← TauCeti.jordanInside_sphere c₀ hε.le, hsEq,
      TauCeti.jordanInside_def, TauCeti.jordanInside_def, TauCeti.jordanInside_def]
    exact htriad.inside_sdiff_range_eq_union_of_crosscut (by
      rw [hr_union, ← TauCeti.jordanInside_def, TauCeti.jordanInside_sphere c₀ hε.le]; exact hα_ioo)
  have hS_part : S \ {p_a, p_b} = γ₁ '' Ioo (0 : I) 1 ∪ γ₃ '' Ioo (0 : I) 1 := by
    rw [← hr_union, union_sdiff_distrib, _root_.Path.range_sdiff_endpoints_eq_image_Ioo hγ₁_inj,
      _root_.Path.range_sdiff_endpoints_eq_image_Ioo hγ₃_inj]
  have hnot_both (γ : _root_.Path p_a p_b) (hγ_sub : γ '' Ioo (0 : I) 1 ⊆ S \ {p_a, p_b})
      (hwγ : p_w ∈ γ '' Ioo (0 : I) 1) (hzγ : p_z ∈ γ '' Ioo (0 : I) 1) : False :=
    hsep.connectedComponentIn_ne (connectedComponentIn_eq <|
      (isPreconnected_Ioo.image γ γ.continuous.continuousOn).subset_connectedComponentIn
        hwγ hγ_sub hzγ)
  have hw_or : p_w ∈ γ₁ '' Ioo (0 : I) 1 ∪ γ₃ '' Ioo (0 : I) 1 :=
    hS_part ▸ ⟨hsep.mem_third, hsep.notMem_pair_left⟩
  have hz_or : p_z ∈ γ₁ '' Ioo (0 : I) 1 ∪ γ₃ '' Ioo (0 : I) 1 :=
    hS_part ▸ ⟨hsep.mem_fourth, hsep.notMem_pair_right⟩
  have hmeet : ∀ (J : Set ℂ) (hJ : TauCeti.IsJordanCurve J) (Ω : Set ℂ),
      Ω = TauCeti.jordanInside J → Ω ⊆ Cᶜ → (∃ q ∈ J, q ∈ jordanSide C side) →
      Ω ⊆ jordanSide C side := by
    rintro J hJ _ rfl hΩC ⟨q, hqJ, hqS⟩
    obtain ⟨x, hxS, hxΩ⟩ := mem_closure_iff.mp
      (show q ∈ frontier (TauCeti.jordanInside J) by rwa [hJ.frontier_jordanInside]).1
      (jordanSide C side) (isOpen_jordanSide hC side) hqS
    exact subset_jordanSide_of_mem hC hJ.isConnected_jordanInside.isPreconnected hΩC hxΩ hxS
  have hΩ₁_side : Ω₁ ⊆ jordanSide C side := hmeet _ htriad.isJordanCurve_union_left Ω₁ rfl
    (fun x hx hxC ↦ (hsplit.ge (Or.inl hx)).2 (hC_ball ⟨hxC, (hsplit.ge (Or.inl hx)).1⟩))
    (hw_or.elim (fun hw1 ↦ ⟨p_w, Or.inl (image_subset_range _ _ hw1), hw⟩) fun hw3 ↦
      hz_or.elim (fun hz1 ↦ ⟨p_z, Or.inl (image_subset_range _ _ hz1), hz⟩)
        fun hz3 ↦ (hnot_both γ₃ (hS_part ▸ subset_union_right) hw3 hz3).elim)
  have hΩ₃_side : Ω₃ ⊆ jordanSide C side := hmeet _ htriad.symm₂₃.isJordanCurve_union_mid Ω₃ rfl
    (fun x hx hxC ↦ (hsplit.ge (Or.inr hx)).2 (hC_ball ⟨hxC, (hsplit.ge (Or.inr hx)).1⟩))
    (hw_or.elim (fun hw1 ↦ hz_or.elim (fun hz1 ↦
        (hnot_both γ₁ (hS_part ▸ subset_union_left) hw1 hz1).elim)
      fun hz3 ↦ ⟨p_z, Or.inl (image_subset_range _ _ hz3), hz⟩)
      fun hw3 ↦ ⟨p_w, Or.inl (image_subset_range _ _ hw3), hw⟩)
  obtain ⟨y, hyB, hyNot⟩ := mem_closure_iff.mp
    (show c₀ ∈ frontier (jordanSide C (!side)) by rwa [frontier_jordanSide hC (!side)]).1
    B Metric.isOpen_ball (Metric.mem_ball_self hε)
  exact Set.disjoint_left.mp (disjoint_jordanSide_not C side) ((union_subset hΩ₁_side hΩ₃_side)
    (hsplit ▸ ⟨hyB, fun hyα ↦ Set.disjoint_left.mp (disjoint_jordanSide_self C (!side))
      hyNot (hα_sub hyα)⟩)) hyNot

private lemma dummy_curveSeparates_iff_isOpposite {c : P.C} {ε : ℝ} (hε : 0 < ε)
    (p : ∀ x : V, x ∈ (P.quad c).endpoints → ℂ)
    (hsep0 : TauCeti.CurveSeparates (Metric.sphere (P.ν (.inr c)) ε)
      (p (P.quad c).u₁ (P.quad c).u₁_mem_endpoints) (p (P.quad c).v₁ (P.quad c).v₁_mem_endpoints)
      (p (P.quad c).u₂ (P.quad c).u₂_mem_endpoints) (p (P.quad c).v₂ (P.quad c).v₂_mem_endpoints))
    {a b x₁ x₂ : V} (ha : a ∈ (P.quad c).endpoints) (hb : b ∈ (P.quad c).endpoints)
    (hx₁ : x₁ ∈ (P.quad c).endpoints) (hx₂ : x₂ ∈ (P.quad c).endpoints)
    (hab : a ≠ b) (hax₁ : a ≠ x₁) (hax₂ : a ≠ x₂)
    (hbx₁ : b ≠ x₁) (hbx₂ : b ≠ x₂) (hx₁₂ : x₁ ≠ x₂) :
    TauCeti.CurveSeparates (Metric.sphere (P.ν (.inr c)) ε)
      (p a ha) (p b hb) (p x₁ hx₁) (p x₂ hx₂) ↔ (P.quad c).IsOpposite x₁ x₂ := by
  have hS := TauCeti.isJordanCurve_sphere (P.ν (.inr c)) hε
  have hnot := hS.not_curveSeparates_of_curveSeparates hsep0
  have hL := TauCeti.curveSeparates_swap_left (Metric.sphere (P.ν (.inr c)) ε)
  have hR := TauCeti.curveSeparates_swap_right (Metric.sphere (P.ν (.inr c)) ε)
  have hp {w₁ w₂ w₃ w₄ : ℂ} (h : TauCeti.CurveSeparates (Metric.sphere (P.ν (.inr c)) ε)
      w₁ w₂ w₃ w₄) :=
    And.intro h (And.intro ((hL _ _ _ _).mpr h) (And.intro ((hR _ _ _ _).mpr h)
      ((hL _ _ _ _).mpr ((hR _ _ _ _).mpr h))))
  have h1 := hp hsep0; have h2 := hp (hS.curveSeparates_comm.mp hsep0)
  rw [CrossingQuad.mem_endpoints_iff] at ha hb hx₁ hx₂
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hx₁ with rfl | rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl | rfl <;>
    try (first | exact (hab rfl).elim | exact (hax₁ rfl).elim | exact (hax₂ rfl).elim |
      exact (hbx₁ rfl).elim | exact (hbx₂ rfl).elim | exact (hx₁₂ rfl).elim)
  all_goals simp only [CrossingQuad.isOpposite_iff, and_true, or_true, and_false, or_false,
    iff_true, iff_false, (P.quad c).ne_u₁_v₁, (P.quad c).ne_u₁_u₂, (P.quad c).ne_u₁_v₂,
    (P.quad c).ne_v₁_u₂, (P.quad c).ne_v₁_v₂, (P.quad c).ne_u₂_v₂, (P.quad c).ne_u₁_v₁.symm,
    (P.quad c).ne_u₁_u₂.symm, (P.quad c).ne_u₁_v₂.symm, (P.quad c).ne_v₁_u₂.symm,
    (P.quad c).ne_v₁_v₂.symm, (P.quad c).ne_u₂_v₂.symm]
  all_goals first
    | tauto
    | intro h; have := hp h; have := hp (hS.curveSeparates_comm.mp h); tauto

private lemma dummy_local_ball_data (D : CycleDecomp P) {c : P.C} (hc : .inr c ∈ D.verts) :
    ∃ (ε : ℝ) (a b : V) (ha : a ∈ (P.quad c).endpoints) (hb : b ∈ (P.quad c).endpoints)
      (tOf : ∀ x : V, x ∈ (P.quad c).endpoints → I),
      0 < ε ∧ a ≠ b ∧ s(.inr c, .inl a) ∈ D.edges ∧ s(.inr c, .inl b) ∈ D.edges ∧
      (∀ x (hx : x ∈ (P.quad c).endpoints),
        ExitsBallAt (P.ν (.inr c)) ε (P.γ ((P.dummy_adj_iff c x).mpr hx)) (tOf x hx)) ∧
      let pOf : ∀ x : V, x ∈ (P.quad c).endpoints → ℂ :=
        fun x hx ↦ P.γ ((P.dummy_adj_iff c x).mpr hx) (tOf x hx)
      TauCeti.CurveSeparates (Metric.sphere (P.ν (.inr c)) ε)
        (pOf (P.quad c).u₁ (P.quad c).u₁_mem_endpoints)
        (pOf (P.quad c).v₁ (P.quad c).v₁_mem_endpoints)
        (pOf (P.quad c).u₂ (P.quad c).u₂_mem_endpoints)
        (pOf (P.quad c).v₂ (P.quad c).v₂_mem_endpoints) ∧
      D.curve ∩ Metric.sphere (P.ν (.inr c)) ε = {pOf a ha, pOf b hb} ∧
      ∃ α_in : _root_.Path (pOf a ha) (pOf b hb),
        Injective α_in ∧ α_in '' Ioo (0 : I) 1 ⊆ Metric.ball (P.ν (.inr c)) ε ∧
        range α_in ⊆ D.curve ∧ D.curve ∩ Metric.ball (P.ν (.inr c)) ε ⊆ range α_in := by
  classical
  obtain ⟨ya, yb, hyab, hca, hcb, haE, hbE, hall⟩ := D.exists_two_adj_in_edges hc
  rcases ya with a | ca; swap; · exact (P.no_dummy_dummy c ca hca).elim
  rcases yb with b | cb; swap; · exact (P.no_dummy_dummy c cb hcb).elim
  have hab : a ≠ b := fun h ↦ hyab (congrArg Sum.inl h)
  have ha := (P.dummy_adj_iff c a).mp hca; have hb := (P.dummy_adj_iff c b).mp hcb
  obtain ⟨ε, tu₁, tv₁, tu₂, tv₂, hε, -, hdisjE, hexu₁, hexv₁, hexu₂, hexv₂, hsep0⟩ :=
    P.transverse_at c
  let tOf : ∀ x : V, x ∈ (P.quad c).endpoints → I := fun x _ ↦
    if x = (P.quad c).u₁ then tu₁ else if x = (P.quad c).v₁ then tv₁
    else if x = (P.quad c).u₂ then tu₂ else tv₂
  have htOf_ex : ∀ x (hx : x ∈ (P.quad c).endpoints),
      ExitsBallAt (P.ν (.inr c)) ε (P.γ ((P.dummy_adj_iff c x).mpr hx)) (tOf x hx) := by
    intro x hx; rw [CrossingQuad.mem_endpoints_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simpa [tOf] using hexu₁
    · simpa [tOf, (P.quad c).ne_u₁_v₁.symm] using hexv₁
    · simpa [tOf, (P.quad c).ne_u₁_u₂.symm, (P.quad c).ne_v₁_u₂.symm] using hexu₂
    · simpa [tOf, (P.quad c).ne_u₁_v₂.symm, (P.quad c).ne_v₁_v₂.symm,
        (P.quad c).ne_u₂_v₂.symm] using hexv₂
  let pOf : ∀ x : V, x ∈ (P.quad c).endpoints → ℂ :=
    fun x hx ↦ P.γ ((P.dummy_adj_iff c x).mpr hx) (tOf x hx)
  have hD_cb : ∀ z ∈ D.curve, z ∈ Metric.closedBall (P.ν (.inr c)) ε →
      z ∈ range (P.γ hca) ∨ z ∈ range (P.γ hcb) := by
    intro z hzD hzCB; obtain ⟨x, y, hxy, he, hzxy⟩ := D.mem_curve_iff.mp hzD
    by_cases hxc : x = .inr c
    · subst hxc; rcases hall y he with rfl | rfl; exacts [Or.inl hzxy, Or.inr hzxy]
    · by_cases hyc : y = .inr c
      · subst hyc; have hz' : z ∈ range (P.γ hxy.symm) := by rwa [P.isPlanar.range_symm hxy]
        rcases hall x (Sym2.eq_swap ▸ he) with rfl | rfl; exacts [Or.inl hz', Or.inr hz']
      · exact (Set.disjoint_left.mp (hdisjE hxy hxc hyc) hzxy hzCB).elim
  let γa := ((P.γ hca).subpath (tOf a ha) 0).cast rfl (P.γ hca).source.symm
  let γb := ((P.γ hcb).subpath 0 (tOf b hb)).cast (P.γ hcb).source.symm rfl
  let α_in : _root_.Path (pOf a ha) (pOf b hb) := γa.trans γb
  have hγa_rng : range γa = P.γ hca '' Icc 0 (tOf a ha) :=
    _root_.Path.range_subpath_of_ge (P.γ hca) (tOf a ha) 0 (htOf_ex a ha).1.1.le
  have hγb_rng : range γb = P.γ hcb '' Icc 0 (tOf b hb) :=
    _root_.Path.range_subpath_of_le (P.γ hcb) 0 (tOf b hb) (htOf_ex b hb).1.1.le
  have hα_inj : Injective α_in := trans_injective_of_inter_eq_singleton
    ((_root_.Path.injective_subpath_iff (P.isPlanar.injective_arc hca) _ _).mpr
      (htOf_ex a ha).1.1.ne')
    ((_root_.Path.injective_subpath_iff (P.isPlanar.injective_arc hcb) _ _).mpr
      (htOf_ex b hb).1.1.ne)
    (Subset.antisymm (fun z ⟨hza, hzb⟩ ↦ by
        have hs := P.isPlanar.range_inter_eq_singleton hca.symm hcb hyab
        rw [P.isPlanar.range_symm hca] at hs
        exact hs ▸ ⟨image_subset_range _ _ (hγa_rng ▸ hza), image_subset_range _ _ (hγb_rng ▸ hzb)⟩)
      (by rintro _ rfl; exact ⟨γa.target_mem_range, γb.source_mem_range⟩))
  refine ⟨ε, a, b, ha, hb, tOf, hε, hab, haE, hbE, htOf_ex,
    by simpa [pOf, tOf, (P.quad c).ne_u₁_v₁.symm, (P.quad c).ne_u₁_u₂.symm,
        (P.quad c).ne_v₁_u₂.symm, (P.quad c).ne_u₁_v₂.symm, (P.quad c).ne_v₁_v₂.symm,
        (P.quad c).ne_u₂_v₂.symm] using hsep0,
    Subset.antisymm (fun z ⟨hzD, hzS⟩ ↦
      (hD_cb z hzD (Metric.sphere_subset_closedBall hzS)).elim
        (fun ⟨t, ht⟩ ↦ Or.inl (by rw [← ht, ((htOf_ex a ha).mem_sphere_iff t).mp (ht ▸ hzS)]))
        (fun ⟨t, ht⟩ ↦ Or.inr (mem_singleton_iff.mpr
          (by rw [← ht, ((htOf_ex b hb).mem_sphere_iff t).mp (ht ▸ hzS)]))))
      (by rintro _ (rfl | rfl); exacts
        [⟨D.mem_curve_iff.mpr ⟨_, _, hca, haE, mem_range_self _⟩, (htOf_ex a ha).2.1⟩,
          ⟨D.mem_curve_iff.mpr ⟨_, _, hcb, hbE, mem_range_self _⟩, (htOf_ex b hb).2.1⟩]),
    α_in, hα_inj, ?_, ?_, ?_⟩
  · rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα_inj, _root_.Path.trans_range,
      hγa_rng, hγb_rng]
    rintro z ⟨⟨t, ⟨_, htle⟩, rfl⟩ | ⟨t, ⟨_, htle⟩, rfl⟩, hnot⟩
    · exact (eq_or_lt_of_le htle).elim (fun h ↦ (hnot (Or.inl (h ▸ rfl))).elim)
        ((htOf_ex a ha).2.2.1 t)
    · exact (eq_or_lt_of_le htle).elim (fun h ↦ (hnot (Or.inr (h ▸ rfl))).elim)
        ((htOf_ex b hb).2.2.1 t)
  · rw [_root_.Path.trans_range, hγa_rng, hγb_rng]
    exact union_subset
      (fun _ hz ↦ D.mem_curve_iff.mpr ⟨_, _, hca, haE, image_subset_range _ _ hz⟩)
      (fun _ hz ↦ D.mem_curve_iff.mpr ⟨_, _, hcb, hbE, image_subset_range _ _ hz⟩)
  · intro z ⟨hzD, hzB⟩; rw [_root_.Path.trans_range, hγa_rng, hγb_rng]
    rcases hD_cb z hzD (Metric.ball_subset_closedBall hzB) with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Or.inl ⟨t, ⟨unitInterval.nonneg t, ((htOf_ex a ha).mem_ball_iff t).mp hzB |>.le⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨unitInterval.nonneg t, ((htOf_ex b hb).mem_ball_iff t).mp hzB |>.le⟩, rfl⟩

/-- **1-Planarity Same-Side Separation (`claim: G-vertices of P_3 are guarded`)**: if `w, z : V`
both lie strictly on the same side `jordanSide D.curve side_D` of a cycle `D`, then no kite edge
joining `w` and `z` can intersect `D.verts` (even at a dummy crossing vertex of `D`). -/
theorem claim_G_verts_P3_no_cross_D (D : CycleDecomp P) (side_D : Bool) {w z : V}
    (hw : P.ν (.inl w) ∈ jordanSide D.curve side_D)
    (hz : P.ν (.inl z) ∈ jordanSide D.curve side_D)
    {e : KiteEdge P} (he : e.edgePair = s(w, z)) : Disjoint e.traceVerts D.verts := by
  refine Set.disjoint_left.mpr fun x hxe hxD ↦ ?_
  have hwD : .inl w ∉ D.verts := fun h ↦
    Set.disjoint_left.mp (disjoint_jordanSide_self D.curve side_D) hw (D.nu_mem_curve_iff.mpr h)
  have hzD : .inl z ∉ D.verts := fun h ↦
    Set.disjoint_left.mp (disjoint_jordanSide_self D.curve side_D) hz (D.nu_mem_curve_iff.mpr h)
  cases x with
  | inl y =>
    have hy' := (e.mem_traceVerts_inl_iff y).mp hxe
    have hy : y = w ∨ y = z := (Sym2.eq_iff.mp he).elim
      (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hy') (fun ⟨h1, h2⟩ ↦ (h1 ▸ h2 ▸ hy').symm)
    exact hy.elim (fun h ↦ hwD (h ▸ hxD)) (fun h ↦ hzD (h ▸ hxD))
  | inr c =>
    have hcross := (e.mem_traceVerts_inr_iff c).mp hxe
    have hopp : (P.quad c).IsOpposite w z := by
      cases e with
      | uncrossed => simp at hcross
      | crossedOne c' =>
        simp only [KiteEdge.crossing?_crossedOne, Option.some.injEq] at hcross; subst hcross
        exact ((P.quad c').isOpposite_iff_mk_eq w z).mpr (Or.inl he.symm)
      | crossedTwo c' =>
        simp only [KiteEdge.crossing?_crossedTwo, Option.some.injEq] at hcross; subst hcross
        exact ((P.quad c').isOpposite_iff_mk_eq w z).mpr (Or.inr he.symm)
    obtain ⟨ε, a, b, ha, hb, tOf, hε, hab, haE, hbE, htOf_ex, hsep0, -,
      α_in, hα_inj, hα_ioo, hα_sub, hC_ball⟩ := dummy_local_ball_data D hxD
    have haD := (D.endpoints_mem_verts_of_mem_edges haE).2
    have hbD := (D.endpoints_mem_verts_of_mem_edges hbE).2
    exact not_same_jordanSide_of_curveSeparates_sphere D.isJordanCurve hε
      (D.nu_mem_curve_iff.mpr hxD) hα_inj hα_ioo hα_sub hC_ball
      ((dummy_curveSeparates_iff_isOpposite hε
        (fun x hx ↦ P.γ ((P.dummy_adj_iff c x).mpr hx) (tOf x hx)) hsep0 ha hb
        hopp.left_mem_endpoints hopp.right_mem_endpoints hab (fun h ↦ hwD (h ▸ haD))
        (fun h ↦ hzD (h ▸ haD)) (fun h ↦ hwD (h ▸ hbD)) (fun h ↦ hzD (h ▸ hbD)) hopp.ne).mpr hopp)
      side_D
      (D.image_Ioo_subset_jordanSide ((P.dummy_adj_iff c w).mpr hopp.left_mem_endpoints) hw
        ⟨_, (htOf_ex w hopp.left_mem_endpoints).1, rfl⟩)
      (D.image_Ioo_subset_jordanSide ((P.dummy_adj_iff c z).mpr hopp.right_mem_endpoints) hz
        ⟨_, (htOf_ex z hopp.right_mem_endpoints).1, rfl⟩)

/-- **Opposite-Endpoint Separation Criterion at a Dummy Vertex**: if `.inr c ∈ D.verts` has two
incident half-edges `h₁, h₂` whose open interiors lie on opposite sides `(!side)` and `side` of
`D.curve`, then their original endpoints `x₁` and `x₂` must be opposite in `P.quad c`. -/
theorem CycleDecomp.dummy_isOpposite_of_edges_opposite_sides (D : CycleDecomp P) {c : P.C}
    (hc : .inr c ∈ D.verts) {x₁ x₂ : V}
    (h₁ : P.pGraph.Adj (.inr c) (.inl x₁)) (h₂ : P.pGraph.Adj (.inr c) (.inl x₂)) {side : Bool}
    (hs₁ : P.γ h₁ '' Ioo (0 : I) 1 ⊆ jordanSide D.curve (!side))
    (hs₂ : P.γ h₂ '' Ioo (0 : I) 1 ⊆ jordanSide D.curve side) : (P.quad c).IsOpposite x₁ x₂ := by
  obtain ⟨ε, a, b, ha, hb, tOf, hε, hab, haE, hbE, htOf_ex, hsep0, hD_sph, -, -, -, -, -⟩ :=
    dummy_local_ball_data D hc
  have hx₁ := (P.dummy_adj_iff c x₁).mp h₁; have hx₂ := (P.dummy_adj_iff c x₂).mp h₂
  let pOf : ∀ x : V, x ∈ (P.quad c).endpoints → ℂ :=
    fun x hx ↦ P.γ ((P.dummy_adj_iff c x).mpr hx) (tOf x hx)
  have hp₁ : pOf x₁ hx₁ ∈ jordanSide D.curve (!side) := hs₁ ⟨_, (htOf_ex x₁ hx₁).1, rfl⟩
  have hp₂ : pOf x₂ hx₂ ∈ jordanSide D.curve side := hs₂ ⟨_, (htOf_ex x₂ hx₂).1, rfl⟩
  have hp_notD (z : ℂ) {b' : Bool} (hz : z ∈ jordanSide D.curve b') : z ∉ D.curve :=
    Set.disjoint_left.mp (disjoint_jordanSide_self D.curve b') hz
  have hpa_D : pOf a ha ∈ D.curve :=
    D.mem_curve_iff.mpr ⟨_, _, (P.dummy_adj_iff c a).mpr ha, haE, mem_range_self _⟩
  have hpb_D : pOf b hb ∈ D.curve :=
    D.mem_curve_iff.mpr ⟨_, _, (P.dummy_adj_iff c b).mpr hb, hbE, mem_range_self _⟩
  have hp₁_not : pOf x₁ hx₁ ∉ ({pOf a ha, pOf b hb} : Set ℂ) := by
    rintro (h | h) <;> exact hp_notD _ hp₁ (h ▸ ‹_›)
  have hp₂_not : pOf x₂ hx₂ ∉ ({pOf a ha, pOf b hb} : Set ℂ) := by
    rintro (h | h) <;> exact hp_notD _ hp₂ (h ▸ ‹_›)
  have hsep : TauCeti.CurveSeparates (Metric.sphere (P.ν (.inr c)) ε)
      (pOf a ha) (pOf b hb) (pOf x₁ hx₁) (pOf x₂ hx₂) := by
    refine TauCeti.curveSeparates_iff.mpr ⟨(htOf_ex a ha).2.1, (htOf_ex b hb).2.1,
      (htOf_ex x₁ hx₁).2.1, (htOf_ex x₂ hx₂).2.1, fun heq ↦ Set.disjoint_left.mp
        (P.isPlanar.disjoint_image_Ioo ((P.dummy_adj_iff c a).mpr ha) ((P.dummy_adj_iff c b).mpr hb)
          (fun hs ↦ (Sym2.eq_iff.mp hs).elim (fun h ↦ hab (Sum.inl.inj h.2))
            (fun h ↦ by cases h.1)))
        ⟨_, (htOf_ex a ha).1, rfl⟩ ⟨_, (htOf_ex b hb).1, heq.symm⟩, hp₁_not, hp₂_not, fun heq ↦ ?_⟩
    have hsub := subset_jordanSide_of_mem D.isJordanCurve
      (S := connectedComponentIn (Metric.sphere (P.ν (.inr c)) ε \ {pOf a ha, pOf b hb})
        (pOf x₁ hx₁))
      isPreconnected_connectedComponentIn
      (fun _ hz hzD ↦ (connectedComponentIn_subset _ _ hz).2
        (hD_sph ▸ ⟨hzD, (connectedComponentIn_subset _ _ hz).1⟩))
      (mem_connectedComponentIn ⟨(htOf_ex x₁ hx₁).2.1, hp₁_not⟩) hp₁
    exact Set.disjoint_left.mp (disjoint_jordanSide_not D.curve side) hp₂
      (hsub (heq ▸ mem_connectedComponentIn ⟨(htOf_ex x₂ hx₂).2.1, hp₂_not⟩))
  exact (dummy_curveSeparates_iff_isOpposite hε pOf hsep0 ha hb hx₁ hx₂ hab
    (fun h ↦ hp_notD _ hp₁ (by subst h; exact hpa_D))
    (fun h ↦ hp_notD _ hp₂ (by subst h; exact hpa_D))
    (fun h ↦ hp_notD _ hp₁ (by subst h; exact hpb_D))
    (fun h ↦ hp_notD _ hp₂ (by subst h; exact hpb_D))
    (fun h ↦ Set.disjoint_left.mp (disjoint_jordanSide_not D.curve side) hp₂
      (by subst h; exact hp₁))).mp hsep

end DummyLocalSeparation

end CycleDecompSection

/-! ### 3. Crosscut Splitting of `D = [P₁, P₂]` by `P₃` and 1-Planarity Separation -/

section CycleCrosscutSection

variable {V : Type u} {G : SimpleGraph V} {P : PlanarizedOnePlane G}

private lemma isPath_append_iff {W : Type*} {H : SimpleGraph W} {s u t : W}
    (a : H.Walk s u) (q : H.Walk u t) :
    (a.append q).IsPath ↔ a.IsPath ∧ q.IsPath ∧ ∀ x ∈ a.support, x ∈ q.support → x = u := by
  induction a with
  | nil => simp
  | @cons s w u h a' ih =>
    simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_isPath_iff, ih,
      SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.mem_support_append_iff]
    refine ⟨fun ⟨⟨ha', hq, hi⟩, hnot⟩ ↦ ⟨⟨ha', fun hs ↦ hnot (Or.inl hs)⟩, hq, fun x hx hxq ↦
        hx.elim (fun h ↦ (hnot (Or.inr (h ▸ hxq))).elim) (fun hx' ↦ hi x hx' hxq)⟩,
      fun ⟨⟨ha', hsnot⟩, hq, hi⟩ ↦ ⟨⟨ha', hq, fun x hx hxq ↦ hi x (Or.inr hx) hxq⟩,
        fun hm ↦ hm.elim hsnot fun hsq ↦ hsnot (hi s (Or.inl rfl) hsq ▸ a'.end_mem_support)⟩⟩

private lemma mem_range_walkPath_iff_of_ne {u v : V ⊕ P.C} (w : P.pGraph.Walk u v) (huv : u ≠ v)
    {z : ℂ} : z ∈ range (SimpleGraph.walkPath P.γ w) ↔
      ∃ (a b : V ⊕ P.C) (h : P.pGraph.Adj a b), s(a, b) ∈ w.edges ∧ z ∈ range (P.γ h) := by
  rw [CycleDecomp.mem_range_walkPath_iff_edges]
  refine ⟨fun h ↦ h.elim (fun hz ↦ ?_) id, Or.inr⟩
  cases w with
  | nil => exact (huv rfl).elim
  | cons h' _ => exact ⟨_, _, h', List.mem_cons_self, hz ▸ (P.γ h').source_mem_range⟩

private lemma range_walkPath_union_eq_curve {u v : V ⊕ P.C} (huv : u ≠ v)
    (w₁ w₂ : P.pGraph.Walk u v) (D' : CycleDecomp P)
    (hedges : ∀ e, e ∈ w₁.edges ∨ e ∈ w₂.edges ↔ e ∈ D'.edges) :
    range (SimpleGraph.walkPath P.γ w₁) ∪ range (SimpleGraph.walkPath P.γ w₂) = D'.curve := by
  ext z
  simp only [mem_union, mem_range_walkPath_iff_of_ne w₁ huv, mem_range_walkPath_iff_of_ne w₂ huv,
    D'.mem_curve_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨a, b, hab, hm, hz⟩ ↦ ⟨a, b, hab, (hedges _).mp (Or.inl hm), hz⟩)
      (fun ⟨a, b, hab, hm, hz⟩ ↦ ⟨a, b, hab, (hedges _).mp (Or.inr hm), hz⟩),
    fun ⟨a, b, hab, hm, hz⟩ ↦ ((hedges _).mpr hm).elim
      (fun h1 ↦ Or.inl ⟨a, b, hab, h1, hz⟩) (fun h2 ↦ Or.inr ⟨a, b, hab, h2, hz⟩)⟩

private lemma range_walkPath_inter_eq_pair {u v : V ⊕ P.C} (huv : u ≠ v)
    {w₁ w₂ : P.pGraph.Walk u v} (hw₁ : w₁.IsPath) (hw₂ : w₂.IsPath)
    (hverts : ∀ x ∈ w₁.support, x ∈ w₂.support → x = u ∨ x = v)
    (hedges : List.Disjoint w₁.edges w₂.edges) :
    range (SimpleGraph.walkPath P.γ w₁) ∩ range (SimpleGraph.walkPath P.γ w₂) = {P.ν u, P.ν v} := by
  have hi₁ := P.isPlanar.injective_walkPath hw₁ huv
  have hi₂ := P.isPlanar.injective_walkPath hw₂ huv
  refine Subset.antisymm (fun z ⟨hz₁, hz₂⟩ ↦ by_contra fun hnot ↦ ?_) (by
    rintro _ (rfl | rfl); exacts
      [⟨(SimpleGraph.walkPath P.γ w₁).source_mem_range,
        (SimpleGraph.walkPath P.γ w₂).source_mem_range⟩,
      ⟨(SimpleGraph.walkPath P.γ w₁).target_mem_range,
        (SimpleGraph.walkPath P.γ w₂).target_mem_range⟩])
  have h1 : z ∈ SimpleGraph.walkPath P.γ w₁ '' Ioo (0 : I) 1 :=
    (_root_.Path.range_sdiff_endpoints_eq_image_Ioo hi₁) ▸ ⟨hz₁, hnot⟩
  have h2 : z ∈ SimpleGraph.walkPath P.γ w₂ '' Ioo (0 : I) 1 :=
    (_root_.Path.range_sdiff_endpoints_eq_image_Ioo hi₂) ▸ ⟨hz₂, hnot⟩
  rw [P.isPlanar.mem_walkPath_image_Ioo_iff hw₁ huv] at h1
  rw [P.isPlanar.mem_walkPath_image_Ioo_iff hw₂ huv] at h2
  rcases h1 with ⟨x, hx1, hxu, hxv, rfl⟩ | ⟨a₁, b₁, hab₁, he₁, hioo₁⟩
  · rcases h2 with ⟨y, hy2, _, _, hxy⟩ | ⟨a₂, b₂, hab₂, _, hioo₂⟩
    · exact (hverts x hx1 (P.isPlanar.injective_vertex hxy ▸ hy2)).elim hxu hxv
    · exact P.isPlanar.vertex_notMem_image_Ioo hab₂ x hioo₂
  · rcases h2 with ⟨y, _, _, _, rfl⟩ | ⟨a₂, b₂, hab₂, he₂, hioo₂⟩
    · exact P.isPlanar.vertex_notMem_image_Ioo hab₁ y hioo₁
    · exact Set.disjoint_left.mp
        (P.isPlanar.disjoint_image_Ioo hab₁ hab₂ fun heq ↦ hedges he₁ (heq ▸ he₂)) hioo₁ hioo₂

/-- A crosscut `(P₁⁻, P₃)` of a two-path cycle `D = [P₁, P₂]`: two distinct vertices `u, v`
splitting `D.p₁` as `p₁_pre ++ p₁_mid ++ p₁_post`, together with a nonempty simple path
`p₃ : Walk w_u w_v` disjoint from `D.verts` attached by edges `u ~ w_u` and `v ~ w_v`. -/
structure CycleCrosscut (D : CycleDecomp P) where
  /-- First splitting vertex on `D.p₁`. -/ u : V ⊕ P.C
  /-- Second splitting vertex on `D.p₁`. -/ v : V ⊕ P.C
  huv : u ≠ v
  /-- Prefix subpath of `D.p₁` from `D.s₁` to `u`. -/ p₁_pre : P.pGraph.Walk D.s₁ u
  /-- Middle subpath `P₁⁻` of `D.p₁` from `u` to `v`. -/ p₁_mid : P.pGraph.Walk u v
  /-- Suffix subpath of `D.p₁` from `v` to `D.t₁`. -/ p₁_post : P.pGraph.Walk v D.t₁
  hp₁_eq : D.p₁ = p₁_pre.append (p₁_mid.append p₁_post)
  /-- First endpoint of `p₃` (adjacent to `u`). -/ w_u : V ⊕ P.C
  /-- Second endpoint of `p₃` (adjacent to `v`). -/ w_v : V ⊕ P.C
  /-- Interior crosscut path `P₃` disjoint from `D`. -/ p₃ : P.pGraph.Walk w_u w_v
  hp₃ : p₃.IsPath
  hdisj₃ : ∀ x ∈ p₃.support, x ∉ D.verts
  h_u : P.pGraph.Adj u w_u
  h_v : P.pGraph.Adj v w_v

namespace CycleCrosscut

variable {D : CycleDecomp P}

private lemma decomp_isPath (X : CycleCrosscut D) :
    X.p₁_pre.IsPath ∧ X.p₁_mid.IsPath ∧ X.p₁_post.IsPath ∧
    (∀ x ∈ X.p₁_pre.support, x ∈ X.p₁_mid.support → x = X.u) ∧
    (∀ x ∈ X.p₁_mid.support, x ∈ X.p₁_post.support → x = X.v) ∧
    List.Disjoint X.p₁_pre.support X.p₁_post.support := by
  have h1 := (isPath_append_iff X.p₁_pre (X.p₁_mid.append X.p₁_post)).mp (X.hp₁_eq ▸ D.hp₁)
  have h2 := (isPath_append_iff X.p₁_mid X.p₁_post).mp h1.2.1
  refine ⟨h1.1, h2.1, h2.2.1, fun x hxp hxm ↦ h1.2.2 x hxp
      (by rw [SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl hxm),
    h2.2.2, fun x hxp hxq ↦ X.huv (h2.2.2 X.u X.p₁_mid.start_mem_support
      (h1.2.2 x hxp (by rw [SimpleGraph.Walk.mem_support_append_iff]; exact Or.inr hxq) ▸ hxq))⟩

lemma p₁_pre_isPath (X : CycleCrosscut D) : X.p₁_pre.IsPath := X.decomp_isPath.1
lemma p₁_mid_isPath (X : CycleCrosscut D) : X.p₁_mid.IsPath := X.decomp_isPath.2.1
lemma p₁_post_isPath (X : CycleCrosscut D) : X.p₁_post.IsPath := X.decomp_isPath.2.2.1
lemma mem_p₁_support_of_pre (X : CycleCrosscut D) {x} (hx : x ∈ X.p₁_pre.support) :
    x ∈ D.p₁.support := by rw [X.hp₁_eq, SimpleGraph.Walk.mem_support_append_iff]; exact Or.inl hx
lemma mem_p₁_support_of_mid (X : CycleCrosscut D) {x} (hx : x ∈ X.p₁_mid.support) :
    x ∈ D.p₁.support := by
  rw [X.hp₁_eq, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inr (Or.inl hx)
lemma mem_p₁_support_of_post (X : CycleCrosscut D) {x} (hx : x ∈ X.p₁_post.support) :
    x ∈ D.p₁.support := by
  rw [X.hp₁_eq, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inr (Or.inr hx)

/-- The crosscut walk from `u` to `v` via `u - w_u - p₃ - w_v - v`. -/
def crosscutWalk (X : CycleCrosscut D) : P.pGraph.Walk X.u X.v :=
  SimpleGraph.Walk.cons X.h_u (X.p₃.append (SimpleGraph.Walk.cons X.h_v.symm .nil))
lemma support_crosscutWalk (X : CycleCrosscut D) :
    X.crosscutWalk.support = X.u :: (X.p₃.support ++ [X.v]) := by
  rw [crosscutWalk, SimpleGraph.Walk.support_cons, CycleDecomp.support_append_cons,
    SimpleGraph.Walk.support_nil]
private lemma mem_crosscutWalk_support_iff (X : CycleCrosscut D) {x} :
    x ∈ X.crosscutWalk.support ↔ x = X.u ∨ x ∈ X.p₃.support ∨ x = X.v := by
  simp only [support_crosscutWalk, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
lemma crosscutWalk_isPath (X : CycleCrosscut D) : X.crosscutWalk.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_crosscutWalk, List.nodup_cons, List.nodup_append]
  have huD : X.u ∈ D.verts := Or.inl (X.mem_p₁_support_of_mid X.p₁_mid.start_mem_support)
  have hvD : X.v ∈ D.verts := Or.inl (X.mem_p₁_support_of_mid X.p₁_mid.end_mem_support)
  exact ⟨fun hm ↦ (List.mem_append.mp hm).elim (fun h3 ↦ X.hdisj₃ X.u h3 huD)
      (fun hv ↦ X.huv (List.mem_singleton.mp hv)), X.hp₃.support_nodup, List.nodup_singleton _,
    fun x hx y hy heq ↦ X.hdisj₃ x hx (heq.trans (List.mem_singleton.mp hy) ▸ hvD)⟩

/-- The rerouted path `P₃⁺ := p₁_pre ++ crosscutWalk ++ p₁_post` from `D.s₁` to `D.t₁`. -/
def p₃_plus (X : CycleCrosscut D) : P.pGraph.Walk D.s₁ D.t₁ :=
  X.p₁_pre.append (X.crosscutWalk.append X.p₁_post)
lemma mem_p₃_plus_support_iff (X : CycleCrosscut D) {x} :
    x ∈ X.p₃_plus.support ↔ x ∈ X.p₁_pre.support ∨ x ∈ X.p₃.support ∨ x ∈ X.p₁_post.support := by
  simp only [p₃_plus, SimpleGraph.Walk.mem_support_append_iff, mem_crosscutWalk_support_iff]
  exact ⟨by rintro (h | (rfl | h3 | rfl) | h); exacts [Or.inl h, Or.inl X.p₁_pre.end_mem_support,
      Or.inr (Or.inl h3), Or.inr (Or.inr X.p₁_post.start_mem_support), Or.inr (Or.inr h)],
    by rintro (h | h | h); exacts [Or.inl h,
      Or.inr (Or.inl (Or.inr (Or.inl h))), Or.inr (Or.inr h)]⟩
lemma p₃_plus_isPath (X : CycleCrosscut D) : X.p₃_plus.IsPath := by
  have hd := X.decomp_isPath
  refine (isPath_append_iff X.p₁_pre (X.crosscutWalk.append X.p₁_post)).mpr ⟨hd.1,
    (isPath_append_iff X.crosscutWalk X.p₁_post).mpr ⟨X.crosscutWalk_isPath, hd.2.2.1,
      fun x hxc hxp ↦ by
        rcases X.mem_crosscutWalk_support_iff.mp hxc with rfl | h3 | rfl
        exacts [(hd.2.2.2.2.2 X.p₁_pre.end_mem_support hxp).elim,
          (X.hdisj₃ x h3 (Or.inl (X.mem_p₁_support_of_post hxp))).elim, rfl]⟩,
    fun x hxp hxq ↦ by
      rw [SimpleGraph.Walk.mem_support_append_iff, mem_crosscutWalk_support_iff] at hxq
      rcases hxq with (rfl | h3 | rfl) | hpost
      exacts [rfl, (X.hdisj₃ x h3 (Or.inl (X.mem_p₁_support_of_pre hxp))).elim,
        (hd.2.2.2.2.2 hxp X.p₁_post.start_mem_support).elim, (hd.2.2.2.2.2 hxp hpost).elim]⟩

/-- The left sub-cycle `D_L = [P₁⁻, P₃]`. -/
def D_L (X : CycleCrosscut D) : CycleDecomp P where
  s₁ := X.u; t₁ := X.v; s₂ := X.w_u; t₂ := X.w_v
  p₁ := X.p₁_mid; p₂ := X.p₃; hp₁ := X.p₁_mid_isPath; hp₂ := X.hp₃
  disjoint := fun x hx₁ hx₃ ↦ X.hdisj₃ x hx₃ (Or.inl (X.mem_p₁_support_of_mid hx₁))
  adj_s := X.h_u; adj_t := X.h_v; ne_endpoints := Or.inl X.huv
/-- The right sub-cycle `D_R = [P₃⁺, P₂]`. -/
def D_R (X : CycleCrosscut D) : CycleDecomp P where
  s₁ := D.s₁; t₁ := D.t₁; s₂ := D.s₂; t₂ := D.t₂
  p₁ := X.p₃_plus; p₂ := D.p₂; hp₁ := X.p₃_plus_isPath; hp₂ := D.hp₂
  disjoint := fun x hx₁ hx₂ ↦ by
    rcases X.mem_p₃_plus_support_iff.mp hx₁ with h | h | h
    exacts [D.disjoint (X.mem_p₁_support_of_pre h) hx₂, X.hdisj₃ x h (Or.inr hx₂),
      D.disjoint (X.mem_p₁_support_of_post h) hx₂]
  adj_s := D.adj_s; adj_t := D.adj_t; ne_endpoints := D.ne_endpoints

/-- The outer arc of `D` from `u` to `v` via `p₁_pre.reverse`, `D.p₂`, and `p₁_post.reverse`. -/
def outerWalk (X : CycleCrosscut D) : P.pGraph.Walk X.u X.v :=
  X.p₁_pre.reverse.append (.cons D.adj_s (D.p₂.append (.cons D.adj_t.symm X.p₁_post.reverse)))
lemma support_outerWalk (X : CycleCrosscut D) :
    X.outerWalk.support =
      X.p₁_pre.reverse.support ++ D.p₂.support ++ X.p₁_post.reverse.support := by
  rw [outerWalk, CycleDecomp.support_append_cons, CycleDecomp.support_append_cons,
    List.append_assoc]
private lemma mem_outerWalk_support_iff (X : CycleCrosscut D) {x} :
    x ∈ X.outerWalk.support ↔
      (x ∈ X.p₁_pre.support ∨ x ∈ D.p₂.support) ∨ x ∈ X.p₁_post.support := by
  simp only [support_outerWalk, List.mem_append, SimpleGraph.Walk.support_reverse, List.mem_reverse]
lemma outerWalk_isPath (X : CycleCrosscut D) : X.outerWalk.IsPath := by
  have hd := X.decomp_isPath
  rw [SimpleGraph.Walk.isPath_def, support_outerWalk, List.nodup_append, List.nodup_append]
  refine ⟨⟨by rw [SimpleGraph.Walk.support_reverse, List.nodup_reverse]; exact hd.1.support_nodup,
      D.hp₂.support_nodup, fun x hx y hy heq ↦ D.disjoint (X.mem_p₁_support_of_pre <| by
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx) (heq ▸ hy)⟩,
    by rw [SimpleGraph.Walk.support_reverse, List.nodup_reverse]; exact hd.2.2.1.support_nodup,
    fun x hx y hy heq ↦ by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
      rcases List.mem_append.mp hx with hpre | hp₂
      · exact hd.2.2.2.2.2 (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hpre)
          (heq ▸ hy)
      · exact D.disjoint (X.mem_p₁_support_of_post hy) (heq ▸ hp₂)⟩

/-- The topological arc of `p₁_mid` in `ℂ`. -/
noncomputable def midPath (X : CycleCrosscut D) : _root_.Path (P.ν X.u) (P.ν X.v) :=
  SimpleGraph.walkPath P.γ X.p₁_mid
/-- The topological arc of `crosscutWalk` (`u ~ P₃ ~ v`) in `ℂ`. -/
noncomputable def crosscutPath (X : CycleCrosscut D) : _root_.Path (P.ν X.u) (P.ν X.v) :=
  SimpleGraph.walkPath P.γ X.crosscutWalk
/-- The topological arc of `outerWalk` (`D \ p₁_mid`) in `ℂ`. -/
noncomputable def outerPath (X : CycleCrosscut D) : _root_.Path (P.ν X.u) (P.ν X.v) :=
  SimpleGraph.walkPath P.γ X.outerWalk

/-- `(midPath, crosscutPath, outerPath)` forms a planar theta triad. -/
theorem isThetaTriad (X : CycleCrosscut D) :
    TauCeti.IsThetaTriad X.midPath X.crosscutPath X.outerPath := by
  have hd := X.decomp_isPath
  have houterD {x} (hx : x ∈ X.outerWalk.support) : x ∈ D.verts := by
    rcases X.mem_outerWalk_support_iff.mp hx with (h | h) | h
    exacts [Or.inl (X.mem_p₁_support_of_pre h), Or.inr h, Or.inl (X.mem_p₁_support_of_post h)]
  have hc_notD : ∀ e ∈ X.crosscutWalk.edges, ∃ x ∈ e, x ∉ D.verts := fun e he ↦ by
    simp only [crosscutWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    rcases he with rfl | h3 | rfl
    · exact ⟨X.w_u, Sym2.mem_mk_right _ _, X.hdisj₃ _ X.p₃.start_mem_support⟩
    · exact Sym2.ind (fun a _ h3 ↦ ⟨a, Sym2.mem_mk_left _ _,
        X.hdisj₃ _ (X.p₃.fst_mem_support_of_mem_edges h3)⟩) e h3
    · exact ⟨X.w_v, Sym2.mem_mk_left _ _, X.hdisj₃ _ X.p₃.end_mem_support⟩
  refine TauCeti.isThetaTriad_iff.mpr ⟨P.isPlanar.injective_walkPath X.p₁_mid_isPath X.huv,
    P.isPlanar.injective_walkPath X.crosscutWalk_isPath X.huv,
    P.isPlanar.injective_walkPath X.outerWalk_isPath X.huv,
    range_walkPath_inter_eq_pair X.huv X.p₁_mid_isPath X.crosscutWalk_isPath
      (fun x hxm hxc ↦ by
        rcases X.mem_crosscutWalk_support_iff.mp hxc with rfl | h3 | rfl
        exacts [Or.inl rfl, (X.hdisj₃ x h3 (Or.inl (X.mem_p₁_support_of_mid hxm))).elim,
          Or.inr rfl])
      (fun e hm hc ↦ let ⟨_, hxe, hxD⟩ := hc_notD e hc
        hxD (Or.inl (X.mem_p₁_support_of_mid (X.p₁_mid.mem_support_of_mem_edges hm hxe)))),
    range_walkPath_inter_eq_pair X.huv X.crosscutWalk_isPath X.outerWalk_isPath
      (fun x hxc hxo ↦ by
        rcases X.mem_crosscutWalk_support_iff.mp hxc with rfl | h3 | rfl
        exacts [Or.inl rfl, (X.hdisj₃ x h3 (houterD hxo)).elim, Or.inr rfl])
      (fun e hc ho ↦ let ⟨_, hxe, hxD⟩ := hc_notD e hc
        hxD (houterD (X.outerWalk.mem_support_of_mem_edges ho hxe))),
    range_walkPath_inter_eq_pair X.huv X.p₁_mid_isPath X.outerWalk_isPath
      (fun x hxm hxo ↦ by
        rcases X.mem_outerWalk_support_iff.mp hxo with (hp | hp2) | hq
        exacts [Or.inl (hd.2.2.2.1 x hp hxm), (D.disjoint (X.mem_p₁_support_of_mid hxm) hp2).elim,
          Or.inr (hd.2.2.2.2.1 x hxm hq)])
      (fun e hm ho ↦ by
        have hnd := D.hp₁.edges_nodup
        rw [X.hp₁_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append,
          List.nodup_append, List.nodup_append] at hnd
        simp only [outerWalk, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
          SimpleGraph.Walk.edges_reverse, List.mem_append, List.mem_cons, List.mem_reverse] at ho
        rcases ho with hp | rfl | hp2 | rfl | hq
        · exact hnd.2.2 e hp e (List.mem_append_left _ hm) rfl
        · exact D.disjoint (X.mem_p₁_support_of_mid (X.p₁_mid.snd_mem_support_of_mem_edges hm))
            D.p₂.start_mem_support
        · exact Sym2.ind (fun _ _ hm hp2 ↦ D.disjoint (X.mem_p₁_support_of_mid
            (X.p₁_mid.fst_mem_support_of_mem_edges hm)) (D.p₂.fst_mem_support_of_mem_edges hp2))
            e hm hp2
        · exact D.disjoint (X.mem_p₁_support_of_mid (X.p₁_mid.fst_mem_support_of_mem_edges hm))
            D.p₂.end_mem_support
        · exact hnd.2.1.2.2 e hm e hq rfl)⟩

lemma range_mid_union_outer (X : CycleCrosscut D) :
    range X.midPath ∪ range X.outerPath = D.curve :=
  range_walkPath_union_eq_curve X.huv X.p₁_mid X.outerWalk D fun _ ↦ by
    rw [D.mem_edges_iff]; simp only [outerWalk, X.hp₁_eq, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_reverse, List.mem_append, List.mem_cons,
      List.mem_reverse, Sym2.eq_swap (a := D.t₂)]; tauto
lemma range_mid_union_crosscut (X : CycleCrosscut D) :
    range X.midPath ∪ range X.crosscutPath = X.D_L.curve :=
  range_walkPath_union_eq_curve X.huv X.p₁_mid X.crosscutWalk X.D_L fun _ ↦ by
    rw [X.D_L.mem_edges_iff]; simp only [crosscutWalk, D_L, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_swap (a := X.w_v)]; tauto
lemma range_outer_union_crosscut (X : CycleCrosscut D) :
    range X.outerPath ∪ range X.crosscutPath = X.D_R.curve :=
  range_walkPath_union_eq_curve X.huv X.outerWalk X.crosscutWalk X.D_R fun _ ↦ by
    rw [X.D_R.mem_edges_iff]; simp only [outerWalk, D_R, p₃_plus, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_reverse, List.mem_append, List.mem_cons,
      List.mem_reverse, Sym2.eq_swap (a := D.t₂)]; tauto

/-- **Crosscut Side Splitting (`exists_sides_DL_DR`)**: if `P.ν X.w_u ∈ jordanSide D.curve side_D`,
then `X.crosscutPath` splits `jordanSide D.curve side_D` into two disjoint Jordan domains
`jordanSide X.D_L.curve side_L` and `jordanSide X.D_R.curve side_R`, with `D.p₂` on the opposite
side of `D_L` and the open middle arc `X.midPath '' (0, 1)` on the opposite side of `D_R`. -/
theorem exists_sides_DL_DR (X : CycleCrosscut D) {side_D : Bool}
    (hside : P.ν X.w_u ∈ jordanSide D.curve side_D) :
    ∃ side_L side_R : Bool,
      Disjoint (jordanSide X.D_L.curve side_L) (jordanSide X.D_R.curve side_R) ∧
      jordanSide D.curve side_D \ range X.crosscutPath =
        jordanSide X.D_L.curve side_L ∪ jordanSide X.D_R.curve side_R ∧
      jordanSide X.D_L.curve side_L ⊆ jordanSide D.curve side_D ∧
      jordanSide X.D_R.curve side_R ⊆ jordanSide D.curve side_D ∧
      X.outerPath '' Ioo (0 : I) 1 ⊆ jordanSide X.D_L.curve (!side_L) ∧
      X.midPath '' Ioo (0 : I) 1 ⊆ jordanSide X.D_R.curve (!side_R) ∧
      (∀ x ∈ D.p₂.support, P.ν x ∈ jordanSide X.D_L.curve (!side_L)) ∧
      (∀ x ∈ X.p₁_mid.support, x ≠ X.u → x ≠ X.v → P.ν x ∈ jordanSide X.D_R.curve (!side_R)) := by
  have hcross : X.crosscutPath '' Ioo (0 : I) 1 ⊆
      jordanSide (range X.midPath ∪ range X.outerPath) side_D := by
    rw [X.range_mid_union_outer]
    refine subset_jordanSide_of_mem D.isJordanCurve
      (isPreconnected_Ioo.image X.crosscutPath X.crosscutPath.continuous.continuousOn)
      (X.range_mid_union_outer ▸ X.isThetaTriad.disjoint_image_Ioo_mid_union.subset_compl_right)
      ?_ hside
    rw [crosscutPath, P.isPlanar.mem_walkPath_image_Ioo_iff X.crosscutWalk_isPath X.huv]
    exact Or.inl ⟨X.w_u,
      X.mem_crosscutWalk_support_iff.mpr (Or.inr (Or.inl X.p₃.start_mem_support)),
      fun h ↦ X.hdisj₃ _ X.p₃.start_mem_support
        (h ▸ Or.inl (X.mem_p₁_support_of_mid X.p₁_mid.start_mem_support)),
      fun h ↦ X.hdisj₃ _ X.p₃.start_mem_support
        (h ▸ Or.inl (X.mem_p₁_support_of_mid X.p₁_mid.end_mem_support)), rfl⟩
  obtain ⟨sL, sR, hdisj, hsplit, hLsub, hRsub, hout, hmid⟩ :=
    theta_crosscut_split X.isThetaTriad side_D hcross
  simp only [X.range_mid_union_outer, X.range_mid_union_crosscut, X.range_outer_union_crosscut]
    at hdisj hsplit hLsub hRsub hout hmid
  refine ⟨sL, sR, hdisj, hsplit, hLsub, hRsub, hout, hmid, fun x hx ↦ hout ?_,
    fun x hx hxu hxv ↦ hmid ?_⟩
  · rw [outerPath, P.isPlanar.mem_walkPath_image_Ioo_iff X.outerWalk_isPath X.huv]
    exact Or.inl ⟨x, X.mem_outerWalk_support_iff.mpr (Or.inl (Or.inr hx)),
      fun h ↦ D.disjoint (X.mem_p₁_support_of_mid X.p₁_mid.start_mem_support) (h ▸ hx),
      fun h ↦ D.disjoint (X.mem_p₁_support_of_mid X.p₁_mid.end_mem_support) (h ▸ hx), rfl⟩
  · rw [midPath, P.isPlanar.mem_walkPath_image_Ioo_iff X.p₁_mid_isPath X.huv]
    exact Or.inl ⟨x, hx, hxu, hxv, rfl⟩

/-- **Robber Localization**: any robber vertex `r` inside `jordanSide D.curve side_D` avoiding
`X.p₃.support` lies strictly in `jordanSide X.D_L.curve side_L` or in
`jordanSide X.D_R.curve side_R`. -/
theorem robber_in_DL_or_DR (X : CycleCrosscut D) {side_D side_L side_R : Bool}
    (hsplit : jordanSide D.curve side_D \ range X.crosscutPath =
      jordanSide X.D_L.curve side_L ∪ jordanSide X.D_R.curve side_R)
    {r : V} (hrD : P.ν (.inl r) ∈ jordanSide D.curve side_D) (hr₃ : .inl r ∉ X.p₃.support) :
    P.ν (.inl r) ∈ jordanSide X.D_L.curve side_L ∨
      P.ν (.inl r) ∈ jordanSide X.D_R.curve side_R := by
  have hr_notC : P.ν (.inl r) ∉ range X.crosscutPath := fun hmem ↦ by
    obtain ⟨a, b, hab, he, hz⟩ := (mem_range_walkPath_iff_of_ne X.crosscutWalk X.huv).mp hmem
    have hsup : .inl r ∈ X.crosscutWalk.support := (by_contra fun hnot ↦ by
        push Not at hnot; exact P.isPlanar.vertex_notMem_range hab hnot.1 hnot.2 hz :
        .inl r = a ∨ .inl r = b).elim
      (fun h ↦ h ▸ X.crosscutWalk.fst_mem_support_of_mem_edges he)
      (fun h ↦ h ▸ X.crosscutWalk.snd_mem_support_of_mem_edges he)
    rcases X.mem_crosscutWalk_support_iff.mp hsup with hu | h3 | hv
    · exact Set.disjoint_left.mp (disjoint_jordanSide_self D.curve side_D) hrD
        (D.nu_mem_curve_iff.mpr (hu ▸ Or.inl (X.mem_p₁_support_of_mid X.p₁_mid.start_mem_support)))
    · exact hr₃ h3
    · exact Set.disjoint_left.mp (disjoint_jordanSide_self D.curve side_D) hrD
        (D.nu_mem_curve_iff.mpr (hv ▸ Or.inl (X.mem_p₁_support_of_mid X.p₁_mid.end_mem_support)))
  exact show P.ν (.inl r) ∈ jordanSide X.D_L.curve side_L ∪ jordanSide X.D_R.curve side_R from
    hsplit ▸ ⟨hrD, hr_notC⟩

private lemma not_mem_traceVerts_of_opposite_sides (D' : CycleDecomp P) {side : Bool}
    {w z : V} {e : KiteEdge P} (he : e.edgePair = s(w, z))
    (hw : P.ν (.inl w) ∈ jordanSide D'.curve side)
    {y : V ⊕ P.C} (hye : y ∈ e.traceVerts) (hy_opp : P.ν y ∈ jordanSide D'.curve (!side))
    (hyz : y ≠ .inl z) : False := by
  cases y with
  | inl a =>
    have ha' := (e.mem_traceVerts_inl_iff a).mp hye
    have ha : a = w ∨ a = z := (Sym2.eq_iff.mp he).elim
      (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ ha') (fun ⟨h1, h2⟩ ↦ (h1 ▸ h2 ▸ ha').symm)
    exact ha.elim (fun h ↦ Set.disjoint_left.mp (disjoint_jordanSide_not D'.curve side) hw
      (h ▸ hy_opp)) (fun h ↦ hyz (congrArg Sum.inl h))
  | inr c =>
    have hcw : P.pGraph.Adj (.inr c) (.inl w) := by
      have hcr := (e.mem_traceVerts_inr_iff c).mp hye
      rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨_, rfl⟩
      exacts [e.dummy_adj_fst hcr, e.dummy_adj_snd hcr]
    exact Set.disjoint_left.mp (disjoint_jordanSide_not D'.curve side)
      (subset_jordanSide_of_mem D'.isJordanCurve
        (isConnected_range (P.γ hcw).continuous).isPreconnected
        (D'.disjoint_range_edge_curve hcw
          (fun h ↦ Set.disjoint_left.mp (disjoint_jordanSide_self D'.curve (!side)) hy_opp
            (D'.nu_mem_curve_iff.mpr h))
          (fun h ↦ Set.disjoint_left.mp (disjoint_jordanSide_self D'.curve side) hw
            (D'.nu_mem_curve_iff.mpr h))).subset_compl_right
        (P.γ hcw).target_mem_range hw (P.γ hcw).source_mem_range) hy_opp

/-- **Case (a) No-Crossing of `P₂`**: when `r` lies in `jordanSide X.D_L.curve side_L`, no kite
edge from a robber-territory vertex `w ∈ R(D_L)` to an original vertex `z ∈ p₁_mid` can meet
`D.p₂`. -/
theorem case_a_no_cross_P2 (X : CycleCrosscut D) {side_L : Bool}
    (hp₂_opp : ∀ x ∈ D.p₂.support, P.ν x ∈ jordanSide X.D_L.curve (!side_L))
    {r : V} (hr : P.ν (.inl r) ∈ jordanSide X.D_L.curve side_L)
    {w z : V} (hw : w ∈ robberTerritoryVerts P X.D_L.verts r) (hz : .inl z ∈ X.p₁_mid.support)
    {e : KiteEdge P} (he : e.edgePair = s(w, z)) : Disjoint e.traceVerts D.p₂Verts := by
  have hrD : .inl r ∉ X.D_L.verts := fun h ↦ Set.disjoint_left.mp
    (disjoint_jordanSide_self X.D_L.curve side_L) hr (X.D_L.nu_mem_curve_iff.mpr h)
  have hw_side :=
    X.D_L.eq_robberSide_of_mem hr ▸ (X.D_L.robberTerritory_subset_jordanSide hrD).1 w hw
  exact Set.disjoint_left.mpr fun y hye hyp₂ ↦ not_mem_traceVerts_of_opposite_sides X.D_L he hw_side
    hye (hp₂_opp y hyp₂) fun hyz ↦ D.disjoint (X.mem_p₁_support_of_mid hz) (hyz ▸ hyp₂)

/-- **Case (b) No-Crossing of `P₁`**: when `r` lies in `jordanSide X.D_R.curve side_R`, no kite
edge from a robber-territory vertex `w ∈ R(D_R)` to an original vertex `z ∈ D.p₂` avoiding
`X.D_R.p₁Verts` (`P₃⁺`) can meet `D.p₁Verts`. -/
theorem case_b_no_cross_P1 (X : CycleCrosscut D) {side_R : Bool}
    (hmid_opp : ∀ x ∈ X.p₁_mid.support, x ≠ X.u → x ≠ X.v →
      P.ν x ∈ jordanSide X.D_R.curve (!side_R))
    {r : V} (hr : P.ν (.inl r) ∈ jordanSide X.D_R.curve side_R)
    {w z : V} (hw : w ∈ robberTerritoryVerts P X.D_R.verts r) (hz : .inl z ∈ D.p₂.support)
    {e : KiteEdge P} (he : e.edgePair = s(w, z)) (hdisj_p3 : Disjoint e.traceVerts X.D_R.p₁Verts) :
    Disjoint e.traceVerts D.p₁Verts := by
  have hrD : .inl r ∉ X.D_R.verts := fun h ↦ Set.disjoint_left.mp
    (disjoint_jordanSide_self X.D_R.curve side_R) hr (X.D_R.nu_mem_curve_iff.mpr h)
  have hw_side :=
    X.D_R.eq_robberSide_of_mem hr ▸ (X.D_R.robberTerritory_subset_jordanSide hrD).1 w hw
  refine Set.disjoint_left.mpr fun y hye hyp₁ ↦ ?_
  have hy_notR1 : y ∉ X.p₃_plus.support := Set.disjoint_left.mp hdisj_p3 hye
  have hy_mid : y ∈ X.p₁_mid.support ∧ y ≠ X.u ∧ y ≠ X.v := by
    rw [CycleDecomp.mem_p₁Verts_iff, X.hp₁_eq, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.mem_support_append_iff] at hyp₁
    rcases hyp₁ with hpre | hm | hpost
    · exact (hy_notR1 (X.mem_p₃_plus_support_iff.mpr (Or.inl hpre))).elim
    · exact ⟨hm, fun h ↦ hy_notR1 (X.mem_p₃_plus_support_iff.mpr
          (Or.inl (h ▸ X.p₁_pre.end_mem_support))),
        fun h ↦ hy_notR1 (X.mem_p₃_plus_support_iff.mpr
          (Or.inr (Or.inr (h ▸ X.p₁_post.start_mem_support))))⟩
    · exact (hy_notR1 (X.mem_p₃_plus_support_iff.mpr (Or.inr (Or.inr hpost)))).elim
  exact not_mem_traceVerts_of_opposite_sides X.D_R he hw_side hye
    (hmid_opp y hy_mid.1 hy_mid.2.1 hy_mid.2.2) fun hyz ↦ D.disjoint (hyz ▸ hyp₁) hz

private lemma dummy_endpoint_opposite_on_P1_mid (X : CycleCrosscut D) {side_R : Bool}
    (hmid : X.midPath '' Ioo (0 : I) 1 ⊆ jordanSide X.D_R.curve (!side_R))
    {c : P.C} (hcDR : .inr c ∈ X.D_R.verts) {w : V}
    (hcy : P.pGraph.Adj (.inr c) (.inl w)) (he : s(.inr c, .inl w) ∈ X.p₁_mid.edges)
    {u' : V} (hu' : P.ν (.inl u') ∈ jordanSide X.D_R.curve side_R)
    (hcu' : P.pGraph.Adj (.inr c) (.inl u')) :
    ∃ w₀ : V, .inl w₀ ∈ X.p₁_mid.support ∧ (P.quad c).IsOpposite u' w₀ :=
  ⟨w, X.p₁_mid.snd_mem_support_of_mem_edges he,
    (X.D_R.dummy_isOpposite_of_edges_opposite_sides hcDR hcy hcu'
      (fun _ hz ↦ hmid (by
        rw [midPath, P.isPlanar.mem_walkPath_image_Ioo_iff X.p₁_mid_isPath X.huv]
        exact Or.inr ⟨.inr c, .inl w, hcy, he, hz⟩))
      (X.D_R.image_Ioo_subset_jordanSide hcu' hu')).symm⟩

/-- **Dummy-Endpoint Opposite-Neighbor Lemma at `u` (Case 3b)**: if `X.u = .inr c` and `u' : V`
lies on `jordanSide X.D_R.curve side_R` with `P.pGraph.Adj (.inr c) (.inl u')`, then the
vertex opposite `u'` at crossing `c` lies on `X.p₁_mid`. -/
theorem dummy_u_opposite_on_P1_mid (X : CycleCrosscut D) {side_R : Bool}
    (hmid : X.midPath '' Ioo (0 : I) 1 ⊆ jordanSide X.D_R.curve (!side_R)) {c : P.C}
    (hu : X.u = .inr c) {u' : V} (hu' : P.ν (.inl u') ∈ jordanSide X.D_R.curve side_R)
    (hcu' : P.pGraph.Adj (.inr c) (.inl u')) :
    ∃ w : V, .inl w ∈ X.p₁_mid.support ∧ (P.quad c).IsOpposite u' w := by
  obtain ⟨y, huy, he, -⟩ := CycleDecomp.path_start_unique_edge X.p₁_mid X.p₁_mid_isPath X.huv
  have hcy : P.pGraph.Adj (.inr c) y := hu ▸ huy
  rcases y with w | c'; swap; · exact (P.no_dummy_dummy c c' hcy).elim
  exact X.dummy_endpoint_opposite_on_P1_mid hmid
    (Or.inl (X.mem_p₃_plus_support_iff.mpr (Or.inl (hu ▸ X.p₁_pre.end_mem_support))))
    hcy (hu ▸ he) hu' hcu'

/-- **Dummy-Endpoint Opposite-Neighbor Lemma at `v` (Case 3b)**: symmetric to
`dummy_u_opposite_on_P1_mid` at the right attachment vertex `X.v = .inr c`. -/
theorem dummy_v_opposite_on_P1_mid (X : CycleCrosscut D) {side_R : Bool}
    (hmid : X.midPath '' Ioo (0 : I) 1 ⊆ jordanSide X.D_R.curve (!side_R)) {c : P.C}
    (hv : X.v = .inr c) {v' : V} (hv' : P.ν (.inl v') ∈ jordanSide X.D_R.curve side_R)
    (hcv' : P.pGraph.Adj (.inr c) (.inl v')) :
    ∃ w : V, .inl w ∈ X.p₁_mid.support ∧ (P.quad c).IsOpposite v' w := by
  obtain ⟨y, hvy, he, -⟩ :=
    CycleDecomp.path_start_unique_edge X.p₁_mid.reverse X.p₁_mid_isPath.reverse X.huv.symm
  rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
  have hcy : P.pGraph.Adj (.inr c) y := hv ▸ hvy
  rcases y with w | c'; swap; · exact (P.no_dummy_dummy c c' hcy).elim
  exact X.dummy_endpoint_opposite_on_P1_mid hmid
    (Or.inl (X.mem_p₃_plus_support_iff.mpr (Or.inr (Or.inr (hv ▸ X.p₁_post.start_mem_support)))))
    hcy (hv ▸ he) hv' hcv'

end CycleCrosscut
end CycleCrosscutSection
end Papers.arxiv_2409_16279
end
