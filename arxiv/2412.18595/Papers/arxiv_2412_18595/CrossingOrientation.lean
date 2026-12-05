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

public import Papers.arxiv_2412_18595.CrossingBases
public import Papers.arxiv_2412_18595.MacLanePlanarity
public import TauCeti.Analysis.Complex.ContinuousLog.AddCircle
public import TauCeti.Analysis.Complex.PlaneSeparation.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Basic

import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Complex.ContinuousLog.Path
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Topology.JordanCurve.Path

/-!
# Spherical Winding Sense of Crossing Poppies and Opposite Sense on Shared Edges

This module formalizes skeleton orientations, coherently oriented skirt walks, the genuine spherical
topological clockwise vs. counter-clockwise sense of skirt walks around crossing poppies in `ℂ`,
and the theorem that a shared skeleton edge between two distinct crossings has opposite spherical
senses around the two crossings for `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*,
Section 4.2) under standard Lean axioms:

* **Directed skeleton orientations and coherent skirt walks**:
  `SkeletonOrientation`, `IsEdgeDirected`, `isEdgeDirected_or_symm`, `not_isEdgeDirected_and_symm`,
  `orientationOfSym2Head`, `isEdgeDirected_orientationOfSym2Head_iff`, `IsWalkDirectedForward`,
  `IsWalkDirectedBackward`, `CrossingPoppy.IsCoherentlyOrientedSkirt`, and
  `CrossingPoppy.isCoherentlyOrientedSkirt_def`.
* **Spherical winding sense of simple cycles and skirt walks**:
  `closedPathLoop`, `loopWindingNumber`, `CrossingPoppy.otherJordanRegion`,
  `CrossingPoppy.edgeSphericalWinding`, `CrossingPoppy.edgeSphericalWinding_ne_zero`,
  `CrossingPoppy.edgeSphericalWinding_symm`, `CrossingPoppy.skirtSphericalWinding`,
  `CrossingPoppy.skirtSphericalWinding_eq_edgeSphericalWinding`,
  `CrossingPoppy.skirtSphericalWinding_ne_zero`, `CrossingPoppy.IsClockwiseSkirt`,
  `CrossingPoppy.IsCounterClockwiseSkirt`,
  `CrossingPoppy.isClockwiseSkirt_iff_dart`, `CrossingPoppy.isCounterClockwiseSkirt_iff_dart`,
  `CrossingPoppy.edgeSphericalWinding_eq_neg_of_ne`,
  `CrossingPoppy.isClockwiseSkirt_iff_isCounterClockwiseSkirt_of_shared_edge`, and
  `CrossingPoppy.edgeSphericalWinding_congr_of_pullback`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4.2,
L1060–1101 & L1197–1205).

-/

public section

namespace Papers.arxiv_2412_18595

open Complex Function Metric Set SimpleGraph Topology
open scoped Graph Real Sym2 unitInterval

/-! ### 1. Skeleton Orientations and Coherently Oriented Walks -/

section WalkOrientations

variable {V : Type*}

/-- Canonical type of orientations of `skeleton G ν γ`, represented as `Graph.Orientation` on
`Graph.ofSimpleGraph (skeleton G ν γ)`. -/
abbrev SkeletonOrientation (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Type _ :=
  (Graph.ofSimpleGraph (skeleton G ν γ)).Orientation

/-- Under an orientation `O` of `Graph.ofSimpleGraph H`, an adjacency `hab : H.Adj a b` is directed
from `a` to `b` (`a → b`). -/
def IsEdgeDirected {H : SimpleGraph V} (O : (Graph.ofSimpleGraph H).Orientation)
    {a b : V} (hab : H.Adj a b) : Prop :=
  (O.tail ⟨s(a, b), hab⟩).1 = a ∧ (O.head ⟨s(a, b), hab⟩).1 = b

/-- Every edge `hab : H.Adj a b` is directed either `a → b` or `b → a` under `O`. -/
theorem isEdgeDirected_or_symm {H : SimpleGraph V} (O : (Graph.ofSimpleGraph H).Orientation)
    {a b : V} (hab : H.Adj a b) : IsEdgeDirected O hab ∨ IsEdgeDirected O hab.symm := by
  let e : E(Graph.ofSimpleGraph H) := ⟨s(a, b), hab⟩
  have heq : s((O.tail e).1, (O.head e).1) = s(a, b) := (show e.1 = _ from (O.isLink e).1).symm
  rcases Sym2.eq_iff.mp heq with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact Or.inl ⟨ht, hh⟩
  · right; dsimp only [IsEdgeDirected]
    rw [show (⟨s(b, a), hab.symm⟩ : E(Graph.ofSimpleGraph H)) = e from Subtype.ext Sym2.eq_swap]
    exact ⟨ht, hh⟩

/-- An edge `hab : H.Adj a b` cannot be directed both `a → b` and `b → a`. -/
theorem not_isEdgeDirected_and_symm {H : SimpleGraph V} (O : (Graph.ofSimpleGraph H).Orientation)
    {a b : V} (hab : H.Adj a b) : ¬ (IsEdgeDirected O hab ∧ IsEdgeDirected O hab.symm) := by
  rintro ⟨⟨ht1, _⟩, ⟨ht2, _⟩⟩
  rw [show (⟨s(b, a), hab.symm⟩ : E(Graph.ofSimpleGraph H)) = ⟨s(a, b), hab⟩ from
    Subtype.ext Sym2.eq_swap] at ht2
  exact hab.ne (ht1.symm.trans ht2)

/-- Constructing an orientation of `Graph.ofSimpleGraph H` from a head choice `head : Sym2 V → V`
satisfying `head e ∈ e` for every `e ∈ H.edgeSet`. -/
noncomputable def orientationOfSym2Head {H : SimpleGraph V} (head : Sym2 V → V)
    (hmem : ∀ e ∈ H.edgeSet, head e ∈ e) : (Graph.ofSimpleGraph H).Orientation :=
  Graph.Orientation.ofHead (fun e ↦ ⟨head e.1, trivial⟩) fun ⟨e_val, he⟩ ↦ by
    change ∃ y, (Graph.ofSimpleGraph H).IsLink e_val (head e_val) y
    have heH : e_val ∈ H.edgeSet := he
    induction e_val using Sym2.ind with | _ a b =>
    exact (Sym2.mem_iff.mp (hmem s(a, b) heH)).elim
      (fun hEq ↦ ⟨b, by rw [hEq], he⟩) (fun hEq ↦ ⟨a, by rw [hEq, Sym2.eq_swap], he⟩)

/-- Characterization of `IsEdgeDirected` for `orientationOfSym2Head`: `hab` is directed `a → b` iff
`head s(a, b) = b`. -/
@[simp]
theorem isEdgeDirected_orientationOfSym2Head_iff {H : SimpleGraph V} (head : Sym2 V → V)
    (hmem : ∀ e ∈ H.edgeSet, head e ∈ e) {a b : V} (hab : H.Adj a b) :
    IsEdgeDirected (orientationOfSym2Head head hmem) hab ↔ head s(a, b) = b := by
  let O := orientationOfSym2Head head hmem; let e : E(Graph.ofSimpleGraph H) := ⟨s(a, b), hab⟩
  have hhead : (O.head e).1 = head s(a, b) :=
    congrArg Subtype.val (Graph.Orientation.ofHead_head _ _ e)
  refine ⟨fun h ↦ hhead.symm.trans h.2, fun hb ↦ ?_⟩
  have hh : (O.head e).1 = b := hhead.trans hb
  have heq : s((O.tail e).1, (O.head e).1) = s(a, b) := (show e.1 = _ from (O.isLink e).1).symm
  rw [hh] at heq
  exact (Sym2.eq_iff.mp heq).elim (fun ⟨ht, _⟩ ↦ ⟨ht, hh⟩) fun ⟨_, hba⟩ ↦ (hab.ne hba.symm).elim

/-- A walk `p : H.Walk u v` is **directed forward** under `O` if every step `a → b` along `p`
satisfies `IsEdgeDirected O hab`. -/
def IsWalkDirectedForward {H : SimpleGraph V} (O : (Graph.ofSimpleGraph H).Orientation) :
    ∀ {u v : V}, H.Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons hab q => IsEdgeDirected O hab ∧ IsWalkDirectedForward O q

/-- A walk `p : H.Walk u v` is **directed backward** under `O` if every step `a → b` along `p`
is directed `b → a` (`IsEdgeDirected O hab.symm`). -/
def IsWalkDirectedBackward {H : SimpleGraph V} (O : (Graph.ofSimpleGraph H).Orientation) :
    ∀ {u v : V}, H.Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons hab q => IsEdgeDirected O hab.symm ∧ IsWalkDirectedBackward O q

/-- A walk of length at least `1` cannot be directed both forward and backward. -/
theorem not_isWalkDirectedForward_and_backward {H : SimpleGraph V}
    (O : (Graph.ofSimpleGraph H).Orientation) {u v : V} (p : H.Walk u v) (hlen : 1 ≤ p.length) :
    ¬ (IsWalkDirectedForward O p ∧ IsWalkDirectedBackward O p) := by
  cases p with
  | nil => simp at hlen
  | cons hab _ => exact fun ⟨⟨hf, _⟩, ⟨hb, _⟩⟩ ↦ not_isEdgeDirected_and_symm O hab ⟨hf, hb⟩

/-- Dart characterization of `IsWalkDirectedForward`. -/
theorem isWalkDirectedForward_iff_darts {H : SimpleGraph V}
    (O : (Graph.ofSimpleGraph H).Orientation) :
    ∀ {u v : V} (p : H.Walk u v),
      IsWalkDirectedForward O p ↔ ∀ d ∈ p.darts, IsEdgeDirected O d.adj
  | _, _, .nil => by simp [IsWalkDirectedForward]
  | _, _, .cons hab q => by
    simp only [IsWalkDirectedForward, Walk.darts_cons, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ isWalkDirectedForward_iff_darts O q

/-- Dart characterization of `IsWalkDirectedBackward`. -/
theorem isWalkDirectedBackward_iff_darts {H : SimpleGraph V}
    (O : (Graph.ofSimpleGraph H).Orientation) :
    ∀ {u v : V} (p : H.Walk u v),
      IsWalkDirectedBackward O p ↔ ∀ d ∈ p.darts, IsEdgeDirected O d.adj.symm
  | _, _, .nil => by simp [IsWalkDirectedBackward]
  | _, _, .cons hab q => by
    simp only [IsWalkDirectedBackward, Walk.darts_cons, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ isWalkDirectedBackward_iff_darts O q

/-- For every `e ∈ p.edges`, there is a dart `d ∈ p.darts` with `s(d.fst, d.snd) = e`. -/
theorem exists_mem_darts_of_mem_edges {H : SimpleGraph V} :
    ∀ {u v : V} (p : H.Walk u v) {e : Sym2 V}, e ∈ p.edges → ∃ d ∈ p.darts, s(d.fst, d.snd) = e
  | _, _, .nil, _, he => by simp at he
  | u, _, .cons (v := w) hab q, _, he => (List.mem_cons.mp he).elim
    (fun h ↦ ⟨⟨(u, w), hab⟩, List.mem_cons_self, h.symm⟩) fun hq ↦
      let ⟨d, hd, hEq⟩ := exists_mem_darts_of_mem_edges q hq
      ⟨d, List.mem_cons_of_mem _ hd, hEq⟩

/-- Along a simple path `p`, each undirected edge `e ∈ p.edges` comes from a unique dart in
`p.darts`. -/
theorem dart_eq_of_isPath {H : SimpleGraph V} :
    ∀ {u v : V} {p : H.Walk u v}, p.IsPath → ∀ {d₁ d₂ : H.Dart},
      d₁ ∈ p.darts → d₂ ∈ p.darts → s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd) → d₁ = d₂
  | _, _, .nil, _, _, _, hd₁, _, _ => by simp at hd₁
  | _, _, .cons _ q, hp, _, _, hd₁, hd₂, hEq => by
    have hnot := (List.nodup_cons.mp hp.edges_nodup).1
    rcases List.mem_cons.mp hd₁ with rfl | hd₁ <;> rcases List.mem_cons.mp hd₂ with rfl | hd₂
    exacts [rfl, (hnot (List.mem_map.mpr ⟨_, hd₂, hEq.symm⟩)).elim,
      (hnot (List.mem_map.mpr ⟨_, hd₁, hEq⟩)).elim, dart_eq_of_isPath hp.of_cons hd₁ hd₂ hEq]

/-- The `i`-th skirt walk of `P` is **coherently oriented** by `O` if all its edges are directed
forward (`P.u i → P.u (i + 1)`) or all its edges are directed backward (`P.u (i + 1) → P.u i`). -/
def CrossingPoppy.IsCoherentlyOrientedSkirt {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) (O : SkeletonOrientation G ν γ) (i : Fin 4) :
    Prop :=
  IsWalkDirectedForward O (P.skirt i) ∨ IsWalkDirectedBackward O (P.skirt i)

/-- Definitional expansion of `CrossingPoppy.IsCoherentlyOrientedSkirt`. -/
theorem CrossingPoppy.isCoherentlyOrientedSkirt_def {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) (O : SkeletonOrientation G ν γ) (i : Fin 4) :
    P.IsCoherentlyOrientedSkirt O i ↔
      (IsWalkDirectedForward O (P.skirt i) ∨ IsWalkDirectedBackward O (P.skirt i)) := Iff.rfl

end WalkOrientations

/-! ### 2. Spherical Winding Sense on `AddCircle (1 : ℝ)` and Opposite Sense on Shared Edges -/

section SphericalWinding

variable {V : Type*}

/-- Lift a closed path `L : Path z₀ z₀` (`unitInterval → ℂ`) to a continuous loop on
`AddCircle (1 : ℝ)`. -/
noncomputable def closedPathLoop {z₀ : ℂ} (L : _root_.Path z₀ z₀) : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIco (1 : ℝ) 0 L.extend

private lemma closedPathLoop_continuous {z₀ : ℂ} (L : _root_.Path z₀ z₀) :
    Continuous (closedPathLoop L) :=
  AddCircle.liftIco_zero_continuous (by rw [L.extend_zero, L.extend_one])
    L.continuous_extend.continuousOn

private lemma closedPathLoop_coe_apply {z₀ : ℂ} (L : _root_.Path z₀ z₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : closedPathLoop L (t : AddCircle (1 : ℝ)) = L ⟨t, ht⟩ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [closedPathLoop, AddCircle.liftIco_zero_coe_apply ⟨ht.1, hlt⟩]; exact L.extend_apply ht
  · have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      have h := AddCircle.coe_add_period (1 : ℝ) (0 : ℝ); rwa [zero_add] at h
    rw [h1, closedPathLoop, AddCircle.liftIco_zero_coe_apply ⟨le_rfl, zero_lt_one⟩, L.extend_zero]
    exact L.target.symm

private lemma addCircle_rep (x : AddCircle (1 : ℝ)) :
    ∃ s ∈ Ico (0 : ℝ) 1, ((s : ℝ) : AddCircle (1 : ℝ)) = x := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩; let s := AddCircle.equivIco (1 : ℝ) 0 x
  exact ⟨(s : ℝ), by simpa using s.2, AddCircle.coe_equivIco⟩

private lemma range_closedPathLoop {z₀ : ℂ} (L : _root_.Path z₀ z₀) :
    range (closedPathLoop L) = range L := by
  ext w; constructor
  · rintro ⟨x, rfl⟩; obtain ⟨s, hs, rfl⟩ := addCircle_rep x
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    rw [closedPathLoop_coe_apply L hs_mem]; exact mem_range_self (⟨s, hs_mem⟩ : I)
  · rintro ⟨t, rfl⟩; exact ⟨(t : ℝ), closedPathLoop_coe_apply L t.2⟩

private noncomputable def homeomorphAddCircleOfSimpleClosedPath {z₀ : ℂ} (L : _root_.Path z₀ z₀)
    (hL : ∀ ⦃s t : I⦄, L s = L t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    AddCircle (1 : ℝ) ≃ₜ range L := by
  let φ : AddCircle (1 : ℝ) → range L := fun x ↦
    ⟨closedPathLoop L x, by rw [← range_closedPathLoop]; exact mem_range_self x⟩
  have hbij : Bijective φ := ⟨fun x y hxy ↦ by
      have hval : closedPathLoop L x = closedPathLoop L y := congrArg Subtype.val hxy
      obtain ⟨sx, hsx, rfl⟩ := addCircle_rep x; obtain ⟨sy, hsy, rfl⟩ := addCircle_rep y
      rw [closedPathLoop_coe_apply L (Ico_subset_Icc_self hsx),
        closedPathLoop_coe_apply L (Ico_subset_Icc_self hsy)] at hval
      rcases hL hval with hst | ⟨_, h1⟩ | ⟨h1, _⟩
      · rw [show sx = sy from congrArg (Subtype.val (p := (· ∈ I))) hst]
      · exact absurd (show sy = 1 from congrArg (Subtype.val (p := (· ∈ I))) h1) hsy.2.ne
      · exact absurd (show sx = 1 from congrArg (Subtype.val (p := (· ∈ I))) h1) hsx.2.ne,
    fun ⟨w, hw⟩ ↦ by rw [← range_closedPathLoop] at hw; obtain ⟨x, rfl⟩ := hw; exact ⟨x, rfl⟩⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij)
    ((closedPathLoop_continuous L).subtype_mk _)

private lemma homeomorphAddCircleOfSimpleClosedPath_apply {z₀ : ℂ} (L : _root_.Path z₀ z₀)
    (hL : ∀ ⦃s t : I⦄, L s = L t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (x : AddCircle (1 : ℝ)) :
    ((homeomorphAddCircleOfSimpleClosedPath L hL x : range L) : ℂ) = closedPathLoop L x := rfl

/-- Integer winding number on `AddCircle (1 : ℝ)` of a continuous nonvanishing loop `g`. -/
noncomputable def loopWindingNumber (g : AddCircle (1 : ℝ) → ℂ) : ℤ := by
  classical
  exact if h : Continuous g ∧ ∀ x, g x ≠ 0 then
    (TauCeti.exists_hasContinuousLogOn_div_fourier h.1 h.2).choose else 0

private lemma hasContinuousLogOn_div_fourier_loopWindingNumber {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Continuous g) (hg₀ : ∀ x, g x ≠ 0) :
    TauCeti.HasContinuousLogOn (fun x ↦ g x / fourier (loopWindingNumber g) x) univ := by
  classical
  have h : Continuous g ∧ ∀ x, g x ≠ 0 := ⟨hg, hg₀⟩
  dsimp only [loopWindingNumber]; rw [dite_eq_left h]
  exact (TauCeti.exists_hasContinuousLogOn_div_fourier h.1 h.2).choose_spec

private lemma loopWindingNumber_eq_iff {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Continuous g) (hg₀ : ∀ x, g x ≠ 0) (d : ℤ) :
    loopWindingNumber g = d ↔ TauCeti.HasContinuousLogOn (fun x ↦ g x / fourier d x) univ :=
  ⟨fun hEq ↦ hEq ▸ hasContinuousLogOn_div_fourier_loopWindingNumber hg hg₀, fun hd ↦
    TauCeti.eq_of_hasContinuousLogOn_div_fourier one_ne_zero
      (hasContinuousLogOn_div_fourier_loopWindingNumber hg hg₀) hd⟩

private lemma loopWindingNumber_eq_zero_iff {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Continuous g) (hg₀ : ∀ x, g x ≠ 0) :
    loopWindingNumber g = 0 ↔ TauCeti.HasContinuousLogOn g univ := by
  rw [loopWindingNumber_eq_iff hg hg₀ 0]
  have hcongr : EqOn (fun x ↦ g x / fourier 0 x) g univ := fun x _ ↦ by simp
  exact ⟨fun h ↦ h.congr hcongr, fun h ↦ h.congr hcongr.symm⟩

private lemma loopWindingNumber_mul {g₁ g₂ : AddCircle (1 : ℝ) → ℂ}
    (hg₁ : Continuous g₁) (hg₁₀ : ∀ x, g₁ x ≠ 0) (hg₂ : Continuous g₂) (hg₂₀ : ∀ x, g₂ x ≠ 0) :
    loopWindingNumber (fun x ↦ g₁ x * g₂ x) = loopWindingNumber g₁ + loopWindingNumber g₂ := by
  rw [loopWindingNumber_eq_iff (g := fun x ↦ g₁ x * g₂ x)
    (hg₁.mul hg₂) (fun x ↦ mul_ne_zero (hg₁₀ x) (hg₂₀ x))]
  refine ((hasContinuousLogOn_div_fourier_loopWindingNumber hg₁ hg₁₀).mul
    (hasContinuousLogOn_div_fourier_loopWindingNumber hg₂ hg₂₀)).congr fun x _ ↦ ?_
  rw [fourier_add]; field_simp [TauCeti.fourier_apply_ne_zero]

private lemma loopWindingNumber_inv {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Continuous g) (hg₀ : ∀ x, g x ≠ 0) :
    loopWindingNumber (fun x ↦ (g x)⁻¹) = - loopWindingNumber g := by
  have hmul := loopWindingNumber_mul hg hg₀ (g₂ := fun x ↦ (g x)⁻¹)
    (hg.inv₀ hg₀) (fun x ↦ inv_ne_zero (hg₀ x))
  rw [show (fun x ↦ g x * (g x)⁻¹) = fun _ ↦ (1 : ℂ) from funext fun x ↦ mul_inv_cancel₀ (hg₀ x),
    (loopWindingNumber_eq_zero_iff continuous_const (fun _ ↦ one_ne_zero)).mpr
      (TauCeti.hasContinuousLogOn_const one_ne_zero)] at hmul
  omega

private lemma loopWindingNumber_div {g₁ g₂ : AddCircle (1 : ℝ) → ℂ}
    (hg₁ : Continuous g₁) (hg₁₀ : ∀ x, g₁ x ≠ 0) (hg₂ : Continuous g₂) (hg₂₀ : ∀ x, g₂ x ≠ 0) :
    loopWindingNumber (fun x ↦ g₁ x / g₂ x) = loopWindingNumber g₁ - loopWindingNumber g₂ := by
  rw [show (fun x ↦ g₁ x / g₂ x) = fun x ↦ g₁ x * (g₂ x)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
    loopWindingNumber_mul hg₁ hg₁₀ (g₂ := fun x ↦ (g₂ x)⁻¹)
      (hg₂.inv₀ hg₂₀) (fun x ↦ inv_ne_zero (hg₂₀ x)), loopWindingNumber_inv hg₂ hg₂₀]; ring

private lemma loopWindingNumber_comp_neg {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Continuous g) (hg₀ : ∀ x, g x ≠ 0) :
    loopWindingNumber (fun x ↦ g (-x)) = - loopWindingNumber g := by
  rw [loopWindingNumber_eq_iff (g := fun x ↦ g (-x)) (hg.comp continuous_neg) (fun x ↦ hg₀ (-x))]
  obtain ⟨L, hL, hLe⟩ := TauCeti.hasContinuousLogOn_iff.mp
    (hasContinuousLogOn_div_fourier_loopWindingNumber hg hg₀)
  rw [continuousOn_univ] at hL
  refine TauCeti.hasContinuousLogOn_iff.mpr ⟨fun x ↦ L (-x), (hL.comp continuous_neg).continuousOn,
    fun x _ ↦ ?_⟩
  rw [hLe (-x) (mem_univ _)]
  have hf : fourier (-loopWindingNumber g) x = fourier (loopWindingNumber g) (-x) := by
    induction x using QuotientAddGroup.induction_on with | H t =>
    rw [← QuotientAddGroup.mk_neg, fourier_coe_apply, fourier_coe_apply]; congr 1; push_cast; ring
  rw [hf]

private lemma loopWindingNumber_comp_add_const {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Continuous g) (hg₀ : ∀ x, g x ≠ 0) (c : AddCircle (1 : ℝ)) :
    loopWindingNumber (fun x ↦ g (x + c)) = loopWindingNumber g := by
  let d := loopWindingNumber g
  rw [loopWindingNumber_eq_iff (g := fun x ↦ g (x + c))
    (hg.comp (continuous_id.add continuous_const)) (fun x ↦ hg₀ (x + c)) d]
  obtain ⟨L, hL, hLe⟩ := TauCeti.hasContinuousLogOn_iff.mp
    (hasContinuousLogOn_div_fourier_loopWindingNumber hg hg₀)
  rw [continuousOn_univ] at hL
  have hshift : TauCeti.HasContinuousLogOn (fun x ↦ g (x + c) / fourier d (x + c)) univ :=
    TauCeti.hasContinuousLogOn_iff.mpr ⟨fun x ↦ L (x + c),
      (hL.comp (continuous_id.add continuous_const)).continuousOn,
      fun x _ ↦ hLe (x + c) (mem_univ _)⟩
  refine (hshift.mul (TauCeti.hasContinuousLogOn_const
    (TauCeti.fourier_apply_ne_zero d c))).congr fun x _ ↦ ?_
  have hadd : (fourier d (x + c) : ℂ) = fourier d x * fourier d c := by
    rw [← TauCeti.fourierAddChar_apply, AddChar.map_add_eq_mul,
      TauCeti.fourierAddChar_apply, TauCeti.fourierAddChar_apply]
  dsimp only; rw [hadd]; field_simp [TauCeti.fourier_apply_ne_zero]

private lemma closedPathLoop_symm_eq {z₀ : ℂ} (L : _root_.Path z₀ z₀) (x : AddCircle (1 : ℝ)) :
    closedPathLoop L.symm x = closedPathLoop L (-x) := by
  obtain ⟨s, hs, rfl⟩ := addCircle_rep x
  rw [closedPathLoop_coe_apply L.symm (Ico_subset_Icc_self hs)]
  have hneg : -(s : AddCircle (1 : ℝ)) = ((1 - s : ℝ) : AddCircle (1 : ℝ)) := by
    have h := (AddCircle.coe_add_period (1 : ℝ) (-s)).symm
    rwa [QuotientAddGroup.mk_neg, show -s + 1 = 1 - s by ring] at h
  rw [hneg, closedPathLoop_coe_apply L ⟨by linarith [hs.2], by linarith [hs.1]⟩]; rfl

private lemma closedPathLoop_trans_add_half {a b : ℂ} (α : _root_.Path a b) (β : _root_.Path b a)
    (x : AddCircle (1 : ℝ)) :
    closedPathLoop (α.trans β) (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
      closedPathLoop (β.trans α) x := by
  obtain ⟨s, hs, rfl⟩ := addCircle_rep x; have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
  rw [closedPathLoop_coe_apply (β.trans α) hs_icc]
  by_cases hle : s ≤ 1 / 2
  · have hsum_icc : s + 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    rw [← QuotientAddGroup.mk_add, closedPathLoop_coe_apply (α.trans β) hsum_icc,
      show (β.trans α) ⟨s, hs_icc⟩ = β ⟨2 * s, by linarith [hs.1], by linarith⟩ by
        rw [_root_.Path.trans_apply]; exact dite_eq_left hle]
    rcases hle.lt_or_eq with _ | heq
    · by_cases hs0 : s = 0
      · have h1 : (⟨s + 1 / 2, hsum_icc⟩ : I) = ⟨1 / 2, by norm_num, by norm_num⟩ :=
          Subtype.ext (by change s + 1 / 2 = 1 / 2; linarith)
        have h2 : (⟨2 * s, by linarith [hs.1], by linarith⟩ : I) = 0 :=
          Subtype.ext (by change 2 * s = 0; linarith)
        rw [h1, h2, β.source, _root_.Path.trans_apply, dite_eq_left (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2),
          show (⟨2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ : I) = 1 from Subtype.ext (by norm_num),
          α.target]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        rw [_root_.Path.trans_apply, dite_eq_right (show ¬ s + 1 / 2 ≤ 1 / 2 by linarith [hs_pos])]
        congr 1; ext; dsimp only; ring
    · rw [show (⟨s + 1 / 2, hsum_icc⟩ : I) = 1 from Subtype.ext (by change s + 1 / 2 = 1; linarith),
        show (⟨2 * s, by linarith [hs.1], by linarith⟩ : I) = 1 from
          Subtype.ext (by change 2 * s = 1; linarith), (α.trans β).target, β.target]
  · push Not at hle; have hsub_icc : s - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
    have hmod : ((s + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((s - 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      have h := AddCircle.coe_add_period (1 : ℝ) (s - 1 / 2)
      rwa [show s - 1 / 2 + 1 = s + 1 / 2 by ring] at h
    rw [← QuotientAddGroup.mk_add, hmod, closedPathLoop_coe_apply (α.trans β) hsub_icc,
      _root_.Path.trans_apply, dite_eq_left (by linarith [hs.2] : s - 1 / 2 ≤ 1 / 2),
      _root_.Path.trans_apply, dite_eq_right (not_le.mpr hle)]
    congr 1; ext; dsimp only; ring

private lemma loopWindingNumber_reparam {z₀ : ℂ} (L : _root_.Path z₀ z₀) (φ : I → I)
    (hφ : Continuous φ) (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1) {f : ℂ → ℂ}
    (hf : ContinuousOn f (range L)) (hf₀ : ∀ z ∈ range L, f z ≠ 0) :
    loopWindingNumber (fun x ↦ f (closedPathLoop (L.reparam φ hφ hφ₀ hφ₁) x)) =
      loopWindingNumber (fun x ↦ f (closedPathLoop L x)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let g : AddCircle (1 : ℝ) → ℂ := fun x ↦ f (closedPathLoop L x)
  have hg : Continuous g := hf.comp_continuous (closedPathLoop_continuous L) fun x ↦ by
    rw [← range_closedPathLoop L]; exact mem_range_self x
  have hg₀ : ∀ x, g x ≠ 0 :=
    fun x ↦ hf₀ _ (by rw [← range_closedPathLoop L]; exact mem_range_self x)
  let d := loopWindingNumber g; let L' := L.reparam φ hφ hφ₀ hφ₁
  have hrange_sub : range L' ⊆ range L := fun _ ⟨t, ht⟩ ↦ ⟨φ t, ht⟩
  let g' : AddCircle (1 : ℝ) → ℂ := fun x ↦ f (closedPathLoop L' x)
  have hg' : Continuous g' := (hf.mono hrange_sub).comp_continuous (closedPathLoop_continuous L')
    fun x ↦ by rw [← range_closedPathLoop L']; exact mem_range_self x
  have hg'₀ : ∀ x, g' x ≠ 0 := fun x ↦
    hf₀ _ (hrange_sub (by rw [← range_closedPathLoop L']; exact mem_range_self x))
  rw [loopWindingNumber_eq_iff hg' hg'₀ d]
  obtain ⟨H, hH, hHe⟩ := TauCeti.hasContinuousLogOn_iff.mp
    (hasContinuousLogOn_div_fourier_loopWindingNumber hg hg₀)
  rw [continuousOn_univ] at hH
  let φ_ext : ℝ → ℝ := fun t ↦ (φ (projIcc 0 1 zero_le_one t) : ℝ)
  have hφ_ext_cont : Continuous φ_ext := continuous_subtype_val.comp (hφ.comp continuous_projIcc)
  have hφ_ext_zero : φ_ext 0 = 0 := by
    change (φ (projIcc 0 1 zero_le_one 0) : ℝ) = 0
    rw [show projIcc 0 1 zero_le_one 0 = (0 : I) from Subtype.ext (by simp), hφ₀]; rfl
  have hφ_ext_one : φ_ext 1 = 1 := by
    change (φ (projIcc 0 1 zero_le_one 1) : ℝ) = 1
    rw [show projIcc 0 1 zero_le_one 1 = (1 : I) from Subtype.ext (by simp), hφ₁]; rfl
  let ψ : ℝ → ℂ := fun t ↦ H (φ_ext t : AddCircle (1 : ℝ)) +
    (2 * Real.pi * Complex.I) * (d : ℂ) * ((φ_ext t : ℂ) - (t : ℂ))
  have hψ_cont : Continuous ψ :=
    (hH.comp ((AddCircle.continuous_mk' (p := (1 : ℝ))).comp hφ_ext_cont)).add
      (continuous_const.mul ((Complex.continuous_ofReal.comp hφ_ext_cont).sub
        Complex.continuous_ofReal))
  have hψ_per : ψ 0 = ψ 1 := by
    dsimp only [ψ]; rw [hφ_ext_zero, hφ_ext_one]
    have hmod1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      have h := AddCircle.coe_add_period (1 : ℝ) (0 : ℝ); rwa [zero_add] at h
    rw [hmod1]; push_cast; ring
  refine TauCeti.hasContinuousLogOn_iff.mpr ⟨AddCircle.liftIco (1 : ℝ) 0 ψ,
    (AddCircle.liftIco_zero_continuous hψ_per hψ_cont.continuousOn).continuousOn, fun x _ ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := addCircle_rep x; have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
  rw [AddCircle.liftIco_zero_coe_apply hs]; dsimp only [ψ, g']
  have hφ_s : φ_ext s = (φ ⟨s, hs_icc⟩ : ℝ) := by dsimp only [φ_ext]; rw [projIcc_of_mem _ hs_icc]
  have hloop_eq : closedPathLoop L' (s : AddCircle (1 : ℝ)) = closedPathLoop L (φ_ext s : ℝ) := by
    rw [closedPathLoop_coe_apply L' hs_icc, hφ_s, closedPathLoop_coe_apply L (φ ⟨s, hs_icc⟩).2]; rfl
  rw [Complex.exp_add, hHe _ (mem_univ _)]; dsimp only [g]; rw [← hloop_eq]
  have hexp_diff : Complex.exp ((2 * Real.pi * Complex.I) * (d : ℂ) *
      ((φ_ext s : ℂ) - (s : ℂ))) = (fourier d (φ_ext s : AddCircle (1 : ℝ)) : ℂ) /
        (fourier d (s : AddCircle (1 : ℝ)) : ℂ) := by
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_sub]; congr 1; push_cast; ring
  rw [hexp_diff]; dsimp only [d]; field_simp [TauCeti.fourier_apply_ne_zero]; dsimp only [g]

private lemma loopWindingNumber_trans_assoc {a b c : ℂ}
    (p : _root_.Path a b) (q : _root_.Path b c) (r : _root_.Path c a) {f : ℂ → ℂ}
    (hf : ContinuousOn f (range (p.trans (q.trans r))))
    (hf₀ : ∀ z ∈ range (p.trans (q.trans r)), f z ≠ 0) :
    loopWindingNumber (fun x ↦ f (closedPathLoop ((p.trans q).trans r) x)) =
      loopWindingNumber (fun x ↦ f (closedPathLoop (p.trans (q.trans r)) x)) := by
  rw [_root_.Path.Homotopy.trans_assoc_reparam p q r]
  exact loopWindingNumber_reparam (p.trans (q.trans r)) _ _ _ _ hf hf₀

private lemma loopWindingNumber_trans_eq_of_hasContinuousLogOn {a b : ℂ}
    (α : _root_.Path a b) (δ₁ δ₂ : _root_.Path b a) {f : ℂ → ℂ}
    (hf_α : ContinuousOn f (range α)) (hf_α0 : ∀ z ∈ range α, f z ≠ 0)
    (hlog : TauCeti.HasContinuousLogOn f (range δ₁ ∪ range δ₂)) :
    loopWindingNumber (fun x ↦ f (closedPathLoop (α.trans δ₁) x)) =
      loopWindingNumber (fun x ↦ f (closedPathLoop (α.trans δ₂) x)) := by
  let g₁ : AddCircle (1 : ℝ) → ℂ := fun x ↦ f (closedPathLoop (α.trans δ₁) x)
  let g₂ : AddCircle (1 : ℝ) → ℂ := fun x ↦ f (closedPathLoop (α.trans δ₂) x)
  have hcont_f : ∀ {δ : _root_.Path b a}, range δ ⊆ range δ₁ ∪ range δ₂ →
      ContinuousOn f (range (α.trans δ)) := fun {δ} hδ ↦ by
    rw [_root_.Path.trans_range]
    exact ContinuousOn.union_of_isClosed hf_α (hlog.mono hδ).continuousOn
      (isCompact_range α.continuous).isClosed (isCompact_range δ.continuous).isClosed
  have hg₁ : Continuous g₁ := (hcont_f subset_union_left).comp_continuous
    (closedPathLoop_continuous _) fun x ↦ by rw [← range_closedPathLoop]; exact mem_range_self x
  have hg₂ : Continuous g₂ := (hcont_f subset_union_right).comp_continuous
    (closedPathLoop_continuous _) fun x ↦ by rw [← range_closedPathLoop]; exact mem_range_self x
  have hg₁₀ : ∀ x, g₁ x ≠ 0 := fun x ↦ by
    have hm : closedPathLoop (α.trans δ₁) x ∈ range α ∪ range δ₁ := by
      rw [← _root_.Path.trans_range, ← range_closedPathLoop]; exact mem_range_self x
    exact hm.elim (hf_α0 _) fun h ↦ hlog.ne_zero (Or.inl h)
  have hg₂₀ : ∀ x, g₂ x ≠ 0 := fun x ↦ by
    have hm : closedPathLoop (α.trans δ₂) x ∈ range α ∪ range δ₂ := by
      rw [← _root_.Path.trans_range, ← range_closedPathLoop]; exact mem_range_self x
    exact hm.elim (hf_α0 _) fun h ↦ hlog.ne_zero (Or.inr h)
  suffices h0 : loopWindingNumber (fun x ↦ g₁ x / g₂ x) = 0 by
    have := loopWindingNumber_div hg₁ hg₁₀ hg₂ hg₂₀
    change loopWindingNumber g₁ = loopWindingNumber g₂; omega
  rw [loopWindingNumber_eq_zero_iff (g := fun x ↦ g₁ x / g₂ x)
    (hg₁.div hg₂ hg₂₀) (fun x ↦ div_ne_zero (hg₁₀ x) (hg₂₀ x))]
  obtain ⟨L, hL, hLe⟩ := TauCeti.hasContinuousLogOn_iff.mp hlog
  let φ_right : Icc (1 / 2 : ℝ) 1 → ℂ := fun t ↦
    L (δ₁ ⟨2 * t.1 - 1, by linarith [t.2.1], by linarith [t.2.2]⟩) -
      L (δ₂ ⟨2 * t.1 - 1, by linarith [t.2.1], by linarith [t.2.2]⟩)
  have hφ_right_cont : Continuous φ_right := by
    have hu : Continuous (fun t : Icc (1 / 2 : ℝ) 1 ↦
        (⟨2 * t.1 - 1, by linarith [t.2.1], by linarith [t.2.2]⟩ : I)) :=
      Continuous.subtype_mk (by fun_prop) _
    exact (hL.comp_continuous (δ₁.continuous.comp hu) fun _ ↦ Or.inl (mem_range_self _)).sub
      (hL.comp_continuous (δ₂.continuous.comp hu) fun _ ↦ Or.inr (mem_range_self _))
  let ψ : ℝ → ℂ := fun t ↦ if ht : t ∈ Icc (1 / 2 : ℝ) 1 then φ_right ⟨t, ht⟩ else 0
  have hψ_half : ψ (1 / 2) = 0 := by
    dsimp only [ψ]; rw [dite_eq_left ⟨le_rfl, by norm_num⟩]; dsimp only [φ_right]
    rw [show (⟨2 * (1 / 2 : ℝ) - 1, by norm_num, by norm_num⟩ : I) = 0 from
      Subtype.ext (by norm_num), δ₁.source, δ₂.source, sub_self]
  have hψ_one : ψ 1 = 0 := by
    dsimp only [ψ]; rw [dite_eq_left ⟨by norm_num, le_rfl⟩]; dsimp only [φ_right]
    rw [show (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : I) = 1 from Subtype.ext (by norm_num),
      δ₁.target, δ₂.target, sub_self]
  have hψ_zero : ψ 0 = 0 :=
    dite_eq_right (fun h : (0 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 ↦ by linarith [h.1])
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) := by
    rw [(Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).symm]
    refine ContinuousOn.union_of_isClosed ((continuousOn_const (c := (0 : ℂ))).congr fun t ht ↦
      ht.2.lt_or_eq.elim (fun _ ↦ dite_eq_right fun h ↦ by linarith [h.1])
        (fun heq ↦ heq ▸ hψ_half)) ?_ isClosed_Icc isClosed_Icc
    rw [continuousOn_iff_continuous_domRestrict]
    rwa [show (Icc (1 / 2 : ℝ) 1).domRestrict ψ = φ_right from funext fun ⟨t, ht⟩ ↦ dite_eq_left ht]
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  refine TauCeti.hasContinuousLogOn_iff.mpr ⟨AddCircle.liftIco (1 : ℝ) 0 ψ,
    (AddCircle.liftIco_zero_continuous (hψ_zero.trans hψ_one.symm) hψ_cont).continuousOn,
    fun x _ ↦ ?_⟩
  obtain ⟨s, hs, rfl⟩ := addCircle_rep x; have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
  rw [AddCircle.liftIco_zero_coe_apply hs]; dsimp only [g₁, g₂]
  rw [closedPathLoop_coe_apply (α.trans δ₁) hs_icc, closedPathLoop_coe_apply (α.trans δ₂) hs_icc]
  by_cases hle : s ≤ 1 / 2
  · rw [show (α.trans δ₁) ⟨s, hs_icc⟩ = α ⟨2 * s, by linarith [hs.1], by linarith⟩ from
        by rw [_root_.Path.trans_apply]; exact dite_eq_left hle,
      show (α.trans δ₂) ⟨s, hs_icc⟩ = α ⟨2 * s, by linarith [hs.1], by linarith⟩ from
        by rw [_root_.Path.trans_apply]; exact dite_eq_left hle,
      div_self (hf_α0 _ (mem_range_self _))]
    rcases hle.lt_or_eq with _ | heq
    · rw [show ψ s = 0 from dite_eq_right fun h ↦ by linarith [h.1], Complex.exp_zero]
    · rw [heq, hψ_half, Complex.exp_zero]
  · push Not at hle; have hm : s ∈ Icc (1 / 2 : ℝ) 1 := ⟨hle.le, hs_icc.2⟩
    rw [show ψ s = φ_right ⟨s, hm⟩ from dite_eq_left hm,
      show (α.trans δ₁) ⟨s, hs_icc⟩ = δ₁ ⟨2 * s - 1, by linarith, by linarith [hs.2]⟩ from
        by rw [_root_.Path.trans_apply]; exact dite_eq_right (not_le.mpr hle),
      show (α.trans δ₂) ⟨s, hs_icc⟩ = δ₂ ⟨2 * s - 1, by linarith, by linarith [hs.2]⟩ from
        by rw [_root_.Path.trans_apply]; exact dite_eq_right (not_le.mpr hle)]
    dsimp only [φ_right]
    rw [Complex.exp_sub, hLe _ (Or.inl (mem_range_self _)), hLe _ (Or.inr (mem_range_self _))]

private lemma eq_of_mem_edges_isPath_endpoints {H : SimpleGraph V} {a b : V}
    {P : H.Walk b a} (hP : P.IsPath) (hmem : s(a, b) ∈ P.edges) {e : Sym2 V} (he : e ∈ P.edges) :
    e = s(a, b) := by
  cases P with
  | nil => simp at hmem
  | @cons _ w _ hbw tail =>
    have hnd := hP.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
    by_cases hwa : w = a
    · subst hwa; cases tail with
      | nil => simpa [Sym2.eq_swap] using he
      | cons _ q' =>
        have hnd2 := hP.of_cons.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd2
        exact (hnd2.1 (Walk.end_mem_support q')).elim
    · rw [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with hEq | htail
      · exact (Sym2.eq_iff.mp hEq).elim (fun ⟨_, h2⟩ ↦ (hbw.ne h2).elim)
          (fun ⟨h1, _⟩ ↦ (hwa h1.symm).elim)
      · exact (hnd.1 (Walk.snd_mem_support_of_mem_edges tail htail)).elim

private noncomputable def cycleComplementaryPath {H : SimpleGraph V}
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle H C) {a b : V} (hab : H.Adj a b)
    (heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C) : H.Walk b a := by
  classical
  have hsplit := hC.split_at (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).2
    (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).1 hab.ne.symm
  exact if s(a, b) ∉ hsplit.choose.edges then hsplit.choose else hsplit.choose_spec.choose

private lemma cycleComplementaryPath_spec {H : SimpleGraph V}
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle H C) {a b : V} (hab : H.Adj a b)
    (heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C) :
    (cycleComplementaryPath hC hab heC).IsPath ∧
      s(a, b) ∉ (cycleComplementaryPath hC hab heC).edges ∧
      (∀ e, e ∈ ChenYuPlanar.cycleEdgeSet C ↔
        e = s(a, b) ∨ e ∈ (cycleComplementaryPath hC hab heC).edges) := by
  classical
  let hsplit := hC.split_at (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).2
    (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).1 hab.ne.symm
  let P₁ := hsplit.choose; let P₂ := hsplit.choose_spec.choose
  obtain ⟨hP₁, hP₂, _, _, hcovE, hdisjE⟩ := hsplit.choose_spec.choose_spec
  rw [show cycleComplementaryPath hC hab heC = if s(a, b) ∉ P₁.edges then P₁ else P₂ from rfl]
  by_cases hnot1 : s(a, b) ∉ P₁.edges
  · rw [ite_eq_left hnot1]
    have hin2 : s(a, b) ∈ P₂.edges := ((hcovE s(a, b)).mp heC).resolve_left hnot1
    exact ⟨hP₁, hnot1, fun e ↦ (hcovE e).trans (or_comm.trans
      (or_congr_left ⟨eq_of_mem_edges_isPath_endpoints hP₂ hin2, fun hEq ↦ hEq ▸ hin2⟩))⟩
  · rw [ite_eq_right hnot1]; push Not at hnot1
    exact ⟨hP₂, hdisjE s(a, b) hnot1, fun e ↦ (hcovE e).trans
      (or_congr_left ⟨eq_of_mem_edges_isPath_endpoints hP₁ hnot1, fun hEq ↦ hEq ▸ hnot1⟩)⟩

private noncomputable def edgeCycleClosedPath {H : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v))
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle H C) {a b : V} (hab : H.Adj a b)
    (heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C) : _root_.Path (ν a) (ν a) :=
  (γ hab).trans (walkPath γ (cycleComplementaryPath hC hab heC))

private lemma range_walkPath_eq_of_edges_eq {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    {u₁ v₁ u₂ v₂ : V} (p₁ : H.Walk u₁ v₁) (p₂ : H.Walk u₂ v₂) (hne : u₁ ≠ v₁)
    (hedges : ∀ e, e ∈ p₁.edges ↔ e ∈ p₂.edges) :
    range (walkPath γ p₁) = range (walkPath γ p₂) := by
  have hp₂_ne : p₂.edges ≠ [] := fun hnil ↦ by
    cases p₁ with
    | nil => exact hne rfl
    | cons _ _ => have hm := (hedges _).mp List.mem_cons_self; rw [hnil] at hm; simp at hm
  ext z
  rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD, ChenYuPlanar.mem_range_walkPath_iff_edges hD]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨x, y, hxy, he, hz⟩)
    · cases p₁ with
      | nil => exact (hne rfl).elim
      | @cons _ w _ huw _ =>
        exact Or.inr ⟨u₁, w, huw, (hedges _).mp List.mem_cons_self, (γ huw).source_mem_range⟩
    · exact Or.inr ⟨x, y, hxy, (hedges _).mp he, hz⟩
  · rintro (rfl | ⟨x, y, hxy, he, hz⟩)
    · cases p₂ with
      | nil => exact (hp₂_ne rfl).elim
      | @cons _ w _ huw _ =>
        exact Or.inr ⟨u₂, w, huw, (hedges _).mpr List.mem_cons_self, (γ huw).source_mem_range⟩
    · exact Or.inr ⟨x, y, hxy, (hedges _).mpr he, hz⟩

private lemma range_edgeCycleClosedPath {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle H C) {a b : V} (hab : H.Adj a b)
    (heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C) :
    range (edgeCycleClosedPath γ hC hab heC) = ChenYuPlanar.cycleCurve ν γ C := by
  obtain ⟨_, _, hQ_cov⟩ := cycleComplementaryPath_spec hC hab heC
  let Q := cycleComplementaryPath hC hab heC
  let P_ab : H.Walk a b := .cons hab .nil; let Q_ab : H.Walk a b := Q.reverse
  have hcov' : ∀ e, e ∈ ChenYuPlanar.cycleEdgeSet C ↔ e ∈ P_ab.edges ∨ e ∈ Q_ab.edges := fun e ↦ by
    rw [hQ_cov e]; simp [P_ab, Q_ab, Q]
  rw [ChenYuPlanar.cycleCurve_eq_range_union hD hab.ne hcov']
  dsimp only [edgeCycleClosedPath, P_ab]
  rw [_root_.Path.trans_range, walkPath_cons_nil,
    range_walkPath_eq_of_edges_eq hD Q Q_ab hab.ne.symm (by simp [Q_ab])]

private lemma simple_edgeCycleClosedPath {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle H C) {a b : V} (hab : H.Adj a b)
    (heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C) :
    ∀ ⦃s t : I⦄, edgeCycleClosedPath γ hC hab heC s = edgeCycleClosedPath γ hC hab heC t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨hQ_path, hQ_not, _⟩ := cycleComplementaryPath_spec hC hab heC
  let Q := cycleComplementaryPath hC hab heC; let P_ab : H.Walk a b := .cons hab .nil
  have hdisjE : ∀ e ∈ P_ab.edges, e ∉ Q.reverse.edges := fun e he1 he2 ↦ by
    rw [show e = s(a, b) by simpa [P_ab] using he1, Walk.edges_reverse, List.mem_reverse] at he2
    exact hQ_not he2
  have hmeet : range (γ hab) ∩ range (walkPath γ Q) = {ν a, ν b} := by
    have hm := ChenYuPlanar.range_walkPath_inter_eq_pair hD hab.ne
      (fun x hx _ ↦ by simpa [P_ab] using hx) hdisjE
    rwa [walkPath_cons_nil, range_walkPath_eq_of_edges_eq hD Q.reverse Q hab.ne (by simp)] at hm
  have hinj1 := hD.injective_arc hab; have hinj2 := hD.injective_walkPath hQ_path hab.ne.symm
  intro s t hst; dsimp only [edgeCycleClosedPath] at hst
  rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · exact Or.inl (Subtype.ext (by have h := congrArg Subtype.val (hinj1 hst); dsimp at h; linarith))
  · let t' : I := ⟨2 * t.1 - 1, by linarith [not_le.mp ht], by linarith [t.2.2]⟩
    have hst' : (γ hab) ⟨2 * s.1, by linarith [s.2.1], by linarith⟩ = (walkPath γ Q) t' := hst
    have hpair : (γ hab) ⟨2 * s.1, by linarith [s.2.1], by linarith⟩ ∈ ({ν a, ν b} : Set ℂ) :=
      hmeet ▸ ⟨mem_range_self _, ⟨t', hst'.symm⟩⟩
    rcases hpair with h | h
    · have h1 := congrArg Subtype.val (hinj1 (h.trans (γ hab).source.symm))
      have h2 := congrArg Subtype.val (hinj2 (hst'.symm.trans (h.trans (walkPath γ Q).target.symm)))
      dsimp [t'] at h1 h2; exact Or.inr (Or.inl ⟨Subtype.ext (by rw [Set.Icc.coe_zero]; linarith),
        Subtype.ext (by rw [Set.Icc.coe_one]; linarith)⟩)
    · have h1 := congrArg Subtype.val (hinj1 (h.trans (γ hab).target.symm))
      have h2 := congrArg Subtype.val (hinj2 (hst'.symm.trans (h.trans (walkPath γ Q).source.symm)))
      dsimp [t'] at h1 h2; exact Or.inl (Subtype.ext (by linarith))
  · let s' : I := ⟨2 * s.1 - 1, by linarith [not_le.mp hs], by linarith [s.2.2]⟩
    have hst' : (walkPath γ Q) s' = (γ hab) ⟨2 * t.1, by linarith [t.2.1], by linarith⟩ := hst
    have hpair : (γ hab) ⟨2 * t.1, by linarith [t.2.1], by linarith⟩ ∈ ({ν a, ν b} : Set ℂ) :=
      hmeet ▸ ⟨mem_range_self _, ⟨s', hst'⟩⟩
    rcases hpair with h | h
    · have h1 := congrArg Subtype.val (hinj1 (h.trans (γ hab).source.symm))
      have h2 := congrArg Subtype.val (hinj2 (hst'.trans (h.trans (walkPath γ Q).target.symm)))
      dsimp [s'] at h1 h2; exact Or.inr (Or.inr ⟨Subtype.ext (by rw [Set.Icc.coe_one]; linarith),
        Subtype.ext (by rw [Set.Icc.coe_zero]; linarith)⟩)
    · have h1 := congrArg Subtype.val (hinj1 (h.trans (γ hab).target.symm))
      have h2 := congrArg Subtype.val (hinj2 (hst'.trans (h.trans (walkPath γ Q).source.symm)))
      dsimp [s'] at h1 h2; exact Or.inl (Subtype.ext (by linarith))
  · exact Or.inl (Subtype.ext (by have h := congrArg Subtype.val (hinj2 hst); dsimp at h; linarith))

/-- Complementary Jordan region of `cycleCurve ν (skeletonArc γ) P.surroundingCycle` opposite to the
crossing face `skeletonFaceOfCrossing hD x`. -/
noncomputable def CrossingPoppy.otherJordanRegion {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) : Set ℂ := by
  classical
  let Γ := ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle
  exact if crossingPoint hD x ∈ TauCeti.jordanInside Γ then
    TauCeti.jordanOutside Γ else TauCeti.jordanInside Γ

private lemma otherJordanRegion_props {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    let Γ := ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle
    P.otherJordanRegion.Nonempty ∧ IsOpen P.otherJordanRegion ∧ IsConnected P.otherJordanRegion ∧
      P.otherJordanRegion ⊆ Γᶜ ∧ Disjoint P.otherJordanRegion (faceSet
        ((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ)) (skeletonFaceOfCrossing hD x)) ∧
      (∀ z ∉ closure (faceSet ((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ))
          (skeletonFaceOfCrossing hD x)), z ∈ P.otherJordanRegion) := by
  classical
  let Γ := ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle
  have hJ : TauCeti.IsJordanCurve Γ := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve
    hD.isPlanarDrawing_skeleton P.isSimpleCycle_surroundingCycle
  have hp_compl : crossingPoint hD x ∈ Γᶜ := fun hz ↦
    let ⟨a, b, hab, _, hzab⟩ := ChenYuPlanar.mem_cycleCurve_iff.mp hz
    crossingPoint_notMem_skeleton_planarDrawingSet hD x
      (mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hzab⟩))
  have htri : TauCeti.jordanInside Γ ∪ TauCeti.jordanOutside Γ = Γᶜ :=
    TauCeti.jordanInside_union_jordanOutside Γ
  rw [show P.otherJordanRegion = if crossingPoint hD x ∈ TauCeti.jordanInside Γ then
    TauCeti.jordanOutside Γ else TauCeti.jordanInside Γ from rfl]
  by_cases hpin : crossingPoint hD x ∈ TauCeti.jordanInside Γ
  · rw [ite_eq_left hpin]
    have hface_eq : faceSet ((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ))
        (skeletonFaceOfCrossing hD x) = TauCeti.jordanInside Γ :=
      P.faceSet_skeletonFaceOfCrossing_eq.trans (hJ.connectedComponentIn_compl_eq_jordanInside hpin)
    refine ⟨hJ.jordanOutside_nonempty, hJ.isOpen_jordanOutside, hJ.isConnected_jordanOutside,
      TauCeti.jordanOutside_subset_compl Γ,
      hface_eq ▸ (TauCeti.disjoint_jordanInside_jordanOutside Γ).symm, fun z hz ↦ ?_⟩
    rw [closure_eq_self_union_frontier, P.frontier_skeletonFaceOfCrossing_eq, hface_eq] at hz
    have hzc : z ∈ Γᶜ := fun hm ↦ hz (Or.inr hm)
    rw [← htri] at hzc; exact hzc.resolve_left fun hin ↦ hz (Or.inl hin)
  · rw [ite_eq_right hpin]
    have hpout : crossingPoint hD x ∈ TauCeti.jordanOutside Γ := (htri ▸ hp_compl).resolve_left hpin
    have hface_eq : faceSet ((skeleton G ν γ).planarDrawingSet ν (skeletonArc γ))
        (skeletonFaceOfCrossing hD x) = TauCeti.jordanOutside Γ :=
      P.faceSet_skeletonFaceOfCrossing_eq.trans
        (hJ.connectedComponentIn_compl_eq_jordanOutside hpout)
    refine ⟨hJ.jordanInside_nonempty, hJ.isOpen_jordanInside, hJ.isConnected_jordanInside,
      (TauCeti.disjoint_jordanInside_self Γ).subset_compl_right,
      hface_eq ▸ TauCeti.disjoint_jordanInside_jordanOutside Γ, fun z hz ↦ ?_⟩
    rw [closure_eq_self_union_frontier, P.frontier_skeletonFaceOfCrossing_eq, hface_eq] at hz
    have hzc : z ∈ Γᶜ := fun hm ↦ hz (Or.inr hm)
    rw [← htri] at hzc; exact hzc.resolve_right fun hout ↦ hz (Or.inl hout)

/-- Spherical winding number of `P.surroundingCycle` traversed starting along `hab : a → b` around
`crossingPoint hD x` (relative to any point in the opposite Jordan region
`P.otherJordanRegion`). -/
noncomputable def CrossingPoppy.edgeSphericalWinding {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {a b : V}
    (hab : (skeleton G ν γ).Adj a b)
    (heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle) : ℤ :=
  let q := (otherJordanRegion_props P).1.some
  let loop := closedPathLoop (edgeCycleClosedPath (skeletonArc γ)
    P.isSimpleCycle_surroundingCycle hab heC)
  loopWindingNumber (fun t ↦ (loop t - crossingPoint hD x) / (loop t - q))

private lemma crossingPoint_notMem_surroundingCycleCurve {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    crossingPoint hD x ∉ ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle := fun hz ↦
  let ⟨u, v, huv, _, hzab⟩ := ChenYuPlanar.mem_cycleCurve_iff.mp hz
  crossingPoint_notMem_skeleton_planarDrawingSet hD x
    (mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, hzab⟩))

private lemma edgeSphericalWinding_eq_of_mem_otherJordanRegion {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {a b : V}
    (hab : (skeleton G ν γ).Adj a b)
    (heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle)
    {q : ℂ} (hq : q ∈ P.otherJordanRegion) :
    let loop := closedPathLoop (edgeCycleClosedPath (skeletonArc γ)
      P.isSimpleCycle_surroundingCycle hab heC)
    P.edgeSphericalWinding hab heC =
      loopWindingNumber (fun t ↦ (loop t - crossingPoint hD x) / (loop t - q)) := by
  obtain ⟨hne, _, hconn, hsub_compl, _, _⟩ := otherJordanRegion_props P
  let q₀ := hne.some; let Γ := ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle
  have hJ : TauCeti.IsJordanCurve Γ := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve
    hD.isPlanarDrawing_skeleton P.isSimpleCycle_surroundingCycle
  let Lpath := edgeCycleClosedPath (skeletonArc γ) P.isSimpleCycle_surroundingCycle hab heC
  let loop := closedPathLoop Lpath; have hloop_cont := closedPathLoop_continuous Lpath
  have hrange_loop : range loop = Γ := (range_closedPathLoop Lpath).trans
    (range_edgeCycleClosedPath hD.isPlanarDrawing_skeleton P.isSimpleCycle_surroundingCycle hab heC)
  have hne_pt : ∀ {z : ℂ}, z ∉ Γ → ∀ t, loop t - z ≠ 0 :=
    fun hz t h0 ↦ hz (hrange_loop ▸ ⟨t, sub_eq_zero.mp h0⟩)
  have hne_p := hne_pt (crossingPoint_notMem_surroundingCycleCurve P)
  have hne_q₀ := hne_pt (hsub_compl hne.some_mem); have hne_q := hne_pt (hsub_compl hq)
  let g₀ : AddCircle (1 : ℝ) → ℂ := fun t ↦ (loop t - crossingPoint hD x) / (loop t - q₀)
  let g₁ : AddCircle (1 : ℝ) → ℂ := fun t ↦ (loop t - crossingPoint hD x) / (loop t - q)
  have hg₀_c : Continuous g₀ :=
    (hloop_cont.sub continuous_const).div (hloop_cont.sub continuous_const) hne_q₀
  have hg₁_c : Continuous g₁ :=
    (hloop_cont.sub continuous_const).div (hloop_cont.sub continuous_const) hne_q
  have hg₀_ne : ∀ t, g₀ t ≠ 0 := fun t ↦ div_ne_zero (hne_p t) (hne_q₀ t)
  have hg₁_ne : ∀ t, g₁ t ≠ 0 := fun t ↦ div_ne_zero (hne_p t) (hne_q t)
  change loopWindingNumber g₀ = loopWindingNumber g₁
  suffices h0 : loopWindingNumber (fun t ↦ g₀ t / g₁ t) = 0 by
    have := loopWindingNumber_div hg₀_c hg₀_ne hg₁_c hg₁_ne; omega
  rw [loopWindingNumber_eq_zero_iff (g := fun t ↦ g₀ t / g₁ t)
    (hg₀_c.div hg₁_c hg₁_ne) (fun t ↦ div_ne_zero (hg₀_ne t) (hg₁_ne t))]
  obtain ⟨h, hh_cont, hh_exp⟩ := TauCeti.hasContinuousLogOn_iff.mp
    (TauCeti.hasContinuousLogOn_sub_div_sub hJ.isCompact.isClosed
      (hconn.isPreconnected.subset_connectedComponentIn hq hsub_compl hne.some_mem))
  refine TauCeti.hasContinuousLogOn_iff.mpr ⟨fun t ↦ h (loop t),
    (hh_cont.comp_continuous hloop_cont fun t ↦ hrange_loop ▸ mem_range_self t).continuousOn,
    fun t _ ↦ ?_⟩
  rw [hh_exp (loop t) (hrange_loop ▸ mem_range_self t)]; dsimp only [g₀, g₁, q₀]
  field_simp [hne_p t, hne_q₀ t, hne_q t]

/-- `P.edgeSphericalWinding hab heC` is always non-zero. -/
theorem CrossingPoppy.edgeSphericalWinding_ne_zero {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {a b : V}
    (hab : (skeleton G ν γ).Adj a b)
    (heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle) :
    P.edgeSphericalWinding hab heC ≠ 0 := by
  classical
  let Γ := ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle
  have hJ : TauCeti.IsJordanCurve Γ := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve
    hD.isPlanarDrawing_skeleton P.isSimpleCycle_surroundingCycle
  let Lpath := edgeCycleClosedPath (skeletonArc γ) P.isSimpleCycle_surroundingCycle hab heC
  let loop := closedPathLoop Lpath
  have hrange_L : range Lpath = Γ :=
    range_edgeCycleClosedPath hD.isPlanarDrawing_skeleton P.isSimpleCycle_surroundingCycle hab heC
  have hrange_loop : range loop = Γ := (range_closedPathLoop Lpath).trans hrange_L
  let hhom : AddCircle (1 : ℝ) ≃ₜ range Lpath := homeomorphAddCircleOfSimpleClosedPath Lpath
    (simple_edgeCycleClosedPath
      hD.isPlanarDrawing_skeleton P.isSimpleCycle_surroundingCycle hab heC)
  obtain ⟨hne, _, _, hsub_compl, hdisj_face, _⟩ := otherJordanRegion_props P; let q := hne.some
  have hne_p : ∀ t, loop t - crossingPoint hD x ≠ 0 := fun t h0 ↦ by
    apply crossingPoint_notMem_surroundingCycleCurve P
    change crossingPoint hD x ∈ Γ; rw [← hrange_loop]; exact ⟨t, sub_eq_zero.mp h0⟩
  have hne_q : ∀ t, loop t - q ≠ 0 := fun t h0 ↦ by
    apply hsub_compl hne.some_mem; change q ∈ Γ; rw [← hrange_loop]; exact ⟨t, sub_eq_zero.mp h0⟩
  let g : AddCircle (1 : ℝ) → ℂ := fun t ↦ (loop t - crossingPoint hD x) / (loop t - q)
  have hg_cont : Continuous g := ((closedPathLoop_continuous Lpath).sub continuous_const).div
    ((closedPathLoop_continuous Lpath).sub continuous_const) hne_q
  intro hzero
  have h_all :=
    (loopWindingNumber_eq_zero_iff hg_cont fun t ↦ div_ne_zero (hne_p t) (hne_q t)).mp hzero
  obtain ⟨L, hL, hLe⟩ := TauCeti.hasContinuousLogOn_iff.mp h_all; rw [continuousOn_univ] at hL
  have hlog_Γ : TauCeti.HasContinuousLogOn (fun z ↦ (z - crossingPoint hD x) / (z - q)) Γ := by
    rw [← hrange_L, TauCeti.hasContinuousLogOn_iff]
    let L_Γ : ℂ → ℂ := fun z ↦ if hz : z ∈ range Lpath then L (hhom.symm ⟨z, hz⟩) else 0
    refine ⟨L_Γ, continuousOn_iff_continuous_domRestrict.mpr ?_, fun z hz ↦ ?_⟩
    · rw [show (range Lpath).domRestrict L_Γ = fun w : range Lpath ↦ L (hhom.symm w) from
        funext fun ⟨z, hz⟩ ↦ dite_eq_left hz]
      exact hL.comp hhom.symm.continuous
    · dsimp only [L_Γ]; rw [dite_eq_left hz, hLe _ (mem_univ _)]
      have hval : loop (hhom.symm ⟨z, hz⟩) = z := by
        dsimp only [loop, hhom]; rw [← homeomorphAddCircleOfSimpleClosedPath_apply]
        exact congrArg Subtype.val (hhom.apply_symm_apply ⟨z, hz⟩)
      dsimp only [g]; rw [hval]
  have hcc : q ∈ connectedComponentIn Γᶜ (crossingPoint hD x) :=
    (TauCeti.hasContinuousLogOn_sub_div_sub_iff
      hJ.isCompact.isClosed hJ.isCompact.isBounded).mp hlog_Γ
  rw [← P.faceSet_skeletonFaceOfCrossing_eq] at hcc
  exact Set.disjoint_left.mp hdisj_face hne.some_mem hcc

private lemma continuousOn_sub_div_sub {S Γ : Set ℂ} (hS : S ⊆ Γ) {p q : ℂ} (hq : q ∉ Γ) :
    ContinuousOn (fun z : ℂ ↦ (z - p) / (z - q)) S :=
  (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
    fun _ hz h0 ↦ hq (sub_eq_zero.mp h0 ▸ hS hz)

private lemma ne_zero_sub_div_sub {S Γ : Set ℂ} (hS : S ⊆ Γ) {p q : ℂ} (hp : p ∉ Γ) (hq : q ∉ Γ) :
    ∀ z ∈ S, (z - p) / (z - q) ≠ 0 := fun _ hz ↦
  div_ne_zero (fun h0 ↦ hp (sub_eq_zero.mp h0 ▸ hS hz)) (fun h0 ↦ hq (sub_eq_zero.mp h0 ▸ hS hz))

private lemma loopWindingNumber_trans_comm {a b : ℂ} (α : _root_.Path a b) (β : _root_.Path b a)
    {f : ℂ → ℂ} (hf : ContinuousOn f (range (α.trans β)))
    (hf₀ : ∀ z ∈ range (α.trans β), f z ≠ 0) :
    loopWindingNumber (fun t ↦ f (closedPathLoop (α.trans β) t)) =
      loopWindingNumber (fun t ↦ f (closedPathLoop (β.trans α) t)) := by
  have hcont : Continuous (fun t ↦ f (closedPathLoop (α.trans β) t)) :=
    hf.comp_continuous (closedPathLoop_continuous _)
      fun t ↦ by rw [← range_closedPathLoop]; exact mem_range_self t
  have hne : ∀ t, f (closedPathLoop (α.trans β) t) ≠ 0 :=
    fun t ↦ hf₀ _ (by rw [← range_closedPathLoop]; exact mem_range_self t)
  rw [← loopWindingNumber_comp_add_const hcont hne ((1 / 2 : ℝ) : AddCircle (1 : ℝ)),
    show (fun t ↦ f (closedPathLoop (α.trans β) (t + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))))) =
      fun t ↦ f (closedPathLoop (β.trans α) t) from
      funext fun t ↦ congrArg f (closedPathLoop_trans_add_half α β t)]

/-- Reversing the edge direction `hab.symm` negates `P.edgeSphericalWinding`. -/
theorem CrossingPoppy.edgeSphericalWinding_symm {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {a b : V}
    (hab : (skeleton G ν γ).Adj a b)
    (heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle) :
    P.edgeSphericalWinding hab.symm (Sym2.eq_swap ▸ heC) = - P.edgeSphericalWinding hab heC := by
  have hD_sk := hD.isPlanarDrawing_skeleton; have hC := P.isSimpleCycle_surroundingCycle
  let Γ := ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle
  obtain ⟨hne, _, _, hsub_compl, _, _⟩ := otherJordanRegion_props P
  let q := hne.some; let p := crossingPoint hD x
  have hq_not_Γ : q ∉ Γ := hsub_compl hne.some_mem
  have hp_not_Γ : p ∉ Γ := crossingPoint_notMem_surroundingCycleCurve P
  let f : ℂ → ℂ := fun z ↦ (z - p) / (z - q)
  let heC_ba : s(b, a) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle := Sym2.eq_swap ▸ heC
  let Q := cycleComplementaryPath hC hab heC; let Q' := cycleComplementaryPath hC hab.symm heC_ba
  obtain ⟨hQ_path, hQ_not, hQ_cov⟩ := cycleComplementaryPath_spec hC hab heC
  obtain ⟨_, hQ'_not, hQ'_cov⟩ := cycleComplementaryPath_spec hC hab.symm heC_ba
  have hedges_Q : ∀ e, e ∈ Q'.edges ↔ e ∈ Q.edges := fun e ↦
    ⟨fun hm ↦ ((hQ_cov e).mp ((hQ'_cov e).mpr (Or.inr hm))).resolve_left fun hEq ↦
        hQ'_not (Sym2.eq_swap ▸ hEq ▸ hm),
      fun hm ↦ ((hQ'_cov e).mp ((hQ_cov e).mpr (Or.inr hm))).resolve_left fun hEq ↦
        hQ_not (Sym2.eq_swap ▸ hEq ▸ hm)⟩
  have hQ_range_sub : range (walkPath (skeletonArc γ) Q) ⊆ Γ := by
    have hr := range_edgeCycleClosedPath hD_sk hC hab heC
    change range ((skeletonArc γ hab).trans (walkPath (skeletonArc γ) Q)) = Γ at hr
    rw [← hr, _root_.Path.trans_range]; exact subset_union_right
  have hab_sub : range (skeletonArc γ hab) ⊆ Γ := ChenYuPlanar.edge_range_subset_cycleCurve hab heC
  have hab_symm_sub : range (skeletonArc γ hab.symm) ⊆ Γ := by
    rw [hD_sk.range_symm hab]; exact hab_sub
  have hlog_Q : TauCeti.HasContinuousLogOn f
      (range (walkPath (skeletonArc γ) Q') ∪ range (walkPath (skeletonArc γ) Q).symm) := by
    rw [range_walkPath_eq_of_edges_eq hD_sk Q' Q hab.ne hedges_Q,
      _root_.Path.symm_range, union_self]
    exact TauCeti.hasContinuousLogOn_sub_div_sub_range_of_injective_path
      (walkPath (skeletonArc γ) Q) (hD_sk.injective_walkPath hQ_path hab.ne.symm)
      (fun hm ↦ hp_not_Γ (hQ_range_sub hm)) (fun hm ↦ hq_not_Γ (hQ_range_sub hm))
  have hstep1 := loopWindingNumber_trans_eq_of_hasContinuousLogOn (skeletonArc γ hab.symm)
    (walkPath (skeletonArc γ) Q') (walkPath (skeletonArc γ) Q).symm
    (continuousOn_sub_div_sub hab_symm_sub hq_not_Γ)
    (ne_zero_sub_div_sub hab_symm_sub hp_not_Γ hq_not_Γ) hlog_Q
  have hsub12 : range ((skeletonArc γ hab.symm).trans (walkPath (skeletonArc γ) Q).symm) ⊆ Γ := by
    rw [_root_.Path.trans_range, _root_.Path.symm_range]
    exact union_subset hab_symm_sub hQ_range_sub
  have hstep2 := loopWindingNumber_trans_comm (skeletonArc γ hab.symm)
    (walkPath (skeletonArc γ) Q).symm (continuousOn_sub_div_sub hsub12 hq_not_Γ)
    (ne_zero_sub_div_sub hsub12 hp_not_Γ hq_not_Γ)
  have hlog_ab : TauCeti.HasContinuousLogOn f
      (range (skeletonArc γ hab.symm) ∪ range (skeletonArc γ hab).symm) := by
    rw [hD_sk.range_symm hab, _root_.Path.symm_range, union_self]
    exact TauCeti.hasContinuousLogOn_sub_div_sub_range_of_injective_path (skeletonArc γ hab)
      (hD_sk.injective_arc hab) (fun hm ↦ hp_not_Γ (hab_sub hm)) (fun hm ↦ hq_not_Γ (hab_sub hm))
  have hQ_symm_sub : range (walkPath (skeletonArc γ) Q).symm ⊆ Γ := by
    rw [_root_.Path.symm_range]; exact hQ_range_sub
  have hstep3 := loopWindingNumber_trans_eq_of_hasContinuousLogOn (walkPath (skeletonArc γ) Q).symm
    (skeletonArc γ hab.symm) (skeletonArc γ hab).symm
    (continuousOn_sub_div_sub hQ_symm_sub hq_not_Γ)
    (ne_zero_sub_div_sub hQ_symm_sub hp_not_Γ hq_not_Γ) hlog_ab
  let L_fwd := edgeCycleClosedPath (skeletonArc γ) hC hab heC
  have hsymm_path : ((walkPath (skeletonArc γ) Q).symm).trans (skeletonArc γ hab).symm =
      L_fwd.symm := (_root_.Path.trans_symm (skeletonArc γ hab) (walkPath (skeletonArc γ) Q)).symm
  have hL_fwd_sub : range L_fwd ⊆ Γ := (range_edgeCycleClosedPath hD_sk hC hab heC).le
  have hstep4 : loopWindingNumber (fun t ↦ f (closedPathLoop L_fwd.symm t)) =
      - P.edgeSphericalWinding hab heC := by
    rw [show (fun t ↦ f (closedPathLoop L_fwd.symm t)) = fun t ↦ f (closedPathLoop L_fwd (-t)) from
      funext fun t ↦ congrArg f (closedPathLoop_symm_eq L_fwd t)]
    exact loopWindingNumber_comp_neg
      ((continuousOn_sub_div_sub hL_fwd_sub hq_not_Γ).comp_continuous (closedPathLoop_continuous _)
        fun t ↦ by rw [← range_closedPathLoop]; exact mem_range_self t)
      fun t ↦ ne_zero_sub_div_sub hL_fwd_sub hp_not_Γ hq_not_Γ _
        (by rw [← range_closedPathLoop]; exact mem_range_self t)
  change loopWindingNumber (fun t ↦
      f (closedPathLoop ((skeletonArc γ hab.symm).trans (walkPath (skeletonArc γ) Q')) t)) =
    - P.edgeSphericalWinding hab heC
  rw [hstep1, hstep2, hstep3, hsymm_path, hstep4]

private lemma edgeSphericalWinding_eq_of_consecutive {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {a b c : V}
    (hab : (skeleton G ν γ).Adj a b) (hbc : (skeleton G ν γ).Adj b c) (hac : a ≠ c)
    (he₁ : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle)
    (he₂ : s(b, c) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle) :
    P.edgeSphericalWinding hab he₁ = P.edgeSphericalWinding hbc he₂ := by
  have hD_sk := hD.isPlanarDrawing_skeleton; have hC := P.isSimpleCycle_surroundingCycle
  let Γ := ChenYuPlanar.cycleCurve ν (skeletonArc γ) P.surroundingCycle
  obtain ⟨hne, _, _, hsub_compl, _, _⟩ := otherJordanRegion_props P
  let q := hne.some; let p := crossingPoint hD x
  have hq_not_Γ : q ∉ Γ := hsub_compl hne.some_mem
  have hp_not_Γ : p ∉ Γ := crossingPoint_notMem_surroundingCycleCurve P
  let f : ℂ → ℂ := fun z ↦ (z - p) / (z - q)
  let Q₁ := cycleComplementaryPath hC hab he₁; let Q₂ := cycleComplementaryPath hC hbc he₂
  obtain ⟨hQ₁_path, _, hQ₁_cov⟩ := cycleComplementaryPath_spec hC hab he₁
  obtain ⟨hQ₂_path, hQ₂_not, hQ₂_cov⟩ := cycleComplementaryPath_spec hC hbc he₂
  have hne_edges : s(b, c) ≠ s(a, b) := fun hEq ↦
    (Sym2.eq_iff.mp hEq).elim (fun h ↦ hab.ne.symm h.1) (fun h ↦ hac h.2.symm)
  have hbc_in_Q₁ : s(b, c) ∈ Q₁.edges := ((hQ₁_cov s(b, c)).mp he₂).resolve_left hne_edges
  obtain ⟨R, _, hR_nnil, hQ₁_eq⟩ : ∃ R : (skeleton G ν γ).Walk c a,
      R.IsPath ∧ ¬ R.Nil ∧ Q₁ = Walk.cons hbc R := by
    revert hQ₁_path hbc_in_Q₁
    cases hQ₁_eq : Q₁ with
    | nil => exact fun _ _ ↦ (hab.ne.symm rfl).elim
    | @cons _ w _ hbw tail =>
      intro hQ₁_path' hbc_in_Q₁'
      change Q₁.IsPath at hQ₁_path'; rw [hQ₁_eq] at hQ₁_path'
      have hnd := hQ₁_path'.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
      rw [Walk.edges_cons, List.mem_cons] at hbc_in_Q₁'
      have hwc : w = c := hbc_in_Q₁'.elim
        (fun hEq ↦ (Sym2.eq_iff.mp hEq).elim (fun h ↦ h.2.symm) (fun h ↦ (hbw.ne h.1).elim))
        (fun htail ↦ (hnd.1 (Walk.fst_mem_support_of_mem_edges tail htail)).elim)
      subst hwc
      exact ⟨tail, hQ₁_path'.of_cons, fun hnil ↦ hac (Walk.Nil.eq hnil).symm, rfl⟩
  have hQ₁_path_eq : walkPath (skeletonArc γ) Q₁ =
      (skeletonArc γ hbc).trans (walkPath (skeletonArc γ) R) := by
    rw [hQ₁_eq]
    cases R with | nil => exact (hR_nnil Walk.Nil.nil).elim | cons _ _ => rw [walkPath_cons_cons]
  have hR_not_bc : s(b, c) ∉ R.edges := by
    have hndE := hQ₁_path.edges_nodup; change Q₁.edges.Nodup at hndE
    rw [hQ₁_eq, Walk.edges_cons, List.nodup_cons] at hndE; exact hndE.1
  let R_ab : (skeleton G ν γ).Walk c b := R.append (.cons hab .nil)
  have hedges_Q₂ : ∀ e, e ∈ Q₂.edges ↔ e ∈ R_ab.edges := fun e ↦ by
    have h1 : e ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle ↔ e = s(a, b) ∨ e ∈ Q₁.edges :=
      hQ₁_cov e
    rw [hQ₁_eq, Walk.edges_cons, List.mem_cons] at h1
    rw [show e ∈ R_ab.edges ↔ e ∈ R.edges ∨ e = s(a, b) by simp [R_ab, Walk.edges_append]]
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · rcases h1.mp ((hQ₂_cov e).mpr (Or.inr hm)) with rfl | rfl | hR
      exacts [Or.inr rfl, (hQ₂_not hm).elim, Or.inl hR]
    · rcases hm with hR | rfl
      · exact ((hQ₂_cov e).mp (h1.mpr (Or.inr (Or.inr hR)))).resolve_left
          fun hEq ↦ hR_not_bc (hEq ▸ hR)
      · exact ((hQ₂_cov _).mp he₁).resolve_left hne_edges.symm
  have hrange_R_ab : range (walkPath (skeletonArc γ) R_ab) =
      range ((walkPath (skeletonArc γ) R).trans (skeletonArc γ hab)) := by
    rw [_root_.Path.trans_range]; ext z
    rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD_sk R_ab, mem_union,
      ChenYuPlanar.mem_range_walkPath_iff_edges hD_sk R]
    simp only [R_ab, Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨u, v, huv, heR | hEq, hz⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨u, v, huv, heR, hz⟩)
      · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inr hz, Or.inr ((hD_sk.range_symm hab) ▸ hz)]
    · rintro ((rfl | ⟨u, v, huv, heR, hz⟩) | hz)
      exacts [Or.inl rfl, Or.inr ⟨u, v, huv, Or.inl heR, hz⟩, Or.inr ⟨a, b, hab, Or.inr rfl, hz⟩]
  have hrange_Q₂_eq : range ((walkPath (skeletonArc γ) R).trans (skeletonArc γ hab)) =
      range (walkPath (skeletonArc γ) Q₂) := hrange_R_ab.symm.trans
    (range_walkPath_eq_of_edges_eq hD_sk R_ab Q₂ hbc.ne.symm fun e ↦ (hedges_Q₂ e).symm)
  have hQ₂_sub : range (walkPath (skeletonArc γ) Q₂) ⊆ Γ := by
    have hr := range_edgeCycleClosedPath hD_sk hC hbc he₂
    change range ((skeletonArc γ hbc).trans (walkPath (skeletonArc γ) Q₂)) = Γ at hr
    rw [← hr, _root_.Path.trans_range]; exact subset_union_right
  have hab_sub : range (skeletonArc γ hab) ⊆ Γ := ChenYuPlanar.edge_range_subset_cycleCurve hab he₁
  have hbc_sub : range (skeletonArc γ hbc) ⊆ Γ := ChenYuPlanar.edge_range_subset_cycleCurve hbc he₂
  have hR_sub : range (walkPath (skeletonArc γ) R) ⊆ Γ := by
    have hr := range_edgeCycleClosedPath hD_sk hC hab he₁
    change range ((skeletonArc γ hab).trans (walkPath (skeletonArc γ) Q₁)) = Γ at hr
    rw [hQ₁_path_eq, _root_.Path.trans_range, _root_.Path.trans_range] at hr
    rw [← hr]; exact subset_union_right.trans subset_union_right
  let p_ab := skeletonArc γ hab; let p_bc := skeletonArc γ hbc
  let p_R := walkPath (skeletonArc γ) R
  have hstep1 : P.edgeSphericalWinding hab he₁ =
      loopWindingNumber (fun t ↦ f (closedPathLoop (p_ab.trans (p_bc.trans p_R)) t)) := by
    dsimp only [CrossingPoppy.edgeSphericalWinding, edgeCycleClosedPath, p_ab, p_bc, p_R, f, q, p]
    rw [show cycleComplementaryPath hC hab he₁ = Q₁ from rfl, hQ₁_path_eq]
  have hsub1 : range (p_ab.trans (p_bc.trans p_R)) ⊆ Γ := by
    rw [_root_.Path.trans_range, _root_.Path.trans_range]
    exact union_subset hab_sub (union_subset hbc_sub hR_sub)
  have hstep2 := loopWindingNumber_trans_comm p_ab (p_bc.trans p_R)
    (continuousOn_sub_div_sub hsub1 hq_not_Γ) (ne_zero_sub_div_sub hsub1 hp_not_Γ hq_not_Γ)
  have hsub_assoc : range (p_bc.trans (p_R.trans p_ab)) ⊆ Γ := by
    rw [_root_.Path.trans_range, _root_.Path.trans_range]
    exact union_subset hbc_sub (union_subset hR_sub hab_sub)
  have hstep3 := loopWindingNumber_trans_assoc p_bc p_R p_ab
    (continuousOn_sub_div_sub hsub_assoc hq_not_Γ)
    (ne_zero_sub_div_sub hsub_assoc hp_not_Γ hq_not_Γ)
  have hlog_Q₂ : TauCeti.HasContinuousLogOn f
      (range (p_R.trans p_ab) ∪ range (walkPath (skeletonArc γ) Q₂)) := by
    rw [hrange_Q₂_eq, union_self]
    exact TauCeti.hasContinuousLogOn_sub_div_sub_range_of_injective_path
      (walkPath (skeletonArc γ) Q₂) (hD_sk.injective_walkPath hQ₂_path hbc.ne.symm)
      (fun hm ↦ hp_not_Γ (hQ₂_sub hm)) (fun hm ↦ hq_not_Γ (hQ₂_sub hm))
  have hstep4 := loopWindingNumber_trans_eq_of_hasContinuousLogOn p_bc (p_R.trans p_ab)
    (walkPath (skeletonArc γ) Q₂) (continuousOn_sub_div_sub hbc_sub hq_not_Γ)
    (ne_zero_sub_div_sub hbc_sub hp_not_Γ hq_not_Γ) hlog_Q₂
  rw [hstep1, hstep2, hstep3, hstep4]; rfl

private lemma dart_edge_mem_surroundingCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {i : Fin 4}
    {d : (skeleton G ν γ).Dart} (hd : d ∈ (P.skirt i).darts) :
    s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle :=
  (P.mem_cycleEdgeSet_surroundingCycle_iff _).mpr
    ⟨i, Walk.edges_eq_map_darts _ ▸ List.mem_map_of_mem hd⟩

private lemma edgeSphericalWinding_eq_along_isPath {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) :
    ∀ {u v : V} {p : (skeleton G ν γ).Walk u v}, p.IsPath →
      ∀ (hC : ∀ d ∈ p.darts, s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle),
      ∀ {d₁ d₂ : (skeleton G ν γ).Dart} (hd₁ : d₁ ∈ p.darts) (hd₂ : d₂ ∈ p.darts),
        P.edgeSphericalWinding d₁.adj (hC d₁ hd₁) = P.edgeSphericalWinding d₂.adj (hC d₂ hd₂)
  | _, _, .nil, _, _, _, _, hd₁, _ => by simp at hd₁
  | _, _, .cons _ .nil, _, _, _, _, hd₁, hd₂ => by
    simp only [Walk.darts_cons, Walk.darts_nil, List.mem_singleton] at hd₁ hd₂
    subst hd₁; subst hd₂; rfl
  | u, _, .cons (v := w) hab (.cons (v := y) hwy q), hp, hC, d₁, d₂, hd₁, hd₂ => by
    have huy : u ≠ y := fun hEq ↦ (List.nodup_cons.mp hp.support_nodup).1 (by simp [hEq])
    let d₀ : (skeleton G ν γ).Dart := ⟨(u, w), hab⟩
    let d₀' : (skeleton G ν γ).Dart := ⟨(w, y), hwy⟩
    have hd₀ : d₀ ∈ (Walk.cons hab (Walk.cons hwy q)).darts := List.mem_cons_self
    have hd₀' : d₀' ∈ (Walk.cons hab (Walk.cons hwy q)).darts :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have hstep0 := edgeSphericalWinding_eq_of_consecutive P hab hwy huy (hC d₀ hd₀) (hC d₀' hd₀')
    have hC' : ∀ d ∈ (Walk.cons hwy q).darts,
        s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle :=
      fun d hd ↦ hC d (List.mem_cons_of_mem _ hd)
    have hval : ∀ {d : (skeleton G ν γ).Dart} (hd : d ∈ (Walk.cons hab (Walk.cons hwy q)).darts),
        P.edgeSphericalWinding d.adj (hC d hd) = P.edgeSphericalWinding d₀'.adj (hC d₀' hd₀') :=
      fun hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ by subst h; exact hstep0)
        fun htail ↦ edgeSphericalWinding_eq_along_isPath P hp.of_cons hC' htail List.mem_cons_self
    exact (hval hd₁).trans (hval hd₂).symm

/-- Spherical winding number of `P.surroundingCycle` traversed in the forward direction of the
`i`-th skirt walk `P.skirt i` (`P.u i → P.u (i + 1)`). -/
noncomputable def CrossingPoppy.skirtSphericalWinding {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) (i : Fin 4) : ℤ :=
  have hne : (P.skirt i).darts ≠ [] := fun hnil ↦ by
    have hlen : (P.skirt i).darts.length = 0 := by rw [hnil]; rfl
    rw [Walk.length_darts] at hlen; have := P.one_le_length_skirt i; omega
  P.edgeSphericalWinding ((P.skirt i).darts.head hne).adj
    (dart_edge_mem_surroundingCycle P (List.head_mem hne))

/-- Every dart `d ∈ (P.skirt i).darts` has `edgeSphericalWinding` equal to
`P.skirtSphericalWinding i`. -/
theorem CrossingPoppy.skirtSphericalWinding_eq_edgeSphericalWinding {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    {i : Fin 4} {d : (skeleton G ν γ).Dart} (hd : d ∈ (P.skirt i).darts)
    (heC : s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle) :
    P.skirtSphericalWinding i = P.edgeSphericalWinding d.adj heC :=
  edgeSphericalWinding_eq_along_isPath P (P.skirt_isPath i)
    (fun _ hd' ↦ dart_edge_mem_surroundingCycle P hd') (List.head_mem (List.ne_nil_of_mem hd)) hd

/-- `P.skirtSphericalWinding i` is always non-zero. -/
theorem CrossingPoppy.skirtSphericalWinding_ne_zero {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) (i : Fin 4) :
    P.skirtSphericalWinding i ≠ 0 := P.edgeSphericalWinding_ne_zero _ _

/-- The `i`-th skirt walk of `P` is oriented **clockwise** around `x` under `O` (under the
spherical convention where negative winding around `crossingPoint hD x` relative to the opposite
Jordan region `P.otherJordanRegion` corresponds to clockwise traversal). -/
def CrossingPoppy.IsClockwiseSkirt {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) (O : SkeletonOrientation G ν γ) (i : Fin 4) :
    Prop :=
  (IsWalkDirectedForward O (P.skirt i) ∧ P.skirtSphericalWinding i < 0) ∨
    (IsWalkDirectedBackward O (P.skirt i) ∧ 0 < P.skirtSphericalWinding i)

/-- The `i`-th skirt walk of `P` is oriented **counter-clockwise** around `x` under `O`. -/
def CrossingPoppy.IsCounterClockwiseSkirt {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) (O : SkeletonOrientation G ν γ) (i : Fin 4) :
    Prop :=
  (IsWalkDirectedForward O (P.skirt i) ∧ 0 < P.skirtSphericalWinding i) ∨
    (IsWalkDirectedBackward O (P.skirt i) ∧ P.skirtSphericalWinding i < 0)

/-- Every coherently oriented skirt walk is oriented either clockwise or counter-clockwise. -/
theorem CrossingPoppy.isClockwiseSkirt_or_isCounterClockwiseSkirt {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {O : SkeletonOrientation G ν γ} {i : Fin 4}
    (hcoh : P.IsCoherentlyOrientedSkirt O i) :
    P.IsClockwiseSkirt O i ∨ P.IsCounterClockwiseSkirt O i := by
  rcases lt_or_gt_of_ne (P.skirtSphericalWinding_ne_zero i) with hneg | hpos <;>
    rcases hcoh with hfwd | hbwd
  exacts [Or.inl (Or.inl ⟨hfwd, hneg⟩), Or.inr (Or.inr ⟨hbwd, hneg⟩),
    Or.inr (Or.inl ⟨hfwd, hpos⟩), Or.inl (Or.inr ⟨hbwd, hpos⟩)]

/-- No skirt walk can be oriented both clockwise and counter-clockwise. -/
theorem CrossingPoppy.not_isClockwiseSkirt_and_isCounterClockwiseSkirt {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {hD : IsOnePlaneDrawing G ν γ} {x : Crossing G ν γ} (P : CrossingPoppy hD x)
    (O : SkeletonOrientation G ν γ) (i : Fin 4) :
    ¬ (P.IsClockwiseSkirt O i ∧ P.IsCounterClockwiseSkirt O i) := by
  have hnot_both := not_isWalkDirectedForward_and_backward O (P.skirt i) (P.one_le_length_skirt i)
  rintro ⟨⟨hf, _⟩ | ⟨hb, _⟩, ⟨hf', _⟩ | ⟨hb', _⟩⟩ <;>
    first | omega | exact hnot_both ⟨hf, hb'⟩ | exact hnot_both ⟨hf', hb⟩

private lemma isSkirtSense_iff_dart_aux {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {O : SkeletonOrientation G ν γ} {i : Fin 4}
    (hcoh : P.IsCoherentlyOrientedSkirt O i) {d : (skeleton G ν γ).Dart}
    (hd : d ∈ (P.skirt i).darts)
    (heC : s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle) (s : ℤ) :
    ((IsWalkDirectedForward O (P.skirt i) ∧ 0 < s * P.skirtSphericalWinding i) ∨
        (IsWalkDirectedBackward O (P.skirt i) ∧ s * P.skirtSphericalWinding i < 0)) ↔
      (IsEdgeDirected O d.adj ∧ 0 < s * P.edgeSphericalWinding d.adj heC) ∨
        (IsEdgeDirected O d.adj.symm ∧ s * P.edgeSphericalWinding d.adj heC < 0) := by
  have hw := P.skirtSphericalWinding_eq_edgeSphericalWinding hd heC
  have hF := isWalkDirectedForward_iff_darts O (P.skirt i)
  have hB := isWalkDirectedBackward_iff_darts O (P.skirt i)
  refine ⟨fun h ↦ h.elim (fun ⟨hf, hp⟩ ↦ Or.inl ⟨hF.mp hf d hd, hw ▸ hp⟩)
      (fun ⟨hb, hn⟩ ↦ Or.inr ⟨hB.mp hb d hd, hw ▸ hn⟩), ?_⟩
  rintro (⟨hed, hpos⟩ | ⟨hed, hneg⟩) <;> rcases hcoh with hfwd | hbwd
  exacts [Or.inl ⟨hfwd, hw.symm ▸ hpos⟩,
    (not_isEdgeDirected_and_symm O d.adj ⟨hed, hB.mp hbwd d hd⟩).elim,
    (not_isEdgeDirected_and_symm O d.adj ⟨hF.mp hfwd d hd, hed⟩).elim,
    Or.inr ⟨hbwd, hw.symm ▸ hneg⟩]

/-- Dart-level characterization of `P.IsClockwiseSkirt O i` on a coherently oriented skirt walk. -/
theorem CrossingPoppy.isClockwiseSkirt_iff_dart {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {O : SkeletonOrientation G ν γ} {i : Fin 4}
    (hcoh : P.IsCoherentlyOrientedSkirt O i) {d : (skeleton G ν γ).Dart}
    (hd : d ∈ (P.skirt i).darts)
    (heC : s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle) :
    P.IsClockwiseSkirt O i ↔
      (IsEdgeDirected O d.adj ∧ P.edgeSphericalWinding d.adj heC < 0) ∨
        (IsEdgeDirected O d.adj.symm ∧ 0 < P.edgeSphericalWinding d.adj heC) := by
  simpa [CrossingPoppy.IsClockwiseSkirt] using isSkirtSense_iff_dart_aux P hcoh hd heC (-1)

/-- Dart-level characterization of `P.IsCounterClockwiseSkirt O i` on a coherently oriented skirt
walk. -/
theorem CrossingPoppy.isCounterClockwiseSkirt_iff_dart {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x : Crossing G ν γ} (P : CrossingPoppy hD x) {O : SkeletonOrientation G ν γ} {i : Fin 4}
    (hcoh : P.IsCoherentlyOrientedSkirt O i) {d : (skeleton G ν γ).Dart}
    (hd : d ∈ (P.skirt i).darts)
    (heC : s(d.fst, d.snd) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle) :
    P.IsCounterClockwiseSkirt O i ↔
      (IsEdgeDirected O d.adj ∧ 0 < P.edgeSphericalWinding d.adj heC) ∨
        (IsEdgeDirected O d.adj.symm ∧ P.edgeSphericalWinding d.adj heC < 0) := by
  simpa [CrossingPoppy.IsCounterClockwiseSkirt] using isSkirtSense_iff_dart_aux P hcoh hd heC 1

/-- **Opposite spherical winding on shared skeleton edges (`x ≠ y`)**: if a skeleton edge
`hab : (skeleton G ν γ).Adj a b` lies on the surrounding cycles of two distinct crossing poppies
`P_x` and `P_y` (`x ≠ y`), then `a → b` has opposite spherical winding numbers around `x` and `y`.
-/
theorem CrossingPoppy.edgeSphericalWinding_eq_neg_of_ne {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x y : Crossing G ν γ} (hxy : x ≠ y) (P_x : CrossingPoppy hD x) (P_y : CrossingPoppy hD y)
    {a b : V} (hab : (skeleton G ν γ).Adj a b)
    (he_x : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P_x.surroundingCycle)
    (he_y : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P_y.surroundingCycle) :
    P_x.edgeSphericalWinding hab he_x = - P_y.edgeSphericalWinding hab he_y := by
  have hD_sk := hD.isPlanarDrawing_skeleton; let p_x := crossingPoint hD x
  let p_y := crossingPoint hD y
  have hpy_in : p_y ∈ P_x.otherJordanRegion := (otherJordanRegion_props P_x).2.2.2.2.2 p_y
    (P_x.crossingPoint_notMem_closure_skeletonFace hxy.symm)
  have hpx_in : p_x ∈ P_y.otherJordanRegion := (otherJordanRegion_props P_y).2.2.2.2.2 p_x
    (P_y.crossingPoint_notMem_closure_skeletonFace hxy)
  let Q_x := cycleComplementaryPath P_x.isSimpleCycle_surroundingCycle hab he_x
  let Q_y := cycleComplementaryPath P_y.isSimpleCycle_surroundingCycle hab he_y
  obtain ⟨_, hQx_not, _⟩ := cycleComplementaryPath_spec P_x.isSimpleCycle_surroundingCycle hab he_x
  obtain ⟨_, hQy_not, _⟩ := cycleComplementaryPath_spec P_y.isSimpleCycle_surroundingCycle hab he_y
  let δ_x := walkPath (skeletonArc γ) Q_x; let δ_y := walkPath (skeletonArc γ) Q_y
  let K : Set ℂ := range δ_x ∪ range δ_y
  have hK_closed : IsClosed K :=
    ((isCompact_range δ_x.continuous).union (isCompact_range δ_y.continuous)).isClosed
  let D_sk := (skeleton G ν γ).planarDrawingSet ν (skeletonArc γ)
  have hsub_Dsk : ∀ {p : (skeleton G ν γ).Walk b a}, range (walkPath (skeletonArc γ) p) ⊆ D_sk :=
    fun {p} z hz ↦ by
      rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD_sk p] at hz
      exact hz.elim (fun h ↦ mem_planarDrawingSet_iff.mpr (Or.inl ⟨b, h.symm⟩))
        fun ⟨u, v, huv, _, hzab⟩ ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, hzab⟩)
  have hK_sub_Dsk : K ⊆ D_sk := union_subset hsub_Dsk hsub_Dsk
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩; let m : ℂ := skeletonArc γ hab mid
  have hm_ioo : m ∈ skeletonArc γ hab '' Ioo (0 : I) 1 :=
    ⟨mid, ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, rfl⟩
  have hnot_path : ∀ {p : (skeleton G ν γ).Walk b a},
      s(a, b) ∉ p.edges → m ∉ range (walkPath (skeletonArc γ) p) := fun hp hm_in ↦ by
    rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD_sk] at hm_in
    rcases hm_in with hmb | ⟨u, v, huv, he_uv, hm_uv⟩
    · rw [hmb] at hm_ioo; exact hD_sk.vertex_notMem_image_Ioo hab b hm_ioo
    · exact Set.disjoint_left.mp
        (hD_sk.disjoint_image_Ioo_range_of_ne hab huv fun hEq ↦ hp (hEq ▸ he_uv)) hm_ioo hm_uv
  obtain ⟨ε, hε, hball_Kc⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl m
    (fun h ↦ h.elim (hnot_path hQx_not) (hnot_path hQy_not))
  let F_x := faceSet D_sk (skeletonFaceOfCrossing hD x)
  let F_y := faceSet D_sk (skeletonFaceOfCrossing hD y)
  have hm_cl : ∀ {z : Crossing G ν γ} (P : CrossingPoppy hD z),
      s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P.surroundingCycle →
      m ∈ closure (faceSet D_sk (skeletonFaceOfCrossing hD z)) := fun P he ↦ by
    rw [closure_eq_self_union_frontier, P.frontier_skeletonFaceOfCrossing_eq]
    exact Or.inr (ChenYuPlanar.edge_range_subset_cycleCurve hab he (mem_range_self mid))
  obtain ⟨z_x, hz_x_ball, hz_x_F⟩ := _root_.mem_closure_iff.mp (hm_cl P_x he_x)
    (Metric.ball m ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
  obtain ⟨z_y, hz_y_ball, hz_y_F⟩ := _root_.mem_closure_iff.mp (hm_cl P_y he_y)
    (Metric.ball m ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hFx_pre : IsPreconnected F_x := by
    change IsPreconnected (faceSet D_sk (skeletonFaceOfCrossing hD x))
    rw [P_x.faceSet_skeletonFaceOfCrossing_eq]; exact isPreconnected_connectedComponentIn
  have hFy_pre : IsPreconnected F_y := by
    change IsPreconnected (faceSet D_sk (skeletonFaceOfCrossing hD y))
    rw [P_y.faceSet_skeletonFaceOfCrossing_eq]; exact isPreconnected_connectedComponentIn
  have hU_pre : IsPreconnected ((F_x ∪ Metric.ball m ε) ∪ F_y) :=
    (hFx_pre.union' ⟨z_x, hz_x_F, hz_x_ball⟩ (convex_ball m ε).isPreconnected).union'
      ⟨z_y, Or.inr hz_y_ball, hz_y_F⟩ hFy_pre
  have hU_sub : (F_x ∪ Metric.ball m ε) ∪ F_y ⊆ Kᶜ := union_subset (union_subset
    ((faceSet_subset_compl _).trans (compl_subset_compl.mpr hK_sub_Dsk)) hball_Kc)
    ((faceSet_subset_compl _).trans (compl_subset_compl.mpr hK_sub_Dsk))
  have hcc : p_y ∈ connectedComponentIn Kᶜ p_x := hU_pre.subset_connectedComponentIn
    (Or.inl (Or.inl (crossingPoint_mem_faceSet_skeletonFaceOfCrossing hD x))) hU_sub
    (Or.inr (crossingPoint_mem_faceSet_skeletonFaceOfCrossing hD y))
  have hab_not : ∀ z : Crossing G ν γ, crossingPoint hD z ∉ range (skeletonArc γ hab) := fun z hm ↦
    crossingPoint_notMem_skeleton_planarDrawingSet hD z
      (mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hm⟩))
  have heq_f := loopWindingNumber_trans_eq_of_hasContinuousLogOn (skeletonArc γ hab) δ_x δ_y
    (f := fun z ↦ (z - p_x) / (z - p_y)) (continuousOn_sub_div_sub subset_rfl (hab_not y))
    (ne_zero_sub_div_sub subset_rfl (hab_not x) (hab_not y))
    (TauCeti.hasContinuousLogOn_sub_div_sub hK_closed hcc)
  let L_y := closedPathLoop
    (edgeCycleClosedPath (skeletonArc γ) P_y.isSimpleCycle_surroundingCycle hab he_y)
  have hrange_Ly : range L_y = ChenYuPlanar.cycleCurve ν (skeletonArc γ) P_y.surroundingCycle :=
    (range_closedPathLoop _).trans
      (range_edgeCycleClosedPath hD_sk P_y.isSimpleCycle_surroundingCycle hab he_y)
  have hne_py : ∀ t, L_y t - p_y ≠ 0 := fun t h0 ↦
    crossingPoint_notMem_surroundingCycleCurve P_y (hrange_Ly ▸ ⟨t, sub_eq_zero.mp h0⟩)
  have hne_px : ∀ t, L_y t - p_x ≠ 0 := fun t h0 ↦
    (otherJordanRegion_props P_y).2.2.2.1 hpx_in (hrange_Ly ▸ ⟨t, sub_eq_zero.mp h0⟩)
  rw [edgeSphericalWinding_eq_of_mem_otherJordanRegion P_x hab he_x hpy_in,
    edgeSphericalWinding_eq_of_mem_otherJordanRegion P_y hab he_y hpx_in]
  change loopWindingNumber (fun t ↦
      (closedPathLoop ((skeletonArc γ hab).trans δ_x) t - p_x) /
      (closedPathLoop ((skeletonArc γ hab).trans δ_x) t - p_y)) =
    - loopWindingNumber (fun t ↦ (L_y t - p_y) / (L_y t - p_x))
  rw [heq_f, show (fun t ↦ (closedPathLoop ((skeletonArc γ hab).trans δ_y) t - p_x) /
      (closedPathLoop ((skeletonArc γ hab).trans δ_y) t - p_y)) =
      fun t ↦ ((L_y t - p_y) / (L_y t - p_x))⁻¹ from funext fun _ ↦ (inv_div _ _).symm]
  exact loopWindingNumber_inv (((closedPathLoop_continuous _).sub continuous_const).div
    ((closedPathLoop_continuous _).sub continuous_const) hne_px)
    fun t ↦ div_ne_zero (hne_py t) (hne_px t)

/-- **Opposite clockwise/counter-clockwise sense on shared skeleton edges**: if two distinct
crossings `x ≠ y` have poppies `P_x, P_y` whose skirt walks `P_x.skirt i` and `P_y.skirt j` are
both coherently oriented by `O` and share a skeleton edge `e`, then `P_x.skirt i` is oriented
clockwise around `x` if and only if `P_y.skirt j` is oriented counter-clockwise around `y`. -/
theorem CrossingPoppy.isClockwiseSkirt_iff_isCounterClockwiseSkirt_of_shared_edge
    {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {hD : IsOnePlaneDrawing G ν γ}
    {x y : Crossing G ν γ} (hxy : x ≠ y) (P_x : CrossingPoppy hD x) (P_y : CrossingPoppy hD y)
    {O : SkeletonOrientation G ν γ} {i j : Fin 4}
    (hcoh_x : P_x.IsCoherentlyOrientedSkirt O i) (hcoh_y : P_y.IsCoherentlyOrientedSkirt O j)
    {e : Sym2 V} (he_i : e ∈ (P_x.skirt i).edges) (he_j : e ∈ (P_y.skirt j).edges) :
    P_x.IsClockwiseSkirt O i ↔ P_y.IsCounterClockwiseSkirt O j := by
  obtain ⟨d_x, hdx, rfl⟩ := exists_mem_darts_of_mem_edges (P_x.skirt i) he_i
  obtain ⟨d_y, hdy, hdy_eq⟩ := exists_mem_darts_of_mem_edges (P_y.skirt j) he_j
  have heC_x := dart_edge_mem_surroundingCycle P_x hdx
  have heC_y := dart_edge_mem_surroundingCycle P_y hdy
  rw [P_x.isClockwiseSkirt_iff_dart hcoh_x hdx heC_x,
    P_y.isCounterClockwiseSkirt_iff_dart hcoh_y hdy heC_y]
  rcases d_x with ⟨⟨a₁, b₁⟩, hadj_x⟩; rcases d_y with ⟨⟨a₂, b₂⟩, hadj_y⟩
  rcases Sym2.eq_iff.mp hdy_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp only at h1 h2; subst h1; subst h2
    have hneg := CrossingPoppy.edgeSphericalWinding_eq_neg_of_ne hxy P_x P_y hadj_y heC_x heC_y
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      [left; right; left; right] <;> exact ⟨h1, by omega⟩
  · dsimp only at h1 h2; subst h1; subst h2
    have heC_yx' : s(b₂, a₂) ∈ ChenYuPlanar.cycleEdgeSet P_y.surroundingCycle :=
      Sym2.eq_swap ▸ heC_y
    have hneg := CrossingPoppy.edgeSphericalWinding_eq_neg_of_ne hxy P_x P_y hadj_x heC_x heC_yx'
    have hsymm := P_y.edgeSphericalWinding_symm hadj_x heC_yx'
    have heq_w : P_y.edgeSphericalWinding hadj_y heC_y = P_x.edgeSphericalWinding hadj_x heC_x := by
      change P_y.edgeSphericalWinding hadj_x.symm _ = _; omega
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      [right; left; right; left] <;> exact ⟨h1, by omega⟩

/-- Injective pullback invariance of `CrossingPoppy.edgeSphericalWinding`: when a crossing poppy
`P₁` on `G₁` maps along an injection `ι : W → V` to a crossing poppy `P₂` on `G₂` with the same
vertex positions `ν₁ = ν₂ ∘ ι`, edge arcs, crossing point, and surrounding cycle
`P₁.surroundingCycle.map ι = P₂.surroundingCycle`, `edgeSphericalWinding` is preserved on every
surrounding-cycle edge. -/
theorem CrossingPoppy.edgeSphericalWinding_congr_of_pullback {W : Type*}
    {G₁ : SimpleGraph W} {ν₁ : W → ℂ} {γ₁ : ∀ ⦃u v : W⦄, G₁.Adj u v → _root_.Path (ν₁ u) (ν₁ v)}
    {hD₁ : IsOnePlaneDrawing G₁ ν₁ γ₁} {x₁ : Crossing G₁ ν₁ γ₁} (P₁ : CrossingPoppy hD₁ x₁)
    {G₂ : SimpleGraph V} {ν₂ : V → ℂ} {γ₂ : ∀ ⦃u v : V⦄, G₂.Adj u v → _root_.Path (ν₂ u) (ν₂ v)}
    {hD₂ : IsOnePlaneDrawing G₂ ν₂ γ₂} {x₂ : Crossing G₂ ν₂ γ₂} (P₂ : CrossingPoppy hD₂ x₂)
    {ι : W → V} (hι : Injective ι) (hν : ∀ w, ν₁ w = ν₂ (ι w))
    (hsk : ∀ ⦃u v : W⦄, (skeleton G₁ ν₁ γ₁).Adj u v → (skeleton G₂ ν₂ γ₂).Adj (ι u) (ι v))
    (hγ : ∀ ⦃u v : W⦄ (h : (skeleton G₁ ν₁ γ₁).Adj u v),
      (skeletonArc γ₁ h).cast (hν u).symm (hν v).symm = skeletonArc γ₂ (hsk h))
    (hcp : crossingPoint hD₁ x₁ = crossingPoint hD₂ x₂)
    (hsurr : P₁.surroundingCycle.map ι = P₂.surroundingCycle)
    {a b : W} (hab₁ : (skeleton G₁ ν₁ γ₁).Adj a b)
    (he₁ : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet P₁.surroundingCycle)
    (he₂ : s(ι a, ι b) ∈ ChenYuPlanar.cycleEdgeSet P₂.surroundingCycle) :
    P₁.edgeSphericalWinding hab₁ he₁ = P₂.edgeSphericalWinding (hsk hab₁) he₂ := by
  classical
  have hcast_range : ∀ {x y x' y' : ℂ} (p : _root_.Path x y) (hx : x' = x) (hy : y' = y),
      range (p.cast hx hy) = range p := fun p hx hy ↦ by subst hx; subst hy; rfl
  have hlen : (P₁.surroundingCycle.map ι).length = P₁.surroundingCycle.length := List.length_map _
  have hCE : ∀ e₁ : Sym2 W, e₁ ∈ ChenYuPlanar.cycleEdgeSet P₁.surroundingCycle ↔
      Sym2.map ι e₁ ∈ ChenYuPlanar.cycleEdgeSet P₂.surroundingCycle := fun e₁ ↦ by
    rw [← hsurr]
    refine ⟨fun ⟨k, hk, hEq⟩ ↦ ⟨k, hlen ▸ hk, ?_⟩, fun ⟨k, hk, hEq⟩ ↦ ⟨k, hlen.symm ▸ hk, ?_⟩⟩
    · simpa [List.getElem_map, hlen] using congrArg (Sym2.map ι) hEq
    · apply Sym2.map.injective hι; simpa [List.getElem_map, hlen] using hEq
  have harc_rng : ∀ {u v : W} (huv : (skeleton G₁ ν₁ γ₁).Adj u v),
      range (skeletonArc γ₁ huv) = range (skeletonArc γ₂ (hsk huv)) :=
    fun huv ↦ by rw [← hγ huv, hcast_range]
  have hΓ_eq : ChenYuPlanar.cycleCurve ν₁ (skeletonArc γ₁) P₁.surroundingCycle =
      ChenYuPlanar.cycleCurve ν₂ (skeletonArc γ₂) P₂.surroundingCycle := by
    ext z; rw [ChenYuPlanar.mem_cycleCurve_iff, ChenYuPlanar.mem_cycleCurve_iff]
    refine ⟨fun ⟨u, v, huv, he, hz⟩ ↦ ⟨ι u, ι v, hsk huv, (hCE s(u, v)).mp he, harc_rng huv ▸ hz⟩,
      fun ⟨u', v', huv', he', hz⟩ ↦ ?_⟩
    obtain ⟨k, hk, hEq⟩ := hsurr ▸ he'
    let u := P₁.surroundingCycle[k]'(hlen ▸ hk)
    let v := P₁.surroundingCycle[(k + 1) % P₁.surroundingCycle.length]'(Nat.mod_lt _
      P₁.isSimpleCycle_surroundingCycle.length_pos)
    have he_uv : s(u, v) ∈ ChenYuPlanar.cycleEdgeSet P₁.surroundingCycle := ⟨k, hlen ▸ hk, rfl⟩
    have huv := P₁.isSimpleCycle_surroundingCycle.adj_of_mem_cycleEdgeSet he_uv
    rcases Sym2.eq_iff.mp (by simpa [u, v, List.getElem_map, hlen] using hEq :
        s(u', v') = s(ι u, ι v)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨u, v, huv, he_uv, (harc_rng huv).symm ▸ hz⟩,
      ⟨v, u, huv.symm, Sym2.eq_swap ▸ he_uv, (harc_rng huv.symm).symm ▸ hz⟩]
  have hreg_eq : P₁.otherJordanRegion = P₂.otherJordanRegion := by
    change (if crossingPoint hD₁ x₁ ∈ TauCeti.jordanInside _ then _ else _) =
      (if crossingPoint hD₂ x₂ ∈ TauCeti.jordanInside _ then _ else _)
    rw [hΓ_eq, hcp]
  let q := (otherJordanRegion_props P₂).1.some
  have hq₁ : q ∈ P₁.otherJordanRegion := hreg_eq ▸ (otherJordanRegion_props P₂).1.some_mem
  rw [edgeSphericalWinding_eq_of_mem_otherJordanRegion P₁ hab₁ he₁ hq₁, hcp]
  let Q₁ := cycleComplementaryPath P₁.isSimpleCycle_surroundingCycle hab₁ he₁
  let Q₂ := cycleComplementaryPath P₂.isSimpleCycle_surroundingCycle (hsk hab₁) he₂
  obtain ⟨_, hQ₁_not, hQ₁_cov⟩ :=
    cycleComplementaryPath_spec P₁.isSimpleCycle_surroundingCycle hab₁ he₁
  obtain ⟨hQ₂_p, hQ₂_not, hQ₂_cov⟩ :=
    cycleComplementaryPath_spec P₂.isSimpleCycle_surroundingCycle (hsk hab₁) he₂
  let φH : skeleton G₁ ν₁ γ₁ →g skeleton G₂ ν₂ γ₂ := ⟨ι, fun h ↦ hsk h⟩
  let Q₁' : (skeleton G₂ ν₂ γ₂).Walk (ι b) (ι a) := Q₁.map φH
  have hQ₁'_range :
      range (walkPath (skeletonArc γ₁) Q₁) = range (walkPath (skeletonArc γ₂) Q₁') := by
    ext z; rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD₁.isPlanarDrawing_skeleton,
      ChenYuPlanar.mem_range_walkPath_iff_edges hD₂.isPlanarDrawing_skeleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨u, v, huv, he_uv, hz⟩)
      · exact Or.inl (hν b)
      · refine Or.inr ⟨ι u, ι v, hsk huv, ?_, harc_rng huv ▸ hz⟩
        rw [Walk.edges_map]; exact List.mem_map.mpr ⟨s(u, v), he_uv, rfl⟩
    · rintro (hz | ⟨u', v', huv', he_uv', hz⟩)
      · exact Or.inl (hz.trans (hν b).symm)
      · rw [Walk.edges_map, List.mem_map] at he_uv'
        obtain ⟨e₁, he₁_in, hEq⟩ := he_uv'; induction e₁ using Sym2.ind with | _ u v =>
        have huv := Q₁.edges_subset_edgeSet he₁_in
        rcases Sym2.eq_iff.mp hEq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inr ⟨u, v, huv, he₁_in, (harc_rng huv).symm ▸ hz⟩,
          Or.inr ⟨v, u, huv.symm, Sym2.eq_swap ▸ he₁_in, (harc_rng huv.symm).symm ▸ hz⟩]
  have hedges_Q : ∀ e, e ∈ Q₁'.edges ↔ e ∈ Q₂.edges := fun e ↦ by
    rw [Walk.edges_map, List.mem_map]; refine ⟨?_, fun hm₂ ↦ ?_⟩
    · rintro ⟨e₁, he₁_in, rfl⟩
      refine ((hQ₂_cov _).mp ((hCE e₁).mp ((hQ₁_cov e₁).mpr (Or.inr he₁_in)))).resolve_left
        fun hEq ↦ hQ₁_not (Sym2.map.injective hι (show Sym2.map ι e₁ = Sym2.map ι s(a, b) by
          simpa [φH] using hEq) ▸ he₁_in)
    · obtain ⟨k, hk, hEq⟩ := hsurr ▸ (hQ₂_cov e).mpr (Or.inr hm₂)
      let e₁ : Sym2 W := s(P₁.surroundingCycle[k]'(hlen ▸ hk),
        P₁.surroundingCycle[(k + 1) % P₁.surroundingCycle.length]'(Nat.mod_lt _
          P₁.isSimpleCycle_surroundingCycle.length_pos))
      have he₁_map : Sym2.map φH e₁ = e := by simpa [e₁, φH, List.getElem_map, hlen] using hEq.symm
      refine ⟨e₁, ((hQ₁_cov e₁).mp ⟨k, hlen ▸ hk, rfl⟩).resolve_left fun hEq₁ ↦ ?_, he₁_map⟩
      have hEq' : e = s(ι a, ι b) := by simpa [φH, hEq₁] using he₁_map.symm
      exact hQ₂_not (hEq' ▸ hm₂)
  have hcopy_eq : ((skeletonArc γ₁ hab₁).cast (hν a).symm (hν b).symm).trans
      ((walkPath (skeletonArc γ₁) Q₁).cast (hν b).symm (hν a).symm) =
      (edgeCycleClosedPath (skeletonArc γ₁) P₁.isSimpleCycle_surroundingCycle hab₁ he₁).cast
        (hν a).symm (hν a).symm := by ext t; rfl
  have hloop_copy : ∀ {z₁ z₂ : ℂ} (L : _root_.Path z₁ z₁) (hz : z₂ = z₁),
      closedPathLoop (L.cast hz hz) = closedPathLoop L := by rintro z₁ _ L rfl; rfl
  change loopWindingNumber (fun t ↦
      (closedPathLoop (edgeCycleClosedPath (skeletonArc γ₁) P₁.isSimpleCycle_surroundingCycle
        hab₁ he₁) t - crossingPoint hD₂ x₂) /
      (closedPathLoop (edgeCycleClosedPath (skeletonArc γ₁) P₁.isSimpleCycle_surroundingCycle
        hab₁ he₁) t - q)) = P₂.edgeSphericalWinding (hsk hab₁) he₂
  rw [← hloop_copy _ (hν a).symm, ← hcopy_eq, hγ hab₁]
  let δ₁ := (walkPath (skeletonArc γ₁) Q₁).cast (hν b).symm (hν a).symm
  let Γ₂ := ChenYuPlanar.cycleCurve ν₂ (skeletonArc γ₂) P₂.surroundingCycle
  have hp_not_Γ₂ : crossingPoint hD₂ x₂ ∉ Γ₂ := crossingPoint_notMem_surroundingCycleCurve P₂
  have hq_not_Γ₂ : q ∉ Γ₂ :=
    (otherJordanRegion_props P₂).2.2.2.1 (otherJordanRegion_props P₂).1.some_mem
  have hQ₂_sub : range (walkPath (skeletonArc γ₂) Q₂) ⊆ Γ₂ := by
    have hr := range_edgeCycleClosedPath hD₂.isPlanarDrawing_skeleton
      P₂.isSimpleCycle_surroundingCycle (hsk hab₁) he₂
    change range ((skeletonArc γ₂ (hsk hab₁)).trans (walkPath (skeletonArc γ₂) Q₂)) = Γ₂ at hr
    rw [← hr, _root_.Path.trans_range]; exact subset_union_right
  have hab₂_sub : range (skeletonArc γ₂ (hsk hab₁)) ⊆ Γ₂ :=
    ChenYuPlanar.edge_range_subset_cycleCurve (hsk hab₁) he₂
  refine loopWindingNumber_trans_eq_of_hasContinuousLogOn (skeletonArc γ₂ (hsk hab₁)) δ₁
    (walkPath (skeletonArc γ₂) Q₂) (continuousOn_sub_div_sub hab₂_sub hq_not_Γ₂)
    (ne_zero_sub_div_sub hab₂_sub hp_not_Γ₂ hq_not_Γ₂) ?_
  rw [(hcast_range _ (hν b).symm (hν a).symm).trans (hQ₁'_range.trans
    (range_walkPath_eq_of_edges_eq hD₂.isPlanarDrawing_skeleton Q₁' Q₂
      (hsk hab₁).ne.symm hedges_Q)), union_self]
  exact TauCeti.hasContinuousLogOn_sub_div_sub_range_of_injective_path
    (walkPath (skeletonArc γ₂) Q₂)
    (hD₂.isPlanarDrawing_skeleton.injective_walkPath hQ₂_p (hsk hab₁).ne.symm)
    (fun hm ↦ hp_not_Γ₂ (hQ₂_sub hm)) (fun hm ↦ hq_not_Γ₂ (hQ₂_sub hm))

end SphericalWinding
end Papers.arxiv_2412_18595
