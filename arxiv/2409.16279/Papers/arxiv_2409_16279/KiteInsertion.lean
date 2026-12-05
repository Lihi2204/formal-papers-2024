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

public import Papers.arxiv_2409_16279.Defs
public import Papers.arxiv_2409_16279.KiteShrink
public import Papers.arxiv_2409_16279.Planarisation

import PaperLib.Topology.Circle.Geodesic
import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.FirstHit
import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal
import PaperLib.Topology.SurfaceMappingClass.PlanarShortcut
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.JordanCurve.Path

/-!
# Kite-Edge Insertion in Planarised 1-Plane Graphs

Constructs uncrossed parallel kite edges between consecutive crossing endpoints in planarised
1-plane graphs and proves the kite-edge insertion and $\times$-crossing pinning theorems for
Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari, and Karthik Murali, *On 1-Planar Graphs with
Bounded Cop-Number* (`arXiv:2409.16279`), under standard Lean axioms:

1. **Single kite-edge arc construction (`exists_kiteEdge_arc`) & insertion
   (`insertSingleKiteEdge`)**: given a finite `PlanarizedOnePlane G`, a crossing `c : P.C`, and
   consecutive endpoints `a, b` of `P.quad c` with `G.Adj a b` and `¬ P.pGraph.Adj (.inl a)
   (.inl b)`, forms the 4-cycle Jordan curve through `c` and the crossing `c'` of `s(a, b)`, proves
   via local transverse separation that the other two half-edges at `c` lie on the same side of
   this 4-cycle, finds a single complementary face `F` adherent to the open corner path through `c`
   via the Schoenflies theorem and complex inversion, constructs disjoint radial accessibility arcs
   from `a` and `b` into `F` using shortcutting Jordan curves and local cyclic sectors, connects
   them by a simple polygonal path in `F`, and trims to an injective arc `γ_ab` avoiding the entire
   planar drawing on `(0, 1)`.
2. **Iterated kite-edge insertion (`exists_planarized_hasKiteEdges_on`,
   `exists_planarized_hasAllKiteEdges`)**: iteratively applies `insertSingleKiteEdge` on any set of
   non-$\times$-crossings (and in particular on all crossings of any `G` in $\hat{\mathcal{G}}$) to
   produce a `PlanarizedOnePlane G` where every targeted crossing has an uncrossed kite edge.
3. **Pinning $\times$-crossings (`exists_pin_subgraph_planarized_hasAllKiteEdges`)**: for any
   finite graph `G` with at most `k` $\times$-crossings, inserts kite edges at all
   non-$\times$-crossings and deletes one crossed edge per $\times$-crossing via
   `planarizedDeleteCrossings`, producing `m ≤ k` pinning vertices covering all deleted edges and a
   spanning subgraph `G' ≤ G` with an all-kite-edge planarisation.

## Main declarations

- `exists_kiteEdge_arc`: existence of an injective uncrossed kite-edge arc avoiding the drawing.
- `insertSingleKiteEdge`, `insertSingleKiteEdge_C`, `insertSingleKiteEdge_quad`,
  `insertSingleKiteEdge_ν`, `insertSingleKiteEdge_hasKiteEdge_of_hasKiteEdge`,
  `insertSingleKiteEdge_hasKiteEdge_self`: single kite-edge insertion and preservation API.
- `exists_planarized_hasKiteEdges_on`: iterated insertion of kite edges on a prescribed crossing
  subset.
- `exists_planarized_hasAllKiteEdges`: every finite graph in $\hat{\mathcal{G}}$ admits a
  `PlanarizedOnePlane G` satisfying `HasAllKiteEdges`.
- `exists_pin_subgraph_planarized_hasAllKiteEdges`: pinning at most `k` $\times$-crossings to
  obtain a spanning subgraph admitting a `PlanarizedOnePlane` with `HasAllKiteEdges`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16279

open Complex Function Metric Set Topology
open SimpleGraph (IsPlanarDrawing isCompact_planarDrawingSet mem_planarDrawingSet_iff
  planarDrawingSet)
open scoped unitInterval

universe u

/-! ### 1. Complex Inversion and One-Sided Strip Connectivity on the Unit Circle -/

section OneSidedStrip

/-- Reflection across the unit circle `z ↦ (conj z)⁻¹`, fixing `sphere 0 1` pointwise and
swapping `ball 0 1 \ {0}` with `(closedBall 0 1)ᶜ`. -/
private noncomputable def invConj (z : ℂ) : ℂ :=
  (starRingEnd ℂ z)⁻¹

private lemma norm_invConj (z : ℂ) : ‖invConj z‖ = ‖z‖⁻¹ := by simp [invConj]

private lemma invConj_eq_self_of_mem_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    invConj z = z := by
  have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  exact (eq_inv_of_mul_eq_one_left hmul).symm

private lemma continuousAt_invConj {z : ℂ} (hz : z ≠ 0) : ContinuousAt invConj z :=
  Complex.conjCLE.continuous.continuousAt.inv₀ (by simpa using hz)

private lemma mem_closure_image_of_continuousAt {f : ℂ → ℂ} {s : Set ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hz : z ∈ closure s) : f z ∈ closure (f '' s) :=
  mem_closure_iff_nhds.mpr fun _ hU ↦
    let ⟨y, hyU, hyS⟩ := mem_closure_iff_nhds.mp hz _ (hf.preimage_mem_nhds hU)
    ⟨f y, hyU, y, hyS, rfl⟩

private lemma isClosed_preimage_invConj_union_zero {S : Set ℂ} (hS : IsClosed S) :
    IsClosed (invConj ⁻¹' S ∪ {0}) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_cases hz0 : z = 0
  · exact Or.inr hz0
  · left
    rw [closure_union, isClosed_singleton.closure_eq] at hz
    have hcl : z ∈ closure (invConj ⁻¹' S) := hz.resolve_right hz0
    exact hS.closure_eq ▸ closure_mono (image_preimage_subset invConj S)
      (mem_closure_image_of_continuousAt (continuousAt_invConj hz0) hcl)

private lemma mem_closure_ball_inter_ball_of_mem_sphere {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1)
    {r : ℝ} (hr : 0 < r) : w ∈ closure (ball w r ∩ ball (0 : ℂ) 1) := by
  rw [Metric.mem_closure_iff]; intro ε hε
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  let δ : ℝ := min (min (ε / 2) (r / 2)) (1 / 2)
  have hδ0 : 0 < δ := lt_min (lt_min (half_pos hε) (half_pos hr)) (by norm_num)
  have hδε : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  let y : ℂ := ((1 - δ : ℝ) : ℂ) * w
  have hdist_wy : dist w y = δ := by
    rw [dist_eq_norm, show w - y = (δ : ℂ) * w by dsimp only [y]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0, hw_norm, mul_one]
  refine ⟨y, ⟨?_, ?_⟩, by rw [hdist_wy]; linarith⟩
  · rw [Metric.mem_ball, dist_comm, hdist_wy]; linarith
  · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith), hw_norm, mul_one]; linarith

/-- Inside one-sided strip lemma: a connected subset `A' ⊆ sphere 0 1` disjoint from closed `K'`
lies in the closure of a single connected component of `D'ᶜ` whenever `D' ∩ ball 0 1 ⊆ K'`. -/
private lemma exists_face_closure_of_sphere_arc_inside {A' K' D' : Set ℂ}
    (hA' : IsConnected A') (hA'_sph : A' ⊆ sphere (0 : ℂ) 1)
    (hK' : IsClosed K') (hdisj : Disjoint K' A') (hsub : D' ∩ ball (0 : ℂ) 1 ⊆ K') :
    ∃ z₀' ∈ ball (0 : ℂ) 1 \ D', A' ⊆ closure (connectedComponentIn D'ᶜ z₀') := by
  classical
  have hr_ex : ∀ w ∈ A', ∃ r : ℝ, 0 < r ∧ ball w r ⊆ K'ᶜ := fun w hw ↦
    Metric.isOpen_iff.mp hK'.isOpen_compl w (Set.disjoint_right.mp hdisj hw)
  choose r hr_pos hr_sub using hr_ex
  let W : ∀ w, w ∈ A' → Set ℂ := fun w hw ↦ ball w (r w hw) ∩ ball (0 : ℂ) 1
  have hW_sub : ∀ w (hw : w ∈ A'), W w hw ⊆ D'ᶜ := fun w hw z ⟨hzB, hz0⟩ hzD ↦
    hr_sub w hw hzB (hsub ⟨hzD, hz0⟩)
  have hW_cl : ∀ w (hw : w ∈ A'), w ∈ closure (W w hw) := fun w hw ↦
    mem_closure_ball_inter_ball_of_mem_sphere (hA'_sph hw) (hr_pos w hw)
  have hW_ne : ∀ w (hw : w ∈ A'), (W w hw).Nonempty := fun w hw ↦
    let ⟨y, hy, _⟩ := Metric.mem_closure_iff.mp (hW_cl w hw) 1 zero_lt_one; ⟨y, hy⟩
  choose z hzW using hW_ne
  let C : ∀ w, w ∈ A' → Set ℂ := fun w hw ↦ connectedComponentIn D'ᶜ (z w hw)
  have hW_sub_C : ∀ w (hw : w ∈ A'), W w hw ⊆ C w hw := fun w hw ↦
    ((convex_ball w (r w hw)).inter (convex_ball (0 : ℂ) 1)).isPreconnected
      |>.subset_connectedComponentIn (hzW w hw) (hW_sub w hw)
  obtain ⟨w₀, hw₀⟩ := hA'.nonempty
  let F' : Set ℂ := C w₀ hw₀
  have hC_const : ∀ w (hw : w ∈ A'), C w hw = F' := by
    let U₁ : Set ℂ := ⋃ (w : ℂ) (hw : w ∈ A') (_ : C w hw = F'), ball w (r w hw)
    let U₂ : Set ℂ := ⋃ (w : ℂ) (hw : w ∈ A') (_ : C w hw ≠ F'), ball w (r w hw)
    have hU₁ : IsOpen U₁ := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ isOpen_ball
    have hU₂ : IsOpen U₂ := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun _ ↦ isOpen_ball
    have hcov : A' ⊆ U₁ ∪ U₂ := fun w hw ↦ by
      by_cases hEq : C w hw = F'
      · exact Or.inl (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, mem_iUnion.mpr
          ⟨hEq, mem_ball_self (hr_pos w hw)⟩⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, mem_iUnion.mpr
          ⟨hEq, mem_ball_self (hr_pos w hw)⟩⟩⟩)
    intro w hw; by_contra hne
    obtain ⟨w', hw', hw'₁, hw'₂⟩ := hA'.isPreconnected U₁ U₂ hU₁ hU₂ hcov
      ⟨w₀, hw₀, mem_iUnion.mpr ⟨w₀, mem_iUnion.mpr ⟨hw₀, mem_iUnion.mpr
        ⟨rfl, mem_ball_self (hr_pos w₀ hw₀)⟩⟩⟩⟩
      ⟨w, hw, mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, mem_iUnion.mpr
        ⟨hne, mem_ball_self (hr_pos w hw)⟩⟩⟩⟩
    simp only [U₁, mem_iUnion] at hw'₁; obtain ⟨a, ha, haEq, hw'a⟩ := hw'₁
    simp only [U₂, mem_iUnion] at hw'₂; obtain ⟨b, hb, hbNe, hw'b⟩ := hw'₂
    obtain ⟨δ, hδ, hδsub⟩ :=
      Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_ball) w' ⟨hw'a, hw'b⟩
    obtain ⟨y, ⟨hyδ, hy0⟩, -⟩ := Metric.mem_closure_iff.mp
      (mem_closure_ball_inter_ball_of_mem_sphere (hA'_sph hw') hδ) 1 zero_lt_one
    have hy1_mem : y ∈ C a ha := hW_sub_C a ha ⟨(hδsub hyδ).1, hy0⟩
    have hy2_mem : y ∈ C b hb := hW_sub_C b hb ⟨(hδsub hyδ).2, hy0⟩
    have hy1 : C a ha = connectedComponentIn D'ᶜ y := connectedComponentIn_eq hy1_mem
    have hy2 : C b hb = connectedComponentIn D'ᶜ y := connectedComponentIn_eq hy2_mem
    exact hbNe (hy2.trans (hy1.symm.trans haEq))
  refine ⟨z w₀ hw₀, ⟨(hzW w₀ hw₀).2, hW_sub w₀ hw₀ (hzW w₀ hw₀)⟩, fun w hw ↦ ?_⟩
  have hsubF : W w hw ⊆ connectedComponentIn D'ᶜ (z w₀ hw₀) := by
    change W w hw ⊆ F'; rw [← hC_const w hw]; exact hW_sub_C w hw
  exact closure_mono hsubF (hW_cl w hw)

/-- Outside one-sided strip lemma, reduced to `exists_face_closure_of_sphere_arc_inside` via
reflection `invConj` across the unit circle. -/
private lemma exists_face_closure_of_sphere_arc_outside {A' K' D' : Set ℂ}
    (hA' : IsConnected A') (hA'_sph : A' ⊆ sphere (0 : ℂ) 1)
    (hK' : IsClosed K') (hdisj : Disjoint K' A') (hsub : D' ∩ (closedBall (0 : ℂ) 1)ᶜ ⊆ K') :
    ∃ z₀' ∈ (closedBall (0 : ℂ) 1)ᶜ \ D', A' ⊆ closure (connectedComponentIn D'ᶜ z₀') := by
  let K'' : Set ℂ := invConj ⁻¹' K' ∪ {0}
  let D'' : Set ℂ := invConj ⁻¹' D' ∪ {0}
  have hdisj'' : Disjoint K'' A' := Set.disjoint_left.mpr fun w hwK hwA ↦ by
    have hwsph := hA'_sph hwA
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hwsph
    rcases hwK with hwK | hw0'
    · exact Set.disjoint_left.mp hdisj
        (by simpa [invConj_eq_self_of_mem_sphere hwsph] using hwK) hwA
    · exact hw0 hw0'
  have hsub'' : D'' ∩ ball (0 : ℂ) 1 ⊆ K'' := by
    rintro z ⟨hzD | hz0, hzB⟩
    · by_cases h0 : z = 0
      · exact Or.inr h0
      · left; refine hsub ⟨hzD, ?_⟩
        rw [mem_compl_iff, mem_closedBall, dist_zero_right, norm_invConj, not_le]
        exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr
          (by rwa [Metric.mem_ball, dist_zero_right] at hzB)
    · exact Or.inr hz0
  obtain ⟨z₀'', ⟨hz₀''B, hz₀''D⟩, hcl''⟩ := exists_face_closure_of_sphere_arc_inside
    hA' hA'_sph (isClosed_preimage_invConj_union_zero hK') hdisj'' hsub''
  have hz₀''_ne : z₀'' ≠ 0 := fun h ↦ hz₀''D (Or.inr h)
  let z₀' : ℂ := invConj z₀''
  have hz₀'_out : z₀' ∈ (closedBall (0 : ℂ) 1)ᶜ := by
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, norm_invConj, not_le]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hz₀''_ne)).mpr
      (by rwa [Metric.mem_ball, dist_zero_right] at hz₀''B)
  have himg_sub : invConj '' connectedComponentIn D''ᶜ z₀'' ⊆ connectedComponentIn D'ᶜ z₀' := by
    have hcont : ContinuousOn invConj (connectedComponentIn D''ᶜ z₀'') := fun x hx ↦
      (continuousAt_invConj fun h0 ↦ connectedComponentIn_subset D''ᶜ z₀'' hx (Or.inr h0))
        |>.continuousWithinAt
    refine (isPreconnected_connectedComponentIn.image invConj hcont).subset_connectedComponentIn
      ⟨z₀'', mem_connectedComponentIn hz₀''D, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩ hxD'
    exact connectedComponentIn_subset D''ᶜ z₀'' hx (Or.inl hxD')
  refine ⟨z₀', ⟨hz₀'_out, fun h ↦ hz₀''D (Or.inl h)⟩, fun w hw ↦ ?_⟩
  have hwsph := hA'_sph hw
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hwsph
  have hwcl := mem_closure_image_of_continuousAt (continuousAt_invConj hw0) (hcl'' hw)
  rw [invConj_eq_self_of_mem_sphere hwsph] at hwcl
  exact closure_mono himg_sub hwcl

end OneSidedStrip

/-! ### 2. Circle Arc Calculus and Local Vertex-Sector Accessibility -/

section VertexAccessibility

private lemma circlePath_range_union_compl {x y : Circle} (hxy : x ≠ y) :
    range (Circle.path x y) ∪ range (Circle.path y x) = univ :=
  univ_subset_iff.mp <| (Circle.path_image_Ioc_union hxy).symm.subset.trans <|
    union_subset_union (image_subset_range _ _) (image_subset_range _ _)

private lemma circlePath_mem_Ioo_or_endpoints {x y z : Circle} (hxy : x ≠ y)
    (hz : z ∈ range (Circle.path x y)) :
    z ∈ Circle.path x y '' Ioo (0 : I) 1 ∨ z = x ∨ z = y := by
  by_cases hzx : z = x
  · exact Or.inr (Or.inl hzx)
  · by_cases hzy : z = y
    · exact Or.inr (Or.inr hzy)
    · exact Or.inl ((_root_.Path.range_sdiff_endpoints_eq_image_Ioo
        (Circle.path_injective_of_ne hxy)) ▸ ⟨hz, fun hm ↦ hm.elim hzx hzy⟩)

private lemma circlePath_range_union_of_strictCyclic {x y z : Circle}
    (h : Circle.IsStrictCyclicTriple x y z) :
    range (Circle.path x y) ∪ range (Circle.path y z) = range (Circle.path x z) ∧
    range (Circle.path x y) ∩ range (Circle.path y z) = {y} := by
  have hxy := h.ne_one_two; have hyz := h.ne_two_three; have hxz := h.ne_three_one.symm
  have hsub_xy : range (Circle.path x y) ⊆ range (Circle.path x z) := fun w hw ↦ by
    rcases circlePath_mem_Ioo_or_endpoints hxy hw with hwIoo | hwx | hwy
    · have hxyw : Circle.IsStrictCyclicTriple x w y :=
        Circle.isStrictCyclicTriple_iff.mpr ⟨hxy, hwIoo⟩
      exact image_subset_range _ _ (Circle.isStrictCyclicTriple_iff.mp (hxyw.trans h)).2
    · exact hwx ▸ (Circle.path x z).source_mem_range
    · exact hwy ▸ image_subset_range _ _ (Circle.isStrictCyclicTriple_iff.mp h).2
  have hsub_yz : range (Circle.path y z) ⊆ range (Circle.path x z) := fun w hw ↦ by
    rcases circlePath_mem_Ioo_or_endpoints hyz hw with hwIoo | hwy | hwz
    · have hywz : Circle.IsStrictCyclicTriple y w z :=
        Circle.isStrictCyclicTriple_iff.mpr ⟨hyz, hwIoo⟩
      have hxw : Circle.IsStrictCyclicTriple x w z :=
        (h.rotate.rotate.trans hywz.rotate.rotate).rotate
      exact image_subset_range _ _ (Circle.isStrictCyclicTriple_iff.mp hxw).2
    · exact hwy ▸ image_subset_range _ _ (Circle.isStrictCyclicTriple_iff.mp h).2
    · exact hwz ▸ (Circle.path x z).target_mem_range
  refine ⟨Subset.antisymm (union_subset hsub_xy hsub_yz) fun w hw ↦ ?_,
    Subset.antisymm (fun w ⟨hw1, hw2⟩ ↦ ?_)
      (singleton_subset_iff.mpr ⟨(Circle.path x y).target_mem_range,
        (Circle.path y z).source_mem_range⟩)⟩
  · rcases circlePath_mem_Ioo_or_endpoints hxz hw with hwIoo | hwx | hwz
    · by_cases hwy : w = y
      · exact Or.inl (hwy ▸ (Circle.path x y).target_mem_range)
      · have hxwz : Circle.IsStrictCyclicTriple x w z :=
          Circle.isStrictCyclicTriple_iff.mpr ⟨hxz, hwIoo⟩
        rcases Circle.isStrictCyclicTriple_or_swap_of_ne hxy (Ne.symm hwy) hxwz.ne_one_two.symm with
          hxyw | hxwy
        · right
          have h1 := (Circle.isStrictCyclicTriple_iff_angleDiff_add.mp hxyw).2.2.2
          have h2 := (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hxwz).2
          have h3 := (Circle.isStrictCyclicTriple_iff_angleDiff_add.mp h).2.2.2
          have hywz : Circle.IsStrictCyclicTriple y w z :=
            Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
              ⟨Circle.angleDiff_pos (Ne.symm hwy), by linarith⟩
          exact image_subset_range _ _ (Circle.isStrictCyclicTriple_iff.mp hywz).2
        · exact Or.inl (image_subset_range _ _ (Circle.isStrictCyclicTriple_iff.mp hxwy).2)
    · exact Or.inl (hwx ▸ (Circle.path x y).source_mem_range)
    · exact Or.inr (hwz ▸ (Circle.path y z).target_mem_range)
  · by_contra hwy
    rcases circlePath_mem_Ioo_or_endpoints hxy hw1 with hw1' | hwx | hwy'
    · rcases circlePath_mem_Ioo_or_endpoints hyz hw2 with hw2' | hwy'' | hwz
      · have h1 : Circle.IsStrictCyclicTriple x w y :=
          Circle.isStrictCyclicTriple_iff.mpr ⟨hxy, hw1'⟩
        have h2 : Circle.IsStrictCyclicTriple y w z :=
          Circle.isStrictCyclicTriple_iff.mpr ⟨hyz, hw2'⟩
        exact (h2.trans h.rotate).asymm h1
      · exact hwy hwy''
      · exact h.asymm (Circle.isStrictCyclicTriple_iff.mpr ⟨hxy, hwz ▸ hw1'⟩).rotate
    · rcases circlePath_mem_Ioo_or_endpoints hyz hw2 with hw2' | hwy'' | hwz
      · exact h.rotate.asymm (Circle.isStrictCyclicTriple_iff.mpr ⟨hyz, hwx ▸ hw2'⟩).rotate
      · exact hxy (hwx.symm.trans hwy'')
      · exact hxz (hwx.symm.trans hwz)
    · exact hwy hwy'

private lemma subpath_zero_apply_mul {x y : ℂ} (γ : _root_.Path x y) (s t : I) :
    γ.subpath 0 s t = γ ⟨(t : ℝ) * (s : ℝ), mul_nonneg t.2.1 s.2.1,
      by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩ := by
  have h : (γ.subpath 0 s) t = γ (Icc.convexComb (0 : I) s t) :=
    congrFun (_root_.Path.coe_subpath γ 0 s) t
  rw [h]; congr 1; apply Subtype.ext; simp [Icc.coe_convexComb]

private lemma subpath_zero_image_Ico {x y : ℂ} (γ : _root_.Path x y) {s : I} (hs : (0 : I) < s) :
    γ.subpath 0 s '' Ico (0 : I) 1 = γ '' Ico 0 s := by
  have hs0 : (0 : ℝ) < (s : ℝ) := hs
  ext z; constructor
  · rintro ⟨t, ⟨-, ht1⟩, rfl⟩
    rw [subpath_zero_apply_mul]
    exact ⟨_, ⟨Subtype.mk_le_mk.mpr (mul_nonneg t.2.1 hs0.le),
      Subtype.mk_lt_mk.mpr (by nlinarith [show (t : ℝ) < 1 from ht1])⟩, rfl⟩
  · rintro ⟨t, ⟨-, hts⟩, rfl⟩
    have htv : (t : ℝ) / (s : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.2.1 hs0.le, (div_le_one hs0).mpr hts.le⟩
    refine ⟨⟨(t : ℝ) / (s : ℝ), htv⟩,
      ⟨Subtype.mk_le_mk.mpr htv.1, Subtype.mk_lt_mk.mpr ((div_lt_one hs0).mpr hts)⟩, ?_⟩
    rw [subpath_zero_apply_mul]; congr 1; apply Subtype.ext; exact div_mul_cancel₀ _ hs0.ne'

private lemma subpath_zero_image_Ioo {x y : ℂ} (γ : _root_.Path x y) {s : I} (hs : (0 : I) < s) :
    γ.subpath 0 s '' Ioo (0 : I) 1 = γ '' Ioo 0 s := by
  have hs0 : (0 : ℝ) < (s : ℝ) := hs
  ext z; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [subpath_zero_apply_mul]
    exact ⟨_, ⟨Subtype.mk_lt_mk.mpr (mul_pos ht0 hs0),
      Subtype.mk_lt_mk.mpr (by nlinarith [show (t : ℝ) < 1 from ht1])⟩, rfl⟩
  · rintro ⟨t, ⟨ht0, hts⟩, rfl⟩
    have htv : (t : ℝ) / (s : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.2.1 hs0.le, (div_le_one hs0).mpr hts.le⟩
    refine ⟨⟨(t : ℝ) / (s : ℝ), htv⟩,
      ⟨Subtype.mk_lt_mk.mpr (div_pos ht0 hs0), Subtype.mk_lt_mk.mpr ((div_lt_one hs0).mpr hts)⟩,
      ?_⟩
    rw [subpath_zero_apply_mul]; congr 1; apply Subtype.ext; exact div_mul_cancel₀ _ hs0.ne'

private lemma path_target_mem_closure_Ioo {x y : ℂ} (γ : _root_.Path x y) :
    y ∈ closure (γ '' Ioo (0 : I) 1) := by
  refine image_closure_subset_closure_image γ.continuous ⟨1, ?_, γ.target⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  refine ⟨⟨1 - δ, by linarith, by linarith⟩,
    ⟨Subtype.mk_lt_mk.mpr (by linarith), Subtype.mk_lt_mk.mpr (by linarith)⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, Icc.coe_one]
  change |1 - (1 - δ)| < ε
  rw [sub_sub_cancel, abs_of_pos hδ0]; linarith

/-- Given a Jordan curve `P'` enclosing `v`, `d ≥ 2` spokes `sp i : Path v (tip i)` meeting `P'`
solely at pairwise distinct points `tip i ∈ P'` and exhausting `jordanInside P' ∩ D`, and a
distinguished spoke `i₀` with `sp i₀ '' (0, 1) ⊆ closure F`, there exists a sector Jordan curve `K`
through `v` with `jordanInside K ⊆ F ∩ jordanInside P'`. -/
private lemma exists_sector_jordanCurve_of_vertex_spokes {d : ℕ} (hd : 2 ≤ d) {v : ℂ}
    {P' D : Set ℂ} (hP' : TauCeti.IsJordanCurve P') (hvP' : v ∈ TauCeti.jordanInside P')
    (tip : Fin d → ℂ) (sp : ∀ i : Fin d, _root_.Path v (tip i))
    (hsp_inj : ∀ i, Injective (sp i)) (htip_mem : ∀ i, tip i ∈ P') (htip_inj : Injective tip)
    (hsp_in : ∀ i, sp i '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside P')
    (hsp_P' : ∀ i, range (sp i) ∩ P' = {tip i})
    (hsp_disj : Pairwise fun i j ↦ range (sp i) ∩ range (sp j) = {v})
    (hloc : TauCeti.jordanInside P' ∩ D = ⋃ i : Fin d, sp i '' Ico (0 : I) 1)
    {z₀ : ℂ} (i₀ : Fin d)
    (hcl : sp i₀ '' Ioo (0 : I) 1 ⊆ closure (connectedComponentIn Dᶜ z₀)) :
    ∃ K : Set ℂ, TauCeti.IsJordanCurve K ∧ v ∈ K ∧
      TauCeti.jordanInside K ⊆ connectedComponentIn Dᶜ z₀ ∧
      TauCeti.jordanInside K ⊆ TauCeti.jordanInside P' := by
  classical
  let F : Set ℂ := connectedComponentIn Dᶜ z₀
  obtain ⟨eP⟩ := TauCeti.isJordanCurve_iff.mp hP'
  let emb : Circle → ℂ := fun x ↦ (eP.symm x : ℂ)
  have hemb_cont : Continuous emb := continuous_subtype_val.comp eP.symm.continuous
  have hemb_inj : Injective emb := Subtype.val_injective.comp eP.symm.injective
  have hemb_mem : ∀ x : Circle, emb x ∈ P' := fun x ↦ (eP.symm x).2
  have hemb_range : range emb = P' :=
    Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact hemb_mem x) fun z hz ↦
      ⟨eP ⟨z, hz⟩, congrArg Subtype.val (eP.symm_apply_apply ⟨z, hz⟩)⟩
  let p : Fin d → Circle := fun i ↦ eP ⟨tip i, htip_mem i⟩
  have hp_eq : ∀ i, emb (p i) = tip i := fun i ↦
    congrArg Subtype.val (eP.symm_apply_apply ⟨tip i, htip_mem i⟩)
  have hp_inj : Injective p := fun i j h ↦ htip_inj (by rw [← hp_eq i, ← hp_eq j, h])
  let arc (a b : Fin d) : _root_.Path (tip a) (tip b) :=
    ((Circle.path (p a) (p b)).map hemb_cont).cast (hp_eq a).symm (hp_eq b).symm
  have harc_inj : ∀ {a b : Fin d}, a ≠ b → Injective (arc a b) := fun {a b} hab ↦
    (Circle.path (p a) (p b)).injective_map_of_injective
      (Circle.path_injective_of_ne (hp_inj.ne hab)) hemb_cont hemb_inj
  have harc_range : ∀ a b : Fin d, range (arc a b) = emb '' range (Circle.path (p a) (p b)) :=
    fun a b ↦ range_comp emb (Circle.path (p a) (p b))
  have harc_sub : ∀ a b : Fin d, range (arc a b) ⊆ P' := fun a b ↦ by
    rw [harc_range]; rintro _ ⟨x, -, rfl⟩; exact hemb_mem x
  have harc_union : ∀ {a b : Fin d}, a ≠ b → range (arc a b) ∪ range (arc b a) = P' :=
    fun hab ↦ by
      rw [harc_range, harc_range, ← image_union, circlePath_range_union_compl (hp_inj.ne hab),
        image_univ, hemb_range]
  have harc_inter : ∀ {a b : Fin d}, a ≠ b → range (arc a b) ∩ range (arc b a) = {tip a, tip b} :=
    fun hab ↦ by
      rw [harc_range, harc_range, ← image_inter hemb_inj,
        Circle.range_path_inter_range_path (hp_inj.ne hab), image_pair, hp_eq _, hp_eq _]
  let sec (a b : Fin d) : Set ℂ := range (arc a b) ∪ (range (sp a) ∪ range (sp b))
  have hsec_split : ∀ {a b : Fin d} (hab : a ≠ b),
      TauCeti.IsJordanCurve (sec a b) ∧ TauCeti.IsJordanCurve (sec b a) ∧
      Disjoint (TauCeti.jordanInside (sec a b)) (TauCeti.jordanInside (sec b a)) ∧
      TauCeti.jordanInside P' \ (range (sp a) ∪ range (sp b)) =
        TauCeti.jordanInside (sec a b) ∪ TauCeti.jordanInside (sec b a) ∧
      TauCeti.jordanInside (sec a b) ⊆ TauCeti.jordanInside P' := by
    intro a b hab
    let cc : _root_.Path (tip a) (tip b) := (sp a).symm.trans (sp b)
    have hcc_range : range cc = range (sp a) ∪ range (sp b) := by
      simp only [cc, _root_.Path.trans_range, _root_.Path.symm_range]
    have hcc_inj : Injective cc := TauCeti.injective_path_trans_of_inter_singleton
      ((_root_.Path.injective_symm_iff _).mpr (hsp_inj a)) (hsp_inj b)
      (by rw [_root_.Path.symm_range]; exact hsp_disj hab)
    have hcc_P' : range cc ∩ P' = {tip a, tip b} := by
      rw [hcc_range, union_inter_distrib_right, hsp_P' a, hsp_P' b]; rfl
    have hcc_int : cc '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside P' := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hnotP' : cc t ∉ P' := fun hp ↦ (hcc_P'.subset ⟨mem_range_self t, hp⟩).elim
        (fun h ↦ ht0.ne' (hcc_inj (h.trans cc.source.symm)))
        (fun h ↦ ht1.ne (hcc_inj (h.trans cc.target.symm)))
      have hfill_sp : ∀ k, range (sp k) ⊆ TauCeti.filledHull P' := fun k ↦ by
        rintro _ ⟨s, rfl⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.2 with rfl | rfl | hs
        · rw [(sp k).source]; exact TauCeti.jordanInside_subset_filledHull P' hvP'
        · rw [(sp k).target]; exact TauCeti.subset_filledHull (htip_mem k)
        · exact TauCeti.jordanInside_subset_filledHull P' (hsp_in k ⟨s, hs, rfl⟩)
      exact TauCeti.mem_jordanInside_iff.mpr
        ⟨(hcc_range ▸ mem_range_self t).elim (fun h ↦ hfill_sp a h) (fun h ↦ hfill_sp b h), hnotP'⟩
    have hcc_arc : ∀ (α : _root_.Path (tip a) (tip b)),
        range α ⊆ P' → range cc ∩ range α = {tip a, tip b} := fun α hα ↦
      Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hcc_P'.subset ⟨h1, hα h2⟩)
        (by rintro z (rfl | rfl)
            · exact ⟨cc.source_mem_range, α.source_mem_range⟩
            · exact ⟨cc.target_mem_range, α.target_mem_range⟩)
    have htriad : TauCeti.IsThetaTriad (arc a b) cc (arc b a).symm :=
      TauCeti.isThetaTriad_iff.mpr ⟨harc_inj hab, hcc_inj,
        (_root_.Path.injective_symm_iff _).mpr (harc_inj hab.symm),
        by rw [inter_comm]; exact hcc_arc (arc a b) (harc_sub a b),
        hcc_arc (arc b a).symm (by rw [_root_.Path.symm_range]; exact harc_sub b a),
        by rw [_root_.Path.symm_range]; exact harc_inter hab⟩
    have houter : range (arc a b) ∪ range (arc b a).symm = P' := by
      rw [_root_.Path.symm_range]; exact harc_union hab
    have hcross : cc '' Ioo (0 : I) 1 ⊆
        TauCeti.filledHull (range (arc a b) ∪ range (arc b a).symm) \
          (range (arc a b) ∪ range (arc b a).symm) := by
      rw [houter, ← TauCeti.jordanInside_def]; exact hcc_int
    have hsecba : range (arc b a) ∪ (range (sp a) ∪ range (sp b)) = sec b a := by
      simp only [sec, union_comm (range (sp a)) (range (sp b))]
    have hdisj := htriad.disjoint_inside_of_crosscut hcross
    have hsplit := htriad.inside_sdiff_range_eq_union_of_crosscut hcross
    simp only [← TauCeti.jordanInside_def] at hdisj hsplit
    rw [_root_.Path.symm_range, hcc_range, hsecba] at hdisj
    rw [houter, _root_.Path.symm_range, hcc_range, hsecba] at hsplit
    exact ⟨by simpa [sec, hcc_range] using htriad.isJordanCurve_union_left,
      by have h := htriad.symm₂₃.isJordanCurve_union_mid; rwa [_root_.Path.symm_range, hcc_range,
        hsecba] at h,
      hdisj, hsplit, fun z hz ↦ (hsplit.symm.subset (Or.inl hz)).1⟩
  have hspoke_side : ∀ {a b j : Fin d} (hab : a ≠ b), j ≠ a → j ≠ b →
      (tip j ∈ range (arc a b) → sp j '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside (sec a b)) ∧
      (tip j ∉ range (arc a b) → sp j '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside (sec b a)) := by
    intro a b j hab hja hjb
    obtain ⟨hJab, hJba, hdisj, hsplit, hsub_ab⟩ := hsec_split hab
    obtain ⟨_, _, _, _, hsub_ba⟩ := hsec_split hab.symm
    have hspj_in : sp j '' Ioo (0 : I) 1 ⊆
        TauCeti.jordanInside (sec a b) ∪ TauCeti.jordanInside (sec b a) := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine hsplit.subset ⟨hsp_in j ⟨t, ⟨ht0, ht1⟩, rfl⟩, ?_⟩
      rintro (ha | hb)
      · exact ht0.ne' (hsp_inj j ((hsp_disj hja).subset ⟨mem_range_self t, ha⟩ |>.trans
          (sp j).source.symm))
      · exact ht0.ne' (hsp_inj j ((hsp_disj hjb).subset ⟨mem_range_self t, hb⟩ |>.trans
          (sp j).source.symm))
    have hside := ((isConnected_Ioo (zero_lt_one (α := I))).image (sp j)
      (sp j).continuous.continuousOn).isPreconnected.subset_or_subset
        hJab.isOpen_jordanInside hJba.isOpen_jordanInside hdisj hspj_in
    have htip_not_sp : tip j ∉ range (sp a) ∪ range (sp b) := by
      rintro (ha | hb)
      · exact hja (htip_inj ((hsp_P' a).subset ⟨ha, htip_mem j⟩))
      · exact hjb (htip_inj ((hsp_P' b).subset ⟨hb, htip_mem j⟩))
    have htip_not_inP' : tip j ∉ TauCeti.jordanInside P' :=
      fun h ↦ (TauCeti.mem_jordanInside_iff.mp h).2 (htip_mem j)
    refine ⟨fun hmem ↦ hside.resolve_right fun hsub ↦ ?_,
      fun hnot ↦ hside.resolve_left fun hsub ↦ ?_⟩
    · have hcl_j : tip j ∈ TauCeti.filledHull (sec b a) :=
        hJba.closure_jordanInside ▸ closure_mono hsub (path_target_mem_closure_Ioo (sp j))
      have hmem_sec : tip j ∈ sec b a :=
        ((TauCeti.jordanInside_union_self (sec b a)).symm.subset hcl_j).resolve_left
          (fun h ↦ htip_not_inP' (hsub_ba h))
      rcases hmem_sec with harc | hsp
      · rcases (harc_inter hab).subset ⟨hmem, harc⟩ with hEq | hEq
        · exact hja (htip_inj hEq)
        · exact hjb (htip_inj hEq)
      · exact htip_not_sp (hsp.elim Or.inr Or.inl)
    · have hcl_j : tip j ∈ TauCeti.filledHull (sec a b) :=
        hJab.closure_jordanInside ▸ closure_mono hsub (path_target_mem_closure_Ioo (sp j))
      have hmem_sec : tip j ∈ sec a b :=
        ((TauCeti.jordanInside_union_self (sec a b)).symm.subset hcl_j).resolve_left
          (fun h ↦ htip_not_inP' (hsub_ab h))
      exact hmem_sec.elim hnot htip_not_sp
  let others : Finset (Fin d) := Finset.univ.erase i₀
  have hothers_ne : others.Nonempty := by
    by_cases h0 : (⟨0, by omega⟩ : Fin d) = i₀
    · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩⟩
      have := congrArg Fin.val (h.trans h0.symm); norm_num at this
    · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩⟩
  obtain ⟨iR, hiR_mem, hiR_min⟩ :=
    others.exists_min_image (fun i ↦ Circle.angleDiff (p i₀) (p i)) hothers_ne
  obtain ⟨iL, hiL_mem, hiL_max⟩ :=
    others.exists_max_image (fun i ↦ Circle.angleDiff (p i₀) (p i)) hothers_ne
  have hiR_ne : iR ≠ i₀ := (Finset.mem_erase.mp hiR_mem).1
  have hiL_ne : iL ≠ i₀ := (Finset.mem_erase.mp hiL_mem).1
  have hθ_inj : Injective (fun i : Fin d ↦ Circle.angleDiff (p i₀) (p i)) := fun a b hEq ↦ by
    dsimp only at hEq; apply hp_inj
    rw [← Circle.exp_angleDiff_mul (x := p i₀) (y := p a),
      ← Circle.exp_angleDiff_mul (x := p i₀) (y := p b), hEq]
  let zMid : ℂ := sp i₀ ⟨1 / 2, by norm_num, by norm_num⟩
  have hzMid_Ioo : zMid ∈ sp i₀ '' Ioo (0 : I) 1 :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, rfl⟩
  have hfinish : ∀ (K : Set ℂ), TauCeti.IsJordanCurve K → v ∈ K →
      TauCeti.jordanInside K ⊆ TauCeti.jordanInside P' →
      Disjoint (TauCeti.jordanInside K) D → (TauCeti.jordanInside K ∩ F).Nonempty →
      ∃ K' : Set ℂ, TauCeti.IsJordanCurve K' ∧ v ∈ K' ∧
        TauCeti.jordanInside K' ⊆ F ∧ TauCeti.jordanInside K' ⊆ TauCeti.jordanInside P' := by
    intro K hJK hvK hK_in hK_disj ⟨y, hyK, hyF⟩
    refine ⟨K, hJK, hvK, ?_, hK_in⟩
    dsimp only [F] at hyF ⊢; rw [connectedComponentIn_eq hyF]
    exact hJK.isConnected_jordanInside.isPreconnected.subset_connectedComponentIn hyK
      (fun z hz hD ↦ Set.disjoint_left.mp hK_disj hz hD)
  by_cases hRL : iR = iL
  · have hall : ∀ j : Fin d, j = i₀ ∨ j = iR := fun j ↦ by
      by_cases hj : j = i₀
      · exact Or.inl hj
      · right; have hj_mem : j ∈ others := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        exact hθ_inj (le_antisymm (hRL ▸ hiL_max j hj_mem) (hiR_min j hj_mem))
    obtain ⟨hJ1, hJ2, _, hsplit, hsub1⟩ := hsec_split hiR_ne.symm
    obtain ⟨_, _, _, _, hsub2⟩ := hsec_split hiR_ne
    have hdisj_D : ∀ {U : Set ℂ}, U ⊆ TauCeti.jordanInside P' \ (range (sp i₀) ∪ range (sp iR)) →
        Disjoint U D := fun {U} hU ↦ Set.disjoint_left.mpr fun z hzU hzD ↦ by
      obtain ⟨j, t, -, rfl⟩ := mem_iUnion.mp (hloc.subset ⟨(hU hzU).1, hzD⟩)
      exact (hall j).elim (fun h ↦ (hU hzU).2 (Or.inl (h ▸ mem_range_self t)))
        (fun h ↦ (hU hzU).2 (Or.inr (h ▸ mem_range_self t)))
    have hzMid_mem : zMid ∈ TauCeti.jordanInside P' \ range (sp iR) := by
      refine ⟨hsp_in i₀ hzMid_Ioo, fun hmem ↦ ?_⟩
      have h0 : (⟨1 / 2, by norm_num, by norm_num⟩ : I) = 0 :=
        hsp_inj i₀ (((hsp_disj hiR_ne.symm).subset ⟨mem_range_self _, hmem⟩).trans
          (sp i₀).source.symm)
      have := congrArg Subtype.val h0; norm_num at this
    obtain ⟨y, ⟨hyP', hyNotR⟩, hyF⟩ := _root_.mem_closure_iff.mp (hcl hzMid_Ioo) _
      (hP'.isOpen_jordanInside.sdiff (isCompact_range (sp iR).continuous).isClosed) hzMid_mem
    have hyNot0 : y ∉ range (sp i₀) := fun ⟨t, ht⟩ ↦ by
      have ht1 : t < 1 := lt_of_le_of_ne t.2.2 fun ht1 ↦ by
        have hEq : y = tip i₀ := ht.symm.trans (ht1 ▸ (sp i₀).target)
        exact (TauCeti.mem_jordanInside_iff.mp hyP').2 (hEq ▸ htip_mem i₀)
      exact connectedComponentIn_subset Dᶜ z₀ hyF
        (hloc.symm.subset (mem_iUnion.mpr ⟨i₀, t, ⟨t.2.1, ht1⟩, ht⟩)).2
    rcases (hsplit ▸ ⟨hyP', fun h ↦ h.elim hyNot0 hyNotR⟩ :
        y ∈ TauCeti.jordanInside (sec i₀ iR) ∪ TauCeti.jordanInside (sec iR i₀)) with hy1 | hy2
    · exact hfinish (sec i₀ iR) hJ1 (Or.inr (Or.inl (sp i₀).source_mem_range)) hsub1
        (hdisj_D (subset_union_left.trans hsplit.symm.subset)) ⟨y, hy1, hyF⟩
    · exact hfinish (sec iR i₀) hJ2 (Or.inr (Or.inr (sp i₀).source_mem_range)) hsub2
        (hdisj_D (subset_union_right.trans hsplit.symm.subset)) ⟨y, hy2, hyF⟩
  · have hθ_lt : Circle.angleDiff (p i₀) (p iR) < Circle.angleDiff (p i₀) (p iL) :=
      lt_of_le_of_ne (hiR_min iL hiL_mem) (fun hEq ↦ hRL (hθ_inj hEq))
    have hcyc0 : Circle.IsStrictCyclicTriple (p i₀) (p iR) (p iL) :=
      Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
        ⟨Circle.angleDiff_pos (hp_inj.ne hiR_ne.symm), hθ_lt⟩
    have hcycL : Circle.IsStrictCyclicTriple (p iL) (p i₀) (p iR) := hcyc0.rotate.rotate
    have hLR : iL ≠ iR := fun h ↦ hRL h.symm
    obtain ⟨hJS2, _, hdisj_S2, _, hS2_inP'⟩ := hsec_split hLR
    have hsp0_in_S2 : sp i₀ '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside (sec iL iR) :=
      (hspoke_side hLR hiL_ne.symm hiR_ne.symm).1 <| by
        rw [harc_range, ← hp_eq i₀]
        exact mem_image_of_mem emb
          (image_subset_range _ _ (Circle.isStrictCyclicTriple_iff.mp hcycL).2)
    have hother_not_arcLR : ∀ j : Fin d, j ≠ iL → j ≠ i₀ → j ≠ iR →
        tip j ∉ range (arc iL iR) := fun j hjL hj0 hjR hmem ↦ by
      have hj_o : j ∈ others := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩
      have h1 : Circle.angleDiff (p i₀) (p iR) < Circle.angleDiff (p i₀) (p j) :=
        lt_of_le_of_ne (hiR_min j hj_o) (fun h ↦ hjR (hθ_inj h).symm)
      have h2 : Circle.angleDiff (p i₀) (p j) < Circle.angleDiff (p i₀) (p iL) :=
        lt_of_le_of_ne (hiL_max j hj_o) (fun h ↦ hjL (hθ_inj h))
      have h0Rj : Circle.IsStrictCyclicTriple (p i₀) (p iR) (p j) :=
        Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨Circle.angleDiff_pos (hp_inj.ne hiR_ne.symm), h1⟩
      have ha1 := (Circle.isStrictCyclicTriple_iff_angleDiff_add.mp h0Rj).2.2.2
      have ha2 := (Circle.isStrictCyclicTriple_iff_angleDiff_add.mp hcyc0).2.2.2
      have hRjL : Circle.IsStrictCyclicTriple (p iR) (p j) (p iL) :=
        Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨Circle.angleDiff_pos (hp_inj.ne hjR.symm), by linarith⟩
      rw [harc_range, ← hp_eq j] at hmem
      obtain ⟨w, hw, hwEq⟩ := hmem
      rcases circlePath_mem_Ioo_or_endpoints (hp_inj.ne hLR) (hemb_inj hwEq ▸ hw) with
        hIoo | hEq | hEq
      · exact Set.disjoint_left.mp (Circle.disjoint_path_image_Ioo (hp_inj.ne hLR)) hIoo
          (Circle.isStrictCyclicTriple_iff.mp hRjL).2
      · exact hjL (hp_inj hEq)
      · exact hjR (hp_inj hEq)
    have ⟨harc_un, harc_in⟩ := circlePath_range_union_of_strictCyclic hcycL
    have harc_cat_un : range (arc iL i₀) ∪ range (arc i₀ iR) = range (arc iL iR) := by
      rw [harc_range, harc_range, harc_range, ← image_union, harc_un]
    have harc_cat_in : range (arc iL i₀) ∩ range (arc i₀ iR) = {tip i₀} := by
      rw [harc_range, harc_range, ← image_inter hemb_inj, harc_in, image_singleton, hp_eq]
    let α₁ : _root_.Path v (tip i₀) := (sp iL).trans (arc iL i₀)
    let α₂ : _root_.Path v (tip i₀) := (sp iR).trans (arc i₀ iR).symm
    have hα₁_inj : Injective α₁ := TauCeti.injective_path_trans_of_inter_singleton (hsp_inj iL)
      (harc_inj hiL_ne)
      (Subset.antisymm (fun z ⟨h1, h2⟩ ↦ (hsp_P' iL).subset ⟨h1, harc_sub iL i₀ h2⟩)
        (singleton_subset_iff.mpr ⟨(sp iL).target_mem_range, (arc iL i₀).source_mem_range⟩))
    have hα₂_inj : Injective α₂ := TauCeti.injective_path_trans_of_inter_singleton (hsp_inj iR)
      ((_root_.Path.injective_symm_iff _).mpr (harc_inj hiR_ne.symm))
      (by rw [_root_.Path.symm_range]
          exact Subset.antisymm (fun z ⟨h1, h2⟩ ↦ (hsp_P' iR).subset ⟨h1, harc_sub i₀ iR h2⟩)
            (singleton_subset_iff.mpr ⟨(sp iR).target_mem_range, (arc i₀ iR).target_mem_range⟩))
    have hα₁_r : range α₁ = range (sp iL) ∪ range (arc iL i₀) := _root_.Path.trans_range _ _
    have hα₂_r : range α₂ = range (sp iR) ∪ range (arc i₀ iR) := by
      rw [_root_.Path.trans_range, _root_.Path.symm_range]
    have htriad₂ : TauCeti.IsThetaTriad α₁ (sp i₀) α₂ := by
      refine TauCeti.isThetaTriad_iff.mpr ⟨hα₁_inj, hsp_inj i₀, hα₂_inj, ?_, ?_, ?_⟩
      · rw [hα₁_r, union_inter_distrib_right, hsp_disj hiL_ne]
        have h2 : range (arc iL i₀) ∩ range (sp i₀) = {tip i₀} :=
          Subset.antisymm (fun z ⟨h1, h2⟩ ↦ (hsp_P' i₀).subset ⟨h2, harc_sub iL i₀ h1⟩)
            (singleton_subset_iff.mpr ⟨(arc iL i₀).target_mem_range, (sp i₀).target_mem_range⟩)
        rw [h2]; rfl
      · rw [hα₂_r, inter_union_distrib_left, hsp_disj hiR_ne.symm]
        have h2 : range (sp i₀) ∩ range (arc i₀ iR) = {tip i₀} :=
          Subset.antisymm (fun z ⟨h1, h2⟩ ↦ (hsp_P' i₀).subset ⟨h1, harc_sub i₀ iR h2⟩)
            (singleton_subset_iff.mpr ⟨(sp i₀).target_mem_range, (arc i₀ iR).source_mem_range⟩)
        rw [h2]; rfl
      · rw [hα₁_r, hα₂_r]
        refine Subset.antisymm ?_ ?_
        · rintro z ⟨h1 | h1, h2 | h2⟩
          · exact Or.inl ((hsp_disj hLR).subset ⟨h1, h2⟩)
          · have htL : z = tip iL := (hsp_P' iL).subset ⟨h1, harc_sub i₀ iR h2⟩
            exact (hiL_ne (htip_inj (harc_cat_in.subset ⟨htL ▸ (arc iL i₀).source_mem_range, h2⟩
              |>.symm.trans htL).symm)).elim
          · have htR : z = tip iR := (hsp_P' iR).subset ⟨h2, harc_sub iL i₀ h1⟩
            exact (hiR_ne (htip_inj (harc_cat_in.subset ⟨h1, htR ▸ (arc i₀ iR).target_mem_range⟩
              |>.symm.trans htR).symm)).elim
          · exact Or.inr (harc_cat_in.subset ⟨h1, h2⟩)
        · rintro z (rfl | rfl)
          · exact ⟨Or.inl (sp iL).source_mem_range, Or.inl (sp iR).source_mem_range⟩
          · exact ⟨Or.inr (arc iL i₀).target_mem_range, Or.inr (arc i₀ iR).source_mem_range⟩
    have houter₂ : range α₁ ∪ range α₂ = sec iL iR := by
      rw [hα₁_r, hα₂_r]; ext z; simp only [sec, ← harc_cat_un, mem_union]; tauto
    have hKL_eq : range α₁ ∪ range (sp i₀) = sec iL i₀ := by
      rw [hα₁_r]; ext z; simp only [sec, mem_union]; tauto
    have hKR_eq : range α₂ ∪ range (sp i₀) = sec i₀ iR := by
      rw [hα₂_r]; ext z; simp only [sec, mem_union]; tauto
    have hcross₂ : sp i₀ '' Ioo (0 : I) 1 ⊆
        TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
      rw [houter₂, ← TauCeti.jordanInside_def]; exact hsp0_in_S2
    have hsplit₂ := htriad₂.inside_sdiff_range_eq_union_of_crosscut hcross₂
    simp only [← TauCeti.jordanInside_def] at hsplit₂
    rw [houter₂, hKL_eq, hKR_eq] at hsplit₂
    have hS2_disj_D : Disjoint (TauCeti.jordanInside (sec iL iR) \ range (sp i₀)) D :=
      Set.disjoint_left.mpr fun z ⟨hzS2, hzNot0⟩ hzD ↦ by
        obtain ⟨j, t, ⟨ht0, ht1⟩, rfl⟩ := mem_iUnion.mp (hloc.subset ⟨hS2_inP' hzS2, hzD⟩)
        by_cases ht0' : t = 0
        · subst ht0'; exact hzNot0 ⟨0, (sp i₀).source.trans (sp j).source.symm⟩
        · have htIoo : t ∈ Ioo (0 : I) 1 := ⟨lt_of_le_of_ne ht0 (Ne.symm ht0'), ht1⟩
          by_cases hj0 : j = i₀
          · subst hj0; exact hzNot0 (mem_range_self t)
          · by_cases hjL : j = iL
            · subst hjL
              exact (TauCeti.mem_jordanInside_iff.mp hzS2).2 (Or.inr (Or.inl (mem_range_self t)))
            · by_cases hjR : j = iR
              · subst hjR
                exact (TauCeti.mem_jordanInside_iff.mp hzS2).2 (Or.inr (Or.inr (mem_range_self t)))
              · exact Set.disjoint_left.mp hdisj_S2 hzS2
                  ((hspoke_side hLR hjL hjR).2 (hother_not_arcLR j hjL hj0 hjR) ⟨t, htIoo, rfl⟩)
    obtain ⟨y, hyS2, hyF⟩ := _root_.mem_closure_iff.mp (hcl hzMid_Ioo) _ hJS2.isOpen_jordanInside
      (hsp0_in_S2 hzMid_Ioo)
    have hyNot0 : y ∉ range (sp i₀) := fun ⟨t, ht⟩ ↦ by
      have ht1 : t < 1 := lt_of_le_of_ne t.2.2 fun ht1 ↦ by
        have hEq : y = tip i₀ := ht.symm.trans (ht1 ▸ (sp i₀).target)
        exact (TauCeti.mem_jordanInside_iff.mp (hS2_inP' hyS2)).2 (hEq ▸ htip_mem i₀)
      exact connectedComponentIn_subset Dᶜ z₀ hyF
        (hloc.symm.subset (mem_iUnion.mpr ⟨i₀, t, ⟨t.2.1, ht1⟩, ht⟩)).2
    rcases (hsplit₂ ▸ ⟨hyS2, hyNot0⟩ :
        y ∈ TauCeti.jordanInside (sec iL i₀) ∪ TauCeti.jordanInside (sec i₀ iR)) with hyL | hyR
    · exact hfinish (sec iL i₀) (hKL_eq ▸ htriad₂.isJordanCurve_union_left)
        (Or.inr (Or.inr (sp i₀).source_mem_range))
        (fun z hz ↦ hS2_inP' (hsplit₂.symm.subset (Or.inl hz)).1)
        (hS2_disj_D.mono_left (subset_union_left.trans hsplit₂.symm.subset)) ⟨y, hyL, hyF⟩
    · exact hfinish (sec i₀ iR) (hKR_eq ▸ htriad₂.symm₂₃.isJordanCurve_union_mid)
        (Or.inr (Or.inl (sp i₀).source_mem_range))
        (fun z hz ↦ hS2_inP' (hsplit₂.symm.subset (Or.inr hz)).1)
        (hS2_disj_D.mono_left (subset_union_right.trans hsplit₂.symm.subset)) ⟨y, hyR, hyF⟩

/-- **Vertex Accessibility Lemma.** If a vertex `v` of a finite planar drawing `(ν, γ)` has
distinct neighbors `w₀ ≠ w₁` and `γ h₀ '' (0, 1) ⊆ closure F` for a face `F`, then for any `R > 0`
there is an injective path `β` from `ν v` into `F` staying inside `ball (ν v) R` with
`β '' (0, 1] ⊆ F`. -/
private lemma exists_vertex_access_arc {W : Type*} [Finite W] {H : SimpleGraph W} {ν : W → ℂ}
    {γ : ∀ ⦃x y : W⦄, H.Adj x y → _root_.Path (ν x) (ν y)} (hD : H.IsPlanarDrawing ν γ)
    {z₀ : ℂ} {v w₀ w₁ : W} (h₀ : H.Adj v w₀) (h₁ : H.Adj v w₁) (hw : w₀ ≠ w₁)
    (hF_cl : γ h₀ '' Ioo (0 : I) 1 ⊆ closure (connectedComponentIn (planarDrawingSet H ν γ)ᶜ z₀))
    {R : ℝ} (hR : 0 < R) :
    ∃ (q : ℂ) (β : _root_.Path (ν v) q),
      Injective β ∧
      β '' Ioc (0 : I) 1 ⊆ connectedComponentIn (planarDrawingSet H ν γ)ᶜ z₀ ∧
      range β ⊆ ball (ν v) R := by
  classical
  let D : Set ℂ := planarDrawingSet H ν γ
  let Nv := {w : W // H.Adj v w}
  let d : ℕ := Nat.card Nv
  let eN : Fin d ≃ Nv := (Finite.equivFin Nv).symm
  let i₀ : Fin d := eN.symm ⟨w₀, h₀⟩
  have hi₀₁ : i₀ ≠ eN.symm ⟨w₁, h₁⟩ := fun h ↦ hw (congrArg Subtype.val (eN.symm.injective h))
  have hd : 2 ≤ d := by
    have h2 : 1 < Fintype.card (Fin d) := Fintype.one_lt_card_iff.mpr ⟨i₀, eN.symm ⟨w₁, h₁⟩, hi₀₁⟩
    rw [Fintype.card_fin] at h2; omega
  let e : ∀ i : Fin d, _root_.Path (ν v) (ν (eN i).1) := fun i ↦ γ (eN i).2
  have he_inj : ∀ i, Injective (e i) := fun i ↦ hD.injective_arc (eN i).2
  have he_disj : Pairwise fun i j ↦ range (e i) ∩ range (e j) = {ν v} := fun i j hij ↦ by
    have hne : (eN i).1 ≠ (eN j).1 := fun h ↦ hij (eN.injective (Subtype.ext h))
    have h := hD.range_inter_eq_singleton (eN i).2.symm (eN j).2 hne
    rwa [hD.range_symm (eN i).2] at h
  have he_apply_eq : ∀ {w : W} (hw' : H.Adj v w) (i : Fin d),
      eN i = ⟨w, hw'⟩ → ∀ t : I, e i t = γ hw' t := by
    intro w hw' i hEq t
    change γ (eN i).2 t = γ hw' t
    generalize eN i = x at hEq; subst hEq; rfl
  let nonInc : Set ℂ :=
    (⋃ (w : W) (_ : w ≠ v), ({ν w} : Set ℂ)) ∪
    (⋃ (x : W) (y : W) (h : H.Adj x y) (_ : x ≠ v) (_ : y ≠ v), range (γ h))
  have hnonInc_cpt : IsCompact nonInc :=
    (isCompact_iUnion fun _ ↦ isCompact_iUnion fun _ ↦ isCompact_singleton).union
      (isCompact_iUnion fun _ ↦ isCompact_iUnion fun _ ↦ isCompact_iUnion fun h ↦
        isCompact_iUnion fun _ ↦ isCompact_iUnion fun _ ↦ isCompact_range (γ h).continuous)
  have hv_not_nonInc : ν v ∉ nonInc := by
    simp only [nonInc, mem_union, mem_iUnion, mem_singleton_iff, not_or, not_exists]
    refine ⟨fun w hw hEq ↦ hw (hD.injective_vertex hEq.symm), fun x y hxy hxv hyv hmem ↦
      hD.vertex_notMem_range hxy hxv.symm hyv.symm hmem⟩
  obtain ⟨ε₀', hε₀'_pos, hε₀'⟩ :=
    Metric.isOpen_iff.mp hnonInc_cpt.isClosed.isOpen_compl (ν v) hv_not_nonInc
  let ε₀ : ℝ := min ε₀' R
  have hε₀_pos : 0 < ε₀ := lt_min hε₀'_pos hR
  have hε₀ : ball (ν v) ε₀ ⊆ nonIncᶜ := (ball_subset_ball (min_le_left _ _)).trans hε₀'
  have hs_ne : ∀ i, (range (e i) ∩ (ball (ν v) (ε₀ / 2))ᶜ).Nonempty := fun i ↦
    ⟨ν (eN i).1, (e i).target_mem_range, fun h ↦
      hε₀ (ball_subset_ball (half_lt_self hε₀_pos).le h)
        (Or.inl (mem_iUnion.mpr ⟨(eN i).1, mem_iUnion.mpr ⟨(eN i).2.ne.symm, rfl⟩⟩))⟩
  let s : Fin d → I := fun i ↦ _root_.Path.firstHit (e i) isOpen_ball.isClosed_compl (hs_ne i)
  have hs_pos : ∀ i, (0 : I) < s i := fun i ↦
    (_root_.Path.firstHit_pos_iff (e i) isOpen_ball.isClosed_compl (hs_ne i)).mpr
      (by simp [mem_ball_self (half_pos hε₀_pos)])
  let tails : Set ℂ := ⋃ i : Fin d, e i '' Icc (s i) 1
  have htails_closed : IsClosed tails :=
    isClosed_iUnion_of_finite fun i ↦ (isCompact_Icc.image (e i).continuous).isClosed
  have hv_not_tails : ν v ∉ tails := fun h ↦ by
    obtain ⟨i, t, ⟨ht, -⟩, hEq⟩ := mem_iUnion.mp h
    exact (hs_pos i).not_ge (he_inj i (hEq.trans (e i).source.symm) ▸ ht)
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.isOpen_iff.mp htails_closed.isOpen_compl (ν v) hv_not_tails
  let ε : ℝ := min (ε₀ / 2) (ε₁ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (half_pos hε₁_pos)
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀_pos)
  have hε_disj_tails : Disjoint (closedBall (ν v) ε) tails := Set.disjoint_left.mpr fun z hz hzt ↦
    hε₁ (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hε₁_pos)) hz) hzt
  let e_tr : ∀ i : Fin d, _root_.Path (ν v) (e i (s i)) := fun i ↦
    ((e i).subpath 0 (s i)).cast (e i).source.symm rfl
  have hetr_range : ∀ i, range (e_tr i) = e i '' Icc 0 (s i) := fun i ↦ by
    change range ((e i).subpath 0 (s i)) = _
    rw [_root_.Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ s i from (s i).2.1)]
  have hetr_inj : ∀ i, Injective (e_tr i) := fun i ↦
    (_root_.Path.injective_subpath_iff (he_inj i) 0 (s i)).mpr (hs_pos i).ne
  have hetr_dst : ∀ i, e i (s i) ∉ closedBall (ν v) ε := fun i h ↦
    Set.disjoint_left.mp hε_disj_tails h (mem_iUnion.mpr ⟨i, s i, ⟨le_rfl, (s i).2.2⟩, rfl⟩)
  have hetr_disj : Pairwise fun i j ↦ range (e_tr i) ∩ range (e_tr j) = {ν v} := fun i j hij ↦
    Subset.antisymm (fun z ⟨h1, h2⟩ ↦ he_disj hij ▸
      ⟨image_subset_range _ _ (hetr_range i ▸ h1), image_subset_range _ _ (hetr_range j ▸ h2)⟩)
      (singleton_subset_iff.mpr ⟨(e_tr i).source_mem_range, (e_tr j).source_mem_range⟩)
  obtain ⟨P', u₀, w₀', hP', _, hvP', hfill_sub, huw, hP'_inter, hP'_in, hP'_out⟩ :=
    Homeomorph.MappingClassGroup.exists_vertex_shortcut_jordanCurve hε_pos
      (fun i ↦ e i (s i)) e_tr hetr_inj hetr_dst hetr_disj
  let u : Fin d → I := fun i ↦
    ⟨(u₀ i : ℝ) * (s i : ℝ), mul_nonneg (u₀ i).2.1 (s i).2.1,
      by nlinarith [(u₀ i).2.1, (u₀ i).2.2, (s i).2.1, (s i).2.2]⟩
  have hu_pos : ∀ i, (0 : I) < u i := fun i ↦ Subtype.mk_lt_mk.mpr (mul_pos (huw i).1 (hs_pos i))
  have hu_lt1 : ∀ i, u i < 1 := fun i ↦ Subtype.mk_lt_mk.mpr <| by
    have h1 : (u₀ i : ℝ) < 1 := lt_of_le_of_lt (huw i).2.1 (huw i).2.2
    nlinarith [(u₀ i).2.1, (s i).2.1, (s i).2.2]
  have hetr_apply : ∀ i (t : I), e_tr i t = e i ⟨(t : ℝ) * (s i : ℝ),
      mul_nonneg t.2.1 (s i).2.1, by nlinarith [t.2.1, t.2.2, (s i).2.1, (s i).2.2]⟩ :=
    fun i t ↦ subpath_zero_apply_mul (e i) (s i) t
  have he_u_eq : ∀ i, e i (u i) = e_tr i (u₀ i) := fun i ↦ (hetr_apply i (u₀ i)).symm
  let sp : ∀ i : Fin d, _root_.Path (ν v) (e i (u i)) := fun i ↦
    ((e i).subpath 0 (u i)).cast (e i).source.symm rfl
  have hsp_inj : ∀ i, Injective (sp i) := fun i ↦
    (_root_.Path.injective_subpath_iff (he_inj i) 0 (u i)).mpr (hu_pos i).ne
  have hsp_range : ∀ i, range (sp i) = e i '' Icc 0 (u i) := fun i ↦ by
    change range ((e i).subpath 0 (u i)) = _
    rw [_root_.Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u i from (u i).2.1)]
  have hsp_Ico : ∀ i, sp i '' Ico (0 : I) 1 = e i '' Ico 0 (u i) := fun i ↦
    subpath_zero_image_Ico (e i) (hu_pos i)
  have hsp_Ioo : ∀ i, sp i '' Ioo (0 : I) 1 = e i '' Ioo 0 (u i) := fun i ↦
    subpath_zero_image_Ioo (e i) (hu_pos i)
  have hIco_eq : ∀ i, e i '' Ico 0 (u i) = e_tr i '' Ico 0 (u₀ i) := fun i ↦ by
    have hs0 : (0 : ℝ) < (s i : ℝ) := hs_pos i
    ext z; constructor
    · rintro ⟨t, ⟨-, htu⟩, rfl⟩
      have htv : (t : ℝ) / (s i : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg t.2.1 hs0.le, (div_le_one hs0).mpr (le_trans (le_of_lt htu)
          (by change (u₀ i : ℝ) * (s i : ℝ) ≤ (s i : ℝ); nlinarith [(u₀ i).2.2]))⟩
      refine ⟨⟨(t : ℝ) / (s i : ℝ), htv⟩,
        ⟨Subtype.mk_le_mk.mpr htv.1, Subtype.mk_lt_mk.mpr ((div_lt_iff₀ hs0).mpr htu)⟩, ?_⟩
      rw [hetr_apply]; congr 1; apply Subtype.ext; exact div_mul_cancel₀ _ hs0.ne'
    · rintro ⟨t, ⟨-, htu⟩, rfl⟩
      rw [hetr_apply]
      exact ⟨_, ⟨Subtype.mk_le_mk.mpr (mul_nonneg t.2.1 (s i).2.1),
        Subtype.mk_lt_mk.mpr (mul_lt_mul_of_pos_right htu hs0)⟩, rfl⟩
  have htip_mem : ∀ i, e i (u i) ∈ P' := fun i ↦ by
    rw [he_u_eq i]; exact ((hP'_inter i).symm.subset ⟨u₀ i, ⟨le_rfl, (huw i).2.1⟩, rfl⟩).1
  have htip_inj : Injective (fun i ↦ e i (u i)) := fun i j hEq ↦ by
    dsimp only at hEq; by_contra hij
    have hv_eq : e i (u i) = ν v := (he_disj hij).subset ⟨mem_range_self _, hEq ▸ mem_range_self _⟩
    exact (TauCeti.mem_jordanInside_iff.mp hvP').2 (hv_eq ▸ htip_mem i)
  have hsp_in : ∀ i, sp i '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside P' := fun i z hz ↦ by
    rw [hsp_Ioo i] at hz; obtain ⟨t, ⟨ht0, htu⟩, rfl⟩ := hz
    exact hP'_in i (hIco_eq i ▸ ⟨t, ⟨ht0.le, htu⟩, rfl⟩)
  have hsp_P' : ∀ i, range (sp i) ∩ P' = {e i (u i)} := fun i ↦
    Subset.antisymm (fun z ⟨hzs, hzP'⟩ ↦ by
      obtain ⟨t, ⟨-, htu⟩, rfl⟩ := hsp_range i ▸ hzs
      rcases eq_or_lt_of_le htu with rfl | hlt
      · rfl
      · exact ((TauCeti.mem_jordanInside_iff.mp (hP'_in i (hIco_eq i ▸
          ⟨t, ⟨t.2.1, hlt⟩, rfl⟩))).2 hzP').elim)
      (singleton_subset_iff.mpr ⟨(sp i).target_mem_range, htip_mem i⟩)
  have hsp_disj : Pairwise fun i j ↦ range (sp i) ∩ range (sp j) = {ν v} := fun i j hij ↦
    Subset.antisymm (fun z ⟨h1, h2⟩ ↦ he_disj hij ▸
      ⟨image_subset_range _ _ (hsp_range i ▸ h1), image_subset_range _ _ (hsp_range j ▸ h2)⟩)
      (singleton_subset_iff.mpr ⟨(sp i).source_mem_range, (sp j).source_mem_range⟩)
  have hloc : TauCeti.jordanInside P' ∩ D = ⋃ i : Fin d, sp i '' Ico (0 : I) 1 := by
    refine Subset.antisymm ?_ (iUnion_subset fun i z hz ↦ ?_)
    · rintro z ⟨hzP', hzD⟩
      have hzball : z ∈ ball (ν v) ε := hfill_sub (TauCeti.jordanInside_subset_filledHull P' hzP')
      have hzball₀ : z ∈ ball (ν v) ε₀ := ball_subset_ball hε_lt_ε₀.le hzball
      rw [mem_planarDrawingSet_iff] at hzD
      rcases hzD with ⟨w, rfl⟩ | ⟨x, y, hxy, hz_xy⟩
      · have hwv : w = v := by
          by_contra hne
          exact hε₀ hzball₀ (Or.inl (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hne, rfl⟩⟩))
        subst hwv; exact mem_iUnion.mpr ⟨i₀, 0, ⟨le_rfl, zero_lt_one⟩, (sp i₀).source⟩
      · have hinc : x = v ∨ y = v := by
          by_contra hnot; push Not at hnot
          exact hε₀ hzball₀ (Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨y,
            mem_iUnion.mpr ⟨hxy, mem_iUnion.mpr ⟨hnot.1, mem_iUnion.mpr ⟨hnot.2, hz_xy⟩⟩⟩⟩⟩))
        have ⟨i, hzi⟩ : ∃ i : Fin d, z ∈ range (e i) := by
          rcases hinc with rfl | rfl
          · obtain ⟨t, rfl⟩ := hz_xy
            exact ⟨eN.symm ⟨y, hxy⟩, t, he_apply_eq hxy _ (eN.apply_symm_apply _) t⟩
          · obtain ⟨t, rfl⟩ := (hD.range_symm hxy).symm ▸ hz_xy
            exact ⟨eN.symm ⟨x, hxy.symm⟩, t, he_apply_eq hxy.symm _ (eN.apply_symm_apply _) t⟩
        obtain ⟨t, rfl⟩ := hzi
        have hts : t < s i := by
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hε_disj_tails (ball_subset_closedBall hzball)
            (mem_iUnion.mpr ⟨i, t, ⟨hge, t.2.2⟩, rfl⟩)
        have htu : t < u i := by
          by_contra hge; push Not at hge
          have hs0 : (0 : ℝ) < (s i : ℝ) := hs_pos i
          let t' : I := ⟨(t : ℝ) / (s i : ℝ), div_nonneg t.2.1 hs0.le, (div_le_one hs0).mpr hts.le⟩
          have ht'_eq : e_tr i t' = e i t := by
            rw [hetr_apply]; congr 1; apply Subtype.ext; exact div_mul_cancel₀ _ hs0.ne'
          have ht'_ge : u₀ i ≤ t' := (le_div_iff₀ hs0).mpr hge
          rcases le_or_gt t' (w₀' i) with hle | hgt
          · exact (TauCeti.mem_jordanInside_iff.mp hzP').2
              (ht'_eq ▸ ((hP'_inter i).symm.subset ⟨t', ⟨ht'_ge, hle⟩, rfl⟩).1)
          · exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside P') hzP'
              (ht'_eq ▸ hP'_out i ⟨t', ⟨hgt, t'.2.2⟩, rfl⟩)
        exact mem_iUnion.mpr ⟨i, (hsp_Ico i).symm.subset ⟨t, ⟨t.2.1, htu⟩, rfl⟩⟩
    · rw [hsp_Ico i] at hz
      refine ⟨hP'_in i (hIco_eq i ▸ hz), ?_⟩
      rcases hz with ⟨t, -, rfl⟩
      exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨v, (eN i).1, (eN i).2, mem_range_self t⟩)
  have hcl_sp0 : sp i₀ '' Ioo (0 : I) 1 ⊆ closure (connectedComponentIn Dᶜ z₀) := by
    rw [hsp_Ioo i₀]
    have hsub_i₀ : e i₀ '' Ioo 0 (u i₀) ⊆ γ h₀ '' Ioo (0 : I) 1 := by
      rintro _ ⟨t, ⟨ht0, htu⟩, rfl⟩
      exact ⟨t, ⟨ht0, lt_trans htu (hu_lt1 i₀)⟩, (he_apply_eq h₀ i₀ (eN.apply_symm_apply _) t).symm⟩
    exact hsub_i₀.trans hF_cl
  obtain ⟨K, hJK, hvK, hK_F, hK_P'⟩ := exists_sector_jordanCurve_of_vertex_spokes hd hP' hvP'
    (fun i ↦ e i (u i)) sp hsp_inj htip_mem htip_inj hsp_in hsp_P' hsp_disj hloc i₀ hcl_sp0
  obtain ⟨Ψ, hΨ_sph, hΨ_ball, -⟩ := hJK.exists_homeomorph_image_sphere
  let w : ℂ := Ψ.symm (ν v)
  have hw_sph : w ∈ sphere (0 : ℂ) 1 := by
    obtain ⟨u', hu', hu'eq⟩ := hΨ_sph.symm.subset hvK
    rwa [show w = u' from Ψ.symm_apply_eq.mpr hu'eq.symm]
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_sph
  let β : _root_.Path (ν v) (Ψ 0) :=
    ((TauCeti.complexSegmentPath w 0).map Ψ.continuous).cast (Ψ.apply_symm_apply (ν v)).symm rfl
  have hβ_inj : Injective β :=
    (TauCeti.complexSegmentPath w 0).injective_map_of_injective
      (TauCeti.injective_segmentPath hw_ne) Ψ.continuous Ψ.injective
  have hβ_Ioc : β '' Ioc (0 : I) 1 ⊆ TauCeti.jordanInside K := by
    rintro _ ⟨t, ⟨ht0, -⟩, rfl⟩
    change Ψ (TauCeti.complexSegmentPath w 0 t) ∈ TauCeti.jordanInside K
    rw [TauCeti.jordanInside_def, ← hΨ_ball]
    refine mem_image_of_mem Ψ ?_
    rw [Metric.mem_ball, dist_zero_right, TauCeti.complexSegmentPath_apply, smul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2),
      mem_sphere_zero_iff_norm.mp hw_sph, mul_one]
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0; linarith
  have hβ_ball : range β ⊆ ball (ν v) R := by
    rintro _ ⟨t, rfl⟩
    by_cases ht0 : t = 0
    · subst ht0; rw [β.source]; exact mem_ball_self hR
    · have h1 : β t ∈ TauCeti.jordanInside P' :=
        hK_P' (hβ_Ioc ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), t.2.2⟩, rfl⟩)
      exact ball_subset_ball (le_trans hε_lt_ε₀.le (min_le_right _ _))
        (hfill_sub (TauCeti.jordanInside_subset_filledHull P' h1))
  exact ⟨Ψ 0, β, hβ_inj, hβ_Ioc.trans hK_F, hβ_ball⟩

end VertexAccessibility

/-! ### 3. Single Kite-Edge Arc Construction and Insertion -/

section SingleKiteEdge

/-- Unpack `P.transverse_at c` aligned with consecutive endpoints `a, b` and their opposite
counterparts `a', b'` in `P.quad c`. -/
private lemma transverse_aligned_of_consecutive {V : Type u} {G : SimpleGraph V}
    (P : PlanarizedOnePlane G) (c : P.C) {a b : V} (hcons : (P.quad c).IsConsecutive a b) :
    ∃ (a' b' : V) (ha' : P.pGraph.Adj (.inr c) (.inl a')) (hb' : P.pGraph.Adj (.inr c) (.inl b'))
      (ε : ℝ) (t_a t_a' t_b t_b' : I),
      a' ≠ a ∧ a' ≠ b ∧ b' ≠ a ∧ b' ≠ b ∧ a' ≠ b' ∧
      (∀ w : V, w ∈ (P.quad c).endpoints ↔ w = a ∨ w = b ∨ w = a' ∨ w = b') ∧
      0 < ε ∧
      (∀ x : V ⊕ P.C, x ≠ .inr c → P.ν x ∉ closedBall (P.ν (.inr c)) ε) ∧
      (∀ ⦃x y : V ⊕ P.C⦄ (h : P.pGraph.Adj x y), x ≠ .inr c → y ≠ .inr c →
        Disjoint (range (P.γ h)) (closedBall (P.ν (.inr c)) ε)) ∧
      let h_a : P.pGraph.Adj (.inr c) (.inl a) :=
        (P.dummy_adj_iff c a).mpr hcons.left_mem_endpoints
      let h_b : P.pGraph.Adj (.inr c) (.inl b) :=
        (P.dummy_adj_iff c b).mpr hcons.right_mem_endpoints
      ExitsBallAt (P.ν (.inr c)) ε (P.γ h_a) t_a ∧
      ExitsBallAt (P.ν (.inr c)) ε (P.γ ha') t_a' ∧
      ExitsBallAt (P.ν (.inr c)) ε (P.γ h_b) t_b ∧
      ExitsBallAt (P.ν (.inr c)) ε (P.γ hb') t_b' ∧
      TauCeti.CurveSeparates (sphere (P.ν (.inr c)) ε)
        (P.γ h_a t_a) (P.γ ha' t_a') (P.γ h_b t_b) (P.γ hb' t_b') := by
  obtain ⟨ε, t_u₁, t_v₁, t_u₂, t_v₂, hε, hvert, hdisj, hex₁, hex₂, hex₃, hex₄, hsep⟩ :=
    P.transverse_at c
  have hS := TauCeti.isJordanCurve_sphere (P.ν (.inr c)) hε
  set q := P.quad c
  have := q.ne_u₁_v₁; have := q.ne_u₁_u₂; have := q.ne_u₁_v₂
  have := q.ne_v₁_u₂; have := q.ne_v₁_v₂; have := q.ne_u₂_v₂
  rcases hcons with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  · exact ⟨q.v₁, q.v₂, P.adj_v₁ c, P.adj_v₂ c, ε, t_u₁, t_v₁, t_u₂, t_v₂, by grind, by grind,
      by grind, by grind, by grind, fun w ↦ by simp [q]; tauto, hε, hvert, hdisj,
      hex₁, hex₂, hex₃, hex₄, hsep⟩
  · exact ⟨q.v₁, q.u₂, P.adj_v₁ c, P.adj_u₂ c, ε, t_u₁, t_v₁, t_v₂, t_u₂, by grind, by grind,
      by grind, by grind, by grind, fun w ↦ by simp [q]; tauto, hε, hvert, hdisj,
      hex₁, hex₂, hex₄, hex₃, (TauCeti.curveSeparates_swap_right _ _ _ _ _).mpr hsep⟩
  · exact ⟨q.u₁, q.v₂, P.adj_u₁ c, P.adj_v₂ c, ε, t_v₁, t_u₁, t_u₂, t_v₂, by grind, by grind,
      by grind, by grind, by grind, fun w ↦ by simp [q]; tauto, hε, hvert, hdisj,
      hex₂, hex₁, hex₃, hex₄, (TauCeti.curveSeparates_swap_left _ _ _ _ _).mpr hsep⟩
  · exact ⟨q.u₁, q.u₂, P.adj_u₁ c, P.adj_u₂ c, ε, t_v₁, t_u₁, t_v₂, t_u₂, by grind, by grind,
      by grind, by grind, by grind, fun w ↦ by simp [q]; tauto, hε, hvert, hdisj,
      hex₂, hex₁, hex₄, hex₃, (TauCeti.curveSeparates_swap_right _ _ _ _ _).mpr
        ((TauCeti.curveSeparates_swap_left _ _ _ _ _).mpr hsep)⟩
  · exact ⟨q.v₂, q.v₁, P.adj_v₂ c, P.adj_v₁ c, ε, t_u₂, t_v₂, t_u₁, t_v₁, by grind, by grind,
      by grind, by grind, by grind, fun w ↦ by simp [q]; tauto, hε, hvert, hdisj,
      hex₃, hex₄, hex₁, hex₂, hS.curveSeparates_comm.mp hsep⟩
  · exact ⟨q.u₂, q.v₁, P.adj_u₂ c, P.adj_v₁ c, ε, t_v₂, t_u₂, t_u₁, t_v₁, by grind, by grind,
      by grind, by grind, by grind, fun w ↦ by simp [q]; tauto, hε, hvert, hdisj,
      hex₄, hex₃, hex₁, hex₂,
      (TauCeti.curveSeparates_swap_left _ _ _ _ _).mpr (hS.curveSeparates_comm.mp hsep)⟩
  · exact ⟨q.v₂, q.u₁, P.adj_v₂ c, P.adj_u₁ c, ε, t_u₂, t_v₂, t_v₁, t_u₁, by grind, by grind,
      by grind, by grind, by grind, fun w ↦ by simp [q]; tauto, hε, hvert, hdisj,
      hex₃, hex₄, hex₂, hex₁,
      (TauCeti.curveSeparates_swap_right _ _ _ _ _).mpr (hS.curveSeparates_comm.mp hsep)⟩
  · exact ⟨q.u₂, q.u₁, P.adj_u₂ c, P.adj_u₁ c, ε, t_v₂, t_u₂, t_v₁, t_u₁, by grind, by grind,
      by grind, by grind, by grind, fun w ↦ by simp [q]; tauto, hε, hvert, hdisj,
      hex₄, hex₃, hex₂, hex₁, (TauCeti.curveSeparates_swap_right _ _ _ _ _).mpr
        ((TauCeti.curveSeparates_swap_left _ _ _ _ _).mpr (hS.curveSeparates_comm.mp hsep))⟩

/-- **Single Kite-Edge Arc Construction.** In a finite `PlanarizedOnePlane G`, if consecutive
endpoints `a, b` of a crossing `c : P.C` are adjacent in `G` but not yet connected by an uncrossed
edge in `P.pGraph`, then there exists an injective continuous arc `γ_ab` from `P.ν (.inl a)` to
`P.ν (.inl b)` whose open interior `γ_ab '' (0, 1)` is completely disjoint from
`planarDrawingSet P.pGraph P.ν P.γ`. -/
theorem exists_kiteEdge_arc {V : Type u} [Finite V] {G : SimpleGraph V}
    (P : PlanarizedOnePlane G) (c : P.C) {a b : V}
    (hcons : (P.quad c).IsConsecutive a b) (hadjG : G.Adj a b)
    (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b)) :
    ∃ γ_ab : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)),
      Injective γ_ab ∧
      Disjoint (γ_ab '' Ioo (0 : I) 1) (planarDrawingSet P.pGraph P.ν P.γ) := by
  classical
  have : Finite (V ⊕ P.C) := P.finite_sum
  let D : Set ℂ := planarDrawingSet P.pGraph P.ν P.γ
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  -- Step 1: Form the 4-cycle Jordan curve `C₄` through `c` and the crossing `c'` of `s(a, b)`.
  obtain ⟨c', hopp'⟩ : ∃ c' : P.C, (P.quad c').IsOpposite a b :=
    (P.edge_covered hadjG).resolve_left hnot
  have hcc' : c ≠ c' := fun h ↦ hcons.not_isOpposite (h ▸ hopp')
  have hab : a ≠ b := hcons.ne
  have h_ac : P.pGraph.Adj (.inl a) (.inr c) := (P.adj_dummy_iff a c).mpr hcons.left_mem_endpoints
  have h_cb : P.pGraph.Adj (.inr c) (.inl b) := (P.dummy_adj_iff c b).mpr hcons.right_mem_endpoints
  have h_ac' : P.pGraph.Adj (.inl a) (.inr c') :=
    (P.adj_dummy_iff a c').mpr hopp'.left_mem_endpoints
  have h_c'b : P.pGraph.Adj (.inr c') (.inl b) :=
    (P.dummy_adj_iff c' b).mpr hopp'.right_mem_endpoints
  let α_c : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)) := (P.γ h_ac).trans (P.γ h_cb)
  let α_c' : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)) := (P.γ h_ac').trans (P.γ h_c'b)
  have hC₄ : TauCeti.IsJordanCurve (range α_c ∪ range α_c') :=
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair
      (P.isPlanar.injective_trans_of_ne h_ac h_cb (fun h ↦ hab (Sum.inl.inj h)))
      (P.isPlanar.injective_trans_of_ne h_ac' h_c'b (fun h ↦ hab (Sum.inl.inj h)))
      (P.isPlanar.range_trans_inter_eq_pair h_ac h_cb h_ac' h_c'b (fun h ↦ hcc' (Sum.inr.inj h)))
  let C₄ : Set ℂ := range α_c ∪ range α_c'
  have hC₄_eq : C₄ = range (P.γ h_ac) ∪ range (P.γ h_cb) ∪ range (P.γ h_ac') ∪ range (P.γ h_c'b) :=
    by simp only [C₄, α_c, α_c', _root_.Path.trans_range, union_assoc]
  -- Step 2: Same-side lemma for the other two half-edges at `c`.
  obtain ⟨a', b', ha', hb', ε, t_a, t_a', t_b, t_b', ha'a, ha'b, hb'a, hb'b, -, hquad_mem,
    hε, -, hdisj_c, hex_a, hex_a', hex_b, hex_b', hsep_c⟩ :=
    transverse_aligned_of_consecutive P c hcons
  have h_ioo_disj_C₄ : ∀ {w : V} (hw : P.pGraph.Adj (.inr c) (.inl w)),
      w ≠ a → w ≠ b → Disjoint (P.γ hw '' Ioo (0 : I) 1) C₄ := fun {w} hw hwa hwb ↦ by
    rw [hC₄_eq]
    have hne1 : s((.inr c : V ⊕ P.C), .inl w) ≠ s(.inl a, .inr c) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun e ↦ Sum.inr_ne_inl e.1) (fun e ↦ hwa (Sum.inl.inj e.2))
    have hne2 : s((.inr c : V ⊕ P.C), .inl w) ≠ s(.inr c, .inl b) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun e ↦ hwb (Sum.inl.inj e.2)) (fun e ↦ Sum.inr_ne_inl e.1)
    have hne3 : s((.inr c : V ⊕ P.C), .inl w) ≠ s(.inl a, .inr c') := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun e ↦ Sum.inr_ne_inl e.1) (fun e ↦ hcc' (Sum.inr.inj e.1))
    have hne4 : s((.inr c : V ⊕ P.C), .inl w) ≠ s(.inr c', .inl b) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun e ↦ hcc' (Sum.inr.inj e.1)) (fun e ↦ Sum.inr_ne_inl e.1)
    exact ((P.isPlanar.disjoint_image_Ioo_range_of_ne hw h_ac hne1).union_right
      (P.isPlanar.disjoint_image_Ioo_range_of_ne hw h_cb hne2) |>.union_right
      (P.isPlanar.disjoint_image_Ioo_range_of_ne hw h_ac' hne3)).union_right
      (P.isPlanar.disjoint_image_Ioo_range_of_ne hw h_c'b hne4)
  have h_side_or : ∀ {w : V} (hw : P.pGraph.Adj (.inr c) (.inl w)), w ≠ a → w ≠ b →
      P.γ hw '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside C₄ ∨
      P.γ hw '' Ioo (0 : I) 1 ⊆ TauCeti.jordanOutside C₄ := fun hw hwa hwb ↦
    ((isConnected_Ioo (zero_lt_one (α := I))).image (P.γ hw)
      (P.γ hw).continuous.continuousOn).isPreconnected.subset_or_subset
        hC₄.isOpen_jordanInside hC₄.isOpen_jordanOutside
        (TauCeti.disjoint_jordanInside_jordanOutside C₄)
        (by rw [TauCeti.jordanInside_union_jordanOutside]
            exact fun z hz hC ↦ Set.disjoint_left.mp (h_ioo_disj_C₄ hw hwa hwb) hz hC)
  have hsame_side :
      (P.γ ha' '' Ioo (0 : I) 1 ⊆ TauCeti.jordanOutside C₄ ∧
        P.γ hb' '' Ioo (0 : I) 1 ⊆ TauCeti.jordanOutside C₄) ∨
      (P.γ ha' '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside C₄ ∧
        P.γ hb' '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside C₄) := by
    let S : Set ℂ := sphere (P.ν (.inr c)) ε
    have hJS := TauCeti.isJordanCurve_sphere (P.ν (.inr c)) hε
    let p_a := P.γ h_ac.symm t_a; let p_a' := P.γ ha' t_a'
    let p_b := P.γ h_cb t_b; let p_b' := P.γ hb' t_b'
    have hnot_sep : ¬ TauCeti.JordanSeparates C₄ p_a' p_b' := fun hsep ↦ by
      have hS_sub : S \ {p_a, p_b} ⊆ C₄ᶜ := by
        rintro z ⟨hzS, hzNot⟩ hzC₄
        rw [hC₄_eq] at hzC₄
        rcases hzC₄ with ((h1 | h2) | h3) | h4
        · rw [← P.isPlanar.range_symm h_ac] at h1
          obtain ⟨t, rfl⟩ := h1
          exact hzNot (Or.inl (congrArg (P.γ h_ac.symm) ((hex_a.mem_sphere_iff t).mp hzS)))
        · obtain ⟨t, rfl⟩ := h2
          exact hzNot (Or.inr (congrArg (P.γ h_cb) ((hex_b.mem_sphere_iff t).mp hzS)))
        · exact Set.disjoint_left.mp
            (hdisj_c h_ac' Sum.inl_ne_inr (fun h ↦ hcc' (Sum.inr.inj h).symm))
            h3 (sphere_subset_closedBall hzS)
        · exact Set.disjoint_left.mp
            (hdisj_c h_c'b (fun h ↦ hcc' (Sum.inr.inj h).symm) Sum.inl_ne_inr)
            h4 (sphere_subset_closedBall hzS)
      have hnot_join_S : ¬ JoinedIn (S \ {p_a, p_b}) p_a' p_b' := fun hj ↦
        (hC₄.jordanSeparates_iff_not_joinedIn_compl hsep.notMem_left hsep.notMem_right).mp hsep
          (hj.mono hS_sub)
      obtain ⟨hne1, hne2, hne3, hne4, -, hne6⟩ := hsep_c.pairwise_ne
      have hsep_ab : TauCeti.CurveSeparates S p_a p_b p_a' p_b' :=
        (hJS.curveSeparates_iff_not_joinedIn hex_a.2.1 hex_b.2.1 hex_a'.2.1 hex_b'.2.1).mpr
          ⟨hne2, fun h ↦ h.elim (fun e ↦ hne1 e.symm) (fun e ↦ hne4 e),
            fun h ↦ h.elim (fun e ↦ hne3 e.symm) (fun e ↦ hne6 e.symm), hnot_join_S⟩
      exact (hJS.not_curveSeparates_of_curveSeparates hsep_c).1 hsep_ab
    rcases h_side_or ha' ha'a ha'b with h1 | h1 <;> rcases h_side_or hb' hb'a hb'b with h2 | h2
    · exact Or.inr ⟨h1, h2⟩
    · exact (hnot_sep (TauCeti.jordanSeparates_iff.mpr
        (Or.inl ⟨h1 ⟨t_a', hex_a'.1, rfl⟩, h2 ⟨t_b', hex_b'.1, rfl⟩⟩))).elim
    · exact (hnot_sep (TauCeti.jordanSeparates_iff.mpr
        (Or.inr ⟨h1 ⟨t_a', hex_a'.1, rfl⟩, h2 ⟨t_b', hex_b'.1, rfl⟩⟩))).elim
    · exact Or.inl ⟨h1, h2⟩
  -- Step 3: Find a single face `F` of `Dᶜ` with `α_c '' Ioo 0 1 ⊆ closure F`.
  let A_open : Set ℂ := α_c '' Ioo (0 : I) 1
  have hA_eq : A_open =
      P.γ h_ac '' Ioo (0 : I) 1 ∪ {P.ν (.inr c)} ∪ P.γ h_cb '' Ioo (0 : I) 1 :=
    P.isPlanar.image_Ioo_trans_of_ne h_ac h_cb (fun h ↦ hab (Sum.inl.inj h))
  let D_rest : Set ℂ :=
    (⋃ (w : V ⊕ P.C) (_ : w ≠ .inr c), ({P.ν w} : Set ℂ)) ∪
    (⋃ (x : V ⊕ P.C) (y : V ⊕ P.C) (h : P.pGraph.Adj x y) (_ : x ≠ .inr c) (_ : y ≠ .inr c),
      range (P.γ h))
  have hD_rest_closed : IsClosed D_rest :=
    ((isCompact_iUnion fun _ ↦ isCompact_iUnion fun _ ↦ isCompact_singleton).union
      (isCompact_iUnion fun _ ↦ isCompact_iUnion fun _ ↦ isCompact_iUnion fun h ↦
        isCompact_iUnion fun _ ↦ isCompact_iUnion fun _ ↦
          isCompact_range (P.γ h).continuous)).isClosed
  have hD_rest_disj : Disjoint D_rest A_open := Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
    rw [hA_eq] at hz2
    simp only [D_rest, mem_union, mem_iUnion, mem_singleton_iff] at hz1
    rcases hz1 with ⟨w, hwc, rfl⟩ | ⟨x, y, hxy, hx, hy, hzxy⟩
    · rcases hz2 with (h1 | h2) | h3
      · exact P.isPlanar.vertex_notMem_image_Ioo h_ac w h1
      · exact hwc (P.isPlanar.injective_vertex h2)
      · exact P.isPlanar.vertex_notMem_image_Ioo h_cb w h3
    · rcases hz2 with (h1 | h2) | h3
      · exact Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo_range_of_ne h_ac hxy
          (fun heq ↦ (Sym2.eq_iff.mp heq).elim (fun e ↦ hy e.2.symm) (fun e ↦ hx e.2.symm)))
          h1 hzxy
      · exact P.isPlanar.vertex_notMem_range hxy hx.symm hy.symm (mem_singleton_iff.mp h2 ▸ hzxy)
      · exact Set.disjoint_left.mp (P.isPlanar.disjoint_image_Ioo_range_of_ne h_cb hxy
          (fun heq ↦ (Sym2.eq_iff.mp heq).elim (fun e ↦ hx e.1.symm) (fun e ↦ hy e.1.symm)))
          h3 hzxy
  have hD_inter_side : ∀ {U U' : Set ℂ}, IsOpen U → Disjoint U C₄ → Disjoint U U' →
      P.γ ha' '' Ioo (0 : I) 1 ⊆ U' → P.γ hb' '' Ioo (0 : I) 1 ⊆ U' → D ∩ U ⊆ D_rest := by
    intro U U' hU hUC₄ hUU' ha'_sub hb'_sub z ⟨hzD, hzU⟩
    have hdisj_cl : Disjoint U (closure U') := Set.disjoint_left.mpr fun w hwU hwCl ↦
      let ⟨y, hyU, hyU'⟩ := _root_.mem_closure_iff.mp hwCl U hU hwU
      Set.disjoint_left.mp hUU' hyU hyU'
    have hrange_cl : ∀ {x y : ℂ} (α : _root_.Path x y),
        α '' Ioo (0 : I) 1 ⊆ U' → range α ⊆ closure U' := fun α hα ↦ by
      rintro _ ⟨t, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
      · rw [α.source]
        have h0 := path_target_mem_closure_Ioo α.symm
        have hsymm_Ioo : α.symm '' Ioo (0 : I) 1 = α '' Ioo (0 : I) 1 := by
          ext p; simp only [mem_image, mem_Ioo, _root_.Path.symm_apply]
          exact ⟨fun ⟨s, ⟨h0', h1'⟩, hs⟩ ↦ ⟨σ s,
              ⟨unitInterval.symm_one ▸ unitInterval.strictAnti_symm h1',
               unitInterval.symm_zero ▸ unitInterval.strictAnti_symm h0'⟩, hs⟩,
            fun ⟨s, ⟨h0', h1'⟩, hs⟩ ↦ ⟨σ s,
              ⟨unitInterval.symm_one ▸ unitInterval.strictAnti_symm h1',
               unitInterval.symm_zero ▸ unitInterval.strictAnti_symm h0'⟩, by simpa using hs⟩⟩
        rw [hsymm_Ioo] at h0; exact closure_mono hα h0
      · rw [α.target]; exact closure_mono hα (path_target_mem_closure_Ioo α)
      · exact subset_closure (hα ⟨t, ht, rfl⟩)
    have hinc_c : ∀ {y : V ⊕ P.C} (hcy : P.pGraph.Adj (.inr c) y), z ∈ range (P.γ hcy) → False := by
      intro y hcy hz_cy
      rcases y with w | c₂
      · rcases (hquad_mem w).mp ((P.dummy_adj_iff c w).mp hcy) with rfl | rfl | rfl | rfl
        · exact Set.disjoint_left.mp hUC₄ hzU
            (hC₄_eq ▸ Or.inl (Or.inl (Or.inl (P.isPlanar.range_symm h_ac ▸ hz_cy))))
        · exact Set.disjoint_left.mp hUC₄ hzU (hC₄_eq ▸ Or.inl (Or.inl (Or.inr hz_cy)))
        · exact Set.disjoint_left.mp hdisj_cl hzU (hrange_cl (P.γ ha') ha'_sub hz_cy)
        · exact Set.disjoint_left.mp hdisj_cl hzU (hrange_cl (P.γ hb') hb'_sub hz_cy)
      · exact P.no_dummy_dummy c c₂ hcy
    rw [mem_planarDrawingSet_iff] at hzD
    rcases hzD with ⟨w, rfl⟩ | ⟨x, y, hxy, hz_xy⟩
    · have hwc : w ≠ .inr c := fun h ↦ Set.disjoint_left.mp hUC₄ hzU
        (h ▸ hC₄_eq ▸ Or.inl (Or.inl (Or.inl (P.γ h_ac).target_mem_range)))
      exact Or.inl (mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hwc, rfl⟩⟩)
    · by_cases hxc : x = .inr c
      · exact (hinc_c (hxc ▸ hxy) (by subst hxc; exact hz_xy)).elim
      · by_cases hyc : y = .inr c
        · exact (hinc_c (hyc ▸ hxy.symm)
            (by subst hyc; exact (P.isPlanar.range_symm hxy).symm ▸ hz_xy)).elim
        · exact Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hxy,
            mem_iUnion.mpr ⟨hxc, mem_iUnion.mpr ⟨hyc, hz_xy⟩⟩⟩⟩⟩)
  obtain ⟨Φ, hΦ_sph, hΦ_ball, hΦ_cball⟩ := hC₄.exists_homeomorph_image_sphere
  let A' : Set ℂ := Φ.symm '' A_open
  let K' : Set ℂ := Φ.symm '' D_rest
  let D' : Set ℂ := Φ.symm '' D
  have hA'_conn : IsConnected A' :=
    ((isConnected_Ioo (zero_lt_one (α := I))).image α_c α_c.continuous.continuousOn).image
      Φ.symm Φ.symm.continuous.continuousOn
  have hA'_sph : A' ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hΦ_sph.symm.subset (Or.inl (image_subset_range _ _ hz))
    rwa [Φ.symm_apply_apply]
  have hK'_closed : IsClosed K' := Φ.symm.isClosed_image.mpr hD_rest_closed
  have hdisj' : Disjoint K' A' := Set.disjoint_image_of_injective Φ.symm.injective hD_rest_disj
  have ⟨z₀, hz₀D, hA_cl⟩ : ∃ z₀ ∈ Dᶜ, A_open ⊆ closure (connectedComponentIn Dᶜ z₀) := by
    have hΦ_compl : Φ.symm '' Dᶜ = D'ᶜ := Set.image_compl_eq Φ.symm.bijective
    have hpush : ∀ z₀' ∈ D'ᶜ, A' ⊆ closure (connectedComponentIn D'ᶜ z₀') →
        ∃ z₀ ∈ Dᶜ, A_open ⊆ closure (connectedComponentIn Dᶜ z₀) := fun z₀' hz₀' hcl' ↦ by
      have hz₀D : Φ z₀' ∈ Dᶜ := fun h ↦ hz₀' ⟨Φ z₀', h, Φ.symm_apply_apply z₀'⟩
      refine ⟨Φ z₀', hz₀D, fun z hz ↦ ?_⟩
      have h2 : Φ (Φ.symm z) ∈ Φ '' closure (connectedComponentIn D'ᶜ z₀') :=
        mem_image_of_mem Φ (hcl' ⟨z, hz, rfl⟩)
      have hDc : Φ '' D'ᶜ = Dᶜ := by rw [← hΦ_compl, image_image]; simp
      rwa [Φ.apply_symm_apply, Φ.image_closure, Φ.image_connectedComponentIn hz₀', hDc] at h2
    rcases hsame_side with ⟨ha'_out, hb'_out⟩ | ⟨ha'_in, hb'_in⟩
    · have hsub' : D' ∩ ball (0 : ℂ) 1 ⊆ K' := by
        rintro w ⟨⟨z, hzD, rfl⟩, hwB⟩
        have hzIn : z ∈ TauCeti.jordanInside C₄ := by
          rw [TauCeti.jordanInside_def, ← hΦ_ball]; exact ⟨Φ.symm z, hwB, Φ.apply_symm_apply z⟩
        exact ⟨z, hD_inter_side hC₄.isOpen_jordanInside (TauCeti.disjoint_jordanInside_self C₄)
          (TauCeti.disjoint_jordanInside_jordanOutside C₄) ha'_out hb'_out ⟨hzD, hzIn⟩, rfl⟩
      obtain ⟨z₀', ⟨_, hz₀'D'⟩, hcl'⟩ :=
        exists_face_closure_of_sphere_arc_inside hA'_conn hA'_sph hK'_closed hdisj' hsub'
      exact hpush z₀' hz₀'D' hcl'
    · have hΦ_out : Φ '' (closedBall (0 : ℂ) 1)ᶜ = TauCeti.jordanOutside C₄ := by
        rw [TauCeti.jordanOutside_def, Set.image_compl_eq Φ.bijective, hΦ_cball]
      have hsub' : D' ∩ (closedBall (0 : ℂ) 1)ᶜ ⊆ K' := by
        rintro w ⟨⟨z, hzD, rfl⟩, hwO⟩
        have hzOut : z ∈ TauCeti.jordanOutside C₄ := by
          rw [← hΦ_out]; exact ⟨Φ.symm z, hwO, Φ.apply_symm_apply z⟩
        exact ⟨z, hD_inter_side hC₄.isOpen_jordanOutside
          (TauCeti.disjoint_self_jordanOutside C₄).symm
          (TauCeti.disjoint_jordanInside_jordanOutside C₄).symm ha'_in hb'_in ⟨hzD, hzOut⟩, rfl⟩
      obtain ⟨z₀', ⟨_, hz₀'D'⟩, hcl'⟩ :=
        exists_face_closure_of_sphere_arc_outside hA'_conn hA'_sph hK'_closed hdisj' hsub'
      exact hpush z₀' hz₀'D' hcl'
  let F : Set ℂ := connectedComponentIn Dᶜ z₀
  have hF_open : IsOpen F := hD_closed.isOpen_compl.connectedComponentIn
  have hF_conn : IsConnected F := ⟨⟨z₀, mem_connectedComponentIn hz₀D⟩,
    isPreconnected_connectedComponentIn⟩
  -- Step 4: Construct disjoint radial accessibility arcs `β_a` and `β_b` from `a` and `b` into `F`.
  let R : ℝ := dist (P.ν (.inl a)) (P.ν (.inl b)) / 2
  have hR_pos : 0 < R :=
    half_pos (dist_pos.mpr (P.isPlanar.injective_vertex.ne (fun h ↦ hab (Sum.inl.inj h))))
  have hcl_a : P.γ h_ac '' Ioo (0 : I) 1 ⊆ closure F :=
    (hA_eq.symm ▸ subset_union_left.trans subset_union_left).trans hA_cl
  have hcl_b : P.γ h_cb.symm '' Ioo (0 : I) 1 ⊆ closure F := by
    rw [P.isPlanar.image_Ioo_symm h_cb]; exact (hA_eq.symm ▸ subset_union_right).trans hA_cl
  obtain ⟨q_a, β_a, hβa_inj, hβa_F, hβa_ball⟩ :=
    exists_vertex_access_arc P.isPlanar h_ac h_ac' (fun h ↦ hcc' (Sum.inr.inj h)) hcl_a hR_pos
  obtain ⟨q_b, β_b, hβb_inj, hβb_F, hβb_ball⟩ :=
    exists_vertex_access_arc P.isPlanar h_cb.symm h_c'b.symm (fun h ↦ hcc' (Sum.inr.inj h))
      hcl_b hR_pos
  have hdisj_β : Disjoint (range β_a) (range β_b) :=
    (Set.disjoint_left.mpr fun z hza hzb ↦ by
      have h1 := Metric.mem_ball.mp hza; have h2 := Metric.mem_ball.mp hzb
      have htri := dist_triangle (P.ν (.inl a)) z (P.ν (.inl b))
      rw [dist_comm (P.ν (.inl a)) z] at htri; dsimp only [R] at h1 h2; linarith).mono
      hβa_ball hβb_ball
  have hqa_F : q_a ∈ F := hβa_F ⟨1, ⟨zero_lt_one, le_rfl⟩, β_a.target⟩
  have hqb_F : q_b ∈ F := hβb_F ⟨1, ⟨zero_lt_one, le_rfl⟩, β_b.target⟩
  have hqa_ne_qb : q_a ≠ q_b := fun hEq ↦
    Set.disjoint_left.mp hdisj_β β_a.target_mem_range (hEq ▸ β_b.target_mem_range)
  -- Step 5: Join `q_a` to `q_b` by a simple polygonal path in `F` and trim between `β_a` and `β_b`.
  obtain ⟨Q, hQ_simp, hQ_start, hQ_fin, hQ_F⟩ :=
    TauCeti.PolygonalPath.exists_simple_polygonalPath_in_open_connected hF_open hF_conn hqa_F hqb_F
      hqa_ne_qb
  let δ : _root_.Path q_a q_b := Q.toPath.cast hQ_start.symm hQ_fin.symm
  have hδ_F : range δ ⊆ F := by change range Q.toPath ⊆ F; rwa [Q.range_toPath]
  obtain ⟨t₁, t₂, ht₁₂, hδt₁_fr, hδt₂_fr, -, hδ_sub_avoid⟩ :=
    δ.exists_subpath_between_disjoint_isClosed (isCompact_range β_a.continuous).isClosed
      (isCompact_range β_b.continuous).isClosed hdisj_β β_a.target_mem_range β_b.target_mem_range
  obtain ⟨s_a, hsa_eq⟩ := (isCompact_range β_a.continuous).isClosed.frontier_subset hδt₁_fr
  obtain ⟨s_b, hsb_eq⟩ := (isCompact_range β_b.continuous).isClosed.frontier_subset hδt₂_fr
  have hsa_pos : (0 : I) < s_a := lt_of_le_of_ne s_a.2.1 fun h0 ↦
    connectedComponentIn_subset Dᶜ z₀ (hδ_F (mem_range_self t₁))
      (hsa_eq.symm.trans (h0 ▸ β_a.source) ▸ mem_planarDrawingSet_iff.mpr (Or.inl ⟨.inl a, rfl⟩))
  have hsb_pos : (0 : I) < s_b := lt_of_le_of_ne s_b.2.1 fun h0 ↦
    connectedComponentIn_subset Dᶜ z₀ (hδ_F (mem_range_self t₂))
      (hsb_eq.symm.trans (h0 ▸ β_b.source) ▸ mem_planarDrawingSet_iff.mpr (Or.inl ⟨.inl b, rfl⟩))
  let σ₁ : _root_.Path (P.ν (.inl a)) (δ t₁) := (β_a.subpath 0 s_a).cast β_a.source.symm hsa_eq.symm
  let σ₂ : _root_.Path (δ t₁) (δ t₂) := δ.subpath t₁ t₂
  let σ₃ : _root_.Path (δ t₂) (P.ν (.inl b)) :=
    ((β_b.subpath 0 s_b).symm).cast hsb_eq.symm β_b.source.symm
  have hσ₁_sub : range σ₁ ⊆ range β_a := by
    change range (β_a.subpath 0 s_a) ⊆ range β_a
    rw [_root_.Path.range_subpath]; exact image_subset_range _ _
  have hσ₃_sub : range σ₃ ⊆ range β_b := by
    change range (β_b.subpath 0 s_b).symm ⊆ range β_b
    rw [_root_.Path.symm_range, _root_.Path.range_subpath]; exact image_subset_range _ _
  have hσ₁₂_inter : range σ₁ ∩ range σ₂ = {δ t₁} := by
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨σ₁.target_mem_range, σ₂.source_mem_range⟩)
    rintro z ⟨hz1, ⟨s, rfl⟩⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.2 with rfl | rfl | hs
    · exact mem_singleton_iff.mpr σ₂.source
    · exact (Set.disjoint_left.mp hdisj_β (hσ₁_sub hz1) ⟨s_b, hsb_eq.trans σ₂.target.symm⟩).elim
    · exact (hδ_sub_avoid s hs (Or.inl (hσ₁_sub hz1))).elim
  have hσ₁₂_inj : Injective (σ₁.trans σ₂) := TauCeti.injective_path_trans_of_inter_singleton
    ((_root_.Path.injective_subpath_iff hβa_inj 0 s_a).mpr hsa_pos.ne)
    ((_root_.Path.injective_subpath_iff hQ_simp.injective_toPath t₁ t₂).mpr ht₁₂.ne) hσ₁₂_inter
  have hσ₁₂₃_inter : range (σ₁.trans σ₂) ∩ range σ₃ = {δ t₂} := by
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨(σ₁.trans σ₂).target_mem_range, σ₃.source_mem_range⟩)
    rintro z ⟨hz12, hz3⟩
    rcases (_root_.Path.trans_range σ₁ σ₂ ▸ hz12) with hz1 | ⟨s, rfl⟩
    · exact (Set.disjoint_left.mp hdisj_β (hσ₁_sub hz1) (hσ₃_sub hz3)).elim
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.2 with rfl | rfl | hs
      · exact (Set.disjoint_left.mp hdisj_β ⟨s_a, hsa_eq.trans σ₂.source.symm⟩
          (hσ₃_sub hz3)).elim
      · exact mem_singleton_iff.mpr σ₂.target
      · exact (hδ_sub_avoid s hs (Or.inr (hσ₃_sub hz3))).elim
  let γ_ab : _root_.Path (P.ν (.inl a)) (P.ν (.inl b)) := (σ₁.trans σ₂).trans σ₃
  have hγ_inj : Injective γ_ab := TauCeti.injective_path_trans_of_inter_singleton hσ₁₂_inj
    ((_root_.Path.injective_symm_iff _).mpr
      ((_root_.Path.injective_subpath_iff hβb_inj 0 s_b).mpr hsb_pos.ne)) hσ₁₂₃_inter
  refine ⟨γ_ab, hγ_inj, ?_⟩
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hγ_inj]
  refine Set.disjoint_left.mpr fun z ⟨hz_rng, hz_not⟩ hzD ↦
    connectedComponentIn_subset Dᶜ z₀ ?_ hzD
  simp only [γ_ab, _root_.Path.trans_range, mem_union] at hz_rng
  rcases hz_rng with (hz1 | hz2) | hz3
  · obtain ⟨t, rfl⟩ := hσ₁_sub hz1
    exact hβa_F ⟨t, ⟨lt_of_le_of_ne t.2.1 (fun h0 ↦ hz_not (Or.inl (h0 ▸ β_a.source))), t.2.2⟩, rfl⟩
  · change z ∈ range (δ.subpath t₁ t₂) at hz2
    rw [_root_.Path.range_subpath] at hz2; exact hδ_F (image_subset_range _ _ hz2)
  · obtain ⟨t, rfl⟩ := hσ₃_sub hz3
    exact hβb_F ⟨t, ⟨lt_of_le_of_ne t.2.1 (fun h0 ↦ hz_not (Or.inr (h0 ▸ β_b.source))), t.2.2⟩, rfl⟩

/-- Inserting a single uncrossed kite edge between consecutive endpoints `a, b` of a crossing
`c : P.C` (with `G.Adj a b` and `¬ P.pGraph.Adj (.inl a) (.inl b)`) into a finite
`PlanarizedOnePlane G`. -/
noncomputable def insertSingleKiteEdge {V : Type u} [Finite V] {G : SimpleGraph V}
    (P : PlanarizedOnePlane G) (c : P.C) {a b : V}
    (hcons : (P.quad c).IsConsecutive a b) (hadjG : G.Adj a b)
    (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b)) : PlanarizedOnePlane G :=
  addUncrossedEdge P hadjG hnot (exists_kiteEdge_arc P c hcons hadjG hnot).choose
    (exists_kiteEdge_arc P c hcons hadjG hnot).choose_spec.1
    (exists_kiteEdge_arc P c hcons hadjG hnot).choose_spec.2

/-- `insertSingleKiteEdge` preserves the dummy crossing type `P.C` definitionally. -/
theorem insertSingleKiteEdge_C {V : Type u} [Finite V] {G : SimpleGraph V}
    (P : PlanarizedOnePlane G) (c : P.C) {a b : V}
    (hcons : (P.quad c).IsConsecutive a b) (hadjG : G.Adj a b)
    (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b)) :
    (insertSingleKiteEdge P c hcons hadjG hnot).C = P.C := rfl

/-- `insertSingleKiteEdge` preserves every crossing quadruple `P.quad c'` definitionally. -/
@[simp]
theorem insertSingleKiteEdge_quad {V : Type u} [Finite V] {G : SimpleGraph V}
    (P : PlanarizedOnePlane G) (c : P.C) {a b : V}
    (hcons : (P.quad c).IsConsecutive a b) (hadjG : G.Adj a b)
    (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b)) (c' : P.C) :
    (insertSingleKiteEdge P c hcons hadjG hnot).quad c' = P.quad c' := rfl

/-- `insertSingleKiteEdge` preserves all vertex positions `P.ν` definitionally. -/
@[simp]
theorem insertSingleKiteEdge_ν {V : Type u} [Finite V] {G : SimpleGraph V}
    (P : PlanarizedOnePlane G) (c : P.C) {a b : V}
    (hcons : (P.quad c).IsConsecutive a b) (hadjG : G.Adj a b)
    (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b)) (x : V ⊕ P.C) :
    (insertSingleKiteEdge P c hcons hadjG hnot).ν x = P.ν x := rfl

/-- `insertSingleKiteEdge` preserves existing uncrossed kite edges at every crossing. -/
theorem insertSingleKiteEdge_hasKiteEdge_of_hasKiteEdge {V : Type u} [Finite V]
    {G : SimpleGraph V} (P : PlanarizedOnePlane G) (c : P.C) {a b : V}
    (hcons : (P.quad c).IsConsecutive a b) (hadjG : G.Adj a b)
    (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b)) {c' : P.C} (hc' : P.HasKiteEdge c') :
    (insertSingleKiteEdge P c hcons hadjG hnot).HasKiteEdge c' :=
  addUncrossedEdge_hasKiteEdge_of_hasKiteEdge P hadjG hnot _ _ _ hc'

/-- After `insertSingleKiteEdge P c hcons hadjG hnot`, the crossing `c` has an uncrossed kite
edge. -/
theorem insertSingleKiteEdge_hasKiteEdge_self {V : Type u} [Finite V] {G : SimpleGraph V}
    (P : PlanarizedOnePlane G) (c : P.C) {a b : V}
    (hcons : (P.quad c).IsConsecutive a b) (hadjG : G.Adj a b)
    (hnot : ¬ P.pGraph.Adj (.inl a) (.inl b)) :
    (insertSingleKiteEdge P c hcons hadjG hnot).HasKiteEdge c :=
  addUncrossedEdge_hasKiteEdge_self P hadjG hnot _ _ _ hcons

end SingleKiteEdge

/-! ### 4. Iterated Kite-Edge Insertion and Main Entrypoints -/

section IteratedKiteInsertion

/-- **Iterated Kite-Edge Insertion.** Given a finite `PlanarizedOnePlane G` and a subset `S ⊆ P.C`
of crossings each admitting a consecutive edge in `G`, iterating `insertSingleKiteEdge` yields a
`PlanarizedOnePlane G` with an equivalence `e : P.C ≃ P'.C` preserving crossing quadruples such
that every crossing `c ∈ S` has an uncrossed kite edge in `P'`. -/
theorem exists_planarized_hasKiteEdges_on {V : Type u} [Finite V] {G : SimpleGraph V}
    (P : PlanarizedOnePlane G) (S : Set P.C)
    (hS : ∀ c ∈ S, ∃ a b : V, (P.quad c).IsConsecutive a b ∧ G.Adj a b) :
    ∃ (P' : PlanarizedOnePlane G) (e : P.C ≃ P'.C),
      (∀ c : P.C, P'.quad (e c) = P.quad c) ∧ ∀ c ∈ S, P'.HasKiteEdge (e c) := by
  classical
  have hstrong : ∀ n : ℕ, ∀ (Q : PlanarizedOnePlane G) (T : Set Q.C),
      (∀ c ∈ T, ∃ a b : V, (Q.quad c).IsConsecutive a b ∧ G.Adj a b) →
      {c ∈ T | ¬ Q.HasKiteEdge c}.ncard = n →
      ∃ (Q' : PlanarizedOnePlane G) (e : Q.C ≃ Q'.C),
        (∀ c : Q.C, Q'.quad (e c) = Q.quad c) ∧ ∀ c ∈ T, Q'.HasKiteEdge (e c) := by
    intro n
    refine Nat.strongRecOn n fun n ih Q T hT hcard ↦ ?_
    have : Finite Q.C := Q.finite_C
    let M : Set Q.C := {c ∈ T | ¬ Q.HasKiteEdge c}
    have hM_fin : M.Finite := Set.toFinite M
    rcases M.eq_empty_or_nonempty with hM_empty | ⟨c₀, hc₀T, hc₀_not⟩
    · refine ⟨Q, Equiv.refl Q.C, fun _ ↦ rfl, fun c hcT ↦ ?_⟩
      by_contra hnot
      exact Set.eq_empty_iff_forall_notMem.mp hM_empty c ⟨hcT, hnot⟩
    · obtain ⟨a, b, hcons, hadjG⟩ := hT c₀ hc₀T
      have hnot : ¬ Q.pGraph.Adj (.inl a) (.inl b) := fun hadj ↦ hc₀_not ⟨a, b, hcons, hadj⟩
      let Q₁ : PlanarizedOnePlane G := insertSingleKiteEdge Q c₀ hcons hadjG hnot
      let M₁ : Set Q₁.C := {c ∈ T | ¬ Q₁.HasKiteEdge c}
      have hM₁_sub : M₁ ⊆ M \ {c₀} := by
        rintro c ⟨hcT, hcNot⟩
        refine ⟨⟨hcT, fun hcQ ↦ hcNot (insertSingleKiteEdge_hasKiteEdge_of_hasKiteEdge
          Q c₀ hcons hadjG hnot hcQ)⟩, fun hEq ↦
          hcNot (hEq ▸ insertSingleKiteEdge_hasKiteEdge_self Q c₀ hcons hadjG hnot)⟩
      have hM₁_lt : M₁.ncard < n := by
        rw [← hcard]
        exact (Set.ncard_le_ncard hM₁_sub hM_fin.sdiff).trans_lt
          (Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr ⟨hc₀T, hc₀_not⟩) hM_fin)
      exact ih M₁.ncard hM₁_lt Q₁ T hT rfl
  exact hstrong _ P S hS rfl

/-- **All-Kite-Edge Planarisation for $\hat{\mathcal{G}}$.** Every finite graph `G` in
$\hat{\mathcal{G}}$ (admitting a 1-planar drawing with no $\times$-crossings) admits a
`PlanarizedOnePlane G` in which every crossing has an uncrossed kite edge (`HasAllKiteEdges`). -/
theorem exists_planarized_hasAllKiteEdges {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : InGHat G) :
    Nonempty {P : PlanarizedOnePlane G // P.HasAllKiteEdges} := by
  obtain ⟨ν, γ, hX⟩ := hG
  let P₀ := planarizedOfDrawing hX.1
  obtain ⟨P', e, -, hkite⟩ := exists_planarized_hasKiteEdges_on P₀ Set.univ
    (fun c _ ↦ hasConsecutiveEdge_planarizedOfDrawing hX c)
  exact ⟨⟨P', fun c' ↦ by simpa using hkite (e.symm c') (mem_univ _)⟩⟩

/-- **Pinning $\times$-Crossings.** If a finite graph `G` admits a 1-planar drawing with at most
`k` $\times$-crossings, then there exist `m ≤ k`, a pinning family `pin : Fin m → V`, and a
spanning subgraph `G' ≤ G` such that every edge of `G` absent from `G'` is incident to some
`pin i`, and `G'` admits a `PlanarizedOnePlane G'` satisfying `HasAllKiteEdges`. -/
theorem exists_pin_subgraph_planarized_hasAllKiteEdges {V : Type u} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hG : HasAtMostGammaXCrossings G k) :
    ∃ (m : ℕ) (_ : m ≤ k) (pin : Fin m → V) (G' : SimpleGraph V),
      G' ≤ G ∧
      (∀ u v : V, G.Adj u v → ¬ G'.Adj u v → u ∈ range pin ∨ v ∈ range pin) ∧
      Nonempty {P : PlanarizedOnePlane G' // P.HasAllKiteEdges} := by
  classical
  obtain ⟨ν, γ, hD, hcount⟩ := hG
  let P₀ := planarizedOfDrawing hD
  have : Finite P₀.C := P₀.finite_C
  let X : Set P₀.C := {c : P₀.C | IsXCrossing G ν γ c.1}
  let keep₀ : Set P₀.C := Xᶜ
  have hX_le : X.ncard ≤ k := by rwa [← xCrossingCount_eq_ncard_planarizedOfDrawing hD]
  have hkeep₀ : ∀ c ∈ keep₀, ∃ a b : V, (P₀.quad c).IsConsecutive a b ∧ G.Adj a b :=
    fun c hc ↦ (not_isXCrossing_iff_exists_consecutive_planarizedOfDrawing hD c).mp hc
  obtain ⟨P₁, e, hquad, hkite₁⟩ := exists_planarized_hasKiteEdges_on P₀ keep₀ hkeep₀
  let keep₁ : Set P₁.C := e '' keep₀
  have hkeep₁_kite : ∀ c' ∈ keep₁, P₁.HasKiteEdge c' := by
    rintro _ ⟨c, hc, rfl⟩; exact hkite₁ c hc
  let G' : SimpleGraph V := graphDeleteCrossings P₁ keep₁
  let m : ℕ := X.ncard
  have : Finite ↥X := inferInstance
  let φ : Fin m ≃ ↥X := (Finite.equivFinOfCardEq (by simp [m, Set.ncard_def])).symm
  let pin : Fin m → V := fun i ↦ (P₀.quad (φ i).1).u₁
  refine ⟨m, hX_le, pin, G', graphDeleteCrossings_le P₁ keep₁, ?_,
    ⟨⟨planarizedDeleteCrossings P₁ keep₁,
      planarizedDeleteCrossings_hasAllKiteEdges P₁ keep₁ hkeep₁_kite⟩⟩⟩
  intro u v hadj hnot
  obtain ⟨c₁, hc₁_not, heq⟩ := graphDeleteCrossings_deleted_adj P₁ keep₁ hadj hnot
  let c₀ : P₀.C := e.symm c₁
  have hc₀_X : c₀ ∈ X := by
    by_contra hc₀_notX
    exact hc₁_not ⟨c₀, hc₀_notX, e.apply_symm_apply c₁⟩
  have hq_eq : P₁.quad c₁ = P₀.quad c₀ := by simpa [c₀] using hquad c₀
  rw [hq_eq] at heq
  let i : Fin m := φ.symm ⟨c₀, hc₀_X⟩
  have hpin_i : pin i = (P₀.quad c₀).u₁ := by simp [pin, i]
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact Or.inl ⟨i, hpin_i⟩
  · exact Or.inr ⟨i, hpin_i⟩

end IteratedKiteInsertion

end Papers.arxiv_2409_16279

end
