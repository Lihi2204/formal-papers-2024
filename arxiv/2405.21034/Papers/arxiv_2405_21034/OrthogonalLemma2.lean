module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.Defs
public import Papers.arxiv_2405_21034.OrthogonalCuts
public import Papers.arxiv_2405_21034.OrthogonalCutSep
public import Papers.arxiv_2405_21034.OrthogonalCorollary1
public import Papers.arxiv_2405_21034.HananGrid
import Papers.arxiv_2405_21034.OrthogonalL1
import Papers.arxiv_2405_21034.OrthogonalLemma1
import Papers.arxiv_2405_21034.PolygonGeometry
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 2 (`lem:discrete_viewpoints`), Corollary 1 Optimal Form, and Equation `inq:lower_bound`

This module formalizes the structural optimality theorems of Section 3 of Mitchell and Nguyen
(arXiv:2405.21034, `main.tex:73-100, 127-133`):

- **Greedy L1 projection
  (`cutProj`, `greedyCutChain`, `l1GeodesicOpenChainEDist_greedyCutChain_le`)**:
  inductive greedy projection onto ordered essential cuts stays inside `hananGridPoints P s` and
  achieves minimum geodesic chain length (`main.tex:99-100`).
- **Combinatorial characterization (`kWRPOptL1_eq_inf_assign`)**: `kWRPOptL1 P s k` equals the
  minimum over all cut assignments `Fin m → Fin k` of the maximum greedy Hanan-grid tour length.
- **Lemma 2 (`exists_optimal_in_hanan_grid`, `lem:discrete_viewpoints`, `main.tex:90-100`)**:
  there exists an optimal anchored `k`-watchman route solution attaining `kWRPOptL1 P s k`
  whose waypoints all lie in `hananGridPoints P s`.
- **Corollary 1 (`corollary1_optimal_ordered_routes`, `lem:shortest`, `main.tex:73-76`)**:
  there exists an optimal solution `{γ_i}` with cut cover `{C_i}` such that each `γ_i` visits
  `C_i` in boundary order and is a shortest rectilinear tour visiting `C_i`.
- **Boundary perimeter bound & Equation `inq:lower_bound` (`main.tex:127-133`)**:
  `L ≤ |∂P| ≤ n * D` and `L / k ≤ OPT_k ≤ L`.
-/

open Set Metric Filter Topology TauCeti
open scoped ENNReal

namespace Papers.arxiv_2405_21034

public section

/-! ### Part 1: Axis-Aligned Segment Geodesic Distance -/

/-- A 2-vertex rectilinear path along an axis-aligned segment contained in `R`. -/
private def segRectPath {R : Set ℂ} {a b : ℂ} (hax : IsAxisAligned a b)
    (hseg : segment ℝ a b ⊆ R) : RectilinearPath R a b where
  pts := [a, b]
  nonempty := List.cons_ne_nil _ _
  head_eq := rfl
  last_eq := rfl
  chain_valid := List.isChain_pair.mpr ⟨hax, hseg⟩

private lemma segRectPath_length {R : Set ℂ} {a b : ℂ} (hax : IsAxisAligned a b)
    (hseg : segment ℝ a b ⊆ R) : (segRectPath hax hseg).length = l1Dist a b := by
  rw [RectilinearPath.length_eq_foldl]
  simp [segRectPath]

private lemma segRectPath_image {R : Set ℂ} {a b : ℂ} (hax : IsAxisAligned a b)
    (hseg : segment ℝ a b ⊆ R) : (segRectPath hax hseg).image = segment ℝ a b := by
  ext z
  rw [RectilinearPath.mem_image_iff]
  simp only [segRectPath, List.mem_cons, List.not_mem_nil, or_false, List.tail_cons,
    List.zip_cons_cons, List.zip_nil_right, Prod.mk.injEq]
  constructor
  · rintro ((hz | hz) | ⟨u, v, ⟨rfl, rfl⟩, hz⟩)
    · rw [hz]; exact left_mem_segment ℝ a b
    · rw [hz]; exact right_mem_segment ℝ a b
    · exact hz
  · intro hz; exact Or.inr ⟨a, b, ⟨rfl, rfl⟩, hz⟩

/-- The L1 distance between endpoints of a rectilinear path is at most its length. -/
private lemma l1Dist_le_rectilinearPath_length {R : Set ℂ} {a b : ℂ}
    (π : RectilinearPath R a b) : l1Dist a b ≤ π.length := by
  have hshift : ∀ (es : List (ℂ × ℂ)) (init : ℝ),
      es.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) init =
        init + es.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
    intro es
    induction es with
    | nil => intro init; simp
    | cons e es ih =>
      intro init
      simp only [List.foldl_cons, zero_add]
      rw [ih, ih (l1Dist e.1 e.2), add_assoc]
  have htri : ∀ x y z : ℂ, l1Dist x z ≤ l1Dist x y + l1Dist y z := fun x y z ↦ by
    rw [l1Dist_eq, l1Dist_eq, l1Dist_eq]
    linarith [abs_sub_le x.re y.re z.re, abs_sub_le x.im y.im z.im]
  have hlist : ∀ (l : List ℂ) (hne : l ≠ []),
      l1Dist (l.head hne) (l.getLast hne) ≤
        (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons x xs ih =>
      intro _
      cases xs with
      | nil => simp [l1Dist_eq]
      | cons y ys =>
        have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
        have hih := ih hne'
        simp only [List.head_cons, List.getLast_cons hne', List.tail_cons, List.zip_cons_cons,
          List.foldl_cons, zero_add] at hih ⊢
        rw [hshift]
        exact (htri x y _).trans (add_le_add_right hih _)
  have h := hlist π.pts π.nonempty
  rw [π.head_eq, π.last_eq] at h
  rw [RectilinearPath.length_eq_foldl]
  exact h

/-- On an axis-aligned segment contained in `polygonRegion P`, the L1 geodesic distance between
its endpoints equals `ENNReal.ofReal (l1Dist a b)`. -/
private lemma l1GeodesicEDist_eq_of_axisAligned_segment {P : SimplePolygon ℝ ℂ} {a b : ℂ}
    (hax : IsAxisAligned a b) (hseg : segment ℝ a b ⊆ polygonRegion P) :
    l1GeodesicEDist P a b = ENNReal.ofReal (l1Dist a b) := by
  apply le_antisymm
  · exact (l1GeodesicEDist_le (segRectPath hax hseg)).trans_eq (by rw [segRectPath_length])
  · refine le_l1GeodesicEDist fun π ↦ ?_
    exact ENNReal.ofReal_le_ofReal (l1Dist_le_rectilinearPath_length π)

/-! ### Part 2: Greedy L1 Cut Projection and Lemma 2 (`lem:discrete_viewpoints`) -/

/-- Helper collecting the endpoints, axis-alignment, polygon containment, and Hanan-grid membership
of the `j`-th canonical essential cut around `∂P \ {s}`. -/
private lemma essentialCutOrd_geom {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (j : Fin (essentialCuts P s).card) :
    let c := (essentialCutOrd P hP hs_bd j).1
    IsAxisAligned (cutStart P c.1 c.2) (cutEnd P c.1 c.2) ∧
    cutSegment P c.1 c.2 ⊆ polygonRegion P ∧
    cutStart P c.1 c.2 ∈ hananGridPoints P s ∧
    cutEnd P c.1 c.2 ∈ hananGridPoints P s := by
  intro c
  have hess := isEssentialCut_of_mem_essentialCuts (essentialCutOrd P hP hs_bd j).2
  have hprops := cutSegment_properties hP s c.1 c.2 hess.1.1
  exact ⟨isAxisAligned_cutStart_cutEnd hP c.1 c.2, hprops.2.2.2.2.2.2.1,
    cutStart_mem_hananGridPoints P s c.1 c.2, hprops.2.2.2.2.2.2.2⟩

/-- The unique L1 geodesic projection of a point `u ∈ polygonRegion P` onto the `j`-th ordered
essential cut of `P`. -/
noncomputable def cutProj {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (u : ℂ) (hu : u ∈ polygonRegion P) (j : Fin (essentialCuts P s).card) : ℂ :=
  let g := essentialCutOrd_geom hP hs_bd j
  Classical.choose (exists_unique_l1_closest_on_axisAligned_segment hP hu g.1 g.2.1)

/-- `cutProj` lies on the `j`-th essential cut segment. -/
theorem cutProj_mem_cutSegment {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {u : ℂ} (hu : u ∈ polygonRegion P) (j : Fin (essentialCuts P s).card) :
    cutProj hP hs_bd u hu j ∈
      cutSegment P (essentialCutOrd P hP hs_bd j).1.1 (essentialCutOrd P hP hs_bd j).1.2 :=
  (Classical.choose_spec
    (exists_unique_l1_closest_on_axisAligned_segment hP hu
      (essentialCutOrd_geom hP hs_bd j).1 (essentialCutOrd_geom hP hs_bd j).2.1)).1.1

/-- `cutProj` lies in `polygonRegion P`. -/
theorem cutProj_mem_polygonRegion {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {u : ℂ} (hu : u ∈ polygonRegion P) (j : Fin (essentialCuts P s).card) :
    cutProj hP hs_bd u hu j ∈ polygonRegion P :=
  (essentialCutOrd_geom hP hs_bd j).2.1 (cutProj_mem_cutSegment hP hs_bd hu j)

/-- Orthogonal projection additivity (`main.tex:99`): for every point `q` on the `j`-th essential
cut, `l1GeodesicEDist P u (cutProj u j) + ENNReal.ofReal (l1Dist (cutProj u j) q) =
  l1GeodesicEDist P u q`. -/
theorem cutProj_add {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {u : ℂ} (hu : u ∈ polygonRegion P) (j : Fin (essentialCuts P s).card)
    {q : ℂ} (hq : q ∈ cutSegment P (essentialCutOrd P hP hs_bd j).1.1
      (essentialCutOrd P hP hs_bd j).1.2) :
    l1GeodesicEDist P u (cutProj hP hs_bd u hu j) +
      ENNReal.ofReal (l1Dist (cutProj hP hs_bd u hu j) q) = l1GeodesicEDist P u q :=
  (Classical.choose_spec
    (exists_unique_l1_closest_on_axisAligned_segment hP hu
      (essentialCutOrd_geom hP hs_bd j).1 (essentialCutOrd_geom hP hs_bd j).2.1)).1.2 q hq

/-- Geodesic-distance form of `cutProj_add`: for every `q` on the `j`-th essential cut,
`l1GeodesicEDist P u q = l1GeodesicEDist P u (cutProj u j) + l1GeodesicEDist P (cutProj u j) q`. -/
theorem cutProj_geodesic_add {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {u : ℂ} (hu : u ∈ polygonRegion P) (j : Fin (essentialCuts P s).card)
    {q : ℂ} (hq : q ∈ cutSegment P (essentialCutOrd P hP hs_bd j).1.1
      (essentialCutOrd P hP hs_bd j).1.2) :
    l1GeodesicEDist P u q =
      l1GeodesicEDist P u (cutProj hP hs_bd u hu j) +
        l1GeodesicEDist P (cutProj hP hs_bd u hu j) q := by
  have g := essentialCutOrd_geom hP hs_bd j
  have hp' := cutProj_mem_cutSegment hP hs_bd hu j
  have hseg : segment ℝ (cutProj hP hs_bd u hu j) q ⊆ polygonRegion P :=
    ((convex_segment _ _).segment_subset hp' hq).trans g.2.1
  have hax : IsAxisAligned (cutProj hP hs_bd u hu j) q := by
    rw [isAxisAligned_iff]
    rcases isAxisAligned_iff.mp g.1 with hre | him
    · left
      obtain ⟨a₁, b₁, _, _, hab₁, hp'eq⟩ := hp'
      obtain ⟨a₂, b₂, _, _, hab₂, hqeq⟩ := hq
      rw [← hp'eq, ← hqeq]
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, ← hre]
      linear_combination (cutStart P (essentialCutOrd P hP hs_bd j).1.1
        (essentialCutOrd P hP hs_bd j).1.2).re * (hab₁ - hab₂)
    · right
      obtain ⟨a₁, b₁, _, _, hab₁, hp'eq⟩ := hp'
      obtain ⟨a₂, b₂, _, _, hab₂, hqeq⟩ := hq
      rw [← hp'eq, ← hqeq]
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, ← him]
      linear_combination (cutStart P (essentialCutOrd P hP hs_bd j).1.1
        (essentialCutOrd P hP hs_bd j).1.2).im * (hab₁ - hab₂)
  rw [l1GeodesicEDist_eq_of_axisAligned_segment hax hseg]
  exact (cutProj_add hP hs_bd hu j hq).symm

/-- Hanan-grid closure of `cutProj`: if `u ∈ hananGridPoints P s`, then `cutProj u j` also lies
in `hananGridPoints P s`. -/
theorem cutProj_mem_hananGridPoints {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {u : ℂ} (hu : u ∈ polygonRegion P) (huG : u ∈ hananGridPoints P s)
    (j : Fin (essentialCuts P s).card) :
    cutProj hP hs_bd u hu j ∈ hananGridPoints P s := by
  have g := essentialCutOrd_geom hP hs_bd j
  refine l1_closest_mem_hananGridPoints hP hu huG g.2.2.1 g.2.2.2 g.1 g.2.1
    (cutProj_mem_cutSegment hP hs_bd hu j) (fun q hq ↦ ?_)
  rw [← cutProj_add hP hs_bd hu j hq]
  exact le_self_add

/-- The greedy sequence of Hanan-grid contact points obtained by starting at `u ∈ polygonRegion P`
and repeatedly projecting onto the cuts in `cs`. -/
noncomputable def greedyCutChain {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (u : ℂ) (hu : u ∈ polygonRegion P) : List (Fin (essentialCuts P s).card) → List ℂ
  | [] => []
  | j :: rest =>
    let p' := cutProj hP hs_bd u hu j
    p' :: greedyCutChain hP hs_bd p' (cutProj_mem_polygonRegion hP hs_bd hu j) rest

/-- Empty greedy cut chain is `[]`. -/
theorem greedyCutChain_nil {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (u : ℂ) (hu : u ∈ polygonRegion P) :
    greedyCutChain hP hs_bd u hu [] = [] := by rfl

/-- Recursive step of `greedyCutChain`. -/
theorem greedyCutChain_cons {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (u : ℂ) (hu : u ∈ polygonRegion P) (j : Fin (essentialCuts P s).card)
    (rest : List (Fin (essentialCuts P s).card)) :
    greedyCutChain hP hs_bd u hu (j :: rest) =
      cutProj hP hs_bd u hu j ::
        greedyCutChain hP hs_bd (cutProj hP hs_bd u hu j)
          (cutProj_mem_polygonRegion hP hs_bd hu j) rest := by rfl

private lemma greedyCutChain_mem_hananGrid {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {u : ℂ} (hu : u ∈ polygonRegion P) (huG : u ∈ hananGridPoints P s)
    (cs : List (Fin (essentialCuts P s).card)) :
    ∀ p ∈ greedyCutChain hP hs_bd u hu cs, p ∈ polygonRegion P ∧ p ∈ hananGridPoints P s := by
  induction cs generalizing u with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons j rest ih =>
    intro p hp
    rw [greedyCutChain_cons, List.mem_cons] at hp
    have hp'P := cutProj_mem_polygonRegion hP hs_bd hu j
    have hp'G := cutProj_mem_hananGridPoints hP hs_bd hu huG j
    rcases hp with rfl | hp'
    · exact ⟨hp'P, hp'G⟩
    · exact ih hp'P hp'G p hp'

private lemma greedyCutChain_visits {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {u : ℂ} (hu : u ∈ polygonRegion P) (cs : List (Fin (essentialCuts P s).card)) :
    ∀ j ∈ cs, ∃ p ∈ greedyCutChain hP hs_bd u hu cs,
      p ∈ cutSegment P (essentialCutOrd P hP hs_bd j).1.1 (essentialCutOrd P hP hs_bd j).1.2 := by
  induction cs generalizing u with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons c rest ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact ⟨cutProj hP hs_bd u hu j, List.mem_cons_self, cutProj_mem_cutSegment hP hs_bd hu j⟩
    · obtain ⟨p, hp_mem, hp_cut⟩ := ih (cutProj_mem_polygonRegion hP hs_bd hu c) j hj'
      exact ⟨p, List.mem_cons_of_mem _ hp_mem, hp_cut⟩

/-- **Inductive Greedy Optimality (`main.tex:99-100`)**: for any starting point `u ∈ polygonRegion
P`,
any target `t`, any sequence of essential cuts `cs`, and any valid contact sequence `ws` with
`ws.length = cs.length` and `ws[m] ∈ cut(cs[m])`, the open geodesic chain through
`greedyCutChain u cs` is no longer than the open geodesic chain through `ws`. -/
theorem l1GeodesicOpenChainEDist_greedyCutChain_le {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (cs : List (Fin (essentialCuts P s).card)) :
    ∀ (u : ℂ) (hu : u ∈ polygonRegion P) (ws : List ℂ) (t : ℂ),
      ws.length = cs.length →
      (∀ (m : ℕ) (h1 : m < ws.length) (h2 : m < cs.length),
        ws[m]'h1 ∈ cutSegment P (essentialCutOrd P hP hs_bd (cs[m]'h2)).1.1
          (essentialCutOrd P hP hs_bd (cs[m]'h2)).1.2) →
      l1GeodesicOpenChainEDist P u (greedyCutChain hP hs_bd u hu cs) t ≤
        l1GeodesicOpenChainEDist P u ws t := by
  induction cs with
  | nil =>
    intro u hu ws t hlen _
    have hnil : ws = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; exact le_rfl
  | cons c rest ih =>
    intro u hu ws t hlen hvalid
    cases ws with
    | nil => simp at hlen
    | cons w restw =>
      rw [greedyCutChain_cons, l1GeodesicOpenChainEDist_cons, l1GeodesicOpenChainEDist_cons]
      let p' := cutProj hP hs_bd u hu c
      have hp'P : p' ∈ polygonRegion P := cutProj_mem_polygonRegion hP hs_bd hu c
      have hp'_seg : p' ∈ cutSegment P (essentialCutOrd P hP hs_bd c).1.1
          (essentialCutOrd P hP hs_bd c).1.2 := cutProj_mem_cutSegment hP hs_bd hu c
      have hw_seg : w ∈ cutSegment P (essentialCutOrd P hP hs_bd c).1.1
          (essentialCutOrd P hP hs_bd c).1.2 := hvalid 0 (by simp) (by simp)
      have g := essentialCutOrd_geom hP hs_bd c
      have hrep : ∀ r : ℂ, l1GeodesicEDist P u p' + l1GeodesicEDist P p' r ≤
          l1GeodesicEDist P u w + l1GeodesicEDist P w r := fun r ↦
        l1_greedy_replacement_le g.1 g.2.1 hp'_seg hw_seg (cutProj_add hP hs_bd hu c hw_seg)
      have hlen' : restw.length = rest.length := Nat.succ.inj hlen
      have hvalid' : ∀ (m : ℕ) (h1 : m < restw.length) (h2 : m < rest.length),
          restw[m]'h1 ∈ cutSegment P (essentialCutOrd P hP hs_bd (rest[m]'h2)).1.1
            (essentialCutOrd P hP hs_bd (rest[m]'h2)).1.2 := fun m h1 h2 ↦
        hvalid (m + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      have hih := ih p' hp'P restw t hlen' hvalid'
      cases restw with
      | nil =>
        rw [l1GeodesicOpenChainEDist_nil] at hih ⊢
        calc l1GeodesicEDist P u p' +
              l1GeodesicOpenChainEDist P p' (greedyCutChain hP hs_bd p' hp'P rest) t
            ≤ l1GeodesicEDist P u p' + l1GeodesicEDist P p' t := add_le_add_right hih _
          _ ≤ l1GeodesicEDist P u w + l1GeodesicEDist P w t := hrep t
      | cons w₂ restw₂ =>
        rw [l1GeodesicOpenChainEDist_cons] at hih ⊢
        calc l1GeodesicEDist P u p' +
              l1GeodesicOpenChainEDist P p' (greedyCutChain hP hs_bd p' hp'P rest) t
            ≤ l1GeodesicEDist P u p' +
                (l1GeodesicEDist P p' w₂ + l1GeodesicOpenChainEDist P w₂ restw₂ t) :=
              add_le_add_right hih _
          _ = (l1GeodesicEDist P u p' + l1GeodesicEDist P p' w₂) +
                l1GeodesicOpenChainEDist P w₂ restw₂ t := (add_assoc _ _ _).symm
          _ ≤ (l1GeodesicEDist P u w + l1GeodesicEDist P w w₂) +
                l1GeodesicOpenChainEDist P w₂ restw₂ t := add_le_add_left (hrep w₂) _
          _ = l1GeodesicEDist P u w +
                (l1GeodesicEDist P w w₂ + l1GeodesicOpenChainEDist P w₂ restw₂ t) :=
              add_assoc _ _ _

/-- Closed-chain version of `l1GeodesicOpenChainEDist_greedyCutChain_le`. -/
theorem l1GeodesicChainEDist_greedyCutChain_le {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (cs : List (Fin (essentialCuts P s).card)) (ws : List ℂ) (hlen : ws.length = cs.length)
    (hvalid : ∀ (m : ℕ) (h1 : m < ws.length) (h2 : m < cs.length),
      ws[m]'h1 ∈ cutSegment P (essentialCutOrd P hP hs_bd (cs[m]'h2)).1.1
        (essentialCutOrd P hP hs_bd (cs[m]'h2)).1.2) :
    l1GeodesicChainEDist P s
        (greedyCutChain hP hs_bd s (polygonBoundary_subset_polygonRegion P hs_bd) cs) ≤
      l1GeodesicChainEDist P s ws := by
  have hs := polygonBoundary_subset_polygonRegion P hs_bd
  cases cs with
  | nil =>
    rw [greedyCutChain_nil, l1GeodesicChainEDist_nil]
    exact bot_le
  | cons c rest =>
    cases ws with
    | nil => simp at hlen
    | cons w restw =>
      have hopen := l1GeodesicOpenChainEDist_greedyCutChain_le hP hs_bd (c :: rest) s hs
        (w :: restw) s hlen hvalid
      rw [greedyCutChain_cons, l1GeodesicOpenChainEDist_cons,
        l1GeodesicOpenChainEDist_cons] at hopen
      rw [greedyCutChain_cons, l1GeodesicChainEDist_cons, l1GeodesicChainEDist_cons]
      exact hopen

/-- Ordered list of cuts assigned to robot `i` under assignment `assign : Fin m → Fin k`. -/
def assignedCutList {m k : ℕ} (assign : Fin m → Fin k) (i : Fin k) : List (Fin m) :=
  (List.finRange m).filter fun j ↦ assign j == i

/-- Membership characterization for `assignedCutList`. -/
theorem mem_assignedCutList_iff {m k : ℕ} (assign : Fin m → Fin k) (i : Fin k) (j : Fin m) :
    j ∈ assignedCutList assign i ↔ assign j = i := by
  simp [assignedCutList]

/-- `assignedCutList` equals `(List.finRange m).filter fun j ↦ assign j == i`. -/
theorem assignedCutList_eq_filter {m k : ℕ} (assign : Fin m → Fin k) (i : Fin k) :
    assignedCutList assign i = (List.finRange m).filter fun j ↦ assign j == i := by rfl

private lemma assignedCutList_eq_ofFn_orderEmb {m k : ℕ} (assign : Fin m → Fin k) (i : Fin k) :
    let C : Finset (Fin m) := Finset.univ.filter fun j ↦ assign j = i
    assignedCutList assign i = List.ofFn (C.orderEmbOfFin rfl) := by
  intro C
  have h1 : (assignedCutList assign i).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange m).filter _
  have h2 : (List.ofFn (C.orderEmbOfFin rfl)).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun a b hab ↦ (C.orderEmbOfFin rfl).strictMono hab
  have hnd1 : (assignedCutList assign i).Nodup := h1.imp ne_of_lt
  have hnd2 : (List.ofFn (C.orderEmbOfFin rfl)).Nodup := h2.imp ne_of_lt
  have hperm : (assignedCutList assign i).Perm (List.ofFn (C.orderEmbOfFin rfl)) := by
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun j ↦ ?_
    rw [mem_assignedCutList_iff, List.mem_ofFn, ← Set.mem_range, Finset.range_orderEmbOfFin,
      Finset.mem_coe, Finset.mem_filter]
    simp
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ (lt_asymm hab hba).elim) h1 h2

/-- Geodesic chain length of the greedy Hanan-grid tour assigned to robot `i`. -/
noncomputable def greedyAssignTourEDist {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (assign : Fin (essentialCuts P s).card → Fin k) (i : Fin k) : ℝ≥0∞ :=
  l1GeodesicChainEDist P s
    (greedyCutChain hP hs_bd s (polygonBoundary_subset_polygonRegion P hs_bd)
      (assignedCutList assign i))

/-- Maximum greedy Hanan-grid tour length over all `k` robots under `assign`. -/
noncomputable def greedyAssignMaxEDist {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (assign : Fin (essentialCuts P s).card → Fin k) : ℝ≥0∞ :=
  Finset.univ.sup fun i : Fin k ↦ greedyAssignTourEDist hP hs_bd assign i

/-- Upper-bound characterization of `greedyAssignMaxEDist`. -/
theorem greedyAssignMaxEDist_le_iff {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (assign : Fin (essentialCuts P s).card → Fin k) {L : ℝ≥0∞} :
    greedyAssignMaxEDist hP hs_bd assign ≤ L ↔
      ∀ i : Fin k, greedyAssignTourEDist hP hs_bd assign i ≤ L := by
  simp [greedyAssignMaxEDist]

/-- Every robot's greedy tour length is at most `greedyAssignMaxEDist`. -/
theorem greedyAssignTourEDist_le_max {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (assign : Fin (essentialCuts P s).card → Fin k) (i : Fin k) :
    greedyAssignTourEDist hP hs_bd assign i ≤ greedyAssignMaxEDist hP hs_bd assign :=
  Finset.le_sup (f := fun r ↦ greedyAssignTourEDist hP hs_bd assign r) (Finset.mem_univ i)

/-- Expressing `greedyAssignTourEDist` via `l1GeodesicChainEDist` of `greedyCutChain`. -/
theorem greedyAssignTourEDist_eq {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (assign : Fin (essentialCuts P s).card → Fin k) (i : Fin k) :
    greedyAssignTourEDist hP hs_bd assign i =
      l1GeodesicChainEDist P s
        (greedyCutChain hP hs_bd s (polygonBoundary_subset_polygonRegion P hs_bd)
          (assignedCutList assign i)) := by rfl

/-- Realizing any cut assignment `assign : Fin m → Fin k` (`k > 0`) as concrete Hanan-grid
`k`-watchman routes whose lengths equal `greedyAssignTourEDist hP hs_bd assign i`. -/
theorem exists_hananGrid_routes_of_assign {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (hk : 0 < k) (assign : Fin (essentialCuts P s).card → Fin k) :
    ∃ Γ : Fin k → RectilinearTour P s,
      IsRectilinearWatchmanRoutes Γ ∧
      (∀ i : Fin k, ENNReal.ofReal (Γ i).length = greedyAssignTourEDist hP hs_bd assign i) ∧
      (∀ i : Fin k, ∀ z ∈ (Γ i).pts, z ∈ hananGridPoints P s) ∧
      (∀ (i : Fin k) (j : Fin (essentialCuts P s).card), assign j = i →
        ((Γ i).image ∩ cutSegment P (essentialCutOrd P hP hs_bd j).1.1
          (essentialCutOrd P hP hs_bd j).1.2).Nonempty) := by
  classical
  have hs := polygonBoundary_subset_polygonRegion P hs_bd
  have hsG := start_mem_hananGridPoints P s
  have hper : ∀ i : Fin k,
      ∃ γ : RectilinearTour P s,
        (∀ p ∈ greedyCutChain hP hs_bd s hs (assignedCutList assign i), p ∈ γ.image) ∧
        ENNReal.ofReal γ.length = greedyAssignTourEDist hP hs_bd assign i ∧
        (∀ z ∈ γ.pts, z ∈ hananGridPoints P s) := fun i ↦
    exists_rectilinearTour_of_l1GeodesicChain hP hs _
      (fun p hp ↦ (greedyCutChain_mem_hananGrid hP hs_bd hs hsG _ p hp).1)
      (fun p hp ↦ (greedyCutChain_mem_hananGrid hP hs_bd hs hsG _ p hp).2)
  choose Γ hvis hlen hpts using hper
  have hcov_i : ∀ (i : Fin k) (j : Fin (essentialCuts P s).card), assign j = i →
      ((Γ i).image ∩ cutSegment P (essentialCutOrd P hP hs_bd j).1.1
        (essentialCutOrd P hP hs_bd j).1.2).Nonempty := by
    intro i j hji
    obtain ⟨p, hp_chain, hp_cut⟩ := greedyCutChain_visits hP hs_bd hs (assignedCutList assign i) j
      ((mem_assignedCutList_iff assign i j).mpr hji)
    exact ⟨p, hvis i p hp_chain, hp_cut⟩
  refine ⟨Γ, ?_, hlen, hpts, hcov_i⟩
  rw [isRectilinearWatchmanRoutes_iff_visit_essentialCuts hP hs hk]
  intro c hc
  let j := (essentialCutOrd P hP hs_bd).symm ⟨c, hc⟩
  have hj_eq : (essentialCutOrd P hP hs_bd j).1 = c :=
    congrArg Subtype.val ((essentialCutOrd P hP hs_bd).apply_symm_apply ⟨c, hc⟩)
  refine ⟨assign j, ?_⟩
  simpa only [hj_eq] using hcov_i (assign j) j rfl

/-- Helper: `maxRectTourLength Γ = greedyAssignMaxEDist hP hs_bd assign` when each tour matches. -/
private lemma maxRectTourLength_eq_greedyAssignMaxEDist {P : SimplePolygon ℝ ℂ}
    [NeZero P.numVertices] (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (assign : Fin (essentialCuts P s).card → Fin k) (Γ : Fin k → RectilinearTour P s)
    (hlen : ∀ i : Fin k, ENNReal.ofReal (Γ i).length = greedyAssignTourEDist hP hs_bd assign i) :
    maxRectTourLength Γ = greedyAssignMaxEDist hP hs_bd assign := by
  apply le_antisymm
  · rw [maxRectTourLength_le_iff]
    intro i
    rw [hlen i]
    exact greedyAssignTourEDist_le_max hP hs_bd assign i
  · rw [greedyAssignMaxEDist_le_iff]
    intro i
    rw [← hlen i]
    exact maxRectTourLength_le_iff.mp le_rfl i

/-- Exact combinatorial characterization: `kWRPOptL1 P s k` equals the minimum of
`greedyAssignMaxEDist hP hs_bd assign` over all cut assignments `Fin m → Fin k`. -/
theorem kWRPOptL1_eq_inf_assign {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (hk : 0 < k) :
    kWRPOptL1 P s k = Finset.univ.inf' ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
      (fun assign : Fin (essentialCuts P s).card →
        Fin k ↦ greedyAssignMaxEDist hP hs_bd assign) := by
  classical
  apply le_antisymm
  · obtain ⟨assign0, _, hmin⟩ := Finset.exists_mem_eq_inf' ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
      (fun assign : Fin (essentialCuts P s).card → Fin k ↦ greedyAssignMaxEDist hP hs_bd assign)
    rw [hmin]
    obtain ⟨Γ, hfeas, hlen, _, _⟩ := exists_hananGrid_routes_of_assign hP hs_bd hk assign0
    exact (kWRPOptL1_le hfeas).trans_eq
      (maxRectTourLength_eq_greedyAssignMaxEDist hP hs_bd assign0 Γ hlen)
  · refine le_kWRPOptL1 fun Γ hfeas ↦ ?_
    obtain ⟨C, w, hcov, hw_cut, hw_le⟩ := exists_ordered_cut_routes_le hP hs_bd hk Γ hfeas
    let assign : Fin (essentialCuts P s).card → Fin k := fun j ↦ Classical.choose (hcov j)
    have hassign_mem : ∀ j, j ∈ C (assign j) := fun j ↦ Classical.choose_spec (hcov j)
    refine (Finset.inf'_le (f := fun a : Fin (essentialCuts P s).card → Fin k ↦
      greedyAssignMaxEDist hP hs_bd a) (Finset.mem_univ assign)).trans ?_
    rw [greedyAssignMaxEDist_le_iff]
    intro i
    refine le_trans ?_ (maxRectTourLength_le_iff.mp le_rfl i)
    let C' : Finset (Fin (essentialCuts P s).card) := Finset.univ.filter fun j ↦ assign j = i
    have hC'_sub : C' ⊆ C i := by
      intro j hj
      have heq : assign j = i := (Finset.mem_filter.mp hj).2
      exact heq ▸ hassign_mem j
    have hsub_chain : ∀ (A B : Finset (Fin (essentialCuts P s).card)) (hAB : A ⊆ B)
        (wB : Fin B.card → ℂ),
        ∃ wA : Fin A.card → ℂ,
          (∀ m : Fin A.card, ∃ mB : Fin B.card,
            B.orderEmbOfFin rfl mB = A.orderEmbOfFin rfl m ∧ wA m = wB mB) ∧
          l1GeodesicChainEDist P s (List.ofFn wA) ≤ l1GeodesicChainEDist P s (List.ofFn wB) := by
      have hsublist_open : ∀ {l₁ l₂ : List ℂ}, List.Sublist l₁ l₂ → ∀ a b : ℂ,
          l1GeodesicOpenChainEDist P a l₁ b ≤ l1GeodesicOpenChainEDist P a l₂ b := by
        intro l₁ l₂ hsub
        induction hsub with
        | slnil => intro a b; exact le_rfl
        | @cons l₁' l₂' x _ ih =>
          intro a b
          rw [l1GeodesicOpenChainEDist_cons]
          calc l1GeodesicOpenChainEDist P a l₁' b
              ≤ l1GeodesicEDist P a x + l1GeodesicOpenChainEDist P x l₁' b := by
                cases l₁' with
                | nil =>
                  rw [l1GeodesicOpenChainEDist_nil, l1GeodesicOpenChainEDist_nil]
                  exact l1GeodesicEDist_triangle P a x b
                | cons y ys =>
                  rw [l1GeodesicOpenChainEDist_cons, l1GeodesicOpenChainEDist_cons]
                  calc l1GeodesicEDist P a y + l1GeodesicOpenChainEDist P y ys b
                      ≤ (l1GeodesicEDist P a x + l1GeodesicEDist P x y) +
                          l1GeodesicOpenChainEDist P y ys b :=
                        add_le_add_left (l1GeodesicEDist_triangle P a x y) _
                    _ = l1GeodesicEDist P a x +
                          (l1GeodesicEDist P x y + l1GeodesicOpenChainEDist P y ys b) :=
                        add_assoc _ _ _
            _ ≤ l1GeodesicEDist P a x + l1GeodesicOpenChainEDist P x l₂' b :=
                add_le_add_right (ih x b) _
        | @cons_cons l₁' l₂' x _ ih =>
          intro a b
          rw [l1GeodesicOpenChainEDist_cons, l1GeodesicOpenChainEDist_cons]
          exact add_le_add_right (ih x b) _
      intro A B hAB wB
      have hidx : ∀ m : Fin A.card, ∃ mB : Fin B.card,
          B.orderEmbOfFin rfl mB = A.orderEmbOfFin rfl m := fun m ↦ by
        have hmem : A.orderEmbOfFin rfl m ∈ Set.range (B.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hAB (A.orderEmbOfFin_mem rfl m)
        exact hmem
      choose emb hemb using hidx
      have hemb_mono : StrictMono emb := by
        intro a b hab
        apply (B.orderEmbOfFin rfl).strictMono.lt_iff_lt.mp
        rw [hemb a, hemb b]
        exact (A.orderEmbOfFin rfl).strictMono hab
      refine ⟨fun m ↦ wB (emb m), fun m ↦ ⟨emb m, hemb m, rfl⟩, ?_⟩
      have hsub_fin : List.Sublist (List.ofFn emb) (List.finRange B.card) := by
        have hsub_inc : ∀ (N : ℕ) (l : List (Fin N)),
            l.Pairwise (· < ·) → List.Sublist l (List.finRange N) := by
          intro N
          induction N with
          | zero =>
            intro l _
            cases l with
            | nil => exact List.Sublist.slnil
            | cons x _ => exact Fin.elim0 x
          | succ N ihN =>
            intro l hl
            rw [List.finRange_succ]
            cases l with
            | nil => exact List.nil_sublist _
            | cons x xs =>
              rcases List.pairwise_cons.mp hl with ⟨hx_lt, hxs⟩
              by_cases hx0 : x = 0
              · subst hx0
                have hpos : ∀ y ∈ xs, y ≠ 0 := fun y hy h0 ↦ (h0 ▸ hx_lt y hy).false
                let xs' : List (Fin N) := xs.pmap (fun y hy ↦ y.pred hy) hpos
                have hxs_eq : xs = xs'.map Fin.succ := by
                  simp only [xs', List.map_pmap, Fin.succ_pred, List.pmap_eq_map, List.map_id']
                have hxs'_sort : xs'.Pairwise (· < ·) := by
                  rw [hxs_eq, List.pairwise_map] at hxs
                  exact hxs.imp fun h ↦ Fin.succ_lt_succ_iff.mp h
                rw [hxs_eq]
                exact List.Sublist.cons_cons 0 ((ihN xs' hxs'_sort).map Fin.succ)
              · have hpos : ∀ y ∈ x :: xs, y ≠ 0 := by
                  intro y hy h0
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact hx0 h0
                  · exact not_lt_zero (h0 ▸ hx_lt y hy')
                let l' : List (Fin N) := (x :: xs).pmap (fun y hy ↦ y.pred hy) hpos
                have hl_eq : x :: xs = l'.map Fin.succ := by
                  simp only [l', List.map_pmap, Fin.succ_pred, List.pmap_eq_map, List.map_id']
                have hl'_sort : l'.Pairwise (· < ·) := by
                  rw [hl_eq, List.pairwise_map] at hl
                  exact hl.imp fun h ↦ Fin.succ_lt_succ_iff.mp h
                rw [hl_eq]
                exact List.Sublist.cons 0 ((ihN l' hl'_sort).map Fin.succ)
        exact hsub_inc B.card (List.ofFn emb) (List.pairwise_ofFn.mpr fun a b hab ↦ hemb_mono hab)
      have hsub_w : List.Sublist (List.ofFn (fun m ↦ wB (emb m))) (List.ofFn wB) := by
        have h1 : List.ofFn (fun m ↦ wB (emb m)) = (List.ofFn emb).map wB := by
          rw [List.map_ofFn]; rfl
        have h2 : List.ofFn wB = (List.finRange B.card).map wB := List.ofFn_eq_map
        rw [h1, h2]
        exact hsub_fin.map wB
      cases hA : List.ofFn (fun m ↦ wB (emb m)) with
      | nil =>
        rw [l1GeodesicChainEDist_nil]; exact bot_le
      | cons a as =>
        cases hB : List.ofFn wB with
        | nil =>
          rw [hA, hB] at hsub_w
          have hlen := hsub_w.length_le
          simp at hlen
        | cons b bs =>
          rw [hA, hB] at hsub_w
          have hopen := hsublist_open hsub_w s s
          rw [l1GeodesicOpenChainEDist_cons, l1GeodesicOpenChainEDist_cons] at hopen
          rw [l1GeodesicChainEDist_cons, l1GeodesicChainEDist_cons]
          exact hopen
    obtain ⟨w', hw'_eq, hw'_le⟩ := hsub_chain C' (C i) hC'_sub (w i)
    have hcs_eq : assignedCutList assign i = List.ofFn (C'.orderEmbOfFin rfl) :=
      assignedCutList_eq_ofFn_orderEmb assign i
    have hgreedy_le : greedyAssignTourEDist hP hs_bd assign i ≤
        l1GeodesicChainEDist P s (List.ofFn w') := by
      rw [greedyAssignTourEDist_eq, hcs_eq]
      refine l1GeodesicChainEDist_greedyCutChain_le hP hs_bd _ _ (by simp) fun m h1 h2 ↦ ?_
      simp only [List.getElem_ofFn]
      obtain ⟨mB, hmB_eq, hmB_w⟩ := hw'_eq ⟨m, by simp only [List.length_ofFn] at h1; exact h1⟩
      rw [hmB_w, ← hmB_eq]
      exact hw_cut i mB
    exact (hgreedy_le.trans hw'_le).trans (hw_le i)

/-- **Lemma 2 (`lem:discrete_viewpoints`, `main.tex:90-100`)**: for every simple orthogonal polygon
`P`, boundary anchor `s ∈ ∂P`, and `k > 0`, there exists an optimal anchored `k`-watchman route
solution attaining `kWRPOptL1 P s k` whose waypoints all lie in the Hanan grid
`hananGridPoints P s`. -/
theorem exists_optimal_in_hanan_grid {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (hk : 0 < k) :
    ∃ Γ : Fin k → RectilinearTour P s,
      IsRectilinearWatchmanRoutes Γ ∧
      maxRectTourLength Γ = kWRPOptL1 P s k ∧
      ∀ i : Fin k, ∀ z ∈ (Γ i).pts, z ∈ hananGridPoints P s := by
  classical
  have : Nonempty (Fin (essentialCuts P s).card → Fin k) := ⟨fun _ ↦ ⟨0, hk⟩⟩
  obtain ⟨assign, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a : Fin (essentialCuts P s).card → Fin k ↦ greedyAssignMaxEDist hP hs_bd a)
  obtain ⟨Γ, hfeas, hlen, hpts, _⟩ := exists_hananGrid_routes_of_assign hP hs_bd hk assign
  refine ⟨Γ, hfeas, ?_, hpts⟩
  rw [kWRPOptL1_eq_inf_assign hP hs_bd hk, hmin]
  exact maxRectTourLength_eq_greedyAssignMaxEDist hP hs_bd assign Γ hlen

/-- **Corollary 1 (`lem:shortest`, `main.tex:73-76`, full optimal-solution form)**:
there exists an optimal anchored `k`-watchman route solution `Γ` attaining `kWRPOptL1 P s k`
together with essential-cut subsets `C : Fin k → Finset (Fin (essentialCuts P s).card)` covering
all essential cuts such that every `Γ i` visits all cuts in `C i` in boundary order and is a
shortest rectilinear tour visiting `C i` (no shorter tour visits `C i`), with all waypoints in
`hananGridPoints P s`. -/
theorem corollary1_optimal_ordered_routes {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (hk : 0 < k) :
    ∃ (Γ : Fin k → RectilinearTour P s)
      (C : Fin k → Finset (Fin (essentialCuts P s).card)),
      IsRectilinearWatchmanRoutes Γ ∧
      maxRectTourLength Γ = kWRPOptL1 P s k ∧
      (∀ j : Fin (essentialCuts P s).card, ∃ i : Fin k, j ∈ C i) ∧
      (∀ (i : Fin k) (j : Fin (essentialCuts P s).card), j ∈ C i →
        ((Γ i).image ∩ cutSegment P (essentialCutOrd P hP hs_bd j).1.1
          (essentialCutOrd P hP hs_bd j).1.2).Nonempty) ∧
      (∀ (i : Fin k) (γ' : RectilinearTour P s),
        (∀ j ∈ C i,
          (γ'.image ∩ cutSegment P (essentialCutOrd P hP hs_bd j).1.1
            (essentialCutOrd P hP hs_bd j).1.2).Nonempty) →
        (Γ i).length ≤ γ'.length) ∧
      (∀ i : Fin k, ∀ z ∈ (Γ i).pts, z ∈ hananGridPoints P s) := by
  classical
  have : Nonempty (Fin (essentialCuts P s).card → Fin k) := ⟨fun _ ↦ ⟨0, hk⟩⟩
  obtain ⟨assign, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a : Fin (essentialCuts P s).card → Fin k ↦ greedyAssignMaxEDist hP hs_bd a)
  obtain ⟨Γ, hfeas, hlen, hpts, hcov_i⟩ := exists_hananGrid_routes_of_assign hP hs_bd hk assign
  let C : Fin k → Finset (Fin (essentialCuts P s).card) := fun i ↦
    Finset.univ.filter fun j ↦ assign j = i
  refine ⟨Γ, C, hfeas, ?_, fun j ↦ ⟨assign j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩,
    fun i j hj ↦ hcov_i i j (Finset.mem_filter.mp hj).2, ?_, hpts⟩
  · rw [kWRPOptL1_eq_inf_assign hP hs_bd hk, hmin]
    exact maxRectTourLength_eq_greedyAssignMaxEDist hP hs_bd assign Γ hlen
  · intro i γ' hγ'_vis
    obtain ⟨w, hw_cut, hw_le⟩ := exists_ordered_cut_tour_le hP hs_bd (C i) γ' hγ'_vis
    have hcs_eq : assignedCutList assign i = List.ofFn ((C i).orderEmbOfFin rfl) :=
      assignedCutList_eq_ofFn_orderEmb assign i
    have hle_ofReal : ENNReal.ofReal (Γ i).length ≤ ENNReal.ofReal γ'.length := by
      rw [hlen i, greedyAssignTourEDist_eq, hcs_eq]
      refine (l1GeodesicChainEDist_greedyCutChain_le hP hs_bd _ _ (by simp) fun m h1 h2 ↦ ?_).trans
        hw_le
      simp only [List.getElem_ofFn]
      exact hw_cut ⟨m, by simp only [List.length_ofFn] at h1; exact h1⟩
    exact (ENNReal.ofReal_le_ofReal_iff γ'.length_nonneg).mp hle_ofReal

/-! ### Part 3: Boundary Tour Upper Bound and Equation `inq:lower_bound` (`main.tex:127-133`) -/

/-- Walking the entire orthogonal polygon boundary starting from `s ∈ ∂P` produces a rectilinear
tour of length `polygonPerimeter P` whose image equals `polygonBoundary P`. -/
private lemma exists_boundary_rectilinearTour {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    ∃ γ : RectilinearTour P s,
      γ.image = polygonBoundary P ∧ γ.length = polygonPerimeter P := by
  classical
  obtain ⟨e0, hs_e0⟩ := mem_polygonBoundary_iff_exists_edge.mp hs_bd
  let n := P.numVertices
  have hn_pos : 0 < n := NeZero.pos n
  let vOff : ℕ → Fin n := fun d ↦ ⟨(e0.1 + d) % n, Nat.mod_lt _ hn_pos⟩
  have hvOff_succ : ∀ d : ℕ, vOff (d + 1) = finRotate n (vOff d) := fun d ↦ by
    apply Fin.ext
    have hrot : ∀ (N : ℕ) (j : Fin N), (finRotate N j).1 = (j.1 + 1) % N := by
      intro N j
      cases N with
      | zero => exact Fin.elim0 j
      | succ m =>
        rw [coe_finRotate]
        split_ifs with h
        · have hj : j.1 = m := congrArg Fin.val h
          rw [hj, Nat.mod_self]
        · have hj : j.1 ≠ m := fun heq ↦ h (Fin.ext heq)
          exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hrot]
    dsimp only [vOff]
    rw [Nat.mod_add_mod, add_assoc]
  have hwalk : ∀ m : ℕ, m ≤ n - 1 →
      ∃ π : RectilinearPath (polygonRegion P) (P.toPolygon (vOff 1)) (P.toPolygon (vOff (1 + m))),
        π.image = (⋃ r : Fin m, segment ℝ (P.toPolygon (vOff (1 + r.1)))
          (P.toPolygon (finRotate n (vOff (1 + r.1))))) ∪ {P.toPolygon (vOff 1)} ∧
        π.length = ∑ r : Fin m,
          dist (P.toPolygon (vOff (1 + r.1))) (P.toPolygon (finRotate n (vOff (1 + r.1)))) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨RectilinearPath.refl _, ?_, by simp⟩
      rw [RectilinearPath.image_refl]; simp
    | succ m ih =>
      intro hm
      obtain ⟨π₁, himg₁, hlen₁⟩ := ih (by omega)
      let idx := vOff (1 + m)
      have hfin_eq : finRotate n idx = vOff (1 + (m + 1)) := by
        rw [show 1 + (m + 1) = (1 + m) + 1 by omega, hvOff_succ]
      have hax : IsAxisAligned (P.toPolygon idx) (P.toPolygon (vOff (1 + (m + 1)))) :=
        hfin_eq ▸ isAxisAligned_iff.mpr (hP.edge_axisAligned idx)
      have hseg_sub :
          segment ℝ (P.toPolygon idx) (P.toPolygon (vOff (1 + (m + 1)))) ⊆ polygonRegion P :=
        hfin_eq ▸
          (edge_segment_subset_polygonBoundary P idx).trans (polygonBoundary_subset_polygonRegion P)
      let step : RectilinearPath (polygonRegion P) (P.toPolygon (vOff (1 + m)))
          (P.toPolygon (vOff (1 + (m + 1)))) := segRectPath hax hseg_sub
      have hstep_img : step.image =
        segment ℝ (P.toPolygon idx) (P.toPolygon (finRotate n idx)) := by
        rw [segRectPath_image, hfin_eq]
      have hstep_len : step.length = dist (P.toPolygon idx) (P.toPolygon (finRotate n idx)) := by
        rw [segRectPath_length, ← hfin_eq]
        exact (dist_eq_l1Dist_of_axisAligned (hP.edge_axisAligned idx)).symm
      refine ⟨π₁.trans step, ?_, ?_⟩
      · rw [RectilinearPath.image_trans, himg₁, hstep_img]
        ext z
        simp only [mem_union, mem_iUnion, mem_singleton_iff]
        constructor
        · rintro ((⟨r, hr⟩ | rfl) | hlast)
          · exact Or.inl ⟨r.castSucc, hr⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨Fin.last m, hlast⟩
        · rintro (⟨r, hr⟩ | rfl)
          · refine Fin.lastCases ?_ (fun r' ↦ ?_) r hr
            · intro h; exact Or.inr h
            · intro h; exact Or.inl (Or.inl ⟨r', h⟩)
          · exact Or.inl (Or.inr rfl)
      · rw [RectilinearPath.length_trans, hlen₁, hstep_len, Fin.sum_univ_castSucc]
        rfl
  obtain ⟨πmid, hmid_img, hmid_len⟩ := hwalk (n - 1) le_rfl
  have he0_lt : e0.1 < n := e0.isLt
  have hv0 : vOff 0 = e0 := Fin.ext (by simp [vOff, Nat.mod_eq_of_lt he0_lt])
  have hv1 : vOff 1 = finRotate n e0 := by rw [← hv0, ← hvOff_succ 0]
  have hvn : vOff (1 + (n - 1)) = e0 := by
    apply Fin.ext
    simp only [vOff, show 1 + (n - 1) = n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt he0_lt]
  have hax_sub : ∀ {u v : ℂ}, u ∈ segment ℝ (P.toPolygon e0) (P.toPolygon (finRotate n e0)) →
      v ∈ segment ℝ (P.toPolygon e0) (P.toPolygon (finRotate n e0)) → IsAxisAligned u v := by
    intro u v hu hv
    rw [isAxisAligned_iff]
    rcases hP.edge_axisAligned e0 with hre | him
    · left
      have hre' : (P.toPolygon (finRotate n e0)).re = (P.toPolygon e0).re := hre.symm
      obtain ⟨a₁, b₁, _, _, hab₁, rfl⟩ := hu
      obtain ⟨a₂, b₂, _, _, hab₂, rfl⟩ := hv
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hre']
      linear_combination (P.toPolygon e0).re * (hab₁ - hab₂)
    · right
      have him' : (P.toPolygon (finRotate n e0)).im = (P.toPolygon e0).im := him.symm
      obtain ⟨a₁, b₁, _, _, hab₁, rfl⟩ := hu
      obtain ⟨a₂, b₂, _, _, hab₂, rfl⟩ := hv
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, him']
      linear_combination (P.toPolygon e0).im * (hab₁ - hab₂)
  have hseg_e0_sub : segment ℝ (P.toPolygon e0) (P.toPolygon (finRotate n e0)) ⊆ polygonRegion P :=
    (edge_segment_subset_polygonBoundary P e0).trans (polygonBoundary_subset_polygonRegion P)
  have hseg1 : segment ℝ s (P.toPolygon (vOff 1)) ⊆ polygonRegion P :=
    ((convex_segment _ _).segment_subset hs_e0 (hv1 ▸ right_mem_segment ℝ _ _)).trans hseg_e0_sub
  have hseg2 : segment ℝ (P.toPolygon (vOff (1 + (n - 1)))) s ⊆ polygonRegion P :=
    ((convex_segment _ _).segment_subset (hvn ▸ left_mem_segment ℝ _ _) hs_e0).trans hseg_e0_sub
  let pHead := segRectPath (hax_sub hs_e0 (hv1 ▸ right_mem_segment ℝ _ _)) hseg1
  let pTail := segRectPath (hax_sub (hvn ▸ left_mem_segment ℝ _ _) hs_e0) hseg2
  refine ⟨(pHead.trans πmid).trans pTail, ?_, ?_⟩
  · rw [RectilinearPath.image_trans, RectilinearPath.image_trans, hmid_img]
    have hhead_img : pHead.image = segment ℝ s (P.toPolygon (finRotate n e0)) := by
      rw [segRectPath_image, hv1]
    have htail_img : pTail.image = segment ℝ (P.toPolygon e0) s := by
      rw [segRectPath_image, hvn]
    rw [hhead_img, htail_img, hv1]
    have he0_union : segment ℝ (P.toPolygon e0) s ∪ segment ℝ s (P.toPolygon (finRotate n e0)) =
        segment ℝ (P.toPolygon e0) (P.toPolygon (finRotate n e0)) := by
      apply subset_antisymm
      · exact union_subset ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hs_e0)
          ((convex_segment _ _).segment_subset hs_e0 (right_mem_segment ℝ _ _))
      · intro z hz
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs_e0
        obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hz
        by_cases hdb : d ≤ b
        · left
          by_cases hb0 : b = 0
          · have hd0 : d = 0 := by linarith
            have hc1 : c = 1 := by linarith
            rw [hd0, hc1, one_smul, zero_smul, add_zero]
            exact left_mem_segment ℝ _ _
          · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
            refine ⟨1 - d / b, d / b, sub_nonneg.mpr ((div_le_one hb_pos).mpr hdb),
              div_nonneg hd hb, by ring, ?_⟩
            have ha_eq : a = 1 - b := by linarith
            have hc_eq : c = 1 - d := by linarith
            rw [ha_eq, hc_eq]
            simp only [Complex.real_smul]
            push_cast
            field_simp [hb_pos.ne']
            ring
        · right
          push Not at hdb
          have ha_pos : 0 < a := by linarith
          refine ⟨c / a, 1 - c / a, div_nonneg hc ha,
            sub_nonneg.mpr ((div_le_one ha_pos).mpr (by linarith)), by ring, ?_⟩
          have hb_eq : b = 1 - a := by linarith
          have hd_eq : d = 1 - c := by linarith
          rw [hb_eq, hd_eq]
          simp only [Complex.real_smul]
          push_cast
          field_simp [ha_pos.ne']
          ring
    ext z
    rw [mem_polygonBoundary_iff_exists_edge]
    simp only [mem_union, mem_iUnion, mem_singleton_iff]
    constructor
    · rintro ((hz1 | (⟨r, hr⟩ | rfl)) | hz2)
      · exact ⟨e0, he0_union ▸ Or.inr hz1⟩
      · exact ⟨vOff (1 + r.1), hr⟩
      · exact ⟨e0, right_mem_segment ℝ _ _⟩
      · exact ⟨e0, he0_union ▸ Or.inl hz2⟩
    · rintro ⟨j, hj⟩
      by_cases hje0 : j = e0
      · subst hje0
        rcases (he0_union ▸ hj) with hL | hR
        · exact Or.inr hL
        · exact Or.inl (Or.inl hR)
      · let d := (j.1 + n - e0.1) % n
        have hd_ne0 : d ≠ 0 := by
          intro hd0
          dsimp only [d] at hd0
          have heq : j.1 = e0.1 := by
            have := j.isLt; have := e0.isLt
            by_cases hle : e0.1 ≤ j.1
            · have hsum : j.1 + n - e0.1 = n + (j.1 - e0.1) := by omega
              rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hd0; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
          exact hje0 (Fin.ext heq)
        have hd_lt : d < n := Nat.mod_lt _ hn_pos
        let r : Fin (n - 1) := ⟨d - 1, by omega⟩
        have hr_eq : vOff (1 + r.1) = j := by
          apply Fin.ext
          dsimp only [vOff, r, d]
          have : 1 + ((j.1 + n - e0.1) % n - 1) = (j.1 + n - e0.1) % n := by omega
          rw [this, Nat.add_mod_mod]
          have := j.isLt; have := e0.isLt
          have hsum : e0.1 + (j.1 + n - e0.1) = j.1 + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        exact Or.inl (Or.inr (Or.inl ⟨r, hr_eq.symm ▸ hj⟩))
  · rw [RectilinearPath.length_trans, RectilinearPath.length_trans, hmid_len,
      segRectPath_length, segRectPath_length, hv1, hvn]
    have hl1_e0 : l1Dist s (P.toPolygon (finRotate n e0)) + l1Dist (P.toPolygon e0) s =
        dist (P.toPolygon e0) (P.toPolygon (finRotate n e0)) := by
      have h1 : l1Dist s (P.toPolygon (finRotate n e0)) = dist s (P.toPolygon (finRotate n e0)) :=
        (dist_eq_l1Dist_of_axisAligned
          (isAxisAligned_iff.mp (hax_sub hs_e0 (right_mem_segment ℝ _ _)))).symm
      have h2 : l1Dist (P.toPolygon e0) s = dist (P.toPolygon e0) s :=
        (dist_eq_l1Dist_of_axisAligned
          (isAxisAligned_iff.mp (hax_sub (left_mem_segment ℝ _ _) hs_e0))).symm
      rw [h1, h2, add_comm]
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs_e0
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      have hsub1 : P.toPolygon e0 - (a • P.toPolygon e0 + b • P.toPolygon (finRotate n e0)) =
          b • (P.toPolygon e0 - P.toPolygon (finRotate n e0)) := by
        simp only [Complex.real_smul]
        linear_combination -P.toPolygon e0 * habC
      have hsub2 : (a • P.toPolygon e0 + b • P.toPolygon (finRotate n e0)) -
          P.toPolygon (finRotate n e0) =
          a • (P.toPolygon e0 - P.toPolygon (finRotate n e0)) := by
        simp only [Complex.real_smul]
        linear_combination P.toPolygon (finRotate n e0) * habC
      rw [hsub1, hsub2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hb, abs_of_nonneg ha]
      linear_combination ‖P.toPolygon e0 - P.toPolygon (finRotate n e0)‖ * hab
    rw [polygonPerimeter_eq_sum_dist]
    let eIdx : Option (Fin (n - 1)) ≃ Fin n :=
      Equiv.ofBijective (fun o ↦ match o with | none => e0 | some r => vOff (1 + r.1))
        ((Fintype.bijective_iff_injective_and_card (fun o : Option (Fin (n - 1)) ↦
            match o with | none => e0 | some r => vOff (1 + r.1))).mpr ⟨by
          intro x y hxy
          cases x with
          | none =>
            cases y with
            | none => rfl
            | some r =>
              have hv : e0.1 = (e0.1 + (1 + r.1)) % n := congrArg Fin.val hxy
              have hr : 1 + r.1 < n := by omega
              have := e0.isLt
              by_cases hlt : e0.1 + (1 + r.1) < n
              · rw [Nat.mod_eq_of_lt hlt] at hv; omega
              · have hsub : e0.1 + (1 + r.1) = n + (e0.1 + (1 + r.1) - n) := by omega
                rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
          | some r =>
            cases y with
            | none =>
              have hv : (e0.1 + (1 + r.1)) % n = e0.1 := congrArg Fin.val hxy
              have hr : 1 + r.1 < n := by omega
              have := e0.isLt
              by_cases hlt : e0.1 + (1 + r.1) < n
              · rw [Nat.mod_eq_of_lt hlt] at hv; omega
              · have hsub : e0.1 + (1 + r.1) = n + (e0.1 + (1 + r.1) - n) := by omega
                rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
            | some r' =>
              have hv : (e0.1 + (1 + r.1)) % n = (e0.1 + (1 + r'.1)) % n := congrArg Fin.val hxy
              have hr : 1 + r.1 < n := by omega
              have hr' : 1 + r'.1 < n := by omega
              have := e0.isLt
              have hmod : (1 + r.1) % n = (1 + r'.1) % n := by
                by_cases ha : e0.1 + (1 + r.1) < n <;> by_cases hb : e0.1 + (1 + r'.1) < n
                · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
                  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr']; omega
                · rw [Nat.mod_eq_of_lt ha] at hv
                  have : e0.1 + (1 + r'.1) = n + (e0.1 + (1 + r'.1) - n) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
                · rw [Nat.mod_eq_of_lt hb] at hv
                  have : e0.1 + (1 + r.1) = n + (e0.1 + (1 + r.1) - n) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
                · have h1' : e0.1 + (1 + r.1) = n + (e0.1 + (1 + r.1) - n) := by omega
                  have h2' : e0.1 + (1 + r'.1) = n + (e0.1 + (1 + r'.1) - n) := by omega
                  rw [h1', h2', Nat.add_mod_left, Nat.add_mod_left,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
                  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr']; omega
              rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at hmod
              exact congrArg some (Fin.ext (by omega)), by simp; omega⟩)
    rw [← Equiv.sum_comp eIdx, Fintype.sum_option]
    dsimp only [eIdx, Equiv.ofBijective_apply]
    linarith

/-- The shortest single orthogonal watchman route length $L$ satisfies $L \le |\partial P|$
(`main.tex:127`). -/
theorem singleOrthOptL1_le_polygonPerimeter {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    singleOrthOptL1 P s ≤ ENNReal.ofReal (polygonPerimeter P) := by
  obtain ⟨γ, himg, hlen⟩ := exists_boundary_rectilinearTour hP hs_bd
  have hs := polygonBoundary_subset_polygonRegion P hs_bd
  let Γ : Fin 1 → RectilinearTour P s := fun _ ↦ γ
  have hfeas : IsRectilinearWatchmanRoutes Γ := by
    rw [isRectilinearWatchmanRoutes_iff_visit_essentialCuts hP hs zero_lt_one]
    intro c _
    refine ⟨0, cutStart P c.1 c.2, himg.symm ▸ cutStart_mem_polygonBoundary P c.1 c.2,
      left_mem_segment ℝ _ _⟩
  rw [singleOrthOptL1_eq]
  refine (kWRPOptL1_le hfeas).trans ?_
  rw [maxRectTourLength_le_iff]
  intro _
  rw [hlen]

/-- The shortest single orthogonal watchman route length $L$ satisfies $L \le n D$, where $D$ is
the longest edge length (`main.tex:127`), and in particular $L < \top$. -/
theorem singleOrthOptL1_le_mul_maxEdgeLength {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P) :
    singleOrthOptL1 P s ≤ ENNReal.ofReal ((P.numVertices : ℝ) * maxEdgeLength P) :=
  (singleOrthOptL1_le_polygonPerimeter hP hs_bd).trans
    (ENNReal.ofReal_le_ofReal (polygonPerimeter_le_mul_maxEdgeLength P))

/-- **Equation `inq:lower_bound` (`main.tex:130-133`)**: for any `k > 0`,
`L / k ≤ kWRPOptL1 P s k ≤ L` (and both are finite `< ⊤`). -/
theorem singleOrthOptL1_div_k_le_kWRPOptL1_le {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (hk : 0 < k) :
    singleOrthOptL1 P s / (k : ℝ≥0∞) ≤ kWRPOptL1 P s k ∧
    kWRPOptL1 P s k ≤ singleOrthOptL1 P s ∧
    singleOrthOptL1 P s < ⊤ := by
  have hL_fin : singleOrthOptL1 P s < ⊤ :=
    (singleOrthOptL1_le_polygonPerimeter hP hs_bd).trans_lt ENNReal.ofReal_lt_top
  have hle_L : kWRPOptL1 P s k ≤ singleOrthOptL1 P s := by
    rw [singleOrthOptL1_eq]
    refine le_kWRPOptL1 fun Γ₁ hfeas₁ ↦ ?_
    let Γ : Fin k → RectilinearTour P s := fun i ↦
      if i.1 = 0 then Γ₁ 0 else RectilinearPath.refl s
    have hfeas : IsRectilinearWatchmanRoutes Γ := by
      rw [isRectilinearWatchmanRoutes_iff] at hfeas₁ ⊢
      apply subset_antisymm
      · refine iUnion_subset fun i ↦ visibilityRegion_subset (polygonRegion P) _
      · intro z hz
        rw [← hfeas₁] at hz
        obtain ⟨j, hj⟩ := mem_iUnion.mp hz
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        refine mem_iUnion.mpr ⟨⟨0, hk⟩, ?_⟩
        simpa [Γ] using hj
    refine (kWRPOptL1_le hfeas).trans ?_
    rw [maxRectTourLength_le_iff]
    intro i
    dsimp only [Γ]
    split_ifs
    · exact maxRectTourLength_le_iff.mp le_rfl 0
    · simp
  have hdiv_le : singleOrthOptL1 P s / (k : ℝ≥0∞) ≤ kWRPOptL1 P s k := by
    have hk_ne0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hk_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    refine le_kWRPOptL1 fun Γ hfeas ↦ ?_
    rw [ENNReal.div_le_iff hk_ne0 hk_top]
    have hconcat : ∀ (m : ℕ) (f : Fin m → RectilinearTour P s),
        ∃ γ : RectilinearTour P s,
          (⋃ i : Fin m, (f i).image) ⊆ γ.image ∧
          γ.length = ∑ i : Fin m, (f i).length := by
      intro m
      induction m with
      | zero =>
        intro f
        exact ⟨RectilinearPath.refl s, by simp, by simp⟩
      | succ m ih =>
        intro f
        obtain ⟨γ₁, himg₁, hlen₁⟩ := ih (fun i ↦ f i.castSucc)
        refine ⟨γ₁.trans (f (Fin.last m)), ?_, ?_⟩
        · rw [RectilinearPath.image_trans]
          refine iUnion_subset fun i ↦ Fin.lastCases ?_ (fun i' ↦ ?_) i
          · exact subset_union_right
          · exact (subset_iUnion_of_subset i' subset_rfl).trans (himg₁.trans subset_union_left)
        · rw [RectilinearPath.length_trans, hlen₁, Fin.sum_univ_castSucc]
    obtain ⟨γ_all, himg_all, hlen_all⟩ := hconcat k Γ
    have hfeas1 : IsRectilinearWatchmanRoutes (fun _ : Fin 1 ↦ γ_all) := by
      rw [isRectilinearWatchmanRoutes_iff] at hfeas ⊢
      apply subset_antisymm
      · refine iUnion_subset fun _ ↦ visibilityRegion_subset (polygonRegion P) _
      · intro z hz
        rw [← hfeas] at hz
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        refine mem_iUnion.mpr ⟨(0 : Fin 1), ?_⟩
        exact visibilityRegion_mono ((subset_iUnion_of_subset i subset_rfl).trans himg_all) hi
    have hmax1 : maxRectTourLength (fun _ : Fin 1 ↦ γ_all) ≤ ENNReal.ofReal γ_all.length := by
      rw [maxRectTourLength_le_iff]; intro _; exact le_rfl
    rw [singleOrthOptL1_eq]
    calc kWRPOptL1 P s 1
        ≤ maxRectTourLength (fun _ : Fin 1 ↦ γ_all) := kWRPOptL1_le hfeas1
      _ ≤ ENNReal.ofReal γ_all.length := hmax1
      _ = ∑ i : Fin k, ENNReal.ofReal (Γ i).length := by
          rw [hlen_all, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (Γ i).length_nonneg)]
      _ ≤ ∑ _i : Fin k, maxRectTourLength Γ :=
          Finset.sum_le_sum fun i _ ↦ maxRectTourLength_le_iff.mp le_rfl i
      _ = maxRectTourLength Γ * (k : ℝ≥0∞) := by
          simp [mul_comm]
  exact ⟨hdiv_le, hle_L, hL_fin⟩

end

end Papers.arxiv_2405_21034
