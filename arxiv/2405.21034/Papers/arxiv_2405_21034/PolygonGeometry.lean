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
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.FilledHull
import TauCeti.Topology.MetricSpace.Length
import TauCeti.Topology.Path.Variation

/-!
# Simple Polygon Geodesics, Reflex Vertices, and Triangulation

This module develops foundational planar geometry for simple polygons `P : SimplePolygon ℝ ℂ`
under standard Lean axioms:

- **Polygonal chains (`PolygonalChain`)**: finite segment chains inside `polygonRegion P`, their
  canonical realization as bundled `Path`s with `eVariationOn = ENNReal.ofReal polyLength`, and
  upper bounds on `TauCeti.intrinsicEDist`.
- **Local sector structure and reflex vertices (`IsReflexVertex`, `local_sector_of_mem_boundary`)**:
  using `Polygon.IsSimple.exists_mem_nhds_inter_boundary_eq`, near every boundary point `z ∈ ∂P`
  the polygon is a closed circular sector of opening angle `θ_z ∈ (0, 2π)`; non-vertex points
  have `θ_z = π`, convex vertices have `θ_z < π`, and reflex vertices have `θ_z > π`.
- **Local path shortening and vertex-chain geodesics (`exists_geodesic_reflexChain`)**: every
  continuous rectifiable path in `polygonRegion P` is bounded below in length by a simple polygonal
  chain whose internal vertices are reflex vertices of `P`; consequently, `TauCeti.intrinsicEDist`
  is finite everywhere on `polygonRegion P` and attained by a reflex-vertex geodesic chain.
- **Simple polygon triangulation (`PolygonTriangulation`, `exists_triangulation`)**: every simple
  `n`-gon (`3 ≤ n`) admits an ear/diagonal triangulation into `n - 2` closed triangles whose union
  is `polygonRegion P` and whose dual adjacency graph is a tree.
-/

public section

namespace Papers.arxiv_2405_21034

open Metric Set Topology TauCeti
open scoped ENNReal Real unitInterval

/-! ### Polygonal Chains and Bundled Path Realization -/

section PolygonalChains

/-- A finite polygonal chain inside a planar region `R ⊆ ℂ` from `a` to `b`. -/
@[ext]
structure PolygonalChain (R : Set ℂ) (a b : ℂ) where
  /-- Ordered list of vertices along the polygonal chain. -/
  pts : List ℂ
  /-- The list of vertices is nonempty. -/
  nonempty : pts ≠ []
  /-- The chain starts at `a`. -/
  head_eq : pts.head nonempty = a
  /-- The chain ends at `b`. -/
  last_eq : pts.getLast nonempty = b
  /-- Every consecutive segment lies inside `R`. -/
  chain_valid : pts.IsChain (fun u v ↦ segment ℝ u v ⊆ R)

/-- Total Euclidean length of a polygonal chain. -/
noncomputable def PolygonalChain.polyLength {R : Set ℂ} {a b : ℂ}
    (γ : PolygonalChain R a b) : ℝ :=
  (γ.pts.zip γ.pts.tail).foldl (fun acc e ↦ acc + dist e.1 e.2) 0

/-- Geometric image (union of segments) of a polygonal chain. -/
def PolygonalChain.image {R : Set ℂ} {a b : ℂ} (γ : PolygonalChain R a b) : Set ℂ :=
  {z | z ∈ γ.pts ∨ ∃ u v, (u, v) ∈ γ.pts.zip γ.pts.tail ∧ z ∈ segment ℝ u v}

private lemma foldl_dist_shift (l : List (ℂ × ℂ)) (init : ℝ) :
    l.foldl (fun acc e ↦ acc + dist e.1 e.2) init =
      init + l.foldl (fun acc e ↦ acc + dist e.1 e.2) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + dist x.1 x.2), ih (dist x.1 x.2), add_assoc]

/-- The Euclidean length of a polygonal chain is nonnegative. -/
theorem PolygonalChain.polyLength_nonneg {R : Set ℂ} {a b : ℂ} (γ : PolygonalChain R a b) :
    0 ≤ γ.polyLength := by
  unfold PolygonalChain.polyLength
  generalize γ.pts.zip γ.pts.tail = l
  induction l with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_dist_shift]
    exact add_nonneg dist_nonneg ih

/-- Trivial stationary polygonal chain at a point `a`. -/
def PolygonalChain.refl {R : Set ℂ} (a : ℂ) : PolygonalChain R a a where
  pts := [a]
  nonempty := List.cons_ne_nil a []
  head_eq := rfl
  last_eq := rfl
  chain_valid := List.isChain_singleton a

/-- Single-segment polygonal chain from `a` to `b` when `[a, b] ⊆ R`. -/
def PolygonalChain.segment {R : Set ℂ} {a b : ℂ} (hab : _root_.segment ℝ a b ⊆ R) :
    PolygonalChain R a b where
  pts := [a, b]
  nonempty := List.cons_ne_nil a [b]
  head_eq := rfl
  last_eq := rfl
  chain_valid := by simp [hab]

/-- The single-segment chain has length `dist a b`. -/
@[simp]
theorem PolygonalChain.polyLength_segment {R : Set ℂ} {a b : ℂ}
    (hab : _root_.segment ℝ a b ⊆ R) :
    (PolygonalChain.segment hab).polyLength = dist a b := by
  simp [PolygonalChain.polyLength, PolygonalChain.segment]

/-- The stationary chain has length `0`. -/
@[simp]
theorem PolygonalChain.polyLength_refl {R : Set ℂ} (a : ℂ) :
    (PolygonalChain.refl (R := R) a).polyLength = 0 := by
  simp [PolygonalChain.polyLength, PolygonalChain.refl]

/-- Concatenation of two polygonal chains sharing an endpoint. -/
def PolygonalChain.trans {R : Set ℂ} {a b c : ℂ}
    (π₁ : PolygonalChain R a b) (π₂ : PolygonalChain R b c) :
    PolygonalChain R a c where
  pts := π₁.pts ++ π₂.pts.tail
  nonempty := List.append_ne_nil_of_left_ne_nil π₁.nonempty _
  head_eq := by
    rw [List.head_append_of_ne_nil π₁.nonempty]
    exact π₁.head_eq
  last_eq := by
    cases h2 : π₂.pts with
    | nil => exact absurd h2 π₂.nonempty
    | cons x xs =>
      cases xs with
      | nil =>
        have hxb : x = b := by simpa [h2] using π₂.head_eq
        have hxc : x = c := by simpa [h2] using π₂.last_eq
        simpa [hxb.symm.trans hxc] using π₁.last_eq
      | cons y ys =>
        rw [List.tail_cons, List.getLast_append_of_ne_nil _ (List.cons_ne_nil y ys)]
        simpa [h2] using π₂.last_eq
  chain_valid := by
    cases h2 : π₂.pts with
    | nil => exact absurd h2 π₂.nonempty
    | cons x xs =>
      have hxb : x = b := by simpa [h2] using π₂.head_eq
      rw [List.tail_cons, List.isChain_append]
      refine ⟨π₁.chain_valid, ?_, ?_⟩
      · have hch := π₂.chain_valid
        rw [h2] at hch
        exact hch.tail
      · intro u hu v hv
        have hub : u = b := by
          rw [Option.mem_def, List.getLast?_eq_some_getLast π₁.nonempty] at hu
          exact (Option.some.inj hu).symm.trans π₁.last_eq
        have hch := π₂.chain_valid
        rw [h2] at hch
        cases xs with
        | nil => simp at hv
        | cons y ys =>
          have hvy : y = v := by simpa using hv
          subst hub; subst hvy
          rw [← hxb]
          exact (List.isChain_cons_cons.mp hch).1

private lemma zip_tail_append_poly :
    ∀ (l₁ : List ℂ) (h₁ : l₁ ≠ []) (x : ℂ) (xs : List ℂ),
      l₁.getLast h₁ = x →
      (l₁ ++ xs).zip (l₁ ++ xs).tail =
        l₁.zip l₁.tail ++ (x :: xs).zip (x :: xs).tail
  | [], h₁, _, _, _ => absurd rfl h₁
  | [a], _, x, xs, hlast => by
    have hax : a = x := by simpa using hlast
    subst hax
    cases xs <;> simp
  | a :: b :: l₁, _, x, xs, hlast => by
    have hne : b :: l₁ ≠ [] := List.cons_ne_nil b l₁
    have hlast' : (b :: l₁).getLast hne = x := by simpa using hlast
    have ih := zip_tail_append_poly (b :: l₁) hne x xs hlast'
    simpa [List.tail_cons, List.zip_cons_cons] using ih

/-- Concatenation adds Euclidean lengths of polygonal chains. -/
theorem PolygonalChain.polyLength_trans {R : Set ℂ} {a b c : ℂ}
    (π₁ : PolygonalChain R a b) (π₂ : PolygonalChain R b c) :
    (π₁.trans π₂).polyLength = π₁.polyLength + π₂.polyLength := by
  rcases π₂ with ⟨pts2, hne2, hhead2, hlast2, hch2⟩
  cases pts2 with
  | nil => exact absurd rfl hne2
  | cons x xs =>
    have hxb : x = b := hhead2
    have hlast : π₁.pts.getLast π₁.nonempty = x := π₁.last_eq.trans hxb.symm
    dsimp only [PolygonalChain.polyLength, PolygonalChain.trans]
    simp only [List.tail_cons]
    rw [zip_tail_append_poly π₁.pts π₁.nonempty x xs hlast, List.foldl_append, foldl_dist_shift]
    rfl

/-- Realization of a single segment `[u, v] ⊆ R` as a continuous path in `↥R`. -/
noncomputable def segmentPathIn {R : Set ℂ} {u v : ℂ} (huv : _root_.segment ℝ u v ⊆ R) :
    Path (⟨u, huv (left_mem_segment ℝ u v)⟩ : ↥R) ⟨v, huv (right_mem_segment ℝ u v)⟩ where
  toFun t := ⟨AffineMap.lineMap u v (t : ℝ), huv (lineMap_mem_segment ℝ u v t.2)⟩
  continuous_toFun :=
    (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (AffineMap.lineMap_apply_zero u v)
  target' := Subtype.ext (AffineMap.lineMap_apply_one u v)

/-- The total variation (Euclidean length) of `segmentPathIn huv` equals `edist u v`. -/
theorem eVariationOn_segmentPathIn {R : Set ℂ} {u v : ℂ} (huv : _root_.segment ℝ u v ⊆ R) :
    eVariationOn (segmentPathIn huv) univ = ENNReal.ofReal (dist u v) := by
  have hle : eVariationOn (segmentPathIn huv) univ ≤ ENNReal.ofReal (dist u v) := by
    refine iSup_le fun ⟨n, fn, hmono, _⟩ ↦ ?_
    have hterm : ∀ i ∈ Finset.range n,
        edist ((segmentPathIn huv) (fn (i + 1))) ((segmentPathIn huv) (fn i)) =
          ENNReal.ofReal (dist u v * ((fn (i + 1) : ℝ) - (fn i : ℝ))) := by
      intro i _
      change edist (AffineMap.lineMap u v (fn (i + 1) : ℝ))
        (AffineMap.lineMap u v (fn i : ℝ)) = _
      rw [edist_dist]
      congr 1
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_eq_norm,
        dist_eq_norm]
      have hdiff :
          ((1 - (fn (i + 1) : ℝ)) • u + (fn (i + 1) : ℝ) • v) -
            ((1 - (fn i : ℝ)) • u + (fn i : ℝ) • v) =
            ((fn (i + 1) : ℝ) - (fn i : ℝ)) • (v - u) := by
        simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      have hnn : 0 ≤ (fn (i + 1) : ℝ) - (fn i : ℝ) :=
        sub_nonneg.mpr (hmono (Nat.le_succ i))
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, norm_sub_rev, mul_comm]
    dsimp only
    rw [Finset.sum_congr rfl hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      mul_nonneg dist_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ i))))]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.mul_sum]
    have htel :
        ∑ i ∈ Finset.range n, ((fn (i + 1) : ℝ) - (fn i : ℝ)) =
          (fn n : ℝ) - (fn 0 : ℝ) :=
      Finset.sum_range_sub (fun j ↦ (fn j : ℝ)) n
    rw [htel]
    have hle1 : (fn n : ℝ) - (fn 0 : ℝ) ≤ 1 := by
      linarith [(fn n).2.2, (fn 0).2.1]
    nlinarith [dist_nonneg (x := u) (y := v)]
  have hge : ENNReal.ofReal (dist u v) ≤ eVariationOn (segmentPathIn huv) univ := by
    have h01 := eVariationOn.edist_le (segmentPathIn huv) (mem_univ (0 : I)) (mem_univ (1 : I))
    have hed : edist ((segmentPathIn huv) 0) ((segmentPathIn huv) 1) =
      ENNReal.ofReal (dist u v) := by
      rw [edist_dist]
      congr 1
      change dist (AffineMap.lineMap u v (0 : ℝ)) (AffineMap.lineMap u v (1 : ℝ)) = dist u v
      simp [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
    rwa [hed] at h01
  exact le_antisymm hle hge

private noncomputable def listToPath {R : Set ℂ} :
    ∀ (l : List ℂ) (hne : l ≠ []) (_hch : l.IsChain (fun u v ↦ _root_.segment ℝ u v ⊆ R))
      (ha : l.head hne ∈ R) (hb : l.getLast hne ∈ R),
      Path (⟨l.head hne, ha⟩ : ↥R) ⟨l.getLast hne, hb⟩
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, _, ha, _ => Path.refl (⟨a, ha⟩ : ↥R)
  | a :: b :: rest, _, hch, _, hb =>
    have hpair : _root_.segment ℝ a b ⊆ R := (List.isChain_cons_cons.mp hch).1
    have hrest : (b :: rest).IsChain (fun u v ↦ _root_.segment ℝ u v ⊆ R) :=
      (List.isChain_cons_cons.mp hch).2
    have hb_mem : b ∈ R := hpair (right_mem_segment ℝ a b)
    (segmentPathIn hpair).trans
      (listToPath (b :: rest) (List.cons_ne_nil b rest) hrest hb_mem hb)

private lemma eVariationOn_listToPath {R : Set ℂ} :
    ∀ (l : List ℂ) (hne : l ≠ []) (hch : l.IsChain (fun u v ↦ _root_.segment ℝ u v ⊆ R))
      (ha : l.head hne ∈ R) (hb : l.getLast hne ∈ R),
      eVariationOn (listToPath l hne hch ha hb) univ =
        ENNReal.ofReal ((l.zip l.tail).foldl (fun acc e ↦ acc + dist e.1 e.2) 0)
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, _, ha, _ => by
    change eVariationOn (Path.refl (⟨a, ha⟩ : ↥R)) univ = ENNReal.ofReal 0
    rw [Path.eVariationOn_refl, ENNReal.ofReal_zero]
  | a :: b :: rest, _, hch, ha, hb => by
    have hpair : _root_.segment ℝ a b ⊆ R := (List.isChain_cons_cons.mp hch).1
    have hrest : (b :: rest).IsChain (fun u v ↦ _root_.segment ℝ u v ⊆ R) :=
      (List.isChain_cons_cons.mp hch).2
    have hb_mem : b ∈ R := hpair (right_mem_segment ℝ a b)
    have hnonneg :
        0 ≤ ((b :: rest).zip (b :: rest).tail).foldl (fun acc e ↦ acc + dist e.1 e.2) 0 := by
      generalize (b :: rest).zip (b :: rest).tail = pairs
      induction pairs with
      | nil => simp
      | cons e es ih =>
        simp only [List.foldl_cons, zero_add]
        rw [foldl_dist_shift]
        exact add_nonneg dist_nonneg ih
    have hih := eVariationOn_listToPath (b :: rest) (List.cons_ne_nil b rest) hrest hb_mem hb
    have htr := Path.eVariationOn_trans (segmentPathIn hpair)
      (listToPath (b :: rest) (List.cons_ne_nil b rest) hrest hb_mem hb)
    have hstep : eVariationOn (listToPath (a :: b :: rest) (List.cons_ne_nil a
      (b :: rest)) hch ha hb)
        univ = eVariationOn (segmentPathIn hpair) univ +
          eVariationOn (listToPath (b :: rest) (List.cons_ne_nil b rest) hrest hb_mem hb) univ :=
      htr
    rw [hstep, eVariationOn_segmentPathIn, hih]
    simp only [List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
    simp only [List.tail_cons] at hnonneg
    rw [foldl_dist_shift ((b :: rest).zip rest) (dist a b),
      ENNReal.ofReal_add dist_nonneg hnonneg]

/-- Canonical bundled `Path` realization of a `PolygonalChain` inside `↥R`. -/
noncomputable def PolygonalChain.toPath {R : Set ℂ} {a b : ℂ} (γ : PolygonalChain R a b)
    (ha : a ∈ R) (hb : b ∈ R) :
    Path (⟨a, ha⟩ : ↥R) ⟨b, hb⟩ :=
  (listToPath γ.pts γ.nonempty γ.chain_valid (γ.head_eq.symm ▸ ha)
    (γ.last_eq.symm ▸ hb)).cast (Subtype.ext γ.head_eq.symm) (Subtype.ext γ.last_eq.symm)

/-- The total variation (Euclidean length) of `γ.toPath` equals `ENNReal.ofReal γ.polyLength`. -/
theorem PolygonalChain.eVariationOn_toPath {R : Set ℂ} {a b : ℂ} (γ : PolygonalChain R a b)
    (ha : a ∈ R) (hb : b ∈ R) :
    eVariationOn (γ.toPath ha hb) univ = ENNReal.ofReal γ.polyLength := by
  unfold PolygonalChain.toPath PolygonalChain.polyLength
  simpa only [Path.cast_coe] using
    eVariationOn_listToPath γ.pts γ.nonempty γ.chain_valid
      (γ.head_eq.symm ▸ ha) (γ.last_eq.symm ▸ hb)

/-- Every polygonal chain in `R` bounds the intrinsic geodesic distance between its endpoints. -/
theorem PolygonalChain.intrinsicEDist_le {R : Set ℂ} {a b : ℂ} (γ : PolygonalChain R a b)
    (ha : a ∈ R) (hb : b ∈ R) :
    intrinsicEDist (⟨a, ha⟩ : ↥R) ⟨b, hb⟩ ≤ ENNReal.ofReal γ.polyLength := by
  rw [← γ.eVariationOn_toPath ha hb]
  exact (γ.toPath ha hb).intrinsicEDist_le_eVariationOn

/-- Any `RectilinearPath` inside `R` induces a `PolygonalChain` with identical Euclidean and L1
length. -/
def RectilinearPath.toPolygonalChain {R : Set ℂ} {a b : ℂ}
    (γ : RectilinearPath R a b) : PolygonalChain R a b where
  pts := γ.pts
  nonempty := γ.nonempty
  head_eq := γ.head_eq
  last_eq := γ.last_eq
  chain_valid := γ.chain_valid.imp fun _ _ h ↦ h.2

private lemma foldl_dist_eq_l1_of_chain :
    ∀ (l : List ℂ), l.IsChain (fun u v ↦ IsAxisAligned u v) →
      (l.zip l.tail).foldl (fun acc e ↦ acc + dist e.1 e.2) 0 =
        (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hch => by
    have hax : IsAxisAligned a b := (List.isChain_cons_cons.mp hch).1
    have hrest : (b :: rest).IsChain (fun u v ↦ IsAxisAligned u v) :=
      (List.isChain_cons_cons.mp hch).2
    have hih := foldl_dist_eq_l1_of_chain (b :: rest) hrest
    simp only [List.tail_cons] at hih
    simp only [List.tail_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
    rw [foldl_dist_shift, hih, dist_eq_l1Dist_of_axisAligned (isAxisAligned_iff.mp hax)]
    have hshift : ∀ (pairs : List (ℂ × ℂ)) (init : ℝ),
        pairs.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) init =
          init + pairs.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
      intro pairs
      induction pairs with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, zero_add]
        rw [ih (init + l1Dist x.1 x.2), ih (l1Dist x.1 x.2), add_assoc]
    rw [← hshift]

/-- On a rectilinear path, Euclidean length equals L1 length. -/
theorem RectilinearPath.polyLength_toPolygonalChain {R : Set ℂ} {a b : ℂ}
    (γ : RectilinearPath R a b) :
    γ.toPolygonalChain.polyLength = γ.length := by
  rw [RectilinearPath.length_eq_foldl]
  exact foldl_dist_eq_l1_of_chain γ.pts (γ.chain_valid.imp fun _ _ h ↦ h.1)

/-- Every rectilinear tour `γ` induces an `AnchoredTour` of equal Euclidean and L1 length. -/
noncomputable def RectilinearTour.toAnchoredTour {P : SimplePolygon ℝ ℂ} {s : ℂ}
    (hs : s ∈ polygonRegion P) (γ : RectilinearTour P s) : AnchoredTour P s hs :=
  γ.toPolygonalChain.toPath hs hs

/-- The Euclidean tour length of `γ.toAnchoredTour hs` equals `ENNReal.ofReal γ.length`. -/
theorem RectilinearTour.tourLength_toAnchoredTour {P : SimplePolygon ℝ ℂ} {s : ℂ}
    (hs : s ∈ polygonRegion P) (γ : RectilinearTour P s) :
    tourLength (γ.toAnchoredTour hs) = ENNReal.ofReal γ.length := by
  rw [tourLength_eq_eVariationOn]
  unfold RectilinearTour.toAnchoredTour
  rw [PolygonalChain.eVariationOn_toPath, RectilinearPath.polyLength_toPolygonalChain]

end PolygonalChains

/-! ### Planar Cross Product, Angles, and Reflex Vertices -/

section ReflexVertices

/-- The 2D signed cross product (oriented area determinant) `u.re * v.im - u.im * v.re`. -/
def cross2D (u v : ℂ) : ℝ :=
  u.re * v.im - u.im * v.re

/-- Coordinate formula for `cross2D`. -/
theorem cross2D_eq (u v : ℂ) : cross2D u v = u.re * v.im - u.im * v.re := by
  rfl

/-- Antisymmetry of `cross2D`. -/
theorem cross2D_symm (u v : ℂ) : cross2D u v = -cross2D v u := by
  unfold cross2D; ring

/-- `cross2D u u = 0`. -/
@[simp]
theorem cross2D_self (u : ℂ) : cross2D u u = 0 := by
  unfold cross2D; ring

/-- Linearity of `cross2D` in the first argument under real scalar multiplication. -/
theorem cross2D_smul_left (c : ℝ) (u v : ℂ) : cross2D (c • u) v = c * cross2D u v := by
  simp only [cross2D, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im, add_zero]
  ring

/-- Linearity of `cross2D` in the second argument under real scalar multiplication. -/
theorem cross2D_smul_right (c : ℝ) (u v : ℂ) : cross2D u (c • v) = c * cross2D u v := by
  rw [cross2D_symm, cross2D_smul_left, cross2D_symm]; ring

/-- The set of vertices of a simple polygon `P`. -/
noncomputable def vertexFinset (P : SimplePolygon ℝ ℂ) : Finset ℂ :=
  Finset.univ.image fun i : Fin P.numVertices ↦ P.toPolygon i

/-- Every polygon vertex belongs to `vertexFinset P`. -/
theorem vertex_mem_vertexFinset (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) :
    P.toPolygon i ∈ vertexFinset P :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- The cardinality of `vertexFinset P` is at most `P.numVertices`. -/
theorem card_vertexFinset_le (P : SimplePolygon ℝ ℂ) :
    (vertexFinset P).card ≤ P.numVertices :=
  (Finset.card_image_le).trans (by simp)

/-- A point `z ∈ polygonRegion P` is **locally convex** in `P` if there exists an open ball
`ball z ρ` (`ρ > 0`) such that `ball z ρ ∩ polygonRegion P` is convex. -/
def IsLocallyConvexIn (P : SimplePolygon ℝ ℂ) (z : ℂ) : Prop :=
  ∃ ρ > 0, Convex ℝ (ball z ρ ∩ polygonRegion P)

/-- A vertex `i : Fin P.numVertices` of a simple polygon `P` is a **reflex vertex** (interior
angle $> 180^\circ$) if `P.toPolygon i` is not locally convex in `P`. -/
def IsReflexVertex (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) : Prop :=
  ¬ IsLocallyConvexIn P (P.toPolygon i)

/-- A vertex `i : Fin P.numVertices` is a **convex vertex** (interior angle $\le 180^\circ$) if
`P.toPolygon i` is locally convex in `P`. -/
def IsConvexVertex (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) : Prop :=
  IsLocallyConvexIn P (P.toPolygon i)

/-- Every interior point of a simple polygon is locally convex in `P`. -/
theorem isLocallyConvexIn_of_mem_interior {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    {z : ℂ} (hz : z ∈ polygonInterior P) : IsLocallyConvexIn P z := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (isOpen_polygonInterior P) z hz
  refine ⟨ρ, hρ, ?_⟩
  have heq : ball z ρ ∩ polygonRegion P = ball z ρ :=
    inter_eq_left.mpr (hball.trans (polygonInterior_subset_polygonRegion P))
  rw [heq]
  exact convex_ball z ρ

end ReflexVertices

/-! ### Convex Hulls, Local Boundary Sectors, and Internal Diagonals -/

section LocalSectorAndDiagonals

/-- The closure of the interior of a nonempty simple polygon is its closed region. -/
theorem closure_polygonInterior (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    closure (polygonInterior P) = polygonRegion P := by
  rw [polygonInterior_eq_sdiff, polygonRegion_eq_filledHull]
  exact (isJordanCurve_polygonBoundary P).closure_filledHull_sdiff

/-- The frontier of the interior of a nonempty simple polygon is its boundary. -/
theorem frontier_polygonInterior (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    frontier (polygonInterior P) = polygonBoundary P := by
  rw [polygonInterior_eq_sdiff, polygonRegion_eq_filledHull]
  exact (isJordanCurve_polygonBoundary P).frontier_filledHull_sdiff

/-- The interior of a nonempty simple polygon is bounded. -/
theorem isBounded_polygonInterior (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    Bornology.IsBounded (polygonInterior P) :=
  (isBounded_polygonRegion P).subset (polygonInterior_subset_polygonRegion P)

/-- Every closed convex subset of `ℂ` equals its own Jordan filled hull. -/
theorem filledHull_eq_self_of_isClosed_convex {K : Set ℂ} (hKc : IsClosed K) (hKv : Convex ℝ K) :
    filledHull K = K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact filledHull_empty
  · exact subset_antisymm
      ((filledHull_subset_closedConvexHull hne).trans (closedConvexHull_min subset_rfl hKv hKc))
      subset_filledHull

/-- If the boundary of a simple polygon lies inside a closed convex set `K`, then the entire closed
polygon region lies inside `K`. -/
theorem polygonRegion_subset_of_boundary_subset {P : SimplePolygon ℝ ℂ} {K : Set ℂ}
    (hKc : IsClosed K) (hKv : Convex ℝ K) (hsub : polygonBoundary P ⊆ K) :
    polygonRegion P ⊆ K := by
  rw [polygonRegion_eq_filledHull, ← filledHull_eq_self_of_isClosed_convex hKc hKv]
  exact filledHull_mono hsub

/-- Every edge of `P` is a subset of `polygonBoundary P`. -/
theorem edgeSet_subset_polygonBoundary (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) :
    P.toPolygon.edgeSet ℝ i ⊆ polygonBoundary P := by
  rw [polygonBoundary_eq_boundary]
  exact subset_iUnion (fun j ↦ P.toPolygon.edgeSet ℝ j) i

/-- Every segment `[P i, P (finRotate n i)]` lies in `polygonBoundary P`. -/
theorem edge_segment_subset_polygonBoundary (P : SimplePolygon ℝ ℂ) (i : Fin P.numVertices) :
    segment ℝ (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)) ⊆ polygonBoundary P := by
  have h : P.toPolygon.edgeSet ℝ i =
      segment ℝ (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)) := by
    simp [Polygon.edgeSet, affineSegment_eq_segment]
  rw [← h]
  exact edgeSet_subset_polygonBoundary P i

/-- Every point of `polygonBoundary P` lies on some edge segment `[P i, P (finRotate n i)]`. -/
theorem mem_polygonBoundary_iff_exists_edge {P : SimplePolygon ℝ ℂ} {z : ℂ} :
    z ∈ polygonBoundary P ↔
      ∃ i : Fin P.numVertices,
        z ∈ segment ℝ (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)) := by
  rw [polygonBoundary_eq_boundary]
  simp [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment]

/-- Three non-collinear points `a, b, c ∈ ℂ` (with `cross2D (b - a) (c - a) ≠ 0`) span a closed
triangle whose frontier is the union of its three boundary edges. -/
theorem frontier_triangle_eq_union_segments {a b c : ℂ}
    (hnc : cross2D (b - a) (c - a) ≠ 0) :
    frontier (convexHull ℝ ({a, b, c} : Set ℂ)) =
      segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a := by
  set T : Set ℂ := convexHull ℝ ({a, b, c} : Set ℂ)
  set E : Set ℂ := segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a
  set D : ℝ := cross2D (b - a) (c - a)
  -- Explicit barycentric coordinates `(α, β, γ)` with `α + β + γ = 1` and `z = α a + β b + γ c`.
  let βf : ℂ → ℝ := fun z ↦ cross2D (z - a) (c - a) / D
  let γf : ℂ → ℝ := fun z ↦ cross2D (b - a) (z - a) / D
  let αf : ℂ → ℝ := fun z ↦ 1 - βf z - γf z
  have hcont_β : Continuous βf := by
    unfold βf cross2D
    fun_prop
  have hcont_γ : Continuous γf := by
    unfold γf cross2D
    fun_prop
  have hcont_α : Continuous αf := by
    unfold αf
    exact continuous_const.sub hcont_β |>.sub hcont_γ
  have hrecon : ∀ z : ℂ, αf z • a + βf z • b + γf z • c = z := by
    intro z
    apply Complex.ext
    · simp only [αf, βf, γf, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hD : D ≠ 0 := hnc
      field_simp
      dsimp only [D, cross2D]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    · simp only [αf, βf, γf, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have hD : D ≠ 0 := hnc
      field_simp
      dsimp only [D, cross2D]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
  have hβ_aff : ∀ x y : ℂ, ∀ u v : ℝ, u + v = 1 → βf (u • x + v • y) = u * βf x + v * βf y := by
    intro x y u v h1
    have hv : v = 1 - u := by linarith
    subst hv
    simp only [βf, cross2D, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero]
    have hD : D ≠ 0 := hnc
    field_simp
    ring
  have hγ_aff : ∀ x y : ℂ, ∀ u v : ℝ, u + v = 1 → γf (u • x + v • y) = u * γf x + v * γf y := by
    intro x y u v h1
    have hv : v = 1 - u := by linarith
    subst hv
    simp only [γf, cross2D, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero]
    have hD : D ≠ 0 := hnc
    field_simp
    ring
  have hα_aff : ∀ x y : ℂ, ∀ u v : ℝ, u + v = 1 → αf (u • x + v • y) = u * αf x + v * αf y := by
    intro x y u v h1
    simp only [αf, hβ_aff x y u v h1, hγ_aff x y u v h1]
    have hv : v = 1 - u := by linarith
    subst hv
    ring
  have hmem_T : ∀ z : ℂ, z ∈ T ↔ 0 ≤ αf z ∧ 0 ≤ βf z ∧ 0 ≤ γf z := by
    intro z
    constructor
    · intro hz
      have hsub : T ⊆ {w | 0 ≤ αf w ∧ 0 ≤ βf w ∧ 0 ≤ γf w} := by
        refine convexHull_min ?_ ?_
        · intro w hw
          rcases hw with rfl | rfl | rfl
          · simp [αf, βf, γf, cross2D]
          · simp [αf, βf, γf, D, div_self hnc]
          · simp [αf, βf, γf, D, div_self hnc]
        · intro x hx y hy u v hu hv huv
          refine ⟨?_, ?_, ?_⟩
          · rw [hα_aff x y u v huv]
            exact add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1)
          · rw [hβ_aff x y u v huv]
            exact add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1)
          · rw [hγ_aff x y u v huv]
            exact add_nonneg (mul_nonneg hu hx.2.2) (mul_nonneg hv hy.2.2)
      exact hsub hz
    · rintro ⟨hα, hβ, hγ⟩
      have hconv : Convex ℝ T := convex_convexHull ℝ _
      have haT : a ∈ T := subset_convexHull ℝ _ (by simp)
      have hbT : b ∈ T := subset_convexHull ℝ _ (by simp)
      have hcT : c ∈ T := subset_convexHull ℝ _ (by simp)
      by_cases hsum : βf z + γf z = 0
      · have hβ0 : βf z = 0 := by linarith
        have hγ0 : γf z = 0 := by linarith
        have hα1 : αf z = 1 := by simp [αf, hβ0, hγ0]
        have hza : z = a := by
          have := hrecon z
          simpa [hα1, hβ0, hγ0] using this.symm
        exact hza ▸ haT
      · have hpos : 0 < βf z + γf z := lt_of_le_of_ne (add_nonneg hβ hγ) (Ne.symm hsum)
        let w : ℂ := (βf z / (βf z + γf z)) • b + (γf z / (βf z + γf z)) • c
        have hwT : w ∈ T := hconv hbT hcT (div_nonneg hβ hpos.le) (div_nonneg hγ hpos.le)
          (by field_simp)
        have hzw : αf z • a + (βf z + γf z) • w = z := by
          dsimp only [w]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
            mul_div_cancel₀ _ hpos.ne', ← add_assoc]
          exact hrecon z
        rw [← hzw]
        exact hconv haT hwT hα hpos.le (by simp [αf])
  have hT_closed : IsClosed T := by
    have heq : T = {z | 0 ≤ αf z} ∩ {z | 0 ≤ βf z} ∩ {z | 0 ≤ γf z} := by
      ext z; simp [hmem_T z, and_assoc]
    rw [heq]
    exact ((isClosed_le continuous_const hcont_α).inter
      (isClosed_le continuous_const hcont_β)).inter (isClosed_le continuous_const hcont_γ)
  have hopen_sub : {z | 0 < αf z ∧ 0 < βf z ∧ 0 < γf z} ⊆ interior T := by
    refine interior_maximal (fun z hz ↦ (hmem_T z).mpr ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) ?_
    have heq : {z | 0 < αf z ∧ 0 < βf z ∧ 0 < γf z} =
        {z | 0 < αf z} ∩ {z | 0 < βf z} ∩ {z | 0 < γf z} := by
      ext z; simp [and_assoc]
    rw [heq]
    exact ((isOpen_lt continuous_const hcont_α).inter
      (isOpen_lt continuous_const hcont_β)).inter (isOpen_lt continuous_const hcont_γ)
  -- Every point of `T` with some coordinate `= 0` lies on `E` and is a limit of exterior points.
  have hE_iff : ∀ z ∈ T, z ∈ E ↔ αf z = 0 ∨ βf z = 0 ∨ γf z = 0 := by
    intro z hz
    obtain ⟨hα, hβ, hγ⟩ := (hmem_T z).mp hz
    constructor
    · rintro ((hab | hbc) | hca)
      · rcases hab with ⟨u, v, hu, hv, huv, rfl⟩
        right; right
        simp only [γf, cross2D, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
          zero_mul, sub_zero, add_zero]
        have h0 : (b.re - a.re) * (u * a.im + v * b.im - a.im) -
            (b.im - a.im) * (u * a.re + v * b.re - a.re) = 0 := by
          have : u = 1 - v := by linarith
          subst this; ring
        rw [h0, zero_div]
      · rcases hbc with ⟨u, v, hu, hv, huv, rfl⟩
        left
        have hβ_eq : βf (u • b + v • c) = u := by
          simp only [βf, cross2D, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
            zero_mul, sub_zero, add_zero]
          have hnum : (u * b.re + v * c.re - a.re) * (c.im - a.im) -
              (u * b.im + v * c.im - a.im) * (c.re - a.re) = u * D := by
            have : v = 1 - u := by linarith
            subst this
            simp only [D, cross2D, Complex.sub_re, Complex.sub_im]
            ring
          rw [hnum, mul_div_cancel_right₀ _ hnc]
        have hγ_eq : γf (u • b + v • c) = v := by
          simp only [γf, cross2D, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
            zero_mul, sub_zero, add_zero]
          have hnum : (b.re - a.re) * (u * b.im + v * c.im - a.im) -
              (b.im - a.im) * (u * b.re + v * c.re - a.re) = v * D := by
            have : u = 1 - v := by linarith
            subst this
            simp only [D, cross2D, Complex.sub_re, Complex.sub_im]
            ring
          rw [hnum, mul_div_cancel_right₀ _ hnc]
        have h1 : αf (u • b + v • c) = 0 := by
          dsimp only [αf]; rw [hβ_eq, hγ_eq]; linarith
        exact h1
      · rcases hca with ⟨u, v, hu, hv, huv, rfl⟩
        right; left
        simp only [βf, cross2D, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
          zero_mul, sub_zero, add_zero]
        have h0 : (u * c.re + v * a.re - a.re) * (c.im - a.im) -
            (u * c.im + v * a.im - a.im) * (c.re - a.re) = 0 := by
          have : v = 1 - u := by linarith
          subst this; ring
        rw [h0, zero_div]
    · rintro (hα0 | hβ0 | hγ0)
      · left; right
        refine ⟨βf z, γf z, hβ, hγ, by linarith [show αf z = 1 - βf z - γf z from rfl], ?_⟩
        have := hrecon z; simpa [hα0] using this
      · right
        refine ⟨γf z, αf z, hγ, hα, by linarith [show αf z = 1 - βf z - γf z from rfl], ?_⟩
        have := hrecon z
        simpa [hβ0, add_comm] using this
      · left; left
        refine ⟨αf z, βf z, hα, hβ, by linarith [show αf z = 1 - βf z - γf z from rfl], ?_⟩
        have := hrecon z; simpa [hγ0] using this
  -- Prove `frontier T = E`.
  ext z
  rw [frontier_eq_closure_inter_closure, hT_closed.closure_eq]
  constructor
  · rintro ⟨hzT, hzC⟩
    rw [hE_iff z hzT]
    by_contra hpos
    push Not at hpos
    obtain ⟨hα, hβ, hγ⟩ := (hmem_T z).mp hzT
    have hzInt : z ∈ interior T := hopen_sub
      ⟨lt_of_le_of_ne hα (Ne.symm hpos.1), lt_of_le_of_ne hβ (Ne.symm hpos.2.1),
        lt_of_le_of_ne hγ (Ne.symm hpos.2.2)⟩
    have : z ∉ closure Tᶜ := by
      rw [closure_compl, mem_compl_iff, not_not]
      exact hzInt
    exact this hzC
  · intro hzE
    have hE_sub_T : E ⊆ T := by
      have hconv : Convex ℝ T := convex_convexHull ℝ _
      have haT : a ∈ T := subset_convexHull ℝ _ (by simp)
      have hbT : b ∈ T := subset_convexHull ℝ _ (by simp)
      have hcT : c ∈ T := subset_convexHull ℝ _ (by simp)
      rintro w ((hab | hbc) | hca)
      · exact hconv.segment_subset haT hbT hab
      · exact hconv.segment_subset hbT hcT hbc
      · exact hconv.segment_subset hcT haT hca
    have hzT : z ∈ T := hE_sub_T hzE
    refine ⟨hzT, ?_⟩
    -- Perturb `z` slightly outward from the centroid `m = (a + b + c) / 3` to leave `T`.
    let m : ℂ := ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c)
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hm_β : βf m = 1 / 3 := by
      have hD : D ≠ 0 := hnc
      simp only [βf, m]
      field_simp
      dsimp only [D, cross2D]
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, zero_mul, sub_zero, add_zero]
      ring
    have hm_γ : γf m = 1 / 3 := by
      have hD : D ≠ 0 := hnc
      simp only [γf, m]
      field_simp
      dsimp only [D, cross2D]
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, zero_mul, sub_zero, add_zero]
      ring
    have hm_α : αf m = 1 / 3 := by
      simp only [αf, hm_β, hm_γ]; ring
    have hzm : z ≠ m := by
      intro h; subst h
      rcases (hE_iff m hzT).mp hzE with h0 | h0 | h0 <;> linarith
    let δ : ℝ := min (ε / (2 * dist z m)) 1
    have hδ_pos : 0 < δ := lt_min (div_pos hε (mul_pos (by norm_num) (dist_pos.mpr hzm))) one_pos
    let w : ℂ := z + δ • (z - m)
    have hdw : dist z w < ε := by
      have hdiff : z - w = -(δ • (z - m)) := by dsimp only [w]; abel
      rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos,
        ← dist_eq_norm]
      have hle : δ ≤ ε / (2 * dist z m) := min_le_left _ _
      have hpos : 0 < dist z m := dist_pos.mpr hzm
      have h1 : δ * dist z m ≤ ε / (2 * dist z m) * dist z m :=
        mul_le_mul_of_nonneg_right hle hpos.le
      have h2 : ε / (2 * dist z m) * dist z m = ε / 2 := by field_simp
      linarith
    have hw_not : w ∉ T := by
      intro hwT
      obtain ⟨hwα, hwβ, hwγ⟩ := (hmem_T w).mp hwT
      have hscale : ∀ (f : ℂ → ℝ),
          (∀ x y u v, u + v = 1 → f (u • x + v • y) = u * f x + v * f y) →
          f w = (1 + δ) * f z - δ * f m := by
        intro f hf
        have hw_eq : w = (1 + δ) • z + (-δ) • m := by
          dsimp only [w]; rw [add_smul, one_smul, smul_sub, neg_smul]; abel
        rw [hw_eq, hf z m (1 + δ) (-δ) (by ring)]
        ring
      rcases (hE_iff z hzT).mp hzE with h0 | h0 | h0
      · have := hscale αf hα_aff; rw [h0, hm_α] at this; linarith
      · have := hscale βf hβ_aff; rw [h0, hm_β] at this; linarith
      · have := hscale γf hγ_aff; rw [h0, hm_γ] at this; linarith
    exact ⟨w, hw_not, hdw⟩

/-- A simple 3-gon's closed region equals the convex hull of its three vertices. -/
theorem polygonRegion_eq_convexHull_of_three (P : SimplePolygon ℝ ℂ)
    (h3 : P.numVertices = 3) :
    let v0 := P.toPolygon ⟨0, by omega⟩
    let v1 := P.toPolygon ⟨1, by omega⟩
    let v2 := P.toPolygon ⟨2, by omega⟩
    cross2D (v1 - v0) (v2 - v0) ≠ 0 ∧
      polygonRegion P = convexHull ℝ ({v0, v1, v2} : Set ℂ) := by
  dsimp only
  set i0 : Fin P.numVertices := ⟨0, by omega⟩
  set i1 : Fin P.numVertices := ⟨1, by omega⟩
  set i2 : Fin P.numVertices := ⟨2, by omega⟩
  set v0 := P.toPolygon i0
  set v1 := P.toPolygon i1
  set v2 := P.toPolygon i2
  have : NeZero P.numVertices := ⟨by omega⟩
  have hrot0 : finRotate P.numVertices i0 = i1 := by
    apply Fin.ext; simp [finRotate_apply, i0, i1, h3]
  have hrot1 : finRotate P.numVertices i1 = i2 := by
    apply Fin.ext; simp [finRotate_apply, i1, i2, Fin.val_add, h3]
  have hrot2 : finRotate P.numVertices i2 = i0 := by
    apply Fin.ext; simp [finRotate_apply, i2, i0, Fin.val_add, h3]
  have hbdy : polygonBoundary P = segment ℝ v0 v1 ∪ segment ℝ v1 v2 ∪ segment ℝ v2 v0 := by
    ext z
    rw [mem_polygonBoundary_iff_exists_edge]
    constructor
    · rintro ⟨i, hi⟩
      have hcases : i = i0 ∨ i = i1 ∨ i = i2 := by
        have hlt : i.1 < 3 := by omega
        rcases (show i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 by omega) with h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
      rcases hcases with rfl | rfl | rfl
      · left; left; simpa [hrot0, v0, v1] using hi
      · left; right; simpa [hrot1, v1, v2] using hi
      · right; simpa [hrot2, v2, v0] using hi
    · rintro ((h | h) | h)
      · exact ⟨i0, by simpa [hrot0, v0, v1] using h⟩
      · exact ⟨i1, by simpa [hrot1, v1, v2] using h⟩
      · exact ⟨i2, by simpa [hrot2, v2, v0] using h⟩
  -- Non-collinearity: if `v0, v1, v2` were collinear, one vertex would lie in the opposite edge.
  have hnc : cross2D (v1 - v0) (v2 - v0) ≠ 0 := by
    intro hzero
    have h01 : v0 ≠ v1 := by
      have := P.isSimple.hasNondegenerateEdges i0
      simpa [hrot0, v0, v1] using this
    have h12 : v1 ≠ v2 := by
      have := P.isSimple.hasNondegenerateEdges i1
      simpa [hrot1, v1, v2] using this
    have h20 : v2 ≠ v0 := by
      have := P.isSimple.hasNondegenerateEdges i2
      simpa [hrot2, v2, v0] using this
    have hex_t : ∃ t : ℝ, v2 - v0 = t • (v1 - v0) := by
      have hne : (v1 - v0).re ≠ 0 ∨ (v1 - v0).im ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply h01
        exact (sub_eq_zero.mp (Complex.ext hboth.1 hboth.2)).symm
      rcases hne with hre | him
      · refine ⟨(v2 - v0).re / (v1 - v0).re, ?_⟩
        apply Complex.ext
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          exact (div_mul_cancel₀ _ hre).symm
        · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          have hc : (v1 - v0).re * (v2 - v0).im = (v1 - v0).im * (v2 - v0).re := by
            unfold cross2D at hzero; linarith
          field_simp; linarith
      · refine ⟨(v2 - v0).im / (v1 - v0).im, ?_⟩
        apply Complex.ext
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          have hc : (v1 - v0).re * (v2 - v0).im = (v1 - v0).im * (v2 - v0).re := by
            unfold cross2D at hzero; linarith
          field_simp; linarith
        · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          exact (div_mul_cancel₀ _ him).symm
    obtain ⟨t, ht⟩ := hex_t
    have hi01 : i0 ≠ i1 := by intro h; exact h01 (congrArg P.toPolygon h)
    have hi12 : i1 ≠ i2 := by intro h; exact h12 (congrArg P.toPolygon h)
    have hi20 : i2 ≠ i0 := by intro h; exact h20 (congrArg P.toPolygon h)
    by_cases ht0 : t ≤ 0
    · have hpos : 0 < 1 - t := by linarith
      have hv0_mem : v0 ∈ P.toPolygon.edgeSet ℝ i1 := by
        rw [Polygon.edgeSet, affineSegment_eq_segment, hrot1]
        refine ⟨-t / (1 - t), 1 / (1 - t), div_nonneg (by linarith) hpos.le,
          div_nonneg zero_le_one hpos.le, by field_simp; ring, ?_⟩
        have hv2 : v2 = v0 + t • (v1 - v0) := eq_add_of_sub_eq' ht
        change (-t / (1 - t)) • v1 + (1 / (1 - t)) • v2 = v0
        rw [hv2, smul_add, smul_smul, smul_sub]
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
          field_simp <;> ring
      exact P.isSimple.apply_notMem_edgeSet hi01 (by rw [hrot1]; exact hi20.symm) hv0_mem
    · push Not at ht0
      by_cases ht1 : t ≤ 1
      · have hv2_mem : v2 ∈ P.toPolygon.edgeSet ℝ i0 := by
          rw [Polygon.edgeSet, affineSegment_eq_segment, hrot0]
          refine ⟨1 - t, t, by linarith, ht0.le, by ring, ?_⟩
          have hv2 : v2 = v0 + t • (v1 - v0) := eq_add_of_sub_eq' ht
          change (1 - t) • v0 + t • v1 = v2
          rw [hv2]
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
        exact P.isSimple.apply_notMem_edgeSet hi20 (by rw [hrot0]; exact hi12.symm) hv2_mem
      · push Not at ht1
        have hv1_mem : v1 ∈ P.toPolygon.edgeSet ℝ i2 := by
          rw [Polygon.edgeSet, affineSegment_eq_segment, hrot2]
          refine ⟨1 / t, 1 - 1 / t, div_nonneg zero_le_one (by linarith),
            by rw [sub_nonneg, div_le_one (by linarith)]; exact ht1.le, by ring, ?_⟩
          have hv2 : v2 = v0 + t • (v1 - v0) := eq_add_of_sub_eq' ht
          change (1 / t) • v2 + (1 - 1 / t) • v0 = v1
          rw [hv2]
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
            field_simp <;> ring
        exact P.isSimple.apply_notMem_edgeSet hi12 (by rw [hrot2]; exact hi01.symm) hv1_mem
  refine ⟨hnc, ?_⟩
  set T : Set ℂ := convexHull ℝ ({v0, v1, v2} : Set ℂ)
  have hfr : frontier T = polygonBoundary P := by
    rw [hbdy]
    exact frontier_triangle_eq_union_segments hnc
  have hTc : IsCompact T :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite ({v0, v1, v2} : Set ℂ))
  have hT_sub : T ⊆ polygonRegion P := by
    rw [polygonRegion_eq_filledHull]
    exact subset_filledHull_of_frontier_subset hTc.isBounded (le_of_eq hfr)
  have hP_sub : polygonRegion P ⊆ T := by
    refine polygonRegion_subset_of_boundary_subset hTc.isClosed (convex_convexHull ℝ _) ?_
    rw [← hfr]
    exact hTc.isClosed.frontier_subset
  exact subset_antisymm hP_sub hT_sub

/-- Barycentric characterization of membership in a nondegenerate closed triangle
`convexHull ℝ {a, b, c}` (`cross2D (b - a) (c - a) ≠ 0`). -/
theorem mem_convexHull_three_iff {a b c z : ℂ} (hnc : cross2D (b - a) (c - a) ≠ 0) :
    z ∈ convexHull ℝ ({a, b, c} : Set ℂ) ↔
      0 ≤ 1 - cross2D (z - a) (c - a) / cross2D (b - a) (c - a) -
            cross2D (b - a) (z - a) / cross2D (b - a) (c - a) ∧
      0 ≤ cross2D (z - a) (c - a) / cross2D (b - a) (c - a) ∧
      0 ≤ cross2D (b - a) (z - a) / cross2D (b - a) (c - a) := by
  set D : ℝ := cross2D (b - a) (c - a)
  let βf : ℂ → ℝ := fun w ↦ cross2D (w - a) (c - a) / D
  let γf : ℂ → ℝ := fun w ↦ cross2D (b - a) (w - a) / D
  let αf : ℂ → ℝ := fun w ↦ 1 - βf w - γf w
  have hrecon : ∀ w : ℂ, αf w • a + βf w • b + γf w • c = w := by
    intro w
    apply Complex.ext
    · simp only [αf, βf, γf, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hD : D ≠ 0 := hnc
      field_simp; dsimp only [D, cross2D]; simp only [Complex.sub_re, Complex.sub_im]; ring
    · simp only [αf, βf, γf, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have hD : D ≠ 0 := hnc
      field_simp; dsimp only [D, cross2D]; simp only [Complex.sub_re, Complex.sub_im]; ring
  have hβ_aff : ∀ x y : ℂ, ∀ u v : ℝ, u + v = 1 → βf (u • x + v • y) = u * βf x + v * βf y := by
    intro x y u v h1; have hv : v = 1 - u := by linarith
    subst hv
    simp only [βf, cross2D, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      zero_mul, sub_zero, add_zero]
    have hD : D ≠ 0 := hnc
    field_simp; ring
  have hγ_aff : ∀ x y : ℂ, ∀ u v : ℝ, u + v = 1 → γf (u • x + v • y) = u * γf x + v * γf y := by
    intro x y u v h1; have hv : v = 1 - u := by linarith
    subst hv
    simp only [γf, cross2D, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      zero_mul, sub_zero, add_zero]
    have hD : D ≠ 0 := hnc
    field_simp; ring
  have hα_aff : ∀ x y : ℂ, ∀ u v : ℝ, u + v = 1 → αf (u • x + v • y) = u * αf x + v * αf y := by
    intro x y u v h1; simp only [αf, hβ_aff x y u v h1, hγ_aff x y u v h1]
    have hv : v = 1 - u := by linarith
    subst hv; ring
  constructor
  · intro hz
    have hsub : convexHull ℝ ({a, b, c} : Set ℂ) ⊆ {w | 0 ≤ αf w ∧ 0 ≤ βf w ∧ 0 ≤ γf w} := by
      refine convexHull_min ?_ ?_
      · intro w hw
        rcases hw with rfl | rfl | rfl
        · simp [αf, βf, γf, cross2D]
        · simp [αf, βf, γf, D, div_self hnc]
        · simp [αf, βf, γf, D, div_self hnc]
      · intro x hx y hy u v hu hv huv
        refine ⟨?_, ?_, ?_⟩
        · rw [hα_aff x y u v huv]; exact add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1)
        · rw [hβ_aff x y u v huv]; exact add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1)
        · rw [hγ_aff x y u v huv]; exact add_nonneg (mul_nonneg hu hx.2.2) (mul_nonneg hv hy.2.2)
    exact hsub hz
  · rintro ⟨hα, hβ, hγ⟩
    have hconv : Convex ℝ (convexHull ℝ ({a, b, c} : Set ℂ)) := convex_convexHull ℝ _
    have haT : a ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
    have hbT : b ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
    have hcT : c ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
    by_cases hsum : βf z + γf z = 0
    · have hβ0 : βf z = 0 := by linarith
      have hγ0 : γf z = 0 := by linarith
      have hα1 : αf z = 1 := by simp [αf, hβ0, hγ0]
      have hza : z = a := by simpa [hα1, hβ0, hγ0] using (hrecon z).symm
      exact hza ▸ haT
    · have hpos : 0 < βf z + γf z := lt_of_le_of_ne (add_nonneg hβ hγ) (Ne.symm hsum)
      let w : ℂ := (βf z / (βf z + γf z)) • b + (γf z / (βf z + γf z)) • c
      have hwT : w ∈ convexHull ℝ ({a, b, c} : Set ℂ) :=
        hconv hbT hcT (div_nonneg hβ hpos.le) (div_nonneg hγ hpos.le) (by field_simp)
      have hzw : αf z • a + (βf z + γf z) • w = z := by
        dsimp only [w]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
          mul_div_cancel₀ _ hpos.ne', ← add_assoc]
        exact hrecon z
      rw [← hzw]
      exact hconv haT hwT hα hpos.le (by simp [αf])

end LocalSectorAndDiagonals

end Papers.arxiv_2405_21034
