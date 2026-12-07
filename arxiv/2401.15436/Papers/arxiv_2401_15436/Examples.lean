/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Luiz Velho, "A simple and
   complete discrete exterior calculus on general polygonal meshes", arXiv:2401.15436,
   https://arxiv.org/abs/2401.15436, DOI: https://doi.org/10.1016/j.cagd.2021.102002. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2401_15436.PolygonalMesh

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Polygonal Surface Mesh Benchmarks

Constructive `TauCeti.SurfaceModel` and `PolygonalMesh` instances on general polygonal
surfaces inside `namespace Papers.arxiv_2401_15436`, verifying orientation consistency, edge
orientations, face areas, vertex dual weights, and boundary status:

* `simplePolygonSurface`, `simplePolygonMesh`: arbitrary single $p$-gonal mesh for every $p \ge 3$.
* `unitSquareMesh`: $4$-gon unit square $[0,1]^2$ with area $1$.
* `pentagonMesh`: strictly non-triangular convex rational $5$-gon with area $5$.
* `nonConvexHexagonMesh`: non-convex L-shaped $6$-gon with area $3$.
* `twoRectMesh`: two-rectangle planar mesh $[0,1]^2 \cup [1, 1 + L] \times [0, 1]$
  with shared interior edge `1` and face areas `1`, `|L|`.
* `twoByTwoSquareMesh`: $2 \times 2$ planar unit-square grid $[0, 2]^2$ ($9$ vertices,
  $12$ edges, $4$ faces).
* `unitCubeMesh`: closed boundaryless unit cube surface $[0, 1]^3$ ($8$ vertices,
  $12$ edges, $6$ outward-oriented unit-square faces).

## Main declarations

* `finSerreGraph`, `finGeomEdgeEquiv`, `finEdgeOrient`:
  indexed finite Serre-graph combinatorics and edge orientation helpers.
* `simplePolygonMesh`, `unitSquareMesh`, `pentagonMesh`, `nonConvexHexagonMesh`, `twoRectMesh`,
  `twoByTwoSquareMesh`, `unitCubeMesh`.

## Source correspondence

* Supports non-vacuity and analytical counterexamples across Sections 3.1--4.3 of
  Ptáčková--Velho, *A Simple and Complete Discrete Exterior Calculus on General Polygonal Meshes*,
  `arXiv:2401.15436v1` (`paper26_CAGD_revision3.tex`).
-/

public section

noncomputable section

open scoped EuclideanGeometry

namespace Papers.arxiv_2401_15436

/-! ### Indexed finite Serre-graph and quadrilateral surface combinatorics -/

/-- Finite Serre graph with `nv` vertices `Fin nv` and `ne` undirected geometric edges specified by
endpoint pairs `ends : Fin ne → Fin nv × Fin nv`. -/
abbrev finSerreGraph (nv ne : ℕ) (ends : Fin ne → Fin nv × Fin nv) : TauCeti.SerreGraph.{0, 0} where
  V := Fin nv
  E := Fin ne × Bool
  src d := if d.2 then (ends d.1).1 else (ends d.1).2
  rev d := (d.1, !d.2)
  rev_rev d := by rcases d with ⟨e, _ | _⟩ <;> rfl
  rev_ne d := by rcases d with ⟨e, _ | _⟩ <;> simp

theorem finSerreGraph_src_true {nv ne : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (e : Fin ne) : (finSerreGraph nv ne ends).src (e, true) = (ends e).1 := (rfl)

theorem finSerreGraph_src_false {nv ne : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (e : Fin ne) : (finSerreGraph nv ne ends).src (e, false) = (ends e).2 := (rfl)

@[simp] theorem finSerreGraph_tgt_true {nv ne : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (e : Fin ne) : (finSerreGraph nv ne ends).tgt (e, true) = (ends e).2 := (rfl)

@[simp] theorem finSerreGraph_tgt_false {nv ne : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (e : Fin ne) : (finSerreGraph nv ne ends).tgt (e, false) = (ends e).1 := (rfl)

@[simp] theorem finSerreGraph_rev {nv ne : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (d : Fin ne × Bool) : (finSerreGraph nv ne ends).rev d = (d.1, !d.2) := (rfl)

/-- Canonical bijection between geometric edges of `finSerreGraph nv ne ends` and `Fin ne`. -/
def finGeomEdgeEquiv (nv ne : ℕ) (ends : Fin ne → Fin nv × Fin nv) :
    (finSerreGraph nv ne ends).GeomEdge ≃ Fin ne where
  toFun := TauCeti.SerreGraph.GeomEdge.lift (finSerreGraph nv ne ends) Prod.fst fun d ↦ by
    rcases d with ⟨e, _ | _⟩ <;> rfl
  invFun e := (finSerreGraph nv ne ends).toGeomEdge (e, true)
  left_inv q := by
    obtain ⟨d, rfl⟩ := (finSerreGraph nv ne ends).toGeomEdge_surjective q
    rcases d with ⟨e, _ | _⟩
    · simp only [TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge]
      exact ((finSerreGraph nv ne ends).toGeomEdge_rev (e, true)).symm
    · simp only [TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge]
  right_inv e :=
    TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge (finSerreGraph nv ne ends) Prod.fst
      (fun d ↦ by rcases d with ⟨_, _ | _⟩ <;> rfl) (e, true)

@[simp] theorem finGeomEdgeEquiv_toGeomEdge {nv ne : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (d : Fin ne × Bool) :
    finGeomEdgeEquiv nv ne ends ((finSerreGraph nv ne ends).toGeomEdge d) = d.1 :=
  TauCeti.SerreGraph.GeomEdge.lift_toGeomEdge (finSerreGraph nv ne ends) Prod.fst
    (fun x ↦ by rcases x with ⟨_, _ | _⟩ <;> rfl) d

/-- Standard orientation choosing the positive dart `(e, true)` on each geometric edge. -/
@[expose] def finEdgeOrient (ne : ℕ) : Set (Fin ne × Bool) := {d | d.2 = true}

theorem finEdgeOrient_isOrientation (nv ne : ℕ) (ends : Fin ne → Fin nv × Fin nv) :
    (finSerreGraph nv ne ends).IsOrientation (finEdgeOrient ne) := by
  rw [TauCeti.SerreGraph.isOrientation_iff]
  rintro ⟨e, _ | _⟩ <;> simp [finEdgeOrient]

private def serreNil (Γ : TauCeti.SerreGraph.{0, 0}) (a : Γ.V) : Γ.Path a a :=
  @Quiver.Path.nil Γ.V Γ.toQuiver a

private def serreToPath (Γ : TauCeti.SerreGraph.{0, 0}) {a b : Γ.V}
    (e : @Quiver.Hom Γ.V Γ.toQuiver a b) : Γ.Path a b :=
  @Quiver.Hom.toPath Γ.V Γ.toQuiver a b e

private def serreComp (Γ : TauCeti.SerreGraph.{0, 0}) {a b c : Γ.V}
    (p : Γ.Path a b) (q : Γ.Path b c) : Γ.Path a c :=
  @Quiver.Path.comp Γ.V Γ.toQuiver a b c p q

private def finDartList (ne : ℕ) : List (Fin ne × Bool) :=
  (List.finRange ne).flatMap fun e ↦ [(e, true), (e, false)]

private theorem mem_finDartList {ne : ℕ} (d : Fin ne × Bool) : d ∈ finDartList ne := by
  simp only [finDartList, List.mem_flatMap, List.mem_finRange, List.mem_cons,
    List.not_mem_nil, or_false, true_and]
  rcases d with ⟨e, _ | _⟩ <;> exact ⟨e, by simp⟩

private theorem nodup_finDartList (ne : ℕ) : (finDartList ne).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun e _ ↦ by simp, ?_⟩
  refine (List.nodup_finRange ne).pairwise_of_forall_ne fun e₁ _ e₂ _ hne ↦ ?_
  intro d hd₁ hd₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd₁ hd₂
  rcases hd₁ with rfl | rfl <;> rcases hd₂ with h | h <;> simp_all

private def quadCornersList (nf ne : ℕ) (side : Fin nf → Fin 4 → Fin ne × Bool) :
    List (Fin ne × Bool) :=
  (List.finRange nf).flatMap fun f ↦ (List.finRange 4).map (side f)

/-- Combinatorial polygonal complex of `nf` quadrilateral faces attached to `finSerreGraph`. -/
abbrev finQuadComplex {nv ne nf : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i))) :
    TauCeti.PolygonalComplex.{0, 0, 0} where
  graph := finSerreGraph nv ne ends
  Face := Fin nf
  sides _ := 4
  sides_pos _ := Nat.zero_lt_succ 3
  side := side
  tgt_side := hclosed

private theorem sideCount_finQuadComplex {nv ne nf : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (d : Fin ne × Bool) :
    (finQuadComplex ends side hclosed).sideCount d =
      (quadCornersList nf ne side).count d := by
  let pairs : List (Fin nf × Fin 4) :=
    (List.finRange nf).flatMap fun f ↦ (List.finRange 4).map (fun i ↦ (f, i))
  have hmem : ∀ x : Fin nf × Fin 4, x ∈ pairs := fun ⟨f, i⟩ ↦ by
    simp only [pairs, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
    exact ⟨f, i, rfl⟩
  have hnodup : pairs.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun f _ ↦ (List.nodup_finRange 4).map fun _ _ h ↦ ?_, ?_⟩
    · injection h
    · refine (List.nodup_finRange nf).pairwise_of_forall_ne fun f₁ _ f₂ _ hne ↦ ?_
      intro p hp₁ hp₂
      simp only [List.mem_map, List.mem_finRange, true_and] at hp₁ hp₂
      rcases hp₁ with ⟨i₁, rfl⟩
      rcases hp₂ with ⟨i₂, h⟩
      exact hne (congrArg Prod.fst h).symm
  have hmap : pairs.map (fun x ↦ side x.1 x.2) = quadCornersList nf ne side := by
    simp [pairs, quadCornersList, List.map_flatMap, List.map_map, Function.comp_def]
  have e : {c : (finQuadComplex ends side hclosed).Corner //
      (finQuadComplex ends side hclosed).outgoing c = d} ≃
      {x : Fin nf × Fin 4 // side x.1 x.2 = d} :=
    { toFun c := ⟨(c.1.1, c.1.2), by
        simpa only [TauCeti.PolygonalComplex.outgoing_def] using c.2⟩
      invFun x := ⟨⟨x.1.1, x.1.2⟩, by
        simpa only [TauCeti.PolygonalComplex.outgoing_def] using x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [TauCeti.PolygonalComplex.sideCount_def, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← hmap, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter]
  change _ = (pairs.filter (fun x ↦ side x.1 x.2 == d)).length
  have hnodup_fil : (pairs.filter (fun x ↦ (side x.1 x.2 == d))).Nodup := hnodup.filter _
  rw [← List.toFinset_card_of_nodup hnodup_fil]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq, Finset.mem_filter, Finset.mem_univ,
    true_and, hmem x]

private theorem linkDegree_finQuadComplex {nv ne nf : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (d : Fin ne × Bool) :
    (finQuadComplex ends side hclosed).linkDegree d =
      (quadCornersList nf ne side).count (d.1, !d.2) +
        (quadCornersList nf ne side).count d := by
  rw [(finQuadComplex ends side hclosed).linkDegree_eq_sideCount_rev_add_sideCount d,
    sideCount_finQuadComplex, sideCount_finQuadComplex]

private def quadAdjBool (nv ne nf : ℕ) (ends : Fin ne → Fin nv × Fin nv)
    (side : Fin nf → Fin 4 → Fin ne × Bool)
    (v : Fin nv) (a b : Fin ne × Bool) : Bool :=
  (List.finRange nf).any fun f ↦ (List.finRange 4).any fun i ↦
    let c1 := side f i
    let prev := side f ((finRotate 4).symm i)
    let c2 := (prev.1, !prev.2)
    ((finSerreGraph nv ne ends).src c1 == v) && ((c1 == a && c2 == b) || (c1 == b && c2 == a))

private theorem nonempty_path_of_quadAdjBool {nv ne nf : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    {v : Fin nv} {a b : Fin ne × Bool}
    (ha : (finSerreGraph nv ne ends).src a = v) (hb : (finSerreGraph nv ne ends).src b = v)
    (hadj : quadAdjBool nv ne nf ends side v a b = true) :
    Nonempty (((finQuadComplex ends side hclosed).vertexLink v).Path ⟨a, ha⟩ ⟨b, hb⟩) := by
  simp only [quadAdjBool, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hadj
  rcases hadj with ⟨f, i, hv, ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩⟩
  · exact (finQuadComplex ends side hclosed).nonempty_vertexLink_path ⟨⟨f, i⟩, by
      rw [← TauCeti.PolygonalComplex.src_outgoing, TauCeti.PolygonalComplex.outgoing_def]
      exact hv⟩
      (by rw [TauCeti.PolygonalComplex.outgoing_def]; exact ha1.symm)
      (by rw [TauCeti.PolygonalComplex.incoming_def]; exact hb1.symm)
  · obtain ⟨p⟩ := (finQuadComplex ends side hclosed).nonempty_vertexLink_path
      (a := ⟨b, hb⟩) (b := ⟨a, ha⟩) ⟨⟨f, i⟩, by
        rw [← TauCeti.PolygonalComplex.src_outgoing, TauCeti.PolygonalComplex.outgoing_def]
        exact hv⟩
      (by rw [TauCeti.PolygonalComplex.outgoing_def]; exact hb1.symm)
      (by rw [TauCeti.PolygonalComplex.incoming_def]; exact ha1.symm)
    exact ⟨p.reverse⟩

private def quadReachBool (nv ne nf : ℕ) (ends : Fin ne → Fin nv × Fin nv)
    (side : Fin nf → Fin 4 → Fin ne × Bool) (v : Fin nv) :
    ℕ → (Fin ne × Bool) → (Fin ne × Bool) → Bool
  | 0, a, b => a == b
  | k + 1, a, b =>
    quadReachBool nv ne nf ends side v k a b ||
      (finDartList ne).any fun c ↦
        ((finSerreGraph nv ne ends).src c == v) &&
          quadAdjBool nv ne nf ends side v a c &&
          quadReachBool nv ne nf ends side v k c b

private theorem nonempty_path_of_quadReachBool {nv ne nf : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    {v : Fin nv} (k : ℕ) {a b : Fin ne × Bool}
    (ha : (finSerreGraph nv ne ends).src a = v) (hb : (finSerreGraph nv ne ends).src b = v)
    (hreach : quadReachBool nv ne nf ends side v k a b = true) :
    Nonempty (((finQuadComplex ends side hclosed).vertexLink v).Path ⟨a, ha⟩ ⟨b, hb⟩) := by
  induction k generalizing a with
  | zero =>
    simp only [quadReachBool, beq_iff_eq] at hreach
    subst hreach
    exact ⟨.nil⟩
  | succ k ih =>
    simp only [quadReachBool, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hreach
    rcases hreach with h | ⟨c, -, ⟨hc, hadj⟩, hrest⟩
    · exact ih ha h
    · have hc' : (finSerreGraph nv ne ends).src c = v := beq_iff_eq.1 hc
      obtain ⟨p⟩ := nonempty_path_of_quadAdjBool ends side hclosed ha hc' hadj
      obtain ⟨q⟩ := ih hc' hrest
      exact ⟨p.comp q⟩

private def quadVertexLinkCheck (nv ne nf : ℕ) (ends : Fin ne → Fin nv × Fin nv)
    (side : Fin nf → Fin 4 → Fin ne × Bool) (v : Fin nv) : Bool :=
  let germs := (finDartList ne).filter fun d ↦ (finSerreGraph nv ne ends).src d == v
  let corners := quadCornersList nf ne side
  let deg := fun d : Fin ne × Bool ↦ corners.count (d.1, !d.2) + corners.count d
  match germs with
  | [] => false
  | a :: _ =>
    germs.all (fun b ↦ quadReachBool nv ne nf ends side v 4 a b) &&
      (germs.all (fun d ↦ deg d == 2) ||
        (germs.countP (fun d ↦ deg d == 1) == 2 && germs.all (fun d ↦ deg d == 1 || deg d == 2)))

private def quadGraphReachBool (nv ne : ℕ) (ends : Fin ne → Fin nv × Fin nv) :
    ℕ → Fin nv → Fin nv → Bool
  | 0, a, b => a == b
  | k + 1, a, b =>
    quadGraphReachBool nv ne ends k a b ||
      (List.finRange ne).any fun e ↦
        (((ends e).1 == a && quadGraphReachBool nv ne ends k (ends e).2 b) ||
          ((ends e).2 == a && quadGraphReachBool nv ne ends k (ends e).1 b))

private theorem connected_finSerreGraph_of_check {nv ne : ℕ} (hnv : 0 < nv)
    (ends : Fin ne → Fin nv × Fin nv)
    (hreach : ∀ b : Fin nv, quadGraphReachBool nv ne ends nv ⟨0, hnv⟩ b = true) :
    (finSerreGraph nv ne ends).Connected := by
  refine ((finSerreGraph nv ne ends).connected_iff).2 ⟨⟨⟨0, hnv⟩⟩, ?_⟩
  refine TauCeti.SerreGraph.preconnected_of_forall_nonempty_path _ ⟨0, hnv⟩ fun b ↦ ?_
  have hpath : ∀ k (a b : Fin nv), quadGraphReachBool nv ne ends k a b = true →
      Nonempty ((finSerreGraph nv ne ends).Path a b) := by
    intro k
    induction k with
    | zero =>
      intro a b hab
      simp only [quadGraphReachBool, beq_iff_eq] at hab
      subst hab
      exact ⟨serreNil (finSerreGraph nv ne ends) a⟩
    | succ k ih =>
      intro a b hab
      simp only [quadGraphReachBool, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq] at hab
      rcases hab with h | ⟨e, -, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
      · exact ih a b h
      · obtain ⟨q⟩ := ih (ends e).2 b h
        exact ⟨serreComp (finSerreGraph nv ne ends)
          (serreToPath (finSerreGraph nv ne ends) ((finSerreGraph nv ne ends).dart (e, true))) q⟩
      · obtain ⟨q⟩ := ih (ends e).1 b h
        exact ⟨serreComp (finSerreGraph nv ne ends)
          (serreToPath (finSerreGraph nv ne ends) ((finSerreGraph nv ne ends).dart (e, false))) q⟩
  exact hpath nv ⟨0, hnv⟩ b (hreach b)

private theorem hasSurfaceLink_finQuadComplex_of_check {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hchk : ∀ v : Fin nv, quadVertexLinkCheck nv ne nf ends side v = true) :
    ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v := by
  intro v
  have hv := hchk v
  dsimp only [quadVertexLinkCheck] at hv
  set germs := (finDartList ne).filter fun d ↦ (finSerreGraph nv ne ends).src d == v
  have hgerms_mem : ∀ d, d ∈ germs ↔ (finSerreGraph nv ne ends).src d = v := fun d ↦ by
    simp [germs, List.mem_filter, mem_finDartList, beq_iff_eq]
  have hgerms_nodup : germs.Nodup := (nodup_finDartList ne).filter _
  cases hlist : germs with
  | nil => simp [hlist] at hv
  | cons a rest =>
    rw [hlist] at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨hpaths, hdegs⟩
    have ha_src : (finSerreGraph nv ne ends).src a = v :=
      (hgerms_mem a).1 (by rw [hlist]; simp)
    have hconn : ((finQuadComplex ends side hclosed).vertexLink v).Connected := by
      refine ((finQuadComplex ends side hclosed).vertexLink v).connected_iff.2 ⟨⟨⟨a, ha_src⟩⟩, ?_⟩
      refine TauCeti.SerreGraph.preconnected_of_forall_nonempty_path _ ⟨a, ha_src⟩ fun ⟨b, hb⟩ ↦ ?_
      have hb_mem : b ∈ a :: rest := by rw [← hlist]; exact (hgerms_mem b).2 hb
      exact nonempty_path_of_quadReachBool ends side hclosed 4 ha_src hb (hpaths b hb_mem)
    refine ((finQuadComplex ends side hclosed).hasSurfaceLink_iff v).2 ⟨inferInstance, hconn, ?_⟩
    rcases hdegs with hcirc | ⟨hcnt, hle⟩
    · refine .inl fun e he ↦ ?_
      rw [linkDegree_finQuadComplex]
      have he_mem : e ∈ a :: rest := by rw [← hlist]; exact (hgerms_mem e).2 he
      exact hcirc e he_mem
    · have hfil_nodup : ((a :: rest).filter fun d ↦
          decide ((quadCornersList nf ne side).count (d.1, !d.2) +
            (quadCornersList nf ne side).count d = 1)).Nodup := by
        rw [← hlist]; exact hgerms_nodup.filter _
      have hfil_len : ((a :: rest).filter fun d ↦
          decide ((quadCornersList nf ne side).count (d.1, !d.2) +
            (quadCornersList nf ne side).count d = 1)).length = 2 := by
        rw [← List.countP_eq_length_filter]; exact hcnt
      set fil := (a :: rest).filter fun d ↦
        decide ((quadCornersList nf ne side).count (d.1, !d.2) +
          (quadCornersList nf ne side).count d = 1)
      match hfil : fil with
      | [e₁, e₂] =>
        have hnd : ([e₁, e₂] : List (Fin ne × Bool)).Nodup := hfil ▸ hfil_nodup
        have hne : e₁ ≠ e₂ := by simp only [List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
        have hm1 : e₁ ∈ fil := by rw [hfil]; simp
        have hm2 : e₂ ∈ fil := by rw [hfil]; simp
        simp only [fil, List.mem_filter, decide_eq_true_eq] at hm1 hm2
        refine .inr ⟨e₁, e₂, hne, (hgerms_mem e₁).1 (by rw [hlist]; exact hm1.1),
          (hgerms_mem e₂).1 (by rw [hlist]; exact hm2.1),
          by rw [linkDegree_finQuadComplex]; exact hm1.2,
          by rw [linkDegree_finQuadComplex]; exact hm2.2, fun e he hne1 hne2 ↦ ?_⟩
        rw [linkDegree_finQuadComplex]
        have he_mem : e ∈ a :: rest := by rw [← hlist]; exact (hgerms_mem e).2 he
        rcases hle e he_mem with h1 | h2
        · exfalso
          have hin : e ∈ fil := List.mem_filter.2 ⟨he_mem, decide_eq_true h1⟩
          rw [hfil] at hin
          simp [hne1, hne2] at hin
        · exact h2
      | [] => simp at hfil_len
      | [_] => simp at hfil_len
      | _ :: _ :: _ :: _ => simp at hfil_len

/-- Constructive quadrilateral `PolygonalMesh` wrapper from combinatorial endpoints and faces. -/
abbrev mkFinQuadMesh {nv ne nf : ℕ} (ends : Fin ne → Fin nv × Fin nv)
    (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) : PolygonalMesh where
  surface :=
    { toPolygonalComplex := finQuadComplex ends side hclosed
      connected := hconn
      hasSurfaceLink := hlink }
  pos := pos
  orient _ := true
  edgeOrient := finEdgeOrient ne

private theorem consistentOrient_mkFinQuadMesh {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3))
    (hchk : ∀ c₁ c₂ : Fin nf × Fin 4, c₁ ≠ c₂ →
      (side c₁.1 c₁.2).1 = (side c₂.1 c₂.2).1 →
      side c₂.1 c₂.2 = ((side c₁.1 c₁.2).1, !(side c₁.1 c₁.2).2)) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).ConsistentOrient := by
  rw [PolygonalMesh.consistentOrient_iff]
  intro c c' hne hgeom
  rw [(mkFinQuadMesh ends side hclosed hconn hlink pos).surface.orientedSide_of_eq_true
        (c := c) rfl,
    (mkFinQuadMesh ends side hclosed hconn hlink pos).surface.orientedSide_of_eq_true
        (c := c') rfl,
    TauCeti.PolygonalComplex.outgoing_def, TauCeti.PolygonalComplex.outgoing_def] at ⊢
  rw [TauCeti.PolygonalComplex.outgoing_def, TauCeti.PolygonalComplex.outgoing_def] at hgeom
  have hgeom' : (side c.1 c.2).1 = (side c'.1 c'.2).1 := by
    simpa [finGeomEdgeEquiv_toGeomEdge] using congrArg (finGeomEdgeEquiv nv ne ends) hgeom
  have hneq : (c.1, c.2) ≠ (c'.1, c'.2) := fun heq ↦
    hne (Sigma.ext (congrArg Prod.fst heq) (heq_of_eq (congrArg Prod.snd heq)))
  exact hchk (c.1, c.2) (c'.1, c'.2) hneq hgeom'

private theorem hasEdgeOrientation_mkFinQuadMesh {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).HasEdgeOrientation := by
  rw [PolygonalMesh.hasEdgeOrientation_iff, ← TauCeti.SerreGraph.isOrientation_iff]
  exact finEdgeOrient_isOrientation nv ne ends

private theorem halfDart_mkFinQuadMesh {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) (f : Fin nf) (i : Fin 4) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).halfDart f i = side f i := by
  rw [PolygonalMesh.halfDart_of_true _ rfl, TauCeti.PolygonalComplex.outgoing_def]

private theorem halfDartSrc_mkFinQuadMesh {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) (f : Fin nf) (i : Fin 4) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).halfDartSrc f i =
      (finSerreGraph nv ne ends).src (side f i) := by
  rw [PolygonalMesh.halfDartSrc_def, halfDart_mkFinQuadMesh]

private theorem halfDartTgt_mkFinQuadMesh {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) (f : Fin nf) (i : Fin 4) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).halfDartTgt f i =
      (finSerreGraph nv ne ends).tgt (side f i) := by
  rw [PolygonalMesh.halfDartTgt_def, halfDart_mkFinQuadMesh]

private theorem dartSign_true_mkFinQuadMesh {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) (k : Fin ne) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).dartSign (k, true) = 1 :=
  PolygonalMesh.dartSign_of_mem _ (rfl : (k, true) ∈ finEdgeOrient ne)

private theorem dartSign_false_mkFinQuadMesh {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) (k : Fin ne) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).dartSign (k, false) = -1 :=
  PolygonalMesh.dartSign_of_notMem _ (by simp [finEdgeOrient])

private theorem toGeomEdge_eq_symm_iff_mkFinQuadMesh {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) (d : Fin ne × Bool) (k : Fin ne) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).surface.graph.toGeomEdge d =
        (finGeomEdgeEquiv nv ne ends).symm k ↔ d.1 = k := by
  rw [Equiv.eq_symm_apply]
  exact Iff.of_eq (congrArg (· = k) (finGeomEdgeEquiv_toGeomEdge ends d))

private theorem edgeDart_symm_mkFinQuadMesh {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) (k : Fin ne) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).edgeDart
        ((finGeomEdgeEquiv nv ne ends).symm k) = (k, true) :=
  ((mkFinQuadMesh ends side hclosed hconn hlink pos).eq_edgeDart_of_mem
    (hasEdgeOrientation_mkFinQuadMesh ends side hclosed hconn hlink pos)
    (by rfl : (k, true) ∈ finEdgeOrient ne)
    ((toGeomEdge_eq_symm_iff_mkFinQuadMesh ends side hclosed hconn hlink pos (k, true) k).2 rfl)
    ).symm

private theorem edgeVec_symm_mkFinQuadMesh {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) (k : Fin ne) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).edgeVec
        ((finGeomEdgeEquiv nv ne ends).symm k) = pos (ends k).2 - pos (ends k).1 := by
  rw [PolygonalMesh.edgeVec_def, edgeDart_symm_mkFinQuadMesh]
  rfl

private theorem faceIncidence_symm_mkFinQuadMesh {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) (f : Fin nf) (k : Fin ne) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).faceIncidence f
        ((finGeomEdgeEquiv nv ne ends).symm k) =
      ∑ i : Fin 4,
        if (side f i).1 = k then (if (side f i).2 then (1 : ℝ) else -1) else 0 := by
  classical
  rw [PolygonalMesh.faceIncidence_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, halfDart_mkFinQuadMesh,
    Equiv.eq_symm_apply, finGeomEdgeEquiv_toGeomEdge]
  by_cases h1 : (side f i).1 = k
  · simp only [h1, ↓reduceIte]
    cases hb : (side f i).2
    · rw [← Prod.eta (side f i), hb]
      exact dartSign_false_mkFinQuadMesh ends side hclosed hconn hlink pos (side f i).1
    · rw [← Prod.eta (side f i), hb]
      exact dartSign_true_mkFinQuadMesh ends side hclosed hconn hlink pos (side f i).1
  · simp [h1]

private theorem isBoundaryEdge_mkFinQuadMesh_iff {nv ne nf : ℕ}
    (ends : Fin ne → Fin nv × Fin nv) (side : Fin nf → Fin 4 → Fin ne × Bool)
    (hclosed : ∀ f i, (finSerreGraph nv ne ends).tgt (side f i) =
      (finSerreGraph nv ne ends).src (side f (finRotate 4 i)))
    (hconn : (finSerreGraph nv ne ends).Connected)
    (hlink : ∀ v : Fin nv, (finQuadComplex ends side hclosed).HasSurfaceLink v)
    (pos : Fin nv → EuclideanSpace ℝ (Fin 3)) (k : Fin ne) :
    (mkFinQuadMesh ends side hclosed hconn hlink pos).isBoundaryEdge
        ((finGeomEdgeEquiv nv ne ends).symm k) ↔
      (quadCornersList nf ne side).count (k, false) +
        (quadCornersList nf ne side).count (k, true) = 1 := by
  rw [PolygonalMesh.isBoundaryEdge_iff, TauCeti.SurfaceModel.mem_boundaryDarts_iff,
    edgeDart_symm_mkFinQuadMesh]
  change (finQuadComplex ends side hclosed).sideCount (k, !true) +
    (finQuadComplex ends side hclosed).sideCount (k, true) = 1 ↔ _
  rw [sideCount_finQuadComplex, sideCount_finQuadComplex]
  rfl

/-! ### General $p$-gon surface mesh family (`p ≥ 3`) -/

/-- Combinatorial graph of a single $p$-gon (`p ≥ 3`). -/
@[expose] def simplePolygonEnds (p : ℕ) : Fin p → Fin p × Fin p :=
  fun i ↦ (i, finRotate p i)

theorem simplePolygonEnds_def (p : ℕ) :
    simplePolygonEnds p = fun i ↦ (i, finRotate p i) :=
  (rfl)

/-- Combinatorial polygonal complex of a single $p$-gon (`p ≥ 3`). -/
abbrev simplePolygonComplex (p : ℕ) (hp : 3 ≤ p) : TauCeti.PolygonalComplex.{0, 0, 0} where
  graph := finSerreGraph p p (simplePolygonEnds p)
  Face := Fin 1
  sides _ := p
  sides_pos _ := by omega
  side _ i := (i, true)
  tgt_side _ _ := rfl

/-- Connectivity of the $1$-skeleton of a single $p$-gon (`p ≥ 3`). -/
theorem simplePolygon_connected (p : ℕ) (hp : 3 ≤ p) :
    (finSerreGraph p p (simplePolygonEnds p)).Connected := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  refine (finSerreGraph (n + 1) (n + 1) (simplePolygonEnds (n + 1))).connected_iff.2
    ⟨⟨0⟩, TauCeti.SerreGraph.preconnected_of_forall_nonempty_path _ 0 fun v ↦ ?_⟩
  suffices h : ∀ (k : ℕ) (hk : k ≤ v.1), Nonempty
      ((finSerreGraph (n + 1) (n + 1) (simplePolygonEnds (n + 1))).Path
        0 ⟨k, Nat.lt_of_le_of_lt hk v.isLt⟩) by
    exact h v.1 le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨serreNil (finSerreGraph (n + 1) (n + 1) (simplePolygonEnds (n + 1))) 0⟩
  | succ k ih =>
    obtain ⟨q⟩ := ih (by omega)
    let e : Fin (n + 1) := ⟨k, by omega⟩
    have he_src : (finSerreGraph (n + 1) (n + 1) (simplePolygonEnds (n + 1))).src (e, true) =
        ⟨k, by omega⟩ := rfl
    have he_tgt : (finSerreGraph (n + 1) (n + 1) (simplePolygonEnds (n + 1))).tgt (e, true) =
        ⟨k + 1, Nat.lt_of_le_of_lt hk v.isLt⟩ := by
      ext
      simp only [finSerreGraph_tgt_true, simplePolygonEnds, e, finRotate_apply, Fin.val_add]
      have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨serreComp (finSerreGraph (n + 1) (n + 1) (simplePolygonEnds (n + 1))) q
      (serreToPath (finSerreGraph (n + 1) (n + 1) (simplePolygonEnds (n + 1)))
        (⟨(e, true), he_src, he_tgt⟩ :
          @Quiver.Hom (finSerreGraph (n + 1) (n + 1) (simplePolygonEnds (n + 1))).V
            (finSerreGraph (n + 1) (n + 1) (simplePolygonEnds (n + 1))).toQuiver
            ⟨k, by omega⟩ ⟨k + 1, Nat.lt_of_le_of_lt hk v.isLt⟩))⟩

/-- Every vertex of a single $p$-gon (`p ≥ 3`) has an interval surface link. -/
theorem simplePolygon_hasSurfaceLink (p : ℕ) (hp : 3 ≤ p) :
    ∀ v : Fin p, (simplePolygonComplex p hp).HasSurfaceLink v := by
  intro v
  have hside_true : ∀ e : Fin p, (simplePolygonComplex p hp).sideCount (e, true) = 1 := fun e ↦ by
    rw [TauCeti.PolygonalComplex.sideCount_def, Nat.card_eq_one_iff_exists]
    refine ⟨⟨⟨0, e⟩, by rw [TauCeti.PolygonalComplex.outgoing_def]⟩, fun ⟨⟨f, i⟩, h⟩ ↦ ?_⟩
    rw [TauCeti.PolygonalComplex.outgoing_def] at h
    have hf : f = 0 := Subsingleton.elim f 0
    subst hf
    change (i, true) = (e, true) at h
    have hi : i = e := congrArg Prod.fst h
    subst hi
    rfl
  have hside_false : ∀ e : Fin p, (simplePolygonComplex p hp).sideCount (e, false) = 0 := by
    intro e
    have hem : IsEmpty {c : (simplePolygonComplex p hp).Corner //
        (simplePolygonComplex p hp).outgoing c = (e, false)} :=
      ⟨fun ⟨⟨_, _⟩, h⟩ ↦ by
        rw [TauCeti.PolygonalComplex.outgoing_def] at h
        exact Bool.noConfusion (congrArg Prod.snd h)⟩
    rw [TauCeti.PolygonalComplex.sideCount_def, Nat.card_of_isEmpty]
  have hdeg_all : ∀ d : Fin p × Bool, (simplePolygonComplex p hp).linkDegree d = 1 :=
    fun ⟨e, b⟩ ↦ by
      rw [(simplePolygonComplex p hp).linkDegree_eq_sideCount_rev_add_sideCount (e, b)]
      cases b
      · simp [hside_false e, hside_true e]
      · simp [hside_false e, hside_true e]
  let e₁ : Fin p × Bool := (v, true)
  let e₂ : Fin p × Bool := ((finRotate p).symm v, false)
  have hsrc1 : (simplePolygonComplex p hp).graph.src e₁ = v := rfl
  have hsrc2 : (simplePolygonComplex p hp).graph.src e₂ = v := by
    change (simplePolygonEnds p ((finRotate p).symm v)).2 = v
    rw [simplePolygonEnds]
    exact (finRotate p).apply_symm_apply v
  have hne12 : e₁ ≠ e₂ := by
    intro h
    have h' := congrArg Prod.snd h
    simp [e₁, e₂] at h'
  have hsrc_cases : ∀ d : Fin p × Bool,
      (simplePolygonComplex p hp).graph.src d = v → d = e₁ ∨ d = e₂ := by
    rintro ⟨i, _ | _⟩ hi
    · right
      dsimp only [simplePolygonEnds] at hi
      exact Prod.ext ((Equiv.eq_symm_apply (finRotate p)).2 hi) rfl
    · left
      dsimp only [simplePolygonEnds] at hi
      subst hi
      rfl
  have hconn : ((simplePolygonComplex p hp).vertexLink v).Connected := by
    refine ((simplePolygonComplex p hp).vertexLink v).connected_iff.2 ⟨⟨⟨e₁, hsrc1⟩⟩, ?_⟩
    refine TauCeti.SerreGraph.preconnected_of_forall_nonempty_path _ ⟨e₁, hsrc1⟩ fun ⟨d, hd⟩ ↦ ?_
    rcases hsrc_cases d hd with rfl | rfl
    · exact ⟨.nil⟩
    · exact ((simplePolygonComplex p hp).nonempty_vertexLink_path (x := v)
        (a := ⟨e₁, hsrc1⟩) (b := ⟨e₂, hsrc2⟩)
        ⟨⟨0, v⟩, by
          rw [← TauCeti.PolygonalComplex.src_outgoing, TauCeti.PolygonalComplex.outgoing_def]
          rfl⟩
        (by rw [TauCeti.PolygonalComplex.outgoing_def])
        (by rw [TauCeti.PolygonalComplex.incoming_def]; rfl))
  refine ((simplePolygonComplex p hp).hasSurfaceLink_iff v).2 ⟨inferInstance, hconn,
    .inr ⟨e₁, e₂, hne12, hsrc1, hsrc2, hdeg_all e₁, hdeg_all e₂, fun d hd h1 h2 ↦ ?_⟩⟩
  rcases hsrc_cases d hd with h | h
  · exact False.elim (h1 h)
  · exact False.elim (h2 h)

/-- Single $p$-gon surface model for any `p ≥ 3`. -/
abbrev simplePolygonSurface (p : ℕ) (hp : 3 ≤ p) : TauCeti.SurfaceModel.{0, 0, 0} where
  toPolygonalComplex := simplePolygonComplex p hp
  connected := simplePolygon_connected p hp
  hasSurfaceLink := simplePolygon_hasSurfaceLink p hp

/-- Arbitrary planar simple $p$-gon mesh (`p ≥ 3`) embedded in `EuclideanSpace ℝ (Fin 3)` via
`planarLift`. -/
abbrev simplePolygonMesh (p : ℕ) (hp : 3 ≤ p) (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) :
    PolygonalMesh where
  surface := simplePolygonSurface p hp
  pos v := planarLift (pos2 v)
  orient _ := true
  edgeOrient := finEdgeOrient p

theorem consistentOrient_simplePolygonMesh (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) :
    (simplePolygonMesh p hp pos2).ConsistentOrient := by
  rw [PolygonalMesh.consistentOrient_iff]
  intro c c' hne hgeom
  exfalso
  rcases c with ⟨f, i⟩
  rcases c' with ⟨f', j⟩
  have hf : f = 0 := Subsingleton.elim f 0
  have hf' : f' = 0 := Subsingleton.elim f' 0
  rw [TauCeti.PolygonalComplex.outgoing_def, TauCeti.PolygonalComplex.outgoing_def] at hgeom
  have hgeom' : i = j := by
    simpa [finGeomEdgeEquiv_toGeomEdge] using
      congrArg (finGeomEdgeEquiv p p (simplePolygonEnds p)) hgeom
  exact hne (Sigma.ext (hf.trans hf'.symm) (heq_of_eq hgeom'))

theorem hasEdgeOrientation_simplePolygonMesh (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) :
    (simplePolygonMesh p hp pos2).HasEdgeOrientation := by
  rw [PolygonalMesh.hasEdgeOrientation_iff, ← TauCeti.SerreGraph.isOrientation_iff]
  exact finEdgeOrient_isOrientation p p (simplePolygonEnds p)

theorem simplePolygonMesh_sides (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (f : Fin 1) :
    (simplePolygonMesh p hp pos2).surface.sides f = p := (rfl)

theorem simplePolygonMesh_pos (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (v : Fin p) :
    (simplePolygonMesh p hp pos2).pos v = planarLift (pos2 v) := (rfl)

theorem simplePolygonMesh_halfDart (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (f : Fin 1) (i : Fin p) :
    (simplePolygonMesh p hp pos2).halfDart f i = (i, true) := by
  rw [PolygonalMesh.halfDart_of_true (simplePolygonMesh p hp pos2) (f := f) rfl i,
    TauCeti.PolygonalComplex.outgoing_def]

@[simp] theorem simplePolygonMesh_halfDartSrc (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (f : Fin 1) (i : Fin p) :
    (simplePolygonMesh p hp pos2).halfDartSrc f i = i := by
  refine (PolygonalMesh.halfDartSrc_def (simplePolygonMesh p hp pos2) f i).trans ?_
  rw [simplePolygonMesh_halfDart]
  rfl

theorem simplePolygonMesh_halfDartTgt (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (f : Fin 1) (i : Fin p) :
    (simplePolygonMesh p hp pos2).halfDartTgt f i = finRotate p i := by
  refine (PolygonalMesh.halfDartTgt_def (simplePolygonMesh p hp pos2) f i).trans ?_
  rw [simplePolygonMesh_halfDart]
  rfl

@[simp] theorem simplePolygonMesh_dartSign_true (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (k : Fin p) :
    (simplePolygonMesh p hp pos2).dartSign (k, true) = 1 :=
  PolygonalMesh.dartSign_of_mem _ (rfl : (k, true) ∈ finEdgeOrient p)

@[simp] theorem simplePolygonMesh_dartSign_false (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (k : Fin p) :
    (simplePolygonMesh p hp pos2).dartSign (k, false) = -1 :=
  PolygonalMesh.dartSign_of_notMem (simplePolygonMesh p hp pos2) (by simp [finEdgeOrient])

@[simp] theorem simplePolygonMesh_toGeomEdge_eq_symm_iff (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (d : Fin p × Bool) (k : Fin p) :
    (simplePolygonMesh p hp pos2).surface.graph.toGeomEdge d =
        (finGeomEdgeEquiv p p (simplePolygonEnds p)).symm k ↔ d.1 = k := by
  rw [Equiv.eq_symm_apply]
  exact Iff.of_eq (congrArg (· = k) (finGeomEdgeEquiv_toGeomEdge (simplePolygonEnds p) d))

@[simp] theorem simplePolygonMesh_edgeDart_symm (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (k : Fin p) :
    (simplePolygonMesh p hp pos2).edgeDart
        ((finGeomEdgeEquiv p p (simplePolygonEnds p)).symm k) = (k, true) :=
  ((simplePolygonMesh p hp pos2).eq_edgeDart_of_mem
    (hasEdgeOrientation_simplePolygonMesh p hp pos2)
    (by rfl : (k, true) ∈ finEdgeOrient p)
    ((simplePolygonMesh_toGeomEdge_eq_symm_iff p hp pos2 (k, true) k).2 rfl)).symm

@[simp] theorem simplePolygonMesh_edgeVec_symm (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (k : Fin p) :
    (simplePolygonMesh p hp pos2).edgeVec
        ((finGeomEdgeEquiv p p (simplePolygonEnds p)).symm k) =
      planarLift (pos2 (finRotate p k)) - planarLift (pos2 k) := by
  refine (PolygonalMesh.edgeVec_def (simplePolygonMesh p hp pos2) _).trans ?_
  rw [simplePolygonMesh_edgeDart_symm]
  rfl

@[simp] theorem simplePolygonMesh_faceIncidence_symm (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (f : Fin 1) (k : Fin p) :
    (simplePolygonMesh p hp pos2).faceIncidence f
        ((finGeomEdgeEquiv p p (simplePolygonEnds p)).symm k) = 1 := by
  classical
  refine (PolygonalMesh.faceIncidence_def (simplePolygonMesh p hp pos2) f _).trans ?_
  have hcongr : ∀ i : Fin p,
      Set.indicator {j : Fin p |
        (simplePolygonMesh p hp pos2).surface.graph.toGeomEdge
          ((simplePolygonMesh p hp pos2).halfDart f j) =
          (finGeomEdgeEquiv p p (simplePolygonEnds p)).symm k}
        (fun j ↦ (simplePolygonMesh p hp pos2).dartSign
          ((simplePolygonMesh p hp pos2).halfDart f j)) i =
      if i = k then (1 : ℝ) else 0 := fun i ↦ by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, simplePolygonMesh_halfDart,
      Equiv.eq_symm_apply, finGeomEdgeEquiv_toGeomEdge]
    by_cases h1 : i = k <;> simp [h1]
  simp_rw [hcongr]
  simp

theorem faceArea_simplePolygonMesh (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (f : Fin 1) :
    (simplePolygonMesh p hp pos2).faceArea f =
      |(⟨pos2⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) p).signedArea
        EuclideanGeometry.stdPlaneOrientation| := by
  refine (PolygonalMesh.faceArea_planar (simplePolygonMesh p hp pos2) pos2 rfl f).trans ?_
  have hpoly : (simplePolygonMesh p hp pos2).facePolygon2D pos2 f = ⟨pos2⟩ := by
    have hv : ∀ i : Fin p, (simplePolygonMesh p hp pos2).facePolygon2D pos2 f i = pos2 i :=
      fun i ↦ by
        simp only [PolygonalMesh.facePolygon2D_apply, simplePolygonMesh_halfDartSrc]
    exact congrArg Polygon.mk (funext hv)
  rw [hpoly]

theorem nonzeroFaceAreas_simplePolygonMesh (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2))
    (hpos : (⟨pos2⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) p).signedArea
      EuclideanGeometry.stdPlaneOrientation ≠ 0) :
    (simplePolygonMesh p hp pos2).NonzeroFaceAreas := by
  rw [PolygonalMesh.nonzeroFaceAreas_iff]
  intro f
  rw [faceArea_simplePolygonMesh p hp pos2 f]
  exact abs_pos.2 hpos

theorem isBoundaryEdge_simplePolygonMesh (p : ℕ) (hp : 3 ≤ p)
    (pos2 : Fin p → EuclideanSpace ℝ (Fin 2)) (k : Fin p) :
    (simplePolygonMesh p hp pos2).isBoundaryEdge
      ((finGeomEdgeEquiv p p (simplePolygonEnds p)).symm k) := by
  refine (PolygonalMesh.isBoundaryEdge_iff _ _).2 ?_
  refine TauCeti.SurfaceModel.mem_boundaryDarts_iff.2 ?_
  rw [simplePolygonMesh_edgeDart_symm]
  have hrev : (simplePolygonMesh p hp pos2).surface.sideCount (k, !true) = 0 := by
    have hem : IsEmpty {c : (simplePolygonComplex p hp).Corner //
        (simplePolygonComplex p hp).outgoing c = (k, !true)} :=
      ⟨fun ⟨⟨_, _⟩, h⟩ ↦ by
        rw [TauCeti.PolygonalComplex.outgoing_def] at h
        exact Bool.noConfusion (congrArg Prod.snd h)⟩
    rw [TauCeti.PolygonalComplex.sideCount_def, Nat.card_of_isEmpty]
  have hcur : (simplePolygonMesh p hp pos2).surface.sideCount (k, true) = 1 := by
    rw [TauCeti.PolygonalComplex.sideCount_def, Nat.card_eq_one_iff_exists]
    refine ⟨⟨⟨(0 : Fin 1), k⟩, by rw [TauCeti.PolygonalComplex.outgoing_def]⟩,
      fun ⟨⟨f, i⟩, h⟩ ↦ ?_⟩
    rw [TauCeti.PolygonalComplex.outgoing_def] at h
    have hf : f = 0 := Subsingleton.elim f 0
    subst hf
    change (i, true) = (k, true) at h
    have hi : i = k := congrArg Prod.fst h
    subst hi
    rfl
  rw [hrev, hcur]

/-! ### Concrete polygonal benchmarks: unit square, pentagon, and non-convex hexagon -/

/-- Counterclockwise planar unit square `[0, 1]²` as a `PolygonalMesh`. -/
abbrev unitSquareMesh : PolygonalMesh :=
  simplePolygonMesh 4 (by decide) Polygon.unitSquarePolygon.vertices

theorem unitSquareMesh_def :
    unitSquareMesh = simplePolygonMesh 4 (by decide) Polygon.unitSquarePolygon.vertices :=
  (rfl)

theorem consistentOrient_unitSquareMesh : unitSquareMesh.ConsistentOrient :=
  consistentOrient_simplePolygonMesh 4 (by decide) _

theorem hasEdgeOrientation_unitSquareMesh : unitSquareMesh.HasEdgeOrientation :=
  hasEdgeOrientation_simplePolygonMesh 4 (by decide) _

@[simp] theorem faceArea_unitSquareMesh (f : unitSquareMesh.F) :
    unitSquareMesh.faceArea f = 1 := by
  refine (faceArea_simplePolygonMesh 4 (by decide) Polygon.unitSquarePolygon.vertices f).trans ?_
  rw [Polygon.signedArea_unitSquarePolygon, abs_one]

theorem nonzeroFaceAreas_unitSquareMesh : unitSquareMesh.NonzeroFaceAreas := by
  rw [PolygonalMesh.nonzeroFaceAreas_iff]
  intro f
  rw [faceArea_unitSquareMesh]
  norm_num

theorem nonzeroVertexWeights_unitSquareMesh : unitSquareMesh.NonzeroVertexWeights :=
  unitSquareMesh.nonzeroVertexWeights_of_nonzeroFaceAreas nonzeroFaceAreas_unitSquareMesh

/-- Strictly non-triangular convex rational pentagon `(0,0), (2,0), (2,2), (1,3), (0,2)`
with signed area `5`. -/
abbrev pentagonMesh : PolygonalMesh :=
  simplePolygonMesh 5 (by decide) ![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]]

theorem pentagonMesh_def :
    pentagonMesh =
      simplePolygonMesh 5 (by decide) ![!₂[0, 0], !₂[2, 0], !₂[2, 2], !₂[1, 3], !₂[0, 2]] :=
  (rfl)

theorem consistentOrient_pentagonMesh : pentagonMesh.ConsistentOrient :=
  consistentOrient_simplePolygonMesh 5 (by decide) _

theorem hasEdgeOrientation_pentagonMesh : pentagonMesh.HasEdgeOrientation :=
  hasEdgeOrientation_simplePolygonMesh 5 (by decide) _

@[simp] theorem faceArea_pentagonMesh (f : pentagonMesh.F) :
    pentagonMesh.faceArea f = 5 := by
  refine (faceArea_simplePolygonMesh 5 (by decide) _ f).trans ?_
  rw [Polygon.signedArea_stdPlaneOrientation_eq_sum_det, Fin.sum_univ_five]
  simp [finRotate_apply]
  norm_num

theorem nonzeroFaceAreas_pentagonMesh : pentagonMesh.NonzeroFaceAreas := by
  rw [PolygonalMesh.nonzeroFaceAreas_iff]
  intro f
  rw [faceArea_pentagonMesh]
  norm_num

theorem nonzeroVertexWeights_pentagonMesh : pentagonMesh.NonzeroVertexWeights :=
  pentagonMesh.nonzeroVertexWeights_of_nonzeroFaceAreas nonzeroFaceAreas_pentagonMesh

/-- Non-convex L-shaped hexagon `(0,0), (2,0), (2,1), (1,1), (1,2), (0,2)` with signed area `3`. -/
abbrev nonConvexHexagonMesh : PolygonalMesh :=
  simplePolygonMesh 6 (by decide)
    ![!₂[0, 0], !₂[2, 0], !₂[2, 1], !₂[1, 1], !₂[1, 2], !₂[0, 2]]

theorem nonConvexHexagonMesh_def :
    nonConvexHexagonMesh =
      simplePolygonMesh 6 (by decide)
        ![!₂[0, 0], !₂[2, 0], !₂[2, 1], !₂[1, 1], !₂[1, 2], !₂[0, 2]] :=
  (rfl)

theorem consistentOrient_nonConvexHexagonMesh : nonConvexHexagonMesh.ConsistentOrient :=
  consistentOrient_simplePolygonMesh 6 (by decide) _

theorem hasEdgeOrientation_nonConvexHexagonMesh : nonConvexHexagonMesh.HasEdgeOrientation :=
  hasEdgeOrientation_simplePolygonMesh 6 (by decide) _

@[simp] theorem faceArea_nonConvexHexagonMesh (f : nonConvexHexagonMesh.F) :
    nonConvexHexagonMesh.faceArea f = 3 := by
  refine (faceArea_simplePolygonMesh 6 (by decide) _ f).trans ?_
  rw [Polygon.signedArea_stdPlaneOrientation_eq_sum_det, Fin.sum_univ_six]
  simp [finRotate_apply]
  norm_num

theorem nonzeroFaceAreas_nonConvexHexagonMesh : nonConvexHexagonMesh.NonzeroFaceAreas := by
  rw [PolygonalMesh.nonzeroFaceAreas_iff]
  intro f
  rw [faceArea_nonConvexHexagonMesh]
  norm_num

theorem nonzeroVertexWeights_nonConvexHexagonMesh : nonConvexHexagonMesh.NonzeroVertexWeights :=
  nonConvexHexagonMesh.nonzeroVertexWeights_of_nonzeroFaceAreas
    nonzeroFaceAreas_nonConvexHexagonMesh

/-! ### Two-rectangle planar mesh `twoRectMesh L` (`6` vertices, `7` edges, `2` faces) -/

/-- Endpoint table of the `7` edges of `twoRectMesh`. -/
@[expose] def twoRectEnds : Fin 7 → Fin 6 × Fin 6 :=
  ![(0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (4, 5), (5, 2)]

theorem twoRectEnds_def :
    twoRectEnds = ![(0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (4, 5), (5, 2)] :=
  (rfl)

/-- Oriented quad boundary darts of the `2` faces of `twoRectMesh`. -/
@[expose] def twoRectSides : Fin 2 → Fin 4 → Fin 7 × Bool :=
  ![![(0, true), (1, true), (2, true), (3, true)],
    ![(4, true), (5, true), (6, true), (1, false)]]

theorem twoRectSides_def :
    twoRectSides =
      ![![(0, true), (1, true), (2, true), (3, true)],
        ![(4, true), (5, true), (6, true), (1, false)]] :=
  (rfl)

/-- Closure condition for the face boundary loops of `twoRectMesh`. -/
theorem twoRectClosed :
    ∀ f i, (finSerreGraph 6 7 twoRectEnds).tgt (twoRectSides f i) =
      (finSerreGraph 6 7 twoRectEnds).src (twoRectSides f (finRotate 4 i)) := by
  intro f i; fin_cases f <;> fin_cases i <;> rfl

/-- Graph connectivity of `twoRectMesh`. -/
theorem twoRectConnected : (finSerreGraph 6 7 twoRectEnds).Connected :=
  connected_finSerreGraph_of_check (by decide) twoRectEnds (by decide)

/-- Surface link condition at every vertex of `twoRectMesh`. -/
theorem twoRectHasSurfaceLink :
    ∀ v : Fin 6, (finQuadComplex twoRectEnds twoRectSides twoRectClosed).HasSurfaceLink v :=
  hasSurfaceLink_finQuadComplex_of_check twoRectEnds twoRectSides twoRectClosed (by decide)

/-- 2D vertex coordinates for `twoRectMesh L`: `[0, 1]² ∪ [1, 1 + L] × [0, 1]`. -/
def twoRectPos2 (L : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[1 + L, 0], !₂[1 + L, 1]]

theorem twoRectPos2_def (L : ℝ) :
    twoRectPos2 L =
      ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[1 + L, 0], !₂[1 + L, 1]] :=
  (rfl)

/-- Non-degenerate two-rectangle planar mesh `[0, 1]² ∪ [1, 1 + L] × [0, 1]` sharing edge `1`. -/
abbrev twoRectMesh (L : ℝ) : PolygonalMesh :=
  mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected twoRectHasSurfaceLink
    (fun v ↦ planarLift (twoRectPos2 L v))

theorem consistentOrient_twoRectMesh (L : ℝ) : (twoRectMesh L).ConsistentOrient :=
  consistentOrient_mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _ (by decide)

theorem hasEdgeOrientation_twoRectMesh (L : ℝ) : (twoRectMesh L).HasEdgeOrientation :=
  hasEdgeOrientation_mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _

theorem twoRectMesh_sides (L : ℝ) (f : Fin 2) :
    (twoRectMesh L).surface.sides f = 4 := (rfl)

theorem twoRectMesh_pos (L : ℝ) (v : Fin 6) :
    (twoRectMesh L).pos v = planarLift (twoRectPos2 L v) := (rfl)

theorem twoRectMesh_halfDart (L : ℝ) (f : Fin 2) (i : Fin 4) :
    (twoRectMesh L).halfDart f i = twoRectSides f i :=
  halfDart_mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _ f i

@[simp] theorem twoRectMesh_halfDartSrc (L : ℝ) (f : Fin 2) (i : Fin 4) :
    (twoRectMesh L).halfDartSrc f i = (finSerreGraph 6 7 twoRectEnds).src (twoRectSides f i) :=
  halfDartSrc_mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _ f i

theorem twoRectMesh_halfDartTgt (L : ℝ) (f : Fin 2) (i : Fin 4) :
    (twoRectMesh L).halfDartTgt f i = (finSerreGraph 6 7 twoRectEnds).tgt (twoRectSides f i) :=
  halfDartTgt_mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _ f i

@[simp] theorem twoRectMesh_dartSign_true (L : ℝ) (k : Fin 7) :
    (twoRectMesh L).dartSign (k, true) = 1 :=
  dartSign_true_mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _ k

@[simp] theorem twoRectMesh_dartSign_false (L : ℝ) (k : Fin 7) :
    (twoRectMesh L).dartSign (k, false) = -1 :=
  dartSign_false_mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _ k

@[simp] theorem twoRectMesh_edgeDart_symm (L : ℝ) (k : Fin 7) :
    (twoRectMesh L).edgeDart ((finGeomEdgeEquiv 6 7 twoRectEnds).symm k) = (k, true) :=
  edgeDart_symm_mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _ k

@[simp] theorem twoRectMesh_toGeomEdge_eq_symm_iff (L : ℝ) (d : Fin 7 × Bool) (k : Fin 7) :
    (twoRectMesh L).surface.graph.toGeomEdge d = (finGeomEdgeEquiv 6 7 twoRectEnds).symm k ↔
      d.1 = k :=
  toGeomEdge_eq_symm_iff_mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _ d k

@[simp] theorem twoRectMesh_edgeVec_symm (L : ℝ) (k : Fin 7) :
    (twoRectMesh L).edgeVec ((finGeomEdgeEquiv 6 7 twoRectEnds).symm k) =
      planarLift (twoRectPos2 L (twoRectEnds k).2) -
        planarLift (twoRectPos2 L (twoRectEnds k).1) :=
  edgeVec_symm_mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _ k

@[simp] theorem twoRectMesh_faceIncidence_symm (L : ℝ) (f : Fin 2) (k : Fin 7) :
    (twoRectMesh L).faceIncidence f ((finGeomEdgeEquiv 6 7 twoRectEnds).symm k) =
      ∑ i : Fin 4,
        if (twoRectSides f i).1 = k then (if (twoRectSides f i).2 then (1 : ℝ) else -1) else 0 :=
  faceIncidence_symm_mkFinQuadMesh twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _ f k

@[simp] theorem faceArea_twoRectMesh_zero (L : ℝ) : (twoRectMesh L).faceArea 0 = 1 := by
  refine ((twoRectMesh L).faceArea_planar (twoRectPos2 L) rfl 0).trans ?_
  have hpoly : (twoRectMesh L).facePolygon2D (twoRectPos2 L) 0 =
      ⟨fun i : Fin 4 ↦ twoRectPos2 L ((twoRectMesh L).halfDartSrc 0 i)⟩ :=
    congrArg Polygon.mk (funext fun i ↦ PolygonalMesh.facePolygon2D_apply _ _ _ _)
  rw [hpoly, Polygon.signedArea_four_eq_diag]
  simp only [twoRectMesh_halfDartSrc, twoRectSides, twoRectEnds, twoRectPos2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  norm_num

@[simp] theorem faceArea_twoRectMesh_one (L : ℝ) : (twoRectMesh L).faceArea 1 = |L| := by
  refine ((twoRectMesh L).faceArea_planar (twoRectPos2 L) rfl 1).trans ?_
  have hpoly : (twoRectMesh L).facePolygon2D (twoRectPos2 L) 1 =
      ⟨fun i : Fin 4 ↦ twoRectPos2 L ((twoRectMesh L).halfDartSrc 1 i)⟩ :=
    congrArg Polygon.mk (funext fun i ↦ PolygonalMesh.facePolygon2D_apply _ _ _ _)
  have hs :
      (⟨fun i : Fin 4 ↦ twoRectPos2 L ((twoRectMesh L).halfDartSrc 1 i)⟩ :
          Polygon (EuclideanSpace ℝ (Fin 2)) 4).signedArea
        EuclideanGeometry.stdPlaneOrientation = L := by
    rw [Polygon.signedArea_four_eq_diag]
    simp [twoRectMesh_halfDartSrc, twoRectSides, twoRectEnds, twoRectPos2,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    ring
  rw [hpoly, hs]

theorem nonzeroFaceAreas_twoRectMesh {L : ℝ} (hL : L ≠ 0) : (twoRectMesh L).NonzeroFaceAreas := by
  rw [PolygonalMesh.nonzeroFaceAreas_iff]
  intro f
  fin_cases f
  · simp
  · simpa using abs_pos.2 hL

theorem nonzeroVertexWeights_twoRectMesh {L : ℝ} (hL : L ≠ 0) :
    (twoRectMesh L).NonzeroVertexWeights :=
  (twoRectMesh L).nonzeroVertexWeights_of_nonzeroFaceAreas (nonzeroFaceAreas_twoRectMesh hL)

theorem isBoundaryEdge_twoRectMesh_iff (L : ℝ) (k : Fin 7) :
    (twoRectMesh L).isBoundaryEdge ((finGeomEdgeEquiv 6 7 twoRectEnds).symm k) ↔ k ≠ 1 := by
  refine (isBoundaryEdge_mkFinQuadMesh_iff twoRectEnds twoRectSides twoRectClosed twoRectConnected
    twoRectHasSurfaceLink _ k).trans ?_
  revert k
  decide

/-! ### Regular `2 × 2` planar unit-square grid `twoByTwoSquareMesh` -/

/-- Endpoint table of the `12` edges of `twoByTwoSquareMesh`. -/
@[expose] def gridEnds : Fin 12 → Fin 9 × Fin 9 :=
  ![(0, 1), (1, 2), (3, 4), (4, 5), (6, 7), (7, 8),
    (0, 3), (3, 6), (1, 4), (4, 7), (2, 5), (5, 8)]

theorem gridEnds_def :
    gridEnds =
      ![(0, 1), (1, 2), (3, 4), (4, 5), (6, 7), (7, 8),
        (0, 3), (3, 6), (1, 4), (4, 7), (2, 5), (5, 8)] :=
  (rfl)

/-- Oriented quad boundary darts of the `4` faces of `twoByTwoSquareMesh`. -/
@[expose] def gridSides : Fin 4 → Fin 4 → Fin 12 × Bool :=
  ![![(0, true), (8, true), (2, false), (6, false)],
    ![(1, true), (10, true), (3, false), (8, false)],
    ![(2, true), (9, true), (4, false), (7, false)],
    ![(3, true), (11, true), (5, false), (9, false)]]

theorem gridSides_def :
    gridSides =
      ![![(0, true), (8, true), (2, false), (6, false)],
        ![(1, true), (10, true), (3, false), (8, false)],
        ![(2, true), (9, true), (4, false), (7, false)],
        ![(3, true), (11, true), (5, false), (9, false)]] :=
  (rfl)

/-- Closure condition for the face boundary loops of `twoByTwoSquareMesh`. -/
theorem gridClosed :
    ∀ f i, (finSerreGraph 9 12 gridEnds).tgt (gridSides f i) =
      (finSerreGraph 9 12 gridEnds).src (gridSides f (finRotate 4 i)) := by
  intro f i; fin_cases f <;> fin_cases i <;> rfl

/-- Graph connectivity of `twoByTwoSquareMesh`. -/
theorem gridConnected : (finSerreGraph 9 12 gridEnds).Connected :=
  connected_finSerreGraph_of_check (by decide) gridEnds (by decide)

/-- Surface link condition at every vertex of `twoByTwoSquareMesh`. -/
theorem gridHasSurfaceLink :
    ∀ v : Fin 9, (finQuadComplex gridEnds gridSides gridClosed).HasSurfaceLink v :=
  hasSurfaceLink_finQuadComplex_of_check gridEnds gridSides gridClosed (by decide)

/-- 2D vertex coordinates `(x, y) ∈ {0, 1, 2}²` of `twoByTwoSquareMesh`. -/
def twoByTwoPos2 : Fin 9 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[2, 0], !₂[0, 1], !₂[1, 1], !₂[2, 1], !₂[0, 2], !₂[1, 2], !₂[2, 2]]

theorem twoByTwoPos2_def :
    twoByTwoPos2 =
      ![!₂[0, 0], !₂[1, 0], !₂[2, 0], !₂[0, 1], !₂[1, 1], !₂[2, 1],
        !₂[0, 2], !₂[1, 2], !₂[2, 2]] :=
  (rfl)

/-- Regular `2 × 2` planar quadrilateral grid on `[0, 2]²` (`9` vertices, `12` edges, `4` unit
square faces). -/
abbrev twoByTwoSquareMesh : PolygonalMesh :=
  mkFinQuadMesh gridEnds gridSides gridClosed gridConnected gridHasSurfaceLink
    (fun v ↦ planarLift (twoByTwoPos2 v))

theorem consistentOrient_twoByTwoSquareMesh : twoByTwoSquareMesh.ConsistentOrient :=
  consistentOrient_mkFinQuadMesh gridEnds gridSides gridClosed gridConnected
    gridHasSurfaceLink _ (by decide)

theorem hasEdgeOrientation_twoByTwoSquareMesh : twoByTwoSquareMesh.HasEdgeOrientation :=
  hasEdgeOrientation_mkFinQuadMesh gridEnds gridSides gridClosed gridConnected
    gridHasSurfaceLink _

theorem twoByTwoSquareMesh_sides (f : Fin 4) :
    twoByTwoSquareMesh.surface.sides f = 4 := (rfl)

theorem twoByTwoSquareMesh_pos (v : Fin 9) :
    twoByTwoSquareMesh.pos v = planarLift (twoByTwoPos2 v) := (rfl)

theorem twoByTwoSquareMesh_halfDart (f : Fin 4) (i : Fin 4) :
    twoByTwoSquareMesh.halfDart f i = gridSides f i :=
  halfDart_mkFinQuadMesh gridEnds gridSides gridClosed gridConnected gridHasSurfaceLink _ f i

@[simp] theorem twoByTwoSquareMesh_halfDartSrc (f : Fin 4) (i : Fin 4) :
    twoByTwoSquareMesh.halfDartSrc f i = (finSerreGraph 9 12 gridEnds).src (gridSides f i) :=
  halfDartSrc_mkFinQuadMesh gridEnds gridSides gridClosed gridConnected gridHasSurfaceLink _ f i

theorem twoByTwoSquareMesh_halfDartTgt (f : Fin 4) (i : Fin 4) :
    twoByTwoSquareMesh.halfDartTgt f i = (finSerreGraph 9 12 gridEnds).tgt (gridSides f i) :=
  halfDartTgt_mkFinQuadMesh gridEnds gridSides gridClosed gridConnected gridHasSurfaceLink _ f i

@[simp] theorem twoByTwoSquareMesh_dartSign_true (k : Fin 12) :
    twoByTwoSquareMesh.dartSign (k, true) = 1 :=
  dartSign_true_mkFinQuadMesh gridEnds gridSides gridClosed gridConnected gridHasSurfaceLink _ k

@[simp] theorem twoByTwoSquareMesh_dartSign_false (k : Fin 12) :
    twoByTwoSquareMesh.dartSign (k, false) = -1 :=
  dartSign_false_mkFinQuadMesh gridEnds gridSides gridClosed gridConnected gridHasSurfaceLink _ k

@[simp] theorem twoByTwoSquareMesh_edgeDart_symm (k : Fin 12) :
    twoByTwoSquareMesh.edgeDart ((finGeomEdgeEquiv 9 12 gridEnds).symm k) = (k, true) :=
  edgeDart_symm_mkFinQuadMesh gridEnds gridSides gridClosed gridConnected gridHasSurfaceLink _ k

@[simp] theorem twoByTwoSquareMesh_toGeomEdge_eq_symm_iff (d : Fin 12 × Bool) (k : Fin 12) :
    twoByTwoSquareMesh.surface.graph.toGeomEdge d = (finGeomEdgeEquiv 9 12 gridEnds).symm k ↔
      d.1 = k :=
  toGeomEdge_eq_symm_iff_mkFinQuadMesh gridEnds gridSides gridClosed gridConnected
    gridHasSurfaceLink _ d k

@[simp] theorem twoByTwoSquareMesh_edgeVec_symm (k : Fin 12) :
    twoByTwoSquareMesh.edgeVec ((finGeomEdgeEquiv 9 12 gridEnds).symm k) =
      planarLift (twoByTwoPos2 (gridEnds k).2) - planarLift (twoByTwoPos2 (gridEnds k).1) :=
  edgeVec_symm_mkFinQuadMesh gridEnds gridSides gridClosed gridConnected gridHasSurfaceLink _ k

@[simp] theorem twoByTwoSquareMesh_faceIncidence_symm (f : Fin 4) (k : Fin 12) :
    twoByTwoSquareMesh.faceIncidence f ((finGeomEdgeEquiv 9 12 gridEnds).symm k) =
      ∑ i : Fin 4,
        if (gridSides f i).1 = k then (if (gridSides f i).2 then (1 : ℝ) else -1) else 0 :=
  faceIncidence_symm_mkFinQuadMesh gridEnds gridSides gridClosed gridConnected
    gridHasSurfaceLink _ f k

@[simp] theorem faceArea_twoByTwoSquareMesh (f : twoByTwoSquareMesh.F) :
    twoByTwoSquareMesh.faceArea f = 1 := by
  refine (twoByTwoSquareMesh.faceArea_planar twoByTwoPos2 rfl f).trans ?_
  have hpoly : twoByTwoSquareMesh.facePolygon2D twoByTwoPos2 f =
      ⟨fun i : Fin 4 ↦ twoByTwoPos2 (twoByTwoSquareMesh.halfDartSrc f i)⟩ :=
    congrArg Polygon.mk (funext fun i ↦ PolygonalMesh.facePolygon2D_apply _ _ _ _)
  rw [hpoly, Polygon.signedArea_four_eq_diag]
  fin_cases f <;>
    · simp [gridSides, gridEnds, twoByTwoPos2,
        EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
      norm_num

theorem nonzeroFaceAreas_twoByTwoSquareMesh : twoByTwoSquareMesh.NonzeroFaceAreas := by
  rw [PolygonalMesh.nonzeroFaceAreas_iff]
  intro f
  rw [faceArea_twoByTwoSquareMesh]
  norm_num

theorem nonzeroVertexWeights_twoByTwoSquareMesh : twoByTwoSquareMesh.NonzeroVertexWeights :=
  twoByTwoSquareMesh.nonzeroVertexWeights_of_nonzeroFaceAreas nonzeroFaceAreas_twoByTwoSquareMesh

theorem isBoundaryEdge_twoByTwoSquareMesh_iff (k : Fin 12) :
    twoByTwoSquareMesh.isBoundaryEdge ((finGeomEdgeEquiv 9 12 gridEnds).symm k) ↔
      k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 8 ∧ k ≠ 9 := by
  refine (isBoundaryEdge_mkFinQuadMesh_iff gridEnds gridSides gridClosed gridConnected
    gridHasSurfaceLink _ k).trans ?_
  revert k
  decide

/-! ### Closed boundaryless unit cube surface `unitCubeMesh` -/

/-- Endpoint table of the `12` edges of `unitCubeMesh`. -/
@[expose] def cubeEnds : Fin 12 → Fin 8 × Fin 8 :=
  ![(0, 1), (2, 3), (4, 5), (6, 7),
    (0, 2), (1, 3), (4, 6), (5, 7),
    (0, 4), (1, 5), (2, 6), (3, 7)]

theorem cubeEnds_def :
    cubeEnds =
      ![(0, 1), (2, 3), (4, 5), (6, 7),
        (0, 2), (1, 3), (4, 6), (5, 7),
        (0, 4), (1, 5), (2, 6), (3, 7)] :=
  (rfl)

/-- Oriented quad boundary darts of the `6` faces of `unitCubeMesh`. -/
@[expose] def cubeSides : Fin 6 → Fin 4 → Fin 12 × Bool :=
  ![![(4, true), (1, true), (5, false), (0, false)],
    ![(2, true), (7, true), (3, false), (6, false)],
    ![(0, true), (9, true), (2, false), (8, false)],
    ![(10, true), (3, true), (11, false), (1, false)],
    ![(8, true), (6, true), (10, false), (4, false)],
    ![(5, true), (11, true), (7, false), (9, false)]]

theorem cubeSides_def :
    cubeSides =
      ![![(4, true), (1, true), (5, false), (0, false)],
        ![(2, true), (7, true), (3, false), (6, false)],
        ![(0, true), (9, true), (2, false), (8, false)],
        ![(10, true), (3, true), (11, false), (1, false)],
        ![(8, true), (6, true), (10, false), (4, false)],
        ![(5, true), (11, true), (7, false), (9, false)]] :=
  (rfl)

/-- Closure condition for the face boundary loops of `unitCubeMesh`. -/
theorem cubeClosed :
    ∀ f i, (finSerreGraph 8 12 cubeEnds).tgt (cubeSides f i) =
      (finSerreGraph 8 12 cubeEnds).src (cubeSides f (finRotate 4 i)) := by
  intro f i; fin_cases f <;> fin_cases i <;> rfl

/-- Graph connectivity of `unitCubeMesh`. -/
theorem cubeConnected : (finSerreGraph 8 12 cubeEnds).Connected :=
  connected_finSerreGraph_of_check (by decide) cubeEnds (by decide)

/-- Surface link condition at every vertex of `unitCubeMesh`. -/
theorem cubeHasSurfaceLink :
    ∀ v : Fin 8, (finQuadComplex cubeEnds cubeSides cubeClosed).HasSurfaceLink v :=
  hasSurfaceLink_finQuadComplex_of_check cubeEnds cubeSides cubeClosed (by decide)

/-- 3D vertex coordinates `{0, 1}³` of `unitCubeMesh`. -/
def unitCubePos : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[1, 1, 0],
    !₂[0, 0, 1], !₂[1, 0, 1], !₂[0, 1, 1], !₂[1, 1, 1]]

theorem unitCubePos_def :
    unitCubePos =
      ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[1, 1, 0],
        !₂[0, 0, 1], !₂[1, 0, 1], !₂[0, 1, 1], !₂[1, 1, 1]] :=
  (rfl)

/-- Closed boundaryless unit cube surface mesh `[0, 1]³` (`8` vertices, `12` edges, `6` faces). -/
abbrev unitCubeMesh : PolygonalMesh :=
  mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected cubeHasSurfaceLink unitCubePos

theorem consistentOrient_unitCubeMesh : unitCubeMesh.ConsistentOrient :=
  consistentOrient_mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected
    cubeHasSurfaceLink _ (by decide)

theorem hasEdgeOrientation_unitCubeMesh : unitCubeMesh.HasEdgeOrientation :=
  hasEdgeOrientation_mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected
    cubeHasSurfaceLink _

theorem unitCubeMesh_sides (f : Fin 6) : unitCubeMesh.surface.sides f = 4 := (rfl)

theorem unitCubeMesh_pos (v : Fin 8) : unitCubeMesh.pos v = unitCubePos v := (rfl)

theorem unitCubeMesh_halfDart (f : Fin 6) (i : Fin 4) :
    unitCubeMesh.halfDart f i = cubeSides f i :=
  halfDart_mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected cubeHasSurfaceLink _ f i

@[simp] theorem unitCubeMesh_halfDartSrc (f : Fin 6) (i : Fin 4) :
    unitCubeMesh.halfDartSrc f i = (finSerreGraph 8 12 cubeEnds).src (cubeSides f i) :=
  halfDartSrc_mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected cubeHasSurfaceLink _ f i

theorem unitCubeMesh_halfDartTgt (f : Fin 6) (i : Fin 4) :
    unitCubeMesh.halfDartTgt f i = (finSerreGraph 8 12 cubeEnds).tgt (cubeSides f i) :=
  halfDartTgt_mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected cubeHasSurfaceLink _ f i

@[simp] theorem unitCubeMesh_dartSign_true (k : Fin 12) :
    unitCubeMesh.dartSign (k, true) = 1 :=
  dartSign_true_mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected cubeHasSurfaceLink _ k

@[simp] theorem unitCubeMesh_dartSign_false (k : Fin 12) :
    unitCubeMesh.dartSign (k, false) = -1 :=
  dartSign_false_mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected cubeHasSurfaceLink _ k

@[simp] theorem unitCubeMesh_edgeDart_symm (k : Fin 12) :
    unitCubeMesh.edgeDart ((finGeomEdgeEquiv 8 12 cubeEnds).symm k) = (k, true) :=
  edgeDart_symm_mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected cubeHasSurfaceLink _ k

@[simp] theorem unitCubeMesh_toGeomEdge_eq_symm_iff (d : Fin 12 × Bool) (k : Fin 12) :
    unitCubeMesh.surface.graph.toGeomEdge d = (finGeomEdgeEquiv 8 12 cubeEnds).symm k ↔
      d.1 = k :=
  toGeomEdge_eq_symm_iff_mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected
    cubeHasSurfaceLink _ d k

@[simp] theorem unitCubeMesh_edgeVec_symm (k : Fin 12) :
    unitCubeMesh.edgeVec ((finGeomEdgeEquiv 8 12 cubeEnds).symm k) =
      unitCubePos (cubeEnds k).2 - unitCubePos (cubeEnds k).1 :=
  edgeVec_symm_mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected cubeHasSurfaceLink _ k

@[simp] theorem unitCubeMesh_faceIncidence_symm (f : Fin 6) (k : Fin 12) :
    unitCubeMesh.faceIncidence f ((finGeomEdgeEquiv 8 12 cubeEnds).symm k) =
      ∑ i : Fin 4,
        if (cubeSides f i).1 = k then (if (cubeSides f i).2 then (1 : ℝ) else -1) else 0 :=
  faceIncidence_symm_mkFinQuadMesh cubeEnds cubeSides cubeClosed cubeConnected
    cubeHasSurfaceLink _ f k

@[simp] theorem faceArea_unitCubeMesh (f : unitCubeMesh.F) :
    unitCubeMesh.faceArea f = 1 := by
  fin_cases f <;>
  · refine (PolygonalMesh.faceArea_def unitCubeMesh _).trans ?_
    rw [PolygonalMesh.vecAreaNormal_def]
    dsimp only
    rw [Fin.sum_univ_four]
    simp [unitCubeMesh_halfDartSrc, cubeSides, cubeEnds, unitCubePos, cross3_def,
      EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num

theorem nonzeroFaceAreas_unitCubeMesh : unitCubeMesh.NonzeroFaceAreas := by
  rw [PolygonalMesh.nonzeroFaceAreas_iff]
  intro f
  rw [faceArea_unitCubeMesh]
  norm_num

theorem nonzeroVertexWeights_unitCubeMesh : unitCubeMesh.NonzeroVertexWeights :=
  unitCubeMesh.nonzeroVertexWeights_of_nonzeroFaceAreas nonzeroFaceAreas_unitCubeMesh

/-- Every edge of `unitCubeMesh` lies on two oppositely oriented faces, so it has no boundary. -/
theorem not_isBoundaryEdge_unitCubeMesh (e : unitCubeMesh.E) :
    ¬unitCubeMesh.isBoundaryEdge e := by
  intro hb
  rw [PolygonalMesh.isBoundaryEdge_iff, TauCeti.SurfaceModel.mem_boundaryDarts_iff] at hb
  set d := unitCubeMesh.edgeDart e
  change (finQuadComplex cubeEnds cubeSides cubeClosed).sideCount (d.1, !d.2) +
    (finQuadComplex cubeEnds cubeSides cubeClosed).sideCount d = 1 at hb
  rw [sideCount_finQuadComplex, sideCount_finQuadComplex] at hb
  have h2 : ∀ x : Fin 12 × Bool,
      (quadCornersList 6 12 cubeSides).count (x.1, !x.2) +
        (quadCornersList 6 12 cubeSides).count x = 2 := by decide
  rw [h2 d] at hb
  exact absurd hb (by decide)

end Papers.arxiv_2401_15436
