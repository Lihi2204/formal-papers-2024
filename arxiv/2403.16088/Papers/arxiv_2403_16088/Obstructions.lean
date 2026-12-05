module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debra Boutin, Alice Dean, "Geochromatic
   Number when Crossings are Independent", arXiv:2403.16088, https://arxiv.org/abs/2403.16088.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.Models
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2403_16088.Defs
public import Papers.arxiv_2403_16088.ConvexChords

import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Homomorphism Obstructions, Small Geochromatic Numbers, and Crossing Counts

Establishes the geometric homomorphism obstructions of Boutin and Dean (citing Boutin and Cockburn
(2012)), characterizes geometric graphs with geochromatic number $1, 2, 3$, constructs explicit
crossing-free realizations of cliques on at most $4$ vertices from `SimpleGraph.k4PlanarVertex`,
and realizes every nonnegative crossing count with geochromatic number $4$.

## Main declarations

- `GeoColorable.of_fin`, `geochromaticNumber_le_of_fin`: every geometric graph on `Fin n` admits a
  geometric homomorphism to a complete geometric graph on `Fin n`.
- `planarK4`, `planarClique`: crossing-free straight-line geometric cliques on `Fin 4` and
  `Fin n` (`n ≤ 4`) built from `SimpleGraph.k4PlanarVertex`.
- `GeoHom.ne_of_adj`, `GeoHom.ne_of_edgesCross`, `orientedSide_sign_of_walk_edgesCross`,
  `GeoHom.ne_of_odd_walk_crossed`, `GeoHom.ne_of_two_path_crossed_odd_closedWalk`,
  `GeoHom.ne_of_length_two_walk_crossed_odd_closedWalk`:
  the four geometric homomorphism identification obstructions (`thm:obs`).
- `four_le_geochromaticNumber_of_hasCrossing`,
  `geochromaticNumber_eq_chromaticNumber_of_not_hasCrossing`, `geochromaticNumber_eq_one_iff`,
  `geochromaticNumber_eq_two_iff`, `geochromaticNumber_eq_three_iff`: lower bound `4 ≤ X` for
  crossing graphs, equality `X = χ` on crossing-free geometric graphs, and exact characterizations
  for `X = 1, 2, 3`.
- `crossingCount`, `exists_crossingCount_eq_and_geochromaticNumber_eq_four`: crossing count and
  realization of every `k : ℕ` with `crossingCount = k` and `X = 4`.

## Source correspondence

- `GeochromIndep.tex` lines 174–178 (Theorem `thm:obs`, parts (a)–(d))
- `GeochromIndep.tex` lines 221–225 (small geochromatic numbers `X = 1, 2, 3`, `X = χ` without
  crossings, and `4 ≤ X` with crossings)
- `GeochromIndep.tex` lines 227–229 (Theorem realizing any crossing count with `X = 4`)
- Source version: `arXiv:2403.16088` (2024-03-24).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_16088

open EuclideanGeometry Function Set

namespace GeometricGraph

variable {V W : Type*}

/-! ### Finite upper bound and planar clique realizations -/

/-- Every geometric graph on `Fin n` is `n`-geocolorable, via the identity map to the complete
graph on `Fin n` with the same vertex placement. -/
theorem GeoColorable.of_fin {n : ℕ} (Gbar : GeometricGraph (Fin n)) : Gbar.GeoColorable n := by
  let Kbar : GeometricGraph (Fin n) :=
    { graph := ⊤
      pos := Gbar.pos
      generalPosition := Gbar.generalPosition }
  let f : GeoHom Gbar Kbar :=
    { toFun := _root_.id
      map_rel' := fun hadj ↦ Gbar.graph.ne_of_adj hadj
      map_cross' := fun {e₁ e₂} hc ↦ by
        rw [edgesCross_iff] at hc ⊢
        rcases hc with ⟨u, v, x, y, rfl, rfl, huv, hxy, hne, hinter⟩
        exact ⟨u, v, x, y, by simp, by simp, Gbar.graph.ne_of_adj huv,
          Gbar.graph.ne_of_adj hxy, by simpa using hne, hinter⟩ }
  rw [geoColorable_def]
  exact ⟨Kbar, rfl, ⟨f⟩⟩

/-- Every geometric graph on `Fin n` has geochromatic number at most `n`. -/
theorem geochromaticNumber_le_of_fin {n : ℕ} (Gbar : GeometricGraph (Fin n)) :
    Gbar.geochromaticNumber ≤ n :=
  (GeoColorable.of_fin Gbar).geochromaticNumber_le

/-- If `f : GeoHom Gbar Hbar` and `Hbar` has no crossings, then `Gbar` has no crossings. -/
theorem GeoHom.not_hasCrossing {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    (f : GeoHom Gbar Hbar) (h : ¬ Hbar.HasCrossing) : ¬ Gbar.HasCrossing := by
  rw [hasCrossing_def] at h ⊢
  rintro ⟨e₁, e₂, hc⟩
  exact h ⟨e₁.map f, e₂.map f, f.map_cross hc⟩

private noncomputable def planarK4Pos (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(SimpleGraph.k4PlanarVertex i).re, (SimpleGraph.k4PlanarVertex i).im]

private lemma planarK4Pos_coords (i : Fin 4) :
    planarK4Pos i 0 = (match i with | 0 => 0 | 1 => 3 | 2 => 0 | 3 => 1) ∧
      planarK4Pos i 1 = (match i with | 0 => 0 | 1 => 0 | 2 => 3 | 3 => 1) := by
  fin_cases i <;> simp [planarK4Pos]

private lemma planarK4Pos_generalPosition : EuclideanSpace.InGeneralPosition planarK4Pos := by
  have hside : ∀ {a b c : Fin 4}, a ≠ b → b ≠ c → a ≠ c →
      orientedSide (planarK4Pos a) (planarK4Pos b) (planarK4Pos c) ≠ 0 := by
    intro a b c hab hbc hac
    rw [orientedSide_eq_areaForm, (planarK4Pos_coords a).1, (planarK4Pos_coords a).2,
      (planarK4Pos_coords b).1, (planarK4Pos_coords b).2,
      (planarK4Pos_coords c).1, (planarK4Pos_coords c).2]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
      | exact absurd rfl hab
      | exact absurd rfl hbc
      | exact absurd rfl hac
      | norm_num
  intro s hs
  have hne_univ : s ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ, Fintype.card_fin] at hs
    omega
  have hx_ex : ∃ x : Fin 4, x ∉ s := by
    by_contra h
    push Not at h
    exact hne_univ (Finset.eq_univ_iff_forall.mpr h)
  rcases hx_ex with ⟨x, hx⟩
  let t : Finset (Fin 4) := Finset.univ.erase x
  have ht_card : Fintype.card t = 3 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]
  let e : t ≃ Fin 3 := Fintype.equivFinOfCardEq ht_card
  let a := (e.symm 0).1
  let b := (e.symm 1).1
  let c := (e.symm 2).1
  have hab : a ≠ b := fun h ↦ by
    have : e.symm 0 = e.symm 1 := Subtype.ext h
    exact absurd (e.symm.injective this) (by decide)
  have hbc : b ≠ c := fun h ↦ by
    have : e.symm 1 = e.symm 2 := Subtype.ext h
    exact absurd (e.symm.injective this) (by decide)
  have hac : a ≠ c := fun h ↦ by
    have : e.symm 0 = e.symm 2 := Subtype.ext h
    exact absurd (e.symm.injective this) (by decide)
  have hcomp : (fun i : t ↦ planarK4Pos i.1) ∘ e.symm =
      ![planarK4Pos a, planarK4Pos b, planarK4Pos c] := by
    ext j k
    fin_cases j <;> rfl
  have haff3 : AffineIndependent ℝ ![planarK4Pos a, planarK4Pos b, planarK4Pos c] :=
    (orientedSide_ne_zero_iff_affineIndependent _ _ _).mp (hside hab hbc hac)
  have haff_t : AffineIndependent ℝ (fun i : t ↦ planarK4Pos i.1) := by
    rw [← affineIndependent_equiv e.symm, hcomp]
    exact haff3
  let emb : s ↪ t :=
    ⟨fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨fun h ↦ hx (h ▸ i.2), Finset.mem_univ _⟩⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  exact haff_t.comp_embedding emb

/-- Crossing-free straight-line geometric realization of $K_4$ derived from
`SimpleGraph.k4PlanarVertex`. -/
noncomputable def planarK4 : GeometricGraph (Fin 4) where
  graph := ⊤
  pos := planarK4Pos
  generalPosition := planarK4Pos_generalPosition

@[simp]
theorem planarK4_graph : planarK4.graph = ⊤ := by rfl

@[simp]
theorem planarK4_pos (i : Fin 4) :
    planarK4.pos i = !₂[(SimpleGraph.k4PlanarVertex i).re, (SimpleGraph.k4PlanarVertex i).im] := by
  rfl

private def toComplex : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  map_add' _ _ := Complex.ext (by simp) (by simp)
  map_smul' _ _ := Complex.ext (by simp) (by simp)

private lemma toComplex_planarK4_pos (i : Fin 4) :
    toComplex (planarK4.pos i) = SimpleGraph.k4PlanarVertex i :=
  Complex.ext (by simp [toComplex, planarK4_pos]) (by simp [toComplex, planarK4_pos])

/-- The geometric realization `planarK4` of $K_4$ has no crossing edges. -/
theorem planarK4_not_hasCrossing : ¬ planarK4.HasCrossing := by
  rw [hasCrossing_def]
  rintro ⟨_, _, hc⟩
  rw [edgesCross_iff] at hc
  rcases hc with ⟨u, v, x, y, rfl, rfl, huv, hxy, hne, q, hq1, hq2⟩
  rw [openSegment_eq_image] at hq1 hq2
  rcases hq1 with ⟨s, hs, rfl⟩
  rcases hq2 with ⟨t, ht, hst⟩
  have hdraw := SimpleGraph.isPlanarDrawing_completeGraph_fin4
  have hdisj := hdraw.disjoint_image_Ioo (u := u) (v := v) (u' := x) (v' := y) huv hxy hne
  let s' : unitInterval := ⟨s, Ioo_subset_Icc_self hs⟩
  let t' : unitInterval := ⟨t, Ioo_subset_Icc_self ht⟩
  have hmem1 : toComplex ((1 - s) • planarK4.pos u + s • planarK4.pos v) ∈
      (_root_.Path.segment (SimpleGraph.k4PlanarVertex u) (SimpleGraph.k4PlanarVertex v)) ''
        Ioo (0 : unitInterval) 1 := by
    refine ⟨s', hs, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul,
      toComplex_planarK4_pos, toComplex_planarK4_pos]
  have hmem2 : toComplex ((1 - s) • planarK4.pos u + s • planarK4.pos v) ∈
      (_root_.Path.segment (SimpleGraph.k4PlanarVertex x) (SimpleGraph.k4PlanarVertex y)) ''
        Ioo (0 : unitInterval) 1 := by
    refine ⟨t', ht, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, ← toComplex_planarK4_pos,
      ← toComplex_planarK4_pos, ← map_smul, ← map_smul, ← map_add]
    exact congrArg toComplex hst
  exact Set.disjoint_left.mp hdisj hmem1 hmem2

/-- Crossing-free straight-line geometric realization of $K_n$ for `n ≤ 4`, obtained by
restricting `planarK4` along `Fin.castLE`. -/
noncomputable def planarClique (n : ℕ) (hn : n ≤ 4) : GeometricGraph (Fin n) where
  graph := ⊤
  pos i := planarK4.pos (Fin.castLE hn i)
  generalPosition := planarK4.generalPosition.comp_injective (Fin.castLE_injective hn)

@[simp]
theorem planarClique_graph (n : ℕ) (hn : n ≤ 4) : (planarClique n hn).graph = ⊤ := by rfl

@[simp]
theorem planarClique_pos (n : ℕ) (hn : n ≤ 4) (i : Fin n) :
    (planarClique n hn).pos i = planarK4.pos (Fin.castLE hn i) := by rfl

/-- For every `n ≤ 4`, the geometric clique `planarClique n hn` has no crossing edges. -/
theorem planarClique_not_hasCrossing (n : ℕ) (hn : n ≤ 4) : ¬ (planarClique n hn).HasCrossing := by
  let f : GeoHom (planarClique n hn) planarK4 :=
    { toFun := Fin.castLE hn
      map_rel' := fun hadj ↦ (Fin.castLE_injective hn).ne hadj
      map_cross' := fun {e₁ e₂} hc ↦ by
        rw [edgesCross_iff] at hc ⊢
        rcases hc with ⟨u, v, x, y, rfl, rfl, huv, hxy, hne, hinter⟩
        have hne' : s(Fin.castLE hn u, Fin.castLE hn v) ≠
            s(Fin.castLE hn x, Fin.castLE hn y) := by
          intro h
          apply hne
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Fin.castLE_injective hn h1, Fin.castLE_injective hn h2]
          · rw [Fin.castLE_injective hn h1, Fin.castLE_injective hn h2, Sym2.eq_swap]
        refine ⟨Fin.castLE hn u, Fin.castLE hn v, Fin.castLE hn x, Fin.castLE hn y,
          rfl, rfl, (Fin.castLE_injective hn).ne huv, (Fin.castLE_injective hn).ne hxy,
          hne', hinter⟩ }
  exact f.not_hasCrossing planarK4_not_hasCrossing

/-! ### Geometric homomorphism obstructions -/

/-- Adjacent vertices cannot be identified by any geometric homomorphism. -/
theorem GeoHom.ne_of_adj {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    (f : GeoHom Gbar Hbar) {u v : V} (h : Gbar.graph.Adj u v) : f u ≠ f v :=
  Hbar.graph.ne_of_adj (f.map_adj h)

/-- Endpoints belonging to a crossing pair of edges cannot be identified by any geometric
homomorphism. -/
theorem GeoHom.ne_of_edgesCross {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    (f : GeoHom Gbar Hbar) {e₁ e₂ : Sym2 V} (hc : Gbar.EdgesCross e₁ e₂)
    {u v : V} (hu : u ∈ e₁) (hv : v ∈ e₂) : f u ≠ f v :=
  ((isPseudoGeoColoring_def Gbar f).mp f.isPseudoGeoColoring).2 hc hu hv

/-- Sign-alternation along a walk whose edges all cross `s(a, b)`: if `0 < p.length`, the endpoints
`u, v` lie on the same side of the line through `(a, b)` when `p.length` is even and on strictly
opposite sides when `p.length` is odd. -/
theorem orientedSide_sign_of_walk_edgesCross {Gbar : GeometricGraph V} {a b u v : V}
    (p : Gbar.graph.Walk u v) (hp : 0 < p.length)
    (hcross : ∀ e' ∈ p.edges, Gbar.EdgesCross e' s(a, b)) :
    (Even p.length →
      0 < orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos u) *
          orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos v)) ∧
    (Odd p.length →
      orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos u) *
          orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos v) < 0) := by
  induction p with
  | nil => simp at hp
  | @cons u w v h q ih =>
    have hcross_head : Gbar.EdgesCross s(u, w) s(a, b) := hcross s(u, w) (by simp)
    have hcross_tail : ∀ e' ∈ q.edges, Gbar.EdgesCross e' s(a, b) :=
      fun e' he' ↦ hcross e' (by simp [he'])
    have huw : orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos u) *
        orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos w) < 0 :=
      orientedSide_mul_neg_of_edgesCross (edgesCross_symm hcross_head)
    cases q with
    | nil =>
      refine ⟨fun hev ↦ by simp at hev, fun _ ↦ huw⟩
    | @cons _ z _ h' r =>
      have hq_pos : 0 < (SimpleGraph.Walk.cons h' r).length := by simp
      have hq := ih hq_pos hcross_tail
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · have hq_odd : Odd (SimpleGraph.Walk.cons h' r).length := by
          rw [SimpleGraph.Walk.length_cons] at hev
          exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
        have hwv : orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos w) *
            orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos v) < 0 := hq.2 hq_odd
        have hmul : 0 < (orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos u) *
            orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos w)) *
            (orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos w) *
            orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos v)) :=
          mul_pos_of_neg_of_neg huw hwv
        nlinarith [mul_self_nonneg (orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos w))]
      · have hq_even : Even (SimpleGraph.Walk.cons h' r).length := by
          rw [SimpleGraph.Walk.length_cons] at hodd
          exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        have hwv : 0 < orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos w) *
            orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos v) := hq.1 hq_even
        have hmul : (orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos u) *
            orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos w)) *
            (orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos w) *
            orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos v)) < 0 :=
          mul_neg_of_neg_of_pos huw hwv
        nlinarith [mul_self_nonneg (orientedSide (Gbar.pos a) (Gbar.pos b) (Gbar.pos w))]

/-- The endpoints of an odd-length walk cannot be identified by any geometric homomorphism if a
single edge crosses every edge of the walk. -/
theorem GeoHom.ne_of_odd_walk_crossed {Gbar : GeometricGraph V} {Hbar : GeometricGraph W}
    (f : GeoHom Gbar Hbar) {u v : V} {p : Gbar.graph.Walk u v} (hp : Odd p.length)
    {e : Sym2 V} (hcross : ∀ e' ∈ p.edges, Gbar.EdgesCross e' e) : f u ≠ f v := by
  induction e using Sym2.ind with
  | _ a b =>
    intro hfu
    let q : Hbar.graph.Walk (f.toHom u) (f.toHom v) := p.map f.toHom
    have hq_pos : 0 < q.length := by simpa [q, SimpleGraph.Walk.length_map] using hp.pos
    have hq_odd : Odd q.length := by simpa [q, SimpleGraph.Walk.length_map] using hp
    have hq_cross : ∀ e'' ∈ q.edges, Hbar.EdgesCross e'' s(f.toHom a, f.toHom b) := by
      intro e'' he''
      dsimp only [q] at he''
      rw [SimpleGraph.Walk.edges_map, List.mem_map] at he''
      rcases he'' with ⟨e', he', rfl⟩
      simpa using f.map_cross (hcross e' he')
    have hneg := (orientedSide_sign_of_walk_edgesCross q hq_pos hq_cross).2 hq_odd
    simp only [GeoHom.toHom_apply, hfu] at hneg
    linarith [mul_self_nonneg (orientedSide (Hbar.pos (f a)) (Hbar.pos (f b)) (Hbar.pos (f v)))]

/-- Two vertices `u, v` joined to a common vertex `z` cannot be identified by any geometric
homomorphism if every edge of an odd closed walk `c` crosses `s(u, z)` or `s(z, v)`. -/
theorem GeoHom.ne_of_two_path_crossed_odd_closedWalk {Gbar : GeometricGraph V}
    {Hbar : GeometricGraph W} (f : GeoHom Gbar Hbar) {u z v a : V}
    {c : Gbar.graph.Walk a a} (hc : Odd c.length)
    (hcross : ∀ e' ∈ c.edges, Gbar.EdgesCross e' s(u, z) ∨ Gbar.EdgesCross e' s(z, v)) :
    f u ≠ f v := by
  intro hfuv
  let q : Hbar.graph.Walk (f.toHom a) (f.toHom a) := c.map f.toHom
  have hq_pos : 0 < q.length := by simpa [q, SimpleGraph.Walk.length_map] using hc.pos
  have hq_odd : Odd q.length := by simpa [q, SimpleGraph.Walk.length_map] using hc
  have hq_cross : ∀ e'' ∈ q.edges, Hbar.EdgesCross e'' s(f.toHom u, f.toHom z) := by
    intro e'' he''
    dsimp only [q] at he''
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at he''
    rcases he'' with ⟨e', he', rfl⟩
    rcases hcross e' he' with h1 | h2
    · simpa using f.map_cross h1
    · have h2' := f.map_cross h2
      simpa [hfuv, Sym2.eq_swap] using h2'
  have hneg := (orientedSide_sign_of_walk_edgesCross q hq_pos hq_cross).2 hq_odd
  linarith [mul_self_nonneg
    (orientedSide (Hbar.pos (f.toHom u)) (Hbar.pos (f.toHom z)) (Hbar.pos (f.toHom a)))]

/-- The endpoints `u, v` of a length-`2` walk `q` cannot be identified by any geometric homomorphism
if every edge of an odd closed walk `c` crosses an edge of `q`. -/
theorem GeoHom.ne_of_length_two_walk_crossed_odd_closedWalk {Gbar : GeometricGraph V}
    {Hbar : GeometricGraph W} (f : GeoHom Gbar Hbar) {u v a : V}
    {q : Gbar.graph.Walk u v} (hq : q.length = 2)
    {c : Gbar.graph.Walk a a} (hc : Odd c.length)
    (hcross : ∀ e' ∈ c.edges, ∃ e ∈ q.edges, Gbar.EdgesCross e' e) :
    f u ≠ f v := by
  cases q with
  | nil => simp at hq
  | @cons _ z _ _ q₁ =>
    cases q₁ with
    | nil => simp at hq
    | @cons _ w _ _ q₂ =>
      cases q₂ with
      | nil =>
        refine f.ne_of_two_path_crossed_odd_closedWalk (z := z) hc ?_
        intro e' he'
        rcases hcross e' he' with ⟨e, he_mem, hcr⟩
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false] at he_mem
        rcases he_mem with rfl | rfl
        · exact Or.inl hcr
        · exact Or.inr hcr
      | cons _ _ => simp at hq

/-! ### Small geochromatic numbers -/

/-- Any geometric graph with a pair of crossing edges has geochromatic number at least `4`. -/
theorem four_le_geochromaticNumber_of_hasCrossing (Gbar : GeometricGraph V)
    (h : Gbar.HasCrossing) : 4 ≤ Gbar.geochromaticNumber := by
  rw [le_geochromaticNumber_iff]
  intro m hm
  rw [geoColorable_def] at hm
  rcases hm with ⟨_, _, ⟨f⟩⟩
  rw [hasCrossing_def] at h
  rcases h with ⟨_, _, hc⟩
  rw [edgesCross_iff] at hc
  rcases hc with ⟨u, v, x, y, rfl, rfl, huv, hxy, hne, hinter⟩
  have hcross : Gbar.EdgesCross s(u, v) s(x, y) :=
    edgesCross_mk_iff.mpr ⟨huv, hxy, hne, hinter⟩
  have huv' : f u ≠ f v := f.ne_of_adj huv
  have hxy' : f x ≠ f y := f.ne_of_adj hxy
  have hux' : f u ≠ f x :=
    f.ne_of_edgesCross hcross (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  have huy' : f u ≠ f y :=
    f.ne_of_edgesCross hcross (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  have hvx' : f v ≠ f x :=
    f.ne_of_edgesCross hcross (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  have hvy' : f v ≠ f y :=
    f.ne_of_edgesCross hcross (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
  have hcard : ({f u, f v, f x, f y} : Finset (Fin m)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [huv', hux', huy']),
      Finset.card_insert_of_notMem (by simp [hvx', hvy']),
      Finset.card_insert_of_notMem (by simp [hxy']), Finset.card_singleton]
  have hle : ({f u, f v, f x, f y} : Finset (Fin m)).card ≤ Fintype.card (Fin m) :=
    Finset.card_le_univ _
  rw [hcard, Fintype.card_fin] at hle
  exact_mod_cast hle

/-- If `Gbar` has no crossing edges, then its geochromatic number equals its chromatic number. -/
theorem geochromaticNumber_eq_chromaticNumber_of_not_hasCrossing (Gbar : GeometricGraph V)
    (hnc : ¬ Gbar.HasCrossing) :
    Gbar.geochromaticNumber = Gbar.graph.chromaticNumber := by
  refine le_antisymm ?_ Gbar.chromaticNumber_le_geochromaticNumber
  by_cases htop : Gbar.graph.chromaticNumber = ⊤
  · rw [htop]; exact le_top
  · let n := ENat.toNat Gbar.graph.chromaticNumber
    have hn_coe : (n : ℕ∞) = Gbar.graph.chromaticNumber := ENat.natCast_toNat htop
    obtain ⟨C⟩ := Gbar.graph.colorable_of_chromaticNumber_ne_top htop
    let f : GeoHom Gbar (convexClique n) :=
      { toFun := C
        map_rel' := fun hadj ↦ by
          rw [convexClique_graph, SimpleGraph.top_adj]
          exact C.valid hadj
        map_cross' := fun {e₁ e₂} hc ↦ by
          exfalso
          apply hnc
          rw [hasCrossing_def]
          exact ⟨e₁, e₂, hc⟩ }
    have hcol : Gbar.GeoColorable n := by
      rw [geoColorable_def]
      exact ⟨convexClique n, convexClique_graph n, ⟨f⟩⟩
    exact hcol.geochromaticNumber_le.trans_eq hn_coe

private lemma not_hasCrossing_and_chromaticNumber_eq_of_geochromaticNumber_eq
    (Gbar : GeometricGraph V) {k : ℕ} (hk : k < 4) (h : Gbar.geochromaticNumber = k) :
    ¬ Gbar.HasCrossing ∧ Gbar.graph.chromaticNumber = k := by
  have hk_lt : (k : ℕ∞) < 4 := by exact_mod_cast hk
  have hnc : ¬ Gbar.HasCrossing := fun hc ↦ by
    have h4 := Gbar.four_le_geochromaticNumber_of_hasCrossing hc
    rw [h] at h4
    exact not_le_of_gt hk_lt h4
  exact ⟨hnc, (Gbar.geochromaticNumber_eq_chromaticNumber_of_not_hasCrossing hnc).symm.trans h⟩

/-- A geometric graph has geochromatic number `1` iff it has no edges and is nonempty. -/
theorem geochromaticNumber_eq_one_iff (Gbar : GeometricGraph V) :
    Gbar.geochromaticNumber = 1 ↔ Gbar.graph = ⊥ ∧ Nonempty V := by
  constructor
  · intro h
    have hchi := (not_hasCrossing_and_chromaticNumber_eq_of_geochromaticNumber_eq
      Gbar (k := 1) (by decide) h).2
    exact Gbar.graph.chromaticNumber_eq_one_iff.mp hchi
  · intro h
    have hnc : ¬ Gbar.HasCrossing := by
      rw [hasCrossing_def]
      rintro ⟨_, _, hc⟩
      rw [edgesCross_iff] at hc
      rcases hc with ⟨u, v, _, _, _, _, huv, _⟩
      rw [h.1] at huv
      exact huv
    have hchi : Gbar.graph.chromaticNumber = 1 := Gbar.graph.chromaticNumber_eq_one_iff.mpr h
    exact (Gbar.geochromaticNumber_eq_chromaticNumber_of_not_hasCrossing hnc).trans hchi

/-- A geometric graph has geochromatic number `2` iff it is crossing-free and `2`-chromatic. -/
theorem geochromaticNumber_eq_two_iff (Gbar : GeometricGraph V) :
    Gbar.geochromaticNumber = 2 ↔ ¬ Gbar.HasCrossing ∧ Gbar.graph.chromaticNumber = 2 := by
  constructor
  · exact not_hasCrossing_and_chromaticNumber_eq_of_geochromaticNumber_eq Gbar (k := 2) (by decide)
  · rintro ⟨hnc, hchi⟩
    exact (Gbar.geochromaticNumber_eq_chromaticNumber_of_not_hasCrossing hnc).trans hchi

/-- A geometric graph has geochromatic number `3` iff it is crossing-free and `3`-chromatic. -/
theorem geochromaticNumber_eq_three_iff (Gbar : GeometricGraph V) :
    Gbar.geochromaticNumber = 3 ↔ ¬ Gbar.HasCrossing ∧ Gbar.graph.chromaticNumber = 3 := by
  constructor
  · exact not_hasCrossing_and_chromaticNumber_eq_of_geochromaticNumber_eq Gbar (k := 3) (by decide)
  · rintro ⟨hnc, hchi⟩
    exact (Gbar.geochromaticNumber_eq_chromaticNumber_of_not_hasCrossing hnc).trans hchi

/-! ### Arbitrary crossing counts with geochromatic number `4` -/

/-- The number of crossing edge pairs in `Gbar` (totalized to `0` if infinitely many). -/
noncomputable def crossingCount (Gbar : GeometricGraph V) : ℕ :=
  Nat.card {c : Sym2 (Sym2 V) // Gbar.IsCrossing c}

theorem crossingCount_def (Gbar : GeometricGraph V) :
    Gbar.crossingCount = Nat.card {c : Sym2 (Sym2 V) // Gbar.IsCrossing c} := by rfl

/-- A crossing-free geometric graph has crossing count `0`. -/
theorem crossingCount_eq_zero_of_not_hasCrossing {Gbar : GeometricGraph V}
    (h : ¬ Gbar.HasCrossing) : Gbar.crossingCount = 0 := by
  rw [crossingCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨_, hc⟩ ↦ ?_⟩
  rw [isCrossing_def] at hc
  rcases hc with ⟨e₁, e₂, _, hcr⟩
  rw [hasCrossing_def] at h
  exact h ⟨e₁, e₂, hcr⟩

/-- On a finite vertex type, `Gbar.crossingCount = 0` iff `¬ Gbar.HasCrossing`. -/
theorem crossingCount_eq_zero_iff [Finite V] {Gbar : GeometricGraph V} :
    Gbar.crossingCount = 0 ↔ ¬ Gbar.HasCrossing := by
  refine ⟨fun h hc ↦ ?_, crossingCount_eq_zero_of_not_hasCrossing⟩
  rw [hasCrossing_def] at hc
  rcases hc with ⟨e₁, e₂, hc⟩
  rw [crossingCount_def, Nat.card_eq_zero] at h
  rcases h with h_emp | h_inf
  · exact h_emp.false ⟨s(e₁, e₂), isCrossing_mk_iff.mpr hc⟩
  · exact (not_finite_iff_infinite.mpr h_inf) Subtype.finite

private lemma planarK4_crossingCount : planarK4.crossingCount = 0 :=
  crossingCount_eq_zero_of_not_hasCrossing planarK4_not_hasCrossing

private lemma planarK4_geochromaticNumber : planarK4.geochromaticNumber = 4 := by
  refine le_antisymm (geochromaticNumber_le_of_fin planarK4) ?_
  have hchi : planarK4.graph.chromaticNumber = 4 := by
    rw [planarK4_graph, SimpleGraph.chromaticNumber_top, Fintype.card_fin]
    norm_num
  exact hchi ▸ planarK4.chromaticNumber_le_geochromaticNumber

private noncomputable def crossingStarGraph (m : ℕ) : GeometricGraph (Fin (m + 4)) where
  graph :=
    { Adj u v :=
        (u.val = 1 ∧ v.val = m + 3) ∨ (u.val = m + 3 ∧ v.val = 1) ∨
        (u.val = 0 ∧ 1 < v.val ∧ v.val < m + 3) ∨ (v.val = 0 ∧ 1 < u.val ∧ u.val < m + 3)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩ }
  pos := (convexClique (m + 4)).pos
  generalPosition := (convexClique (m + 4)).generalPosition

private lemma crossingStarGraph_star_cross (m : ℕ) {i : Fin (m + 4)}
    (hi1 : 1 < i.val) (him : i.val < m + 3) :
    (crossingStarGraph m).EdgesCross
      s(⟨0, by omega⟩, i) s(⟨1, by omega⟩, ⟨m + 3, by omega⟩) := by
  let v0 : Fin (m + 4) := ⟨0, by omega⟩
  let v1 : Fin (m + 4) := ⟨1, by omega⟩
  let vm : Fin (m + 4) := ⟨m + 3, by omega⟩
  have hv0i : v0 < i := Fin.lt_def.mpr (by change 0 < i.val; omega)
  have hv1m : v1 < vm := Fin.lt_def.mpr (by change 1 < m + 3; omega)
  have hv01 : v0 < v1 := Fin.lt_def.mpr (by change 0 < 1; omega)
  have hv1i : v1 < i := Fin.lt_def.mpr (by change 1 < i.val; omega)
  have hivm : i < vm := Fin.lt_def.mpr (by change i.val < m + 3; omega)
  have hcv : (convexClique (m + 4)).EdgesCross s(v0, i) s(v1, vm) :=
    (convexClique_edgesCross_iff hv0i hv1m hv01).mpr ⟨hv01, hv1i, hivm⟩
  rcases edgesCross_mk_iff.mp hcv with ⟨_, _, hne, hinter⟩
  refine edgesCross_mk_iff.mpr ⟨?_, ?_, hne, hinter⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hi1, him⟩))
  · exact Or.inl ⟨rfl, rfl⟩

private lemma crossingStarGraph_edgesCross_iff (m : ℕ) {e₁ e₂ : Sym2 (Fin (m + 4))} :
    (crossingStarGraph m).EdgesCross e₁ e₂ ↔
      ∃ i : Fin (m + 4), 1 < i.val ∧ i.val < m + 3 ∧
        ((e₁ = s(⟨0, by omega⟩, i) ∧ e₂ = s(⟨1, by omega⟩, ⟨m + 3, by omega⟩)) ∨
          (e₁ = s(⟨1, by omega⟩, ⟨m + 3, by omega⟩) ∧ e₂ = s(⟨0, by omega⟩, i))) := by
  let v0 : Fin (m + 4) := ⟨0, by omega⟩
  let v1 : Fin (m + 4) := ⟨1, by omega⟩
  let vm : Fin (m + 4) := ⟨m + 3, by omega⟩
  constructor
  · intro hc
    have hdisj := edgesCross_disjoint hc
    rw [edgesCross_iff] at hc
    rcases hc with ⟨u, v, x, y, rfl, rfl, huv, hxy, hne, _⟩
    have hclass : ∀ {a b : Fin (m + 4)}, (crossingStarGraph m).graph.Adj a b →
        s(a, b) = s(v1, vm) ∨
          ∃ i : Fin (m + 4), 1 < i.val ∧ i.val < m + 3 ∧ s(a, b) = s(v0, i) := by
      intro a b hab
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb1, hbm⟩ | ⟨hb, ha1, ham⟩
      · exact Or.inl (by rw [show a = v1 from Fin.ext ha, show b = vm from Fin.ext hb])
      · exact Or.inl (by
          rw [show a = vm from Fin.ext ha, show b = v1 from Fin.ext hb, Sym2.eq_swap])
      · exact Or.inr ⟨b, hb1, hbm, by rw [show a = v0 from Fin.ext ha]⟩
      · exact Or.inr ⟨a, ha1, ham, by rw [show b = v0 from Fin.ext hb, Sym2.eq_swap]⟩
    rcases hclass huv with h1 | ⟨i, hi1, him, h1⟩ <;>
    rcases hclass hxy with h2 | ⟨j, hj1, hjm, h2⟩
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨j, hj1, hjm, Or.inr ⟨h1, h2⟩⟩
    · exact ⟨i, hi1, him, Or.inl ⟨h1, h2⟩⟩
    · exfalso
      exact hdisj v0 ⟨h1 ▸ Sym2.mem_mk_left _ _, h2 ▸ Sym2.mem_mk_left _ _⟩
  · rintro ⟨i, hi1, him, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact crossingStarGraph_star_cross m hi1 him
    · exact edgesCross_symm (crossingStarGraph_star_cross m hi1 him)

private lemma crossingStarGraph_crossingCount (m : ℕ) :
    (crossingStarGraph m).crossingCount = m + 1 := by
  let v0 : Fin (m + 4) := ⟨0, by omega⟩
  let v1 : Fin (m + 4) := ⟨1, by omega⟩
  let vm : Fin (m + 4) := ⟨m + 3, by omega⟩
  let f : Fin (m + 1) →
      {c : Sym2 (Sym2 (Fin (m + 4))) // (crossingStarGraph m).IsCrossing c} :=
    fun t ↦ ⟨s(s(v0, ⟨t.val + 2, by have := t.isLt; omega⟩), s(v1, vm)),
      isCrossing_mk_iff.mpr
        (crossingStarGraph_star_cross m (by dsimp; omega) (by have := t.isLt; dsimp; omega))⟩
  have hf_bij : Bijective f := by
    refine ⟨fun t₁ t₂ ht ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hpair : s(s(v0, (⟨t₁.val + 2, by have := t₁.isLt; omega⟩ : Fin (m + 4))), s(v1, vm)) =
          s(s(v0, (⟨t₂.val + 2, by have := t₂.isLt; omega⟩ : Fin (m + 4))), s(v1, vm)) :=
        Subtype.mk.inj ht
      rcases Sym2.eq_iff.mp hpair with ⟨hL, _⟩ | ⟨hL, _⟩
      · have hmem : (⟨t₁.val + 2, by have := t₁.isLt; omega⟩ : Fin (m + 4)) ∈
            s(v0, (⟨t₂.val + 2, by have := t₂.isLt; omega⟩ : Fin (m + 4))) :=
          hL ▸ Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hmem with h0 | hval
        · exact absurd (congrArg Fin.val h0) (by simp [v0])
        · exact Fin.ext (by have := congrArg Fin.val hval; dsimp at this; omega)
      · have hmem : v0 ∈ s(v1, vm) := hL ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem with h01 | h0m
        · exact absurd (congrArg Fin.val h01) (by simp [v0, v1])
        · exact absurd (congrArg Fin.val h0m) (by simp [v0, vm])
    · rw [isCrossing_def] at hc
      rcases hc with ⟨e₁, e₂, hc_eq, hcr⟩
      rcases (crossingStarGraph_edgesCross_iff m).mp hcr with
        ⟨i, hi1, him, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨⟨i.val - 2, by omega⟩, Subtype.ext ?_⟩
        change (f ⟨i.val - 2, by omega⟩).1 = c
        rw [hc_eq]
        have hi_eq : (⟨(i.val - 2) + 2, by omega⟩ : Fin (m + 4)) = i := Fin.ext (by dsimp; omega)
        dsimp only [f, v0, v1, vm]
        rw [hi_eq]
      · refine ⟨⟨i.val - 2, by omega⟩, Subtype.ext ?_⟩
        change (f ⟨i.val - 2, by omega⟩).1 = c
        rw [hc_eq, Sym2.eq_swap]
        have hi_eq : (⟨(i.val - 2) + 2, by omega⟩ : Fin (m + 4)) = i := Fin.ext (by dsimp; omega)
        dsimp only [f, v0, v1, vm]
        rw [hi_eq]
  rw [crossingCount_def, ← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma crossingStarGraph_geochromaticNumber (m : ℕ) :
    (crossingStarGraph m).geochromaticNumber = 4 := by
  have hlow : 4 ≤ (crossingStarGraph m).geochromaticNumber := by
    refine four_le_geochromaticNumber_of_hasCrossing _ ?_
    rw [hasCrossing_def]
    exact ⟨_, _, crossingStarGraph_star_cross m (i := ⟨2, by omega⟩) (by dsimp; omega)
      (by dsimp; omega)⟩
  let β : Fin (m + 4) → Fin 4 := fun x ↦
    if x.val = 0 then 0 else if x.val = 1 then 1 else if x.val = m + 3 then 3 else 2
  have hβ0 : ∀ {x : Fin (m + 4)}, x.val = 0 → β x = 0 := fun hx ↦ by
    simp only [β, hx, ↓reduceIte]
  have hβ1 : ∀ {x : Fin (m + 4)}, x.val = 1 → β x = 1 := fun hx ↦ by
    dsimp only [β]; split_ifs with h0
    · exact absurd h0 (by omega)
    · rfl
  have hβm : ∀ {x : Fin (m + 4)}, x.val = m + 3 → β x = 3 := fun hx ↦ by
    dsimp only [β]; split_ifs with h0 h1
    · exact absurd h0 (by omega)
    · exact absurd h1 (by omega)
    · rfl
  have hβ2 : ∀ {x : Fin (m + 4)}, 1 < x.val → x.val < m + 3 → β x = 2 := fun h1 hm ↦ by
    dsimp only [β]; split_ifs with h0 h1' h3
    · exact absurd h0 (by omega)
    · exact absurd h1' (by omega)
    · exact absurd h3 (by omega)
    · rfl
  have hmap_base : ∀ {i : Fin (m + 4)}, 1 < i.val → i.val < m + 3 →
      (convexClique 4).EdgesCross
        (s(⟨0, by omega⟩, i).map β) (s(⟨1, by omega⟩, ⟨m + 3, by omega⟩).map β) := by
    intro i hi1 him
    have hbase : (convexClique 4).EdgesCross s((0 : Fin 4), 2) s(1, 3) :=
      (convexClique_edgesCross_iff (by decide) (by decide) (by decide)).mpr (by decide)
    have h0 : β ⟨0, by omega⟩ = 0 := hβ0 rfl
    have h1 : β ⟨1, by omega⟩ = 1 := hβ1 rfl
    have hm : β ⟨m + 3, by omega⟩ = 3 := hβm rfl
    have hi : β i = 2 := hβ2 hi1 him
    rw [Sym2.map_mk, Sym2.map_mk, h0, h1, hm, hi]
    exact hbase
  have hhom : GeoHom (crossingStarGraph m) (convexClique 4) :=
    { toFun := β
      map_rel' := fun {u v} hadj ↦ by
        simp only [convexClique_graph, SimpleGraph.top_adj]
        rcases hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv1, hvm⟩ | ⟨hv, hu1, hum⟩
        · rw [hβ1 hu, hβm hv]; decide
        · rw [hβm hu, hβ1 hv]; decide
        · rw [hβ0 hu, hβ2 hv1 hvm]; decide
        · rw [hβ2 hu1 hum, hβ0 hv]; decide
      map_cross' := fun {e₁ e₂} hc ↦ by
        rcases (crossingStarGraph_edgesCross_iff m).mp hc with
          ⟨i, hi1, him, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hmap_base hi1 him
        · exact edgesCross_symm (hmap_base hi1 him) }
  have hcol : (crossingStarGraph m).GeoColorable 4 := by
    rw [geoColorable_def]
    exact ⟨convexClique 4, convexClique_graph 4, ⟨hhom⟩⟩
  exact le_antisymm hcol.geochromaticNumber_le hlow

/-- For every natural number `k`, there exists a finite geometric graph with exactly `k` crossings
and geochromatic number `4`. -/
theorem exists_crossingCount_eq_and_geochromaticNumber_eq_four (k : ℕ) :
    ∃ (n : ℕ) (Gbar : GeometricGraph (Fin n)),
      Gbar.crossingCount = k ∧ Gbar.geochromaticNumber = 4 := by
  cases k with
  | zero =>
    exact ⟨4, planarK4, planarK4_crossingCount, planarK4_geochromaticNumber⟩
  | succ m =>
    exact ⟨m + 4, crossingStarGraph m, crossingStarGraph_crossingCount m,
      crossingStarGraph_geochromaticNumber m⟩

end GeometricGraph

end Papers.arxiv_2403_16088
