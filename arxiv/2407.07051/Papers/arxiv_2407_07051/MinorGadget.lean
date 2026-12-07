module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.GridCliqueGadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minor-Model Gadget (`#ParColSub(F) ≤_parsim #ParColSub(H)`)

This module formalizes Curticapean (2015) Lemma 5.8 (`IsEncodedMinorModel`, `minorGadget`,
`encColSubCount_minorGadget`, `computableInPolyTime_minorGadget_unary`): an executable
polynomial-time gadget implementing an exact parsimonious reduction
`#ParColSub(F) ≤_parsim #ParColSub(H)` from any encoded minor model `b` of `F` in `H`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

/-! ### Curticapean (2015) Lemma 5.8: Minor-Model Gadget -/

section MinorModelGadget

private theorem div_mod_unique {k i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < k) (hj₂ : j₂ < k)
    (h : i₁ * k + j₁ = i₂ * k + j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hk : 0 < k := by omega
  have h1 : (i₁ * k + j₁) / k = i₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj₁, zero_add]
  have h2 : (i₂ * k + j₂) / k = i₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj₂, zero_add]
  have hi : i₁ = i₂ := by rw [← h1, ← h2, h]
  subst hi
  exact ⟨rfl, by omega⟩

/-- A list `b : List ℕ` of length `H.1` encodes a minor model of `F : EncSimpleGraph` in
`H : EncSimpleGraph` when `∀ x < H.1, b.getD x 0 ≤ F.1` and `x ∈ B u ↔ b.getD x 0 = u + 1`:
each branch set `B u` is nonempty and connected in `H`, and every `F`-edge has a witnessing
`H`-edge between the corresponding branch sets. -/
@[expose] def IsEncodedMinorModel (F H : EncSimpleGraph) (b : List ℕ) : Prop :=
  b.length = H.1 ∧
  (∀ x < H.1, b.getD x 0 ≤ F.1) ∧
  SimpleGraph.IsMinorModel F.toSimpleGraph H.toSimpleGraph
    (fun u : Fin F.1 => {x : Fin H.1 | b.getD x.1 0 = u.1 + 1})

theorem isEncodedMinorModel_iff (F H : EncSimpleGraph) (b : List ℕ) :
    IsEncodedMinorModel F H b ↔
      b.length = H.1 ∧
      (∀ x < H.1, b.getD x 0 ≤ F.1) ∧
      SimpleGraph.IsMinorModel F.toSimpleGraph H.toSimpleGraph
        (fun u : Fin F.1 => {x : Fin H.1 | b.getD x.1 0 = u.1 + 1}) := by
  rfl

/-- **Minor-model gadget** (Curticapean 2015, Lemma 5.8): given `F, H : EncSimpleGraph`, an encoded
minor model `b : List ℕ` (with `b[x] = u + 1` for `x ∈ B u` and `0` if unused), and a colored
graph `G`, constructs an `H.1`-colored graph `G'` whose colorful `H`-subgraphs are in exact 1-to-1
correspondence with the colorful `F`-subgraphs of `G`. -/
def minorGadget (F H : EncSimpleGraph) (b : List ℕ) (G : EncColoredGraph) : EncColoredGraph :=
  let G' := G.restrictToH F.1 F.2
  let V := G'.toGraph.distinctVertices
  let r := H.1
  let cvs := (List.range r).flatMap fun x =>
    let bx := b.getD x 0
    if bx = 0 then [(x, x)]
    else (V.filter fun v => decide (G'.colorOf v = bx - 1)).map fun v => (v * r + x, x)
  let es := (List.range r).flatMap fun x =>
    (List.range r).flatMap fun y =>
      if x < y && EncColoredGraph.memEdgeList H.2 x y then
        let bx := b.getD x 0
        let by_ := b.getD y 0
        if bx ≠ 0 ∧ by_ ≠ 0 ∧ bx = by_ then
          (V.filter fun v => decide (G'.colorOf v = bx - 1)).map fun v => (v * r + x, v * r + y)
        else
          let vx := if bx = 0 then [0] else V.filter fun v => decide (G'.colorOf v = bx - 1)
          let vy := if by_ = 0 then [0] else V.filter fun v => decide (G'.colorOf v = by_ - 1)
          if bx ≠ 0 ∧ by_ ≠ 0 ∧ EncColoredGraph.memEdgeList F.2 (bx - 1) (by_ - 1) then
            vx.flatMap fun v₁ =>
              (vy.filter fun v₂ => G'.toGraph.adjBool v₁ v₂).map fun v₂ =>
                (v₁ * r + x, v₂ * r + y)
          else
            vx.flatMap fun v₁ => vy.map fun v₂ => (v₁ * r + x, v₂ * r + y)
      else []
  ⟨cvs, es⟩

/-- Exact bijection (Curticapean 2015, Lemma 5.8): whenever `b` is an encoded minor model of `F` in
`H`, `encColSubCount H (minorGadget F H b G) = encColSubCount F G`. -/
theorem encColSubCount_minorGadget {F H : EncSimpleGraph} {b : List ℕ}
    (hb : IsEncodedMinorModel F H b) (G : EncColoredGraph) :
    EncColoredGraph.encColSubCount H.toSimpleGraph (minorGadget F H b G) =
      EncColoredGraph.encColSubCount F.toSimpleGraph G := by
  let G' := G.restrictToH F.1 F.2
  have hG'_colSub : EncColoredGraph.encColSubCount F.toSimpleGraph G' =
      EncColoredGraph.encColSubCount F.toSimpleGraph G := by
    -- `restrictToH_props` uses `encEdgesOfFin`, while `G'` uses `F.2`; show they agree!
    rw [EncColoredGraph.encColSubCount_eq_card_hom, EncColoredGraph.encColSubCount_eq_card_hom]
    have hnd' : (G'.coloredVertices.map Prod.fst).Nodup := by
      have : G'.coloredVertices.map Prod.fst =
          G.toGraph.distinctVertices.filter fun v => decide (G.colorOf v < F.1) := by
        simp [G', EncColoredGraph.restrictToH_coloredVertices, List.map_map, Function.comp_def]
      rw [this]; exact G.toGraph.nodup_distinctVertices.filter _
    have hmem_v (v : ℕ) : v ∈ G'.toGraph.vertices ↔ v ∈ G.toGraph.vertices ∧ G.colorOf v < F.1 := by
      simp [G', EncColoredGraph.toGraph_vertices, EncColoredGraph.restrictToH_coloredVertices,
        List.map_map, Function.comp_def, Cslib.Complexity.Graph.mem_distinctVertices]
    have hcol (v : ℕ) (hv : v ∈ G'.toGraph.vertices) : G'.colorOf v = G.colorOf v := by
      have hv' := (hmem_v v).mp hv
      have hpair : (v, G.colorOf v) ∈ G'.coloredVertices := by
        simp only [G', EncColoredGraph.restrictToH_coloredVertices, List.mem_map, List.mem_filter,
          Cslib.Complexity.Graph.mem_distinctVertices, decide_eq_true_eq]
        exact ⟨v, hv', rfl⟩
      exact EncColoredGraph.colorOf_eq_of_nodup hnd' hpair
    have hadj_iff (u v : ℕ) (hu : u ∈ G'.toGraph.vertices) (hv : v ∈ G'.toGraph.vertices) :
        G'.toGraph.toSimpleGraph.Adj u v ↔
          G.toGraph.toSimpleGraph.Adj u v ∧
          F.toSimpleGraph.Adj ⟨G.colorOf u, ((hmem_v u).mp hu).2⟩
            ⟨G.colorOf v, ((hmem_v v).mp hv).2⟩ := by
      have hu_lt := ((hmem_v u).mp hu).2
      have hv_lt := ((hmem_v v).mp hv).2
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
      simp only [G', EncColoredGraph.toGraph_edges, EncColoredGraph.restrictToH_edges,
        List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, EncSimpleGraph.toSimpleGraph_adj]
      have hsym : EncColoredGraph.memEdgeList F.2 (G.colorOf v) (G.colorOf u) =
          EncColoredGraph.memEdgeList F.2 (G.colorOf u) (G.colorOf v) := by
        rw [Bool.eq_iff_iff, EncColoredGraph.memEdgeList_eq_true_iff,
          EncColoredGraph.memEdgeList_eq_true_iff, ne_comm, or_comm]
      constructor
      · rintro ⟨hne, (⟨he, ⟨_, _⟩, hm⟩ | ⟨he, ⟨_, _⟩, hm⟩)⟩
        · exact ⟨⟨hne, Or.inl he⟩, hm⟩
        · exact ⟨⟨hne, Or.inr he⟩, hsym ▸ hm⟩
      · rintro ⟨⟨hne, he | he⟩, hadj⟩
        · exact ⟨hne, Or.inl ⟨he, ⟨hu_lt, hv_lt⟩, hadj⟩⟩
        · exact ⟨hne, Or.inr ⟨he, ⟨hv_lt, hu_lt⟩, hsym.symm ▸ hadj⟩⟩
    refine Nat.card_congr
      { toFun := fun ⟨φ, hφv, hφc, hφadj⟩ =>
          ⟨φ, fun i => ((hmem_v (φ i)).mp (hφv i)).1,
           fun i => (hcol (φ i) (hφv i)).symm.trans (hφc i),
           fun i j hij => ((hadj_iff (φ i) (φ j) (hφv i) (hφv j)).mp (hφadj i j hij)).1⟩
        invFun := fun ⟨φ, hφv, hφc, hφadj⟩ =>
          ⟨φ, fun i => (hmem_v (φ i)).mpr ⟨hφv i, by rw [hφc i]; exact i.2⟩,
           fun i => (hcol (φ i) ((hmem_v (φ i)).mpr ⟨hφv i, by rw [hφc i]; exact i.2⟩)).trans
             (hφc i),
           fun i j hij =>
             have hu : φ i ∈ G'.toGraph.vertices :=
               (hmem_v (φ i)).mpr ⟨hφv i, by rw [hφc i]; exact i.2⟩
             have hv : φ j ∈ G'.toGraph.vertices :=
               (hmem_v (φ j)).mpr ⟨hφv j, by rw [hφc j]; exact j.2⟩
             (hadj_iff (φ i) (φ j) hu hv).mpr ⟨hφadj i j hij, by
               have hi : (⟨G.colorOf (φ i), ((hmem_v (φ i)).mp hu).2⟩ : Fin F.1) = i :=
                 Fin.ext (hφc i)
               have hj : (⟨G.colorOf (φ j), ((hmem_v (φ j)).mp hv).2⟩ : Fin F.1) = j :=
                 Fin.ext (hφc j)
               rwa [hi, hj]⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  rw [← hG'_colSub, EncColoredGraph.encColSubCount_eq_card_hom,
    EncColoredGraph.encColSubCount_eq_card_hom]
  let r := H.1
  let V := G'.toGraph.distinctVertices
  let Gm := minorGadget F H b G
  have hmem_cvs (w c : ℕ) : (w, c) ∈ Gm.coloredVertices ↔
      ∃ x < r, c = x ∧
        ((b.getD x 0 = 0 ∧ w = x) ∨
         (b.getD x 0 ≠ 0 ∧ ∃ v ∈ V, G'.colorOf v = b.getD x 0 - 1 ∧ w = v * r + x)) := by
    simp only [Gm, minorGadget, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨x, hx, hm⟩
      split_ifs at hm with h0
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        exact ⟨x, hx, hm.2, Or.inl ⟨h0, hm.1⟩⟩
      · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq] at hm
        rcases hm with ⟨v, ⟨hv, hcol⟩, rfl, rfl⟩
        exact ⟨x, hx, rfl, Or.inr ⟨h0, v, hv, hcol, rfl⟩⟩
    · rintro ⟨x, hx, hc, ⟨h0, rfl⟩ | ⟨h0, v, hv, hcol, rfl⟩⟩
      · subst hc
        exact ⟨c, hx, by simp only [h0, ↓reduceIte, List.mem_singleton]⟩
      · subst hc; refine ⟨c, hx, ?_⟩
        simp only [h0, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
        exact ⟨v, ⟨hv, hcol⟩, rfl, trivial⟩
  have hnd : (Gm.coloredVertices.map Prod.fst).Nodup := by
    have hcv_nd : Gm.coloredVertices.Nodup := by
      dsimp only [Gm, minorGadget]
      refine List.nodup_flatMap.mpr ⟨fun x hx => ?_, ?_⟩
      · split_ifs
        · exact List.nodup_singleton _
        · refine (G'.toGraph.nodup_distinctVertices.filter _).map fun v₁ v₂ h => ?_
          have h1 : v₁ * r + x = v₂ * r + x := congrArg Prod.fst h
          exact (div_mod_unique (List.mem_range.mp hx) (List.mem_range.mp hx) h1).1
      · exact List.nodup_range.pairwise_of_forall_ne fun x₁ hx₁ x₂ hx₂ hne p hp₁ hp₂ => by
          rcases p with ⟨w, c⟩
          have h1 : c = x₁ := by
            dsimp only at hp₁; split_ifs at hp₁
            · simp only [List.mem_singleton, Prod.mk.injEq] at hp₁; exact hp₁.2
            · simp only [List.mem_map, Prod.mk.injEq] at hp₁
              rcases hp₁ with ⟨_, _, _, rfl⟩; rfl
          have h2 : c = x₂ := by
            dsimp only at hp₂; split_ifs at hp₂
            · simp only [List.mem_singleton, Prod.mk.injEq] at hp₂; exact hp₂.2
            · simp only [List.mem_map, Prod.mk.injEq] at hp₂
              rcases hp₂ with ⟨_, _, _, rfl⟩; rfl
          exact hne (h1.symm.trans h2)
    rw [List.nodup_map_iff_inj_on hcv_nd]
    rintro ⟨w₁, c₁⟩ h1 ⟨w₂, c₂⟩ h2 hfst
    dsimp only at hfst; subst hfst
    obtain ⟨x₁, hx₁, hcx₁, hc₁⟩ := (hmem_cvs w₁ c₁).mp h1
    obtain ⟨x₂, hx₂, hcx₂, hc₂⟩ := (hmem_cvs w₁ c₂).mp h2
    have hmod (w x : ℕ) (hx : x < r) (h : (b.getD x 0 = 0 ∧ w = x) ∨
        (b.getD x 0 ≠ 0 ∧ ∃ v ∈ V, G'.colorOf v = b.getD x 0 - 1 ∧ w = v * r + x)) :
        w % r = x := by
      rcases h with ⟨_, rfl⟩ | ⟨_, v, _, _, rfl⟩
      · exact Nat.mod_eq_of_lt hx
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    have hx_eq : x₁ = x₂ := (hmod w₁ x₁ hx₁ hc₁).symm.trans (hmod w₁ x₂ hx₂ hc₂)
    rw [hcx₁, hcx₂, hx_eq]
  -- Characterize edges of `Gm` between vertices of color `x` and `y` (`x < y`, `H.Adj x y`)
  have hmem_e_xy (x y : Fin r) (hxy : x.1 < y.1) (hadj : H.toSimpleGraph.Adj x y)
      (v₁ v₂ : ℕ) (hv₁ : (b.getD x.1 0 = 0 ∧ v₁ = 0) ∨
        (b.getD x.1 0 ≠ 0 ∧ v₁ ∈ V ∧ G'.colorOf v₁ = b.getD x.1 0 - 1))
      (hv₂ : (b.getD y.1 0 = 0 ∧ v₂ = 0) ∨
        (b.getD y.1 0 ≠ 0 ∧ v₂ ∈ V ∧ G'.colorOf v₂ = b.getD y.1 0 - 1)) :
      Gm.toGraph.toSimpleGraph.Adj (v₁ * r + x.1) (v₂ * r + y.1) ↔
        (b.getD x.1 0 ≠ 0 ∧ b.getD y.1 0 ≠ 0 ∧ b.getD x.1 0 = b.getD y.1 0 → v₁ = v₂) ∧
        (b.getD x.1 0 ≠ 0 ∧ b.getD y.1 0 ≠ 0 ∧ b.getD x.1 0 ≠ b.getD y.1 0 ∧
          EncColoredGraph.memEdgeList F.2 (b.getD x.1 0 - 1) (b.getD y.1 0 - 1) = true →
            G'.toGraph.toSimpleGraph.Adj v₁ v₂) := by
    have hne : v₁ * r + x.1 ≠ v₂ * r + y.1 := fun h =>
      (Nat.ne_of_lt hxy) (div_mod_unique x.2 y.2 h).2
    have hmem_raw (a c : ℕ) : (a, c) ∈ Gm.edges → a % r < c % r := by
      intro hmem
      simp only [Gm, minorGadget, List.mem_flatMap, List.mem_range] at hmem
      rcases hmem with ⟨x', hx', y', hy', hm⟩
      by_cases hcond : (decide (x' < y') && EncColoredGraph.memEdgeList H.2 x' y') = true
      · simp only [hcond, ↓reduceIte] at hm
        have hxy' : x' < y' := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
        by_cases hsame : b.getD x' 0 ≠ 0 ∧ b.getD y' 0 ≠ 0 ∧ b.getD x' 0 = b.getD y' 0
        · simp only [iff_true_intro hsame, ↓reduceIte, List.mem_map, List.mem_filter,
            Prod.mk.injEq] at hm
          rcases hm with ⟨v, _, rfl, rfl⟩
          rw [Nat.add_comm (v * r), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx',
            Nat.add_comm (v * r), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy']
          exact hxy'
        · simp only [hsame, ↓reduceIte] at hm
          by_cases hfe : b.getD x' 0 ≠ 0 ∧ b.getD y' 0 ≠ 0 ∧
              EncColoredGraph.memEdgeList F.2 (b.getD x' 0 - 1) (b.getD y' 0 - 1) = true
          · simp only [iff_true_intro hfe, ↓reduceIte, List.mem_flatMap, List.mem_map,
              Prod.mk.injEq] at hm
            rcases hm with ⟨u₁, _, u₂, _, rfl, rfl⟩
            rw [Nat.add_comm (u₁ * r), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx',
              Nat.add_comm (u₂ * r), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy']
            exact hxy'
          · simp only [hfe, ↓reduceIte, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
            rcases hm with ⟨u₁, _, u₂, _, rfl, rfl⟩
            rw [Nat.add_comm (u₁ * r), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx',
              Nat.add_comm (u₂ * r), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy']
            exact hxy'
      · have hcf := Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hm
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj, EncColoredGraph.toGraph_edges]
    have hno_rev : (v₂ * r + y.1, v₁ * r + x.1) ∉ Gm.edges := by
      intro hrev
      have hlt := hmem_raw _ _ hrev
      rw [Nat.add_comm (v₂ * r), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.2,
        Nat.add_comm (v₁ * r), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.2] at hlt
      omega
    have hvx_mem : v₁ ∈ (if b.getD x.1 0 = 0 then [0]
        else V.filter fun v => decide (G'.colorOf v = b.getD x.1 0 - 1)) := by
      rcases hv₁ with ⟨h0, rfl⟩ | ⟨h0, hv, hc⟩
      · simp only [h0, ↓reduceIte, List.mem_singleton]
      · simp only [h0, ↓reduceIte, List.mem_filter, decide_eq_true_eq]; exact ⟨hv, hc⟩
    have hvy_mem : v₂ ∈ (if b.getD y.1 0 = 0 then [0]
        else V.filter fun v => decide (G'.colorOf v = b.getD y.1 0 - 1)) := by
      rcases hv₂ with ⟨h0, rfl⟩ | ⟨h0, hv, hc⟩
      · simp only [h0, ↓reduceIte, List.mem_singleton]
      · simp only [h0, ↓reduceIte, List.mem_filter, decide_eq_true_eq]; exact ⟨hv, hc⟩
    have hcond_xy : (decide (x.1 < y.1) && EncColoredGraph.memEdgeList H.2 x.1 y.1) = true := by
      simp [hxy, (EncSimpleGraph.toSimpleGraph_adj H x y).mp hadj]
    have hiff_mem : (v₁ * r + x.1, v₂ * r + y.1) ∈ Gm.edges ↔
        (b.getD x.1 0 ≠ 0 ∧ b.getD y.1 0 ≠ 0 ∧ b.getD x.1 0 = b.getD y.1 0 → v₁ = v₂) ∧
        (b.getD x.1 0 ≠ 0 ∧ b.getD y.1 0 ≠ 0 ∧ b.getD x.1 0 ≠ b.getD y.1 0 ∧
          EncColoredGraph.memEdgeList F.2 (b.getD x.1 0 - 1) (b.getD y.1 0 - 1) = true →
            G'.toGraph.toSimpleGraph.Adj v₁ v₂) := by
      simp only [Gm, minorGadget, List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨x', hx', y', hy', hm⟩
        by_cases hcond : (decide (x' < y') && EncColoredGraph.memEdgeList H.2 x' y') = true
        · simp only [hcond, ↓reduceIte] at hm
          by_cases hsame : b.getD x' 0 ≠ 0 ∧ b.getD y' 0 ≠ 0 ∧ b.getD x' 0 = b.getD y' 0
          · simp only [iff_true_intro hsame, ↓reduceIte, List.mem_map, List.mem_filter,
              decide_eq_true_eq, Prod.mk.injEq] at hm
            rcases hm with ⟨v, _, hL, hR⟩
            obtain ⟨hv1, hx_eq⟩ := div_mod_unique hx' x.2 hL
            obtain ⟨hv2, hy_eq⟩ := div_mod_unique hy' y.2 hR
            have h12 : v₁ = v₂ := hv1.symm.trans hv2
            rw [hx_eq, hy_eq] at hsame
            exact ⟨fun _ => h12, fun h => (h.2.2.1 hsame.2.2).elim⟩
          · simp only [hsame, ↓reduceIte] at hm
            by_cases hfe : b.getD x' 0 ≠ 0 ∧ b.getD y' 0 ≠ 0 ∧
                EncColoredGraph.memEdgeList F.2 (b.getD x' 0 - 1) (b.getD y' 0 - 1) = true
            · simp only [iff_true_intro hfe, ↓reduceIte, List.mem_flatMap, List.mem_map,
                List.mem_filter, Prod.mk.injEq] at hm
              rcases hm with ⟨u₁, _, u₂, ⟨_, hadj_b⟩, hL, hR⟩
              obtain ⟨hv1, hx_eq⟩ := div_mod_unique hx' x.2 hL
              obtain ⟨hv2, hy_eq⟩ := div_mod_unique hy' y.2 hR
              rw [hx_eq, hy_eq] at hsame
              refine ⟨fun h => (hsame h).elim, fun _ => ?_⟩
              rw [← hv1, ← hv2]
              exact (Cslib.Complexity.Graph.adjBool_eq_true_iff G'.toGraph u₁ u₂).mp hadj_b
            · simp only [hfe, ↓reduceIte, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
              rcases hm with ⟨u₁, _, u₂, _, hL, hR⟩
              obtain ⟨_, hx_eq⟩ := div_mod_unique hx' x.2 hL
              obtain ⟨_, hy_eq⟩ := div_mod_unique hy' y.2 hR
              rw [hx_eq, hy_eq] at hsame hfe
              exact ⟨fun h => (hsame h).elim, fun h => (hfe ⟨h.1, h.2.1, h.2.2.2⟩).elim⟩
        · have hcf := Bool.eq_false_iff.mpr hcond
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil] at hm
      · rintro ⟨hEq, hAdj⟩
        refine ⟨x.1, x.2, y.1, y.2, ?_⟩
        simp only [hcond_xy, ↓reduceIte]
        by_cases hsame : b.getD x.1 0 ≠ 0 ∧ b.getD y.1 0 ≠ 0 ∧ b.getD x.1 0 = b.getD y.1 0
        · simp only [iff_true_intro hsame, ↓reduceIte, List.mem_map, List.mem_filter,
            decide_eq_true_eq, Prod.mk.injEq]
          have h12 : v₁ = v₂ := hEq hsame
          rcases hv₁ with ⟨h0, _⟩ | ⟨_, hv, hc⟩
          · exact (hsame.1 h0).elim
          · exact ⟨v₁, ⟨hv, hc⟩, rfl, by rw [h12]⟩
        · simp only [hsame, ↓reduceIte]
          by_cases hfe : b.getD x.1 0 ≠ 0 ∧ b.getD y.1 0 ≠ 0 ∧
              EncColoredGraph.memEdgeList F.2 (b.getD x.1 0 - 1) (b.getD y.1 0 - 1) = true
          · simp only [iff_true_intro hfe, ↓reduceIte, List.mem_flatMap, List.mem_map,
              List.mem_filter, Prod.mk.injEq]
            have hne_b : b.getD x.1 0 ≠ b.getD y.1 0 := fun h => hsame ⟨hfe.1, hfe.2.1, h⟩
            have hadj_g := hAdj ⟨hfe.1, hfe.2.1, hne_b, hfe.2.2⟩
            exact ⟨v₁, hvx_mem, v₂, ⟨hvy_mem,
              (Cslib.Complexity.Graph.adjBool_eq_true_iff G'.toGraph v₁ v₂).mpr hadj_g⟩, rfl, rfl⟩
          · simp only [hfe, ↓reduceIte, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
            exact ⟨v₁, hvx_mem, v₂, hvy_mem, rfl, rfl⟩
    constructor
    · rintro ⟨_, h | h⟩
      · exact hiff_mem.mp h
      · exact (hno_rev h).elim
    · intro h
      exact ⟨hne, Or.inl (hiff_mem.mpr h)⟩
  -- Build the exact equivalence between color-preserving `H`-homs in `Gm` and `F`-homs in `G'`
  let B : Fin F.1 → Set (Fin r) := fun u => {x : Fin r | b.getD x.1 0 = u.1 + 1}
  have hB : SimpleGraph.IsMinorModel F.toSimpleGraph H.toSimpleGraph B := hb.2.2
  have hb_le : ∀ x < r, b.getD x 0 ≤ F.1 := hb.2.1
  have hval_spec : ∀ (ψ : {ψ : Fin r → ℕ //
      (∀ x, ψ x ∈ Gm.toGraph.vertices) ∧
      (∀ x, Gm.colorOf (ψ x) = x.1) ∧
      ∀ x y, H.toSimpleGraph.Adj x y → Gm.toGraph.toSimpleGraph.Adj (ψ x) (ψ y)})
      (x : Fin r),
      ψ.1 x = (ψ.1 x / r) * r + x.1 ∧
      ((b.getD x.1 0 = 0 ∧ ψ.1 x / r = 0) ∨
       (b.getD x.1 0 ≠ 0 ∧ ψ.1 x / r ∈ V ∧ G'.colorOf (ψ.1 x / r) = b.getD x.1 0 - 1)) := by
    intro ψ x
    have hv := ψ.2.1 x
    simp only [EncColoredGraph.toGraph_vertices, List.mem_map] at hv
    obtain ⟨⟨w, c⟩, hmem, hfst⟩ := hv
    dsimp only at hfst; subst hfst
    have hc : c = x.1 := by rw [← EncColoredGraph.colorOf_eq_of_nodup hnd hmem]; exact ψ.2.2.1 x
    obtain ⟨x', hx', hcx', hcase⟩ := (hmem_cvs _ c).mp hmem
    have hx_eq : x' = x.1 := hcx'.symm.trans hc
    rw [hx_eq] at hcase
    have hr_pos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) x.2
    rcases hcase with ⟨h0, hw⟩ | ⟨h0, v, hvV, hcv, hw⟩
    · rw [hw]
      have hd : x.1 / r = 0 := Nat.div_eq_of_lt x.2
      exact ⟨by rw [hd]; simp, Or.inl ⟨h0, hd⟩⟩
    · rw [hw]
      have hd : (v * r + x.1) / r = v := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr_pos, Nat.div_eq_of_lt x.2, zero_add]
      exact ⟨by rw [hd], Or.inr ⟨h0, by rwa [hd], by rwa [hd]⟩⟩
  have hconst_on_B : ∀ (ψ : {ψ : Fin r → ℕ //
      (∀ x, ψ x ∈ Gm.toGraph.vertices) ∧
      (∀ x, Gm.colorOf (ψ x) = x.1) ∧
      ∀ x y, H.toSimpleGraph.Adj x y → Gm.toGraph.toSimpleGraph.Adj (ψ x) (ψ y)})
      (u : Fin F.1) (x y : Fin r), x ∈ B u → y ∈ B u → ψ.1 x / r = ψ.1 y / r := by
    intro ψ u x y hx hy
    have hconn := hB.connected u
    obtain ⟨p⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
    have hwalk : ∀ {sx sy : B u}, (H.toSimpleGraph.induce (B u)).Walk sx sy →
        ψ.1 sx.1 / r = ψ.1 sy.1 / r := by
      intro sx sy q
      induction q with
      | nil => rfl
      | @cons a c d hac q ih =>
        have hadj_ac : H.toSimpleGraph.Adj a.1 c.1 := hac
        have ha_sp := hval_spec ψ a.1
        have hc_sp := hval_spec ψ c.1
        have hba : b.getD a.1.1 0 = u.1 + 1 := a.2
        have hbc : b.getD c.1.1 0 = u.1 + 1 := c.2
        have hsame_val : ψ.1 a.1 / r = ψ.1 c.1 / r := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj_ac.ne) with hlt | hgt
          · have hadj_m := ψ.2.2.2 a.1 c.1 hadj_ac
            rw [ha_sp.1, hc_sp.1, hmem_e_xy a.1 c.1 hlt hadj_ac _ _ ha_sp.2 hc_sp.2] at hadj_m
            exact hadj_m.1 ⟨by omega, by omega, hba.trans hbc.symm⟩
          · have hadj_m := ψ.2.2.2 c.1 a.1 hadj_ac.symm
            rw [hc_sp.1, ha_sp.1, hmem_e_xy c.1 a.1 hgt hadj_ac.symm _ _ hc_sp.2 ha_sp.2] at hadj_m
            exact (hadj_m.1 ⟨by omega, by omega, hbc.trans hba.symm⟩).symm
        exact hsame_val.trans ih
    exact hwalk p
  have hrep_ex (u : Fin F.1) : (B u).Nonempty := (SimpleGraph.isMinorModel_iff .. |>.mp hB).1 u
  let repB (u : Fin F.1) : Fin r := (hrep_ex u).choose
  have hrepB_mem (u : Fin F.1) : repB u ∈ B u := (hrep_ex u).choose_spec
  let toF (ψ : {ψ : Fin r → ℕ //
      (∀ x, ψ x ∈ Gm.toGraph.vertices) ∧
      (∀ x, Gm.colorOf (ψ x) = x.1) ∧
      ∀ x y, H.toSimpleGraph.Adj x y → Gm.toGraph.toSimpleGraph.Adj (ψ x) (ψ y)}) :
      {φ : Fin F.1 → ℕ //
        (∀ u, φ u ∈ G'.toGraph.vertices) ∧
        (∀ u, G'.colorOf (φ u) = u.1) ∧
        ∀ u w, F.toSimpleGraph.Adj u w → G'.toGraph.toSimpleGraph.Adj (φ u) (φ w)} :=
    ⟨fun u => ψ.1 (repB u) / r,
     by
       refine ⟨fun u => ?_, fun u => ?_, fun u w huw => ?_⟩
       · have hsp := (hval_spec ψ (repB u)).2
         have hbu : b.getD (repB u).1 0 = u.1 + 1 := hrepB_mem u
         rcases hsp with ⟨h0, _⟩ | ⟨_, hvV, _⟩
         · omega
         · exact Cslib.Complexity.Graph.mem_distinctVertices.mp hvV
       · have hsp := (hval_spec ψ (repB u)).2
         have hbu : b.getD (repB u).1 0 = u.1 + 1 := hrepB_mem u
         rcases hsp with ⟨h0, _⟩ | ⟨_, _, hcol⟩
         · omega
         · rw [hcol, hbu]; omega
       · dsimp only
         obtain ⟨x, hx, y, hy, hxy⟩ := (SimpleGraph.isMinorModel_iff .. |>.mp hB).2.2.2 huw
         have hbx : b.getD x.1 0 = u.1 + 1 := hx
         have hby : b.getD y.1 0 = w.1 + 1 := hy
         have hcx := hconst_on_B ψ u (repB u) x (hrepB_mem u) hx
         have hcy := hconst_on_B ψ w (repB w) y (hrepB_mem w) hy
         rw [hcx, hcy]
         have hx_sp := hval_spec ψ x
         have hy_sp := hval_spec ψ y
         have hne_uw : u.1 ≠ w.1 := Fin.val_ne_of_ne huw.ne
         have hfe_uw : EncColoredGraph.memEdgeList F.2 u.1 w.1 = true :=
           (EncSimpleGraph.toSimpleGraph_adj F u w).mp huw
         have hfe_wu : EncColoredGraph.memEdgeList F.2 w.1 u.1 = true :=
           (EncSimpleGraph.toSimpleGraph_adj F w u).mp huw.symm
         rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy.ne) with hlt | hgt
         · have hadj_m := ψ.2.2.2 x y hxy
           rw [hx_sp.1, hy_sp.1, hmem_e_xy x y hlt hxy _ _ hx_sp.2 hy_sp.2] at hadj_m
           exact hadj_m.2 ⟨by omega, by omega, by omega, by rwa [hbx, hby]⟩
         · have hadj_m := ψ.2.2.2 y x hxy.symm
           rw [hy_sp.1, hx_sp.1, hmem_e_xy y x hgt hxy.symm _ _ hy_sp.2 hx_sp.2] at hadj_m
           exact (hadj_m.2 ⟨by omega, by omega, by omega, by rwa [hbx, hby]⟩).symm⟩
  let fromF (φ : {φ : Fin F.1 → ℕ //
      (∀ u, φ u ∈ G'.toGraph.vertices) ∧
      (∀ u, G'.colorOf (φ u) = u.1) ∧
      ∀ u w, F.toSimpleGraph.Adj u w → G'.toGraph.toSimpleGraph.Adj (φ u) (φ w)}) :
      {ψ : Fin r → ℕ //
        (∀ x, ψ x ∈ Gm.toGraph.vertices) ∧
        (∀ x, Gm.colorOf (ψ x) = x.1) ∧
        ∀ x y, H.toSimpleGraph.Adj x y → Gm.toGraph.toSimpleGraph.Adj (ψ x) (ψ y)} :=
    ⟨fun x =>
       if h0 : b.getD x.1 0 = 0 then x.1
       else φ.1 ⟨b.getD x.1 0 - 1, by have := hb_le x.1 x.2; omega⟩ * r + x.1,
     by
       have hv_mem (x : Fin r) :
           (if h0 : b.getD x.1 0 = 0 then x.1
            else φ.1 ⟨b.getD x.1 0 - 1, by have := hb_le x.1 x.2; omega⟩ * r + x.1, x.1) ∈
           Gm.coloredVertices := by
         rw [hmem_cvs]
         refine ⟨x.1, x.2, rfl, ?_⟩
         by_cases h0 : b.getD x.1 0 = 0
         · refine Or.inl ⟨h0, ?_⟩; simp only [h0, ↓reduceDIte]
         · simp only [h0, ↓reduceDIte]
           let u : Fin F.1 := ⟨b.getD x.1 0 - 1, by have := hb_le x.1 x.2; omega⟩
           exact Or.inr ⟨h0, φ.1 u,
             Cslib.Complexity.Graph.mem_distinctVertices.mpr (φ.2.1 u),
             φ.2.2.1 u, rfl⟩
       refine ⟨fun x => ?_, fun x => EncColoredGraph.colorOf_eq_of_nodup hnd (hv_mem x),
         fun x y hxy => ?_⟩
       · simp only [EncColoredGraph.toGraph_vertices, List.mem_map]
         exact ⟨_, hv_mem x, rfl⟩
       · dsimp only
         let vx (z : Fin r) : ℕ :=
           if h0 : b.getD z.1 0 = 0 then 0
           else φ.1 ⟨b.getD z.1 0 - 1, by have := hb_le z.1 z.2; omega⟩
         have hvx_eq (z : Fin r) :
             (if h0 : b.getD z.1 0 = 0 then z.1
              else φ.1 ⟨b.getD z.1 0 - 1, by have := hb_le z.1 z.2; omega⟩ * r + z.1) =
               vx z * r + z.1 := by
           dsimp only [vx]; split_ifs <;> simp
         have hvx_sp (z : Fin r) : (b.getD z.1 0 = 0 ∧ vx z = 0) ∨
             (b.getD z.1 0 ≠ 0 ∧ vx z ∈ V ∧ G'.colorOf (vx z) = b.getD z.1 0 - 1) := by
           dsimp only [vx]
           by_cases h0 : b.getD z.1 0 = 0
           · refine Or.inl ⟨h0, ?_⟩; simp only [h0, ↓reduceDIte]
           · simp only [h0, ↓reduceDIte]
             let u : Fin F.1 := ⟨b.getD z.1 0 - 1, by have := hb_le z.1 z.2; omega⟩
             exact Or.inr ⟨h0,
               Cslib.Complexity.Graph.mem_distinctVertices.mpr (φ.2.1 u), φ.2.2.1 u⟩
         rw [hvx_eq x, hvx_eq y]
         have hstep (a c : Fin r) (hlt : a.1 < c.1) (hac : H.toSimpleGraph.Adj a c) :
             Gm.toGraph.toSimpleGraph.Adj (vx a * r + a.1) (vx c * r + c.1) := by
           rw [hmem_e_xy a c hlt hac _ _ (hvx_sp a) (hvx_sp c)]
           refine ⟨fun ⟨ha0, hc0, haeq⟩ => ?_, fun ⟨ha0, hc0, _, hfe⟩ => ?_⟩
           · dsimp only [vx]; simp only [ha0, hc0, ↓reduceDIte]
             exact congrArg φ.1 (Fin.ext (by dsimp only; rw [haeq]))
           · dsimp only [vx]; simp only [ha0, hc0, ↓reduceDIte]
             let ua : Fin F.1 := ⟨b.getD a.1 0 - 1, by have := hb_le a.1 a.2; omega⟩
             let uc : Fin F.1 := ⟨b.getD c.1 0 - 1, by have := hb_le c.1 c.2; omega⟩
             exact φ.2.2.2 ua uc ((EncSimpleGraph.toSimpleGraph_adj F ua uc).mpr hfe)
         rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy.ne) with hlt | hgt
         · exact hstep x y hlt hxy
         · exact (hstep y x hgt hxy.symm).symm⟩
  refine Nat.card_congr ⟨toF, fromF, fun ψ => ?_, fun φ => ?_⟩
  · apply Subtype.ext; funext x
    have hsp := hval_spec ψ x
    dsimp only [fromF, toF]
    by_cases h0 : b.getD x.1 0 = 0
    · simp only [h0, ↓reduceDIte]
      rcases hsp.2 with ⟨_, hdiv⟩ | ⟨hne, _⟩
      · rw [hsp.1, hdiv]; simp
      · exact (hne h0).elim
    · simp only [h0, ↓reduceDIte]
      let u : Fin F.1 := ⟨b.getD x.1 0 - 1, by have := hb_le x.1 x.2; omega⟩
      have hx_mem : x ∈ B u := by change b.getD x.1 0 = u.1 + 1; dsimp only [u]; omega
      rw [hconst_on_B ψ u (repB u) x (hrepB_mem u) hx_mem]
      exact hsp.1.symm
  · apply Subtype.ext; funext u
    have hbu : b.getD (repB u).1 0 = u.1 + 1 := hrepB_mem u
    have hne : b.getD (repB u).1 0 ≠ 0 := by omega
    have hr_pos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (repB u).2
    dsimp only [toF, fromF]
    simp only [hne, ↓reduceDIte]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr_pos, Nat.div_eq_of_lt (repB u).2, zero_add]
    exact congrArg φ.1 (Fin.ext (by dsimp only; omega))

private abbrev MinorIn : Type :=
  ((EncSimpleGraph × (ℕ × List (ℕ × ℕ))) × List ℕ) × EncColoredGraph

private abbrev MinorXY : Type := (MinorIn × ℕ) × ℕ

/-- `minorGadget` is polynomial-time computable when `H.1` is passed in unary. -/
theorem computableInPolyTime_minorGadget_unary :
    ComputableInPolyTime
      (fun p : ((EncSimpleGraph × (ℕ × List (ℕ × ℕ))) × List ℕ) × EncColoredGraph =>
        minorGadget p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encSimpleGraph
        (encPair encUnary (encList (encPair encNat encNat))))
        (encList encNat)) encColoredGraph)
      encColoredGraph := by
  let eIn := encPair (encPair (encPair encSimpleGraph
    (encPair encUnary (encList (encPair encNat encNat)))) (encList encNat)) encColoredGraph
  have hu2b {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
      (hf : ComputableInPolyTime f enc encUnary) : ComputableInPolyTime f enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hf
  have hsing {γ β : Type} {encA : γ ↪ List Bool} {encB : β ↪ List Bool} {f : γ → β}
      (hf : ComputableInPolyTime f encA encB) :
      ComputableInPolyTime (fun x => [f x]) encA (encList encB) :=
    (ComputableInPolyTime.cons encB).comp (hf.prod (.const []))
  have hand {γ : Type} {enc : γ ↪ List Bool} {a b : γ → Bool}
      (ha : ComputableInPolyTime a enc encBool) (hb : ComputableInPolyTime b enc encBool) :
      ComputableInPolyTime (fun x => a x && b x) enc encBool :=
    (ha.ite hb (.const false)).of_enc_eq fun x => by congr 1; cases a x <;> rfl
  have hnot {γ : Type} {enc : γ ↪ List Bool} {a : γ → Bool}
      (ha : ComputableInPolyTime a enc encBool) :
      ComputableInPolyTime (fun x => !a x) enc encBool :=
    (ha.ite (.const false) (.const true)).of_enc_eq fun x => by congr 1; cases a x <;> rfl
  have hnatEq {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
      (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
      ComputableInPolyTime (fun x => decide (a x = b x)) enc encBool :=
    (show ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 = q.2))
      (encPair encNat encNat) encBool by fun_prop).comp (ha.prod hb)
  have hF : ComputableInPolyTime (fun p : MinorIn => p.1.1.1) eIn encSimpleGraph :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hH : ComputableInPolyTime (fun p : MinorIn => p.1.1.2) eIn
      (encPair encUnary (encList (encPair encNat encNat))) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hH_u : ComputableInPolyTime (fun p : MinorIn => p.1.1.2.1) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hH
  have hH_b : ComputableInPolyTime (fun p : MinorIn => p.1.1.2.1) eIn encNat := hu2b hH_u
  have hHe : ComputableInPolyTime (fun p : MinorIn => p.1.1.2.2) eIn
      (encList (encPair encNat encNat)) := (ComputableInPolyTime.snd _ _).comp hH
  have hb : ComputableInPolyTime (fun p : MinorIn => p.1.2) eIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hG : ComputableInPolyTime (fun p : MinorIn => p.2) eIn encColoredGraph :=
    ComputableInPolyTime.snd _ _
  have hG' : ComputableInPolyTime (fun p : MinorIn => p.2.restrictToH p.1.1.1.1 p.1.1.1.2)
      eIn encColoredGraph :=
    EncColoredGraph.computableInPolyTime_restrictToH.comp (hF.prod hG)
  have hV : ComputableInPolyTime
      (fun p : MinorIn => (p.2.restrictToH p.1.1.1.1 p.1.1.1.2).toGraph.distinctVertices)
      eIn (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
      (EncColoredGraph.computableInPolyTime_toGraph.comp hG')
  have hrange_r : ComputableInPolyTime (fun p : MinorIn => List.range p.1.1.2.1)
      eIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' hH_u
  have hVcol : ComputableInPolyTime
      (fun q : MinorIn × ℕ =>
        (q.1.2.restrictToH q.1.1.1.1.1 q.1.1.1.1.2).toGraph.distinctVertices.filter
        fun v => decide ((q.1.2.restrictToH q.1.1.1.1.1 q.1.1.1.1.2).colorOf v = q.2))
      (encPair eIn encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (hV.comp (ComputableInPolyTime.fst _ _)) ?_
    have h1 : ComputableInPolyTime
        (fun w : (MinorIn × ℕ) × ℕ =>
          (w.1.1.2.restrictToH w.1.1.1.1.1.1 w.1.1.1.1.1.2).colorOf w.2)
        (encPair (encPair eIn encNat) encNat) encNat :=
      EncColoredGraph.computableInPolyTime_colorOf_comp
        (hG'.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _)
    have h2 : ComputableInPolyTime (fun w : (MinorIn × ℕ) × ℕ => w.1.2)
        (encPair (encPair eIn encNat) encNat) encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    exact hnatEq h1 h2
  have hcvs : ComputableInPolyTime
      (fun p : MinorIn => (minorGadget p.1.1.1 p.1.1.2 p.1.2 p.2).coloredVertices)
      eIn (encList (encPair encNat encNat)) := by
    unfold minorGadget; dsimp only
    refine ComputableInPolyTime.flatMapWithInput hrange_r ?_
    have hP : ComputableInPolyTime (fun q : MinorIn × ℕ => q.1) (encPair eIn encUnary) eIn :=
      ComputableInPolyTime.fst _ _
    have hxb : ComputableInPolyTime (fun q : MinorIn × ℕ => q.2) (encPair eIn encUnary) encNat :=
      hu2b (ComputableInPolyTime.snd _ _)
    have hbx : ComputableInPolyTime (fun q : MinorIn × ℕ => q.1.1.2.getD q.2 0)
        (encPair eIn encUnary) encNat :=
      ComputableInPolyTime.listGetD_binary 0 (hb.comp hP) hxb
    have hbx0 : ComputableInPolyTime (fun q : MinorIn × ℕ => decide (q.1.1.2.getD q.2 0 = 0))
        (encPair eIn encUnary) encBool := hnatEq hbx (.const 0)
    have hnil : ComputableInPolyTime (fun q : MinorIn × ℕ => [(q.2, q.2)])
        (encPair eIn encUnary) (encList (encPair encNat encNat)) :=
      hsing (hxb.prod hxb)
    have hbxm1 : ComputableInPolyTime (fun q : MinorIn × ℕ => q.1.1.2.getD q.2 0 - 1)
        (encPair eIn encUnary) encNat :=
      ComputableInPolyTime.binary_sub' hbx (.const 1)
    have hfilt : ComputableInPolyTime
        (fun q : MinorIn × ℕ =>
          (q.1.2.restrictToH q.1.1.1.1.1 q.1.1.1.1.2).toGraph.distinctVertices.filter
            fun v => decide ((q.1.2.restrictToH q.1.1.1.1.1 q.1.1.1.1.2).colorOf v =
              q.1.1.2.getD q.2 0 - 1))
        (encPair eIn encUnary) (encList encNat) :=
      hVcol.comp (hP.prod hbxm1)
    have hmap : ComputableInPolyTime
        (fun q : MinorIn × ℕ =>
          ((q.1.2.restrictToH q.1.1.1.1.1 q.1.1.1.1.2).toGraph.distinctVertices.filter
            fun v => decide ((q.1.2.restrictToH q.1.1.1.1.1 q.1.1.1.1.2).colorOf v =
              q.1.1.2.getD q.2 0 - 1)).map fun v => (v * q.1.1.1.2.1 + q.2, q.2))
        (encPair eIn encUnary) (encList (encPair encNat encNat)) := by
      have hr : ComputableInPolyTime (fun w : (MinorIn × ℕ) × ℕ => w.1.1.1.1.2.1)
          (encPair (encPair eIn encUnary) encNat) encNat :=
        hH_b.comp (hP.comp (ComputableInPolyTime.fst _ _))
      have hx : ComputableInPolyTime (fun w : (MinorIn × ℕ) × ℕ => w.1.2)
          (encPair (encPair eIn encUnary) encNat) encNat :=
        hxb.comp (ComputableInPolyTime.fst _ _)
      have hv : ComputableInPolyTime (fun w : (MinorIn × ℕ) × ℕ => w.2)
          (encPair (encPair eIn encUnary) encNat) encNat := ComputableInPolyTime.snd _ _
      have hbody := (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hv hr)
        hx).prod hx
      exact ComputableInPolyTime.mapWith hbody .id' hfilt
    exact (hbx0.ite hnil hmap).of_enc_eq fun q => by
      congr 1; by_cases h : q.1.1.2.getD q.2 0 = 0 <;>
        simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hes : ComputableInPolyTime
      (fun p : MinorIn => (minorGadget p.1.1.1 p.1.1.2 p.1.2 p.2).edges)
      eIn (encList (encPair encNat encNat)) := by
    unfold minorGadget; dsimp only
    refine ComputableInPolyTime.flatMapWithInput hrange_r ?_
    refine ComputableInPolyTime.flatMapWithInput (hrange_r.comp (ComputableInPolyTime.fst _ _)) ?_
    let eXY := encPair (encPair eIn encUnary) encUnary
    have hP : ComputableInPolyTime (fun q : MinorXY => q.1.1) eXY eIn :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hxb : ComputableInPolyTime (fun q : MinorXY => q.1.2) eXY encNat :=
      hu2b ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hyb : ComputableInPolyTime (fun q : MinorXY => q.2) eXY encNat :=
      hu2b (ComputableInPolyTime.snd _ _)
    have hrb : ComputableInPolyTime (fun q : MinorXY => q.1.1.1.1.2.1) eXY encNat := hH_b.comp hP
    have hbx : ComputableInPolyTime (fun q : MinorXY => q.1.1.1.2.getD q.1.2 0) eXY encNat :=
      ComputableInPolyTime.listGetD_binary 0 (hb.comp hP) hxb
    have hby : ComputableInPolyTime (fun q : MinorXY => q.1.1.1.2.getD q.2 0) eXY encNat :=
      ComputableInPolyTime.listGetD_binary 0 (hb.comp hP) hyb
    have hcond1 : ComputableInPolyTime
        (fun q : MinorXY => decide (q.1.2 < q.2) &&
          EncColoredGraph.memEdgeList q.1.1.1.1.2.2 q.1.2 q.2) eXY encBool :=
      hand (ComputableInPolyTime.binary_lt' hxb hyb)
        (EncColoredGraph.computableInPolyTime_memEdgeList_comp (hHe.comp hP) hxb hyb)
    have hbx0 : ComputableInPolyTime (fun q : MinorXY => decide (q.1.1.1.2.getD q.1.2 0 = 0))
        eXY encBool := hnatEq hbx (.const 0)
    have hby0 : ComputableInPolyTime (fun q : MinorXY => decide (q.1.1.1.2.getD q.2 0 = 0))
        eXY encBool := hnatEq hby (.const 0)
    have hbx_ne0 : ComputableInPolyTime (fun q : MinorXY => decide (q.1.1.1.2.getD q.1.2 0 ≠ 0))
        eXY encBool := (hnot hbx0).of_enc_eq fun _ => rfl
    have hby_ne0 : ComputableInPolyTime (fun q : MinorXY => decide (q.1.1.1.2.getD q.2 0 ≠ 0))
        eXY encBool := (hnot hby0).of_enc_eq fun _ => rfl
    have hsame : ComputableInPolyTime
        (fun q : MinorXY => decide (q.1.1.1.2.getD q.1.2 0 ≠ 0) &&
          decide (q.1.1.1.2.getD q.2 0 ≠ 0) &&
          decide (q.1.1.1.2.getD q.1.2 0 = q.1.1.1.2.getD q.2 0)) eXY encBool :=
      hand (hand hbx_ne0 hby_ne0) (hnatEq hbx hby)
    have hbxm1 : ComputableInPolyTime (fun q : MinorXY => q.1.1.1.2.getD q.1.2 0 - 1) eXY encNat :=
      ComputableInPolyTime.binary_sub' hbx (.const 1)
    have hbym1 : ComputableInPolyTime (fun q : MinorXY => q.1.1.1.2.getD q.2 0 - 1) eXY encNat :=
      ComputableInPolyTime.binary_sub' hby (.const 1)
    have hfilt_x : ComputableInPolyTime
        (fun q : MinorXY =>
          (q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).toGraph.distinctVertices.filter
            fun v => decide ((q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).colorOf v =
              q.1.1.1.2.getD q.1.2 0 - 1)) eXY (encList encNat) :=
      hVcol.comp (hP.prod hbxm1)
    have hfilt_y : ComputableInPolyTime
        (fun q : MinorXY =>
          (q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).toGraph.distinctVertices.filter
            fun v => decide ((q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).colorOf v =
              q.1.1.1.2.getD q.2 0 - 1)) eXY (encList encNat) :=
      hVcol.comp (hP.prod hbym1)
    have hvx : ComputableInPolyTime
        (fun q : MinorXY => if q.1.1.1.2.getD q.1.2 0 = 0 then [0]
          else (q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).toGraph.distinctVertices.filter
            fun v => decide ((q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).colorOf v =
              q.1.1.1.2.getD q.1.2 0 - 1)) eXY (encList encNat) :=
      (hbx0.ite (.const [0]) hfilt_x).of_enc_eq fun q => by
        congr 1; by_cases h : q.1.1.1.2.getD q.1.2 0 = 0 <;>
          simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hvy : ComputableInPolyTime
        (fun q : MinorXY => if q.1.1.1.2.getD q.2 0 = 0 then [0]
          else (q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).toGraph.distinctVertices.filter
            fun v => decide ((q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).colorOf v =
              q.1.1.1.2.getD q.2 0 - 1)) eXY (encList encNat) :=
      (hby0.ite (.const [0]) hfilt_y).of_enc_eq fun q => by
        congr 1; by_cases h : q.1.1.1.2.getD q.2 0 = 0 <;>
          simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hbr_same : ComputableInPolyTime
        (fun q : MinorXY =>
          ((q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).toGraph.distinctVertices.filter
            fun v => decide ((q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).colorOf v =
              q.1.1.1.2.getD q.1.2 0 - 1)).map
            fun v => (v * q.1.1.1.1.2.1 + q.1.2, v * q.1.1.1.1.2.1 + q.2))
        eXY (encList (encPair encNat encNat)) := by
      have hr := hrb.comp (ComputableInPolyTime.fst eXY encNat)
      have hx := hxb.comp (ComputableInPolyTime.fst eXY encNat)
      have hy := hyb.comp (ComputableInPolyTime.fst eXY encNat)
      have hv : ComputableInPolyTime (fun w : MinorXY × ℕ => w.2) (encPair eXY encNat) encNat :=
        ComputableInPolyTime.snd _ _
      have hbody := (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hv hr)
        hx).prod (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hv hr) hy)
      exact ComputableInPolyTime.mapWith hbody .id' hfilt_x
    have hfe : ComputableInPolyTime
        (fun q : MinorXY => decide (q.1.1.1.2.getD q.1.2 0 ≠ 0) &&
          decide (q.1.1.1.2.getD q.2 0 ≠ 0) &&
          EncColoredGraph.memEdgeList q.1.1.1.1.1.2 (q.1.1.1.2.getD q.1.2 0 - 1)
            (q.1.1.1.2.getD q.2 0 - 1)) eXY encBool :=
      hand (hand hbx_ne0 hby_ne0)
        (EncColoredGraph.computableInPolyTime_memEdgeList_comp
          ((ComputableInPolyTime.snd _ _).comp (hF.comp hP)) hbxm1 hbym1)
    have hbr_adj : ComputableInPolyTime
        (fun q : MinorXY =>
          (if q.1.1.1.2.getD q.1.2 0 = 0 then [0]
            else (q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).toGraph.distinctVertices.filter
              fun v => decide ((q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).colorOf v =
                q.1.1.1.2.getD q.1.2 0 - 1)).flatMap fun v₁ =>
            ((if q.1.1.1.2.getD q.2 0 = 0 then [0]
              else (q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).toGraph.distinctVertices.filter
                fun v => decide ((q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).colorOf v =
                  q.1.1.1.2.getD q.2 0 - 1)).filter fun v₂ =>
              (q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).toGraph.adjBool v₁ v₂).map
              fun v₂ => (v₁ * q.1.1.1.1.2.1 + q.1.2, v₂ * q.1.1.1.1.2.1 + q.2))
        eXY (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput hvx ?_
      have hvy_f : ComputableInPolyTime
          (fun w : MinorXY × ℕ =>
            (if w.1.1.1.1.2.getD w.1.2 0 = 0 then [0]
              else (w.1.1.1.2.restrictToH w.1.1.1.1.1.1.1
                w.1.1.1.1.1.1.2).toGraph.distinctVertices.filter
                fun v => decide ((w.1.1.1.2.restrictToH w.1.1.1.1.1.1.1
                  w.1.1.1.1.1.1.2).colorOf v = w.1.1.1.1.2.getD w.1.2 0 - 1)).filter
              fun v₂ =>
                (w.1.1.1.2.restrictToH w.1.1.1.1.1.1.1 w.1.1.1.1.1.1.2).toGraph.adjBool w.2 v₂)
          (encPair eXY encNat) (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput (hvy.comp (ComputableInPolyTime.fst _ _)) ?_
        have hGg : ComputableInPolyTime
            (fun z : (MinorXY × ℕ) × ℕ =>
              (z.1.1.1.1.2.restrictToH z.1.1.1.1.1.1.1.1 z.1.1.1.1.1.1.1.2).toGraph)
            (encPair (encPair eXY encNat) encNat) encGraph :=
          EncColoredGraph.computableInPolyTime_toGraph.comp
            (hG'.comp (hP.comp ((ComputableInPolyTime.fst _ _).comp
              (ComputableInPolyTime.fst _ _))))
        have hv1 : ComputableInPolyTime (fun z : (MinorXY × ℕ) × ℕ => z.1.2)
            (encPair (encPair eXY encNat) encNat) encNat :=
          (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
        have hv2 : ComputableInPolyTime (fun z : (MinorXY × ℕ) × ℕ => z.2)
            (encPair (encPair eXY encNat) encNat) encNat := ComputableInPolyTime.snd _ _
        exact Cslib.Complexity.Graph.computableInPolyTime_adjBool.comp ((hGg.prod hv1).prod hv2)
      have hr := hrb.comp ((ComputableInPolyTime.fst eXY encNat).comp
        (ComputableInPolyTime.fst (encPair eXY encNat) encNat))
      have hx := hxb.comp ((ComputableInPolyTime.fst eXY encNat).comp
        (ComputableInPolyTime.fst (encPair eXY encNat) encNat))
      have hy := hyb.comp ((ComputableInPolyTime.fst eXY encNat).comp
        (ComputableInPolyTime.fst (encPair eXY encNat) encNat))
      have hv1 : ComputableInPolyTime (fun z : (MinorXY × ℕ) × ℕ => z.1.2)
          (encPair (encPair eXY encNat) encNat) encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hv2 : ComputableInPolyTime (fun z : (MinorXY × ℕ) × ℕ => z.2)
          (encPair (encPair eXY encNat) encNat) encNat := ComputableInPolyTime.snd _ _
      have hbody := (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hv1 hr)
        hx).prod (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hv2 hr) hy)
      exact ComputableInPolyTime.mapWith hbody .id' hvy_f
    have hbr_comp : ComputableInPolyTime
        (fun q : MinorXY =>
          (if q.1.1.1.2.getD q.1.2 0 = 0 then [0]
            else (q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).toGraph.distinctVertices.filter
              fun v => decide ((q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).colorOf v =
                q.1.1.1.2.getD q.1.2 0 - 1)).flatMap fun v₁ =>
            (if q.1.1.1.2.getD q.2 0 = 0 then [0]
              else (q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).toGraph.distinctVertices.filter
                fun v => decide ((q.1.1.2.restrictToH q.1.1.1.1.1.1 q.1.1.1.1.1.2).colorOf v =
                  q.1.1.1.2.getD q.2 0 - 1)).map
              fun v₂ => (v₁ * q.1.1.1.1.2.1 + q.1.2, v₂ * q.1.1.1.1.2.1 + q.2))
        eXY (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput hvx ?_
      have hr := hrb.comp ((ComputableInPolyTime.fst eXY encNat).comp
        (ComputableInPolyTime.fst (encPair eXY encNat) encNat))
      have hx := hxb.comp ((ComputableInPolyTime.fst eXY encNat).comp
        (ComputableInPolyTime.fst (encPair eXY encNat) encNat))
      have hy := hyb.comp ((ComputableInPolyTime.fst eXY encNat).comp
        (ComputableInPolyTime.fst (encPair eXY encNat) encNat))
      have hv1 : ComputableInPolyTime (fun z : (MinorXY × ℕ) × ℕ => z.1.2)
          (encPair (encPair eXY encNat) encNat) encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hv2 : ComputableInPolyTime (fun z : (MinorXY × ℕ) × ℕ => z.2)
          (encPair (encPair eXY encNat) encNat) encNat := ComputableInPolyTime.snd _ _
      have hbody := (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hv1 hr)
        hx).prod (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hv2 hr) hy)
      exact ComputableInPolyTime.mapWith hbody .id' (hvy.comp (ComputableInPolyTime.fst _ _))
    exact (hcond1.ite (hsame.ite hbr_same (hfe.ite hbr_adj hbr_comp)) (.const [])).of_enc_eq
      fun q => by
        congr 1
        by_cases h1 : (decide (q.1.2 < q.2) &&
            EncColoredGraph.memEdgeList q.1.1.1.1.2.2 q.1.2 q.2) = true
        · simp only [h1, ↓reduceIte]
          by_cases h2 : q.1.1.1.2.getD q.1.2 0 ≠ 0 ∧ q.1.1.1.2.getD q.2 0 ≠ 0 ∧
              q.1.1.1.2.getD q.1.2 0 = q.1.1.1.2.getD q.2 0
          · have hb2 : (decide (q.1.1.1.2.getD q.1.2 0 ≠ 0) &&
                decide (q.1.1.1.2.getD q.2 0 ≠ 0) &&
                decide (q.1.1.1.2.getD q.1.2 0 = q.1.1.1.2.getD q.2 0)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨h2.1, h2.2.1⟩, h2.2.2⟩
            rw [hb2]; simp only [iff_true_intro h2, ↓reduceIte]
          · have hb2 : (decide (q.1.1.1.2.getD q.1.2 0 ≠ 0) &&
                decide (q.1.1.1.2.getD q.2 0 ≠ 0) &&
                decide (q.1.1.1.2.getD q.1.2 0 = q.1.1.1.2.getD q.2 0)) = false := by
              rw [Bool.eq_false_iff]; intro ht
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
              exact h2 ⟨ht.1.1, ht.1.2, ht.2⟩
            simp only [hb2, h2, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : q.1.1.1.2.getD q.1.2 0 ≠ 0 ∧ q.1.1.1.2.getD q.2 0 ≠ 0 ∧
                EncColoredGraph.memEdgeList q.1.1.1.1.1.2 (q.1.1.1.2.getD q.1.2 0 - 1)
                  (q.1.1.1.2.getD q.2 0 - 1) = true
            · have hb3 : (decide (q.1.1.1.2.getD q.1.2 0 ≠ 0) &&
                  decide (q.1.1.1.2.getD q.2 0 ≠ 0) &&
                  EncColoredGraph.memEdgeList q.1.1.1.1.1.2 (q.1.1.1.2.getD q.1.2 0 - 1)
                    (q.1.1.1.2.getD q.2 0 - 1)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨h3.1, h3.2.1⟩, h3.2.2⟩
              rw [hb3]; simp only [iff_true_intro h3, ↓reduceIte]
            · have hb3 : (decide (q.1.1.1.2.getD q.1.2 0 ≠ 0) &&
                  decide (q.1.1.1.2.getD q.2 0 ≠ 0) &&
                  EncColoredGraph.memEdgeList q.1.1.1.1.1.2 (q.1.1.1.2.getD q.1.2 0 - 1)
                    (q.1.1.1.2.getD q.2 0 - 1)) = false := by
                rw [Bool.eq_false_iff]; intro ht
                simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
                exact h3 ⟨ht.1.1, ht.1.2, ht.2⟩
              simp only [hb3, h3, Bool.false_eq_true, ↓reduceIte]
        · have hf1 : (decide (q.1.2 < q.2) &&
              EncColoredGraph.memEdgeList q.1.1.1.1.2.2 q.1.2 q.2) = false :=
            Bool.eq_false_iff.mpr h1
          simp only [hf1, Bool.false_eq_true, ↓reduceIte]
  exact (encColoredGraph_mk_polyTime.comp (hcvs.prod hes)).of_enc_eq fun _ => rfl

end MinorModelGadget

end Papers.arxiv_2407_07051
