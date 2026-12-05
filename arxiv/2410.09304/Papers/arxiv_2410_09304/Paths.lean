module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, A. N. M Salman,
   Pritta Etriana Putri, "The Locating Rainbow Connection Number of the Edge Corona of a Graph
   with a Complete Graph", arXiv:2410.09304, https://arxiv.org/abs/2410.09304v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09304.BoundsAndTrees
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Locating Rainbow Connection Number of Edge Corona of Paths with Complete Graphs

Formalization of the path-graph results in Section 2.2 (Theorem 10) from Ariestha Widyastuty
Bustan, A. N. M. Salman, and Pritta Etriana Putri, *The Locating Rainbow Connection Number of the
Edge Corona of a Graph with a Complete Graph* (`arXiv:2410.09304v1`), under standard Lean axioms.

## Main declarations

* `rvc_pathGraph`: exact $\mathrm{rvc}(P_m)$ for $m \ge 2$.
* `rvcl_edgeCorona_pathGraph_three_completeGraph`: boundary case
  $\mathrm{rvcl}(P_3 \diamond K_n) = n + 2 = \max\{\mathrm{rvc}(P_3), n + 2\}$ for $n \ge 2$.
* `rvcl_edgeCorona_pathGraph_completeGraph` & `rvcl_edgeCorona_pathGraph_completeGraphFin`: exact
  value $\mathrm{rvcl}(P_m \diamond K_n) = \max\{\mathrm{rvc}(P_m), n + 2\}$ for $m \ge 2$,
  $n \ge 2$, and its `Fin n` specialization.

## Source correspondence

All references correspond to compiled `advance.tex`
(`arXiv:2410.09304v1`):
* Section 2.2, Theorem 10 (`\label{Theorempath}`, lines 206--212):
  `rvcl_edgeCorona_pathGraph_completeGraph`, `rvcl_edgeCorona_pathGraph_three_completeGraph`,
  `rvcl_edgeCorona_pathGraph_completeGraphFin`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2410_09304

section PathGraphBounds

private lemma walk_pathGraph_mem_support_of_le_of_le {m : ℕ} :
    ∀ {u w z : Fin m} (q : (pathGraph m).Walk u w), u.1 ≤ z.1 → z.1 ≤ w.1 → z ∈ q.support
  | u, _, z, .nil, huz, hzw => by
    have hzu : z = u := Fin.ext (by omega)
    subst hzu; exact Walk.start_mem_support _
  | a, _, z, .cons hab q', huz, hzw => by
    have hadj := pathGraph_adj.mp hab
    by_cases hza : z.1 = a.1
    · have h_eq : z = a := Fin.ext hza
      subst h_eq; exact Walk.start_mem_support _
    · exact List.mem_cons_of_mem _ (walk_pathGraph_mem_support_of_le_of_le q' (by omega) hzw)

/-- Exact rainbow vertex connection number of `pathGraph m` for `m ≥ 2`. -/
theorem rvc_pathGraph {m : ℕ} (hm : 2 ≤ m) :
    rvc (pathGraph m) = if m = 2 then 1 else m - 2 := by
  classical
  by_cases hm2 : m = 2
  · subst hm2; simp only [↓reduceIte, pathGraph_two_eq_top, rvc_top]
  · simp only [hm2, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · let c : Fin m → Fin (m - 2) := fun i ↦
        if h0 : i.1 = 0 then ⟨0, by omega⟩
        else if hm1 : i.1 = m - 1 then ⟨0, by omega⟩
        else ⟨i.1 - 1, by omega⟩
      have hc_mid : ∀ u : Fin m, 1 ≤ u.1 → u.1 ≤ m - 2 → (c u).1 = u.1 - 1 := by
        intro u hu1 hu2
        dsimp only [c]
        split_ifs <;> [omega; omega; rfl]
      refine rvc_le_of_hasRainbowVertexColoring ⟨by omega, c, fun u v ↦ ?_⟩
      obtain ⟨p, hp⟩ := (connected_pathGraph.mpr (by omega)).exists_isPath u v
      refine ⟨p, hp, Walk.IsPath.isRainbowVertexWalk_of_injOn hp fun z₁ hz₁ z₂ hz₂ hcol ↦ ?_⟩
      have hmid : ∀ z ∈ p.internalVertices, 1 ≤ z.1 ∧ z.1 ≤ m - 2 := fun z hz ↦ by
        obtain ⟨a, ha, b, hb, hab⟩ := isNonLeaf_of_mem_internalVertices hp hz
        have hza : z.1 + 1 = a.1 ∨ a.1 + 1 = z.1 := pathGraph_adj.mp ha
        have hzb : z.1 + 1 = b.1 ∨ b.1 + 1 = z.1 := pathGraph_adj.mp hb
        refine ⟨by by_contra h0; exact hab (Fin.ext (by omega)),
          by by_contra hm1; exact hab (Fin.ext (by omega))⟩
      obtain ⟨hz1_lo, hz1_hi⟩ := hmid z₁ hz₁
      obtain ⟨hz2_lo, hz2_hi⟩ := hmid z₂ hz₂
      have h1 := hc_mid z₁ hz1_lo hz1_hi
      have h2 := hc_mid z₂ hz2_lo hz2_hi
      have hval : (c z₁).1 = (c z₂).1 := congrArg Fin.val hcol
      exact Fin.ext (by omega)
    · let f : Fin (m - 2) → {v : Fin m | (pathGraph m).IsCutVertex v} := fun j ↦
        ⟨⟨j.1 + 1, by omega⟩, isCutVertex_iff_exists_forall_walk_mem_support.mpr
          ⟨⟨j.1, by omega⟩, ⟨j.1 + 2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff],
            (connected_pathGraph.mpr (by omega)) _ _,
            fun q ↦ walk_pathGraph_mem_support_of_le_of_le q (by simp) (by simp)⟩⟩
      have hf : Function.Injective f := fun a b h ↦ Fin.ext (by
        have hval := congrArg (fun x ↦ x.1.1) h
        dsimp only [f] at hval; omega)
      exact (Fintype.card_fin (m - 2)).symm.trans_le
        ((Fintype.card_le_of_injective f hf).trans
          (fintypeCard_cutVertices_le_rvc (connected_pathGraph.mpr (by omega))))

private def pathEdgeLeft {m : ℕ} (e : (pathGraph m).edgeSet) : ℕ :=
  Sym2.lift ⟨fun a b : Fin m ↦ min a.1 b.1, fun _ _ ↦ Nat.min_comm _ _⟩ e.1

private def mkPathEdge (m i : ℕ) (hi : i + 1 < m) : (pathGraph m).edgeSet :=
  ⟨s(⟨i, by omega⟩, ⟨i + 1, hi⟩),
    (pathGraph m).mem_edgeSet.mpr (pathGraph_adj.mpr (Or.inl rfl))⟩

@[simp] private lemma pathEdgeLeft_mkPathEdge {m i : ℕ} (hi : i + 1 < m) :
    pathEdgeLeft (mkPathEdge m i hi) = i := by
  simp [pathEdgeLeft, mkPathEdge]

private lemma pathEdgeLeft_add_one_lt {m : ℕ} (e : (pathGraph m).edgeSet) :
    pathEdgeLeft e + 1 < m := by
  rcases e with ⟨s, he⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hadj := pathGraph_adj.mp ((pathGraph m).mem_edgeSet.mp he)
    simp only [pathEdgeLeft, Sym2.lift_mk]; omega

private lemma mem_pathEdge_iff {m : ℕ} (e : (pathGraph m).edgeSet) (u : Fin m) :
    u ∈ e.1 ↔ u.1 = pathEdgeLeft e ∨ u.1 = pathEdgeLeft e + 1 := by
  rcases e with ⟨s, he⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hadj := pathGraph_adj.mp ((pathGraph m).mem_edgeSet.mp he)
    simp only [pathEdgeLeft, Sym2.lift_mk, Sym2.mem_iff, Fin.ext_iff]; omega

private lemma pathEdge_eq_mkPathEdge {m : ℕ} (e : (pathGraph m).edgeSet) :
    e = mkPathEdge m (pathEdgeLeft e) (pathEdgeLeft_add_one_lt e) := by
  ext u
  rw [mem_pathEdge_iff]
  simp only [mkPathEdge, Sym2.mem_iff, Fin.ext_iff]

private lemma pathEdgeLeft_injective {m : ℕ} :
    Function.Injective (pathEdgeLeft (m := m)) := fun e₁ e₂ h ↦ by
  rw [pathEdge_eq_mkPathEdge e₁, pathEdge_eq_mkPathEdge e₂]
  simp only [h]

/-- Exact locating rainbow connection number of `edgeCorona (pathGraph 3) (completeGraph W)` for
`2 ≤ Fintype.card W`. -/
theorem rvcl_edgeCorona_pathGraph_three_completeGraph {W : Type*} [Fintype W]
    (hn : 2 ≤ Fintype.card W) :
    rvcl (edgeCorona (pathGraph 3) (completeGraph W)) = Fintype.card W + 2 := by
  classical
  let n := Fintype.card W
  have hn2 : 2 ≤ n := hn
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by omega)
  have hlb := (rvcl_edgeCorona_isTree_completeGraph_bounds hT
    (by simp : 2 ≤ Fintype.card (Fin 3)) hn).1
  have h32 : (3 : ℕ) ≠ 2 := by decide
  rw [rvc_pathGraph (by omega)] at hlb
  simp only [h32, ↓reduceIte] at hlb
  have hge : n + 2 ≤ rvcl (edgeCorona (pathGraph 3) (completeGraph W)) := by
    have hcard : Fintype.card W = n := rfl
    omega
  refine le_antisymm ?_ hge
  let G := edgeCorona (pathGraph 3) (completeGraph W)
  let e₀ := mkPathEdge 3 0 (by omega)
  let e₁ := mkPathEdge 3 1 (by omega)
  have he_cases : ∀ e : (pathGraph 3).edgeSet, e = e₀ ∨ e = e₁ := fun e ↦ by
    have hlt := pathEdgeLeft_add_one_lt e
    rcases Nat.eq_zero_or_pos (pathEdgeLeft e) with h0 | h1
    · exact Or.inl (pathEdgeLeft_injective (h0.trans (pathEdgeLeft_mkPathEdge _).symm))
    · exact Or.inr (pathEdgeLeft_injective ((by omega : pathEdgeLeft e = 1).trans
        (pathEdgeLeft_mkPathEdge _).symm))
  let idxW : W ≃ Fin n := Fintype.equivFin W
  let c : Fin 3 ⊕ ((pathGraph 3).edgeSet × W) → Fin (n + 2) := fun x ↦ match x with
    | .inl _ => ⟨0, by omega⟩
    | .inr (e, w) => if pathEdgeLeft e = 0 then ⟨(idxW w).1 + 1, by omega⟩
        else if (idxW w).1 + 1 = n then ⟨n + 1, by omega⟩
        else ⟨(idxW w).1 + 1, by omega⟩
  have hc_inl_val : ∀ u : Fin 3, (c (.inl u)).1 = 0 := fun _ ↦ rfl
  have hc_inr_val : ∀ (e : (pathGraph 3).edgeSet) (w : W), (c (.inr (e, w))).1 =
      if pathEdgeLeft e = 0 then (idxW w).1 + 1
      else if (idxW w).1 + 1 = n then n + 1
      else (idxW w).1 + 1 := by
    intro e w; dsimp only [c]; split_ifs <;> rfl
  have hadj_mid : ∀ x : Fin 3 ⊕ ((pathGraph 3).edgeSet × W),
      x = .inl 1 ∨ G.Adj x (.inl 1) := by
    rintro (u | ⟨e, w⟩)
    · fin_cases u
      · exact Or.inr (edgeCorona_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inl rfl)))
      · exact Or.inl rfl
      · exact Or.inr (edgeCorona_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inr rfl)))
    · exact Or.inr (edgeCorona_adj_inr_inl.mpr ((mem_pathEdge_iff e 1).mpr (by
        have := pathEdgeLeft_add_one_lt e; omega)))
  let x₀ : Fin 3 ⊕ ((pathGraph 3).edgeSet × W) := .inr (e₀, idxW.symm ⟨n - 1, by omega⟩)
  let x₁ : Fin 3 ⊕ ((pathGraph 3).edgeSet × W) := .inr (e₁, idxW.symm ⟨n - 1, by omega⟩)
  have hx0_col : c ⁻¹' {⟨n, by omega⟩} = {x₀} := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hval : (c z).1 = n := congrArg Fin.val hz
      rcases z with u | ⟨e, w⟩
      · rw [hc_inl_val u] at hval; omega
      · rw [hc_inr_val] at hval
        rcases he_cases e with rfl | rfl
        · rw [pathEdgeLeft_mkPathEdge] at hval
          simp only [↓reduceIte] at hval
          have hw : idxW w = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact congrArg (fun a ↦ Sum.inr (e₀, a)) ((Equiv.eq_symm_apply idxW).mpr hw)
        · rw [pathEdgeLeft_mkPathEdge] at hval
          simp only [one_ne_zero, ↓reduceIte] at hval
          split_ifs at hval <;> omega
    · rintro rfl
      apply Fin.ext
      rw [hc_inr_val]; dsimp only [x₀, e₀]
      rw [pathEdgeLeft_mkPathEdge, Equiv.apply_symm_apply]
      simp only [↓reduceIte]; omega
  have hx1_col : c ⁻¹' {⟨n + 1, by omega⟩} = {x₁} := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hval : (c z).1 = n + 1 := congrArg Fin.val hz
      rcases z with u | ⟨e, w⟩
      · rw [hc_inl_val u] at hval; omega
      · rw [hc_inr_val] at hval
        rcases he_cases e with rfl | rfl
        · rw [pathEdgeLeft_mkPathEdge] at hval
          simp only [↓reduceIte] at hval; omega
        · rw [pathEdgeLeft_mkPathEdge] at hval
          simp only [one_ne_zero, ↓reduceIte] at hval
          split_ifs at hval with hw_top
          · have hw : idxW w = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            exact congrArg (fun a ↦ Sum.inr (e₁, a)) ((Equiv.eq_symm_apply idxW).mpr hw)
          · omega
    · rintro rfl
      apply Fin.ext
      rw [hc_inr_val]; dsimp only [x₁, e₁]
      rw [pathEdgeLeft_mkPathEdge, Equiv.apply_symm_apply]
      simp only [one_ne_zero, ↓reduceIte]
      split_ifs <;> omega
  let inA : Fin 3 ⊕ ((pathGraph 3).edgeSet × W) → Prop := fun z ↦
    z = .inl 0 ∨ ∃ w, z = .inr (e₀, w)
  let inB : Fin 3 ⊕ ((pathGraph 3).edgeSet × W) → Prop := fun z ↦
    z = .inl 2 ∨ ∃ w, z = .inr (e₁, w)
  have hx0_dist_B : ∀ z, inB z → G.edist z x₀ = 2 := by
    intro z hz
    have hne : z ≠ x₀ := by
      rcases hz with rfl | ⟨_, rfl⟩ <;> intro h <;>
        exact absurd (congrArg (Sum.elim (fun _ ↦ 3) (fun p ↦ pathEdgeLeft p.1)) h)
          (by simp [x₀, e₀, e₁])
    have hnadj : ¬ G.Adj z x₀ := by
      rcases hz with rfl | ⟨_, rfl⟩
      · simp [G, x₀, e₀, mem_pathEdge_iff]
      · intro hadj
        have h := congrArg pathEdgeLeft (edgeCorona_adj_inr_inr.mp hadj).1
        simp [e₀, e₁] at h
    have hge2 : (2 : ℕ∞) ≤ G.edist z x₀ := Order.add_one_le_of_lt (lt_of_le_of_ne
      (Order.one_le_iff_ne_zero.mpr (edist_eq_zero_iff.not.mpr hne))
      (Ne.symm (edist_eq_one_iff_adj.not.mpr hnadj)))
    have hle2 : G.edist z x₀ ≤ 2 := by
      have hz1 : G.edist z (.inl 1) ≤ 1 := match hadj_mid z with
        | Or.inl h => by rcases hz with rfl | ⟨_, rfl⟩ <;> cases h
        | Or.inr hadj => (edist_eq_one_iff_adj.mpr hadj).le
      have h1x : G.edist (.inl 1) x₀ ≤ 1 := (edist_eq_one_iff_adj.mpr
        (edgeCorona_adj_inl_inr.mpr ((mem_pathEdge_iff e₀ 1).mpr (Or.inr (by simp [e₀]))))).le
      exact G.edist_triangle.trans (add_le_add hz1 h1x)
    exact le_antisymm hle2 hge2
  have hx1_dist_A : ∀ z, inA z → G.edist z x₁ = 2 := by
    intro z hz
    have hne : z ≠ x₁ := by
      rcases hz with rfl | ⟨_, rfl⟩ <;> intro h <;>
        exact absurd (congrArg (Sum.elim (fun _ ↦ 3) (fun p ↦ pathEdgeLeft p.1)) h)
          (by simp [x₁, e₀, e₁])
    have hnadj : ¬ G.Adj z x₁ := by
      rcases hz with rfl | ⟨_, rfl⟩
      · simp [G, x₁, e₁, mem_pathEdge_iff]
      · intro hadj
        have h := congrArg pathEdgeLeft (edgeCorona_adj_inr_inr.mp hadj).1
        simp [e₀, e₁] at h
    have hge2 : (2 : ℕ∞) ≤ G.edist z x₁ := Order.add_one_le_of_lt (lt_of_le_of_ne
      (Order.one_le_iff_ne_zero.mpr (edist_eq_zero_iff.not.mpr hne))
      (Ne.symm (edist_eq_one_iff_adj.not.mpr hnadj)))
    have hle2 : G.edist z x₁ ≤ 2 := by
      have hz1 : G.edist z (.inl 1) ≤ 1 := match hadj_mid z with
        | Or.inl h => by rcases hz with rfl | ⟨_, rfl⟩ <;> cases h
        | Or.inr hadj => (edist_eq_one_iff_adj.mpr hadj).le
      have h1x : G.edist (.inl 1) x₁ ≤ 1 := (edist_eq_one_iff_adj.mpr
        (edgeCorona_adj_inl_inr.mpr ((mem_pathEdge_iff e₁ 1).mpr (Or.inl (by simp [e₁]))))).le
      exact G.edist_triangle.trans (add_le_add hz1 h1x)
    exact le_antisymm hle2 hge2
  have hx0_le_A : ∀ z, inA z → G.edist z x₀ ≤ 1 := by
    rintro z (rfl | ⟨w, rfl⟩)
    · exact (edist_eq_one_iff_adj.mpr
        (edgeCorona_adj_inl_inr.mpr ((mem_pathEdge_iff e₀ 0).mpr (Or.inl (by simp [e₀]))))).le
    · by_cases hw : w = idxW.symm ⟨n - 1, by omega⟩
      · subst hw; simp [x₀]
      · have hadj : G.Adj (.inr (e₀, w)) x₀ :=
          edgeCorona_adj_inr_inr (H := completeGraph W) |>.mpr ⟨rfl, hw⟩
        exact (edist_eq_one_iff_adj.mpr hadj).le
  have hx1_le_B : ∀ z, inB z → G.edist z x₁ ≤ 1 := by
    rintro z (rfl | ⟨w, rfl⟩)
    · exact (edist_eq_one_iff_adj.mpr
        (edgeCorona_adj_inl_inr.mpr ((mem_pathEdge_iff e₁ 2).mpr (Or.inr (by simp [e₁]))))).le
    · by_cases hw : w = idxW.symm ⟨n - 1, by omega⟩
      · subst hw; simp [x₁]
      · have hadj : G.Adj (.inr (e₁, w)) x₁ :=
          edgeCorona_adj_inr_inr (H := completeGraph W) |>.mpr ⟨rfl, hw⟩
        exact (edist_eq_one_iff_adj.mpr hadj).le
  refine rvcl_le_of_hasLocatingRainbowColoring ⟨by omega, c,
    isRainbowVertexColoring_iff_exists_walk.mpr fun x y ↦ ?_, fun x y hcode ↦ ?_⟩
  · rcases hadj_mid x with rfl | hx <;> rcases hadj_mid y with rfl | hy
    · exact ⟨Walk.nil, isRainbowVertexWalk_nil c⟩
    · exact ⟨hy.symm.toWalk, isRainbowVertexWalk_toWalk hy.symm c⟩
    · exact ⟨hx.toWalk, isRainbowVertexWalk_toWalk hx c⟩
    · exact ⟨Walk.cons hx (Walk.cons hy.symm Walk.nil),
        isRainbowVertexWalk_cons_cons_nil hx hy.symm c⟩
  · have hcol : c x = c y := eq_color_of_rainbowCode_eq hcode
    have hd0 : G.edist x x₀ = G.edist y x₀ := by
      have h := congrFun hcode ⟨n, by omega⟩
      simpa only [rainbowCode_apply, colorEDist_def, hx0_col, iInf_singleton] using h
    have hd1 : G.edist x x₁ = G.edist y x₁ := by
      have h := congrFun hcode ⟨n + 1, by omega⟩
      simpa only [rainbowCode_apply, colorEDist_def, hx1_col, iInf_singleton] using h
    have hpart : ∀ z, z = .inl 1 ∨ inA z ∨ inB z := by
      rintro (u | ⟨e, w⟩)
      · fin_cases u
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases he_cases e with rfl | rfl
        · exact Or.inr (Or.inl (Or.inr ⟨w, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨w, rfl⟩))
    have hinjA : ∀ {a b}, inA a → inA b → c a = c b → a = b := by
      rintro a b (rfl | ⟨w₁, rfl⟩) (rfl | ⟨w₂, rfl⟩) hab
      · rfl
      · have hv := congrArg Fin.val hab; rw [hc_inl_val 0, hc_inr_val] at hv
        rw [pathEdgeLeft_mkPathEdge] at hv; simp only [↓reduceIte] at hv; omega
      · have hv := congrArg Fin.val hab; rw [hc_inl_val 0, hc_inr_val] at hv
        rw [pathEdgeLeft_mkPathEdge] at hv; simp only [↓reduceIte] at hv; omega
      · have hv := congrArg Fin.val hab; rw [hc_inr_val, hc_inr_val] at hv
        rw [pathEdgeLeft_mkPathEdge] at hv; simp only [↓reduceIte] at hv
        exact congrArg (fun w ↦ Sum.inr (e₀, w)) (idxW.injective (Fin.ext (by omega)))
    have hinjB : ∀ {a b}, inB a → inB b → c a = c b → a = b := by
      rintro a b (rfl | ⟨w₁, rfl⟩) (rfl | ⟨w₂, rfl⟩) hab
      · rfl
      · have hv := congrArg Fin.val hab; rw [hc_inl_val 2, hc_inr_val] at hv
        rw [pathEdgeLeft_mkPathEdge] at hv; simp only [one_ne_zero, ↓reduceIte] at hv
        split_ifs at hv
      · have hv := congrArg Fin.val hab; rw [hc_inl_val 2, hc_inr_val] at hv
        rw [pathEdgeLeft_mkPathEdge] at hv; simp only [one_ne_zero, ↓reduceIte] at hv
        split_ifs at hv
      · have hv := congrArg Fin.val hab; rw [hc_inr_val, hc_inr_val] at hv
        rw [pathEdgeLeft_mkPathEdge] at hv; simp only [one_ne_zero, ↓reduceIte] at hv
        split_ifs at hv <;> exact congrArg (fun w ↦ Sum.inr (e₁, w))
          (idxW.injective (Fin.ext (by omega)))
    rcases hpart x with rfl | hxA | hxB <;> rcases hpart y with hy1 | hyA | hyB
    · exact hy1.symm
    · have h2 := hx1_dist_A y hyA
      have h1 : G.edist (.inl 1) x₁ = 1 :=
        edist_eq_one_iff_adj.mpr (edgeCorona_adj_inl_inr.mpr
          ((mem_pathEdge_iff e₁ 1).mpr (Or.inl (by simp [e₁]))))
      rw [← hd1, h1] at h2; norm_num at h2
    · have h2 := hx0_dist_B y hyB
      have h1 : G.edist (.inl 1) x₀ = 1 :=
        edist_eq_one_iff_adj.mpr (edgeCorona_adj_inl_inr.mpr
          ((mem_pathEdge_iff e₀ 1).mpr (Or.inr (by simp [e₀]))))
      rw [← hd0, h1] at h2; norm_num at h2
    · have h2 := hx1_dist_A x hxA
      have h1 : G.edist (.inl 1) x₁ = 1 :=
        edist_eq_one_iff_adj.mpr (edgeCorona_adj_inl_inr.mpr
          ((mem_pathEdge_iff e₁ 1).mpr (Or.inl (by simp [e₁]))))
      rw [hy1, h1] at hd1; rw [hd1] at h2; norm_num at h2
    · exact hinjA hxA hyA hcol
    · have h2 := hx0_dist_B y hyB; have h1 := hx0_le_A x hxA
      rw [hd0, h2] at h1; norm_num at h1
    · have h2 := hx0_dist_B x hxB
      have h1 : G.edist (.inl 1) x₀ = 1 :=
        edist_eq_one_iff_adj.mpr (edgeCorona_adj_inl_inr.mpr
          ((mem_pathEdge_iff e₀ 1).mpr (Or.inr (by simp [e₀]))))
      rw [hy1, h1] at hd0; rw [hd0] at h2; norm_num at h2
    · have h2 := hx0_dist_B x hxB; have h1 := hx0_le_A y hyA
      rw [← hd0, h2] at h1; norm_num at h1
    · exact hinjB hxB hyB hcol

/-- For `m ≥ 2` and a finite complete graph on `W` of order `n = Fintype.card W ≥ 2`,
`rvcl (edgeCorona (pathGraph m) (completeGraph W)) = max (rvc (pathGraph m)) (Fintype.card W + 2)`.
-/
theorem rvcl_edgeCorona_pathGraph_completeGraph {W : Type*} [Fintype W] {m : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ Fintype.card W) :
    rvcl (edgeCorona (pathGraph m) (completeGraph W)) =
      max (rvc (pathGraph m)) (Fintype.card W + 2) := by
  classical
  have hT : (pathGraph m).IsTree := isTree_pathGraph.mpr (by omega)
  refine le_antisymm ?_
    (rvcl_edgeCorona_isTree_completeGraph_bounds hT (by simpa : 2 ≤ Fintype.card (Fin m)) hn).1
  by_cases hm2 : m = 2
  · subst hm2
    have hiso := edgeCoronaCompleteOfCardTwoIso (W := W)
      (connected_pathGraph.mpr (by decide : (2 : ℕ) ≠ 0)) (by simp)
    rw [Iso.rvcl_eq hiso, rvcl_top, Fintype.card_fin, rvc_pathGraph (by omega)]
    simp only [↓reduceIte]
    omega
  · by_cases hm3 : m = 3
    · subst hm3
      have h32 : (3 : ℕ) ≠ 2 := by decide
      rw [rvcl_edgeCorona_pathGraph_three_completeGraph hn, rvc_pathGraph (by omega)]
      simp only [h32, ↓reduceIte]
      omega
    · have hm4 : 4 ≤ m := by omega
      let n := Fintype.card W
      have hn2 : 2 ≤ n := hn
      let K := max (m - 2) (n + 2)
      have hKm : m - 2 ≤ K := le_max_left _ _
      have hKn : n + 2 ≤ K := le_max_right _ _
      have hK_eq : max (rvc (pathGraph m)) (n + 2) = K := by
        rw [rvc_pathGraph hm]
        simp only [hm2, ↓reduceIte]
        rfl
      rw [hK_eq]
      let G := edgeCorona (pathGraph m) (completeGraph W)
      let idxW : W ≃ Fin n := Fintype.equivFin W
      let c : Fin m ⊕ ((pathGraph m).edgeSet × W) → Fin K := fun x ↦ match x with
        | .inl u => if h0 : u.1 = 0 then ⟨0, by omega⟩
            else if hm1 : u.1 = m - 1 then ⟨m - 3, by omega⟩
            else ⟨u.1 - 1, by have := u.2; omega⟩
        | .inr (e, w) => if pathEdgeLeft e = 0 then ⟨(idxW w).1 + 1, by omega⟩
            else ⟨(pathEdgeLeft e + (idxW w).1) % K, Nat.mod_lt _ (by omega)⟩
      have hc_inl_val : ∀ u : Fin m, (c (.inl u)).1 =
          if u.1 = 0 then 0 else if u.1 = m - 1 then m - 3 else u.1 - 1 := by
        intro u; dsimp only [c]; split_ifs <;> rfl
      have hc_inr_val : ∀ (e : (pathGraph m).edgeSet) (w : W), (c (.inr (e, w))).1 =
          if pathEdgeLeft e = 0 then (idxW w).1 + 1
          else (pathEdgeLeft e + (idxW w).1) % K := by
        intro e w; dsimp only [c]; split_ifs <;> rfl
      have hc_mid : ∀ u : Fin m, 1 ≤ u.1 → u.1 ≤ m - 2 → (c (.inl u)).1 = u.1 - 1 := by
        intro u h1 h2
        rw [hc_inl_val]
        split_ifs <;> omega
      refine rvcl_le_of_hasLocatingRainbowColoring ⟨by omega, c, fun x y ↦ ?_, fun x y hcode ↦ ?_⟩
      · obtain ⟨p, hp, hlen | hcut⟩ :=
          exists_edgeCorona_isPath_cutVertices_or_length_le_two_of_isTree hT (completeGraph W) x y
        · exact ⟨p, hp, isRainbowVertexWalk_of_length_le_two hlen c⟩
        · refine ⟨p, hp, Walk.IsPath.isRainbowVertexWalk_of_injOn hp fun z₁ hz₁ z₂ hz₂ hcol ↦ ?_⟩
          have hmid : ∀ z ∈ p.internalVertices,
              ∃ u : Fin m, z = .inl u ∧ 1 ≤ u.1 ∧ u.1 ≤ m - 2 := fun z hz ↦ by
            obtain ⟨u, rfl, hcu⟩ := hcut z hz
            obtain ⟨a, ha, b, hb, hab⟩ := isNonLeaf_of_isCutVertex hcu
            have hza := pathGraph_adj.mp ha; have hzb := pathGraph_adj.mp hb
            exact ⟨u, rfl, by by_contra h0; exact hab (Fin.ext (by omega)),
              by by_contra hm1; exact hab (Fin.ext (by omega))⟩
          obtain ⟨u₁, rfl, h1a, h1b⟩ := hmid z₁ hz₁
          obtain ⟨u₂, rfl, h2a, h2b⟩ := hmid z₂ hz₂
          have hv1 := hc_mid u₁ h1a h1b
          have hv2 := hc_mid u₂ h2a h2b
          have hval := congrArg Fin.val hcol
          exact congrArg Sum.inl (Fin.ext (by omega))
      · change rainbowCode G c x = rainbowCode G c y at hcode
        have hcol : (c x).1 = (c y).1 := congrArg Fin.val (eq_color_of_rainbowCode_eq hcode)
        have hle1_iff : ∀ (z : Fin m ⊕ ((pathGraph m).edgeSet × W)) (col : Fin K),
            rainbowCode G c z col ≤ 1 ↔ ∃ v, c v = col ∧ (v = z ∨ G.Adj z v) := by
          intro z col
          refine ⟨fun h ↦ ?_, fun ⟨v, hv, hzv⟩ ↦ (colorEDist_le_edist_of_eq hv).trans ?_⟩
          · by_contra! hall
            have h2 : (2 : ℕ∞) ≤ rainbowCode G c z col := le_colorEDist_iff.mpr fun v hv ↦ by
              rcases hall v hv with ⟨hne, hnadj⟩
              exact Order.add_one_le_of_lt (lt_of_le_of_ne
                (Order.one_le_iff_ne_zero.mpr (edist_eq_zero_iff.not.mpr (Ne.symm hne)))
                (Ne.symm (edist_eq_one_iff_adj.not.mpr hnadj)))
            exact not_le_of_gt (by decide : (1 : ℕ∞) < 2) (h2.trans h)
          · rcases hzv with rfl | hadj
            · simp
            · exact (edist_eq_one_iff_adj.mpr hadj).le
        let N₁ : Fin m ⊕ ((pathGraph m).edgeSet × W) → Finset (Fin K) := fun z ↦
          Finset.univ.filter fun col ↦ ∃ v, c v = col ∧ (v = z ∨ G.Adj z v)
        have hN1 : N₁ x = N₁ y := by
          ext col
          simp only [N₁, Finset.mem_filter, Finset.mem_univ, true_and, ← hle1_iff, hcode]
        have hmod_cancel : ∀ {a s₁ s₂ : ℕ}, s₁ < K → s₂ < K →
            (a + s₁) % K = (a + s₂) % K → s₁ = s₂ := by
          intro a s₁ s₂ hs₁ hs₂ hmod
          have h1 := Nat.div_add_mod (a + s₁) K
          have h2 := Nat.div_add_mod (a + s₂) K
          rcases lt_trichotomy ((a + s₁) / K) ((a + s₂) / K) with hlt | heq | hgt
          · have : K * ((a + s₁) / K + 1) ≤ K * ((a + s₂) / K) := Nat.mul_le_mul_left K hlt
            nlinarith
          · rw [heq] at h1; omega
          · have : K * ((a + s₂) / K + 1) ≤ K * ((a + s₁) / K) := Nat.mul_le_mul_left K hgt
            nlinarith
        let cyc : ℕ → ℕ → Finset (Fin K) := fun a L ↦
          (Finset.range L).image fun s ↦ ⟨(a + s) % K, Nat.mod_lt _ (by omega)⟩
        have hcyc_card : ∀ a L : ℕ, L ≤ K → (cyc a L).card = L := fun a L hLK ↦ by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.coe_range, Set.mem_Iio] at hs₁ hs₂
          exact hmod_cancel (by omega) (by omega) (Fin.ext_iff.mp heq)
        have hcyc_eq : ∀ {a b : ℕ}, cyc a (n + 1) = cyc b (n + 1) → a % K = b % K := by
          intro a b hab
          have hx_mem : (⟨(a + n) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) ∈ cyc b (n + 1) := by
            rw [← hab]; exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
          obtain ⟨t, ht_rng, ht_eq⟩ := Finset.mem_image.mp hx_mem
          rw [Finset.mem_range] at ht_rng
          have hbt : (b + t) % K = (a + n) % K := Fin.ext_iff.mp ht_eq
          by_cases htn : t < n
          · have hx1_mem :
                (⟨(b + (t + 1)) % K, Nat.mod_lt _ (by omega)⟩ : Fin K) ∈ cyc a (n + 1) := by
              rw [hab]; exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), rfl⟩
            obtain ⟨s, hs_rng, hs_eq⟩ := Finset.mem_image.mp hx1_mem
            rw [Finset.mem_range] at hs_rng
            have hstep1 : (b + (t + 1)) % K = (a + (n + 1)) % K := by
              rw [← Nat.add_assoc, Nat.add_mod (b + t) 1 K, hbt, ← Nat.add_mod (a + n) 1 K,
                Nat.add_assoc]
            have hcontr : s = n + 1 :=
              hmod_cancel (by omega) (by omega) ((Fin.ext_iff.mp hs_eq).trans hstep1)
            omega
          · have hteq : t = n := by omega
            subst hteq
            have hmod_ab : (n + a % K) % K = (n + b % K) % K := by
              have h0 := hbt.symm
              rw [Nat.add_mod a n K, Nat.add_mod b n K,
                Nat.mod_eq_of_lt (by omega : n < K)] at h0
              rw [Nat.add_comm n (a % K), Nat.add_comm n (b % K)]
              exact h0
            exact hmod_cancel (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega)) hmod_ab
        have hN1_mid : ∀ u : Fin m, 2 ≤ u.1 → u.1 ≤ m - 2 →
            cyc (u.1 - 2) (n + 2) ⊆ N₁ (.inl u) := by
          intro u hu2 hu_hi col hcol_mem
          obtain ⟨s, hs_rng, rfl⟩ := Finset.mem_image.mp hcol_mem
          rw [Finset.mem_range] at hs_rng
          simp only [N₁, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hs0 : s = 0
          · subst hs0
            refine ⟨.inl ⟨u.1 - 1, by omega⟩, Fin.ext ?_,
              Or.inr (edgeCorona_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inr (by dsimp; omega))))⟩
            rw [hc_inl_val]; dsimp only
            split_ifs
            · omega
            · omega
            · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
          · by_cases hs_top : s = n + 1
            · subst hs_top
              let e := mkPathEdge m u.1 (by omega)
              refine ⟨.inr (e, idxW.symm ⟨n - 1, by omega⟩), Fin.ext ?_,
                Or.inr (edgeCorona_adj_inl_inr.mpr ((mem_pathEdge_iff e u).mpr (Or.inl (by
                  simp [e]))))⟩
              rw [hc_inr_val]; dsimp only [e]
              rw [pathEdgeLeft_mkPathEdge, Equiv.apply_symm_apply]
              split_ifs
              · omega
              · dsimp only; congr 1; omega
            · let e := mkPathEdge m (u.1 - 1) (by omega)
              refine ⟨.inr (e, idxW.symm ⟨s - 1, by omega⟩), Fin.ext ?_,
                Or.inr (edgeCorona_adj_inl_inr.mpr ((mem_pathEdge_iff e u).mpr (Or.inr (by
                  simp [e]; omega))))⟩
              rw [hc_inr_val]; dsimp only [e]
              rw [pathEdgeLeft_mkPathEdge, Equiv.apply_symm_apply]
              split_ifs
              · omega
              · dsimp only; congr 1; omega
        have hN1_low : ∀ u : Fin m, u.1 ≤ 1 → N₁ (.inl u) = cyc 0 (n + 1) := by
          intro u hu1
          ext col
          simp only [N₁, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, rfl, rfl | hadj⟩
            · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
              rw [hc_inl_val]; dsimp only
              rw [Nat.add_zero, Nat.zero_mod]
              split_ifs <;> omega
            · rcases v with v' | ⟨e', w'⟩
              · have := pathGraph_adj.mp (edgeCorona_adj_inl_inl.mp hadj)
                refine Finset.mem_image.mpr
                  ⟨(c (.inl v')).1, Finset.mem_range.mpr ?_, Fin.ext ?_⟩
                · rw [hc_inl_val]; split_ifs <;> omega
                · simp only [Nat.zero_add, Nat.mod_eq_of_lt (c (.inl v')).2]
              · have := (mem_pathEdge_iff e' u).mp (edgeCorona_adj_inl_inr.mp hadj)
                have hle := pathEdgeLeft_add_one_lt e'
                refine Finset.mem_image.mpr
                  ⟨(idxW w').1 + 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
                rw [hc_inr_val]; dsimp only
                split_ifs with he0
                · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                · have he1 : pathEdgeLeft e' = 1 := by omega
                  rw [he1, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega), add_comm]
          · intro hmem
            obtain ⟨s, hs_rng, rfl⟩ := Finset.mem_image.mp hmem
            rw [Finset.mem_range] at hs_rng
            by_cases hs0 : s = 0
            · subst hs0
              refine ⟨.inl u, Fin.ext ?_, Or.inl rfl⟩
              rw [hc_inl_val]; dsimp only
              rw [Nat.add_zero, Nat.zero_mod]
              split_ifs <;> omega
            · let e := mkPathEdge m 0 (by omega)
              refine ⟨.inr (e, idxW.symm ⟨s - 1, by omega⟩), Fin.ext ?_,
                Or.inr (edgeCorona_adj_inl_inr.mpr ((mem_pathEdge_iff e u).mpr (by
                  simp only [e, pathEdgeLeft_mkPathEdge]; omega)))⟩
              rw [hc_inr_val]; dsimp only [e]
              rw [pathEdgeLeft_mkPathEdge, Equiv.apply_symm_apply]
              split_ifs
              · dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
              · omega
        have hN1_top : N₁ (.inl ⟨m - 1, by omega⟩) = cyc (m - 3) (n + 1) := by
          ext col
          simp only [N₁, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, rfl, rfl | hadj⟩
            · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
              rw [hc_inl_val]; dsimp only
              rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega : m - 3 < K)]
              split_ifs <;> omega
            · rcases v with v' | ⟨e', w'⟩
              · have hadj' := pathGraph_adj.mp (edgeCorona_adj_inl_inl.mp hadj)
                dsimp only at hadj'
                have hv'_eq : v'.1 = m - 2 := by have := v'.2; omega
                refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
                rw [hc_inl_val]; dsimp only
                rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega : m - 3 < K)]
                split_ifs <;> omega
              · have := (mem_pathEdge_iff e' ⟨m - 1, by omega⟩).mp
                  (edgeCorona_adj_inl_inr.mp hadj)
                have hle := pathEdgeLeft_add_one_lt e'
                have he_val : pathEdgeLeft e' = m - 2 := by dsimp only at *; omega
                refine Finset.mem_image.mpr
                  ⟨(idxW w').1 + 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
                rw [hc_inr_val]; dsimp only
                have he0 : pathEdgeLeft e' ≠ 0 := by omega
                simp only [he0, ↓reduceIte]
                congr 1; omega
          · intro hmem
            obtain ⟨s, hs_rng, rfl⟩ := Finset.mem_image.mp hmem
            rw [Finset.mem_range] at hs_rng
            by_cases hs0 : s = 0
            · subst hs0
              refine ⟨.inl ⟨m - 1, by omega⟩, Fin.ext ?_, Or.inl rfl⟩
              rw [hc_inl_val]; dsimp only
              rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega : m - 3 < K)]
              split_ifs <;> omega
            · let e := mkPathEdge m (m - 2) (by omega)
              refine ⟨.inr (e, idxW.symm ⟨s - 1, by omega⟩), Fin.ext ?_,
                Or.inr (edgeCorona_adj_inl_inr.mpr ((mem_pathEdge_iff e ⟨m - 1, by omega⟩).mpr
                  (Or.inr (by simp [e]; omega))))⟩
              rw [hc_inr_val]; dsimp only [e]
              rw [pathEdgeLeft_mkPathEdge, Equiv.apply_symm_apply]
              have hm2_0 : m - 2 ≠ 0 := by omega
              simp only [hm2_0, ↓reduceIte]
              congr 1; omega
        have hN1_flare : ∀ (e : (pathGraph m).edgeSet) (w : W),
            N₁ (.inr (e, w)) =
              cyc (if pathEdgeLeft e = 0 then 0 else pathEdgeLeft e - 1) (n + 1) := by
          intro e w
          have hle := pathEdgeLeft_add_one_lt e
          ext col
          simp only [N₁, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, rfl, rfl | hadj⟩
            · refine Finset.mem_image.mpr
                ⟨(idxW w).1 + 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
              rw [hc_inr_val]; dsimp only
              split_ifs with he0
              · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : (idxW w).1 + 1 < K)]
              · congr 1; omega
            · rcases v with u' | ⟨e', w'⟩
              · have hu' := (mem_pathEdge_iff e u').mp (edgeCorona_adj_inr_inl.mp hadj)
                by_cases he0 : pathEdgeLeft e = 0
                · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
                  rw [hc_inl_val]; dsimp only
                  simp only [he0, ↓reduceIte, Nat.add_zero, Nat.zero_mod]
                  split_ifs <;> omega
                · rcases hu' with hu' | hu'
                  · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
                    rw [hc_inl_val]; dsimp only
                    have hu0 : u'.1 ≠ 0 := by omega
                    have hum1 : u'.1 ≠ m - 1 := by omega
                    simp only [he0, hu0, hum1, ↓reduceIte, Nat.add_zero,
                      Nat.mod_eq_of_lt (by omega : pathEdgeLeft e - 1 < K)]
                    omega
                  · by_cases hum1 : u'.1 = m - 1
                    · refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
                      rw [hc_inl_val]; dsimp only
                      have hm1_0 : m - 1 ≠ 0 := by omega
                      simp only [he0, hum1, hm1_0, ↓reduceIte, Nat.add_zero,
                        Nat.mod_eq_of_lt (by omega : pathEdgeLeft e - 1 < K)]
                      omega
                    · refine Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
                      rw [hc_inl_val]; dsimp only
                      have hu0 : u'.1 ≠ 0 := by omega
                      simp only [he0, hu0, hum1, ↓reduceIte,
                        Nat.mod_eq_of_lt (by omega : pathEdgeLeft e - 1 + 1 < K)]
                      omega
              · obtain ⟨rfl, _⟩ := edgeCorona_adj_inr_inr.mp hadj
                refine Finset.mem_image.mpr
                  ⟨(idxW w').1 + 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
                rw [hc_inr_val]; dsimp only
                split_ifs with he0
                · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : (idxW w').1 + 1 < K)]
                · congr 1; omega
          · intro hmem
            obtain ⟨s, hs_rng, rfl⟩ := Finset.mem_image.mp hmem
            rw [Finset.mem_range] at hs_rng
            by_cases hs0 : s = 0
            · subst hs0
              refine ⟨.inl ⟨pathEdgeLeft e, by omega⟩, Fin.ext ?_,
                Or.inr (edgeCorona_adj_inr_inl.mpr ((mem_pathEdge_iff e _).mpr (Or.inl rfl)))⟩
              rw [hc_inl_val]; dsimp only
              by_cases he0 : pathEdgeLeft e = 0
              · simp only [he0, ↓reduceIte, Nat.add_zero, Nat.zero_mod]
              · have hm1 : pathEdgeLeft e ≠ m - 1 := by omega
                simp only [he0, hm1, ↓reduceIte, Nat.add_zero,
                  Nat.mod_eq_of_lt (by omega : pathEdgeLeft e - 1 < K)]
            · let w' := idxW.symm ⟨s - 1, by omega⟩
              refine ⟨.inr (e, w'), Fin.ext ?_, ?_⟩
              · rw [hc_inr_val]; dsimp only [w']; rw [Equiv.apply_symm_apply]
                split_ifs with he0
                · dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : s < K)]; omega
                · dsimp only; congr 1; omega
              · by_cases hww' : w = w'
                · subst hww'; exact Or.inl rfl
                · exact Or.inr (edgeCorona_adj_inr_inr.mpr ⟨rfl, hww'⟩)
        let edge2 := mkPathEdge m 2 (by omega)
        let wTop := idxW.symm ⟨n - 1, by omega⟩
        have hcol_top : c (.inr (edge2, wTop)) = ⟨n + 1, by omega⟩ := by
          apply Fin.ext
          have h20 : (2 : ℕ) ≠ 0 := by decide
          rw [hc_inr_val]; dsimp only [edge2, wTop]
          rw [pathEdgeLeft_mkPathEdge, Equiv.apply_symm_apply]
          simp only [h20, ↓reduceIte]
          rw [Nat.mod_eq_of_lt (by omega : 2 + (n - 1) < K)]; omega
        have hdist_top_ge3 : ∀ z : Fin m ⊕ ((pathGraph m).edgeSet × W),
            (∃ u : Fin m, z = .inl u ∧ u.1 = 0) ∨
            (∃ e w, z = .inr (e, w) ∧ pathEdgeLeft e = 0) →
            (3 : ℕ∞) ≤ rainbowCode G c z ⟨n + 1, by omega⟩ := by
          intro z hz
          refine le_colorEDist_iff.mpr fun v hv ↦ ?_
          have hv_not_small : ∀ v',
              (∃ u' : Fin m, v' = .inl u' ∧ u'.1 ≤ 2) ∨
              (∃ e' w', v' = .inr (e', w') ∧ pathEdgeLeft e' ≤ 1) →
              c v' ≠ ⟨n + 1, by omega⟩ := by
            rintro v' (⟨u', rfl, hu'⟩ | ⟨e', w', rfl, he'⟩) hcv
            · have hv' := congrArg Fin.val hcv; rw [hc_inl_val] at hv'; dsimp only at hv'
              split_ifs at hv' <;> omega
            · have hv' := congrArg Fin.val hcv; rw [hc_inr_val] at hv'; dsimp only at hv'
              split_ifs at hv'
              · omega
              · rw [Nat.mod_eq_of_lt (by omega : pathEdgeLeft e' + (idxW w').1 < K)] at hv'
                omega
          have hstep : ∀ a b,
              ((∃ u : Fin m, a = .inl u ∧ u.1 ≤ 1) ∨
               (∃ e w, a = .inr (e, w) ∧ pathEdgeLeft e = 0)) →
              (b = a ∨ G.Adj a b) →
              (∃ u' : Fin m, b = .inl u' ∧ u'.1 ≤ 2) ∨
              (∃ e' w', b = .inr (e', w') ∧ pathEdgeLeft e' ≤ 1) := by
            rintro a b (⟨u, rfl, hu⟩ | ⟨e, w, rfl, he⟩) (rfl | hadj)
            · exact Or.inl ⟨u, rfl, by omega⟩
            · rcases b with u' | ⟨e', w'⟩
              · have := pathGraph_adj.mp (edgeCorona_adj_inl_inl.mp hadj)
                exact Or.inl ⟨u', rfl, by omega⟩
              · have := (mem_pathEdge_iff e' u).mp (edgeCorona_adj_inl_inr.mp hadj)
                exact Or.inr ⟨e', w', rfl, by omega⟩
            · exact Or.inr ⟨e, w, rfl, by omega⟩
            · rcases b with u' | ⟨e', w'⟩
              · have := (mem_pathEdge_iff e u').mp (edgeCorona_adj_inr_inl.mp hadj)
                exact Or.inl ⟨u', rfl, by omega⟩
              · obtain ⟨rfl, _⟩ := edgeCorona_adj_inr_inr.mp hadj
                exact Or.inr ⟨e, w', rfl, by omega⟩
          have hstep0 : ∀ a b,
              ((∃ u : Fin m, a = .inl u ∧ u.1 = 0) ∨
               (∃ e w, a = .inr (e, w) ∧ pathEdgeLeft e = 0)) →
              (b = a ∨ G.Adj a b) →
              (∃ u' : Fin m, b = .inl u' ∧ u'.1 ≤ 1) ∨
              (∃ e' w', b = .inr (e', w') ∧ pathEdgeLeft e' = 0) := by
            rintro a b (⟨u, rfl, hu⟩ | ⟨e, w, rfl, he⟩) (rfl | hadj)
            · exact Or.inl ⟨u, rfl, by omega⟩
            · rcases b with u' | ⟨e', w'⟩
              · have := pathGraph_adj.mp (edgeCorona_adj_inl_inl.mp hadj)
                exact Or.inl ⟨u', rfl, by omega⟩
              · have := (mem_pathEdge_iff e' u).mp (edgeCorona_adj_inl_inr.mp hadj)
                have hle := pathEdgeLeft_add_one_lt e'
                exact Or.inr ⟨e', w', rfl, by omega⟩
            · exact Or.inr ⟨e, w, rfl, he⟩
            · rcases b with u' | ⟨e', w'⟩
              · have := (mem_pathEdge_iff e u').mp (edgeCorona_adj_inr_inl.mp hadj)
                exact Or.inl ⟨u', rfl, by omega⟩
              · obtain ⟨rfl, _⟩ := edgeCorona_adj_inr_inr.mp hadj
                exact Or.inr ⟨e, w', rfl, he⟩
          have hv_far : ¬ (v = z ∨ G.Adj z v ∨ ∃ mid, G.Adj z mid ∧ G.Adj mid v) := by
            intro hnear
            refine hv_not_small v ?_ hv
            rcases hnear with heq | hadj | ⟨mid, hadj1, hadj2⟩
            · exact heq ▸ hstep z z (hstep0 z z hz (Or.inl rfl)) (Or.inl rfl)
            · exact hstep z v (hstep0 z z hz (Or.inl rfl)) (Or.inr hadj)
            · exact hstep mid v (hstep0 z mid hz (Or.inr hadj1)) (Or.inr hadj2)
          by_contra! hlt_ed
          obtain ⟨p, hp⟩ :=
            (G.reachable_of_edist_ne_top (ne_top_of_lt hlt_ed)).exists_walk_length_eq_dist
          have hlen2 : p.length ≤ 2 := by
            have := (G.reachable_of_edist_ne_top (ne_top_of_lt hlt_ed)).coe_dist_eq_edist
            rw [← hp] at this
            have hlt3 : ((p.length : ℕ∞)) < 3 := this.symm ▸ hlt_ed
            exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt3)
          cases p with
          | nil => exact hv_far (Or.inl rfl)
          | @cons _ mid _ hadj1 q =>
            cases q with
            | nil => exact hv_far (Or.inr (Or.inl hadj1))
            | @cons _ _ _ hadj2 r =>
              cases r with
              | nil => exact hv_far (Or.inr (Or.inr ⟨mid, hadj1, hadj2⟩))
              | cons _ _ => simp [Walk.length_cons] at hlen2
        have hdist_inl1_top : rainbowCode G c (.inl ⟨1, by omega⟩) ⟨n + 1, by omega⟩ ≤ 2 := by
          refine (colorEDist_le_edist_of_eq hcol_top).trans ?_
          have hadj12 : G.Adj (.inl ⟨1, by omega⟩) (.inl ⟨2, by omega⟩) :=
            edgeCorona_adj_inl_inl.mpr (pathGraph_adj.mpr (Or.inl rfl))
          have hadj2t : G.Adj (.inl ⟨2, by omega⟩) (.inr (edge2, wTop)) :=
            edgeCorona_adj_inl_inr.mpr
              ((mem_pathEdge_iff edge2 ⟨2, by omega⟩).mpr (Or.inl (by simp [edge2])))
          exact G.edist_triangle.trans (add_le_add
            (edist_eq_one_iff_adj.mpr hadj12).le (edist_eq_one_iff_adj.mpr hadj2t).le)
        have hdist_inr1_top : ∀ w,
            rainbowCode G c (.inr (mkPathEdge m 1 (by omega), w)) ⟨n + 1, by omega⟩ ≤ 2 := by
          intro w
          refine (colorEDist_le_edist_of_eq hcol_top).trans ?_
          have hadj12 : G.Adj (.inr (mkPathEdge m 1 (by omega), w)) (.inl ⟨2, by omega⟩) :=
            edgeCorona_adj_inr_inl.mpr ((mem_pathEdge_iff _ ⟨2, by omega⟩).mpr (Or.inr (by simp)))
          have hadj2t : G.Adj (.inl ⟨2, by omega⟩) (.inr (edge2, wTop)) :=
            edgeCorona_adj_inl_inr.mpr
              ((mem_pathEdge_iff edge2 ⟨2, by omega⟩).mpr (Or.inl (by simp [edge2])))
          exact G.edist_triangle.trans (add_le_add
            (edist_eq_one_iff_adj.mpr hadj12).le (edist_eq_one_iff_adj.mpr hadj2t).le)
        let idxN : Fin m ⊕ ((pathGraph m).edgeSet × W) → ℕ
          | .inl u => if u.1 ≤ 1 then 0 else m - 3
          | .inr (e, _) => if pathEdgeLeft e = 0 then 0 else pathEdgeLeft e - 1
        let isMid : Fin m ⊕ ((pathGraph m).edgeSet × W) → Prop
          | .inl u => 2 ≤ u.1 ∧ u.1 ≤ m - 2
          | .inr _ => False
        have hcard_mid : ∀ {z}, isMid z → n + 2 ≤ (N₁ z).card := by
          rintro (u | ⟨_, _⟩) hu
          · exact (hcyc_card (u.1 - 2) (n + 2) hKn) ▸ Finset.card_le_card (hN1_mid u hu.1 hu.2)
          · exact False.elim hu
        have hN1_nonMid : ∀ {z}, ¬ isMid z → N₁ z = cyc (idxN z) (n + 1) := by
          rintro (u | ⟨e, w⟩) hz
          · dsimp only [isMid] at hz
            by_cases hu1 : u.1 ≤ 1
            · simpa only [idxN, hu1, ↓reduceIte] using hN1_low u hu1
            · have hum : u.1 = m - 1 := by have := u.2; omega
              have hu_eq : u = ⟨m - 1, by omega⟩ := Fin.ext hum
              rw [hu_eq]
              simpa only [idxN, show ¬ (m - 1 ≤ 1) by omega, ↓reduceIte] using hN1_top
          · exact hN1_flare e w
        have hcard_nonMid : ∀ {z}, ¬ isMid z → (N₁ z).card = n + 1 := fun hz ↦ by
          rw [hN1_nonMid hz]; exact hcyc_card _ (n + 1) (by omega)
        have hidx_lt : ∀ z, idxN z < K := by
          rintro (u | ⟨e, _⟩)
          · dsimp only [idxN]; split_ifs <;> omega
          · have := pathEdgeLeft_add_one_lt e
            dsimp only [idxN]; split_ifs <;> omega
        by_cases hx_mid : isMid x <;> by_cases hy_mid : isMid y
        · rcases x with u₁ | _ <;> rcases y with u₂ | _
          · simp only [isMid] at hx_mid hy_mid
            have h1 := hc_mid u₁ (by omega) hx_mid.2
            have h2 := hc_mid u₂ (by omega) hy_mid.2
            exact congrArg Sum.inl (Fin.ext (by omega))
          · exact False.elim hy_mid
          · exact False.elim hx_mid
          · exact False.elim hx_mid
        · exfalso; have h1 := hcard_mid hx_mid; have h2 := hcard_nonMid hy_mid
          rw [hN1] at h1; omega
        · exfalso; have h1 := hcard_nonMid hx_mid; have h2 := hcard_mid hy_mid
          rw [hN1] at h1; omega
        · have hidx_eq : idxN x = idxN y := by
            have hcy : cyc (idxN x) (n + 1) = cyc (idxN y) (n + 1) := by
              rw [← hN1_nonMid hx_mid, ← hN1_nonMid hy_mid, hN1]
            have hmod := hcyc_eq hcy
            rwa [Nat.mod_eq_of_lt (hidx_lt x), Nat.mod_eq_of_lt (hidx_lt y)] at hmod
          rcases x with u₁ | ⟨e₁, w₁⟩ <;> rcases y with u₂ | ⟨e₂, w₂⟩
          · dsimp only [isMid] at hx_mid hy_mid
            dsimp only [idxN] at hidx_eq
            split_ifs at hidx_eq with h1 h2
            · have htop1 := hdist_top_ge3 (.inl u₁)
              have htop2 := hdist_top_ge3 (.inl u₂)
              rcases (by omega : u₁.1 = 0 ∨ u₁.1 = 1) with hu1 | hu1 <;>
                rcases (by omega : u₂.1 = 0 ∨ u₂.1 = 1) with hu2 | hu2
              · exact congrArg Sum.inl (Fin.ext (by omega))
              · have hge3 := htop1 (Or.inl ⟨u₁, rfl, hu1⟩)
                have hle2 : rainbowCode G c (.inl u₂) ⟨n + 1, by omega⟩ ≤ 2 := by
                  have h_eq : u₂ = ⟨1, by omega⟩ := Fin.ext hu2
                  exact h_eq ▸ hdist_inl1_top
                rw [hcode] at hge3; exact absurd (hge3.trans hle2) (by decide)
              · have hge3 := htop2 (Or.inl ⟨u₂, rfl, hu2⟩)
                have hle2 : rainbowCode G c (.inl u₁) ⟨n + 1, by omega⟩ ≤ 2 := by
                  have h_eq : u₁ = ⟨1, by omega⟩ := Fin.ext hu1
                  exact h_eq ▸ hdist_inl1_top
                rw [← hcode] at hge3; exact absurd (hge3.trans hle2) (by decide)
              · exact congrArg Sum.inl (Fin.ext (by omega))
            · omega
            · omega
            · exact congrArg Sum.inl (Fin.ext (by have := u₁.2; have := u₂.2; omega))
          · exfalso
            have hl2 := pathEdgeLeft_add_one_lt e₂
            dsimp only [isMid] at hx_mid; dsimp only [idxN] at hidx_eq
            rw [hc_inl_val, hc_inr_val] at hcol
            by_cases h1 : u₁.1 ≤ 1 <;> by_cases h2 : pathEdgeLeft e₂ = 0 <;>
              simp only [h1, h2, ↓reduceIte] at hidx_eq
            · simp only [h2, ↓reduceIte] at hcol
              split_ifs at hcol <;> omega
            · have hle2 : pathEdgeLeft e₂ = 1 := by omega
              have h10 : (1 : ℕ) ≠ 0 := by decide
              simp only [hle2, h10, ↓reduceIte,
                Nat.mod_eq_of_lt (by omega : 1 + (idxW w₂).1 < K)] at hcol
              split_ifs at hcol <;> omega
            · omega
            · have hum1 : u₁.1 = m - 1 := by have := u₁.2; omega
              have hm1_0 : m - 1 ≠ 0 := by omega
              have hle2 : pathEdgeLeft e₂ = m - 2 := by omega
              simp only [hum1, hm1_0, h2, ↓reduceIte] at hcol
              have hmod : (pathEdgeLeft e₂ + (idxW w₂).1) % K =
                  (m - 3 + ((idxW w₂).1 + 1)) % K := by
                congr 1; omega
              rw [hmod] at hcol
              have hzero := hmod_cancel (a := m - 3) (s₁ := 0) (s₂ := (idxW w₂).1 + 1)
                (by omega) (by omega)
                (by simpa [Nat.mod_eq_of_lt (by omega : m - 3 < K)] using hcol)
              omega
          · exfalso
            have hl1 := pathEdgeLeft_add_one_lt e₁
            dsimp only [isMid] at hy_mid; dsimp only [idxN] at hidx_eq
            rw [hc_inr_val, hc_inl_val] at hcol
            by_cases h1 : pathEdgeLeft e₁ = 0 <;> by_cases h2 : u₂.1 ≤ 1 <;>
              simp only [h1, h2, ↓reduceIte] at hidx_eq
            · simp only [h1, ↓reduceIte] at hcol
              split_ifs at hcol <;> omega
            · omega
            · have hle1 : pathEdgeLeft e₁ = 1 := by omega
              have h10 : (1 : ℕ) ≠ 0 := by decide
              simp only [hle1, h10, ↓reduceIte,
                Nat.mod_eq_of_lt (by omega : 1 + (idxW w₁).1 < K)] at hcol
              split_ifs at hcol <;> omega
            · have hum2 : u₂.1 = m - 1 := by have := u₂.2; omega
              have hm1_0 : m - 1 ≠ 0 := by omega
              have hle1 : pathEdgeLeft e₁ = m - 2 := by omega
              simp only [h1, hum2, hm1_0, ↓reduceIte] at hcol
              have hmod : (pathEdgeLeft e₁ + (idxW w₁).1) % K =
                  (m - 3 + ((idxW w₁).1 + 1)) % K := by
                congr 1; omega
              rw [hmod] at hcol
              have hzero := hmod_cancel (a := m - 3) (s₁ := (idxW w₁).1 + 1) (s₂ := 0)
                (by omega) (by omega)
                (by simpa [Nat.mod_eq_of_lt (by omega : m - 3 < K)] using hcol)
              omega
          · dsimp only [idxN] at hidx_eq
            by_cases h1 : pathEdgeLeft e₁ = 0 <;> by_cases h2 : pathEdgeLeft e₂ = 0 <;>
              simp only [h1, h2, ↓reduceIte] at hidx_eq
            · have he : e₁ = e₂ := pathEdgeLeft_injective (h1.trans h2.symm)
              subst he
              rw [hc_inr_val, hc_inr_val] at hcol
              simp only [h1, ↓reduceIte] at hcol
              exact congrArg (fun w ↦ Sum.inr (e₁, w)) (idxW.injective (Fin.ext (by omega)))
            · exfalso
              have hge3 := hdist_top_ge3 (.inr (e₁, w₁)) (Or.inr ⟨e₁, w₁, rfl, h1⟩)
              have he2_eq : e₂ = mkPathEdge m 1 (by omega) :=
                pathEdgeLeft_injective (by simp; omega)
              have hle2 := hdist_inr1_top w₂
              rw [← he2_eq] at hle2
              rw [hcode] at hge3; exact absurd (hge3.trans hle2) (by decide)
            · exfalso
              have hge3 := hdist_top_ge3 (.inr (e₂, w₂)) (Or.inr ⟨e₂, w₂, rfl, h2⟩)
              have he1_eq : e₁ = mkPathEdge m 1 (by omega) :=
                pathEdgeLeft_injective (by simp; omega)
              have hle2 := hdist_inr1_top w₁
              rw [← he1_eq] at hle2
              rw [← hcode] at hge3; exact absurd (hge3.trans hle2) (by decide)
            · have he : e₁ = e₂ := pathEdgeLeft_injective (by omega)
              subst he
              rw [hc_inr_val, hc_inr_val] at hcol
              simp only [h1, ↓reduceIte] at hcol
              have hw_eq := hmod_cancel (a := pathEdgeLeft e₁) (s₁ := (idxW w₁).1)
                (s₂ := (idxW w₂).1) (by omega) (by omega) hcol
              exact congrArg (fun w ↦ Sum.inr (e₁, w)) (idxW.injective (Fin.ext hw_eq))

/-- Fin-indexed specialization of `rvcl_edgeCorona_pathGraph_completeGraph`. -/
theorem rvcl_edgeCorona_pathGraph_completeGraphFin {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    rvcl (edgeCorona (pathGraph m) (completeGraph (Fin n))) =
      max (rvc (pathGraph m)) (n + 2) := by
  simpa using rvcl_edgeCorona_pathGraph_completeGraph (W := Fin n) hm (by simpa)

end PathGraphBounds

end Papers.arxiv_2410_09304
