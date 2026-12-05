module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.BlockGraphsIso

import Mathlib.Tactic.Linarith

/-!
# Block Graph Recognition and Canonization in `L` (Theorem 3, §4.1)

This module establishes block-graph recognition and Theorem 3 (`main.tex:538-543`):

* `isBlockGraphBool_eq_true_iff`: exact correctness of the LogSpace block-graph recognizer.
* `blockGraphCanon`, `blockGraphCanon_computableInLogSpace`, `blockGraphCanon_completeInvariant`:
  complete LogSpace canonical invariant for finite block graphs.
* `BlockGraphIsomorphism` and `blockGraphIsomorphism_mem_L`:
  `BlockGraphIsomorphism ∈ Cslib.Complexity.L encGraphIsomorphism`.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity
open SimpleGraph Set

private theorem budget_and {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2) (budget_prod ha hb)

/-! ### Part 3: Exact Correctness of `isBlockGraphBool` -/

private theorem edgeCliqueSet_eq_of_diamond_free {G : Graph}
    (hdf : ∀ u v : {x // x ∈ G.vertices}, G.induced.Adj u v →
      G.induced.IsClique (edgeCliqueSet u v))
    {u v x y : {x // x ∈ G.vertices}} (huv : G.induced.Adj u v)
    (hx : x ∈ edgeCliqueSet u v) (hy : y ∈ edgeCliqueSet u v) (hxy : x ≠ y) :
    edgeCliqueSet x y = edgeCliqueSet u v := by
  have hcl_uv := hdf u v huv
  have hadj_xy : G.induced.Adj x y := hcl_uv hx hy hxy
  have hcl_xy := hdf x y hadj_xy
  have hsub1 : edgeCliqueSet u v ⊆ edgeCliqueSet x y := by
    intro z hz
    by_cases hzx : z = x
    · exact Or.inl hzx
    · by_cases hzy : z = y
      · exact Or.inr (Or.inl hzy)
      · exact Or.inr (Or.inr ⟨hcl_uv hx hz (Ne.symm hzx), hcl_uv hy hz (Ne.symm hzy)⟩)
  refine Set.Subset.antisymm ?_ hsub1
  intro z hz
  have hu_in : u ∈ edgeCliqueSet x y := hsub1 (Or.inl rfl)
  have hv_in : v ∈ edgeCliqueSet x y := hsub1 (Or.inr (Or.inl rfl))
  by_cases hzu : z = u
  · exact Or.inl hzu
  · by_cases hzv : z = v
    · exact Or.inr (Or.inl hzv)
    · exact Or.inr (Or.inr ⟨hcl_xy hu_in hz (Ne.symm hzu), hcl_xy hv_in hz (Ne.symm hzv)⟩)

/-- Exact correctness of `isBlockGraphBool`: `isBlockGraphBool G = true ↔ IsBlockGraph G.induced`.
-/
theorem isBlockGraphBool_eq_true_iff (G : Graph) :
    isBlockGraphBool G = true ↔ IsBlockGraph G.induced := by
  classical
  have hV := numFirstVerts_eq_card G
  rw [isBlockGraphBool_eq]
  dsimp only
  by_cases hn0 : numFirstVerts G = 0
  · simp only [hn0, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hB
    have hpos : 0 < Nat.card {x // x ∈ G.vertices} :=
      Nat.card_pos_iff.mpr ⟨hB.1.nonempty, inferInstance⟩
    omega
  · simp only [hn0, ↓reduceIte]
    by_cases hn1 : numFirstVerts G = 1
    · simp only [hn1, ↓reduceIte, true_iff]
      have hcard1 : Fintype.card {x // x ∈ G.vertices} = 1 := by
        rw [← Nat.card_eq_fintype_card, ← hV, hn1]
      have hsub : Subsingleton {x // x ∈ G.vertices} :=
        Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card {x // x ∈ G.vertices} by omega)
      have : Nonempty {x // x ∈ G.vertices} := ⟨v₀⟩
      refine ⟨⟨fun a b => by rw [Subsingleton.elim a b]⟩,
        fun B _ a _ b _ hab => absurd (Subsingleton.elim a b) hab⟩
    · simp only [hn1, ↓reduceIte, Bool.and_eq_true, isTreeBool_eq_true_iff]
      have h2le : 2 ≤ numFirstVerts G := by omega
      set L := G.vertices.length
      have hLpos : 0 < L := lt_of_lt_of_le (by omega) (numFirstVerts_le_length G)
      have hallNb_iff : allVertsHaveNeighbor G = true ↔
          ∀ u : {x // x ∈ G.vertices}, ∃ v, G.induced.Adj u v := by
        rw [allVertsHaveNeighbor_eq]
        simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range]
        constructor
        · intro hall u
          have hnot := hall (firstVertOf G u) (firstVertOf_lt G u)
          simp only [Bool.and_eq_true, graphIsFirstVert_firstVertOf G u, true_and,
            Bool.not_eq_true', List.any_eq_false, List.mem_range, not_forall,
            Classical.not_not] at hnot
          obtain ⟨v, _, hv, hadj⟩ := hnot
          exact ⟨vertOfFirstIdx G hv, by
            have := (graphAdjIdx_iff_induced G (graphIsFirstVert_firstVertOf G u) hv).mp hadj
            rwa [vertOfFirstIdx_firstVertOf] at this⟩
        · intro hex u hu hbad
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
            List.mem_range] at hbad
          obtain ⟨huf, hnov⟩ := hbad
          obtain ⟨v, huv⟩ := hex (vertOfFirstIdx G huf)
          exact hnov (firstVertOf G v) (firstVertOf_lt G v)
            ⟨graphIsFirstVert_firstVertOf G v,
              (graphAdjIdx_iff_induced G huf (graphIsFirstVert_firstVertOf G v)).mpr
                (by rwa [vertOfFirstIdx_firstVertOf])⟩
      have hdf_iff : allEdgeBlocksAreCliques G = true ↔
          ∀ u v : {x // x ∈ G.vertices}, G.induced.Adj u v →
            G.induced.IsClique (edgeCliqueSet u v) := by
        rw [allEdgeBlocksAreCliques_eq]
        simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range]
        constructor
        · intro hall u v huv x hx y hy hxy
          have hne_uv : firstVertOf G u ≠ firstVertOf G v := (firstVertOf_injective G).ne huv.ne
          have hord_uv : ∃ a b : {x // x ∈ G.vertices},
              G.induced.Adj a b ∧ firstVertOf G a < firstVertOf G b ∧
                edgeCliqueSet a b = edgeCliqueSet u v := by
            rcases lt_or_gt_of_ne hne_uv with hlt | hgt
            · exact ⟨u, v, huv, hlt, rfl⟩
            · exact ⟨v, u, huv.symm, hgt, by ext z; simp [mem_edgeCliqueSet_iff]; tauto⟩
          obtain ⟨a, b, hab, hlt_ab, hset_eq⟩ := hord_uv
          have hne_xy : firstVertOf G x ≠ firstVertOf G y := (firstVertOf_injective G).ne hxy
          have hord_xy : ∃ p q : {x // x ∈ G.vertices},
              p ∈ edgeCliqueSet a b ∧ q ∈ edgeCliqueSet a b ∧
                firstVertOf G p < firstVertOf G q ∧ (G.induced.Adj p q → G.induced.Adj x y) := by
            rcases lt_or_gt_of_ne hne_xy with hlt | hgt
            · exact ⟨x, y, hset_eq.symm ▸ hx, hset_eq.symm ▸ hy, hlt, id⟩
            · exact ⟨y, x, hset_eq.symm ▸ hy, hset_eq.symm ▸ hx, hgt, SimpleGraph.Adj.symm⟩
          obtain ⟨p, q, hp, hq, hlt_pq, hback⟩ := hord_xy
          let eidx := firstVertOf G a * L + firstVertOf G b
          have heidx_lt : eidx < L * L := by
            have := firstVertOf_lt G a; have := firstVertOf_lt G b
            have : (firstVertOf G a + 1) * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
            dsimp only [eidx]; nlinarith
          have hediv : eidx / L = firstVertOf G a := by
            dsimp only [eidx]
            rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (firstVertOf_lt G b),
              Nat.add_zero]
          have hemod : eidx % L = firstVertOf G b := by
            dsimp only [eidx]; rw [Nat.mul_comm _ L, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (firstVertOf_lt G b)]
          let pidx := firstVertOf G p * L + firstVertOf G q
          have hpidx_lt : pidx < L * L := by
            have := firstVertOf_lt G p; have := firstVertOf_lt G q
            have : (firstVertOf G p + 1) * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
            dsimp only [pidx]; nlinarith
          have hpdiv : pidx / L = firstVertOf G p := by
            dsimp only [pidx]
            rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (firstVertOf_lt G q),
              Nat.add_zero]
          have hpmod : pidx % L = firstVertOf G q := by
            dsimp only [pidx]; rw [Nat.mul_comm _ L, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (firstVertOf_lt G q)]
          apply hback
          by_contra hnadj
          have hnadj_b : graphAdjIdx G (firstVertOf G p) (firstVertOf G q) = false := by
            cases h : graphAdjIdx G (firstVertOf G p) (firstVertOf G q)
            · rfl
            · exact absurd ((graphAdjIdx_firstVertOf G p q).mp h) hnadj
          have hbad := hall eidx heidx_lt
          apply hbad
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
            Bool.not_eq_true']
          dsimp only [L] at hediv hemod hpdiv hpmod
          rw [hediv, hemod]
          refine ⟨⟨⟨⟨graphIsFirstVert_firstVertOf G a, graphIsFirstVert_firstVertOf G b⟩,
            hlt_ab⟩, (graphAdjIdx_firstVertOf G a b).mpr hab⟩, pidx, hpidx_lt, ?_⟩
          rw [hpdiv, hpmod]
          exact ⟨⟨⟨(inEdgeBlockIdx_iff _).mpr ⟨graphIsFirstVert_firstVertOf G p, by
                rwa [vertOfFirstIdx_firstVertOf]⟩,
              (inEdgeBlockIdx_iff _).mpr ⟨graphIsFirstVert_firstVertOf G q, by
                rwa [vertOfFirstIdx_firstVertOf]⟩⟩, hlt_pq⟩, hnadj_b⟩
        · intro hdf eidx heidx hbad
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
            Bool.not_eq_true'] at hbad
          obtain ⟨⟨⟨⟨hu, hv⟩, _⟩, huv⟩, pidx, _, ⟨⟨⟨hx, hy⟩, hlt_xy⟩, hnadj⟩⟩ := hbad
          have hadj_uv := (graphAdjIdx_iff_induced G hu hv).mp huv
          rw [← firstVertOf_vertOfFirstIdx G hu, ← firstVertOf_vertOfFirstIdx G hv,
            inEdgeBlockIdx_iff] at hx hy
          obtain ⟨hxf, hxmem⟩ := hx
          obtain ⟨hyf, hymem⟩ := hy
          have hne_xy : vertOfFirstIdx G hxf ≠ vertOfFirstIdx G hyf := fun h => by
            have := congrArg (firstVertOf G) h
            rw [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at this; omega
          have hadj_xy := hdf _ _ hadj_uv hxmem hymem hne_xy
          have htrue := (graphAdjIdx_iff_induced G hxf hyf).mpr hadj_xy
          simp [htrue] at hnadj
      constructor
      · -- Backward: `allVertsHaveNeighbor ∧ allEdgeBlocksAreCliques ∧ IsTree T → IsBlockGraph`
        rintro ⟨⟨hnb_b, hdf_b⟩, hT⟩
        have hnb := hallNb_iff.mp hnb_b
        have hdf := hdf_iff.mp hdf_b
        let vs := (List.range (L + L * L)).filterMap (blockCutVertAt G)
        let es := (List.range (L * (L * L))).filterMap (blockCutEdgeAt G)
        have hbc1 : (blockCutTreeGraph G).1 = ⟨vs, es⟩ := by
          rw [blockCutTreeGraph_eq]; simp [hn0, hn1, vs, es, L]
        rw [hbc1] at hT
        have hmem_vs (x : ℕ) : x ∈ vs ↔
            (∃ c < L, isCutVertIdx G c = true ∧ x = 2 * c + 1) ∨
            (∃ u < L, ∃ v < L, isCanonBlockRep G u v = true ∧ x = 2 * (u * L + v)) := by
          simp only [vs, List.mem_filterMap, List.mem_range]
          constructor
          · rintro ⟨k, hk, hvk⟩
            rw [blockCutVertAt_eq] at hvk
            have hLdef : G.vertices.length = L := rfl
            rw [hLdef] at hvk
            by_cases hkL : k < L
            · simp only [hkL, ↓reduceIte] at hvk
              split_ifs at hvk with hcut
              injection hvk with hx; exact Or.inl ⟨k, hkL, hcut, hx.symm⟩
            · simp only [hkL, ↓reduceIte] at hvk
              split_ifs at hvk with hrep
              injection hvk with hx
              set idx := k - L
              have hu_lt : idx / L < L := (Nat.div_lt_iff_lt_mul hLpos).mpr (by omega)
              have hv_lt : idx % L < L := Nat.mod_lt _ hLpos
              have hdm : (idx / L) * L + idx % L = idx := by
                have := Nat.div_add_mod idx L; rw [Nat.mul_comm] at this; exact this
              exact Or.inr ⟨idx / L, hu_lt, idx % L, hv_lt, hrep, by rw [hdm]; exact hx.symm⟩
          · rintro (⟨c, hcL, hcut, rfl⟩ | ⟨u, huL, v, hvL, hrep, rfl⟩)
            · exact ⟨c, by omega, by
                rw [blockCutVertAt_eq]; rw [show G.vertices.length = L from rfl]
                simp [hcL, hcut]⟩
            · have hidx_lt : u * L + v < L * L := by
                have : (u + 1) * L ≤ L * L := Nat.mul_le_mul_right L huL; nlinarith
              have hdiv : (u * L + v) / L = u := by
                rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero]
              have hmod : (u * L + v) % L = v := by
                rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
              exact ⟨L + (u * L + v), by omega, by
                rw [blockCutVertAt_eq]; rw [show G.vertices.length = L from rfl]
                simp [show ¬(L + (u * L + v) < L) by omega, hdiv, hmod, hrep]⟩
        have hmem_es (a b : ℕ) : (a, b) ∈ es ↔
            ∃ c < L, ∃ u < L, ∃ v < L,
              isCutVertIdx G c = true ∧ isCanonBlockRep G u v = true ∧
              inEdgeBlockIdx G u v c = true ∧ a = 2 * c + 1 ∧ b = 2 * (u * L + v) := by
          simp only [es, List.mem_filterMap, List.mem_range]
          constructor
          · rintro ⟨eidx, heidx, he⟩
            rw [blockCutEdgeAt_eq] at he; dsimp only at he
            split_ifs at he with hcond
            injection he with hpair
            have ha := congrArg Prod.fst hpair
            have hb := congrArg Prod.snd hpair
            simp only [Bool.and_eq_true] at hcond
            have hL2pos : 0 < L * L := Nat.mul_pos hLpos hLpos
            have hcL : eidx / (L * L) < L := (Nat.div_lt_iff_lt_mul hL2pos).mpr heidx
            have hbL2 : eidx % (L * L) < L * L := Nat.mod_lt _ hL2pos
            have huL : (eidx % (L * L)) / L < L := (Nat.div_lt_iff_lt_mul hLpos).mpr hbL2
            have hvL : (eidx % (L * L)) % L < L := Nat.mod_lt _ hLpos
            have hdm : ((eidx % (L * L)) / L) * L + (eidx % (L * L)) % L = eidx % (L * L) := by
              have := Nat.div_add_mod (eidx % (L * L)) L; rw [Nat.mul_comm] at this; exact this
            exact ⟨eidx / (L * L), hcL, (eidx % (L * L)) / L, huL, (eidx % (L * L)) % L, hvL,
              hcond.1.1, hcond.1.2, hcond.2, ha.symm, by rw [hdm]; exact hb.symm⟩
          · rintro ⟨c, hcL, u, huL, v, hvL, hcut, hrep, hin, rfl, rfl⟩
            have hbL2 : u * L + v < L * L := by
              have : (u + 1) * L ≤ L * L := Nat.mul_le_mul_right L huL; nlinarith
            have hL2pos : 0 < L * L := Nat.mul_pos hLpos hLpos
            let eidx := c * (L * L) + (u * L + v)
            have heidx_lt : eidx < L * (L * L) := by
              have : (c + 1) * (L * L) ≤ L * (L * L) := Nat.mul_le_mul_right _ hcL
              dsimp only [eidx]; nlinarith
            have hdiv1 : eidx / (L * L) = c := by
              dsimp only [eidx]; rw [Nat.mul_comm _ (L * L), Nat.mul_add_div hL2pos,
                Nat.div_eq_of_lt hbL2, Nat.add_zero]
            have hmod1 : eidx % (L * L) = u * L + v := by
              dsimp only [eidx]; rw [Nat.mul_comm _ (L * L), Nat.mul_add_mod, Nat.mod_eq_of_lt hbL2]
            have hdiv2 : (u * L + v) / L = u := by
              rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero]
            have hmod2 : (u * L + v) % L = v := by
              rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
            exact ⟨eidx, heidx_lt, by
              rw [blockCutEdgeAt_eq]; dsimp only; rw [hdiv1, hmod1, hdiv2, hmod2]
              simp [hcut, hrep, hin]⟩
        -- For every vertex `x ∈ vs`, define its vertex set `bag x ⊆ {v // v ∈ G.vertices}`:
        -- cut vertex `2c+1` carries `{c}`, block `2(uL+v)` carries `edgeCliqueSet u v`!
        let bag : {x // x ∈ vs} → Set {v // v ∈ G.vertices} := fun x =>
          if hodd : x.1 % 2 = 1 then
            if hcf : graphIsFirstVert G (x.1 / 2) = true then {vertOfFirstIdx G hcf} else ∅
          else
            let bidx := x.1 / 2
            let u := bidx / L
            let v := bidx % L
            if h : graphIsFirstVert G u = true ∧ graphIsFirstVert G v = true then
              edgeCliqueSet (vertOfFirstIdx G h.1) (vertOfFirstIdx G h.2)
            else ∅
        -- Every edge `{a, b}` of `G.induced` defines a unique canonical block node `bnode a b ∈ vs`
        -- whose `bag` equals `edgeCliqueSet a b`!
        have hbnode_ex : ∀ {a b : {v // v ∈ G.vertices}}, G.induced.Adj a b →
            ∃ x : {x // x ∈ vs}, x.1 % 2 = 0 ∧ bag x = edgeCliqueSet a b := by
          intro a b hab
          have hcard2 : 2 ≤ (edgeCliqueSet a b).ncard := by
            have hpair : ({a, b} : Set _) ⊆ edgeCliqueSet a b := fun w hw => by
              rcases hw with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            have h2 := Set.ncard_le_ncard hpair (Set.toFinite _)
            rwa [Set.ncard_pair hab.ne] at h2
          obtain ⟨⟨u, v⟩, ⟨hu, hv, hlt, huS, hvS, hmin⟩, _⟩ :=
            existsUnique_two_smallest_indices (edgeCliqueSet a b) hcard2
          have hne_uv : vertOfFirstIdx G hu ≠ vertOfFirstIdx G hv := fun h => by
            have := congrArg (firstVertOf G) h
            rw [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at this; omega
          have heq_set : edgeCliqueSet (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) =
              edgeCliqueSet a b :=
            edgeCliqueSet_eq_of_diamond_free hdf hab huS hvS hne_uv
          have hadj_uv : G.induced.Adj (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) :=
            hdf a b hab huS hvS hne_uv
          have hrep : isCanonBlockRep G u v = true :=
            (isCanonBlockRep_iff G u v).mpr ⟨hu, hv, hlt, hadj_uv, fun w hw hwu => by
              rcases hmin w (heq_set ▸ hw) with h | h
              · exact absurd h hwu
              · exact h⟩
          have hxmem : 2 * (u * L + v) ∈ vs :=
            (hmem_vs _).mpr (Or.inr ⟨u, graphIsFirstVert_lt hu, v, graphIsFirstVert_lt hv,
              hrep, rfl⟩)
          have hdiv : (u * L + v) / L = u := by
            rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (graphIsFirstVert_lt hv),
              Nat.add_zero]
          have hmod : (u * L + v) % L = v := by
            rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt (graphIsFirstVert_lt hv)]
          refine ⟨⟨2 * (u * L + v), hxmem⟩, Nat.mul_mod_right 2 (u * L + v), ?_⟩
          simp only [bag, show ¬((2 * (u * L + v)) % 2 = 1) by omega, ↓reduceDIte,
            Nat.mul_div_cancel_left _ (by omega : 0 < 2), hdiv, hmod, hu, hv, and_self, heq_set]
        -- Every node `x ∈ vs` carries a clique `bag x`, and adjacent nodes in `T` share the cut
        -- vertex!
        have hbag_clique : ∀ x : {x // x ∈ vs}, G.induced.IsClique (bag x) := by
          intro ⟨x, hx⟩
          rcases (hmem_vs x).mp hx with ⟨c, _, hcut, rfl⟩ | ⟨u, huL, v, hvL, hrep, rfl⟩
          · obtain ⟨hcf, _⟩ := (isCutVertIdx_iff_not_clique G c).mp hcut
            have hdiv : (2 * c + 1) / 2 = c := by omega
            simp only [bag, show (2 * c + 1) % 2 = 1 by omega, ↓reduceDIte, hdiv, hcf]
            exact SimpleGraph.isClique_singleton _
          · obtain ⟨hu, hv, _, hadj, _⟩ := (isCanonBlockRep_iff G u v).mp hrep
            have hdiv : (u * L + v) / L = u := by
              rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero]
            have hmod : (u * L + v) % L = v := by
              rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
            simp only [bag, show ¬((2 * (u * L + v)) % 2 = 1) by omega, ↓reduceDIte,
              Nat.mul_div_cancel_left _ (by omega : 0 < 2), hdiv, hmod, hu, hv, and_self]
            exact hdf _ _ hadj
        have hbag_adj_inter : ∀ {x y : {x // x ∈ vs}},
            (⟨vs, es⟩ : Graph).induced.Adj x y → (bag x ∩ bag y).Nonempty := by
          intro x y hxy
          rw [Graph.induced_adj] at hxy
          rcases hxy.2 with hm | hm
          · obtain ⟨c, _, u, huL, v, hvL, hcut, hrep, hin, hx, hy⟩ := (hmem_es _ _).mp hm
            obtain ⟨hcf, _⟩ := (isCutVertIdx_iff_not_clique G c).mp hcut
            obtain ⟨hu, hv, _, _, _⟩ := (isCanonBlockRep_iff G u v).mp hrep
            have hin' : vertOfFirstIdx G hcf ∈
                edgeCliqueSet (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) := by
              rw [← firstVertOf_vertOfFirstIdx G hu, ← firstVertOf_vertOfFirstIdx G hv,
                inEdgeBlockIdx_iff] at hin
              obtain ⟨hcf', hmem⟩ := hin
              exact hmem
            have hdivx : x.1 / 2 = c := by omega
            have hdivy : (u * L + v) / L = u := by
              rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero]
            have hmody : (u * L + v) % L = v := by
              rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
            refine ⟨vertOfFirstIdx G hcf, ?_, ?_⟩
            · simp only [bag, show x.1 % 2 = 1 by omega, ↓reduceDIte, hdivx, hcf]; rfl
            · simp only [bag, show ¬(y.1 % 2 = 1) by omega, ↓reduceDIte,
                show y.1 / 2 = u * L + v by omega, hdivy, hmody, hu, hv, and_self]
              exact hin'
          · obtain ⟨c, _, u, huL, v, hvL, hcut, hrep, hin, hy, hx⟩ := (hmem_es _ _).mp hm
            obtain ⟨hcf, _⟩ := (isCutVertIdx_iff_not_clique G c).mp hcut
            obtain ⟨hu, hv, _, _, _⟩ := (isCanonBlockRep_iff G u v).mp hrep
            have hin' : vertOfFirstIdx G hcf ∈
                edgeCliqueSet (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) := by
              rw [← firstVertOf_vertOfFirstIdx G hu, ← firstVertOf_vertOfFirstIdx G hv,
                inEdgeBlockIdx_iff] at hin
              obtain ⟨hcf', hmem⟩ := hin
              exact hmem
            have hdivy : y.1 / 2 = c := by omega
            have hdivx : (u * L + v) / L = u := by
              rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero]
            have hmodx : (u * L + v) % L = v := by
              rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
            refine ⟨vertOfFirstIdx G hcf, ?_, ?_⟩
            · simp only [bag, show ¬(x.1 % 2 = 1) by omega, ↓reduceDIte,
                show x.1 / 2 = u * L + v by omega, hdivx, hmodx, hu, hv, and_self]
              exact hin'
            · simp only [bag, show y.1 % 2 = 1 by omega, ↓reduceDIte, hdivy, hcf]; rfl
        -- 1. Connectedness of `G.induced` from connectedness of `T`!
        have hconnG : G.induced.Connected := by
          have : Nonempty {v // v ∈ G.vertices} := (Nat.card_pos_iff.mp (by omega)).1
          refine ⟨fun a b => ?_⟩
          obtain ⟨a', haa'⟩ := hnb a
          obtain ⟨b', hbb'⟩ := hnb b
          obtain ⟨xa, _, hbaga⟩ := hbnode_ex haa'
          obtain ⟨xb, _, hbagb⟩ := hbnode_ex hbb'
          have hwalk_reach : ∀ {x y : {x // x ∈ vs}} (p : (⟨vs, es⟩ : Graph).induced.Walk x y),
              ∀ u ∈ bag x, ∀ v ∈ bag y, G.induced.Reachable u v := by
            intro x y p
            induction p with
            | nil =>
              intro u hu v hv
              by_cases huv : u = v
              · rw [huv]
              · exact (hbag_clique _ hu hv huv).reachable
            | @cons x z y hxz q ih =>
              intro u hu v hv
              obtain ⟨w, hwx, hwz⟩ := hbag_adj_inter hxz
              have h1 : G.induced.Reachable u w := by
                by_cases huw : u = w
                · rw [huw]
                · exact (hbag_clique x hu hwx huw).reachable
              exact h1.trans (ih w hwz v hv)
          obtain ⟨p⟩ := hT.connected xa xb
          exact hwalk_reach p a (hbaga ▸ Or.inl rfl) b (hbagb ▸ Or.inl rfl)
        -- Helper: if two distinct even nodes `x₁ ≠ x₂` share a vertex `z ∈ bag x₁ ∩ bag x₂`, then
        -- `2 * firstVertOf G z + 1 ∈ vs` is adjacent in `T` to both `x₁` and `x₂`!
        have hjoin_two_cliques : ∀ {x₁ x₂ : {x // x ∈ vs}} {z : {v // v ∈ G.vertices}},
            x₁.1 % 2 = 0 → x₂.1 % 2 = 0 → x₁ ≠ x₂ → z ∈ bag x₁ → z ∈ bag x₂ →
            ∃ cz : {x // x ∈ vs}, cz.1 = 2 * firstVertOf G z + 1 ∧
              (⟨vs, es⟩ : Graph).induced.Adj x₁ cz ∧ (⟨vs, es⟩ : Graph).induced.Adj cz x₂ := by
          intro x₁ x₂ z he1 he2 hne hz1 hz2
          have hparse (x : {x // x ∈ vs}) (he : x.1 % 2 = 0) :
              ∃ u < L, ∃ v < L, isCanonBlockRep G u v = true ∧ x.1 = 2 * (u * L + v) ∧
                ∃ (hu : graphIsFirstVert G u = true) (hv : graphIsFirstVert G v = true),
                  bag x = edgeCliqueSet (vertOfFirstIdx G hu) (vertOfFirstIdx G hv) := by
            rcases (hmem_vs x.1).mp x.2 with ⟨_, _, _, hx⟩ | ⟨u, huL, v, hvL, hrep, hx⟩
            · omega
            · obtain ⟨hu, hv, _, _, _⟩ := (isCanonBlockRep_iff G u v).mp hrep
              have hdiv : (u * L + v) / L = u := by
                rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hvL, Nat.add_zero]
              have hmod : (u * L + v) % L = v := by
                rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hvL]
              refine ⟨u, huL, v, hvL, hrep, hx, hu, hv, ?_⟩
              simp only [bag, show ¬(x.1 % 2 = 1) by omega, ↓reduceDIte,
                show x.1 / 2 = u * L + v by omega, hdiv, hmod, hu, hv, and_self]
          obtain ⟨u₁, hu₁L, v₁, hv₁L, hrep₁, hx₁, hu₁, hv₁, hbag₁⟩ := hparse x₁ he1
          obtain ⟨u₂, hu₂L, v₂, hv₂L, hrep₂, hx₂, hu₂, hv₂, hbag₂⟩ := hparse x₂ he2
          obtain ⟨_, _, hlt₁, hadj₁, _⟩ := (isCanonBlockRep_iff G u₁ v₁).mp hrep₁
          obtain ⟨_, _, hlt₂, hadj₂, _⟩ := (isCanonBlockRep_iff G u₂ v₂).mp hrep₂
          have hbag_ne : bag x₁ ≠ bag x₂ := by
            intro hbeq
            -- Both `(u₁, v₁)` and `(u₂, v₂)` are the unique two smallest indices in `bag x₁`!
            have hcard2 : 2 ≤ (bag x₁).ncard := by
              rw [hbag₁]
              have hsub : ({vertOfFirstIdx G hu₁, vertOfFirstIdx G hv₁} : Set _) ⊆
                  edgeCliqueSet (vertOfFirstIdx G hu₁) (vertOfFirstIdx G hv₁) := fun w hw => by
                rcases hw with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
              have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
              rwa [Set.ncard_pair hadj₁.ne] at h2
            obtain ⟨_, _, huniq⟩ := existsUnique_two_smallest_indices (bag x₁) hcard2
            obtain ⟨_, _, _, _, hmin₁⟩ := (isCanonBlockRep_iff G u₁ v₁).mp hrep₁
            obtain ⟨_, _, _, _, hmin₂⟩ := (isCanonBlockRep_iff G u₂ v₂).mp hrep₂
            have hp1 : (u₁, v₁) = (u₂, v₂) := by
              have h1 := huniq (u₁, v₁) ⟨hu₁, hv₁, hlt₁, hbag₁ ▸ Or.inl rfl,
                hbag₁ ▸ Or.inr (Or.inl rfl), fun w hw => by
                  by_cases h : firstVertOf G w = u₁
                  · exact Or.inl h
                  · exact Or.inr (hmin₁ w (hbag₁ ▸ hw) h)⟩
              have h2 := huniq (u₂, v₂) ⟨hu₂, hv₂, hlt₂, hbeq ▸ hbag₂ ▸ Or.inl rfl,
                hbeq ▸ hbag₂ ▸ Or.inr (Or.inl rfl), fun w hw => by
                  by_cases h : firstVertOf G w = u₂
                  · exact Or.inl h
                  · exact Or.inr (hmin₂ w (hbag₂ ▸ hbeq ▸ hw) h)⟩
              exact h1.trans h2.symm
            have h1 : u₁ = u₂ := congrArg Prod.fst hp1
            have h2 : v₁ = v₂ := congrArg Prod.snd hp1
            exact hne (Subtype.ext (by rw [hx₁, hx₂, h1, h2]))
          -- Pick `w₁ ∈ bag x₁ \ {z}` and `w₂ ∈ bag x₂ \ {z}`; they cannot be adjacent!
          have hex1 : ∃ w₁ ∈ bag x₁, w₁ ≠ z := by
            by_cases h : vertOfFirstIdx G hu₁ = z
            · exact ⟨vertOfFirstIdx G hv₁, hbag₁ ▸ Or.inr (Or.inl rfl), h ▸ hadj₁.ne'⟩
            · exact ⟨vertOfFirstIdx G hu₁, hbag₁ ▸ Or.inl rfl, h⟩
          have hex2 : ∃ w₂ ∈ bag x₂, w₂ ≠ z := by
            by_cases h : vertOfFirstIdx G hu₂ = z
            · exact ⟨vertOfFirstIdx G hv₂, hbag₂ ▸ Or.inr (Or.inl rfl), h ▸ hadj₂.ne'⟩
            · exact ⟨vertOfFirstIdx G hu₂, hbag₂ ▸ Or.inl rfl, h⟩
          obtain ⟨w₁, hw₁, hw₁z⟩ := hex1
          obtain ⟨w₂, hw₂, hw₂z⟩ := hex2
          have hzw₁ : G.induced.Adj z w₁ := hbag_clique x₁ hz1 hw₁ hw₁z.symm
          have hzw₂ : G.induced.Adj z w₂ := hbag_clique x₂ hz2 hw₂ hw₂z.symm
          have hnot_adj : ¬G.induced.Adj w₁ w₂ := by
            intro hadj12
            have hw₂_in1 : w₂ ∈ bag x₁ := by
              have hset1 : edgeCliqueSet z w₁ = bag x₁ := by
                rw [hbag₁]; exact edgeCliqueSet_eq_of_diamond_free hdf hadj₁ (hbag₁ ▸ hz1)
                  (hbag₁ ▸ hw₁) hw₁z.symm
              rw [← hset1]
              exact Or.inr (Or.inr ⟨hzw₂, hadj12⟩)
            have heq1 : edgeCliqueSet z w₂ = bag x₁ := by
              rw [hbag₁]; exact edgeCliqueSet_eq_of_diamond_free hdf hadj₁ (hbag₁ ▸ hz1)
                (hbag₁ ▸ hw₂_in1) hw₂z.symm
            have heq2 : edgeCliqueSet z w₂ = bag x₂ := by
              rw [hbag₂]; exact edgeCliqueSet_eq_of_diamond_free hdf hadj₂ (hbag₂ ▸ hz2)
                (hbag₂ ▸ hw₂) hw₂z.symm
            exact hbag_ne (heq1.symm.trans heq2)
          have hnotcl : ¬G.induced.IsClique (G.induced.neighborSet z) := fun hcl =>
            hnot_adj (hcl hzw₁ hzw₂ (fun heq => by
              subst heq
              have heq1 : edgeCliqueSet z w₁ = bag x₁ := by
                rw [hbag₁]; exact edgeCliqueSet_eq_of_diamond_free hdf hadj₁ (hbag₁ ▸ hz1)
                  (hbag₁ ▸ hw₁) hw₁z.symm
              have heq2 : edgeCliqueSet z w₁ = bag x₂ := by
                rw [hbag₂]; exact edgeCliqueSet_eq_of_diamond_free hdf hadj₂ (hbag₂ ▸ hz2)
                  (hbag₂ ▸ hw₂) hw₂z.symm
              exact hbag_ne (heq1.symm.trans heq2)))
          have hcut : isCutVertIdx G (firstVertOf G z) = true :=
            (isCutVertIdx_iff_not_clique G _).mpr ⟨graphIsFirstVert_firstVertOf G z, by
              rwa [vertOfFirstIdx_firstVertOf]⟩
          have hcz_mem : 2 * firstVertOf G z + 1 ∈ vs :=
            (hmem_vs _).mpr (Or.inl ⟨firstVertOf G z, firstVertOf_lt G z, hcut, rfl⟩)
          let cz : {x // x ∈ vs} := ⟨2 * firstVertOf G z + 1, hcz_mem⟩
          have hin1 : inEdgeBlockIdx G u₁ v₁ (firstVertOf G z) = true := by
            rw [← firstVertOf_vertOfFirstIdx G hu₁, ← firstVertOf_vertOfFirstIdx G hv₁,
              inEdgeBlockIdx_iff]
            exact ⟨graphIsFirstVert_firstVertOf G z, by
              rw [vertOfFirstIdx_firstVertOf, ← hbag₁]; exact hz1⟩
          have hin2 : inEdgeBlockIdx G u₂ v₂ (firstVertOf G z) = true := by
            rw [← firstVertOf_vertOfFirstIdx G hu₂, ← firstVertOf_vertOfFirstIdx G hv₂,
              inEdgeBlockIdx_iff]
            exact ⟨graphIsFirstVert_firstVertOf G z, by
              rw [vertOfFirstIdx_firstVertOf, ← hbag₂]; exact hz2⟩
          refine ⟨cz, rfl, ?_, ?_⟩
          · rw [Graph.induced_adj]
            exact ⟨by simp only [cz]; omega, Or.inr ((hmem_es _ _).mpr
              ⟨firstVertOf G z, firstVertOf_lt G z, u₁, hu₁L, v₁, hv₁L, hcut, hrep₁, hin1,
                rfl, hx₁⟩)⟩
          · rw [Graph.induced_adj]
            exact ⟨by simp only [cz]; omega, Or.inl ((hmem_es _ _).mpr
              ⟨firstVertOf G z, firstVertOf_lt G z, u₂, hu₂L, v₂, hv₂L, hcut, hrep₂, hin2,
                rfl, hx₂⟩)⟩
        -- 2. Every block `B` of `G.induced` is a clique!
        refine ⟨hconnG, fun B hBlk => ?_⟩
        by_cases hB1 : B.ncard ≤ 1
        · intro a ha b hb hab
          have : B.ncard = 1 := by
            have := (Set.ncard_pos (Set.toFinite B)).mpr hBlk.nonempty; omega
          obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp this
          rw [hx] at ha hb
          exact absurd (ha.trans hb.symm) hab
        · -- `B` has `≥ 2` vertices and is connected, so it contains an edge `{u, v}`!
          have hB2 : 2 ≤ B.ncard := by omega
          obtain ⟨u, huB⟩ := hBlk.nonempty
          have hex_other : ∃ z ∈ B, z ≠ u := by
            by_contra h; push Not at h
            have hsub : B ⊆ {u} := fun z hz => h z hz
            have := Set.ncard_le_ncard hsub (Set.finite_singleton u)
            rw [Set.ncard_singleton] at this; omega
          obtain ⟨z₀, hz₀B, hz₀u⟩ := hex_other
          obtain ⟨p₀⟩ := hBlk.connected ⟨u, huB⟩ ⟨z₀, hz₀B⟩
          have hex_edge : ∃ v ∈ B, G.induced.Adj u v := by
            cases hp₀ : p₀ with
            | nil => exact absurd rfl hz₀u
            | @cons _ v _ huv _ => exact ⟨v.1, v.2, huv⟩
          obtain ⟨v, hvB, huv⟩ := hex_edge
          -- Prove `B ⊆ edgeCliqueSet u v`!
          suffices hsub : B ⊆ edgeCliqueSet u v from (hdf u v huv).subset hsub
          by_contra hnot_sub
          rw [Set.not_subset] at hnot_sub
          obtain ⟨w, hwB, hw_not⟩ := hnot_sub
          obtain ⟨x₀, he₀, hbag₀⟩ := hbnode_ex huv
          obtain ⟨w', hww'⟩ := hnb w
          obtain ⟨xw, hew, hbagw⟩ := hbnode_ex hww'
          have hne_x : x₀ ≠ xw := fun h => hw_not (by rw [← hbag₀, h, hbagw]; exact Or.inl rfl)
          -- Look at the first step after `x₀` on the unique path in `T` from `x₀` to `xw`:
          -- since `x₀` is even and every edge joins odd to even, the next vertex `cnode` is odd!
          cases hpT : hT.uniquePath x₀ xw with
          | nil => exact absurd rfl hne_x
          | @cons _ cnode _ hx₀c qT =>
            have hcnode_odd : ∃ c < L, isCutVertIdx G c = true ∧ cnode.1 = 2 * c + 1 := by
              rw [Graph.induced_adj] at hx₀c
              rcases hx₀c.2 with hm | hm
              · obtain ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ := (hmem_es _ _).mp hm; omega
              · obtain ⟨c, hcL, _, _, _, _, hcut, _, _, hb, _⟩ := (hmem_es _ _).mp hm
                exact ⟨c, hcL, hcut, hb⟩
            obtain ⟨c, _, hcut, hcnode_val⟩ := hcnode_odd
            obtain ⟨hcf, _⟩ := (isCutVertIdx_iff_not_clique G c).mp hcut
            let cv : {v // v ∈ G.vertices} := vertOfFirstIdx G hcf
            have hcv_in0 : cv ∈ edgeCliqueSet u v := by
              obtain ⟨z, hz0, hzc⟩ := hbag_adj_inter hx₀c
              have hdivc : cnode.1 / 2 = c := by omega
              simp only [bag, show cnode.1 % 2 = 1 by omega, ↓reduceDIte, hdivc, hcf,
                Set.mem_singleton_iff] at hzc
              rw [← hbag₀]
              change vertOfFirstIdx G hcf ∈ bag x₀
              rw [← hzc]; exact hz0
            have hw_ne_cv : w ≠ cv := fun h => hw_not (h ▸ hcv_in0)
            -- Pick `a ∈ {u, v}` with `a ≠ cv`!
            have ha_ex : ∃ a ∈ B, a ∈ edgeCliqueSet u v ∧ a ≠ cv := by
              by_cases hu_cv : u = cv
              · exact ⟨v, hvB, Or.inr (Or.inl rfl), hu_cv ▸ huv.ne'⟩
              · exact ⟨u, huB, Or.inl rfl, hu_cv⟩
            obtain ⟨a, haB, ha0, ha_ne_cv⟩ := ha_ex
            -- Every walk in `G.induced` from `a` to `w` MUST pass through `cv`!
            have hmust_visit : ∀ p : G.induced.Walk a w, cv ∈ p.support := by
              intro p
              by_contra hno_cv
              -- Lift `p` to a walk in `T` from `x₀` to `xw` avoiding `cnode`!
              have hlift : ∀ {y z : {v // v ∈ G.vertices}} (r : G.induced.Walk y z),
                  cv ∉ r.support →
                  ∀ {xy xz : {x // x ∈ vs}}, xy.1 % 2 = 0 → xz.1 % 2 = 0 →
                    y ∈ bag xy → z ∈ bag xz →
                    ∃ t : (⟨vs, es⟩ : Graph).induced.Walk xy xz, cnode ∉ t.support := by
                intro y z r
                induction r with
                | @nil y =>
                  intro hnoc xy xz hex_y hex_z hy hz
                  by_cases hxy : xy = xz
                  · subst hxy
                    refine ⟨.nil, ?_⟩
                    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
                    intro heq; have := congrArg Subtype.val heq; omega
                  · obtain ⟨cz, hcz_val, h1, h2⟩ := hjoin_two_cliques hex_y hex_z hxy hy hz
                    have hne_c : cz ≠ cnode := fun heq => by
                      have hval := congrArg Subtype.val heq
                      rw [hcz_val, hcnode_val] at hval
                      have hidx : firstVertOf G y = c := by omega
                      have hy_eq : y = cv := firstVertOf_injective G
                        (hidx.trans (firstVertOf_vertOfFirstIdx G hcf).symm)
                      exact hnoc (by simp [hy_eq])
                    refine ⟨.cons h1 (.cons h2 .nil), ?_⟩
                    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                      List.mem_cons, List.not_mem_nil, or_false, not_or]
                    exact ⟨fun h => by have := congrArg Subtype.val h; omega,
                      hne_c.symm, fun h => by have := congrArg Subtype.val h; omega⟩
                | @cons y y' z hyy' r' ih =>
                  intro hnoc xy xz hex_y hex_z hy hz
                  have hy_ne : y ≠ cv := fun h => hnoc (by simp [h])
                  have hr'_no : cv ∉ r'.support := fun h => hnoc (List.mem_cons_of_mem _ h)
                  obtain ⟨xe, hex_e, hbage⟩ := hbnode_ex hyy'
                  obtain ⟨t2, ht2⟩ := ih hr'_no hex_e hex_z (hbage ▸ Or.inr (Or.inl rfl)) hz
                  by_cases hxye : xy = xe
                  · exact ⟨hxye ▸ t2, by subst hxye; exact ht2⟩
                  · obtain ⟨cz, hcz_val, h1, h2⟩ :=
                      hjoin_two_cliques hex_y hex_e hxye hy (hbage ▸ Or.inl rfl)
                    have hne_c : cz ≠ cnode := fun heq => by
                      have hval := congrArg Subtype.val heq
                      rw [hcz_val, hcnode_val] at hval
                      have hidx : firstVertOf G y = c := by omega
                      exact hy_ne (firstVertOf_injective G
                        (hidx.trans (firstVertOf_vertOfFirstIdx G hcf).symm))
                    refine ⟨.cons h1 (.cons h2 t2), ?_⟩
                    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
                    exact ⟨fun h => by have := congrArg Subtype.val h; omega, hne_c.symm, ht2⟩
              obtain ⟨t, ht_no⟩ := hlift p hno_cv he₀ hew (hbag₀ ▸ ha0) (hbagw ▸ Or.inl rfl)
              have hpath_eq : t.bypass = hT.uniquePath x₀ xw :=
                hT.uniquePath_eq_of_isPath t.bypass_isPath
              have hc_in : cnode ∈ (hT.uniquePath x₀ xw).support := by
                rw [hpT, SimpleGraph.Walk.support_cons]
                exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
              rw [← hpath_eq] at hc_in
              exact ht_no (SimpleGraph.Walk.support_bypass_subset_support t hc_in)
            -- Since `G.induced.induce B` is connected, there is a walk in `B` from `a` to `w`;
            -- its mapped walk in `G.induced` visits `cv`, so `cv ∈ B`, and every walk in `B`
            -- from `a` to `w` visits `cv` — contradicting `hBlk.not_isCutVertex`!
            obtain ⟨pB⟩ := hBlk.connected ⟨a, haB⟩ ⟨w, hwB⟩
            have hcv_supp : cv ∈ pB.support.map (SimpleGraph.Embedding.induce B).toHom :=
              (SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce B).toHom pB) ▸
                hmust_visit (pB.map (SimpleGraph.Embedding.induce B).toHom)
            rw [List.mem_map] at hcv_supp
            obtain ⟨⟨cv', hcv'B⟩, _, hcv'_eq⟩ := hcv_supp
            have hcvB : cv ∈ B := hcv'_eq ▸ hcv'B
            have hcutB : (G.induced.induce B).IsCutVertex ⟨cv, hcvB⟩ := by
              rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
              refine ⟨⟨a, haB⟩, ⟨w, hwB⟩, Subtype.coe_ne_coe.mp ha_ne_cv,
                Subtype.coe_ne_coe.mp hw_ne_cv, ⟨pB⟩, fun q => ?_⟩
              have hmem : cv ∈ q.support.map (SimpleGraph.Embedding.induce B).toHom :=
                (SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce B).toHom q) ▸
                  hmust_visit (q.map (SimpleGraph.Embedding.induce B).toHom)
              rw [List.mem_map] at hmem
              obtain ⟨z, hz, hzeq⟩ := hmem
              have : z = ⟨cv, hcvB⟩ := Subtype.ext hzeq
              exact this ▸ hz
            exact hBlk.not_isCutVertex ⟨cv, hcvB⟩ hcutB
      · -- Forward direction
        intro hB
        refine ⟨⟨hallNb_iff.mpr fun u => ?_, hdf_iff.mpr fun u v huv => ?_⟩,
          blockCutTreeGraph_isTree hB⟩
        · have hex : ∃ w : {x // x ∈ G.vertices}, w ≠ u := by
            by_contra h; push Not at h
            have _ : Subsingleton {x // x ∈ G.vertices} := ⟨fun a b => (h a).trans (h b).symm⟩
            have : Nat.card {x // x ∈ G.vertices} ≤ 1 := by
              rw [Nat.card_eq_fintype_card]
              exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
            omega
          obtain ⟨w, hwne⟩ := hex
          obtain ⟨p⟩ := hB.1 u w
          cases hp : p with
          | nil => exact absurd rfl hwne
          | @cons _ v _ huv _ => exact ⟨v, huv⟩
        · obtain ⟨B, ⟨_, _, hBeq⟩, _⟩ := block_of_adj_eq_closedCommonNeighbors hB huv
          change G.induced.IsClique {x | x = u ∨ x = v ∨ (G.induced.Adj u x ∧ G.induced.Adj v x)}
          rw [← hBeq]
          exact hB.2 B.1 B.2

/-! ### Part 4: Theorem 3 — Block Graph Canonization and Isomorphism in `L` (`main.tex:538-543`) -/

/-- **Theorem 3 (`main.tex:538-543`)**: deterministic logarithmic-space block-graph canonization
computed as the labelled-tree canon of the block-cut tree `blockCutTreeGraph G`. -/
@[expose]
def blockGraphCanon (G : Graph) : List Bool :=
  coloredTreeCanon (blockCutTreeGraph G).1 (blockCutTreeGraph G).2

/-- **Theorem 3 (LogSpace bound)**: `blockGraphCanon` is computable in deterministic logarithmic
space. -/
theorem blockGraphCanon_computableInLogSpace :
    ComputableInLogSpace blockGraphCanon encGraph encBits :=
  coloredTreeCanon_computableInLogSpace.comp' blockCutTreeGraph_computableInLogSpace

/-- **Theorem 3 (Completeness)**: `blockGraphCanon` is a complete isomorphism invariant for finite
block graphs. -/
theorem blockGraphCanon_completeInvariant {G₁ G₂ : Graph}
    (hB₁ : IsBlockGraph G₁.induced) (hB₂ : IsBlockGraph G₂.induced) :
    blockGraphCanon G₁ = blockGraphCanon G₂ ↔ Nonempty (G₁.induced ≃g G₂.induced) := by
  unfold blockGraphCanon
  have hT₁ := blockCutTreeGraph_isTree hB₁
  have hT₂ := blockCutTreeGraph_isTree hB₂
  obtain ⟨ψ₁, hlab₁⟩ := blockCutTreeGraph_iso hB₁
  obtain ⟨ψ₂, hlab₂⟩ := blockCutTreeGraph_iso hB₂
  rw [coloredTreeCanon_completeInvariant hT₁ hT₂,
    blockGraph_iso_iff_labelledBlockCutTree_iso hB₁ hB₂]
  constructor
  · rintro ⟨φ, hcol⟩
    refine ⟨(ψ₁.symm.trans φ).trans ψ₂, fun x => ?_⟩
    simp only [RelIso.trans_apply]
    rw [hlab₂, hcol, ← hlab₁, ψ₁.apply_symm_apply]
  · rintro ⟨ψ, hlab⟩
    refine ⟨(ψ₁.trans ψ).trans ψ₂.symm, fun v => ?_⟩
    simp only [RelIso.trans_apply]
    rw [← hlab₂, ψ₂.apply_symm_apply, hlab, hlab₁]

/-- **Block Graph Isomorphism** decision problem on `encGraphIsomorphism` (`main.tex:538-543`). -/
@[expose]
def BlockGraphIsomorphism : Set GraphIsomorphismInstance :=
  {x | IsBlockGraph x.first.induced ∧ IsBlockGraph x.second.induced ∧
    Nonempty (x.first.induced ≃g x.second.induced)}

/-- **Theorem 3 (`main.tex:538-543`)**: Block Graph Isomorphism belongs to deterministic
logarithmic space `Cslib.Complexity.L encGraphIsomorphism`. -/
theorem blockGraphIsomorphism_mem_L :
    BlockGraphIsomorphism ∈ Cslib.Complexity.L encGraphIsomorphism := by
  let dec : GraphIsomorphismInstance → Bool := fun x =>
    isBlockGraphBool x.first && isBlockGraphBool x.second &&
      decide (blockGraphCanon x.first = blockGraphCanon x.second)
  refine ⟨dec, ?_, fun x => ?_⟩
  · have hB1 := isBlockGraphBool_inSpace.computableInLogSpace.comp' graphIso_first_logSpace
    have hB2 := isBlockGraphBool_inSpace.computableInLogSpace.comp' graphIso_second_logSpace
    have heq := eqBits_computableInLogSpace
      (blockGraphCanon_computableInLogSpace.comp' graphIso_first_logSpace)
      (blockGraphCanon_computableInLogSpace.comp' graphIso_second_logSpace)
    exact (budget_and
      (budget_and (hB1.inSpace_of_length_log ⟨1, fun _ => by simp⟩)
        (hB2.inSpace_of_length_log ⟨1, fun _ => by simp⟩))
      (heq.inSpace_of_length_log ⟨1, fun _ => by simp⟩)).computableInLogSpace
  · simp only [BlockGraphIsomorphism, Set.mem_ofPred_eq, dec, Bool.and_eq_true,
      isBlockGraphBool_eq_true_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, hiso⟩
      exact ⟨⟨h1, h2⟩, (blockGraphCanon_completeInvariant h1 h2).mpr hiso⟩
    · rintro ⟨⟨h1, h2⟩, hcan⟩
      exact ⟨h1, h2, (blockGraphCanon_completeInvariant h1 h2).mp hcan⟩

/-- Non-vacuity witness for `BlockGraphIsomorphism`: two differently labelled 4-vertex paw graphs
(a triangle glued to a pendant edge at a cut vertex) are isomorphic block graphs. -/
theorem blockGraphIsomorphism_witness :
    (⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 0), (2, 3)]⟩,
      ⟨[10, 20, 30, 40], [(10, 20), (20, 40), (40, 10), (10, 30)]⟩⟩ :
      GraphIsomorphismInstance) ∈ BlockGraphIsomorphism := by
  let G₁ : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 0), (2, 3)]⟩
  let G₂ : Graph := ⟨[10, 20, 30, 40], [(10, 20), (20, 40), (40, 10), (10, 30)]⟩
  let v0 : {x // x ∈ G₁.vertices} := ⟨0, by simp [G₁]⟩
  let v1 : {x // x ∈ G₁.vertices} := ⟨1, by simp [G₁]⟩
  let v2 : {x // x ∈ G₁.vertices} := ⟨2, by simp [G₁]⟩
  let v3 : {x // x ∈ G₁.vertices} := ⟨3, by simp [G₁]⟩
  have h01 : G₁.induced.Adj v0 v1 := ⟨by decide, Or.inl (by simp [G₁, v0, v1])⟩
  have h12 : G₁.induced.Adj v1 v2 := ⟨by decide, Or.inl (by simp [G₁, v1, v2])⟩
  have h23 : G₁.induced.Adj v2 v3 := ⟨by decide, Or.inl (by simp [G₁, v2, v3])⟩
  have hconn1 : G₁.induced.Connected := by
    have : Nonempty {x // x ∈ G₁.vertices} := ⟨v0⟩
    have hto : ∀ u : {x // x ∈ G₁.vertices}, G₁.induced.Reachable v0 u := fun ⟨u, hu⟩ => by
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by simpa [G₁] using hu) with
        rfl | rfl | rfl | rfl
      · rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact ⟨fun a b => (hto a).symm.trans (hto b)⟩
  have hmust2 : ∀ {a : {x // x ∈ G₁.vertices}}, a.1 = 0 ∨ a.1 = 1 →
      ∀ p : G₁.induced.Walk v3 a, v2 ∈ p.support := by
    intro a ha p
    cases p with
    | nil => rcases ha with h | h <;> simp [v3] at h
    | @cons _ y _ h3y q =>
      have hy2 : y = v2 := by
        rcases y with ⟨y, hy⟩
        change (3 : ℕ) ≠ y ∧ ((3, y) ∈ G₁.edges ∨ (y, 3) ∈ G₁.edges) at h3y
        rcases (show y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 by simpa [G₁] using hy) with
          rfl | rfl | rfl | rfl
        · simp [G₁] at h3y
        · simp [G₁] at h3y
        · rfl
        · simp [G₁] at h3y
      subst hy2
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
  have hB1 : IsBlockGraph G₁.induced := by
    refine ⟨hconn1, fun B hBlk ⟨a, ha⟩ haB ⟨b, hb⟩ hbB hab => ?_⟩
    change a ≠ b ∧ ((a, b) ∈ G₁.edges ∨ (b, a) ∈ G₁.edges)
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by simpa [G₁] using ha) with
      rfl | rfl | rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by simpa [G₁] using hb) with
      rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl hab
      | (simp [G₁]; done)
      | (exfalso
         have h3B : v3 ∈ B := by first | exact haB | exact hbB
         have h01B : ∃ x ∈ B, x.1 = 0 ∨ x.1 = 1 := by
           first | exact ⟨⟨0, ha⟩, haB, Or.inl rfl⟩ | exact ⟨⟨1, ha⟩, haB, Or.inr rfl⟩
                 | exact ⟨⟨0, hb⟩, hbB, Or.inl rfl⟩ | exact ⟨⟨1, hb⟩, hbB, Or.inr rfl⟩
         obtain ⟨x, hxB, hx01⟩ := h01B
         obtain ⟨pB⟩ := hBlk.connected ⟨v3, h3B⟩ ⟨x, hxB⟩
         have h2supp : v2 ∈ pB.support.map (SimpleGraph.Embedding.induce B).toHom :=
           (SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce B).toHom pB) ▸
             hmust2 hx01 (pB.map (SimpleGraph.Embedding.induce B).toHom)
         rw [List.mem_map] at h2supp
         obtain ⟨⟨y, hyB⟩, _, hy2⟩ := h2supp
         have h2B : v2 ∈ B := hy2 ▸ hyB
         have hcut : (G₁.induced.induce B).IsCutVertex ⟨v2, h2B⟩ := by
           rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
           refine ⟨⟨v3, h3B⟩, ⟨x, hxB⟩, by simp [v3, v2], by
             rcases hx01 with h | h <;> intro heq <;>
               (have := congrArg (fun z : B => z.1.1) heq; simp [v2] at this; omega),
             ⟨pB⟩, fun q => ?_⟩
           have hm : v2 ∈ q.support.map (SimpleGraph.Embedding.induce B).toHom :=
             (SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce B).toHom q) ▸
               hmust2 hx01 (q.map (SimpleGraph.Embedding.induce B).toHom)
           rw [List.mem_map] at hm
           obtain ⟨z, hz, hzeq⟩ := hm
           exact (show z = ⟨v2, h2B⟩ from Subtype.ext hzeq) ▸ hz
         exact hBlk.not_isCutVertex ⟨v2, h2B⟩ hcut)
  let f : {x // x ∈ G₁.vertices} → {x // x ∈ G₂.vertices} := fun x =>
    if x.1 = 0 then ⟨20, by simp [G₂]⟩
    else if x.1 = 1 then ⟨40, by simp [G₂]⟩
    else if x.1 = 2 then ⟨10, by simp [G₂]⟩
    else ⟨30, by simp [G₂]⟩
  let g : {x // x ∈ G₂.vertices} → {x // x ∈ G₁.vertices} := fun y =>
    if y.1 = 20 then ⟨0, by simp [G₁]⟩
    else if y.1 = 40 then ⟨1, by simp [G₁]⟩
    else if y.1 = 10 then ⟨2, by simp [G₁]⟩
    else ⟨3, by simp [G₁]⟩
  have hφ : G₁.induced ≃g G₂.induced :=
    ⟨⟨f, g, fun ⟨x, hx⟩ => by
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by simpa [G₁] using hx) with
        rfl | rfl | rfl | rfl <;> rfl,
      fun ⟨y, hy⟩ => by
      rcases (show y = 10 ∨ y = 20 ∨ y = 30 ∨ y = 40 by simpa [G₂] using hy) with
        rfl | rfl | rfl | rfl <;> rfl⟩,
      fun {a b} => by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        change (f ⟨a, ha⟩).1 ≠ (f ⟨b, hb⟩).1 ∧
            (((f ⟨a, ha⟩).1, (f ⟨b, hb⟩).1) ∈ G₂.edges ∨
              ((f ⟨b, hb⟩).1, (f ⟨a, ha⟩).1) ∈ G₂.edges) ↔
          a ≠ b ∧ ((a, b) ∈ G₁.edges ∨ (b, a) ∈ G₁.edges)
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by simpa [G₁] using ha) with
          rfl | rfl | rfl | rfl <;>
        rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by simpa [G₁] using hb) with
          rfl | rfl | rfl | rfl <;>
        simp [f, G₁, G₂]⟩
  have hB2 : IsBlockGraph G₂.induced := by
    have : Nonempty {x // x ∈ G₂.vertices} := ⟨hφ v0⟩
    refine ⟨⟨fun a b => by simpa using (hB1.1 (hφ.symm a) (hφ.symm b)).map hφ.toHom⟩,
      fun B hBlk x hx y hy hxy => ?_⟩
    have hBlk1 : G₁.induced.IsBlock (hφ.symm '' B) :=
      (iso_preserves_blockCut_structure hφ.symm).2.1 B |>.mp hBlk
    have hcl1 := hB1.2 _ hBlk1 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (hφ.symm.injective.ne hxy)
    exact hφ.symm.map_rel_iff.mp hcl1
  exact ⟨hB1, hB2, ⟨hφ⟩⟩


end Papers.arxiv_2408_10338
