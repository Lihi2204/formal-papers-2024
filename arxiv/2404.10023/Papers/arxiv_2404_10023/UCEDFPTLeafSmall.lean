module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCEDFPTLeaf
public import Papers.arxiv_2404_10023.PolyTimeHelpers
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Small-Order and Degree-`≤ 2` Leaf Tiling Solvers for `UCED` (`arXiv:2404.10023`, §5.3)

This module proves exactness of the two base component-tiling subroutines for the `UCED` leaf
solver:
- `canTileSmall6` for components of order `|V(H)| ≤ 6`,
- `canTileMaxDeg2` for connected components of maximum degree `Δ(H) ≤ 2`,
along with shared `HasSpanningUniformCluster` partition helpers.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity SimpleGraph Finset

/-! ### Section 1: Shared Partition Helpers -/

theorem card_vertices_eq_length {H : Graph} (hnd : H.vertices.Nodup) :
    Fintype.card {v // v ∈ H.vertices} = H.vertices.length := by
  classical
  let e : {v // v ∈ H.vertices} ≃ {v // v ∈ H.vertices.toFinset} :=
    { toFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
      invFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, List.toFinset_card_of_nodup hnd]

theorem hasSpanningUniformCluster_self_iff {V : Type*} [Fintype V] {H : SimpleGraph V} :
    HasSpanningUniformCluster H (Fintype.card V) ↔ ∀ x y : V, x ≠ y → H.Adj x y := by
  classical
  constructor
  · rintro ⟨K, hKH, _, hpart⟩ x y hxy
    obtain ⟨C, _, hCcard, hCclq, _⟩ := hpart x
    have hCuniv : C = Finset.univ := Finset.eq_univ_of_card C hCcard
    exact hKH (hCclq x (hCuniv ▸ Finset.mem_univ x) y (hCuniv ▸ Finset.mem_univ y) hxy)
  · intro hall
    refine ⟨⊤, fun x y hxy => hall x y hxy, ?_, ?_⟩
    · rw [isUniformClusterGraph_iff_cluster_and_regular]
      refine ⟨isClusterGraph_iff_adj_trans.mpr fun _ _ _ hxz _ _ => hxz, fun u v => ?_⟩
      simp
    · intro v
      refine ⟨Finset.univ, Finset.mem_univ v, Finset.card_univ, fun _ _ _ _ hxy => hxy,
        fun _ _ _ _ => Finset.mem_univ _⟩

theorem hasSpanningUniformCluster_of_partition {V : Type*} [Fintype V]
    {H : SimpleGraph V} {c : ℕ} (cid : V → ℕ)
    (hfib : ∀ v : V, (Finset.univ.filter fun w : V => cid w = cid v).card = c)
    (hclq : ∀ x y : V, x ≠ y → cid x = cid y → H.Adj x y) :
    HasSpanningUniformCluster H c := by
  classical
  let K : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ cid x = cid y
      symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  refine ⟨K, fun x y ⟨hne, h⟩ => hclq x y hne h, ?_, ?_⟩
  · rw [isUniformClusterGraph_iff_cluster_and_regular]
    refine ⟨isClusterGraph_iff_adj_trans.mpr fun _ _ _ hxz hxy hyz => ⟨hxz, hxy.2.trans hyz.2⟩,
      ?_⟩
    intro u v
    have hdeg : ∀ x : V, K.degree x = c - 1 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hf := hfib x
      have heq : (Finset.univ.filter fun w : V => cid w = cid x) =
          insert x (K.neighborFinset x) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset, K]
        constructor
        · intro hw; by_cases hwx : w = x
          · exact Or.inl hwx
          · exact Or.inr ⟨Ne.symm hwx, hw.symm⟩
        · rintro (rfl | ⟨_, hw⟩)
          · rfl
          · exact hw.symm
      rw [heq, Finset.card_insert_of_notMem (by simp)] at hf
      omega
    rw [hdeg u, hdeg v]
  · intro v
    refine ⟨Finset.univ.filter fun w : V => cid w = cid v, by simp, hfib v,
      fun x hx y hy hxy => ⟨hxy,
        (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm⟩,
      fun x hx y hxy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hxy.2.symm.trans (Finset.mem_filter.mp hx).2⟩⟩

theorem hasSpanningUniformCluster_dvd {V : Type*} [Fintype V]
    {H : SimpleGraph V} {c : ℕ} (h : HasSpanningUniformCluster H c) :
    c ∣ Fintype.card V := by
  classical
  rcases h with ⟨K, _, _, hpart⟩
  let C_of : V → Finset V := fun v => (hpart v).choose
  have hC_mem : ∀ v, v ∈ C_of v := fun v => (hpart v).choose_spec.1
  have hC_card : ∀ v, (C_of v).card = c := fun v => (hpart v).choose_spec.2.1
  have hC_clq : ∀ v, ∀ x ∈ C_of v, ∀ y ∈ C_of v, x ≠ y → K.Adj x y :=
    fun v => (hpart v).choose_spec.2.2.1
  have hC_closed : ∀ v, ∀ x ∈ C_of v, ∀ y, K.Adj x y → y ∈ C_of v :=
    fun v => (hpart v).choose_spec.2.2.2
  have hC_eq : ∀ v w, w ∈ C_of v → C_of w = C_of v := by
    intro v w hw
    ext z; constructor <;> intro hz
    · by_cases hzw : z = w
      · rwa [hzw]
      · exact hC_closed v w hw z (hC_clq w w (hC_mem w) z hz (Ne.symm hzw))
    · by_cases hzw : z = w
      · rw [hzw]; exact hC_mem w
      · exact hC_closed w w (hC_mem w) z (hC_clq v w hw z hz (Ne.symm hzw))
  let Parts : Finset (Finset V) := Finset.univ.image C_of
  have hdisj : (Parts : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨a, _, rfl⟩ := hA; obtain ⟨b, _, rfl⟩ := hB
    rw [Function.onFun, Finset.disjoint_left]
    intro z hza hzb
    exact hne ((hC_eq a z hza).symm.trans (hC_eq b z hzb))
  have hbiUnion : Parts.biUnion id = Finset.univ := by
    ext z; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, Parts,
      Finset.mem_image]
    exact ⟨C_of z, ⟨z, trivial, rfl⟩, hC_mem z⟩
  refine ⟨Parts.card, ?_⟩
  have h1 := Finset.card_biUnion hdisj
  rw [hbiUnion, Finset.card_univ] at h1
  rw [h1]
  have hall : ∀ A ∈ Parts, (id A).card = c := by
    intro A hA; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA; exact hC_card a
  rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Section 2: Exact `c`-Clique Tiling for `|V(H)| ≤ 6` -/

/-- Exact `c`-clique tiling test on a graph `H` with `|V(H)| ≤ 6`, `1 ≤ c`, `c ∣ |V(H)|`. -/
@[expose] def canTileSmall6 (H : Graph) (c : ℕ) : Bool :=
  let n := H.vertices.length
  if c == 1 then true
  else if c == n then isCliqueList H H.vertices
  else if c == 2 && n == 4 then
    H.vertices.any fun a => H.vertices.any fun b =>
      (a != b) && H.adjBool a b &&
      isCliqueList H (H.vertices.filter fun x => (x != a) && (x != b))
  else if c == 2 && n == 6 then
    H.vertices.any fun a => H.vertices.any fun b =>
    H.vertices.any fun u => H.vertices.any fun v =>
      (a != b) && (a != u) && (a != v) && (b != u) && (b != v) && (u != v) &&
      H.adjBool a b && H.adjBool u v &&
      isCliqueList H (H.vertices.filter fun x =>
        (x != a) && (x != b) && (x != u) && (x != v))
  else if c == 3 && n == 6 then
    H.vertices.any fun a => H.vertices.any fun b => H.vertices.any fun u =>
      (a != b) && (a != u) && (b != u) &&
      H.adjBool a b && H.adjBool a u && H.adjBool b u &&
      isCliqueList H (H.vertices.filter fun x => (x != a) && (x != b) && (x != u))
  else false

theorem canTileSmall6_eq_true_iff {H : Graph} (hnd : H.vertices.Nodup)
    (hne : 0 < H.vertices.length) (hle6 : H.vertices.length ≤ 6)
    {c : ℕ} (hc : 1 ≤ c) (hdvd : c ∣ H.vertices.length) :
    canTileSmall6 H c = true ↔ HasSpanningUniformCluster H.induced c := by
  classical
  have hcard : Fintype.card {v // v ∈ H.vertices} = H.vertices.length :=
    card_vertices_eq_length hnd
  have hcle : c ≤ H.vertices.length := Nat.le_of_dvd hne hdvd
  by_cases hc1 : c = 1
  · subst hc1
    simp only [canTileSmall6, beq_self_eq_true, ↓reduceIte, true_iff]
    exact hasSpanningUniformCluster_one H.induced
  · by_cases hcn : c = H.vertices.length
    · subst hcn
      have hc1' : (H.vertices.length == 1) = false := beq_false_of_ne hc1
      simp only [canTileSmall6, hc1', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rw [isCliqueList_eq_true_iff, ← hcard, hasSpanningUniformCluster_self_iff]
      exact ⟨fun h x y hxy => h x.1 x.2 y.1 y.2 (fun e => hxy (Subtype.ext e)),
        fun h x hx y hy hxy => h ⟨x, hx⟩ ⟨y, hy⟩ (fun e => hxy (congrArg Subtype.val e))⟩
    · have hcases : (c = 2 ∧ H.vertices.length = 4) ∨ (c = 2 ∧ H.vertices.length = 6) ∨
          (c = 3 ∧ H.vertices.length = 6) := by
        obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          rcases q with _ | _ | q'
          · omega
          · simp at hq; exact absurd hq.symm hcn
          · omega
        have hc2 : 2 ≤ c := by omega
        have hc3 : c ≤ 3 := by nlinarith
        have hq3 : q ≤ 3 := by nlinarith
        interval_cases c <;> interval_cases q <;> omega
      rcases hcases with ⟨rfl, hn4⟩ | ⟨rfl, hn6⟩ | ⟨rfl, hn6⟩
      · -- `c = 2, n = 4`
        simp only [canTileSmall6, hn4, beq_self_eq_true, Bool.and_self, ↓reduceIte,
          show (2 == 1) = false by decide, show (2 == 4) = false by decide, Bool.false_eq_true]
        simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, Graph.adjBool_eq_true_iff,
          isCliqueList_eq_true_iff, List.mem_filter]
        constructor
        · rintro ⟨a, ha, b, hb, ⟨hab_ne, hab_adj⟩, hrem⟩
          let cid : {v // v ∈ H.vertices} → ℕ := fun x =>
            if x.1 = a ∨ x.1 = b then 0 else 1
          have hfib0 :
              (Finset.univ.filter fun w : {v // v ∈ H.vertices} => cid w = 0).card = 2 := by
            have heq : (Finset.univ.filter fun w : {v // v ∈ H.vertices} => cid w = 0) =
                {⟨a, ha⟩, ⟨b, hb⟩} := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cid,
                Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
              split_ifs with h <;> simp [h]
            rw [heq, Finset.card_pair (fun e => hab_ne (congrArg Subtype.val e))]
          have hfib1 :
              (Finset.univ.filter fun w : {v // v ∈ H.vertices} => cid w = 1).card = 2 := by
            have hdisj : Disjoint
                (Finset.univ.filter fun w : {v // v ∈ H.vertices} => cid w = 0)
                (Finset.univ.filter fun w : {v // v ∈ H.vertices} => cid w = 1) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              simp only [Finset.mem_filter] at h1 h2; omega
            have hunion : (Finset.univ.filter fun w : {v // v ∈ H.vertices} => cid w = 0) ∪
                (Finset.univ.filter fun w : {v // v ∈ H.vertices} => cid w = 1) = Finset.univ := by
              ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                iff_true, cid]; split_ifs <;> simp
            have htot := Finset.card_union_of_disjoint hdisj
            rw [hunion, Finset.card_univ, hcard, hn4, hfib0] at htot; omega
          refine hasSpanningUniformCluster_of_partition cid ?_ ?_
          · intro v; dsimp only [cid]; split_ifs
            · exact hfib0
            · exact hfib1
          · intro x y hxy heq
            change H.toSimpleGraph.Adj x.1 y.1
            dsimp only [cid] at heq
            by_cases hx : x.1 = a ∨ x.1 = b <;> by_cases hy : y.1 = a ∨ y.1 = b
            · rcases hx with hxa | hxb <;> rcases hy with hya | hyb
              · exact absurd (Subtype.ext (hxa.trans hya.symm)) hxy
              · rw [hxa, hyb]; exact hab_adj
              · rw [hxb, hya]; exact hab_adj.symm
              · exact absurd (Subtype.ext (hxb.trans hyb.symm)) hxy
            · simp [hx, hy] at heq
            · simp [hx, hy] at heq
            · push Not at hx hy
              exact hrem x.1 ⟨x.2, hx.1, hx.2⟩ y.1 ⟨y.2, hy.1, hy.2⟩
                (fun e => hxy (Subtype.ext e))
        · rintro ⟨K, hKH, _, hpart⟩
          obtain ⟨v0, _⟩ : ∃ v0 : {v // v ∈ H.vertices}, True := by
            have : H.vertices ≠ [] := by intro h; rw [h] at hn4; simp at hn4
            obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil this
            exact ⟨⟨a, hl ▸ List.mem_cons_self⟩, trivial⟩
          obtain ⟨C0, hv0C, hC0card, hC0clq, hC0cl⟩ := hpart v0
          obtain ⟨u0, hu0C, hu0ne⟩ : ∃ u0 ∈ C0, u0 ≠ v0 := by
            have h1 : 1 < C0.card := by omega
            obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
            by_cases hxv : x = v0
            · exact ⟨y, hy, fun e => hxy (hxv.trans e.symm)⟩
            · exact ⟨x, hx, hxv⟩
          have hC0eq : C0 = {v0, u0} := by
            refine (Finset.eq_of_subset_of_card_le ?_ (by
              rw [Finset.card_pair hu0ne.symm, hC0card])).symm
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          refine ⟨v0.1, v0.2, u0.1, u0.2,
            ⟨fun e => hu0ne (Subtype.ext e.symm), hKH (hC0clq v0 hv0C u0 hu0C hu0ne.symm)⟩, ?_⟩
          intro x ⟨hx, hxv, hxu⟩ y ⟨hy, hyv, hyu⟩ hxy
          let x' : {v // v ∈ H.vertices} := ⟨x, hx⟩
          let y' : {v // v ∈ H.vertices} := ⟨y, hy⟩
          obtain ⟨Cx, hxCx, hCxcard, hCxclq, _⟩ := hpart x'
          have hdisj : Disjoint Cx C0 := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            have hzx : z ≠ x' := by
              intro h; subst h; rw [hC0eq] at hz2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
              rcases hz2 with h1 | h2
              · exact hxv (congrArg Subtype.val h1)
              · exact hxu (congrArg Subtype.val h2)
            have hxC0 := hC0cl z hz2 x' (hCxclq z hz1 x' hxCx hzx)
            rw [hC0eq] at hxC0; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC0
            rcases hxC0 with h1 | h2
            · exact hxv (congrArg Subtype.val h1)
            · exact hxu (congrArg Subtype.val h2)
          have hunion : Cx ∪ C0 = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Finset.card_union_of_disjoint hdisj, hCxcard, hC0card, hcard, hn4]
          have hyCx : y' ∈ Cx := by
            rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ y') with h1 | h2
            · exact h1
            · rw [hC0eq] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with h1 | h2
              · exact absurd (congrArg Subtype.val h1) hyv
              · exact absurd (congrArg Subtype.val h2) hyu
          exact hKH (hCxclq x' hxCx y' hyCx (fun e => hxy (congrArg Subtype.val e)))
      · -- `c = 2, n = 6`
        simp only [canTileSmall6, hn6, beq_self_eq_true, Bool.and_self, ↓reduceIte,
          show (2 == 1) = false by decide, show (2 == 6) = false by decide,
          show (6 == 4) = false by decide, Bool.and_false, Bool.false_eq_true]
        simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, Graph.adjBool_eq_true_iff,
          isCliqueList_eq_true_iff, List.mem_filter]
        constructor
        · rintro ⟨a, ha, b, hb, u, hu, v, hv,
            ⟨⟨⟨⟨⟨⟨⟨hab_ne, hau_ne⟩, hav_ne⟩, hbu_ne⟩, hbv_ne⟩, huv_ne⟩, hab_adj⟩, huv_adj⟩, hrem⟩
          let cid : {w // w ∈ H.vertices} → ℕ := fun x =>
            if x.1 = a ∨ x.1 = b then 0 else if x.1 = u ∨ x.1 = v then 1 else 2
          have hfib0 :
              (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 0).card = 2 := by
            have heq : (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 0) =
                {⟨a, ha⟩, ⟨b, hb⟩} := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cid,
                Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
              split_ifs with h1 h2 <;> simp [h1]
            rw [heq, Finset.card_pair (fun e => hab_ne (congrArg Subtype.val e))]
          have hfib1 :
              (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 1).card = 2 := by
            have heq : (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 1) =
                {⟨u, hu⟩, ⟨v, hv⟩} := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cid,
                Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
              split_ifs with h1 h2
              · simp only [false_iff, not_or]; rcases h1 with rfl | rfl <;>
                  exact ⟨by omega, by omega⟩
              · simp [h2]
              · simp [h2]
            rw [heq, Finset.card_pair (fun e => huv_ne (congrArg Subtype.val e))]
          have hfib2 :
              (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 2).card = 2 := by
            have h01 : Disjoint
                (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 0)
                (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 1) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              simp only [Finset.mem_filter] at h1 h2; omega
            have h012 : Disjoint
                ((Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 0) ∪
                 (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 1))
                (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 2) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
            have hunion : ((Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 0) ∪
                (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 1)) ∪
                (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 2) = Finset.univ := by
              ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                iff_true, cid]; split_ifs <;> simp
            have htot := Finset.card_union_of_disjoint h012
            rw [Finset.card_union_of_disjoint h01, hunion, Finset.card_univ, hcard, hn6,
              hfib0, hfib1] at htot
            omega
          refine hasSpanningUniformCluster_of_partition cid ?_ ?_
          · intro w; dsimp only [cid]; split_ifs
            · exact hfib0
            · exact hfib1
            · exact hfib2
          · intro x y hxy heq
            change H.toSimpleGraph.Adj x.1 y.1
            dsimp only [cid] at heq
            by_cases hx1 : x.1 = a ∨ x.1 = b <;> by_cases hy1 : y.1 = a ∨ y.1 = b
            · rcases hx1 with hxa | hxb <;> rcases hy1 with hya | hyb
              · exact absurd (Subtype.ext (hxa.trans hya.symm)) hxy
              · rw [hxa, hyb]; exact hab_adj
              · rw [hxb, hya]; exact hab_adj.symm
              · exact absurd (Subtype.ext (hxb.trans hyb.symm)) hxy
            · simp only [hx1, ↓reduceIte, hy1] at heq
              split_ifs at heq
            · simp only [hx1, ↓reduceIte, hy1] at heq
              split_ifs at heq
            · simp only [hx1, ↓reduceIte, hy1] at heq
              by_cases hx2 : x.1 = u ∨ x.1 = v <;> by_cases hy2 : y.1 = u ∨ y.1 = v
              · rcases hx2 with hxu | hxv <;> rcases hy2 with hyu | hyv
                · exact absurd (Subtype.ext (hxu.trans hyu.symm)) hxy
                · rw [hxu, hyv]; exact huv_adj
                · rw [hxv, hyu]; exact huv_adj.symm
                · exact absurd (Subtype.ext (hxv.trans hyv.symm)) hxy
              · simp [hx2, hy2] at heq
              · simp [hx2, hy2] at heq
              · push Not at hx1 hx2 hy1 hy2
                exact hrem x.1 ⟨x.2, ⟨⟨hx1.1, hx1.2⟩, hx2.1⟩, hx2.2⟩
                  y.1 ⟨y.2, ⟨⟨hy1.1, hy1.2⟩, hy2.1⟩, hy2.2⟩ (fun e => hxy (Subtype.ext e))
        · rintro ⟨K, hKH, _, hpart⟩
          have hpair : ∀ v : {w // w ∈ H.vertices},
              ∃ u : {w // w ∈ H.vertices}, u ≠ v ∧ K.Adj v u ∧
                (∀ z, K.Adj v z → z = u) ∧ (∀ z, K.Adj u z → z = v) := by
            intro v
            obtain ⟨C, hvC, hCcard, hCclq, hCcl⟩ := hpart v
            have h1 : 1 < C.card := by omega
            obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
            obtain ⟨u, huC, huv⟩ : ∃ u ∈ C, u ≠ v := by
              by_cases hxv : x = v
              · exact ⟨y, hy, fun e => hxy (hxv.trans e.symm)⟩
              · exact ⟨x, hx, hxv⟩
            have hCeq : C = {v, u} := by
              refine (Finset.eq_of_subset_of_card_le ?_ (by
                rw [Finset.card_pair huv.symm, hCcard])).symm
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            refine ⟨u, huv, hCclq v hvC u huC huv.symm, ?_, ?_⟩
            · intro z hz
              have hzC : z ∈ C := hCcl v hvC z hz
              rw [hCeq] at hzC; simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
              rcases hzC with rfl | rfl
              · exact absurd hz (K.loopless.irrefl _)
              · rfl
            · intro z hz
              have hzC : z ∈ C := hCcl u huC z hz
              rw [hCeq] at hzC; simp only [Finset.mem_insert, Finset.mem_singleton] at hzC
              rcases hzC with rfl | rfl
              · rfl
              · exact absurd hz (K.loopless.irrefl _)
          have hex0 : (Finset.univ : Finset {w // w ∈ H.vertices}).Nonempty :=
            Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
          obtain ⟨a, _⟩ := hex0
          obtain ⟨b, hba, habK, ha_only, hb_only⟩ := hpair a
          have hex1 : ((Finset.univ : Finset {w // w ∈ H.vertices}) \ {a, b}).Nonempty := by
            apply Finset.card_pos.mp
            have hsub : ({a, b} : Finset {w // w ∈ H.vertices}) ⊆ Finset.univ :=
              Finset.subset_univ _
            have := Finset.card_sdiff_add_card_eq_card hsub
            rw [Finset.card_univ, hcard, hn6, Finset.card_pair hba.symm] at this; omega
          obtain ⟨u, huS⟩ := hex1
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at huS
          have hua : u ≠ a := huS.1
          have hub : u ≠ b := huS.2
          obtain ⟨v, hvu, huvK, hu_only, hv_only⟩ := hpair u
          have hva : v ≠ a := fun h => by subst h; exact hub (ha_only u huvK.symm)
          have hvb : v ≠ b := fun h => by subst h; exact hua (hb_only u huvK.symm)
          refine ⟨a.1, a.2, b.1, b.2, u.1, u.2, v.1, v.2,
            ⟨⟨⟨⟨⟨⟨⟨fun e => hba (Subtype.ext e.symm), fun e => hua (Subtype.ext e.symm)⟩,
              fun e => hva (Subtype.ext e.symm)⟩, fun e => hub (Subtype.ext e.symm)⟩,
              fun e => hvb (Subtype.ext e.symm)⟩, fun e => hvu (Subtype.ext e.symm)⟩,
              hKH habK⟩, hKH huvK⟩, ?_⟩
          intro x ⟨hx, ⟨⟨⟨hxa, hxb⟩, hxu⟩, hxv⟩⟩ y ⟨hy, ⟨⟨⟨hya, hyb⟩, hyu⟩, hyv⟩⟩ hxy
          let x' : {w // w ∈ H.vertices} := ⟨x, hx⟩
          let y' : {w // w ∈ H.vertices} := ⟨y, hy⟩
          obtain ⟨w, hwx, hxwK, _, _⟩ := hpair x'
          have hwa : w ≠ a := fun h => by
            subst h; exact hxb (congrArg Subtype.val (ha_only x' hxwK.symm))
          have hwb : w ≠ b := fun h => by
            subst h; exact hxa (congrArg Subtype.val (hb_only x' hxwK.symm))
          have hwu : w ≠ u := fun h => by
            subst h; exact hxv (congrArg Subtype.val (hu_only x' hxwK.symm))
          have hwv : w ≠ v := fun h => by
            subst h; exact hxu (congrArg Subtype.val (hv_only x' hxwK.symm))
          have hrem2 : ((Finset.univ : Finset {w // w ∈ H.vertices}) \ {a, b, u, v}).card = 2 := by
            have hsub : ({a, b, u, v} : Finset {w // w ∈ H.vertices}) ⊆ Finset.univ :=
              Finset.subset_univ _
            have h4 : ({a, b, u, v} : Finset {w // w ∈ H.vertices}).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hba.symm, hua.symm, hva.symm]),
                Finset.card_insert_of_notMem (by simp [hub.symm, hvb.symm]),
                Finset.card_pair hvu.symm]
            have := Finset.card_sdiff_add_card_eq_card hsub
            rw [Finset.card_univ, hcard, hn6, h4] at this; omega
          have hx_in : x' ∈ (Finset.univ : Finset {w // w ∈ H.vertices}) \ {a, b, u, v} := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            exact ⟨fun e => hxa (congrArg Subtype.val e), fun e => hxb (congrArg Subtype.val e),
              fun e => hxu (congrArg Subtype.val e), fun e => hxv (congrArg Subtype.val e)⟩
          have hw_in : w ∈ (Finset.univ : Finset {w // w ∈ H.vertices}) \ {a, b, u, v} := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            exact ⟨hwa, hwb, hwu, hwv⟩
          have hy_in : y' ∈ (Finset.univ : Finset {w // w ∈ H.vertices}) \ {a, b, u, v} := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            exact ⟨fun e => hya (congrArg Subtype.val e), fun e => hyb (congrArg Subtype.val e),
              fun e => hyu (congrArg Subtype.val e), fun e => hyv (congrArg Subtype.val e)⟩
          have heq_rem :
              (Finset.univ : Finset {w // w ∈ H.vertices}) \ {a, b, u, v} = {x', w} := by
            refine (Finset.eq_of_subset_of_card_le ?_ (by
              rw [Finset.card_pair hwx.symm, hrem2])).symm
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          rw [heq_rem] at hy_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
          rcases hy_in with hyx | rfl
          · exact absurd (congrArg Subtype.val hyx).symm hxy
          · exact hKH hxwK
      · -- `c = 3, n = 6`
        simp only [canTileSmall6, hn6, beq_self_eq_true, Bool.and_self, ↓reduceIte,
          show (3 == 1) = false by decide, show (3 == 6) = false by decide,
          show (3 == 2) = false by decide, Bool.false_and, Bool.false_eq_true]
        simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, Graph.adjBool_eq_true_iff,
          isCliqueList_eq_true_iff, List.mem_filter]
        constructor
        · rintro ⟨a, ha, b, hb, u, hu,
            ⟨⟨⟨⟨⟨hab_ne, hau_ne⟩, hbu_ne⟩, hab_adj⟩, hau_adj⟩, hbu_adj⟩, hrem⟩
          let cid : {w // w ∈ H.vertices} → ℕ := fun x =>
            if x.1 = a ∨ x.1 = b ∨ x.1 = u then 0 else 1
          have hfib0 :
              (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 0).card = 3 := by
            have heq : (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 0) =
                {⟨a, ha⟩, ⟨b, hb⟩, ⟨u, hu⟩} := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cid,
                Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
              split_ifs with h <;> simp [h]
            rw [heq, Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or]
              exact ⟨hab_ne, hau_ne⟩),
              Finset.card_pair (fun e => hbu_ne (congrArg Subtype.val e))]
          have hfib1 :
              (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 1).card = 3 := by
            have hdisj : Disjoint
                (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 0)
                (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 1) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              simp only [Finset.mem_filter] at h1 h2; omega
            have hunion : (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 0) ∪
                (Finset.univ.filter fun w : {w // w ∈ H.vertices} => cid w = 1) = Finset.univ := by
              ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                iff_true, cid]; split_ifs <;> simp
            have htot := Finset.card_union_of_disjoint hdisj
            rw [hunion, Finset.card_univ, hcard, hn6, hfib0] at htot; omega
          refine hasSpanningUniformCluster_of_partition cid ?_ ?_
          · intro w; dsimp only [cid]; split_ifs
            · exact hfib0
            · exact hfib1
          · intro x y hxy heq
            change H.toSimpleGraph.Adj x.1 y.1
            dsimp only [cid] at heq
            by_cases hx : x.1 = a ∨ x.1 = b ∨ x.1 = u <;> by_cases hy : y.1 = a ∨ y.1 = b ∨ y.1 = u
            · rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2
              · exact absurd (Subtype.ext (h1.trans h2.symm)) hxy
              · rw [h1, h2]; exact hab_adj
              · rw [h1, h2]; exact hau_adj
              · rw [h1, h2]; exact hab_adj.symm
              · exact absurd (Subtype.ext (h1.trans h2.symm)) hxy
              · rw [h1, h2]; exact hbu_adj
              · rw [h1, h2]; exact hau_adj.symm
              · rw [h1, h2]; exact hbu_adj.symm
              · exact absurd (Subtype.ext (h1.trans h2.symm)) hxy
            · simp [hx, hy] at heq
            · simp [hx, hy] at heq
            · push Not at hx hy
              exact hrem x.1 ⟨x.2, ⟨hx.1, hx.2.1⟩, hx.2.2⟩
                y.1 ⟨y.2, ⟨hy.1, hy.2.1⟩, hy.2.2⟩ (fun e => hxy (Subtype.ext e))
        · rintro ⟨K, hKH, _, hpart⟩
          have hex0 : (Finset.univ : Finset {w // w ∈ H.vertices}).Nonempty :=
            Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega)
          obtain ⟨a, _⟩ := hex0
          obtain ⟨C0, haC0, hC0card, hC0clq, hC0cl⟩ := hpart a
          obtain ⟨b, hbC0, hba⟩ : ∃ b ∈ C0, b ≠ a := by
            have h1 : 1 < C0.card := by omega
            obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
            by_cases hxa : x = a
            · exact ⟨y, hy, fun e => hxy (hxa.trans e.symm)⟩
            · exact ⟨x, hx, hxa⟩
          obtain ⟨u, huC0, hua, hub⟩ : ∃ u ∈ C0, u ≠ a ∧ u ≠ b := by
            have hsub : ({a, b} : Finset {w // w ∈ H.vertices}) ⊆ C0 := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hpos : 0 < (C0 \ {a, b}).card := by
              have := Finset.card_sdiff_add_card_eq_card hsub
              rw [Finset.card_pair hba.symm, hC0card] at this; omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            exact ⟨u, hu.1, hu.2.1, hu.2.2⟩
          have hC0eq : C0 = {a, b, u} := by
            refine (Finset.eq_of_subset_of_card_le ?_ (by
              rw [Finset.card_insert_of_notMem (by simp [hba.symm, hua.symm]),
                Finset.card_pair hub.symm, hC0card])).symm
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          refine ⟨a.1, a.2, b.1, b.2, u.1, u.2,
            ⟨⟨⟨⟨⟨fun e => hba (Subtype.ext e.symm), fun e => hua (Subtype.ext e.symm)⟩,
              fun e => hub (Subtype.ext e.symm)⟩, hKH (hC0clq a haC0 b hbC0 hba.symm)⟩,
              hKH (hC0clq a haC0 u huC0 hua.symm)⟩, hKH (hC0clq b hbC0 u huC0 hub.symm)⟩, ?_⟩
          intro x ⟨hx, ⟨hxa, hxb⟩, hxu⟩ y ⟨hy, ⟨hya, hyb⟩, hyu⟩ hxy
          let x' : {w // w ∈ H.vertices} := ⟨x, hx⟩
          let y' : {w // w ∈ H.vertices} := ⟨y, hy⟩
          obtain ⟨Cx, hxCx, hCxcard, hCxclq, _⟩ := hpart x'
          have hdisj : Disjoint Cx C0 := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            have hzx : z ≠ x' := by
              intro h; subst h; rw [hC0eq] at hz2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
              rcases hz2 with h1 | h1 | h1
              · exact hxa (congrArg Subtype.val h1)
              · exact hxb (congrArg Subtype.val h1)
              · exact hxu (congrArg Subtype.val h1)
            have hxC0 := hC0cl z hz2 x' (hCxclq z hz1 x' hxCx hzx)
            rw [hC0eq] at hxC0; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC0
            rcases hxC0 with h1 | h1 | h1
            · exact hxa (congrArg Subtype.val h1)
            · exact hxb (congrArg Subtype.val h1)
            · exact hxu (congrArg Subtype.val h1)
          have hunion : Cx ∪ C0 = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Finset.card_union_of_disjoint hdisj, hCxcard, hC0card, hcard, hn6]
          have hyCx : y' ∈ Cx := by
            rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ y') with h1 | h2
            · exact h1
            · rw [hC0eq] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with h1 | h1 | h1
              · exact absurd (congrArg Subtype.val h1) hya
              · exact absurd (congrArg Subtype.val h1) hyb
              · exact absurd (congrArg Subtype.val h1) hyu
          exact hKH (hCxclq x' hxCx y' hyCx (fun e => hxy (congrArg Subtype.val e)))

/-! ### Section 3: Exact `c`-Clique Tiling for Connected `Δ(H) ≤ 2` -/

/-- Exact `c`-clique tiling test on a connected graph `H` with `Δ(H) ≤ 2` (`1 ≤ c`). -/
@[expose] def canTileMaxDeg2 (H : Graph) (c : ℕ) : Bool :=
  if c == 1 then true
  else if c == 2 then decide (2 ∣ H.vertices.length)
  else if c == 3 then decide (H.vertices.length = 3) && isCliqueList H H.vertices
  else false

theorem canTileMaxDeg2_eq_true_iff {H : Graph} (hnd : H.vertices.Nodup)
    (hconn : H.induced.Connected)
    (hdeg2 : ∀ v : {w // w ∈ H.vertices}, H.induced.degree v ≤ 2) {c : ℕ} (hc : 1 ≤ c) :
    canTileMaxDeg2 H c = true ↔ HasSpanningUniformCluster H.induced c := by
  classical
  have hcard : Fintype.card {w // w ∈ H.vertices} = H.vertices.length :=
    card_vertices_eq_length hnd
  by_cases hc1 : c = 1
  · subst hc1
    simp only [canTileMaxDeg2, beq_self_eq_true, ↓reduceIte, true_iff]
    exact hasSpanningUniformCluster_one H.induced
  · by_cases hc2 : c = 2
    · subst hc2
      simp only [canTileMaxDeg2, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, decide_eq_true_eq]
      rw [← hcard]
      exact ⟨connected_maxDeg2_spanning_two hconn hdeg2, hasSpanningUniformCluster_dvd⟩
    · by_cases hc3 : c = 3
      · subst hc3
        simp only [canTileMaxDeg2, show (3 == 1) = false by decide,
          show (3 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          Bool.and_eq_true, decide_eq_true_eq, isCliqueList_eq_true_iff]
        constructor
        · rintro ⟨hn3, hclq⟩
          rw [← hn3, ← hcard]
          exact hasSpanningUniformCluster_self_iff.mpr fun x y hxy =>
            hclq x.1 x.2 y.1 y.2 (fun e => hxy (Subtype.ext e))
        · rintro ⟨K, hKH, _, hpart⟩
          obtain ⟨v0⟩ := hconn.nonempty
          obtain ⟨C0, hv0C, hC0card, hC0clq, _⟩ := hpart v0
          have hclosed_H : ∀ x ∈ C0, ∀ y, H.induced.Adj x y → y ∈ C0 := by
            intro x hx y hxy
            by_contra hyC0
            have hsub : insert y (C0.erase x) ⊆ H.induced.neighborFinset x := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_erase] at hz
              rw [SimpleGraph.mem_neighborFinset]
              rcases hz with rfl | ⟨hzx, hzC⟩
              · exact hxy
              · exact hKH (hC0clq x hx z hzC hzx.symm)
            have hle := Finset.card_le_card hsub
            rw [SimpleGraph.card_neighborFinset_eq_degree,
              Finset.card_insert_of_notMem (by simp [hyC0]), Finset.card_erase_of_mem hx,
              hC0card] at hle
            have := hdeg2 x; omega
          have hC0univ : C0 = Finset.univ := by
            ext y; simp only [Finset.mem_univ, iff_true]
            obtain ⟨p⟩ := hconn v0 y
            induction p with
            | nil => exact hv0C
            | cons hstep _ ih => exact ih (hclosed_H _ hv0C _ hstep)
          refine ⟨by rw [← hcard, ← Finset.card_univ, ← hC0univ, hC0card], ?_⟩
          intro x hx y hy hxy
          exact hKH (hC0clq ⟨x, hx⟩ (hC0univ ▸ Finset.mem_univ _)
            ⟨y, hy⟩ (hC0univ ▸ Finset.mem_univ _) (fun e => hxy (congrArg Subtype.val e)))
      · have hc4 : 4 ≤ c := by omega
        simp only [canTileMaxDeg2, beq_false_of_ne hc1, beq_false_of_ne hc2, beq_false_of_ne hc3,
          Bool.false_eq_true, ↓reduceIte, false_iff]
        rintro ⟨K, hKH, _, hpart⟩
        obtain ⟨v0⟩ := hconn.nonempty
        obtain ⟨C0, hv0C, hC0card, hC0clq, _⟩ := hpart v0
        have hsub : C0.erase v0 ⊆ H.induced.neighborFinset v0 := by
          intro z hz
          obtain ⟨hzne, hzC⟩ := Finset.mem_erase.mp hz
          rw [SimpleGraph.mem_neighborFinset]
          exact hKH (hC0clq v0 hv0C z hzC hzne.symm)
        have hle := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hv0C,
          hC0card] at hle
        have := hdeg2 v0; omega

end Papers.arxiv_2404_10023
