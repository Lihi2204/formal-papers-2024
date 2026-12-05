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

public import Papers.arxiv_2404_10023.UCEDFPT
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

public import Papers.arxiv_2404_10023.UCEDFPTDichotomy

/-!
# Spanning Uniform Cluster Characterization on Leaf Classes (`arXiv:2404.10023`, §5.3)
-/

public section

namespace Papers.arxiv_2404_10023

open SimpleGraph Finset

section LeafBasic

variable {V : Type*} [Fintype V]

theorem connected_maxDeg2_hamPath {H : SimpleGraph V} [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg2 : ∀ v : V, (H.neighborFinset v).card ≤ 2) :
    ∃ p : Fin (Fintype.card V) ≃ V,
      ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
        H.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
  classical
  -- Induction on longest simple path (list of distinct adjacent vertices)!
  let IsPath (L : List V) : Prop :=
    L.Nodup ∧ L ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < L.length), H.Adj (L[i]'(by omega)) (L[i + 1]'hi)
  have hex : ∃ L : List V, IsPath L := by
    obtain ⟨v₀⟩ := hconn.nonempty
    exact ⟨[v₀], List.nodup_singleton _, by simp, fun i hi => by simp at hi⟩
  -- Pick a path of maximum length (`≤ Fintype.card V`).
  have hlen_le : ∀ L : List V, IsPath L → L.length ≤ Fintype.card V := fun L hL => by
    have := hL.1.length_le_card; exact this
  -- Use strong induction / well-foundedness on `Fintype.card V - L.length`.
  have hmax_path : ∃ L : List V, IsPath L ∧ L.length = Fintype.card V := by
    obtain ⟨L₀, hL₀⟩ := hex
    suffices ∀ m : ℕ, ∀ L : List V, IsPath L → Fintype.card V - L.length ≤ m →
        ∃ L' : List V, IsPath L' ∧ L'.length = Fintype.card V from
      this (Fintype.card V - L₀.length) L₀ hL₀ le_rfl
    intro m
    induction m with
    | zero =>
      intro L hL hle
      have := hlen_le L hL
      exact ⟨L, hL, by omega⟩
    | succ m ih =>
      intro L hL hle
      by_cases hfull : L.length = Fintype.card V
      · exact ⟨L, hL, hfull⟩
      · have hlt : L.length < Fintype.card V := lt_of_le_of_ne (hlen_le L hL) hfull
        -- There is a vertex `w ∉ L`; by connectedness, there is an edge `a - b` with `a ∈ L`, `b ∉
        -- L`!
        have hex_out : ∃ w : V, w ∉ L := by
          by_contra hall; push Not at hall
          have hsub : (Finset.univ : Finset V) ⊆ L.toFinset :=
            fun x _ => List.mem_toFinset.mpr (hall x)
          have := Finset.card_le_card hsub
          rw [Finset.card_univ] at this
          have := List.toFinset_card_le L
          omega
        obtain ⟨w₀, hw₀⟩ := hex_out
        obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil L hL.2.1
        have hex_ab : ∃ a ∈ L, ∃ b : V, b ∉ L ∧ H.Adj a b := by
          obtain ⟨q⟩ := hconn a₀ w₀
          have hstep : ∀ {x y : V} (p : H.Walk x y), x ∈ L → y ∉ L →
              ∃ a ∈ L, ∃ b : V, b ∉ L ∧ H.Adj a b := by
            intro x y p
            induction p with
            | nil => intro hx hy; exact absurd hx hy
            | @cons x y z hxy _ ihp =>
              intro hx hz
              by_cases hy : y ∈ L
              · exact ihp hy hz
              · exact ⟨x, hx, y, hy, hxy⟩
          exact hstep q ha₀ hw₀
        obtain ⟨a, haL, b, hbL, hab⟩ := hex_ab
        obtain ⟨ia, hia, ha_eq⟩ := List.mem_iff_getElem.mp haL
        -- If `0 < ia` and `ia + 1 < L.length`, `a` already has 2 distinct neighbors inside `L`,
        -- plus `b ∉ L`, contradicting `deg(a) ≤ 2`!
        have hend : ia = 0 ∨ ia + 1 = L.length := by
          by_contra hmid; push Not at hmid
          have h1 : 0 < ia := by omega
          have h2 : ia + 1 < L.length := by omega
          let prev := L[ia - 1]'(by omega)
          let next := L[ia + 1]'h2
          have hap : H.Adj a prev := by
            have hidx : L[(ia - 1) + 1]'(by omega) = a := by
              have hEq : (ia - 1) + 1 = ia := by omega
              simp only [hEq, ha_eq]
            rw [← hidx]
            exact (hL.2.2 (ia - 1) (by omega)).symm
          have han : H.Adj a next := by
            rw [← ha_eq]; exact hL.2.2 ia h2
          have hpn : prev ≠ next := fun h => by
            have := (List.nodup_iff_injective_getElem.mp hL.1)
              (a₁ := ⟨ia - 1, by omega⟩) (a₂ := ⟨ia + 1, h2⟩) h
            have := congrArg Fin.val this; dsimp at this; omega
          have hpb : prev ≠ b := fun h => hbL (h ▸ List.getElem_mem _)
          have hnb : next ≠ b := fun h => hbL (h ▸ List.getElem_mem _)
          have hsub : ({prev, next, b} : Finset V) ⊆ H.neighborFinset a := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [H.mem_neighborFinset]
            rcases ht with rfl | rfl | rfl <;> assumption
          have h3 : ({prev, next, b} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hnb]
            simp [hpn, hpb]
          have := Finset.card_le_card hsub; have := hdeg2 a; omega
        -- Extend `L` by `b` at the front (if `ia = 0`) or back (if `ia + 1 = L.length`)!
        rcases hend with rfl | hlast
        · refine ih (b :: L) ?_ (by simp; omega)
          refine ⟨List.nodup_cons.mpr ⟨hbL, hL.1⟩, by simp, fun i hi => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [ha_eq]; exact hab.symm
          | succ j =>
            simp only [List.getElem_cons_succ]
            exact hL.2.2 j (by simp at hi; omega)
        · refine ih (L ++ [b]) ?_ (by simp; omega)
          refine ⟨List.nodup_append.mpr ⟨hL.1, List.nodup_singleton _, fun x hx y hy hxy =>
              hbL (by rw [List.mem_singleton.mp hy] at hxy; exact hxy ▸ hx)⟩, by simp,
                fun i hi => ?_⟩
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt' : i + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt']
            exact hL.2.2 i hlt'
          · have hi_eq : i = ia := by omega
            subst i
            rw [List.getElem_append_left hia, List.getElem_append_right (by omega)]
            simp only [show ia + 1 - L.length = 0 by omega, List.getElem_cons_zero]
            rw [ha_eq]; exact hab
  obtain ⟨L, hL, hlen⟩ := hmax_path
  let f : Fin (Fintype.card V) → V := fun i => L[i.1]'(by omega)
  have hfinj : Function.Injective f := fun i j hij => by
    have h := (List.nodup_iff_injective_getElem.mp hL.1)
      (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  let p : Fin (Fintype.card V) ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by simp⟩)
  refine ⟨p, fun i hi => ?_⟩
  exact hL.2.2 i (by omega)

/-- Every connected graph of maximum degree `≤ 2` on an even number of vertices admits a spanning
`2`-uniform cluster subgraph (i.e. a perfect matching). -/
theorem connected_maxDeg2_spanning_two {H : SimpleGraph V} [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg2 : ∀ v : V, (H.neighborFinset v).card ≤ 2)
    (heven : 2 ∣ Fintype.card V) :
    HasSpanningUniformCluster H 2 := by
  classical
  obtain ⟨p, hp⟩ := connected_maxDeg2_hamPath hconn hdeg2
  let M : SimpleGraph V :=
    { Adj := fun u v => u ≠ v ∧ (p.symm u).1 / 2 = (p.symm v).1 / 2
      symm := ⟨fun _ _ ⟨hne, heq⟩ => ⟨hne.symm, heq.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  refine ⟨M, ?_, ?_, ?_⟩
  · intro u v ⟨hne, hdiv⟩
    have hne_idx : (p.symm u).1 ≠ (p.symm v).1 := fun h => hne (p.symm.injective (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
    · have hsucc : (p.symm v).1 = (p.symm u).1 + 1 := by omega
      have hadj := hp (p.symm u).1 (by omega)
      have hu : p ⟨(p.symm u).1, (p.symm u).2⟩ = u := by simp
      have hv : p ⟨(p.symm u).1 + 1, by omega⟩ = v := by
        have : (⟨(p.symm u).1 + 1, by omega⟩ : Fin (Fintype.card V)) = p.symm v :=
          Fin.ext hsucc.symm
        rw [this]; simp
      rwa [hu, hv] at hadj
    · have hsucc : (p.symm u).1 = (p.symm v).1 + 1 := by omega
      have hadj := hp (p.symm v).1 (by omega)
      have hv : p ⟨(p.symm v).1, (p.symm v).2⟩ = v := by simp
      have hu : p ⟨(p.symm v).1 + 1, by omega⟩ = u := by
        have : (⟨(p.symm v).1 + 1, by omega⟩ : Fin (Fintype.card V)) = p.symm u :=
          Fin.ext hsucc.symm
        rw [this]; simp
      rw [hv, hu] at hadj; exact hadj.symm
  · rw [isUniformClusterGraph_iff_cluster_and_regular]
    refine ⟨isClusterGraph_iff_adj_trans.mpr fun x y z hxz hxy hyz => ⟨hxz, hxy.2.trans hyz.2⟩, ?_⟩
    intro u v
    -- Every vertex has degree 1 in `M`!
    have hdeg1 : ∀ x : V, (Finset.univ.filter fun y => M.Adj x y).card = 1 := by
      intro x
      set k := (p.symm x).1
      have hk : k < Fintype.card V := (p.symm x).2
      have hpartner : ∃ y : V, y ≠ x ∧ (p.symm y).1 / 2 = k / 2 := by
        obtain ⟨t, ht⟩ := heven
        by_cases hmod : k % 2 = 0
        · refine ⟨p ⟨k + 1, by omega⟩, fun h => by
            have := congrArg (fun z => (p.symm z).1) h; simp [k] at this, by simp; omega⟩
        · refine ⟨p ⟨k - 1, by omega⟩, fun h => by
            have := congrArg (fun z => (p.symm z).1) h; simp [k] at this; omega, by simp; omega⟩
      obtain ⟨y, hyx, hydiv⟩ := hpartner
      have heq : (Finset.univ.filter fun z => M.Adj x z) = {y} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, M]
        constructor
        · rintro ⟨hxz, hdiv⟩
          have hz_ne : (p.symm z).1 ≠ k := fun h => hxz (p.symm.injective (Fin.ext h.symm))
          have hy_ne : (p.symm y).1 ≠ k := fun h => hyx (p.symm.injective (Fin.ext h))
          exact p.symm.injective (Fin.ext (by omega))
        · rintro rfl; exact ⟨hyx.symm, hydiv.symm⟩
      rw [heq, Finset.card_singleton]
    have hcard_eq : ∀ x : V, M.degree x =
        (Finset.univ.filter fun y => M.Adj x y).card := fun x => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hcard_eq u, hcard_eq v, hdeg1 u, hdeg1 v]
  · intro v
    set k := (p.symm v).1
    have hk : k < Fintype.card V := (p.symm v).2
    obtain ⟨t, ht⟩ := heven
    let partner : V := if h : k % 2 = 0 then p ⟨k + 1, by omega⟩ else p ⟨k - 1, by omega⟩
    have hp_ne : partner ≠ v := by
      dsimp [partner]; split_ifs with h
      · intro heq; have := congrArg (fun z => (p.symm z).1) heq; simp [k] at this
      · intro heq; have := congrArg (fun z => (p.symm z).1) heq; simp [k] at this; omega
    have hp_div : (p.symm partner).1 / 2 = k / 2 := by
      dsimp [partner]; split_ifs with h <;> (simp; omega)
    refine ⟨{v, partner}, by simp, Finset.card_pair hp_ne.symm, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨hxy, hp_div.symm⟩
      · exact ⟨hxy, hp_div⟩
      · exact absurd rfl hxy
    · intro x hx y hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      have hdivy : (p.symm y).1 / 2 = k / 2 := by
        rcases hx with rfl | rfl
        · exact hxy.2.symm
        · exact hxy.2.symm.trans hp_div
      have hpy : (p.symm y).1 = k ∨ (p.symm y).1 = (p.symm partner).1 := by
        have hne_kp : (p.symm partner).1 ≠ k := fun h => hp_ne (p.symm.injective (Fin.ext h))
        omega
      rcases hpy with h | h
      · exact Or.inl (p.symm.injective (Fin.ext h))
      · exact Or.inr (p.symm.injective (Fin.ext h))

/-- Every graph admits a spanning `1`-uniform cluster subgraph (the empty graph). -/
theorem hasSpanningUniformCluster_one (H : SimpleGraph V) :
    HasSpanningUniformCluster H 1 := by
  classical
  refine ⟨⊥, bot_le, ?_, fun v =>
    ⟨{v}, by simp, by simp,
      fun x hx y hy hxy => by
        simp only [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy,
      fun _ _ _ h => h.elim⟩⟩
  rw [isUniformClusterGraph_iff_cluster_and_regular]
  exact ⟨isClusterGraph_iff_adj_trans.mpr (fun _ _ _ _ h => h.elim), fun _ _ => by simp⟩

/-- Every spanning `c`-uniform cluster subgraph of `G` has the exact same edge count
`(|V| / c) * (c * (c - 1) / 2)`, so the required deletion count for `G` is uniquely fixed once `c`
is chosen! -/
theorem uniformCluster_edgeFinset_card {H : SimpleGraph V} [DecidableRel H.Adj] {c : ℕ}
    (hc : 1 ≤ c)
    (hreg : ∀ v : V, (H.neighborFinset v).card + 1 = c) :
    2 * H.edgeFinset.card = Fintype.card V * (c - 1) := by
  classical
  have hhs := H.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, H.degree v = Fintype.card V * (c - 1) := by
    have : ∀ v : V, H.degree v = c - 1 := fun v => by
      have := hreg v; rw [← SimpleGraph.card_neighborFinset_eq_degree]; omega
    simp [this]
  omega

end LeafBasic

section LeafSmallNonUniv

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem small_nonUniv_mp {H : SimpleGraph V} [DecidableRel H.Adj]
    {c : ℕ} (hR5 : (Finset.univ \ universalVerts H).card ≤ 5)
    (h : HasSpanningUniformCluster H c) :
    c ∣ Fintype.card V ∧
    ∃ f : V → Fin 5,
      (∀ x ∈ Finset.univ \ universalVerts H, ∀ y ∈ Finset.univ \ universalVerts H,
        x ≠ y → f x = f y → H.Adj x y) ∧
      (∀ i : Fin 5, ((Finset.univ \ universalVerts H).filter fun x => f x = i).card ≤ c) ∧
      (∑ i : Fin 5,
        if ((Finset.univ \ universalVerts H).filter fun x => f x = i).Nonempty then
          c - ((Finset.univ \ universalVerts H).filter fun x => f x = i).card
        else 0) ≤ (universalVerts H).card := by
  let U := universalVerts H
  let R := Finset.univ \ U
  rcases h with ⟨K, hKH, _, hpart⟩
  classical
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
  have hdvd : c ∣ Fintype.card V := by
    refine ⟨Parts.card, ?_⟩
    have := Finset.card_biUnion hdisj
    rw [hbiUnion, Finset.card_univ] at this
    rw [this]
    have hall : ∀ A ∈ Parts, (id A).card = c := by
      intro A hA; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA; exact hC_card a
    rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_comm]
  let RParts : Finset (Finset V) := Parts.filter fun A => (A ∩ R).Nonempty
  have hRP_card : RParts.card ≤ 5 := by
    have hle : RParts.card ≤ R.card := by
      have hsub : RParts ⊆ R.image C_of := by
        intro A hA
        obtain ⟨hAP, ⟨r, hr⟩⟩ := Finset.mem_filter.mp hA
        obtain ⟨hrA, hrR⟩ := Finset.mem_inter.mp hr
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hAP
        exact Finset.mem_image.mpr ⟨r, hrR, hC_eq a r hrA⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    dsimp only [R, U] at hle; omega
  let eR : Fin RParts.card ≃ {A // A ∈ RParts} := (RParts.equivFin).symm
  let idxOf : {A // A ∈ RParts} → Fin 5 := fun A =>
    ⟨(eR.symm A).1, lt_of_lt_of_le (eR.symm A).2 hRP_card⟩
  have hidx_inj : Function.Injective idxOf := fun A B h =>
    eR.symm.injective (Fin.ext (by simpa [idxOf] using congrArg Fin.val h))
  let f : V → Fin 5 := fun x =>
    if hx : x ∈ R then
      idxOf ⟨C_of x, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ⟨x, Finset.mem_inter.mpr ⟨hC_mem x,
          hx⟩⟩⟩⟩
    else 0
  refine ⟨hdvd, f, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hfeq
    have hxR : x ∈ R := hx; have hyR : y ∈ R := hy
    dsimp only [f] at hfeq
    simp only [hxR, hyR, ↓reduceDIte] at hfeq
    have hCeq : C_of x = C_of y := congrArg Subtype.val (hidx_inj hfeq)
    exact hKH (hC_clq x x (hC_mem x) y (hCeq ▸ hC_mem y) hxy)
  · intro i
    by_cases hi : i.1 < RParts.card
    · let A := (eR ⟨i.1, hi⟩).1
      have hsub : (R.filter fun x => f x = i) ⊆ A := by
        intro x hx
        obtain ⟨hxR, hfx⟩ := Finset.mem_filter.mp hx
        dsimp only [f] at hfx
        simp only [hxR, ↓reduceDIte] at hfx
        have hCA : C_of x = A := by
          have hval := congrArg Fin.val hfx
          dsimp only [idxOf] at hval
          have heq' : eR.symm ⟨C_of x, _⟩ = ⟨i.1, hi⟩ := Fin.ext hval
          have := congrArg (fun q => (eR q).1) heq'
          simpa [A] using this
        rw [← hCA]; exact hC_mem x
      have hA_card : A.card = c := by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (eR ⟨i.1, hi⟩).2).1
        dsimp only [A]; rw [← ha]; exact hC_card a
      have hle := Finset.card_le_card hsub
      rw [hA_card] at hle
      exact hle
    · have hemp : (R.filter fun x => f x = i) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hxR, hfx⟩
        dsimp only [f] at hfx; simp only [hxR, ↓reduceDIte] at hfx
        have hval := congrArg Fin.val hfx; dsimp only [idxOf] at hval
        exact hi (hval ▸ (eR.symm _).2)
      change (R.filter fun x => f x = i).card ≤ c
      rw [hemp, Finset.card_empty]; omega
  · have hterm : ∀ i : Fin 5,
        (if (R.filter fun x => f x = i).Nonempty then
          c - (R.filter fun x => f x = i).card
        else 0) =
        if hi : i.1 < RParts.card then ((eR ⟨i.1, hi⟩).1 ∩ U).card else 0 := by
      intro i
      by_cases hi : i.1 < RParts.card
      · let A := (eR ⟨i.1, hi⟩).1
        have hAR_ne : (A ∩ R).Nonempty := (Finset.mem_filter.mp (eR ⟨i.1, hi⟩).2).2
        have hA_card : A.card = c := by
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (eR ⟨i.1, hi⟩).2).1
          dsimp only [A]; rw [← ha]; exact hC_card a
        have heq_set : (R.filter fun x => f x = i) = A ∩ R := by
          ext v; simp only [Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨hvR, hfv⟩
            dsimp only [f] at hfv; simp only [hvR, ↓reduceDIte] at hfv
            have hCA : C_of v = A := by
              have hval := congrArg Fin.val hfv; dsimp only [idxOf] at hval
              have heq' : eR.symm ⟨C_of v, _⟩ = ⟨i.1, hi⟩ := Fin.ext hval
              have := congrArg (fun q => (eR q).1) heq'
              simpa [A] using this
            exact ⟨hCA ▸ hC_mem v, hvR⟩
          · rintro ⟨hvA, hvR⟩
            refine ⟨hvR, ?_⟩
            have hCA : C_of v = A := by
              obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (eR ⟨i.1, hi⟩).2).1
              dsimp only [A] at hvA ⊢; rw [← ha] at hvA ⊢; exact hC_eq a v hvA
            dsimp only [f]; simp only [hvR, ↓reduceDIte]
            apply Fin.ext; dsimp only [idxOf]
            have hmem_v : C_of v ∈ RParts := hCA ▸ (eR ⟨i.1, hi⟩).2
            have hsubeq : (⟨C_of v, hmem_v⟩ : {B // B ∈ RParts}) = eR ⟨i.1, hi⟩ := Subtype.ext hCA
            rw [hsubeq, Equiv.symm_apply_apply]
        have hpart_A : (A ∩ U).card + (A ∩ R).card = A.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext v; simp only [R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
              Finset.mem_univ, true_and]; tauto
          · rw [Finset.disjoint_left]; intro v h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
        rw [heq_set]
        simp only [hAR_ne, ↓reduceIte, hi, ↓reduceDIte]
        dsimp only [A] at hpart_A hA_card ⊢
        omega
      · have hemp : (R.filter fun x => f x = i) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hxR, hfx⟩
          dsimp only [f] at hfx; simp only [hxR, ↓reduceDIte] at hfx
          have hval := congrArg Fin.val hfx; dsimp only [idxOf] at hval
          exact hi (hval ▸ (eR.symm _).2)
        rw [hemp]; simp [hi]
    change (∑ i : Fin 5,
      if (R.filter fun x => f x = i).Nonempty then c - (R.filter fun x => f x = i).card else 0) ≤
      U.card
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    have hsum_eq : (∑ i : Fin 5, if hi : i.1 < RParts.card then ((eR ⟨i.1,
        hi⟩).1 ∩ U).card else 0) = ∑ A ∈ RParts, (A ∩ U).card := by
      have h1 : (∑ i : Fin 5, if hi : i.1 < RParts.card then ((eR ⟨i.1, hi⟩).1 ∩ U).card else 0) =
          ∑ i : Fin RParts.card, ((eR i).1 ∩ U).card := by
        have hflt : (∑ i : Fin 5, if hi : i.1 < RParts.card then
              ((eR ⟨i.1, hi⟩).1 ∩ U).card else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < RParts.card),
              if hi : i.1 < RParts.card then ((eR ⟨i.1, hi⟩).1 ∩ U).card else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with h <;> rfl
        rw [hflt]
        refine Finset.sum_bij (fun (i : Fin 5) hi => (⟨i.1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi⟩ :
            Fin RParts.card)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro j _
          exact ⟨⟨j.1, lt_of_lt_of_le j.2 hRP_card⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [hi, ↓reduceDIte]
      rw [h1]
      rw [Equiv.sum_comp eR (fun A : {B // B ∈ RParts} => (A.1 ∩ U).card)]
      exact Finset.sum_coe_sort RParts (fun A => (A ∩ U).card)
    rw [hsum_eq]
    have hdisjU : (RParts : Set (Finset V)).PairwiseDisjoint (fun A => A ∩ U) := by
      intro A hA B hB hne
      exact (hdisj (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1 hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hdisjU]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)

private theorem small_nonUniv_mpr {H : SimpleGraph V} [DecidableRel H.Adj]
    {c : ℕ} (hc : 1 ≤ c)
    (h : c ∣ Fintype.card V ∧
      ∃ f : V → Fin 5,
        (∀ x ∈ Finset.univ \ universalVerts H, ∀ y ∈ Finset.univ \ universalVerts H,
          x ≠ y → f x = f y → H.Adj x y) ∧
        (∀ i : Fin 5, ((Finset.univ \ universalVerts H).filter fun x => f x = i).card ≤ c) ∧
        (∑ i : Fin 5,
          if ((Finset.univ \ universalVerts H).filter fun x => f x = i).Nonempty then
            c - ((Finset.univ \ universalVerts H).filter fun x => f x = i).card
          else 0) ≤ (universalVerts H).card) :
    HasSpanningUniformCluster H c := by
  let U := universalVerts H
  let R := Finset.univ \ U
  rcases h with ⟨⟨d, hd⟩, f, hf_clq, hf_le, hdef_le⟩
  classical
  let cls : Fin 5 → Finset V := fun i => R.filter fun x => f x = i
  let def_i : Fin 5 → ℕ := fun i => if (cls i).Nonempty then c - (cls i).card else 0
  have hsum_def : ∑ i : Fin 5, def_i i ≤ U.card := hdef_le
  let pref : ℕ → ℕ := fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.1 < k), def_i i
  have hpref5 : pref 5 = ∑ i : Fin 5, def_i i := by
    have hfilt : (Finset.univ.filter fun i : Fin 5 => i.1 < 5) = Finset.univ := by
      ext i; simp
    simp only [pref, hfilt]
  let eU : U ≃ Fin U.card := U.equivFin
  let cid : V → ℕ := fun v =>
    if hv : v ∈ U then
      let idx := (eU ⟨v, hv⟩).1
      if idx < pref 5 then
        if idx < pref 1 then 0
        else if idx < pref 2 then 1
        else if idx < pref 3 then 2
        else if idx < pref 4 then 3
        else 4
      else
        5 + (idx - pref 5) / c
    else
      (f v).1
  have hpref_step : ∀ k (hk : k < 5), pref (k + 1) = pref k + def_i ⟨k, hk⟩ := by
    intro k hk
    dsimp [pref]
    have hsplit : Finset.univ.filter (fun i : Fin 5 => i.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin 5 => i.1 < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
  have hpref0 : pref 0 = 0 := by simp [pref]
  have hpref_mono : ∀ a b, a ≤ b → pref a ≤ pref b := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
  have hcid_U_lt : ∀ (v : V) (hv : v ∈ U) (i : Fin 5),
      (cid v = i.1) ↔ (pref i.1 ≤ (eU ⟨v, hv⟩).1 ∧ (eU ⟨v, hv⟩).1 < pref (i.1 + 1)) := by
    intro v hv i
    have hp0 := hpref0
    have hp1 := hpref_mono 0 1 (by omega)
    have hp2 := hpref_mono 1 2 (by omega)
    have hp3 := hpref_mono 2 3 (by omega)
    have hp4 := hpref_mono 3 4 (by omega)
    have hp5 := hpref_mono 4 5 (by omega)
    dsimp only [cid]
    simp only [hv, ↓reduceDIte]
    set idx := (eU ⟨v, hv⟩).1
    have hge5 : 5 ≤ 5 + (idx - pref 5) / c := Nat.le_add_right 5 _
    fin_cases i
    · change _ = 0 ↔ pref 0 ≤ idx ∧ idx < pref 1
      constructor
      · intro h; split_ifs at h <;> exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; split_ifs <;> omega
    · change _ = 1 ↔ pref 1 ≤ idx ∧ idx < pref 2
      constructor
      · intro h; split_ifs at h <;> exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; split_ifs <;> omega
    · change _ = 2 ↔ pref 2 ≤ idx ∧ idx < pref 3
      constructor
      · intro h; split_ifs at h <;> exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; split_ifs <;> omega
    · change _ = 3 ↔ pref 3 ≤ idx ∧ idx < pref 4
      constructor
      · intro h; split_ifs at h <;> exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; split_ifs <;> omega
    · change _ = 4 ↔ pref 4 ≤ idx ∧ idx < pref 5
      constructor
      · intro h; split_ifs at h <;> exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; split_ifs <;> omega
  have hcid_U_ge : ∀ (v : V) (hv : v ∈ U) (q : ℕ),
      (cid v = 5 + q) ↔
        (pref 5 + q * c ≤ (eU ⟨v, hv⟩).1 ∧ (eU ⟨v, hv⟩).1 < pref 5 + (q + 1) * c) := by
    intro v hv q
    dsimp only [cid]
    simp only [hv, ↓reduceDIte]
    set idx := (eU ⟨v, hv⟩).1
    by_cases hlt : idx < pref 5
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro h; split_ifs at h <;> omega
      · intro h; omega
    · simp only [hlt, ↓reduceIte]
      constructor
      · intro h
        have hq : (idx - pref 5) / c = q := by omega
        constructor
        · have := Nat.div_mul_le_self (idx - pref 5) c; rw [hq] at this; omega
        · have := Nat.lt_mul_div_succ (idx - pref 5) (by omega : 0 < c)
          rw [hq, mul_comm c (q + 1)] at this; omega
      · rintro ⟨h1, h2⟩
        have hq : (idx - pref 5) / c = q := by
          apply Nat.div_eq_of_lt_le
          · omega
          · rw [Nat.add_mul, one_mul] at h2 ⊢; omega
        omega
  let K : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ cid x = cid y
      symm := ⟨fun _ _ ⟨hne, heq⟩ => ⟨hne.symm, heq.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hKH : K ≤ H := by
    intro x y ⟨hne, heq⟩
    by_cases hxU : x ∈ U
    · exact (Finset.mem_filter.mp hxU).2 y hne.symm
    · by_cases hyU : y ∈ U
      · exact ((Finset.mem_filter.mp hyU).2 x hne).symm
      · have hx_cid : cid x = (f x).1 := by simp [cid, hxU]
        have hy_cid : cid y = (f y).1 := by simp [cid, hyU]
        rw [hx_cid, hy_cid] at heq
        exact hf_clq x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩)
          y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyU⟩) hne (Fin.ext heq)
  have hrem_dvd : c ∣ (U.card - pref 5) := by
    have htot : U.card + R.card = Fintype.card V := by
      have hdisj : Disjoint U R := disjoint_sdiff_self_right
      rw [← Finset.card_union_of_disjoint hdisj]
      have hu : U ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [hu, Finset.card_univ]
    have hR_sum : R.card = ∑ i : Fin 5, (cls i).card := by
      have hpartR : R = Finset.univ.biUnion cls := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_filter]
        exact ⟨fun hv => ⟨f v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
      have hdisjC : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint cls := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro v h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpartR, Finset.card_biUnion hdisjC]
    have hsum_ne : pref 5 + R.card =
        c * (Finset.univ.filter fun i : Fin 5 => (cls i).Nonempty).card := by
      rw [hpref5, hR_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin 5, def_i i + (cls i).card =
          if (cls i).Nonempty then c else 0 := by
        intro i; dsimp [def_i]
        split_ifs with hne
        · have hle : (cls i).card ≤ c := hf_le i
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite, Finset.sum_const,
        Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
    have hle_p : pref 5 ≤ U.card := by rw [hpref5]; exact hsum_def
    have hsub_eq : U.card - pref 5 =
        c * (d - (Finset.univ.filter fun i : Fin 5 => (cls i).Nonempty).card) := by
      rw [Nat.mul_sub_left_distrib, ← hd, ← htot, ← hsum_ne]; omega
    exact ⟨d - (Finset.univ.filter fun i : Fin 5 => (cls i).Nonempty).card, hsub_eq⟩
  have hfiber_card : ∀ v : V, (Finset.univ.filter fun w : V => cid w = cid v).card = c := by
    intro v
    by_cases hlt5 : cid v < 5
    · let i : Fin 5 := ⟨cid v, hlt5⟩
      have hsplit : (Finset.univ.filter fun w : V => cid w = i.1) =
          (U.filter fun w => cid w = i.1) ∪ cls i := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, cls]
        constructor
        · intro hw
          by_cases hwU : w ∈ U
          · exact Or.inl ⟨hwU, hw⟩
          · right
            refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwU⟩, ?_⟩
            have : cid w = (f w).1 := by simp [cid, hwU]
            exact Fin.ext (this.symm.trans hw)
        · rintro (⟨_, hw⟩ | ⟨hwR, hfw⟩)
          · exact hw
          · have hwU : w ∉ U := (Finset.mem_sdiff.mp hwR).2
            simp [cid, hwU, hfw]
      have hdisj : Disjoint (U.filter fun w => cid w = i.1) (cls i) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      have hUcard : (U.filter fun w => cid w = i.1).card = def_i i := by
        have himg : (U.filter fun w => cid w = i.1).card =
            (Finset.univ.filter fun k : Fin U.card => pref i.1 ≤ k.1 ∧
              k.1 < pref (i.1 + 1)).card := by
          refine Finset.card_bij (fun w hw => eU ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
          · intro w hw
            obtain ⟨hwU, hwc⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcid_U_lt w hwU i).mp hwc⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            exact congrArg Subtype.val (eU.injective heq)
          · intro k hk
            obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hk
            refine ⟨(eU.symm k).1, Finset.mem_filter.mpr ⟨(eU.symm k).2,
              (hcid_U_lt (eU.symm k).1 (eU.symm k).2 i).mpr (by simpa using ⟨h1, h2⟩)⟩,
              by simp⟩
        rw [himg]
        have hle_U : pref (i.1 + 1) ≤ U.card := by
          have := hpref_mono (i.1 + 1) 5 (by omega)
          rw [hpref5] at this; exact le_trans this hsum_def
        have hstep := hpref_step i.1 i.2
        simp only [Fin.eta] at hstep
        have hbij2 : (Finset.univ.filter fun k : Fin U.card => pref i.1 ≤ k.1 ∧
          k.1 < pref (i.1 + 1)).card =
            (Finset.Ico (pref i.1) (pref (i.1 + 1))).card := by
          refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact Finset.mem_Ico.mpr hk
          · intro a _ b _ h; exact Fin.ext h
          · intro n hn
            obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
            exact ⟨⟨n, lt_of_lt_of_le h2 hle_U⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
        rw [hbij2, Nat.card_Ico, hstep]; omega
      have hcls_ne_i : (cls i).Nonempty := by
        by_contra hemp
        have hd0 : def_i i = 0 := by simp [def_i, hemp]
        have hv_mem : v ∈ (U.filter fun w => cid w = i.1) ∪ cls i := by
          rw [← hsplit]; simp [i]
        rcases Finset.mem_union.mp hv_mem with hvU | hvC
        · have hpos : 0 < (U.filter fun w => cid w = i.1).card := Finset.card_pos.mpr ⟨v, hvU⟩
          omega
        · exact hemp ⟨v, hvC⟩
      have hle : (cls i).card ≤ c := hf_le i
      change (Finset.univ.filter fun w : V => cid w = i.1).card = c
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hUcard]
      dsimp only [def_i]; simp only [hcls_ne_i, ↓reduceIte]; omega
    · let q := cid v - 5
      have hq_eq : cid v = 5 + q := by omega
      have hsubU : (Finset.univ.filter fun w : V => cid w = 5 + q) =
          U.filter fun w => cid w = 5 + q := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hw
          refine ⟨?_, hw⟩
          by_contra hwU
          have hlt : cid w < 5 := by simp [cid, hwU]
          omega
        · exact And.right
      have hvU : v ∈ U := by
        have hv_mem : v ∈ U.filter fun w => cid w = 5 + q := by
          rw [← hsubU]; simp [hq_eq]
        exact (Finset.mem_filter.mp hv_mem).1
      have hidx_bounds := (hcid_U_ge v hvU q).mp hq_eq
      obtain ⟨m, hm⟩ := hrem_dvd
      have hle_p : pref 5 ≤ U.card := by rw [hpref5]; exact hsum_def
      have hq_lt_m : q < m := by
        have h1 : pref 5 + q * c < U.card := lt_of_le_of_lt hidx_bounds.1 (eU ⟨v, hvU⟩).2
        have h2 : q * c < c * m := by omega
        rw [mul_comm] at h2
        exact (Nat.mul_lt_mul_left (by omega : 0 < c)).mp h2
      have hhi_le : pref 5 + (q + 1) * c ≤ U.card := by
        have hqm : (q + 1) * c ≤ m * c := Nat.mul_le_mul_right c hq_lt_m
        rw [mul_comm] at hm; omega
      rw [hq_eq, hsubU]
      have himg : (U.filter fun w => cid w = 5 + q).card =
          (Finset.Ico (pref 5 + q * c) (pref 5 + (q + 1) * c)).card := by
        refine Finset.card_bij (fun w hw => (eU ⟨w, (Finset.mem_filter.mp hw).1⟩).1) ?_ ?_ ?_
        · intro w hw
          obtain ⟨hwU, hwc⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_Ico.mpr ((hcid_U_ge w hwU q).mp hwc)
        · intro w₁ hw₁ w₂ hw₂ heq
          exact congrArg Subtype.val (eU.injective (Fin.ext heq))
        · intro n hn
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
          let k : Fin U.card := ⟨n, lt_of_lt_of_le h2 hhi_le⟩
          refine ⟨(eU.symm k).1, Finset.mem_filter.mpr ⟨(eU.symm k).2,
            (hcid_U_ge (eU.symm k).1 (eU.symm k).2 q).mpr (by simpa [k] using ⟨h1, h2⟩)⟩,
            by simp [k]⟩
      rw [himg, Nat.card_Ico, Nat.add_mul, one_mul]; omega
  refine ⟨K, hKH, ?_, ?_⟩
  · rw [isUniformClusterGraph_iff_cluster_and_regular]
    refine ⟨isClusterGraph_iff_adj_trans.mpr fun x y z hxz hxy hyz => ⟨hxz, hxy.2.trans hyz.2⟩, ?_⟩
    intro u v
    have hdeg : ∀ x : V, K.degree x = c - 1 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hfib := hfiber_card x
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
      rw [heq, Finset.card_insert_of_notMem (by simp)] at hfib
      omega
    rw [hdeg u, hdeg v]
  · intro v
    refine ⟨Finset.univ.filter fun w : V => cid w = cid v, by simp, hfiber_card v,
      fun x hx y hy hxy => ⟨hxy,
        (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm⟩,
      fun x hx y hxy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hxy.2.symm.trans (Finset.mem_filter.mp hx).2⟩⟩

/-- Exact characterization of `HasSpanningUniformCluster H c` when `U = universalVerts H` and
`R = univ \ U` has size `|R| ≤ 5`: it holds iff `c ≥ 1`, `c ∣ |V|`, and there exists a clique
coloring `f : V → Fin 5` of `H[R]` such that every color class in `R` has size `≤ c` and the total
deficit `∑_{i : (R ∩ f⁻¹(i)) ≠ ∅} (c - |R ∩ f⁻¹(i)|)` is at most `|U|`. -/
theorem hasSpanningUniformCluster_of_small_nonUniv {H : SimpleGraph V} [DecidableRel H.Adj]
    {c : ℕ} (hc : 1 ≤ c) (hR5 : (Finset.univ \ universalVerts H).card ≤ 5) :
    HasSpanningUniformCluster H c ↔
      c ∣ Fintype.card V ∧
      ∃ f : V → Fin 5,
        (∀ x ∈ Finset.univ \ universalVerts H, ∀ y ∈ Finset.univ \ universalVerts H,
          x ≠ y → f x = f y → H.Adj x y) ∧
        (∀ i : Fin 5, ((Finset.univ \ universalVerts H).filter fun x => f x = i).card ≤ c) ∧
        (∑ i : Fin 5,
          if ((Finset.univ \ universalVerts H).filter fun x => f x = i).Nonempty then
            c - ((Finset.univ \ universalVerts H).filter fun x => f x = i).card
          else 0) ≤ (universalVerts H).card :=
  ⟨small_nonUniv_mp hR5, small_nonUniv_mpr hc⟩

end LeafSmallNonUniv

end Papers.arxiv_2404_10023
