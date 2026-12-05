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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Structural Dichotomy for Connected `C_4`-Free Score-`≤ 2` Graphs (`arXiv:2404.10023`, §5.3)
-/

public section

namespace Papers.arxiv_2404_10023

open SimpleGraph Finset

section Dichotomy

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem connected_c4Free_score2_dichotomy {H : SimpleGraph V} [DecidableRel H.Adj]
    (hconn : H.Connected) (hc4 : IsC4Free H) (hscore : IsScoreAtMostTwo H) :
    Fintype.card V ≤ 6 ∨
    (∀ v : V, (H.neighborFinset v).card ≤ 2) ∨
    (Finset.univ \ universalVerts H).card ≤ 5 := by
  by_cases hle6 : Fintype.card V ≤ 6
  · exact Or.inl hle6
  by_cases hdeg2 : ∀ v : V, (H.neighborFinset v).card ≤ 2
  · exact Or.inr (Or.inl hdeg2)
  right; right
  push Not at hdeg2
  -- Case 1: H has at least one universal vertex.
  by_cases huniv : (universalVerts H).Nonempty
  · obtain ⟨u₀, hu₀⟩ := huniv
    simp only [universalVerts_def, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
    let R := {x : V // x ∈ Finset.univ \ universalVerts H}
    let K : SimpleGraph R :=
      { Adj := fun x y => x ≠ y ∧ ¬ H.Adj x.1 y.1
        symm := ⟨fun x y ⟨hne, hna⟩ => ⟨hne.symm, fun h => hna h.symm⟩⟩
        loopless := ⟨fun x ⟨hne, _⟩ => hne rfl⟩ }
    have hK_min : ∀ x : R, 1 ≤ (K.neighborFinset x).card := by
      intro x
      have hx_nu : x.1 ∉ universalVerts H := (Finset.mem_sdiff.mp x.2).2
      simp only [universalVerts_def, Finset.mem_filter, Finset.mem_univ,
        true_and, not_forall] at hx_nu
      obtain ⟨y, hy_ne, hna⟩ := hx_nu
      have hy_nu : y ∉ universalVerts H := by
        intro hyu
        simp only [universalVerts_def, Finset.mem_filter, Finset.mem_univ, true_and] at hyu
        exact hna (hyu x.1 hy_ne.symm).symm
      refine Finset.card_pos.mpr ⟨⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_nu⟩⟩, ?_⟩
      rw [K.mem_neighborFinset]
      exact ⟨fun h => hy_ne (congrArg Subtype.val h).symm, hna⟩
    have hK_max : ∀ x : R, (K.neighborFinset x).card ≤ 2 := by
      intro x
      have hx_ne_u0 : x.1 ≠ u₀ := fun h => by
        have hx_nu : x.1 ∉ universalVerts H := (Finset.mem_sdiff.mp x.2).2
        rw [h] at hx_nu
        exact hx_nu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩)
      have hsc := hscore u₀ x.1 (hu₀ x.1 hx_ne_u0)
      let S := Finset.univ.filter fun w => H.Adj u₀ w ∧ w ≠ x.1 ∧ ¬ H.Adj x.1 w
      have hinj : Function.Injective (Subtype.val : R → V) := Subtype.val_injective
      have hsub : (K.neighborFinset x).image Subtype.val ⊆ S := by
        intro y hy
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset] at hy
        obtain ⟨z, ⟨hxz, hna⟩, rfl⟩ := hy
        have hz_ne_u0 : z.1 ≠ u₀ := fun h => by
          have hz_nu : z.1 ∉ universalVerts H := (Finset.mem_sdiff.mp z.2).2
          rw [h] at hz_nu
          exact hz_nu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hu₀ z.1 hz_ne_u0, fun h => hxz (Subtype.ext h.symm), hna⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj] at hle
      rw [edgeScore_eq_add] at hsc
      dsimp only [S] at hle
      omega
    have hK_no2k2 : ∀ a b c d : R, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        K.Adj a b → K.Adj c d →
        ¬ K.Adj a c → ¬ K.Adj a d → ¬ K.Adj b c → ¬ K.Adj b d → False := by
      intro a b c d hab hac had hbc hbd hcd hadj_ab hadj_cd hnac hnad hnbc hnbd
      have h1 : H.Adj a.1 c.1 := by
        by_contra h; exact hnac ⟨hac, h⟩
      have h2 : H.Adj c.1 b.1 := by
        by_contra h; exact hnbc ⟨hbc, fun h' => h h'.symm⟩
      have h3 : H.Adj b.1 d.1 := by
        by_contra h; exact hnbd ⟨hbd, h⟩
      have h4 : H.Adj d.1 a.1 := by
        by_contra h; exact hnad ⟨had, fun h' => h h'.symm⟩
      exact hc4 a.1 c.1 b.1 d.1
        ⟨fun h => hac (Subtype.ext h), fun h => hab (Subtype.ext h),
         fun h => had (Subtype.ext h), fun h => hbc (Subtype.ext h.symm),
         fun h => hcd (Subtype.ext h), fun h => hbd (Subtype.ext h),
         h1, h2, h3, h4, hadj_ab.2, hadj_cd.2⟩
    have hcard := no_induced_2K2_card_le_five K hK_min hK_max hK_no2k2
    rwa [Fintype.card_coe] at hcard
  · -- Case 2: H has NO universal vertices, |V| ≥ 7, and Δ ≥ 3 — derive contradiction!
    exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at huniv
    have hno_univ : ∀ x : V, ∃ y : V, y ≠ x ∧ ¬ H.Adj x y := by
      intro x
      have hx : x ∉ universalVerts H := by rw [huniv]; simp
      simp only [universalVerts_def, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      push Not at hx
      exact hx
    obtain ⟨v₀, hv₀⟩ := hdeg2
    -- Pick a vertex `v` of maximum degree `Δ ≥ 3`.
    obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset V)
      (fun x => (H.neighborFinset x).card) ⟨v₀, Finset.mem_univ v₀⟩
    have hv_ge3 : 3 ≤ (H.neighborFinset v).card := by
      have := hv_max v₀ (Finset.mem_univ v₀); omega
    have hv_max' : ∀ x : V, (H.neighborFinset x).card ≤ (H.neighborFinset v).card :=
      fun x => hv_max x (Finset.mem_univ x)
    -- Since `v` is not universal and `H` is connected, there is an edge `u - w` with `u ∈ N(v)`,
    -- `w ∉ N[v]`.
    obtain ⟨w₀, hw₀_ne, hw₀_na⟩ := hno_univ v
    have hex_uw : ∃ u w : V, H.Adj v u ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w := by
      -- Walk from `v` to `w₀`; take the first step leaving `N[v]`!
      obtain ⟨p⟩ := hconn v w₀
      have hstep : ∀ {a b : V} (q : H.Walk a b), (a = v ∨ H.Adj v a) →
          (b ≠ v ∧ ¬ H.Adj v b) → ∃ u w : V, H.Adj v u ∧ H.Adj u w ∧ w ≠ v ∧ ¬ H.Adj v w := by
        intro a b q
        induction q with
        | nil =>
          intro ha hb
          rcases ha with rfl | hadj
          · exact absurd rfl hb.1
          · exact absurd hadj hb.2
        | @cons a b c hab q ih =>
          intro ha hc
          by_cases hb : b = v ∨ H.Adj v b
          · exact ih hb hc
          · push Not at hb
            rcases ha with rfl | hva
            · exact absurd hab hb.2
            · exact ⟨a, b, hva, hab, hb.1, hb.2⟩
      exact hstep p (Or.inl rfl) ⟨hw₀_ne, hw₀_na⟩
    obtain ⟨u, w, huv, huw, hwv_ne, hvw_na⟩ := hex_uw
    obtain ⟨hdeg_u, hAu_eq, hAv_card⟩ :=
      maxDeg_ext_neighbor_exact hscore hv_max' huv huw hvw_na hwv_ne
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hAv_card
    have hz_in : z ∈ Finset.univ.filter fun t => H.Adj v t ∧ t ≠ u ∧ ¬ H.Adj u t := by
      rw [hz_eq]; simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz_in
    obtain ⟨hvz, hzu_ne, huz_na⟩ := hz_in
    set C := H.neighborFinset v ∩ H.neighborFinset u
    have hC_card : C.card + 2 = (H.neighborFinset v).card := by
      have hsplit : H.neighborFinset v = insert u (insert z C) := by
        ext t; simp only [C, Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hvt
          by_cases htu : t = u
          · exact Or.inl htu
          · by_cases hut : H.Adj u t
            · exact Or.inr (Or.inr ⟨hvt, hut⟩)
            · have ht : t ∈ ({z} : Finset V) := by
                rw [← hz_eq]; simp [hvt, htu, hut]
              exact Or.inr (Or.inl (Finset.mem_singleton.mp ht))
        · rintro (rfl | rfl | ⟨hvt, _⟩) <;> assumption
      have hu_not : u ∉ insert z C := by
        simp [C, SimpleGraph.mem_neighborFinset, hzu_ne.symm]
      have hz_not : z ∉ C := by
        simp [C, SimpleGraph.mem_neighborFinset, huz_na]
      rw [hsplit, Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hz_not]
    -- Step A: Show `|C| ≤ 2` (i.e. `Δ ≤ 4`)!
    have hC_le2 : C.card ≤ 2 := by
      by_contra hC3
      have hC_ge3 : 3 ≤ C.card := by omega
      -- At most 1 vertex of C is non-adjacent to w (by score(u, w) ≤ 2).
      have hmw_le1 : (C.filter fun x => ¬ H.Adj w x).card ≤ 1 := by
        have hsc_uw := hscore u w huw
        rw [edgeScore_eq_add] at hsc_uw
        have hsub : insert v (C.filter fun x => ¬ H.Adj w x) ⊆
            Finset.univ.filter fun t => H.Adj u t ∧ t ≠ w ∧ ¬ H.Adj w t := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, C,
            Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ht ⊢
          rcases ht with rfl | ⟨⟨hvt, hut⟩, hnw⟩
          · exact ⟨huv.symm, hwv_ne.symm, fun h => hvw_na h.symm⟩
          · exact ⟨hut, fun h => hvw_na (h ▸ hvt), hnw⟩
        have hv_not : v ∉ C.filter fun x => ¬ H.Adj w x := by
          simp [C, SimpleGraph.mem_neighborFinset]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_not] at hle
        omega
      -- At most 1 vertex of C is non-adjacent to z (by score(v, z) ≤ 2).
      have hmz_le1 : (C.filter fun x => ¬ H.Adj z x).card ≤ 1 := by
        have hsc_vz := hscore v z hvz
        rw [edgeScore_eq_add] at hsc_vz
        have hsub : insert u (C.filter fun x => ¬ H.Adj z x) ⊆
            Finset.univ.filter fun t => H.Adj v t ∧ t ≠ z ∧ ¬ H.Adj z t := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, C,
            Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ht ⊢
          rcases ht with rfl | ⟨⟨hvt, hut⟩, hnz⟩
          · exact ⟨huv, hzu_ne.symm, fun h => huz_na h.symm⟩
          · exact ⟨hvt, fun h => huz_na (h ▸ hut), hnz⟩
        have hu_not : u ∉ C.filter fun x => ¬ H.Adj z x := by
          simp [C, SimpleGraph.mem_neighborFinset]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu_not] at hle
        omega
      -- Helper: any x ∈ C adjacent to both w and z has a unique non-neighbor y ∈ C \ {x},
      -- and that y is non-adjacent to BOTH w and z!
      have hex_nonnbr : ∀ x ∈ C, H.Adj w x → H.Adj z x →
          ∃ y ∈ C, y ≠ x ∧ ¬ H.Adj x y ∧ ¬ H.Adj w y ∧ ¬ H.Adj z y := by
        intro x hx hwx hzx
        have hxv : H.Adj v x := (H.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx).1
        have hxu : H.Adj u x := (H.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).2
        have hx_le : (H.neighborFinset x).card ≤ C.card + 2 := by
          have := hv_max' x; omega
        -- If x were adjacent to all y ∈ C \ {x}, then N(x) ⊇ {v, u, w, z} ∪ (C \ {x}) has size
        -- 4 + (|C| - 1) = |C| + 3 > |C| + 2!
        have hex_y : ∃ y ∈ C, y ≠ x ∧ ¬ H.Adj x y := by
          by_contra hall; push Not at hall
          have hsub : ({v, u, w, z} : Finset V) ∪ (C \ {x}) ⊆ H.neighborFinset x := by
            intro t ht
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
              SimpleGraph.mem_neighborFinset] at ht ⊢
            rcases ht with (rfl | rfl | rfl | rfl) | ⟨htC, htx⟩
            · exact hxv.symm
            · exact hxu.symm
            · exact hwx.symm
            · exact hzx.symm
            · exact hall t htC htx
          have hdisj : Disjoint ({v, u, w, z} : Finset V) (C \ {x}) := by
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
            have htC := (Finset.mem_sdiff.mp ht2).1
            simp only [C, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at htC
            rcases ht1 with rfl | rfl | rfl | rfl
            · exact htC.1.ne rfl
            · exact htC.2.ne rfl
            · exact hvw_na htC.1
            · exact huz_na htC.2
          have h4 : ({v, u, w, z} : Finset V).card = 4 := by
            have hzw_ne : z ≠ w := fun h => hvw_na (h ▸ hvz)
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_pair hzw_ne.symm]
            · simp [huw.ne, hzu_ne.symm]
            · simp [huv.ne, hwv_ne.symm, hvz.ne]
          have hcs : (C \ {x}).card = C.card - 1 := by
            have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hx)
            rw [Finset.card_singleton] at h; omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, h4, hcs] at hle
          omega
        obtain ⟨y, hyC, hyx, hnxy⟩ := hex_y
        have hyv : H.Adj v y := (H.mem_neighborFinset v y).mp (Finset.mem_inter.mp hyC).1
        have hyu : H.Adj u y := (H.mem_neighborFinset u y).mp (Finset.mem_inter.mp hyC).2
        have hnwy : ¬ H.Adj w y := by
          intro hwy
          exact hc4 v x w y ⟨hxv.ne, hwv_ne.symm, hyv.ne, hwx.ne.symm, hyx.symm, hwy.ne,
            hxv, hwx.symm, hwy, hyv.symm, hvw_na, hnxy⟩
        have hnzy : ¬ H.Adj z y := by
          intro hzy
          exact hc4 u x z y ⟨hxu.ne, hzu_ne.symm, hyu.ne, hzx.ne.symm, hyx.symm, hzy.ne,
            hxu, hzx.symm, hzy, hyu.symm, huz_na, hnxy⟩
        exact ⟨y, hyC, hyx, hnxy, hnwy, hnzy⟩
      -- Since |C| ≥ 3 and at most 1 vertex misses w and at most 1 misses z, there exists x₁ ∈ C
      -- adjacent to both w and z.
      have hgood_pos : 1 ≤ (C \ ((C.filter fun t => ¬ H.Adj w t) ∪
          (C.filter fun t => ¬ H.Adj z t))).card := by
        have hsub : (C.filter fun t => ¬ H.Adj w t) ∪ (C.filter fun t => ¬ H.Adj z t) ⊆ C :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hsd := Finset.card_sdiff_add_card_eq_card hsub
        have hu := Finset.card_union_le (C.filter fun t => ¬ H.Adj w t)
          (C.filter fun t => ¬ H.Adj z t)
        omega
      obtain ⟨x₁, hx₁_in⟩ := Finset.card_pos.mp hgood_pos
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, not_or, not_and,
        not_not] at hx₁_in
      obtain ⟨hx₁C, hx₁_not⟩ := hx₁_in
      have hwx₁ : H.Adj w x₁ := hx₁_not.1 hx₁C
      have hzx₁ : H.Adj z x₁ := hx₁_not.2 hx₁C
      obtain ⟨y, hyC, hyx₁, hnx₁y, hnwy, hnzy⟩ := hex_nonnbr x₁ hx₁C hwx₁ hzx₁
      -- Since y is the UNIQUE vertex of C missing w and the UNIQUE vertex of C missing z,
      -- any third vertex x₂ ∈ C \ {x₁, y} is ALSO adjacent to both w and z!
      have hrest_pos : 1 ≤ (C \ {x₁, y}).card := by
        have hsub : ({x₁, y} : Finset V) ⊆ C := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> assumption
        have hsd := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_pair hyx₁.symm] at hsd; omega
      obtain ⟨x₂, hx₂_in⟩ := Finset.card_pos.mp hrest_pos
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂_in
      obtain ⟨hx₂C, hx₂x₁, hx₂y⟩ := hx₂_in
      have hwx₂ : H.Adj w x₂ := by
        by_contra hnw
        have heq := Finset.card_le_one.mp hmw_le1
          x₂ (Finset.mem_filter.mpr ⟨hx₂C, hnw⟩) y (Finset.mem_filter.mpr ⟨hyC, hnwy⟩)
        exact hx₂y heq
      have hzx₂ : H.Adj z x₂ := by
        by_contra hnz
        have heq := Finset.card_le_one.mp hmz_le1
          x₂ (Finset.mem_filter.mpr ⟨hx₂C, hnz⟩) y (Finset.mem_filter.mpr ⟨hyC, hnzy⟩)
        exact hx₂y heq
      obtain ⟨y', hy'C, _, hnx₂y', hnwy', _⟩ := hex_nonnbr x₂ hx₂C hwx₂ hzx₂
      have hy'_eq : y' = y := Finset.card_le_one.mp hmw_le1
        y' (Finset.mem_filter.mpr ⟨hy'C, hnwy'⟩) y (Finset.mem_filter.mpr ⟨hyC, hnwy⟩)
      rw [hy'_eq] at hnx₂y'
      -- Now x₁, x₂, z are THREE distinct vertices in N(v) \ N[y], contradicting score(v, y) ≤ 2!
      have hyv : H.Adj v y := (H.mem_neighborFinset v y).mp (Finset.mem_inter.mp hyC).1
      have hsc_vy := hscore v y hyv
      rw [edgeScore_eq_add] at hsc_vy
      have hsub3 : ({x₁, x₂, z} : Finset V) ⊆
          Finset.univ.filter fun t => H.Adj v t ∧ t ≠ y ∧ ¬ H.Adj y t := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ht with h | h | h
        · rw [h]
          exact ⟨(H.mem_neighborFinset v x₁).mp (Finset.mem_inter.mp hx₁C).1, hyx₁.symm,
            fun h' => hnx₁y h'.symm⟩
        · rw [h]
          exact ⟨(H.mem_neighborFinset v x₂).mp (Finset.mem_inter.mp hx₂C).1, hx₂y,
            fun h' => hnx₂y' h'.symm⟩
        · rw [h]
          exact ⟨hvz,
            fun h' => huz_na (h' ▸ (H.mem_neighborFinset u y).mp (Finset.mem_inter.mp hyC).2),
            fun h' => hnzy h'.symm⟩
      have hcard3 : ({x₁, x₂, z} : Finset V).card = 3 := by
        have hx₁z : x₁ ≠ z := fun h => huz_na (h ▸ (H.mem_neighborFinset u x₁).mp
          (Finset.mem_inter.mp hx₁C).2)
        have hx₂z : x₂ ≠ z := fun h => huz_na (h ▸ (H.mem_neighborFinset u x₂).mp
          (Finset.mem_inter.mp hx₂C).2)
        rw [Finset.card_insert_of_notMem, Finset.card_pair hx₂z]
        simp [Ne.symm hx₂x₁, hx₁z]
      have hle := Finset.card_le_card hsub3
      rw [hcard3] at hle; omega
    -- Step B: Now `|C| ∈ {1, 2}` (so `Δ ∈ {3, 4}`), hence `N[v] ∪ {w}` has size `≤ 6`!
    -- Since `|V| ≥ 7`, there exists an edge `s - r` with `s ∈ N[v] ∪ {w}` and `r ∉ N[v] ∪ {w}`!
    let Base : Finset V := insert v (insert w (H.neighborFinset v))
    have hBase_card : Base.card ≤ 6 := by
      calc Base.card
          ≤ (insert w (H.neighborFinset v)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (H.neighborFinset v).card + 1 + 1 := by
            have := Finset.card_insert_le w (H.neighborFinset v); omega
        _ ≤ 6 := by omega
    have hex_out : ∃ r : V, r ∉ Base := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ Base := fun x _ => hall x
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this; omega
    obtain ⟨r₀, hr₀⟩ := hex_out
    have hex_sr : ∃ s ∈ Base, ∃ r : V, r ∉ Base ∧ H.Adj s r := by
      obtain ⟨p⟩ := hconn v r₀
      have hstep : ∀ {a b : V} (q : H.Walk a b), a ∈ Base → b ∉ Base →
          ∃ s ∈ Base, ∃ r : V, r ∉ Base ∧ H.Adj s r := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact absurd ha hb
        | @cons a b c hab q ih =>
          intro ha hc
          by_cases hb : b ∈ Base
          · exact ih hb hc
          · exact ⟨a, ha, b, hb, hab⟩
      exact hstep p (by simp [Base]) hr₀
    obtain ⟨s, hsB, r, hrB, hsr⟩ := hex_sr
    have hr_ne_v : r ≠ v := fun h => hrB (by simp [Base, h])
    have hr_ne_w : r ≠ w := fun h => hrB (by simp [Base, h])
    have hr_na_v : ¬ H.Adj v r := fun h => hrB (by simp [Base, SimpleGraph.mem_neighborFinset, h])
    have hr_ne_u : r ≠ u := fun h => hrB (by simp [Base, SimpleGraph.mem_neighborFinset, h, huv])
    have hr_na_u : ¬ H.Adj u r := by
      intro hur
      have hr_in : r ∈ ({w} : Finset V) := by
        rw [← hAu_eq]; simp [hur, hr_ne_v, hr_na_v]
      exact hr_ne_w (Finset.mem_singleton.mp hr_in)
    -- `s ∈ Base = {v, w, u, z} ∪ C`, and `s ≠ v`, `s ≠ u`!
    have hs_cases : s ∈ C ∨ s = w ∨ s = z := by
      simp only [Base, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hsB
      rcases hsB with rfl | rfl | hvs
      · exact absurd hsr hr_na_v
      · exact Or.inr (Or.inl rfl)
      · by_cases hsu : s = u
        · subst hsu; exact absurd hsr hr_na_u
        · by_cases hus : H.Adj u s
          · exact Or.inl (Finset.mem_inter.mpr
              ⟨(H.mem_neighborFinset v s).mpr hvs, (H.mem_neighborFinset u s).mpr hus⟩)
          · have hs_in : s ∈ ({z} : Finset V) := by
              rw [← hz_eq]; simp [hvs, hsu, hus]
            exact Or.inr (Or.inr (Finset.mem_singleton.mp hs_in))
    -- Helper: if a closed neighborhood of a 6-set S contains S and every vertex in S has all
    -- neighbors in S, then by connectedness |V| ≤ 6, contradicting hle6!
    have hcomp6 : ∀ S : Finset V, S.card ≤ 6 → v ∈ S →
        (∀ x ∈ S, ∀ y : V, H.Adj x y → y ∈ S) → False := by
      intro S hSc hvS hclosed
      have hall : ∀ y : V, y ∈ S := by
        intro y
        obtain ⟨p⟩ := hconn v y
        have hwalk : ∀ {a b : V} (q : H.Walk a b), a ∈ S → b ∈ S := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a b c hab _ ih => intro ha; exact ih (hclosed a ha b hab)
        exact hwalk p hvS
      have hle := Finset.card_le_card (show (Finset.univ : Finset V) ⊆ S from fun y _ => hall y)
      rw [Finset.card_univ] at hle; omega
    -- Subcase 1: `s ∈ C`
    rcases hs_cases with hsC | hsw | hsz
    · have hvs : H.Adj v s := (H.mem_neighborFinset v s).mp (Finset.mem_inter.mp hsC).1
      have hus : H.Adj u s := (H.mem_neighborFinset u s).mp (Finset.mem_inter.mp hsC).2
      obtain ⟨hdeg_s, hAs_v, hAv_s⟩ :=
        maxDeg_ext_neighbor_exact hscore hv_max' hvs hsr hr_na_v hr_ne_v
      have hmax_u : ∀ x : V, (H.neighborFinset x).card ≤ (H.neighborFinset u).card := by
        intro x; rw [hdeg_u]; exact hv_max' x
      obtain ⟨_, hAs_u, _⟩ :=
        maxDeg_ext_neighbor_exact hscore hmax_u hus hsr hr_na_u hr_ne_u
      have hnsw : ¬ H.Adj s w := by
        intro hsw
        have hw_in : w ∈ ({r} : Finset V) := by
          rw [← hAs_v]; simp [hsw, hwv_ne, hvw_na]
        exact hr_ne_w (Finset.mem_singleton.mp hw_in).symm
      have hnsz : ¬ H.Adj s z := by
        intro hsz
        have hz_in : z ∈ ({r} : Finset V) := by
          rw [← hAs_u]; simp [hsz, hzu_ne, huz_na]
        exact hrB (by rw [← Finset.mem_singleton.mp hz_in]; simp [Base,
          SimpleGraph.mem_neighborFinset, hvz])
      -- Now check `|C| = 1` vs `|C| = 2`:
      by_cases hC1 : C.card = 1
      · -- 3-asterisk: `S = {v, u, s, z, w, r}` is closed!
        have hC_eq : C = {s} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hsC, fun t ht => Finset.card_le_one.mp (by omega : C.card ≤ 1) t ht s hsC⟩
        have hNv : H.neighborFinset v = {u, z, s} := by
          ext t; simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hvt
            by_cases htu : t = u
            · exact Or.inl htu
            · by_cases hut : H.Adj u t
              · have htC : t ∈ ({s} : Finset V) := by
                  rw [← hC_eq]; exact Finset.mem_inter.mpr
                    ⟨(H.mem_neighborFinset v t).mpr hvt, (H.mem_neighborFinset u t).mpr hut⟩
                exact Or.inr (Or.inr (Finset.mem_singleton.mp htC))
              · have htz : t ∈ ({z} : Finset V) := by
                  rw [← hz_eq]; simp [hvt, htu, hut]
                exact Or.inr (Or.inl (Finset.mem_singleton.mp htz))
          · rintro (rfl | rfl | rfl) <;> assumption
        have hNu : H.neighborFinset u = {v, w, s} := by
          ext t; simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hut
            by_cases htv : t = v
            · exact Or.inl htv
            · by_cases hvt : H.Adj v t
              · have htC : t ∈ ({s} : Finset V) := by
                  rw [← hC_eq]; exact Finset.mem_inter.mpr
                    ⟨(H.mem_neighborFinset v t).mpr hvt, (H.mem_neighborFinset u t).mpr hut⟩
                exact Or.inr (Or.inr (Finset.mem_singleton.mp htC))
              · have htw : t ∈ ({w} : Finset V) := by
                  rw [← hAu_eq]; simp [hut, htv, hvt]
                exact Or.inr (Or.inl (Finset.mem_singleton.mp htw))
          · rintro (rfl | rfl | rfl)
            · exact huv.symm
            · exact huw
            · exact hus
        have hNs : H.neighborFinset s = {v, u, r} := by
          have hsub : ({v, u, r} : Finset V) ⊆ H.neighborFinset s := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [H.mem_neighborFinset]
            rcases ht with rfl | rfl | rfl
            · exact hvs.symm
            · exact hus.symm
            · exact hsr
          have h3 : ({v, u, r} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hr_ne_u.symm]
            simp [huv.ne, hr_ne_v.symm]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hNr : ∀ y, H.Adj r y → y = s := by
          intro y hry
          by_contra hys
          have hsc := hscore s r hsr
          rw [edgeScore_eq_add] at hsc
          have hsub2 : ({v, u} : Finset V) ⊆
              Finset.univ.filter fun t => H.Adj s t ∧ t ≠ r ∧ ¬ H.Adj r t := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl
            · exact ⟨hvs.symm, hr_ne_v.symm, fun h => hr_na_v h.symm⟩
            · exact ⟨hus.symm, hr_ne_u.symm, fun h => hr_na_u h.symm⟩
          have hy_in : y ∈ Finset.univ.filter fun t => H.Adj r t ∧ t ≠ s ∧ ¬ H.Adj s t := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry, hys, fun hsy => ?_⟩
            have hy_mem : y ∈ ({v, u, r} : Finset V) := by
              rw [← hNs, H.mem_neighborFinset]; exact hsy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with rfl | rfl | rfl
            · exact hr_na_v hry.symm
            · exact hr_na_u hry.symm
            · exact hry.ne rfl
          have h1 := Finset.card_le_card hsub2
          rw [Finset.card_pair huv.ne] at h1
          have h2 : 1 ≤ (Finset.univ.filter fun t => H.Adj r t ∧ t ≠ s ∧ ¬ H.Adj s t).card :=
            Finset.card_pos.mpr ⟨y, hy_in⟩
          omega
        have hNw : ∀ y, H.Adj w y → y = u := by
          intro y hwy
          by_contra hyu
          have hsc := hscore u w huw
          rw [edgeScore_eq_add] at hsc
          have hsub2 : ({v, s} : Finset V) ⊆
              Finset.univ.filter fun t => H.Adj u t ∧ t ≠ w ∧ ¬ H.Adj w t := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl
            · exact ⟨huv.symm, hwv_ne.symm, fun h => hvw_na h.symm⟩
            · exact ⟨hus, fun h => hvw_na (h ▸ hvs), fun h => hnsw h.symm⟩
          have hy_in : y ∈ Finset.univ.filter fun t => H.Adj w t ∧ t ≠ u ∧ ¬ H.Adj u t := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy, hyu, fun huy => ?_⟩
            have hy_mem : y ∈ ({v, w, s} : Finset V) := by
              rw [← hNu, H.mem_neighborFinset]; exact huy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with rfl | rfl | rfl
            · exact hvw_na hwy.symm
            · exact hwy.ne rfl
            · exact hnsw hwy.symm
          have h1 := Finset.card_le_card hsub2
          rw [Finset.card_pair hvs.ne] at h1
          have h2 : 1 ≤ (Finset.univ.filter fun t => H.Adj w t ∧ t ≠ u ∧ ¬ H.Adj u t).card :=
            Finset.card_pos.mpr ⟨y, hy_in⟩
          omega
        have hNz : ∀ y, H.Adj z y → y = v := by
          intro y hzy
          by_contra hyv
          have hsc := hscore v z hvz
          rw [edgeScore_eq_add] at hsc
          have hsub2 : ({u, s} : Finset V) ⊆
              Finset.univ.filter fun t => H.Adj v t ∧ t ≠ z ∧ ¬ H.Adj z t := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl
            · exact ⟨huv, hzu_ne.symm, fun h => huz_na h.symm⟩
            · exact ⟨hvs, fun h => huz_na (h ▸ hus), fun h => hnsz h.symm⟩
          have hy_in : y ∈ Finset.univ.filter fun t => H.Adj z t ∧ t ≠ v ∧ ¬ H.Adj v t := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzy, hyv, fun hvy => ?_⟩
            have hy_mem : y ∈ ({u, z, s} : Finset V) := by
              rw [← hNv, H.mem_neighborFinset]; exact hvy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with rfl | rfl | rfl
            · exact huz_na hzy.symm
            · exact hzy.ne rfl
            · exact hnsz hzy.symm
          have h1 := Finset.card_le_card hsub2
          rw [Finset.card_pair hus.ne] at h1
          have h2 : 1 ≤ (Finset.univ.filter fun t => H.Adj z t ∧ t ≠ v ∧ ¬ H.Adj v t).card :=
            Finset.card_pos.mpr ⟨y, hy_in⟩
          omega
        refine hcomp6 {v, u, s, z, w, r} ?_ (by simp) ?_
        · calc ({v, u, s, z, w, r} : Finset V).card
              ≤ ({u, s, z, w, r} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({s, z, w, r} : Finset V).card + 2 := by
                have := Finset.card_insert_le u {s, z, w, r}; omega
            _ ≤ ({z, w, r} : Finset V).card + 3 := by
                have := Finset.card_insert_le s {z, w, r}; omega
            _ ≤ ({w, r} : Finset V).card + 4 := by
                have := Finset.card_insert_le z {w, r}; omega
            _ ≤ 6 := by have := Finset.card_le_two (a := w) (b := r); omega
        · intro x hx y hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · have hy : y ∈ ({u, z, s} : Finset V) := by rw [← hNv, H.mem_neighborFinset]; exact hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · have hy : y ∈ ({v, w, s} : Finset V) := by rw [← hNu, H.mem_neighborFinset]; exact hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · have hy : y ∈ ({v, u, r} : Finset V) := by rw [← hNs, H.mem_neighborFinset]; exact hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · rw [hNz y hxy]; simp
          · rw [hNw y hxy]; simp
          · rw [hNr y hxy]; simp
      · -- `|C| = 2`: say `C = {s, s'}`!
        have hC2 : C.card = 2 := by omega
        obtain ⟨s', hs'in⟩ := Finset.card_pos.mp (show 0 < (C \ {s}).card by
          have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hsC)
          rw [Finset.card_singleton] at h; omega)
        obtain ⟨hs'C, hs'ne⟩ := Finset.mem_sdiff.mp hs'in
        rw [Finset.mem_singleton] at hs'ne
        have hvs' : H.Adj v s' := (H.mem_neighborFinset v s').mp (Finset.mem_inter.mp hs'C).1
        have hus' : H.Adj u s' := (H.mem_neighborFinset u s').mp (Finset.mem_inter.mp hs'C).2
        -- Since `z ∈ N(v) \ N[s]` already and `|N(v) \ N[s]| = 1`, `s` MUST be adjacent to `s'`!
        have hss' : H.Adj s s' := by
          by_contra hnss'
          have hsub : ({z, s'} : Finset V) ⊆
              Finset.univ.filter fun t => H.Adj v t ∧ t ≠ s ∧ ¬ H.Adj s t := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl
            · exact ⟨hvz, fun h => huz_na (h ▸ hus), hnsz⟩
            · exact ⟨hvs', hs'ne, hnss'⟩
          have hzs' : z ≠ s' := fun h => huz_na (h ▸ hus')
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hzs'] at hle; omega
        -- By `score(s, r) ≤ 2` with `v, u ∈ N(s) \ N[r]`, `s'` MUST be adjacent to `r`!
        have hs'r : H.Adj s' r := by
          by_contra hns'r
          have hsc := hscore s r hsr
          rw [edgeScore_eq_add] at hsc
          have hsub3 : ({v, u, s'} : Finset V) ⊆
              Finset.univ.filter fun t => H.Adj s t ∧ t ≠ r ∧ ¬ H.Adj r t := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl | rfl
            · exact ⟨hvs.symm, hr_ne_v.symm, fun h => hr_na_v h.symm⟩
            · exact ⟨hus.symm, hr_ne_u.symm, fun h => hr_na_u h.symm⟩
            · exact ⟨hss', fun h => hr_na_v (h ▸ hvs'), fun h => hns'r h.symm⟩
          have h3 : ({v, u, s'} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hus'.ne]
            simp [huv.ne, hvs'.ne]
          have hle := Finset.card_le_card hsub3
          rw [h3] at hle; omega
        -- Same argument on `s'`: `¬ H.Adj s' w`!
        obtain ⟨_, hAs'_v, _⟩ :=
          maxDeg_ext_neighbor_exact hscore hv_max' hvs' hs'r hr_na_v hr_ne_v
        have hns'w : ¬ H.Adj s' w := by
          intro hs'w
          have hw_in : w ∈ ({r} : Finset V) := by
            rw [← hAs'_v]; simp [hs'w, hwv_ne, hvw_na]
          exact hr_ne_w (Finset.mem_singleton.mp hw_in).symm
        -- Now `v, s, s' ∈ N(u) \ N[w]` contradicts `score(u, w) ≤ 2`!
        have hsc_uw := hscore u w huw
        rw [edgeScore_eq_add] at hsc_uw
        have hsub3 : ({v, s, s'} : Finset V) ⊆
            Finset.univ.filter fun t => H.Adj u t ∧ t ≠ w ∧ ¬ H.Adj w t := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases ht with rfl | rfl | rfl
          · exact ⟨huv.symm, hwv_ne.symm, fun h => hvw_na h.symm⟩
          · exact ⟨hus, fun h => hvw_na (h ▸ hvs), fun h => hnsw h.symm⟩
          · exact ⟨hus', fun h => hvw_na (h ▸ hvs'), fun h => hns'w h.symm⟩
        have h3 : ({v, s, s'} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hs'ne)]
          simp [hvs.ne, hvs'.ne]
        have hle := Finset.card_le_card hsub3
        rw [h3] at hle; omega
    · -- Subcase 2: `s = w` (`H.Adj w r`, `r ∉ N[v] ∪ N[u]`)!
      rw [hsw] at hsr
      have hsc_uw := hscore u w huw
      rw [edgeScore_eq_add] at hsc_uw
      have hrv_u : v ∈ Finset.univ.filter fun t => H.Adj u t ∧ t ≠ w ∧ ¬ H.Adj w t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, hwv_ne.symm, fun h => hvw_na h.symm⟩
      have hrr_w : r ∈ Finset.univ.filter fun t => H.Adj w t ∧ t ≠ u ∧ ¬ H.Adj u t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr, hr_ne_u, hr_na_u⟩
      -- Hence `N(u) \ N[w] = {v}` and `N(w) \ N[u] = {r}`, so `w` is adjacent to ALL of `C`!
      have hw_C : ∀ x ∈ C, H.Adj w x := by
        intro x hxC
        by_contra hnwx
        have hxv : H.Adj v x := (H.mem_neighborFinset v x).mp (Finset.mem_inter.mp hxC).1
        have hxu : H.Adj u x := (H.mem_neighborFinset u x).mp (Finset.mem_inter.mp hxC).2
        have hsub2 : ({v, x} : Finset V) ⊆
            Finset.univ.filter fun t => H.Adj u t ∧ t ≠ w ∧ ¬ H.Adj w t := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact hrv_u
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, fun h => hvw_na (h ▸ hxv), hnwx⟩
        have h1 := Finset.card_le_card hsub2
        rw [Finset.card_pair hxv.ne] at h1
        have h2 : 1 ≤ (Finset.univ.filter fun t => H.Adj w t ∧ t ≠ u ∧ ¬ H.Adj u t).card :=
          Finset.card_pos.mpr ⟨r, hrr_w⟩
        omega
      have hNw_eq : H.neighborFinset w = insert u (insert r C) := by
        ext t; simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hwt
          by_cases htu : t = u
          · exact Or.inl htu
          · by_cases hut : H.Adj u t
            · by_cases htv : t = v
              · subst htv; exact absurd hwt.symm hvw_na
              · by_cases hvt : H.Adj v t
                · exact Or.inr (Or.inr (Finset.mem_inter.mpr
                    ⟨(H.mem_neighborFinset v t).mpr hvt, (H.mem_neighborFinset u t).mpr hut⟩))
                · exfalso
                  have htw : t ∈ ({w} : Finset V) := by
                    rw [← hAu_eq]; simp [hut, htv, hvt]
                  exact hwt.ne (Finset.mem_singleton.mp htw).symm
            · -- `t ∈ N(w) \ N[u]`, so `t = r`!
              right; left
              by_contra htr
              have hsub2 : ({r, t} : Finset V) ⊆
                  Finset.univ.filter fun y => H.Adj w y ∧ y ≠ u ∧ ¬ H.Adj u y := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl
                · exact hrr_w
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt, htu, hut⟩
              have h1 : 1 ≤ (Finset.univ.filter fun y => H.Adj u y ∧ y ≠ w ∧ ¬ H.Adj w y).card :=
                Finset.card_pos.mpr ⟨v, hrv_u⟩
              have h2 := Finset.card_le_card hsub2
              rw [Finset.card_pair (Ne.symm htr)] at h2; omega
        · rintro (rfl | rfl | htC)
          · exact huw.symm
          · exact hsr
          · exact hw_C t htC
      -- Check `|C| = 2` vs `|C| = 1`:
      by_cases hC1 : C.card = 1
      · -- `|C| = 1`: `fat P_5` (`S = {v, u, x, z, w, r}`) is closed!
        obtain ⟨x, hC_eq⟩ := Finset.card_eq_one.mp hC1
        have hxC : x ∈ C := by rw [hC_eq]; simp
        have hxv : H.Adj v x := (H.mem_neighborFinset v x).mp (Finset.mem_inter.mp hxC).1
        have hxu : H.Adj u x := (H.mem_neighborFinset u x).mp (Finset.mem_inter.mp hxC).2
        have hwx : H.Adj w x := hw_C x hxC
        have hNx : H.neighborFinset x = {v, u, w} := by
          have hsub : ({v, u, w} : Finset V) ⊆ H.neighborFinset x := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [H.mem_neighborFinset]
            rcases ht with rfl | rfl | rfl
            · exact hxv.symm
            · exact hxu.symm
            · exact hwx.symm
          have h3 : ({v, u, w} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair huw.ne]
            simp [huv.ne, hwv_ne.symm]
          have hle := hv_max' x
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hnxr : ¬ H.Adj x r := fun h => by
          have hr_mem : r ∈ ({v, u, w} : Finset V) := by rw [← hNx, H.mem_neighborFinset]; exact h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
          rcases hr_mem with rfl | rfl | rfl
          · exact hr_ne_v rfl
          · exact hr_ne_u rfl
          · exact hr_ne_w rfl
        have hnxz : ¬ H.Adj x z := fun h => by
          have hz_mem : z ∈ ({v, u, w} : Finset V) := by rw [← hNx, H.mem_neighborFinset]; exact h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
          rcases hz_mem with rfl | rfl | rfl
          · exact hvz.ne rfl
          · exact hzu_ne rfl
          · exact hvw_na hvz
        have hNv : H.neighborFinset v = {u, z, x} := by
          ext t; simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hvt
            by_cases htu : t = u
            · exact Or.inl htu
            · by_cases hut : H.Adj u t
              · have htC : t ∈ ({x} : Finset V) := by
                  rw [← hC_eq]; exact Finset.mem_inter.mpr
                    ⟨(H.mem_neighborFinset v t).mpr hvt, (H.mem_neighborFinset u t).mpr hut⟩
                exact Or.inr (Or.inr (Finset.mem_singleton.mp htC))
              · have htz : t ∈ ({z} : Finset V) := by rw [← hz_eq]; simp [hvt, htu, hut]
                exact Or.inr (Or.inl (Finset.mem_singleton.mp htz))
          · rintro (rfl | rfl | rfl) <;> assumption
        have hNu : H.neighborFinset u = {v, w, x} := by
          ext t; simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hut
            by_cases htv : t = v
            · exact Or.inl htv
            · by_cases hvt : H.Adj v t
              · have htC : t ∈ ({x} : Finset V) := by
                  rw [← hC_eq]; exact Finset.mem_inter.mpr
                    ⟨(H.mem_neighborFinset v t).mpr hvt, (H.mem_neighborFinset u t).mpr hut⟩
                exact Or.inr (Or.inr (Finset.mem_singleton.mp htC))
              · have htw : t ∈ ({w} : Finset V) := by rw [← hAu_eq]; simp [hut, htv, hvt]
                exact Or.inr (Or.inl (Finset.mem_singleton.mp htw))
          · rintro (rfl | rfl | rfl)
            · exact huv.symm
            · exact huw
            · exact hxu
        have hNr : ∀ y, H.Adj r y → y = w := by
          intro y hry
          by_contra hyw
          have hsc := hscore w r hsr
          rw [edgeScore_eq_add] at hsc
          have hsub2 : ({u, x} : Finset V) ⊆
              Finset.univ.filter fun t => H.Adj w t ∧ t ≠ r ∧ ¬ H.Adj r t := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl
            · exact ⟨huw.symm, hr_ne_u.symm, fun h => hr_na_u h.symm⟩
            · exact ⟨hwx, fun h => hr_na_v (h ▸ hxv), fun h => hnxr h.symm⟩
          have hy_in : y ∈ Finset.univ.filter fun t => H.Adj r t ∧ t ≠ w ∧ ¬ H.Adj w t := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry, hyw, fun hwy => ?_⟩
            have hy_mem : y ∈ insert u (insert r ({x} : Finset V)) := by
              rw [← hC_eq, ← hNw_eq, H.mem_neighborFinset]; exact hwy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with rfl | rfl | rfl
            · exact hr_na_u hry.symm
            · exact hry.ne rfl
            · exact hnxr hry.symm
          have h1 := Finset.card_le_card hsub2
          rw [Finset.card_pair hxu.ne] at h1
          have h2 : 1 ≤ (Finset.univ.filter fun t => H.Adj r t ∧ t ≠ w ∧ ¬ H.Adj w t).card :=
            Finset.card_pos.mpr ⟨y, hy_in⟩
          omega
        have hNz : ∀ y, H.Adj z y → y = v := by
          intro y hzy
          by_contra hyv
          have hsc := hscore v z hvz
          rw [edgeScore_eq_add] at hsc
          have hsub2 : ({u, x} : Finset V) ⊆
              Finset.univ.filter fun t => H.Adj v t ∧ t ≠ z ∧ ¬ H.Adj z t := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl
            · exact ⟨huv, hzu_ne.symm, fun h => huz_na h.symm⟩
            · exact ⟨hxv, fun h => huz_na (h ▸ hxu), fun h => hnxz h.symm⟩
          have hy_in : y ∈ Finset.univ.filter fun t => H.Adj z t ∧ t ≠ v ∧ ¬ H.Adj v t := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzy, hyv, fun hvy => ?_⟩
            have hy_mem : y ∈ ({u, z, x} : Finset V) := by
              rw [← hNv, H.mem_neighborFinset]; exact hvy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with rfl | rfl | rfl
            · exact huz_na hzy.symm
            · exact hzy.ne rfl
            · exact hnxz hzy.symm
          have h1 := Finset.card_le_card hsub2
          rw [Finset.card_pair hxu.ne] at h1
          have h2 : 1 ≤ (Finset.univ.filter fun t => H.Adj z t ∧ t ≠ v ∧ ¬ H.Adj v t).card :=
            Finset.card_pos.mpr ⟨y, hy_in⟩
          omega
        refine hcomp6 {v, u, x, z, w, r} ?_ (by simp) ?_
        · calc ({v, u, x, z, w, r} : Finset V).card
              ≤ ({u, x, z, w, r} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({x, z, w, r} : Finset V).card + 2 := by
                have := Finset.card_insert_le u {x, z, w, r}; omega
            _ ≤ ({z, w, r} : Finset V).card + 3 := by
                have := Finset.card_insert_le x {z, w, r}; omega
            _ ≤ ({w, r} : Finset V).card + 4 := by
                have := Finset.card_insert_le z {w, r}; omega
            _ ≤ 6 := by have := Finset.card_le_two (a := w) (b := r); omega
        · intro a ha y hay
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · have hy : y ∈ ({u, z, x} : Finset V) := by rw [← hNv, H.mem_neighborFinset]; exact hay
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · have hy : y ∈ ({v, w, x} : Finset V) := by rw [← hNu, H.mem_neighborFinset]; exact hay
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · have hy : y ∈ ({v, u, w} : Finset V) := by rw [← hNx, H.mem_neighborFinset]; exact hay
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · rw [hNz y hay]; simp
          · have hy : y ∈ insert u (insert r ({x} : Finset V)) := by
              rw [← hC_eq, ← hNw_eq, H.mem_neighborFinset]; exact hay
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · rw [hNr y hay]; simp
      · -- `|C| = 2`: `score(w, r) ≤ 2` forces `r` to be adjacent to some `x ∈ C`,
        -- giving `w, r ∈ N(x) \ N[v]` (size ≥ 2), contradicting `maxDeg_ext_neighbor_exact`!
        have hC2 : C.card = 2 := by omega
        obtain ⟨x₁, hx₁C, x₂, hx₂C, hxne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
        have hex_xr : ∃ x ∈ C, H.Adj x r := by
          by_contra hno; push Not at hno
          have hsc := hscore w r hsr
          rw [edgeScore_eq_add] at hsc
          have hsub3 : ({u, x₁, x₂} : Finset V) ⊆
              Finset.univ.filter fun t => H.Adj w t ∧ t ≠ r ∧ ¬ H.Adj r t := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with h | h | h
            · rw [h]; exact ⟨huw.symm, hr_ne_u.symm, fun h' => hr_na_u h'.symm⟩
            · rw [h]
              exact ⟨hw_C x₁ hx₁C, fun h' => hr_na_v (h' ▸ (H.mem_neighborFinset v x₁).mp
                (Finset.mem_inter.mp hx₁C).1), fun h' => hno x₁ hx₁C h'.symm⟩
            · rw [h]
              exact ⟨hw_C x₂ hx₂C, fun h' => hr_na_v (h' ▸ (H.mem_neighborFinset v x₂).mp
                (Finset.mem_inter.mp hx₂C).1), fun h' => hno x₂ hx₂C h'.symm⟩
          have h3 : ({u, x₁, x₂} : Finset V).card = 3 := by
            have hu1 : u ≠ x₁ := ((H.mem_neighborFinset u x₁).mp (Finset.mem_inter.mp hx₁C).2).ne
            have hu2 : u ≠ x₂ := ((H.mem_neighborFinset u x₂).mp (Finset.mem_inter.mp hx₂C).2).ne
            rw [Finset.card_insert_of_notMem, Finset.card_pair hxne]
            simp [hu1, hu2]
          have hle := Finset.card_le_card hsub3
          rw [h3] at hle; omega
        obtain ⟨x, hxC, hxr⟩ := hex_xr
        have hvx : H.Adj v x := (H.mem_neighborFinset v x).mp (Finset.mem_inter.mp hxC).1
        obtain ⟨_, hAx, _⟩ := maxDeg_ext_neighbor_exact hscore hv_max' hvx hxr hr_na_v hr_ne_v
        have hw_in : w ∈ ({r} : Finset V) := by
          rw [← hAx]; simp [(hw_C x hxC).symm, hwv_ne, hvw_na]
        exact hr_ne_w (Finset.mem_singleton.mp hw_in).symm
    · -- Subcase 3: `s = z` (`H.Adj z r`, `r ∉ N[v] ∪ N[u]`) — symmetric to `s = w`!
      rw [hsz] at hsr
      have hsc_vz := hscore v z hvz
      rw [edgeScore_eq_add] at hsc_vz
      have hru_v : u ∈ Finset.univ.filter fun t => H.Adj v t ∧ t ≠ z ∧ ¬ H.Adj z t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hzu_ne.symm, fun h => huz_na h.symm⟩
      have hrr_z : r ∈ Finset.univ.filter fun t => H.Adj z t ∧ t ≠ v ∧ ¬ H.Adj v t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr, hr_ne_v, hr_na_v⟩
      have hz_C : ∀ x ∈ C, H.Adj z x := by
        intro x hxC
        by_contra hnzx
        have hxv : H.Adj v x := (H.mem_neighborFinset v x).mp (Finset.mem_inter.mp hxC).1
        have hxu : H.Adj u x := (H.mem_neighborFinset u x).mp (Finset.mem_inter.mp hxC).2
        have hsub2 : ({u, x} : Finset V) ⊆
            Finset.univ.filter fun t => H.Adj v t ∧ t ≠ z ∧ ¬ H.Adj z t := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact hru_v
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, fun h => huz_na (h ▸ hxu), hnzx⟩
        have h1 := Finset.card_le_card hsub2
        rw [Finset.card_pair hxu.ne] at h1
        have h2 : 1 ≤ (Finset.univ.filter fun t => H.Adj z t ∧ t ≠ v ∧ ¬ H.Adj v t).card :=
          Finset.card_pos.mpr ⟨r, hrr_z⟩
        omega
      have hNz_eq : H.neighborFinset z = insert v (insert r C) := by
        ext t; simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hzt
          by_cases htv : t = v
          · exact Or.inl htv
          · by_cases hvt : H.Adj v t
            · by_cases htu : t = u
              · subst htu; exact absurd hzt.symm huz_na
              · by_cases hut : H.Adj u t
                · exact Or.inr (Or.inr (Finset.mem_inter.mpr
                    ⟨(H.mem_neighborFinset v t).mpr hvt, (H.mem_neighborFinset u t).mpr hut⟩))
                · exfalso
                  have htz : t ∈ ({z} : Finset V) := by
                    rw [← hz_eq]; simp [hvt, htu, hut]
                  exact hzt.ne (Finset.mem_singleton.mp htz).symm
            · right; left
              by_contra htr
              have hsub2 : ({r, t} : Finset V) ⊆
                  Finset.univ.filter fun y => H.Adj z y ∧ y ≠ v ∧ ¬ H.Adj v y := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl
                · exact hrr_z
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzt, htv, hvt⟩
              have h1 : 1 ≤ (Finset.univ.filter fun y => H.Adj v y ∧ y ≠ z ∧ ¬ H.Adj z y).card :=
                Finset.card_pos.mpr ⟨u, hru_v⟩
              have h2 := Finset.card_le_card hsub2
              rw [Finset.card_pair (Ne.symm htr)] at h2; omega
        · rintro (rfl | rfl | htC)
          · exact hvz.symm
          · exact hsr
          · exact hz_C t htC
      by_cases hC1 : C.card = 1
      · obtain ⟨x, hC_eq⟩ := Finset.card_eq_one.mp hC1
        have hxC : x ∈ C := by rw [hC_eq]; simp
        have hxv : H.Adj v x := (H.mem_neighborFinset v x).mp (Finset.mem_inter.mp hxC).1
        have hxu : H.Adj u x := (H.mem_neighborFinset u x).mp (Finset.mem_inter.mp hxC).2
        have hzx : H.Adj z x := hz_C x hxC
        have hNx : H.neighborFinset x = {u, v, z} := by
          have hsub : ({u, v, z} : Finset V) ⊆ H.neighborFinset x := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [H.mem_neighborFinset]
            rcases ht with rfl | rfl | rfl
            · exact hxu.symm
            · exact hxv.symm
            · exact hzx.symm
          have h3 : ({u, v, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hvz.ne]
            simp [huv.ne.symm, hzu_ne.symm]
          have hle := hv_max' x
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hnxr : ¬ H.Adj x r := fun h => by
          have hr_mem : r ∈ ({u, v, z} : Finset V) := by rw [← hNx, H.mem_neighborFinset]; exact h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
          rcases hr_mem with rfl | rfl | rfl
          · exact hr_ne_u rfl
          · exact hr_ne_v rfl
          · exact hr_na_v hvz
        have hnxw : ¬ H.Adj x w := fun h => by
          have hw_mem : w ∈ ({u, v, z} : Finset V) := by rw [← hNx, H.mem_neighborFinset]; exact h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
          rcases hw_mem with rfl | rfl | rfl
          · exact huw.ne rfl
          · exact hwv_ne rfl
          · exact hvw_na hvz
        have hNv : H.neighborFinset v = {u, z, x} := by
          ext t; simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hvt
            by_cases htu : t = u
            · exact Or.inl htu
            · by_cases hut : H.Adj u t
              · have htC : t ∈ ({x} : Finset V) := by
                  rw [← hC_eq]; exact Finset.mem_inter.mpr
                    ⟨(H.mem_neighborFinset v t).mpr hvt, (H.mem_neighborFinset u t).mpr hut⟩
                exact Or.inr (Or.inr (Finset.mem_singleton.mp htC))
              · have htz : t ∈ ({z} : Finset V) := by rw [← hz_eq]; simp [hvt, htu, hut]
                exact Or.inr (Or.inl (Finset.mem_singleton.mp htz))
          · rintro (rfl | rfl | rfl) <;> assumption
        have hNu : H.neighborFinset u = {v, w, x} := by
          ext t; simp only [Finset.mem_insert, Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hut
            by_cases htv : t = v
            · exact Or.inl htv
            · by_cases hvt : H.Adj v t
              · have htC : t ∈ ({x} : Finset V) := by
                  rw [← hC_eq]; exact Finset.mem_inter.mpr
                    ⟨(H.mem_neighborFinset v t).mpr hvt, (H.mem_neighborFinset u t).mpr hut⟩
                exact Or.inr (Or.inr (Finset.mem_singleton.mp htC))
              · have htw : t ∈ ({w} : Finset V) := by rw [← hAu_eq]; simp [hut, htv, hvt]
                exact Or.inr (Or.inl (Finset.mem_singleton.mp htw))
          · rintro (rfl | rfl | rfl)
            · exact huv.symm
            · exact huw
            · exact hxu
        have hNr : ∀ y, H.Adj r y → y = z := by
          intro y hry
          by_contra hyz
          have hsc := hscore z r hsr
          rw [edgeScore_eq_add] at hsc
          have hsub2 : ({v, x} : Finset V) ⊆
              Finset.univ.filter fun t => H.Adj z t ∧ t ≠ r ∧ ¬ H.Adj r t := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl
            · exact ⟨hvz.symm, hr_ne_v.symm, fun h => hr_na_v h.symm⟩
            · exact ⟨hzx, fun h => hr_na_v (h ▸ hxv), fun h => hnxr h.symm⟩
          have hy_in : y ∈ Finset.univ.filter fun t => H.Adj r t ∧ t ≠ z ∧ ¬ H.Adj z t := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry, hyz, fun hzy => ?_⟩
            have hy_mem : y ∈ insert v (insert r ({x} : Finset V)) := by
              rw [← hC_eq, ← hNz_eq, H.mem_neighborFinset]; exact hzy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with rfl | rfl | rfl
            · exact hr_na_v hry.symm
            · exact hry.ne rfl
            · exact hnxr hry.symm
          have h1 := Finset.card_le_card hsub2
          rw [Finset.card_pair hxv.ne] at h1
          have h2 : 1 ≤ (Finset.univ.filter fun t => H.Adj r t ∧ t ≠ z ∧ ¬ H.Adj z t).card :=
            Finset.card_pos.mpr ⟨y, hy_in⟩
          omega
        have hNw : ∀ y, H.Adj w y → y = u := by
          intro y hwy
          by_contra hyu
          have hsc := hscore u w huw
          rw [edgeScore_eq_add] at hsc
          have hsub2 : ({v, x} : Finset V) ⊆
              Finset.univ.filter fun t => H.Adj u t ∧ t ≠ w ∧ ¬ H.Adj w t := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with rfl | rfl
            · exact ⟨huv.symm, hwv_ne.symm, fun h => hvw_na h.symm⟩
            · exact ⟨hxu, fun h => hvw_na (h ▸ hxv), fun h => hnxw h.symm⟩
          have hy_in : y ∈ Finset.univ.filter fun t => H.Adj w t ∧ t ≠ u ∧ ¬ H.Adj u t := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy, hyu, fun huy => ?_⟩
            have hy_mem : y ∈ ({v, w, x} : Finset V) := by
              rw [← hNu, H.mem_neighborFinset]; exact huy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with rfl | rfl | rfl
            · exact hvw_na hwy.symm
            · exact hwy.ne rfl
            · exact hnxw hwy.symm
          have h1 := Finset.card_le_card hsub2
          rw [Finset.card_pair hxv.ne] at h1
          have h2 : 1 ≤ (Finset.univ.filter fun t => H.Adj w t ∧ t ≠ u ∧ ¬ H.Adj u t).card :=
            Finset.card_pos.mpr ⟨y, hy_in⟩
          omega
        refine hcomp6 {v, u, x, z, w, r} ?_ (by simp) ?_
        · calc ({v, u, x, z, w, r} : Finset V).card
              ≤ ({u, x, z, w, r} : Finset V).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({x, z, w, r} : Finset V).card + 2 := by
                have := Finset.card_insert_le u {x, z, w, r}; omega
            _ ≤ ({z, w, r} : Finset V).card + 3 := by
                have := Finset.card_insert_le x {z, w, r}; omega
            _ ≤ ({w, r} : Finset V).card + 4 := by
                have := Finset.card_insert_le z {w, r}; omega
            _ ≤ 6 := by have := Finset.card_le_two (a := w) (b := r); omega
        · intro a ha y hay
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · have hy : y ∈ ({u, z, x} : Finset V) := by rw [← hNv, H.mem_neighborFinset]; exact hay
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · have hy : y ∈ ({v, w, x} : Finset V) := by rw [← hNu, H.mem_neighborFinset]; exact hay
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · have hy : y ∈ ({u, v, z} : Finset V) := by rw [← hNx, H.mem_neighborFinset]; exact hay
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · have hy : y ∈ insert v (insert r ({x} : Finset V)) := by
              rw [← hC_eq, ← hNz_eq, H.mem_neighborFinset]; exact hay
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp
          · rw [hNw y hay]; simp
          · rw [hNr y hay]; simp
      · have hC2 : C.card = 2 := by omega
        obtain ⟨x₁, hx₁C, x₂, hx₂C, hxne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
        have hex_xr : ∃ x ∈ C, H.Adj x r := by
          by_contra hno; push Not at hno
          have hsc := hscore z r hsr
          rw [edgeScore_eq_add] at hsc
          have hsub3 : ({v, x₁, x₂} : Finset V) ⊆
              Finset.univ.filter fun t => H.Adj z t ∧ t ≠ r ∧ ¬ H.Adj r t := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ht with h | h | h
            · rw [h]; exact ⟨hvz.symm, hr_ne_v.symm, fun h' => hr_na_v h'.symm⟩
            · rw [h]
              exact ⟨hz_C x₁ hx₁C, fun h' => hr_na_v (h' ▸ (H.mem_neighborFinset v x₁).mp
                (Finset.mem_inter.mp hx₁C).1), fun h' => hno x₁ hx₁C h'.symm⟩
            · rw [h]
              exact ⟨hz_C x₂ hx₂C, fun h' => hr_na_v (h' ▸ (H.mem_neighborFinset v x₂).mp
                (Finset.mem_inter.mp hx₂C).1), fun h' => hno x₂ hx₂C h'.symm⟩
          have h3 : ({v, x₁, x₂} : Finset V).card = 3 := by
            have hv1 : v ≠ x₁ := ((H.mem_neighborFinset v x₁).mp (Finset.mem_inter.mp hx₁C).1).ne
            have hv2 : v ≠ x₂ := ((H.mem_neighborFinset v x₂).mp (Finset.mem_inter.mp hx₂C).1).ne
            rw [Finset.card_insert_of_notMem, Finset.card_pair hxne]
            simp [hv1, hv2]
          have hle := Finset.card_le_card hsub3
          rw [h3] at hle; omega
        obtain ⟨x, hxC, hxr⟩ := hex_xr
        have hux : H.Adj u x := (H.mem_neighborFinset u x).mp (Finset.mem_inter.mp hxC).2
        have hmax_u : ∀ t : V, (H.neighborFinset t).card ≤ (H.neighborFinset u).card := by
          intro t; rw [hdeg_u]; exact hv_max' t
        obtain ⟨_, hAx, _⟩ := maxDeg_ext_neighbor_exact hscore hmax_u hux hxr hr_na_u hr_ne_u
        have hz_in : z ∈ ({r} : Finset V) := by
          rw [← hAx]; simp [(hz_C x hxC).symm, hzu_ne, huz_na]
        exact hrB (by rw [← Finset.mem_singleton.mp hz_in]; simp [Base,
          SimpleGraph.mem_neighborFinset, hvz])

end Dichotomy

end Papers.arxiv_2404_10023
