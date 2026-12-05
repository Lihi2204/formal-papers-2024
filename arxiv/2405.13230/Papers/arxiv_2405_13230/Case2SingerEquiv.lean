module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.Case2GoodLines

/-!
# Case 2 Elimination and Singer Equivalence for Standard Hyperplane Triples

Eliminates the 27 triples with fewer than 20 good lines and the 2 non-Singer equality triples
`(23, 9, 14)` and `(25, 7, 10)`, and proves projective equivalence to `singerDezaGraph1` for
every standard-position `(6, 2, 1, 0; 2)` $q$-Deza graph (`main.tex`, lines 681–684).
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph

section SingerAndBadTriples

/-- The $27$ triples from `case2MatchingTriples` that have fewer than $20$ good lines. -/
@[expose] def bad27Triples : List (Fin 96 × Fin 96 × Fin 16) :=
  [(16, 0, 0), (19, 5, 5), (20, 65, 0), (21, 3, 7), (22, 50, 13), (24, 8, 4), (26, 51, 0),
   (27, 69, 10), (30, 14, 6), (33, 4, 0), (35, 67, 6), (37, 11, 14), (38, 76, 14), (40, 63, 0),
   (42, 53, 15), (44, 70, 10), (80, 48, 0), (82, 6, 11), (83, 10, 0), (85, 74, 9), (86, 61, 0),
   (87, 62, 11), (89, 57, 4), (91, 59, 0), (93, 54, 0), (94, 55, 13), (95, 72, 0)]

/-- The $6$ triples from `case2MatchingTriples` giving rise to `singerDezaGraph1`. -/
@[expose] def singer6Triples : List (Fin 96 × Fin 96 × Fin 16) :=
  [(17, 77, 7), (18, 49, 6), (43, 58, 11), (45, 1, 5), (81, 2, 6), (90, 75, 13)]

/-- Equivalence matrices mapping each of the $6$ Singer triples to `singerDezaGraph1`. -/
@[expose] def singer6MatA : Fin 6 → BitMat6
  | 0 => ⟨1, 28, 58, 18, 6, 55⟩
  | 1 => ⟨1, 27, 40, 58, 28, 25⟩
  | 2 => ⟨1, 6, 18, 40, 27, 56⟩
  | 3 => ⟨1, 28, 58, 40, 27, 37⟩
  | 4 => ⟨1, 27, 40, 18, 6, 42⟩
  | 5 => ⟨1, 6, 18, 58, 28, 13⟩

/-- Inverse matrices for `singer6MatA`. -/
@[expose] def singer6MatB : Fin 6 → BitMat6
  | 0 => ⟨1, 47, 63, 26, 39, 22⟩
  | 1 => ⟨1, 34, 49, 15, 46, 11⟩
  | 2 => ⟨1, 44, 46, 21, 40, 29⟩
  | 3 => ⟨1, 39, 52, 29, 43, 21⟩
  | 4 => ⟨1, 36, 52, 11, 44, 15⟩
  | 5 => ⟨1, 53, 55, 22, 49, 26⟩

private lemma check_matching_partition :
    case2MatchingTriples.all (fun tr ↦
      tr ∈ bad27Triples || tr ∈ singer6Triples || tr == (23, 9, 14) || tr == (25, 7, 10)) =
      true := by decide

private lemma check_bad27_lt_20 :
    bad27Triples.all (fun tr ↦ (goodPairsList tr.1 tr.2.1 tr.2.2).length < 20) = true := by
  decide

private lemma check_singer6_eq_20 :
    singer6Triples.all (fun tr ↦ (goodPairsList tr.1 tr.2.1 tr.2.2).length == 20) = true := by
  decide

private lemma check_nonSinger2_eq_20 :
    (goodPairsList 23 9 14).length = 20 ∧ (goodPairsList 25 7 10).length = 20 := by
  decide

private def bitMat6EqBool (a b : BitMat6) : Bool :=
  a.r0 == b.r0 && a.r1 == b.r1 && a.r2 == b.r2 &&
    a.r3 == b.r3 && a.r4 == b.r4 && a.r5 == b.r5

private lemma bitMat6_eq_of_bool {a b : BitMat6} (h : bitMat6EqBool a b = true) : a = b := by
  cases a; cases b
  simp only [bitMat6EqBool, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  subst h0 h1 h2 h3 h4 h5; rfl

private lemma check_singer6_inverses :
    (List.finRange 6).all (fun i ↦
      bitMat6EqBool ((singer6MatA i).mul (singer6MatB i)) bitOneMat6 &&
      bitMat6EqBool ((singer6MatB i).mul (singer6MatA i)) bitOneMat6) = true := by decide

private lemma check_singer6_edges_mem :
    (List.finRange 6).all (fun i ↦
      let tr := singer6Triples[i.1]!
      let A := singer6MatA i
      let allPairs := badex6Pairs ++ mappedPairs tr.1 0 phi1BitMat ++
        mappedPairs tr.2.1 tr.2.2 phi2BitMat ++ goodPairsList tr.1 tr.2.1 tr.2.2
      allPairs.all fun pr ↦
        let a := A.vecMul pr.1
        let b := A.vecMul pr.2
        a != 0 && b != 0 && b ∈ singerDeza1Nhd a) = true := by decide

end SingerAndBadTriples

section Case2EliminationAndSinger

private lemma r1Sub5_map_m96_t16 (m : Fin 96) (t : Fin 16) :
    r1Sub5.map (rowEquiv (m96GL m * t16GL t)).toLinearMap = r1Sub5 := by
  have hm : r1Sub5.map (rowEquiv (m96GL m)).toLinearMap = r1Sub5 := by
    have : FiniteDimensional (ZMod 2) r1Sub5 :=
      Module.finite_of_finrank_pos (by rw [finrank_r1Sub5]; decide)
    have hdec : (List.finRange 96).all (fun mk ↦
        let a := (m96Bit mk).vecMul 4
        let b := (m96Bit mk).vecMul 10
        (a == 4 || a == 10 || a == 14) && (b == 4 || b == 10 || b == 14) && a != b) =
        true := by decide
    have hd := List.all_eq_true.mp hdec m (List.mem_finRange _)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hd
    obtain ⟨⟨ha, hb⟩, hab⟩ := hd
    have hmem : ∀ z : Fin 32, z = 4 ∨ z = 10 ∨ z = 14 → vec5Equiv.symm z ∈ r1Sub5 := by
      intro z hz
      rw [r1Sub5_def, mem_span_pair_zmod_two]
      have h14 : vec5Equiv.symm (4 : Fin 32) + vec5Equiv.symm 10 = vec5Equiv.symm 14 :=
        vec5Equiv.injective (by simp only [vec5Equiv_add, vec5Equiv.apply_symm_apply]; decide)
      rw [h14]
      rcases hz with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hmap : ∀ k : Fin 32,
        rowEquiv (m96GL m) (vec5Equiv.symm k) = vec5Equiv.symm ((m96Bit m).vecMul k) :=
      fun k ↦ vec5Equiv.injective (by
        rw [vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_m96GL m), vec5Equiv.apply_symm_apply,
          vec5Equiv.apply_symm_apply])
    have _ := hab
    apply Submodule.eq_of_le_of_finrank_eq _ (LinearEquiv.finrank_map_eq _ _)
    conv_lhs => rw [r1Sub5_def]
    rw [Submodule.map_span, Set.image_insert_eq, Set.image_singleton,
      LinearEquiv.coe_coe, hmap, hmap, Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hmem _ (by simpa [or_assoc] using ha)
    · exact hmem _ (by simpa [or_assoc] using hb)
  have ht : r1Sub5.map (rowEquiv (t16GL t)).toLinearMap = r1Sub5 := by
    ext v
    have hfix : ∀ u ∈ r1Sub5, rowEquiv (t16GL t) u = u := fun u hu ↦ by
      have hu_solid : u ∈ badexSolid1 := by
        have hsub : r1Sub5 ≤ badexSolid1 := (badexLines_inter_badexSolid1.symm.subset rfl).2
        exact hsub hu
      exact t16GL_fix_badexSolid1 t hu_solid
    refine ⟨?_, fun hv ↦ ⟨v, hv, by simp [hfix v hv]⟩⟩
    rintro ⟨u, hu, rfl⟩
    simpa [hfix u hu] using hu
  rw [show (rowEquiv (m96GL m * t16GL t)).toLinearMap =
      (rowEquiv (t16GL t)).toLinearMap.comp (rowEquiv (m96GL m)).toLinearMap from
    LinearMap.ext fun v ↦ rowEquiv_mul _ _ v, Submodule.map_comp, hm, ht]

private lemma r1Sub6_mem_mappedBadexLines (m : Fin 96) (t : Fin 16)
    {φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)} (hr1 : r1Sub5.map φ = r1Sub6) :
    r1Sub6 ∈ mappedBadexLines m t φ := by
  rw [mappedBadexLines_def]
  refine ⟨r1Sub5, ⟨r1Sub5, r1Sub5_mem_badexLines, r1Sub5_map_m96_t16 m t⟩, hr1⟩

/-- The union of the three hyperplane line sets has cardinality at most `43`. -/
lemma union43_ncard_le (m1 m2 : Fin 96) (t2 : Fin 16) :
    (badex6Lines ∪ mappedBadexLines m1 0 phi1Sub ∪ mappedBadexLines m2 t2 phi2Sub).ncard ≤ 43 := by
  have hr0 : r1Sub6 ∈ badex6Lines := r1Sub6_mem_badex6Lines
  have hr1 : r1Sub6 ∈ mappedBadexLines m1 0 phi1Sub :=
    r1Sub6_mem_mappedBadexLines m1 0 r1Sub5_map_phi1Sub
  have hr2 : r1Sub6 ∈ mappedBadexLines m2 t2 phi2Sub :=
    r1Sub6_mem_mappedBadexLines m2 t2 r1Sub5_map_phi2Sub
  have hsub : badex6Lines ∪ mappedBadexLines m1 0 phi1Sub ∪ mappedBadexLines m2 t2 phi2Sub ⊆
      (badex6Lines \ {r1Sub6}) ∪ (mappedBadexLines m1 0 phi1Sub \ {r1Sub6}) ∪
        (mappedBadexLines m2 t2 phi2Sub \ {r1Sub6}) ∪ {r1Sub6} := by
    intro e he
    by_cases hre : e = r1Sub6
    · subst hre; right; rfl
    · left
      rcases he with (h | h) | h
      · exact Or.inl (Or.inl ⟨h, hre⟩)
      · exact Or.inl (Or.inr ⟨h, hre⟩)
      · exact Or.inr ⟨h, hre⟩
  have hle_diff : ∀ {S : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))},
      S.Finite → r1Sub6 ∈ S → S.ncard = 15 → (S \ {r1Sub6}).ncard = 14 := fun hfin hmem h15 ↦ by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hmem) hfin
    rw [Set.ncard_singleton, h15] at hsum; omega
  have hc0 : (badex6Lines \ {r1Sub6}).ncard = 14 :=
    hle_diff (Set.toFinite _) hr0 ncard_badex6Lines
  have hc1 : (mappedBadexLines m1 0 phi1Sub \ {r1Sub6}).ncard = 14 :=
    hle_diff (Set.toFinite _) hr1 (ncard_mappedBadexLines m1 0 phi1Sub_injective)
  have hc2 : (mappedBadexLines m2 t2 phi2Sub \ {r1Sub6}).ncard = 14 :=
    hle_diff (Set.toFinite _) hr2 (ncard_mappedBadexLines m2 t2 phi2Sub_injective)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hu1 : ((badex6Lines \ {r1Sub6}) ∪ (mappedBadexLines m1 0 phi1Sub \ {r1Sub6})).ncard ≤ 28 :=
    (Set.ncard_union_le _ _).trans (by omega)
  have hu2 : (((badex6Lines \ {r1Sub6}) ∪ (mappedBadexLines m1 0 phi1Sub \ {r1Sub6})) ∪
      (mappedBadexLines m2 t2 phi2Sub \ {r1Sub6})).ncard ≤ 42 :=
    (Set.ncard_union_le _ _).trans (by omega)
  have hu3 : (((badex6Lines \ {r1Sub6}) ∪ (mappedBadexLines m1 0 phi1Sub \ {r1Sub6})) ∪
      (mappedBadexLines m2 t2 phi2Sub \ {r1Sub6}) ∪ {r1Sub6}).ncard ≤ 43 :=
    (Set.ncard_union_le _ _).trans (by rw [Set.ncard_singleton]; exact Nat.add_le_add_right hu2 1)
  exact hle.trans hu3

private lemma goodLinesSet_ncard_le (m1 m2 : Fin 96) (t2 : Fin 16) :
    (goodLinesSet m1 m2 t2).ncard ≤ (goodPairsList m1 m2 t2).length := by
  rw [goodLinesSet_def]
  have h1 := Set.ncard_image_le (f := fun pr : Fin 64 × Fin 64 ↦ line6OfBits pr.1 pr.2)
    (s := {pr | pr ∈ goodPairsList m1 m2 t2}) (Set.toFinite _)
  have heq : ({pr : Fin 64 × Fin 64 | pr ∈ goodPairsList m1 m2 t2}) =
      ((goodPairsList m1 m2 t2).toFinset : Set (Fin 64 × Fin 64)) := by
    ext x; simp
  have hcard : ({pr : Fin 64 × Fin 64 | pr ∈ goodPairsList m1 m2 t2}).ncard ≤
      (goodPairsList m1 m2 t2).length := by
    rw [heq, Set.ncard_coe_finset]
    exact List.toFinset_card_le _
  exact h1.trans hcard

private lemma bad27Triples_impossible {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hE : IsQDeza E 2 1 0) {m1 m2 : Fin 96} {t2 : Fin 16}
    (hH0 : hyperplaneLines E h0Sub = badex6Lines)
    (hH1 : hyperplaneLines E h1Sub = mappedBadexLines m1 0 phi1Sub)
    (hH2 : hyperplaneLines E h2Sub = mappedBadexLines m2 t2 phi2Sub)
    (hmem : (m1, m2, t2) ∈ bad27Triples) : False := by
  have hlt20 : (goodPairsList m1 m2 t2).length < 20 :=
    decide_eq_true_iff.mp (List.all_eq_true.mp check_bad27_lt_20 (m1, m2, t2) hmem)
  have hsub : E ⊆ (badex6Lines ∪ mappedBadexLines m1 0 phi1Sub ∪ mappedBadexLines m2 t2 phi2Sub) ∪
      goodLinesSet m1 m2 t2 := by
    intro e heE
    by_cases h0 : e ∈ badex6Lines
    · exact Or.inl (Or.inl (Or.inl h0))
    by_cases h1 : e ∈ mappedBadexLines m1 0 phi1Sub
    · exact Or.inl (Or.inl (Or.inr h1))
    by_cases h2 : e ∈ mappedBadexLines m2 t2 phi2Sub
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (mem_goodLinesSet_of_extra hE hH0 hH1 hH2 heE h0 h1 h2)
  have hE63 : E.ncard = 63 :=
    ncard_edges_of_isQDeza_six (Module.finrank_fin_fun (ZMod 2)) hE
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle_u := Set.ncard_union_le
    (badex6Lines ∪ mappedBadexLines m1 0 phi1Sub ∪ mappedBadexLines m2 t2 phi2Sub)
    (goodLinesSet m1 m2 t2)
  have h43 := union43_ncard_le m1 m2 t2
  have hg := goodLinesSet_ncard_le m1 m2 t2
  omega

private lemma eq_union_goodLinesSet_of_len20 {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hE : IsQDeza E 2 1 0) {m1 m2 : Fin 96} {t2 : Fin 16}
    (hH0 : hyperplaneLines E h0Sub = badex6Lines)
    (hH1 : hyperplaneLines E h1Sub = mappedBadexLines m1 0 phi1Sub)
    (hH2 : hyperplaneLines E h2Sub = mappedBadexLines m2 t2 phi2Sub)
    (hlen : (goodPairsList m1 m2 t2).length = 20) :
    E = badex6Lines ∪ mappedBadexLines m1 0 phi1Sub ∪ mappedBadexLines m2 t2 phi2Sub ∪
      goodLinesSet m1 m2 t2 := by
  have hsub : E ⊆ badex6Lines ∪ mappedBadexLines m1 0 phi1Sub ∪ mappedBadexLines m2 t2 phi2Sub ∪
      goodLinesSet m1 m2 t2 := by
    intro e heE
    by_cases h0 : e ∈ badex6Lines
    · exact Or.inl (Or.inl (Or.inl h0))
    by_cases h1 : e ∈ mappedBadexLines m1 0 phi1Sub
    · exact Or.inl (Or.inl (Or.inr h1))
    by_cases h2 : e ∈ mappedBadexLines m2 t2 phi2Sub
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (mem_goodLinesSet_of_extra hE hH0 hH1 hH2 heE h0 h1 h2)
  have hE63 : E.ncard = 63 :=
    ncard_edges_of_isQDeza_six (Module.finrank_fin_fun (ZMod 2)) hE
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle_u := Set.ncard_union_le
    (badex6Lines ∪ mappedBadexLines m1 0 phi1Sub ∪ mappedBadexLines m2 t2 phi2Sub)
    (goodLinesSet m1 m2 t2)
  have h43 := union43_ncard_le m1 m2 t2
  have hg := goodLinesSet_ncard_le m1 m2 t2
  exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)

private lemma adj_of_pair_in_list {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hsub : IsSubspaceGraph E) {a b x y : Fin 64}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hl : line6OfBits a b ∈ E)
    (hx_mem : x = a ∨ x = b ∨ x = bitAdd6 a b)
    (hy_mem : y = a ∨ y = b ∨ y = bitAdd6 a b) :
    Adj E (lineVertex (ZMod 2) (symm_bit6_ne_zero hx))
      (lineVertex (ZMod 2) (symm_bit6_ne_zero hy)) := by
  have hne : lineVertex (ZMod 2) (symm_bit6_ne_zero hx) ≠
      lineVertex (ZMod 2) (symm_bit6_ne_zero hy) := fun h ↦ hxy (by
    have h' := congrArg vec6Equiv ((lineVertex_eq_iff_zmod_two _ _).mp h)
    rwa [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at h')
  have he2 := hsub.finrank_eq hl
  have : FiniteDimensional (ZMod 2) (line6OfBits a b) :=
    Module.finite_of_finrank_pos (by omega)
  have hsp : line6OfBits a b =
      (lineVertex (ZMod 2) (symm_bit6_ne_zero hx)).1 ⊔
      (lineVertex (ZMod 2) (symm_bit6_ne_zero hy)).1 := by
    apply (Submodule.eq_of_le_of_finrank_eq _ ((finrank_sup_vertex hne).trans he2.symm)).symm
    exact sup_le
      ((lineVertex_le_iff_mem _).mpr (mem_line6OfBits_of_bitInLine6 hx_mem))
      ((lineVertex_le_iff_mem _).mpr (mem_line6OfBits_of_bitInLine6 hy_mem))
  exact adj_iff.mpr ⟨hne, hsp ▸ hl⟩

private lemma nonSinger_23_impossible {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hE : IsQDeza E 2 1 0)
    (hH0 : hyperplaneLines E h0Sub = badex6Lines)
    (hH1 : hyperplaneLines E h1Sub = mappedBadexLines 23 0 phi1Sub)
    (hH2 : hyperplaneLines E h2Sub = mappedBadexLines 9 14 phi2Sub) : False := by
  have hE_eq := eq_union_goodLinesSet_of_len20 hE hH0 hH1 hH2 check_nonSinger2_eq_20.1
  have hl_11_29 : line6OfBits 11 22 ∈ E := by
    rw [hE_eq]; left; left; left; rw [badex6Lines_eq_badex6Pairs]
    exact ⟨(11, 22), by decide, rfl⟩
  have h_11_29 : Adj E (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (11 : Fin 64) ≠ 0)))
      (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (29 : Fin 64) ≠ 0))) :=
    adj_of_pair_in_list hE.isSubspaceGraph (by decide) (by decide) (by decide) hl_11_29
      (Or.inl rfl) (Or.inr (Or.inr (by decide)))
  have h_22_29 : Adj E (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (22 : Fin 64) ≠ 0)))
      (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (29 : Fin 64) ≠ 0))) :=
    adj_of_pair_in_list hE.isSubspaceGraph (by decide) (by decide) (by decide) hl_11_29
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (by decide)))
  have hdec_11_46 : (goodPairsList 23 9 14).any (fun pr ↦
      (11 == pr.1 || 11 == pr.2 || 11 == bitAdd6 pr.1 pr.2) &&
      (46 == pr.1 || 46 == pr.2 || 46 == bitAdd6 pr.1 pr.2)) = true := by decide
  obtain ⟨pr_g, hprg_mem, hprg⟩ := List.any_eq_true.mp hdec_11_46
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hprg
  have hl_11_46 : line6OfBits pr_g.1 pr_g.2 ∈ E := by
    rw [hE_eq]; right; rw [goodLinesSet_def]; exact ⟨pr_g, hprg_mem, rfl⟩
  have h_11_46 : Adj E (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (11 : Fin 64) ≠ 0)))
      (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (46 : Fin 64) ≠ 0))) :=
    adj_of_pair_in_list hE.isSubspaceGraph (by decide) (by decide) (by decide) hl_11_46
      (by simpa [or_assoc] using hprg.1) (by simpa [or_assoc] using hprg.2)
  have hdec_22_46 : (mappedPairs 23 0 phi1BitMat).any (fun pr ↦
      (22 == pr.1 || 22 == pr.2 || 22 == bitAdd6 pr.1 pr.2) &&
      (46 == pr.1 || 46 == pr.2 || 46 == bitAdd6 pr.1 pr.2)) = true := by decide
  obtain ⟨pr_1, hpr1_mem, hpr1⟩ := List.any_eq_true.mp hdec_22_46
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpr1
  have hl_22_46 : line6OfBits pr_1.1 pr_1.2 ∈ E := by
    rw [hE_eq]; left; left; right
    exact mappedPairs_subset_mappedBadexLines vec6Equiv_phi1Sub hpr1_mem
  have h_22_46 : Adj E (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (22 : Fin 64) ≠ 0)))
      (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (46 : Fin 64) ≠ 0))) :=
    adj_of_pair_in_list hE.isSubspaceGraph (by decide) (by decide) (by decide) hl_22_46
      (by simpa [or_assoc] using hpr1.1) (by simpa [or_assoc] using hpr1.2)
  let P11 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (11 : Fin 64) ≠ 0))
  let P22 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (22 : Fin 64) ≠ 0))
  let P29 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (29 : Fin 64) ≠ 0))
  let P46 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (46 : Fin 64) ≠ 0))
  have h11_22 : P11 ≠ P22 := fun h ↦ by
    have h' := congrArg vec6Equiv ((lineVertex_eq_iff_zmod_two _ _).mp h)
    revert h'; decide
  have h29_46 : P29 ≠ P46 := fun h ↦ by
    have h' := congrArg vec6Equiv ((lineVertex_eq_iff_zmod_two _ _).mp h)
    revert h'; decide
  have hsub : ({P29, P46} : Set _) ⊆ (simpleGraph E).commonNeighbors P11 P22 := by
    rintro Z (rfl | rfl)
    · exact ⟨simpleGraph_adj.mpr h_11_29, simpleGraph_adj.mpr h_22_29⟩
    · exact ⟨simpleGraph_adj.mpr h_11_46, simpleGraph_adj.mpr h_22_46⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair h29_46] at hle
  rcases hE.commonNeighbors_eq h11_22 with h0 | h1 <;> omega

private lemma nonSinger_25_impossible {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hE : IsQDeza E 2 1 0)
    (hH0 : hyperplaneLines E h0Sub = badex6Lines)
    (hH1 : hyperplaneLines E h1Sub = mappedBadexLines 25 0 phi1Sub)
    (hH2 : hyperplaneLines E h2Sub = mappedBadexLines 7 10 phi2Sub) : False := by
  have hE_eq := eq_union_goodLinesSet_of_len20 hE hH0 hH1 hH2 check_nonSinger2_eq_20.2
  have hdec_15_26 : badex6Pairs.any (fun pr ↦
      (15 == pr.1 || 15 == pr.2 || 15 == bitAdd6 pr.1 pr.2) &&
      (21 == pr.1 || 21 == pr.2 || 21 == bitAdd6 pr.1 pr.2) &&
      (26 == pr.1 || 26 == pr.2 || 26 == bitAdd6 pr.1 pr.2)) = true := by decide
  obtain ⟨pr0, hpr0_mem, hpr0⟩ := List.any_eq_true.mp hdec_15_26
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpr0
  have hl_15_26 : line6OfBits pr0.1 pr0.2 ∈ E := by
    rw [hE_eq]; left; left; left; rw [badex6Lines_eq_badex6Pairs]
    exact ⟨pr0, hpr0_mem, rfl⟩
  have h_15_26 : Adj E (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (15 : Fin 64) ≠ 0)))
      (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (26 : Fin 64) ≠ 0))) :=
    adj_of_pair_in_list hE.isSubspaceGraph (by decide) (by decide) (by decide) hl_15_26
      (by simpa [or_assoc] using hpr0.1.1) (by simpa [or_assoc] using hpr0.2)
  have h_21_26 : Adj E (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (21 : Fin 64) ≠ 0)))
      (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (26 : Fin 64) ≠ 0))) :=
    adj_of_pair_in_list hE.isSubspaceGraph (by decide) (by decide) (by decide) hl_15_26
      (by simpa [or_assoc] using hpr0.1.2) (by simpa [or_assoc] using hpr0.2)
  have hdec_15_36 : (goodPairsList 25 7 10).any (fun pr ↦
      (15 == pr.1 || 15 == pr.2 || 15 == bitAdd6 pr.1 pr.2) &&
      (36 == pr.1 || 36 == pr.2 || 36 == bitAdd6 pr.1 pr.2)) = true := by decide
  obtain ⟨pr_g, hprg_mem, hprg⟩ := List.any_eq_true.mp hdec_15_36
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hprg
  have hl_15_36 : line6OfBits pr_g.1 pr_g.2 ∈ E := by
    rw [hE_eq]; right; rw [goodLinesSet_def]; exact ⟨pr_g, hprg_mem, rfl⟩
  have h_15_36 : Adj E (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (15 : Fin 64) ≠ 0)))
      (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (36 : Fin 64) ≠ 0))) :=
    adj_of_pair_in_list hE.isSubspaceGraph (by decide) (by decide) (by decide) hl_15_36
      (by simpa [or_assoc] using hprg.1) (by simpa [or_assoc] using hprg.2)
  have hdec_21_36 : (mappedPairs 25 0 phi1BitMat).any (fun pr ↦
      (21 == pr.1 || 21 == pr.2 || 21 == bitAdd6 pr.1 pr.2) &&
      (36 == pr.1 || 36 == pr.2 || 36 == bitAdd6 pr.1 pr.2)) = true := by decide
  obtain ⟨pr_1, hpr1_mem, hpr1⟩ := List.any_eq_true.mp hdec_21_36
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpr1
  have hl_21_36 : line6OfBits pr_1.1 pr_1.2 ∈ E := by
    rw [hE_eq]; left; left; right
    exact mappedPairs_subset_mappedBadexLines vec6Equiv_phi1Sub hpr1_mem
  have h_21_36 : Adj E (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (21 : Fin 64) ≠ 0)))
      (lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (36 : Fin 64) ≠ 0))) :=
    adj_of_pair_in_list hE.isSubspaceGraph (by decide) (by decide) (by decide) hl_21_36
      (by simpa [or_assoc] using hpr1.1) (by simpa [or_assoc] using hpr1.2)
  let P15 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (15 : Fin 64) ≠ 0))
  let P21 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (21 : Fin 64) ≠ 0))
  let P26 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (26 : Fin 64) ≠ 0))
  let P36 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (36 : Fin 64) ≠ 0))
  have h15_21 : P15 ≠ P21 := fun h ↦ by
    have h' := congrArg vec6Equiv ((lineVertex_eq_iff_zmod_two _ _).mp h)
    revert h'; decide
  have h26_36 : P26 ≠ P36 := fun h ↦ by
    have h' := congrArg vec6Equiv ((lineVertex_eq_iff_zmod_two _ _).mp h)
    revert h'; decide
  have hsub : ({P26, P36} : Set _) ⊆ (simpleGraph E).commonNeighbors P15 P21 := by
    rintro Z (rfl | rfl)
    · exact ⟨simpleGraph_adj.mpr h_15_26, simpleGraph_adj.mpr h_21_26⟩
    · exact ⟨simpleGraph_adj.mpr h_15_36, simpleGraph_adj.mpr h_21_36⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair h26_36] at hle
  rcases hE.commonNeighbors_eq h15_21 with h0 | h1 <;> omega

private lemma map_line5_phi1Sub (m : Fin 96) (t : Fin 16) (pr5 : Fin 32 × Fin 32) :
    ((line5OfBits pr5.1 pr5.2).map (rowEquiv (m96GL m * t16GL t)).toLinearMap).map phi1Sub =
      line6OfBits
        (phi1BitMat.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul pr5.1)))
        (phi1BitMat.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul pr5.2))) := by
  have hmap : ∀ k : Fin 32,
      phi1Sub (rowEquiv (m96GL m * t16GL t) (vec5Equiv.symm k)) =
        vec6Equiv.symm (phi1BitMat.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul k))) :=
    fun k ↦ vec6Equiv.injective (by
      rw [vec6Equiv_phi1Sub, rowEquiv_mul, vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_t16GL t),
        vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_m96GL m), vec5Equiv.apply_symm_apply,
        vec6Equiv.apply_symm_apply])
  rw [← Submodule.map_comp, line5OfBits_def, line6OfBits_def, Submodule.map_span,
    Set.image_insert_eq, Set.image_singleton, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, hmap pr5.1, hmap pr5.2]

private lemma map_line5_phi2Sub (m : Fin 96) (t : Fin 16) (pr5 : Fin 32 × Fin 32) :
    ((line5OfBits pr5.1 pr5.2).map (rowEquiv (m96GL m * t16GL t)).toLinearMap).map phi2Sub =
      line6OfBits
        (phi2BitMat.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul pr5.1)))
        (phi2BitMat.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul pr5.2))) := by
  have hmap : ∀ k : Fin 32,
      phi2Sub (rowEquiv (m96GL m * t16GL t) (vec5Equiv.symm k)) =
        vec6Equiv.symm (phi2BitMat.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul k))) :=
    fun k ↦ vec6Equiv.injective (by
      rw [vec6Equiv_phi2Sub, rowEquiv_mul, vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_t16GL t),
        vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_m96GL m), vec5Equiv.apply_symm_apply,
        vec6Equiv.apply_symm_apply])
  rw [← Submodule.map_comp, line5OfBits_def, line6OfBits_def, Submodule.map_span,
    Set.image_insert_eq, Set.image_singleton, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, hmap pr5.1, hmap pr5.2]

private lemma singer6_projEquiv {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hE : IsQDeza E 2 1 0) {i : Fin 6}
    (hH0 : hyperplaneLines E h0Sub = badex6Lines)
    (hH1 : hyperplaneLines E h1Sub = mappedBadexLines (singer6Triples[i.1]!).1 0 phi1Sub)
    (hH2 : hyperplaneLines E h2Sub = mappedBadexLines (singer6Triples[i.1]!).2.1
      (singer6Triples[i.1]!).2.2 phi2Sub) :
    ProjEquiv E singerDezaGraph1 := by
  let tr := singer6Triples[i.1]!
  have hlen20 : (goodPairsList tr.1 tr.2.1 tr.2.2).length = 20 := by
    have htr_mem : tr ∈ singer6Triples := by
      have hlen : singer6Triples.length = 6 := by decide
      simp only [tr, getElem!_def,
        List.getElem?_eq_getElem (by omega : i.1 < singer6Triples.length)]
      exact List.getElem_mem (by omega)
    exact beq_iff_eq.mp (List.all_eq_true.mp check_singer6_eq_20 tr htr_mem)
  have hE_eq := eq_union_goodLinesSet_of_len20 hE hH0 hH1 hH2 hlen20
  have hinv := List.all_eq_true.mp check_singer6_inverses i (List.mem_finRange _)
  simp only [Bool.and_eq_true] at hinv
  let g := bitMat6ToGL (singer6MatA i) (singer6MatB i)
    (bitMat6_eq_of_bool hinv.1) (bitMat6_eq_of_bool hinv.2)
  refine projEquiv_iff.mpr ⟨rowEquiv g, ?_⟩
  have hg_vec : ∀ v, vec6Equiv (rowEquiv g v) = (singer6MatA i).vecMul (vec6Equiv v) :=
    vec6Equiv_rowEquiv_bit g (singer6MatA i) (matrix6ToBit_bitMat6ToGL _ _ _ _)
  have hedges_dec := List.all_eq_true.mp check_singer6_edges_mem i (List.mem_finRange _)
  have hpair_mem : ∀ (pr : Fin 64 × Fin 64),
      pr ∈ badex6Pairs ++ mappedPairs tr.1 0 phi1BitMat ++
        mappedPairs tr.2.1 tr.2.2 phi2BitMat ++ goodPairsList tr.1 tr.2.1 tr.2.2 →
      (line6OfBits pr.1 pr.2).map (rowEquiv g).toLinearMap ∈ singerDezaGraph1 := by
    intro pr hpr
    have hp := List.all_eq_true.mp hedges_dec pr hpr
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    obtain ⟨⟨ha_nz, hb_nz⟩, hab_nhd⟩ := hp
    have hadj : Adj singerDezaGraph1
        (lineVertex (ZMod 2) (symm_bit6_ne_zero ha_nz))
        (lineVertex (ZMod 2) (symm_bit6_ne_zero hb_nz)) :=
      (mem_singerDeza1Nhd_iff (symm_bit6_ne_zero ha_nz) (symm_bit6_ne_zero hb_nz)).mp
        (by simpa [vec6Equiv.apply_symm_apply] using hab_nhd)
    have himg : (line6OfBits pr.1 pr.2).map (rowEquiv g).toLinearMap =
        line6OfBits ((singer6MatA i).vecMul pr.1) ((singer6MatA i).vecMul pr.2) := by
      rw [line6OfBits_def, line6OfBits_def, Submodule.map_span, Set.image_insert_eq,
        Set.image_singleton, LinearEquiv.coe_coe]
      congr 1
      have hmap : ∀ k : Fin 64,
          rowEquiv g (vec6Equiv.symm k) = vec6Equiv.symm ((singer6MatA i).vecMul k) := fun k ↦
        vec6Equiv.injective (by rw [hg_vec, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply])
      rw [hmap pr.1, hmap pr.2]
    have hsp : (lineVertex (ZMod 2) (symm_bit6_ne_zero ha_nz)).1 ⊔
        (lineVertex (ZMod 2) (symm_bit6_ne_zero hb_nz)).1 =
        line6OfBits ((singer6MatA i).vecMul pr.1) ((singer6MatA i).vecMul pr.2) := by
      rw [coe_lineVertex, coe_lineVertex, ← Submodule.span_union, Set.singleton_union,
        line6OfBits_def]
    rw [himg, ← hsp]
    exact hadj.sup_mem
  have hsub : (Submodule.map (rowEquiv g).toLinearMap) '' E ⊆ singerDezaGraph1 := by
    rintro _ ⟨e, he, rfl⟩
    rw [hE_eq] at he
    rcases he with ((h0 | h1) | h2) | hg
    · rw [badex6Lines_eq_badex6Pairs] at h0
      obtain ⟨pr, hpr, rfl⟩ := h0
      exact hpair_mem pr (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inl hpr))))))
    · rw [mappedBadexLines_def, badexLines_eq_badex5Pairs] at h1
      obtain ⟨_, ⟨_, ⟨pr5, hpr5, rfl⟩, rfl⟩, rfl⟩ := h1
      have hm_eq := map_line5_phi1Sub tr.1 0 pr5
      rw [hm_eq]
      have hm : (phi1BitMat.vecMul ((t16Bit 0).vecMul ((m96Bit tr.1).vecMul pr5.1)),
          phi1BitMat.vecMul ((t16Bit 0).vecMul ((m96Bit tr.1).vecMul pr5.2))) ∈
          mappedPairs tr.1 0 phi1BitMat := List.mem_map_of_mem hpr5
      exact hpair_mem
        (phi1BitMat.vecMul ((t16Bit 0).vecMul ((m96Bit tr.1).vecMul pr5.1)),
         phi1BitMat.vecMul ((t16Bit 0).vecMul ((m96Bit tr.1).vecMul pr5.2)))
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inr hm))))))
    · rw [mappedBadexLines_def, badexLines_eq_badex5Pairs] at h2
      obtain ⟨_, ⟨_, ⟨pr5, hpr5, rfl⟩, rfl⟩, rfl⟩ := h2
      have hm_eq := map_line5_phi2Sub tr.2.1 tr.2.2 pr5
      rw [hm_eq]
      have hm : (phi2BitMat.vecMul ((t16Bit tr.2.2).vecMul ((m96Bit tr.2.1).vecMul pr5.1)),
          phi2BitMat.vecMul ((t16Bit tr.2.2).vecMul ((m96Bit tr.2.1).vecMul pr5.2))) ∈
          mappedPairs tr.2.1 tr.2.2 phi2BitMat := List.mem_map_of_mem hpr5
      exact hpair_mem
        (phi2BitMat.vecMul ((t16Bit tr.2.2).vecMul ((m96Bit tr.2.1).vecMul pr5.1)),
         phi2BitMat.vecMul ((t16Bit tr.2.2).vecMul ((m96Bit tr.2.1).vecMul pr5.2)))
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm))))
    · rw [goodLinesSet_def] at hg
      obtain ⟨pr, hpr, rfl⟩ := hg
      exact hpair_mem pr (List.mem_append.mpr (Or.inr hpr))
  have hcard_img : ((Submodule.map (rowEquiv g).toLinearMap) '' E).ncard = 63 := by
    rw [Set.ncard_image_of_injective _
        (Submodule.map_injective_of_injective (rowEquiv g).injective),
      ncard_edges_of_isQDeza_six (Module.finrank_fin_fun (ZMod 2)) hE]
  have hcard_sing : singerDezaGraph1.ncard = 63 := by
    rw [singerDezaGraph1_eq_singerKOrbit]
    exact ncard_singerKOrbit_of_ne_zero (by decide)
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_img, hcard_sing]) (Set.toFinite _)

/-- **Good-lines classification for Case 2**: any $(6, 2, 1, 0; 2)$ $q$-Deza graph on
$\mathbb{F}_2^6$ in standard position with respect to `(H_0, H_1, H_2)` is projectively
equivalent to `singerDezaGraph1`. -/
theorem projEquiv_singerDezaGraph1_of_standard_hyperplanes
    {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))} (hE : IsQDeza E 2 1 0)
    {m1 m2 : Fin 96} {t2 : Fin 16}
    (hH0 : hyperplaneLines E h0Sub = badex6Lines)
    (hH1 : hyperplaneLines E h1Sub = mappedBadexLines m1 0 phi1Sub)
    (hH2 : hyperplaneLines E h2Sub = mappedBadexLines m2 t2 phi2Sub) :
    ProjEquiv E singerDezaGraph1 := by
  have hE0 : badex6Lines ⊆ E := hH0 ▸ fun e he ↦ (mem_hyperplaneLines_iff.mp he).1
  have hE1 : mappedBadexLines m1 0 phi1Sub ⊆ E :=
    hH1 ▸ fun e he ↦ (mem_hyperplaneLines_iff.mp he).1
  have hE2 : mappedBadexLines m2 t2 phi2Sub ⊆ E :=
    hH2 ▸ fun e he ↦ (mem_hyperplaneLines_iff.mp he).1
  have h35 := mem_case2MatchingTriples_of_coplanar hE.isRegular hE0 hE1 hE2
  have hpart := List.all_eq_true.mp check_matching_partition (m1, m2, t2) h35
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hpart
  rcases hpart with ((hbad | hsing) | h23) | h25
  · exact (bad27Triples_impossible hE hH0 hH1 hH2 hbad).elim
  · rw [List.mem_iff_getElem] at hsing
    obtain ⟨idx, hidx, htr⟩ := hsing
    have hi : idx < 6 := by
      have : singer6Triples.length = 6 := by decide
      omega
    have htr' : singer6Triples[(⟨idx, hi⟩ : Fin 6).1]! = (m1, m2, t2) := by
      simp only [getElem!_def, List.getElem?_eq_getElem hidx]
      exact htr
    have hm1 : m1 = (singer6Triples[(⟨idx, hi⟩ : Fin 6).1]!).1 := by rw [htr']
    have hm2 : m2 = (singer6Triples[(⟨idx, hi⟩ : Fin 6).1]!).2.1 := by rw [htr']
    have ht2 : t2 = (singer6Triples[(⟨idx, hi⟩ : Fin 6).1]!).2.2 := by rw [htr']
    rw [hm1] at hH1
    rw [hm2, ht2] at hH2
    exact singer6_projEquiv hE (i := ⟨idx, hi⟩) hH0 hH1 hH2
  · obtain ⟨rfl, rfl, rfl⟩ := by simpa [Prod.ext_iff] using h23
    exact (nonSinger_23_impossible hE hH0 hH1 hH2).elim
  · obtain ⟨rfl, rfl, rfl⟩ := by simpa [Prod.ext_iff] using h25
    exact (nonSinger_25_impossible hE hH0 hH1 hH2).elim

end Case2EliminationAndSinger

end Papers.arxiv_2405_13230
