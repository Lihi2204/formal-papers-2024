module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Roger Lin, Shu-Yen Pan, "A
   Recursive Relation for Bipartition Numbers", arXiv:2406.14851,
   https://arxiv.org/abs/2406.14851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14851.SymbolFamilies

/-!
# Concrete $n = 4$ Examples of Symbol Families and Special Symbols

Formalization of the concrete $n = 4$ examples from Sections 3.1 and 3.2 of Yen-Chi Roger Lin and
Shu-Yen Pan, *A Recursive Relation for Bipartition Numbers* (`arXiv:2406.14851v1`):

- **Rank-$4$ even-defect classes (`\label{0201}`)**: explicit descriptions and cardinalities of
  $\Phi_{4,0}$ ($20 = p_2(4)$), $\Phi_{4,2}$ and $\Phi_{4,-2}$ ($10 = p_2(3)$), $\Phi_{4,4}$ and
  $\Phi_{4,-4}$ ($1 = p_2(0)$), vanishing for even $d$ with $|d| > 4$, transposition symmetry, and
  $\Phi_4^+ = \Phi_{4,0} \cup \Phi_{4,4} \cup \Phi_{4,-4}$ ($22$), $\Phi_4^- = \Phi_{4,2} \cup
  \Phi_{4,-2}$ ($20$), with $|\Phi_4^+| - |\Phi_4^-| = 2 = p(2)$.
- **Special symbols in $\Phi_{4,0}$**: the $9$ special classes, their singles $Z_{\mathrm{I}}$,
  degrees, and family cardinalities $|\Phi_Z|$.
- **Family $\Phi_Z$ for $Z = \binom{3,1}{2,0}$**: $\deg(Z) = 2$, $|\Phi_Z| = 16$, and all $16$
  pairs $(M, \Lambda_M)$ for $M \subseteq Z_{\mathrm{I}}$.

## Main declarations

- `phi_four_zero_eq`, `phi_four_two_eq`, `phi_four_neg_two_eq`, `phi_four_four_eq`,
  `phi_four_neg_four_eq`, `phi_four_neg_eq_image_transpose`,
  `phi_four_eq_empty_of_even_of_four_lt`, `phiPlus_four_eq`, `phiMinus_four_eq`.
- `card_phi_four_zero`, `card_phi_four_zero_eq_bipartitionCount`, `card_phi_four_two`,
  `card_phi_four_two_eq_bipartitionCount`, `card_phi_four_neg_two`,
  `card_phi_four_neg_two_eq_bipartitionCount`, `card_phi_four_four`,
  `card_phi_four_four_eq_bipartitionCount`, `card_phi_four_neg_four`,
  `card_phi_four_neg_four_eq_bipartitionCount`, `card_phiPlus_four`, `card_phiMinus_four`,
  `card_phiPlus_four_sub_card_phiMinus_four`,
  `card_phiPlus_four_sub_card_phiMinus_four_eq_partitionCount`.
- `specialClasses_phi_four_zero_eq`, `specialSymbols_phi_four_zero_table`.
- `threeOneTwoZero_mem_phi_four_zero`, `isSpecialSymbol_threeOneTwoZero`,
  `singles_threeOneTwoZero`, `symbolDegree_threeOneTwoZero`, `card_symbolFamily_threeOneTwoZero`,
  `subsymbols_singles_threeOneTwoZero_eq`, `forall_swapSubsymbol_threeOneTwoZero_pairs`,
  `symbolFamily_threeOneTwoZero_eq`.

## Source correspondence

Source file: `bipartition.tex` (`arXiv:2406.14851v1`):

- Section 3.1 (`\label{0201}`, lines 230–243): `phi_four_zero_eq` through
  `card_phiPlus_four_sub_card_phiMinus_four_eq_partitionCount`.
- Section 3.2 (lines 273–284): `specialClasses_phi_four_zero_eq`,
  `specialSymbols_phi_four_zero_table`.
- Section 3.2 (lines 286–303): `threeOneTwoZero_mem_phi_four_zero` through
  `symbolFamily_threeOneTwoZero_eq`.
-/

public section

namespace Papers.arxiv_2406_14851

open scoped Finset

/-! ### Fast Cardinality-Exhaustion and List Helpers -/

private lemma eq_phi_of_finset_card {n : ℕ} {d : ℤ} (S : Finset LusztigSymbolClass)
    (hsub : ∀ c ∈ S, c ∈ LusztigSymbolClass.phi n d)
    (hcard : S.card = Fintype.card ↥(LusztigSymbolClass.phi n d)) :
    LusztigSymbolClass.phi n d = (S : Set LusztigSymbolClass) := by
  let f : ↥S → ↥(LusztigSymbolClass.phi n d) := fun x ↦ ⟨x.1, hsub x.1 x.2⟩
  have hf : Function.Injective f := fun a b h ↦
    Subtype.ext (congrArg (Subtype.val : ↥(LusztigSymbolClass.phi n d) → LusztigSymbolClass) h)
  have himg : (Finset.univ : Finset ↥S).image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe, hcard]
  ext c
  refine ⟨fun hc ↦ ?_, fun hc ↦ hsub c hc⟩
  have hmem : (⟨c, hc⟩ : ↥(LusztigSymbolClass.phi n d)) ∈ (Finset.univ : Finset ↥S).image f :=
    himg ▸ Finset.mem_univ _
  rcases Finset.mem_image.mp hmem with ⟨⟨y, hy⟩, _, hyc⟩
  have hyc' : y = c :=
    congrArg (Subtype.val : ↥(LusztigSymbolClass.phi n d) → LusztigSymbolClass) hyc
  exact hyc' ▸ hy

private lemma mk_injOn_list {L : List LusztigSymbol} (hred : ∀ Λ ∈ L, Λ.IsReduced) :
    ∀ Λ₁ ∈ L, ∀ Λ₂ ∈ L, (⟦Λ₁⟧ : LusztigSymbolClass) = ⟦Λ₂⟧ → Λ₁ = Λ₂ := by
  intro Λ₁ h₁ Λ₂ h₂ heq
  have hr := congrArg LusztigSymbolClass.rep heq
  rwa [LusztigSymbolClass.rep_mk_of_isReduced (hred Λ₁ h₁),
    LusztigSymbolClass.rep_mk_of_isReduced (hred Λ₂ h₂)] at hr

private lemma phi_eq_toFinset_of_list {n : ℕ} {d : ℤ} {L : List LusztigSymbol}
    (hnodup : L.Nodup) (hred : ∀ Λ ∈ L, Λ.IsReduced)
    (hmem : ∀ Λ ∈ L, Λ.rank = n ∧ Λ.defect = d)
    (hcard : L.length = Fintype.card ↥(LusztigSymbolClass.phi n d)) :
    LusztigSymbolClass.phi n d =
      ((L.map (fun Λ : LusztigSymbol ↦ (⟦Λ⟧ : LusztigSymbolClass))).toFinset :
        Set LusztigSymbolClass) := by
  refine eq_phi_of_finset_card _ (fun c hc ↦ ?_) ?_
  · simp only [List.mem_toFinset, List.mem_map] at hc
    rcases hc with ⟨Λ, hΛ, rfl⟩
    rw [LusztigSymbolClass.mem_phi_iff, LusztigSymbolClass.rank_mk, LusztigSymbolClass.defect_mk]
    exact hmem Λ hΛ
  · have hnodup' :
        (L.map (fun Λ : LusztigSymbol ↦ (⟦Λ⟧ : LusztigSymbolClass))).Nodup :=
      hnodup.map_on (mk_injOn_list hred)
    rw [List.toFinset_card_of_nodup hnodup', List.length_map, hcard]

private lemma mem_phi_iff_exists_of_list {n : ℕ} {d : ℤ} {L : List LusztigSymbol}
    (hphi : LusztigSymbolClass.phi n d =
      ((L.map (fun Λ : LusztigSymbol ↦ (⟦Λ⟧ : LusztigSymbolClass))).toFinset :
        Set LusztigSymbolClass))
    (c : LusztigSymbolClass) :
    c ∈ LusztigSymbolClass.phi n d ↔ ∃ Λ ∈ L, (⟦Λ⟧ : LusztigSymbolClass) = c := by
  rw [hphi]
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]

private def setCastEquiv {α : Type*} {A B : Set α} (h : A = B) : ↥A ≃ ↥B where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_union_of_disjoint {α : Type*} {A B : Set α}
    [Fintype ↥A] [Fintype ↥B] [Fintype ↥(A ∪ B)] (hd : Disjoint A B) :
    Fintype.card ↥(A ∪ B) = Fintype.card ↥A + Fintype.card ↥B := by
  classical
  let e : ↥(A ∪ B) ≃ ↥A ⊕ ↥B :=
    { toFun := fun x ↦
        if h : x.1 ∈ A then Sum.inl ⟨x.1, h⟩ else Sum.inr ⟨x.1, Or.resolve_left x.2 h⟩
      invFun := fun s ↦ s.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun y ↦ ⟨y.1, Or.inr y.2⟩)
      left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (x | y)
        · simp [x.2]
        · have hy : y.1 ∉ A := fun h ↦ Set.disjoint_left.mp hd h y.2
          simp [hy] }
  rw [Fintype.card_congr e, Fintype.card_sum]

private lemma betaDescElem_toFinset {as : List ℕ} (ha : as.Pairwise (· > ·))
    (hcard : as.toFinset.card = as.length) (r : Fin as.toFinset.card) :
    YoungDiagram.betaDescElem as.toFinset r = as[r.1]'(hcard ▸ r.2) := by
  let g : Fin as.toFinset.card → ℕ := fun k ↦ as[(Fin.rev (k.cast hcard)).1]
  have hg_mem : ∀ k, g k ∈ as.toFinset := fun k ↦ List.mem_toFinset.mpr (List.getElem_mem _)
  have hg_mono : StrictMono g := fun k₁ k₂ hlt ↦ by
    dsimp [g]
    have hrev : (Fin.rev (k₂.cast hcard)).1 < (Fin.rev (k₁.cast hcard)).1 := by
      simp only [Fin.val_rev, Fin.val_cast]
      omega
    exact List.pairwise_iff_getElem.mp ha _ _ (Fin.isLt _) (Fin.isLt _) hrev
  have hval := congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono) (Fin.rev r)
  change g (Fin.rev r) = YoungDiagram.betaDescElem as.toFinset r at hval
  rw [← hval]
  dsimp [g]
  congr 1
  omega

private lemma isSpecialSymbol_iff_lists {as bs : List ℕ}
    (ha : as.Pairwise (· > ·)) (hb : bs.Pairwise (· > ·)) :
    IsSpecialSymbol ⟨as.toFinset, bs.toFinset⟩ ↔
      as.length = bs.length ∧
        (∀ i : Fin as.length, ∀ _ : i.1 < bs.length, bs[i.1] ≤ as[i.1]) ∧
        (∀ i : Fin as.length, ∀ hi₁ : i.1 + 1 < as.length, ∀ _ : i.1 < bs.length,
          as[i.1 + 1] ≤ bs[i.1]) := by
  have hca : as.toFinset.card = as.length :=
    List.toFinset_card_of_nodup (ha.imp fun h ↦ (ne_of_lt h).symm).nodup
  have hcb : bs.toFinset.card = bs.length :=
    List.toFinset_card_of_nodup (hb.imp fun h ↦ (ne_of_lt h).symm).nodup
  rw [isSpecialSymbol_iff]
  constructor
  · rintro ⟨hcard, h1, h2⟩
    dsimp only at hcard h1 h2
    have hlen : as.length = bs.length := hca.symm.trans (hcard.trans hcb)
    refine ⟨hlen, fun i hi ↦ ?_, fun i hi₁ hi₂ ↦ ?_⟩
    · have hi' := h1 ⟨i.1, hca.symm ▸ i.2⟩
      rwa [betaDescElem_toFinset ha hca, betaDescElem_toFinset hb hcb] at hi'
    · have hi' := h2 i.1 (hca.symm ▸ hi₁)
      rwa [betaDescElem_toFinset ha hca, betaDescElem_toFinset hb hcb] at hi'
  · rintro ⟨hlen, h1, h2⟩
    have hcard : ({ fst := as.toFinset, snd := bs.toFinset } : LusztigSymbol).fst.card =
        bs.toFinset.card := hca.trans (hlen.trans hcb.symm)
    refine ⟨hcard, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp only at i ⊢
      rw [betaDescElem_toFinset ha hca, betaDescElem_toFinset hb hcb]
      exact h1 ⟨i.1, hca ▸ i.2⟩ (by omega)
    · dsimp only at hi ⊢
      have hi' : i + 1 < as.length := hca ▸ hi
      rw [betaDescElem_toFinset ha hca, betaDescElem_toFinset hb hcb]
      exact h2 ⟨i, Nat.lt_of_succ_lt hi'⟩ hi' (by omega)

/-! ### Example `\label{0201}`: Rank-$4$ Even-Defect Classes -/

private def phiFourZeroAllPairs : List (List ℕ × List ℕ) :=
  [([4], [0]), ([3], [1]), ([4, 1], [1, 0]), ([3, 2], [1, 0]), ([3, 1], [2, 0]),
    ([3, 0], [2, 1]), ([4, 2, 1], [2, 1, 0]), ([3, 2, 1], [3, 1, 0]),
    ([4, 3, 2, 1], [3, 2, 1, 0]),
    ([0], [4]), ([1], [3]), ([1, 0], [4, 1]), ([1, 0], [3, 2]), ([2, 0], [3, 1]),
    ([2, 1], [3, 0]), ([2, 1, 0], [4, 2, 1]), ([3, 1, 0], [3, 2, 1]),
    ([3, 2, 1, 0], [4, 3, 2, 1]),
    ([2], [2]), ([2, 1], [2, 1])]

private def phiFourZeroAllList : List LusztigSymbol :=
  phiFourZeroAllPairs.map fun p ↦ ⟨p.1.toFinset, p.2.toFinset⟩

private def phiFourTwoList : List LusztigSymbol :=
  [⟨{4, 0}, ∅⟩, ⟨{3, 1}, ∅⟩, ⟨{3, 2, 1}, {0}⟩, ⟨{4, 1, 0}, {1}⟩, ⟨{3, 2, 0}, {1}⟩,
    ⟨{3, 1, 0}, {2}⟩, ⟨{2, 1, 0}, {3}⟩, ⟨{4, 2, 1, 0}, {2, 1}⟩, ⟨{3, 2, 1, 0}, {3, 1}⟩,
    ⟨{4, 3, 2, 1, 0}, {3, 2, 1}⟩]

private lemma card_phi_four_zero_aux :
    Fintype.card ↥(LusztigSymbolClass.phi 4 0) = 20 := by
  have h := card_phi_two_mul_eq_bipartitionCountInt 4 0
  rw [mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
    bipartitionCountInt_natCast, bipartitionCount_four] at h
  exact h

private lemma card_phi_four_two_aux :
    Fintype.card ↥(LusztigSymbolClass.phi 4 2) = 10 := by
  have h := card_phi_two_mul_eq_bipartitionCountInt 4 1
  rw [show (2 * (1 : ℤ)) = 2 by norm_num,
    show ((4 : ℕ) : ℤ) - 1 ^ 2 = ((3 : ℕ) : ℤ) by norm_num,
    bipartitionCountInt_natCast, bipartitionCount_three] at h
  exact h

private lemma phi_four_zero_eq_list :
    LusztigSymbolClass.phi 4 0 =
      ((phiFourZeroAllList.map (fun Λ : LusztigSymbol ↦ (⟦Λ⟧ : LusztigSymbolClass))).toFinset :
        Set LusztigSymbolClass) := by
  refine phi_eq_toFinset_of_list (by decide) (fun Λ hΛ ↦ ?_) (fun Λ hΛ ↦ ?_) ?_
  · revert Λ hΛ; decide
  · revert Λ hΛ; decide
  · rw [show phiFourZeroAllList.length = 20 by decide, card_phi_four_zero_aux]

/-- Explicit description of $\Phi_{4,0}$ as the $9$ asymmetric classes, their transposes, and the
$2$ degenerate classes $\binom{2}{2}$ and $\binom{2,1}{2,1}$. -/
theorem phi_four_zero_eq :
    LusztigSymbolClass.phi 4 0 =
      {c : LusztigSymbolClass |
        ∃ Λ ∈ ([⟨{4}, {0}⟩, ⟨{3}, {1}⟩, ⟨{4, 1}, {1, 0}⟩, ⟨{3, 2}, {1, 0}⟩,
          ⟨{3, 1}, {2, 0}⟩, ⟨{3, 0}, {2, 1}⟩, ⟨{4, 2, 1}, {2, 1, 0}⟩,
          ⟨{3, 2, 1}, {3, 1, 0}⟩, ⟨{4, 3, 2, 1}, {3, 2, 1, 0}⟩] : List LusztigSymbol),
          c = ⟦Λ⟧ ∨ c = ⟦Λ.transpose⟧} ∪
        {(⟦⟨{2}, {2}⟩⟧ : LusztigSymbolClass), (⟦⟨{2, 1}, {2, 1}⟩⟧ : LusztigSymbolClass)} := by
  ext c
  rw [mem_phi_iff_exists_of_list phi_four_zero_eq_list]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨Λ, hΛ, rfl⟩
    rcases List.mem_map.mp hΛ with ⟨p, hp, rfl⟩
    simp only [phiFourZeroAllPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [LusztigSymbol.transpose_def]
  · rintro (⟨Λ, hΛ, rfl | rfl⟩ | rfl | rfl)
    · refine ⟨Λ, ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hΛ
      rcases hΛ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · refine ⟨Λ.transpose, ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hΛ
      rcases hΛ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · exact ⟨⟨{2}, {2}⟩, by decide, rfl⟩
    · exact ⟨⟨{2, 1}, {2, 1}⟩, by decide, rfl⟩

/-- Explicit description of $\Phi_{4,2}$. -/
theorem phi_four_two_eq :
    LusztigSymbolClass.phi 4 2 =
      {c : LusztigSymbolClass |
        ∃ Λ ∈ ([⟨{4, 0}, ∅⟩, ⟨{3, 1}, ∅⟩, ⟨{3, 2, 1}, {0}⟩, ⟨{4, 1, 0}, {1}⟩,
          ⟨{3, 2, 0}, {1}⟩, ⟨{3, 1, 0}, {2}⟩, ⟨{2, 1, 0}, {3}⟩, ⟨{4, 2, 1, 0}, {2, 1}⟩,
          ⟨{3, 2, 1, 0}, {3, 1}⟩, ⟨{4, 3, 2, 1, 0}, {3, 2, 1}⟩] : List LusztigSymbol),
          c = ⟦Λ⟧} := by
  have hlist :
      LusztigSymbolClass.phi 4 2 =
        ((phiFourTwoList.map (fun Λ : LusztigSymbol ↦ (⟦Λ⟧ : LusztigSymbolClass))).toFinset :
          Set LusztigSymbolClass) := by
    refine phi_eq_toFinset_of_list (by decide) (fun Λ hΛ ↦ ?_) (fun Λ hΛ ↦ ?_) ?_
    · revert Λ hΛ; decide
    · revert Λ hΛ; decide
    · rw [show phiFourTwoList.length = 10 by decide, card_phi_four_two_aux]
  ext c
  rw [mem_phi_iff_exists_of_list hlist]
  simp only [phiFourTwoList, Set.mem_ofPred_eq]
  exact ⟨fun ⟨Λ, hΛ, heq⟩ ↦ ⟨Λ, hΛ, heq.symm⟩, fun ⟨Λ, hΛ, heq⟩ ↦ ⟨Λ, hΛ, heq.symm⟩⟩

/-- Explicit description of $\Phi_{4,-2}$ as the transposes of the $10$ symbols in $\Phi_{4,2}$. -/
theorem phi_four_neg_two_eq :
    LusztigSymbolClass.phi 4 (-2) =
      {c : LusztigSymbolClass |
        ∃ Λ ∈ ([⟨{4, 0}, ∅⟩, ⟨{3, 1}, ∅⟩, ⟨{3, 2, 1}, {0}⟩, ⟨{4, 1, 0}, {1}⟩,
          ⟨{3, 2, 0}, {1}⟩, ⟨{3, 1, 0}, {2}⟩, ⟨{2, 1, 0}, {3}⟩, ⟨{4, 2, 1, 0}, {2, 1}⟩,
          ⟨{3, 2, 1, 0}, {3, 1}⟩, ⟨{4, 3, 2, 1, 0}, {3, 2, 1}⟩] : List LusztigSymbol),
          c = ⟦Λ.transpose⟧} := by
  rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, LusztigSymbolClass.phi_neg_eq_image_transpose,
    phi_four_two_eq]
  ext c
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, ⟨Λ, hΛ, hx⟩, hc⟩ ↦ ⟨Λ, hΛ, ?_⟩, fun ⟨Λ, hΛ, hc⟩ ↦ ⟨⟦Λ⟧, ⟨Λ, hΛ, rfl⟩, ?_⟩⟩
  · rw [← hc, hx, LusztigSymbolClass.transpose_mk]
  · rw [hc, LusztigSymbolClass.transpose_mk]

/-- Explicit description of $\Phi_{4,4} = \{[\binom{3,2,1,0}{\emptyset}]\}$. -/
theorem phi_four_four_eq :
    LusztigSymbolClass.phi 4 4 = {(⟦⟨{3, 2, 1, 0}, ∅⟩⟧ : LusztigSymbolClass)} := by
  have hcard : Fintype.card ↥(LusztigSymbolClass.phi 4 4) = 1 := by
    have h := card_phi_two_mul_eq_bipartitionCountInt 4 2
    rw [show (2 * (2 : ℤ)) = 4 by norm_num,
      show ((4 : ℕ) : ℤ) - 2 ^ 2 = ((0 : ℕ) : ℤ) by norm_num,
      bipartitionCountInt_natCast, bipartitionCount_zero] at h
    exact h
  have hfin :
      LusztigSymbolClass.phi 4 4 =
        (({(⟦⟨{3, 2, 1, 0}, ∅⟩⟧ : LusztigSymbolClass)} : Finset LusztigSymbolClass) :
          Set LusztigSymbolClass) := by
    refine eq_phi_of_finset_card _ (fun c hc ↦ ?_) ?_
    · rw [Finset.mem_singleton] at hc
      subst hc
      rw [LusztigSymbolClass.mem_phi_iff, LusztigSymbolClass.rank_mk,
        LusztigSymbolClass.defect_mk]
      decide
    · rw [Finset.card_singleton, hcard]
  simpa using hfin

/-- Explicit description of $\Phi_{4,-4} = \{[\binom{\emptyset}{3,2,1,0}]\}$. -/
theorem phi_four_neg_four_eq :
    LusztigSymbolClass.phi 4 (-4) = {(⟦⟨∅, {3, 2, 1, 0}⟩⟧ : LusztigSymbolClass)} := by
  rw [show (-4 : ℤ) = -(4 : ℤ) by norm_num, LusztigSymbolClass.phi_neg_eq_image_transpose,
    phi_four_four_eq, Set.image_singleton, LusztigSymbolClass.transpose_mk]
  rfl

/-- Transposition symmetry $\Phi_{4,-d} = (\Phi_{4,d})^{\mathrm{t}}$. -/
theorem phi_four_neg_eq_image_transpose (d : ℤ) :
    LusztigSymbolClass.phi 4 (-d) = LusztigSymbolClass.transpose '' LusztigSymbolClass.phi 4 d :=
  LusztigSymbolClass.phi_neg_eq_image_transpose 4 d

/-- For even $d$ with $|d| > 4$, $\Phi_{4,d}$ is empty. -/
theorem phi_four_eq_empty_of_even_of_four_lt {d : ℤ} (hd : Even d) (hlt : 4 < d.natAbs) :
    LusztigSymbolClass.phi 4 d = ∅ := by
  apply LusztigSymbolClass.phi_eq_empty_of_lt
  rcases hd with ⟨k, rfl⟩
  rw [show k + k = 2 * k by ring, defectShift_two_mul]
  have hk : 3 ≤ k.natAbs := by omega
  nlinarith

private lemma defect_natAbs_le_four_of_mem_rank_four {c : LusztigSymbolClass}
    (hr : c.rank = 4) (hev : Even c.defect) : c.defect.natAbs ≤ 4 := by
  by_contra! hgt
  have hmem : c ∈ LusztigSymbolClass.phi 4 c.defect := ⟨hr, rfl⟩
  rw [phi_four_eq_empty_of_even_of_four_lt hev hgt] at hmem
  exact hmem

/-- Decomposition $\Phi_4^+ = \Phi_{4,0} \cup \Phi_{4,4} \cup \Phi_{4,-4}$. -/
theorem phiPlus_four_eq :
    LusztigSymbolClass.phiPlus 4 =
      LusztigSymbolClass.phi 4 0 ∪ LusztigSymbolClass.phi 4 4 ∪ LusztigSymbolClass.phi 4 (-4) := by
  ext c
  simp only [LusztigSymbolClass.mem_phiPlus_iff, Set.mem_union, LusztigSymbolClass.mem_phi_iff]
  constructor
  · rintro ⟨hr, hmod⟩
    have h4 : c.defect % 4 = 0 := by simpa [Int.ModEq] using hmod
    have hbd := defect_natAbs_le_four_of_mem_rank_four hr ⟨c.defect / 2, by omega⟩
    have hcases : c.defect = 0 ∨ c.defect = 4 ∨ c.defect = -4 := by omega
    rcases hcases with hd | hd | hd
    · exact Or.inl (Or.inl ⟨hr, hd⟩)
    · exact Or.inl (Or.inr ⟨hr, hd⟩)
    · exact Or.inr ⟨hr, hd⟩
  · rintro ((⟨hr, hd⟩ | ⟨hr, hd⟩) | ⟨hr, hd⟩) <;> exact ⟨hr, by rw [hd]; first | done | decide⟩

/-- Decomposition $\Phi_4^- = \Phi_{4,2} \cup \Phi_{4,-2}$. -/
theorem phiMinus_four_eq :
    LusztigSymbolClass.phiMinus 4 =
      LusztigSymbolClass.phi 4 2 ∪ LusztigSymbolClass.phi 4 (-2) := by
  ext c
  simp only [LusztigSymbolClass.mem_phiMinus_iff, Set.mem_union, LusztigSymbolClass.mem_phi_iff]
  constructor
  · rintro ⟨hr, hmod⟩
    have h4 : c.defect % 4 = 2 := by simpa [Int.ModEq] using hmod
    have hbd := defect_natAbs_le_four_of_mem_rank_four hr ⟨c.defect / 2, by omega⟩
    have hcases : c.defect = 2 ∨ c.defect = -2 := by omega
    rcases hcases with hd | hd
    · exact Or.inl ⟨hr, hd⟩
    · exact Or.inr ⟨hr, hd⟩
  · rintro (⟨hr, hd⟩ | ⟨hr, hd⟩) <;> exact ⟨hr, by rw [hd]; first | done | decide⟩

/-- $|\Phi_{4,0}| = 20$. -/
theorem card_phi_four_zero : Fintype.card ↥(LusztigSymbolClass.phi 4 0) = 20 :=
  card_phi_four_zero_aux

/-- $|\Phi_{4,0}| = p_2(4)$. -/
theorem card_phi_four_zero_eq_bipartitionCount :
    Fintype.card ↥(LusztigSymbolClass.phi 4 0) = bipartitionCount 4 := by
  rw [card_phi_four_zero, bipartitionCount_four]

/-- $|\Phi_{4,2}| = 10$. -/
theorem card_phi_four_two : Fintype.card ↥(LusztigSymbolClass.phi 4 2) = 10 :=
  card_phi_four_two_aux

/-- $|\Phi_{4,2}| = p_2(3)$. -/
theorem card_phi_four_two_eq_bipartitionCount :
    Fintype.card ↥(LusztigSymbolClass.phi 4 2) = bipartitionCount 3 := by
  rw [card_phi_four_two, bipartitionCount_three]

/-- $|\Phi_{4,-2}| = 10$. -/
theorem card_phi_four_neg_two : Fintype.card ↥(LusztigSymbolClass.phi 4 (-2)) = 10 := by
  have h := card_phi_two_mul_eq_bipartitionCountInt 4 (-1)
  rw [show (2 * (-1 : ℤ)) = -2 by norm_num,
    show ((4 : ℕ) : ℤ) - (-1 : ℤ) ^ 2 = ((3 : ℕ) : ℤ) by norm_num,
    bipartitionCountInt_natCast, bipartitionCount_three] at h
  exact h

/-- $|\Phi_{4,-2}| = p_2(3)$. -/
theorem card_phi_four_neg_two_eq_bipartitionCount :
    Fintype.card ↥(LusztigSymbolClass.phi 4 (-2)) = bipartitionCount 3 := by
  rw [card_phi_four_neg_two, bipartitionCount_three]

/-- $|\Phi_{4,4}| = 1$. -/
theorem card_phi_four_four : Fintype.card ↥(LusztigSymbolClass.phi 4 4) = 1 := by
  rw [Fintype.card_congr (setCastEquiv phi_four_four_eq), Fintype.card_unique]

/-- $|\Phi_{4,4}| = p_2(0)$. -/
theorem card_phi_four_four_eq_bipartitionCount :
    Fintype.card ↥(LusztigSymbolClass.phi 4 4) = bipartitionCount 0 := by
  rw [card_phi_four_four, bipartitionCount_zero]

/-- $|\Phi_{4,-4}| = 1$. -/
theorem card_phi_four_neg_four : Fintype.card ↥(LusztigSymbolClass.phi 4 (-4)) = 1 := by
  rw [Fintype.card_congr (setCastEquiv phi_four_neg_four_eq), Fintype.card_unique]

/-- $|\Phi_{4,-4}| = p_2(0)$. -/
theorem card_phi_four_neg_four_eq_bipartitionCount :
    Fintype.card ↥(LusztigSymbolClass.phi 4 (-4)) = bipartitionCount 0 := by
  rw [card_phi_four_neg_four, bipartitionCount_zero]

/-- $|\Phi_4^+| = 22$. -/
theorem card_phiPlus_four : Fintype.card ↥(LusztigSymbolClass.phiPlus 4) = 22 := by
  classical
  rw [Fintype.card_congr (setCastEquiv phiPlus_four_eq)]
  have hd1 : Disjoint (LusztigSymbolClass.phi 4 0) (LusztigSymbolClass.phi 4 4) :=
    LusztigSymbolClass.pairwiseDisjoint_phi 4 (Set.mem_univ _) (Set.mem_univ _) (by decide)
  have hd2 : Disjoint (LusztigSymbolClass.phi 4 0 ∪ LusztigSymbolClass.phi 4 4)
      (LusztigSymbolClass.phi 4 (-4)) := by
    rw [Set.disjoint_union_left]
    exact ⟨LusztigSymbolClass.pairwiseDisjoint_phi 4 (Set.mem_univ _) (Set.mem_univ _) (by decide),
      LusztigSymbolClass.pairwiseDisjoint_phi 4 (Set.mem_univ _) (Set.mem_univ _) (by decide)⟩
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_phi_four_zero,
    card_phi_four_four, card_phi_four_neg_four]

/-- $|\Phi_4^-| = 20$. -/
theorem card_phiMinus_four : Fintype.card ↥(LusztigSymbolClass.phiMinus 4) = 20 := by
  classical
  rw [Fintype.card_congr (setCastEquiv phiMinus_four_eq)]
  have hd : Disjoint (LusztigSymbolClass.phi 4 2) (LusztigSymbolClass.phi 4 (-2)) :=
    LusztigSymbolClass.pairwiseDisjoint_phi 4 (Set.mem_univ _) (Set.mem_univ _) (by decide)
  rw [card_union_of_disjoint hd, card_phi_four_two, card_phi_four_neg_two]

/-- $|\Phi_4^+| - |\Phi_4^-| = 2$. -/
theorem card_phiPlus_four_sub_card_phiMinus_four :
    (Fintype.card ↥(LusztigSymbolClass.phiPlus 4) : ℤ) -
      Fintype.card ↥(LusztigSymbolClass.phiMinus 4) = 2 := by
  rw [card_phiPlus_four, card_phiMinus_four]
  norm_num

/-- $|\Phi_4^+| - |\Phi_4^-| = p(2)$. -/
theorem card_phiPlus_four_sub_card_phiMinus_four_eq_partitionCount :
    (Fintype.card ↥(LusztigSymbolClass.phiPlus 4) : ℤ) -
      Fintype.card ↥(LusztigSymbolClass.phiMinus 4) = partitionCount 2 := by
  rw [card_phiPlus_four_sub_card_phiMinus_four, partitionCount_two]
  rfl

/-! ### First $n = 4$ Table: Special Symbols in $\Phi_{4,0}$ -/

private def phiFourZeroSpecialPairs : List (List ℕ × List ℕ) :=
  [([3, 1], [2, 0]), ([4], [0]), ([3], [1]), ([4, 1], [1, 0]), ([4, 2, 1], [2, 1, 0]),
    ([3, 2, 1], [3, 1, 0]), ([4, 3, 2, 1], [3, 2, 1, 0]), ([2], [2]), ([2, 1], [2, 1])]

private lemma isSpecialSymbol_of_pair {p : List ℕ × List ℕ} (hp : p ∈ phiFourZeroSpecialPairs) :
    IsSpecialSymbol ⟨p.1.toFinset, p.2.toFinset⟩ := by
  have hdec : ∀ q ∈ phiFourZeroSpecialPairs,
      q.1.Pairwise (· > ·) ∧ q.2.Pairwise (· > ·) ∧ q.1.length = q.2.length ∧
        (∀ i : Fin q.1.length, ∀ _ : i.1 < q.2.length, q.2[i.1] ≤ q.1[i.1]) ∧
        (∀ i : Fin q.1.length, ∀ hi₁ : i.1 + 1 < q.1.length, ∀ _ : i.1 < q.2.length,
          q.1[i.1 + 1] ≤ q.2[i.1]) := by
    decide
  rcases hdec p hp with ⟨ha, hb, hcond⟩
  exact (isSpecialSymbol_iff_lists ha hb).mpr hcond

private lemma mem_specialPairs_of_isSpecialSymbol {p : List ℕ × List ℕ}
    (hp : p ∈ phiFourZeroAllPairs) (hsp : IsSpecialSymbol ⟨p.1.toFinset, p.2.toFinset⟩) :
    p ∈ phiFourZeroSpecialPairs := by
  have hdec : ∀ q ∈ phiFourZeroAllPairs,
      q.1.Pairwise (· > ·) ∧ q.2.Pairwise (· > ·) ∧
        ((q.1.length = q.2.length ∧
          (∀ i : Fin q.1.length, ∀ _ : i.1 < q.2.length, q.2[i.1] ≤ q.1[i.1]) ∧
          (∀ i : Fin q.1.length, ∀ hi₁ : i.1 + 1 < q.1.length, ∀ _ : i.1 < q.2.length,
            q.1[i.1 + 1] ≤ q.2[i.1])) → q ∈ phiFourZeroSpecialPairs) := by
    decide
  rcases hdec p hp with ⟨ha, hb, himp⟩
  exact himp ((isSpecialSymbol_iff_lists ha hb).mp hsp)

/-- Exact list of the $9$ special similarity classes in $\Phi_{4,0}$. -/
theorem specialClasses_phi_four_zero_eq :
    {c ∈ LusztigSymbolClass.phi 4 0 | IsSpecialClass c} =
      {c : LusztigSymbolClass |
        ∃ Λ ∈ ([⟨{3, 1}, {2, 0}⟩, ⟨{4}, {0}⟩, ⟨{3}, {1}⟩, ⟨{4, 1}, {1, 0}⟩,
          ⟨{4, 2, 1}, {2, 1, 0}⟩, ⟨{3, 2, 1}, {3, 1, 0}⟩, ⟨{4, 3, 2, 1}, {3, 2, 1, 0}⟩,
          ⟨{2}, {2}⟩, ⟨{2, 1}, {2, 1}⟩] : List LusztigSymbol),
          c = ⟦Λ⟧} := by
  ext c
  simp only [Set.mem_ofPred_eq]
  rw [mem_phi_iff_exists_of_list phi_four_zero_eq_list]
  constructor
  · rintro ⟨⟨Λ, hΛ, rfl⟩, hsp⟩
    rw [isSpecialClass_mk] at hsp
    rcases List.mem_map.mp hΛ with ⟨p, hp, rfl⟩
    have hp' := mem_specialPairs_of_isSpecialSymbol hp hsp
    simp only [phiFourZeroSpecialPairs, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨_, by simp, rfl⟩
  · rintro ⟨Λ, hΛ, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΛ
    rcases hΛ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨⟨_, by decide, rfl⟩, (isSpecialClass_mk _).mpr ?_⟩
      first
        | simpa using isSpecialSymbol_of_pair (p := ([3, 1], [2, 0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([4], [0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([3], [1])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([4, 1], [1, 0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([4, 2, 1], [2, 1, 0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([3, 2, 1], [3, 1, 0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([4, 3, 2, 1], [3, 2, 1, 0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([2], [2])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([2, 1], [2, 1])) (by decide)

private lemma singles_eq_of_bdd {Z W : LusztigSymbol} (N : ℕ)
    (h : Z.fst ⊆ Finset.range N ∧ Z.snd ⊆ Finset.range N ∧
      W.fst ⊆ Finset.range N ∧ W.snd ⊆ Finset.range N ∧
      ∀ x ∈ Finset.range N,
        ((x ∈ Z.fst ∧ x ∉ Z.snd) ↔ x ∈ W.fst) ∧
        ((x ∈ Z.snd ∧ x ∉ Z.fst) ↔ x ∈ W.snd)) :
    singles Z = W := by
  rw [LusztigSymbol.ext_iff, singles_fst, singles_snd]
  refine ⟨Finset.ext fun x ↦ ?_, Finset.ext fun x ↦ ?_⟩ <;> rw [Finset.mem_sdiff]
  · by_cases hx : x ∈ Finset.range N
    · exact (h.2.2.2.2 x hx).1
    · exact ⟨fun hx1 ↦ absurd (h.1 hx1.1) hx, fun hxW ↦ absurd (h.2.2.1 hxW) hx⟩
  · by_cases hx : x ∈ Finset.range N
    · exact (h.2.2.2.2 x hx).2
    · exact ⟨fun hx1 ↦ absurd (h.2.1 hx1.1) hx, fun hxW ↦ absurd (h.2.2.2.1 hxW) hx⟩

private lemma subset_and_swapSubsymbol_of_bdd {Z M W : LusztigSymbol} (N : ℕ)
    (h : M.fst ⊆ Z.fst ∧ M.snd ⊆ Z.snd ∧
      Z.fst ⊆ Finset.range N ∧ Z.snd ⊆ Finset.range N ∧
      W.fst ⊆ Finset.range N ∧ W.snd ⊆ Finset.range N ∧
      ∀ x ∈ Finset.range N,
        (((x ∈ Z.fst ∧ x ∉ M.fst) ∨ x ∈ M.snd) ↔ x ∈ W.fst) ∧
        (((x ∈ Z.snd ∧ x ∉ M.snd) ∨ x ∈ M.fst) ↔ x ∈ W.snd)) :
    M ⊆ Z ∧ swapSubsymbol Z M = W := by
  refine ⟨LusztigSymbol.subset_iff.mpr ⟨h.1, h.2.1⟩, ?_⟩
  rw [LusztigSymbol.ext_iff, swapSubsymbol_fst, swapSubsymbol_snd]
  refine ⟨Finset.ext fun x ↦ ?_, Finset.ext fun x ↦ ?_⟩ <;>
    rw [Finset.mem_union, Finset.mem_sdiff]
  · by_cases hx : x ∈ Finset.range N
    · exact (h.2.2.2.2.2.2 x hx).1
    · refine ⟨fun hmem ↦ ?_, fun hxW ↦ absurd (h.2.2.2.2.1 hxW) hx⟩
      rcases hmem with hx1 | hx2
      · exact absurd (h.2.2.1 hx1.1) hx
      · exact absurd (h.2.2.2.1 (h.2.1 hx2)) hx
  · by_cases hx : x ∈ Finset.range N
    · exact (h.2.2.2.2.2.2 x hx).2
    · refine ⟨fun hmem ↦ ?_, fun hxW ↦ absurd (h.2.2.2.2.2.1 hxW) hx⟩
      rcases hmem with hx1 | hx2
      · exact absurd (h.2.2.2.1 hx1.1) hx
      · exact absurd (h.2.2.1 (h.1 hx2)) hx

private lemma symbolTable_row_ok (Z W : LusztigSymbol) (d N : ℕ)
    (hsp : IsSpecialSymbol Z)
    (hphi : (⟦Z⟧ : LusztigSymbolClass) ∈ LusztigSymbolClass.phi 4 0)
    (hZI : singles Z = W) (hdeg : W.fst.card = d) (hcard : 2 ^ (2 * d) = N) :
    IsSpecialSymbol Z ∧ (⟦Z⟧ : LusztigSymbolClass) ∈ LusztigSymbolClass.phi 4 0 ∧
      singles Z = W ∧ symbolDegree Z = d ∧
      Fintype.card ↥(symbolFamily (⟦Z⟧ : LusztigSymbolClass)) = N := by
  have hd : symbolDegree Z = d := by rw [symbolDegree_def, hZI, hdeg]
  refine ⟨hsp, hphi, hZI, hd, ?_⟩
  rw [LusztigSymbolClass.mem_phi_iff] at hphi
  rw [card_symbolFamily (by rw [LusztigSymbolClass.defect_mk]; exact hphi.2),
    symbolClassDegree_mk, hd, hcard]

/-- Table data for the $9$ special symbols in $\Phi_{4,0}$, recording for each $Z$ its singles
subsymbol $Z_{\mathrm{I}}$, degree $\deg(Z)$, and family size $|\Phi_Z| = 2^{2\deg(Z)}$. -/
theorem specialSymbols_phi_four_zero_table :
    ∀ row ∈ ([
      (⟨{3, 1}, {2, 0}⟩, ⟨{3, 1}, {2, 0}⟩, 2, 16),
      (⟨{4}, {0}⟩, ⟨{4}, {0}⟩, 1, 4),
      (⟨{3}, {1}⟩, ⟨{3}, {1}⟩, 1, 4),
      (⟨{4, 1}, {1, 0}⟩, ⟨{4}, {0}⟩, 1, 4),
      (⟨{4, 2, 1}, {2, 1, 0}⟩, ⟨{4}, {0}⟩, 1, 4),
      (⟨{3, 2, 1}, {3, 1, 0}⟩, ⟨{2}, {0}⟩, 1, 4),
      (⟨{4, 3, 2, 1}, {3, 2, 1, 0}⟩, ⟨{4}, {0}⟩, 1, 4),
      (⟨{2}, {2}⟩, ∅, 0, 1),
      (⟨{2, 1}, {2, 1}⟩, ∅, 0, 1)
    ] : List (LusztigSymbol × LusztigSymbol × ℕ × ℕ)),
      IsSpecialSymbol row.1 ∧ (⟦row.1⟧ : LusztigSymbolClass) ∈ LusztigSymbolClass.phi 4 0 ∧
        singles row.1 = row.2.1 ∧ symbolDegree row.1 = row.2.2.1 ∧
          Fintype.card ↥(symbolFamily (⟦row.1⟧ : LusztigSymbolClass)) = row.2.2.2 := by
  intro row hrow
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine symbolTable_row_ok _ _ _ _ ?_ ?_ (singles_eq_of_bdd 5 (by decide))
      (by decide) (by decide)
    · first
        | simpa using isSpecialSymbol_of_pair (p := ([3, 1], [2, 0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([4], [0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([3], [1])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([4, 1], [1, 0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([4, 2, 1], [2, 1, 0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([3, 2, 1], [3, 1, 0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([4, 3, 2, 1], [3, 2, 1, 0])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([2], [2])) (by decide)
        | simpa using isSpecialSymbol_of_pair (p := ([2, 1], [2, 1])) (by decide)
    · rw [LusztigSymbolClass.mem_phi_iff, LusztigSymbolClass.rank_mk,
        LusztigSymbolClass.defect_mk]
      decide

/-! ### Second $n = 4$ Table: The $16$-Element Family $\Phi_{\binom{3,1}{2,0}}$ -/

private def swapPairsThreeOneTwoZeroList : List (LusztigSymbol × LusztigSymbol) :=
  [(∅, ⟨{3, 1}, {2, 0}⟩), (⟨{3}, ∅⟩, ⟨{1}, {3, 2, 0}⟩), (⟨{1}, ∅⟩, ⟨{3}, {2, 1, 0}⟩),
   (⟨∅, {2}⟩, ⟨{3, 2, 1}, {0}⟩), (⟨∅, {0}⟩, ⟨{3, 1, 0}, {2}⟩), (⟨{3, 1}, ∅⟩, ⟨∅, {3, 2, 1, 0}⟩),
   (⟨∅, {2, 0}⟩, ⟨{3, 2, 1, 0}, ∅⟩), (⟨{3}, {2}⟩, ⟨{2, 1}, {3, 0}⟩),
   (⟨{1}, {0}⟩, ⟨{3, 0}, {2, 1}⟩), (⟨{3}, {0}⟩, ⟨{1, 0}, {3, 2}⟩), (⟨{1}, {2}⟩, ⟨{3, 2}, {1, 0}⟩),
   (⟨{3, 1}, {2}⟩, ⟨{2}, {3, 1, 0}⟩), (⟨{3, 1}, {0}⟩, ⟨{0}, {3, 2, 1}⟩),
   (⟨{3}, {2, 0}⟩, ⟨{2, 1, 0}, {3}⟩), (⟨{1}, {2, 0}⟩, ⟨{3, 2, 0}, {1}⟩),
   (⟨{3, 1}, {2, 0}⟩, ⟨{2, 0}, {3, 1}⟩)]

/-- Membership of $[\binom{3,1}{2,0}]$ in $\Phi_{4,0}$. -/
theorem threeOneTwoZero_mem_phi_four_zero :
    (⟦⟨{3, 1}, {2, 0}⟩⟧ : LusztigSymbolClass) ∈ LusztigSymbolClass.phi 4 0 := by
  rw [LusztigSymbolClass.mem_phi_iff, LusztigSymbolClass.rank_mk, LusztigSymbolClass.defect_mk]
  decide

/-- The symbol $\binom{3,1}{2,0}$ is special. -/
theorem isSpecialSymbol_threeOneTwoZero : IsSpecialSymbol ⟨{3, 1}, {2, 0}⟩ := by
  simpa using isSpecialSymbol_of_pair (p := ([3, 1], [2, 0])) (by decide)

/-- The singles subsymbol of $\binom{3,1}{2,0}$ is $\binom{3,1}{2,0}$ itself. -/
theorem singles_threeOneTwoZero : singles ⟨{3, 1}, {2, 0}⟩ = ⟨{3, 1}, {2, 0}⟩ :=
  singles_eq_of_bdd 5 (by decide)

/-- The degree of $\binom{3,1}{2,0}$ is $2$. -/
theorem symbolDegree_threeOneTwoZero : symbolDegree ⟨{3, 1}, {2, 0}⟩ = 2 := by
  rw [symbolDegree_def, singles_threeOneTwoZero]
  decide

/-- The family $\Phi_{\binom{3,1}{2,0}}$ has cardinality $16$. -/
theorem card_symbolFamily_threeOneTwoZero :
    Fintype.card ↥(symbolFamily (⟦⟨{3, 1}, {2, 0}⟩⟧ : LusztigSymbolClass)) = 16 := by
  rw [card_symbolFamily (by rw [LusztigSymbolClass.defect_mk]; decide),
    symbolClassDegree_mk, symbolDegree_threeOneTwoZero]
  norm_num

/-- Verification of all $16$ pairs $(M, \Lambda_M)$ for $Z = \binom{3,1}{2,0}$. -/
theorem forall_swapSubsymbol_threeOneTwoZero_pairs :
    ∀ p ∈ ([(∅, ⟨{3, 1}, {2, 0}⟩),
      (⟨{3}, ∅⟩, ⟨{1}, {3, 2, 0}⟩),
      (⟨{1}, ∅⟩, ⟨{3}, {2, 1, 0}⟩),
      (⟨∅, {2}⟩, ⟨{3, 2, 1}, {0}⟩),
      (⟨∅, {0}⟩, ⟨{3, 1, 0}, {2}⟩),
      (⟨{3, 1}, ∅⟩, ⟨∅, {3, 2, 1, 0}⟩),
      (⟨∅, {2, 0}⟩, ⟨{3, 2, 1, 0}, ∅⟩),
      (⟨{3}, {2}⟩, ⟨{2, 1}, {3, 0}⟩),
      (⟨{1}, {0}⟩, ⟨{3, 0}, {2, 1}⟩),
      (⟨{3}, {0}⟩, ⟨{1, 0}, {3, 2}⟩),
      (⟨{1}, {2}⟩, ⟨{3, 2}, {1, 0}⟩),
      (⟨{3, 1}, {2}⟩, ⟨{2}, {3, 1, 0}⟩),
      (⟨{3, 1}, {0}⟩, ⟨{0}, {3, 2, 1}⟩),
      (⟨{3}, {2, 0}⟩, ⟨{2, 1, 0}, {3}⟩),
      (⟨{1}, {2, 0}⟩, ⟨{3, 2, 0}, {1}⟩),
      (⟨{3, 1}, {2, 0}⟩, ⟨{2, 0}, {3, 1}⟩)] : List (LusztigSymbol × LusztigSymbol)),
      p.1 ⊆ singles ⟨{3, 1}, {2, 0}⟩ ∧ swapSubsymbol ⟨{3, 1}, {2, 0}⟩ p.1 = p.2 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals
    rw [singles_threeOneTwoZero]
    exact subset_and_swapSubsymbol_of_bdd 5 (by decide)

private lemma subset_pair_cases {a b : ℕ} {s : Finset ℕ} (hs : s ⊆ {a, b}) :
    s = ∅ ∨ s = {a} ∨ s = {b} ∨ s = {a, b} := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · right; right; right
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx ↦ by simpa using hs hx, fun hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
  · right; left
    ext x
    simp only [Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ ha⟩
    have hmem : x = a ∨ x = b := by simpa using hs hx
    exact hmem.elim id (fun h ↦ absurd (h ▸ hx) hb)
  · right; right; left
    ext x
    simp only [Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hb⟩
    have hmem : x = a ∨ x = b := by simpa using hs hx
    exact hmem.elim (fun h ↦ absurd (h ▸ hx) ha) id
  · left
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    rcases (by simpa using hs hx) with rfl | rfl <;> contradiction

/-- Exact enumeration of the $16$ subsymbols $M \subseteq \binom{3,1}{2,0}_{\mathrm{I}}$. -/
theorem subsymbols_singles_threeOneTwoZero_eq :
    {M : LusztigSymbol | M ⊆ singles ⟨{3, 1}, {2, 0}⟩} =
      {M : LusztigSymbol |
        M ∈ ([∅, ⟨{3}, ∅⟩, ⟨{1}, ∅⟩, ⟨∅, {2}⟩, ⟨∅, {0}⟩, ⟨{3, 1}, ∅⟩, ⟨∅, {2, 0}⟩,
          ⟨{3}, {2}⟩, ⟨{1}, {0}⟩, ⟨{3}, {0}⟩, ⟨{1}, {2}⟩, ⟨{3, 1}, {2}⟩, ⟨{3, 1}, {0}⟩,
          ⟨{3}, {2, 0}⟩, ⟨{1}, {2, 0}⟩, ⟨{3, 1}, {2, 0}⟩] : List LusztigSymbol)} := by
  ext M
  simp only [Set.mem_ofPred_eq, singles_threeOneTwoZero, LusztigSymbol.subset_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rcases subset_pair_cases h1 with h1' | h1' | h1' | h1' <;>
      rcases subset_pair_cases h2 with h2' | h2' | h2' | h2'
    all_goals
      have hM : M = ⟨M.fst, M.snd⟩ := by cases M; rfl
      rw [hM, h1', h2']
      decide
  · intro hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> decide

/-- Exact enumeration of the $16$ classes $\Lambda_M$ in $\Phi_{\binom{3,1}{2,0}}$. -/
theorem symbolFamily_threeOneTwoZero_eq :
    symbolFamily (⟦⟨{3, 1}, {2, 0}⟩⟧ : LusztigSymbolClass) =
      {c : LusztigSymbolClass |
        ∃ Λ ∈ ([⟨{3, 1}, {2, 0}⟩, ⟨{1}, {3, 2, 0}⟩, ⟨{3}, {2, 1, 0}⟩, ⟨{3, 2, 1}, {0}⟩,
          ⟨{3, 1, 0}, {2}⟩, ⟨∅, {3, 2, 1, 0}⟩, ⟨{3, 2, 1, 0}, ∅⟩, ⟨{2, 1}, {3, 0}⟩,
          ⟨{3, 0}, {2, 1}⟩, ⟨{1, 0}, {3, 2}⟩, ⟨{3, 2}, {1, 0}⟩, ⟨{2}, {3, 1, 0}⟩,
          ⟨{0}, {3, 2, 1}⟩, ⟨{2, 1, 0}, {3}⟩, ⟨{3, 2, 0}, {1}⟩,
          ⟨{2, 0}, {3, 1}⟩] : List LusztigSymbol),
          c = ⟦Λ⟧} := by
  ext c
  rw [mem_symbolFamily_mk]
  change (∃ M, M ⊆ singles ⟨{3, 1}, {2, 0}⟩ ∧ c = ⟦swapSubsymbol ⟨{3, 1}, {2, 0}⟩ M⟧) ↔
    ∃ Λ ∈ swapPairsThreeOneTwoZeroList.map Prod.snd, c = ⟦Λ⟧
  constructor
  · rintro ⟨M, hM, rfl⟩
    have hMmem : M ∈ swapPairsThreeOneTwoZeroList.map Prod.fst :=
      (Set.ext_iff.mp subsymbols_singles_threeOneTwoZero_eq M).mp hM
    rcases List.mem_map.mp hMmem with ⟨p, hp, rfl⟩
    have hswap := forall_swapSubsymbol_threeOneTwoZero_pairs p hp
    exact ⟨p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, by rw [hswap.2]⟩
  · rintro ⟨Λ, hΛ, rfl⟩
    rcases List.mem_map.mp hΛ with ⟨p, hp, rfl⟩
    have hswap := forall_swapSubsymbol_threeOneTwoZero_pairs p hp
    exact ⟨p.1, hswap.1, by rw [hswap.2]⟩

end Papers.arxiv_2406_14851
