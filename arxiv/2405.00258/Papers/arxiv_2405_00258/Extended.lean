module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Tuvi Etzion, Ron M.
   Roth, "On Nearly Perfect Covering Codes", arXiv:2405.00258, https://arxiv.org/abs/2405.00258,
   DOI: https://doi.org/10.1109/tit.2025.3528303. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00258.WeightEnumerator

/-!
# Extended Nearly Perfect 1-Covering Codes: Structure, Puncturing, and Weight Enumerator

Formalizes the core theory and weight enumerator of Extended NP1CCs (`ENP1CC`s) from Section VI
(`\label{sec:equiv}`, lines 1804–1893 and 1999–2053) of Boruchovsky, Etzion, and Roth,
*On Nearly Perfect Covering Codes* (`main.tex`), under standard
Lean axioms:

1. **ENP1CCs, distance-`2` partners, and puncturing** (`lines 1816–1893`):
   `IsENP1CC`, `IsExtendedPartner`, `lem_part_d_eq_2`,
   `cor_enp1cc_pair_partition` (unlabelled Corollary, lines 1837–1840),
   `isNP1CC_punctureCodeAt_of_isENP1CC` (unlabelled Corollary, lines 1845–1847),
   `lem_punctABC`, and `cor_no_Punct_AB`.
2. **Unique weight enumerator and distance invariance** (`lines 1999–2053`):
   `thm_weightenumerator_ENP1CC`,
   `isDistanceInvariant_of_isENP1CC`, and `translateCode_weightDistribution_eq_of_isENP1CC`.
-/

public section

namespace Papers.arxiv_2405_00258

open InformationTheory TauCeti Finset Function Set Polynomial

section Helpers

private lemma z2_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma z2_cancel {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by rw [Pi.add_apply, Pi.add_apply, ← add_assoc, z2_self, zero_add]

private lemma hdist_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm]; congr 1; ext i; simp [Pi.add_apply, Pi.neg_apply]

private lemma even_hnorm_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    Even (hammingNorm (x + y)) ↔ (Even (hammingNorm x) ↔ Even (hammingNorm y)) := by
  have := hammingNorm_add_add_two_mul_card_support_inter x y; simp only [Nat.even_iff] at *; omega

private lemma even_hdist {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    Even (hammingDist x y) ↔ (Even (hammingNorm x) ↔ Even (hammingNorm y)) := by
  rw [hdist_add, even_hnorm_add]

private def optionComplNone {κ : Type*} : ({(none : Option κ)}ᶜ : Set (Option κ)) ≃ κ where
  toFun j := Option.get j.1 (Option.isSome_iff_ne_none.mpr j.2)
  invFun a := ⟨some a, by simp⟩
  left_inv j := by
    ext; cases hj : j.1 with
    | none => exact False.elim (j.2 hj)
    | some a => simp [hj]
  right_inv _ := rfl

private lemma punctureCodeAt_none_binaryParityExtension {κ : Type*} [Fintype κ]
    (C : Set (κ → ZMod 2)) :
    punctureCodeAt (none : Option κ) (binaryParityExtension C) =
      (fun x : κ → ZMod 2 ↦ x ∘ (optionComplNone (κ := κ))) '' C := by
  ext y; simp only [mem_punctureCodeAt, mem_binaryParityExtension, Set.mem_image]
  refine ⟨fun ⟨z, ⟨hzC, _⟩, h⟩ ↦ ⟨z ∘ some, hzC, h ▸ funext fun j ↦ ?_⟩,
    fun ⟨x, hxC, h⟩ ↦ ⟨binaryParityExtend x, ⟨by simpa [Function.comp_def] using hxC,
      sum_binaryParityExtend x⟩, h ▸ funext fun j ↦ ?_⟩⟩ <;>
    · cases hj : j.1 with
      | none => exact False.elim (j.2 hj)
      | some a => simp [optionComplNone, punctureWordAt_apply, hj]

private lemma punctureCodeAt_translateCode {ι : Type*} (i : ι) (e : ι → ZMod 2)
    (C : Set (ι → ZMod 2)) :
    punctureCodeAt i (translateCode e C) =
      translateCode (punctureWordAt i e) (punctureCodeAt i C) := by
  ext y; simp only [mem_punctureCodeAt, mem_translateCode]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ ⟨e + x, hx, ?_⟩, fun ⟨x, hx, hy⟩ ↦ ⟨e + x, by
    simpa [z2_cancel] using hx, ?_⟩⟩
  · rw [← hy, ← punctureWordAt_add]
  · rw [punctureWordAt_add, hy, z2_cancel]

private lemma punctureCodeAt_comp_equiv {ι κ : Type*} (e : κ ≃ ι) (k : κ)
    (C : Set (ι → ZMod 2)) :
    punctureCodeAt k ((fun x : ι → ZMod 2 ↦ x ∘ e) '' C) =
      (fun y : ({e k}ᶜ : Set ι) → ZMod 2 ↦
        y ∘ (Equiv.subtypeEquiv e fun a ↦ by simp [e.apply_eq_iff_eq])) ''
        punctureCodeAt (e k) C := by
  ext z; simp only [mem_punctureCodeAt, Set.mem_image]
  refine ⟨fun ⟨w, ⟨x, hx, hxw⟩, hz⟩ ↦ ⟨punctureWordAt (e k) x, ⟨x, hx, rfl⟩,
    hz ▸ hxw ▸ funext fun j ↦ rfl⟩,
    fun ⟨w, ⟨x, hx, hxw⟩, hz⟩ ↦ ⟨x ∘ e, ⟨x, hx, rfl⟩, hz ▸ hxw ▸ funext fun j ↦ rfl⟩⟩

private lemma card_compl_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Fintype.card ({i}ᶜ : Set ι) = Fintype.card ι - 1 := by
  rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_singleton]

end Helpers

/-! ### 1. ENP1CC definition, partner pairs at distance `2`, and puncturing (`lines 1816–1893`) -/

section ENP1CCCore

variable {ι : Type*} [Fintype ι]

/-- A binary code `C* ⊆ ι → ZMod 2` is an *extended nearly perfect 1-covering code* (`ENP1CC`)
if all its codewords have even Hamming weight and puncturing at some coordinate yields an NP1CC. -/
@[expose] def IsENP1CC (Cstar : Set (ι → ZMod 2)) : Prop :=
  (∀ c ∈ Cstar, Even (hammingNorm c)) ∧
    let _ := Classical.decEq ι
    ∃ i : ι, IsNP1CC (punctureCodeAt i Cstar)

theorem isENP1CC_def (Cstar : Set (ι → ZMod 2)) :
    IsENP1CC Cstar = ((∀ c ∈ Cstar, Even (hammingNorm c)) ∧
      let _ := Classical.decEq ι
      ∃ i : ι, IsNP1CC (punctureCodeAt i Cstar)) := rfl

@[simp, grind =] theorem isENP1CC_iff {Cstar : Set (ι → ZMod 2)} :
    IsENP1CC Cstar ↔ (∀ c ∈ Cstar, Even (hammingNorm c)) ∧
      let _ := Classical.decEq ι
      ∃ i : ι, IsNP1CC (punctureCodeAt i Cstar) := Iff.rfl

theorem IsENP1CC.even_hammingNorm {Cstar : Set (ι → ZMod 2)} (h : IsENP1CC Cstar)
    {c : ι → ZMod 2} (hc : c ∈ Cstar) : Even (hammingNorm c) := h.1 c hc

theorem isENP1CC_binaryParityExtension_iff {κ : Type*} [Fintype κ]
    (C : Set (κ → ZMod 2)) : IsENP1CC (binaryParityExtension C) ↔ IsNP1CC C := by
  let _ := Classical.decEq (Option κ)
  refine ⟨fun ⟨_, i, hi⟩ ↦ ?_, fun hC ↦
    ⟨fun _ hc ↦ even_hammingNorm_of_mem_binaryParityExtension hc, none, ?_⟩⟩
  · have hev_bpe : ∀ z ∈ binaryParityExtension C, Even (hammingNorm z) :=
      fun _ hz ↦ even_hammingNorm_of_mem_binaryParityExtension hz
    suffices hNP_none : IsNP1CC (punctureCodeAt (none : Option κ) (binaryParityExtension C)) by
      rwa [punctureCodeAt_none_binaryParityExtension, isNP1CC_equiv] at hNP_none
    obtain ⟨r, hr, hn, hcard⟩ := hi.exists_params
    have hcard_i : Fintype.card ({i}ᶜ : Set (Option κ)) = Fintype.card κ := by
      rw [card_compl_singleton, Fintype.card_option]; omega
    have hlt4 : ∀ x ∈ binaryParityExtension C, ∀ y ∈ binaryParityExtension C,
        punctureWordAt i x ≠ punctureWordAt i y →
          hammingDist (punctureWordAt i x) (punctureWordAt i y) ≤ 2 →
            hammingDist x y = 2 := fun x hx y hy hne hd ↦ by
      have hle := hammingDist_le_hammingDist_punctureWordAt_add_one i x y
      dsimp only at hle
      have hev : Even (hammingDist x y) := (even_hdist x y).mpr
        (iff_of_true (even_hammingNorm_of_mem_binaryParityExtension hx)
          (even_hammingNorm_of_mem_binaryParityExtension hy))
      have hpos : 0 < hammingDist x y := hammingDist_pos.mpr fun h ↦ hne (h ▸ rfl)
      obtain ⟨t, _⟩ := hev; omega
    have hlen_none : Fintype.card ({(none : Option κ)}ᶜ : Set (Option κ)) = 2 ^ r := by
      rw [card_compl_singleton, Fintype.card_option]; simp [← hcard_i, hn]
    have hcard_none : Nat.card (punctureCodeAt (none : Option κ) (binaryParityExtension C)) =
        2 ^ (2 ^ r - r) := by
      rw [natCard_punctureCodeAt_of_even hev_bpe (i := none),
        ← natCard_punctureCodeAt_of_even hev_bpe (i := i)]
      exact hcard
    refine (cor_sufficient hr hlen_none hcard_none).mpr fun p hp ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hp
    have hx_adj : Nat.card ↥((hammingBall (punctureWordAt i x) 2 : Set _) ∩
        punctureCodeAt i (binaryParityExtension C)) = 2 :=
      thm_adjacent_codewords hi ⟨x, hx, rfl⟩
    let S_i := ((hammingBall (punctureWordAt i x) 2 : Set _) ∩
      punctureCodeAt i (binaryParityExtension C))
    let S_none := ((hammingBall (punctureWordAt (none : Option κ) x) 2 : Set _) ∩
      punctureCodeAt (none : Option κ) (binaryParityExtension C))
    have hbij : ↥S_i ≃ ↥S_none :=
      { toFun := fun q ↦ ⟨punctureWordAt none (q.2.2.choose), mem_hammingBall.mpr ?_,
          ⟨q.2.2.choose, q.2.2.choose_spec.1, rfl⟩⟩
        invFun := fun q ↦ ⟨punctureWordAt i (q.2.2.choose), mem_hammingBall.mpr ?_,
          ⟨q.2.2.choose, q.2.2.choose_spec.1, rfl⟩⟩
        left_inv := fun q ↦ Subtype.ext <| by
          let z := q.2.2.choose
          have hy := q.2.2.choose_spec
          have hmem : ∃ w ∈ binaryParityExtension C,
              punctureWordAt none w = punctureWordAt none z := ⟨z, hy.1, rfl⟩
          have hy' := Classical.choose_spec hmem
          have heq := eq_of_punctureWordAt_eq_of_even
            (even_hammingNorm_of_mem_binaryParityExtension hy'.1)
            (even_hammingNorm_of_mem_binaryParityExtension hy.1) hy'.2
          exact heq ▸ hy.2
        right_inv := fun q ↦ Subtype.ext <| by
          let z := q.2.2.choose
          have hy := q.2.2.choose_spec
          have hmem : ∃ w ∈ binaryParityExtension C,
              punctureWordAt i w = punctureWordAt i z := ⟨z, hy.1, rfl⟩
          have hy' := Classical.choose_spec hmem
          have heq := eq_of_punctureWordAt_eq_of_even
            (even_hammingNorm_of_mem_binaryParityExtension hy'.1)
            (even_hammingNorm_of_mem_binaryParityExtension hy.1) hy'.2
          exact heq ▸ hy.2 }
    · rw [← Nat.card_congr hbij]; exact hx_adj
    · let z := q.2.2.choose
      have hy := q.2.2.choose_spec; by_cases hxy : x = z
      · change hammingDist (punctureWordAt none x) (punctureWordAt none z) ≤ 2
        rw [← hxy, hammingDist_self]; decide
      · have hq : hammingDist (punctureWordAt i x) q.1 ≤ 2 := mem_hammingBall.mp q.2.1
        have hdist2 := hlt4 x hx z hy.1 (fun h ↦ hxy (eq_of_punctureWordAt_eq_of_even
          (even_hammingNorm_of_mem_binaryParityExtension hx)
          (even_hammingNorm_of_mem_binaryParityExtension hy.1) h)) (by rwa [hy.2])
        exact (hammingDist_punctureWordAt_le none x z).trans hdist2.le
    · let z := q.2.2.choose
      have hy := q.2.2.choose_spec; by_cases hxy : x = z
      · change hammingDist (punctureWordAt i x) (punctureWordAt i z) ≤ 2
        rw [← hxy, hammingDist_self]; decide
      · have hd_none : hammingDist (punctureWordAt none x) (punctureWordAt none z) ≤ 2 := by
          have hq : hammingDist (punctureWordAt none x) q.1 ≤ 2 := mem_hammingBall.mp q.2.1
          rwa [hy.2]
        have hle := hammingDist_le_hammingDist_punctureWordAt_add_one none x z
        dsimp only at hle
        have hev : Even (hammingDist x z) := (even_hdist x z).mpr
          (iff_of_true (even_hammingNorm_of_mem_binaryParityExtension hx)
            (even_hammingNorm_of_mem_binaryParityExtension hy.1))
        have hpos : 0 < hammingDist x z := hammingDist_pos.mpr hxy
        obtain ⟨t, _⟩ := hev
        exact (hammingDist_punctureWordAt_le i x z).trans (by omega)
  · rw [punctureCodeAt_none_binaryParityExtension, isNP1CC_equiv]; exact hC

theorem isENP1CC_translateCode_iff {e : ι → ZMod 2} (he : Even (hammingNorm e))
    (Cstar : Set (ι → ZMod 2)) : IsENP1CC (translateCode e Cstar) ↔ IsENP1CC Cstar := by
  simp only [isENP1CC_iff, mem_translateCode, punctureCodeAt_translateCode,
    isNP1CC_translateCode_iff]
  refine and_congr_left' ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · exact ((even_hnorm_add e c).mp (h (e + c) (by simpa [z2_cancel] using hc))).mp he
  · exact ((even_hnorm_add e c).mp (h (e + c) hc)).mp he

theorem isENP1CC_equiv {κ : Type*} [Fintype κ]
    (e : κ ≃ ι) (Cstar : Set (ι → ZMod 2)) :
    IsENP1CC ((fun x : ι → ZMod 2 ↦ x ∘ e) '' Cstar) ↔ IsENP1CC Cstar := by
  let _ := Classical.decEq κ; let _ := Classical.decEq ι
  simp only [isENP1CC_iff, Set.mem_image]
  refine and_congr ⟨fun h c hc ↦ ?_, fun h _ ⟨c, hc, hce⟩ ↦ ?_⟩
    ⟨fun ⟨k, hk⟩ ↦ ⟨e k, ?_⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  · have hcc := h (c ∘ e) ⟨c, hc, rfl⟩
    rwa [← hammingDist_zero_left, show (0 : κ → ZMod 2) = (0 : ι → ZMod 2) ∘ e from rfl,
      Equiv.hammingDist_comp, hammingDist_zero_left] at hcc
  · subst hce; rw [← hammingDist_zero_left,
      show (0 : κ → ZMod 2) = (0 : ι → ZMod 2) ∘ e from rfl,
      Equiv.hammingDist_comp, hammingDist_zero_left]; exact h c hc
  · rw [punctureCodeAt_comp_equiv, isNP1CC_equiv] at hk; exact hk
  · obtain ⟨k, rfl⟩ := e.surjective i
    refine ⟨k, ?_⟩; rw [punctureCodeAt_comp_equiv, isNP1CC_equiv]; exact hi

theorem IsENP1CC.exists_params {Cstar : Set (ι → ZMod 2)} (h : IsENP1CC Cstar) :
    ∃ r : ℕ, 1 ≤ r ∧ Fintype.card ι = 2 ^ r + 1 ∧ Nat.card Cstar = 2 ^ (2 ^ r - r) := by
  let _ := Classical.decEq ι
  obtain ⟨heven, i, hi⟩ := h
  obtain ⟨r, hr, hn, hcard⟩ := hi.exists_params
  have hci : Fintype.card ({i}ᶜ : Set ι) = Fintype.card ι - 1 := card_compl_singleton i
  have hpos : 0 < Fintype.card ι := @Fintype.card_pos _ _ ⟨i⟩
  refine ⟨r, hr, by omega, ?_⟩
  rwa [← natCard_punctureCodeAt_of_even heven (i := i)]

theorem IsENP1CC.nonempty {Cstar : Set (ι → ZMod 2)} (h : IsENP1CC Cstar) : Cstar.Nonempty := by
  let _ := Classical.decEq ι
  obtain ⟨_, i, hi⟩ := h; obtain ⟨_, c, hc, _⟩ := hi.nonempty; exact ⟨c, hc⟩

theorem IsENP1CC.three_le_card {Cstar : Set (ι → ZMod 2)} (h : IsENP1CC Cstar) :
    3 ≤ Fintype.card ι := by
  obtain ⟨r, hr, hn, -⟩ := h.exists_params
  have hpow : 2 ≤ 2 ^ r := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hr)
  omega

/-- Two distinct codewords of an ENP1CC `C*` are *extended partners* if their Hamming distance
equals `2`. -/
@[expose] def IsExtendedPartner (Cstar : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) : Prop :=
  c ∈ Cstar ∧ c' ∈ Cstar ∧ c ≠ c' ∧ hammingDist c c' = 2

theorem isExtendedPartner_def (Cstar : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) :
    IsExtendedPartner Cstar c c' = (c ∈ Cstar ∧ c' ∈ Cstar ∧ c ≠ c' ∧ hammingDist c c' = 2) := rfl

@[simp, grind =] theorem isExtendedPartner_iff {Cstar : Set (ι → ZMod 2)} {c c' : ι → ZMod 2} :
    IsExtendedPartner Cstar c c' ↔ c ∈ Cstar ∧ c' ∈ Cstar ∧ c ≠ c' ∧ hammingDist c c' = 2 :=
  Iff.rfl

theorem isExtendedPartner_puncture_iff {Cstar : Set (ι → ZMod 2)}
    (heven : ∀ c ∈ Cstar, Even (hammingNorm c)) (j : ι) {c c' : ι → ZMod 2}
    (hc : c ∈ Cstar) (hc' : c' ∈ Cstar) :
    IsExtendedPartner Cstar c c' ↔
      let _ := Classical.decEq ι
      IsPartner (punctureCodeAt j Cstar) (punctureWordAt j c) (punctureWordAt j c') := by
  let _ := Classical.decEq ι
  refine ⟨fun ⟨_, _, hne, hd2⟩ ↦ ⟨⟨c, hc, rfl⟩, ⟨c', hc', rfl⟩, fun h ↦
      hne (eq_of_punctureWordAt_eq_of_even (heven c hc) (heven c' hc') h),
      (hammingDist_punctureWordAt_le j c c').trans hd2.le⟩,
    fun ⟨_, _, hpne, _⟩ ↦ ⟨hc, hc', fun h ↦ hpne (h ▸ rfl), ?_⟩⟩
  have hle := hammingDist_le_hammingDist_punctureWordAt_add_one j c c'
  dsimp only at hle
  have hev : Even (hammingDist c c') :=
    (even_hdist c c').mpr (iff_of_true (heven c hc) (heven c' hc'))
  have hpos : 0 < hammingDist c c' := hammingDist_pos.mpr fun h ↦ hpne (h ▸ rfl)
  obtain ⟨t, _⟩ := hev; omega

/-- **`\label{lem:part_d=2}`**: In an ENP1CC `C*`, every codeword has even weight and a unique
extended partner `c'` at distance `2`, every other codeword lies at distance `≥ 4` from both `c`
and `c'`, and there are `2 ^ (2 ^ r - r - 1)` unordered partner pairs. -/
theorem lem_part_d_eq_2 {Cstar : Set (ι → ZMod 2)} (h : IsENP1CC Cstar) :
    (∀ c ∈ Cstar, Even (hammingNorm c)) ∧
    (∀ c ∈ Cstar, ∃! c', c' ∈ Cstar ∧ hammingDist c c' = 2 ∧
      ∀ c'' ∈ Cstar, c'' ≠ c → c'' ≠ c' → 4 ≤ hammingDist c c'' ∧ 4 ≤ hammingDist c' c'') ∧
    (∃ r : ℕ, 1 ≤ r ∧ Fintype.card ι = 2 ^ r + 1 ∧
      Nat.card ↥{p : Finset (ι → ZMod 2) | ∃ c c', IsExtendedPartner Cstar c c' ∧ p = {c, c'}} =
        2 ^ (2 ^ r - r - 1)) := by
  let _ := Classical.decEq ι
  classical
  have hC := h; obtain ⟨heven, i, hi⟩ := h; obtain ⟨r, hr, hn, _⟩ := hC.exists_params
  have hex : ∀ c ∈ Cstar, ∃! c', IsExtendedPartner Cstar c c' := fun c hc ↦ by
    obtain ⟨y, hy, hy_uniq⟩ := existsUnique_partner hi ⟨c, hc, rfl⟩
    obtain ⟨c', hc', rfl⟩ := hy.2.1
    refine ⟨c', (isExtendedPartner_puncture_iff heven i hc hc').mpr hy, fun z hz ↦ ?_⟩
    have hpeq := hy_uniq (punctureWordAt i z)
      ((isExtendedPartner_puncture_iff heven i hc hz.2.1).mp hz)
    exact eq_of_punctureWordAt_eq_of_even (heven z hz.2.1) (heven c' hc') hpeq
  have hfar : ∀ {c c' c'' : ι → ZMod 2}, IsExtendedPartner Cstar c c' → c'' ∈ Cstar →
      c'' ≠ c → c'' ≠ c' → 4 ≤ hammingDist c c'' ∧ 4 ≤ hammingDist c' c'' := by
    intro c c' c'' hcc' hc'' hnc hnc'
    have hchk (a b : ι → ZMod 2) (ha : a ∈ Cstar) (hb : b ∈ Cstar) (hne : b ≠ a)
        (hb' : b ≠ (hex a ha).choose) : 4 ≤ hammingDist a b := by
      have hpos := hammingDist_pos.mpr hne.symm
      have hne2 : hammingDist a b ≠ 2 := fun h2 ↦
        hb' ((hex a ha).unique ⟨ha, hb, hne.symm, h2⟩ (hex a ha).choose_spec.1)
      obtain ⟨t, _⟩ := (even_hdist a b).mpr (iff_of_true (heven a ha) (heven b hb)); omega
    have hc'eq : c' = (hex c hcc'.1).choose :=
      (hex c hcc'.1).unique hcc' (hex c hcc'.1).choose_spec.1
    have hceq : c = (hex c' hcc'.2.1).choose :=
      (hex c' hcc'.2.1).unique
        ⟨hcc'.2.1, hcc'.1, hcc'.2.2.1.symm, hammingDist_comm c c' ▸ hcc'.2.2.2⟩
        (hex c' hcc'.2.1).choose_spec.1
    exact ⟨hchk c c'' hcc'.1 hc'' hnc (hc'eq ▸ hnc'), hchk c' c'' hcc'.2.1 hc'' hnc' (hceq ▸ hnc)⟩
  refine ⟨heven, fun c hc ↦ ?_, r, hr, hn, ?_⟩
  · obtain ⟨c', hcc', huniq⟩ := hex c hc
    refine ⟨c', ⟨hcc'.2.1, hcc'.2.2.2, fun c'' hc'' hnc hnc' ↦ hfar hcc' hc'' hnc hnc'⟩,
      fun z ⟨hzC, hdz, _⟩ ↦ huniq z ⟨hc, hzC, fun h0 ↦ by subst h0; simp at hdz, hdz⟩⟩
  · have hni : Fintype.card ({i}ᶜ : Set ι) = 2 ^ r := by
      rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_singleton, hn,
        Nat.add_sub_cancel]
    obtain ⟨P, ⟨hP_pairs, _, hP_union, hP_card⟩, _⟩ := cor_pair_parts hi hni
    let F : Finset (Finset (({i}ᶜ : Set ι) → ZMod 2)) := P
    let φ : (({i}ᶜ : Set ι) → ZMod 2) → (ι → ZMod 2) := fun y ↦
      if h : y ∈ punctureCodeAt i Cstar then h.choose else 0
    have hφ_mem (c : ι → ZMod 2) (hc : c ∈ Cstar) : φ (punctureWordAt i c) = c := by
      dsimp [φ]; split_ifs with hy
      · exact eq_of_punctureWordAt_eq_of_even (heven _ hy.choose_spec.1) (heven c hc)
          hy.choose_spec.2
      · exact absurd ⟨c, hc, rfl⟩ hy
    have himg : ({p : Finset (ι → ZMod 2) | ∃ c c', IsExtendedPartner Cstar c c' ∧ p = {c, c'}} :
        Set (Finset (ι → ZMod 2))) = (F.image (fun p ↦ p.image φ) : Set _) := by
      ext p; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
      refine ⟨fun ⟨c, c', hcc', hp⟩ ↦ ?_, fun ⟨q, hqP, hqp⟩ ↦ ?_⟩
      · have hp' := (isExtendedPartner_puncture_iff heven i hcc'.1 hcc'.2.1).mp hcc'
        have hw : punctureWordAt i c ∈ F.biUnion id := by
          rw [← Finset.mem_coe, hP_union]; exact hp'.1
        obtain ⟨q, hqP, hcq⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨_, a, b, hab, rfl⟩ := hP_pairs q hqP
        refine ⟨{a, b}, hqP, ?_⟩; subst hp
        simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hcq
        obtain ⟨ca, hca, rfl⟩ := hab.1; obtain ⟨cb, hcb, rfl⟩ := hab.2.1
        rcases hcq with ha | hb
        · have rfl_ca : ca = c :=
            eq_of_punctureWordAt_eq_of_even (heven ca hca) (heven c hcc'.1) ha.symm
          have hpb : punctureWordAt i cb =
              partner (punctureCodeAt i Cstar) (punctureWordAt i c) := by
            rw [ha]; exact (isPartner_iff_eq_partner hi hab.1).mp hab
          have rfl_cb : cb = c' :=
            eq_of_punctureWordAt_eq_of_even (heven cb hcb) (heven c' hcc'.2.1)
              (hpb.trans ((isPartner_iff_eq_partner hi hp'.1).mp hp').symm)
          rw [Finset.image_insert, Finset.image_singleton, hφ_mem ca hca, hφ_mem cb hcb,
            rfl_ca, rfl_cb]
        · have rfl_cb : cb = c :=
            eq_of_punctureWordAt_eq_of_even (heven cb hcb) (heven c hcc'.1) hb.symm
          have hpa : punctureWordAt i ca =
              partner (punctureCodeAt i Cstar) (punctureWordAt i c) := by
            rw [hb]; exact (isPartner_iff_eq_partner hi hab.2.1).mp hab.symm
          have rfl_ca : ca = c' :=
            eq_of_punctureWordAt_eq_of_even (heven ca hca) (heven c' hcc'.2.1)
              (hpa.trans ((isPartner_iff_eq_partner hi hp'.1).mp hp').symm)
          rw [Finset.image_insert, Finset.image_singleton, hφ_mem ca hca, hφ_mem cb hcb,
            rfl_ca, rfl_cb, Finset.pair_comm]
      · obtain ⟨_, a, b, hab, rfl⟩ := hP_pairs q hqP
        obtain ⟨ca, hca, rfl⟩ := hab.1; obtain ⟨cb, hcb, rfl⟩ := hab.2.1
        refine ⟨ca, cb, (isExtendedPartner_puncture_iff heven i hca hcb).mpr hab, ?_⟩
        rw [← hqp, Finset.image_insert, Finset.image_singleton, hφ_mem ca hca, hφ_mem cb hcb]
    have hinj : Set.InjOn (fun p : Finset (({i}ᶜ : Set ι) → ZMod 2) ↦ p.image φ) F := by
      intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨_, a₁, b₁, hab₁, rfl⟩ := hP_pairs q₁ hq₁
      obtain ⟨_, a₂, b₂, hab₂, rfl⟩ := hP_pairs q₂ hq₂
      obtain ⟨ca₁, hca₁, rfl⟩ := hab₁.1; obtain ⟨cb₁, hcb₁, rfl⟩ := hab₁.2.1
      obtain ⟨ca₂, hca₂, rfl⟩ := hab₂.1; obtain ⟨cb₂, hcb₂, rfl⟩ := hab₂.2.1
      simp only [Finset.image_insert, Finset.image_singleton, hφ_mem ca₁ hca₁, hφ_mem cb₁ hcb₁,
        hφ_mem ca₂ hca₂, hφ_mem cb₂ hcb₂] at heq
      have ha_mem : ca₁ ∈ ({ca₂, cb₂} : Finset _) := heq ▸ by simp
      have hb_mem : cb₁ ∈ ({ca₂, cb₂} : Finset _) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
      rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
      · exact absurd rfl hab₁.2.2.1
      · rfl
      · rw [Finset.pair_comm]
      · exact absurd rfl hab₁.2.2.1
    rw [himg, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, hP_card]

/-- Unlabelled Corollary (`lines 1837–1840`): the codewords of an ENP1CC `C*` of length `2^r + 1`
partition uniquely into `2^(2^r - r - 1)` partner pairs. -/
theorem cor_enp1cc_pair_partition {Cstar : Set (ι → ZMod 2)} (h : IsENP1CC Cstar)
    {r : ℕ} (hn : Fintype.card ι = 2 ^ r + 1) :
    ∃! P : Finset (Finset (ι → ZMod 2)),
      (∀ p ∈ P, p.card = 2 ∧ ∃ c c', IsExtendedPartner Cstar c c' ∧ p = {c, c'}) ∧
      (P : Set (Finset (ι → ZMod 2))).PairwiseDisjoint id ∧
      (P.biUnion id : Set (ι → ZMod 2)) = Cstar ∧
      P.card = 2 ^ (2 ^ r - r - 1) := by
  classical
  obtain ⟨_, _, r', _, hn', hcard_pairs⟩ := lem_part_d_eq_2 h
  have hr_eq : r' = r := Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ r' = 2 ^ r by omega)
  subst hr_eq
  have partner_uniq (a b₁ b₂ : ι → ZMod 2) (h1 : IsExtendedPartner Cstar a b₁)
      (h2 : IsExtendedPartner Cstar a b₂) : b₁ = b₂ := by
    obtain ⟨c₀, hc₀, -⟩ := (lem_part_d_eq_2 h).2.1 a h1.1
    have aux (b : ι → ZMod 2) (hb : IsExtendedPartner Cstar a b) : b = c₀ := by
      by_contra hne
      have h4 := (hc₀.2.2 b hb.2.1 hb.2.2.1.symm hne).1
      have := hb.2.2.2; omega
    exact (aux b₁ h1).trans (aux b₂ h2).symm
  let P₀ : Finset (Finset (ι → ZMod 2)) :=
    {p ∈ (Cstar.toFinset.powersetCard 2) | ∃ c c', IsExtendedPartner Cstar c c' ∧ p = {c, c'}}
  have hP₀_mem : ∀ p, p ∈ P₀ ↔ ∃ c c', IsExtendedPartner Cstar c c' ∧ p = {c, c'} := fun p ↦ by
    simp only [P₀, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨fun h ↦ h.2, fun ⟨c, c', hcc', hp⟩ ↦ ⟨⟨fun x hx ↦ ?_, ?_⟩, c, c', hcc', hp⟩⟩
    · rw [hp] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;>
        exact Set.mem_toFinset.mpr (by first | exact hcc'.1 | exact hcc'.2.1)
    · rw [hp, Finset.card_pair hcc'.2.2.1]
  have hdisj : (P₀ : Set (Finset (ι → ZMod 2))).PairwiseDisjoint id := by
    intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨c₁, c₁', h₁, rfl⟩ := (hP₀_mem p₁).mp (Finset.mem_coe.mp hp₁)
    obtain ⟨c₂, c₂', h₂, rfl⟩ := (hP₀_mem p₂).mp (Finset.mem_coe.mp hp₂)
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    have step (a b d e : ι → ZMod 2) (hab : IsExtendedPartner Cstar a b)
        (hde : IsExtendedPartner Cstar d e) (ha : a ∈ ({d, e} : Finset _)) :
        ({a, b} : Finset (ι → ZMod 2)) = {d, e} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · rw [partner_uniq a b e hab hde]
      · rw [partner_uniq a b d hab
          ⟨hde.2.1, hde.1, hde.2.2.1.symm, hammingDist_comm d a ▸ hde.2.2.2⟩, Finset.pair_comm]
    rcases hx₁ with rfl | rfl
    · exact step x c₁' c₂ c₂' h₁ h₂ (by simpa using hx₂)
    · rw [Finset.pair_comm]
      exact step x c₁ c₂ c₂' ⟨h₁.2.1, h₁.1, h₁.2.2.1.symm, hammingDist_comm c₁ x ▸ h₁.2.2.2⟩
        h₂ (by simpa using hx₂)
  have hunion : (P₀.biUnion id : Set (ι → ZMod 2)) = Cstar := by
    ext x; simp only [Finset.mem_coe, Finset.mem_biUnion, id_eq, hP₀_mem]
    refine ⟨fun ⟨_, ⟨c, c', hcc', hp⟩, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [hp] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hcc'.1
      · exact hcc'.2.1
    · obtain ⟨c', hc', -⟩ := (lem_part_d_eq_2 h).2.1 x hx
      have hne : x ≠ c' := fun h ↦ by have hd := hc'.2.1; subst h; simp at hd
      exact ⟨{x, c'}, ⟨x, c', ⟨hx, hc'.1, hne, hc'.2.1⟩, rfl⟩, by simp⟩
  have hP₀_card : P₀.card = 2 ^ (2 ^ r' - r' - 1) := by
    have hset : (P₀ : Set (Finset (ι → ZMod 2))) =
        {p : Finset (ι → ZMod 2) | ∃ c c', IsExtendedPartner Cstar c c' ∧ p = {c, c'}} := by
      ext p; exact hP₀_mem p
    rw [← hcard_pairs, ← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  refine ⟨P₀, ⟨fun p hp ↦ ?_, hdisj, hunion, hP₀_card⟩, fun Q ⟨hQ1, _, hQ3, _⟩ ↦ ?_⟩
  · obtain ⟨c, c', hcc', rfl⟩ := (hP₀_mem p).mp hp
    exact ⟨Finset.card_pair hcc'.2.2.1, c, c', hcc', rfl⟩
  · ext p; rw [hP₀_mem]; refine ⟨fun hpQ ↦ ?_, fun ⟨c, c', hcc', hp⟩ ↦ ?_⟩
    · obtain ⟨_, c, c', hcc', rfl⟩ := hQ1 p hpQ; exact ⟨c, c', hcc', rfl⟩
    · have hcQ : c ∈ (Q.biUnion id : Set (ι → ZMod 2)) := hQ3 ▸ hcc'.1
      obtain ⟨q, hqQ, hcq⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hcQ)
      obtain ⟨_, a, b, hab, rfl⟩ := hQ1 q hqQ
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hcq
      subst hp
      rcases hcq with rfl | rfl
      · rwa [partner_uniq c b c' hab hcc'] at hqQ
      · rwa [partner_uniq c a c'
          ⟨hab.2.1, hab.1, hab.2.2.1.symm, hammingDist_comm a c ▸ hab.2.2.2⟩ hcc',
          Finset.pair_comm] at hqQ

/-- Unlabelled Corollary (`lines 1845–1847`): puncturing an ENP1CC `C*` on *any* coordinate `j`
yields an NP1CC. -/
theorem isNP1CC_punctureCodeAt_of_isENP1CC {Cstar : Set (ι → ZMod 2)} (h : IsENP1CC Cstar)
    (j : ι) :
    let _ := Classical.decEq ι
    IsNP1CC (punctureCodeAt j Cstar) := by
  intro _
  classical
  have hC := h
  obtain ⟨heven, _, _⟩ := h
  obtain ⟨r, hr, hn, hcard⟩ := hC.exists_params
  have hj_len : Fintype.card ({j}ᶜ : Set ι) = 2 ^ r := by
    rw [Fintype.card_compl_set, Set.fintypeCard_eq_ncard, Set.ncard_singleton, hn,
      Nat.add_sub_cancel]
  have hj_card : Nat.card (punctureCodeAt j Cstar) = 2 ^ (2 ^ r - r) := by
    rwa [natCard_punctureCodeAt_of_even heven]
  refine (cor_sufficient hr hj_len hj_card).mpr fun p hp ↦ ?_
  obtain ⟨c, hc, rfl⟩ := hp
  obtain ⟨c', hc', _⟩ := (lem_part_d_eq_2 hC).2.1 c hc
  have hne_cc' : c ≠ c' := fun heq ↦ by
    have h2 := hc'.2.1; rw [heq, hammingDist_self] at h2; exact absurd h2 (by decide)
  have hpne : punctureWordAt j c ≠ punctureWordAt j c' :=
    fun heq ↦ hne_cc' (eq_of_punctureWordAt_eq_of_even (heven c hc) (heven c' hc'.1) heq)
  have hsub : ((hammingBall (punctureWordAt j c) 2 : Set _) ∩ punctureCodeAt j Cstar) =
      ({punctureWordAt j c, punctureWordAt j c'} : Finset _) := by
    ext y; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_hammingBall, mem_punctureCodeAt,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hy2, z, hzC, hyz⟩ ↦ ?_, ?_⟩
    · subst hyz
      by_cases hzc : z = c
      · exact Or.inl (hzc ▸ rfl)
      · by_cases hzc' : z = c'
        · exact Or.inr (hzc' ▸ rfl)
        · exfalso; have h4 := (hc'.2.2 z hzC hzc hzc').1
          have hle := hammingDist_le_hammingDist_punctureWordAt_add_one j c z
          dsimp only at hle; omega
    · rintro (rfl | rfl)
      · exact ⟨by simp, c, hc, rfl⟩
      · exact ⟨(hammingDist_punctureWordAt_le j c c').trans hc'.2.1.le, c', hc'.1, rfl⟩
  rw [hsub, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hpne]

/-- **`\label{lem:punctABC}`**: Classification of punctured codes `punctureCodeAt j C*` into Types
A, B, and C via agreement of extended partner pairs at coordinate `j`. -/
theorem lem_punctABC {Cstar : Set (ι → ZMod 2)} (h : IsENP1CC Cstar) (j : ι) :
    ((let _ := Classical.decEq ι; IsTypeA (punctureCodeAt j Cstar)) ↔
      ∀ c c', IsExtendedPartner Cstar c c' → c j ≠ c' j) ∧
    ((let _ := Classical.decEq ι; IsTypeB (punctureCodeAt j Cstar)) ↔
      ∀ c c', IsExtendedPartner Cstar c c' → c j = c' j) ∧
    ((let _ := Classical.decEq ι; IsTypeC (punctureCodeAt j Cstar)) ↔
      (∃ c₁ c₁', IsExtendedPartner Cstar c₁ c₁' ∧ c₁ j = c₁' j) ∧
      (∃ c₂ c₂', IsExtendedPartner Cstar c₂ c₂' ∧ c₂ j ≠ c₂' j)) := by
  let _ := Classical.decEq ι
  have hNP := isNP1CC_punctureCodeAt_of_isENP1CC h j
  have hdist (c c' : ι → ZMod 2) (hcc' : IsExtendedPartner Cstar c c') :
      hammingDist (punctureWordAt j c) (punctureWordAt j c') = if c j = c' j then 2 else 1 := by
    have := hammingDist_punctureWordAt_add_ite j c c'; dsimp only at this
    rw [hcc'.2.2.2] at this
    by_cases hcj : c j = c' j <;> simp [hcj] at this ⊢ <;> omega
  refine ⟨⟨fun hA c c' hcc' heq ↦ ?_, fun hall ↦ ⟨hNP, ?_⟩⟩,
    ⟨fun hB c c' hcc' ↦ ?_, fun hall ↦ ⟨hNP, ?_⟩⟩, ?_⟩
  · have h1 := hA.hammingDist_eq_one
      ((isExtendedPartner_puncture_iff h.1 j hcc'.1 hcc'.2.1).mp hcc')
    rw [hdist c c' hcc'] at h1; simp [heq] at h1
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ hp
    have hcc' := (isExtendedPartner_puncture_iff h.1 j hc hc').mpr hp
    rw [hdist c c' hcc']; simp [hall c c' hcc']
  · have h2 := hB.hammingDist_eq_two
      ((isExtendedPartner_puncture_iff h.1 j hcc'.1 hcc'.2.1).mp hcc')
    by_contra hne; rw [hdist c c' hcc'] at h2; simp [hne] at h2
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ hp
    have hcc' := (isExtendedPartner_puncture_iff h.1 j hc hc').mpr hp
    rw [hdist c c' hcc']; simp [hall c c' hcc']
  · rw [isTypeC_iff_exists_typeI_and_typeII]; refine ⟨fun ⟨_, ⟨_, _, hI⟩, ⟨_, _, hII⟩⟩ ↦ ?_, ?_⟩
    · obtain ⟨c₂, hc₂, rfl⟩ := hI.1.1; obtain ⟨c₂', hc₂', rfl⟩ := hI.1.2.1
      obtain ⟨c₁, hc₁, rfl⟩ := hII.1.1; obtain ⟨c₁', hc₁', rfl⟩ := hII.1.2.1
      have h2 := (isExtendedPartner_puncture_iff h.1 j hc₂ hc₂').mpr hI.1
      have h1 := (isExtendedPartner_puncture_iff h.1 j hc₁ hc₁').mpr hII.1
      refine ⟨⟨c₁, c₁', h1, ?_⟩, ⟨c₂, c₂', h2, ?_⟩⟩
      · have := hII.2; rw [hdist c₁ c₁' h1] at this; by_contra hne; simp [hne] at this
      · have := hI.2; rw [hdist c₂ c₂' h2] at this; intro heq; simp [heq] at this
    · rintro ⟨⟨c₁, c₁', h1, heq1⟩, ⟨c₂, c₂', h2, hne2⟩⟩
      refine ⟨hNP, ⟨punctureWordAt j c₂, punctureWordAt j c₂',
          (isExtendedPartner_puncture_iff h.1 j h2.1 h2.2.1).mp h2, ?_⟩,
        ⟨punctureWordAt j c₁, punctureWordAt j c₁',
          (isExtendedPartner_puncture_iff h.1 j h1.1 h1.2.1).mp h1, ?_⟩⟩
      · rw [hdist c₂ c₂' h2]; simp [hne2]
      · rw [hdist c₁ c₁' h1]; simp [heq1]

/-- **`\label{cor:no_Punct_AB}`**: There is no ENP1CC whose punctured codes are all of Type A,
and no ENP1CC whose punctured codes are all of Type B. -/
theorem cor_no_Punct_AB {Cstar : Set (ι → ZMod 2)} (h : IsENP1CC Cstar) :
    (¬ ∀ j : ι, let _ := Classical.decEq ι; IsTypeA (punctureCodeAt j Cstar)) ∧
    (¬ ∀ j : ι, let _ := Classical.decEq ι; IsTypeB (punctureCodeAt j Cstar)) := by
  let _ := Classical.decEq ι
  obtain ⟨c, hc⟩ := h.nonempty
  obtain ⟨c', hc', -⟩ := (lem_part_d_eq_2 h).2.1 c hc
  have hne_cc' : c ≠ c' := fun heq ↦ by
    have h2 := hc'.2.1; rw [heq, hammingDist_self] at h2; exact absurd h2 (by decide)
  have hcc' : IsExtendedPartner Cstar c c' := ⟨hc, hc'.1, hne_cc', hc'.2.1⟩
  refine ⟨fun hall ↦ ?_, fun hall ↦ hcc'.2.2.1 (funext fun j ↦ ?_)⟩
  · have h3 := h.three_le_card
    have hd : hammingDist c c' = Fintype.card ι := by
      rw [hammingDist, show (Finset.univ.filter fun j : ι ↦ c j ≠ c' j) = Finset.univ from
        Finset.filter_eq_self.mpr fun j _ ↦ (lem_punctABC h j).1.mp (hall j) c c' hcc',
        Finset.card_univ]
    have := hcc'.2.2.2; omega
  · exact (lem_punctABC h j).2.1.mp (hall j) c c' hcc'

end ENP1CCCore

/-! ### 2. Weight enumerator and distance invariance -/

section ENP1CCWeightEnumerator

variable {ι : Type*} [Fintype ι]

private lemma weightPolynomial_map_rat {κ : Type*} [Fintype κ] (S : Set (κ → ZMod 2)) :
    Polynomial.map (Int.castRingHom ℚ) S.weightPolynomial =
      ∑ c ∈ (Set.toFinite S).toFinset, (Polynomial.X : Polynomial ℚ) ^ hammingNorm c := by
  classical
  rw [Set.weightPolynomial_def, Polynomial.map_sum]
  simp_rw [map_monomial, eq_intCast, ← C_mul_X_pow_eq_monomial,
    Set.weightDistribution_eq_card_filter (Set.toFinite S)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm)
    (t := Finset.range (Fintype.card κ + 1))
    (fun _ _ ↦ Finset.mem_range_succ_iff.mpr hammingNorm_le_card_fintype)]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
      nsmul_eq_mul, Finset.filter_congr_decidable]; simp

private lemma weightPolynomial_enp1cc_relation {Cstar : Set (ι → ZMod 2)} (h : IsENP1CC Cstar)
    (j : ι) :
    let _ := Classical.decEq ι
    (2 : ℚ) • Polynomial.map (Int.castRingHom ℚ) Cstar.weightPolynomial =
      (1 + Polynomial.X) *
          Polynomial.map (Int.castRingHom ℚ) (punctureCodeAt j Cstar).weightPolynomial +
        (1 - Polynomial.X) *
          (Polynomial.map (Int.castRingHom ℚ)
            (punctureCodeAt j Cstar).weightPolynomial).comp (-Polynomial.X) := by
  intro _
  classical
  have himg : (Set.toFinite (punctureCodeAt j Cstar)).toFinset =
      (Set.toFinite Cstar).toFinset.image (punctureWordAt j) := by
    ext y; simp [mem_punctureCodeAt]
  have h2smul (p : Polynomial ℚ) : (2 : ℚ) • p = 2 * p := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]
  rw [weightPolynomial_map_rat Cstar, weightPolynomial_map_rat (punctureCodeAt j Cstar), himg,
    Finset.sum_image (fun a ha b hb hab ↦ eq_of_punctureWordAt_eq_of_even
      (h.1 a ((Set.toFinite Cstar).mem_toFinset.mp ha))
      (h.1 b ((Set.toFinite Cstar).mem_toFinset.mp hb)) hab)]
  simp only [Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc_ev := h.1 c ((Set.toFinite Cstar).mem_toFinset.mp hc)
  have hsp := hammingNorm_punctureWordAt_add_ite j c; dsimp only at hsp
  rcases Nat.even_or_odd (hammingNorm (punctureWordAt j c)) with hp_ev | hp_od
  · have hcj : c j = 0 := by_contra fun hne ↦ by
      simp [hne] at hsp
      obtain ⟨k, hk⟩ := hp_ev; obtain ⟨m, hm⟩ := hc_ev; omega
    have hnorm : hammingNorm c = hammingNorm (punctureWordAt j c) := by simpa [hcj] using hsp.symm
    rw [hnorm, hp_ev.neg_pow, h2smul]; ring
  · have hcj : c j ≠ 0 := fun h0 ↦ by
      have hite : (if c j = 0 then 0 else 1) = 0 := ite_eq_left_iff.mpr fun hne ↦ absurd h0 hne
      rw [hite, add_zero] at hsp
      exact (Nat.not_even_iff_odd.mpr hp_od) (hsp ▸ hc_ev)
    have hnorm : hammingNorm c = hammingNorm (punctureWordAt j c) + 1 := by
      simpa [hcj] using hsp.symm
    rw [hnorm, hp_od.neg_pow, pow_succ, h2smul]; ring

/-- **Theorem `\label{thm:weightenumerator-ENP1CC}`**: every zeroed ENP1CC `C*` of length
`n + 1 = 2 ^ r + 1` has the unique weight enumerator
`A*(y) = (1 / (2n)) ((1 + y)^{n+1} + (1 - y)^{n+1}) + (1 - 1/n) (1 - y^2)^{n/2}`. -/
theorem thm_weightenumerator_ENP1CC {Cstar : Set (ι → ZMod 2)} (h0 : IsZeroedCode Cstar)
    (h : IsENP1CC Cstar) :
    let n := Fintype.card ι - 1
    Polynomial.map (Int.castRingHom ℚ) Cstar.weightPolynomial =
      Polynomial.C ((2 * n : ℚ)⁻¹) * ((1 + Polynomial.X) ^ (n + 1) + (1 - Polynomial.X) ^ (n + 1)) +
        Polynomial.C (1 - (n : ℚ)⁻¹) * (1 - Polynomial.X ^ 2) ^ (n / 2) := by
  let _ := Classical.decEq ι
  classical
  have hC := h
  obtain ⟨_, j, _⟩ := h
  have hNP := isNP1CC_punctureCodeAt_of_isENP1CC hC j
  set C := punctureCodeAt j Cstar
  have h0C : IsZeroedCode C := zero_mem_punctureCodeAt_of_mem (isZeroedCode_iff.mp h0)
  have hA0 : C.weightDistribution 0 = 1 := Set.weightDistribution_zero (isZeroedCode_iff.mp h0C)
  have hn_eq : Fintype.card ({j}ᶜ : Set ι) = Fintype.card ι - 1 := card_compl_singleton j
  have hrel := weightPolynomial_enp1cc_relation hC j
  dsimp only at hrel
  have hA := weightPolynomial_np1cc hNP
  rw [hn_eq, hA0] at hA; push_cast at hA
  set n := Fintype.card ι - 1
  have hn_even : Even n := by rw [← hn_eq]; exact hNP.even_card
  have hn2 : 2 ≤ n := by rw [← hn_eq]; exact hNP.two_le_card
  have hn_pos : 0 < n := by omega
  have hcomp : (Polynomial.map (Int.castRingHom ℚ) C.weightPolynomial).comp (-X) =
      Polynomial.C (n : ℚ)⁻¹ * (1 - X) ^ n +
        (Polynomial.C (1 - (n : ℚ)⁻¹) -
          Polynomial.C (1 + (C.weightDistribution 1 : ℚ) - 1 - (n : ℚ)⁻¹) * X) *
          (1 + X) * (1 - X ^ 2) ^ (n / 2 - 1) := by
    rw [hA]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp,
      Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
    rw [show (1 + -X : Polynomial ℚ) = 1 - X by ring, show (1 - -X : Polynomial ℚ) = 1 + X by ring,
      show (-X : Polynomial ℚ) ^ 2 = X ^ 2 by ring]; ring
  rw [hcomp, hA] at hrel
  have hpow_half : (1 - (X : Polynomial ℚ) ^ 2) * (1 - X ^ 2) ^ (n / 2 - 1) =
      (1 - X ^ 2) ^ (n / 2) := by
    conv_rhs => rw [show n / 2 = (n / 2 - 1) + 1 by omega, pow_succ']; rfl
  have hmid : (1 + (X : Polynomial ℚ)) * ((1 - X) * (1 - X ^ 2) ^ (n / 2 - 1)) =
      (1 - X ^ 2) ^ (n / 2) := by
    rw [← mul_assoc, show (1 + X : Polynomial ℚ) * (1 - X) = 1 - X ^ 2 by ring, hpow_half]
  have hmid' : (1 - (X : Polynomial ℚ)) * ((1 + X) * (1 - X ^ 2) ^ (n / 2 - 1)) =
      (1 - X ^ 2) ^ (n / 2) := by
    rw [← mul_assoc, show (1 - X : Polynomial ℚ) * (1 + X) = 1 - X ^ 2 by ring, hpow_half]
  have hsum : (1 + X) * (Polynomial.C (n : ℚ)⁻¹ * (1 + X) ^ n +
        (Polynomial.C (1 - (n : ℚ)⁻¹) +
          Polynomial.C (1 + (C.weightDistribution 1 : ℚ) - 1 - (n : ℚ)⁻¹) * X) *
          (1 - X) * (1 - X ^ 2) ^ (n / 2 - 1)) +
      (1 - X) * (Polynomial.C (n : ℚ)⁻¹ * (1 - X) ^ n +
        (Polynomial.C (1 - (n : ℚ)⁻¹) -
          Polynomial.C (1 + (C.weightDistribution 1 : ℚ) - 1 - (n : ℚ)⁻¹) * X) *
          (1 + X) * (1 - X ^ 2) ^ (n / 2 - 1)) =
      2 * (Polynomial.C ((2 * n : ℚ)⁻¹) * ((1 + X) ^ (n + 1) + (1 - X) ^ (n + 1)) +
        Polynomial.C (1 - (n : ℚ)⁻¹) * (1 - X ^ 2) ^ (n / 2)) := by
    have hmul_cancel : (2 : Polynomial ℚ) * Polynomial.C ((2 * n : ℚ)⁻¹) =
        Polynomial.C (n : ℚ)⁻¹ := by
      rw [← C_ofNat 2, ← C_mul]
      congr 1; field_simp [show (n : ℚ) ≠ 0 by exact_mod_cast hn_pos.ne']
    calc _ = Polynomial.C (n : ℚ)⁻¹ * ((1 + X) ^ (n + 1) + (1 - X) ^ (n + 1)) +
          (Polynomial.C (1 - (n : ℚ)⁻¹) +
            Polynomial.C (1 + (C.weightDistribution 1 : ℚ) - 1 - (n : ℚ)⁻¹) * X) *
            ((1 + X) * ((1 - X) * (1 - X ^ 2) ^ (n / 2 - 1))) +
          (Polynomial.C (1 - (n : ℚ)⁻¹) -
            Polynomial.C (1 + (C.weightDistribution 1 : ℚ) - 1 - (n : ℚ)⁻¹) * X) *
            ((1 - X) * ((1 + X) * (1 - X ^ 2) ^ (n / 2 - 1))) := by
          simp only [pow_succ']; ring
      _ = Polynomial.C (n : ℚ)⁻¹ * ((1 + X) ^ (n + 1) + (1 - X) ^ (n + 1)) +
          2 * Polynomial.C (1 - (n : ℚ)⁻¹) * (1 - X ^ 2) ^ (n / 2) := by
          rw [hmid, hmid']; ring
      _ = _ := by rw [← hmul_cancel]; ring
  rw [hsum, show (2 : ℚ) • Polynomial.map (Int.castRingHom ℚ) Cstar.weightPolynomial =
    2 * Polynomial.map (Int.castRingHom ℚ) Cstar.weightPolynomial from by
      rw [Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]] at hrel
  exact mul_left_cancel₀ two_ne_zero hrel

/-- **Distance invariance of ENP1CCs (`lines 2001–2003`)**: every zeroed ENP1CC `C*` is distance
invariant (`IsDistanceInvariant C*`). -/
theorem isDistanceInvariant_of_isENP1CC {Cstar : Set (ι → ZMod 2)} (h0 : IsZeroedCode Cstar)
    (h : IsENP1CC Cstar) : IsDistanceInvariant Cstar := by
  rw [isDistanceInvariant_translateCode_iff]
  intro e he i
  have htr : IsENP1CC (translateCode e Cstar) := (isENP1CC_translateCode_iff (h.1 e he) Cstar).mpr h
  have hwp := (thm_weightenumerator_ENP1CC (isZeroedCode_translateCode_iff.mpr he) htr).trans
    (thm_weightenumerator_ENP1CC h0 h).symm
  have hci := congrArg (fun P : Polynomial ℚ ↦ P.coeff i) hwp
  simp only [coeff_map, Set.coeff_weightPolynomial, eq_intCast, Int.cast_natCast] at hci
  exact Nat.cast_injective hci

/-- Unconditional translation-invariance of weight distribution for arbitrary (not necessarily
zeroed) ENP1CCs: all translates `translateCode c C*` (`c ∈ C*`) have the same weight
distribution. -/
theorem translateCode_weightDistribution_eq_of_isENP1CC {Cstar : Set (ι → ZMod 2)}
    (h : IsENP1CC Cstar) {c₁ c₂ : ι → ZMod 2} (hc₁ : c₁ ∈ Cstar) (hc₂ : c₂ ∈ Cstar) (i : ℕ) :
    (translateCode c₁ Cstar).weightDistribution i =
      (translateCode c₂ Cstar).weightDistribution i := by
  have h1 := thm_weightenumerator_ENP1CC (isZeroedCode_translateCode_iff.mpr hc₁)
    ((isENP1CC_translateCode_iff (h.1 c₁ hc₁) Cstar).mpr h)
  have h2 := thm_weightenumerator_ENP1CC (isZeroedCode_translateCode_iff.mpr hc₂)
    ((isENP1CC_translateCode_iff (h.1 c₂ hc₂) Cstar).mpr h)
  have hci := congrArg (fun P : Polynomial ℚ ↦ P.coeff i) (h1.trans h2.symm)
  simp only [coeff_map, Set.coeff_weightPolynomial, eq_intCast, Int.cast_natCast] at hci
  exact Nat.cast_injective hci

end ENP1CCWeightEnumerator

end Papers.arxiv_2405_00258
